module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristomenis Tsopelakos, Georgios Fellouris,
   "Sequential anomaly detection with sampling constraints", arXiv:2111.09989v2,
   https://arxiv.org/abs/2111.09989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Operations
public import Papers.arxiv_2111_09989.LogLikelihood
public import Papers.arxiv_2111_09989.OptimizationSharp

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Process.StoppedValue

/-!
# Binary KL Divergence and Appendix C Information Inequalities (Lemmas C.1–C.2)

Formalizes the binary Kullback–Leibler divergence `\phi(\alpha, \beta)` and its asymptotics, the
extended `EReal` Lebesgue integral `extendedIntegral`, the binary data-processing inequality on
`ℱ_T^R` in `EReal` (without extra integrability assumptions), and Appendix C Lemmas C.1 and C.2
for Aristomenis Tsopelakos and Georgios
Fellouris, *Sequential anomaly detection under sampling constraints* (`arXiv:2111.09989v2`), under
standard Lean axioms.

## Main declarations

* **Binary KL divergence & asymptotics**: `binKL`, `binKL_def`, `binKLSym`, `binKLSym_def`,
  `binKL_nonneg`, `binKL_pos`, `binKL_antitone_left`, `binKL_antitone_right`, `binKL_antitone`,
  `asympEq_binKL_abs_log_arbitrary`, `asympEq_binKL_abs_log`,
  `asympEq_binKL_swap_abs_log_arbitrary`, `asympEq_binKL_swap_abs_log`,
  `asympEq_binKLSym_min_abs_log`, `tendsto_binKL_ratio_asympFilter`, `tendsto_binKL_ratio`.
* **Extended `EReal` integral & negative-part bound**: `extendedIntegral`, `extendedIntegral_def`,
  `extendedIntegral_eq_coe_of_integrable`, `extendedIntegral_eq_top_of_not_integrable`,
  `lintegral_ofReal_neg_stoppedValue_globalLLR_le_one`.
* **Binary DPI & Lemma C.1 (`\label{info_ineq}`, in `EReal`)**:
  `binary_dpi_stoppedValue_globalLLR`, `lemma_C1_ssubset`, `lemma_C1_ssupset`,
  `lemma_C1_incomparable`, `lemma_C1_eq_lu`.
* **Lemma C.2**: `lemma_C2_i`, `lemma_C2_ii`, `lemma_C2_iii_eq`,
  `lemma_C2_iii_sharp`.

## Source correspondence

* `arxiv.tex`: Appendix C (`\label{app:lower_bound}`, `\label{phi}`–`\label{take_exp_both}`, lines
  1588–1660).

## Formalization Notes

* In `\eqref{info_ineq}` (`arxiv.tex:1604`) and Lemma C.2(iii) (`\label{lem:appenB3}`,
  `arxiv.tex:1631`), the lower bound `\phi(\alpha \wedge \beta)` holds unconditionally when
  `\ell = u` (`lemma_C1_eq_lu`, `lemma_C2_iii_eq`), whereas for `\ell < u` the unconditionally
  valid sharp bound is `\max\{\phi(\alpha, \beta), \phi(\beta, \alpha)\}` (`lemma_C1_incomparable`,
  `lemma_C2_iii_sharp`), which still suffices for all branches of Theorem 5.1.
-/

public section

namespace Papers.arxiv_2111_09989

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

attribute [local instance] AnomalyProblem.isProb_null AnomalyProblem.isProb_anom
/-! ### Binary Kullback–Leibler divergence and asymptotics -/

section BinaryKL

/-- Binary Kullback–Leibler divergence
`\phi(\alpha, \beta) = \alpha \log(\alpha / (1 - \beta)) + (1 - \alpha) \log((1 - \alpha) / \beta)`
between `Bernoulli(\alpha)` and `Bernoulli(1 - \beta)` (`arxiv.tex:1591`). -/
noncomputable def binKL (α β : ℝ) : ℝ :=
  α * Real.log (α / (1 - β)) + (1 - α) * Real.log ((1 - α) / β)

/-- Definitional unfolding of `binKL`. -/
theorem binKL_def (α β : ℝ) :
    binKL α β = α * Real.log (α / (1 - β)) + (1 - α) * Real.log ((1 - α) / β) := by rfl

/-- Symmetric binary Kullback–Leibler divergence `\phi(\alpha) = \phi(\alpha, \alpha)`. -/
noncomputable def binKLSym (α : ℝ) : ℝ := binKL α α

/-- Definitional unfolding of `binKLSym`. -/
theorem binKLSym_def (α : ℝ) : binKLSym α = binKL α α := by rfl

/-- `binKL α β` is nonnegative for `α, β ∈ (0, 1)`. -/
theorem binKL_nonneg {α β : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ binKL α β := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have h1 : Real.log ((1 - β) / α) ≤ (1 - β) / α - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h1β hα.1)
  have h2 : Real.log (β / (1 - α)) ≤ β / (1 - α) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hβ.1 h1α)
  have hm1 : α * Real.log ((1 - β) / α) ≤ 1 - β - α := by
    calc α * Real.log ((1 - β) / α) ≤ α * ((1 - β) / α - 1) :=
          mul_le_mul_of_nonneg_left h1 hα.1.le
      _ = 1 - β - α := by field_simp [hα.1.ne']
  have hm2 : (1 - α) * Real.log (β / (1 - α)) ≤ β - (1 - α) := by
    calc (1 - α) * Real.log (β / (1 - α)) ≤ (1 - α) * (β / (1 - α) - 1) :=
          mul_le_mul_of_nonneg_left h2 h1α.le
      _ = β - (1 - α) := by field_simp [h1α.ne']
  have hinv1 : Real.log (α / (1 - β)) = -Real.log ((1 - β) / α) := by
    rw [Real.log_div hα.1.ne' h1β.ne', Real.log_div h1β.ne' hα.1.ne']; ring
  have hinv2 : Real.log ((1 - α) / β) = -Real.log (β / (1 - α)) := by
    rw [Real.log_div h1α.ne' hβ.1.ne', Real.log_div hβ.1.ne' h1α.ne']; ring
  rw [binKL_def, hinv1, hinv2]; linarith

/-- `binKL α β` is strictly positive when `α, β ∈ (0, 1)` and `α + β < 1`. -/
theorem binKL_pos {α β : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hsum : α + β < 1) : 0 < binKL α β := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have hne : (1 - β) / α ≠ 1 := by
    intro h; rw [div_eq_one_iff_eq hα.1.ne'] at h; linarith
  have h1 : Real.log ((1 - β) / α) < (1 - β) / α - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos h1β hα.1) hne
  have h2 : Real.log (β / (1 - α)) ≤ β / (1 - α) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hβ.1 h1α)
  have hm1 : α * Real.log ((1 - β) / α) < 1 - β - α := by
    calc α * Real.log ((1 - β) / α) < α * ((1 - β) / α - 1) :=
          mul_lt_mul_of_pos_left h1 hα.1
      _ = 1 - β - α := by field_simp [hα.1.ne']
  have hm2 : (1 - α) * Real.log (β / (1 - α)) ≤ β - (1 - α) := by
    calc (1 - α) * Real.log (β / (1 - α)) ≤ (1 - α) * (β / (1 - α) - 1) :=
          mul_le_mul_of_nonneg_left h2 h1α.le
      _ = β - (1 - α) := by field_simp [h1α.ne']
  have hinv1 : Real.log (α / (1 - β)) = -Real.log ((1 - β) / α) := by
    rw [Real.log_div hα.1.ne' h1β.ne', Real.log_div h1β.ne' hα.1.ne']; ring
  have hinv2 : Real.log ((1 - α) / β) = -Real.log (β / (1 - α)) := by
    rw [Real.log_div h1α.ne' hβ.1.ne', Real.log_div hβ.1.ne' h1α.ne']; ring
  rw [binKL_def, hinv1, hinv2]; linarith

/-- `binKL` is antitone in its first argument on `[0, 1 - β]` (including the boundary `α₁ = 0`). -/
theorem binKL_antitone_left {α₁ α₂ β : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂) (hβ : 0 < β)
    (hsum : α₂ + β ≤ 1) : binKL α₂ β ≤ binKL α₁ β := by
  rcases hα₁.eq_or_lt with rfl | hα₁_pos
  · rcases hα.eq_or_lt with rfl | hα₂_pos
    · exact le_rfl
    · have h1α₂ : 0 < 1 - α₂ := by linarith
      have h1β : 0 < 1 - β := by linarith
      have hlog1 : 0 ≤ -Real.log (1 - α₂) :=
        neg_nonneg.mpr (Real.log_nonpos h1α₂.le (by linarith))
      have hratio : 1 ≤ ((1 - α₂) * (1 - β)) / (α₂ * β) := by
        rw [one_le_div (mul_pos hα₂_pos hβ)]
        nlinarith
      have hlog2 : 0 ≤ α₂ * Real.log (((1 - α₂) * (1 - β)) / (α₂ * β)) :=
        mul_nonneg hα₂_pos.le (Real.log_nonneg hratio)
      have hdiff : binKL 0 β - binKL α₂ β =
          -Real.log (1 - α₂) + α₂ * Real.log (((1 - α₂) * (1 - β)) / (α₂ * β)) := by
        rw [binKL_def, binKL_def, zero_mul, zero_add, sub_zero, one_mul, Real.log_div one_ne_zero
          hβ.ne', Real.log_one, zero_sub, Real.log_div hα₂_pos.ne' h1β.ne',
          Real.log_div h1α₂.ne' hβ.ne',
          Real.log_div (mul_pos h1α₂ h1β).ne' (mul_pos hα₂_pos hβ).ne',
          Real.log_mul h1α₂.ne' h1β.ne', Real.log_mul hα₂_pos.ne' hβ.ne']
        ring
      linarith
  · have hα₂_pos : 0 < α₂ := lt_of_lt_of_le hα₁_pos hα
    have h1α₂ : 0 < 1 - α₂ := by linarith
    have h1α₁ : 0 < 1 - α₁ := by linarith
    have h1β : 0 < 1 - β := by linarith
    have hkl : 0 ≤ binKL α₁ (1 - α₂) :=
      binKL_nonneg ⟨hα₁_pos, by linarith⟩ ⟨h1α₂, by linarith⟩
    have hratio : 1 ≤ ((1 - α₂) * (1 - β)) / (α₂ * β) := by
      rw [one_le_div (mul_pos hα₂_pos hβ)]
      nlinarith
    have hlog2 : 0 ≤ (α₂ - α₁) * Real.log (((1 - α₂) * (1 - β)) / (α₂ * β)) :=
      mul_nonneg (sub_nonneg.mpr hα) (Real.log_nonneg hratio)
    have hdiff : binKL α₁ β - binKL α₂ β =
        binKL α₁ (1 - α₂) + (α₂ - α₁) * Real.log (((1 - α₂) * (1 - β)) / (α₂ * β)) := by
      rw [binKL_def, binKL_def, binKL_def, sub_sub_cancel,
        Real.log_div hα₁_pos.ne' h1β.ne', Real.log_div h1α₁.ne' hβ.ne',
        Real.log_div hα₂_pos.ne' h1β.ne', Real.log_div h1α₂.ne' hβ.ne',
        Real.log_div hα₁_pos.ne' hα₂_pos.ne', Real.log_div h1α₁.ne' h1α₂.ne',
        Real.log_div (mul_pos h1α₂ h1β).ne' (mul_pos hα₂_pos hβ).ne',
        Real.log_mul h1α₂.ne' h1β.ne', Real.log_mul hα₂_pos.ne' hβ.ne']
      ring
    linarith

/-- `binKL` is antitone in its second argument on `(0, 1 - α]` (including `α = 0`). -/
theorem binKL_antitone_right {α β₁ β₂ : ℝ} (hα : 0 ≤ α) (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    (hsum : α + β₂ ≤ 1) (hβ₂_lt : β₂ < 1) : binKL α β₂ ≤ binKL α β₁ := by
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hβ
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂_lt
  have h1β₁ : 0 < 1 - β₁ := by linarith
  have h1α : 0 < 1 - α := by linarith
  have hl1 : 1 - (1 - β₁) / (1 - β₂) ≤ Real.log ((1 - β₂) / (1 - β₁)) := by
    have h := Real.log_le_sub_one_of_pos (div_pos h1β₁ h1β₂)
    rw [Real.log_div h1β₁.ne' h1β₂.ne'] at h
    rw [Real.log_div h1β₂.ne' h1β₁.ne']; linarith
  have hl2 : 1 - β₁ / β₂ ≤ Real.log (β₂ / β₁) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hβ₁ hβ₂)
    rw [Real.log_div hβ₁.ne' hβ₂.ne'] at h
    rw [Real.log_div hβ₂.ne' hβ₁.ne']; linarith
  have hdiff : binKL α β₁ - binKL α β₂ =
      α * Real.log ((1 - β₂) / (1 - β₁)) + (1 - α) * Real.log (β₂ / β₁) := by
    rcases hα.eq_or_lt with rfl | hα_pos
    · rw [binKL_def, binKL_def, zero_mul, zero_mul, zero_mul, zero_add, zero_add, zero_add,
        sub_zero, one_mul, one_mul, Real.log_div one_ne_zero hβ₁.ne',
        Real.log_div one_ne_zero hβ₂.ne', Real.log_div hβ₂.ne' hβ₁.ne']
      ring
    · rw [binKL_def, binKL_def, Real.log_div hα_pos.ne' h1β₁.ne',
        Real.log_div h1α.ne' hβ₁.ne', Real.log_div hα_pos.ne' h1β₂.ne',
        Real.log_div h1α.ne' hβ₂.ne', Real.log_div h1β₂.ne' h1β₁.ne',
        Real.log_div hβ₂.ne' hβ₁.ne']
      ring
  have hcomb : 0 ≤ α * (1 - (1 - β₁) / (1 - β₂)) + (1 - α) * (1 - β₁ / β₂) := by
    have heq : α * (1 - (1 - β₁) / (1 - β₂)) + (1 - α) * (1 - β₁ / β₂) =
        (β₂ - β₁) * (1 - α - β₂) / (β₂ * (1 - β₂)) := by
      field_simp [hβ₂.ne', h1β₂.ne']; ring
    rw [heq]; exact div_nonneg (mul_nonneg (sub_nonneg.mpr hβ) (by linarith))
      (mul_pos hβ₂ h1β₂).le
  have hle : α * (1 - (1 - β₁) / (1 - β₂)) + (1 - α) * (1 - β₁ / β₂) ≤
      binKL α β₁ - binKL α β₂ := by
    rw [hdiff]
    exact add_le_add (mul_le_mul_of_nonneg_left hl1 hα) (mul_le_mul_of_nonneg_left hl2 h1α.le)
  linarith

/-- Joint antitonicity of `binKL` on `0 ≤ α₁ ≤ α₂`, `0 < β₁ ≤ β₂`, `α₂ + β₂ < 1`
(including the boundary `α₁ = 0`). -/
theorem binKL_antitone {α₁ α₂ β₁ β₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂) (hβ₁ : 0 < β₁)
    (hβ : β₁ ≤ β₂) (hsum : α₂ + β₂ < 1) : binKL α₂ β₂ ≤ binKL α₁ β₁ :=
  (binKL_antitone_left hα₁ hα (lt_of_lt_of_le hβ₁ hβ) hsum.le).trans
    (binKL_antitone_right hα₁ hβ₁ hβ (by linarith) (by linarith))

private lemma tendsto_mul_log_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hsq : Tendsto (fun x : ℝ ↦ -2 * Real.sqrt x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Tendsto (fun x : ℝ ↦ -2 * Real.sqrt x) (𝓝 (0 : ℝ)) (𝓝 (-2 * Real.sqrt 0)) :=
      (continuous_const.mul Real.continuous_sqrt).continuousAt.tendsto
    simp only [Real.sqrt_zero, mul_zero] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsq tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
    have hlogx : Real.log x = -2 * Real.log (Real.sqrt x)⁻¹ := by
      rw [Real.log_inv, Real.log_sqrt hx.1.le]; ring
    have hxsq : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx.1.le).symm
    have hmul : x * Real.log (Real.sqrt x)⁻¹ ≤ Real.sqrt x := by
      calc x * Real.log (Real.sqrt x)⁻¹ ≤ x * ((Real.sqrt x)⁻¹ - 1) :=
            mul_le_mul_of_nonneg_left hlog hx.1.le
        _ ≤ x * (Real.sqrt x)⁻¹ := mul_le_mul_of_nonneg_left (by linarith) hx.1.le
        _ = (Real.sqrt x * Real.sqrt x) * (Real.sqrt x)⁻¹ := by rw [← hxsq]
        _ = Real.sqrt x := by rw [mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]
    rw [hlogx]; linarith
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    exact mul_nonpos_of_nonneg_of_nonpos hx.1.le (Real.log_nonpos hx.1.le hx.2.le)

/-- First-order asymptotic equivalence `\phi(\alpha, \beta) \sim |\log \beta|` (`\eqref{phi}`)
under unconstrained `(\alpha, \beta) \to (0+, 0+)`. -/
theorem asympEq_binKL_abs_log_arbitrary :
    AsympEq (fun p : ℝ × ℝ ↦ binKL p.1 p.2) (fun p : ℝ × ℝ ↦ |Real.log p.2|)
      arbitraryAsympFilter := by
  rw [asympEq_def]
  have hf1 : Tendsto (fun p : ℝ × ℝ ↦ p.1) arbitraryAsympFilter (𝓝[>] 0) :=
    tendsto_fst
  have hf2 : Tendsto (fun p : ℝ × ℝ ↦ p.2) arbitraryAsympFilter (𝓝[>] 0) :=
    tendsto_snd
  have hf1_0 : Tendsto (fun p : ℝ × ℝ ↦ p.1) arbitraryAsympFilter (𝓝 0) :=
    hf1.mono_right nhdsWithin_le_nhds
  have hf2_0 : Tendsto (fun p : ℝ × ℝ ↦ p.2) arbitraryAsympFilter (𝓝 0) :=
    hf2.mono_right nhdsWithin_le_nhds
  have ht1 : Tendsto (fun p : ℝ × ℝ ↦ p.1 * Real.log p.1) arbitraryAsympFilter (𝓝 0) :=
    tendsto_mul_log_nhdsGT_zero.comp hf1
  have ht2 : Tendsto (fun p : ℝ × ℝ ↦ p.1 * Real.log (1 - p.2)) arbitraryAsympFilter (𝓝 0) := by
    have hlog :
        Tendsto (fun p : ℝ × ℝ ↦ Real.log (1 - p.2)) arbitraryAsympFilter (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp
        (by simpa using tendsto_const_nhds.sub hf2_0)
    simpa [Real.log_one] using hf1_0.mul hlog
  have ht3 :
      Tendsto (fun p : ℝ × ℝ ↦ (1 - p.1) * Real.log (1 - p.1)) arbitraryAsympFilter (𝓝 0) := by
    have h1 : Tendsto (fun p : ℝ × ℝ ↦ 1 - p.1) arbitraryAsympFilter (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hf1_0
    simpa [Real.log_one] using h1.mul ((Real.continuousAt_log one_ne_zero).tendsto.comp h1)
  have hnum : Tendsto (fun p : ℝ × ℝ ↦ p.1 * Real.log p.1 - p.1 * Real.log (1 - p.2) +
      (1 - p.1) * Real.log (1 - p.1)) arbitraryAsympFilter (𝓝 0) := by
    simpa using (ht1.sub ht2).add ht3
  have hneglog : Tendsto (fun p : ℝ × ℝ ↦ -Real.log p.2) arbitraryAsympFilter atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hf2)
  have hinv : Tendsto (fun p : ℝ × ℝ ↦ (-Real.log p.2)⁻¹) arbitraryAsympFilter (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hneglog
  have hlim : Tendsto (fun p : ℝ × ℝ ↦
      (p.1 * Real.log p.1 - p.1 * Real.log (1 - p.2) + (1 - p.1) * Real.log (1 - p.1)) *
        (-Real.log p.2)⁻¹ + (1 - p.1)) arbitraryAsympFilter (𝓝 1) := by
    simpa using (hnum.mul hinv).add (tendsto_const_nhds.sub hf1_0)
  refine hlim.congr' ?_
  have hev1 : ∀ᶠ p : ℝ × ℝ in arbitraryAsympFilter, p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
    hf1 (Ioo_mem_nhdsGT zero_lt_one)
  have hev2 : ∀ᶠ p : ℝ × ℝ in arbitraryAsympFilter, p.2 ∈ Set.Ioo (0 : ℝ) 1 :=
    hf2 (Ioo_mem_nhdsGT zero_lt_one)
  filter_upwards [hev1, hev2] with p hp1 hp2
  have h1α : 0 < 1 - p.1 := sub_pos.mpr hp1.2
  have h1β : 0 < 1 - p.2 := sub_pos.mpr hp2.2
  have hlogβ : Real.log p.2 < 0 := Real.log_neg hp2.1 hp2.2
  have habs : |Real.log p.2| = -Real.log p.2 := abs_of_neg hlogβ
  have hlog_ne : Real.log p.2 ≠ 0 := hlogβ.ne
  rw [binKL_def, habs, Real.log_div hp1.1.ne' h1β.ne', Real.log_div h1α.ne' hp2.1.ne']
  field_simp [hlog_ne]; ring

/-- First-order asymptotic equivalence `\phi(\alpha, \beta) \sim |\log \beta|` under
`asympFilter r`. -/
theorem asympEq_binKL_abs_log (r : ℝ) :
    AsympEq (fun p : ℝ × ℝ ↦ binKL p.1 p.2) (fun p : ℝ × ℝ ↦ |Real.log p.2|) (asympFilter r) :=
  asympEq_binKL_abs_log_arbitrary.mono_filter (asympFilter_le_arbitraryAsympFilter r)

/-- First-order asymptotic equivalence `\phi(\beta, \alpha) \sim |\log \alpha|` under
`arbitraryAsympFilter`. -/
theorem asympEq_binKL_swap_abs_log_arbitrary :
    AsympEq (fun p : ℝ × ℝ ↦ binKL p.2 p.1) (fun p : ℝ × ℝ ↦ |Real.log p.1|)
      arbitraryAsympFilter := by
  have hswap : Tendsto Prod.swap arbitraryAsympFilter arbitraryAsympFilter :=
    Tendsto.prodMk tendsto_snd tendsto_fst
  exact asympEq_binKL_abs_log_arbitrary.comp hswap

/-- First-order asymptotic equivalence `\phi(\beta, \alpha) \sim |\log \alpha|` under
`asympFilter r`. -/
theorem asympEq_binKL_swap_abs_log (r : ℝ) :
    AsympEq (fun p : ℝ × ℝ ↦ binKL p.2 p.1) (fun p : ℝ × ℝ ↦ |Real.log p.1|) (asympFilter r) :=
  asympEq_binKL_swap_abs_log_arbitrary.mono_filter (asympFilter_le_arbitraryAsympFilter r)

/-- First-order asymptotic equivalence `\phi(\alpha \wedge \beta) \sim |\log(\alpha \wedge \beta)|`
under `arbitraryAsympFilter`. -/
theorem asympEq_binKLSym_min_abs_log :
    AsympEq (fun p : ℝ × ℝ ↦ binKLSym (min p.1 p.2))
      (fun p : ℝ × ℝ ↦ |Real.log (min p.1 p.2)|) arbitraryAsympFilter := by
  have hmin_gt : Tendsto (fun p : ℝ × ℝ ↦ min p.1 p.2) arbitraryAsympFilter (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun p : ℝ × ℝ ↦ min p.1 p.2) arbitraryAsympFilter (𝓝 (min 0 0)) :=
        (tendsto_fst.mono_right nhdsWithin_le_nhds).min
          (tendsto_snd.mono_right nhdsWithin_le_nhds)
      simpa using h0
    · filter_upwards [tendsto_fst self_mem_nhdsWithin, tendsto_snd self_mem_nhdsWithin] with p h1 h2
      exact lt_min h1 h2
  have hdiag : Tendsto (fun p : ℝ × ℝ ↦ (min p.1 p.2, min p.1 p.2))
      arbitraryAsympFilter arbitraryAsympFilter :=
    Tendsto.prodMk hmin_gt hmin_gt
  exact asympEq_binKL_abs_log_arbitrary.comp hdiag

/-- Limit of the binary KL ratio `\phi(\beta, \alpha) / \phi(\alpha, \beta) \to r`
(`\eqref{phi_ratio}`) along `asympFilter r`. -/
theorem tendsto_binKL_ratio_asympFilter (r : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ binKL p.2 p.1 / binKL p.1 p.2) (asympFilter r) (𝓝 r) := by
  have h1 := asympEq_binKL_swap_abs_log r
  have h2 := asympEq_binKL_abs_log r
  have hrat : Tendsto (fun p : ℝ × ℝ ↦ |Real.log p.1| / |Real.log p.2|) (asympFilter r) (𝓝 r) :=
    tendsto_comap.mono_left inf_le_right
  have hlim : Tendsto (fun p : ℝ × ℝ ↦
      (binKL p.2 p.1 / |Real.log p.1|) * (|Real.log p.1| / |Real.log p.2|) /
        (binKL p.1 p.2 / |Real.log p.2|)) (asympFilter r) (𝓝 r) := by
    have hmul : Tendsto (fun p : ℝ × ℝ ↦
        (binKL p.2 p.1 / |Real.log p.1|) * (|Real.log p.1| / |Real.log p.2|))
        (asympFilter r) (𝓝 (1 * r)) := h1.mul hrat
    have hdiv := hmul.div h2 one_ne_zero
    simpa only [Pi.div_def, one_mul, div_one] using hdiv
  refine hlim.congr' ?_
  have hf1 : Tendsto (fun p : ℝ × ℝ ↦ p.1) (asympFilter r) (𝓝[>] 0) :=
    tendsto_fst.mono_left (asympFilter_le_arbitraryAsympFilter r)
  have hf2 : Tendsto (fun p : ℝ × ℝ ↦ p.2) (asympFilter r) (𝓝[>] 0) :=
    tendsto_snd.mono_left (asympFilter_le_arbitraryAsympFilter r)
  filter_upwards [hf1 (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)),
    hf2 (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))] with p hp1 hp2
  have hlog1 : |Real.log p.1| ≠ 0 := abs_ne_zero.mpr (Real.log_neg hp1.1 (by linarith [hp1.2])).ne
  have hlog2 : |Real.log p.2| ≠ 0 := abs_ne_zero.mpr (Real.log_neg hp2.1 (by linarith [hp2.2])).ne
  have hkl : binKL p.1 p.2 ≠ 0 :=
    (binKL_pos ⟨hp1.1, by linarith [hp1.2]⟩ ⟨hp2.1, by linarith [hp2.2]⟩
      (by linarith [hp1.2, hp2.2])).ne'
  field_simp [hlog1, hlog2, hkl]

/-- Limit of `\phi(\beta, \alpha) / \phi(\alpha, \beta) \to r` along `asympRateFilter l u r` when
`l < u`. -/
theorem tendsto_binKL_ratio {l u : ℕ} {r : ℝ} (hlu : l < u) :
    Tendsto (fun p : ℝ × ℝ ↦ binKL p.2 p.1 / binKL p.1 p.2) (asympRateFilter l u r) (𝓝 r) := by
  rw [asympRateFilter_of_ne hlu.ne]
  exact tendsto_binKL_ratio_asympFilter r

end BinaryKL

/-! ### Extended real Lebesgue integral -/

section ExtendedIntegral

/-- Extended real-valued Lebesgue integral `\int f^+ d\mu - \int f^- d\mu` in `EReal`,
agreeing with the Bochner integral when `f` is `μ`-integrable and equaling `⊤` when
`∫ f^- d\mu < ⊤` and `f` is not `μ`-integrable. -/
noncomputable def extendedIntegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) : EReal :=
  (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ : EReal) - (∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ : EReal)

/-- Definitional unfolding of `extendedIntegral`. -/
theorem extendedIntegral_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) :
    extendedIntegral μ f =
      (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ : EReal) - (∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ : EReal) := by
  rfl

/-- When `f` is `μ`-integrable, `extendedIntegral μ f` equals the coerced Bochner integral
`((∫ ω, f ω ∂μ : ℝ) : EReal)`. -/
theorem extendedIntegral_eq_coe_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf : Integrable f μ) :
    extendedIntegral μ f = ((∫ ω, f ω ∂μ : ℝ) : EReal) := by
  have hp : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≠ ∞ :=
    ne_top_of_lt ((lintegral_mono fun ω ↦ Real.ofReal_le_eNorm (f ω)).trans_lt
      hf.hasFiniteIntegral)
  have hn : ∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ ≠ ∞ :=
    ne_top_of_lt ((lintegral_mono fun ω ↦
      (Real.ofReal_le_eNorm (-f ω)).trans_eq (eNorm_neg (f ω))).trans_lt hf.hasFiniteIntegral)
  rw [extendedIntegral_def, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf,
    EReal.coe_sub, EReal.coe_ennreal_toReal hp, EReal.coe_ennreal_toReal hn]

/-- When `f` is `μ`-a.e. strongly measurable with `∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ < ⊤` and
`¬ Integrable f μ`, `extendedIntegral μ f = ⊤`. -/
theorem extendedIntegral_eq_top_of_not_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hm : AEStronglyMeasurable f μ)
    (hneg : ∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ < ⊤) (hnot : ¬ Integrable f μ) :
    extendedIntegral μ f = ⊤ := by
  have hpos : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ = ⊤ := by
    by_contra hne
    have hlt : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ < ⊤ := lt_top_iff_ne_top.mpr hne
    have hfin : HasFiniteIntegral f μ := by
      rw [hasFiniteIntegral_iff_eNorm]
      have hle : ∀ ω, ‖f ω‖ₑ ≤ ENNReal.ofReal (f ω) + ENNReal.ofReal (-f ω) := fun ω ↦ by
        rw [Real.eNorm_eq_ofReal_abs]
        rcases le_total 0 (f ω) with h | h
        · rw [abs_of_nonneg h]; exact le_self_add
        · rw [abs_of_nonpos h]; exact le_add_self
      have hm_pos : AEMeasurable (fun ω ↦ ENNReal.ofReal (f ω)) μ :=
        ENNReal.measurable_ofReal.comp_aemeasurable hm.aemeasurable
      calc ∫⁻ ω, ‖f ω‖ₑ ∂μ
          ≤ ∫⁻ ω, ENNReal.ofReal (f ω) + ENNReal.ofReal (-f ω) ∂μ := lintegral_mono hle
        _ = (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) + ∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ :=
            lintegral_add_left' hm_pos _
        _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hlt, hneg⟩
    exact hnot ⟨hm, hfin⟩
  rw [extendedIntegral_def, hpos, EReal.coe_ennreal_top,
    ← EReal.coe_ennreal_toReal hneg.ne, EReal.top_sub_coe]

end ExtendedIntegral

/-! ### Binary data-processing inequality and Appendix C Lemma C.1 -/

section LemmaC1

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

private lemma measurableSet_lt_top_stoppingTime (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R) {T : Ω → WithTop ℕ}
    (hT : IsStoppingTime (samplingFiltration prob S R hR) T) :
    MeasurableSet[hT.measurableSpace] {ω | T ω < ⊤} := by
  rw [IsStoppingTime.measurableSet]
  refine ⟨?_, fun n ↦ ?_⟩
  · have heq : {ω | T ω < ⊤} = ⋃ n : ℕ, {ω | T ω ≤ (n : WithTop ℕ)} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ lt_of_le_of_lt hn (WithTop.coe_lt_top n)⟩
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (WithTop.lt_top_iff_ne_top.mp h)
      exact ⟨n, hn.symm.le⟩
    rw [heq]
    exact MeasurableSet.iUnion fun n ↦
      le_iSup (fun t ↦ (samplingFiltration prob S R hR) t) n _ (hT n)
  · convert hT n using 1
    exact Set.inter_eq_right.mpr fun _ hω ↦ lt_of_le_of_lt hω (WithTop.coe_lt_top n)

private lemma measurableSet_stoppedValue_decision (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime (samplingFiltration prob S R hR) T)
    {Δ : ℕ → Ω → Finset (Fin prob.M)} (hΔ : IsDecisionRule prob S R Δ)
    (P : Finset (Fin prob.M) → Prop) :
    MeasurableSet[hT.measurableSpace] {ω | T ω < ⊤ ∧ P (stoppedValue Δ T ω)} := by
  have hstep : ∀ n : ℕ, MeasurableSet[samplingFiltration prob S R hR n]
      ({ω | T ω < ⊤ ∧ P (stoppedValue Δ T ω)} ∩ {ω | T ω ≤ (n : WithTop ℕ)}) := fun n ↦ by
    have heq : {ω | T ω < ⊤ ∧ P (stoppedValue Δ T ω)} ∩ {ω | T ω ≤ (n : WithTop ℕ)} =
        ⋃ k ∈ Finset.range (n + 1), ({ω | T ω = (k : WithTop ℕ)} ∩ {ω | P (Δ k ω)}) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
      refine ⟨fun ⟨⟨hlt, hP⟩, hle⟩ ↦ ?_, fun ⟨k, hk, hTk, hPk⟩ ↦ ?_⟩
      · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (WithTop.lt_top_iff_ne_top.mp hlt)
        have hkn : k ≤ n := WithTop.coe_le_coe.mp (hk ▸ hle)
        refine ⟨k, Nat.lt_succ_of_le hkn, hk.symm, ?_⟩
        rwa [stoppedValue_of_eq hk.symm] at hP
      · refine ⟨⟨hTk ▸ WithTop.coe_lt_top k, ?_⟩,
          hTk ▸ WithTop.coe_le_coe.mpr (Nat.lt_succ_iff.mp hk)⟩
        rwa [stoppedValue_of_eq hTk]
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine (samplingFiltration prob S R hR).mono hkn _ ?_
    exact (hT.measurableSet_eq k).inter
      ((hΔ.1 k) (MeasurableSet.of_discrete (s := {B : Finset (Fin prob.M) | P B})))
  rw [IsStoppingTime.measurableSet]
  refine ⟨?_, hstep⟩
  have heq : {ω | T ω < ⊤ ∧ P (stoppedValue Δ T ω)} =
      ⋃ n : ℕ, ({ω | T ω < ⊤ ∧ P (stoppedValue Δ T ω)} ∩ {ω | T ω ≤ (n : WithTop ℕ)}) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun ⟨hlt, hP⟩ ↦ ?_, fun ⟨_, h, _⟩ ↦ h⟩
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (WithTop.lt_top_iff_ne_top.mp hlt)
    exact ⟨n, ⟨hlt, hP⟩, hn.symm.le⟩
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦
    le_iSup (fun t ↦ (samplingFiltration prob S R hR) t) n _ (hstep n)

private lemma measurable_stoppedValue_globalLLR (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    (A C : Finset (Fin prob.M)) {T : Ω → WithTop ℕ}
    (hT : IsStoppingTime (samplingFiltration prob S R hR) T) :
    Measurable (stoppedValue (globalLLR prob S R A C) T) :=
  hT.measurable_stoppedValue_of_countable_range (Set.to_countable _)
    fun n ↦ (measurable_globalLLR prob S R A C n).mono (samplingSigma_le prob S hR n) le_rfl

/-- For any subset `C`, if `P_A(T = ⊤) = 0`, the negative part of `Λ_{A, C}^R(T)` has
`P_A`-integral at most `1`. -/
theorem lintegral_ofReal_neg_stoppedValue_globalLLR_le_one (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) (C : Finset (Fin prob.M))
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime (samplingFiltration prob S R hR) T)
    (hT_fin : (S.meas A) {ω | T ω = ⊤} = 0) :
    ∫⁻ ω, ENNReal.ofReal (-stoppedValue (globalLLR prob S R A C) T ω) ∂(S.meas A) ≤ 1 := by
  let s₀ : Set Ω := {ω | T ω < ⊤}
  have hs₀_ae : (s₀ : Set Ω) =ᵐ[S.meas A] Set.univ := by
    rw [ae_eq_univ]
    have hcompl : s₀ᶜ = {ω | T ω = ⊤} := by ext ω; simp [s₀, lt_top_iff_ne_top]
    rw [hcompl]; exact hT_fin
  have hs₀_slice : ∀ n : ℕ,
      MeasurableSet[samplingSigma prob S R n] (s₀ ∩ {ω | T ω = n}) := fun n ↦ by
    have heq : s₀ ∩ {ω | T ω = n} = {ω | T ω = n} :=
      Set.inter_eq_right.mpr fun x (hx : T x = n) ↦
        show T x < ⊤ from hx ▸ WithTop.coe_lt_top n
    rw [heq]
    exact hT.measurableSet_eq n
  rw [← setLIntegral_univ, setLIntegral_congr hs₀_ae.symm]
  refine (lintegral_mono fun ω ↦ ?_).trans
    (setLIntegral_stoppedValue_exp_globalLLR_le_one prob S hR hA C Subset.rfl hs₀_slice)
  have hswap : -stoppedValue (globalLLR prob S R A C) T ω =
      stoppedValue (globalLLR prob S R C A) T ω := by
    change -globalLLR prob S R A C (T ω).untopA ω = globalLLR prob S R C A (T ω).untopA ω
    rw [globalLLR_swap, neg_neg]
  rw [hswap]
  exact ENNReal.ofReal_le_ofReal
    (by linarith [Real.add_one_le_exp (stoppedValue (globalLLR prob S R C A) T ω)])

private lemma binary_dpi_stoppedValue_globalLLR_of_integrable (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A C : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) (hC : C ∈ prob.admissibleSets)
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime (samplingFiltration prob S R hR) T)
    (hT_fin : (S.meas A) {ω | T ω = ⊤} = 0)
    (hL_int : Integrable (stoppedValue (globalLLR prob S R A C) T) (S.meas A))
    {E : Set Ω} (hE : MeasurableSet[hT.measurableSpace] E) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (hPA : (S.meas A).real (E ∩ {ω | T ω < ⊤}) ≤ α)
    (hPC : (S.meas C).real ({ω | T ω < ⊤} \ E) ≤ β) :
    binKL α β ≤ ∫ ω, stoppedValue (globalLLR prob S R A C) T ω ∂(S.meas A) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have : IsProbabilityMeasure (S.meas C) := S.isProb C hC
  let μA := S.meas A
  let μC := S.meas C
  let L : Ω → ℝ := stoppedValue (globalLLR prob S R A C) T
  let s₀ : Set Ω := {ω | T ω < ⊤}
  let s₁ : Set Ω := E ∩ s₀
  let s₂ : Set Ω := s₀ \ E
  have hs₀_ft : MeasurableSet[hT.measurableSpace] s₀ :=
    measurableSet_lt_top_stoppingTime prob S hR hT
  have hs₁_ft : MeasurableSet[hT.measurableSpace] s₁ := hE.inter hs₀_ft
  have hs₂_ft : MeasurableSet[hT.measurableSpace] s₂ := hs₀_ft.diff hE
  have hs₀_m : MeasurableSet s₀ := hT.measurableSpace_le _ hs₀_ft
  have hs₁_m : MeasurableSet s₁ := hT.measurableSpace_le _ hs₁_ft
  have hs₂_m : MeasurableSet s₂ := hT.measurableSpace_le _ hs₂_ft
  have hneg : ∀ ω, Real.exp (-L ω) = Real.exp (stoppedValue (globalLLR prob S R C A) T ω) :=
    fun ω ↦ by
      change Real.exp (-globalLLR prob S R A C (T ω).untopA ω) =
        Real.exp (globalLLR prob S R C A (T ω).untopA ω)
      rw [globalLLR_swap, neg_neg]
  have hcom : ∀ {F : Set Ω}, MeasurableSet[hT.measurableSpace] F → F ⊆ s₀ →
      IntegrableOn (fun ω ↦ Real.exp (-L ω)) F μA ∧
        ∫ ω in F, Real.exp (-L ω) ∂μA = μC.real F := fun {F} hF hsub ↦ by
    have hlint := setLIntegral_stoppedValue_exp_globalLLR_eq_measure prob S hR hA hC hT hF hsub
    have hint_eq := setIntegral_stoppedValue_exp_globalLLR_eq_measureReal prob S hR hA hC hT hF hsub
    have hmeas_exp : AEMeasurable (fun ω ↦ Real.exp (-L ω)) (μA.restrict F) :=
      Real.continuous_exp.measurable.comp_aemeasurable hL_int.aemeasurable.neg.restrict
    refine ⟨⟨hmeas_exp.aestronglyMeasurable, ?_⟩, ?_⟩
    · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      simp_rw [hneg]
      rw [hlint]
      exact measure_lt_top μC F
    · simp_rw [hneg]; exact hint_eq
  obtain ⟨hexp₁, hq₁_eq⟩ := hcom hs₁_ft Set.inter_subset_right
  obtain ⟨hexp₂, hq₂_eq⟩ := hcom hs₂_ft Set.sdiff_subset
  let p := μA.real s₁
  let q := μC.real s₁
  let q' := μC.real s₂
  have hdisj : Disjoint s₁ s₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1
  have hunion : s₁ ∪ s₂ = s₀ := by
    ext ω; by_cases h : ω ∈ E <;> simp [s₁, s₂, h]
  have hs₀_meas : μA s₀ = 1 := by
    have hcompl : s₀ᶜ = {ω | T ω = ⊤} := by
      ext ω; simp [s₀, lt_top_iff_ne_top]
    rw [← compl_compl s₀, measure_compl hs₀_m.compl (measure_ne_top μA _), hcompl, hT_fin,
      measure_univ, tsub_zero]
  have hp_add : p + μA.real s₂ = 1 := by
    change μA.real s₁ + μA.real s₂ = 1
    rw [← measureReal_union hdisj hs₂_m, hunion, measureReal_def, hs₀_meas, ENNReal.toReal_one]
  have hp_nn : 0 ≤ p := measureReal_nonneg
  have h1p_eq : μA.real s₂ = 1 - p := by linarith
  have h1p_pos : 0 < 1 - p := by linarith
  have hq'_pos : 0 < q' := by
    by_contra hq'0
    have hq'_eq0 : q' = 0 := le_antisymm (not_lt.mp hq'0) measureReal_nonneg
    have hzero : μC s₂ = 0 := by
      have := (ENNReal.toReal_eq_zero_iff (μC s₂)).mp (by simpa [q', measureReal_def] using hq'_eq0)
      exact this.resolve_right (measure_ne_top μC s₂)
    have hlint0 := setLIntegral_stoppedValue_exp_globalLLR_eq_measure prob S hR hA hC hT hs₂_ft
      Set.sdiff_subset
    rw [hzero] at hlint0
    have hae0 : ∀ᵐ ω ∂(μA.restrict s₂),
        ENNReal.ofReal (Real.exp (stoppedValue (globalLLR prob S R C A) T ω)) = 0 := by
      refine (lintegral_eq_zero_iff' ?_).mp hlint0
      have hm : AEMeasurable (fun ω ↦ Real.exp (-L ω)) (μA.restrict s₂) :=
        Real.continuous_exp.measurable.comp_aemeasurable hL_int.aemeasurable.neg.restrict
      simpa only [Function.comp_def, hneg] using ENNReal.measurable_ofReal.comp_aemeasurable hm
    have hmu0 : μA s₂ = 0 := by
      have : ∀ᵐ ω ∂(μA.restrict s₂), False := hae0.mono fun ω hω ↦
        (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hω
      rw [ae_iff] at this
      simpa [Measure.restrict_apply_univ] using this
    have : μA.real s₂ = 0 := by simp [measureReal_def, hmu0]
    linarith
  have hq_sum : q + q' ≤ 1 := by
    change μC.real s₁ + μC.real s₂ ≤ 1
    rw [← measureReal_union hdisj hs₂_m, hunion]
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq (by simp)
  have hint_s₂ : (1 - p) * Real.log ((1 - p) / q') ≤ ∫ ω in s₂, L ω ∂μA := by
    have hpt : ∀ ω, Real.log ((1 - p) / q') + 1 - ((1 - p) / q') * Real.exp (-L ω) ≤ L ω :=
      fun ω ↦ by
        have h := Real.log_le_sub_one_of_pos
          (mul_pos (div_pos h1p_pos hq'_pos) (Real.exp_pos (-L ω)))
        rw [Real.log_mul (div_pos h1p_pos hq'_pos).ne' (Real.exp_pos (-L ω)).ne', Real.log_exp] at h
        linarith
    have hmono := integral_mono ((integrableOn_const (hs := measure_ne_top μA s₂)).sub
      (hexp₂.const_mul ((1 - p) / q'))) hL_int.integrableOn hpt
    dsimp only [Pi.sub_apply] at hmono
    rw [integral_sub (integrableOn_const (hs := measure_ne_top μA s₂))
        (hexp₂.const_mul ((1 - p) / q')),
      setIntegral_const, smul_eq_mul, h1p_eq, integral_const_mul, hq₂_eq] at hmono
    have hsimp : (1 - p) * (Real.log ((1 - p) / q') + 1) - (1 - p) / q' * q' =
        (1 - p) * Real.log ((1 - p) / q') := by
      field_simp [hq'_pos.ne']; ring
    linarith
  have hint_s₁ : p * Real.log (p / (1 - q')) ≤ ∫ ω in s₁, L ω ∂μA := by
    rcases hp_nn.eq_or_lt with hp0 | hp_pos
    · have hs₁_0 : μA s₁ = 0 := by
        have h0 := (ENNReal.toReal_eq_zero_iff (μA s₁)).mp
          (by simpa [p, measureReal_def] using hp0.symm)
        exact h0.resolve_right (measure_ne_top μA s₁)
      rw [← hp0, zero_mul, Measure.restrict_eq_zero.mpr hs₁_0, integral_zero_measure]
    · have hq_pos : 0 < q := by
        by_contra hq0
        have hq_eq0 : q = 0 := le_antisymm (not_lt.mp hq0) measureReal_nonneg
        have hzero : μC s₁ = 0 := by
          have h0 := (ENNReal.toReal_eq_zero_iff (μC s₁)).mp
            (by simpa [q, measureReal_def] using hq_eq0)
          exact h0.resolve_right (measure_ne_top μC s₁)
        have hlint0 := setLIntegral_stoppedValue_exp_globalLLR_eq_measure prob S hR hA hC hT hs₁_ft
          Set.inter_subset_right
        rw [hzero] at hlint0
        have hae0 : ∀ᵐ ω ∂(μA.restrict s₁),
            ENNReal.ofReal (Real.exp (stoppedValue (globalLLR prob S R C A) T ω)) = 0 := by
          refine (lintegral_eq_zero_iff' ?_).mp hlint0
          have hm : AEMeasurable (fun ω ↦ Real.exp (-L ω)) (μA.restrict s₁) :=
            Real.continuous_exp.measurable.comp_aemeasurable hL_int.aemeasurable.neg.restrict
          simpa only [Function.comp_def, hneg] using ENNReal.measurable_ofReal.comp_aemeasurable hm
        have hmu0 : μA s₁ = 0 := by
          have : ∀ᵐ ω ∂(μA.restrict s₁), False := hae0.mono fun ω hω ↦
            (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hω
          rw [ae_iff] at this
          simpa [Measure.restrict_apply_univ] using this
        have : p = 0 := by simp [p, measureReal_def, hmu0]
        linarith
      have h1q'_pos : 0 < 1 - q' := by linarith
      have hpt : ∀ ω, Real.log (p / q) + 1 - (p / q) * Real.exp (-L ω) ≤ L ω := fun ω ↦ by
        have h := Real.log_le_sub_one_of_pos (mul_pos (div_pos hp_pos hq_pos) (Real.exp_pos (-L ω)))
        rw [Real.log_mul (div_pos hp_pos hq_pos).ne' (Real.exp_pos (-L ω)).ne', Real.log_exp] at h
        linarith
      have hmono := integral_mono ((integrableOn_const (hs := measure_ne_top μA s₁)).sub
        (hexp₁.const_mul (p / q))) hL_int.integrableOn hpt
      dsimp only [Pi.sub_apply] at hmono
      rw [integral_sub (integrableOn_const (hs := measure_ne_top μA s₁))
          (hexp₁.const_mul (p / q)),
        setIntegral_const, smul_eq_mul, integral_const_mul, hq₁_eq] at hmono
      have hsimp : p * (Real.log (p / q) + 1) - p / q * q = p * Real.log (p / q) := by
        field_simp [hq_pos.ne']; ring
      have hlog_mono : p * Real.log (p / (1 - q')) ≤ p * Real.log (p / q) :=
        mul_le_mul_of_nonneg_left
          (Real.log_le_log (div_pos hp_pos h1q'_pos)
            (div_le_div_of_nonneg_left hp_pos.le hq_pos (by linarith))) hp_pos.le
      linarith
  have hint_total : ∫ ω, L ω ∂μA = ∫ ω in s₁, L ω ∂μA + ∫ ω in s₂, L ω ∂μA := by
    have hae : (s₀ : Set Ω) =ᵐ[μA] Set.univ := by
      rw [ae_eq_univ]
      have hcompl : s₀ᶜ = {ω | T ω = ⊤} := by ext ω; simp [s₀, lt_top_iff_ne_top]
      rw [hcompl]; exact hT_fin
    rw [← setIntegral_univ, ← setIntegral_congr_set hae, ← hunion,
      setIntegral_union hdisj hs₂_m hL_int.integrableOn hL_int.integrableOn]
  have hbin : binKL p q' ≤ ∫ ω, L ω ∂μA := by
    rw [binKL_def, hint_total]; exact add_le_add hint_s₁ hint_s₂
  exact (binKL_antitone hp_nn hPA hq'_pos hPC hαβ).trans hbin

/-- **Binary data-processing inequality on `ℱ_T^R`**: for any `ℱ_T^R`-measurable event `E` with
`P_A(E ∩ {T < ⊤}) ≤ α` and `P_C({T < ⊤} \ E) ≤ β` (`0 < α`, `0 < β`, `α + β < 1`), if
`P_A(T = ⊤) = 0`, then `\phi(\alpha, \beta) \le \mathbb{E}_A[\Lambda_{A, C}^R(T)]` in `EReal`
(`extendedIntegral`). -/
theorem binary_dpi_stoppedValue_globalLLR (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A C : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) (hC : C ∈ prob.admissibleSets)
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime (samplingFiltration prob S R hR) T)
    (hT_fin : (S.meas A) {ω | T ω = ⊤} = 0)
    {E : Set Ω} (hE : MeasurableSet[hT.measurableSpace] E) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (hPA : (S.meas A).real (E ∩ {ω | T ω < ⊤}) ≤ α)
    (hPC : (S.meas C).real ({ω | T ω < ⊤} \ E) ≤ β) :
    (binKL α β : EReal) ≤
      extendedIntegral (S.meas A) (stoppedValue (globalLLR prob S R A C) T) := by
  by_cases hL_int : Integrable (stoppedValue (globalLLR prob S R A C) T) (S.meas A)
  · rw [extendedIntegral_eq_coe_of_integrable hL_int, EReal.coe_le_coe_iff]
    exact binary_dpi_stoppedValue_globalLLR_of_integrable prob S hR hA hC hT hT_fin hL_int
      hE hα hβ hαβ hPA hPC
  · have hm : AEStronglyMeasurable (stoppedValue (globalLLR prob S R A C) T) (S.meas A) :=
      (measurable_stoppedValue_globalLLR prob S hR A C hT).aestronglyMeasurable
    have hneg :
        ∫⁻ ω, ENNReal.ofReal (-stoppedValue (globalLLR prob S R A C) T ω) ∂(S.meas A) < ⊤ :=
      (lintegral_ofReal_neg_stoppedValue_globalLLR_le_one prob S hR hA C hT hT_fin).trans_lt
        ENNReal.one_lt_top
    rw [extendedIntegral_eq_top_of_not_integrable hm hneg hL_int]
    exact le_top

/-- **Appendix C Lemma C.1 (`\label{info_ineq}`, case `C \ A ≠ ∅`)**: whenever `C \ A` is nonempty
(no assumption on `A \ C`) and `P_A(T = ⊤) = 0`,
`\phi(\alpha, \beta) \le \mathbb{E}_A[\Lambda_{A, C}^R(T)]` in `EReal` (`extendedIntegral`). -/
theorem lemma_C1_ssubset (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A C : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) (hC : C ∈ prob.admissibleSets)
    (hCA : (C \ A).Nonempty) {T : Ω → WithTop ℕ}
    (hT : IsStoppingTime (samplingFiltration prob S R hR) T)
    (hT_fin : (S.meas A) {ω | T ω = ⊤} = 0)
    {Δ : ℕ → Ω → Finset (Fin prob.M)} (hΔ : IsDecisionRule prob S R Δ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (herr : SatisfiesErrorConstraints prob S T Δ α β) :
    (binKL α β : EReal) ≤
      extendedIntegral (S.meas A) (stoppedValue (globalLLR prob S R A C) T) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have : IsProbabilityMeasure (S.meas C) := S.isProb C hC
  obtain ⟨j₀, hj₀⟩ := hCA
  obtain ⟨hj₀C, hj₀A⟩ := Finset.mem_sdiff.mp hj₀
  let E : Set Ω := {ω | T ω < ⊤ ∧ j₀ ∈ stoppedValue Δ T ω}
  have hE : MeasurableSet[hT.measurableSpace] E :=
    measurableSet_stoppedValue_decision prob S hR hT hΔ (fun B ↦ j₀ ∈ B)
  have hPA : (S.meas A).real (E ∩ {ω | T ω < ⊤}) ≤ α := by
    refine (measureReal_mono ?_).trans (herr A hA).1
    rintro ω ⟨⟨hlt, hjΔ⟩, _⟩
    exact ⟨hlt, ⟨j₀, Finset.mem_sdiff.mpr ⟨hjΔ, hj₀A⟩⟩⟩
  have hPC : (S.meas C).real ({ω | T ω < ⊤} \ E) ≤ β := by
    refine (measureReal_mono ?_).trans (herr C hC).2
    rintro ω ⟨hlt, hnE⟩
    refine ⟨hlt, ⟨j₀, Finset.mem_sdiff.mpr ⟨hj₀C, fun hjΔ ↦ hnE ⟨hlt, hjΔ⟩⟩⟩⟩
  exact binary_dpi_stoppedValue_globalLLR prob S hR hA hC hT hT_fin hE hα hβ hαβ hPA hPC

/-- **Appendix C Lemma C.1 (`\label{info_ineq}`, case `A \ C ≠ ∅`)**: whenever `A \ C` is nonempty
(no assumption on `C \ A`) and `P_A(T = ⊤) = 0`,
`\phi(\beta, \alpha) \le \mathbb{E}_A[\Lambda_{A, C}^R(T)]` in `EReal` (`extendedIntegral`). -/
theorem lemma_C1_ssupset (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A C : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) (hC : C ∈ prob.admissibleSets)
    (hAC : (A \ C).Nonempty) {T : Ω → WithTop ℕ}
    (hT : IsStoppingTime (samplingFiltration prob S R hR) T)
    (hT_fin : (S.meas A) {ω | T ω = ⊤} = 0)
    {Δ : ℕ → Ω → Finset (Fin prob.M)} (hΔ : IsDecisionRule prob S R Δ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (herr : SatisfiesErrorConstraints prob S T Δ α β) :
    (binKL β α : EReal) ≤
      extendedIntegral (S.meas A) (stoppedValue (globalLLR prob S R A C) T) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have : IsProbabilityMeasure (S.meas C) := S.isProb C hC
  obtain ⟨i₀, hi₀⟩ := hAC
  obtain ⟨hi₀A, hi₀C⟩ := Finset.mem_sdiff.mp hi₀
  let E : Set Ω := {ω | T ω < ⊤ ∧ i₀ ∉ stoppedValue Δ T ω}
  have hE : MeasurableSet[hT.measurableSpace] E :=
    measurableSet_stoppedValue_decision prob S hR hT hΔ (fun B ↦ i₀ ∉ B)
  have hPA : (S.meas A).real (E ∩ {ω | T ω < ⊤}) ≤ β := by
    refine (measureReal_mono ?_).trans (herr A hA).2
    rintro ω ⟨⟨hlt, hiΔ⟩, _⟩
    exact ⟨hlt, ⟨i₀, Finset.mem_sdiff.mpr ⟨hi₀A, hiΔ⟩⟩⟩
  have hPC : (S.meas C).real ({ω | T ω < ⊤} \ E) ≤ α := by
    refine (measureReal_mono ?_).trans (herr C hC).1
    rintro ω ⟨hlt, hnE⟩
    refine ⟨hlt, ⟨i₀, Finset.mem_sdiff.mpr ⟨by_contra fun hiΔ ↦ hnE ⟨hlt, hiΔ⟩, hi₀C⟩⟩⟩
  exact binary_dpi_stoppedValue_globalLLR prob S hR hA hC hT hT_fin hE hβ hα
    (by linarith) hPA hPC

/-- **Appendix C Lemma C.1 (`\label{info_ineq}`, repaired incomparable case)**: when both `C \ A`
and `A \ C` are nonempty and `P_A(T = ⊤) = 0`, `\max\{\phi(\alpha, \beta), \phi(\beta, \alpha)\}
\le \mathbb{E}_A[\Lambda_{A, C}^R(T)]` in `EReal` (`extendedIntegral`). -/
theorem lemma_C1_incomparable (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A C : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) (hC : C ∈ prob.admissibleSets)
    (hCA : (C \ A).Nonempty) (hAC : (A \ C).Nonempty) {T : Ω → WithTop ℕ}
    (hT : IsStoppingTime (samplingFiltration prob S R hR) T)
    (hT_fin : (S.meas A) {ω | T ω = ⊤} = 0)
    {Δ : ℕ → Ω → Finset (Fin prob.M)} (hΔ : IsDecisionRule prob S R Δ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (herr : SatisfiesErrorConstraints prob S T Δ α β) :
    (max (binKL α β) (binKL β α) : EReal) ≤
      extendedIntegral (S.meas A) (stoppedValue (globalLLR prob S R A C) T) :=
  max_le (lemma_C1_ssubset prob S hR hA hC hCA hT hT_fin hΔ hα hβ hαβ herr)
    (lemma_C1_ssupset prob S hR hA hC hAC hT hT_fin hΔ hα hβ hαβ herr)

private lemma sdiff_nonempty_of_ne_of_card_eq {M : ℕ} {B D : Finset (Fin M)}
    (hne : B ≠ D) (hcard : B.card = D.card) : (B \ D).Nonempty ∧ (D \ B).Nonempty := by
  refine ⟨?_, ?_⟩
  · by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    exact hne (Finset.eq_of_subset_of_card_le h hcard.ge)
  · by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    exact hne (Finset.eq_of_subset_of_card_le h hcard.le).symm

/-- **Appendix C Lemma C.1 (`\label{info_ineq}`, fixed-cardinality case `l = u`)**: when `l = u`,
`C ≠ A`, and `P_A(T = ⊤) = 0`, `\phi(\alpha \wedge \beta) \le \mathbb{E}_A[\Lambda_{A, C}^R(T)]`
in `EReal` (`extendedIntegral`). -/
theorem lemma_C1_eq_lu (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (hlu : prob.l = prob.u) {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A C : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) (hC : C ∈ prob.admissibleSets)
    (hCA : C ≠ A) {T : Ω → WithTop ℕ}
    (hT : IsStoppingTime (samplingFiltration prob S R hR) T)
    (hT_fin : (S.meas A) {ω | T ω = ⊤} = 0)
    {Δ : ℕ → Ω → Finset (Fin prob.M)} (hΔ : IsDecisionRule prob S R Δ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (herr : SatisfiesErrorConstraints prob S T Δ α β) :
    (binKLSym (min α β) : EReal) ≤
      extendedIntegral (S.meas A) (stoppedValue (globalLLR prob S R A C) T) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have : IsProbabilityMeasure (S.meas C) := S.isProb C hC
  have hAcard : A.card = prob.l := le_antisymm (hlu ▸ hA.2) hA.1
  have hCcard : C.card = prob.l := le_antisymm (hlu ▸ hC.2) hC.1
  let E : Set Ω := {ω | T ω < ⊤ ∧ stoppedValue Δ T ω ≠ A}
  have hE : MeasurableSet[hT.measurableSpace] E :=
    measurableSet_stoppedValue_decision prob S hR hT hΔ (fun B ↦ B ≠ A)
  have hΔcard : ∀ ω, (stoppedValue Δ T ω).card = prob.l := fun ω ↦ by
    have hm := hΔ.2 (T ω).untopA ω
    exact le_antisymm (hlu ▸ hm.2) hm.1
  have hPA : (S.meas A).real (E ∩ {ω | T ω < ⊤}) ≤ min α β := by
    refine le_min ((measureReal_mono ?_).trans (herr A hA).1)
      ((measureReal_mono ?_).trans (herr A hA).2)
    · rintro ω ⟨⟨hlt, hne⟩, _⟩
      exact ⟨hlt, (sdiff_nonempty_of_ne_of_card_eq hne ((hΔcard ω).trans hAcard.symm)).1⟩
    · rintro ω ⟨⟨hlt, hne⟩, _⟩
      exact ⟨hlt, (sdiff_nonempty_of_ne_of_card_eq hne ((hΔcard ω).trans hAcard.symm)).2⟩
  have hPC : (S.meas C).real ({ω | T ω < ⊤} \ E) ≤ min α β := by
    refine le_min ((measureReal_mono ?_).trans (herr C hC).1)
      ((measureReal_mono ?_).trans (herr C hC).2)
    · rintro ω ⟨hlt, hnE⟩
      have heq : stoppedValue Δ T ω = A := by_contra fun hne ↦ hnE ⟨hlt, hne⟩
      change T ω < ⊤ ∧ (stoppedValue Δ T ω \ C).Nonempty
      rw [heq]
      exact ⟨hlt, (sdiff_nonempty_of_ne_of_card_eq hCA.symm (hAcard.trans hCcard.symm)).1⟩
    · rintro ω ⟨hlt, hnE⟩
      have heq : stoppedValue Δ T ω = A := by_contra fun hne ↦ hnE ⟨hlt, hne⟩
      change T ω < ⊤ ∧ (C \ stoppedValue Δ T ω).Nonempty
      rw [heq]
      exact ⟨hlt, (sdiff_nonempty_of_ne_of_card_eq hCA.symm (hAcard.trans hCcard.symm)).2⟩
  rw [binKLSym_def]
  exact binary_dpi_stoppedValue_globalLLR prob S hR hA hC hT hT_fin hE
    (lt_min hα hβ) (lt_min hα hβ) (by linarith [min_le_left α β, min_le_right α β]) hPA hPC

end LemmaC1

/-! ### Appendix C Lemma C.2 -/

section LemmaC2

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

private lemma meas_top_eq_zero_of_lintegral_lt_top (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (_hA : A ∈ prob.admissibleSets) {T : Ω → WithTop ℕ}
    (hT : IsStoppingTime (samplingFiltration prob S R hR) T)
    (hT_fin : ∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A) < ⊤) :
    (S.meas A) {ω | T ω = ⊤} = 0 := by
  by_contra hne
  have hm : MeasurableSet {ω | T ω = ⊤} := by
    have heq : {ω | T ω = ⊤} = {ω | T ω < ⊤}ᶜ := by ext ω; simp [lt_top_iff_ne_top]
    rw [heq]
    exact (hT.measurableSpace_le _ (measurableSet_lt_top_stoppingTime prob S hR hT)).compl
  have hle : ⊤ ≤ ∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A) := calc
    ⊤ = ⊤ * (S.meas A) {ω | T ω = ⊤} := (ENNReal.top_mul hne).symm
    _ = ∫⁻ _ω in {ω | T ω = ⊤}, (⊤ : ℝ≥0∞) ∂(S.meas A) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ ω in {ω | T ω = ⊤}, ENat.toENNReal (T ω) ∂(S.meas A) :=
        setLIntegral_mono' hm fun ω hω ↦ by
          have hTω : T ω = (⊤ : ℕ∞) := Set.mem_ofPred_eq.mp hω
          rw [hTω, ENat.toENNReal_top]
    _ ≤ ∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A) := setLIntegral_le_lintegral _ _
  exact hT_fin.not_ge hle

/-- **Appendix C Lemma C.2(i)**: when `|A| < u` and `E_A[T] < ∞`,
`\phi(\alpha, \beta) \le J_j \, \mathbb{E}_A[N_j^R(T)]` for every `j ∉ A`. -/
theorem lemma_C2_i (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) (hAu : A.card < prob.u)
    {T : Ω → WithTop ℕ} (hT : IsStoppingRule prob S R hR T)
    {Δ : ℕ → Ω → Finset (Fin prob.M)} (hΔ : IsDecisionRule prob S R Δ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (herr : SatisfiesErrorConstraints prob S T Δ α β)
    (hT_fin : ∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A) < ⊤) :
    ∀ j ∉ A, binKL α β ≤
      prob.nullKL j * (∫⁻ ω, stoppedSampleCount R j T ω ∂(S.meas A)).toReal := by
  intro j hj
  let C := insert j A
  have hC : C ∈ prob.admissibleSets := by
    rw [AnomalyProblem.mem_admissibleSets_iff, Finset.card_insert_of_notMem hj]
    exact ⟨hA.1.trans (Nat.le_succ _), hAu⟩
  have h1 : A \ C = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_insert j A)
  have h2 : C \ A = {j} := by
    ext x; simp only [C, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx, hnx⟩ ↦ hx.resolve_right hnx, fun hx ↦ ⟨Or.inl hx, hx ▸ hj⟩⟩
  have hCA : (C \ A).Nonempty := by rw [h2]; exact Finset.singleton_nonempty j
  have hT0 := meas_top_eq_zero_of_lintegral_lt_top prob S hR hA hT.1 hT_fin
  have hL_int := integrable_stoppedValue_globalLLR prob S hR hA C hT.1 hT_fin.ne
  have hC1 := lemma_C1_ssubset prob S hR hA hC hCA hT.1 hT0 hΔ hα hβ hαβ herr
  rw [extendedIntegral_eq_coe_of_integrable hL_int, EReal.coe_le_coe_iff,
    integral_stoppedValue_globalLLR_eq prob S hR hA C hT.1 hT_fin.ne, h1, h2] at hC1
  simpa using hC1

/-- **Appendix C Lemma C.2(ii)**: when `l < |A|` and `E_A[T] < ∞`,
`\phi(\beta, \alpha) \le I_i \, \mathbb{E}_A[N_i^R(T)]` for every `i ∈ A`. -/
theorem lemma_C2_ii (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) (hlA : prob.l < A.card)
    {T : Ω → WithTop ℕ} (hT : IsStoppingRule prob S R hR T)
    {Δ : ℕ → Ω → Finset (Fin prob.M)} (hΔ : IsDecisionRule prob S R Δ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (herr : SatisfiesErrorConstraints prob S T Δ α β)
    (hT_fin : ∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A) < ⊤) :
    ∀ i ∈ A, binKL β α ≤
      prob.anomKL i * (∫⁻ ω, stoppedSampleCount R i T ω ∂(S.meas A)).toReal := by
  intro i hi
  let C := A.erase i
  have hC : C ∈ prob.admissibleSets := by
    rw [AnomalyProblem.mem_admissibleSets_iff, Finset.card_erase_of_mem hi]
    exact ⟨Nat.le_sub_one_of_lt hlA, (Nat.sub_le _ _).trans hA.2⟩
  have h1 : A \ C = {i} := by
    ext x; simp only [C, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton, not_and]
    exact ⟨fun ⟨hx, hne⟩ ↦ by_contra fun h ↦ hne h hx, fun hx ↦ ⟨hx ▸ hi, fun h _ ↦ h hx⟩⟩
  have h2 : C \ A = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr (Finset.erase_subset i A)
  have hAC : (A \ C).Nonempty := by rw [h1]; exact Finset.singleton_nonempty i
  have hT0 := meas_top_eq_zero_of_lintegral_lt_top prob S hR hA hT.1 hT_fin
  have hL_int := integrable_stoppedValue_globalLLR prob S hR hA C hT.1 hT_fin.ne
  have hC1 := lemma_C1_ssupset prob S hR hA hC hAC hT.1 hT0 hΔ hα hβ hαβ herr
  rw [extendedIntegral_eq_coe_of_integrable hL_int, EReal.coe_le_coe_iff,
    integral_stoppedValue_globalLLR_eq prob S hR hA C hT.1 hT_fin.ne, h1, h2] at hC1
  simpa using hC1

private lemma swap_single_admissible (prob : AnomalyProblem 𝕊) {A : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) {i j : Fin prob.M} (hi : i ∈ A) (hj : j ∉ A) :
    insert j (A.erase i) ∈ prob.admissibleSets ∧
      A \ insert j (A.erase i) = {i} ∧
      insert j (A.erase i) \ A = {j} := by
  have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
  have hj_er : j ∉ A.erase i := fun h ↦ hj (Finset.mem_of_mem_erase h)
  have hcard : (insert j (A.erase i)).card = A.card := by
    rw [Finset.card_insert_of_notMem hj_er, Finset.card_erase_of_mem hi,
      Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i, hi⟩)]
  refine ⟨⟨hcard.symm ▸ hA.1, hcard.symm ▸ hA.2⟩, ?_, ?_⟩
  · ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    refine ⟨fun ⟨hx, hnx⟩ ↦ by_contra fun hxi ↦ hnx (Or.inr ⟨hxi, hx⟩), fun hxi ↦ ?_⟩
    subst hxi; exact ⟨hi, by simp [hij]⟩
  · ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    refine ⟨fun ⟨hx, hnx⟩ ↦ hx.elim id fun h ↦ absurd h.2 hnx, fun hxj ↦ ?_⟩
    subst hxj; exact ⟨Or.inl rfl, hj⟩

/-- **Appendix C Lemma C.2(iii)** (`l = u` exact paper bound): when `l = u` and `E_A[T] < ∞`,
`\phi(\alpha \wedge \beta) \le I_i \mathbb{E}_A[N_i^R(T)] + J_j \mathbb{E}_A[N_j^R(T)]`
for all `i ∈ A` and `j ∉ A`. -/
theorem lemma_C2_iii_eq (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (hlu : prob.l = prob.u) {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
    {T : Ω → WithTop ℕ} (hT : IsStoppingRule prob S R hR T)
    {Δ : ℕ → Ω → Finset (Fin prob.M)} (hΔ : IsDecisionRule prob S R Δ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (herr : SatisfiesErrorConstraints prob S T Δ α β)
    (hT_fin : ∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A) < ⊤) :
    ∀ i ∈ A, ∀ j ∉ A, binKLSym (min α β) ≤
      prob.anomKL i * (∫⁻ ω, stoppedSampleCount R i T ω ∂(S.meas A)).toReal +
      prob.nullKL j * (∫⁻ ω, stoppedSampleCount R j T ω ∂(S.meas A)).toReal := by
  intro i hi j hj
  let C := insert j (A.erase i)
  obtain ⟨hC, h1, h2⟩ := swap_single_admissible prob hA hi hj
  have hne : C ≠ A := fun h ↦ hj (h ▸ Finset.mem_insert_self j (A.erase i))
  have hT0 := meas_top_eq_zero_of_lintegral_lt_top prob S hR hA hT.1 hT_fin
  have hL_int := integrable_stoppedValue_globalLLR prob S hR hA C hT.1 hT_fin.ne
  have hC1 := lemma_C1_eq_lu prob S hlu hR hA hC hne hT.1 hT0 hΔ hα hβ hαβ herr
  rw [extendedIntegral_eq_coe_of_integrable hL_int, EReal.coe_le_coe_iff,
    integral_stoppedValue_globalLLR_eq prob S hR hA C hT.1 hT_fin.ne, h1, h2] at hC1
  simpa using hC1

/-- **Appendix C Lemma C.2(iii) (sharp repaired bound for general `l ≤ u`)**: for any admissible
`A` and `E_A[T] < ∞`, `\max\{\phi(\alpha, \beta), \phi(\beta, \alpha)\} \le
I_i \mathbb{E}_A[N_i^R(T)] + J_j \mathbb{E}_A[N_j^R(T)]` for all `i ∈ A` and `j ∉ A`. -/
theorem lemma_C2_iii_sharp (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
    {T : Ω → WithTop ℕ} (hT : IsStoppingRule prob S R hR T)
    {Δ : ℕ → Ω → Finset (Fin prob.M)} (hΔ : IsDecisionRule prob S R Δ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (herr : SatisfiesErrorConstraints prob S T Δ α β)
    (hT_fin : ∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A) < ⊤) :
    ∀ i ∈ A, ∀ j ∉ A, max (binKL α β) (binKL β α) ≤
      prob.anomKL i * (∫⁻ ω, stoppedSampleCount R i T ω ∂(S.meas A)).toReal +
      prob.nullKL j * (∫⁻ ω, stoppedSampleCount R j T ω ∂(S.meas A)).toReal := by
  intro i hi j hj
  let C := insert j (A.erase i)
  obtain ⟨hC, h1, h2⟩ := swap_single_admissible prob hA hi hj
  have hCA : (C \ A).Nonempty := by rw [h2]; exact Finset.singleton_nonempty j
  have hAC : (A \ C).Nonempty := by rw [h1]; exact Finset.singleton_nonempty i
  have hT0 := meas_top_eq_zero_of_lintegral_lt_top prob S hR hA hT.1 hT_fin
  have hL_int := integrable_stoppedValue_globalLLR prob S hR hA C hT.1 hT_fin.ne
  have hC1 := lemma_C1_incomparable prob S hR hA hC hCA hAC hT.1 hT0 hΔ hα hβ hαβ herr
  rw [extendedIntegral_eq_coe_of_integrable hL_int,
    integral_stoppedValue_globalLLR_eq prob S hR hA C hT.1 hT_fin.ne, h1, h2] at hC1
  refine max_le ?_ ?_
  · simpa using EReal.coe_le_coe_iff.mp ((le_max_left _ _).trans hC1)
  · simpa using EReal.coe_le_coe_iff.mp ((le_max_right _ _).trans hC1)

end LemmaC2

end Papers.arxiv_2111_09989
