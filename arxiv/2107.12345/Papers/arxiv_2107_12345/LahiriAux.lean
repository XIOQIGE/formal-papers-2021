module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goutam Haldar, "Uniqueness of Meromorphic
   functions concerning k-th derivatives and difference operators", arXiv:2107.12345,
   https://arxiv.org/abs/2107.12345. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12345.RationalTranscendental

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.Meromorphic.WeierstrassFactorization
import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.LogDeriv
import PaperLib.Analysis.Nevanlinna.Milloux
import PaperLib.Analysis.Nevanlinna.Schwarzian
import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Complex.ValueDistribution.SecondMainTheorem
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Lahiri's Auxiliary Function, Counting Estimates, and Counterexample Analysis

Properties of Lahiri's auxiliary function `lahiriAux` ($H$) from Section 2 and Section 3 of
`arXiv:2107.12345v1`:

1. Logarithmic-derivative representation
   `lahiriAuxTerm F =ᶠ[𝓝[≠] z] logDeriv (deriv (fun w ↦ (F w - 1)⁻¹))` and Möbius integration of
   `lahiriAux F G =ᶠ[codiscrete ℂ] 0` (`exists_mobius_of_lahiriAux_eventuallyEq_zero`).
2. Small-error bound on `proximity (lahiriAux F G) ⊤` (`isSmallError_proximity_lahiriAux`).
3. Local Laurent analysis of `lahiriAuxTerm F` at `1`-points and poles, giving:
   - Common simple `1`-points of `F` and `G` are zeros of `lahiriAux F G`
     (`commonSimpleOneDivisor_le_valueDivisor_lahiriAux_zero`), proving the common-simple-one
     bounds (`commonSimpleOneCounting_le_logCounting_lahiriAux`,
     `simpleValueCounting_one_eq_and_le_logCounting_lahiriAux`).
   - Simple-pole bound for `lahiriAux F G` under `(1, 0)` and `(∞, 0)` sharing
     (`valueDivisor_lahiriAux_top_le`, `logCounting_lahiriAux_le_reducedGe`,
     `logCounting_lahiriAux_le`).
4. Explicit closed-form counterexample (`lemma211CounterexampleF`, `lemma211CounterexampleG`),
   standing-hypothesis non-vacuity witness (`lemma211Counterexample_hypotheses`), disproof of the
   unrepaired self-error bound (`not_commonSimpleOneCounting_le_logCounting_lahiriAux_self`,
   `not_forall_commonSimpleOneCounting_le_logCounting_lahiriAux_self`), and sharp repaired bound
   (`commonSimpleOneCounting_le_logCounting_lahiriAux_repaired`).

## Main declarations

* `Papers.arxiv_2107_12345.exists_mobius_of_lahiriAux_eventuallyEq_zero`
* `Papers.arxiv_2107_12345.simpleValueCounting_one_eq_and_le_logCounting_lahiriAux`
* `Papers.arxiv_2107_12345.logCounting_lahiriAux_le`
* `Papers.arxiv_2107_12345.commonSimpleOneCounting_le_logCounting_lahiriAux`
* `Papers.arxiv_2107_12345.not_commonSimpleOneCounting_le_logCounting_lahiriAux_self`
* `Papers.arxiv_2107_12345.commonSimpleOneCounting_le_logCounting_lahiriAux_repaired`

## Source correspondence

* `main.tex` (`arXiv:2107.12345v1`):
  - Lemma 2.1 (`main.tex:197-199`):
    `simpleValueCounting_one_eq_and_le_logCounting_lahiriAux`
  - Lemma 2.3 (`main.tex:203-205`):
    `logCounting_lahiriAux_le`, `logCounting_lahiriAux_le_reducedGe`
  - Lemma 2.6 (`main.tex:210-211`):
    `commonSimpleOneCounting_le_logCounting_lahiriAux`,
    `commonSimpleOneCounting_symm_le_logCounting_lahiriAux`
  - Lemma 2.11 (`main.tex:227-229`):
    `lemma211CounterexampleF`, `lemma211CounterexampleG`, `lemma211Counterexample_hypotheses`,
    `not_commonSimpleOneCounting_le_logCounting_lahiriAux_self`,
    `not_forall_commonSimpleOneCounting_le_logCounting_lahiriAux_self`,
    `commonSimpleOneCounting_le_logCounting_lahiriAux_repaired`
  - Equation (3.6) (`main.tex:270`): `exists_mobius_of_lahiriAux_eventuallyEq_zero`
-/

public section

namespace Papers.arxiv_2107_12345

open Filter MeromorphicOn Metric Polynomial Real Set Topology ValueDistribution
open scoped ENNReal

/-! ### Section 1: Logarithmic-Derivative Representation and Möbius Integration -/

/-- Pointwise derivative of `w ↦ (F w - 1)⁻¹` where `F` is analytic and `F w ≠ 1`. -/
private lemma deriv_inv_sub_one_eq {F : ℂ → ℂ} {w : ℂ} (hFw : AnalyticAt ℂ F w)
    (hF1 : F w - 1 ≠ 0) :
    deriv (fun u ↦ (F u - 1)⁻¹) w = -deriv F w / (F w - 1) ^ 2 := by
  have hd : HasDerivAt (fun u ↦ (F u - 1)⁻¹) (-deriv F w / (F w - 1) ^ 2) w := by
    simpa using ((hFw.differentiableAt.hasDerivAt.sub_const (1 : ℂ)).fun_inv hF1)
  exact hd.deriv

/-- On every punctured neighborhood `𝓝[≠] z`, `lahiriAuxTerm F` agrees with
`logDeriv (deriv (fun w ↦ (F w - 1)⁻¹))` for any non-constant meromorphic `F`. -/
theorem lahiriAuxTerm_eventuallyEq_nhdsNE_logDeriv {F : ℂ → ℂ}
    (hF : IsNonConstantMeromorphic F) (z : ℂ) :
    lahiriAuxTerm F =ᶠ[𝓝[≠] z] logDeriv (deriv (fun w ↦ (F w - 1)⁻¹)) := by
  have hF1_nc : IsNonConstantMeromorphic (fun w ↦ F w - 1) := hF.sub_const 1
  have hF1_ne : ∀ᶠ w in 𝓝[≠] z, F w - 1 ≠ 0 := by
    rcases (hF1_nc.meromorphic z).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · exfalso
      have htop : meromorphicOrderAt (fun w ↦ F w - 1) z = ⊤ :=
        meromorphicOrderAt_eq_top_iff.mpr h0
      exact hF1_nc.meromorphicOrderAt_ne_top z htop
    · exact hne
  have hdF_ne : ∀ᶠ w in 𝓝[≠] z, deriv F w ≠ 0 := by
    rcases (hF.meromorphic.deriv z).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · exfalso
      have htop : meromorphicOrderAt (deriv F) z = ⊤ := meromorphicOrderAt_eq_top_iff.mpr h0
      have hd0 : deriv F =ᶠ[codiscrete ℂ] 0 :=
        (hF.meromorphic.deriv.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩
      exact hF.not_eventuallyEq_const
        (eventuallyEq_const_of_meromorphic_of_deriv_eventuallyEq_zero hF.meromorphic hd0)
    · exact hne
  filter_upwards [(hF.meromorphic z).eventually_analyticAt, hF1_ne, hdF_ne] with w hFw hF1w hdFw
  have hev : (fun u ↦ deriv (fun v ↦ (F v - 1)⁻¹) u) =ᶠ[𝓝 w]
      fun u ↦ -deriv F u / (F u - 1) ^ 2 := by
    have hcont : ContinuousAt (fun u ↦ F u - 1) w :=
      hFw.continuousAt.sub continuousAt_const
    filter_upwards [hFw.eventually_analyticAt, hcont.eventually_ne hF1w] with u hFu hF1u
    exact deriv_inv_sub_one_eq hFu hF1u
  have hd_u : deriv (fun u ↦ (F u - 1)⁻¹) w = -deriv F w / (F w - 1) ^ 2 := hev.self_of_nhds
  have hdd_u : deriv (deriv (fun u ↦ (F u - 1)⁻¹)) w =
      (-deriv (deriv F) w * (F w - 1) ^ 2 -
        (-deriv F w) * (2 * (F w - 1) * deriv F w)) / ((F w - 1) ^ 2) ^ 2 := by
    rw [hev.deriv_eq]
    have hd_num : HasDerivAt (fun u ↦ -deriv F u) (-deriv (deriv F) w) w :=
      hFw.deriv.differentiableAt.hasDerivAt.fun_neg
    have hd_den : HasDerivAt (fun u ↦ (F u - 1) ^ 2) (2 * (F w - 1) ^ (2 - 1) * deriv F w) w :=
      (hFw.differentiableAt.hasDerivAt.sub_const (1 : ℂ)).fun_pow 2
    rw [(hd_num.fun_div hd_den (pow_ne_zero 2 hF1w)).deriv]
    ring
  rw [lahiriAuxTerm_apply, logDeriv_apply, hd_u, hdd_u]
  field_simp [hF1w, hdFw]
  ring

/-- Codiscrete identity `lahiriAuxTerm F =ᶠ[codiscrete ℂ] logDeriv (deriv (fun z ↦ (F z - 1)⁻¹))`
for any non-constant meromorphic `F`. -/
theorem lahiriAuxTerm_eventuallyEq_logDeriv {F : ℂ → ℂ} (hF : IsNonConstantMeromorphic F) :
    lahiriAuxTerm F =ᶠ[codiscrete ℂ] logDeriv (deriv (fun z ↦ (F z - 1)⁻¹)) := by
  rw [EventuallyEq, Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE]
  exact lahiriAuxTerm_eventuallyEq_nhdsNE_logDeriv hF

/-- **Möbius integration of `lahiriAux F G =ᶠ[codiscrete ℂ] 0`**: if `F` and `G` are non-constant
meromorphic functions on `ℂ` with `lahiriAux F G =ᶠ[codiscrete ℂ] 0`, then there exist complex
constants `A, B, C, D` with `A * D - B * C ≠ 0` such that
`F =ᶠ[codiscrete ℂ] fun z ↦ (A * G z + B) / (C * G z + D)`. -/
theorem exists_mobius_of_lahiriAux_eventuallyEq_zero {F G : ℂ → ℂ}
    (hF : IsNonConstantMeromorphic F) (hG : IsNonConstantMeromorphic G)
    (hH : lahiriAux F G =ᶠ[codiscrete ℂ] 0) :
    ∃ A B C D : ℂ, A * D - B * C ≠ 0 ∧
      F =ᶠ[codiscrete ℂ] fun z ↦ (A * G z + B) / (C * G z + D) := by
  set uF : ℂ → ℂ := fun z ↦ (F z - 1)⁻¹
  set uG : ℂ → ℂ := fun z ↦ (G z - 1)⁻¹
  have huF : IsNonConstantMeromorphic uF := (hF.sub_const 1).inv
  have huG : IsNonConstantMeromorphic uG := (hG.sub_const 1).inv
  have hduF_nz : ¬ (deriv uF =ᶠ[codiscrete ℂ] 0) := fun hd ↦
    huF.not_eventuallyEq_const
      (eventuallyEq_const_of_meromorphic_of_deriv_eventuallyEq_zero huF.meromorphic hd)
  have hduG_nz : ¬ (deriv uG =ᶠ[codiscrete ℂ] 0) := fun hd ↦
    huG.not_eventuallyEq_const
      (eventuallyEq_const_of_meromorphic_of_deriv_eventuallyEq_zero huG.meromorphic hd)
  have hduF_ntop : ∀ z, meromorphicOrderAt (deriv uF) z ≠ ⊤ := fun z htop ↦
    hduF_nz ((huF.meromorphic.deriv.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp
      ⟨z, htop⟩)
  have hduG_ntop : ∀ z, meromorphicOrderAt (deriv uG) z ≠ ⊤ := fun z htop ↦
    hduG_nz ((huG.meromorphic.deriv.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp
      ⟨z, htop⟩)
  have hlog_eq : logDeriv (deriv uF) - logDeriv (deriv uG) =ᶠ[codiscrete ℂ] 0 := by
    filter_upwards [(lahiriAuxTerm_eventuallyEq_logDeriv hF).symm,
      (lahiriAuxTerm_eventuallyEq_logDeriv hG).symm, hH] with z hz1 hz2 hzH
    simp only [Pi.sub_apply, Pi.zero_apply]
    rw [hz1, hz2, ← lahiriAux_apply]
    exact hzH
  set Q : ℂ → ℂ := fun z ↦ deriv uF z / deriv uG z
  have hQm : Meromorphic Q := huF.meromorphic.deriv.fun_div huG.meromorphic.deriv
  have hdQ : deriv Q =ᶠ[codiscrete ℂ] 0 := by
    filter_upwards [huF.meromorphic.deriv.meromorphicOn.analyticAt_mem_codiscreteWithin,
      huG.meromorphic.deriv.meromorphicOn.analyticAt_mem_codiscreteWithin,
      huF.meromorphic.deriv.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
        fun z _ ↦ hduF_ntop z,
      huG.meromorphic.deriv.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
        fun z _ ↦ hduG_ntop z,
      hlog_eq] with z hduFa hduGa hduFz hduGz hlogz
    have hd_div :=
      (hduFa.differentiableAt.hasDerivAt.fun_div hduGa.differentiableAt.hasDerivAt hduGz).deriv
    dsimp only [Q, Pi.zero_apply]
    rw [hd_div]
    simp only [Pi.sub_apply, Pi.zero_apply, logDeriv_apply] at hlogz
    field_simp [hduFz, hduGz] at hlogz ⊢
    linear_combination hlogz
  obtain ⟨α, hQα⟩ := eventuallyEq_const_of_meromorphic_of_deriv_eventuallyEq_zero hQm hdQ
  have hduF_eq : deriv uF =ᶠ[codiscrete ℂ] fun z ↦ α * deriv uG z := by
    filter_upwards [hQα,
      huG.meromorphic.deriv.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
        fun z _ ↦ hduG_ntop z] with z hQz hduGz
    dsimp only [Q] at hQz
    exact (div_eq_iff hduGz).mp hQz
  have hα0 : α ≠ 0 := fun h0 ↦ hduF_nz (hduF_eq.trans (by simp [h0]; rfl))
  set W : ℂ → ℂ := fun z ↦ uF z - α * uG z
  have hWm : Meromorphic W :=
    huF.meromorphic.fun_sub ((Meromorphic.const α).fun_mul huG.meromorphic)
  have hdW : deriv W =ᶠ[codiscrete ℂ] 0 := by
    filter_upwards [huF.meromorphic.meromorphicOn.analyticAt_mem_codiscreteWithin,
      huG.meromorphic.meromorphicOn.analyticAt_mem_codiscreteWithin,
      hduF_eq] with z huFa huGa hduz
    have hd_sub := (huFa.differentiableAt.hasDerivAt.fun_sub
      (huGa.differentiableAt.hasDerivAt.const_mul α)).deriv
    dsimp only [W, Pi.zero_apply]
    rw [hd_sub, hduz, sub_self]
  obtain ⟨β, hWβ⟩ := eventuallyEq_const_of_meromorphic_of_deriv_eventuallyEq_zero hWm hdW
  have hdet_ne : (β + 1) * (α - β) - (α - β - 1) * β ≠ 0 := by
    intro h0; apply hα0; linear_combination h0
  refine ⟨β + 1, α - β - 1, β, α - β, hdet_ne, ?_⟩
  have hF1_nc : IsNonConstantMeromorphic (fun z ↦ F z - 1) := hF.sub_const 1
  have hG1_nc : IsNonConstantMeromorphic (fun z ↦ G z - 1) := hG.sub_const 1
  filter_upwards [hWβ,
    hF1_nc.meromorphic.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
      fun z _ ↦ hF1_nc.meromorphicOrderAt_ne_top z,
    hG1_nc.meromorphic.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
      fun z _ ↦ hG1_nc.meromorphicOrderAt_ne_top z] with z hWz hF1z hG1z
  dsimp only [W, uF, uG] at hWz
  have huFz : (F z - 1)⁻¹ = (β * G z + (α - β)) / (G z - 1) := by
    have h1 : (F z - 1)⁻¹ = α * (G z - 1)⁻¹ + β := by linear_combination hWz
    rw [h1]
    field_simp [hG1z]
    ring
  have hden_ne : β * G z + (α - β) ≠ 0 := by
    intro h0
    rw [h0, zero_div] at huFz
    exact inv_ne_zero hF1z huFz
  have hrel : (F z - 1) * (β * G z + (α - β)) = G z - 1 := by
    have hmul := (eq_div_iff hG1z).mp huFz
    calc (F z - 1) * (β * G z + (α - β))
        = (F z - 1) * ((F z - 1)⁻¹ * (G z - 1)) := by rw [hmul]
      _ = G z - 1 := mul_inv_cancel_left₀ hF1z (G z - 1)
  exact (eq_div_iff hden_ne).mpr (by linear_combination hrel)

/-! ### Section 2: Small-Error Bound for `proximity (lahiriAux F G) ⊤` -/

/-- Any `IsSmallError (deriv F)` quantity is also `IsSmallError F` for a non-constant meromorphic
function `F`. -/
theorem IsNonConstantMeromorphic.isSmallError_of_deriv {F : ℂ → ℂ}
    (hF : IsNonConstantMeromorphic F) {S : ℝ → ℝ} (hS : IsSmallError (deriv F) S) :
    IsSmallError F S := by
  obtain ⟨E₁, hE₁, hS₁⟩ := (isSmallError_def _ _).mp hS
  obtain ⟨E₂, hE₂, hprox⟩ := (isSmallError_def _ _).mp hF.isSmallError_proximity_logDeriv
  refine (isSmallError_def _ _).mpr
    ⟨E₁ ∪ E₂, hasZeroUpperDensity_union hE₁ hE₂, fun ε hε ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hS₁ (ε / 3) (by positivity),
    hprox 1 zero_lt_one] with r hr1 hrS hrP hrE
  have hrE₁ : r ∉ E₁ := fun h ↦ hrE (Or.inl h)
  have hrE₂ : r ∉ E₂ := fun h ↦ hrE (Or.inr h)
  have hTd : characteristic (deriv F) ⊤ r ≤ 3 * characteristic F ⊤ r := by
    have h1 := _root_.PaperLib.ValueDistribution.characteristic_deriv_le_two_mul_add_proximity
      hF.meromorphic hr1
    have h2 : proximity (fun z ↦ deriv F z / F z) ⊤ r ≤ 1 * characteristic F ⊤ r := by
      have heq : (fun z ↦ deriv F z / F z) = logDeriv F := funext fun z ↦ (logDeriv_apply F z).symm
      rw [heq]
      exact (le_abs_self _).trans (hrP hrE₂)
    linarith
  calc |S r| ≤ ε / 3 * characteristic (deriv F) ⊤ r := hrS hrE₁
    _ ≤ ε / 3 * (3 * characteristic F ⊤ r) := mul_le_mul_of_nonneg_left hTd (by positivity)
    _ = ε * characteristic F ⊤ r := by ring

/-- For any non-constant meromorphic `F`, `proximity (lahiriAuxTerm F) ⊤` satisfies
`IsSmallError F`. -/
theorem IsNonConstantMeromorphic.isSmallError_proximity_lahiriAuxTerm {F : ℂ → ℂ}
    (hF : IsNonConstantMeromorphic F) :
    IsSmallError F (fun r ↦ proximity (lahiriAuxTerm F) ⊤ r) := by
  have heq : lahiriAuxTerm F =
      logDeriv (deriv F) + fun z ↦ -(2 * logDeriv (fun w ↦ F w - 1) z) := by
    ext z
    simp only [lahiriAuxTerm_apply, Pi.add_apply, logDeriv_apply, deriv_sub_const]
    ring
  have hterm1 : IsSmallError F (fun r ↦ proximity (logDeriv (deriv F)) ⊤ r) := by
    by_cases hdc : ∃ w : ℂ, deriv F =ᶠ[codiscrete ℂ] fun _ ↦ w
    · obtain ⟨w, hw⟩ := hdc
      have hld0 : logDeriv (deriv F) =ᶠ[codiscrete ℂ] 0 := by
        have hdd : deriv (deriv F) =ᶠ[codiscrete ℂ] 0 :=
          (deriv_congr_codiscrete hw).trans (Eventually.of_forall fun _ ↦ deriv_const _ w)
        filter_upwards [hdd] with z hz
        simp [logDeriv_apply, hz]
      refine IsSmallError.congr_eventually ?_ (IsSmallError.zero F)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
      rw [proximity_congr_codiscrete hld0 (zero_lt_one.trans_le hr1).ne']
      simp [proximity_top, circleAverage_const]
    · have hd_nc : IsNonConstantMeromorphic (deriv F) :=
        isNonConstantMeromorphic_iff.mpr ⟨hF.meromorphic.deriv, hdc⟩
      exact hF.isSmallError_of_deriv hd_nc.isSmallError_proximity_logDeriv
  have hF1 : IsNonConstantMeromorphic (fun w ↦ F w - 1) := hF.sub_const 1
  have hterm2 : IsSmallError F
      (fun r ↦ proximity (fun z ↦ -(2 * logDeriv (fun w ↦ F w - 1) z)) ⊤ r) := by
    have h_ld : IsSmallError F (fun r ↦ proximity (logDeriv (fun w ↦ F w - 1)) ⊤ r) :=
      hF.isSmallError_of_sub_const 1 hF1.isSmallError_proximity_logDeriv
    have h_sum : IsSmallError F
        (fun r ↦ proximity (logDeriv (fun w ↦ F w - 1)) ⊤ r + Real.log 2) :=
      h_ld.add (hF.isSmallError_const (Real.log 2))
    refine IsSmallError.of_abs_le ?_ h_sum
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r _
    have hnn1 : 0 ≤ proximity (fun z ↦ -(2 * logDeriv (fun w ↦ F w - 1) z)) ⊤ r :=
      proximity_nonneg r
    have hnn2 : 0 ≤ proximity (logDeriv (fun w ↦ F w - 1)) ⊤ r + Real.log 2 :=
      add_nonneg (proximity_nonneg r) (Real.log_nonneg one_le_two)
    rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2]
    have hmul : (fun z ↦ -(2 * logDeriv (fun w ↦ F w - 1) z)) =
        (fun _ ↦ (-2 : ℂ)) * logDeriv (fun w ↦ F w - 1) := by ext z; simp
    rw [hmul]
    have hle := proximity_mul_top_le (Meromorphic.const (-2)) hF1.meromorphic.logDeriv r
    have hconst : proximity (fun _ : ℂ ↦ (-2 : ℂ)) ⊤ r = Real.log 2 := by
      rw [proximity_top]
      have hnorm : (fun _ : ℂ ↦ log⁺ ‖(-2 : ℂ)‖) = fun _ ↦ Real.log 2 := by
        ext z
        have hn2 : ‖(-2 : ℂ)‖ = 2 := by norm_num
        rw [hn2, posLog_eq_log (by rw [abs_of_nonneg zero_le_two]; exact one_le_two)]
      rw [hnorm, circleAverage_const]
    simp only [Pi.add_apply] at hle
    rw [hconst] at hle
    linarith
  have hbound : IsSmallError F
      (fun r ↦ proximity (logDeriv (deriv F)) ⊤ r +
        proximity (fun z ↦ -(2 * logDeriv (fun w ↦ F w - 1) z)) ⊤ r + Real.log 2) :=
    (hterm1.add hterm2).add (hF.isSmallError_const (Real.log 2))
  refine IsSmallError.of_abs_le ?_ hbound
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r _
  have hnn_lhs : 0 ≤ proximity (lahiriAuxTerm F) ⊤ r := proximity_nonneg r
  have hnn_rhs : 0 ≤ proximity (logDeriv (deriv F)) ⊤ r +
      proximity (fun z ↦ -(2 * logDeriv (fun w ↦ F w - 1) z)) ⊤ r + Real.log 2 := by
    have h1 : 0 ≤ proximity (logDeriv (deriv F)) ⊤ r := proximity_nonneg r
    have h2 : 0 ≤ proximity (fun z ↦ -(2 * logDeriv (fun w ↦ F w - 1) z)) ⊤ r :=
      proximity_nonneg r
    have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  rw [abs_of_nonneg hnn_lhs, abs_of_nonneg hnn_rhs, heq]
  let g : Fin 2 → ℂ → ℂ := ![logDeriv (deriv F), fun z ↦ -(2 * logDeriv (fun w ↦ F w - 1) z)]
  have hg_m : ∀ i ∈ (Finset.univ : Finset (Fin 2)), Meromorphic (g i) := fun i _ ↦ by
    fin_cases i
    · exact hF.meromorphic.deriv.logDeriv
    · dsimp [g]
      exact ((Meromorphic.const 2).fun_mul hF1.meromorphic.logDeriv).fun_neg
  have hsum_eq : logDeriv (deriv F) + (fun z ↦ -(2 * logDeriv (fun w ↦ F w - 1) z)) =
      ∑ i ∈ (Finset.univ : Finset (Fin 2)), g i := by
    ext z; simp [Fin.sum_univ_two, g]
  rw [hsum_eq]
  have hle := proximity_sum_top_le (Finset.univ : Finset (Fin 2)) g hg_m r
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, Pi.add_apply, g] at hle ⊢
  linarith

/-- For any two non-constant meromorphic functions `F` and `G`, `proximity (lahiriAux F G) ⊤` is
bounded by a sum of `IsSmallError F` and `IsSmallError G` terms. -/
theorem isSmallError_proximity_lahiriAux {F G : ℂ → ℂ}
    (hF : IsNonConstantMeromorphic F) (hG : IsNonConstantMeromorphic G) :
    ∃ S₁ S₂ : ℝ → ℝ, IsSmallError F S₁ ∧ IsSmallError G S₂ ∧ ∀ᶠ r in atTop,
      proximity (lahiriAux F G) ⊤ r ≤ S₁ r + S₂ r := by
  refine ⟨fun r ↦ proximity (lahiriAuxTerm F) ⊤ r + Real.log 2,
    fun r ↦ proximity (lahiriAuxTerm G) ⊤ r,
    hF.isSmallError_proximity_lahiriAuxTerm.add (hF.isSmallError_const (Real.log 2)),
    hG.isSmallError_proximity_lahiriAuxTerm, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r _
  let g : Fin 2 → ℂ → ℂ := ![lahiriAuxTerm F, fun z ↦ -lahiriAuxTerm G z]
  have hg_m : ∀ i ∈ (Finset.univ : Finset (Fin 2)), Meromorphic (g i) := fun i _ ↦ by
    fin_cases i
    · exact Meromorphic.lahiriAuxTerm hF.meromorphic
    · exact (Meromorphic.lahiriAuxTerm hG.meromorphic).fun_neg
  have hsum_eq : lahiriAux F G = ∑ i ∈ (Finset.univ : Finset (Fin 2)), g i := by
    ext z; simp [lahiriAux_apply, Fin.sum_univ_two, g, sub_eq_add_neg]
  have hneg_prox :
      proximity (fun z ↦ -lahiriAuxTerm G z) ⊤ r = proximity (lahiriAuxTerm G) ⊤ r := by
    rw [proximity_top, proximity_top]
    congr 1; ext x; rw [norm_neg]
  rw [hsum_eq]
  have hle := proximity_sum_top_le (Finset.univ : Finset (Fin 2)) g hg_m r
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, Pi.add_apply, g] at hle ⊢
  linarith

/-! ### Section 3: Local Laurent Expansion and Divisor Bounds for `lahiriAux` -/

/-- Differentiating `(w - z) ^ k • A w` on `𝓝[≠] z` for an integer exponent `k : ℤ` and an
analytic factor `A`. -/
private lemma deriv_zpow_smul_eventuallyEq {A : ℂ → ℂ} {z : ℂ} (k : ℤ) (hAa : AnalyticAt ℂ A z) :
    deriv (fun w ↦ (w - z) ^ k • A w) =ᶠ[𝓝[≠] z]
      fun w ↦ (w - z) ^ (k - 1) • ((k : ℂ) * A w + (w - z) * deriv A w) := by
  filter_upwards [hAa.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with w hAw hmem
  have hwz : w - z ≠ 0 := sub_ne_zero.mpr hmem
  have hpow_diff : DifferentiableAt ℂ (fun u ↦ (u - z) ^ k) w := by
    have : (fun u ↦ (u - z) ^ k) = (· ^ k) ∘ (· - z) := rfl
    rw [this]
    exact (differentiableAt_zpow.mpr (Or.inl hwz)).comp w (differentiableAt_id.sub_const z)
  calc deriv (fun u ↦ (u - z) ^ k • A u) w
      = (w - z) ^ k • deriv A w + deriv (fun u ↦ (u - z) ^ k) w • A w :=
        deriv_fun_smul hpow_diff hAw.differentiableAt
    _ = (w - z) ^ k * deriv A w + ((k : ℂ) * (w - z) ^ (k - 1)) * A w := by
        have hcomp : deriv (fun u ↦ (u - z) ^ k) w = (k : ℂ) * (w - z) ^ (k - 1) := by
          rw [deriv_comp_sub_const (f := (· ^ k)) z w, deriv_zpow]
        rw [hcomp, smul_eq_mul, smul_eq_mul]
    _ = (w - z) ^ (k - 1) • ((k : ℂ) * A w + (w - z) * deriv A w) := by
        have hpow : (w - z) ^ k = (w - z) ^ (k - 1) * (w - z) := by
          rw [← zpow_add_one₀ hwz, sub_add_cancel]
        simp only [smul_eq_mul, hpow]
        ring

/-- **Master local Laurent expansion of `lahiriAuxTerm F`**: if `F - 1` has nonzero integer
meromorphic order `d` at `z`, then `lahiriAuxTerm F` decomposes on `𝓝[≠] z` as
`-((d + 1) / (w - z)) + Ψ w` for an analytic function `Ψ` at `z`, with `Ψ z = 0` when `d = 1`. -/
private lemma lahiriAuxTerm_local_expansion {F : ℂ → ℂ} (hF : Meromorphic F) {z : ℂ} {d : ℤ}
    (hd : d ≠ 0) (hord : meromorphicOrderAt (fun w ↦ F w - 1) z = (d : ℤ)) :
    ∃ Ψ : ℂ → ℂ, AnalyticAt ℂ Ψ z ∧ (d = 1 → Ψ z = 0) ∧
      (lahiriAuxTerm F =ᶠ[𝓝[≠] z] fun w ↦ -(((d + 1 : ℤ) : ℂ) / (w - z)) + Ψ w) := by
  have hF1m : MeromorphicAt (fun w ↦ F w - 1) z := (hF.fun_sub (Meromorphic.const 1)) z
  obtain ⟨A, hAa, hAz, (hFeq : (fun w ↦ F w - 1) =ᶠ[𝓝[≠] z] fun w ↦ (w - z) ^ d • A w)⟩ :=
    (meromorphicOrderAt_eq_int_iff hF1m).mp hord
  let B : ℂ → ℂ := fun w ↦ (d : ℂ) * A w + (w - z) * deriv A w
  have hBa : AnalyticAt ℂ B z := by dsimp [B]; fun_prop
  have hBz : B z = (d : ℂ) * A z := by simp [B]
  have hBz_ne : B z ≠ 0 := by rw [hBz]; exact mul_ne_zero (Int.cast_ne_zero.mpr hd) hAz
  let Ψ : ℂ → ℂ := fun w ↦ deriv B w / B w - 2 * deriv A w / A w
  have hΨa : AnalyticAt ℂ Ψ z := by
    dsimp [Ψ]
    exact (hBa.deriv.div hBa hBz_ne).sub (((analyticAt_const.mul hAa.deriv)).div hAa hAz)
  have hΨ1 : d = 1 → Ψ z = 0 := fun hd1 ↦ by
    subst hd1
    have hdB : HasDerivAt B
        ((1 : ℂ) * deriv A z + ((1 : ℂ) * deriv A z + (z - z) * deriv (deriv A) z)) z := by
      simp only [B, Int.cast_one]
      exact (hAa.differentiableAt.hasDerivAt.const_mul (1 : ℂ)).fun_add
        (((hasDerivAt_id z).sub_const z).fun_mul hAa.deriv.differentiableAt.hasDerivAt)
    have hdBz : deriv B z = 2 * deriv A z := by
      rw [hdB.deriv]; ring
    dsimp [Ψ]
    rw [hdBz, hBz]
    simp only [Int.cast_one, one_mul, sub_self]
  refine ⟨Ψ, hΨa, hΨ1, ?_⟩
  have hdFeq : deriv F =ᶠ[𝓝[≠] z] fun w ↦ (w - z) ^ (d - 1) • B w := by
    have hd_sub : deriv F =ᶠ[𝓝[≠] z] deriv (fun w ↦ F w - 1) :=
      Eventually.of_forall fun w ↦ (deriv_sub_const (f := F) (1 : ℂ)).symm
    exact hd_sub.trans (hFeq.nhdsNE_deriv.trans (deriv_zpow_smul_eventuallyEq d hAa))
  have hddFeq : deriv (deriv F) =ᶠ[𝓝[≠] z]
      fun w ↦ (w - z) ^ (d - 1 - 1) • (((d - 1 : ℤ) : ℂ) * B w + (w - z) * deriv B w) :=
    hdFeq.nhdsNE_deriv.trans (deriv_zpow_smul_eventuallyEq (d - 1) hBa)
  filter_upwards [eventually_mem_nhdsWithin, hFeq, hdFeq, hddFeq,
    (hAa.continuousAt.eventually_ne hAz).filter_mono nhdsWithin_le_nhds,
    (hBa.continuousAt.eventually_ne hBz_ne).filter_mono nhdsWithin_le_nhds]
    with w hmem hFw hdFw hddFw hAw hBw
  have hwz : w - z ≠ 0 := sub_ne_zero.mpr hmem
  have hz1 : (w - z) ^ (d - 1) = (w - z) ^ (d - 1 - 1) * (w - z) := by
    rw [← zpow_add_one₀ hwz, sub_add_cancel]
  have hz0 : (w - z) ^ d = (w - z) ^ (d - 1 - 1) * (w - z) ^ 2 := by
    calc (w - z) ^ d = (w - z) ^ (d - 1) * (w - z) := by
          rw [← zpow_add_one₀ hwz, sub_add_cancel]
      _ = (w - z) ^ (d - 1 - 1) * (w - z) ^ 2 := by rw [hz1]; ring
  have hzp_ne : (w - z) ^ (d - 1 - 1) ≠ 0 := zpow_ne_zero _ hwz
  rw [lahiriAuxTerm_apply, hFw, hdFw, hddFw]
  simp only [smul_eq_mul, hz1, hz0, Ψ]
  have hB_exp : B w = (d : ℂ) * A w + (w - z) * deriv A w := rfl
  field_simp [hwz, hAw, hBw, hzp_ne]
  rw [hB_exp]
  push_cast
  ring

private lemma meromorphicOrderAt_sub_one_of_valueMultiplicity_one_pos {F : ℂ → ℂ}
    (hF : IsNonConstantMeromorphic F) {z : ℂ} (hm : 0 < valueMultiplicity F 1 z) :
    meromorphicOrderAt (fun w ↦ F w - 1) z = ((valueMultiplicity F 1 z : ℤ) : WithTop ℤ) := by
  have hF1_nc := hF.sub_const 1
  have h1 : (1 : WithTop ℂ) = ((1 : ℂ) : WithTop ℂ) := rfl
  have hdiv : 0 < (divisor (fun w ↦ F w - 1) univ)⁺ z := by
    have hcast := natCast_valueMultiplicity F 1 z
    have hvd : valueDivisor F 1 = (divisor (fun w ↦ F w - 1) univ)⁺ := by
      rw [h1, valueDivisor_coe]
    rw [hvd] at hcast
    have hm_int : (0 : ℤ) < (valueMultiplicity F 1 z : ℤ) := Nat.cast_pos.mpr hm
    linarith
  rw [Function.locallyFinsuppWithin.posPart_apply, posPart_def] at hdiv
  have hdiv_pos : 0 < divisor (fun w ↦ F w - 1) univ z := by omega
  have hcast := natCast_valueMultiplicity F 1 z
  rw [h1, valueDivisor_coe, Function.locallyFinsuppWithin.posPart_apply, posPart_def,
    max_eq_left hdiv_pos.le, divisor_apply hF1_nc.meromorphic.meromorphicOn (mem_univ z)] at hcast
  lift meromorphicOrderAt (fun w ↦ F w - 1) z to ℤ using hF1_nc.meromorphicOrderAt_ne_top z
    with d hd
  simp only [WithTop.untop₀_coe] at hcast
  exact_mod_cast hcast.symm

private lemma meromorphicOrderAt_sub_one_of_valueMultiplicity_top_pos {F : ℂ → ℂ}
    (hF : IsNonConstantMeromorphic F) {z : ℂ} (hp : 0 < valueMultiplicity F ⊤ z) :
    meromorphicOrderAt (fun w ↦ F w - 1) z =
      ((-(valueMultiplicity F ⊤ z : ℤ) : ℤ) : WithTop ℤ) := by
  set p := valueMultiplicity F ⊤ z
  let dp : ℤ := -(p : ℤ)
  have hordF : meromorphicOrderAt F z = (dp : WithTop ℤ) := by
    have hcast := natCast_valueMultiplicity F ⊤ z
    rw [valueDivisor_top, Function.locallyFinsuppWithin.negPart_apply, negPart_def,
      divisor_apply hF.meromorphic.meromorphicOn (mem_univ z)] at hcast
    lift meromorphicOrderAt F z to ℤ using hF.meromorphicOrderAt_ne_top z with d hd
    simp only [WithTop.untop₀_coe] at hcast
    have hd_eq : d = dp := by dsimp [dp]; omega
    exact_mod_cast hd_eq
  obtain ⟨G, hGa, hGz, hFeq⟩ := (meromorphicOrderAt_eq_int_iff (hF.meromorphic z)).mp hordF
  change meromorphicOrderAt (fun w ↦ F w - 1) z = (dp : WithTop ℤ)
  rw [meromorphicOrderAt_eq_int_iff ((hF.meromorphic.fun_sub (Meromorphic.const 1)) z)]
  refine ⟨fun w ↦ G w - (w - z) ^ p, by fun_prop, ?_, ?_⟩
  · simp [zero_pow hp.ne', hGz]
  · filter_upwards [eventually_mem_nhdsWithin, hFeq] with w hmem hFw
    have hwz : w - z ≠ 0 := sub_ne_zero.mpr hmem
    simp only [smul_eq_mul] at hFw ⊢
    rw [hFw, mul_sub]
    have hpow : (w - z) ^ dp * (w - z) ^ p = 1 := by
      dsimp [dp]
      rw [← zpow_natCast, ← zpow_add₀ hwz, neg_add_cancel, zpow_zero]
    rw [hpow]

/-- At any common `1`-point or common pole of equal multiplicity of `F` and `G`, `lahiriAux F G`
is analytic (`0 ≤ meromorphicOrderAt (lahiriAux F G) z`), and at a common simple `1`-point it has
positive meromorphic order. -/
private lemma meromorphicOrderAt_lahiriAux_of_eq_order {F G : ℂ → ℂ}
    (hF : IsNonConstantMeromorphic F) (hG : IsNonConstantMeromorphic G) {z : ℂ} {d : ℤ}
    (hd : d ≠ 0) (hordF : meromorphicOrderAt (fun w ↦ F w - 1) z = (d : ℤ))
    (hordG : meromorphicOrderAt (fun w ↦ G w - 1) z = (d : ℤ)) :
    0 ≤ meromorphicOrderAt (lahiriAux F G) z ∧
      (d = 1 → 0 < meromorphicOrderAt (lahiriAux F G) z) := by
  obtain ⟨ΨF, hΨFa, hΨF1, heqF⟩ := lahiriAuxTerm_local_expansion hF.meromorphic hd hordF
  obtain ⟨ΨG, hΨGa, hΨG1, heqG⟩ := lahiriAuxTerm_local_expansion hG.meromorphic hd hordG
  have hHeq : lahiriAux F G =ᶠ[𝓝[≠] z] fun w ↦ ΨF w - ΨG w := by
    filter_upwards [heqF, heqG] with w hwF hwG
    rw [lahiriAux_apply, hwF, hwG]
    ring
  have hΨ_an : AnalyticAt ℂ (fun w ↦ ΨF w - ΨG w) z := hΨFa.sub hΨGa
  rw [meromorphicOrderAt_congr hHeq]
  refine ⟨hΨ_an.meromorphicOrderAt_nonneg, fun hd1 ↦ ?_⟩
  rw [← tendsto_zero_iff_meromorphicOrderAt_pos hΨ_an.meromorphicAt]
  have hval : (fun w ↦ ΨF w - ΨG w) z = 0 := by
    dsimp only
    rw [hΨF1 hd1, hΨG1 hd1, sub_self]
  simpa [hval] using hΨ_an.continuousAt.continuousWithinAt.tendsto

/-- Every common simple `1`-point of `F` and `G` is a zero of `lahiriAux F G` when
`lahiriAux F G` is not codiscretely zero. -/
theorem commonSimpleOneDivisor_le_valueDivisor_lahiriAux_zero {F G : ℂ → ℂ}
    (hF : IsNonConstantMeromorphic F) (hG : IsNonConstantMeromorphic G)
    (hH : ¬ (lahiriAux F G =ᶠ[codiscrete ℂ] 0)) :
    commonSimpleOneDivisor F G ≤ valueDivisor (lahiriAux F G) 0 := by
  have hHm : Meromorphic (lahiriAux F G) := Meromorphic.lahiriAux hF.meromorphic hG.meromorphic
  have hH_ntop : ∀ z, meromorphicOrderAt (lahiriAux F G) z ≠ ⊤ := fun z htop ↦
    hH ((hHm.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩)
  intro z
  rw [commonSimpleOneDivisor_apply]
  split_ifs with h11
  · rcases h11 with ⟨hmF, hmG⟩
    have hordF := meromorphicOrderAt_sub_one_of_valueMultiplicity_one_pos hF
      (hmF ▸ zero_lt_one)
    have hordG := meromorphicOrderAt_sub_one_of_valueMultiplicity_one_pos hG
      (hmG ▸ zero_lt_one)
    rw [hmF, Nat.cast_one] at hordF
    rw [hmG, Nat.cast_one] at hordG
    have hpos := (meromorphicOrderAt_lahiriAux_of_eq_order hF hG one_ne_zero hordF hordG).2 rfl
    rw [valueDivisor_zero, Function.locallyFinsuppWithin.posPart_apply, posPart_def,
      divisor_apply hHm.meromorphicOn (mem_univ z)]
    lift meromorphicOrderAt (lahiriAux F G) z to ℤ using hH_ntop z with m hm
    have hm_pos : (0 : ℤ) < m := by exact_mod_cast hpos
    simp only [WithTop.untop₀_coe]
    omega
  · exact valueDivisor_nonneg _ _ z

/-- For any non-constant meromorphic `F` and every `z : ℂ`, `lahiriAuxTerm F` has at most a simple
pole at `z` (`(-1 : WithTop ℤ) ≤ meromorphicOrderAt (lahiriAuxTerm F) z`). -/
private lemma neg_one_le_meromorphicOrderAt_lahiriAuxTerm {F : ℂ → ℂ}
    (hF : IsNonConstantMeromorphic F) (z : ℂ) :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (lahiriAuxTerm F) z := by
  rw [meromorphicOrderAt_congr (lahiriAuxTerm_eventuallyEq_nhdsNE_logDeriv hF z)]
  set uF : ℂ → ℂ := fun w ↦ (F w - 1)⁻¹
  have huF : IsNonConstantMeromorphic uF := (hF.sub_const 1).inv
  have hduF_m : MeromorphicAt (deriv uF) z := huF.meromorphic.deriv z
  have hduF_ntop : meromorphicOrderAt (deriv uF) z ≠ ⊤ := fun htop ↦ by
    have hd0 : deriv uF =ᶠ[codiscrete ℂ] 0 :=
      (huF.meromorphic.deriv.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩
    exact huF.not_eventuallyEq_const
      (eventuallyEq_const_of_meromorphic_of_deriv_eventuallyEq_zero huF.meromorphic hd0)
  by_cases h0 : meromorphicOrderAt (deriv uF) z = 0
  · exact (by decide : ((-1 : ℤ) : WithTop ℤ) ≤ (0 : WithTop ℤ)).trans
      (meromorphicOrderAt_logDeriv_nonneg hduF_m h0)
  · rw [meromorphicOrderAt_logDeriv_eq_neg_one h0 hduF_ntop]
    decide

/-- If `F` has neither a `1`-point nor a pole at `z` and `lahiriAuxTerm F` has a pole at `z`, then
either `F` has a zero of multiplicity `≥ 2` at `z` or `deriv F` has an extra zero (`F ≠ 0, 1`) at
`z`. -/
private lemma zero_ge_two_or_extraDerivZero_of_pole_lahiriAuxTerm {F : ℂ → ℂ}
    (hF : IsNonConstantMeromorphic F) {z : ℂ}
    (hm1 : valueMultiplicity F 1 z = 0) (hmp : valueMultiplicity F ⊤ z = 0)
    (hpole : meromorphicOrderAt (lahiriAuxTerm F) z < 0) :
    1 ≤ reducedRestrictedValueDivisor F 0 (· ≥ 2) z + (extraDerivZeroDivisor F).truncate₁ z := by
  have hordF_nn : 0 ≤ divisor F univ z := by
    have hcast := natCast_valueMultiplicity F ⊤ z
    rw [hmp, Nat.cast_zero, valueDivisor_top, Function.locallyFinsuppWithin.negPart_apply,
      negPart_def] at hcast
    omega
  have hF_ord_nn : 0 ≤ meromorphicOrderAt F z := by
    rw [divisor_apply hF.meromorphic.meromorphicOn (mem_univ z)] at hordF_nn
    lift meromorphicOrderAt F z to ℤ using hF.meromorphicOrderAt_ne_top z with d hd
    simp only [WithTop.untop₀_coe] at hordF_nn
    exact_mod_cast hordF_nn
  have hF1_ord0 : meromorphicOrderAt (fun w ↦ F w - 1) z = 0 := by
    have h1 : (1 : WithTop ℂ) = ((1 : ℂ) : WithTop ℂ) := rfl
    have hcast := natCast_valueMultiplicity F 1 z
    rw [hm1, Nat.cast_zero, h1, valueDivisor_coe, Function.locallyFinsuppWithin.posPart_apply,
      posPart_def] at hcast
    have hle0 : divisor (fun w ↦ F w - 1) univ z ≤ 0 := by omega
    have hF1_nn : 0 ≤ meromorphicOrderAt (fun w ↦ F w - 1) z := by
      have hsub : (fun w ↦ F w - 1) = F + fun _ ↦ (-1 : ℂ) := by ext w; simp [sub_eq_add_neg]
      rw [hsub]
      exact (le_min hF_ord_nn (analyticAt_const.meromorphicOrderAt_nonneg)).trans
        (meromorphicOrderAt_add (hF.meromorphic z) analyticAt_const.meromorphicAt)
    rw [divisor_apply (hF.sub_const 1).meromorphic.meromorphicOn (mem_univ z)] at hle0
    lift meromorphicOrderAt (fun w ↦ F w - 1) z to ℤ
      using (hF.sub_const 1).meromorphicOrderAt_ne_top z with d hd
    simp only [WithTop.untop₀_coe] at hle0
    have hd_nn : 0 ≤ d := by exact_mod_cast hF1_nn
    have hd0 : d = 0 := by omega
    exact_mod_cast hd0
  have hdF_pos : 0 < valueMultiplicity (deriv F) 0 z := by
    by_contra hnot_pos
    have hdF_vm0 : valueMultiplicity (deriv F) 0 z = 0 := by omega
    have hdF_nn : 0 ≤ meromorphicOrderAt (deriv F) z := by
      obtain ⟨G, hGa, hGeq⟩ := (hF.meromorphic z).meromorphicOrderAt_nonneg_iff.mp hF_ord_nn
      rw [meromorphicOrderAt_congr hGeq.nhdsNE_deriv]
      exact hGa.deriv.meromorphicOrderAt_nonneg
    have hdF_ntop : meromorphicOrderAt (deriv F) z ≠ ⊤ := fun htop ↦ by
      have hd0 : deriv F =ᶠ[codiscrete ℂ] 0 :=
        (hF.meromorphic.deriv.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩
      exact hF.not_eventuallyEq_const
        (eventuallyEq_const_of_meromorphic_of_deriv_eventuallyEq_zero hF.meromorphic hd0)
    have hdF_ord0 : meromorphicOrderAt (deriv F) z = 0 := by
      have hcast := natCast_valueMultiplicity (deriv F) 0 z
      rw [hdF_vm0, Nat.cast_zero, valueDivisor_zero, Function.locallyFinsuppWithin.posPart_apply,
        posPart_def, divisor_apply hF.meromorphic.deriv.meromorphicOn (mem_univ z)] at hcast
      lift meromorphicOrderAt (deriv F) z to ℤ using hdF_ntop with d hd
      simp only [WithTop.untop₀_coe] at hcast
      have hd_nn' : 0 ≤ d := by exact_mod_cast hdF_nn
      have hd0 : d = 0 := by omega
      exact_mod_cast hd0
    have hterm1_nn : 0 ≤ meromorphicOrderAt (logDeriv (deriv F)) z :=
      meromorphicOrderAt_logDeriv_nonneg (hF.meromorphic.deriv z) hdF_ord0
    have hterm2_nn : 0 ≤ meromorphicOrderAt (fun w ↦ -(2 * logDeriv (fun u ↦ F u - 1) w)) z := by
      have hld_nn : 0 ≤ meromorphicOrderAt (logDeriv (fun u ↦ F u - 1)) z :=
        meromorphicOrderAt_logDeriv_nonneg ((hF.sub_const 1).meromorphic z) hF1_ord0
      have hsmul : (fun w ↦ -(2 * logDeriv (fun u ↦ F u - 1) w)) =
          (-2 : ℂ) • logDeriv (fun u ↦ F u - 1) := by ext w; simp
      rw [hsmul, meromorphicOrderAt_const_smul_eq_meromorphicOrderAt (by norm_num)]
      exact hld_nn
    have heq : lahiriAuxTerm F =
        logDeriv (deriv F) + fun w ↦ -(2 * logDeriv (fun u ↦ F u - 1) w) := by
      ext w; simp only [lahiriAuxTerm_apply, Pi.add_apply, logDeriv_apply, deriv_sub_const]; ring
    have hnn : 0 ≤ meromorphicOrderAt (lahiriAuxTerm F) z := by
      rw [heq]
      exact (le_min hterm1_nn hterm2_nn).trans
        (meromorphicOrderAt_add (hF.meromorphic.deriv.logDeriv z)
          ((((Meromorphic.const 2).fun_mul (hF.sub_const 1).meromorphic.logDeriv).fun_neg) z))
    exact not_lt_of_ge hnn hpole
  by_cases hm0 : valueMultiplicity F 0 z = 0
  · have hex : 1 ≤ (extraDerivZeroDivisor F).truncate₁ z := by
      change 1 ≤ min (extraDerivZeroDivisor F z) 1
      rw [extraDerivZeroDivisor_apply, ite_eq_left ⟨hm0, hm1⟩]
      omega
    have hnn : 0 ≤ reducedRestrictedValueDivisor F 0 (· ≥ 2) z := by
      rw [reducedRestrictedValueDivisor_apply]; split_ifs <;> omega
    omega
  · have hm0_pos : 0 < valueMultiplicity F 0 z := Nat.pos_of_ne_zero hm0
    have hm0_ge2 : 2 ≤ valueMultiplicity F 0 z := by
      by_contra hlt2
      have hm0_eq1 : valueMultiplicity F 0 z = 1 := by omega
      have hordF1 : meromorphicOrderAt F z = (1 : ℤ) := by
        have hcast := natCast_valueMultiplicity F 0 z
        rw [hm0_eq1, Nat.cast_one, valueDivisor_zero, Function.locallyFinsuppWithin.posPart_apply,
          posPart_def, divisor_apply hF.meromorphic.meromorphicOn (mem_univ z)] at hcast
        lift meromorphicOrderAt F z to ℤ using hF.meromorphicOrderAt_ne_top z with d hd
        simp only [WithTop.untop₀_coe] at hcast
        have hd1 : d = 1 := by omega
        exact_mod_cast hd1
      have hdF_ord0 : meromorphicOrderAt (deriv F) z = 0 := by
        simpa using meromorphicOrderAt_deriv_eq_sub_one (n := 1)
          (Int.cast_ne_zero.mpr one_ne_zero) hordF1
      have hcast := natCast_valueMultiplicity (deriv F) 0 z
      rw [valueDivisor_zero, Function.locallyFinsuppWithin.posPart_apply, posPart_def,
        divisor_apply hF.meromorphic.deriv.meromorphicOn (mem_univ z), hdF_ord0] at hcast
      simp only [WithTop.untop₀_zero, max_self] at hcast
      have hvm0 : valueMultiplicity (deriv F) 0 z = 0 := Nat.cast_eq_zero.mp hcast
      omega
    have hred : reducedRestrictedValueDivisor F 0 (· ≥ 2) z = 1 := by
      rw [reducedRestrictedValueDivisor_apply, ite_eq_left ⟨hm0_pos, hm0_ge2⟩]
    have htr_nn : 0 ≤ (extraDerivZeroDivisor F).truncate₁ z := by
      change 0 ≤ min (extraDerivZeroDivisor F z) 1
      rw [extraDerivZeroDivisor_apply]; split_ifs <;> simp
    omega

/-- **Pole divisor bound for `lahiriAux F G`**: when `F` and `G` share `(1, 0)` and `(∞, 0)`,
every pole of `lahiriAux F G` is simple and comes from a multiple zero of `F` or `G`, a `1`-point
or pole of differing multiplicity, or an extra derivative zero of `F` or `G`. -/
theorem valueDivisor_lahiriAux_top_le {F G : ℂ → ℂ}
    (h1 : SharesWithWeight 1 0 F G) (htop : SharesWithWeight ⊤ 0 F G) :
    valueDivisor (lahiriAux F G) ⊤ ≤
      reducedRestrictedValueDivisor F 0 (· ≥ 2) +
        reducedRestrictedValueDivisor G 0 (· ≥ 2) +
        diffMultDivisor 1 F G + diffMultDivisor ⊤ F G +
        (extraDerivZeroDivisor F).truncate₁ + (extraDerivZeroDivisor G).truncate₁ := by
  obtain ⟨hF, hG, h1_iff⟩ := sharesIM_iff.mp h1.sharesIM
  obtain ⟨_, _, htop_iff⟩ := sharesIM_iff.mp htop.sharesIM
  have hHm : Meromorphic (lahiriAux F G) := Meromorphic.lahiriAux hF.meromorphic hG.meromorphic
  intro z
  have h_rhs_nonneg :
      0 ≤ reducedRestrictedValueDivisor F 0 (· ≥ 2) z ∧
      0 ≤ reducedRestrictedValueDivisor G 0 (· ≥ 2) z ∧
      0 ≤ diffMultDivisor 1 F G z ∧
      0 ≤ diffMultDivisor ⊤ F G z ∧
      0 ≤ (extraDerivZeroDivisor F).truncate₁ z ∧
      0 ≤ (extraDerivZeroDivisor G).truncate₁ z := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [reducedRestrictedValueDivisor_apply]; split_ifs <;> omega
    · rw [reducedRestrictedValueDivisor_apply]; split_ifs <;> omega
    · rw [diffMultDivisor_apply]; split_ifs <;> omega
    · rw [diffMultDivisor_apply]; split_ifs <;> omega
    · change 0 ≤ min (extraDerivZeroDivisor F z) 1
      rw [extraDerivZeroDivisor_apply]; split_ifs <;> simp
    · change 0 ≤ min (extraDerivZeroDivisor G z) 1
      rw [extraDerivZeroDivisor_apply]; split_ifs <;> simp
  have hH_ge_neg1 : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (lahiriAux F G) z := by
    have heq : lahiriAux F G = lahiriAuxTerm F + fun w ↦ -lahiriAuxTerm G w := by
      ext w; simp [lahiriAux_apply, sub_eq_add_neg]
    rw [heq]
    have h1_ge := neg_one_le_meromorphicOrderAt_lahiriAuxTerm hF z
    have h2_ge : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun w ↦ -lahiriAuxTerm G w) z := by
      change ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (-lahiriAuxTerm G) z
      rw [← meromorphicOrderAt_neg]
      exact neg_one_le_meromorphicOrderAt_lahiriAuxTerm hG z
    exact (le_min h1_ge h2_ge).trans
      (meromorphicOrderAt_add (Meromorphic.lahiriAuxTerm hF.meromorphic z)
        (Meromorphic.lahiriAuxTerm hG.meromorphic z).neg)
  have hH_pole_le1 : valueDivisor (lahiriAux F G) ⊤ z ≤ 1 := by
    rw [valueDivisor_top, Function.locallyFinsuppWithin.negPart_apply, negPart_def,
      divisor_apply hHm.meromorphicOn (mem_univ z)]
    by_cases htopH : meromorphicOrderAt (lahiriAux F G) z = ⊤
    · simp [htopH]
    · lift meromorphicOrderAt (lahiriAux F G) z to ℤ using htopH with d hd
      have hd_ge : -1 ≤ d := by exact_mod_cast hH_ge_neg1
      simp only [WithTop.untop₀_coe]
      omega
  change valueDivisor (lahiriAux F G) ⊤ z ≤
    reducedRestrictedValueDivisor F 0 (· ≥ 2) z +
      reducedRestrictedValueDivisor G 0 (· ≥ 2) z +
      diffMultDivisor 1 F G z + diffMultDivisor ⊤ F G z +
      (extraDerivZeroDivisor F).truncate₁ z + (extraDerivZeroDivisor G).truncate₁ z
  by_cases hpoleH : valueDivisor (lahiriAux F G) ⊤ z = 0
  · rw [hpoleH]; omega
  have hordH_neg : meromorphicOrderAt (lahiriAux F G) z < 0 := by
    by_contra hnn
    push Not at hnn
    have h0 : valueDivisor (lahiriAux F G) ⊤ z = 0 := by
      rw [valueDivisor_top, Function.locallyFinsuppWithin.negPart_apply, negPart_def,
        divisor_apply hHm.meromorphicOn (mem_univ z)]
      by_cases htopH : meromorphicOrderAt (lahiriAux F G) z = ⊤
      · simp [htopH]
      · lift meromorphicOrderAt (lahiriAux F G) z to ℤ using htopH with d hd
        have hd_nn : 0 ≤ d := by exact_mod_cast hnn
        simp only [WithTop.untop₀_coe]
        omega
    exact hpoleH h0
  by_cases hm1F : 0 < valueMultiplicity F 1 z
  · have hm1G : 0 < valueMultiplicity G 1 z := (h1_iff z).mp hm1F
    by_cases heq1 : valueMultiplicity F 1 z = valueMultiplicity G 1 z
    · exfalso
      have hordF := meromorphicOrderAt_sub_one_of_valueMultiplicity_one_pos hF hm1F
      have hordG := meromorphicOrderAt_sub_one_of_valueMultiplicity_one_pos hG hm1G
      rw [← heq1] at hordG
      have hnn := (meromorphicOrderAt_lahiriAux_of_eq_order hF hG
        (Nat.cast_ne_zero.mpr hm1F.ne') hordF hordG).1
      exact not_lt_of_ge hnn hordH_neg
    · have hdm1 : diffMultDivisor 1 F G z = 1 := by
        rw [diffMultDivisor_apply, ite_eq_left ⟨hm1F, hm1G, heq1⟩]
      omega
  · have hm1F0 : valueMultiplicity F 1 z = 0 := by omega
    have hm1G0 : valueMultiplicity G 1 z = 0 := by
      by_contra hne; exact hm1F ((h1_iff z).mpr (Nat.pos_of_ne_zero hne))
    by_cases hmpF : 0 < valueMultiplicity F ⊤ z
    · have hmpG : 0 < valueMultiplicity G ⊤ z := (htop_iff z).mp hmpF
      by_cases heqp : valueMultiplicity F ⊤ z = valueMultiplicity G ⊤ z
      · exfalso
        have hordF := meromorphicOrderAt_sub_one_of_valueMultiplicity_top_pos hF hmpF
        have hordG := meromorphicOrderAt_sub_one_of_valueMultiplicity_top_pos hG hmpG
        rw [← heqp] at hordG
        have hd_ne : -(valueMultiplicity F ⊤ z : ℤ) ≠ 0 := by omega
        have hnn := (meromorphicOrderAt_lahiriAux_of_eq_order hF hG hd_ne hordF hordG).1
        exact not_lt_of_ge hnn hordH_neg
      · have hdmp : diffMultDivisor ⊤ F G z = 1 := by
          rw [diffMultDivisor_apply, ite_eq_left ⟨hmpF, hmpG, heqp⟩]
        omega
    · have hmpF0 : valueMultiplicity F ⊤ z = 0 := by omega
      have hmpG0 : valueMultiplicity G ⊤ z = 0 := by
        by_contra hne; exact hmpF ((htop_iff z).mpr (Nat.pos_of_ne_zero hne))
      have hpole_or : meromorphicOrderAt (lahiriAuxTerm F) z < 0 ∨
          meromorphicOrderAt (lahiriAuxTerm G) z < 0 := by
        by_contra hboth
        push Not at hboth
        have heq : lahiriAux F G = lahiriAuxTerm F + fun w ↦ -lahiriAuxTerm G w := by
          ext w; simp [lahiriAux_apply, sub_eq_add_neg]
        have h2 : 0 ≤ meromorphicOrderAt (fun w ↦ -lahiriAuxTerm G w) z := by
          change 0 ≤ meromorphicOrderAt (-lahiriAuxTerm G) z
          rw [← meromorphicOrderAt_neg]
          exact hboth.2
        have hnn : 0 ≤ meromorphicOrderAt (lahiriAux F G) z := by
          rw [heq]
          exact (le_min hboth.1 h2).trans
            (meromorphicOrderAt_add (Meromorphic.lahiriAuxTerm hF.meromorphic z)
              (Meromorphic.lahiriAuxTerm hG.meromorphic z).neg)
        exact not_lt_of_ge hnn hordH_neg
      rcases hpole_or with hpF | hpG
      · have hF_case := zero_ge_two_or_extraDerivZero_of_pole_lahiriAuxTerm hF hm1F0 hmpF0 hpF
        omega
      · have hG_case := zero_ge_two_or_extraDerivZero_of_pole_lahiriAuxTerm hG hm1G0 hmpG0 hpG
        omega

/-! ### Section 4: Section 2 Counting Inequalities Involving `lahiriAux` -/

/-- Symmetry of `commonSimpleOneCounting`. -/
theorem commonSimpleOneCounting_comm (F G : ℂ → ℂ) :
    commonSimpleOneCounting F G = commonSimpleOneCounting G F := by
  rw [commonSimpleOneCounting_def, commonSimpleOneCounting_def]
  congr 1
  ext z
  simp only [commonSimpleOneDivisor_apply, and_comm]

/-- **Common simple `1`-point bound (`\label{lem3.6}`, Yi 1999)**: if `F` and `G` share `(1, 0)`
and `lahiriAux F G` is not codiscretely zero, then
$N_E^{1)}(r, 1; F) \le N(r, \infty; H) + S(r, F) + S(r, G)$. -/
theorem commonSimpleOneCounting_le_logCounting_lahiriAux {F G : ℂ → ℂ}
    (hshare : SharesWithWeight 1 0 F G)
    (hH : ¬ (lahiriAux F G =ᶠ[codiscrete ℂ] 0)) :
    ∃ S₁ S₂ : ℝ → ℝ, IsSmallError F S₁ ∧ IsSmallError G S₂ ∧ ∀ᶠ r in atTop,
      commonSimpleOneCounting F G r ≤ logCounting (lahiriAux F G) ⊤ r + S₁ r + S₂ r := by
  obtain ⟨hF, hG, _⟩ := sharesIM_iff.mp hshare.sharesIM
  have hHm : Meromorphic (lahiriAux F G) := Meromorphic.lahiriAux hF.meromorphic hG.meromorphic
  obtain ⟨S₁, S₂, hS₁, hS₂, hprox⟩ := isSmallError_proximity_lahiriAux hF hG
  set C := max |Real.log ‖lahiriAux F G 0‖|
    |Real.log ‖meromorphicTrailingCoeffAt (lahiriAux F G) 0‖|
  refine ⟨fun r ↦ S₁ r + C, S₂, hS₁.add (hF.isSmallError_const C), hS₂, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hprox] with r hr1 hrp
  have hdiv_le := commonSimpleOneDivisor_le_valueDivisor_lahiriAux_zero hF hG hH
  have hN_le := Function.locallyFinsuppWithin.logCounting_le hdiv_le hr1
  rw [← commonSimpleOneCounting_def, logCounting_valueDivisor] at hN_le
  have hfmt := (abs_le.mp (characteristic_sub_characteristic_inv_le hHm (R := r))).1
  have hN0_le_T : logCounting (lahiriAux F G) 0 r ≤ characteristic (lahiriAux F G)⁻¹ ⊤ r := by
    have hp : 0 ≤ proximity (lahiriAux F G)⁻¹ ⊤ r := proximity_nonneg r
    rw [← logCounting_inv]
    simp only [characteristic, Pi.add_apply]
    linarith
  have hTH : characteristic (lahiriAux F G) ⊤ r =
      proximity (lahiriAux F G) ⊤ r + logCounting (lahiriAux F G) ⊤ r := rfl
  linarith

/-- Symmetric form of `\label{lem3.6}` for `commonSimpleOneCounting G F`. -/
theorem commonSimpleOneCounting_symm_le_logCounting_lahiriAux {F G : ℂ → ℂ}
    (hshare : SharesWithWeight 1 0 F G)
    (hH : ¬ (lahiriAux F G =ᶠ[codiscrete ℂ] 0)) :
    ∃ S₁ S₂ : ℝ → ℝ, IsSmallError F S₁ ∧ IsSmallError G S₂ ∧ ∀ᶠ r in atTop,
      commonSimpleOneCounting G F r ≤ logCounting (lahiriAux F G) ⊤ r + S₁ r + S₂ r := by
  rw [← commonSimpleOneCounting_comm]
  exact commonSimpleOneCounting_le_logCounting_lahiriAux hshare hH

/-- When `F` and `G` share `(1, 1)`, simple `1`-points of `F`, simple `1`-points of `G`, and
common simple `1`-points coincide. -/
theorem simpleValueCounting_eq_commonSimpleOneCounting_of_sharesWithWeight_one {F G : ℂ → ℂ}
    (hshare : SharesWithWeight 1 1 F G) :
    simpleValueCounting F 1 = commonSimpleOneCounting F G ∧
      simpleValueCounting G 1 = commonSimpleOneCounting F G := by
  obtain ⟨_, _, h1_iff⟩ := sharesIM_iff.mp hshare.sharesIM
  have heq : ∀ z : ℂ, valueMultiplicity F 1 z = 1 ↔ valueMultiplicity G 1 z = 1 := fun z ↦ by
    have hz := (sharesWithWeight_iff.mp hshare).2.2 z
    change weightedMultiplicity ((1 : ℕ) : WithTop ℕ) F 1 z =
      weightedMultiplicity ((1 : ℕ) : WithTop ℕ) G 1 z at hz
    constructor
    · intro hmF
      have hmG_pos : 0 < valueMultiplicity G 1 z := (h1_iff z).mp (hmF ▸ zero_lt_one)
      rw [weightedMultiplicity_coe_of_pos 1 (hmF ▸ zero_lt_one),
        weightedMultiplicity_coe_of_pos 1 hmG_pos, hmF] at hz
      omega
    · intro hmG
      have hmF_pos : 0 < valueMultiplicity F 1 z := (h1_iff z).mpr (hmG ▸ zero_lt_one)
      rw [weightedMultiplicity_coe_of_pos 1 hmF_pos,
        weightedMultiplicity_coe_of_pos 1 (hmG ▸ zero_lt_one), hmG] at hz
      omega
  constructor
  · rw [simpleValueCounting_def, restrictedValueCounting_def, commonSimpleOneCounting_def]
    congr 1; ext z
    rw [restrictedValueDivisor_apply, commonSimpleOneDivisor_apply]
    by_cases hF1 : valueMultiplicity F 1 z = 1
    · have hG1 : valueMultiplicity G 1 z = 1 := (heq z).mp hF1
      simp [hF1, hG1]
    · simp [hF1]
  · rw [simpleValueCounting_def, restrictedValueCounting_def, commonSimpleOneCounting_def]
    congr 1; ext z
    rw [restrictedValueDivisor_apply, commonSimpleOneDivisor_apply]
    by_cases hG1 : valueMultiplicity G 1 z = 1
    · have hF1 : valueMultiplicity F 1 z = 1 := (heq z).mpr hG1
      simp [hF1, hG1]
    · simp [hG1]

/-- **Simple `1`-point equality and bound (`\label{lem3.1}`, Lahiri 2001)**: if `F` and `G` share
`(1, 1)` and `lahiriAux F G` is not codiscretely zero, then
$N(r, 1; F \mid = 1) = N(r, 1; G \mid = 1) \le N(r, H) + S(r, F) + S(r, G)$. -/
theorem simpleValueCounting_one_eq_and_le_logCounting_lahiriAux {F G : ℂ → ℂ}
    (hshare : SharesWithWeight 1 1 F G)
    (hH : ¬ (lahiriAux F G =ᶠ[codiscrete ℂ] 0)) :
    (∀ r : ℝ, simpleValueCounting F 1 r = simpleValueCounting G 1 r) ∧
      ∃ S₁ S₂ : ℝ → ℝ, IsSmallError F S₁ ∧ IsSmallError G S₂ ∧ ∀ᶠ r in atTop,
        simpleValueCounting F 1 r ≤ logCounting (lahiriAux F G) ⊤ r + S₁ r + S₂ r := by
  obtain ⟨hF_eq, hG_eq⟩ :=
    simpleValueCounting_eq_commonSimpleOneCounting_of_sharesWithWeight_one hshare
  refine ⟨fun r ↦ by rw [hF_eq, hG_eq], ?_⟩
  rw [hF_eq]
  exact commonSimpleOneCounting_le_logCounting_lahiriAux
    (hshare.mono (by decide : (0 : WithTop ℕ) ≤ 1)) hH

/-- Sharp reduced-zero-counting pole bound for `lahiriAux F G` when `F` and `G` share `(1, 0)` and
`(∞, 0)` (used directly in `main.tex:254, 260`). -/
theorem logCounting_lahiriAux_le_reducedGe {F G : ℂ → ℂ}
    (h1 : SharesWithWeight 1 0 F G) (htop : SharesWithWeight ⊤ 0 F G) {r : ℝ} (hr : 1 ≤ r) :
    logCounting (lahiriAux F G) ⊤ r ≤
      reducedGeValueCounting F 0 2 r + reducedGeValueCounting G 0 2 r +
        diffMultCounting 1 F G r + diffMultCounting ⊤ F G r +
        reducedExtraDerivZeroCounting F r + reducedExtraDerivZeroCounting G r := by
  have hle :=
    Function.locallyFinsuppWithin.logCounting_le (valueDivisor_lahiriAux_top_le h1 htop) hr
  simpa only [map_add, Pi.add_apply, logCounting_valueDivisor, ← reducedGeValueCounting_def,
    ← reducedRestrictedValueCounting_def, ← diffMultCounting_def,
    ← reducedExtraDerivZeroCounting_def] using hle

/-- **Pole counting bound for `lahiriAux F G` (`\label{lem3.3}`, Lahiri–Banerjee 2006)**: if `F`
and `G` share `(1, 0)` and `(∞, 0)`, then
$N(r, H) \le N(r, 0; F \mid \ge 2) + N(r, 0; G \mid \ge 2) + \overline{N}_*(r, 1; F, G) +
\overline{N}_*(r, \infty; F, G) + \overline{N}_0(r, 0; F') + \overline{N}_0(r, 0; G') +
S(r, F) + S(r, G)$. -/
theorem logCounting_lahiriAux_le {F G : ℂ → ℂ}
    (h1 : SharesWithWeight 1 0 F G) (htop : SharesWithWeight ⊤ 0 F G) :
    ∃ S₁ S₂ : ℝ → ℝ, IsSmallError F S₁ ∧ IsSmallError G S₂ ∧ ∀ᶠ r in atTop,
      logCounting (lahiriAux F G) ⊤ r ≤
        geValueCounting F 0 2 r + geValueCounting G 0 2 r +
          diffMultCounting 1 F G r + diffMultCounting ⊤ F G r +
          reducedExtraDerivZeroCounting F r + reducedExtraDerivZeroCounting G r +
          S₁ r + S₂ r := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, IsSmallError.zero F, IsSmallError.zero G, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
  have hsharp := logCounting_lahiriAux_le_reducedGe h1 htop hr1
  have hredF : reducedGeValueCounting F 0 2 r ≤ geValueCounting F 0 2 r := by
    rw [reducedGeValueCounting_def, reducedRestrictedValueCounting_def,
      geValueCounting_def, restrictedValueCounting_def]
    refine Function.locallyFinsuppWithin.logCounting_le (fun z ↦ ?_) hr1
    rw [reducedRestrictedValueDivisor_apply, restrictedValueDivisor_apply]
    split_ifs with hF2
    · exact_mod_cast (show 1 ≤ valueMultiplicity F 0 z by linarith [hF2.2])
    · exact le_rfl
  have hredG : reducedGeValueCounting G 0 2 r ≤ geValueCounting G 0 2 r := by
    rw [reducedGeValueCounting_def, reducedRestrictedValueCounting_def,
      geValueCounting_def, restrictedValueCounting_def]
    refine Function.locallyFinsuppWithin.logCounting_le (fun z ↦ ?_) hr1
    rw [reducedRestrictedValueDivisor_apply, restrictedValueDivisor_apply]
    split_ifs with hG2
    · exact_mod_cast (show 1 ≤ valueMultiplicity G 0 z by linarith [hG2.2])
    · exact le_rfl
  linarith

/-! ### Section 5: Counterexample, Non-Vacuity, and Sharp Repair for `\label{lem3.11}` -/

/-- Rational witness $F(z) = 1 + \frac{z}{2 z^2 - 1}$ for the counterexample to the unrepaired
statement of `\label{lem3.11}`. -/
noncomputable def lemma211CounterexampleF (z : ℂ) : ℂ :=
  1 + z / (2 * z ^ 2 - 1)

/-- Transcendental entire witness $G(z) = 1 + z e^{z^2}$ for the counterexample to the unrepaired
statement of `\label{lem3.11}`. -/
noncomputable def lemma211CounterexampleG (z : ℂ) : ℂ :=
  1 + z * Complex.exp (z ^ 2)

private lemma meromorphic_lemma211CounterexampleF : Meromorphic lemma211CounterexampleF := by
  unfold lemma211CounterexampleF
  exact (Meromorphic.const 1).fun_add
    (Meromorphic.id.fun_div
      (((Meromorphic.const 2).fun_mul (Meromorphic.id.fun_pow (n := 2))).fun_sub
        (Meromorphic.const 1)))

private lemma differentiable_lemma211CounterexampleG :
    Differentiable ℂ lemma211CounterexampleG := by
  unfold lemma211CounterexampleG
  fun_prop

private lemma isNonConstantMeromorphic_lemma211CounterexampleF :
    IsNonConstantMeromorphic lemma211CounterexampleF := by
  refine isNonConstantMeromorphic_iff.mpr ⟨meromorphic_lemma211CounterexampleF, ?_⟩
  rintro ⟨w, hw⟩
  have hcontF : ContinuousAt lemma211CounterexampleF 0 := by
    unfold lemma211CounterexampleF
    have hden : (2 : ℂ) * 0 ^ 2 - 1 ≠ 0 := by norm_num
    fun_prop (disch := exact hden)
  have hcontF1 : ContinuousAt lemma211CounterexampleF 1 := by
    unfold lemma211CounterexampleF
    have hden : (2 : ℂ) * 1 ^ 2 - 1 ≠ 0 := by norm_num
    fun_prop (disch := exact hden)
  have h0 : lemma211CounterexampleF 0 = w := by
    have hnhds : lemma211CounterexampleF =ᶠ[𝓝[≠] 0] fun _ ↦ w :=
      mem_codiscrete_iff_forall_mem_nhdsNE.mp hw 0
    exact tendsto_nhds_unique hcontF.continuousWithinAt.tendsto
      (tendsto_const_nhds.congr' hnhds.symm)
  have h1 : lemma211CounterexampleF 1 = w := by
    have hnhds : lemma211CounterexampleF =ᶠ[𝓝[≠] 1] fun _ ↦ w :=
      mem_codiscrete_iff_forall_mem_nhdsNE.mp hw 1
    exact tendsto_nhds_unique hcontF1.continuousWithinAt.tendsto
      (tendsto_const_nhds.congr' hnhds.symm)
  have hv0 : lemma211CounterexampleF 0 = 1 := by norm_num [lemma211CounterexampleF]
  have hv1 : lemma211CounterexampleF 1 = 2 := by norm_num [lemma211CounterexampleF]
  have h12 : (1 : ℂ) = 2 := hv0.symm.trans (h0.trans (h1.symm.trans hv1))
  norm_num at h12

private lemma isNonConstantMeromorphic_lemma211CounterexampleG :
    IsNonConstantMeromorphic lemma211CounterexampleG := by
  refine IsNonConstantEntire.isNonConstantMeromorphic
    (isNonConstantEntire_iff.mpr ⟨differentiable_lemma211CounterexampleG, ?_⟩)
  rintro ⟨w, hw⟩
  have h0 := hw 0
  have h1 := hw 1
  simp only [lemma211CounterexampleG, zero_mul, add_zero, one_pow, one_mul] at h0 h1
  subst h0
  have hexp0 : Complex.exp 1 = 0 := add_left_cancel (h1.trans (add_zero 1).symm)
  exact Complex.exp_ne_zero 1 hexp0

private lemma valueMultiplicity_one_lemma211CounterexampleF (z : ℂ) :
    valueMultiplicity lemma211CounterexampleF 1 z = if z = 0 then 1 else 0 := by
  have h1 : (1 : WithTop ℂ) = ((1 : ℂ) : WithTop ℂ) := rfl
  have hsub : (fun w ↦ lemma211CounterexampleF w - 1) = fun w ↦ w / (2 * w ^ 2 - 1) := by
    ext w; simp [lemma211CounterexampleF]
  have hm : Meromorphic (fun w : ℂ ↦ w / (2 * w ^ 2 - 1)) :=
    Meromorphic.id.fun_div
      (((Meromorphic.const 2).fun_mul (Meromorphic.id.fun_pow (n := 2))).fun_sub
        (Meromorphic.const 1))
  rw [valueMultiplicity_def, h1, valueDivisor_coe, hsub,
    Function.locallyFinsuppWithin.posPart_apply, posPart_def,
    divisor_apply hm.meromorphicOn (mem_univ z)]
  by_cases hz0 : z = 0
  · subst hz0
    have hord : meromorphicOrderAt (fun w : ℂ ↦ w / (2 * w ^ 2 - 1)) 0 = (1 : ℤ) := by
      rw [meromorphicOrderAt_eq_int_iff (hm 0)]
      refine ⟨fun w ↦ (2 * w ^ 2 - 1)⁻¹, ?_, by norm_num, ?_⟩
      · have hden : (2 : ℂ) * 0 ^ 2 - 1 ≠ 0 := by norm_num
        fun_prop (disch := exact hden)
      · filter_upwards with w
        simp [div_eq_mul_inv]
    rw [hord]
    simp
  · rw [ite_eq_right hz0]
    by_cases hden : 2 * z ^ 2 - 1 = 0
    · have hord_m1 : meromorphicOrderAt (fun w : ℂ ↦ w / (2 * w ^ 2 - 1)) z =
          ((-1 : ℤ) : WithTop ℤ) := by
        rw [meromorphicOrderAt_eq_int_iff (hm z)]
        have hz2 : 2 * (z + z) ≠ 0 := by
          intro h0
          have : z = 0 := by linear_combination (1 / 4 : ℂ) * h0
          exact hz0 this
        refine ⟨fun w ↦ w / (2 * (w + z)), by fun_prop (disch := exact hz2),
          div_ne_zero hz0 hz2, ?_⟩
        filter_upwards [eventually_mem_nhdsWithin] with w hmem
        have hwz : w - z ≠ 0 := sub_ne_zero.mpr hmem
        have hsq : 2 * w ^ 2 - 1 = 2 * (w + z) * (w - z) := by linear_combination hden
        simp only [smul_eq_mul, zpow_neg_one, hsq]
        field_simp [hwz]
      rw [hord_m1]
      simp
    · have han : AnalyticAt ℂ (fun w : ℂ ↦ w / (2 * w ^ 2 - 1)) z := by
        fun_prop (disch := exact hden)
      have hnz : (fun w : ℂ ↦ w / (2 * w ^ 2 - 1)) z ≠ 0 := div_ne_zero hz0 hden
      have hord : meromorphicOrderAt (fun w : ℂ ↦ w / (2 * w ^ 2 - 1)) z = (0 : ℤ) := by
        rw [meromorphicOrderAt_eq_int_iff han.meromorphicAt]
        exact ⟨_, han, hnz, Eventually.of_forall fun w ↦ by simp⟩
      rw [hord]
      simp

private lemma valueMultiplicity_one_lemma211CounterexampleG (z : ℂ) :
    valueMultiplicity lemma211CounterexampleG 1 z = if z = 0 then 1 else 0 := by
  have h1 : (1 : WithTop ℂ) = ((1 : ℂ) : WithTop ℂ) := rfl
  have hsub : (fun w ↦ lemma211CounterexampleG w - 1) = fun w ↦ w * Complex.exp (w ^ 2) := by
    ext w; simp [lemma211CounterexampleG]
  have hm : Meromorphic (fun w : ℂ ↦ w * Complex.exp (w ^ 2)) := by
    refine meromorphicOn_univ.mp ?_
    exact ((Differentiable.mul differentiable_id
      (Complex.differentiable_exp.comp (differentiable_id.pow 2))
      ).differentiableOn.analyticOnNhd isOpen_univ).meromorphicOn
  rw [valueMultiplicity_def, h1, valueDivisor_coe, hsub,
    Function.locallyFinsuppWithin.posPart_apply, posPart_def,
    divisor_apply hm.meromorphicOn (mem_univ z)]
  by_cases hz0 : z = 0
  · subst hz0
    have hord : meromorphicOrderAt (fun w : ℂ ↦ w * Complex.exp (w ^ 2)) 0 = (1 : ℤ) := by
      rw [meromorphicOrderAt_eq_int_iff (hm 0)]
      refine ⟨fun w ↦ Complex.exp (w ^ 2), by fun_prop, Complex.exp_ne_zero _, ?_⟩
      filter_upwards with w
      simp
    rw [hord]
    simp
  · rw [ite_eq_right hz0]
    have han : AnalyticAt ℂ (fun w : ℂ ↦ w * Complex.exp (w ^ 2)) z := by fun_prop
    have hnz : (fun w : ℂ ↦ w * Complex.exp (w ^ 2)) z ≠ 0 :=
      mul_ne_zero hz0 (Complex.exp_ne_zero _)
    have hord : meromorphicOrderAt (fun w : ℂ ↦ w * Complex.exp (w ^ 2)) z = (0 : ℤ) := by
      rw [meromorphicOrderAt_eq_int_iff han.meromorphicAt]
      exact ⟨_, han, hnz, Eventually.of_forall fun w ↦ by simp⟩
    rw [hord]
    simp

/-- Codiscrete evaluation
`lahiriAux lemma211CounterexampleF lemma211CounterexampleG =ᶠ[codiscrete ℂ] fun z ↦ 2 * z`. -/
private lemma lahiriAux_lemma211Counterexample_eventuallyEq :
    lahiriAux lemma211CounterexampleF lemma211CounterexampleG =ᶠ[codiscrete ℂ]
      fun z : ℂ ↦ 2 * z := by
  have hF := isNonConstantMeromorphic_lemma211CounterexampleF
  have hG := isNonConstantMeromorphic_lemma211CounterexampleG
  let P : ℂ[X] := Polynomial.X * (2 * Polynomial.X ^ 2 - 1) * (2 * Polynomial.X ^ 2 + 1)
  have hP_ne : P ≠ 0 := by
    intro h0
    have h1 := congrArg (Polynomial.eval (1 : ℂ)) h0
    norm_num [P] at h1
  let U : Set ℂ := {z : ℂ | P.eval z ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage P.continuous
  have hU_cod : U ∈ codiscrete ℂ := by
    rw [mem_codiscrete_iff_forall_mem_nhdsNE]
    intro z
    have hfin : ({w : ℂ | P.eval w = 0} \ {z}).Finite :=
      (P.roots.toFinset.finite_toSet.subset fun w hw ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP_ne]; exact hw).subset sdiff_subset
    exact mem_of_superset
      (inter_mem_nhdsWithin _ (hfin.isClosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl))
      fun w ⟨hwz, hwc⟩ ↦ fun h0 ↦ hwc ⟨h0, hwz⟩
  filter_upwards [lahiriAuxTerm_eventuallyEq_logDeriv hF,
    lahiriAuxTerm_eventuallyEq_logDeriv hG, hU_cod] with z hzF hzG hzU
  have hPz : z * (2 * z ^ 2 - 1) * (2 * z ^ 2 + 1) ≠ 0 := by
    simpa [U, P, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X] using hzU
  have hz0 : z ≠ 0 := fun h ↦ hPz (by simp [h])
  have hz_m1 : 2 * z ^ 2 - 1 ≠ 0 := fun h ↦ hPz (by rw [h]; simp)
  have hz_p1 : 2 * z ^ 2 + 1 ≠ 0 := fun h ↦ hPz (by rw [h]; simp)
  set uF : ℂ → ℂ := fun w ↦ (lemma211CounterexampleF w - 1)⁻¹
  set uG : ℂ → ℂ := fun w ↦ (lemma211CounterexampleG w - 1)⁻¹
  have huF_nhds : uF =ᶠ[𝓝 z] fun w ↦ 2 * w - w⁻¹ := by
    filter_upwards [hU_open.mem_nhds hzU] with w hwU
    have hPw : w * (2 * w ^ 2 - 1) * (2 * w ^ 2 + 1) ≠ 0 := by
      simpa [U, P, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X] using hwU
    have hw0 : w ≠ 0 := fun h ↦ hPw (by simp [h])
    have hw_m1 : 2 * w ^ 2 - 1 ≠ 0 := fun h ↦ hPw (by rw [h]; simp)
    dsimp [uF, lemma211CounterexampleF]
    rw [add_sub_cancel_left]
    field_simp [hw0, hw_m1]
  have hduF_nhds : deriv uF =ᶠ[𝓝 z] fun w ↦ 2 + (w ^ 2)⁻¹ := by
    filter_upwards [huF_nhds.eventuallyEq_nhds, hU_open.mem_nhds hzU] with w hwu hwU
    have hPw : w * (2 * w ^ 2 - 1) * (2 * w ^ 2 + 1) ≠ 0 := by
      simpa [U, P, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X] using hwU
    have hw0 : w ≠ 0 := fun h ↦ hPw (by simp [h])
    rw [hwu.deriv_eq]
    have hd1 : HasDerivAt (fun u : ℂ ↦ 2 * u) 2 w := by simpa using (hasDerivAt_id w).const_mul 2
    have hd2 : HasDerivAt (fun u : ℂ ↦ u⁻¹) (-(w ^ 2)⁻¹) w := hasDerivAt_inv hw0
    rw [(hd1.fun_sub hd2).deriv, sub_neg_eq_add]
  have hduFz : deriv uF z = 2 + (z ^ 2)⁻¹ := hduF_nhds.self_of_nhds
  have hduFz_ne : deriv uF z ≠ 0 := by
    rw [hduFz]
    intro h0
    have : 2 * z ^ 2 + 1 = 0 := by
      have hmul : (2 + (z ^ 2)⁻¹) * z ^ 2 = 0 * z ^ 2 := congrArg (· * z ^ 2) h0
      rw [add_mul, inv_mul_cancel₀ (pow_ne_zero 2 hz0), zero_mul] at hmul
      exact hmul
    exact hz_p1 this
  have huG_nhds : uG =ᶠ[𝓝 z] fun w ↦ w⁻¹ * Complex.exp (-(w ^ 2)) := by
    filter_upwards [hU_open.mem_nhds hzU] with w hwU
    have hPw : w * (2 * w ^ 2 - 1) * (2 * w ^ 2 + 1) ≠ 0 := by
      simpa [U, P, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X] using hwU
    have hw0 : w ≠ 0 := fun h ↦ hPw (by simp [h])
    dsimp [uG, lemma211CounterexampleG]
    rw [add_sub_cancel_left, mul_inv_rev, ← Complex.exp_neg, mul_comm]
  have hduG_nhds : deriv uG =ᶠ[𝓝 z] fun w ↦ -Complex.exp (-(w ^ 2)) * deriv uF w := by
    filter_upwards [huG_nhds.eventuallyEq_nhds, hduF_nhds, hU_open.mem_nhds hzU]
      with w hwu hduFw hwU
    have hPw : w * (2 * w ^ 2 - 1) * (2 * w ^ 2 + 1) ≠ 0 := by
      simpa [U, P, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X] using hwU
    have hw0 : w ≠ 0 := fun h ↦ hPw (by simp [h])
    rw [hwu.deriv_eq, hduFw]
    have hd_inv : HasDerivAt (fun u : ℂ ↦ u⁻¹) (-(w ^ 2)⁻¹) w := hasDerivAt_inv hw0
    have hd_exp : HasDerivAt (fun u : ℂ ↦ Complex.exp (-(u ^ 2)))
        (Complex.exp (-(w ^ 2)) * (-(2 * w ^ (2 - 1) * 1))) w :=
      (((hasDerivAt_id w).fun_pow 2).fun_neg).cexp
    rw [(hd_inv.fun_mul hd_exp).deriv]
    field_simp [hw0]
    ring
  have hduGz : deriv uG z = -Complex.exp (-(z ^ 2)) * deriv uF z := hduG_nhds.self_of_nhds
  have hduFa : AnalyticAt ℂ (deriv uF) z := by
    have han : AnalyticAt ℂ (fun w : ℂ ↦ 2 + (w ^ 2)⁻¹) z := by
      have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
      fun_prop (disch := exact hz2)
    exact han.congr hduF_nhds.symm
  have hddGz : deriv (deriv uG) z =
      (2 * z * Complex.exp (-(z ^ 2))) * deriv uF z +
        (-Complex.exp (-(z ^ 2))) * deriv (deriv uF) z := by
    rw [hduG_nhds.deriv_eq]
    have hd_neg_exp : HasDerivAt (fun u : ℂ ↦ -Complex.exp (-(u ^ 2)))
        (-(Complex.exp (-(z ^ 2)) * (-(2 * z ^ (2 - 1) * 1)))) z :=
      ((((hasDerivAt_id z).fun_pow 2).fun_neg).cexp).fun_neg
    rw [(hd_neg_exp.fun_mul hduFa.differentiableAt.hasDerivAt).deriv]
    ring
  have hexp_ne : Complex.exp (-(z ^ 2)) ≠ 0 := Complex.exp_ne_zero _
  rw [lahiriAux_apply, hzF, hzG]
  change logDeriv (deriv uF) z - logDeriv (deriv uG) z = 2 * z
  rw [logDeriv_apply, logDeriv_apply, hduGz, hddGz]
  field_simp [hduFz_ne, hexp_ne]
  ring

/-- Standing-hypothesis non-vacuity witness for `\label{lem3.11}`: the functions
`lemma211CounterexampleF` and `lemma211CounterexampleG` are non-constant meromorphic functions
sharing `(1, 0)` (indeed `1` CM) whose auxiliary function `lahiriAux` is not codiscretely zero. -/
theorem lemma211Counterexample_hypotheses :
    SharesWithWeight 1 0 lemma211CounterexampleF lemma211CounterexampleG ∧
      ¬ (lahiriAux lemma211CounterexampleF lemma211CounterexampleG =ᶠ[codiscrete ℂ] 0) := by
  have hshareCM : SharesCM 1 lemma211CounterexampleF lemma211CounterexampleG :=
    sharesCM_iff.mpr
      ⟨isNonConstantMeromorphic_lemma211CounterexampleF,
        isNonConstantMeromorphic_lemma211CounterexampleG,
        fun z ↦ by
          rw [valueMultiplicity_one_lemma211CounterexampleF,
            valueMultiplicity_one_lemma211CounterexampleG]⟩
  refine ⟨hshareCM.sharesWithWeight 0, fun h0 ↦ ?_⟩
  have h2z : (fun z : ℂ ↦ 2 * z) =ᶠ[codiscrete ℂ] (fun _ : ℂ ↦ (0 : ℂ)) :=
    lahiriAux_lemma211Counterexample_eventuallyEq.symm.trans h0
  have hv1 := eq_of_continuous_of_eventuallyEq_codiscrete
    (continuous_const.mul continuous_id) continuous_const h2z 1
  have hre := congrArg Complex.re hv1
  norm_num at hre

private lemma characteristic_id_eq_log {r : ℝ} (hr1 : 1 ≤ r) :
    characteristic (id : ℂ → ℂ) ⊤ r = Real.log r := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hdiv_neg : (divisor (id : ℂ → ℂ) univ)⁻ = 0 := by
    ext z
    rw [Function.locallyFinsuppWithin.negPart_apply, negPart_def,
      divisor_apply Meromorphic.id.meromorphicOn (mem_univ z)]
    have hnn : 0 ≤ meromorphicOrderAt (id : ℂ → ℂ) z := analyticAt_id.meromorphicOrderAt_nonneg
    have hntop : meromorphicOrderAt (id : ℂ → ℂ) z ≠ ⊤ := fun htop ↦ by
      have hid0 := (Meromorphic.id.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp
        ⟨z, htop⟩
      have h1 := eq_of_continuous_of_eventuallyEq_codiscrete continuous_id continuous_const hid0 1
      exact one_ne_zero h1
    lift meromorphicOrderAt (id : ℂ → ℂ) z to ℤ using hntop with d hd
    have hd_nn : 0 ≤ d := by exact_mod_cast hnn
    simp only [WithTop.untop₀_coe]
    change max (-d) 0 = 0
    omega
  have hN0 : logCounting (id : ℂ → ℂ) ⊤ r = 0 := by
    rw [ValueDistribution.logCounting_top, hdiv_neg, map_zero]; rfl
  have hm : proximity (id : ℂ → ℂ) ⊤ r = Real.log r := by
    rw [proximity_top]
    have hcongr : Set.EqOn (fun z : ℂ ↦ log⁺ ‖id z‖) (fun _ ↦ Real.log r) (sphere (0 : ℂ) |r|) := by
      intro z hz
      have hzr : ‖z‖ = r := by simpa [abs_of_pos hr_pos] using hz
      dsimp only [id]
      rw [hzr, posLog_eq_log (by rw [abs_of_nonneg hr_pos.le]; exact hr1)]
    rw [circleAverage_congr_sphere hcongr, circleAverage_const]
  simp only [characteristic, Pi.add_apply, hm, hN0, add_zero]

/-- **Counterexample to the unrepaired self-error statement of `\label{lem3.11}`**: there exist
two non-constant meromorphic functions `F` and `G` sharing `(1, 0)` with
`¬ (lahiriAux F G =ᶠ[codiscrete ℂ] 0)` for which $N_E^{1)}(r, 1; F) \le N(r, \infty; H) +
S(r, F) + S(r, H)$ fails for every choice of `IsSmallError F` and `IsSmallError H` error terms. -/
theorem not_commonSimpleOneCounting_le_logCounting_lahiriAux_self :
    ∃ F G : ℂ → ℂ,
      SharesWithWeight 1 0 F G ∧
      ¬ (lahiriAux F G =ᶠ[codiscrete ℂ] 0) ∧
      ¬ ∃ S₁ S₂ : ℝ → ℝ,
          IsSmallError F S₁ ∧ IsSmallError (lahiriAux F G) S₂ ∧
          ∀ᶠ r in atTop,
            commonSimpleOneCounting F G r ≤
              logCounting (lahiriAux F G) ⊤ r + S₁ r + S₂ r := by
  set F := lemma211CounterexampleF
  set G := lemma211CounterexampleG
  set H := lahiriAux F G
  obtain ⟨hshare, hH_nz⟩ := lemma211Counterexample_hypotheses
  refine ⟨F, G, hshare, hH_nz, ?_⟩
  rintro ⟨S₁, S₂, hS₁, hS₂, hev_le⟩
  have hdiv_cso : commonSimpleOneDivisor F G = Function.locallyFinsuppWithin.single 0 1 := by
    ext z
    rw [commonSimpleOneDivisor_apply, valueMultiplicity_one_lemma211CounterexampleF,
      valueMultiplicity_one_lemma211CounterexampleG,
      Function.locallyFinsuppWithin.single_apply]
    by_cases hz : z = 0 <;> simp [hz]
  have hcso_eq : ∀ r : ℝ, 1 ≤ r → commonSimpleOneCounting F G r = Real.log r := fun r hr1 ↦ by
    rw [commonSimpleOneCounting_def, hdiv_cso,
      Function.locallyFinsuppWithin.logCounting_single_eq_log_sub_const
        (by simpa using zero_le_one.trans hr1)]
    simp
  have hNH_zero : ∀ r : ℝ, 1 ≤ r → logCounting H ⊤ r = 0 := fun r hr1 ↦ by
    have hdiv_eq : valueDivisor H ⊤ = valueDivisor (fun z : ℂ ↦ 2 * z) ⊤ :=
      valueDivisor_congr lahiriAux_lemma211Counterexample_eventuallyEq ⊤
    have h2z_m : Meromorphic (fun z : ℂ ↦ 2 * z) := (Meromorphic.const 2).fun_mul Meromorphic.id
    have hdiv0 : valueDivisor (fun z : ℂ ↦ 2 * z) ⊤ = 0 := by
      ext z
      rw [valueDivisor_top, Function.locallyFinsuppWithin.negPart_apply, negPart_def,
        divisor_apply h2z_m.meromorphicOn (mem_univ z)]
      have hnn : 0 ≤ meromorphicOrderAt (fun w : ℂ ↦ 2 * w) z :=
        (analyticAt_const.mul analyticAt_id).meromorphicOrderAt_nonneg
      have hntop : meromorphicOrderAt (fun w : ℂ ↦ 2 * w) z ≠ ⊤ := fun htop ↦ by
        have h0 := (h2z_m.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩
        have hv1 := eq_of_continuous_of_eventuallyEq_codiscrete
          (continuous_const.mul continuous_id) continuous_const h0 1
        have hre := congrArg Complex.re hv1
        norm_num at hre
      lift meromorphicOrderAt (fun w : ℂ ↦ 2 * w) z to ℤ using hntop with d hd
      have hd_nn : 0 ≤ d := by exact_mod_cast hnn
      simp only [WithTop.untop₀_coe]
      change max (-d) 0 = 0
      omega
    rw [← logCounting_valueDivisor, hdiv_eq, hdiv0, map_zero]
    rfl
  let P_H : ℂ[X] := 2 * Polynomial.X
  have hP_H_ne : P_H ≠ 0 := by
    intro h0; have := congrArg (Polynomial.eval (1 : ℂ)) h0; norm_num [P_H] at this
  have hP_H_deg : P_H.natDegree = 1 := by
    dsimp [P_H]; compute_degree!
  obtain ⟨C_H, hCH0, hCH⟩ := exists_abs_characteristic_polynomial_comp_sub_le hP_H_ne Meromorphic.id
  let P₁ : ℂ[X] := 2 * Polynomial.X ^ 2 + Polynomial.X - 1
  let P₂ : ℂ[X] := 2 * Polynomial.X ^ 2 - 1
  have hP₁_ne : P₁ ≠ 0 := by
    intro h0; have := congrArg (Polynomial.eval (0 : ℂ)) h0; norm_num [P₁] at this
  have hP₂_ne : P₂ ≠ 0 := by
    intro h0; have := congrArg (Polynomial.eval (0 : ℂ)) h0; norm_num [P₂] at this
  have hP₁_deg : P₁.natDegree = 2 := by dsimp [P₁]; compute_degree!
  have hP₂_deg : P₂.natDegree = 2 := by dsimp [P₂]; compute_degree!
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_abs_characteristic_polynomial_comp_sub_le hP₁_ne Meromorphic.id
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_abs_characteristic_polynomial_comp_sub_le hP₂_ne Meromorphic.id
  set C_inv := max |Real.log ‖P₂.eval 0‖| |Real.log ‖meromorphicTrailingCoeffAt P₂.eval 0‖|
  have hF_rat_eq : F =ᶠ[codiscrete ℂ] fun z ↦ P₁.eval z * (P₂.eval z)⁻¹ := by
    have hP₂_cod : ∀ᶠ z : ℂ in codiscrete ℂ, P₂.eval z ≠ 0 := by
      rw [Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE]
      intro z
      have hfin : ({w : ℂ | P₂.eval w = 0} \ {z}).Finite :=
        (P₂.roots.toFinset.finite_toSet.subset fun w hw ↦ by
          rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP₂_ne]; exact hw).subset
          sdiff_subset
      exact mem_of_superset
        (inter_mem_nhdsWithin _ (hfin.isClosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl))
        fun w ⟨hwz, hwc⟩ h0 ↦ hwc ⟨h0, hwz⟩
    filter_upwards [hP₂_cod] with z hz2
    have hP2z : 2 * z ^ 2 - 1 ≠ 0 := by
      simpa [P₂, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X] using hz2
    refine (eq_mul_inv_iff_mul_eq₀ hz2).mpr ?_
    dsimp [F, lemma211CounterexampleF]
    simp only [P₁, P₂, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    rw [add_mul, one_mul, div_mul_cancel₀ z hP2z]
    ring
  obtain ⟨E₁, hE₁, hS₁_bd⟩ := (isSmallError_def _ _).mp hS₁
  obtain ⟨E₂, hE₂, hS₂_bd⟩ := (isSmallError_def _ _).mp hS₂
  have hE_union : HasZeroUpperDensity (E₁ ∪ E₂) := hasZeroUpperDensity_union hE₁ hE₂
  set R_min := Real.exp (max 1 (max C_H (C₁ + C₂ + C_inv)))
  have h_ev := (eventually_ge_atTop R_min).and
    (hev_le.and ((hS₁_bd (1 / 20) (by norm_num)).and (hS₂_bd (1 / 20) (by norm_num))))
  obtain ⟨r, hrE, hr_min, hr_ineq, hr_S₁, hr_S₂⟩ :=
    (hE_union.frequently_notMem.and_eventually h_ev).exists
  have hrE₁ : r ∉ E₁ := fun h ↦ hrE (Or.inl h)
  have hrE₂ : r ∉ E₂ := fun h ↦ hrE (Or.inr h)
  have hlog_ge : max 1 (max C_H (C₁ + C₂ + C_inv)) ≤ Real.log r := by
    have := Real.log_le_log (Real.exp_pos _) hr_min
    rwa [Real.log_exp] at this
  have hlog1 : 1 ≤ Real.log r := (le_max_left 1 _).trans hlog_ge
  have hr1 : 1 ≤ r := by
    have hexp1 : 1 ≤ R_min := Real.one_le_exp (zero_le_one.trans (le_max_left 1 _))
    exact hexp1.trans hr_min
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hTH_le : characteristic H ⊤ r ≤ 2 * Real.log r := by
    rw [characteristic_congr_codiscrete lahiriAux_lemma211Counterexample_eventuallyEq hr0]
    have heval : (fun z : ℂ ↦ 2 * z) = fun z ↦ P_H.eval (id z) := by
      ext z; simp [P_H]
    rw [heval]
    have hb := (abs_le.mp (hCH r)).2
    rw [hP_H_deg, Nat.cast_one, one_mul, characteristic_id_eq_log hr1] at hb
    have hCH_le : C_H ≤ Real.log r :=
      (le_max_left _ _).trans ((le_max_right 1 _).trans hlog_ge)
    linarith
  have hTF_le : characteristic F ⊤ r ≤ 5 * Real.log r := by
    rw [characteristic_congr_codiscrete hF_rat_eq hr0]
    have hP₁_m : Meromorphic P₁.eval := fun z ↦ (P₁.differentiable.analyticAt z).meromorphicAt
    have hP₂_m : Meromorphic P₂.eval := fun z ↦ (P₂.differentiable.analyticAt z).meromorphicAt
    have hmul := characteristic_mul_top_le_add hP₁_m hP₂_m.inv hr1
    change characteristic (fun z ↦ P₁.eval z * (P₂.eval z)⁻¹) ⊤ r ≤ _ at hmul
    have hinv := (abs_le.mp (characteristic_sub_characteristic_inv_le hP₂_m (R := r))).1
    have hb1 := (abs_le.mp (hC₁ r)).2
    have hb2 := (abs_le.mp (hC₂ r)).2
    rw [hP₁_deg, Nat.cast_ofNat, characteristic_id_eq_log hr1] at hb1
    rw [hP₂_deg, Nat.cast_ofNat, characteristic_id_eq_log hr1] at hb2
    change characteristic P₁.eval ⊤ r - 2 * Real.log r ≤ C₁ at hb1
    change characteristic P₂.eval ⊤ r - 2 * Real.log r ≤ C₂ at hb2
    have hC_sum : C₁ + C₂ + C_inv ≤ Real.log r :=
      (le_max_right _ _).trans ((le_max_right 1 _).trans hlog_ge)
    dsimp only [C_inv] at hC_sum
    linarith
  have hS₁_r : S₁ r ≤ 1 / 4 * Real.log r := by
    have h1 := (le_abs_self (S₁ r)).trans (hr_S₁ hrE₁)
    nlinarith
  have hS₂_r : S₂ r ≤ 1 / 10 * Real.log r := by
    have h2 := (le_abs_self (S₂ r)).trans (hr_S₂ hrE₂)
    nlinarith
  rw [hcso_eq r hr1, hNH_zero r hr1] at hr_ineq
  linarith

/-- Negated universal form of the unrepaired statement of `\label{lem3.11}`. -/
theorem not_forall_commonSimpleOneCounting_le_logCounting_lahiriAux_self :
    ¬ ∀ (F G : ℂ → ℂ),
        SharesWithWeight 1 0 F G →
        ¬ (lahiriAux F G =ᶠ[codiscrete ℂ] 0) →
        ∃ S₁ S₂ : ℝ → ℝ,
          IsSmallError F S₁ ∧ IsSmallError (lahiriAux F G) S₂ ∧
          ∀ᶠ r in atTop,
            commonSimpleOneCounting F G r ≤
              logCounting (lahiriAux F G) ⊤ r + S₁ r + S₂ r := by
  intro hall
  obtain ⟨F, G, hshare, hH_nz, hnot⟩ := not_commonSimpleOneCounting_le_logCounting_lahiriAux_self
  exact hnot (hall F G hshare hH_nz)

/-- **Sharp repaired statement of `\label{lem3.11}`** (`S(r, G)` in place of the typographical
`S(r, H)`, coinciding with `\label{lem3.6}` and matching its invocation at `main.tex:260`). -/
theorem commonSimpleOneCounting_le_logCounting_lahiriAux_repaired {F G : ℂ → ℂ}
    (hshare : SharesWithWeight 1 0 F G)
    (hH : ¬ (lahiriAux F G =ᶠ[codiscrete ℂ] 0)) :
    ∃ S₁ S₂ : ℝ → ℝ, IsSmallError F S₁ ∧ IsSmallError G S₂ ∧ ∀ᶠ r in atTop,
      commonSimpleOneCounting F G r ≤ logCounting (lahiriAux F G) ⊤ r + S₁ r + S₂ r :=
  commonSimpleOneCounting_le_logCounting_lahiriAux hshare hH

end Papers.arxiv_2107_12345

