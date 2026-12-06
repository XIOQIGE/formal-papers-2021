module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Formica, E. Ostrovsky, L. Sirota,
   "Tail estimations for functions belonging to Grand Lebesgue Spaces builded on the set with
   infinite measure", arXiv:2110.02761, https://arxiv.org/abs/2110.02761. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_02761.Defs
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Lower Estimates, Natural Generating Functions, and Example 3.1

This module formalizes Section 3 of M. R. Formica, E. Ostrovsky, and L. Sirota, *Tail estimations
for functions belonging to Grand Lebesgue Spaces builded on the set with infinite measure*,
`arXiv:2110.02761` (2021).

## Main declarations

* `Papers.arxiv_2110_02761.moment_eq_lintegral_tail`,
  `Papers.arxiv_2110_02761.lpNorm_rpow_eq_integral_tail`: layer-cake moment identity
  $\|f\|_p^p = p \int_0^\infty t^{p-1} T[f](t)\,dt$ (`(mom estim)`).
* `Papers.arxiv_2110_02761.naturalGenFromTail`,
  `Papers.arxiv_2110_02761.naturalGenFromTail_eq_lpNorm`,
  `Papers.arxiv_2110_02761.proposition_3_1_natural_generating`: Proposition 3.1, showing that
  $\psi[f](p) = (p \int_0^\infty t^{p-1} T[f](t)\,dt)^{1/p}$ yields $f \in G\psi[f]$ with unit
  seminorm.
* `Papers.arxiv_2110_02761.glsENorm_le_of_tail_le`,
  `Papers.arxiv_2110_02761.glsNorm_le_of_tail_le`,
  `Papers.arxiv_2110_02761.le_glsENorm_of_le_tail`,
  `Papers.arxiv_2110_02761.glsENorm_bilateral_of_tail_equiv`,
  `Papers.arxiv_2110_02761.glsENorm_bilateral_of_tail_scaling_genFromTail`: bilateral GLS
  seminorm bounds from tail comparison and tail scaling equivalence.
* `Papers.arxiv_2110_02761.example31Measure`,
  `Papers.arxiv_2110_02761.infiniteMeasureSpace_example31Measure`,
  `Papers.arxiv_2110_02761.example31Func`,
  `Papers.arxiv_2110_02761.example_3_1_g_rpow_norm`,
  `Papers.arxiv_2110_02761.example_3_1_h_rpow_norm`,
  `Papers.arxiv_2110_02761.example_3_1_f_rpow_norm`,
  `Papers.arxiv_2110_02761.example_3_1_tail_exact`,
  `Papers.arxiv_2110_02761.example_3_1_norm_asymptotics`,
  `Papers.arxiv_2110_02761.example_3_1_tail_asymptotics`: Example 3.1 on the infinite-measure
  disjoint sum $(-1, 0) \oplus (0, \infty)$.

## Source correspondence

* `main.tex`, Section 3 (`Main result: lower estimates.`,
  lines 369–443): equation `(mom estim)` (line 383), Proposition 3.1 (lines 388–405), and
  Example 3.1 (lines 409–443).

## Formalization notes

* In `main.tex`, Example 3.1 (line 441) writes
  $T[f](t) \asymp 1 / |\ln t|$ for $t \in (0, 1)$, which contradicts $T[f](t) \to \infty$ as
  $t \to 0^+$. Here we prove the exact tail formula `example_3_1_tail_exact` giving
  $T[f](t) = e^{-t} + |\ln t|$ for $t \in (0, 1)$ and the true asymptotic `T[f](t) ~ |\ln t|` as
  $t \to 0^+$ (`example_3_1_tail_asymptotics`); see `README.md#formalization-notes` and
  `Papers/arxiv-2110.02761/Errata.lean` for the formal disproof.
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2110_02761

section MomentsAndNaturalGenerating

variable {α : Type*} [MeasurableSpace α]

/-- Equation `(mom estim)` in `ℝ≥0∞`: for `AEMeasurable f μ` and $p > 0$,
$\|f\|_p^p = p \int_0^\infty t^{p-1} T[f](t)\,dt$. -/
theorem moment_eq_lintegral_tail (μ : Measure α) {f : α → ℝ} (hf : AEMeasurable f μ)
    {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p =
      ENNReal.ofReal p * ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (p - 1)) * tailMeasure μ f t := by
  rw [eLpNorm_rpow_eq_lintegral_tailMeasure μ hf hp]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [mul_comm]

/-- Integral form of `(mom estim)` in `ℝ≥0∞`:
$\int_X |f(x)|^p\,\mu(dx) = p \int_0^\infty t^{p-1} T[f](t)\,dt$ for $p > 0$. -/
theorem lintegral_abs_rpow_eq_lintegral_tail (μ : Measure α) {f : α → ℝ}
    (hf : AEMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂μ =
      ENNReal.ofReal p * ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (p - 1)) * tailMeasure μ f t := by
  have h1 := moment_eq_lintegral_tail μ hf hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
    ENNReal.rpow_one] at h1
  have heq : (fun x ↦ ‖f x‖ₑ ^ p) = (fun x ↦ ENNReal.ofReal (|f x| ^ p)) := by
    ext x
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  rwa [← heq]

private lemma lintegral_tail_lt_top_of_memLp {μ : Measure α} {f : α → ℝ}
    {p : ℝ} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (p - 1)) * tailMeasure μ f t < ⊤ := by
  have hpow : eLpNorm f (ENNReal.ofReal p) μ ^ p < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg hp.le hf.ne
  rw [moment_eq_lintegral_tail μ hf.aestronglyMeasurable.aemeasurable hp] at hpow
  rcases ENNReal.mul_lt_top_iff.mp hpow with ⟨_, h2⟩ | h0 | h0
  · exact h2
  · exact absurd h0 (ENNReal.ofReal_pos.mpr hp).ne'
  · rw [h0]
    exact ENNReal.zero_lt_top

private lemma tail_mul_ae_eq_ofReal {μ : Measure α} {f : α → ℝ}
    {p : ℝ} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    (fun t ↦ ENNReal.ofReal (t ^ (p - 1)) * tailMeasure μ f t)
      =ᵐ[volume.restrict (Ioi 0)]
      fun t ↦ ENNReal.ofReal (t ^ (p - 1) * (tailMeasure μ f t).toReal) := by
  have hmeas_tail : Measurable (tailMeasure μ f) := (tailMeasure_antitone μ f).measurable
  have hlt_top := lintegral_tail_lt_top_of_memLp hp hf
  have hae_fin : ∀ᵐ t ∂volume.restrict (Ioi 0),
      ENNReal.ofReal (t ^ (p - 1)) * tailMeasure μ f t < ⊤ :=
    ae_lt_top ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul hmeas_tail)
      hlt_top.ne
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_fin] with t ht hfin
  have hpow_pos : 0 < t ^ (p - 1) := Real.rpow_pos_of_pos ht _
  have htail_ne_top : tailMeasure μ f t ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpow_pos).ne'] at hfin
    exact lt_irrefl ⊤ hfin
  rw [ENNReal.ofReal_mul hpow_pos.le, ENNReal.ofReal_toReal htail_ne_top]

/-- If $f \in L^p(\mu)$ with $p > 0$, then $t \mapsto t^{p-1} T[f](t)$ is integrable on
$(0, \infty)$. -/
theorem integrableOn_rpow_mul_tailMeasure_toReal {μ : Measure α} {f : α → ℝ}
    {p : ℝ} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    IntegrableOn (fun t ↦ t ^ (p - 1) * (tailMeasure μ f t).toReal) (Ioi 0) volume := by
  have hmeas : Measurable (fun t : ℝ ↦ t ^ (p - 1) * (tailMeasure μ f t).toReal) :=
    (measurable_id.pow_const _).mul (tailMeasure_antitone μ f).measurable.ennreal_toReal
  have hae_eq : (fun t : ℝ ↦ ‖t ^ (p - 1) * (tailMeasure μ f t).toReal‖ₑ)
      =ᵐ[volume.restrict (Ioi 0)]
      fun t ↦ ENNReal.ofReal (t ^ (p - 1)) * tailMeasure μ f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, tail_mul_ae_eq_ofReal hp hf] with t ht heq
    have hnn : 0 ≤ t ^ (p - 1) * (tailMeasure μ f t).toReal :=
      mul_nonneg (Real.rpow_pos_of_pos ht _).le ENNReal.toReal_nonneg
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn, heq]
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_congr_ae hae_eq]
  exact lintegral_tail_lt_top_of_memLp hp hf

/-- Real-valued layer-cake moment identity (`(mom estim)`): for $f \in L^p(\mu)$ and $p > 0$,
$\|f\|_p^p = p \int_0^\infty t^{p-1} T[f](t)\,dt$. -/
theorem lpNorm_rpow_eq_integral_tail {μ : Measure α} {f : α → ℝ}
    {p : ℝ} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    lpNorm f (ENNReal.ofReal p) μ ^ p =
      p * ∫ t in Ioi 0, t ^ (p - 1) * (tailMeasure μ f t).toReal := by
  have hmom := congrArg ENNReal.toReal
    (moment_eq_lintegral_tail μ hf.aestronglyMeasurable.aemeasurable hp)
  rw [← ENNReal.toReal_rpow, toReal_eLpNorm, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp.le] at hmom
  have hae_nonneg : 0 ≤ᵐ[volume.restrict (Ioi 0)]
      fun t ↦ t ^ (p - 1) * (tailMeasure μ f t).toReal := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_pos_of_pos ht _).le ENNReal.toReal_nonneg
  rw [integral_eq_lintegral_of_nonneg_ae hae_nonneg
    (integrableOn_rpow_mul_tailMeasure_toReal hp hf).1,
    ← lintegral_congr_ae (tail_mul_ae_eq_ofReal hp hf), hmom]

/-- Real-valued Bochner integral identity for `(mom estim)`:
$\int_X |f(x)|^p\,\mu(dx) = p \int_0^\infty t^{p-1} T[f](t)\,dt$ for $f \in L^p(\mu)$, $p > 0$. -/
theorem integral_abs_rpow_eq_integral_tail {μ : Measure α} {f : α → ℝ}
    {p : ℝ} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    ∫ x, |f x| ^ p ∂μ = p * ∫ t in Ioi 0, t ^ (p - 1) * (tailMeasure μ f t).toReal := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hnorm : lpNorm f (ENNReal.ofReal p) μ = (∫ x, |f x| ^ p ∂μ) ^ p⁻¹ := by
    simpa [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using
      lpNorm_eq_integral_norm_rpow_toReal hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable
  have hint_nn : 0 ≤ ∫ x, |f x| ^ p ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [← lpNorm_rpow_eq_integral_tail hp hf, hnorm, ← Real.rpow_mul hint_nn,
    inv_mul_cancel₀ hp.ne', Real.rpow_one]

/-- The natural generating function associated to a general tail profile $T_0$:
$\psi[T_0](p) = (p \int_0^\infty t^{p-1} T_0(t)\,dt)^{1/p}$. -/
noncomputable def genFromTail (T₀ : ℝ → ℝ≥0∞) (p : ℝ) : ℝ :=
  (p * (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (p - 1)) * T₀ t).toReal) ^ (1 / p)

theorem genFromTail_def (T₀ : ℝ → ℝ≥0∞) :
    genFromTail T₀ = fun p ↦
      (p * (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (p - 1)) * T₀ t).toReal) ^ (1 / p) := by
  ext p
  rw [genFromTail]

@[simp]
theorem genFromTail_apply (T₀ : ℝ → ℝ≥0∞) (p : ℝ) :
    genFromTail T₀ p =
      (p * (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (p - 1)) * T₀ t).toReal) ^ (1 / p) := by
  rw [genFromTail]

/-- The natural generating function $\psi[f](p) = (p \int_0^\infty t^{p-1} T[f](t)\,dt)^{1/p}$
from Proposition 3.1 (`(nat for f)`). -/
noncomputable def naturalGenFromTail (μ : Measure α) (f : α → ℝ) (p : ℝ) : ℝ :=
  genFromTail (tailMeasure μ f) p

theorem naturalGenFromTail_def (μ : Measure α) (f : α → ℝ) :
    naturalGenFromTail μ f = fun p ↦
      (p * (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (p - 1)) * tailMeasure μ f t).toReal) ^ (1 / p) := by
  ext p
  rw [naturalGenFromTail, genFromTail]

@[simp]
theorem naturalGenFromTail_apply (μ : Measure α) (f : α → ℝ) (p : ℝ) :
    naturalGenFromTail μ f p =
      (p * (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (p - 1)) * tailMeasure μ f t).toReal) ^ (1 / p) := by
  rw [naturalGenFromTail, genFromTail]

theorem naturalGenFromTail_eq_genFromTail (μ : Measure α) (f : α → ℝ) :
    naturalGenFromTail μ f = genFromTail (tailMeasure μ f) := by
  ext p
  rw [naturalGenFromTail]

/-- For `AEMeasurable f μ` and $p > 0$, $\psi[f](p) = \|f\|_p$ (with both sides equal to $0$
when $\|f\|_p = \infty$). -/
theorem naturalGenFromTail_eq_lpNorm (μ : Measure α) {f : α → ℝ} (hf : AEMeasurable f μ)
    {p : ℝ} (hp : 0 < p) :
    naturalGenFromTail μ f p = lpNorm f (ENNReal.ofReal p) μ := by
  rw [naturalGenFromTail_apply, ← toReal_eLpNorm]
  have hmom := moment_eq_lintegral_tail μ hf hp
  by_cases htop : eLpNorm f (ENNReal.ofReal p) μ = ⊤
  · have hpow_top : eLpNorm f (ENNReal.ofReal p) μ ^ p = ⊤ := htop ▸ ENNReal.top_rpow_of_pos hp
    rw [hpow_top] at hmom
    have hint_top : ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (p - 1)) * tailMeasure μ f t = ⊤ := by
      by_contra hne
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne hmom.symm
    rw [hint_top, htop, ENNReal.toReal_top, mul_zero,
      Real.zero_rpow (one_div_ne_zero hp.ne')]
  · have hm := congrArg ENNReal.toReal hmom
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le] at hm
    rw [← hm, ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- When $a > 0$, $(a, b)$ is nonempty, $f$ is not a.e. zero, and $f \in L^p(\mu)$ for all
$p \in (a, b)$, `naturalGenFromTail μ f` satisfies `IsGLSGenerating a b`. -/
theorem isGLSGenerating_naturalGenFromTail {μ : Measure α} {a : ℝ} {b : ℝ≥0∞}
    (ha : 0 < a) (hab : ENNReal.ofReal a < b) {f : α → ℝ} (hf : AEMeasurable f μ)
    (hf_nz : ¬ f =ᵐ[μ] 0)
    (hf_mem : ∀ p ∈ glsSupp a b, eLpNorm f (ENNReal.ofReal p) μ ≠ ∞) :
    IsGLSGenerating a b (naturalGenFromTail μ f) := by
  have hex_t : ∃ t₀ : ℝ, 0 < t₀ ∧ 0 < tailMeasure μ f t₀ := by
    by_contra hno
    push Not at hno
    apply hf_nz
    have hunion : {x : α | 0 < |f x|} = ⋃ n : ℕ, {x | 1 / ((n : ℝ) + 1) < |f x|} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion]
      exact ⟨fun hx ↦ exists_nat_one_div_lt hx, fun ⟨n, hn⟩ ↦ lt_trans (by positivity) hn⟩
    have h0 : μ {x | 0 < |f x|} = 0 := by
      rw [hunion]
      refine measure_iUnion_null fun n ↦ ?_
      rw [← tailMeasure_def]
      exact le_antisymm (hno _ (by positivity)) zero_le
    filter_upwards [ae_iff.mpr (by simpa using h0)] with x hx
    exact hx
  rcases hex_t with ⟨t₀, ht₀_pos, ht₀_meas⟩
  let m : ℝ≥0∞ := min 1 (tailMeasure μ f t₀)
  have hm_pos : 0 < m := lt_min zero_lt_one ht₀_meas
  have hm_le : m ≤ 1 := min_le_left _ _
  have hm_ne_top : m ≠ ⊤ := (lt_of_le_of_lt hm_le ENNReal.one_lt_top).ne
  have hm_real_pos : 0 < m.toReal := ENNReal.toReal_pos hm_pos.ne' hm_ne_top
  have hm_real_le : m.toReal ≤ 1 :=
    ENNReal.toReal_one ▸ ENNReal.toReal_mono ENNReal.one_ne_top hm_le
  let c : ℝ := t₀ * m.toReal ^ (1 / a)
  have hc_pos : 0 < c := mul_pos ht₀_pos (Real.rpow_pos_of_pos hm_real_pos _)
  have hc_le : ∀ p ∈ glsSupp a b, c ≤ naturalGenFromTail μ f p := by
    intro p hp
    have hp_pos : 0 < p := lt_trans ha hp.1
    rw [naturalGenFromTail_eq_lpNorm μ hf hp_pos]
    have hpow : ENNReal.ofReal t₀ ^ p * m ≤ eLpNorm f (ENNReal.ofReal p) μ ^ p :=
      le_trans (mul_le_mul_right (min_le_right _ _) _)
        (mul_rpow_tailMeasure_le_eLpNorm_rpow μ hp_pos t₀)
    have hrpow := ENNReal.rpow_le_rpow hpow (one_div_nonneg.mpr hp_pos.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul,
      mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at hrpow
    have hm_rpow : ENNReal.ofReal (m.toReal ^ (1 / a)) ≤ m ^ (1 / p) := by
      conv_rhs => rw [← ENNReal.ofReal_toReal hm_ne_top]
      rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (one_div_nonneg.mpr hp_pos.le)]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hm_real_pos hm_real_le
        (one_div_le_one_div_of_le ha hp.1.le))
    have hle : ENNReal.ofReal c ≤ eLpNorm f (ENNReal.ofReal p) μ :=
      calc
        ENNReal.ofReal c = ENNReal.ofReal t₀ * ENNReal.ofReal (m.toReal ^ (1 / a)) :=
          ENNReal.ofReal_mul ht₀_pos.le
        _ ≤ ENNReal.ofReal t₀ * m ^ (1 / p) := mul_le_mul_right hm_rpow _
        _ ≤ eLpNorm f (ENNReal.ofReal p) μ := hrpow
    have hto := ENNReal.toReal_mono (hf_mem p hp) hle
    rwa [ENNReal.toReal_ofReal hc_pos.le, toReal_eLpNorm] at hto
  exact ⟨ha.le, hab, fun p hp ↦ lt_of_lt_of_le hc_pos (hc_le p hp), c, hc_pos, hc_le⟩

/-- Proposition 3.1: under the natural generating function $\psi[f](p) = \|f\|_p$, any measurable
function with finite nonzero $L^p$ norms on $(a, b)$ satisfies $f \in G\psi[f]$ and
$\|f\|_{G\psi[f]} = 1$. -/
theorem proposition_3_1_natural_generating {μ : Measure α} {a : ℝ} {b : ℝ≥0∞}
    (ha : 0 ≤ a) (hab : ENNReal.ofReal a < b) {f : α → ℝ}
    (hf_meas : AEStronglyMeasurable f μ)
    (hf_norm : ∀ p ∈ glsSupp a b,
      eLpNorm f (ENNReal.ofReal p) μ ≠ 0 ∧ eLpNorm f (ENNReal.ofReal p) μ ≠ ∞) :
    glsENorm μ a b (naturalGenFromTail μ f) f = 1 ∧
      MemGLS μ a b (naturalGenFromTail μ f) f ∧
      glsNorm μ a b (naturalGenFromTail μ f) f = 1 := by
  have h_eq : glsENorm μ a b (naturalGenFromTail μ f) f =
      glsENorm μ a b (fun p ↦ lpNorm f (ENNReal.ofReal p) μ) f := by
    rw [glsENorm_def, glsENorm_def]
    refine iSup_congr fun p ↦ iSup_congr fun hp ↦ ?_
    rw [naturalGenFromTail_eq_lpNorm μ hf_meas.aemeasurable (lt_of_le_of_lt ha hp.1)]
  have henorm : glsENorm μ a b (naturalGenFromTail μ f) f = 1 :=
    h_eq ▸ glsENorm_natural_eq_one ha hab hf_norm
  exact ⟨henorm, ⟨hf_meas, henorm ▸ ENNReal.one_lt_top⟩,
    by rw [glsNorm_def, henorm, ENNReal.toReal_one]⟩

end MomentsAndNaturalGenerating

section BilateralTailBounds

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- If $T[f](t) \le T[g](t)$ for all $t > 0$, then $\|f\|_{G\psi[a,b]} \le \|g\|_{G\psi[a,b]}$
in `ℝ≥0∞`. -/
theorem glsENorm_le_of_tail_le {μ : Measure α} {ν : Measure β} {a : ℝ} {b : ℝ≥0∞}
    (ha : 0 ≤ a) {ψ : ℝ → ℝ} {f : α → ℝ} {g : β → ℝ}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g ν)
    (htail : ∀ t > 0, tailMeasure μ f t ≤ tailMeasure ν g t) :
    glsENorm μ a b ψ f ≤ glsENorm ν a b ψ g :=
  glsENorm_mono_tail ha hf hg htail

/-- Real-valued version of `glsENorm_le_of_tail_le`. -/
theorem glsNorm_le_of_tail_le {μ : Measure α} {ν : Measure β} {a : ℝ} {b : ℝ≥0∞}
    (ha : 0 ≤ a) {ψ : ℝ → ℝ} {f : α → ℝ} {g : β → ℝ}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) (hg_fin : glsENorm ν a b ψ g ≠ ⊤)
    (htail : ∀ t > 0, tailMeasure μ f t ≤ tailMeasure ν g t) :
    glsNorm μ a b ψ f ≤ glsNorm ν a b ψ g := by
  rw [glsNorm_def, glsNorm_def]
  exact ENNReal.toReal_mono hg_fin (glsENorm_le_of_tail_le ha hf hg htail)

/-- Membership transfer under tail domination. -/
theorem memGLS_of_tail_le {μ : Measure α} {ν : Measure β} {a : ℝ} {b : ℝ≥0∞}
    (ha : 0 ≤ a) {ψ : ℝ → ℝ} {f : α → ℝ} {g : β → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEMeasurable g ν) (hg_mem : glsENorm ν a b ψ g < ⊤)
    (htail : ∀ t > 0, tailMeasure μ f t ≤ tailMeasure ν g t) :
    MemGLS μ a b ψ f :=
  ⟨hf, lt_of_le_of_lt (glsENorm_le_of_tail_le ha hf.aemeasurable hg htail) hg_mem⟩

/-- Lower bound on the GLS seminorm from tail minorization. -/
theorem le_glsENorm_of_le_tail {μ : Measure α} {ν : Measure β} {a : ℝ} {b : ℝ≥0∞}
    (ha : 0 ≤ a) {ψ : ℝ → ℝ} {f : α → ℝ} {g : β → ℝ}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g ν)
    (htail : ∀ t > 0, tailMeasure ν g t ≤ tailMeasure μ f t) :
    glsENorm ν a b ψ g ≤ glsENorm μ a b ψ f :=
  glsENorm_mono_tail ha hg hf htail

/-- Tail domination with argument scaling: $T[f](t) \le T[g](t/c)$ implies
$\|f\|_{G\psi} \le c \|g\|_{G\psi}$. -/
theorem glsENorm_le_of_tail_le_div {μ : Measure α} {ν : Measure β} {a : ℝ} {b : ℝ≥0∞}
    (ha : 0 ≤ a) {ψ : ℝ → ℝ} {f : α → ℝ} {g : β → ℝ}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) {c : ℝ} (hc : 0 < c)
    (htail : ∀ t > 0, tailMeasure μ f t ≤ tailMeasure ν g (t / c)) :
    glsENorm μ a b ψ f ≤ ENNReal.ofReal c * glsENorm ν a b ψ g := by
  have hle := glsENorm_le_of_tail_le ha hf (hg.const_smul c) (ψ := ψ) (b := b) fun t ht ↦ by
    rw [tailMeasure_const_smul ν hc.ne', abs_of_pos hc]
    exact htail t ht
  rwa [glsENorm_const_smul, abs_of_pos hc] at hle

/-- Tail minorization with argument scaling: $T[g](t/c) \le T[f](t)$ implies
$c \|g\|_{G\psi} \le \|f\|_{G\psi}$. -/
theorem le_glsENorm_of_le_tail_div {μ : Measure α} {ν : Measure β} {a : ℝ} {b : ℝ≥0∞}
    (ha : 0 ≤ a) {ψ : ℝ → ℝ} {f : α → ℝ} {g : β → ℝ}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) {c : ℝ} (hc : 0 < c)
    (htail : ∀ t > 0, tailMeasure ν g (t / c) ≤ tailMeasure μ f t) :
    ENNReal.ofReal c * glsENorm ν a b ψ g ≤ glsENorm μ a b ψ f := by
  have hle := le_glsENorm_of_le_tail ha hf (hg.const_smul c) (ψ := ψ) (b := b) fun t ht ↦ by
    rw [tailMeasure_const_smul ν hc.ne', abs_of_pos hc]
    exact htail t ht
  rwa [glsENorm_const_smul, abs_of_pos hc] at hle

/-- Bilateral `glsNorm` bound under two-sided tail scaling
$T[g](t / c_1) \le T[f](t) \le T[g](t / c_2)$. -/
theorem glsNorm_bilateral_of_tail_scaling {μ : Measure α} {ν : Measure β} {a : ℝ} {b : ℝ≥0∞}
    (ha : 0 ≤ a) {ψ : ℝ → ℝ} {f : α → ℝ} {g : β → ℝ}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) (hg_fin : glsENorm ν a b ψ g ≠ ⊤)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (htail : ∀ t > 0,
      tailMeasure ν g (t / c₁) ≤ tailMeasure μ f t ∧
      tailMeasure μ f t ≤ tailMeasure ν g (t / c₂)) :
    c₁ * glsNorm ν a b ψ g ≤ glsNorm μ a b ψ f ∧
      glsNorm μ a b ψ f ≤ c₂ * glsNorm ν a b ψ g := by
  have hlo := le_glsENorm_of_le_tail_div ha hf hg hc₁ (ψ := ψ) (b := b) fun t ht ↦ (htail t ht).1
  have hhi := glsENorm_le_of_tail_le_div ha hf hg hc₂ (ψ := ψ) (b := b) fun t ht ↦ (htail t ht).2
  have hf_fin : glsENorm μ a b ψ f ≠ ⊤ :=
    (lt_of_le_of_lt hhi (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_fin.lt_top)).ne
  refine ⟨?_, ?_⟩
  · have h1 := ENNReal.toReal_mono hf_fin hlo
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc₁.le, ← glsNorm_def, ← glsNorm_def] at h1
  · have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg_fin) hhi
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc₂.le, ← glsNorm_def, ← glsNorm_def] at h2

private lemma lintegral_tail_scaling (T₀ : ℝ → ℝ≥0∞) {p c : ℝ} (hc : 0 < c) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (p - 1)) * T₀ (t / c) =
      ENNReal.ofReal (c ^ p) * ∫⁻ u in Ioi 0, ENNReal.ofReal (u ^ (p - 1)) * T₀ u := by
  have him : (fun u : ℝ ↦ c * u) '' Ioi 0 = Ioi 0 := by
    ext t
    simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ mul_pos hc hu,
      fun ht ↦ ⟨t / c, div_pos ht hc, mul_div_cancel₀ t hc.ne'⟩⟩
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (fun u _ ↦ ((hasDerivAt_id u).const_mul c).hasDerivWithinAt)
    (fun x _ y _ hxy ↦ mul_left_cancel₀ hc.ne' hxy)
    (fun t ↦ ENNReal.ofReal (t ^ (p - 1)) * T₀ (t / c))
  simp only [id_eq, mul_one] at hcov
  rw [him] at hcov
  rw [hcov, ← lintegral_const_mul' (ENNReal.ofReal (c ^ p)) _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  rw [mem_Ioi] at hu
  rw [abs_of_pos hc, mul_div_cancel_left₀ u hc.ne', ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [Real.mul_rpow hc.le hu.le, Real.rpow_sub hc, Real.rpow_one]
  rw [show c * (c ^ p / c * u ^ (p - 1)) = (c * c⁻¹) * (c ^ p * u ^ (p - 1)) by ring,
    mul_inv_cancel₀ hc.ne', one_mul]

/-- Scaling invariance of `genFromTail`: replacing $T_0(t)$ by $T_0(t/c)$ multiplies
`genFromTail` by $c$. -/
theorem genFromTail_comp_div (T₀ : ℝ → ℝ≥0∞) {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    genFromTail (fun t ↦ T₀ (t / c)) p = c * genFromTail T₀ p := by
  rw [genFromTail_apply, genFromTail_apply, lintegral_tail_scaling T₀ hc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hc.le p),
    show p * (c ^ p * (∫⁻ u in Ioi 0, ENNReal.ofReal (u ^ (p - 1)) * T₀ u).toReal) =
      c ^ p * (p * (∫⁻ u in Ioi 0, ENNReal.ofReal (u ^ (p - 1)) * T₀ u).toReal) by ring,
    Real.mul_rpow (Real.rpow_nonneg hc.le p) (mul_nonneg hp.le ENNReal.toReal_nonneg),
    ← Real.rpow_mul hc.le, mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma ofReal_genFromTail_eq (T₀ : ℝ → ℝ≥0∞) {p : ℝ} (hp : 0 < p)
    (hI_lt : ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (p - 1)) * T₀ t < ⊤) :
    ENNReal.ofReal (genFromTail T₀ p) =
      (ENNReal.ofReal p * ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (p - 1)) * T₀ t) ^ (1 / p) := by
  rw [genFromTail_apply,
    ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hp.le ENNReal.toReal_nonneg)
      (one_div_nonneg.mpr hp.le),
    ENNReal.ofReal_mul hp.le, ENNReal.ofReal_toReal hI_lt.ne]

/-- Bilateral GLS seminorm estimate under multiplicative tail equivalence
$C_1 T_0(t) \le T[f](t) \le C_2 T_0(t)$. -/
theorem glsENorm_bilateral_of_tail_equiv {μ : Measure α} {a : ℝ} {b : ℝ≥0∞}
    (ha : 0 < a) (hab : ENNReal.ofReal a < b) {f : α → ℝ} (hf : AEMeasurable f μ)
    (T₀ : ℝ → ℝ≥0∞) {C₁ C₂ : ℝ≥0∞} (hC₁ : 0 < C₁) (hC₂ : C₂ < ⊤)
    (htail : ∀ t > 0, C₁ * T₀ t ≤ tailMeasure μ f t ∧ tailMeasure μ f t ≤ C₂ * T₀ t)
    (hT₀ : ∀ p ∈ glsSupp a b,
      0 < ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (p - 1)) * T₀ t ∧
      ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (p - 1)) * T₀ t < ⊤) :
    (min 1 C₁) ^ (1 / a) ≤ glsENorm μ a b (genFromTail T₀) f ∧
      glsENorm μ a b (genFromTail T₀) f ≤ (max 1 C₂) ^ (1 / a) := by
  let m₁ : ℝ≥0∞ := min 1 C₁
  let m₂ : ℝ≥0∞ := max 1 C₂
  have hm₁_pos : 0 < m₁ := lt_min zero_lt_one hC₁
  have hm₁_le : m₁ ≤ 1 := min_le_left _ _
  have hm₁_ne_top : m₁ ≠ ⊤ := (lt_of_le_of_lt hm₁_le ENNReal.one_lt_top).ne
  have hm₁_real_pos : 0 < m₁.toReal := ENNReal.toReal_pos hm₁_pos.ne' hm₁_ne_top
  have hm₁_real_le : m₁.toReal ≤ 1 :=
    ENNReal.toReal_one ▸ ENNReal.toReal_mono ENNReal.one_ne_top hm₁_le
  have hm₂_ge : 1 ≤ m₂ := le_max_left _ _
  have hm₂_ne_top : m₂ ≠ ⊤ := (max_lt ENNReal.one_lt_top hC₂).ne
  have hterm : ∀ p ∈ glsSupp a b,
      m₁ ^ (1 / a) ≤ eLpNorm f (ENNReal.ofReal p) μ / ENNReal.ofReal (genFromTail T₀ p) ∧
      eLpNorm f (ENNReal.ofReal p) μ / ENNReal.ofReal (genFromTail T₀ p) ≤ m₂ ^ (1 / a) := by
    intro p hp
    have hp_pos : 0 < p := lt_trans ha hp.1
    let I : ℝ≥0∞ := ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (p - 1)) * T₀ t
    have hI_pos : 0 < I := (hT₀ p hp).1
    have hI_lt : I < ⊤ := (hT₀ p hp).2
    have hlo_int : m₁ * I ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (p - 1)) * tailMeasure μ f t := by
      dsimp only [I]
      rw [← lintegral_const_mul' m₁ _ hm₁_ne_top]
      refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
      rw [mul_left_comm]
      gcongr
      exact le_trans (mul_le_mul_left (min_le_right _ _) _) (htail t ht).1
    have hhi_int : ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (p - 1)) * tailMeasure μ f t ≤ m₂ * I := by
      dsimp only [I]
      rw [← lintegral_const_mul' m₂ _ hm₂_ne_top]
      refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
      rw [mul_left_comm]
      gcongr
      exact le_trans (htail t ht).2 (mul_le_mul_left (le_max_right _ _) _)
    have hψ_eq : ENNReal.ofReal (genFromTail T₀ p) = (ENNReal.ofReal p * I) ^ (1 / p) :=
      ofReal_genFromTail_eq T₀ hp_pos hI_lt
    have hψ_pos : 0 < ENNReal.ofReal (genFromTail T₀ p) :=
      hψ_eq ▸ ENNReal.rpow_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hp_pos).ne' hI_pos.ne')
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_lt.ne)
    have h_lo_rpow : m₁ ^ (1 / p) * ENNReal.ofReal (genFromTail T₀ p) ≤
        eLpNorm f (ENNReal.ofReal p) μ := by
      have hpow : m₁ * (ENNReal.ofReal p * I) ≤ eLpNorm f (ENNReal.ofReal p) μ ^ p := by
        rw [moment_eq_lintegral_tail μ hf hp_pos, mul_left_comm]
        exact mul_le_mul_right hlo_int _
      have h1 := ENNReal.rpow_le_rpow hpow (one_div_nonneg.mpr hp_pos.le)
      rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one, ← hψ_eq] at h1
    have h_hi_rpow : eLpNorm f (ENNReal.ofReal p) μ ≤
        m₂ ^ (1 / p) * ENNReal.ofReal (genFromTail T₀ p) := by
      have hpow : eLpNorm f (ENNReal.ofReal p) μ ^ p ≤ m₂ * (ENNReal.ofReal p * I) := by
        rw [moment_eq_lintegral_tail μ hf hp_pos, mul_left_comm]
        exact mul_le_mul_right hhi_int _
      have h1 := ENNReal.rpow_le_rpow hpow (one_div_nonneg.mpr hp_pos.le)
      rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one, ← hψ_eq] at h1
    have hexp : 1 / p ≤ 1 / a := one_div_le_one_div_of_le ha hp.1.le
    have hm₁_exp : m₁ ^ (1 / a) ≤ m₁ ^ (1 / p) := by
      rw [← ENNReal.ofReal_toReal hm₁_ne_top,
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (one_div_nonneg.mpr ha.le),
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (one_div_nonneg.mpr hp_pos.le)]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_ge hm₁_real_pos hm₁_real_le hexp)
    refine ⟨?_, ?_⟩
    · rw [ENNReal.le_div_iff_mul_le (Or.inl hψ_pos.ne') (Or.inl ENNReal.ofReal_ne_top)]
      exact le_trans (mul_le_mul_left hm₁_exp _) h_lo_rpow
    · rw [ENNReal.div_le_iff_le_mul (Or.inl hψ_pos.ne') (Or.inl ENNReal.ofReal_ne_top)]
      exact le_trans h_hi_rpow (mul_le_mul_left (ENNReal.rpow_le_rpow_of_exponent_le hm₂_ge hexp) _)
  obtain ⟨p₀, hp₀⟩ := glsSupp_nonempty ha.le hab
  refine ⟨le_trans (hterm p₀ hp₀).1 (le_iSup₂ (f := fun p _ ↦
    eLpNorm f (ENNReal.ofReal p) μ / ENNReal.ofReal (genFromTail T₀ p)) p₀ hp₀), ?_⟩
  rw [glsENorm_le_iff]
  exact fun p hp ↦ (hterm p hp).2

/-- Bilateral GLS seminorm estimate under two-sided argument scaling
$T_0(t / c_1) \le T[f](t) \le T_0(t / c_2)$: $c_1 \le \|f\|_{G\psi[T_0]} \le c_2$. -/
theorem glsENorm_bilateral_of_tail_scaling_genFromTail {μ : Measure α} {a : ℝ} {b : ℝ≥0∞}
    (ha : 0 ≤ a) (hab : ENNReal.ofReal a < b) {f : α → ℝ} (hf : AEMeasurable f μ)
    (T₀ : ℝ → ℝ≥0∞) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (htail : ∀ t > 0, T₀ (t / c₁) ≤ tailMeasure μ f t ∧ tailMeasure μ f t ≤ T₀ (t / c₂))
    (hT₀ : ∀ p ∈ glsSupp a b,
      0 < ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (p - 1)) * T₀ t ∧
      ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (p - 1)) * T₀ t < ⊤) :
    ENNReal.ofReal c₁ ≤ glsENorm μ a b (genFromTail T₀) f ∧
      glsENorm μ a b (genFromTail T₀) f ≤ ENNReal.ofReal c₂ := by
  have hterm : ∀ p ∈ glsSupp a b,
      ENNReal.ofReal c₁ ≤ eLpNorm f (ENNReal.ofReal p) μ / ENNReal.ofReal (genFromTail T₀ p) ∧
      eLpNorm f (ENNReal.ofReal p) μ / ENNReal.ofReal (genFromTail T₀ p) ≤ ENNReal.ofReal c₂ := by
    intro p hp
    have hp_pos : 0 < p := lt_of_le_of_lt ha hp.1
    let I : ℝ≥0∞ := ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (p - 1)) * T₀ t
    have hI_pos : 0 < I := (hT₀ p hp).1
    have hI_lt : I < ⊤ := (hT₀ p hp).2
    have hlo_int : ENNReal.ofReal (c₁ ^ p) * I ≤
        ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (p - 1)) * tailMeasure μ f t := by
      rw [← lintegral_tail_scaling T₀ hc₁]
      exact setLIntegral_mono' measurableSet_Ioi fun t ht ↦ mul_le_mul_right (htail t ht).1 _
    have hhi_int : ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (p - 1)) * tailMeasure μ f t ≤
        ENNReal.ofReal (c₂ ^ p) * I := by
      rw [← lintegral_tail_scaling T₀ hc₂]
      exact setLIntegral_mono' measurableSet_Ioi fun t ht ↦ mul_le_mul_right (htail t ht).2 _
    have hψ_eq : ENNReal.ofReal (genFromTail T₀ p) = (ENNReal.ofReal p * I) ^ (1 / p) :=
      ofReal_genFromTail_eq T₀ hp_pos hI_lt
    have hψ_pos : 0 < ENNReal.ofReal (genFromTail T₀ p) :=
      hψ_eq ▸ ENNReal.rpow_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hp_pos).ne' hI_pos.ne')
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_lt.ne)
    have hrpow_id : ∀ {c : ℝ}, 0 < c → (ENNReal.ofReal (c ^ p)) ^ (1 / p) = ENNReal.ofReal c := by
      intro c hc
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hc.le p) (one_div_nonneg.mpr hp_pos.le),
        ← Real.rpow_mul hc.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    have hpow_lo : ENNReal.ofReal (c₁ ^ p) * (ENNReal.ofReal p * I) ≤
        eLpNorm f (ENNReal.ofReal p) μ ^ p := by
      rw [moment_eq_lintegral_tail μ hf hp_pos, mul_left_comm]
      exact mul_le_mul_right hlo_int _
    have hpow_hi : eLpNorm f (ENNReal.ofReal p) μ ^ p ≤
        ENNReal.ofReal (c₂ ^ p) * (ENNReal.ofReal p * I) := by
      rw [moment_eq_lintegral_tail μ hf hp_pos, mul_left_comm]
      exact mul_le_mul_right hhi_int _
    have h_lo_rpow := ENNReal.rpow_le_rpow hpow_lo (one_div_nonneg.mpr hp_pos.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le), hrpow_id hc₁, ← hψ_eq,
      ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at h_lo_rpow
    have h_hi_rpow := ENNReal.rpow_le_rpow hpow_hi (one_div_nonneg.mpr hp_pos.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le), hrpow_id hc₂, ← hψ_eq,
      ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at h_hi_rpow
    refine ⟨?_, ?_⟩
    · rwa [ENNReal.le_div_iff_mul_le (Or.inl hψ_pos.ne') (Or.inl ENNReal.ofReal_ne_top)]
    · rwa [ENNReal.div_le_iff_le_mul (Or.inl hψ_pos.ne') (Or.inl ENNReal.ofReal_ne_top)]
  obtain ⟨p₀, hp₀⟩ := glsSupp_nonempty ha hab
  refine ⟨le_trans (hterm p₀ hp₀).1 (le_iSup₂ (f := fun p _ ↦
    eLpNorm f (ENNReal.ofReal p) μ / ENNReal.ofReal (genFromTail T₀ p)) p₀ hp₀), ?_⟩
  rw [glsENorm_le_iff]
  exact fun p hp ↦ (hterm p hp).2

end BilateralTailBounds

section Example31

private lemma measurableEmbedding_inl : MeasurableEmbedding (Sum.inl : ℝ → ℝ ⊕ ℝ) :=
  ⟨Sum.inl_injective, measurable_inl, fun _ hs ↦ hs.inl_image⟩

private lemma measurableEmbedding_inr : MeasurableEmbedding (Sum.inr : ℝ → ℝ ⊕ ℝ) :=
  ⟨Sum.inr_injective, measurable_inr, fun _ hs ↦ hs.inr_image⟩

/-- Disjoint-sum infinite measure space $(-1, 0) \oplus (0, \infty)$ for Example 3.1, modeled
on `ℝ ⊕ ℝ`. -/
noncomputable def example31Measure : Measure (ℝ ⊕ ℝ) :=
  (volume.restrict (Ioo (-1 : ℝ) 0)).map Sum.inl +
    (volume.restrict (Ioi (0 : ℝ))).map Sum.inr

theorem example31Measure_def :
    example31Measure =
      (volume.restrict (Ioo (-1 : ℝ) 0)).map Sum.inl +
        (volume.restrict (Ioi (0 : ℝ))).map Sum.inr := by
  rw [example31Measure]

theorem example31Measure_apply {s : Set (ℝ ⊕ ℝ)} (hs : MeasurableSet s) :
    example31Measure s = volume (Sum.inl ⁻¹' s ∩ Ioo (-1) 0) + volume (Sum.inr ⁻¹' s ∩ Ioi 0) := by
  rw [example31Measure_def, add_apply, Measure.map_apply measurable_inl hs,
    Measure.map_apply measurable_inr hs, Measure.restrict_apply (measurable_inl hs),
    Measure.restrict_apply (measurable_inr hs)]

theorem sigmaFinite_example31Measure : SigmaFinite example31Measure := by
  rw [example31Measure_def]
  have : SigmaFinite ((volume.restrict (Ioo (-1 : ℝ) 0)).map Sum.inl) :=
    measurableEmbedding_inl.sigmaFinite_map
  have : SigmaFinite ((volume.restrict (Ioi (0 : ℝ))).map Sum.inr) :=
    measurableEmbedding_inr.sigmaFinite_map
  infer_instance

theorem infiniteMeasureSpace_example31Measure : InfiniteMeasureSpace example31Measure := by
  rw [infiniteMeasureSpace_iff]
  refine ⟨sigmaFinite_example31Measure, ?_⟩
  rw [example31Measure_apply MeasurableSet.univ, preimage_univ, preimage_univ, univ_inter,
    univ_inter, Real.volume_Ioi, add_top]

/-- Test function $f$ in Example 3.1: $g(x) = |\ln |x||$ on $(-1, 0)$ and $h(y) = e^{-y}$ on
$(0, \infty)$, extended by $0$ outside $(-1, 0) \oplus (0, \infty)$. -/
noncomputable def example31Func : ℝ ⊕ ℝ → ℝ
  | Sum.inl x => if x ∈ Ioo (-1 : ℝ) 0 then |Real.log (|x|)| else 0
  | Sum.inr y => if y ∈ Ioi (0 : ℝ) then Real.exp (-y) else 0

theorem example31Func_def :
    example31Func =
      Sum.elim
        (fun x ↦ if x ∈ Ioo (-1 : ℝ) 0 then |Real.log (|x|)| else 0)
        (fun y ↦ if y ∈ Ioi (0 : ℝ) then Real.exp (-y) else 0) := by
  ext z
  cases z <;> simp [example31Func]

@[simp]
theorem example31Func_inl (x : ℝ) :
    example31Func (Sum.inl x) = if x ∈ Ioo (-1 : ℝ) 0 then |Real.log (|x|)| else 0 := by
  simp [example31Func]

@[simp]
theorem example31Func_inr (y : ℝ) :
    example31Func (Sum.inr y) = if y ∈ Ioi (0 : ℝ) then Real.exp (-y) else 0 := by
  simp [example31Func]

theorem example31Func_nonneg (z : ℝ ⊕ ℝ) : 0 ≤ example31Func z := by
  cases z with
  | inl x =>
    rw [example31Func_inl]
    split_ifs <;> positivity
  | inr y =>
    rw [example31Func_inr]
    split_ifs <;> positivity

theorem measurable_example31Func : Measurable example31Func := by
  rw [example31Func_def]
  refine Measurable.sumElim ?_ ?_
  · exact Measurable.ite measurableSet_Ioo
      (continuous_abs.measurable.comp (Real.measurable_log.comp continuous_abs.measurable))
      measurable_const
  · exact Measurable.ite measurableSet_Ioi
      (Real.measurable_exp.comp measurable_neg) measurable_const

/-- Example 3.1 left summand: $\|g\|_p^p = \int_{-1}^0 |\ln |x||^p\,dx = \Gamma(p+1)$ for
$p > 0$. -/
theorem example_3_1_g_rpow_norm {p : ℝ} (hp : 0 < p) :
    ∫ x in Ioo (-1 : ℝ) 0, |Real.log (|x|)| ^ p = Real.Gamma (p + 1) := by
  let φ : ℝ → ℝ := fun u ↦ -Real.exp (-u)
  have him : φ '' Ioi 0 = Ioo (-1 : ℝ) 0 := by
    ext x
    simp only [mem_image, mem_Ioi, mem_Ioo, φ]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have h1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
      have h2 : 0 < Real.exp (-u) := Real.exp_pos (-u)
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hx1, hx2⟩
      have hpos : 0 < -x := by linarith
      refine ⟨-Real.log (-x), neg_pos.mpr (Real.log_neg hpos (by linarith)), ?_⟩
      rw [neg_neg, Real.exp_log hpos, neg_neg]
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (Real.exp (-u)) (Ioi 0) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (-(Real.exp (-u) * -1)) u :=
      (hasDerivAt_id u).neg.exp.neg
    rw [show -(Real.exp (-u) * -1) = Real.exp (-u) by ring] at h1
    exact h1.hasDerivWithinAt
  have hinj : InjOn φ (Ioi 0) := fun _ _ _ _ h ↦
    neg_injective (Real.exp_injective (neg_injective h))
  rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  have hint_eq : ∫ u in Ioi (0 : ℝ), |Real.exp (-u)| * |Real.log (|φ u|)| ^ p =
      ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (p + 1 - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [mem_Ioi] at hu
    dsimp only [φ]
    rw [abs_of_pos (Real.exp_pos _), abs_neg, abs_of_pos (Real.exp_pos _), Real.log_exp, abs_neg,
      abs_of_pos hu, add_sub_cancel_right]
  rw [← Real.Gamma_eq_integral (add_pos hp zero_lt_one)] at hint_eq
  simpa only [smul_eq_mul] using hint_eq

/-- Example 3.1 right summand: $\|h\|_p^p = \int_0^\infty (e^{-y})^p\,dy = 1 / p$ for $p > 0$. -/
theorem example_3_1_h_rpow_norm {p : ℝ} (hp : 0 < p) :
    ∫ y in Ioi (0 : ℝ), (Real.exp (-y)) ^ p = 1 / p := by
  have heq : ∫ y in Ioi (0 : ℝ), (Real.exp (-y)) ^ p =
      ∫ y in Ioi (0 : ℝ), Real.exp (-p * y ^ (1 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [mem_Ioi] at hy
    rw [Real.rpow_one, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    ring_nf
  rw [heq, integral_exp_neg_mul_rpow one_pos hp, div_one, one_div_one,
    Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, mul_one, Real.rpow_neg_one, one_div]

private lemma integrable_example31Func_rpow {p : ℝ} (hp : 0 < p) :
    Integrable (fun z ↦ |example31Func z| ^ p)
      ((volume.restrict (Ioo (-1 : ℝ) 0)).map Sum.inl) ∧
    Integrable (fun z ↦ |example31Func z| ^ p)
      ((volume.restrict (Ioi (0 : ℝ))).map Sum.inr) := by
  have hg : IntegrableOn (fun x : ℝ ↦ |Real.log (|x|)| ^ p) (Ioo (-1 : ℝ) 0) := by
    by_contra hnot
    have heq := example_3_1_g_rpow_norm hp
    rw [integral_undef hnot] at heq
    exact (Real.Gamma_pos_of_pos (by positivity : 0 < p + 1)).ne heq
  have hh : IntegrableOn (fun y : ℝ ↦ (Real.exp (-y)) ^ p) (Ioi (0 : ℝ)) := by
    by_contra hnot
    have heq := example_3_1_h_rpow_norm hp
    rw [integral_undef hnot] at heq
    exact (one_div_pos.mpr hp).ne heq
  refine ⟨measurableEmbedding_inl.integrable_map_iff.mpr ?_,
    measurableEmbedding_inr.integrable_map_iff.mpr ?_⟩
  · refine hg.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    simp only [Function.comp_apply, example31Func_inl, ite_eq_left_iff.mpr fun h ↦ absurd hx h,
      abs_abs]
  · refine hh.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
    simp only [Function.comp_apply, example31Func_inr, ite_eq_left_iff.mpr fun h ↦ absurd hy h,
      abs_of_pos (Real.exp_pos _)]

/-- Example 3.1 disjoint-sum norm identity:
$\|f\|_p^p = \int_Z |f(z)|^p\,\mu(dz) = \Gamma(p+1) + 1/p$ for all $p > 0$. -/
theorem example_3_1_f_rpow_norm {p : ℝ} (hp : 0 < p) :
    ∫ z, |example31Func z| ^ p ∂example31Measure = Real.Gamma (p + 1) + 1 / p := by
  obtain ⟨hF₁, hF₂⟩ := integrable_example31Func_rpow hp
  have hint₁ : ∫ z, |example31Func z| ^ p ∂((volume.restrict (Ioo (-1 : ℝ) 0)).map Sum.inl) =
      Real.Gamma (p + 1) := by
    rw [measurableEmbedding_inl.integral_map]
    rw [setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_]
    · exact example_3_1_g_rpow_norm hp
    · rw [example31Func_inl, ite_eq_left_iff.mpr fun h ↦ absurd hx h, abs_abs]
  have hint₂ : ∫ z, |example31Func z| ^ p ∂((volume.restrict (Ioi (0 : ℝ))).map Sum.inr) =
      1 / p := by
    rw [measurableEmbedding_inr.integral_map]
    rw [setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_]
    · exact example_3_1_h_rpow_norm hp
    · rw [example31Func_inr, ite_eq_left_iff.mpr fun h ↦ absurd hy h, abs_of_pos (Real.exp_pos _)]
  rw [example31Measure_def, integral_add_measure hF₁ hF₂, hint₁, hint₂]

theorem memLp_example31Func {p : ℝ} (hp : 0 < p) :
    MemLp example31Func (ENNReal.ofReal p) example31Measure := by
  have hmeas : AEStronglyMeasurable example31Func example31Measure :=
    measurable_example31Func.aestronglyMeasurable
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hp.le]
  refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp.le) ?_
  obtain ⟨hF₁, hF₂⟩ := integrable_example31Func_rpow hp
  have hF_int : Integrable (fun z ↦ |example31Func z| ^ p) example31Measure :=
    example31Measure_def ▸ hF₁.add_measure hF₂
  have heq : (fun z ↦ ‖example31Func z‖ₑ ^ p) = (fun z ↦ ‖|example31Func z| ^ p‖ₑ) := by
    ext z
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  rw [heq]
  exact hF_int.hasFiniteIntegral.ne

theorem lpNorm_example31Func_rpow {p : ℝ} (hp : 0 < p) :
    lpNorm example31Func (ENNReal.ofReal p) example31Measure ^ p = Real.Gamma (p + 1) + 1 / p := by
  have hnorm : lpNorm example31Func (ENNReal.ofReal p) example31Measure =
      (∫ z, |example31Func z| ^ p ∂example31Measure) ^ p⁻¹ := by
    simpa [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using
      lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne'
        ENNReal.ofReal_ne_top (memLp_example31Func hp).aestronglyMeasurable
  have hint_nn : 0 ≤ ∫ z, |example31Func z| ^ p ∂example31Measure :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [hnorm, ← Real.rpow_mul hint_nn, inv_mul_cancel₀ hp.ne', Real.rpow_one,
    example_3_1_f_rpow_norm hp]

/-- Exact tail formula for Example 3.1: for all $t > 0$,
$T[f](t) = e^{-t} + |\ln t| \mathbf{1}_{(0, 1)}(t)$. -/
theorem example_3_1_tail_exact {t : ℝ} (ht : 0 < t) :
    tailMeasure example31Measure example31Func t =
      ENNReal.ofReal (Real.exp (-t) + if t < 1 then |Real.log t| else 0) := by
  have hmeas_set : MeasurableSet {z : ℝ ⊕ ℝ | t < |example31Func z|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp measurable_example31Func)
  rw [tailMeasure_def, example31Measure_apply hmeas_set]
  have hleft_set :
      Sum.inl ⁻¹' {z : ℝ ⊕ ℝ | t < |example31Func z|} ∩ Ioo (-1) 0 =
        Ioo (-Real.exp (-t)) 0 := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Ioo, example31Func_inl]
    constructor
    · rintro ⟨hx_lt, hx_lo, hx_hi⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx_lo, hx_hi⟩ h] at hx_lt
      have hx_neg : -x ∈ Ioo 0 1 := ⟨neg_pos.mpr hx_hi, by linarith⟩
      rw [abs_abs, abs_of_neg hx_hi, abs_of_neg (Real.log_neg hx_neg.1 hx_neg.2)] at hx_lt
      have hexp : -x < Real.exp (-t) := (Real.log_lt_iff_lt_exp hx_neg.1).mp (by linarith)
      exact ⟨by linarith, hx_hi⟩
    · rintro ⟨hx_lo, hx_hi⟩
      have hexp_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
      have hx_mem : x ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith, hx_hi⟩
      refine ⟨?_, hx_mem⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx_mem.1, hx_mem.2⟩ h, abs_abs, abs_of_neg hx_hi,
        abs_of_neg (Real.log_neg (neg_pos.mpr hx_hi) (by linarith))]
      linarith [(Real.log_lt_iff_lt_exp (neg_pos.mpr hx_hi)).mpr (by linarith : -x < Real.exp (-t))]
  have hright_set :
      Sum.inr ⁻¹' {z : ℝ ⊕ ℝ | t < |example31Func z|} ∩ Ioi 0 =
        if t < 1 then Ioo 0 |Real.log t| else ∅ := by
    split_ifs with ht1
    · ext y
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Ioi, mem_Ioo, example31Func_inr]
      constructor
      · rintro ⟨hy_lt, hy_pos⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hy_pos h, abs_of_pos (Real.exp_pos _)] at hy_lt
        have hlog : Real.log t < -y :=
          (Real.log_lt_log ht hy_lt).trans_eq (Real.log_exp (-y))
        rw [abs_of_neg (Real.log_neg ht ht1)]
        exact ⟨hy_pos, by linarith⟩
      · rintro ⟨hy_pos, hy_hi⟩
        rw [abs_of_neg (Real.log_neg ht ht1)] at hy_hi
        refine ⟨?_, hy_pos⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hy_pos h, abs_of_pos (Real.exp_pos _)]
        exact (Real.log_lt_iff_lt_exp ht).mp (by linarith)
    · ext y
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Ioi, mem_empty_iff_false,
        iff_false, not_and, example31Func_inr]
      intro hy_lt hy_pos
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hy_pos h, abs_of_pos (Real.exp_pos _)] at hy_lt
      have hexp_lt : Real.exp (-y) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy_pos)
      linarith [not_lt.mp ht1]
  rw [hleft_set, hright_set, Real.volume_Ioo, sub_neg_eq_add, zero_add]
  have hright_vol :
      volume (if t < 1 then Ioo (0 : ℝ) |Real.log t| else ∅) =
        ENNReal.ofReal (if t < 1 then |Real.log t| else 0) := by
    split_ifs <;> simp [Real.volume_Ioo]
  rw [hright_vol, ← ENNReal.ofReal_add (Real.exp_pos _).le]
  split_ifs <;> positivity

/-- Norm asymptotics in Example 3.1:
$\|f\|_p^p \sim \Gamma(p+1)$ as $p \to \infty$, and $\|f\|_p^p \sim 1/p$ as $p \to 0^+$. -/
theorem example_3_1_norm_asymptotics :
    (fun p ↦ ∫ z, |example31Func z| ^ p ∂example31Measure) ~[atTop]
      (fun p ↦ Real.Gamma (p + 1)) ∧
    (fun p ↦ ∫ z, |example31Func z| ^ p ∂example31Measure) ~[𝓝[>] 0]
      (fun p ↦ 1 / p) := by
  have hgamma_lb : ∀ p : ℝ, 0 ≤ p → Real.exp (-1) ≤ Real.Gamma (p + 1) := by
    intro p hp
    rw [Real.Gamma_eq_integral (by positivity : 0 < p + 1)]
    have h_exp_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Ioi 1) := by
      simpa only [sub_self, Real.rpow_zero, mul_one] using
        (Real.GammaIntegral_convergent one_pos).mono_set (Ioi_subset_Ioi zero_le_one)
    have h_val : ∫ x in Ioi (1 : ℝ), Real.exp (-x) = Real.exp (-1) := by
      have him : (fun u : ℝ ↦ u + 1) '' Ioi 0 = Ioi (1 : ℝ) := by
        ext x
        simp only [mem_image, mem_Ioi]
        exact ⟨fun ⟨u, hu, h⟩ ↦ by linarith, fun hx ↦ ⟨x - 1, by linarith, by ring⟩⟩
      have hderiv : ∀ u ∈ Ioi (0 : ℝ),
          HasDerivWithinAt (fun x : ℝ ↦ x + 1) (1 : ℝ) (Ioi 0) u := by
        intro u _
        simpa using ((hasDerivAt_id u).add_const (1 : ℝ)).hasDerivWithinAt
      rw [← him, integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ)) measurableSet_Ioi
        hderiv (fun _ _ _ _ h ↦ by linarith)]
      have hcov : ∫ u in Ioi (0 : ℝ), |(1 : ℝ)| • Real.exp (-(u + 1)) =
          ∫ u in Ioi (0 : ℝ), Real.exp (-1) * Real.exp (-u) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
        rw [abs_one, one_smul, neg_add, add_comm (-u) (-1), Real.exp_add]
      rw [hcov, integral_const_mul,
        show (∫ u in Ioi (0 : ℝ), Real.exp (-u)) = 1 by
          simpa only [Real.rpow_one, div_one] using example_3_1_h_rpow_norm one_pos,
        mul_one]
    rw [← h_val]
    refine le_trans (setIntegral_mono_on h_exp_int
      ((Real.GammaIntegral_convergent (by positivity : 0 < p + 1)).mono_set
        (Ioi_subset_Ioi zero_le_one)) measurableSet_Ioi fun x hx ↦ ?_) ?_
    · rw [mem_Ioi] at hx
      rw [add_sub_cancel_right]
      exact le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_rpow hx.le hp)
    · refine setIntegral_mono_set (Real.GammaIntegral_convergent (by positivity : 0 < p + 1)) ?_
        (Eventually.of_forall fun _ hx ↦ Ioi_subset_Ioi zero_le_one hx)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt hx) _)
  constructor
  · refine isEquivalent_of_tendsto_one ?_
    have hratio : (fun p ↦ (∫ z, |example31Func z| ^ p ∂example31Measure) / Real.Gamma (p + 1))
        =ᶠ[atTop] fun p ↦ 1 + (1 / p) / Real.Gamma (p + 1) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
      rw [example_3_1_f_rpow_norm hp, add_div,
        div_self (Real.Gamma_pos_of_pos (by positivity : 0 < p + 1)).ne']
    have hrem : Tendsto (fun p : ℝ ↦ (1 / p) / Real.Gamma (p + 1)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [mul_zero] using
          (tendsto_const_nhds (x := Real.exp 1)).mul tendsto_inv_atTop_zero) ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
        exact div_nonneg (one_div_nonneg.mpr hp.le)
          (Real.Gamma_pos_of_pos (by positivity : 0 < p + 1)).le
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
        calc
          (1 / p) / Real.Gamma (p + 1) ≤ (1 / p) / Real.exp (-1) :=
            div_le_div_of_nonneg_left (one_div_nonneg.mpr hp.le) (Real.exp_pos _)
              (hgamma_lb p hp.le)
          _ = Real.exp 1 * p⁻¹ := by rw [Real.exp_neg, div_inv_eq_mul, one_div, mul_comm]
    have hlim := tendsto_const_nhds (x := (1 : ℝ)).add hrem
    rw [add_zero] at hlim
    exact hlim.congr' hratio.symm
  · refine isEquivalent_of_tendsto_one ?_
    have hratio : (fun p ↦ (∫ z, |example31Func z| ^ p ∂example31Measure) / (1 / p))
        =ᶠ[𝓝[>] 0] fun p ↦ p * Real.Gamma (p + 1) + 1 := by
      filter_upwards [self_mem_nhdsWithin] with p hp
      rw [mem_Ioi] at hp
      rw [example_3_1_f_rpow_norm hp, add_div, div_self (one_div_pos.mpr hp).ne', one_div,
        div_inv_eq_mul, mul_comm]
    have hgamma_lim : Tendsto (fun p : ℝ ↦ Real.Gamma (p + 1)) (𝓝[>] 0) (𝓝 1) := by
      have hdiff : DifferentiableAt ℝ Real.Gamma ((0 : ℝ) + 1) :=
        Real.differentiableAt_Gamma fun m h ↦ by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      have hcont : ContinuousAt (fun p : ℝ ↦ Real.Gamma (p + 1)) (0 : ℝ) :=
        hdiff.continuousAt.comp (g := Real.Gamma) (f := fun p : ℝ ↦ p + 1)
          (continuous_id.add continuous_const).continuousAt
      have h1 : Tendsto (fun p : ℝ ↦ Real.Gamma (p + 1)) (𝓝[>] 0) (𝓝 (Real.Gamma ((0 : ℝ) + 1))) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      rwa [zero_add, Real.Gamma_one] at h1
    have hmul : Tendsto (fun p : ℝ ↦ p * Real.Gamma (p + 1) + 1) (𝓝[>] 0) (𝓝 (0 * 1 + 1)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul hgamma_lim |>.add tendsto_const_nhds
    rw [zero_mul, zero_add] at hmul
    exact hmul.congr' hratio.symm

/-- True tail asymptotics for Example 3.1: $T[f](t) \sim |\ln t|$ as $t \to 0^+$ and
$T[f](t) = e^{-t}$ for all $t \ge 1$. -/
theorem example_3_1_tail_asymptotics :
    (fun t ↦ (tailMeasure example31Measure example31Func t).toReal) ~[𝓝[>] 0]
      (fun t ↦ |Real.log t|) ∧
    ∀ t ∈ Ici (1 : ℝ),
      tailMeasure example31Measure example31Func t = ENNReal.ofReal (Real.exp (-t)) := by
  constructor
  · refine isEquivalent_of_tendsto_one ?_
    have hratio : (fun t ↦ (tailMeasure example31Measure example31Func t).toReal / |Real.log t|)
        =ᶠ[𝓝[>] 0] fun t ↦ Real.exp (-t) * (-Real.log t)⁻¹ + 1 := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      rw [example_3_1_tail_exact ht.1, ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h,
        ENNReal.toReal_ofReal (add_nonneg (Real.exp_pos _).le (abs_nonneg _)), add_div,
        div_self (abs_pos.mpr (Real.log_neg ht.1 ht.2).ne).ne',
        abs_of_neg (Real.log_neg ht.1 ht.2), div_eq_mul_inv]
    have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-t)) (𝓝[>] 0) (𝓝 1) := by
      have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) (𝓝[>] 0) (𝓝 (Real.exp (-(0 : ℝ)))) :=
        (Real.continuous_exp.comp continuous_neg).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      rwa [neg_zero, Real.exp_zero] at h1
    have hlog_inv : Tendsto (fun t : ℝ ↦ (-Real.log t)⁻¹) (𝓝[>] 0) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    have hlim := (hexp_lim.mul hlog_inv).add (tendsto_const_nhds (x := (1 : ℝ)))
    rw [mul_zero, zero_add] at hlim
    exact hlim.congr' hratio.symm
  · intro t ht
    rw [mem_Ici] at ht
    rw [example_3_1_tail_exact (lt_of_lt_of_le zero_lt_one ht),
      ite_eq_right_iff.mpr fun h ↦ absurd ht (not_le.mpr h), add_zero]

end Example31

end Papers.arxiv_2110_02761
