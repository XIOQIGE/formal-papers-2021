module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Mehlitz, Gerd Wachsmuth,
   "Subdifferentiation of Nonconvex Sparsity-Promoting Functionals on Lebesgue Spaces",
   arXiv:2107.09340v1, https://arxiv.org/abs/2107.09340, DOI: https://doi.org/10.1137/21m1435173.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09340.Basic

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Order-$s$ Slowly Decreasing Functions and Monotone Intermediate Value Theorem

Formalization of the definition, sufficient conditions, monotone intermediate value lemma, and
weak-Lebesgue-type characterization of order-$s$ slowly decreasing functions from §2.5 ("Slowly
decreasing functions") of Patrick Mehlitz and Gerd Wachsmuth, *Subdifferentiation of nonconvex
sparsity-promoting functionals on Lebesgue spaces*
(`SubdifferentialsSparsity.tex`, `arXiv:2107.09340v1`,
lines 542–931). Concrete examples and counterexamples on $(0, 1)$ are developed in
`Papers.arxiv_2107_09340.SlowlyDecreasingExamples`.

## Main declarations

- `IsSlowlyDecreasing`, `isSlowlyDecreasing_def`, `isSlowlyDecreasing_iff`,
  `isSlowlyDecreasing_iff_ae`, `isSlowlyDecreasing_iff_nhdsGT`, `isSlowlyDecreasing_zero`.
- `isSlowlyDecreasing_of_bounded_away_from_zero`, `isSlowlyDecreasing_of_memLp_inv_abs`,
  `tendsto_measureReal_mul_rpow_neg_of_memLp_inv_abs`.
- `ivtRoot`, `ivtRoot_def`, `ivtRoot_spec`, `existsUnique_monotone_rpow_ivt`,
  `eq_ivtRoot_of_tendsto`, `tendsto_ivtRoot_nhdsGT_zero`, `tendsto_ivtRoot_zero_iff`,
  `tendsto_ivtRoot_zero_of_forall_pos`, `counterexample_ivt_tendsto_zero`.
- `isSlowlyDecreasing_iff_tendsto_measureReal_mul_rpow_neg`.

## Source correspondence

- Definition 2.4: `IsSlowlyDecreasing`, `isSlowlyDecreasing_def`,
  `isSlowlyDecreasing_iff`, `isSlowlyDecreasing_iff_ae`, `isSlowlyDecreasing_iff_nhdsGT`,
  `isSlowlyDecreasing_zero`.
- Lemma 2.5: `isSlowlyDecreasing_of_bounded_away_from_zero`.
- Lemma 2.7: `isSlowlyDecreasing_of_memLp_inv_abs`.
- Lemma 2.9: `ivtRoot`, `ivtRoot_def`, `ivtRoot_spec`, `existsUnique_monotone_rpow_ivt`,
  `eq_ivtRoot_of_tendsto`, `tendsto_ivtRoot_nhdsGT_zero`, `tendsto_ivtRoot_zero_iff`,
  `tendsto_ivtRoot_zero_of_forall_pos`, `counterexample_ivt_tendsto_zero`.
- Theorem 2.10: `isSlowlyDecreasing_iff_tendsto_measureReal_mul_rpow_neg`,
  `tendsto_measureReal_mul_rpow_neg_of_memLp_inv_abs`.

## Formalization Notes

In `SubdifferentialsSparsity.tex` (`arXiv:2107.09340v1`),
Lemma 2.9 (lines 735–776) assumes only that $g \colon [0,\infty) \to [0,\infty)$ is
monotonically increasing and not identically $0$, and states in its final sentence that as
$C \searrow 0$ the unique root $\gamma_C > 0$ satisfies $\gamma_C \searrow 0$. That final sentence
does not hold when $g$ vanishes on a nondegenerate interval $[0, \delta]$ ($\delta > 0$): in
general $\gamma_C \to \inf\{t > 0 \mid g(t) > 0\}$ as $C \to 0^+$. We prove the exact general
limit (`tendsto_ivtRoot_nhdsGT_zero`), the sharp equivalence
$\gamma_C \to 0 \iff \forall \varepsilon > 0,\, g(\varepsilon) > 0$ (`tendsto_ivtRoot_zero_iff`,
`tendsto_ivtRoot_zero_of_forall_pos`), and an explicit counterexample $g = \mathbf{1}_{(1,\infty)}$
(`counterexample_ivt_tendsto_zero`, realized as the distribution function of the constant $1$
element of $L^2((0,1))$ in `counterexample_ivt_from_const_lp`). In Theorem 2.10, the case where
$g$ vanishes on some $(0,\varepsilon)$ is handled directly via
`isSlowlyDecreasing_of_bounded_away_from_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2107_09340

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Definition and Basic API of Order-$s$ Slowly Decreasing Functions -/

section Definition

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An element `uBar : Lp ℝ s μ` is order-`s` slowly decreasing (`IsSlowlyDecreasing μ uBar`) if
for every sequence `A : ℕ → Set Ω` of measurable subsets of `{x | uBar x ≠ 0}` with
`0 < μ.real (A k)` and `μ.real (A k) → 0`, the ratio
`μ.real (A k) / setLpNorm μ s.toReal (A k) uBar` tends to `0`. -/
def IsSlowlyDecreasing (μ : Measure Ω) {s : ℝ≥0∞} (uBar : Lp ℝ s μ) : Prop :=
  ∀ A : ℕ → Set Ω, (∀ k, MeasurableSet (A k)) → (∀ k, A k ⊆ {x | uBar x ≠ 0}) →
    (∀ k, 0 < μ.real (A k)) → Tendsto (fun k ↦ μ.real (A k)) atTop (𝓝 0) →
    Tendsto (fun k ↦ μ.real (A k) / setLpNorm μ s.toReal (A k) uBar) atTop (𝓝 0)

/-- Definitional unfolding of `IsSlowlyDecreasing`. -/
theorem isSlowlyDecreasing_def (μ : Measure Ω) {s : ℝ≥0∞} (uBar : Lp ℝ s μ) :
    IsSlowlyDecreasing μ uBar =
      (∀ A : ℕ → Set Ω, (∀ k, MeasurableSet (A k)) → (∀ k, A k ⊆ {x | uBar x ≠ 0}) →
        (∀ k, 0 < μ.real (A k)) → Tendsto (fun k ↦ μ.real (A k)) atTop (𝓝 0) →
        Tendsto (fun k ↦ μ.real (A k) / setLpNorm μ s.toReal (A k) uBar) atTop (𝓝 0)) := rfl

/-- Logical equivalence unfolding `IsSlowlyDecreasing`. -/
@[simp, grind =]
theorem isSlowlyDecreasing_iff {μ : Measure Ω} {s : ℝ≥0∞} {uBar : Lp ℝ s μ} :
    IsSlowlyDecreasing μ uBar ↔
      ∀ A : ℕ → Set Ω, (∀ k, MeasurableSet (A k)) → (∀ k, A k ⊆ {x | uBar x ≠ 0}) →
        (∀ k, 0 < μ.real (A k)) → Tendsto (fun k ↦ μ.real (A k)) atTop (𝓝 0) →
        Tendsto (fun k ↦ μ.real (A k) / setLpNorm μ s.toReal (A k) uBar) atTop (𝓝 0) := Iff.rfl

/-- Equivalent formulation of `IsSlowlyDecreasing` allowing sets `A k` on which `uBar ≠ 0` holds
almost everywhere instead of pointwise everywhere. -/
theorem isSlowlyDecreasing_iff_ae {μ : Measure Ω} {s : ℝ≥0∞} {uBar : Lp ℝ s μ} :
    IsSlowlyDecreasing μ uBar ↔
      ∀ A : ℕ → Set Ω, (∀ k, MeasurableSet (A k)) → (∀ k, ∀ᵐ x ∂μ, x ∈ A k → uBar x ≠ 0) →
        (∀ k, 0 < μ.real (A k)) → Tendsto (fun k ↦ μ.real (A k)) atTop (𝓝 0) →
        Tendsto (fun k ↦ μ.real (A k) / setLpNorm μ s.toReal (A k) uBar) atTop (𝓝 0) := by
  rw [isSlowlyDecreasing_iff]
  refine ⟨fun hSD A hAm hae hpos hlim ↦ ?_,
    fun h A hAm hsub ↦ h A hAm (fun k ↦ Eventually.of_forall fun _ hx ↦ hsub k hx)⟩
  let f := (Lp.aestronglyMeasurable uBar).mk uBar
  have huf : uBar =ᵐ[μ] f := (Lp.aestronglyMeasurable uBar).ae_eq_mk
  let Z : Set Ω := {x | f x = 0}
  have hZ_meas : MeasurableSet Z :=
    (Lp.aestronglyMeasurable uBar).stronglyMeasurable_mk.measurable (measurableSet_singleton 0)
  have hnull_eq : μ {x | uBar x ≠ f x} = 0 := ae_iff.1 huf
  let N : Set Ω := toMeasurable μ {x | uBar x ≠ f x}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable μ _
  have hN_zero : μ N = 0 := by rw [measure_toMeasurable, hnull_eq]
  let B : ℕ → Set Ω := fun k ↦ A k \ (Z ∪ N)
  have hBm : ∀ k, MeasurableSet (B k) := fun k ↦ (hAm k).diff (hZ_meas.union hN_meas)
  have hBsub : ∀ k, B k ⊆ {x | uBar x ≠ 0} := fun k x ⟨_, hx⟩ ↦ by
    change uBar x ≠ 0
    have hxZ : f x ≠ 0 := fun h ↦ hx (Or.inl h)
    have hxN : uBar x = f x := by_contra fun hne ↦ hx (Or.inr (subset_toMeasurable μ _ hne))
    rwa [hxN]
  have hBA_ae : ∀ k, B k =ᵐ[μ] A k := fun k ↦ by
    filter_upwards [hae k, huf, measure_eq_zero_iff_ae_notMem.1 hN_zero] with x hx hfx hxN
    exact ⟨fun h ↦ h.1,
      fun hA ↦ ⟨hA, fun hZN ↦ hZN.elim (fun hZ ↦ hx hA (hfx.trans hZ)) hxN⟩⟩
  have hmeas_eq : ∀ k, μ.real (B k) = μ.real (A k) := fun k ↦ measureReal_congr (hBA_ae k)
  have hnorm_eq : ∀ k, setLpNorm μ s.toReal (B k) uBar = setLpNorm μ s.toReal (A k) uBar :=
    fun k ↦ setLpNorm_congr_ae_set (hBA_ae k) uBar
  simpa only [hmeas_eq, hnorm_eq] using hSD B hBm hBsub
    (fun k ↦ by rw [hmeas_eq]; exact hpos k) (hlim.congr fun k ↦ (hmeas_eq k).symm)

/-- Filter `𝓝[>] 0` characterization of `IsSlowlyDecreasing`: for `1 ≤ s < ∞`, `uBar` is order-`s`
slowly decreasing if and only if for every sequence of measurable subsets `A k ⊆ {x | uBar x ≠ 0}`
with `μ.real (A k)` tending to `0` through positive values, the ratio
`μ.real (A k) / setLpNorm μ s.toReal (A k) uBar` tends to `0` through positive values. -/
theorem isSlowlyDecreasing_iff_nhdsGT {μ : Measure Ω} {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ∞)
    {uBar : Lp ℝ s μ} :
    IsSlowlyDecreasing μ uBar ↔
      ∀ A : ℕ → Set Ω, (∀ k, MeasurableSet (A k)) → (∀ k, A k ⊆ {x | uBar x ≠ 0}) →
        Tendsto (fun k ↦ μ.real (A k)) atTop (𝓝[>] 0) →
        Tendsto (fun k ↦ μ.real (A k) / setLpNorm μ s.toReal (A k) uBar) atTop (𝓝[>] 0) := by
  rw [isSlowlyDecreasing_iff]
  refine ⟨fun hSD A hAm hsub hlim ↦ ?_, fun h A hAm hsub hpos hlim0 ↦
    (h A hAm hsub (tendsto_nhdsWithin_iff.2 ⟨hlim0, Eventually.of_forall hpos⟩)).mono_right
      nhdsWithin_le_nhds⟩
  obtain ⟨hlim0, hev_pos⟩ := tendsto_nhdsWithin_iff.1 hlim
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev_pos
  have hshift := hSD (fun k ↦ A (k + N)) (fun k ↦ hAm (k + N)) (fun k ↦ hsub (k + N))
    (fun k ↦ hN (k + N) (Nat.le_add_left N k)) ((tendsto_add_atTop_iff_nat N).2 hlim0)
  refine tendsto_nhdsWithin_iff.2 ⟨(tendsto_add_atTop_iff_nat N).1 hshift, ?_⟩
  refine hev_pos.mono fun k hk ↦ div_pos hk ?_
  exact setLpNorm_pos_of_ae_ne_zero hs_top (hAm k) (ENNReal.toReal_pos_iff.1 hk).1
    (Eventually.of_forall fun _ hx ↦ hsub k hx)

/-- The zero element `0 : Lp ℝ s μ` is vacuously order-`s` slowly decreasing. -/
theorem isSlowlyDecreasing_zero {μ : Measure Ω} {s : ℝ≥0∞} :
    IsSlowlyDecreasing μ (0 : Lp ℝ s μ) := by
  rw [isSlowlyDecreasing_iff_ae]
  intro A _ hae hpos _
  exfalso
  have h0 : ∀ᵐ x ∂μ, x ∉ A 0 := by
    filter_upwards [hae 0, Lp.coeFn_zero ℝ s μ] with x hx h0x hxA
    exact hx hxA h0x
  have hμ0 : μ (A 0) = 0 := measure_eq_zero_iff_ae_notMem.2 h0
  have := hpos 0
  rw [measureReal_def, hμ0, ENNReal.toReal_zero] at this
  exact lt_irrefl 0 this

end Definition

/-! ### 2. Sufficient Conditions: Bounded Away From Zero and $L^r$ Reciprocal -/

section SufficientConditions

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma holder_toReal_identities {r s : ℝ≥0∞} [r.HolderConjugate s]
    (hs1 : 1 < s) (hs_top : s ≠ ∞) :
    1 < s.toReal ∧ 1 < r.toReal ∧ r ≠ ∞ ∧
      (1 : ℝ) / r.toReal + 1 / s.toReal = 1 ∧
      r.toReal * s.toReal / (r.toReal + s.toReal) = 1 ∧
      1 - 1 / s.toReal = 1 / r.toReal := by
  have hr_lt : r < ∞ := (ENNReal.HolderConjugate.lt_top_iff_one_lt r s).2 hs1
  have hr_top : r ≠ ∞ := hr_lt.ne
  have hr1 : 1 < r := (ENNReal.HolderConjugate.lt_top_iff_one_lt s r).1 hs_top.lt_top
  have hs_real : 1 < s.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hs_top).2 hs1
  have hr_real : 1 < r.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hr_top).2 hr1
  have hinv_enn : r⁻¹ + s⁻¹ = 1 := ENNReal.HolderConjugate.inv_add_inv_eq_one r s
  have hinv_real : (1 : ℝ) / r.toReal + 1 / s.toReal = 1 := by
    have h := congr_arg ENNReal.toReal hinv_enn
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.2 (zero_lt_one.trans hr1).ne')
      (ENNReal.inv_ne_top.2 (zero_lt_one.trans hs1).ne'),
      ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at h
    simpa only [one_div] using h
  have hprod : r.toReal * s.toReal / (r.toReal + s.toReal) = 1 := by
    have hr0 : r.toReal ≠ 0 := (zero_lt_one.trans hr_real).ne'
    have hs0 : s.toReal ≠ 0 := (zero_lt_one.trans hs_real).ne'
    have hadd0 : r.toReal + s.toReal ≠ 0 := by linarith
    rw [div_eq_iff hadd0, one_mul]
    have h1 := hinv_real
    field_simp at h1
    linarith
  exact ⟨hs_real, hr_real, hr_top, hinv_real, hprod, by linarith⟩

private lemma tendsto_measure_zero_of_measureReal {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : ℕ → Set Ω} (hlim : Tendsto (fun k ↦ μ.real (A k)) atTop (𝓝 0)) :
    Tendsto (μ ∘ A) atTop (𝓝 0) := by
  have h := (ENNReal.continuous_ofReal.tendsto 0).comp hlim
  rw [ENNReal.ofReal_zero] at h
  refine h.congr fun k ↦ ?_
  simp [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ (A k))]

private lemma measure_pos_of_measureReal_pos {μ : Measure Ω} {A : Set Ω} (h : 0 < μ.real A) :
    0 < μ A := by
  by_contra h0; push Not at h0
  have h0' : μ A = 0 := le_antisymm h0 bot_le
  rw [measureReal_def, h0', ENNReal.toReal_zero] at h
  exact lt_irrefl 0 h

/-- If `uBar : Lp ℝ s μ` (`1 < s < ∞`) is bounded away from zero on `{uBar ≠ 0}` in the sense that
`μ {x | 0 < |uBar x| ∧ |uBar x| < ε} = 0` for some `ε > 0`, then `uBar` is order-`s` slowly
decreasing. -/
theorem isSlowlyDecreasing_of_bounded_away_from_zero {μ : Measure Ω} [IsFiniteMeasure μ]
    {s : ℝ≥0∞} (hs1 : 1 < s) (hs_top : s ≠ ∞) {uBar : Lp ℝ s μ}
    (hbdd : ∃ ε > 0, μ {x | 0 < |uBar x| ∧ |uBar x| < ε} = 0) :
    IsSlowlyDecreasing μ uBar := by
  obtain ⟨ε, hε, hnull⟩ := hbdd
  have : Fact (1 ≤ s) := ⟨hs1.le⟩
  have hs_real : 1 < s.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hs_top).2 hs1
  have hs_pos : 0 < s.toReal := zero_lt_one.trans hs_real
  have hexp_pos : 0 < 1 - 1 / s.toReal := by
    rw [sub_pos, div_lt_one hs_pos]; exact hs_real
  rw [isSlowlyDecreasing_iff]
  intro A hAm hsub hpos hlim
  have hae_ge : ∀ k, ∀ᵐ x ∂μ.restrict (A k), ε ^ s.toReal ≤ |uBar x| ^ s.toReal := fun k ↦ by
    rw [ae_restrict_iff' (hAm k)]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx hxA
    have hpos_u : 0 < |uBar x| := abs_pos.2 (hsub k hxA)
    have hge : ε ≤ |uBar x| := by
      by_contra hlt; push Not at hlt; exact hx ⟨hpos_u, hlt⟩
    exact Real.rpow_le_rpow hε.le hge hs_pos.le
  have hnorm_ge : ∀ k, ε * μ.real (A k) ^ (1 / s.toReal) ≤ setLpNorm μ s.toReal (A k) uBar := by
    intro k
    have hint_le : ε ^ s.toReal * μ.real (A k) ≤ ∫ x in A k, |uBar x| ^ s.toReal ∂μ := by
      have h := integral_mono_ae integrableOn_const
        (integrableOn_abs_rpow_lp hs_top hs_pos le_rfl (A k) uBar) (hae_ge k)
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at h
    have hrpow := Real.rpow_le_rpow (by positivity) hint_le (by positivity : (0 : ℝ) ≤ 1 / s.toReal)
    rw [Real.mul_rpow (Real.rpow_nonneg hε.le _) measureReal_nonneg,
      ← Real.rpow_mul hε.le, mul_one_div_cancel hs_pos.ne', Real.rpow_one, ← setLpNorm_def] at hrpow
    exact hrpow
  have hbound : ∀ k, μ.real (A k) / setLpNorm μ s.toReal (A k) uBar ≤
      ε⁻¹ * μ.real (A k) ^ (1 - 1 / s.toReal) := fun k ↦ by
    have hdenom_pos : 0 < ε * μ.real (A k) ^ (1 / s.toReal) :=
      mul_pos hε (Real.rpow_pos_of_pos (hpos k) _)
    calc μ.real (A k) / setLpNorm μ s.toReal (A k) uBar
        ≤ μ.real (A k) / (ε * μ.real (A k) ^ (1 / s.toReal)) :=
          div_le_div_of_nonneg_left (hpos k).le hdenom_pos (hnorm_ge k)
      _ = ε⁻¹ * (μ.real (A k) / μ.real (A k) ^ (1 / s.toReal)) := by ring
      _ = ε⁻¹ * μ.real (A k) ^ (1 - 1 / s.toReal) := by
          congr 1; rw [Real.rpow_sub (hpos k), Real.rpow_one]
  have hrhs_lim : Tendsto (fun k ↦ ε⁻¹ * μ.real (A k) ^ (1 - 1 / s.toReal)) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ ε⁻¹ * t ^ (1 - 1 / s.toReal)) 0 :=
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hexp_pos.le)).continuousAt
    have hcomp := hc.tendsto.comp hlim
    rw [show ε⁻¹ * (0 : ℝ) ^ (1 - 1 / s.toReal) = 0 by
      rw [Real.zero_rpow hexp_pos.ne', mul_zero]] at hcomp
    exact hcomp
  exact squeeze_zero (fun k ↦ div_nonneg (hpos k).le (setLpNorm_nonneg _ _ _ _)) hbound hrhs_lim

/-- If `|uBar|⁻¹ χ_{uBar ≠ 0}` belongs to `L^r(μ)` where `r` is Hölder conjugate to `s ∈ (1, ∞)`,
then `uBar` is order-`s` slowly decreasing. -/
theorem isSlowlyDecreasing_of_memLp_inv_abs {μ : Measure Ω} [IsFiniteMeasure μ]
    {r s : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ s)] [r.HolderConjugate s]
    (hs1 : 1 < s) (hs_top : s ≠ ∞) {uBar : Lp ℝ s μ}
    (hinv : MemLp (fun x ↦ if uBar x = 0 then (0 : ℝ) else |uBar x|⁻¹) r μ) :
    IsSlowlyDecreasing μ uBar := by
  obtain ⟨_, hr_real, hr_top, _, _, _⟩ := holder_toReal_identities (r := r) (s := s) hs1 hs_top
  have hr_pos : 0 < r.toReal := zero_lt_one.trans hr_real
  let g : Ω → ℝ := fun x ↦ if uBar x = 0 then (0 : ℝ) else |uBar x|⁻¹
  have hg_int : Integrable (fun x ↦ |g x| ^ r.toReal) μ := by
    simpa only [Real.norm_eq_abs] using hinv.integrable_norm_rpow
      (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' hr_top
  rw [isSlowlyDecreasing_iff]
  intro A hAm hsub hpos hlim
  have hint_zero : Tendsto (fun k ↦ ∫ x in A k, |g x| ^ r.toReal ∂μ) atTop (𝓝 0) :=
    hg_int.tendsto_setIntegral_nhds_zero (tendsto_measure_zero_of_measureReal hlim)
  have hnorm_g_zero : Tendsto (fun k ↦ (∫ x in A k, |g x| ^ r.toReal ∂μ) ^ (1 / r.toReal))
      atTop (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ t ^ (1 / r.toReal)) 0 :=
      (continuous_id.rpow_const fun _ ↦
        Or.inr (by positivity : (0 : ℝ) ≤ 1 / r.toReal)).continuousAt
    have hcomp := hc.tendsto.comp hint_zero
    rw [Real.zero_rpow (one_div_ne_zero hr_pos.ne')] at hcomp
    exact hcomp
  have hbound : ∀ k, μ.real (A k) / setLpNorm μ s.toReal (A k) uBar ≤
      (∫ x in A k, |g x| ^ r.toReal ∂μ) ^ (1 / r.toReal) := fun k ↦ by
    have hset_pos : 0 < setLpNorm μ s.toReal (A k) uBar :=
      setLpNorm_pos_of_ae_ne_zero hs_top (hAm k) (measure_pos_of_measureReal_pos (hpos k))
        (Eventually.of_forall fun _ hx ↦ hsub k hx)
    rw [div_le_iff₀ hset_pos]
    have hmul_eq : ∀ᵐ x ∂μ.restrict (A k), (1 : ℝ) = |uBar x| * |g x| := by
      rw [ae_restrict_iff' (hAm k)]
      refine Eventually.of_forall fun x hxA ↦ ?_
      have hne : uBar x ≠ 0 := hsub k hxA
      simp only [g, hne, ↓reduceIte, abs_inv, abs_abs]
      exact (mul_inv_cancel₀ (abs_ne_zero.2 hne)).symm
    have h1_eq : μ (A k) = eLpNorm (fun x ↦ |uBar x| * |g x|) 1 (μ.restrict (A k)) := by
      rw [← eLpNorm_congr_ae (p := 1) (μ := μ.restrict (A k)) hmul_eq,
        eLpNorm_const' (c := (1 : ℝ)) one_ne_zero ENNReal.one_ne_top]
      simp
    have hu_aesm : AEStronglyMeasurable (fun x ↦ |uBar x|) (μ.restrict (A k)) :=
      (Lp.aestronglyMeasurable uBar).norm.restrict
    have hg_aesm : AEStronglyMeasurable (fun x ↦ |g x|) (μ.restrict (A k)) :=
      hinv.aestronglyMeasurable.norm.restrict
    have hholder : eLpNorm (fun x ↦ |uBar x| * |g x|) 1 (μ.restrict (A k)) ≤
        eLpNorm (fun x ↦ |uBar x|) s (μ.restrict (A k)) *
          eLpNorm (fun x ↦ |g x|) r (μ.restrict (A k)) := by
      simpa using eLpNorm_le_eLpNorm_mul_eLpNorm (p := s) (q := r) (r := 1)
        (μ := μ.restrict (A k)) (fun a b : ℝ ↦ a * b) 1 continuous_mul hu_aesm hg_aesm
        (Eventually.of_forall fun _ ↦ by simp)
    have hu_eLp_eq : eLpNorm (fun x ↦ |uBar x|) s (μ.restrict (A k)) =
        eLpNorm uBar s (μ.restrict (A k)) :=
      eLpNorm_congr_norm_ae hu_aesm (Lp.aestronglyMeasurable uBar).restrict
        (Eventually.of_forall fun _ ↦ by simp)
    have hg_eLp_eq : eLpNorm (fun x ↦ |g x|) r (μ.restrict (A k)) =
        eLpNorm g r (μ.restrict (A k)) :=
      eLpNorm_congr_norm_ae hg_aesm hinv.aestronglyMeasurable.restrict
        (Eventually.of_forall fun _ ↦ by simp)
    have hfin_u : eLpNorm (fun x ↦ |uBar x|) s (μ.restrict (A k)) ≠ ∞ := by
      rw [hu_eLp_eq]
      exact ((eLpNorm_mono_measure uBar Measure.restrict_le_self).trans_lt
        (Lp.eLpNorm_lt_top uBar)).ne
    have hfin_g : eLpNorm (fun x ↦ |g x|) r (μ.restrict (A k)) ≠ ∞ := by
      rw [hg_eLp_eq]
      exact ((eLpNorm_mono_measure g Measure.restrict_le_self).trans_lt hinv.eLpNorm_lt_top).ne
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin_u hfin_g) (h1_eq.le.trans hholder)
    rw [ENNReal.toReal_mul, ← measureReal_def, hu_eLp_eq, hg_eLp_eq] at htr
    have hu_eq : (eLpNorm uBar s (μ.restrict (A k))).toReal = setLpNorm μ s.toReal (A k) uBar :=
      (setLpNorm_toReal_eq_eLpNorm_restrict hs_top (A k) uBar).symm
    have hg_eq : (eLpNorm g r (μ.restrict (A k))).toReal =
        (∫ x in A k, |g x| ^ r.toReal ∂μ) ^ (1 / r.toReal) := by
      rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal
        (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' hr_top hinv.aestronglyMeasurable.restrict]
      simp only [Real.norm_eq_abs, one_div]; rfl
    rw [hu_eq, hg_eq, mul_comm] at htr
    exact htr
  exact squeeze_zero (fun k ↦ div_nonneg (hpos k).le (setLpNorm_nonneg _ _ _ _)) hbound hnorm_g_zero

end SufficientConditions

/-! ### 3. Intermediate Value Theorem for Monotone Functions -/

section MonotoneIVT

/-- The canonical monotone intermediate value root
`ivtRoot g α C = sInf {t > 0 | C / t ^ α ≤ g t}`. -/
noncomputable def ivtRoot (g : ℝ → ℝ) (α C : ℝ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ C / t ^ α ≤ g t}

/-- Definitional unfolding of `ivtRoot`. -/
theorem ivtRoot_def (g : ℝ → ℝ) (α C : ℝ) :
    ivtRoot g α C = sInf {t : ℝ | 0 < t ∧ C / t ^ α ≤ g t} := rfl

/-- Characterization of `ivtRoot g α C`: positivity, left/right limits as `sSup`/`sInf`, and the
sandwiched inequality `sSup (g '' Ioo 0 γ) ≤ C / γ ^ α ≤ sInf (g '' Ioi γ)`. -/
theorem ivtRoot_spec {g : ℝ → ℝ} (hg_mono : MonotoneOn g (Ici 0))
    (hg_nonneg : ∀ t ≥ 0, 0 ≤ g t) (hg_ne : ∃ t ≥ 0, g t ≠ 0) {α : ℝ} (hα : 0 < α)
    {C : ℝ} (hC : 0 < C) :
    0 < ivtRoot g α C ∧
      Tendsto g (𝓝[<] ivtRoot g α C) (𝓝 (sSup (g '' Ioo 0 (ivtRoot g α C)))) ∧
      Tendsto g (𝓝[>] ivtRoot g α C) (𝓝 (sInf (g '' Ioi (ivtRoot g α C)))) ∧
      sSup (g '' Ioo 0 (ivtRoot g α C)) ≤ C / ivtRoot g α C ^ α ∧
      C / ivtRoot g α C ^ α ≤ sInf (g '' Ioi (ivtRoot g α C)) := by
  let S : Set ℝ := {t : ℝ | 0 < t ∧ C / t ^ α ≤ g t}
  obtain ⟨t₀, ht₀_nonneg, hgt₀_ne⟩ := hg_ne
  have hgt₀_pos : 0 < g t₀ := lt_of_le_of_ne (hg_nonneg t₀ ht₀_nonneg) hgt₀_ne.symm
  have hS_ne : S.Nonempty := by
    let T : ℝ := max (t₀ + 1) ((C / g t₀) ^ (1 / α) + 1)
    have hT_pos : 0 < T := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have ht₀_le_T : t₀ ≤ T := le_trans (by linarith) (le_max_left _ _)
    have hT_gt : (C / g t₀) ^ (1 / α) < T := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hpow : C / g t₀ ≤ T ^ α := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hC.le hgt₀_pos.le) _)
        hT_gt.le hα.le
      rwa [← Real.rpow_mul (div_nonneg hC.le hgt₀_pos.le), one_div_mul_cancel hα.ne',
        Real.rpow_one] at h1
    have hdiv : C / T ^ α ≤ g t₀ := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hT_pos α)]
      have h2 := (div_le_iff₀ hgt₀_pos).1 hpow; linarith
    exact ⟨T, hT_pos, hdiv.trans (hg_mono ht₀_nonneg hT_pos.le ht₀_le_T)⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.le⟩
  have hγ_pos : 0 < ivtRoot g α C := by
    rw [ivtRoot_def]; by_contra hγ0; push Not at hγ0
    have hγ_eq : sInf S = 0 := le_antisymm hγ0 (le_csInf hS_ne fun _ ht ↦ ht.1.le)
    let M : ℝ := g 1 + 1
    have hM_pos : 0 < M := by linarith [hg_nonneg 1 zero_le_one]
    have hδ_pos : 0 < min 1 ((C / M) ^ (1 / α)) :=
      lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos hC hM_pos) _)
    obtain ⟨t, htS, ht_lt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : sInf S < _)
    have ht_pow_lt : t ^ α < C / M := by
      have h1 := Real.rpow_lt_rpow htS.1.le (ht_lt.trans_le (min_le_right _ _)) hα
      rwa [← Real.rpow_mul (div_nonneg hC.le hM_pos.le), one_div_mul_cancel hα.ne',
        Real.rpow_one] at h1
    have hgt_le : g t ≤ g 1 := hg_mono htS.1.le zero_le_one (ht_lt.le.trans (min_le_left _ _))
    have hM_lt : M < C / t ^ α := by
      rw [lt_div_iff₀ (Real.rpow_pos_of_pos htS.1 α)]
      have h2 := (lt_div_iff₀ hM_pos).1 ht_pow_lt; linarith
    linarith [htS.2]
  let γ := ivtRoot g α C
  have hbdd_left : BddAbove (g '' Ioo 0 γ) :=
    ⟨g γ, by rintro _ ⟨x, hx, rfl⟩; exact hg_mono hx.1.le hγ_pos.le hx.2.le⟩
  have hbdd_right : BddBelow (g '' Ioi γ) :=
    ⟨g γ, by rintro _ ⟨x, hx, rfl⟩; exact hg_mono hγ_pos.le (hγ_pos.trans hx).le (le_of_lt hx)⟩
  have hL_left : Tendsto g (𝓝[<] γ) (𝓝 (sSup (g '' Ioo 0 γ))) :=
    (hg_mono.mono fun (_ : ℝ) (hx : _ ∈ Ioo 0 γ) ↦ hx.1.le).tendsto_nhdsWithin_Ioo_left
      ⟨γ / 2, half_pos hγ_pos, half_lt_self hγ_pos⟩ hbdd_left
  have hL_right : Tendsto g (𝓝[>] γ) (𝓝 (sInf (g '' Ioi γ))) :=
    (hg_mono.mono fun (_ : ℝ) (hx : _ ∈ Ioi γ) ↦ (hγ_pos.trans hx).le).tendsto_nhdsGT hbdd_right
  have hcont_rhs : ContinuousAt (fun t : ℝ ↦ C / t ^ α) γ :=
    continuousAt_const.div (continuousAt_id.rpow continuousAt_const (Or.inl hγ_pos.ne'))
      (Real.rpow_pos_of_pos hγ_pos α).ne'
  have hleft_le : sSup (g '' Ioo 0 γ) ≤ C / γ ^ α := by
    refine le_of_tendsto_of_tendsto hL_left (hcont_rhs.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT hγ_pos] with t ht
    by_contra hlt; push Not at hlt
    exact (csInf_le hS_bdd ⟨ht.1, hlt.le⟩).not_gt ht.2
  have hright_ge : C / γ ^ α ≤ sInf (g '' Ioi γ) := by
    refine le_of_tendsto_of_tendsto (hcont_rhs.tendsto.mono_left nhdsWithin_le_nhds) hL_right ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : γ < t)
    obtain ⟨u, huS, hu_lt⟩ := exists_lt_of_csInf_lt hS_ne ht
    calc C / t ^ α ≤ C / u ^ α :=
          div_le_div_of_nonneg_left hC.le (Real.rpow_pos_of_pos huS.1 α)
            (Real.rpow_le_rpow huS.1.le hu_lt.le hα.le)
      _ ≤ g u := huS.2
      _ ≤ g t := hg_mono huS.1.le (hγ_pos.trans ht).le hu_lt.le
  exact ⟨hγ_pos, hL_left, hL_right, hleft_le, hright_ge⟩

/-- Existence and uniqueness of the monotone intermediate value root: for any `g : ℝ → ℝ` monotone
and nonnegative on `[0, ∞)` with `∃ t ≥ 0, g t ≠ 0`, and any `α > 0`, `C > 0`, there is a unique
`γ > 0` such that the left limit `L_left` and right limit `L_right` of `g` at `γ` satisfy
`L_left ≤ C / γ ^ α ≤ L_right`. -/
theorem existsUnique_monotone_rpow_ivt {g : ℝ → ℝ} (hg_mono : MonotoneOn g (Ici 0))
    (hg_nonneg : ∀ t ≥ 0, 0 ≤ g t) (hg_ne : ∃ t ≥ 0, g t ≠ 0) {α : ℝ} (hα : 0 < α)
    {C : ℝ} (hC : 0 < C) :
    ∃! γ : ℝ, 0 < γ ∧ ∃ L_left L_right : ℝ,
      Tendsto g (𝓝[<] γ) (𝓝 L_left) ∧ Tendsto g (𝓝[>] γ) (𝓝 L_right) ∧
        L_left ≤ C / γ ^ α ∧ C / γ ^ α ≤ L_right := by
  obtain ⟨hγ_pos, hL_left, hL_right, hleft_le, hright_ge⟩ :=
    ivtRoot_spec hg_mono hg_nonneg hg_ne hα hC
  let γ := ivtRoot g α C
  refine ⟨γ, ⟨hγ_pos, _, _, hL_left, hL_right, hleft_le, hright_ge⟩, ?_⟩
  rintro γ' ⟨hγ'_pos, L₁, L₂, hT₁, hT₂, hle₁, hle₂⟩
  by_contra hne
  have hanti : ∀ {a b : ℝ}, 0 < a → a < b → C / b ^ α < C / a ^ α := fun ha hab ↦
    div_lt_div_of_pos_left hC (Real.rpow_pos_of_pos ha α) (Real.rpow_lt_rpow ha.le hab hα)
  have hbdd_left : BddAbove (g '' Ioo 0 γ) :=
    ⟨g γ, by rintro _ ⟨x, hx, rfl⟩; exact hg_mono hx.1.le hγ_pos.le hx.2.le⟩
  have hbdd_right : BddBelow (g '' Ioi γ) :=
    ⟨g γ, by rintro _ ⟨x, hx, rfl⟩; exact hg_mono hγ_pos.le (hγ_pos.trans hx).le (le_of_lt hx)⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm : (γ' + γ) / 2 ∈ Ioo γ' γ := ⟨by linarith, by linarith⟩
    have hL₂_le : L₂ ≤ g ((γ' + γ) / 2) := by
      refine le_of_tendsto hT₂ ?_
      filter_upwards [Ioo_mem_nhdsGT hm.1] with t ht
      exact hg_mono (hγ'_pos.trans ht.1).le (hγ'_pos.trans hm.1).le ht.2.le
    have hgm_le : g ((γ' + γ) / 2) ≤ sSup (g '' Ioo 0 γ) :=
      le_csSup hbdd_left ⟨(γ' + γ) / 2, ⟨by linarith, hm.2⟩, rfl⟩
    linarith [hanti hγ'_pos hlt]
  · have hm : (γ + γ') / 2 ∈ Ioo γ γ' := ⟨by linarith, by linarith⟩
    have hR_le : sInf (g '' Ioi γ) ≤ g ((γ + γ') / 2) :=
      csInf_le hbdd_right ⟨(γ + γ') / 2, hm.1, rfl⟩
    have hgm_le : g ((γ + γ') / 2) ≤ L₁ := by
      refine ge_of_tendsto hT₁ ?_
      filter_upwards [Ioo_mem_nhdsLT hm.2] with t ht
      exact hg_mono (hγ_pos.trans hm.1).le (hγ_pos.trans (hm.1.trans ht.1)).le ht.1.le
    linarith [hanti hγ_pos hgt]

/-- Uniqueness identification: any `γ > 0` satisfying the monotone IVT inequalities equals
`ivtRoot g α C`. -/
theorem eq_ivtRoot_of_tendsto {g : ℝ → ℝ} (hg_mono : MonotoneOn g (Ici 0))
    (hg_nonneg : ∀ t ≥ 0, 0 ≤ g t) (hg_ne : ∃ t ≥ 0, g t ≠ 0) {α : ℝ} (hα : 0 < α)
    {C γ L_left L_right : ℝ} (hC : 0 < C) (hγ : 0 < γ)
    (hL₁ : Tendsto g (𝓝[<] γ) (𝓝 L_left)) (hL₂ : Tendsto g (𝓝[>] γ) (𝓝 L_right))
    (hle₁ : L_left ≤ C / γ ^ α) (hle₂ : C / γ ^ α ≤ L_right) :
    γ = ivtRoot g α C := by
  obtain ⟨_, _, huniq⟩ := existsUnique_monotone_rpow_ivt hg_mono hg_nonneg hg_ne hα hC
  obtain ⟨hpos, hT₁, hT₂, h1, h2⟩ := ivtRoot_spec hg_mono hg_nonneg hg_ne hα hC
  exact (huniq γ ⟨hγ, L_left, L_right, hL₁, hL₂, hle₁, hle₂⟩).trans
    (huniq (ivtRoot g α C) ⟨hpos, _, _, hT₁, hT₂, h1, h2⟩).symm

/-- Exact general limit as `C → 0⁺`: `ivtRoot g α C` converges to `sInf {t > 0 | 0 < g t}`
(which need not be `0` when `g` vanishes near `0`). -/
theorem tendsto_ivtRoot_nhdsGT_zero {g : ℝ → ℝ} (hg_mono : MonotoneOn g (Ici 0))
    (hg_nonneg : ∀ t ≥ 0, 0 ≤ g t) (hg_ne : ∃ t ≥ 0, g t ≠ 0) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun C ↦ ivtRoot g α C) (𝓝[>] 0) (𝓝 (sInf {t : ℝ | 0 < t ∧ 0 < g t})) := by
  let P : Set ℝ := {t : ℝ | 0 < t ∧ 0 < g t}
  obtain ⟨t₀, ht₀_nonneg, hgt₀_ne⟩ := hg_ne
  have hgt₀_pos : 0 < g t₀ := lt_of_le_of_ne (hg_nonneg t₀ ht₀_nonneg) hgt₀_ne.symm
  have ht₁_mem : t₀ + 1 ∈ Ici (0 : ℝ) := by change (0 : ℝ) ≤ t₀ + 1; linarith
  have hP_ne : P.Nonempty :=
    ⟨t₀ + 1, by linarith, hgt₀_pos.trans_le (hg_mono ht₀_nonneg ht₁_mem (by linarith))⟩
  have hP_bdd : BddBelow P := ⟨0, fun _ ht ↦ ht.1.le⟩
  have hge_δ : ∀ {C : ℝ}, 0 < C → sInf P ≤ ivtRoot g α C := fun {C} hC ↦ by
    rw [ivtRoot_def]
    have hS_ne : {t : ℝ | 0 < t ∧ C / t ^ α ≤ g t}.Nonempty := by
      have ⟨hpos, _, _, _, hright⟩ :=
        ivtRoot_spec hg_mono hg_nonneg ⟨t₀, ht₀_nonneg, hgt₀_ne⟩ hα hC
      refine ⟨ivtRoot g α C + 1, by linarith, ?_⟩
      have hdiv : C / (ivtRoot g α C + 1) ^ α ≤ C / ivtRoot g α C ^ α :=
        div_le_div_of_nonneg_left hC.le (Real.rpow_pos_of_pos hpos α)
          (Real.rpow_le_rpow hpos.le (by linarith) hα.le)
      have hL_le : sInf (g '' Ioi (ivtRoot g α C)) ≤ g (ivtRoot g α C + 1) :=
        csInf_le ⟨g (ivtRoot g α C), by
          rintro _ ⟨x, hx, rfl⟩; exact hg_mono hpos.le (hpos.trans hx).le (le_of_lt hx)⟩
          ⟨ivtRoot g α C + 1, lt_add_one _, rfl⟩
      exact hdiv.trans (hright.trans hL_le)
    refine le_csInf hS_ne fun t ht ↦ csInf_le hP_bdd ⟨ht.1, ?_⟩
    exact (div_pos hC (Real.rpow_pos_of_pos ht.1 α)).trans_le ht.2
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨t, htP, ht_lt⟩ := exists_lt_of_csInf_lt hP_ne (by linarith : sInf P < sInf P + ε)
  filter_upwards [Ioo_mem_nhdsGT (mul_pos (Real.rpow_pos_of_pos htP.1 α) htP.2)]
    with C ⟨hC_pos, hC_lt⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hge_δ hC_pos))]
  have hivt_le : ivtRoot g α C ≤ t :=
    csInf_le ⟨0, fun _ hu ↦ hu.1.le⟩
      ⟨htP.1, (div_le_iff₀ (Real.rpow_pos_of_pos htP.1 α)).2 (by linarith)⟩
  linarith

/-- Sharp characterization of when `ivtRoot g α C → 0` as `C → 0⁺`: this holds if and only if
`g ε > 0` for every `ε > 0`. -/
theorem tendsto_ivtRoot_zero_iff {g : ℝ → ℝ} (hg_mono : MonotoneOn g (Ici 0))
    (hg_nonneg : ∀ t ≥ 0, 0 ≤ g t) (hg_ne : ∃ t ≥ 0, g t ≠ 0) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun C ↦ ivtRoot g α C) (𝓝[>] 0) (𝓝 0) ↔ ∀ ε > 0, 0 < g ε := by
  have hlim := tendsto_ivtRoot_nhdsGT_zero hg_mono hg_nonneg hg_ne hα
  let P : Set ℝ := {t : ℝ | 0 < t ∧ 0 < g t}
  obtain ⟨t₀, ht₀_nonneg, hgt₀_ne⟩ := hg_ne
  have hgt₀_pos : 0 < g t₀ := lt_of_le_of_ne (hg_nonneg t₀ ht₀_nonneg) hgt₀_ne.symm
  have ht₁_mem : t₀ + 1 ∈ Ici (0 : ℝ) := by change (0 : ℝ) ≤ t₀ + 1; linarith
  have hP_ne : P.Nonempty :=
    ⟨t₀ + 1, by linarith, hgt₀_pos.trans_le (hg_mono ht₀_nonneg ht₁_mem (by linarith))⟩
  have hP_bdd : BddBelow P := ⟨0, fun _ ht ↦ ht.1.le⟩
  refine ⟨fun h0 ε hε ↦ ?_, fun hall ↦ ?_⟩
  · have hsInf0 : sInf P = 0 := tendsto_nhds_unique hlim h0
    obtain ⟨t, htP, ht_lt⟩ := exists_lt_of_csInf_lt hP_ne (by linarith : sInf P < ε)
    exact htP.2.trans_le (hg_mono htP.1.le hε.le ht_lt.le)
  · have hsInf0 : sInf P = 0 := le_antisymm
      (le_of_forall_pos_le_add fun ε hε ↦ by rw [zero_add]; exact csInf_le hP_bdd ⟨hε, hall ε hε⟩)
      (le_csInf hP_ne fun _ ht ↦ ht.1.le)
    rwa [hsInf0] at hlim

/-- Sharp convergence of `ivtRoot g α C` to `0` as `C → 0⁺` under the positivity condition
`∀ ε > 0, 0 < g ε`. -/
theorem tendsto_ivtRoot_zero_of_forall_pos {g : ℝ → ℝ} (hg_mono : MonotoneOn g (Ici 0))
    (hg_nonneg : ∀ t ≥ 0, 0 ≤ g t) (hpos : ∀ ε > 0, 0 < g ε) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun C ↦ ivtRoot g α C) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_ivtRoot_zero_iff hg_mono hg_nonneg ⟨1, zero_le_one, (hpos 1 zero_lt_one).ne'⟩ hα).2 hpos

/-- Explicit monotone function `g := (Ioi 1).indicator (fun _ ↦ 1)` satisfying
`MonotoneOn g (Ici 0)`, `∀ t ≥ 0, 0 ≤ g t`, and `∃ t ≥ 0, g t ≠ 0`, for which `ivtRoot g α C = 1`
for every `C ∈ Ioo 0 1` (`α > 0`), so `ivtRoot g α C` does not tend to `0` as `C → 0⁺`. -/
theorem counterexample_ivt_tendsto_zero {α : ℝ} (hα : 0 < α) :
    let g : ℝ → ℝ := (Ioi (1 : ℝ)).indicator (fun _ ↦ (1 : ℝ))
    MonotoneOn g (Ici 0) ∧ (∀ t ≥ 0, 0 ≤ g t) ∧ (∃ t ≥ 0, g t ≠ 0) ∧
      (∀ C ∈ Ioo (0 : ℝ) 1, ivtRoot g α C = 1) ∧
      ¬ Tendsto (fun C ↦ ivtRoot g α C) (𝓝[>] 0) (𝓝 0) := by
  let g : ℝ → ℝ := (Ioi (1 : ℝ)).indicator (fun _ ↦ (1 : ℝ))
  have hg_mono : MonotoneOn g (Ici 0) := fun x _ y _ hxy ↦ by
    dsimp [g]
    by_cases hx : (1 : ℝ) < x
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hx.trans_le hxy)]
    · rw [Set.indicator_of_notMem hx]
      by_cases hy : (1 : ℝ) < y
      · rw [Set.indicator_of_mem hy]; exact zero_le_one
      · rw [Set.indicator_of_notMem hy]
  have hg_nonneg : ∀ t ≥ 0, 0 ≤ g t := fun t _ ↦ by
    dsimp [g]; by_cases ht : (1 : ℝ) < t <;> simp [ht]
  have hg_ne : ∃ t ≥ 0, g t ≠ 0 := ⟨2, by norm_num, by simp [g]⟩
  have hroot_eq : ∀ C ∈ Ioo (0 : ℝ) 1, ivtRoot g α C = 1 := fun C ⟨hC0, hC1⟩ ↦ by
    have hL₁ : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
      simp [g, not_lt.2 ht.le]
    have hL₂ : Tendsto g (𝓝[>] (1 : ℝ)) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : (1 : ℝ) < t)
      simp [g, ht]
    exact (eq_ivtRoot_of_tendsto hg_mono hg_nonneg hg_ne hα hC0 zero_lt_one hL₁ hL₂
      (by simp [Real.one_rpow, hC0.le]) (by simp [Real.one_rpow, hC1.le])).symm
  have hnot : ¬ Tendsto (fun C ↦ ivtRoot g α C) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_ivtRoot_zero_iff hg_mono hg_nonneg hg_ne hα]; push Not
    exact ⟨1 / 2, by norm_num, by norm_num [g]⟩
  exact ⟨hg_mono, hg_nonneg, hg_ne, hroot_eq, hnot⟩

end MonotoneIVT

/-! ### 4. Weak-Lebesgue-Type Characterization of Slowly Decreasing Functions -/

section Characterization

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma measureReal_pos_lt_le_tendsto_nhdsLT {μ : Measure Ω} [IsFiniteMeasure μ]
    {s : ℝ≥0∞} (uBar : Lp ℝ s μ) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun t : ℝ ↦ μ.real {x | 0 < |uBar x| ∧ |uBar x| < t}) (𝓝[<] γ)
      (𝓝 (μ.real {x | 0 < |uBar x| ∧ |uBar x| < γ})) := by
  let f := (Lp.aestronglyMeasurable uBar).mk uBar
  have huf : uBar =ᵐ[μ] f := (Lp.aestronglyMeasurable uBar).ae_eq_mk
  have hcongr : ∀ t : ℝ, μ.real {x | 0 < |uBar x| ∧ |uBar x| < t} =
      μ.real {x | 0 < |f x| ∧ |f x| < t} := fun t ↦
    measureReal_congr (huf.mono fun x hx ↦ by simp [hx])
  simp_rw [hcongr]
  have hmono : Monotone (fun t : ℝ ↦ μ.real {x | 0 < |f x| ∧ |f x| < t}) := fun a b hab ↦
    measureReal_mono fun _ hx ↦ ⟨hx.1, hx.2.trans_le hab⟩
  have hseq : Tendsto (fun n : ℕ ↦ μ.real {x | 0 < |f x| ∧ |f x| < γ - γ / (n + 2 : ℝ)}) atTop
      (𝓝 (μ.real {x | 0 < |f x| ∧ |f x| < γ})) := by
    let E : ℕ → Set Ω := fun n ↦ {x | 0 < |f x| ∧ |f x| < γ - γ / (n + 2 : ℝ)}
    have hE_mono : Monotone E := fun a b hab x hx ↦ ⟨hx.1, hx.2.trans_le (by gcongr)⟩
    have hE_union : ⋃ n, E n = {x | 0 < |f x| ∧ |f x| < γ} := by
      ext x; simp only [mem_iUnion, mem_ofPred_eq, E]
      refine ⟨fun ⟨n, h1, h2⟩ ↦ ⟨h1, h2.trans (sub_lt_self γ (by positivity))⟩,
        fun ⟨h1, h2⟩ ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (γ / (γ - |f x|))
      refine ⟨n, h1, ?_⟩
      have hdiv : γ / ((n : ℝ) + 2) < γ - |f x| := by
        rw [div_lt_iff₀ (by positivity)]
        have h3 := (div_lt_iff₀ (sub_pos.2 h2)).1 hn; nlinarith
      linarith
    rw [← hE_union]
    have hlim_enn : Tendsto (fun n ↦ μ (E n)) atTop (𝓝 (μ (⋃ n, E n))) :=
      tendsto_measure_iUnion_atTop hE_mono
    exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp hlim_enn
  have hlim_lt := hmono.tendsto_nhdsLT γ
  have hseq_lt : Tendsto (fun n : ℕ ↦ γ - γ / (n + 2 : ℝ)) atTop (𝓝[<] γ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ sub_lt_self γ (by positivity)⟩
    have h1 : Tendsto (fun n : ℕ ↦ γ * ((n : ℝ) + 2)⁻¹) atTop (𝓝 (γ * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [mul_zero] at h1
    simpa only [div_eq_mul_inv, sub_zero] using tendsto_const_nhds.sub h1
  rwa [tendsto_nhds_unique (hlim_lt.comp hseq_lt) hseq] at hlim_lt

private lemma measureReal_pos_lt_le_tendsto_nhdsGT {μ : Measure Ω} [IsFiniteMeasure μ]
    {s : ℝ≥0∞} (uBar : Lp ℝ s μ) (γ : ℝ) :
    Tendsto (fun t : ℝ ↦ μ.real {x | 0 < |uBar x| ∧ |uBar x| < t}) (𝓝[>] γ)
      (𝓝 (μ.real {x | 0 < |uBar x| ∧ |uBar x| ≤ γ})) := by
  let f := (Lp.aestronglyMeasurable uBar).mk uBar
  have huf : uBar =ᵐ[μ] f := (Lp.aestronglyMeasurable uBar).ae_eq_mk
  have hf_abs : Measurable fun x ↦ |f x| :=
    continuous_abs.measurable.comp (Lp.aestronglyMeasurable uBar).stronglyMeasurable_mk.measurable
  have hcongr_lt : ∀ t : ℝ, μ.real {x | 0 < |uBar x| ∧ |uBar x| < t} =
      μ.real {x | 0 < |f x| ∧ |f x| < t} := fun t ↦
    measureReal_congr (huf.mono fun x hx ↦ by simp [hx])
  have hcongr_le : μ.real {x | 0 < |uBar x| ∧ |uBar x| ≤ γ} =
      μ.real {x | 0 < |f x| ∧ |f x| ≤ γ} :=
    measureReal_congr (huf.mono fun x hx ↦ by simp [hx])
  simp_rw [hcongr_lt, hcongr_le]
  have hmono : Monotone (fun t : ℝ ↦ μ.real {x | 0 < |f x| ∧ |f x| < t}) := fun a b hab ↦
    measureReal_mono fun _ hx ↦ ⟨hx.1, hx.2.trans_le hab⟩
  have hseq : Tendsto (fun n : ℕ ↦ μ.real {x | 0 < |f x| ∧ |f x| < γ + 1 / (n + 1 : ℝ)}) atTop
      (𝓝 (μ.real {x | 0 < |f x| ∧ |f x| ≤ γ})) := by
    let E : ℕ → Set Ω := fun n ↦ {x | 0 < |f x| ∧ |f x| < γ + 1 / (n + 1 : ℝ)}
    have hE_meas : ∀ n, NullMeasurableSet (E n) μ := fun n ↦
      ((measurableSet_lt measurable_const hf_abs).inter
        (measurableSet_lt hf_abs measurable_const)).nullMeasurableSet
    have hE_anti : Antitone E := fun a b hab x hx ↦ ⟨hx.1, hx.2.trans_le (by gcongr)⟩
    have hE_inter : ⋂ n, E n = {x | 0 < |f x| ∧ |f x| ≤ γ} := by
      ext x; simp only [mem_iInter, mem_ofPred_eq, E]
      refine ⟨fun h ↦ ⟨(h 0).1, ?_⟩, fun ⟨h1, h2⟩ n ↦ ⟨h1, ?_⟩⟩
      · by_contra hlt; push Not at hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt); linarith [(h n).2]
      · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [← hE_inter]
    have hlim_enn : Tendsto (fun n ↦ μ (E n)) atTop (𝓝 (μ (⋂ n, E n))) :=
      tendsto_measure_iInter_atTop hE_meas hE_anti ⟨0, measure_ne_top μ _⟩
    exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp hlim_enn
  have hlim_gt := hmono.tendsto_nhdsGT γ
  have hseq_gt : Tendsto (fun n : ℕ ↦ γ + 1 / (n + 1 : ℝ)) atTop (𝓝[>] γ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ lt_add_of_pos_right γ (by positivity)⟩
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rwa [tendsto_nhds_unique (hlim_gt.comp hseq_gt) hseq] at hlim_gt

private lemma isSlowlyDecreasing_imp_tendsto_measureReal_mul_rpow_neg {μ : Measure Ω}
    [IsFiniteMeasure μ] {r s : ℝ≥0∞} [Fact (1 ≤ s)] [r.HolderConjugate s]
    (hs1 : 1 < s) (hs_top : s ≠ ∞) {uBar : Lp ℝ s μ} (hSD : IsSlowlyDecreasing μ uBar) :
    Tendsto (fun γ : ℝ ↦ μ.real {x | 0 < |uBar x| ∧ |uBar x| ≤ γ} * γ ^ (-r.toReal))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hs_real, hr_real, _, _, _, hone_sub⟩ :=
    holder_toReal_identities (r := r) (s := s) hs1 hs_top
  have hs_pos : 0 < s.toReal := zero_lt_one.trans hs_real
  have hr_pos : 0 < r.toReal := zero_lt_one.trans hr_real
  let f := (Lp.aestronglyMeasurable uBar).mk uBar
  have huf : uBar =ᵐ[μ] f := (Lp.aestronglyMeasurable uBar).ae_eq_mk
  have hf_abs : Measurable fun x ↦ |f x| :=
    continuous_abs.measurable.comp (Lp.aestronglyMeasurable uBar).stronglyMeasurable_mk.measurable
  rw [tendsto_iff_seq_tendsto]; intro γ hγ_lim
  have hγ_pos : ∀ᶠ k in atTop, 0 < γ k := hγ_lim.eventually self_mem_nhdsWithin
  have hγ_lim0 : Tendsto γ atTop (𝓝 0) := hγ_lim.mono_right nhdsWithin_le_nhds
  let E : ℕ → Set Ω := fun k ↦ {x | 0 < |f x| ∧ |f x| ≤ γ k}
  have hEm : ∀ k, MeasurableSet (E k) := fun k ↦
    (measurableSet_lt measurable_const hf_abs).inter (measurableSet_le hf_abs measurable_const)
  have hE_ae : ∀ k, ∀ᵐ x ∂μ, x ∈ E k → uBar x ≠ 0 := fun k ↦
    huf.mono fun x hx hxE ↦ by rw [hx]; exact abs_pos.1 hxE.1
  have hE_congr : ∀ k, μ.real {x | 0 < |uBar x| ∧ |uBar x| ≤ γ k} = μ.real (E k) := fun k ↦
    measureReal_congr (huf.mono fun x hx ↦ by simp [E, hx])
  have hE_lim0 : Tendsto (fun k ↦ μ.real (E k)) atTop (𝓝 0) := by
    let D : ℕ → Set Ω := fun n ↦ {x | 0 < |f x| ∧ |f x| ≤ 1 / (n + 1 : ℝ)}
    have hdom : Tendsto (fun n : ℕ ↦ μ.real (D n)) atTop (𝓝 0) := by
      have hD_meas : ∀ n, NullMeasurableSet (D n) μ := fun n ↦
        ((measurableSet_lt measurable_const hf_abs).inter
          (measurableSet_le hf_abs measurable_const)).nullMeasurableSet
      have hD_anti : Antitone D := fun a b hab x hx ↦ ⟨hx.1, hx.2.trans (by gcongr)⟩
      have hD_empty : ⋂ n, D n = ∅ := by
        ext x; simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, D]
        intro h; obtain ⟨n, hn⟩ := exists_nat_one_div_lt (h 0).1; linarith [(h n).2]
      have hlim_enn : Tendsto (fun n ↦ μ (D n)) atTop (𝓝 0) := by
        have h := tendsto_measure_iInter_atTop hD_meas hD_anti ⟨0, measure_ne_top μ _⟩
        rwa [hD_empty, measure_empty] at h
      have hcomp := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim_enn
      rwa [ENNReal.toReal_zero] at hcomp
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hdom ε hε)
    filter_upwards [hγ_lim0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (N + 1 : ℝ)))]
      with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have hle : μ.real (E k) ≤ μ.real (D N) := measureReal_mono fun _ hx ↦ ⟨hx.1, hx.2.trans hk.le⟩
    have hN' := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hN'
    exact hle.trans_lt hN'
  by_cases hfreq : ∃ᶠ k in atTop, 0 < μ.real (E k)
  · have hkey : Tendsto (fun k ↦ μ.real (E k) ^ (1 / r.toReal) * (γ k)⁻¹) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε; by_contra hnot
      rw [Filter.not_eventually] at hnot
      have hfreq' : ∃ᶠ k in atTop,
          0 < γ k ∧ 0 < μ.real (E k) ∧ ε ≤ μ.real (E k) ^ (1 / r.toReal) * (γ k)⁻¹ := by
        refine (hnot.and_eventually hγ_pos).mono fun k ⟨hk_ge, hk_pos⟩ ↦ ?_
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
          (Real.rpow_nonneg measureReal_nonneg _) (inv_nonneg.2 hk_pos.le))] at hk_ge
        have hm_pos : 0 < μ.real (E k) := by
          by_contra h0; push Not at h0
          rw [le_antisymm h0 measureReal_nonneg, Real.zero_rpow (one_div_ne_zero hr_pos.ne'),
            zero_mul] at hk_ge
          exact hk_ge hε
        exact ⟨hk_pos, hm_pos, not_lt.1 hk_ge⟩
      obtain ⟨φ, hφ_mono, hφ_prop⟩ := extraction_of_frequently_atTop hfreq'
      have hSD_sub := (isSlowlyDecreasing_iff_ae.1 hSD) (E ∘ φ) (fun k ↦ hEm (φ k))
        (fun k ↦ hE_ae (φ k)) (fun k ↦ (hφ_prop k).2.1) (hE_lim0.comp hφ_mono.tendsto_atTop)
      have hle_sub : ∀ k, ε ≤ μ.real (E (φ k)) / setLpNorm μ s.toReal (E (φ k)) uBar := fun k ↦ by
        have hk_pos := (hφ_prop k).1; have hm_pos := (hφ_prop k).2.1
        have hnorm_pos := setLpNorm_pos_of_ae_ne_zero hs_top (hEm (φ k))
          (measure_pos_of_measureReal_pos hm_pos) (hE_ae (φ k))
        have hnorm_le : setLpNorm μ s.toReal (E (φ k)) uBar ≤
            γ (φ k) * μ.real (E (φ k)) ^ (1 / s.toReal) := by
          have hae_le : ∀ᵐ x ∂μ.restrict (E (φ k)),
              |uBar x| ^ s.toReal ≤ γ (φ k) ^ s.toReal := by
            rw [ae_restrict_iff' (hEm (φ k))]
            filter_upwards [huf] with x hfx hxE
            rw [hfx]; exact Real.rpow_le_rpow (abs_nonneg _) hxE.2 hs_pos.le
          have hint_le : ∫ x in E (φ k), |uBar x| ^ s.toReal ∂μ ≤
              γ (φ k) ^ s.toReal * μ.real (E (φ k)) := by
            have h := integral_mono_ae
              (integrableOn_abs_rpow_lp hs_top hs_pos le_rfl (E (φ k)) uBar)
              integrableOn_const hae_le
            rwa [setIntegral_const, smul_eq_mul, mul_comm] at h
          have hrpow := Real.rpow_le_rpow
            (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hint_le
            (by positivity : (0 : ℝ) ≤ 1 / s.toReal)
          rw [← setLpNorm_def, Real.mul_rpow (Real.rpow_nonneg hk_pos.le _) measureReal_nonneg,
            ← Real.rpow_mul hk_pos.le, mul_one_div_cancel hs_pos.ne', Real.rpow_one] at hrpow
          exact hrpow
        calc ε ≤ μ.real (E (φ k)) ^ (1 / r.toReal) * (γ (φ k))⁻¹ := (hφ_prop k).2.2
          _ = μ.real (E (φ k)) / (γ (φ k) * μ.real (E (φ k)) ^ (1 / s.toReal)) := by
              rw [← hone_sub, Real.rpow_sub hm_pos, Real.rpow_one]; field_simp
          _ ≤ μ.real (E (φ k)) / setLpNorm μ s.toReal (E (φ k)) uBar :=
              div_le_div_of_nonneg_left hm_pos.le hnorm_pos hnorm_le
      linarith [ge_of_tendsto' hSD_sub hle_sub]
    have hpow_lim : Tendsto (fun k ↦ (μ.real (E k) ^ (1 / r.toReal) * (γ k)⁻¹) ^ r.toReal)
        atTop (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ t ^ r.toReal) 0 :=
        (continuous_id.rpow_const fun _ ↦ Or.inr hr_pos.le).continuousAt
      have hcomp := hc.tendsto.comp hkey
      rwa [Real.zero_rpow hr_pos.ne'] at hcomp
    refine hpow_lim.congr' ?_
    filter_upwards [hγ_pos] with k hk_pos
    change (μ.real (E k) ^ (1 / r.toReal) * (γ k)⁻¹) ^ r.toReal =
      μ.real {x | 0 < |uBar x| ∧ |uBar x| ≤ γ k} * γ k ^ (-r.toReal)
    rw [hE_congr,
      Real.mul_rpow (Real.rpow_nonneg measureReal_nonneg _) (inv_nonneg.2 hk_pos.le),
      ← Real.rpow_mul measureReal_nonneg, one_div_mul_cancel hr_pos.ne', Real.rpow_one,
      Real.inv_rpow hk_pos.le, Real.rpow_neg hk_pos.le]
  · rw [Filter.not_frequently] at hfreq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hfreq] with k hk
    change (0 : ℝ) = μ.real {x | 0 < |uBar x| ∧ |uBar x| ≤ γ k} * γ k ^ (-r.toReal)
    rw [hE_congr, le_antisymm (not_lt.1 hk) measureReal_nonneg, zero_mul]

private lemma tendsto_measureReal_mul_rpow_neg_imp_isSlowlyDecreasing {μ : Measure Ω}
    [IsFiniteMeasure μ] {r s : ℝ≥0∞} [Fact (1 ≤ s)] [r.HolderConjugate s]
    (hs1 : 1 < s) (hs_top : s ≠ ∞) {uBar : Lp ℝ s μ}
    (hlim : Tendsto (fun γ : ℝ ↦ μ.real {x | 0 < |uBar x| ∧ |uBar x| ≤ γ} * γ ^ (-r.toReal))
      (𝓝[>] 0) (𝓝 0)) : IsSlowlyDecreasing μ uBar := by
  obtain ⟨hs_real, hr_real, _, _, hprod, _⟩ :=
    holder_toReal_identities (r := r) (s := s) hs1 hs_top
  have hs_pos : 0 < s.toReal := zero_lt_one.trans hs_real
  have hr_pos : 0 < r.toReal := zero_lt_one.trans hr_real
  by_cases hbdd : ∃ ε > 0, μ {x | 0 < |uBar x| ∧ |uBar x| < ε} = 0
  · exact isSlowlyDecreasing_of_bounded_away_from_zero hs1 hs_top hbdd
  · push Not at hbdd
    let g : ℝ → ℝ := fun t ↦ μ.real {x | 0 < |uBar x| ∧ |uBar x| < t}
    have hg_mono : MonotoneOn g (Ici 0) := fun a _ b _ hab ↦
      measureReal_mono fun _ hx ↦ ⟨hx.1, hx.2.trans_le hab⟩
    have hg_nonneg : ∀ t ≥ 0, 0 ≤ g t := fun _ _ ↦ measureReal_nonneg
    have hg_pos : ∀ ε > 0, 0 < g ε := fun ε hε ↦
      ENNReal.toReal_pos (hbdd ε hε) (measure_ne_top μ _)
    rw [isSlowlyDecreasing_iff]
    intro A hAm hsub hpos hA_lim
    let C : ℕ → ℝ := fun k ↦ ∫ x in A k, |uBar x| ^ s.toReal ∂μ
    have hC_lim : Tendsto C atTop (𝓝 0) :=
      (integrable_abs_rpow_lp hs_top hs_pos le_rfl uBar).tendsto_setIntegral_nhds_zero
        (tendsto_measure_zero_of_measureReal hA_lim)
    have hC_pos : ∀ k, 0 < C k := fun k ↦ by
      have hnorm_pos := setLpNorm_pos_of_ae_ne_zero hs_top (hAm k)
        (measure_pos_of_measureReal_pos (hpos k)) (Eventually.of_forall fun _ hx ↦ hsub k hx)
      have hpow_pos : 0 < setLpNorm μ s.toReal (A k) uBar ^ s.toReal :=
        Real.rpow_pos_of_pos hnorm_pos _
      rwa [setLpNorm_def,
        ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        one_div_mul_cancel hs_pos.ne', Real.rpow_one] at hpow_pos
    let γ : ℕ → ℝ := fun k ↦ ivtRoot g s.toReal (C k)
    have hC_gt : Tendsto C atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hC_lim, Eventually.of_forall hC_pos⟩
    have hγ_spec : ∀ k, 0 < γ k ∧ g (γ k) ≤ C k / γ k ^ s.toReal ∧
        C k / γ k ^ s.toReal ≤ μ.real {x | 0 < |uBar x| ∧ |uBar x| ≤ γ k} := fun k ↦ by
      obtain ⟨hγk_pos, hT₁, hT₂, h1, h2⟩ :=
        ivtRoot_spec hg_mono hg_nonneg ⟨1, zero_le_one, (hg_pos 1 zero_lt_one).ne'⟩ hs_pos
          (hC_pos k)
      have heq₁ : sSup (g '' Ioo 0 (γ k)) = g (γ k) :=
        tendsto_nhds_unique hT₁ (measureReal_pos_lt_le_tendsto_nhdsLT uBar hγk_pos)
      have heq₂ : sInf (g '' Ioi (γ k)) = μ.real {x | 0 < |uBar x| ∧ |uBar x| ≤ γ k} :=
        tendsto_nhds_unique hT₂ (measureReal_pos_lt_le_tendsto_nhdsGT uBar (γ k))
      exact ⟨hγk_pos, heq₁ ▸ h1, heq₂ ▸ h2⟩
    have hγ_lim : Tendsto γ atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2
        ⟨(tendsto_ivtRoot_zero_of_forall_pos hg_mono hg_nonneg hg_pos hs_pos).comp hC_gt,
          Eventually.of_forall fun k ↦ (hγ_spec k).1⟩
    have hcheb : ∀ k, μ.real (A k) ≤ C k / γ k ^ s.toReal + g (γ k) := fun k ↦ by
      have hγk_pos := (hγ_spec k).1
      let A₁ : Set Ω := {x ∈ A k | γ k ≤ |uBar x|}
      let A₂ : Set Ω := {x ∈ A k | |uBar x| < γ k}
      have hsplit : A k = A₁ ∪ A₂ := by
        ext x; simp only [A₁, A₂, mem_union, mem_ofPred_eq]
        exact ⟨fun hx ↦ (le_or_gt (γ k) |uBar x|).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩),
          fun h ↦ h.elim And.left And.left⟩
      have hA₁_le : μ.real A₁ ≤ C k / γ k ^ s.toReal := by
        have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ.restrict (A k))
          (f := fun x ↦ |uBar x| ^ s.toReal)
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (integrableOn_abs_rpow_lp hs_top hs_pos le_rfl (A k) uBar) (γ k ^ s.toReal)
        have hset_eq : μ.real A₁ ≤
            (μ.restrict (A k)).real {x | γ k ^ s.toReal ≤ |uBar x| ^ s.toReal} := by
          rw [measureReal_def, measureReal_def, Measure.restrict_apply' (hAm k)]
          refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun x ⟨hxA, hge⟩ ↦ ?_)
          exact ⟨Real.rpow_le_rpow hγk_pos.le hge hs_pos.le, hxA⟩
        exact hset_eq.trans ((le_div_iff₀ (Real.rpow_pos_of_pos hγk_pos s.toReal)).2 (by linarith))
      calc μ.real (A k) = μ.real (A₁ ∪ A₂) := by rw [hsplit]
        _ ≤ μ.real A₁ + μ.real A₂ := measureReal_union_le A₁ A₂
        _ ≤ C k / γ k ^ s.toReal + g (γ k) :=
            add_le_add hA₁_le (measureReal_mono fun _ ⟨hxA, hlt⟩ ↦ ⟨abs_pos.2 (hsub k hxA), hlt⟩)
    have hbound : ∀ k, μ.real (A k) / setLpNorm μ s.toReal (A k) uBar ≤
        2 * (μ.real {x | 0 < |uBar x| ∧ |uBar x| ≤ γ k} * γ k ^ (-r.toReal)) ^
          (s.toReal / (r.toReal + s.toReal)) := fun k ↦ by
      have hγk_pos := (hγ_spec k).1
      have h1 : μ.real (A k) ≤ 2 * (C k / γ k ^ s.toReal) := by linarith [hcheb k, (hγ_spec k).2.1]
      have h2 : μ.real (A k) ≤ 2 * μ.real {x | 0 < |uBar x| ∧ |uBar x| ≤ γ k} := by
        linarith [hcheb k, (hγ_spec k).2.1, (hγ_spec k).2.2]
      have hdenom_pos : 0 < r.toReal + s.toReal := by linarith
      let α₁ : ℝ := r.toReal / (r.toReal + s.toReal)
      let α₂ : ℝ := s.toReal / (r.toReal + s.toReal)
      have hα_sum : α₁ + α₂ = 1 := by dsimp [α₁, α₂]; field_simp
      have hmul := mul_le_mul
        (Real.rpow_le_rpow (hpos k).le h1 (div_nonneg hr_pos.le hdenom_pos.le))
        (Real.rpow_le_rpow (hpos k).le h2 (div_nonneg hs_pos.le hdenom_pos.le))
        (Real.rpow_nonneg (hpos k).le _) (Real.rpow_nonneg (by positivity) _)
      rw [← Real.rpow_add (hpos k), hα_sum, Real.rpow_one,
        Real.mul_rpow (by norm_num) (div_nonneg (hC_pos k).le (Real.rpow_nonneg hγk_pos.le _)),
        Real.mul_rpow (by norm_num) measureReal_nonneg] at hmul
      have hC_eq : C k ^ α₁ = setLpNorm μ s.toReal (A k) uBar := by
        rw [setLpNorm_def]; congr 1; dsimp [α₁]
        have h1' := hprod; have hs0 : s.toReal ≠ 0 := hs_pos.ne'
        have hd0 : r.toReal + s.toReal ≠ 0 := hdenom_pos.ne'
        field_simp at h1' ⊢; linarith
      have hnorm_pos : 0 < setLpNorm μ s.toReal (A k) uBar := by
        rw [← hC_eq]; exact Real.rpow_pos_of_pos (hC_pos k) _
      have hγ_pow : (γ k ^ s.toReal) ^ α₁ = (γ k ^ (-r.toReal))⁻¹ ^ α₂ := by
        rw [← Real.rpow_mul hγk_pos.le, ← Real.rpow_neg_one, ← Real.rpow_mul hγk_pos.le,
          ← Real.rpow_mul hγk_pos.le]; congr 1; dsimp [α₁, α₂]; ring
      have hrhs_eq : 2 ^ α₁ * (C k / γ k ^ s.toReal) ^ α₁ *
            (2 ^ α₂ * μ.real {x | 0 < |uBar x| ∧ |uBar x| ≤ γ k} ^ α₂) =
          2 * (μ.real {x | 0 < |uBar x| ∧ |uBar x| ≤ γ k} * γ k ^ (-r.toReal)) ^ α₂ *
            setLpNorm μ s.toReal (A k) uBar := by
        rw [Real.div_rpow (hC_pos k).le (Real.rpow_nonneg hγk_pos.le _), hC_eq, hγ_pow,
          Real.mul_rpow measureReal_nonneg (Real.rpow_nonneg hγk_pos.le _),
          Real.inv_rpow (Real.rpow_nonneg hγk_pos.le _)]
        have h2eq : (2 : ℝ) ^ α₁ * (2 : ℝ) ^ α₂ = 2 := by
          rw [← Real.rpow_add two_pos, hα_sum, Real.rpow_one]
        rw [div_inv_eq_mul]
        calc 2 ^ α₁ * (setLpNorm μ s.toReal (A k) uBar * (γ k ^ (-r.toReal)) ^ α₂) *
              (2 ^ α₂ * μ.real {x | 0 < |uBar x| ∧ |uBar x| ≤ γ k} ^ α₂)
            = (2 ^ α₁ * 2 ^ α₂) *
                (μ.real {x | 0 < |uBar x| ∧ |uBar x| ≤ γ k} ^ α₂ * (γ k ^ (-r.toReal)) ^ α₂) *
                setLpNorm μ s.toReal (A k) uBar := by ring
          _ = 2 * (μ.real {x | 0 < |uBar x| ∧ |uBar x| ≤ γ k} ^ α₂ * (γ k ^ (-r.toReal)) ^ α₂) *
                setLpNorm μ s.toReal (A k) uBar := by rw [h2eq]
      rw [hrhs_eq] at hmul
      exact (div_le_iff₀ hnorm_pos).2 hmul
    have hrhs_lim : Tendsto (fun k ↦
        2 * (μ.real {x | 0 < |uBar x| ∧ |uBar x| ≤ γ k} * γ k ^ (-r.toReal)) ^
          (s.toReal / (r.toReal + s.toReal))) atTop (𝓝 0) := by
      have hexp_pos : 0 < s.toReal / (r.toReal + s.toReal) := div_pos hs_pos (by linarith)
      have hc : ContinuousAt (fun t : ℝ ↦ 2 * t ^ (s.toReal / (r.toReal + s.toReal))) 0 :=
        (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hexp_pos.le)).continuousAt
      have hcomp := hc.tendsto.comp (hlim.comp hγ_lim)
      rw [show (2 : ℝ) * (0 : ℝ) ^ (s.toReal / (r.toReal + s.toReal)) = 0 by
        rw [Real.zero_rpow hexp_pos.ne', mul_zero]] at hcomp
      exact hcomp
    exact squeeze_zero (fun k ↦ div_nonneg (hpos k).le (setLpNorm_nonneg _ _ _ _)) hbound hrhs_lim

/-- Weak-Lebesgue-type characterization of order-`s` slowly decreasing functions: for a finite
measure `μ`, `1 < s < ∞`, Hölder conjugate `r`, and `uBar : Lp ℝ s μ`, `uBar` is order-`s` slowly
decreasing if and only if `μ.real {0 < |uBar| ≤ γ} * γ ^ (-r.toReal) → 0` as `γ → 0⁺`. -/
theorem isSlowlyDecreasing_iff_tendsto_measureReal_mul_rpow_neg {μ : Measure Ω} [IsFiniteMeasure μ]
    {r s : ℝ≥0∞} [Fact (1 ≤ s)] [r.HolderConjugate s]
    (hs1 : 1 < s) (hs_top : s ≠ ∞) {uBar : Lp ℝ s μ} :
    IsSlowlyDecreasing μ uBar ↔
      Tendsto (fun γ : ℝ ↦ μ.real {x | 0 < |uBar x| ∧ |uBar x| ≤ γ} * γ ^ (-r.toReal))
        (𝓝[>] 0) (𝓝 0) :=
  ⟨isSlowlyDecreasing_imp_tendsto_measureReal_mul_rpow_neg hs1 hs_top,
    tendsto_measureReal_mul_rpow_neg_imp_isSlowlyDecreasing hs1 hs_top⟩

/-- Chebyshev-inequality consequence: if `|uBar|⁻¹ χ_{uBar ≠ 0} ∈ L^r(μ)`, then
`μ.real {0 < |uBar| ≤ γ} * γ ^ (-r.toReal) → 0` as `γ → 0⁺`. -/
theorem tendsto_measureReal_mul_rpow_neg_of_memLp_inv_abs {μ : Measure Ω} [IsFiniteMeasure μ]
    {r s : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ s)] [r.HolderConjugate s]
    (hs1 : 1 < s) (hs_top : s ≠ ∞) {uBar : Lp ℝ s μ}
    (hinv : MemLp (fun x ↦ if uBar x = 0 then (0 : ℝ) else |uBar x|⁻¹) r μ) :
    Tendsto (fun γ : ℝ ↦ μ.real {x | 0 < |uBar x| ∧ |uBar x| ≤ γ} * γ ^ (-r.toReal))
      (𝓝[>] 0) (𝓝 0) :=
  (isSlowlyDecreasing_iff_tendsto_measureReal_mul_rpow_neg hs1 hs_top).1
    (isSlowlyDecreasing_of_memLp_inv_abs hs1 hs_top hinv)

end Characterization

end Papers.arxiv_2107_09340
