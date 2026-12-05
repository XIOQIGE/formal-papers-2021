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

public import Papers.arxiv_2107_09340.SlowlyDecreasing

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Concrete Examples and Counterexamples for Slowly Decreasing Functions on $(0, 1)$

Power-law and dyadic step-function examples on $\Omega = (0, 1)$ from §2.5 ("Slowly decreasing
functions") of Patrick Mehlitz and Gerd Wachsmuth, *Subdifferentiation of nonconvex
sparsity-promoting functionals on Lebesgue spaces*
(`SubdifferentialsSparsity.tex`, `arXiv:2107.09340v1`,
lines 578–731), together with an $L^2((0, 1))$ distribution-function witness for the monotone
intermediate value root `ivtRoot`.

## Main declarations

- `memLp_rpow_restrict_Ioo_zero_one`, `isSlowlyDecreasing_rpow_Ioo_iff`,
  `exists_isSlowlyDecreasing_not_bounded_away_from_zero`.
- `dyadicStepFun`, `dyadicStepFun_def`, `memLp_dyadicStepFun_restrict_Ioo_zero_one`,
  `isSlowlyDecreasing_dyadicStepFun_Ioo_iff`, `exists_isSlowlyDecreasing_not_memLp_inv_abs`.
- `counterexample_ivt_from_const_lp`.

## Source correspondence

- Example 2.6: `memLp_rpow_restrict_Ioo_zero_one`,
  `isSlowlyDecreasing_rpow_Ioo_iff`, `exists_isSlowlyDecreasing_not_bounded_away_from_zero`.
- Example 2.8: `dyadicStepFun`, `dyadicStepFun_def`,
  `memLp_dyadicStepFun_restrict_Ioo_zero_one`, `isSlowlyDecreasing_dyadicStepFun_Ioo_iff`,
  `exists_isSlowlyDecreasing_not_memLp_inv_abs`.
- Lemma 2.9, Theorem 2.10: `counterexample_ivt_from_const_lp`.

## Formalization Notes

See `Papers.arxiv_2107_09340.SlowlyDecreasing` (Lemma 2.9): on $(0, 1)$ with $s = 2$,
the constant-$1$ element $\bar u \in L^2((0, 1))$ is order-$2$ slowly decreasing, while its strict
sublevel distribution function $g(t) = \lambda(\{0 < |\bar u| < t\})$ vanishes on $[0, 1]$ and
satisfies `ivtRoot g 2 C = 1` for every $C \in (0, 1)$ (`counterexample_ivt_from_const_lp`).
-/

@[expose] public section

namespace Papers.arxiv_2107_09340

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Finite Measure Instance and Conjugate-Exponent Helpers on $(0, 1)$ -/

/-- Restriction of one-dimensional Lebesgue `volume` to `Ioo 0 1` is a finite measure. -/
scoped instance instIsFiniteMeasureRestrictIooZeroOne :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  isFiniteMeasure_restrict.2 (by simp [Real.volume_Ioo])

private lemma holder_toReal_identities {r s : ℝ≥0∞} [r.HolderConjugate s]
    (hs1 : 1 < s) (hs_top : s ≠ ∞) :
    1 < s.toReal ∧ 1 < r.toReal ∧ r ≠ ∞ ∧ 1 - 1 / s.toReal = 1 / r.toReal := by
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
  exact ⟨hs_real, hr_real, hr_top, by linarith⟩

/-! ### 2. Power-Law Functions $x \mapsto x^\alpha$ on $(0, 1)$ -/

section PowerLaw

/-- Membership of `x ↦ x ^ α` (`α > 0`) in `L^s(0, 1)`. -/
theorem memLp_rpow_restrict_Ioo_zero_one {s : ℝ≥0∞} {α : ℝ} (hα : 0 < α) :
    MemLp (fun x : ℝ ↦ x ^ α) s (volume.restrict (Ioo (0 : ℝ) 1)) := by
  refine (memLp_top_of_bound (measurable_id.pow_const α).aestronglyMeasurable 1 ?_).mono_exponent
    le_top
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  change ‖x ^ α‖ ≤ 1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le α)]
  exact Real.rpow_le_one hx.1.le hx.2.le hα.le

/-- On `μ₀ = volume.restrict (Ioo 0 1)`, for `1 < s < ∞` with Hölder conjugate `r` and `α > 0`,
the `Lp ℝ s μ₀` element `uBar` representing `x ↦ x ^ α` satisfies
`IsSlowlyDecreasing μ₀ uBar ↔ α + 1 / s.toReal < 1`, and `α + 1 / s.toReal < 1` is equivalent to
`MemLp (fun x ↦ if uBar x = 0 then 0 else |uBar x|⁻¹) r μ₀`. -/
theorem isSlowlyDecreasing_rpow_Ioo_iff {r s : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ s)]
    [r.HolderConjugate s] (hs1 : 1 < s) (hs_top : s ≠ ∞) {α : ℝ} (hα : 0 < α) :
    let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
    let uBar : Lp ℝ s μ₀ := (memLp_rpow_restrict_Ioo_zero_one hα).toLp
    (IsSlowlyDecreasing μ₀ uBar ↔ α + 1 / s.toReal < 1) ∧
      (α + 1 / s.toReal < 1 ↔
        MemLp (fun x ↦ if uBar x = 0 then (0 : ℝ) else |uBar x|⁻¹) r μ₀) := by
  obtain ⟨_, hr_real, hr_top, hone_sub⟩ :=
    holder_toReal_identities (r := r) (s := s) hs1 hs_top
  have hr_pos : 0 < r.toReal := zero_lt_one.trans hr_real
  let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
  let uBar : Lp ℝ s μ₀ := (memLp_rpow_restrict_Ioo_zero_one hα).toLp
  have hu_ae : uBar =ᵐ[μ₀] fun x : ℝ ↦ x ^ α := MemLp.coeFn_toLp _
  have hcond_iff : α + 1 / s.toReal < 1 ↔ 0 < 1 / α - r.toReal := by
    have h1 : α + 1 / s.toReal < 1 ↔ α < 1 / r.toReal := by constructor <;> intro h <;> linarith
    rw [h1, sub_pos, lt_div_iff₀ hα, lt_div_iff₀ hr_pos, mul_comm]
  have hmeas_formula : ∀ γ ∈ Ioo (0 : ℝ) 1,
      μ₀.real {x | 0 < |uBar x| ∧ |uBar x| ≤ γ} = γ ^ (1 / α) := fun γ ⟨hγ0, hγ1⟩ ↦ by
    have hcongr : ({x : ℝ | 0 < |uBar x| ∧ |uBar x| ≤ γ} : Set ℝ) =ᵐ[μ₀]
        Ioc 0 (γ ^ (1 / α)) := by
      filter_upwards [hu_ae, ae_restrict_mem measurableSet_Ioo] with x hux hx
      have hpos_x : 0 < x ^ α := Real.rpow_pos_of_pos hx.1 α
      rw [hux, abs_of_pos hpos_x]
      simp only [mem_Ioc, hpos_x, hx.1, true_and]
      refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
      · have h1 := Real.rpow_le_rpow hpos_x.le hle (by positivity : (0 : ℝ) ≤ 1 / α)
        rwa [← Real.rpow_mul hx.1.le, mul_one_div_cancel hα.ne', Real.rpow_one] at h1
      · have h1 := Real.rpow_le_rpow hx.1.le hle hα.le
        rwa [← Real.rpow_mul hγ0.le, one_div_mul_cancel hα.ne', Real.rpow_one] at h1
    rw [measureReal_congr hcongr, measureReal_def, Measure.restrict_apply measurableSet_Ioc]
    have hγ_pow_le : γ ^ (1 / α) ≤ 1 := Real.rpow_le_one hγ0.le hγ1.le (by positivity)
    have hsub1 : Ioo 0 (γ ^ (1 / α)) ⊆ Ioc 0 (γ ^ (1 / α)) ∩ Ioo 0 1 := fun _ hx ↦
      ⟨⟨hx.1, hx.2.le⟩, hx.1, hx.2.trans_le hγ_pow_le⟩
    have hvol_eq : volume (Ioc 0 (γ ^ (1 / α)) ∩ Ioo 0 1) = ENNReal.ofReal (γ ^ (1 / α)) := by
      refine le_antisymm ?_ ?_
      · exact (measure_mono (μ := volume) inter_subset_left).trans_eq
          (by rw [Real.volume_Ioc, sub_zero])
      · exact (by rw [Real.volume_Ioo, sub_zero] : ENNReal.ofReal (γ ^ (1 / α)) =
          volume (Ioo 0 (γ ^ (1 / α)))).trans_le (measure_mono (μ := volume) hsub1)
    rw [hvol_eq, ENNReal.toReal_ofReal (Real.rpow_nonneg hγ0.le _)]
  have hsd_iff : IsSlowlyDecreasing μ₀ uBar ↔ α + 1 / s.toReal < 1 := by
    rw [isSlowlyDecreasing_iff_tendsto_measureReal_mul_rpow_neg (r := r) (s := s) hs1 hs_top,
      hcond_iff]
    have hcongr_ev :
        (fun γ : ℝ ↦ μ₀.real {x | 0 < |uBar x| ∧ |uBar x| ≤ γ} * γ ^ (-r.toReal)) =ᶠ[𝓝[>] 0]
          (fun γ : ℝ ↦ γ ^ (1 / α - r.toReal)) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with γ hγ
      rw [hmeas_formula γ hγ, ← Real.rpow_add hγ.1, sub_eq_add_neg]
    rw [tendsto_congr' hcongr_ev]
    refine ⟨fun hlim ↦ by_contra fun hle ↦ ?_, fun hexp_pos ↦ ?_⟩
    · push Not at hle
      have hge1 : ∀ᶠ γ : ℝ in 𝓝[>] 0, (1 : ℝ) ≤ γ ^ (1 / α - r.toReal) := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with γ ⟨hγ0, hγ1⟩
        exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hγ0 hγ1.le hle
      linarith [ge_of_tendsto hlim hge1]
    · have hc : ContinuousAt (fun γ : ℝ ↦ γ ^ (1 / α - r.toReal)) 0 :=
        (continuous_id.rpow_const fun _ ↦ Or.inr hexp_pos.le).continuousAt
      have hcomp : Tendsto (fun γ : ℝ ↦ γ ^ (1 / α - r.toReal)) (𝓝[>] 0)
          (𝓝 ((0 : ℝ) ^ (1 / α - r.toReal))) := hc.tendsto.mono_left nhdsWithin_le_nhds
      rwa [Real.zero_rpow hexp_pos.ne'] at hcomp
  have hmem_iff : α + 1 / s.toReal < 1 ↔
      MemLp (fun x ↦ if uBar x = 0 then (0 : ℝ) else |uBar x|⁻¹) r μ₀ := by
    have hinv_ae : (fun x ↦ if uBar x = 0 then (0 : ℝ) else |uBar x|⁻¹) =ᵐ[μ₀]
        (fun x : ℝ ↦ x ^ (-α)) := by
      filter_upwards [hu_ae, ae_restrict_mem measurableSet_Ioo] with x hux hx
      have hpos_x : 0 < x ^ α := Real.rpow_pos_of_pos hx.1 α
      rw [hux, ite_eq_right_iff.2 fun h ↦ absurd h hpos_x.ne', abs_of_pos hpos_x,
        Real.rpow_neg hx.1.le]
    have haesm : AEStronglyMeasurable (fun x : ℝ ↦ x ^ (-α)) μ₀ :=
      (measurable_id.pow_const (-α)).aestronglyMeasurable
    rw [memLp_congr_ae hinv_ae, ← integrable_norm_rpow_iff haesm
      (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' hr_top]
    have hpow_ae : (fun x : ℝ ↦ ‖x ^ (-α)‖ ^ r.toReal) =ᵐ[μ₀]
        (fun x : ℝ ↦ x ^ (-(α * r.toReal))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _), ← Real.rpow_mul hx.1.le, neg_mul]
    rw [integrable_congr hpow_ae]
    change _ ↔ IntegrableOn (fun x : ℝ ↦ x ^ (-(α * r.toReal))) (Ioo 0 1) volume
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    have h1 : α + 1 / s.toReal < 1 ↔ α < 1 / r.toReal := by constructor <;> intro h <;> linarith
    rw [h1, lt_div_iff₀ hr_pos]; constructor <;> intro h <;> linarith
  exact ⟨hsd_iff, hmem_iff⟩

/-- Boundedness away from zero is strictly sufficient for `IsSlowlyDecreasing`: on
`μ₀ = volume.restrict (Ioo 0 1)`, `Lp ℝ s μ₀` is nontrivial and contains order-`s` slowly
decreasing functions not bounded away from zero on `{uBar ≠ 0}`, as well as functions that are not
order-`s` slowly decreasing. -/
theorem exists_isSlowlyDecreasing_not_bounded_away_from_zero {r s : ℝ≥0∞}
    [Fact (1 ≤ r)] [Fact (1 ≤ s)] [r.HolderConjugate s] (hs1 : 1 < s) (hs_top : s ≠ ∞) :
    let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
    Nontrivial (Lp ℝ s μ₀) ∧
      (∃ uBar : Lp ℝ s μ₀, IsSlowlyDecreasing μ₀ uBar ∧
        ∀ ε > 0, μ₀ {x | 0 < |uBar x| ∧ |uBar x| < ε} ≠ 0) ∧
      (∃ uBar : Lp ℝ s μ₀, ¬ IsSlowlyDecreasing μ₀ uBar) := by
  obtain ⟨_, hr_real, _, hone_sub⟩ :=
    holder_toReal_identities (r := r) (s := s) hs1 hs_top
  have hr_pos : 0 < r.toReal := zero_lt_one.trans hr_real
  let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
  let α₁ : ℝ := 1 / (2 * r.toReal)
  have hα₁ : 0 < α₁ := by positivity
  let u₁ : Lp ℝ s μ₀ := (memLp_rpow_restrict_Ioo_zero_one hα₁).toLp
  have hu₁_sd : IsSlowlyDecreasing μ₀ u₁ := by
    rw [(isSlowlyDecreasing_rpow_Ioo_iff (r := r) (s := s) hs1 hs_top hα₁).1]
    have hlt : α₁ < 1 / r.toReal := div_lt_div_of_pos_left one_pos hr_pos (by linarith)
    linarith
  have hu₁_not_bdd : ∀ ε > 0, μ₀ {x | 0 < |u₁ x| ∧ |u₁ x| < ε} ≠ 0 := fun ε hε ↦ by
    let δ : ℝ := min 1 ((ε / 2) ^ (1 / α₁))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos (half_pos hε) _)
    have hsub : Ioo (0 : ℝ) δ ≤ᵐ[μ₀] {x | 0 < |u₁ x| ∧ |u₁ x| < ε} := by
      filter_upwards [MemLp.coeFn_toLp (memLp_rpow_restrict_Ioo_zero_one (s := s) hα₁)] with x hux
      intro hx
      have hpos_x : 0 < x ^ α₁ := Real.rpow_pos_of_pos hx.1 α₁
      rw [hux, abs_of_pos hpos_x]
      have hlt : x ^ α₁ < ε / 2 := by
        have h1 := Real.rpow_lt_rpow hx.1.le (hx.2.trans_le (min_le_right _ _)) hα₁
        rwa [← Real.rpow_mul (half_pos hε).le, one_div_mul_cancel hα₁.ne', Real.rpow_one] at h1
      exact ⟨hpos_x, by linarith⟩
    have hpos_meas : 0 < μ₀ (Ioo 0 δ) := by
      rw [Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_left.2 (Ioo_subset_Ioo_right (min_le_left _ _)), Real.volume_Ioo, sub_zero]
      exact ENNReal.ofReal_pos.2 hδ_pos
    exact (hpos_meas.trans_le (measure_mono_ae hsub)).ne'
  let u₂ : Lp ℝ s μ₀ := (memLp_rpow_restrict_Ioo_zero_one (α := 1) zero_lt_one).toLp
  have hu₂_not_sd : ¬ IsSlowlyDecreasing μ₀ u₂ := by
    rw [(isSlowlyDecreasing_rpow_Ioo_iff (r := r) (s := s) hs1 hs_top zero_lt_one).1]
    have : 0 < 1 / s.toReal := by positivity
    linarith
  exact ⟨inferInstance, ⟨u₁, hu₁_sd, hu₁_not_bdd⟩, ⟨u₂, hu₂_not_sd⟩⟩

end PowerLaw

/-! ### 3. Dyadic Step Functions on $(0, 1)$ and $L^r$-Reciprocal Non-Necessity -/

section DyadicStep

private lemma dyadicIoc_pairwise_disjoint :
    Pairwise fun j k : ℕ ↦
      Disjoint (Ioc ((2 : ℝ)⁻¹ ^ (j + 1)) ((2 : ℝ)⁻¹ ^ j))
        (Ioc ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k)) := by
  have hlt : ∀ a b : ℕ, a < b → Disjoint (Ioc ((2 : ℝ)⁻¹ ^ (a + 1)) ((2 : ℝ)⁻¹ ^ a))
      (Ioc ((2 : ℝ)⁻¹ ^ (b + 1)) ((2 : ℝ)⁻¹ ^ b)) := fun a b hab ↦
    Set.disjoint_left.2 fun _ hxa hxb ↦ not_lt.2
      (hxb.2.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hab)))
      hxa.1
  intro j k hjk; rcases lt_or_gt_of_ne hjk with h | h; exacts [hlt j k h, (hlt k j h).symm]

private lemma Ioo_subset_iUnion_dyadicIoc :
    Ioo (0 : ℝ) 1 ⊆ ⋃ j : ℕ, Ioc ((2 : ℝ)⁻¹ ^ (j + 1)) ((2 : ℝ)⁻¹ ^ j) := fun x ⟨hx0, hx1⟩ ↦ by
  have htend : Tendsto (fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hex : ∃ n : ℕ, (2 : ℝ)⁻¹ ^ n < x :=
    (eventually_atTop.1 (htend.eventually (gt_mem_nhds hx0))).imp fun _ h ↦ h _ le_rfl
  let m : ℕ := Nat.find hex
  have hm_lt : (2 : ℝ)⁻¹ ^ m < x := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra hm0; push Not at hm0; rw [Nat.eq_zero_of_le_zero hm0, pow_zero] at hm_lt; linarith
  refine mem_iUnion.2 ⟨m - 1, ?_, not_lt.1 (Nat.find_min hex (Nat.sub_lt hm_pos zero_lt_one))⟩
  rwa [show m - 1 + 1 = m by omega]

private lemma measureReal_dyadicIoc_Ioo (j : ℕ) :
    (volume.restrict (Ioo (0 : ℝ) 1)).real (Ioc ((2 : ℝ)⁻¹ ^ (j + 1)) ((2 : ℝ)⁻¹ ^ j)) =
      (2 : ℝ)⁻¹ ^ (j + 1) := by
  rw [measureReal_def, Measure.restrict_apply measurableSet_Ioc]
  have hsub : Ioc ((2 : ℝ)⁻¹ ^ (j + 1)) ((2 : ℝ)⁻¹ ^ j) ⊆ Ioc (0 : ℝ) 1 := fun _ hx ↦
    ⟨(by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (j + 1)).trans hx.1,
      hx.2.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩
  have hdiff : Ioc ((2 : ℝ)⁻¹ ^ (j + 1)) ((2 : ℝ)⁻¹ ^ j) ∩ Ioo (0 : ℝ) 1 =
      Ioc ((2 : ℝ)⁻¹ ^ (j + 1)) ((2 : ℝ)⁻¹ ^ j) \ {1} := by
    ext x; simp only [mem_inter_iff, mem_Ioo, Set.mem_sdiff, mem_singleton_iff]
    exact ⟨fun ⟨hxI, _, hx1⟩ ↦ ⟨hxI, hx1.ne⟩,
      fun ⟨hxI, hxne⟩ ↦ ⟨hxI, (hsub hxI).1, lt_of_le_of_ne (hsub hxI).2 hxne⟩⟩
  rw [hdiff, measure_sdiff_null Real.volume_singleton, Real.volume_Ioc,
    show (2 : ℝ)⁻¹ ^ j - (2 : ℝ)⁻¹ ^ (j + 1) = (2 : ℝ)⁻¹ ^ (j + 1) by rw [pow_succ]; ring,
    ENNReal.toReal_ofReal (by positivity)]

/-- Dyadic step function `∑' j : ℕ, χ_{(2^{-(j+1)}, 2^{-j}]} γ_j` on `ℝ`. -/
noncomputable def dyadicStepFun (γ : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' j : ℕ, (Ioc ((2 : ℝ)⁻¹ ^ (j + 1)) ((2 : ℝ)⁻¹ ^ j)).indicator (fun _ ↦ γ j) x

/-- Definitional unfolding of `dyadicStepFun`. -/
theorem dyadicStepFun_def (γ : ℕ → ℝ) (x : ℝ) :
    dyadicStepFun γ x =
      ∑' j : ℕ, (Ioc ((2 : ℝ)⁻¹ ^ (j + 1)) ((2 : ℝ)⁻¹ ^ j)).indicator (fun _ ↦ γ j) x := rfl

private lemma dyadicStepFun_apply_of_mem {γ : ℕ → ℝ} {j : ℕ} {x : ℝ}
    (hx : x ∈ Ioc ((2 : ℝ)⁻¹ ^ (j + 1)) ((2 : ℝ)⁻¹ ^ j)) :
    dyadicStepFun γ x = γ j := by
  rw [dyadicStepFun_def, tsum_eq_single j fun k hkj ↦
    Set.indicator_of_notMem (Set.disjoint_left.1 (dyadicIoc_pairwise_disjoint hkj.symm) hx) _]
  exact Set.indicator_of_mem hx _

private lemma measurable_dyadicStepFun (γ : ℕ → ℝ) : Measurable (dyadicStepFun γ) := by
  let I : ℕ → Set ℝ := fun j ↦ Ioc ((2 : ℝ)⁻¹ ^ (j + 1)) ((2 : ℝ)⁻¹ ^ j)
  have hpartial : ∀ n : ℕ, Measurable (fun x : ℝ ↦ ∑ j ∈ Finset.range n,
      (I j).indicator (fun _ ↦ γ j) x) := fun n ↦
    Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ioc
  refine measurable_of_tendsto_metrizable hpartial (tendsto_pi_nhds.2 fun x ↦ ?_)
  have hsum : HasSum (fun j : ℕ ↦ (I j).indicator (fun _ ↦ γ j) x) (dyadicStepFun γ x) := by
    have htsum : dyadicStepFun γ x = ∑' j : ℕ, (I j).indicator (fun _ ↦ γ j) x := rfl
    rw [htsum]
    by_cases hex : ∃ j, x ∈ I j
    · obtain ⟨j, hj⟩ := hex
      rw [tsum_eq_single j fun k hkj ↦
        Set.indicator_of_notMem (Set.disjoint_left.1 (dyadicIoc_pairwise_disjoint hkj.symm) hj) _]
      exact hasSum_single j fun k hkj ↦
        Set.indicator_of_notMem (Set.disjoint_left.1 (dyadicIoc_pairwise_disjoint hkj.symm) hj) _
    · push Not at hex
      have hzero : ∀ j, (I j).indicator (fun _ ↦ γ j) x = 0 := fun j ↦
        Set.indicator_of_notMem (hex j) _
      simp_rw [hzero, tsum_zero]
      exact hasSum_zero
  exact hsum.tendsto_sum_nat

/-- Membership of `dyadicStepFun γ` in `L^s(0, 1)` (`1 < s < ∞`) for any positive sequence `γ`
satisfying `Summable fun j : ℕ ↦ γ j ^ s.toReal * (2 : ℝ)⁻¹ ^ (j + 1)`. -/
theorem memLp_dyadicStepFun_restrict_Ioo_zero_one {s : ℝ≥0∞} (hs1 : 1 < s) (hs_top : s ≠ ∞)
    {γ : ℕ → ℝ} (hγ_pos : ∀ j, 0 < γ j)
    (hsum : Summable fun j : ℕ ↦ γ j ^ s.toReal * (2 : ℝ)⁻¹ ^ (j + 1)) :
    MemLp (dyadicStepFun γ) s (volume.restrict (Ioo (0 : ℝ) 1)) := by
  let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
  let I : ℕ → Set ℝ := fun j ↦ Ioc ((2 : ℝ)⁻¹ ^ (j + 1)) ((2 : ℝ)⁻¹ ^ j)
  have hs0 : s ≠ 0 := (zero_lt_one.trans hs1).ne'
  have haesm : AEStronglyMeasurable (dyadicStepFun γ) μ₀ :=
    (measurable_dyadicStepFun γ).aestronglyMeasurable
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hs0 hs_top haesm]
  have hcongr : (fun x : ℝ ↦ ‖dyadicStepFun γ x‖ₑ ^ s.toReal) =ᵐ[μ₀]
      fun x : ℝ ↦ ∑' j : ℕ, (I j).indicator (fun _ ↦ ENNReal.ofReal (γ j ^ s.toReal)) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 (Ioo_subset_iUnion_dyadicIoc hx)
    rw [dyadicStepFun_apply_of_mem hj, Real.eNorm_of_nonneg (hγ_pos j).le,
      ENNReal.ofReal_rpow_of_pos (hγ_pos j),
      tsum_eq_single j fun k hkj ↦ Set.indicator_of_notMem
        (Set.disjoint_left.1 (dyadicIoc_pairwise_disjoint hkj.symm) hj) _,
      Set.indicator_of_mem hj]
  have hlint : ∫⁻ x, ‖dyadicStepFun γ x‖ₑ ^ s.toReal ∂μ₀ =
      ENNReal.ofReal (∑' j : ℕ, γ j ^ s.toReal * (2 : ℝ)⁻¹ ^ (j + 1)) := by
    rw [lintegral_congr_ae hcongr,
      lintegral_tsum fun j ↦ (measurable_const.indicator measurableSet_Ioc).aemeasurable,
      ENNReal.ofReal_tsum_of_nonneg
        (fun j ↦ mul_nonneg (Real.rpow_nonneg (hγ_pos j).le _) (by positivity)) hsum]
    refine tsum_congr fun j ↦ ?_
    rw [lintegral_indicator_const measurableSet_Ioc,
      ENNReal.ofReal_mul (Real.rpow_nonneg (hγ_pos j).le _)]
    congr 1
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ₀ (I j)), ← measureReal_def,
      measureReal_dyadicIoc_Ioo j]
  rw [hlint]
  exact ENNReal.ofReal_lt_top

/-- For any positive antitone sequence `γ : ℕ → ℝ` with
`Summable fun j : ℕ ↦ γ j ^ s.toReal * (2 : ℝ)⁻¹ ^ (j + 1)` (`1 < s < ∞`, Hölder conjugate `r`),
the `Lp ℝ s (volume.restrict (Ioo 0 1))` element represented by `dyadicStepFun γ` is order-`s`
slowly decreasing if and only if `(γ k) ^ (-r.toReal) * (2 : ℝ)⁻¹ ^ k → 0` as `k → ∞`. -/
theorem isSlowlyDecreasing_dyadicStepFun_Ioo_iff {r s : ℝ≥0∞} [Fact (1 ≤ s)]
    [r.HolderConjugate s] (hs1 : 1 < s) (hs_top : s ≠ ∞) {γ : ℕ → ℝ}
    (hγ_pos : ∀ j, 0 < γ j) (hγ_anti : Antitone γ)
    (hsum : Summable fun j : ℕ ↦ γ j ^ s.toReal * (2 : ℝ)⁻¹ ^ (j + 1)) :
    let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
    let uBar : Lp ℝ s μ₀ :=
      (memLp_dyadicStepFun_restrict_Ioo_zero_one hs1 hs_top hγ_pos hsum).toLp
    IsSlowlyDecreasing μ₀ uBar ↔
      Tendsto (fun k : ℕ ↦ (γ k) ^ (-r.toReal) * (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) := by
  obtain ⟨_, hr_real, _, _⟩ := holder_toReal_identities (r := r) (s := s) hs1 hs_top
  have hr_pos : 0 < r.toReal := zero_lt_one.trans hr_real
  let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
  let uBar : Lp ℝ s μ₀ :=
    (memLp_dyadicStepFun_restrict_Ioo_zero_one hs1 hs_top hγ_pos hsum).toLp
  have hu_ae : uBar =ᵐ[μ₀] dyadicStepFun γ := MemLp.coeFn_toLp _
  refine ⟨fun hSD ↦ ?_, fun hk_lim ↦ ?_⟩
  · have hlim := (isSlowlyDecreasing_iff_tendsto_measureReal_mul_rpow_neg
      (r := r) (s := s) hs1 hs_top).1 hSD
    by_cases hbdd : ∃ δ > 0, ∀ k, δ ≤ γ k
    · obtain ⟨δ, hδ, hge⟩ := hbdd
      have hpow_lim : Tendsto (fun k : ℕ ↦ δ ^ (-r.toReal) * (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_const_nhds (x := δ ^ (-r.toReal))).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      refine squeeze_zero
        (fun k ↦ mul_nonneg (Real.rpow_nonneg (hγ_pos k).le _) (by positivity)) (fun k ↦ ?_)
        hpow_lim
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [Real.rpow_neg (hγ_pos k).le, Real.rpow_neg hδ.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hδ _) (Real.rpow_le_rpow hδ.le (hge k) hr_pos.le)
    · push Not at hbdd
      have hγ_lim0 : Tendsto γ atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N, hN⟩ := hbdd ε hε
        refine ⟨N, fun k hk ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos (hγ_pos k)]
        exact (hγ_anti hk).trans_lt hN
      have hγ_gt : Tendsto γ atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨hγ_lim0, Eventually.of_forall hγ_pos⟩
      have hcomp := hlim.comp hγ_gt
      refine squeeze_zero
        (fun k ↦ mul_nonneg (Real.rpow_nonneg (hγ_pos k).le _) (by positivity)) (fun k ↦ ?_)
        hcomp
      dsimp only [Function.comp_def]
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hγ_pos k).le _)
      have hJ_sub : Ioo (0 : ℝ) ((2 : ℝ)⁻¹ ^ k) ≤ᵐ[μ₀]
          {x | 0 < |uBar x| ∧ |uBar x| ≤ γ k} := by
        filter_upwards [hu_ae, ae_restrict_mem measurableSet_Ioo] with x hux hx hxJ
        obtain ⟨j, hj⟩ := mem_iUnion.1 (Ioo_subset_iUnion_dyadicIoc hx)
        have hkj : k ≤ j := by
          by_contra hjlt; push Not at hjlt
          exact not_lt.2 (pow_le_pow_of_le_one (by norm_num) (by norm_num)
            (Nat.succ_le_of_lt hjlt)) (hj.1.trans hxJ.2)
        rw [hux, dyadicStepFun_apply_of_mem hj, abs_of_pos (hγ_pos j)]
        exact ⟨hγ_pos j, hγ_anti hkj⟩
      have hJ_meas : μ₀.real (Ioo (0 : ℝ) ((2 : ℝ)⁻¹ ^ k)) = (2 : ℝ)⁻¹ ^ k := by
        rw [measureReal_def, Measure.restrict_apply measurableSet_Ioo,
          Set.inter_eq_left.2 (Ioo_subset_Ioo_right (pow_le_one₀ (by norm_num) (by norm_num))),
          Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (by positivity)]
      rw [← hJ_meas, measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top μ₀ _) (measure_mono_ae hJ_sub)
  · by_cases hbdd : ∃ δ > 0, ∀ j, δ ≤ γ j
    · obtain ⟨δ, hδ, hge⟩ := hbdd
      refine isSlowlyDecreasing_of_bounded_away_from_zero hs1 hs_top ⟨δ, hδ, ?_⟩
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hu_ae, ae_restrict_mem measurableSet_Ioo] with x hux hx ⟨_, hlt⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (Ioo_subset_iUnion_dyadicIoc hx)
      rw [hux, dyadicStepFun_apply_of_mem hj, abs_of_pos (hγ_pos j)] at hlt
      exact hlt.not_ge (hge j)
    · push Not at hbdd
      rw [isSlowlyDecreasing_iff_tendsto_measureReal_mul_rpow_neg (r := r) (s := s) hs1 hs_top,
        Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hk_lim ε hε
      filter_upwards [Ioo_mem_nhdsGT (hγ_pos N)] with t ⟨ht0, ht_lt⟩
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg measureReal_nonneg (Real.rpow_nonneg ht0.le _))]
      have hex_le : ∃ j : ℕ, γ j ≤ t := (hbdd t ht0).imp fun _ h ↦ h.le
      let k : ℕ := Nat.find hex_le
      have hk_le : γ k ≤ t := Nat.find_spec hex_le
      have hk_ge_N : N ≤ k := by
        by_contra hlt; push Not at hlt; linarith [hγ_anti hlt.le]
      have hset_sub : {x | 0 < |uBar x| ∧ |uBar x| ≤ t} ≤ᵐ[μ₀] Ioc 0 ((2 : ℝ)⁻¹ ^ k) := by
        filter_upwards [hu_ae, ae_restrict_mem measurableSet_Ioo] with x hux hx ⟨_, hle_t⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 (Ioo_subset_iUnion_dyadicIoc hx)
        rw [hux, dyadicStepFun_apply_of_mem hj, abs_of_pos (hγ_pos j)] at hle_t
        exact ⟨hx.1, hj.2.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (Nat.find_min' hex_le hle_t))⟩
      have hmeas_le : μ₀.real {x | 0 < |uBar x| ∧ |uBar x| ≤ t} ≤ (2 : ℝ)⁻¹ ^ k := by
        have h1 : μ₀.real {x | 0 < |uBar x| ∧ |uBar x| ≤ t} ≤ μ₀.real (Ioc 0 ((2 : ℝ)⁻¹ ^ k)) := by
          rw [measureReal_def, measureReal_def]
          exact ENNReal.toReal_mono (measure_ne_top μ₀ _) (measure_mono_ae hset_sub)
        have h2 : μ₀.real (Ioc 0 ((2 : ℝ)⁻¹ ^ k)) ≤ (2 : ℝ)⁻¹ ^ k := by
          rw [measureReal_def, Measure.restrict_apply measurableSet_Ioc]
          have hvol : volume (Ioc (0 : ℝ) ((2 : ℝ)⁻¹ ^ k) ∩ Ioo 0 1) ≤
              ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) :=
            (measure_mono (μ := volume) inter_subset_left).trans_eq
              (by rw [Real.volume_Ioc, sub_zero])
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol).trans_eq
            (ENNReal.toReal_ofReal (by positivity))
        exact h1.trans h2
      have hrpow_le : t ^ (-r.toReal) ≤ γ k ^ (-r.toReal) := by
        rw [Real.rpow_neg ht0.le, Real.rpow_neg (hγ_pos k).le]
        exact inv_anti₀ (Real.rpow_pos_of_pos (hγ_pos k) _)
          (Real.rpow_le_rpow (hγ_pos k).le hk_le hr_pos.le)
      have hN_lt : (γ k) ^ (-r.toReal) * (2 : ℝ)⁻¹ ^ k < ε := by
        have hd := hN k hk_ge_N
        rwa [Real.dist_eq, sub_zero,
          abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hγ_pos k).le _) (by positivity))] at hd
      calc μ₀.real {x | 0 < |uBar x| ∧ |uBar x| ≤ t} * t ^ (-r.toReal)
          ≤ (2 : ℝ)⁻¹ ^ k * (γ k) ^ (-r.toReal) :=
            mul_le_mul hmeas_le hrpow_le (Real.rpow_nonneg ht0.le _) (by positivity)
        _ = (γ k) ^ (-r.toReal) * (2 : ℝ)⁻¹ ^ k := mul_comm _ _
        _ < ε := hN_lt

/-- On `μ₀ = volume.restrict (Ioo 0 1)`, for every `1 < s < ∞` with Hölder conjugate `r`, there
exists an order-`s` slowly decreasing function `uBar : Lp ℝ s μ₀` whose reciprocal on `{uBar ≠ 0}`
does not belong to `L^r(μ₀)`. -/
theorem exists_isSlowlyDecreasing_not_memLp_inv_abs {r s : ℝ≥0∞}
    [Fact (1 ≤ r)] [Fact (1 ≤ s)] [r.HolderConjugate s] (hs1 : 1 < s) (hs_top : s ≠ ∞) :
    let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
    ∃ uBar : Lp ℝ s μ₀, IsSlowlyDecreasing μ₀ uBar ∧
      ¬ MemLp (fun x ↦ if uBar x = 0 then (0 : ℝ) else |uBar x|⁻¹) r μ₀ := by
  obtain ⟨hs_real, hr_real, hr_top, _⟩ := holder_toReal_identities (r := r) (s := s) hs1 hs_top
  have hs_pos : 0 < s.toReal := zero_lt_one.trans hs_real
  have hr_pos : 0 < r.toReal := zero_lt_one.trans hr_real
  let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
  let I : ℕ → Set ℝ := fun j ↦ Ioc ((2 : ℝ)⁻¹ ^ (j + 1)) ((2 : ℝ)⁻¹ ^ j)
  let γ : ℕ → ℝ := fun j ↦ (((j + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (j + 1)) ^ (1 / r.toReal)
  have hγ_pos : ∀ j, 0 < γ j := fun j ↦ Real.rpow_pos_of_pos (by positivity) _
  have hγ_le1 : ∀ j, γ j ≤ 1 := fun j ↦ by
    refine Real.rpow_le_one (by positivity) ?_ (by positivity)
    have hpow : ((j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := j + 1)).le
    rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]; exact hpow
  have hγ_anti : Antitone γ := antitone_nat_of_succ_le fun j ↦ by
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    rw [pow_succ]
    have h1 : ((j + 1 + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (j + 1))
    linarith
  have hsum : Summable fun j : ℕ ↦ γ j ^ s.toReal * (2 : ℝ)⁻¹ ^ (j + 1) := by
    have hgeom : Summable fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ (j + 1) :=
      (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_) hgeom
    calc γ j ^ s.toReal * (2 : ℝ)⁻¹ ^ (j + 1)
        ≤ 1 * (2 : ℝ)⁻¹ ^ (j + 1) := mul_le_mul_of_nonneg_right
          (Real.rpow_le_one (hγ_pos j).le (hγ_le1 j) hs_pos.le) (by positivity)
      _ = (2 : ℝ)⁻¹ ^ (j + 1) := one_mul _
  let uBar : Lp ℝ s μ₀ :=
    (memLp_dyadicStepFun_restrict_Ioo_zero_one hs1 hs_top hγ_pos hsum).toLp
  have hu_ae : uBar =ᵐ[μ₀] dyadicStepFun γ := MemLp.coeFn_toLp _
  have hsd : IsSlowlyDecreasing μ₀ uBar := by
    refine (isSlowlyDecreasing_dyadicStepFun_Ioo_iff (r := r) (s := s) hs1 hs_top hγ_pos hγ_anti
      hsum).2 ?_
    have heq : (fun k : ℕ ↦ (γ k) ^ (-r.toReal) * (2 : ℝ)⁻¹ ^ k) =
        fun k : ℕ ↦ 2 * (1 / ((k : ℝ) + 1)) := by
      ext k
      have hγk_rpow : (γ k) ^ (-r.toReal) = (((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1))⁻¹ := by
        rw [Real.rpow_neg (hγ_pos k).le]; congr 1; dsimp [γ]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr_pos.ne', Real.rpow_one]
      rw [hγk_rpow, pow_succ]
      have : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
      push_cast; field_simp
    rw [heq]
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hnot_mem : ¬ MemLp (fun x ↦ if uBar x = 0 then (0 : ℝ) else |uBar x|⁻¹) r μ₀ := by
    intro hmem
    have hinv_ae : (fun x ↦ if uBar x = 0 then (0 : ℝ) else |uBar x|⁻¹) =ᵐ[μ₀]
        fun x ↦ (dyadicStepFun γ x)⁻¹ := by
      filter_upwards [hu_ae, ae_restrict_mem measurableSet_Ioo] with x hux hx
      obtain ⟨j, hj⟩ := mem_iUnion.1 (Ioo_subset_iUnion_dyadicIoc hx)
      rw [hux, dyadicStepFun_apply_of_mem hj, ite_eq_right_iff.2 fun h ↦ absurd h (hγ_pos j).ne',
        abs_of_pos (hγ_pos j)]
    have hint : Integrable (fun x ↦ |(dyadicStepFun γ x)⁻¹| ^ r.toReal) μ₀ := by
      simpa only [Real.norm_eq_abs] using ((memLp_congr_ae hinv_ae).1 hmem).integrable_norm_rpow
        (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' hr_top
    have hterm : ∀ j : ℕ,
        ∫ x in I j, |(dyadicStepFun γ x)⁻¹| ^ r.toReal ∂μ₀ = 1 / ((j : ℝ) + 1) := fun j ↦ by
      rw [setIntegral_congr_ae measurableSet_Ioc (Eventually.of_forall fun x hx ↦ by
        rw [dyadicStepFun_apply_of_mem hx, abs_of_pos (inv_pos.2 (hγ_pos j))]),
        setIntegral_const, smul_eq_mul, measureReal_dyadicIoc_Ioo j, Real.inv_rpow (hγ_pos j).le]
      dsimp [γ]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr_pos.ne', Real.rpow_one]
      have : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (j + 1) := by positivity
      push_cast; field_simp
    have hsum_le : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 / ((j : ℝ) + 1)) ≤
        ∫ x, |(dyadicStepFun γ x)⁻¹| ^ r.toReal ∂μ₀ := fun n ↦ by
      have hsum_eq : ∑ j ∈ Finset.range n, (1 / ((j : ℝ) + 1)) =
          ∫ x in ⋃ j ∈ Finset.range n, I j, |(dyadicStepFun γ x)⁻¹| ^ r.toReal ∂μ₀ := by
        rw [integral_biUnion_finset (Finset.range n) (fun _ _ ↦ measurableSet_Ioc)
          (fun _ _ _ _ hab ↦ dyadicIoc_pairwise_disjoint hab) (fun _ _ ↦ hint.integrableOn)]
        exact Finset.sum_congr rfl fun j _ ↦ (hterm j).symm
      rw [hsum_eq]
      exact setIntegral_le_integral hint
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
        (eventually_gt_atTop (∫ x, |(dyadicStepFun γ x)⁻¹| ^ r.toReal ∂μ₀)))
    linarith [hsum_le N, hN N le_rfl]
  exact ⟨uBar, hsd, hnot_mem⟩

end DyadicStep

/-! ### 4. Distribution-Function Witness for `ivtRoot` on $L^2(0, 1)$ -/

section IVTDistributionWitness

/-- On `μ₀ = volume.restrict (Ioo 0 1)`, the constant-`1` element `uBar : Lp ℝ 2 μ₀` is order-`2`
slowly decreasing, yet its strict sublevel distribution function
`g t = μ₀.real {x | 0 < |uBar x| ∧ |uBar x| < t}` satisfies `MonotoneOn g (Ici 0)`,
`∀ t ≥ 0, 0 ≤ g t`, and `∃ t ≥ 0, g t ≠ 0` while `ivtRoot g 2 C = 1` for every `C ∈ Ioo 0 1`, so
`ivtRoot g 2 C` does not tend to `0` as `C → 0⁺`. -/
theorem counterexample_ivt_from_const_lp :
    let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
    let uBar : Lp ℝ 2 μ₀ :=
      indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ₀ Set.univ) 1
    let g : ℝ → ℝ := fun t ↦ μ₀.real {x | 0 < |uBar x| ∧ |uBar x| < t}
    IsSlowlyDecreasing μ₀ uBar ∧ MonotoneOn g (Ici 0) ∧ (∀ t ≥ 0, 0 ≤ g t) ∧
      (∃ t ≥ 0, g t ≠ 0) ∧ (∀ C ∈ Ioo (0 : ℝ) 1, ivtRoot g 2 C = 1) ∧
      ¬ Tendsto (fun C ↦ ivtRoot g 2 C) (𝓝[>] 0) (𝓝 0) := by
  let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
  let uBar : Lp ℝ 2 μ₀ :=
    indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ₀ Set.univ) 1
  let g : ℝ → ℝ := fun t ↦ μ₀.real {x | 0 < |uBar x| ∧ |uBar x| < t}
  have hu_ae : ∀ᵐ x ∂μ₀, uBar x = 1 := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ)
      (hμs := measure_ne_top μ₀ Set.univ) (c := (1 : ℝ))] with x hx
    rw [hx, Set.indicator_univ]
  have hsd : IsSlowlyDecreasing μ₀ uBar := by
    refine isSlowlyDecreasing_of_bounded_away_from_zero (by norm_num) ENNReal.ofNat_ne_top
      ⟨1 / 2, by norm_num, measure_eq_zero_iff_ae_notMem.2 ?_⟩
    filter_upwards [hu_ae] with x hx ⟨_, hlt⟩
    rw [hx, abs_one] at hlt; norm_num at hlt
  have hg_eq : g = (Ioi (1 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) := by
    ext t; dsimp only [g]
    by_cases ht : (1 : ℝ) < t
    · rw [Set.indicator_of_mem ht]
      have hcongr : ({x : ℝ | 0 < |uBar x| ∧ |uBar x| < t} : Set ℝ) =ᵐ[μ₀] Set.univ :=
        hu_ae.mono fun x hx ↦ ⟨fun _ ↦ trivial,
          fun _ ↦ by change 0 < |uBar x| ∧ |uBar x| < t; rw [hx, abs_one]; exact ⟨zero_lt_one, ht⟩⟩
      rw [measureReal_congr hcongr, measureReal_def, Measure.restrict_apply_univ,
        Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
    · rw [Set.indicator_of_notMem ht]
      have hcongr : ({x : ℝ | 0 < |uBar x| ∧ |uBar x| < t} : Set ℝ) =ᵐ[μ₀] ∅ :=
        hu_ae.mono fun x hx ↦
          ⟨fun ⟨_, hlt⟩ ↦ ht (by rwa [hx, abs_one] at hlt), False.elim⟩
      rw [measureReal_congr hcongr, measureReal_empty]
  change IsSlowlyDecreasing μ₀ uBar ∧ MonotoneOn g (Ici 0) ∧ (∀ t ≥ 0, 0 ≤ g t) ∧
    (∃ t ≥ 0, g t ≠ 0) ∧ (∀ C ∈ Ioo (0 : ℝ) 1, ivtRoot g 2 C = 1) ∧
    ¬ Tendsto (fun C ↦ ivtRoot g 2 C) (𝓝[>] 0) (𝓝 0)
  rw [hg_eq]
  exact ⟨hsd, counterexample_ivt_tendsto_zero (by norm_num : (0 : ℝ) < 2)⟩

end IVTDistributionWitness

end Papers.arxiv_2107_09340
