module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Machiel van Frankenhuijsen, Clayton Moore
   Williams, "The Fractal Dimension of Product Sets", arXiv:2102.13050 (v2),
   https://arxiv.org/abs/2102.13050. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13050.MinkowskiDimension
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Filter.ENNReal

/-!
# Covering Dimension, Minkowski Outer Content, and Hausdorff Comparison

Formalizes Section 4.1 Theorem 4.1 (`dimH A ≤ ENNReal.ofReal (upperMinkowskiDim A)`) of
Machiel van Frankenhuijsen and Clayton Moore Williams, *The Fractal Dimension of Product Sets*
(arXiv:2102.13050v2), together with supplementary covering-dimension and Minkowski `s`-dimensional
outer-content machinery (`minkowskiCoverDim` and `minkowskiOuterContent`, retained from
`arXiv:2102.13050v1` Sections 1.1–1.2 to support `dimH_le_upperMinkowskiDim`).

## Main declarations

* `IsMinkowskiCoverExponent`, `minkowskiCoverDim`, `minkowskiCoverDim_eq_upperMinkowskiDim`,
  `minkowskiCoverDim_eq_upperMinkowskiDim_real`
* `minkowskiOuterContentEps`, `minkowskiOuterContent`, `minkowskiOuterContent_union_le`,
  `upperMinkowskiDim_eq_sInf_minkowskiOuterContent_eq_zero`,
  `rat_Icc_zero_one_countable_subadditivity_counterexample`
* `hausdorffMeasure_le_minkowskiOuterContent`, `dimH_le_upperMinkowskiDim`,
  `dimH_le_upperMinkowskiDim_euclidean`, `dimH_le_upperMinkowskiDim_real`

## Source correspondence

* `main.tex` (arXiv:2102.13050v2):
  - Section 4.1, Theorem 4.1 (`\label{minkgeqhaus}`, `\label{dimhleqdimup}`, lines 440–446):
    `hausdorffMeasure_le_minkowskiOuterContent`, `dimH_le_upperMinkowskiDim`,
    `dimH_le_upperMinkowskiDim_euclidean`, `toReal_dimH_le_upperMinkowskiDim_euclidean`,
    `dimH_le_upperMinkowskiDim_real`
  - Supplementary (`arXiv:2102.13050v1` Section 1.1–1.2, removed from compiled `v2` `main.tex`):
    `IsMinkowskiCoverExponent`, `minkowskiCoverDim`, `minkowskiCoverDim_eq_upperMinkowskiDim`,
    `minkowskiOuterContentEps`, `minkowskiOuterContent`,
    `upperMinkowskiDim_eq_sInf_minkowskiOuterContent_eq_zero`,
    `rat_Icc_zero_one_countable_subadditivity_counterexample`
-/

@[expose] public section

namespace Papers.arxiv_2102_13050

open Asymptotics Bornology Filter MeasureTheory Set
open scoped ENNReal MeasureTheory NNReal Topology

section Helpers

variable {X : Type*} [PseudoMetricSpace X]

private lemma externalCoveringNumber_ne_top_of_totallyBounded {A : Set X} (hA : TotallyBounded A)
    {ε : ℝ} (hε : 0 < ε) : Metric.externalCoveringNumber (Real.toNNReal ε) A ≠ ⊤ := by
  obtain ⟨N, -, hN_fin, hN_cov⟩ :=
    Metric.exists_finite_isCover_of_totallyBounded (Real.toNNReal_pos.mpr hε).ne' hA
  exact ne_top_of_le_ne_top hN_fin.encard_lt_top.ne hN_cov.externalCoveringNumber_le_encard

private lemma minkowskiLogRatio_bdd {A : Set X} (hA : Metric.HasFiniteUpperBoxDim A) :
    ∃ M : ℝ, Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (minkowskiLogRatio A) ∧
      Filter.IsBoundedUnder (· ≥ ·) (𝓝[>] 0) (minkowskiLogRatio A) ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ minkowskiLogRatio A ε ∧ minkowskiLogRatio A ε ≤ M) := by
  obtain ⟨M, hM⟩ := exists_bound_minkowskiLogRatio hA
  have hev := Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) hM
  exact ⟨M, Filter.isBoundedUnder_of_eventually_le (a := M) (hev.mono fun _ h ↦ h.2),
    Filter.isBoundedUnder_of_eventually_ge (a := 0) (hev.mono fun _ h ↦ h.1), hev⟩

private lemma minkowskiLogRatio_eq_div_neg_log (A : Set X) (ε : ℝ) :
    minkowskiLogRatio A ε = Real.log (ballCoverNumber A ε : ℝ) / (-Real.log ε) := by
  rw [minkowskiLogRatio_def, one_div, Real.log_inv]

private lemma ballCoverNumber_le_rpow_of_ratio_lt {A : Set X} {ε α : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (h : minkowskiLogRatio A ε < α) :
    (ballCoverNumber A ε : ℝ) ≤ (1 / ε) ^ α := by
  rcases Nat.eq_zero_or_pos (ballCoverNumber A ε) with h0 | hpos
  · rw [h0, Nat.cast_zero]; exact Real.rpow_nonneg (one_div_pos.mpr hε0).le α
  · have hlog_pos : 0 < Real.log (1 / ε) := by
      rw [one_div, Real.log_inv]; exact neg_pos.mpr (Real.log_neg hε0 hε1)
    rw [minkowskiLogRatio_def, div_lt_iff₀ hlog_pos] at h
    have hexp := Real.exp_lt_exp.mpr h
    rw [Real.exp_log (by exact_mod_cast hpos), mul_comm,
      ← Real.rpow_def_of_pos (one_div_pos.mpr hε0) α] at hexp
    exact hexp.le

private lemma rpow_lt_ballCoverNumber_of_lt_ratio {A : Set X} (hA : TotallyBounded A)
    (hne : A.Nonempty) {ε α : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (h : α < minkowskiLogRatio A ε) :
    (1 / ε) ^ α ≤ (ballCoverNumber A ε : ℝ) := by
  have hlog_pos : 0 < Real.log (1 / ε) := by
    rw [one_div, Real.log_inv]; exact neg_pos.mpr (Real.log_neg hε0 hε1)
  have hpos : 0 < (ballCoverNumber A ε : ℝ) := by
    exact_mod_cast ballCoverNumber_pos_of_nonempty hA hne hε0
  rw [minkowskiLogRatio_def, lt_div_iff₀ hlog_pos] at h
  have hexp := Real.exp_lt_exp.mpr h
  rw [Real.exp_log hpos, mul_comm, ← Real.rpow_def_of_pos (one_div_pos.mpr hε0) α] at hexp
  exact hexp.le

end Helpers

/-! ### Covering Dimension and Equivalence with Upper Minkowski Dimension -/

section CoveringDimension

section GeneralCovering

variable {X : Type*} [PseudoMetricSpace X]

/-- `α` is a Minkowski covering exponent for `A` if `ballCoverNumber A ε = O((1 / ε) ^ α)` as
`ε → 0⁺`. -/
def IsMinkowskiCoverExponent (A : Set X) (α : ℝ) : Prop :=
  (fun ε : ℝ ↦ (ballCoverNumber A ε : ℝ)) =O[𝓝[>] 0] (fun ε : ℝ ↦ (1 / ε) ^ α)

/-- Definitional unfolding of `IsMinkowskiCoverExponent`. -/
theorem isMinkowskiCoverExponent_def (A : Set X) (α : ℝ) :
    IsMinkowskiCoverExponent A α =
      ((fun ε : ℝ ↦ (ballCoverNumber A ε : ℝ)) =O[𝓝[>] 0] (fun ε : ℝ ↦ (1 / ε) ^ α)) := rfl

@[simp, grind =] theorem isMinkowskiCoverExponent_iff (A : Set X) (α : ℝ) :
    IsMinkowskiCoverExponent A α ↔
      (fun ε : ℝ ↦ (ballCoverNumber A ε : ℝ)) =O[𝓝[>] 0] (fun ε : ℝ ↦ (1 / ε) ^ α) := Iff.rfl

/-- Explicit `(k, δ)` characterization of `IsMinkowskiCoverExponent`. -/
theorem isMinkowskiCoverExponent_iff_exists {A : Set X} {α : ℝ} :
    IsMinkowskiCoverExponent A α ↔
      ∃ k > 0, ∃ δ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) δ, (ballCoverNumber A ε : ℝ) ≤ k * (1 / ε) ^ α := by
  rw [isMinkowskiCoverExponent_iff, Asymptotics.isBigO_iff]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hc
    refine ⟨max c 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), δ, hδ_pos, fun ε hε ↦ ?_⟩
    have hpow_pos : 0 < (1 / ε) ^ α := Real.rpow_pos_of_pos (one_div_pos.mpr hε.1) α
    have hnorm := hδ hε
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hpow_pos.le] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_right (le_max_left c 1) hpow_pos.le)
  · rintro ⟨k, _, δ, hδ, hbound⟩
    refine ⟨k, (nhdsGT_basis (0 : ℝ)).eventually_iff.mpr ⟨δ, hδ, fun ε hε ↦ ?_⟩⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_pos_of_pos (one_div_pos.mpr hε.1) α).le]
    exact hbound ε hε

/-- The covering dimension `sInf {α : ℝ | IsMinkowskiCoverExponent A α}`. -/
noncomputable def minkowskiCoverDim (A : Set X) : ℝ := sInf {α : ℝ | IsMinkowskiCoverExponent A α}

/-- Definitional unfolding of `minkowskiCoverDim`. -/
theorem minkowskiCoverDim_def (A : Set X) :
    minkowskiCoverDim A = sInf {α : ℝ | IsMinkowskiCoverExponent A α} := rfl

/-- Every `α : ℝ` is a covering exponent of `∅`. -/
theorem isMinkowskiCoverExponent_empty (α : ℝ) : IsMinkowskiCoverExponent (∅ : Set X) α :=
  isMinkowskiCoverExponent_iff_exists.mpr ⟨1, zero_lt_one, 1, zero_lt_one, fun ε hε ↦ by
    rw [ballCoverNumber_empty, Nat.cast_zero, one_mul]
    exact Real.rpow_nonneg (one_div_pos.mpr hε.1).le α⟩

/-- Without nonemptiness, `{α : ℝ | IsMinkowskiCoverExponent ∅ α}` is `Set.univ` and is not bounded
below. -/
theorem not_bddBelow_isMinkowskiCoverExponent_empty :
    ¬ BddBelow {α : ℝ | IsMinkowskiCoverExponent (∅ : Set X) α} := by
  have huniv : {α : ℝ | IsMinkowskiCoverExponent (∅ : Set X) α} = Set.univ :=
    Set.eq_univ_iff_forall.mpr isMinkowskiCoverExponent_empty
  rw [huniv]; exact not_bddBelow_univ

/-- For nonempty totally bounded `A`, `{α : ℝ | IsMinkowskiCoverExponent A α}` is bounded below by
`0`. -/
theorem bddBelow_isMinkowskiCoverExponent_set {A : Set X} (hA : TotallyBounded A)
    (hne : A.Nonempty) : BddBelow {α : ℝ | IsMinkowskiCoverExponent A α} := by
  refine ⟨0, fun α hα ↦ ?_⟩
  obtain ⟨k, _, δ, hδ, hbound⟩ := isMinkowskiCoverExponent_iff_exists.mp hα
  by_contra! hα_neg
  have hpos_neg : 0 < -α := neg_pos.mpr hα_neg
  have hrpow : Filter.Tendsto (fun ε : ℝ ↦ k * ε ^ (-α)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Filter.Tendsto (fun ε : ℝ ↦ ε ^ (-α)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.zero_rpow hpos_neg.ne'] using
        (Real.continuousAt_rpow_const 0 (-α) (Or.inr hpos_neg.le)).tendsto.mono_left
          nhdsWithin_le_nhds
    simpa only [mul_zero] using h0.const_mul k
  obtain ⟨ε, hε_lt, hε_Ioo⟩ := ((hrpow.eventually (Iio_mem_nhds zero_lt_one)).and
    (Ioo_mem_nhdsGT hδ)).exists
  have h1 : (1 : ℝ) ≤ (ballCoverNumber A ε : ℝ) := by
    exact_mod_cast ballCoverNumber_pos_of_nonempty hA hne hε_Ioo.1
  have hle := hbound ε hε_Ioo
  have hpow : (1 / ε) ^ α = ε ^ (-α) := by
    rw [one_div, Real.inv_rpow hε_Ioo.1.le, Real.rpow_neg hε_Ioo.1.le]
  rw [hpow] at hle; linarith

/-- Every `α > upperMinkowskiDim A` is a covering exponent of `A` under `HasFiniteUpperBoxDim A`.
-/
theorem isMinkowskiCoverExponent_of_gt {A : Set X} (hA : Metric.HasFiniteUpperBoxDim A) {α : ℝ}
    (hα : upperMinkowskiDim A < α) : IsMinkowskiCoverExponent A α := by
  obtain ⟨_, hle, _, _⟩ := minkowskiLogRatio_bdd hA
  have hIoo : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨δ₀, hδ₀, hδ_lt⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp
    ((Filter.eventually_lt_of_limsup_lt hα hle).and hIoo)
  refine isMinkowskiCoverExponent_iff_exists.mpr ⟨1, zero_lt_one, δ₀, hδ₀, fun ε hε ↦ ?_⟩
  rw [one_mul]
  exact ballCoverNumber_le_rpow_of_ratio_lt hε.1 ((hδ_lt hε).2.2.trans (by norm_num)) (hδ_lt hε).1

/-- Nonemptiness of `{α : ℝ | IsMinkowskiCoverExponent A α}` under `HasFiniteUpperBoxDim A`. -/
theorem isMinkowskiCoverExponent_set_nonempty {A : Set X} (hA : Metric.HasFiniteUpperBoxDim A) :
    {α : ℝ | IsMinkowskiCoverExponent A α}.Nonempty :=
  ⟨upperMinkowskiDim A + 1, isMinkowskiCoverExponent_of_gt hA (lt_add_one _)⟩

/-- Equality between covering dimension and upper Minkowski dimension under
`Metric.HasFiniteUpperBoxDim A` and `A.Nonempty`. -/
theorem minkowskiCoverDim_eq_upperMinkowskiDim {A : Set X} (hA : Metric.HasFiniteUpperBoxDim A)
    (hne : A.Nonempty) : minkowskiCoverDim A = upperMinkowskiDim A := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun α hα ↦
      csInf_le (bddBelow_isMinkowskiCoverExponent_set hA.totallyBounded hne)
        (isMinkowskiCoverExponent_of_gt hA hα))
    (le_csInf (isMinkowskiCoverExponent_set_nonempty hA) fun α hα ↦ ?_)
  obtain ⟨k, hk, δ, hδ, hbound⟩ := isMinkowskiCoverExponent_iff_exists.mp hα
  obtain ⟨_, _, hge, _⟩ := minkowskiLogRatio_bdd hA
  have h_tend :
      Filter.Tendsto (fun ε : ℝ ↦ α + Real.log k / (-Real.log ε)) (𝓝[>] 0) (𝓝 α) := by
    have hneg : Filter.Tendsto (fun ε : ℝ ↦ -Real.log ε) (𝓝[>] 0) Filter.atTop :=
      Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hneg)
  have hle_fn : minkowskiLogRatio A ≤ᶠ[𝓝[>] 0] fun ε : ℝ ↦ α + Real.log k / (-Real.log ε) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ (by norm_num : (0 : ℝ) < 1 / 2))] with ε hε
    have hnlog_pos : 0 < -Real.log ε :=
      neg_pos.mpr (Real.log_neg hε.1 ((hε.2.trans_le (min_le_right _ _)).trans (by norm_num)))
    have hN_pos : 0 < (ballCoverNumber A ε : ℝ) := by
      exact_mod_cast ballCoverNumber_pos_of_nonempty hA.totallyBounded hne hε.1
    have hlog_le : Real.log (ballCoverNumber A ε : ℝ) ≤ Real.log k + α * (-Real.log ε) := by
      calc Real.log (ballCoverNumber A ε : ℝ)
        _ ≤ Real.log (k * (1 / ε) ^ α) :=
            Real.log_le_log hN_pos (hbound ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩)
        _ = Real.log k + α * (-Real.log ε) := by
            rw [Real.log_mul hk.ne' (Real.rpow_pos_of_pos (one_div_pos.mpr hε.1) α).ne',
              Real.log_rpow (one_div_pos.mpr hε.1), one_div, Real.log_inv]
    rw [minkowskiLogRatio_eq_div_neg_log A ε, div_le_iff₀ hnlog_pos, add_mul,
      div_mul_cancel₀ _ hnlog_pos.ne']
    linarith
  exact (Filter.limsup_le_limsup hle_fn hge.isCoboundedUnder_le
    h_tend.isBoundedUnder_le).trans_eq h_tend.limsup_eq

end GeneralCovering

/-- Equality between covering dimension and upper Minkowski dimension for nonempty bounded subsets
of `EuclideanSpace ℝ (Fin n)`. -/
theorem minkowskiCoverDim_eq_upperMinkowskiDim_euclidean {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A) (hne : A.Nonempty) :
    minkowskiCoverDim A = upperMinkowskiDim A :=
  minkowskiCoverDim_eq_upperMinkowskiDim (hasFiniteUpperBoxDim_of_isBounded_euclidean hA) hne

/-- Equality between covering dimension and upper Minkowski dimension for nonempty bounded subsets
of `ℝ`. -/
theorem minkowskiCoverDim_eq_upperMinkowskiDim_real {A : Set ℝ}
    (hA : Bornology.IsBounded A) (hne : A.Nonempty) :
    minkowskiCoverDim A = upperMinkowskiDim A :=
  minkowskiCoverDim_eq_upperMinkowskiDim (hasFiniteUpperBoxDim_and_upperBoxDim_le_real hA).1 hne

end CoveringDimension

/-! ### Minkowski `s`-Dimensional Outer Content -/

section OuterContent

private lemma tendsto_two_mul_nhdsGT_zero :
    Filter.Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝[>] 0) (𝓝 0) := by
  have hc : Filter.Tendsto (fun ε : ℝ ↦ (2 : ℝ) * ε) (𝓝 0) (𝓝 (2 * 0)) :=
    (continuous_const.mul continuous_id).tendsto 0
  simpa only [mul_zero] using hc.mono_left nhdsWithin_le_nhds

section GeneralContent

variable {X : Type*} [PseudoMetricSpace X]

private lemma externalCoveringNumber_closure_of_pos {A : Set X} (hA : TotallyBounded A)
    {ε : ℝ} (hε : 0 < ε) :
    Metric.externalCoveringNumber (Real.toNNReal ε) (closure A) =
      Metric.externalCoveringNumber (Real.toNNReal ε) A := by
  refine le_antisymm ?_ (Metric.externalCoveringNumber_mono_set subset_closure)
  obtain ⟨C, hC_card, hC_cov, _⟩ := exists_finset_closedBall_cover_card_eq_ballCoverNumber hA hε
  have hclosed : IsClosed (⋃ x ∈ C, Metric.closedBall x ε) :=
    C.finite_toSet.isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall
  have hcl_cov : Metric.IsCover (Real.toNNReal ε) (closure A) (C : Set X) :=
    Metric.isCover_iff_subset_iUnion_closedBall.mpr fun z hz ↦ by
      obtain ⟨x, hxC, hzx⟩ := Set.mem_iUnion₂.mp (hclosed.closure_subset_iff.mpr hC_cov hz)
      exact Set.mem_iUnion₂.mpr ⟨x, Finset.mem_coe.mpr hxC,
        by simpa only [Real.coe_toNNReal ε hε.le] using hzx⟩
  exact hcl_cov.externalCoveringNumber_le_encard.trans_eq (by
    rw [Set.encard_coe_eq_coe_finsetCard, hC_card, ballCoverNumber_def,
      ENat.natCast_toNat (externalCoveringNumber_ne_top_of_totallyBounded hA hε)])


/-- The `ε`-scale `s`-dimensional Minkowski outer content `(N_A(ε)) * (2ε)^s` in `ℝ≥0∞`. -/
noncomputable def minkowskiOuterContentEps (s : ℝ) (A : Set X) (ε : ℝ) : ℝ≥0∞ :=
  (Metric.externalCoveringNumber (Real.toNNReal ε) A : ℝ≥0∞) * ENNReal.ofReal (2 * ε) ^ s

/-- Definitional unfolding of `minkowskiOuterContentEps`. -/
theorem minkowskiOuterContentEps_def (s : ℝ) (A : Set X) (ε : ℝ) :
    minkowskiOuterContentEps s A ε =
      (Metric.externalCoveringNumber (Real.toNNReal ε) A : ℝ≥0∞) * ENNReal.ofReal (2 * ε) ^ s :=
  rfl

/-- For totally bounded `A` and `0 < ε`, `minkowskiOuterContentEps s A ε` equals
`ENNReal.ofReal ((ballCoverNumber A ε : ℝ) * (2 * ε) ^ s)`. -/
theorem minkowskiOuterContentEps_eq_ofReal {s : ℝ} {A : Set X} (hA : TotallyBounded A)
    {ε : ℝ} (hε : 0 < ε) :
    minkowskiOuterContentEps s A ε = ENNReal.ofReal ((ballCoverNumber A ε : ℝ) * (2 * ε) ^ s) := by
  have hfin := externalCoveringNumber_ne_top_of_totallyBounded hA hε
  rw [minkowskiOuterContentEps_def, ← ENat.natCast_toNat hfin, ENat.toENNReal_coe,
    ← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos (by positivity : 0 < 2 * ε),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ballCoverNumber_def]

@[simp] theorem minkowskiOuterContentEps_empty (s : ℝ) (ε : ℝ) :
    minkowskiOuterContentEps s (∅ : Set X) ε = 0 := by simp [minkowskiOuterContentEps_def]

/-- The `s`-dimensional Minkowski outer content `Filter.limsup (minkowskiOuterContentEps s A)
(𝓝[>] 0)` in `ℝ≥0∞`. -/
noncomputable def minkowskiOuterContent (s : ℝ) (A : Set X) : ℝ≥0∞ :=
  Filter.limsup (minkowskiOuterContentEps s A) (𝓝[>] 0)

/-- Definitional unfolding of `minkowskiOuterContent`. -/
theorem minkowskiOuterContent_def (s : ℝ) (A : Set X) :
    minkowskiOuterContent s A = Filter.limsup (minkowskiOuterContentEps s A) (𝓝[>] 0) := rfl

@[simp] theorem minkowskiOuterContent_empty (s : ℝ) :
    minkowskiOuterContent s (∅ : Set X) = 0 := by
  have h : minkowskiOuterContentEps s (∅ : Set X) = fun _ ↦ 0 := by ext ε; simp
  rw [minkowskiOuterContent_def, h, limsup_const]

/-- Monotonicity of `minkowskiOuterContent` with respect to set inclusion. -/
theorem minkowskiOuterContent_mono (s : ℝ) {A B : Set X} (hAB : A ⊆ B) :
    minkowskiOuterContent s A ≤ minkowskiOuterContent s B :=
  Filter.limsup_le_limsup (Filter.Eventually.of_forall fun _ ↦ mul_le_mul_of_nonneg_right
    (ENat.toENNReal_mono (Metric.externalCoveringNumber_mono_set hAB)) zero_le)

private lemma externalCoveringNumber_union_le (r : ℝ≥0) (A B : Set X) :
    Metric.externalCoveringNumber r (A ∪ B) ≤
      Metric.externalCoveringNumber r A + Metric.externalCoveringNumber r B := by
  by_cases hA : Metric.externalCoveringNumber r A = ⊤; · simp [hA]
  by_cases hB : Metric.externalCoveringNumber r B = ⊤; · simp [hB]
  have exists_cover : ∀ {S : Set X}, Metric.externalCoveringNumber r S ≠ ⊤ →
      ∃ C : Set X, Metric.IsCover r S C ∧ C.encard = Metric.externalCoveringNumber r S := by
    intro S hS
    have hne : Nonempty {C : Set X // Metric.IsCover r S C} := by
      simp only [Metric.externalCoveringNumber, ne_eq, iInf_eq_top, encard_eq_top_iff,
        not_forall, not_infinite] at hS
      obtain ⟨C, hC, _⟩ := hS; exact ⟨⟨C, hC⟩⟩
    obtain ⟨C, hC⟩ := ENat.exists_eq_iInf
      (fun C : {C : Set X // Metric.IsCover r S C} ↦ (C : Set X).encard)
    exact ⟨C.1, C.2, by rw [hC, Metric.externalCoveringNumber, iInf_subtype]⟩
  obtain ⟨C₁, hC₁_cov, hC₁_card⟩ := exists_cover hA
  obtain ⟨C₂, hC₂_cov, hC₂_card⟩ := exists_cover hB
  have hcov : Metric.IsCover r (A ∪ B) (C₁ ∪ C₂) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall] at hC₁_cov hC₂_cov ⊢
    rintro x (hxA | hxB)
    · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hC₁_cov hxA)
      exact Set.mem_iUnion₂.mpr ⟨y, Or.inl hy, hxy⟩
    · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hC₂_cov hxB)
      exact Set.mem_iUnion₂.mpr ⟨y, Or.inr hy, hxy⟩
  rw [← hC₁_card, ← hC₂_card]
  exact hcov.externalCoveringNumber_le_encard.trans (Set.encard_union_le C₁ C₂)

private lemma ennreal_limsup_add_le {ι : Type*} {f : Filter ι} (u v : ι → ℝ≥0∞) :
    Filter.limsup (fun i ↦ u i + v i) f ≤ Filter.limsup u f + Filter.limsup v f := by
  by_cases hu : Filter.limsup u f = ⊤; · simp [hu]
  by_cases hv : Filter.limsup v f = ⊤; · simp [hv]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : (ε / 2 : ℝ≥0∞) ≠ 0 :=
    (ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' ENNReal.ofNat_ne_top).ne'
  have hev : ∀ᶠ i in f, u i + v i ≤ Filter.limsup u f + Filter.limsup v f + ε := by
    filter_upwards [Filter.eventually_lt_of_limsup_lt (ENNReal.lt_add_right hu hε2)
      (by isBoundedDefault), Filter.eventually_lt_of_limsup_lt (ENNReal.lt_add_right hv hε2)
      (by isBoundedDefault)] with i hui hvi
    calc u i + v i
      _ ≤ (Filter.limsup u f + (ε / 2 : ℝ≥0∞)) + (Filter.limsup v f + (ε / 2 : ℝ≥0∞)) :=
          add_le_add hui.le hvi.le
      _ = Filter.limsup u f + Filter.limsup v f + ε := by rw [add_add_add_comm, ENNReal.add_halves]
  exact Filter.limsup_le_of_le (by isBoundedDefault) hev

/-- Finite subadditivity of Minkowski outer content. -/
theorem minkowskiOuterContent_union_le (s : ℝ) (A B : Set X) :
    minkowskiOuterContent s (A ∪ B) ≤
      minkowskiOuterContent s A + minkowskiOuterContent s B := by
  have hpt : ∀ ε : ℝ, minkowskiOuterContentEps s (A ∪ B) ε ≤
      minkowskiOuterContentEps s A ε + minkowskiOuterContentEps s B ε := fun ε ↦ by
    rw [minkowskiOuterContentEps_def, minkowskiOuterContentEps_def, minkowskiOuterContentEps_def,
      ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    simpa only [ENat.toENNReal_add] using
      ENat.toENNReal_mono (externalCoveringNumber_union_le (Real.toNNReal ε) A B)
  exact (Filter.limsup_le_limsup (Filter.Eventually.of_forall hpt)).trans
    (ennreal_limsup_add_le (minkowskiOuterContentEps s A) (minkowskiOuterContentEps s B))

/-- For any nonempty set `A`, the `0`-dimensional Minkowski outer content is at least `1`. -/
theorem minkowskiOuterContent_zero_ge_one {A : Set X} (hne : A.Nonempty) :
    1 ≤ minkowskiOuterContent 0 A := by
  have hpt : ∀ ε : ℝ, (1 : ℝ≥0∞) ≤ minkowskiOuterContentEps 0 A ε := fun ε ↦ by
    rw [minkowskiOuterContentEps_def, ENNReal.rpow_zero, mul_one]
    simpa using ENat.toENNReal_mono (Order.one_le_iff_pos.mpr
      (Metric.externalCoveringNumber_pos_iff.mpr hne))
  exact Filter.le_limsup_of_frequently_le (Filter.Eventually.of_forall hpt).frequently
    (by isBoundedDefault)

/-- For any nonempty set `A` and negative exponent `s < 0`, `minkowskiOuterContent s A = ⊤`. -/
theorem minkowskiOuterContent_eq_top_of_neg {A : Set X} (hne : A.Nonempty) {s : ℝ} (hs : s < 0) :
    minkowskiOuterContent s A = ⊤ := by
  have hmul : Filter.Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_two_mul_nhdsGT_zero,
      Filter.eventually_of_mem self_mem_nhdsWithin fun _ h ↦ mul_pos two_pos h⟩
  have hrpow : Filter.Tendsto (fun ε : ℝ ↦ (2 * ε) ^ s) (𝓝[>] 0) Filter.atTop := by
    refine ((tendsto_rpow_atTop (neg_pos.mpr hs)).comp (tendsto_inv_nhdsGT_zero.comp hmul)).congr'
      ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [Function.comp_apply, Real.inv_rpow (by positivity : 0 ≤ 2 * ε),
      Real.rpow_neg (by positivity : 0 ≤ 2 * ε), inv_inv]
  refine eq_top_iff.mpr (le_of_forall_lt_imp_le_of_dense fun K hK ↦ ?_)
  lift K to ℝ≥0 using hK.ne_top
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (K : ℝ≥0∞) ≤ minkowskiOuterContentEps s A ε := by
    filter_upwards [hrpow.eventually_ge_atTop (K : ℝ), self_mem_nhdsWithin] with ε hεK
      (hε : 0 < ε)
    have h1 : (1 : ℝ≥0∞) ≤ (Metric.externalCoveringNumber (Real.toNNReal ε) A : ℝ≥0∞) := by
      simpa using ENat.toENNReal_mono (Order.one_le_iff_pos.mpr
        (Metric.externalCoveringNumber_pos_iff.mpr hne))
    calc (K : ℝ≥0∞) = ENNReal.ofReal (K : ℝ) := ENNReal.ofReal_coe_nnreal.symm
      _ ≤ ENNReal.ofReal ((2 * ε) ^ s) := ENNReal.ofReal_le_ofReal hεK
      _ = 1 * ENNReal.ofReal (2 * ε) ^ s := by
          rw [one_mul, ENNReal.ofReal_rpow_of_pos (by positivity)]
      _ ≤ minkowskiOuterContentEps s A ε := mul_le_mul_of_nonneg_right h1 zero_le
  exact Filter.le_limsup_of_frequently_le hev.frequently (by isBoundedDefault)

/-- For any nonempty set `A` and `s ≤ 0`, `minkowskiOuterContent s A ≠ 0`. -/
theorem minkowskiOuterContent_ne_zero_of_nonpos {A : Set X} (hne : A.Nonempty) {s : ℝ}
    (hs : s ≤ 0) : minkowskiOuterContent s A ≠ 0 := by
  rcases hs.eq_or_lt with rfl | hlt
  · exact ne_of_gt (lt_of_lt_of_le zero_lt_one (minkowskiOuterContent_zero_ge_one hne))
  · rw [minkowskiOuterContent_eq_top_of_neg hne hlt]; exact ENNReal.top_ne_zero

/-- For `s > upperMinkowskiDim A` under `Metric.HasFiniteUpperBoxDim A`, `minkowskiOuterContent s
A = 0`. -/
theorem minkowskiOuterContent_eq_zero_of_gt_upperMinkowskiDim {A : Set X}
    (hA : Metric.HasFiniteUpperBoxDim A) {s : ℝ} (hs : upperMinkowskiDim A < s) :
    minkowskiOuterContent s A = 0 := by
  obtain ⟨_, hle, _, _⟩ := minkowskiLogRatio_bdd hA
  have hIoo : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  let α : ℝ := (upperMinkowskiDim A + s) / 2
  have h_up_lt_α : upperMinkowskiDim A < α := by dsimp [α]; linarith
  have h_α_lt_s : α < s := by dsimp [α]; linarith
  have hbound : minkowskiOuterContentEps s A ≤ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ ENNReal.ofReal ((2 : ℝ) ^ s * ε ^ (s - α)) := by
    filter_upwards [Filter.eventually_lt_of_limsup_lt h_up_lt_α hle, hIoo] with ε hε_lt hε
    rw [minkowskiOuterContentEps_eq_ofReal hA.totallyBounded hε.1]
    refine ENNReal.ofReal_le_ofReal ?_
    have hN_le : (ballCoverNumber A ε : ℝ) ≤ ε ^ (-α) := by
      have h := ballCoverNumber_le_rpow_of_ratio_lt hε.1 (hε.2.trans (by norm_num)) hε_lt
      simpa only [one_div, Real.inv_rpow hε.1.le, Real.rpow_neg hε.1.le] using h
    calc (ballCoverNumber A ε : ℝ) * (2 * ε) ^ s
      _ ≤ ε ^ (-α) * (2 * ε) ^ s :=
          mul_le_mul_of_nonneg_right hN_le (Real.rpow_nonneg (mul_nonneg zero_le_two hε.1.le) s)
      _ = (2 : ℝ) ^ s * ε ^ (s - α) := by
          rw [Real.mul_rpow zero_le_two hε.1.le, ← mul_assoc, mul_comm (ε ^ (-α)), mul_assoc,
            ← Real.rpow_add hε.1, neg_add_eq_sub]
  have htend :
      Filter.Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ((2 : ℝ) ^ s * ε ^ (s - α))) (𝓝[>] 0) (𝓝 0) := by
    have hdiff : 0 < s - α := sub_pos.mpr h_α_lt_s
    have hrpow : Filter.Tendsto (fun ε : ℝ ↦ (2 : ℝ) ^ s * ε ^ (s - α)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero, Real.zero_rpow hdiff.ne'] using
        ((Real.continuousAt_rpow_const 0 (s - α) (Or.inr hdiff.le)).tendsto.mono_left
          nhdsWithin_le_nhds).const_mul ((2 : ℝ) ^ s)
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hrpow
  exact le_antisymm ((Filter.limsup_le_limsup hbound).trans_eq htend.limsup_eq) zero_le

/-- For `s < upperMinkowskiDim A` on nonempty `A` with `Metric.HasFiniteUpperBoxDim A`,
`minkowskiOuterContent s A = ⊤`. -/
theorem minkowskiOuterContent_eq_top_of_lt_upperMinkowskiDim {A : Set X}
    (hA : Metric.HasFiniteUpperBoxDim A) (hne : A.Nonempty) {s : ℝ}
    (hs : s < upperMinkowskiDim A) : minkowskiOuterContent s A = ⊤ := by
  obtain ⟨_, _, hge, _⟩ := minkowskiLogRatio_bdd hA
  have hIoo : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  let α : ℝ := (s + upperMinkowskiDim A) / 2
  have hs_lt_α : s < α := by dsimp [α]; linarith
  have hα_lt_up : α < upperMinkowskiDim A := by dsimp [α]; linarith
  have hfreq : ∃ᶠ ε in 𝓝[>] (0 : ℝ), α < minkowskiLogRatio A ε :=
    Filter.frequently_lt_of_lt_limsup hge.isCoboundedUnder_le hα_lt_up
  have htend_atTop :
      Filter.Tendsto (fun ε : ℝ ↦ (2 : ℝ) ^ s * (1 / ε) ^ (α - s)) (𝓝[>] 0) Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (Real.rpow_pos_of_pos two_pos s) <|
      ((tendsto_rpow_atTop (sub_pos.mpr hs_lt_α)).comp tendsto_inv_nhdsGT_zero).congr
        fun ε ↦ by simp only [Function.comp_apply, one_div]
  refine eq_top_iff.mpr (le_of_forall_lt_imp_le_of_dense fun K hK ↦ ?_)
  lift K to ℝ≥0 using hK.ne_top
  have hfreq_K : ∃ᶠ ε in 𝓝[>] (0 : ℝ), (K : ℝ≥0∞) ≤ minkowskiOuterContentEps s A ε := by
    refine (hfreq.and_eventually ((htend_atTop.eventually_ge_atTop (K : ℝ)).and hIoo)).mono
      fun ε ⟨hε_α, hε_K, hε_Ioo⟩ ↦ ?_
    have hpow_le := rpow_lt_ballCoverNumber_of_lt_ratio hA.totallyBounded hne hε_Ioo.1
      (hε_Ioo.2.trans (by norm_num)) hε_α
    have h1 : (2 : ℝ) ^ s * (1 / ε) ^ (α - s) = (1 / ε) ^ α * (2 * ε) ^ s := by
      have hε_pos := hε_Ioo.1
      have hεs : (1 / ε) ^ (-s) = ε ^ s := by
        rw [one_div, Real.inv_rpow hε_pos.le, Real.rpow_neg hε_pos.le, inv_inv]
      calc (2 : ℝ) ^ s * (1 / ε) ^ (α - s)
        _ = (2 : ℝ) ^ s * ((1 / ε) ^ α * (1 / ε) ^ (-s)) := by
            rw [← Real.rpow_add (one_div_pos.mpr hε_pos), sub_eq_add_neg]
        _ = (1 / ε) ^ α * ((2 : ℝ) ^ s * (1 / ε) ^ (-s)) := by ring
        _ = (1 / ε) ^ α * (2 * ε) ^ s := by rw [hεs, Real.mul_rpow zero_le_two hε_pos.le]
    have hmul := h1.symm ▸ mul_le_mul_of_nonneg_right hpow_le
      (Real.rpow_nonneg (mul_nonneg zero_le_two hε_Ioo.1.le) s)
    rw [minkowskiOuterContentEps_eq_ofReal hA.totallyBounded hε_Ioo.1, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hε_K.trans hmul)
  exact Filter.le_limsup_of_frequently_le hfreq_K (by isBoundedDefault)

/-- `upperMinkowskiDim A = sInf {s : ℝ | minkowskiOuterContent s A = 0}` for nonempty subsets with
`Metric.HasFiniteUpperBoxDim A`. -/
theorem upperMinkowskiDim_eq_sInf_minkowskiOuterContent_eq_zero {A : Set X}
    (hA : Metric.HasFiniteUpperBoxDim A) (hne : A.Nonempty) :
    upperMinkowskiDim A = sInf {s : ℝ | minkowskiOuterContent s A = 0} := by
  have hne_set : {s : ℝ | minkowskiOuterContent s A = 0}.Nonempty :=
    ⟨upperMinkowskiDim A + 1,
      minkowskiOuterContent_eq_zero_of_gt_upperMinkowskiDim hA (lt_add_one _)⟩
  have hbdd : BddBelow {s : ℝ | minkowskiOuterContent s A = 0} := by
    refine ⟨upperMinkowskiDim A, fun s hs ↦ ?_⟩
    by_contra! hlt
    simp [minkowskiOuterContent_eq_top_of_lt_upperMinkowskiDim hA hne hlt] at hs
  refine le_antisymm (le_csInf hne_set fun s hs ↦ ?_)
    (le_of_forall_gt_imp_ge_of_dense fun s hs ↦
      csInf_le hbdd (minkowskiOuterContent_eq_zero_of_gt_upperMinkowskiDim hA hs))
  by_contra! hlt
  simp [minkowskiOuterContent_eq_top_of_lt_upperMinkowskiDim hA hne hlt] at hs

/-- Positive-exponent variant `upperMinkowskiDim A = sInf {s : ℝ | 0 < s ∧ minkowskiOuterContent s
A = 0}`. -/
theorem upperMinkowskiDim_eq_sInf_pos_minkowskiOuterContent_eq_zero {A : Set X}
    (hA : Metric.HasFiniteUpperBoxDim A) (hne : A.Nonempty) :
    upperMinkowskiDim A = sInf {s : ℝ | 0 < s ∧ minkowskiOuterContent s A = 0} := by
  have heq_set : {s : ℝ | 0 < s ∧ minkowskiOuterContent s A = 0} =
      {s : ℝ | minkowskiOuterContent s A = 0} := by
    ext s; refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    by_contra! hs_nonpos; exact minkowskiOuterContent_ne_zero_of_nonpos hne hs_nonpos h
  rw [heq_set]; exact upperMinkowskiDim_eq_sInf_minkowskiOuterContent_eq_zero hA hne

/-- Combined Section 1.2 identity relating upper Minkowski dimension, covering dimension, and the
Minkowski outer content threshold infimum. -/
theorem upperMinkowskiDim_eq_minkowskiCoverDim_and_sInf {A : Set X}
    (hA : Metric.HasFiniteUpperBoxDim A) (hne : A.Nonempty) :
    upperMinkowskiDim A = minkowskiCoverDim A ∧
      minkowskiCoverDim A = sInf {s : ℝ | minkowskiOuterContent s A = 0} := by
  have h1 := (minkowskiCoverDim_eq_upperMinkowskiDim hA hne).symm
  exact ⟨h1, h1.symm.trans (upperMinkowskiDim_eq_sInf_minkowskiOuterContent_eq_zero hA hne)⟩

end GeneralContent

/-- Euclidean specialization of `upperMinkowskiDim_eq_sInf_minkowskiOuterContent_eq_zero`. -/
theorem upperMinkowskiDim_eq_sInf_minkowskiOuterContent_eq_zero_euclidean {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A) (hne : A.Nonempty) :
    upperMinkowskiDim A = sInf {s : ℝ | minkowskiOuterContent s A = 0} :=
  upperMinkowskiDim_eq_sInf_minkowskiOuterContent_eq_zero
    (hasFiniteUpperBoxDim_of_isBounded_euclidean hA) hne

/-- Euclidean specialization of `upperMinkowskiDim_eq_minkowskiCoverDim_and_sInf`. -/
theorem upperMinkowskiDim_eq_minkowskiCoverDim_and_sInf_euclidean {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A) (hne : A.Nonempty) :
    upperMinkowskiDim A = minkowskiCoverDim A ∧
      minkowskiCoverDim A = sInf {s : ℝ | minkowskiOuterContent s A = 0} :=
  upperMinkowskiDim_eq_minkowskiCoverDim_and_sInf
    (hasFiniteUpperBoxDim_of_isBounded_euclidean hA) hne

/-- Failure of countable subadditivity for the `1`-dimensional Minkowski outer content on
`ℚ ∩ [0, 1] ⊆ ℝ`. -/
theorem rat_Icc_zero_one_countable_subadditivity_counterexample :
    let Q : Set ℝ := Set.range ((↑) : ℚ → ℝ) ∩ Set.Icc (0 : ℝ) 1
    Q.Countable ∧ Q = ⋃ x : Q, ({x.1} : Set ℝ) ∧
      (∀ x : ℝ, minkowskiOuterContent 1 ({x} : Set ℝ) = 0) ∧
      (∑' x : Q, minkowskiOuterContent 1 ({x.1} : Set ℝ) = 0) ∧
      1 ≤ minkowskiOuterContent 1 Q ∧
      ∑' x : Q, minkowskiOuterContent 1 ({x.1} : Set ℝ) <
        minkowskiOuterContent 1 (⋃ x : Q, ({x.1} : Set ℝ)) := by
  intro Q
  have hQ_cnt : Q.Countable := (countable_range ((↑) : ℚ → ℝ)).mono inter_subset_left
  have hQ_union : Q = ⋃ x : Q, ({x.1} : Set ℝ) := by ext y; simp
  have hsing : ∀ x : ℝ, minkowskiOuterContent 1 ({x} : Set ℝ) = 0 := fun x ↦ by
    have hbound :
        minkowskiOuterContentEps 1 ({x} : Set ℝ) ≤ᶠ[𝓝[>] 0] fun ε : ℝ ↦ ENNReal.ofReal (2 * ε) := by
      filter_upwards [self_mem_nhdsWithin] with ε _
      rw [minkowskiOuterContentEps_def, Metric.externalCoveringNumber_singleton,
        ENat.toENNReal_one, one_mul, ENNReal.rpow_one]
    have htend : Filter.Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (2 * ε)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_two_mul_nhdsGT_zero
    exact le_antisymm ((Filter.limsup_le_limsup hbound).trans_eq htend.limsup_eq) zero_le
  have htsum : ∑' x : Q, minkowskiOuterContent 1 ({x.1} : Set ℝ) = 0 := by simp [hsing]
  have hQ_ge_one : 1 ≤ minkowskiOuterContent 1 Q := by
    have hQ_tb : TotallyBounded Q := (totallyBounded_Icc (0 : ℝ) 1).subset inter_subset_right
    have hpt : ∀ ε : ℝ, 0 < ε → 1 ≤ minkowskiOuterContentEps 1 Q ε := fun ε hε ↦ by
      have hQ_eq : Q = {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ q : ℚ, (q : ℝ) = x} := by
        ext y; simp [Q, and_comm]
      have hcl : closure {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ q : ℚ, (q : ℝ) = x} = Set.Icc 0 1 := by
        refine Subset.antisymm (closure_minimal (fun _ hx ↦ hx.1) isClosed_Icc) fun x hx ↦ ?_
        rw [Metric.mem_closure_iff]; intro δ hδ
        have hab : max (0 : ℝ) (x - δ / 2) < min 1 (x + δ / 2) := by
          rw [lt_min_iff, max_lt_iff, max_lt_iff]
          exact ⟨⟨zero_lt_one, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
        obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
        refine ⟨(q : ℝ), ⟨⟨(le_max_left 0 _).trans hqa.le, hqb.le.trans (min_le_left 1 _)⟩, q, rfl⟩,
          by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hqb.trans_le (min_le_right _ _)],
            by linarith [(le_max_right 0 (x - δ / 2)).trans_lt hqa]⟩⟩
      have hcov_eq : Metric.externalCoveringNumber (Real.toNNReal ε) Q =
          Metric.externalCoveringNumber (Real.toNNReal ε) (Set.Icc (0 : ℝ) 1) := by
        rw [← externalCoveringNumber_closure_of_pos hQ_tb hε, hQ_eq, hcl]
      obtain ⟨C, hC_card, hC_cov, _⟩ :=
        exists_finset_closedBall_cover_card_eq_ballCoverNumber (totallyBounded_Icc (0 : ℝ) 1) hε
      have hvol_ball : ∀ x : ℝ, volume (Metric.closedBall x ε) = ENNReal.ofReal (2 * ε) :=
        fun x ↦ by rw [Real.closedBall_eq_Icc, Real.volume_Icc]; congr 1; ring
      have hvol_le : (1 : ℝ≥0∞) ≤ (C.card : ℝ≥0∞) * ENNReal.ofReal (2 * ε) := calc
        (1 : ℝ≥0∞) = volume (Set.Icc (0 : ℝ) 1) := by simp [Real.volume_Icc]
        _ ≤ volume (⋃ x ∈ C, Metric.closedBall x ε) := measure_mono hC_cov
        _ ≤ ∑ x ∈ C, volume (Metric.closedBall x ε) := measure_biUnion_finset_le C _
        _ = (C.card : ℝ≥0∞) * ENNReal.ofReal (2 * ε) := by
            simp only [hvol_ball, Finset.sum_const, nsmul_eq_mul]
      rw [minkowskiOuterContentEps_def, ENNReal.rpow_one,
        ← ENat.natCast_toNat (externalCoveringNumber_ne_top_of_totallyBounded hQ_tb hε),
        ENat.toENNReal_coe, hcov_eq, ← ballCoverNumber_def, ← hC_card]
      exact hvol_le
    exact Filter.le_limsup_of_frequently_le
      (Filter.eventually_of_mem self_mem_nhdsWithin hpt).frequently (by isBoundedDefault)
  refine ⟨hQ_cnt, hQ_union, hsing, htsum, hQ_ge_one, ?_⟩
  rw [htsum, ← hQ_union]; exact zero_lt_one.trans_le hQ_ge_one

end OuterContent

/-! ### Comparison with Hausdorff Measure and Dimension -/

section HausdorffComparison

private lemma ediam_closedBall_le_two_mul_ofReal {X : Type*} [PseudoMetricSpace X] (x : X)
    {ε : ℝ} : Metric.ediam (Metric.closedBall x ε) ≤ ENNReal.ofReal (2 * ε) :=
  Metric.ediam_le fun a ha b hb ↦ by
    rw [Metric.mem_closedBall] at ha hb; rw [edist_dist]
    have htri := dist_triangle a x b; rw [dist_comm x b] at htri
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Hausdorff `s`-dimensional measure is bounded above by `s`-dimensional Minkowski outer content
on every totally bounded subset of a metric space (`0 ≤ s`). -/
theorem hausdorffMeasure_le_minkowskiOuterContent {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {s : ℝ} (hs : 0 ≤ s) {A : Set X} (hA : TotallyBounded A) :
    μH[s] A ≤ minkowskiOuterContent s A := by
  classical
  let cover : ℝ → Finset X := fun ε ↦
    if hε : 0 < ε then (exists_finset_closedBall_cover_card_eq_ballCoverNumber hA hε).choose else ∅
  let ι : ℝ → Type _ := fun ε ↦ {x : X // x ∈ cover ε}
  let t : ∀ ε : ℝ, ι ε → Set X := fun ε i ↦ Metric.closedBall i.1 ε
  let r : ℝ → ℝ≥0∞ := fun ε ↦ ENNReal.ofReal (2 * ε)
  have hr_tendsto : Filter.Tendsto r (𝓝[>] 0) (𝓝 0) := by
    simpa only [r, Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_two_mul_nhdsGT_zero
  have ht_diam : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i : ι ε, Metric.ediam (t ε i) ≤ r ε :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun _ _ i ↦ ediam_closedBall_le_two_mul_ofReal i.1
  have hst : ∀ᶠ ε in 𝓝[>] (0 : ℝ), A ⊆ ⋃ i : ι ε, t ε i := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) z hz
    obtain ⟨x, hxC, hzx⟩ := Set.mem_iUnion₂.mp
      ((exists_finset_closedBall_cover_card_eq_ballCoverNumber hA hε).choose_spec.2.1 hz)
    exact Set.mem_iUnion.mpr ⟨⟨x, by simpa [cover, hε] using hxC⟩, hzx⟩
  have hmeas_le := Measure.hausdorffMeasure_le_liminf_sum s A r hr_tendsto t ht_diam hst
  have hsum_le : (fun ε : ℝ ↦ ∑ i : ι ε, Metric.ediam (t ε i) ^ s) ≤ᶠ[𝓝[>] 0]
      minkowskiOuterContentEps s A := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hcard : (cover ε).card = ballCoverNumber A ε := by
      simpa [cover, hε] using
        (exists_finset_closedBall_cover_card_eq_ballCoverNumber hA hε).choose_spec.1
    calc ∑ i : ι ε, Metric.ediam (t ε i) ^ s
      _ ≤ ∑ _i : ι ε, r ε ^ s :=
          Finset.sum_le_sum fun i _ ↦
            ENNReal.rpow_le_rpow (ediam_closedBall_le_two_mul_ofReal i.1) hs
      _ = ((cover ε).card : ℝ≥0∞) * ENNReal.ofReal (2 * ε) ^ s := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ = minkowskiOuterContentEps s A ε := by
          rw [minkowskiOuterContentEps_def,
            ← ENat.natCast_toNat (externalCoveringNumber_ne_top_of_totallyBounded hA hε),
            ENat.toENNReal_coe, ← ballCoverNumber_def, ← hcard]
  exact hmeas_le.trans ((Filter.liminf_le_liminf hsum_le).trans Filter.liminf_le_limsup)

/-- For `A` in a metric space with `Metric.HasFiniteUpperBoxDim A`, `dimH A ≤ ENNReal.ofReal
(upperMinkowskiDim A)`. -/
theorem dimH_le_upperMinkowskiDim {X : Type*} [MetricSpace X] {A : Set X}
    (hA : Metric.HasFiniteUpperBoxDim A) : dimH A ≤ ENNReal.ofReal (upperMinkowskiDim A) := by
  borelize X
  rw [dimH_eq_iInf]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let s : ℝ≥0 := Real.toNNReal (upperMinkowskiDim A) + ε
  have h0_up : 0 ≤ upperMinkowskiDim A := upperMinkowskiDim_nonneg hA
  have hup_lt : upperMinkowskiDim A < (s : ℝ) := by
    rw [NNReal.coe_add, Real.coe_toNNReal _ h0_up]
    exact lt_add_of_pos_right _ (NNReal.coe_pos.mpr hε)
  have hH0 : μH[(s : ℝ)] A = 0 :=
    le_antisymm
      ((hausdorffMeasure_le_minkowskiOuterContent s.coe_nonneg hA.totallyBounded).trans_eq
        (minkowskiOuterContent_eq_zero_of_gt_upperMinkowskiDim hA hup_lt))
      zero_le
  refine (iInf₂_le s hH0).trans_eq ?_
  rw [ENNReal.coe_add, ENNReal.ofReal_eq_coe_nnreal h0_up]
  congr 1; exact congrArg ENNReal.ofNNReal (NNReal.coe_inj.mp (Real.coe_toNNReal _ h0_up))

/-- Finiteness of Hausdorff dimension for sets with `Metric.HasFiniteUpperBoxDim`. -/
theorem dimH_lt_top_of_hasFiniteUpperBoxDim {X : Type*} [MetricSpace X] {A : Set X}
    (hA : Metric.HasFiniteUpperBoxDim A) : dimH A < ⊤ :=
  (dimH_le_upperMinkowskiDim hA).trans_lt ENNReal.ofReal_lt_top

/-- Real-valued Hausdorff-dimension upper bound `(dimH A).toReal ≤ upperMinkowskiDim A`. -/
theorem toReal_dimH_le_upperMinkowskiDim {X : Type*} [MetricSpace X] {A : Set X}
    (hA : Metric.HasFiniteUpperBoxDim A) : (dimH A).toReal ≤ upperMinkowskiDim A :=
  ENNReal.toReal_le_of_le_ofReal (upperMinkowskiDim_nonneg hA) (dimH_le_upperMinkowskiDim hA)

/-- For bounded `A ⊆ EuclideanSpace ℝ (Fin n)`, `dimH A ≤ ENNReal.ofReal (upperMinkowskiDim A)`.
-/
theorem dimH_le_upperMinkowskiDim_euclidean {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : Bornology.IsBounded A) : dimH A ≤ ENNReal.ofReal (upperMinkowskiDim A) :=
  dimH_le_upperMinkowskiDim (hasFiniteUpperBoxDim_of_isBounded_euclidean hA)

/-- For bounded `A ⊆ EuclideanSpace ℝ (Fin n)`, `dimH A < ⊤`. -/
theorem dimH_lt_top_of_isBounded_euclidean {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : Bornology.IsBounded A) : dimH A < ⊤ :=
  dimH_lt_top_of_hasFiniteUpperBoxDim (hasFiniteUpperBoxDim_of_isBounded_euclidean hA)

/-- Real-valued Hausdorff-dimension upper bound `(dimH A).toReal ≤ upperMinkowskiDim A` for
bounded subsets of `EuclideanSpace ℝ (Fin n)`. -/
theorem toReal_dimH_le_upperMinkowskiDim_euclidean {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : Bornology.IsBounded A) : (dimH A).toReal ≤ upperMinkowskiDim A :=
  toReal_dimH_le_upperMinkowskiDim (hasFiniteUpperBoxDim_of_isBounded_euclidean hA)

/-- For bounded `A ⊆ ℝ`, `dimH A ≤ ENNReal.ofReal (upperMinkowskiDim A)`. -/
theorem dimH_le_upperMinkowskiDim_real {A : Set ℝ} (hA : Bornology.IsBounded A) :
    dimH A ≤ ENNReal.ofReal (upperMinkowskiDim A) :=
  dimH_le_upperMinkowskiDim (hasFiniteUpperBoxDim_and_upperBoxDim_le_real hA).1

end HausdorffComparison

end Papers.arxiv_2102_13050

end
