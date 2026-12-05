module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Javani, Marwen Zorgui, Zhiying
   Wang, "Age of Information for Multiple-Source Multiple-Server Networks", arXiv:2106.07247
   (v1), https://arxiv.org/abs/2106.07247. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import «Papers».arxiv_2106_07247.HomogeneousMultiSource
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Closed-Form Two-Server Multi-Source Age of Information and Optimal Rate Allocation

This module formalizes the closed-form average Age of Information for an `m`-source, `2`-server
homogeneous preemptive LCFS network and the square-root-weighted optimal arrival-rate allocation
from Section III-B of Alireza Javani, Marwen Zorgui, and Zhiying Wang, *Age of Information for
Multiple-Source Multiple-Server Networks* (`arXiv:2106.07247v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_07247.homoMultiTwoServerAoI`,
  `Papers.arxiv_2106_07247.homoMultiTwoServerV`,
  `Papers.arxiv_2106_07247.homoMulti_two_servers_aoi_eq`,
  `Papers.arxiv_2106_07247.homoMulti_two_servers_trajectory_aoi_eq`, and
  `Papers.arxiv_2106_07247.homoMultiAoI_two_eq_homoMultiTwoServerAoI`: closed-form correlation
  vector, forward SHS trajectory convergence, and average Age of Information
  `\Delta_i = \frac{1}{2(\lambda + \mu)} + \frac{\lambda + \mu}{2\mu\lambda^{(i)}}` for `n = 2`
  homogeneous servers.
* `Papers.arxiv_2106_07247.homoMulti_two_servers_aoi_source_eq` and
  `Papers.arxiv_2106_07247.sum_weight_mul_shsAverageAoI_two_servers`: specialization of the
  `n = 2` SHS solution to source `i` of `mkHomogeneousNetwork m 2 lam μ` with arrival rate
  `lam i` and competing arrival rate `otherSourceArrivalRate lam i`, connecting per-source
  `shsAverageAoI` directly to `homoMultiWeightedAoI`.
* `Papers.arxiv_2106_07247.homoMultiWeightedAoI`,
  `Papers.arxiv_2106_07247.homoMultiSupportWeightedAoI`,
  `Papers.arxiv_2106_07247.homoMultiOptimalRate`,
  `Papers.arxiv_2106_07247.homoMultiWeightedAoI_sub_optimal_eq_sum_sq`,
  `Papers.arxiv_2106_07247.homoMultiWeightedAoI_ge_optimal`,
  `Papers.arxiv_2106_07247.homoMultiWeightedAoI_eq_optimal_iff`,
  `Papers.arxiv_2106_07247.homoMultiSupportWeightedAoI_ge_optimal`,
  `Papers.arxiv_2106_07247.homoMultiSupportWeightedAoI_eq_optimal_iff`, and
  `Papers.arxiv_2106_07247.homoMultiOptimalRate_const`: optimal square-root-weighted arrival-rate
  allocation `{\lambda^{(i)}}^* = \frac{\lambda \sqrt{w_i}}{\sum_{j=1}^m \sqrt{w_j}}` minimizing
  the weighted sum of two-server average AoIs for `w_i \ge 0` (not all zero) and `w_i > 0` subject
  to `\sum_{i=1}^m \lambda^{(i)} = \lambda`.

## Source correspondence

* Section III-B, Corollary 1 (`\label{prop:all_2_servers}`, Equation (42) `\label{all_2_servers}`,
  lines 802-857): `homoMultiTwoServerAoI`, `homoMultiTwoServerV`,
  `homoMulti_two_servers_aoi_eq`, `isYatesSolution_homoMultiTwoServerV`,
  `shsAverageAoI_homoMultiTwoServerV`, `homoMulti_two_servers_trajectory_aoi_eq`,
  `homoMultiAoI_two_eq_homoMultiTwoServerAoI`, `homoMulti_two_servers_aoi_source_eq`,
  `homoMultiAoI_two_source_eq`.
* Section III-B, Theorem 3 (`\label{convex}`, Equations (43)-(44) `\label{deri}`, lines 929-949):
  `homoMultiWeightedAoI`, `homoMultiSupportWeightedAoI`,
  `sum_weight_mul_shsAverageAoI_two_servers`, `homoMultiOptimalRate`,
  `homoMultiOptimalRate_nonneg`, `homoMultiOptimalRate_pos_of_pos`, `homoMultiOptimalRate_pos`,
  `sum_homoMultiOptimalRate_of_exists_pos`, `sum_homoMultiOptimalRate`,
  `homoMultiWeightedAoI_sub_optimal_eq_sum_sq`, `homoMultiWeightedAoI_ge_optimal`,
  `homoMultiWeightedAoI_eq_optimal_iff`, `homoMultiSupportWeightedAoI_sub_optimal_eq`,
  `homoMultiSupportWeightedAoI_ge_optimal`, `homoMultiSupportWeightedAoI_eq_optimal_iff`,
  `homoMultiOptimalRate_const`, `homoMulti_two_servers_optimal_network_aoi`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open Finset

namespace Papers.arxiv_2106_07247

/-! ### Closed-Form Multi-Source Average AoI for Two Homogeneous Servers -/

/-- Closed-form average AoI `\Delta_i = \frac{1}{2(\lambda + \mu)} +
\frac{\lambda + \mu}{2\mu\lambda^{(i)}}` for source `i` in an `m`-source, `2`-server homogeneous
network with total arrival rate `\lambda = \lambda^{(i)} + \overline{\lambda^{(i)}}` and service
rate `\mu`. -/
noncomputable def homoMultiTwoServerAoI (lam μ lam_i : ℝ) : ℝ :=
  1 / (2 * (lam + μ)) + (lam + μ) / (2 * μ * lam_i)

@[simp]
theorem homoMultiTwoServerAoI_def (lam μ lam_i : ℝ) :
    homoMultiTwoServerAoI lam μ lam_i =
      1 / (2 * (lam + μ)) + (lam + μ) / (2 * μ * lam_i) := by
  unfold homoMultiTwoServerAoI; rfl

/-- Closed-form steady-state age vector `(v_0, v_1, v_2)` for an `m`-source, `2`-server
homogeneous network with source arrival rate `\lambda^{(i)}`, complementary arrival rate
`\overline{\lambda^{(i)}}`, and service rate `\mu`. -/
noncomputable def homoMultiTwoServerV (lam_i lamBar μ : ℝ) : Fin 3 → ℝ :=
  let lam := lam_i + lamBar
  let v1 := (μ * (lam + μ) + lamBar * (μ + lamBar)) / (2 * lam_i * μ * (lam + μ))
  let v2 := v1 + (μ + lamBar) / (μ * (lam + μ))
  ![homoMultiTwoServerAoI lam μ lam_i, v1, v2]

@[simp]
theorem homoMultiTwoServerV_zero (lam_i lamBar μ : ℝ) :
    homoMultiTwoServerV lam_i lamBar μ 0 = homoMultiTwoServerAoI (lam_i + lamBar) μ lam_i := by
  unfold homoMultiTwoServerV; rfl

private theorem isHomoMultiSHSSolution_two_iff (lam_i lamBar μ : ℝ) (v : Fin 3 → ℝ) :
    IsHomoMultiSHSSolution 2 lam_i lamBar μ v ↔
      ((2 : ℝ) * μ * v 0 = 1 + μ * (v 1 + v 2)) ∧
      ((lamBar + (2 : ℝ) * lam_i) * v 1 = 1 + lamBar * v 2) ∧
      ((lam_i + (2 : ℝ) * lamBar + μ) * v 2 =
        1 + (lam_i + μ) * v 1 + (2 : ℝ) * lamBar * v 0) := by
  rw [isHomoMultiSHSSolution_iff_reduced (by decide : 1 ≤ 2) lam_i lamBar μ v, Fin.sum_univ_two]
  have he1 : homoMultiVExt v 1 = v 1 := homoMultiVExt_of_le v (by decide)
  have he2 : homoMultiVExt v 2 = v 2 := homoMultiVExt_of_le v (by decide)
  have he3 : homoMultiVExt v 3 = v 0 := homoMultiVExt_succ_self v
  rw [he1, he2]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    have h2 := h 2 le_rfl le_rfl
    rw [show Ico 1 2 = {1} by decide, sum_singleton] at h2
    change (((2 + 1 - 2 : ℕ) : ℝ) * lam_i + (2 : ℝ) * lamBar + ((2 - 1 : ℕ) : ℝ) * μ) *
        homoMultiVExt v 2 =
      1 + ((2 + 1 - 2 : ℕ) : ℝ) * lam_i * homoMultiVExt v 1 +
        (2 : ℝ) * lamBar * homoMultiVExt v 3 + μ * homoMultiVExt v 1 at h2
    rw [he1, he2, he3] at h2; push_cast at h2; linarith
  · intro h2 i hi2 hin
    obtain rfl : i = 2 := by omega
    rw [show Ico 1 2 = {1} by decide, sum_singleton]
    change (((2 + 1 - 2 : ℕ) : ℝ) * lam_i + (2 : ℝ) * lamBar + ((2 - 1 : ℕ) : ℝ) * μ) *
        homoMultiVExt v 2 =
      1 + ((2 + 1 - 2 : ℕ) : ℝ) * lam_i * homoMultiVExt v 1 +
        (2 : ℝ) * lamBar * homoMultiVExt v 3 + μ * homoMultiVExt v 1
    rw [he1, he2, he3]; push_cast; linarith

/-- For `n = 2` servers and `m` sources with total arrival rate `\lambda = \lambda^{(i)} +
\overline{\lambda^{(i)}}`, `\lambda^{(i)} > 0`, `\overline{\lambda^{(i)}} \ge 0`, and `\mu > 0`,
`homoMultiTwoServerV lam_i lamBar μ` is the unique solution to the `n = 2` multi-source SHS system,
all three coordinates `v_0, v_1, v_2` are strictly positive, and the average AoI is
`\Delta_i = v_0 = \frac{1}{2(\lambda + \mu)} + \frac{\lambda + \mu}{2\mu\lambda^{(i)}}`. -/
theorem homoMulti_two_servers_aoi_eq {lam_i lamBar μ : ℝ}
    (hlam_i : 0 < lam_i) (hBar : 0 ≤ lamBar) (hμ : 0 < μ) :
    IsHomoMultiSHSSolution 2 lam_i lamBar μ (homoMultiTwoServerV lam_i lamBar μ) ∧
    (∀ v' : Fin 3 → ℝ, IsHomoMultiSHSSolution 2 lam_i lamBar μ v' →
      v' = homoMultiTwoServerV lam_i lamBar μ) ∧
    (∀ k : Fin 3, 0 < homoMultiTwoServerV lam_i lamBar μ k) ∧
    homoMultiTwoServerV lam_i lamBar μ 0 = homoMultiTwoServerAoI (lam_i + lamBar) μ lam_i := by
  let v := homoMultiTwoServerV lam_i lamBar μ
  have hlam : 0 < lam_i + lamBar := by linarith
  have hlamμ : 0 < lam_i + lamBar + μ := by linarith
  have hv0_eq : v 0 = homoMultiTwoServerAoI (lam_i + lamBar) μ lam_i := rfl
  have hv1_eq : v 1 = (μ * (lam_i + lamBar + μ) + lamBar * (μ + lamBar)) /
      (2 * lam_i * μ * (lam_i + lamBar + μ)) := rfl
  have hv2_eq : v 2 = v 1 + (μ + lamBar) / (μ * (lam_i + lamBar + μ)) := rfl
  have hsol : IsHomoMultiSHSSolution 2 lam_i lamBar μ v := by
    rw [isHomoMultiSHSSolution_two_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [hv0_eq, hv2_eq, hv1_eq, homoMultiTwoServerAoI]; field_simp; ring
    · rw [hv2_eq, hv1_eq]; field_simp; ring
    · rw [hv0_eq, hv2_eq, hv1_eq, homoMultiTwoServerAoI]; field_simp; ring
  refine ⟨hsol, ?_, ?_, hv0_eq⟩
  · intro v' hv'
    rcases (isHomoMultiSHSSolution_two_iff lam_i lamBar μ v').mp hv' with ⟨h0', h1', h2'⟩
    rcases (isHomoMultiSHSSolution_two_iff lam_i lamBar μ v).mp hsol with ⟨h0, h1, h2⟩
    have hd0 : 2 * (v' 0 - v 0) = (v' 1 - v 1) + (v' 2 - v 2) :=
      mul_left_cancel₀ hμ.ne' (by linarith)
    have hd1 : (lamBar + 2 * lam_i) * (v' 1 - v 1) = lamBar * (v' 2 - v 2) := by linarith
    have hd2 : (lam_i + 2 * lamBar + μ) * (v' 2 - v 2) =
        (lam_i + μ) * (v' 1 - v 1) + 2 * lamBar * (v' 0 - v 0) := by linarith
    have hdiff12 : (lam_i + lamBar + μ) * ((v' 2 - v 2) - (v' 1 - v 1)) = 0 := by
      linear_combination hd2 + lamBar * hd0
    have hd21 : (v' 2 - v 2) - (v' 1 - v 1) = 0 := (mul_eq_zero.mp hdiff12).resolve_left hlamμ.ne'
    have h2lam : 2 * lam_i * (v' 1 - v 1) = 0 := by linear_combination hd1 + lamBar * hd21
    have hd1_zero : v' 1 - v 1 = 0 := (mul_eq_zero.mp h2lam).resolve_left (by positivity)
    ext k; fin_cases k <;> (dsimp [v]; linarith)
  · intro k
    have hv1_pos : 0 < v 1 := by rw [hv1_eq]; positivity
    fin_cases k
    · change 0 < v 0; rw [hv0_eq, homoMultiTwoServerAoI]; positivity
    · exact hv1_pos
    · change 0 < v 2; rw [hv2_eq]
      linarith [show 0 < (μ + lamBar) / (μ * (lam_i + lamBar + μ)) by positivity]

/-- The explicit vector `homoMultiTwoServerV` is a non-negative Yates solution on
`homoMultiSHS 2 lam_i lamBar μ` whenever `\lambda^{(i)} > 0`, `\overline{\lambda^{(i)}} \ge 0`, and
`\mu > 0`. -/
theorem isYatesSolution_homoMultiTwoServerV {lam_i lamBar μ : ℝ}
    (hlam_i : 0 < lam_i) (hBar : 0 ≤ lamBar) (hμ : 0 < μ) :
    (homoMultiSHS 2 lam_i lamBar μ).IsYatesSolution
      (fun _ : Unit ↦ 1) (fun _ ↦ homoMultiTwoServerV lam_i lamBar μ) := by
  obtain ⟨hsol, _, hpos, _⟩ := homoMulti_two_servers_aoi_eq hlam_i hBar hμ
  rw [SHS.isYatesSolution_def, isYatesBalance_homoMultiSHS_iff]
  exact ⟨fun _ k ↦ (hpos k).le, hsol⟩

/-- Yates's `shsAverageAoI` for `homoMultiTwoServerV lam_i lamBar μ` equals
`homoMultiTwoServerAoI (lam_i + lamBar) μ lam_i`. -/
theorem shsAverageAoI_homoMultiTwoServerV (lam_i lamBar μ : ℝ) :
    shsAverageAoI (fun _ : Unit ↦ homoMultiTwoServerV lam_i lamBar μ) =
      homoMultiTwoServerAoI (lam_i + lamBar) μ lam_i := by
  rw [shsAverageAoI_unit, homoMultiTwoServerV_zero]

/-- Forward moment-trajectory convergence and average Age of Information for the two-server
homogeneous multi-source SHS `homoMultiSHS 2 lam_i lamBar μ` whenever `\lambda^{(i)} > 0`,
`\overline{\lambda^{(i)}} \ge 0`, and `\mu > 0`. -/
theorem homoMulti_two_servers_trajectory_aoi_eq {lam_i lamBar μ : ℝ}
    (hlam_i : 0 < lam_i) (hBar : 0 ≤ lamBar) (hμ : 0 < μ)
    {π : ℝ → Unit → ℝ} {v : ℝ → Unit → Fin 3 → ℝ}
    (hODE : (homoMultiSHS 2 lam_i lamBar μ).IsSHSMomentODE π v)
    (hπ_lim : ∀ q, Filter.Tendsto (fun t ↦ π t q) Filter.atTop (nhds 1)) :
    (∀ k : Fin 3, Filter.Tendsto (fun t ↦ v t () k) Filter.atTop
      (nhds (homoMultiTwoServerV lam_i lamBar μ k))) ∧
    HasEnsembleAverageAoI (fun t ↦ v t () 0) (homoMultiTwoServerAoI (lam_i + lamBar) μ lam_i) ∧
    HasTimeAverageAoI (fun t ↦ v t () 0) (homoMultiTwoServerAoI (lam_i + lamBar) μ lam_i) := by
  obtain ⟨_, _, hv_lim, hens, htime⟩ := (homoMultiSHS 2 lam_i lamBar μ).yates_shs_average_aoi
    (homoMultiSHS_rate_nonneg 2 hlam_i.le hBar hμ.le)
    (homoMultiSHS_A_nonneg 2 lam_i lamBar μ)
    (homoMultiSHS_b_mul_one_pos 2 lam_i lamBar μ)
    (isStationaryDist_homoMultiSHS 2 lam_i lamBar μ)
    (isYatesSolution_homoMultiTwoServerV hlam_i hBar hμ) hODE hπ_lim
  simp only [Fintype.sum_unique, shsAverageAoI_homoMultiTwoServerV] at hens htime
  exact ⟨fun k ↦ hv_lim () k, hens, htime⟩

/-- When `\overline{\lambda^{(i)}} > 0`, the general recursive AoI `homoMultiAoI 2 lam_i lamBar μ`
coincides with the closed-form two-server formula `homoMultiTwoServerAoI`. -/
theorem homoMultiAoI_two_eq_homoMultiTwoServerAoI {lam_i lamBar μ : ℝ}
    (hlam_i : 0 < lam_i) (hBar : 0 < lamBar) (hμ : 0 < μ) :
    homoMultiAoI 2 lam_i lamBar μ = homoMultiTwoServerAoI (lam_i + lamBar) μ lam_i := by
  have h2 := homoMulti_two_servers_aoi_eq hlam_i hBar.le hμ
  have heq := eq_homoMultiV_of_isHomoMultiSHSSolution (by decide : 1 ≤ 2) hlam_i hBar hμ h2.1
  rw [homoMultiAoI_def, ← heq, h2.2.2.2]

/-- Source-`i` specialization of the two-server multi-source AoI formula on an `m`-source,
`2`-server homogeneous network `mkHomogeneousNetwork m 2 lam μ`: for any positive arrival-rate
profile `lam : Fin m → ℝ` and service rate `\mu > 0`, the source-`i` SHS
`homoMultiSHS 2 (lam i) (otherSourceArrivalRate lam i) μ` has unique Yates balance solution
`homoMultiTwoServerV (lam i) (otherSourceArrivalRate lam i) μ` and monitor average AoI
`homoMultiTwoServerAoI (multiSourceTotalRate lam) μ (lam i)`. -/
theorem homoMulti_two_servers_aoi_source_eq {m : ℕ} {lam : Fin m → ℝ} {μ : ℝ}
    (hlam : ∀ k : Fin m, 0 < lam k) (hμ : 0 < μ) (i : Fin m) :
    let net := mkHomogeneousNetwork m 2 lam μ
    net.IsHomogeneous ∧
    net.IsPositiveRates ∧
    (homoMultiSHS 2 (net.arrivalRate i 0) (otherSourceArrivalRate lam i)
        (net.serviceRate 0)).IsStationaryDist (fun _ : Unit ↦ 1) ∧
    (homoMultiSHS 2 (net.arrivalRate i 0) (otherSourceArrivalRate lam i)
        (net.serviceRate 0)).IsYatesSolution
      (fun _ : Unit ↦ 1)
      (fun _ ↦ homoMultiTwoServerV (lam i) (otherSourceArrivalRate lam i) μ) ∧
    (∀ v' : Fin 3 → ℝ,
      (homoMultiSHS 2 (net.arrivalRate i 0) (otherSourceArrivalRate lam i)
          (net.serviceRate 0)).IsYatesBalance (fun _ : Unit ↦ 1) (fun _ ↦ v') →
        v' = homoMultiTwoServerV (lam i) (otherSourceArrivalRate lam i) μ) ∧
    shsAverageAoI
        (fun _ : Unit ↦ homoMultiTwoServerV (lam i) (otherSourceArrivalRate lam i) μ) =
      homoMultiTwoServerAoI (multiSourceTotalRate lam) μ (lam i) := by
  dsimp only
  have hBar_nn : 0 ≤ otherSourceArrivalRate lam i :=
    otherSourceArrivalRate_nonneg (fun k ↦ (hlam k).le) i
  have h2 := homoMulti_two_servers_aoi_eq (hlam i) hBar_nn hμ
  have hsum_eq : lam i + otherSourceArrivalRate lam i = multiSourceTotalRate lam := by
    rw [← multiSourceOtherRate_eq_otherSourceArrivalRate, add_multiSourceOtherRate]
  simp only [mkHomogeneousNetwork_arrivalRate, mkHomogeneousNetwork_serviceRate]
  refine ⟨isHomogeneous_mkHomogeneousNetwork m 2 lam μ,
    isPositiveRates_mkHomogeneousNetwork hlam hμ,
    isStationaryDist_homoMultiSHS 2 (lam i) (otherSourceArrivalRate lam i) μ,
    isYatesSolution_homoMultiTwoServerV (hlam i) hBar_nn hμ,
    fun v' hv' ↦ h2.2.1 v' ((isYatesBalance_homoMultiSHS_iff _ _ _ _ _).mp hv'), ?_⟩
  rw [shsAverageAoI_homoMultiTwoServerV, hsum_eq]

/-- For `m \ge 2` sources with positive arrival rates, the general recursive AoI
`homoMultiAoI 2 (lam i) (otherSourceArrivalRate lam i) μ` for source `i` equals
`homoMultiTwoServerAoI (multiSourceTotalRate lam) μ (lam i)`. -/
theorem homoMultiAoI_two_source_eq {m : ℕ} (hm : 2 ≤ m) {lam : Fin m → ℝ} {μ : ℝ}
    (hlam : ∀ k : Fin m, 0 < lam k) (hμ : 0 < μ) (i : Fin m) :
    homoMultiAoI 2 (lam i) (otherSourceArrivalRate lam i) μ =
      homoMultiTwoServerAoI (multiSourceTotalRate lam) μ (lam i) := by
  rw [homoMultiAoI_two_eq_homoMultiTwoServerAoI (hlam i) (otherSourceArrivalRate_pos hm hlam i) hμ,
    ← multiSourceOtherRate_eq_otherSourceArrivalRate, add_multiSourceOtherRate]

/-! ### Optimal Weighted Arrival-Rate Allocation for Two Servers -/

/-- Weighted sum of average AoIs `\sum_{i=1}^m w_i \Delta_i(r_i)` across `m` sources in a
`2`-server homogeneous network with total arrival rate `\lambda`, service rate `\mu`, weights
`w : Fin m → ℝ`, and per-source arrival-rate allocation `r : Fin m → ℝ`. -/
noncomputable def homoMultiWeightedAoI (m : ℕ) (lam μ : ℝ) (w : Fin m → ℝ) (r : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, w i * homoMultiTwoServerAoI lam μ (r i)

@[simp]
theorem homoMultiWeightedAoI_def (m : ℕ) (lam μ : ℝ) (w : Fin m → ℝ) (r : Fin m → ℝ) :
    homoMultiWeightedAoI m lam μ w r =
      ∑ i : Fin m, w i * homoMultiTwoServerAoI lam μ (r i) := by
  unfold homoMultiWeightedAoI; rfl

/-- The weighted sum of per-source `shsAverageAoI` values across all `m` sources of a `2`-server
homogeneous network with arrival rates `r : Fin m → ℝ` equals
`homoMultiWeightedAoI m (multiSourceTotalRate r) μ w r`. -/
theorem sum_weight_mul_shsAverageAoI_two_servers {m : ℕ}
    (r : Fin m → ℝ) (μ : ℝ) (w : Fin m → ℝ) :
    (∑ i : Fin m,
        w i * shsAverageAoI
          (fun _ : Unit ↦ homoMultiTwoServerV (r i) (otherSourceArrivalRate r i) μ)) =
      homoMultiWeightedAoI m (multiSourceTotalRate r) μ w r := by
  rw [homoMultiWeightedAoI_def]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [shsAverageAoI_homoMultiTwoServerV, ← multiSourceOtherRate_eq_otherSourceArrivalRate,
    add_multiSourceOtherRate]

/-- Optimal per-source arrival-rate allocation
`{\lambda^{(i)}}^* = \frac{\lambda \sqrt{w_i}}{\sum_{j=1}^m \sqrt{w_j}}` minimizing the weighted
sum of two-server average AoIs under the sum-rate constraint
`\sum_{i=1}^m \lambda^{(i)} = \lambda`. -/
noncomputable def homoMultiOptimalRate (m : ℕ) (lam : ℝ) (w : Fin m → ℝ) (i : Fin m) : ℝ :=
  lam * Real.sqrt (w i) / ∑ j : Fin m, Real.sqrt (w j)

@[simp]
theorem homoMultiOptimalRate_def (m : ℕ) (lam : ℝ) (w : Fin m → ℝ) (i : Fin m) :
    homoMultiOptimalRate m lam w i =
      lam * Real.sqrt (w i) / ∑ j : Fin m, Real.sqrt (w j) := by
  unfold homoMultiOptimalRate; rfl

private theorem sum_sqrt_pos_of_exists_pos {m : ℕ} {w : Fin m → ℝ}
    (hw_pos : ∃ j : Fin m, 0 < w j) : 0 < ∑ j : Fin m, Real.sqrt (w j) := by
  rcases hw_pos with ⟨j₀, hj₀⟩
  exact lt_of_lt_of_le (Real.sqrt_pos.mpr hj₀)
    (single_le_sum (fun j _ ↦ Real.sqrt_nonneg (w j)) (mem_univ j₀))

private theorem sum_sqrt_pos {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ}
    (hw : ∀ i : Fin m, 0 < w i) : 0 < ∑ j : Fin m, Real.sqrt (w j) :=
  sum_sqrt_pos_of_exists_pos ⟨⟨0, by omega⟩, hw _⟩

/-- Every coordinate of `homoMultiOptimalRate m lam w` is non-negative when `\lambda \ge 0`. -/
theorem homoMultiOptimalRate_nonneg {m : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (w : Fin m → ℝ) (i : Fin m) :
    0 ≤ homoMultiOptimalRate m lam w i :=
  div_nonneg (mul_nonneg hlam (Real.sqrt_nonneg (w i)))
    (sum_nonneg fun j _ ↦ Real.sqrt_nonneg (w j))

/-- Coordinate `i` of `homoMultiOptimalRate m lam w` is strictly positive whenever `\lambda > 0`
and `w_i > 0`. -/
theorem homoMultiOptimalRate_pos_of_pos {m : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {w : Fin m → ℝ} {i : Fin m} (hwi : 0 < w i) :
    0 < homoMultiOptimalRate m lam w i :=
  div_pos (mul_pos hlam (Real.sqrt_pos.mpr hwi)) (sum_sqrt_pos_of_exists_pos ⟨i, hwi⟩)

/-- Every coordinate of `homoMultiOptimalRate m lam w` is strictly positive when `\lambda > 0` and
`w_i > 0` for all `i`. -/
theorem homoMultiOptimalRate_pos {m : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {w : Fin m → ℝ} (hw : ∀ i : Fin m, 0 < w i) (i : Fin m) :
    0 < homoMultiOptimalRate m lam w i :=
  homoMultiOptimalRate_pos_of_pos hlam (hw i)

/-- For any weight vector `w` with at least one strictly positive coordinate `w_j > 0`, the optimal
arrival rates sum to `\lambda`: `\sum_{i=1}^m {\lambda^{(i)}}^* = \lambda`. -/
theorem sum_homoMultiOptimalRate_of_exists_pos {m : ℕ} (lam : ℝ)
    {w : Fin m → ℝ} (hw_pos : ∃ j : Fin m, 0 < w j) :
    (∑ i : Fin m, homoMultiOptimalRate m lam w i) = lam := by
  unfold homoMultiOptimalRate
  rw [← sum_div, ← mul_sum]
  exact mul_div_cancel_right₀ lam (sum_sqrt_pos_of_exists_pos hw_pos).ne'

/-- The optimal arrival rates sum to the total arrival rate `\lambda`:
`\sum_{i=1}^m {\lambda^{(i)}}^* = \lambda`. -/
theorem sum_homoMultiOptimalRate {m : ℕ} (hm : 1 ≤ m) (lam : ℝ)
    {w : Fin m → ℝ} (hw : ∀ i : Fin m, 0 < w i) :
    (∑ i : Fin m, homoMultiOptimalRate m lam w i) = lam :=
  sum_homoMultiOptimalRate_of_exists_pos lam ⟨⟨0, by omega⟩, hw _⟩

/-- Exact Lagrange-multiplier sum-of-squares decomposition for the weighted two-server AoI
objective: for any positive rate vector `r` with `\sum_i r_i = \lambda`,
`\sum_i w_i \Delta_i(r_i) - \sum_i w_i \Delta_i(r_i^*) =
\frac{\lambda + \mu}{2\mu} \frac{(\sum_j \sqrt{w_j})^2}{\lambda^2}
\sum_i \frac{(r_i - r_i^*)^2}{r_i}`. -/
theorem homoMultiWeightedAoI_sub_optimal_eq_sum_sq {m : ℕ} (hm : 1 ≤ m)
    {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) {w : Fin m → ℝ} (hw : ∀ i : Fin m, 0 < w i)
    {r : Fin m → ℝ} (hr : ∀ i : Fin m, 0 < r i) (hsum : (∑ i : Fin m, r i) = lam) :
    homoMultiWeightedAoI m lam μ w r -
        homoMultiWeightedAoI m lam μ w (homoMultiOptimalRate m lam w) =
      ((lam + μ) / (2 * μ)) * (((∑ j : Fin m, Real.sqrt (w j)) / lam) ^ 2) *
        ∑ i : Fin m, (r i - homoMultiOptimalRate m lam w i) ^ 2 / r i := by
  let S := ∑ j : Fin m, Real.sqrt (w j)
  let rStar := homoMultiOptimalRate m lam w
  have hS : 0 < S := sum_sqrt_pos hm hw
  have hsumStar : (∑ i : Fin m, rStar i) = lam := sum_homoMultiOptimalRate hm lam hw
  have hpoint : ∀ i : Fin m,
      w i * homoMultiTwoServerAoI lam μ (r i) -
        w i * homoMultiTwoServerAoI lam μ (rStar i) +
        ((lam + μ) / (2 * μ)) * ((S / lam) ^ 2) * (r i - rStar i) =
      ((lam + μ) / (2 * μ)) * ((S / lam) ^ 2) * ((r i - rStar i) ^ 2 / r i) := by
    intro i
    have hri : r i ≠ 0 := (hr i).ne'
    have hriStar : rStar i ≠ 0 := (homoMultiOptimalRate_pos hlam hw i).ne'
    have hwi : w i = (S / lam) ^ 2 * (rStar i) ^ 2 := by
      have hsq : (Real.sqrt (w i)) ^ 2 = w i := Real.sq_sqrt (hw i).le
      have hrdef : rStar i = lam * Real.sqrt (w i) / S := rfl
      rw [← hsq, hrdef]; field_simp
    unfold homoMultiTwoServerAoI; rw [hwi]; field_simp; ring
  have hsum_point := sum_congr rfl (fun i (_ : i ∈ univ) ↦ hpoint i)
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib,
    hsum, hsumStar, sub_self, mul_zero, add_zero] at hsum_point
  exact hsum_point

/-- The optimal rate allocation `{\lambda^{(i)}}^* = \frac{\lambda \sqrt{w_i}}{\sum_j \sqrt{w_j}}`
minimizes the weighted sum of two-server average AoIs over all positive rate allocations satisfying
`\sum_{i=1}^m \lambda^{(i)} = \lambda`. -/
theorem homoMultiWeightedAoI_ge_optimal {m : ℕ} (hm : 1 ≤ m)
    {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) {w : Fin m → ℝ} (hw : ∀ i : Fin m, 0 < w i)
    {r : Fin m → ℝ} (hr : ∀ i : Fin m, 0 < r i) (hsum : (∑ i : Fin m, r i) = lam) :
    homoMultiWeightedAoI m lam μ w (homoMultiOptimalRate m lam w) ≤
      homoMultiWeightedAoI m lam μ w r := by
  rw [← sub_nonneg, homoMultiWeightedAoI_sub_optimal_eq_sum_sq hm hlam hμ hw hr hsum]
  exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
    (sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hr i).le)

/-- A positive rate allocation `r` with `\sum_{i=1}^m r_i = \lambda` achieves the minimum weighted
sum of two-server average AoIs if and only if `r` equals `homoMultiOptimalRate m lam w`. -/
theorem homoMultiWeightedAoI_eq_optimal_iff {m : ℕ} (hm : 1 ≤ m)
    {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) {w : Fin m → ℝ} (hw : ∀ i : Fin m, 0 < w i)
    {r : Fin m → ℝ} (hr : ∀ i : Fin m, 0 < r i) (hsum : (∑ i : Fin m, r i) = lam) :
    homoMultiWeightedAoI m lam μ w r =
      homoMultiWeightedAoI m lam μ w (homoMultiOptimalRate m lam w) ↔
        r = homoMultiOptimalRate m lam w := by
  constructor
  · intro heq
    have hsub := sub_eq_zero.mpr heq
    rw [homoMultiWeightedAoI_sub_optimal_eq_sum_sq hm hlam hμ hw hr hsum] at hsub
    have hS : 0 < ∑ j : Fin m, Real.sqrt (w j) := sum_sqrt_pos hm hw
    have hcoeff : ((lam + μ) / (2 * μ)) * (((∑ j : Fin m, Real.sqrt (w j)) / lam) ^ 2) ≠ 0 := by
      positivity
    have hsum0 := (mul_eq_zero.mp hsub).resolve_left hcoeff
    have hall := (sum_eq_zero_iff_of_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hr i).le).mp hsum0
    ext i
    have hsq0 := (div_eq_zero_iff.mp (hall i (mem_univ i))).resolve_right (hr i).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · rintro rfl; rfl

/-- Weighted sum of two-server average AoIs restricted to the positive-weight support
`\{i \in [m] \mid w_i > 0\}`, avoiding division-by-zero evaluations at zero-rate coordinates when
`w_i = 0`. -/
noncomputable def homoMultiSupportWeightedAoI (m : ℕ) (lam μ : ℝ)
    (w : Fin m → ℝ) (r : Fin m → ℝ) : ℝ :=
  ∑ i ∈ univ.filter (fun i ↦ 0 < w i), w i * homoMultiTwoServerAoI lam μ (r i)

theorem homoMultiSupportWeightedAoI_def (m : ℕ) (lam μ : ℝ)
    (w : Fin m → ℝ) (r : Fin m → ℝ) :
    homoMultiSupportWeightedAoI m lam μ w r =
      ∑ i ∈ univ.filter (fun i ↦ 0 < w i), w i * homoMultiTwoServerAoI lam μ (r i) := by
  unfold homoMultiSupportWeightedAoI; rfl

/-- When every weight is strictly positive, `homoMultiSupportWeightedAoI` coincides with
`homoMultiWeightedAoI`. -/
theorem homoMultiSupportWeightedAoI_eq_weightedAoI_of_pos {m : ℕ} (lam μ : ℝ)
    {w : Fin m → ℝ} (hw : ∀ i : Fin m, 0 < w i) (r : Fin m → ℝ) :
    homoMultiSupportWeightedAoI m lam μ w r = homoMultiWeightedAoI m lam μ w r := by
  rw [homoMultiSupportWeightedAoI_def, homoMultiWeightedAoI_def,
    filter_true_of_mem (fun i _ ↦ hw i)]

/-- General non-negative weight (`w_i \ge 0`, `\exists j, w_j > 0`) optimality gap decomposition:
for any non-negative rate allocation `r` with `r_i > 0` on `\{i \mid w_i > 0\}` and
`\sum_{i=1}^m r_i = \lambda`, the support-weighted AoI gap decomposes into a sum of squares over
`\{i \mid w_i > 0\}` plus the arrival rate assigned to zero-weight sources. -/
theorem homoMultiSupportWeightedAoI_sub_optimal_eq {m : ℕ}
    {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    {w : Fin m → ℝ} (hw : ∀ i : Fin m, 0 ≤ w i) (hw_pos : ∃ j : Fin m, 0 < w j)
    {r : Fin m → ℝ} (hr_supp : ∀ i : Fin m, 0 < w i → 0 < r i)
    (hsum : (∑ i : Fin m, r i) = lam) :
    homoMultiSupportWeightedAoI m lam μ w r -
        homoMultiSupportWeightedAoI m lam μ w (homoMultiOptimalRate m lam w) =
      ((lam + μ) / (2 * μ)) * (((∑ j : Fin m, Real.sqrt (w j)) / lam) ^ 2) *
        ((∑ i ∈ univ.filter (fun i ↦ 0 < w i),
            (r i - homoMultiOptimalRate m lam w i) ^ 2 / r i) +
          ∑ i ∈ univ.filter (fun i ↦ ¬ 0 < w i), r i) := by
  let S := ∑ j : Fin m, Real.sqrt (w j)
  let rStar := homoMultiOptimalRate m lam w
  let P := univ.filter (fun i : Fin m ↦ 0 < w i)
  let Z := univ.filter (fun i : Fin m ↦ ¬ 0 < w i)
  have hS : 0 < S := sum_sqrt_pos_of_exists_pos hw_pos
  have hsumStar : (∑ i : Fin m, rStar i) = lam := sum_homoMultiOptimalRate_of_exists_pos lam hw_pos
  have hZ_star : (∑ i ∈ Z, rStar i) = 0 := by
    refine sum_eq_zero fun i hi ↦ ?_
    have hwi0 : w i = 0 := le_antisymm (not_lt.mp (mem_filter.mp hi).2) (hw i)
    simp [rStar, hwi0]
  have hP_star : (∑ i ∈ P, rStar i) = lam := by
    have hpart := sum_filter_add_sum_filter_not (univ : Finset (Fin m)) (fun i ↦ 0 < w i) rStar
    linarith
  have hP_r : (∑ i ∈ P, r i) + (∑ i ∈ Z, r i) = lam := by
    have hpart := sum_filter_add_sum_filter_not (univ : Finset (Fin m)) (fun i ↦ 0 < w i) r
    linarith
  have hpoint : ∀ i ∈ P,
      w i * homoMultiTwoServerAoI lam μ (r i) -
        w i * homoMultiTwoServerAoI lam μ (rStar i) +
        ((lam + μ) / (2 * μ)) * ((S / lam) ^ 2) * (r i - rStar i) =
      ((lam + μ) / (2 * μ)) * ((S / lam) ^ 2) * ((r i - rStar i) ^ 2 / r i) := by
    intro i hi
    have hwi_pos : 0 < w i := (mem_filter.mp hi).2
    have hri : r i ≠ 0 := (hr_supp i hwi_pos).ne'
    have hriStar : rStar i ≠ 0 := (homoMultiOptimalRate_pos_of_pos hlam hwi_pos).ne'
    have hwi : w i = (S / lam) ^ 2 * (rStar i) ^ 2 := by
      have hsq : (Real.sqrt (w i)) ^ 2 = w i := Real.sq_sqrt (hw i)
      have hrdef : rStar i = lam * Real.sqrt (w i) / S := rfl
      rw [← hsq, hrdef]; field_simp
    unfold homoMultiTwoServerAoI; rw [hwi]; field_simp; ring
  have hsum_point := sum_congr rfl hpoint
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib] at hsum_point
  rw [homoMultiSupportWeightedAoI_def, homoMultiSupportWeightedAoI_def]
  change (∑ i ∈ P, w i * homoMultiTwoServerAoI lam μ (r i)) -
      (∑ i ∈ P, w i * homoMultiTwoServerAoI lam μ (rStar i)) =
    (lam + μ) / (2 * μ) * ((S / lam) ^ 2) *
      ((∑ i ∈ P, (r i - rStar i) ^ 2 / r i) + ∑ i ∈ Z, r i)
  have hdiff : (∑ i ∈ P, r i) - (∑ i ∈ P, rStar i) = - (∑ i ∈ Z, r i) := by linarith
  rw [hdiff] at hsum_point
  linarith

/-- For general non-negative weights `w_i \ge 0` (not all zero),
`homoMultiOptimalRate m lam w` minimizes the support-weighted sum of two-server average AoIs over
all non-negative arrival-rate allocations `r` with `r_i > 0` on `\{i \mid w_i > 0\}` and
`\sum_{i=1}^m r_i = \lambda`. -/
theorem homoMultiSupportWeightedAoI_ge_optimal {m : ℕ}
    {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    {w : Fin m → ℝ} (hw : ∀ i : Fin m, 0 ≤ w i) (hw_pos : ∃ j : Fin m, 0 < w j)
    {r : Fin m → ℝ} (hr_nn : ∀ i : Fin m, 0 ≤ r i)
    (hr_supp : ∀ i : Fin m, 0 < w i → 0 < r i) (hsum : (∑ i : Fin m, r i) = lam) :
    homoMultiSupportWeightedAoI m lam μ w (homoMultiOptimalRate m lam w) ≤
      homoMultiSupportWeightedAoI m lam μ w r := by
  classical
  rw [← sub_nonneg, homoMultiSupportWeightedAoI_sub_optimal_eq hlam hμ hw hw_pos hr_supp hsum]
  refine mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (add_nonneg ?_ ?_)
  · exact sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hr_nn i)
  · exact sum_nonneg fun i _ ↦ hr_nn i

/-- Under general non-negative weights `w_i \ge 0` (not all zero), a feasible non-negative rate
allocation `r` achieves the minimum support-weighted two-server AoI if and only if
`r = homoMultiOptimalRate m lam w`. -/
theorem homoMultiSupportWeightedAoI_eq_optimal_iff {m : ℕ}
    {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    {w : Fin m → ℝ} (hw : ∀ i : Fin m, 0 ≤ w i) (hw_pos : ∃ j : Fin m, 0 < w j)
    {r : Fin m → ℝ} (hr_nn : ∀ i : Fin m, 0 ≤ r i)
    (hr_supp : ∀ i : Fin m, 0 < w i → 0 < r i) (hsum : (∑ i : Fin m, r i) = lam) :
    homoMultiSupportWeightedAoI m lam μ w r =
      homoMultiSupportWeightedAoI m lam μ w (homoMultiOptimalRate m lam w) ↔
        r = homoMultiOptimalRate m lam w := by
  classical
  constructor
  · intro heq
    have hsub := sub_eq_zero.mpr heq
    rw [homoMultiSupportWeightedAoI_sub_optimal_eq hlam hμ hw hw_pos hr_supp hsum] at hsub
    have hS : 0 < ∑ j : Fin m, Real.sqrt (w j) := sum_sqrt_pos_of_exists_pos hw_pos
    have hcoeff : ((lam + μ) / (2 * μ)) * (((∑ j : Fin m, Real.sqrt (w j)) / lam) ^ 2) ≠ 0 := by
      positivity
    have hsum0 := (mul_eq_zero.mp hsub).resolve_left hcoeff
    have hP_nn : 0 ≤ ∑ i ∈ univ.filter (fun i ↦ 0 < w i),
        (r i - homoMultiOptimalRate m lam w i) ^ 2 / r i :=
      sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hr_nn i)
    have hZ_nn : 0 ≤ ∑ i ∈ univ.filter (fun i ↦ ¬ 0 < w i), r i :=
      sum_nonneg fun i _ ↦ hr_nn i
    have hP0 : (∑ i ∈ univ.filter (fun i ↦ 0 < w i),
        (r i - homoMultiOptimalRate m lam w i) ^ 2 / r i) = 0 := by linarith
    have hZ0 : (∑ i ∈ univ.filter (fun i ↦ ¬ 0 < w i), r i) = 0 := by linarith
    have hallP :=
      (sum_eq_zero_iff_of_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hr_nn i)).mp hP0
    have hallZ := (sum_eq_zero_iff_of_nonneg fun i _ ↦ hr_nn i).mp hZ0
    ext i
    by_cases hwi : 0 < w i
    · have hiP : i ∈ univ.filter (fun i ↦ 0 < w i) := mem_filter.mpr ⟨mem_univ i, hwi⟩
      have hsq0 := (div_eq_zero_iff.mp (hallP i hiP)).resolve_right (hr_supp i hwi).ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · have hiZ : i ∈ univ.filter (fun i ↦ ¬ 0 < w i) := mem_filter.mpr ⟨mem_univ i, hwi⟩
      have hri0 : r i = 0 := hallZ i hiZ
      have hwi0 : w i = 0 := le_antisymm (not_lt.mp hwi) (hw i)
      simp [hri0, hwi0]
  · rintro rfl; rfl

/-- Equal-weight specialization: when all `m` sources have identical positive weight `w_0 > 0`, the
optimal arrival-rate allocation assigns equal arrival rate `\lambda / m` to every source. -/
theorem homoMultiOptimalRate_const {m : ℕ} (lam : ℝ) {w₀ : ℝ} (hw₀ : 0 < w₀) (i : Fin m) :
    homoMultiOptimalRate m lam (fun _ ↦ w₀) i = lam / (m : ℝ) := by
  unfold homoMultiOptimalRate
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_mul_right lam (m : ℝ) (Real.sqrt_pos.mpr hw₀).ne'

/-- Network-level optimality of `homoMultiOptimalRate m lam w` across the `m` per-source SHSs of a
`2`-server homogeneous network `mkHomogeneousNetwork m 2 r μ` subject to
`multiSourceTotalRate r = lam`. -/
theorem homoMulti_two_servers_optimal_network_aoi {m : ℕ} (hm : 1 ≤ m)
    {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) {w : Fin m → ℝ} (hw : ∀ i : Fin m, 0 < w i)
    {r : Fin m → ℝ} (hr : ∀ i : Fin m, 0 < r i) (hsum : multiSourceTotalRate r = lam) :
    let rStar := homoMultiOptimalRate m lam w
    (∑ i : Fin m,
        w i * shsAverageAoI
          (fun _ : Unit ↦ homoMultiTwoServerV (rStar i) (otherSourceArrivalRate rStar i) μ)) ≤
      ∑ i : Fin m,
        w i * shsAverageAoI
          (fun _ : Unit ↦ homoMultiTwoServerV (r i) (otherSourceArrivalRate r i) μ) := by
  dsimp only
  have hsum_star : multiSourceTotalRate (homoMultiOptimalRate m lam w) = lam := by
    rw [multiSourceTotalRate_def]; exact sum_homoMultiOptimalRate hm lam hw
  rw [sum_weight_mul_shsAverageAoI_two_servers, sum_weight_mul_shsAverageAoI_two_servers,
    hsum_star, hsum]
  exact homoMultiWeightedAoI_ge_optimal hm hlam hμ hw hr
    (by rwa [multiSourceTotalRate_def] at hsum)

end Papers.arxiv_2106_07247

end
