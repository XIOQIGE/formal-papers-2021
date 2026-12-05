module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heejune Kim, "Cutoff phenomenon of the Glauber dynamics for the Ising model on complete
multipartite graphs in the high temperature regime", arXiv:2102.05279,
https://arxiv.org/abs/2102.05279. Original paper copyright (c) 2021 Heejune Kim, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2102_05279.UpperBoundHitting

/-!
# Total-Variation Upper Bound After the Cutoff Time

This module proves Theorem `\thlabel{upperbound}` in Section 5.1 of Heejune Kim, *Cutoff phenomenon
of the Glauber dynamics for the Ising model on complete multipartite graphs in the high temperature
regime* (`arXiv:2102.05279`), combining:

1. the linear burn-in to `goodConfigs` (`BurnIn.glauberMaxTvDist_add_le_goodConfigs_add_div`),
2. the Gibbs convexity reduction and finite-`n` post-magnetization TV bound
   (`UpperBoundHitting.tvDistVec_pow_glauberMatrix_le_sup'_twoMCoord` and
   `UpperBoundHitting.tvDistVec_twoMCoord_pow_glauberMatrix_le`), and
3. the two-phase magnetization coupling tail bound
   (`MagCouplingTail.sum_magCoupleTwoPhaseMatrix_mag_ne_le`).

## Main declarations

- `eventually_glauberMaxTvDist_add_le`
- `eventually_glauberMaxTvDist_add_le_eps`
- `tendsto_limsup_glauberMaxTvDist_add`
- `tendsto_glauberMaxTvDist_one_add_mul`

## Source correspondence

In `main.tex` (`arXiv:2102.05279`):
- Section `\label{section5}`, Theorem `\thlabel{upperbound}`:
  `eventually_glauberMaxTvDist_add_le`, `eventually_glauberMaxTvDist_add_le_eps`,
  `tendsto_limsup_glauberMaxTvDist_add`, `tendsto_glauberMaxTvDist_one_add_mul`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2102_05279

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Topology

section UpperBound

private lemma eventually_canonicalSizes_ge_32 {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Fin m, 32 ≤ canonicalSizes p n i := by
  have hp_nn : ∀ i, 0 ≤ p i := fun i ↦ (hp i).le
  have hpmin_pos : 0 < partPropMin hm p := partPropMin_pos hm hp
  have hev_min : ∀ᶠ n : ℕ in atTop,
      partPropMin hm p / 2 ≤ partPropMin hm (partProp (canonicalSizes p n)) :=
    (tendsto_partPropMin hm (fun i ↦ tendsto_partProp_canonicalSizes hp_nn hp_sum i)).eventually
      (Ici_mem_nhds (half_lt_self hpmin_pos))
  obtain ⟨N, hN⟩ := exists_nat_ge (32 / (partPropMin hm p / 2))
  filter_upwards [eventually_ge_atTop (max N 1), hev_min] with n hn_ge hmin i
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn_ge
  have htot : totalVertices (canonicalSizes p n) = n :=
    totalVertices_canonicalSizes hm hp_nn hp_sum n
  have hle_n : 32 / (partPropMin hm p / 2) ≤ (n : ℝ) :=
    hN.trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn_ge))
  have hpi : partPropMin hm p / 2 ≤ partProp (canonicalSizes p n) i :=
    hmin.trans (partPropMin_le hm _ i)
  have hmul : (32 : ℝ) ≤ (n : ℝ) * (partPropMin hm p / 2) :=
    (div_le_iff₀ (half_pos hpmin_pos)).mp hle_n
  have hcast : (32 : ℝ) ≤ (canonicalSizes p n i : ℝ) := by
    calc (32 : ℝ) ≤ (n : ℝ) * (partPropMin hm p / 2) := hmul
      _ ≤ (n : ℝ) * partProp (canonicalSizes p n) i :=
          mul_le_mul_of_nonneg_left hpi (Nat.cast_nonneg n)
      _ = (canonicalSizes p n i : ℝ) := by
          have h := totalVertices_mul_partProp (by rw [htot]; omega) i
          rwa [htot] at h
  exact_mod_cast hcast

/-- **Quantitative post-cutoff total-variation upper bound** (`\thlabel{upperbound}`):
for `0 < m`, strictly positive block proportions `p` summing to `1`, `0 ≤ β`, and
`0 < upsilon p β`, there exist constants `C > 0` and `γ₀ > 0` (independent of `γ` and `n`) such
that for every `γ ≥ γ₀`, eventually in `n`,
$$d_n\bigl(\lfloor t_n + \gamma n \rfloor\bigr) \le \frac{C}{\sqrt{\gamma}}.$$ -/
theorem eventually_glauberMaxTvDist_add_le {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1) {β : ℝ} (hβ : 0 ≤ β)
    (hυ : 0 < upsilon p β) :
    ∃ C > 0, ∃ γ₀ > 0, ∀ γ : ℝ, γ₀ ≤ γ → ∀ᶠ n : ℕ in atTop,
      glauberMaxTvDist (canonicalSizes p n) β ⌊cutoffTime p β n + γ * (n : ℝ)⌋₊ ≤
        C / Real.sqrt γ := by
  have hp_nn : ∀ i, 0 ≤ p i := fun i ↦ (hp i).le
  let pmin₀ : ℝ := partPropMin hm p
  let a₀ : ℝ := perronLeftMin hm p
  let amax₀ : ℝ := perronLeftMax hm p
  let σ₀ : ℝ := magStepVar hm p β
  let υ₀ : ℝ := upsilon p β
  have hpmin₀ : 0 < pmin₀ := partPropMin_pos hm hp
  have ha₀ : 0 < a₀ := perronLeftMin_pos hm hp
  have hamax₀ : 0 < amax₀ := lt_of_lt_of_le ha₀
    ((perronLeftMin_le hm p ⟨0, hm⟩).trans (le_perronLeftMax hm p ⟨0, hm⟩))
  have hσ₀ : 0 < σ₀ := magStepVar_pos hm hp β
  have hυ₀ : 0 < υ₀ := hυ
  let δ : ℝ := 2 * max 0 (Real.log (8 / Real.sqrt pmin₀) / υ₀) + 1
  have hδ_pos : 0 < δ := by positivity
  let C₀ : ℝ := 5 / 2 + 2 * (m : ℝ) * amax₀ ^ 2 / (a₀ ^ 2 * υ₀)
  have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
  let C_mag : ℝ := 8 * Real.sqrt 6 / σ₀ + 24 / (a₀ * υ₀)
  let C_hit : ℝ := (m : ℝ) * (8 * Real.sqrt (2 * C₀) * Real.sqrt 6 / Real.sqrt (pmin₀ / 704))
  let C : ℝ := C_mag + C_hit + 1
  have hC_pos : 0 < C := by dsimp only [C, C_mag, C_hit]; positivity
  let γ₀ : ℝ := max 6 (6 * δ + 6)
  have hγ₀_pos : 0 < γ₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C, hC_pos, γ₀, hγ₀_pos, fun γ hγ ↦ ?_⟩
  have hγ6 : 6 ≤ γ := (le_max_left _ _).trans hγ
  have hγδ : 6 * δ + 6 ≤ γ := (le_max_right _ _).trans hγ
  have hγ_ge1 : 1 ≤ γ := by linarith only [hγ6]
  have hγ_pos : 0 < γ := by linarith only [hγ6]
  have hsqrtγ_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ_pos
  have hp_tend := fun i ↦ tendsto_partProp_canonicalSizes hp_nn hp_sum i
  have hpmin_tend : Tendsto (fun n ↦ partPropMin hm (partProp (canonicalSizes p n)))
      atTop (𝓝 pmin₀) := tendsto_partPropMin hm hp_tend
  have ha_tend : Tendsto (fun n ↦ perronLeftMin hm (partProp (canonicalSizes p n)))
      atTop (𝓝 a₀) := tendsto_perronLeftMin hm hp hp_tend
  have hamax_tend : Tendsto (fun n ↦ perronLeftMax hm (partProp (canonicalSizes p n)))
      atTop (𝓝 amax₀) := tendsto_perronLeftMax hm hp hp_tend
  have hσ_tend : Tendsto (fun n ↦ magStepVar hm (partProp (canonicalSizes p n)) β)
      atTop (𝓝 σ₀) := tendsto_magStepVar hm hp hp_tend β
  have hυ_tend : Tendsto (fun n ↦ upsilon (partProp (canonicalSizes p n)) β)
      atTop (𝓝 υ₀) := tendsto_upsilon hp hp_tend β
  have hev_pmin : ∀ᶠ n : ℕ in atTop, pmin₀ / 2 ≤ partPropMin hm (partProp (canonicalSizes p n)) :=
    hpmin_tend.eventually (Ici_mem_nhds (half_lt_self hpmin₀))
  have hev_a : ∀ᶠ n : ℕ in atTop, a₀ / 2 ≤ perronLeftMin hm (partProp (canonicalSizes p n)) :=
    ha_tend.eventually (Ici_mem_nhds (half_lt_self ha₀))
  have hev_amax : ∀ᶠ n : ℕ in atTop,
      perronLeftMax hm (partProp (canonicalSizes p n)) ≤ 2 * amax₀ :=
    hamax_tend.eventually (Iic_mem_nhds (by linarith only [hamax₀]))
  have hev_σ : ∀ᶠ n : ℕ in atTop, σ₀ / 2 ≤ magStepVar hm (partProp (canonicalSizes p n)) β :=
    hσ_tend.eventually (Ici_mem_nhds (half_lt_self hσ₀))
  have hev_υ : ∀ᶠ n : ℕ in atTop, υ₀ / 2 ≤ upsilon (partProp (canonicalSizes p n)) β :=
    hυ_tend.eventually (Ici_mem_nhds (half_lt_self hυ₀))
  have hev_burn_ratio : ∀ᶠ n : ℕ in atTop,
      Real.log (8 / Real.sqrt (partPropMin hm (partProp (canonicalSizes p n)))) /
          upsilon (partProp (canonicalSizes p n)) β ≤
        δ - 1 / 2 := by
    have hcont : Tendsto (fun n : ℕ ↦
        Real.log (8 / Real.sqrt (partPropMin hm (partProp (canonicalSizes p n)))) /
          upsilon (partProp (canonicalSizes p n)) β)
        atTop (𝓝 (Real.log (8 / Real.sqrt pmin₀) / υ₀)) := by
      refine Tendsto.div (Tendsto.log (tendsto_const_nhds.div hpmin_tend.sqrt
        (Real.sqrt_pos.mpr hpmin₀).ne') (by positivity)) hυ_tend hυ₀.ne'
    exact hcont.eventually (Iic_mem_nhds (by
      have hle : Real.log (8 / Real.sqrt pmin₀) / υ₀ ≤
          max 0 (Real.log (8 / Real.sqrt pmin₀) / υ₀) := le_max_right _ _
      have hmax_nn : 0 ≤ max 0 (Real.log (8 / Real.sqrt pmin₀) / υ₀) := le_max_left _ _
      dsimp only [δ]
      linarith only [hle, hmax_nn]))
  have hev_Cexit : ∀ᶠ n : ℕ in atTop,
      5 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp (canonicalSizes p n)) ^ 2 /
          (perronLeftMin hm (partProp (canonicalSizes p n)) ^ 2 *
            upsilon (partProp (canonicalSizes p n)) β) ≤
        2 * C₀ := by
    have hcont : Tendsto (fun n : ℕ ↦
        5 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp (canonicalSizes p n)) ^ 2 /
          (perronLeftMin hm (partProp (canonicalSizes p n)) ^ 2 *
            upsilon (partProp (canonicalSizes p n)) β))
        atTop (𝓝 C₀) :=
      tendsto_const_nhds.add ((tendsto_const_nhds.mul (hamax_tend.pow 2)).div
        ((ha_tend.pow 2).mul hυ_tend) (mul_pos (sq_pos_of_pos ha₀) hυ₀).ne')
    exact hcont.eventually (Iic_mem_nhds (by linarith only [hC₀_pos]))
  obtain ⟨C_log, hC_log_nn, hev_cut⟩ :=
    eventually_abs_cutoffTime_canonicalSizes_sub_le hm hp hp_sum hυ
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hev_log : ∀ᶠ n : ℕ in atTop, C_log * Real.log (n : ℝ) + 2 ≤ (n : ℝ) := by
    have hlim : Tendsto (fun n : ℕ ↦ C_log * (Real.log (n : ℝ) / (n : ℝ)) + 2 / (n : ℝ))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hlog_div).add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1, hlim.eventually (Iic_mem_nhds zero_lt_one)]
      with n hn1 hn_le
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul := mul_le_mul_of_nonneg_right hn_le hn_pos.le
    rw [one_mul] at hmul
    calc C_log * Real.log (n : ℝ) + 2
        = (C_log * (Real.log (n : ℝ) / (n : ℝ)) + 2 / (n : ℝ)) * (n : ℝ) := by
          field_simp [hn_pos.ne']
      _ ≤ (n : ℝ) := hmul
  have hev_lb_u1 : ∀ᶠ n : ℕ in atTop,
      max (16 / (3 * (σ₀ / 2) ^ 2)) (2816 / (3 * pmin₀)) < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  have hev_burn_inv : ∀ᶠ n : ℕ in atTop,
      64 * (m : ℝ) * (2 * amax₀) ^ 2 /
          ((pmin₀ / 2) ^ 2 * (a₀ / 2) ^ 2 * (υ₀ / 2) * (n : ℝ)) ≤
        (1 / 2) / Real.sqrt γ := by
    have hlim : Tendsto (fun n : ℕ ↦
        64 * (m : ℝ) * (2 * amax₀) ^ 2 /
          ((pmin₀ / 2) ^ 2 * (a₀ / 2) ^ 2 * (υ₀ / 2)) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [hlim.eventually (Iic_mem_nhds (by positivity : 0 < (1 / 2) / Real.sqrt γ))]
      with n hn_le
    simpa only [div_div] using hn_le
  have hev_exit_inv : ∀ᶠ n : ℕ in atTop,
      (m : ℝ) * (131072 * ((γ / 3 + 1) * (2 * C₀)) / (pmin₀ / 2) ^ 3) / (n : ℝ) ≤
        (1 / 2) / Real.sqrt γ := by
    have hlim : Tendsto (fun n : ℕ ↦
        ((m : ℝ) * (131072 * ((γ / 3 + 1) * (2 * C₀)) / (pmin₀ / 2) ^ 3)) / (n : ℝ))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact hlim.eventually (Iic_mem_nhds (by positivity))
  filter_upwards [eventually_ge_atTop 2, eventually_canonicalSizes_ge_32 hm hp hp_sum,
    hev_pmin, hev_a, hev_amax, hev_σ, hev_υ, hev_burn_ratio, hev_Cexit, hev_cut, hev_log,
    hev_lb_u1, hev_burn_inv, hev_exit_inv] with
    n hn2 h32 hpmin_n ha_n hamax_n hσ_n hυ_n hburn_n hCexit_n hcut_n hlog_n hlb_n
    hburn_inv hexit_inv
  let sizes_n := canonicalSizes p n
  have hpos_n : ∀ i : Fin m, 0 < sizes_n i := fun i ↦ lt_of_lt_of_le (by norm_num) (h32 i)
  have h2_n : ∀ i : Fin m, 2 ≤ sizes_n i := fun i ↦ le_trans (by norm_num) (h32 i)
  have htot_eq : totalVertices sizes_n = n := totalVertices_canonicalSizes hm hp_nn hp_sum n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_cast : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hυ_n_pos : 0 < upsilon (partProp sizes_n) β := lt_of_lt_of_le (half_pos hυ₀) hυ_n
  have hσ_n_pos : 0 < magStepVar hm (partProp sizes_n) β := lt_of_lt_of_le (half_pos hσ₀) hσ_n
  have hpmin_n_pos : 0 < partPropMin hm (partProp sizes_n) :=
    lt_of_lt_of_le (half_pos hpmin₀) hpmin_n
  have ha_n_pos : 0 < perronLeftMin hm (partProp sizes_n) := lt_of_lt_of_le (half_pos ha₀) ha_n
  let T : ℕ := ⌊cutoffTime p β n + γ * (n : ℝ)⌋₊
  let t₀ : ℕ := ⌊δ * (n : ℝ)⌋₊
  let t₁ : ℕ := ⌈cutoffTime (partProp sizes_n) β n⌉₊
  let u₁ : ℕ := ⌊(γ / 3) * (n : ℝ)⌋₊
  let t₄ : ℕ := ⌊(γ / 3) * (n : ℝ)⌋₊
  let t₃ : ℕ := T - (t₀ + t₁ + u₁ + t₄)
  let t₂ : ℕ := u₁ + t₃
  have ht₀_ge : (Real.log (8 / Real.sqrt (partPropMin hm (partProp sizes_n))) /
      upsilon (partProp sizes_n) β) * (n : ℝ) ≤ (t₀ : ℝ) := by
    have ht₀_gt : δ * (n : ℝ) - 1 < (t₀ : ℝ) :=
      sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one (δ * (n : ℝ)))
    have hn_half : (1 : ℝ) ≤ (n : ℝ) / 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith only [this]
    calc (Real.log (8 / Real.sqrt (partPropMin hm (partProp sizes_n))) /
            upsilon (partProp sizes_n) β) * (n : ℝ)
        ≤ (δ - 1 / 2) * (n : ℝ) := mul_le_mul_of_nonneg_right hburn_n hn_pos.le
      _ = δ * (n : ℝ) - (n : ℝ) / 2 := by ring
      _ ≤ δ * (n : ℝ) - 1 := by linarith only [hn_half]
      _ ≤ (t₀ : ℝ) := ht₀_gt.le
  have ht₀_le : (t₀ : ℝ) ≤ δ * (n : ℝ) := Nat.floor_le (by positivity)
  have hu₁_le : (u₁ : ℝ) ≤ (γ / 3) * (n : ℝ) := Nat.floor_le (by positivity)
  have ht₄_le : (t₄ : ℝ) ≤ (γ / 3) * (n : ℝ) := Nat.floor_le (by positivity)
  have hu₁_ge : (γ / 6) * (n : ℝ) ≤ (u₁ : ℝ) := by
    have hu₁_gt : (γ / 3) * (n : ℝ) - 1 < (u₁ : ℝ) :=
      sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one ((γ / 3) * (n : ℝ)))
    have h6n : (1 : ℝ) ≤ (γ / 6) * (n : ℝ) :=
      one_le_mul_of_one_le_of_one_le (by linarith only [hγ6]) hn1_cast
    linarith only [hu₁_gt, h6n]
  have ht₄_ge : (γ / 6) * (n : ℝ) ≤ (t₄ : ℝ) := hu₁_ge
  have ht₁_ge : cutoffTime (partProp sizes_n) β (totalVertices sizes_n) ≤ (t₁ : ℝ) := by
    rw [htot_eq]; exact Nat.le_ceil _
  have ht₁_lt : (t₁ : ℝ) < cutoffTime p β n + C_log * Real.log (n : ℝ) + 1 := by
    have hcut_nn : 0 ≤ cutoffTime (partProp sizes_n) β n := by
      rw [cutoffTime_def]
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1_cast
      positivity
    have h1 : (t₁ : ℝ) < cutoffTime (partProp sizes_n) β n + 1 := Nat.ceil_lt_add_one hcut_nn
    linarith only [h1, (abs_le.mp hcut_n).2]
  have hT_gt : cutoffTime p β n + γ * (n : ℝ) - 1 < (T : ℝ) :=
    sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one (cutoffTime p β n + γ * (n : ℝ)))
  have hsum_le_T : (t₀ : ℝ) + (t₁ : ℝ) + (u₁ : ℝ) + (t₄ : ℝ) + (γ / 6) * (n : ℝ) ≤ (T : ℝ) := by
    have hcoeff : δ * (n : ℝ) + (γ / 3) * (n : ℝ) + (γ / 3) * (n : ℝ) + (γ / 6) * (n : ℝ) ≤
        γ * (n : ℝ) - (n : ℝ) := by
      have hrem : δ + γ / 3 + γ / 3 + γ / 6 ≤ γ - 1 := by linarith only [hγδ]
      calc δ * (n : ℝ) + (γ / 3) * (n : ℝ) + (γ / 3) * (n : ℝ) + (γ / 6) * (n : ℝ)
          = (δ + γ / 3 + γ / 3 + γ / 6) * (n : ℝ) := by ring
        _ ≤ (γ - 1) * (n : ℝ) := mul_le_mul_of_nonneg_right hrem hn_pos.le
        _ = γ * (n : ℝ) - (n : ℝ) := by ring
    linarith only [ht₀_le, ht₁_lt, hu₁_le, ht₄_le, hT_gt, hlog_n, hcoeff]
  have hsum_nat_le : t₀ + t₁ + u₁ + t₄ ≤ T := by
    have hγ6_nn : 0 ≤ (γ / 6) * (n : ℝ) := by positivity
    have : ((t₀ + t₁ + u₁ + t₄ : ℕ) : ℝ) ≤ (T : ℝ) := by
      push_cast; linarith only [hsum_le_T, hγ6_nn]
    exact_mod_cast this
  have hT_eq : t₀ + (t₁ + t₂ + t₄) = T := by
    dsimp only [t₂, t₃]; omega
  have ht₃_ge : (γ / 6) * (n : ℝ) ≤ (t₃ : ℝ) := by
    have hcast : ((t₀ + t₁ + u₁ + t₄ + t₃ : ℕ) : ℝ) = (T : ℝ) := by
      exact_mod_cast (by dsimp only [t₃]; omega : t₀ + t₁ + u₁ + t₄ + t₃ = T)
    push_cast at hcast; linarith only [hcast, hsum_le_T]
  have hn_le_u1 : (n : ℝ) ≤ (u₁ : ℝ) := by
    calc (n : ℝ) = 1 * (n : ℝ) := (one_mul _).symm
      _ ≤ (γ / 6) * (n : ℝ) := mul_le_mul_of_nonneg_right (by linarith only [hγ6]) hn_pos.le
      _ ≤ (u₁ : ℝ) := hu₁_ge
  have hu₁_cond : 16 / (3 * magStepVar hm (partProp sizes_n) β ^ 2) < (u₁ : ℝ) := by
    have h1 : 16 / (3 * (σ₀ / 2) ^ 2) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hlb_n
    have h2 : 16 / (3 * magStepVar hm (partProp sizes_n) β ^ 2) ≤ 16 / (3 * (σ₀ / 2) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hσ₀).le hσ_n 2) (by norm_num))
    linarith only [h1, h2, hn_le_u1]
  have ht₄_exit : ∀ i : Fin m, 2 * (sizes_n i / 32) ≤ t₄ := fun i ↦ by
    have hle_tot : sizes_n i ≤ n := by
      rw [← htot_eq, totalVertices_def]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hdiv16 : 2 * (sizes_n i / 32) ≤ n / 16 := by omega
    have hn_le_t4 : n ≤ t₄ := by exact_mod_cast hn_le_u1
    exact hdiv16.trans ((Nat.div_le_self n 16).trans hn_le_t4)
  have ht₄_hit : ∀ i : Fin m, 1408 / (3 * partProp sizes_n i) < (t₄ : ℝ) := fun i ↦ by
    have hpi : pmin₀ / 2 ≤ partProp sizes_n i := hpmin_n.trans (partPropMin_le hm _ i)
    have h1 : 1408 / (3 * partProp sizes_n i) ≤ 1408 / (3 * (pmin₀ / 2)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left hpi (by norm_num))
    have h2 : 1408 / (3 * (pmin₀ / 2)) = 2816 / (3 * pmin₀) := by ring
    have h3 : 2816 / (3 * pmin₀) < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hlb_n
    linarith only [h1, h2, h3, hn_le_u1]
  have ht12 : cutoffTime (partProp sizes_n) β (totalVertices sizes_n) ≤ (t₁ + t₂ : ℝ) := by
    have : (t₁ : ℝ) ≤ (t₁ + t₂ : ℝ) := by exact_mod_cast Nat.le_add_right t₁ t₂
    exact ht₁_ge.trans this
  have hburn_term :
      64 * (m : ℝ) * perronLeftMax hm (partProp sizes_n) ^ 2 /
          (partPropMin hm (partProp sizes_n) ^ 2 * perronLeftMin hm (partProp sizes_n) ^ 2 *
            upsilon (partProp sizes_n) β * (totalVertices sizes_n : ℝ)) ≤
        (1 / 2) / Real.sqrt γ := by
    rw [htot_eq]
    have hnum : 64 * (m : ℝ) * perronLeftMax hm (partProp sizes_n) ^ 2 ≤
        64 * (m : ℝ) * (2 * amax₀) ^ 2 := by
      have hamax_n_nn : 0 ≤ perronLeftMax hm (partProp sizes_n) :=
        ha_n_pos.le.trans
          ((perronLeftMin_le hm _ ⟨0, hm⟩).trans (le_perronLeftMax hm _ ⟨0, hm⟩))
      gcongr
    have hden : (pmin₀ / 2) ^ 2 * (a₀ / 2) ^ 2 * (υ₀ / 2) * (n : ℝ) ≤
        partPropMin hm (partProp sizes_n) ^ 2 * perronLeftMin hm (partProp sizes_n) ^ 2 *
          upsilon (partProp sizes_n) β * (n : ℝ) := by
      gcongr
    exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans hburn_inv
  have hexit_term :
      (∑ i : Fin m, 131072 * ((t₄ : ℝ) + 1) *
          (5 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes_n) ^ 2 /
            (perronLeftMin hm (partProp sizes_n) ^ 2 * upsilon (partProp sizes_n) β)) *
          (totalVertices sizes_n : ℝ) / (sizes_n i : ℝ) ^ 3) ≤
        (1 / 2) / Real.sqrt γ := by
    rw [htot_eq]
    have hpt : ∀ i : Fin m,
        131072 * ((t₄ : ℝ) + 1) *
            (5 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes_n) ^ 2 /
              (perronLeftMin hm (partProp sizes_n) ^ 2 * upsilon (partProp sizes_n) β)) *
            (n : ℝ) / (sizes_n i : ℝ) ^ 3 ≤
          131072 * ((γ / 3 + 1) * (2 * C₀)) / (pmin₀ / 2) ^ 3 / (n : ℝ) := fun i ↦ by
      have ht41 : (t₄ : ℝ) + 1 ≤ (γ / 3 + 1) * (n : ℝ) := by
        linarith only [ht₄_le, hn1_cast]
      have hsi_lb : (pmin₀ / 2) * (n : ℝ) ≤ (sizes_n i : ℝ) := by
        have hpi : pmin₀ / 2 ≤ partProp sizes_n i := hpmin_n.trans (partPropMin_le hm _ i)
        calc (pmin₀ / 2) * (n : ℝ) = (n : ℝ) * (pmin₀ / 2) := mul_comm _ _
          _ ≤ (n : ℝ) * partProp sizes_n i := mul_le_mul_of_nonneg_left hpi hn_pos.le
          _ = (sizes_n i : ℝ) := by
              rw [← htot_eq, totalVertices_mul_partProp (by rw [htot_eq]; omega) i]
      have hnum : 131072 * ((t₄ : ℝ) + 1) *
            (5 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes_n) ^ 2 /
              (perronLeftMin hm (partProp sizes_n) ^ 2 * upsilon (partProp sizes_n) β)) *
            (n : ℝ) ≤
          131072 * ((γ / 3 + 1) * (n : ℝ)) * (2 * C₀) * (n : ℝ) := by
        have hC_nn : 0 ≤ 5 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes_n) ^ 2 /
            (perronLeftMin hm (partProp sizes_n) ^ 2 * upsilon (partProp sizes_n) β) := by
          positivity
        gcongr
      have hden : (pmin₀ / 2) ^ 3 * (n : ℝ) ^ 3 ≤ (sizes_n i : ℝ) ^ 3 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hsi_lb 3
      calc 131072 * ((t₄ : ℝ) + 1) *
              (5 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes_n) ^ 2 /
                (perronLeftMin hm (partProp sizes_n) ^ 2 * upsilon (partProp sizes_n) β)) *
              (n : ℝ) / (sizes_n i : ℝ) ^ 3
          ≤ (131072 * ((γ / 3 + 1) * (n : ℝ)) * (2 * C₀) * (n : ℝ)) /
              ((pmin₀ / 2) ^ 3 * (n : ℝ) ^ 3) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 131072 * ((γ / 3 + 1) * (2 * C₀)) / (pmin₀ / 2) ^ 3 / (n : ℝ) := by
            field_simp [hn_pos.ne']
    calc ∑ i : Fin m, _
        ≤ ∑ _i : Fin m, (131072 * ((γ / 3 + 1) * (2 * C₀)) / (pmin₀ / 2) ^ 3 / (n : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ hpt i
      _ = (m : ℝ) * (131072 * ((γ / 3 + 1) * (2 * C₀)) / (pmin₀ / 2) ^ 3) / (n : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (1 / 2) / Real.sqrt γ := hexit_inv
  have hhit_term :
      (∑ i : Fin m, 8 * Real.sqrt
            (5 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes_n) ^ 2 /
              (perronLeftMin hm (partProp sizes_n) ^ 2 * upsilon (partProp sizes_n) β)) *
            Real.sqrt (totalVertices sizes_n : ℝ) /
            (Real.sqrt (partProp sizes_n i / 352) * Real.sqrt (t₄ : ℝ))) ≤
        C_hit / Real.sqrt γ := by
    rw [htot_eq]
    have hpt : ∀ i : Fin m,
        8 * Real.sqrt (5 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes_n) ^ 2 /
              (perronLeftMin hm (partProp sizes_n) ^ 2 * upsilon (partProp sizes_n) β)) *
            Real.sqrt (n : ℝ) /
            (Real.sqrt (partProp sizes_n i / 352) * Real.sqrt (t₄ : ℝ)) ≤
          (8 * Real.sqrt (2 * C₀) * Real.sqrt 6 / Real.sqrt (pmin₀ / 704)) / Real.sqrt γ :=
        fun i ↦ by
      have hnum : 8 * Real.sqrt (5 / 2 + 2 * (m : ℝ) * perronLeftMax hm (partProp sizes_n) ^ 2 /
            (perronLeftMin hm (partProp sizes_n) ^ 2 * upsilon (partProp sizes_n) β)) *
            Real.sqrt (n : ℝ) ≤
          8 * Real.sqrt (2 * C₀) * Real.sqrt (n : ℝ) := by
        gcongr
      have hsqrt_t4 : Real.sqrt (γ / 6) * Real.sqrt (n : ℝ) ≤ Real.sqrt (t₄ : ℝ) := by
        rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt ht₄_ge
      have hpi : pmin₀ / 704 ≤ partProp sizes_n i / 352 := by
        have h1 := hpmin_n.trans (partPropMin_le hm _ i)
        linarith only [h1]
      have hden : Real.sqrt (pmin₀ / 704) * (Real.sqrt (γ / 6) * Real.sqrt (n : ℝ)) ≤
          Real.sqrt (partProp sizes_n i / 352) * Real.sqrt (t₄ : ℝ) := by
        gcongr
      have hsqrt_6 : Real.sqrt (γ / 6) = Real.sqrt γ / Real.sqrt 6 := Real.sqrt_div hγ_pos.le 6
      have hs_n : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      have hs_6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hs_p : Real.sqrt (pmin₀ / 704) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      calc 8 * Real.sqrt _ * Real.sqrt (n : ℝ) /
              (Real.sqrt (partProp sizes_n i / 352) * Real.sqrt (t₄ : ℝ))
          ≤ 8 * Real.sqrt (2 * C₀) * Real.sqrt (n : ℝ) /
              (Real.sqrt (pmin₀ / 704) * (Real.sqrt (γ / 6) * Real.sqrt (n : ℝ))) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = (8 * Real.sqrt (2 * C₀) * Real.sqrt 6 / Real.sqrt (pmin₀ / 704)) / Real.sqrt γ := by
            rw [hsqrt_6]; field_simp [hs_n, hs_6, hs_p, hsqrtγ_pos.ne']
    calc ∑ i : Fin m, _
        ≤ ∑ _i : Fin m,
            ((8 * Real.sqrt (2 * C₀) * Real.sqrt 6 / Real.sqrt (pmin₀ / 704)) / Real.sqrt γ) :=
          Finset.sum_le_sum fun i _ ↦ hpt i
      _ = C_hit / Real.sqrt γ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C_hit]
          ring
  have hmag_term (ref σ' : Config sizes_n) :
      (∑ q ∈ Finset.univ.filter (fun q : Config sizes_n × Config sizes_n ↦
          configToMagState sizes_n q.1 ≠ configToMagState sizes_n q.2),
        magCoupleTwoPhaseMatrix sizes_n β t₁ t₂ (ref, σ') q) ≤ C_mag / Real.sqrt γ := by
    have hbase := sum_magCoupleTwoPhaseMatrix_mag_ne_le hm hpos_n hβ hυ_n_pos ref σ'
      ht₁_ge hu₁_cond t₃
    rw [htot_eq] at hbase
    have h1 : 4 * Real.sqrt (n : ℝ) /
          (magStepVar hm (partProp sizes_n) β * Real.sqrt (u₁ : ℝ)) ≤
        (8 * Real.sqrt 6 / σ₀) / Real.sqrt γ := by
      have hsqrt_u1 : Real.sqrt (γ / 6) * Real.sqrt (n : ℝ) ≤ Real.sqrt (u₁ : ℝ) := by
        rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt hu₁_ge
      have hsqrt_6 : Real.sqrt (γ / 6) = Real.sqrt γ / Real.sqrt 6 := Real.sqrt_div hγ_pos.le 6
      have hden_lb : (σ₀ / 2) * (Real.sqrt γ / Real.sqrt 6 * Real.sqrt (n : ℝ)) ≤
          magStepVar hm (partProp sizes_n) β * Real.sqrt (u₁ : ℝ) := by
        rw [← hsqrt_6]; exact mul_le_mul hσ_n hsqrt_u1 (by positivity) hσ_n_pos.le
      have hsn0 : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      calc 4 * Real.sqrt (n : ℝ) / (magStepVar hm (partProp sizes_n) β * Real.sqrt (u₁ : ℝ))
          ≤ 4 * Real.sqrt (n : ℝ) /
              ((σ₀ / 2) * (Real.sqrt γ / Real.sqrt 6 * Real.sqrt (n : ℝ))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb
        _ = (8 * Real.sqrt 6 / σ₀) / Real.sqrt γ := by
            field_simp [hsn0, hs6, hσ₀.ne', hsqrtγ_pos.ne']; ring
    have h2 : perronEigenvalue (partProp sizes_n) n β ^ t₃ / minPerronVec hm (partProp sizes_n) ≤
        (24 / (a₀ * υ₀)) / Real.sqrt γ := by
      have hg_nn_n : 0 ≤ perronEigenvalue (partProp sizes_n) n β :=
        perronEigenvalue_nonneg _ (by omega) hβ
      have hexp1 : perronEigenvalue (partProp sizes_n) n β ^ t₃ ≤
          Real.exp (-(t₃ : ℝ) * upsilon (partProp sizes_n) β / (n : ℝ)) := by
        calc perronEigenvalue (partProp sizes_n) n β ^ t₃
            ≤ Real.exp (-upsilon (partProp sizes_n) β / (n : ℝ)) ^ t₃ :=
              pow_le_pow_left₀ hg_nn_n (perronEigenvalue_le_exp _ n β) t₃
          _ = Real.exp (-(t₃ : ℝ) * upsilon (partProp sizes_n) β / (n : ℝ)) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
      have harg : (υ₀ / 12) * γ ≤ (t₃ : ℝ) * upsilon (partProp sizes_n) β / (n : ℝ) := by
        have hprod : (γ / 6) * (n : ℝ) * (υ₀ / 2) ≤ (t₃ : ℝ) * upsilon (partProp sizes_n) β :=
          mul_le_mul ht₃_ge hυ_n (by positivity) (Nat.cast_nonneg _)
        rw [le_div_iff₀ hn_pos]; linarith only [hprod]
      have hexp2 : Real.exp (-(t₃ : ℝ) * upsilon (partProp sizes_n) β / (n : ℝ)) ≤
          Real.exp (-((υ₀ / 12) * γ)) := by
        apply Real.exp_le_exp.mpr
        rw [show -(t₃ : ℝ) * upsilon (partProp sizes_n) β / (n : ℝ) =
          -((t₃ : ℝ) * upsilon (partProp sizes_n) β / (n : ℝ)) by ring]
        exact neg_le_neg harg
      have hexp3 : Real.exp (-((υ₀ / 12) * γ)) ≤ 1 / ((υ₀ / 12) * γ) := by
        have hadd := Real.add_one_le_exp ((υ₀ / 12) * γ)
        have hx_pos : 0 < (υ₀ / 12) * γ := by positivity
        rw [Real.exp_neg, one_div]; exact inv_anti₀ hx_pos (by linarith only [hadd])
      have hsqrt_le_γ : Real.sqrt γ ≤ γ := by
        have h1_le : 1 ≤ Real.sqrt γ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hγ_ge1
        calc Real.sqrt γ = Real.sqrt γ * 1 := (mul_one _).symm
          _ ≤ Real.sqrt γ * Real.sqrt γ := mul_le_mul_of_nonneg_left h1_le hsqrtγ_pos.le
          _ = γ := Real.mul_self_sqrt hγ_pos.le
      have hexp4 : 1 / ((υ₀ / 12) * γ) ≤ (12 / υ₀) / Real.sqrt γ := by
        calc 1 / ((υ₀ / 12) * γ)
            ≤ 1 / ((υ₀ / 12) * Real.sqrt γ) :=
              one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsqrt_le_γ
                (by positivity))
          _ = (12 / υ₀) / Real.sqrt γ := by field_simp [hυ₀.ne', hsqrtγ_pos.ne']
      have hamin_eq : minPerronVec hm (partProp sizes_n) = perronLeftMin hm (partProp sizes_n) :=
        minPerronVec_eq_perronLeftMin hm _
      rw [hamin_eq]
      calc perronEigenvalue (partProp sizes_n) n β ^ t₃ / perronLeftMin hm (partProp sizes_n)
          ≤ ((12 / υ₀) / Real.sqrt γ) / (a₀ / 2) :=
            div_le_div₀ (by positivity) (hexp1.trans (hexp2.trans (hexp3.trans hexp4)))
              (half_pos ha₀) ha_n
        _ = (24 / (a₀ * υ₀)) / Real.sqrt γ := by
            field_simp [ha₀.ne', hυ₀.ne', hsqrtγ_pos.ne']; ring
    have hsum := add_le_add h1 h2
    dsimp only [C_mag]
    rw [add_div]
    exact hbase.trans hsum
  have hsup_good :
      (goodConfigs sizes_n).sup' (goodConfigs_nonempty h2_n)
          (fun ref ↦ tvDistVec ((glauberMatrix sizes_n β ^ (t₁ + t₂ + t₄)) ref)
            (gibbsVec sizes_n β)) ≤
        (C_mag + C_hit + (1 / 2)) / Real.sqrt γ := by
    refine Finset.sup'_le _ _ fun ref href_mem ↦ ?_
    have href : IsGoodConfig sizes_n ref := (mem_goodConfigs sizes_n ref).mp href_mem
    refine (tvDistVec_pow_glauberMatrix_le_sup'_twoMCoord
      (by rw [htot_eq]; omega) β ref (t₁ + t₂ + t₄)).trans ?_
    refine Finset.sup'_le _ _ fun σ' _ ↦ ?_
    have h2m := tvDistVec_twoMCoord_pow_glauberMatrix_le hm h32 hβ hυ_n_pos href σ'
      ht12 ht₄_exit ht₄_hit
    have hmag_ref := hmag_term ref σ'
    calc tvDistVec (pushforwardVec (configToTwoMCoord sizes_n ref)
            ((glauberMatrix sizes_n β ^ (t₁ + t₂ + t₄)) ref))
          (pushforwardVec (configToTwoMCoord sizes_n ref)
            ((glauberMatrix sizes_n β ^ (t₁ + t₂ + t₄)) σ'))
        ≤ C_mag / Real.sqrt γ + (1 / 2) / Real.sqrt γ + C_hit / Real.sqrt γ := by
          linarith only [h2m, hmag_ref, hexit_term, hhit_term]
      _ = (C_mag + C_hit + (1 / 2)) / Real.sqrt γ := by ring
  have ht₀_pow : ∀ i : Fin m,
      perronEigenvalue (partProp sizes_n) (totalVertices sizes_n) β ^ t₀ ≤
        Real.sqrt (partProp sizes_n i) / 8 := fun i ↦ by
    rw [htot_eq]
    exact pow_perronEigenvalue_le_sqrt_div_eight_of_le hm (fun j ↦ partProp_pos (hpos_n j))
      (by omega) hβ hυ_n_pos ht₀_ge i
  have hburn := glauberMaxTvDist_add_le_goodConfigs_add_div hm h2_n hβ hυ_n_pos ht₀_pow
    (t₁ + t₂ + t₄)
  rw [hT_eq] at hburn
  calc glauberMaxTvDist sizes_n β T
      ≤ (C_mag + C_hit + (1 / 2)) / Real.sqrt γ + (1 / 2) / Real.sqrt γ := by
        linarith only [hburn, hsup_good, hburn_term]
    _ = C / Real.sqrt γ := by dsimp only [C]; ring

/-- For any `ε > 0`, there exists `γ₀ ≥ 0` such that for all `γ ≥ γ₀`, eventually in `n`,
`glauberMaxTvDist (canonicalSizes p n) β ⌊cutoffTime p β n + γ * (n : ℝ)⌋₊ ≤ ε`. -/
theorem eventually_glauberMaxTvDist_add_le_eps {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1) {β : ℝ} (hβ : 0 ≤ β)
    (hυ : 0 < upsilon p β) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ₀ : ℝ, 0 ≤ γ₀ ∧ ∀ γ : ℝ, γ₀ ≤ γ → ∀ᶠ n : ℕ in atTop,
      glauberMaxTvDist (canonicalSizes p n) β ⌊cutoffTime p β n + γ * (n : ℝ)⌋₊ ≤ ε := by
  obtain ⟨C, hC_pos, γ₁, hγ₁_pos, hbound⟩ := eventually_glauberMaxTvDist_add_le hm hp hp_sum hβ hυ
  set γ₀ : ℝ := max γ₁ ((C / ε) ^ 2)
  refine ⟨γ₀, le_trans hγ₁_pos.le (le_max_left _ _), fun γ hγ ↦ ?_⟩
  have hγ₁ : γ₁ ≤ γ := (le_max_left _ _).trans hγ
  have hγ_sq : (C / ε) ^ 2 ≤ γ := (le_max_right _ _).trans hγ
  have hsqrt_ge : C / ε ≤ Real.sqrt γ := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ C / ε)]
    exact Real.sqrt_le_sqrt hγ_sq
  have hdiv_le : C / Real.sqrt γ ≤ ε := by
    have hγ_pos : 0 < γ := lt_of_lt_of_le hγ₁_pos hγ₁
    have hs_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ_pos
    rw [div_le_iff₀ hs_pos]
    have h1 := (div_le_iff₀ hε).mp hsqrt_ge
    linarith only [h1]
  filter_upwards [hbound γ hγ₁] with n hn
  exact hn.trans hdiv_le

/-- **Cutoff upper bound (`\thlabel{upperbound}`)**:
$$\lim_{\gamma \to \infty} \limsup_{n \to \infty}
  d_n\bigl(\lfloor t_n + \gamma n \rfloor\bigr) = 0.$$ -/
theorem tendsto_limsup_glauberMaxTvDist_add {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1) {β : ℝ} (hβ : 0 ≤ β)
    (hυ : 0 < upsilon p β) :
    Tendsto (fun γ : ℝ ↦
      Filter.limsup (fun n : ℕ ↦
        glauberMaxTvDist (canonicalSizes p n) β ⌊cutoffTime p β n + γ * (n : ℝ)⌋₊) atTop)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨γ₀, -, hbound⟩ :=
    eventually_glauberMaxTvDist_add_le_eps hm hp hp_sum hβ hυ (half_pos hε)
  refine ⟨γ₀, fun γ hγ ↦ ?_⟩
  have hev_hi : ∀ᶠ n : ℕ in atTop,
      glauberMaxTvDist (canonicalSizes p n) β ⌊cutoffTime p β n + γ * (n : ℝ)⌋₊ ≤ ε / 2 :=
    hbound γ hγ
  have hev_nn : ∀ᶠ n : ℕ in atTop,
      0 ≤ glauberMaxTvDist (canonicalSizes p n) β ⌊cutoffTime p β n + γ * (n : ℝ)⌋₊ :=
    Eventually.of_forall fun n ↦ glauberMaxTvDist_nonneg _ β _
  have hlim_hi :
      Filter.limsup (fun n : ℕ ↦
        glauberMaxTvDist (canonicalSizes p n) β ⌊cutoffTime p β n + γ * (n : ℝ)⌋₊) atTop ≤
        ε / 2 :=
    Filter.limsup_le_of_le
      (Filter.isBoundedUnder_of_eventually_ge hev_nn).isCoboundedUnder_le hev_hi
  have hlim_lo :
      0 ≤ Filter.limsup (fun n : ℕ ↦
        glauberMaxTvDist (canonicalSizes p n) β ⌊cutoffTime p β n + γ * (n : ℝ)⌋₊) atTop := by
    have hev_le1 : ∀ᶠ n : ℕ in atTop,
        glauberMaxTvDist (canonicalSizes p n) β ⌊cutoffTime p β n + γ * (n : ℝ)⌋₊ ≤ 1 := by
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have htot : totalVertices (canonicalSizes p n) = n :=
        totalVertices_canonicalSizes hm (fun i ↦ (hp i).le) hp_sum n
      exact glauberMaxTvDist_le_one (by omega) β _
    exact Filter.le_limsup_of_frequently_le
      hev_nn.frequently (Filter.isBoundedUnder_of_eventually_le hev_le1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hlim_lo]
  linarith only [hlim_hi, hε]

/-- Sublinear-cutoff upper bound: for any `0 < ε`,
`glauberMaxTvDist (canonicalSizes p n) β ⌊(1 + ε) * cutoffTime p β n⌋₊ → 0` as `n → ∞`. -/
theorem tendsto_glauberMaxTvDist_one_add_mul {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1) {β : ℝ} (hβ : 0 ≤ β)
    (hυ : 0 < upsilon p β) {ε : ℝ} (hε0 : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      glauberMaxTvDist (canonicalSizes p n) β ⌊(1 + ε) * cutoffTime p β n⌋₊)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨γ₀, -, hbound⟩ :=
    eventually_glauberMaxTvDist_add_le_eps hm hp hp_sum hβ hυ (half_pos hδ)
  have hev_cut : ∀ᶠ n : ℕ in atTop, γ₀ * (2 * upsilon p β) / ε ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (γ₀ * (2 * upsilon p β) / ε)
  have hev_all : ∀ᶠ n : ℕ in atTop,
      0 ≤ glauberMaxTvDist (canonicalSizes p n) β ⌊(1 + ε) * cutoffTime p β n⌋₊ ∧
        glauberMaxTvDist (canonicalSizes p n) β ⌊(1 + ε) * cutoffTime p β n⌋₊ ≤ δ / 2 := by
    filter_upwards [eventually_ge_atTop 1, hev_cut, hbound γ₀ le_rfl] with n hn1 hcut hhi
    have htot : totalVertices (canonicalSizes p n) = n :=
      totalVertices_canonicalSizes hm (fun i ↦ (hp i).le) hp_sum n
    have hpos_tot : 0 < totalVertices (canonicalSizes p n) := by omega
    have hle_time : cutoffTime p β n + γ₀ * (n : ℝ) ≤ (1 + ε) * cutoffTime p β n := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : γ₀ * (2 * upsilon p β) ≤ ε * Real.log (n : ℝ) :=
        ((div_le_iff₀ hε0).mp hcut).trans_eq (mul_comm _ _)
      have h2 : γ₀ ≤ ε * Real.log (n : ℝ) / (2 * upsilon p β) :=
        (le_div_iff₀ (by positivity)).mpr h1
      have h3 : γ₀ * (n : ℝ) ≤ ε * cutoffTime p β n := by
        rw [cutoffTime_def]
        calc γ₀ * (n : ℝ) ≤ (ε * Real.log (n : ℝ) / (2 * upsilon p β)) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right h2 hn_pos.le
          _ = ε * ((1 / (2 * upsilon p β)) * (n : ℝ) * Real.log (n : ℝ)) := by ring
      linarith only [h3]
    have hanti := glauberMaxTvDist_antitone hpos_tot β (Nat.floor_mono hle_time)
    exact ⟨glauberMaxTvDist_nonneg _ β _, hanti.trans hhi⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_all
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨h0, h1⟩ := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  linarith only [h1, hδ]

end UpperBound

end Papers.arxiv_2102_05279
