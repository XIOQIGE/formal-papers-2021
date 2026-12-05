module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Penalva, Mathieu Desroches, Antonio
   E. Teruel, Catalina Vich, "Slow passage through a Hopf-like bifurcation in piecewise linear
   systems: application to elliptic bursting", arXiv:2111.12416,
   https://arxiv.org/abs/2111.12416, DOI: https://doi.org/10.1063/5.0101778. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_12416.ThreeRegions
public import Papers.arxiv_2111_12416.ThreeRegionsTransfer
public import Papers.arxiv_2111_12416.TwoRegionsWayInOut

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Three-Region Maximal Delay, Way-In/Way-Out Asymptotics, and Boundary Trichotomy

Formalization of Section 3 Theorem 2 (`\label{thm:3r.simple}`, `\eqref{eq.z1_z2}`, lines 463–483)
and Lemma 4 (`\label{lema:mu_rho}`, lines 489–508) of Penalva, Desroches, Teruel, and Vich
(`arXiv:2111.12416v1`) under standard Lean axioms (built on the transfer and confinement bounds in
`Papers.arxiv_2111_12416.ThreeRegionsTransfer`):

1. **Slope compatibility and Lemma 4**: `threeRegionSlope_add_left_eq`
   establishes `m + l = (m + k) * μ / (μ - ρ) > 0` (discharging `lemma_mk_connection`'s central
   drift positivity hypothesis automatically), and `lemma_mu_rho_dichotomy` proves the exact
   trichotomy on `l`, `(-ρ / μ) * m`, and `k` vs `m`.
2. **Unbounded maximal delay (`theorem_threeRegion_unbounded_delay`)**: along any trajectory of
   `threeRegionFlow` starting on `threeRegionSlowAttracting m ρ ε` (with connection parameters
   `m = connSlopeM ρ μ ε`, `k = connSlopeK ρ μ ε`), the orbit reaches `threeRegionPointR`, stays
   identically on `threeRegionSlowRepelling k μ ε` (`infDist = 0 < δ` and horizontal-slice distance
   `0 < δ`) for all future time `t ≥ t_c`, and drifts to `+∞` in `z`. A uniform `ε`-scaled
   correspondence (`theorem_threeRegion_unbounded_delay_small_eps`) shows `+∞` delay for all
   `ε > 0` as `ε → 0^+`.
3. **Genuine `threeRegionFlow` way-in/way-out asymptotics (`theorem_threeRegion_wayIn_wayOut`)**:
   for trajectories of `threeRegionFlow` starting on `twoRegionEntryCurveCorrected m ε δ zᵢ` as
   `zᵢ → -∞`, proves left-zone confinement (`≤ ρ`) up to `s_L → +∞`, central-strip confinement
   (`∈ [ρ, μ]`) up to `t_c → connFlightTime ρ μ ε`, right-zone confinement (`≥ μ`) up to
   `t_o → +∞`, derives `dR0 / dL0 → |ρ / μ|` directly from `threeRegionSolC`, proves the exact
   asymptotic slopes `(z_o - z_μ)/(z_ρ - zᵢ) → m / k` and `z_o / (-zᵢ) → m / k`, proves `O(1)`
   deviation from `(m / k) * (-zᵢ) - (2 * ε / k) * ln |ρ / μ|`, and proves `Tendsto ... atBot
   (𝓝 0)` after subtracting Lemma 2's bounded oscillatory `D`/`C` modulation term.

## Source correspondence & errata

Corresponds to `PDTV.tex` Theorem 2 (`\label{thm:3r.simple}`,
lines 463–483) and Lemma 4 (`\label{lema:mu_rho}`, lines 489–508). Note that Theorem 2's summary
equation (`PDTV.tex:465`, Fig. 6) uses the unsigned entry coordinate `z_{in} = |z_i| = -z_i`, and
dropping Lemma 2's oscillatory factors `D(t), C(t)` leaves a bounded `O(1)` oscillation in `z_out`
around `(m / k) * z_{in} - (2 * ε / k) * ln |ρ / μ|`. See `README.md#formalization-notes`.
-/

public section

open Filter Function Set
open scoped NNReal Topology

namespace Papers.arxiv_2111_12416

private theorem euclideanThree_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i; exacts [h0, h1, h2]

private theorem pointR_def (k ε : ℝ) :
    twoRegionPointR k ε = WithLp.toLp 2 ![0, -ε, -k * ε] := rfl

private theorem slicePointL_def (m z₀ ε t : ℝ) :
    twoRegionSlicePointL m z₀ ε t =
      WithLp.toLp 2 ![z₀ + ε * t - m * ε, -m * (z₀ + ε * t - m * ε) - ε, z₀ + ε * t] := rfl

private theorem slicePointR_def (k z₀ ε t : ℝ) :
    twoRegionSlicePointR k z₀ ε t =
      WithLp.toLp 2 ![z₀ + ε * t + k * ε, k * (z₀ + ε * t + k * ε) - ε, z₀ + ε * t] := rfl

private theorem distL_def (m ε t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    twoRegionDistL m ε t p =
      dist (twoRegionSolL m ε t p) (twoRegionSlicePointL m (p 2) ε t) := rfl

private theorem distR_def (k ε t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    twoRegionDistR k ε t p =
      dist (twoRegionSolR k ε t p) (twoRegionSlicePointR k (p 2) ε t) := rfl

/-! ### 1. Boundary trichotomy (Lemma 4) -/

/-- **Lemma 4 (`\label{lema:mu_rho}`, lines 489–508)**: under the connection parameters
`m = connSlopeM ρ μ ε > 0` and `k = connSlopeK ρ μ ε > 0` (`ρ < 0 < μ`, `ε > 0`), the sign of the
central slope `l = threeRegionSlope m k ρ μ` and the comparison `k` vs `m` obey the exact
boundary trichotomy `μ < -ρ`, `-ρ < μ`, and `μ = -ρ`. -/
theorem lemma_mu_rho_dichotomy {ρ μ ε : ℝ} (hρ : ρ < 0) (hμ : 0 < μ) (hε : 0 < ε)
    (hm : 0 < connSlopeM ρ μ ε) (_hk : 0 < connSlopeK ρ μ ε) :
    let m := connSlopeM ρ μ ε
    let k := connSlopeK ρ μ ε
    let l := threeRegionSlope m k ρ μ
    (μ < -ρ → 0 < l ∧ (-ρ / μ) * m < k ∧ m < k) ∧
    (-ρ < μ → l < 0 ∧ k < (-ρ / μ) * m ∧ k < m) ∧
    (μ = -ρ → l = 0 ∧ k = m) := by
  intro m k l
  have hμρ_pos : 0 < μ - ρ := sub_pos.2 (hρ.trans hμ)
  obtain ⟨hl_eq, _⟩ := threeRegionSlope_conn_eq hρ hμ hε.ne'
  obtain ⟨_, htHat_pos⟩ := connFlightTime_eq_sqrt ρ μ ε
  have hl_mul : l * (μ - ρ) = k * μ + m * ρ := by
    dsimp [l]; rw [threeRegionSlope_def]; field_simp [hμρ_pos.ne']; ring
  have habs : |ρ / μ| = -ρ / μ := by rw [abs_div, abs_of_neg hρ, abs_of_pos hμ]
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_, fun heq ↦ ?_⟩
  · have hratio : 1 < |ρ / μ| := by rw [habs, one_lt_div hμ]; exact hlt
    have hl_pos : 0 < l := by
      dsimp [l]; rw [hl_eq]; exact mul_pos (div_pos two_pos htHat_pos) (Real.log_pos hratio)
    have hkm : (-ρ / μ) * m < k := by
      have hpos : 0 < k * μ + m * ρ := hl_mul ▸ mul_pos hl_pos hμρ_pos
      rw [div_mul_eq_mul_div, div_lt_iff₀ hμ]; linarith
    have hmk : m < (-ρ / μ) * m := by nlinarith [habs ▸ hratio, hm]
    exact ⟨hl_pos, hkm, hmk.trans hkm⟩
  · have hratio_pos : 0 < |ρ / μ| := by rw [habs]; exact div_pos (neg_pos.2 hρ) hμ
    have hratio : |ρ / μ| < 1 := by rw [habs, div_lt_one hμ]; exact hgt
    have hl_neg : l < 0 := by
      dsimp [l]; rw [hl_eq]
      exact mul_neg_of_pos_of_neg (div_pos two_pos htHat_pos) (Real.log_neg hratio_pos hratio)
    have hkm : k < (-ρ / μ) * m := by
      have hneg : k * μ + m * ρ < 0 := hl_mul ▸ mul_neg_of_neg_of_pos hl_neg hμρ_pos
      rw [div_mul_eq_mul_div, lt_div_iff₀ hμ]; linarith
    have hmk : (-ρ / μ) * m < m := by nlinarith [habs ▸ hratio, hm]
    exact ⟨hl_neg, hkm, hkm.trans hmk⟩
  · have hratio : |ρ / μ| = 1 := by rw [habs, heq, div_self (neg_ne_zero.2 hρ.ne)]
    have hl_zero : l = 0 := by
      dsimp [l]; rw [hl_eq, hratio, Real.log_one, mul_zero]
    have hkm : k = m := by
      have h0 : k * μ + m * ρ = 0 := by rw [← hl_mul, hl_zero, zero_mul]
      rw [heq] at h0
      have hsub : (k - m) * (-ρ) = 0 := by linarith
      exact sub_eq_zero.1 ((mul_eq_zero.1 hsub).resolve_right (neg_ne_zero.2 hρ.ne))
    exact ⟨hl_zero, hkm⟩

/-! ### 2. Theorem 2(a): Unbounded maximal delay -/

/-- **Theorem 2(a) (`\label{thm:3r.simple}`, lines 463–470)**: under the connection parameters
`m = connSlopeM ρ μ ε`, `k = connSlopeK ρ μ ε` with `0 < m + k` (`ρ < 0 < μ`, `ε > 0`), any
trajectory of `threeRegionFlow` starting on `threeRegionSlowAttracting m ρ ε` at `x = r ≤ ρ`:
1. remains on `threeRegionSlowAttracting m ρ ε` across `[0, (ρ - r) / ε]` and hits
   `threeRegionPointA m ρ ε` at `t₁ = (ρ - r) / ε`;
2. crosses `[ρ, μ]` during `[t₁, t₁ + connFlightTime ρ μ ε]`, hitting `threeRegionPointR k μ ε` at
   `t_c = t₁ + connFlightTime ρ μ ε`;
3. remains identically on `threeRegionSlowRepelling k μ ε` (`Metric.infDist = 0 < δ` and exact
   horizontal-slice alignment) for all `t ≥ t_c`, so the escape set from any `δ`-neighbourhood is
   empty and the third coordinate diverges to `+∞`. -/
theorem theorem_threeRegion_unbounded_delay {ρ μ ε r : ℝ}
    (hρ : ρ < 0) (hμ : 0 < μ) (hε : 0 < ε) (hr : r ≤ ρ)
    (hmk : 0 < connSlopeM ρ μ ε + connSlopeK ρ μ ε) :
    let m := connSlopeM ρ μ ε
    let k := connSlopeK ρ μ ε
    let p₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![r, -m * r - ε, r + m * ε]
    let t₁ := (ρ - r) / ε
    let t_c := t₁ + connFlightTime ρ μ ε
    p₀ ∈ threeRegionSlowAttracting m ρ ε ∧
    (∀ t ∈ Icc 0 t₁, threeRegionFlow m k ρ μ ε hρ hμ t p₀ ∈ threeRegionSlowAttracting m ρ ε) ∧
    threeRegionFlow m k ρ μ ε hρ hμ t₁ p₀ = threeRegionPointA m ρ ε ∧
    (∀ s ∈ Icc 0 (connFlightTime ρ μ ε),
      (threeRegionFlow m k ρ μ ε hρ hμ (t₁ + s) p₀) 0 ∈ Icc ρ μ) ∧
    threeRegionFlow m k ρ μ ε hρ hμ t_c p₀ = threeRegionPointR k μ ε ∧
    (∀ t ≥ t_c,
      threeRegionFlow m k ρ μ ε hρ hμ t p₀ ∈ threeRegionSlowRepelling k μ ε ∧
      threeRegionFlow m k ρ μ ε hρ hμ t p₀ =
        twoRegionSlicePointR k ((threeRegionPointR k μ ε) 2) ε (t - t_c) ∧
      Metric.infDist (threeRegionFlow m k ρ μ ε hρ hμ t p₀) (threeRegionSlowRepelling k μ ε) = 0 ∧
      ∀ δ > 0,
        Metric.infDist (threeRegionFlow m k ρ μ ε hρ hμ t p₀)
          (threeRegionSlowRepelling k μ ε) < δ) ∧
    (∀ δ > 0, { t : ℝ | t_c ≤ t ∧
      δ ≤ Metric.infDist (threeRegionFlow m k ρ μ ε hρ hμ t p₀)
        (threeRegionSlowRepelling k μ ε) } = ∅) ∧
    Tendsto (fun t ↦ (threeRegionFlow m k ρ μ ε hρ hμ t p₀) 2) atTop atTop := by
  intro m k p₀ t₁ t_c
  have ht₁_nn : 0 ≤ t₁ := div_nonneg (sub_nonneg.2 hr) hε.le
  have hp₀_mem : p₀ ∈ threeRegionSlowAttracting m ρ ε := by
    rw [threeRegionSlowAttracting_def]; exact ⟨hr, rfl, rfl⟩
  have hleft : ∀ t ∈ Icc 0 t₁,
      threeRegionFlow m k ρ μ ε hρ hμ t p₀ =
        WithLp.toLp 2 ![r + ε * t, -m * (r + ε * t) - ε, r + ε * t + m * ε] ∧
      threeRegionFlow m k ρ μ ε hρ hμ t p₀ ∈ threeRegionSlowAttracting m ρ ε := fun t ht ↦
    threeRegionFlow_eq_affineDriftCurve_left hρ hμ fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      have hst : ε * s ≤ ε * t₁ := mul_le_mul_of_nonneg_left (hs.2.trans ht.2) hε.le
      have hεt₁ : ε * t₁ = ρ - r := by dsimp [t₁]; field_simp [hε.ne']
      linarith
  have hpA : threeRegionFlow m k ρ μ ε hρ hμ t₁ p₀ = threeRegionPointA m ρ ε := by
    have h := (hleft t₁ ⟨ht₁_nn, le_rfl⟩).1
    have hεt₁ : r + ε * t₁ = ρ := by dsimp [t₁]; field_simp [hε.ne']; ring
    rw [h, hεt₁, threeRegionPointA_def]
  have hml : 0 < m + threeRegionSlope m k ρ μ := threeRegionSlope_add_left_pos hρ hμ hmk
  obtain ⟨⟨_, htHat_pos⟩, ⟨_, hl_abs, _⟩, _, _, hmk_conn⟩ := lemma_mk_connection hρ hμ hε
  obtain ⟨_, hmem_C, hflow_C⟩ := hmk_conn hml
  have hmid : ∀ s ∈ Icc 0 (connFlightTime ρ μ ε),
      threeRegionFlow m k ρ μ ε hρ hμ (t₁ + s) p₀ =
        threeRegionSolC (threeRegionSlope m k ρ μ) (threeRegionIntercept m k ρ μ) ε s
          (threeRegionPointA m ρ ε) := fun s hs ↦ by
    rw [add_comm t₁ s, Flow.map_add, hpA]
    exact threeRegionFlow_eq_threeRegionSolC_of_mem hρ hμ hl_abs
      fun q hq ↦ by
        rw [uIcc_of_le hs.1] at hq
        exact hmem_C q ⟨hq.1, hq.2.trans hs.2⟩
  have htc : threeRegionFlow m k ρ μ ε hρ hμ t_c p₀ = threeRegionPointR k μ ε := by
    dsimp [t_c]; rw [add_comm t₁ _, Flow.map_add, hpA]; exact hflow_C
  have hright : ∀ t ≥ t_c,
      threeRegionFlow m k ρ μ ε hρ hμ t p₀ ∈ threeRegionSlowRepelling k μ ε ∧
      threeRegionFlow m k ρ μ ε hρ hμ t p₀ =
        twoRegionSlicePointR k ((threeRegionPointR k μ ε) 2) ε (t - t_c) := fun t ht ↦ by
    have hsplit : t = (t - t_c) + t_c := by ring
    rw [hsplit, Flow.map_add, htc, sub_add_cancel]
    have hpR_eq : threeRegionPointR k μ ε =
        WithLp.toLp 2 ![μ, k * μ - ε, μ - k * ε] := threeRegionPointR_def k μ ε
    rw [hpR_eq]
    have haff := threeRegionFlow_eq_affineDriftCurve_right (m := m) (k := k) (ε := ε)
      (r := μ) (t := t - t_c) hρ hμ fun s hs ↦ by
        rw [uIcc_of_le (sub_nonneg.2 ht)] at hs; nlinarith [hs.1, hε.le]
    refine ⟨haff.2, haff.1.trans ?_⟩
    rw [slicePointR_def]; apply euclideanThree_ext <;> (dsimp; ring)
  refine ⟨hp₀_mem, fun t ht ↦ (hleft t ht).2, hpA,
    fun s hs ↦ (hmid s hs) ▸ hmem_C s hs, htc, fun t ht ↦ ?_, fun δ hδ ↦ ?_, ?_⟩
  · obtain ⟨hmemR, heqR⟩ := hright t ht
    have hinf0 : Metric.infDist (threeRegionFlow m k ρ μ ε hρ hμ t p₀)
        (threeRegionSlowRepelling k μ ε) = 0 := Metric.infDist_zero_of_mem hmemR
    exact ⟨hmemR, heqR, hinf0, fun δ hδ ↦ hinf0.symm ▸ hδ⟩
  · ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
    intro ht
    have hmemR := (hright t ht).1
    rwa [Metric.infDist_zero_of_mem hmemR]
  · have hlin : Tendsto (fun t : ℝ ↦ p₀ 2 + ε * t) atTop atTop :=
      tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop hε)
    exact hlin.congr fun t ↦ (threeRegionFlow_apply_two m k ρ μ ε t hρ hμ p₀).symm

/-- **Uniform `ε → 0^+` realization of Theorem 2(a)**: along the `ε`-scaled thresholds
`ρ(ε) = ε * ρ₁`, `μ(ε) = ε * μ₁` (`ρ₁ < 0 < μ₁`), the connection slopes `m₀ = connSlopeM (ε*ρ₁)
(ε*μ₁) ε` and `k₀ = connSlopeK (ε*ρ₁) (ε*μ₁) ε` and central flight time `tHat` are independent of
`ε > 0`; whenever `0 < m₀ + k₀`, the trajectory from `threeRegionPointA m₀ (ε*ρ₁) ε` enters and
stays on `threeRegionSlowRepelling k₀ (ε*μ₁) ε` for all `t ≥ tHat` for every `ε > 0`. -/
theorem theorem_threeRegion_unbounded_delay_small_eps {ρ₁ μ₁ : ℝ}
    (hρ₁ : ρ₁ < 0) (hμ₁ : 0 < μ₁)
    (hgap : Real.sqrt (connParamA ρ₁ μ₁) < μ₁ - ρ₁) :
    let m₀ := connSlopeM ρ₁ μ₁ 1
    let k₀ := connSlopeK ρ₁ μ₁ 1
    let tHat := Real.sqrt (connParamA ρ₁ μ₁)
    0 < m₀ + k₀ ∧
    ∀ {ε : ℝ} (hε : 0 < ε),
      let ρ := ε * ρ₁
      let μ := ε * μ₁
      connSlopeM ρ μ ε = m₀ ∧ connSlopeK ρ μ ε = k₀ ∧
      (∀ t ≥ tHat,
        threeRegionFlow m₀ k₀ ρ μ ε (mul_neg_of_pos_of_neg hε hρ₁) (mul_pos hε hμ₁)
          t (threeRegionPointA m₀ ρ ε) ∈ threeRegionSlowRepelling k₀ μ ε ∧
        Metric.infDist
          (threeRegionFlow m₀ k₀ ρ μ ε (mul_neg_of_pos_of_neg hε hρ₁) (mul_pos hε hμ₁)
            t (threeRegionPointA m₀ ρ ε))
          (threeRegionSlowRepelling k₀ μ ε) = 0) := by
  intro m₀ k₀ tHat
  have hA_eq : ∀ {ε : ℝ}, 0 < ε → connParamA (ε * ρ₁) (ε * μ₁) = connParamA ρ₁ μ₁ :=
    fun {ε} hε ↦ by
      rw [connParamA_def, connParamA_def, mul_div_mul_left _ _ hε.ne']
  have hk_eq : ∀ {ε : ℝ}, 0 < ε → connSlopeK (ε * ρ₁) (ε * μ₁) ε = k₀ := fun {ε} hε ↦ by
    have hρ' : ε * ρ₁ < 0 := mul_neg_of_pos_of_neg hε hρ₁
    have hμ' : 0 < ε * μ₁ := mul_pos hε hμ₁
    have hμρ : μ₁ - ρ₁ ≠ 0 := (sub_pos.2 (hρ₁.trans hμ₁)).ne'
    rw [connSlopeK_eq hρ' hμ' hε.ne', hA_eq hε]
    dsimp [k₀]
    rw [connSlopeK_eq hρ₁ hμ₁ one_ne_zero]
    field_simp [hε.ne', hμρ]
  have hm_eq : ∀ {ε : ℝ}, 0 < ε → connSlopeM (ε * ρ₁) (ε * μ₁) ε = m₀ := fun {ε} hε ↦ by
    rw [connSlopeM_def, hk_eq hε, hA_eq hε,
      show (ε * μ₁ - ε * ρ₁) / ε = μ₁ - ρ₁ by field_simp [hε.ne']]
    dsimp [m₀]; rw [connSlopeM_def, div_one]
  have hmk : 0 < m₀ + k₀ := by
    have hsum : m₀ + k₀ = (μ₁ - ρ₁) - Real.sqrt (connParamA ρ₁ μ₁) := by
      dsimp [m₀]; rw [connSlopeM_def, div_one]; ring
    linarith
  refine ⟨hmk, fun {ε} hε ↦ ?_⟩
  have hρ' : ε * ρ₁ < 0 := mul_neg_of_pos_of_neg hε hρ₁
  have hμ' : 0 < ε * μ₁ := mul_pos hε hμ₁
  have hm' := hm_eq hε
  have hk' := hk_eq hε
  have hmk' : 0 < connSlopeM (ε * ρ₁) (ε * μ₁) ε + connSlopeK (ε * ρ₁) (ε * μ₁) ε := by
    rwa [hm', hk']
  have hthm := theorem_threeRegion_unbounded_delay hρ' hμ' hε (le_refl (ε * ρ₁)) hmk'
  have ht₁ : (ε * ρ₁ - ε * ρ₁) / ε = 0 := by simp
  have htc : (ε * ρ₁ - ε * ρ₁) / ε + connFlightTime (ε * ρ₁) (ε * μ₁) ε = tHat := by
    rw [ht₁, zero_add, (connFlightTime_eq_sqrt (ε * ρ₁) (ε * μ₁) ε).1, hA_eq hε]
  refine ⟨hm', hk', fun t ht ↦ ?_⟩
  have h1 := hthm.2.2.2.2.2.1 t (by rwa [htc])
  have hp0 : (WithLp.toLp 2 ![ε * ρ₁, -m₀ * (ε * ρ₁) - ε, ε * ρ₁ + m₀ * ε] :
      EuclideanSpace ℝ (Fin 3)) = threeRegionPointA m₀ (ε * ρ₁) ε := rfl
  have hflow_eq : threeRegionFlow m₀ k₀ (ε * ρ₁) (ε * μ₁) ε hρ' hμ' t
      (threeRegionPointA m₀ (ε * ρ₁) ε) =
      threeRegionFlow (connSlopeM (ε * ρ₁) (ε * μ₁) ε) (connSlopeK (ε * ρ₁) (ε * μ₁) ε)
        (ε * ρ₁) (ε * μ₁) ε hρ' hμ' t
        (WithLp.toLp 2 ![ε * ρ₁,
          -connSlopeM (ε * ρ₁) (ε * μ₁) ε * (ε * ρ₁) - ε,
          ε * ρ₁ + connSlopeM (ε * ρ₁) (ε * μ₁) ε * ε]) := by
    congr 1 <;> simp only [hm', hk']
    rw [hp0]
  rw [hflow_eq, ← hk']
  exact ⟨h1.1, h1.2.2.1⟩

/-! ### 3. Canonical switching times and genuine `threeRegionFlow` Theorem 2 -/

/-- Left-zone crossing time `s_L(z_i)` at which the `threeRegionFlow` trajectory from
`twoRegionEntryCurveCorrected m ε δ zᵢ` hits `{x = ρ}`. -/
noncomputable def threeRegionWayInTime (m ρ ε δ zᵢ : ℝ) : ℝ :=
  twoRegionWayInTime m ε δ (zᵢ - ρ)

/-- Central-strip flight time `t_c(z_i)` after crossing `{x = ρ}` to reach `{x = μ}` under
`threeRegionFlow`. -/
noncomputable def threeRegionCentralTime (m k ρ μ ε δ : ℝ) (hρ : ρ < 0) (hμ : 0 < μ)
    (zᵢ : ℝ) : ℝ :=
  sInf { t : ℝ | 0 ≤ t ∧ μ ≤ (threeRegionFlow m k ρ μ ε hρ hμ
    (threeRegionWayInTime m ρ ε δ zᵢ + t) (twoRegionEntryCurveCorrected m ε δ zᵢ)) 0 }

/-- Right-zone exit time `t_o(z_i)` after crossing `{x = μ}` until the horizontal-slice
distance to the repelling slow manifold reaches `δ`. -/
noncomputable def threeRegionWayOutTime (m k ρ μ ε δ : ℝ) (hρ : ρ < 0) (hμ : 0 < μ)
    (zᵢ : ℝ) : ℝ :=
  sInf { t : ℝ | 0 < t ∧ dist
    (threeRegionFlow m k ρ μ ε hρ hμ
      (threeRegionWayInTime m ρ ε δ zᵢ + threeRegionCentralTime m k ρ μ ε δ hρ hμ zᵢ + t)
      (twoRegionEntryCurveCorrected m ε δ zᵢ))
    (twoRegionSlicePointR k ((threeRegionFlow m k ρ μ ε hρ hμ
      (threeRegionWayInTime m ρ ε δ zᵢ + threeRegionCentralTime m k ρ μ ε δ hρ hμ zᵢ)
      (twoRegionEntryCurveCorrected m ε δ zᵢ)) 2) ε t) = δ }

/-- **Theorem 2 (`\label{thm:3r.simple}`, `\eqref{eq.z1_z2}`, lines 463–483)**:
along genuine `threeRegionFlow` trajectories starting on the exact `\delta`-distance left
tubular entry segment `twoRegionEntryCurveCorrected m ε δ zᵢ` as `zᵢ → -∞` (with connection
slopes `m = connSlopeM ρ μ ε ∈ (0, 2)` and `k = connSlopeK ρ μ ε ∈ (0, 2)`):
1. eventually the trajectory crosses all three zones sequentially via `s_L(zᵢ)`, `t_c(zᵢ)`, and
   `t_o(zᵢ)`, staying in `{x ≤ ρ}`, `[ρ, μ]`, and `{μ ≤ x}` respectively, exiting onto the
   `δ`-slice around `threeRegionSlowRepelling k μ ε`;
2. `s_L → +∞`, `p_ρ → threeRegionPointA m ρ ε`, `t_c → connFlightTime ρ μ ε`,
   `p_μ → threeRegionPointR k μ ε`, `t_o → +∞`, and `dL0, dR0 → 0`;
3. `|dR0 - |ρ / μ| * dL0| ≤ C_err * dL0^2` is derived directly from `threeRegionSolC`, giving
   `dR0 / dL0 → |ρ / μ|`;
4. `(z_o - z_μ) / (z_ρ - z_i) → m / k`, `z_o / (-z_i) → m / k`, both errors relative to the
   affine line `(m / k) * (-z_i) - (2 * ε / k) * ln |ρ / μ|` are `O(1)` at `atBot`, and
   subtracting Lemma 2's oscillatory `D`/`C` factors yields `Tendsto ... atBot (𝓝 0)`. -/
theorem theorem_threeRegion_wayIn_wayOut {ρ μ ε δ : ℝ}
    (hρ : ρ < 0) (hμ : 0 < μ) (hε : 0 < ε) (hδ : 0 < δ)
    (hm0 : 0 < connSlopeM ρ μ ε) (hm2 : connSlopeM ρ μ ε < 2)
    (hk0 : 0 < connSlopeK ρ μ ε) (hk2 : connSlopeK ρ μ ε < 2) :
    let m := connSlopeM ρ μ ε
    let k := connSlopeK ρ μ ε
    let entry : ℝ → EuclideanSpace ℝ (Fin 3) := twoRegionEntryCurveCorrected m ε δ
    let s_L : ℝ → ℝ := threeRegionWayInTime m ρ ε δ
    let p_ρ : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun zᵢ ↦ threeRegionFlow m k ρ μ ε hρ hμ (s_L zᵢ) (entry zᵢ)
    let t_c : ℝ → ℝ := threeRegionCentralTime m k ρ μ ε δ hρ hμ
    let p_μ : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun zᵢ ↦ threeRegionFlow m k ρ μ ε hρ hμ (s_L zᵢ + t_c zᵢ) (entry zᵢ)
    let t_o : ℝ → ℝ := threeRegionWayOutTime m k ρ μ ε δ hρ hμ
    let p_o : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun zᵢ ↦ threeRegionFlow m k ρ μ ε hρ hμ (s_L zᵢ + t_c zᵢ + t_o zᵢ) (entry zᵢ)
    let z_ρ : ℝ → ℝ := fun zᵢ ↦ (p_ρ zᵢ) 2
    let z_μ : ℝ → ℝ := fun zᵢ ↦ (p_μ zᵢ) 2
    let z_o : ℝ → ℝ := fun zᵢ ↦ (p_o zᵢ) 2
    let dL0 : ℝ → ℝ := fun zᵢ ↦ dist (p_ρ zᵢ) (twoRegionSlicePointL m (z_ρ zᵢ) ε 0)
    let dR0 : ℝ → ℝ := fun zᵢ ↦ dist (p_μ zᵢ) (twoRegionSlicePointR k (z_μ zᵢ) ε 0)
    (∃ C_err > 0,
      (∀ᶠ zᵢ in atBot,
        dist (entry zᵢ) (twoRegionSlicePointL m zᵢ ε 0) = δ ∧
        twoRegionSlicePointL m zᵢ ε 0 ∈ threeRegionSlowAttracting m ρ ε ∧
        0 < s_L zᵢ ∧
        (∀ s ∈ Icc 0 (s_L zᵢ), (threeRegionFlow m k ρ μ ε hρ hμ s (entry zᵢ)) 0 ≤ ρ) ∧
        (p_ρ zᵢ) 0 = ρ ∧
        0 < t_c zᵢ ∧
        (∀ s ∈ Icc 0 (t_c zᵢ),
          (threeRegionFlow m k ρ μ ε hρ hμ (s_L zᵢ + s) (entry zᵢ)) 0 ∈ Icc ρ μ) ∧
        (p_μ zᵢ) 0 = μ ∧
        0 < t_o zᵢ ∧
        (∀ s ∈ Icc 0 (t_o zᵢ),
          μ ≤ (threeRegionFlow m k ρ μ ε hρ hμ (s_L zᵢ + t_c zᵢ + s) (entry zᵢ)) 0) ∧
        dist (p_o zᵢ) (twoRegionSlicePointR k (z_μ zᵢ) ε (t_o zᵢ)) = δ ∧
        twoRegionSlicePointR k (z_μ zᵢ) ε (t_o zᵢ) ∈ threeRegionSlowRepelling k μ ε ∧
        0 < dL0 zᵢ ∧ 0 < dR0 zᵢ ∧
        |dR0 zᵢ - |ρ / μ| * dL0 zᵢ| ≤ C_err * dL0 zᵢ ^ 2 ∧
        z_ρ zᵢ = zᵢ + ε * s_L zᵢ ∧
        z_μ zᵢ = z_ρ zᵢ + ε * t_c zᵢ ∧
        z_o zᵢ = z_μ zᵢ + ε * t_o zᵢ)) ∧
    Tendsto s_L atBot atTop ∧
    Tendsto p_ρ atBot (𝓝 (threeRegionPointA m ρ ε)) ∧
    Tendsto z_ρ atBot (𝓝 (ρ + m * ε)) ∧
    Tendsto t_c atBot (𝓝 (connFlightTime ρ μ ε)) ∧
    Tendsto p_μ atBot (𝓝 (threeRegionPointR k μ ε)) ∧
    Tendsto z_μ atBot (𝓝 (μ - k * ε)) ∧
    Tendsto t_o atBot atTop ∧
    Tendsto dL0 atBot (𝓝 0) ∧
    Tendsto dR0 atBot (𝓝 0) ∧
    Tendsto (fun zᵢ ↦ dR0 zᵢ / dL0 zᵢ) atBot (𝓝 |ρ / μ|) ∧
    Tendsto (fun zᵢ ↦ (z_o zᵢ - z_μ zᵢ) / (z_ρ zᵢ - zᵢ)) atBot (𝓝 (m / k)) ∧
    Tendsto (fun zᵢ ↦ z_o zᵢ / (-zᵢ)) atBot (𝓝 (m / k)) ∧
    (fun zᵢ ↦ (z_o zᵢ - z_μ zᵢ) -
      ((m / k) * (z_ρ zᵢ - zᵢ) - (2 * ε / k) * Real.log |ρ / μ|)) =O[atBot]
      (fun _ : ℝ ↦ (1 : ℝ)) ∧
    (fun zᵢ ↦ z_o zᵢ - ((m / k) * (-zᵢ) - (2 * ε / k) * Real.log |ρ / μ|)) =O[atBot]
      (fun _ : ℝ ↦ (1 : ℝ)) ∧
    Tendsto (fun zᵢ ↦
      ((z_o zᵢ - z_μ zᵢ) - ((m / k) * (z_ρ zᵢ - zᵢ) - (2 * ε / k) * Real.log |ρ / μ|)) -
        (ε / k) * (Real.log (twoRegionModL m ε (-ε + δ) (m * ε) 0 /
            twoRegionModL m ε (-ε + δ) (m * ε) (s_L zᵢ)) -
          Real.log (twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) (t_o zᵢ) /
            twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) 0))) atBot (𝓝 0) := by
  intro m k entry s_L p_ρ t_c p_μ t_o p_o z_ρ z_μ z_o dL0 dR0
  have hsub_bot : Tendsto (fun zᵢ : ℝ ↦ zᵢ - ρ) atBot atBot :=
    Filter.tendsto_atBot.2 fun b ↦ (eventually_lt_atBot (b + ρ)).mono fun _ h ↦ by linarith
  obtain ⟨hs_L_raw, hev_L_raw, hp_L_raw⟩ :=
    twoRegionWayIn_crossing_eventually (k := k) hm0 hm2 hε hδ
  have hs_L_tend : Tendsto s_L atBot atTop := hs_L_raw.comp hsub_bot
  have hev_L : ∀ᶠ zᵢ in atBot,
      let w := twoRegionEntryCurveCorrected m ε δ (zᵢ - ρ)
      let t_s := s_L zᵢ
      0 < t_s ∧
      (∀ s ∈ Icc 0 t_s, (twoRegionSolL m ε s w) 0 ≤ 0 ∧
        twoRegionFlow m k ε s w = twoRegionSolL m ε s w) ∧
      (twoRegionFlow m k ε t_s w) 0 = 0 := hsub_bot.eventually hev_L_raw
  have hshiftL_cont : Continuous (shiftL m ρ) := by
    have h0 : Continuous (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0).continuous
    have h1 : Continuous (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1).continuous
    have h2 : Continuous (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2).continuous
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact h0.add continuous_const
    · exact h1.sub continuous_const
    · exact h2.add continuous_const
  have hp_L_tend : Tendsto (fun zᵢ ↦ shiftL m ρ (twoRegionFlow m k ε (s_L zᵢ)
      (twoRegionEntryCurveCorrected m ε δ (zᵢ - ρ)))) atBot (𝓝 (threeRegionPointA m ρ ε)) := by
    rw [← shiftL_pointA m ρ ε]
    exact hshiftL_cont.continuousAt.tendsto.comp (hp_L_raw.comp hsub_bot)
  have hev_left_zone : ∀ᶠ zᵢ in atBot,
      dist (entry zᵢ) (twoRegionSlicePointL m zᵢ ε 0) = δ ∧
      twoRegionSlicePointL m zᵢ ε 0 ∈ threeRegionSlowAttracting m ρ ε ∧
      0 < s_L zᵢ ∧
      (∀ s ∈ Icc 0 (s_L zᵢ),
        threeRegionFlow m k ρ μ ε hρ hμ s (entry zᵢ) =
          shiftL m ρ (twoRegionSolL m ε s (twoRegionEntryCurveCorrected m ε δ (zᵢ - ρ))) ∧
        (threeRegionFlow m k ρ μ ε hρ hμ s (entry zᵢ)) 0 ≤ ρ) ∧
      (p_ρ zᵢ) 0 = ρ ∧
      p_ρ zᵢ = shiftL m ρ (twoRegionFlow m k ε (s_L zᵢ)
        (twoRegionEntryCurveCorrected m ε δ (zᵢ - ρ))) ∧
      z_ρ zᵢ = zᵢ + ε * s_L zᵢ ∧
      dL0 zᵢ = δ * Real.exp (-m / 2 * s_L zᵢ) *
        (Real.sqrt (twoRegionModL m ε (-ε + δ) (m * ε) (s_L zᵢ)) /
          Real.sqrt (twoRegionModL m ε (-ε + δ) (m * ε) 0)) ∧
      0 < dL0 zᵢ := by
    filter_upwards [eventually_lt_atBot (ρ + m * ε), hev_L] with zᵢ hz_lt ⟨ht_s, hL_mem, hcross⟩
    have hdist0 : dist (entry zᵢ) (twoRegionSlicePointL m zᵢ ε 0) = δ := by
      rw [dist_twoRegionEntryCurveCorrected_slicePointL, abs_of_pos hδ]
    have hmemS : twoRegionSlicePointL m zᵢ ε 0 ∈ threeRegionSlowAttracting m ρ ε := by
      rw [threeRegionSlowAttracting_def]
      refine ⟨?_, ?_, ?_⟩
      · change zᵢ + ε * 0 - m * ε ≤ ρ; linarith
      · change -m * (zᵢ + ε * 0 - m * ε) - ε = -m * (zᵢ + ε * 0 - m * ε) - ε; rfl
      · change zᵢ + ε * 0 = (zᵢ + ε * 0 - m * ε) + m * ε; ring
    have hflowL : ∀ s ∈ Icc 0 (s_L zᵢ),
        threeRegionFlow m k ρ μ ε hρ hμ s (entry zᵢ) =
          shiftL m ρ (twoRegionSolL m ε s (twoRegionEntryCurveCorrected m ε δ (zᵢ - ρ))) ∧
        (threeRegionFlow m k ρ μ ε hρ hμ s (entry zᵢ)) 0 ≤ ρ := fun s hs ↦ by
      dsimp [entry]
      rw [← shiftL_entryCurve m ρ ε δ zᵢ]
      have hsh := threeRegionFlow_shiftL (k := k) (ε := ε) hρ hμ
        (twoRegionEntryCurveCorrected m ε δ (zᵢ - ρ)) fun r hr ↦ by
          rw [uIcc_of_le hs.1] at hr
          have hr' := hL_mem r ⟨hr.1, hr.2.trans hs.2⟩
          rw [hr'.2]; exact hr'.1
      have hsol := (hL_mem s hs).2
      rw [hsh, hsol]
      refine ⟨rfl, ?_⟩
      change (twoRegionSolL m ε s (twoRegionEntryCurveCorrected m ε δ (zᵢ - ρ))) 0 + ρ ≤ ρ
      linarith [(hL_mem s hs).1]
    have hp_eq : p_ρ zᵢ = shiftL m ρ (twoRegionFlow m k ε (s_L zᵢ)
        (twoRegionEntryCurveCorrected m ε δ (zᵢ - ρ))) := by
      dsimp [p_ρ]
      rw [(hflowL (s_L zᵢ) ⟨ht_s.le, le_rfl⟩).1, (hL_mem (s_L zᵢ) ⟨ht_s.le, le_rfl⟩).2]
    have hp0 : (p_ρ zᵢ) 0 = ρ := by
      rw [hp_eq]
      change (twoRegionFlow m k ε (s_L zᵢ) (twoRegionEntryCurveCorrected m ε δ (zᵢ - ρ))) 0 + ρ = ρ
      linarith [hcross]
    have hzρ_eq : z_ρ zᵢ = zᵢ + ε * s_L zᵢ := by
      dsimp [z_ρ, p_ρ]; rw [threeRegionFlow_apply_two]; rfl
    have hdL_eq : dL0 zᵢ = δ * Real.exp (-m / 2 * s_L zᵢ) *
        (Real.sqrt (twoRegionModL m ε (-ε + δ) (m * ε) (s_L zᵢ)) /
          Real.sqrt (twoRegionModL m ε (-ε + δ) (m * ε) 0)) := by
      dsimp [dL0, p_ρ]
      rw [(hflowL (s_L zᵢ) ⟨ht_s.le, le_rfl⟩).1, hzρ_eq]
      have hz2 : (twoRegionSolL m ε (s_L zᵢ) (twoRegionEntryCurveCorrected m ε δ (zᵢ - ρ))) 2 =
          (zᵢ - ρ) + ε * s_L zᵢ := rfl
      rw [← show (zᵢ - ρ) + ε * s_L zᵢ + ρ = zᵢ + ε * s_L zᵢ by ring, ← hz2,
        ← shiftL_slicePointL m ρ, dist_shiftL]
      have hsol2 : (twoRegionEntryCurveCorrected m ε δ (zᵢ - ρ)) 2 + ε * s_L zᵢ =
          (twoRegionSolL m ε (s_L zᵢ) (twoRegionEntryCurveCorrected m ε δ (zᵢ - ρ))) 2 := rfl
      have hslice : twoRegionSlicePointL m
          ((twoRegionSolL m ε (s_L zᵢ) (twoRegionEntryCurveCorrected m ε δ (zᵢ - ρ))) 2) ε 0 =
          twoRegionSlicePointL m
            ((twoRegionEntryCurveCorrected m ε δ (zᵢ - ρ)) 2) ε (s_L zᵢ) := by
        rw [← hsol2]; apply euclideanThree_ext <;> simp [slicePointL_def]
      rw [hslice, ← distL_def, distL_entryCorrected_eq hm0 hm2 hδ]
    have hmD0 : 0 < twoRegionModL m ε (-ε + δ) (m * ε) 0 := by
      linarith [(twoRegionModL_bounds hm0 hm2 ε (-ε + δ) (m * ε) 0).1]
    have hmDs : 0 < twoRegionModL m ε (-ε + δ) (m * ε) (s_L zᵢ) := by
      linarith [(twoRegionModL_bounds hm0 hm2 ε (-ε + δ) (m * ε) (s_L zᵢ)).1]
    have hdL_pos : 0 < dL0 zᵢ := by
      rw [hdL_eq]; exact mul_pos (mul_pos hδ (Real.exp_pos _))
        (div_pos (Real.sqrt_pos.2 hmDs) (Real.sqrt_pos.2 hmD0))
    exact ⟨hdist0, hmemS, ht_s, hflowL, hp0, hp_eq, hzρ_eq, hdL_eq, hdL_pos⟩
  have hp_ρ_tend : Tendsto p_ρ atBot (𝓝 (threeRegionPointA m ρ ε)) :=
    hp_L_tend.congr' (hev_left_zone.mono fun _ h ↦ h.2.2.2.2.2.1.symm)
  have hz_ρ_tend : Tendsto z_ρ atBot (𝓝 (ρ + m * ε)) := by
    have h2 : Continuous (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2).continuous
    have ht : Tendsto (fun zᵢ ↦ (p_ρ zᵢ) 2) atBot (𝓝 ((threeRegionPointA m ρ ε) 2)) :=
      h2.continuousAt.tendsto.comp hp_ρ_tend
    have h2eq : (threeRegionPointA m ρ ε) 2 = ρ + m * ε := by rw [threeRegionPointA_def]; rfl
    rwa [h2eq] at ht
  have hdL0_tend : Tendsto dL0 atBot (𝓝 0) := by
    have hpt_cont : Continuous (fun z : ℝ ↦ twoRegionSlicePointL m z ε 0) := by
      simp only [slicePointL_def]
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · change Continuous (fun z : ℝ ↦ z + ε * 0 - m * ε); fun_prop
      · change Continuous (fun z : ℝ ↦ -m * (z + ε * 0 - m * ε) - ε); fun_prop
      · change Continuous (fun z : ℝ ↦ z + ε * 0); fun_prop
    have hpt_tend : Tendsto (fun zᵢ ↦ twoRegionSlicePointL m (z_ρ zᵢ) ε 0) atBot
        (𝓝 (threeRegionPointA m ρ ε)) := by
      have heq : twoRegionSlicePointL m (ρ + m * ε) ε 0 = threeRegionPointA m ρ ε := by
        apply euclideanThree_ext <;> simp [slicePointL_def, threeRegionPointA_def]
      rw [← heq]
      exact hpt_cont.continuousAt.tendsto.comp hz_ρ_tend
    have hd := hp_ρ_tend.dist hpt_tend
    rw [dist_self] at hd
    exact hd
  obtain ⟨r₀, hr₀, τ₀, hτ₀, C_err, C_p, hCerr, hCp, hcentral⟩ :=
    central_strip_transfer_estimate hρ hμ hε hm0 hk0
  obtain ⟨r_R, hr_R, hright⟩ := right_zone_exit_confinement hk0 hk2 hε hδ
  set l := threeRegionSlope m k ρ μ
  set n := threeRegionIntercept m k ρ μ
  set tHat := connFlightTime ρ μ ε
  have hl_abs : |l| < 2 := (threeRegionSlope_conn_eq hρ hμ hε.ne').2.1
  set d_cut := min r₀ (min (|ρ / μ| / (2 * C_err)) (r_R / C_p))
  have hd_cut : 0 < d_cut := by
    have hrm : 0 < |ρ / μ| := abs_pos.2 (div_ne_zero hρ.ne hμ.ne')
    positivity
  have hev_dL_small : ∀ᶠ zᵢ in atBot, dL0 zᵢ < d_cut := hdL0_tend.eventually (gt_mem_nhds hd_cut)
  have hev_full : ∀ᶠ zᵢ in atBot,
      dist (entry zᵢ) (twoRegionSlicePointL m zᵢ ε 0) = δ ∧
      twoRegionSlicePointL m zᵢ ε 0 ∈ threeRegionSlowAttracting m ρ ε ∧
      0 < s_L zᵢ ∧
      (∀ s ∈ Icc 0 (s_L zᵢ), (threeRegionFlow m k ρ μ ε hρ hμ s (entry zᵢ)) 0 ≤ ρ) ∧
      (p_ρ zᵢ) 0 = ρ ∧
      0 < t_c zᵢ ∧
      (∀ s ∈ Icc 0 (t_c zᵢ),
        (threeRegionFlow m k ρ μ ε hρ hμ (s_L zᵢ + s) (entry zᵢ)) 0 ∈ Icc ρ μ) ∧
      (p_μ zᵢ) 0 = μ ∧
      |t_c zᵢ - tHat| ≤ C_p * dL0 zᵢ ∧
      dist (p_μ zᵢ) (threeRegionPointR k μ ε) ≤ C_p * dL0 zᵢ ∧
      0 < t_o zᵢ ∧
      (∀ s ∈ Icc 0 (t_o zᵢ),
        μ ≤ (threeRegionFlow m k ρ μ ε hρ hμ (s_L zᵢ + t_c zᵢ + s) (entry zᵢ)) 0) ∧
      dist (p_o zᵢ) (twoRegionSlicePointR k (z_μ zᵢ) ε (t_o zᵢ)) = δ ∧
      twoRegionSlicePointR k (z_μ zᵢ) ε (t_o zᵢ) ∈ threeRegionSlowRepelling k μ ε ∧
      0 < dL0 zᵢ ∧ 0 < dR0 zᵢ ∧
      |dR0 zᵢ - |ρ / μ| * dL0 zᵢ| ≤ C_err * dL0 zᵢ ^ 2 ∧
      z_ρ zᵢ = zᵢ + ε * s_L zᵢ ∧
      z_μ zᵢ = z_ρ zᵢ + ε * t_c zᵢ ∧
      z_o zᵢ = z_μ zᵢ + ε * t_o zᵢ ∧
      dL0 zᵢ = δ * Real.exp (-m / 2 * s_L zᵢ) *
        (Real.sqrt (twoRegionModL m ε (-ε + δ) (m * ε) (s_L zᵢ)) /
          Real.sqrt (twoRegionModL m ε (-ε + δ) (m * ε) 0)) ∧
      δ = dR0 zᵢ * Real.exp (k / 2 * t_o zᵢ) *
        (Real.sqrt (twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) (t_o zᵢ)) /
          Real.sqrt (twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) 0)) := by
    filter_upwards [hev_left_zone, hev_dL_small] with zᵢ
      ⟨hdist0, hmemS, ht_s, hflowL, hp0, _, hzρ_eq, hdL_eq, hdL_pos⟩ hd_sm
    obtain ⟨t_c', ht_c'_mem, hsol_Icc, hsol_lt, hsol_μ, htc_diff, hdistR_p, hdR_est⟩ :=
      hcentral (p_ρ zᵢ) hp0 (hd_sm.trans_le (min_le_left _ _))
    have hflowC : ∀ s ∈ Icc 0 t_c',
        threeRegionFlow m k ρ μ ε hρ hμ (s_L zᵢ + s) (entry zᵢ) =
          threeRegionSolC l n ε s (p_ρ zᵢ) := fun s hs ↦ by
      rw [add_comm (s_L zᵢ) s, Flow.map_add]
      exact threeRegionFlow_eq_threeRegionSolC_of_mem hρ hμ hl_abs fun r hr ↦ by
        rw [uIcc_of_le hs.1] at hr; exact hsol_Icc r ⟨hr.1, hr.2.trans hs.2⟩
    have ht_c_eq : t_c zᵢ = t_c' := by
      refine le_antisymm ?_ ?_
      · exact csInf_le ⟨0, fun _ h ↦ h.1⟩
          ⟨ht_c'_mem.1.le, by rw [hflowC t_c' ⟨ht_c'_mem.1.le, le_rfl⟩]; exact hsol_μ.ge⟩
      · refine le_csInf ⟨t_c', ht_c'_mem.1.le,
          by rw [hflowC t_c' ⟨ht_c'_mem.1.le, le_rfl⟩]; exact hsol_μ.ge⟩ fun s hs ↦ ?_
        by_contra! hlt
        change 0 ≤ s ∧ μ ≤ (threeRegionFlow m k ρ μ ε hρ hμ (s_L zᵢ + s) (entry zᵢ)) 0 at hs
        rw [hflowC s ⟨hs.1, hlt.le⟩] at hs
        linarith [hs.2, hsol_lt s ⟨hs.1, hlt⟩]
    rw [← ht_c_eq] at ht_c'_mem hsol_Icc hsol_μ htc_diff hdistR_p hdR_est hflowC
    have hp_μ_eq : p_μ zᵢ = threeRegionSolC l n ε (t_c zᵢ) (p_ρ zᵢ) :=
      hflowC (t_c zᵢ) ⟨ht_c'_mem.1.le, le_rfl⟩
    have hp_μ0 : (p_μ zᵢ) 0 = μ := by rw [hp_μ_eq]; exact hsol_μ
    rw [← hp_μ_eq] at hdistR_p hdR_est
    change dist (p_μ zᵢ) (threeRegionPointR k μ ε) ≤ C_p * dL0 zᵢ at hdistR_p
    change |dR0 zᵢ - |ρ / μ| * dL0 zᵢ| ≤ C_err * dL0 zᵢ ^ 2 at hdR_est
    have hz_μ_eq : z_μ zᵢ = z_ρ zᵢ + ε * t_c zᵢ := by
      dsimp [z_μ, p_μ, z_ρ]; rw [add_comm (s_L zᵢ) _, Flow.map_add, threeRegionFlow_apply_two]
    have hdR_pos : 0 < dR0 zᵢ := by
      have hdL_cut : dL0 zᵢ < |ρ / μ| / (2 * C_err) :=
        hd_sm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hcerr_dL : C_err * dL0 zᵢ < |ρ / μ| / 2 := by
        have h1 := mul_lt_mul_of_pos_left hdL_cut hCerr
        rwa [show C_err * (|ρ / μ| / (2 * C_err)) = |ρ / μ| / 2 by field_simp [hCerr.ne']] at h1
      have hsq : C_err * dL0 zᵢ ^ 2 < (|ρ / μ| / 2) * dL0 zᵢ := by
        nlinarith [mul_lt_mul_of_pos_right hcerr_dL hdL_pos]
      have hlo := (abs_le.1 hdR_est).1
      have hhalf : |ρ / μ| * dL0 zᵢ = 2 * ((|ρ / μ| / 2) * dL0 zᵢ) := by ring
      have hpos_half : 0 < (|ρ / μ| / 2) * dL0 zᵢ :=
        mul_pos (half_pos (abs_pos.2 (div_ne_zero hρ.ne hμ.ne'))) hdL_pos
      linarith
    let q : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![(p_μ zᵢ) 0 - μ, (p_μ zᵢ) 1 - k * μ, (p_μ zᵢ) 2 - μ]
    have hq0 : q 0 = 0 := by simp [q, hp_μ0]
    have hshift_q : shiftR k μ q = p_μ zᵢ :=
      euclideanThree_ext (by simp [q, shiftR_def]) (by simp [q, shiftR_def])
        (by simp [q, shiftR_def])
    have hq_dist : dist q (twoRegionPointR k ε) < r_R := by
      rw [← dist_shiftR k μ, hshift_q, shiftR_pointR]
      have hd1 : dL0 zᵢ < r_R / C_p := hd_sm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hd2 : C_p * dL0 zᵢ < r_R := (lt_div_iff₀' hCp).1 hd1
      exact hdistR_p.trans_lt hd2
    have hq_d0 : twoRegionDistR k ε 0 q = dR0 zᵢ := by
      have hz_μ_q : z_μ zᵢ = q 2 + μ := by dsimp [z_μ]; rw [← hshift_q]; rfl
      rw [distR_def, twoRegionSolR_zero, ← dist_shiftR k μ, shiftR_slicePointR, ← hz_μ_q,
        hshift_q]
    have hq_ne : q ≠ twoRegionPointR k ε := fun h ↦ by
      rw [h] at hq_d0
      have hz0 : twoRegionDistR k ε 0 (twoRegionPointR k ε) = 0 := by
        rw [distR_def, twoRegionSolR_zero]
        have hpeq : twoRegionSlicePointR k ((twoRegionPointR k ε) 2) ε 0 = twoRegionPointR k ε := by
          apply euclideanThree_ext <;> simp [slicePointR_def, pointR_def]
        rw [hpeq, dist_self]
      linarith
    obtain ⟨ht_o_pos, ht_o_eq, hd_Ico, hmemR, hpos_z, hd_formula⟩ :=
      hright q hq0 hq_ne hq_dist
    have hflowR : ∀ s ∈ Icc 0 (sInf { s : ℝ | 0 < s ∧ twoRegionDistR k ε s q = δ }),
        threeRegionFlow m k ρ μ ε hρ hμ (s_L zᵢ + t_c zᵢ + s) (entry zᵢ) =
          shiftR k μ (twoRegionSolR k ε s q) ∧
        μ ≤ (threeRegionFlow m k ρ μ ε hρ hμ (s_L zᵢ + t_c zᵢ + s) (entry zᵢ)) 0 :=
      fun s hs ↦ by
        have hsh := threeRegionFlow_shiftR (m := m) (k := k) (ε := ε) hρ hμ q fun r hr ↦ by
          rw [uIcc_of_le hs.1] at hr
          have hr_sol := hmemR r ⟨hr.1, hr.2.trans hs.2⟩
          rwa [twoRegionFlow_eq_twoRegionSolR_of_mem hk0 hk2 fun u hu ↦ by
            rw [uIcc_of_le hr.1] at hu
            exact hmemR u ⟨hu.1, hu.2.trans (hr.2.trans hs.2)⟩]
        have hsol := twoRegionFlow_eq_twoRegionSolR_of_mem (m := m) hk0 hk2 fun r hr ↦ by
          rw [uIcc_of_le hs.1] at hr; exact hmemR r ⟨hr.1, hr.2.trans hs.2⟩
        have heqR : threeRegionFlow m k ρ μ ε hρ hμ s (shiftR k μ q) =
            shiftR k μ (twoRegionSolR k ε s q) := hsh.trans (congrArg (shiftR k μ) hsol)
        rw [add_comm (s_L zᵢ + t_c zᵢ) s, Flow.map_add]
        change threeRegionFlow m k ρ μ ε hρ hμ s (p_μ zᵢ) = _ ∧
          μ ≤ (threeRegionFlow m k ρ μ ε hρ hμ s (p_μ zᵢ)) 0
        rw [← hshift_q, heqR]
        refine ⟨rfl, ?_⟩
        change μ ≤ (twoRegionSolR k ε s q) 0 + μ
        linarith [hmemR s hs]
    have hdist_match : ∀ s ∈ Icc 0 (sInf { s : ℝ | 0 < s ∧ twoRegionDistR k ε s q = δ }),
        dist (threeRegionFlow m k ρ μ ε hρ hμ (s_L zᵢ + t_c zᵢ + s) (entry zᵢ))
          (twoRegionSlicePointR k (z_μ zᵢ) ε s) = twoRegionDistR k ε s q := fun s hs ↦ by
      rw [(hflowR s hs).1]
      have hz2 : z_μ zᵢ = q 2 + μ := by dsimp [z_μ]; rw [← hshift_q]; rfl
      rw [hz2, ← shiftR_slicePointR k μ (q 2) ε s, dist_shiftR, distR_def]
    set t_o' := sInf { s : ℝ | 0 < s ∧ twoRegionDistR k ε s q = δ }
    have ht_o_eq' : t_o zᵢ = t_o' := by
      refine le_antisymm ?_ ?_
      · exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩
          ⟨ht_o_pos, (hdist_match t_o' ⟨ht_o_pos.le, le_rfl⟩).trans ht_o_eq⟩
      · refine le_csInf ⟨t_o', ht_o_pos,
            (hdist_match t_o' ⟨ht_o_pos.le, le_rfl⟩).trans ht_o_eq⟩ fun s hs ↦ ?_
        by_contra! hlt
        have hlt_dist := hd_Ico s ⟨hs.1.le, hlt⟩
        rw [← hdist_match s ⟨hs.1.le, hlt.le⟩] at hlt_dist
        exact hlt_dist.ne hs.2
    rw [← ht_o_eq'] at ht_o_pos ht_o_eq hpos_z hd_formula hflowR hdist_match
    have hz_o_eq : z_o zᵢ = z_μ zᵢ + ε * t_o zᵢ := by
      dsimp [z_o, p_o, z_μ, p_μ]
      rw [add_comm (s_L zᵢ + t_c zᵢ) (t_o zᵢ), Flow.map_add, threeRegionFlow_apply_two]
    have hslice_mem : twoRegionSlicePointR k (z_μ zᵢ) ε (t_o zᵢ) ∈
        threeRegionSlowRepelling k μ ε := by
      rw [threeRegionSlowRepelling_def]
      have h0 : (twoRegionSlicePointR k (z_μ zᵢ) ε (t_o zᵢ)) 0 =
          q 2 + μ + k * ε + ε * t_o zᵢ := by
        have hz2 : z_μ zᵢ = q 2 + μ := by dsimp [z_μ]; rw [← hshift_q]; rfl
        simp [slicePointR_def, hz2]; ring
      refine ⟨by linarith [h0, hpos_z], ?_, ?_⟩
      · simp [slicePointR_def]
      · simp [slicePointR_def]
    rw [hq_d0] at hd_formula
    exact ⟨hdist0, hmemS, ht_s, fun s hs ↦ (hflowL s hs).2, hp0, ht_c'_mem.1,
      fun s hs ↦ (hflowC s hs) ▸ hsol_Icc s hs, hp_μ0, htc_diff, hdistR_p,
      ht_o_pos, fun s hs ↦ (hflowR s hs).2,
      (hdist_match (t_o zᵢ) ⟨ht_o_pos.le, le_rfl⟩).trans ht_o_eq, hslice_mem,
      hdL_pos, hdR_pos, hdR_est, hzρ_eq, hz_μ_eq, hz_o_eq, hdL_eq, hd_formula⟩
  have ht_c_tend : Tendsto t_c atBot (𝓝 tHat) := by
    rw [Metric.tendsto_nhds]
    intro r hr
    filter_upwards [hev_full, hdL0_tend.eventually (Metric.ball_mem_nhds 0 (div_pos hr hCp))]
      with zᵢ hz hf
    rw [Real.dist_eq] at hf ⊢
    have hd_nn : 0 ≤ dL0 zᵢ := dist_nonneg
    rw [sub_zero, abs_of_nonneg hd_nn] at hf
    calc |t_c zᵢ - tHat| ≤ C_p * dL0 zᵢ := hz.2.2.2.2.2.2.2.2.1
      _ < C_p * (r / C_p) := mul_lt_mul_of_pos_left hf hCp
      _ = r := by field_simp [hCp.ne']
  have hp_μ_tend : Tendsto p_μ atBot (𝓝 (threeRegionPointR k μ ε)) := by
    rw [Metric.tendsto_nhds]
    intro r hr
    filter_upwards [hev_full, hdL0_tend.eventually (Metric.ball_mem_nhds 0 (div_pos hr hCp))]
      with zᵢ hz hf
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hf
    calc dist (p_μ zᵢ) (threeRegionPointR k μ ε) ≤ C_p * dL0 zᵢ := hz.2.2.2.2.2.2.2.2.2.1
      _ < C_p * (r / C_p) := mul_lt_mul_of_pos_left hf hCp
      _ = r := by field_simp [hCp.ne']
  have hz_μ_tend : Tendsto z_μ atBot (𝓝 (μ - k * ε)) := by
    have h2 : Continuous (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2).continuous
    have ht : Tendsto (fun zᵢ ↦ (p_μ zᵢ) 2) atBot (𝓝 ((threeRegionPointR k μ ε) 2)) :=
      h2.continuousAt.tendsto.comp hp_μ_tend
    have h2eq : (threeRegionPointR k μ ε) 2 = μ - k * ε := by rw [threeRegionPointR_def]; rfl
    rwa [h2eq] at ht
  have hdR0_tend : Tendsto dR0 atBot (𝓝 0) := by
    have hpt_cont : Continuous (fun z : ℝ ↦ twoRegionSlicePointR k z ε 0) := by
      simp only [slicePointR_def]
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · change Continuous (fun z : ℝ ↦ z + ε * 0 + k * ε); fun_prop
      · change Continuous (fun z : ℝ ↦ k * (z + ε * 0 + k * ε) - ε); fun_prop
      · change Continuous (fun z : ℝ ↦ z + ε * 0); fun_prop
    have hpt_tend : Tendsto (fun zᵢ ↦ twoRegionSlicePointR k (z_μ zᵢ) ε 0) atBot
        (𝓝 (threeRegionPointR k μ ε)) := by
      have heq : twoRegionSlicePointR k (μ - k * ε) ε 0 = threeRegionPointR k μ ε := by
        apply euclideanThree_ext <;> simp [slicePointR_def, threeRegionPointR_def]
      rw [← heq]
      exact hpt_cont.continuousAt.tendsto.comp hz_μ_tend
    have hd := hp_μ_tend.dist hpt_tend
    rw [dist_self] at hd
    exact hd
  have hratio_tend : Tendsto (fun zᵢ ↦ dR0 zᵢ / dL0 zᵢ) atBot (𝓝 |ρ / μ|) := by
    rw [Metric.tendsto_nhds]
    intro r hr
    filter_upwards [hev_full, hdL0_tend.eventually (Metric.ball_mem_nhds 0 (div_pos hr hCerr))]
      with zᵢ hz hf
    have hdL_pos := hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hbd := hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [Real.dist_eq, sub_zero, abs_of_pos hdL_pos] at hf
    rw [Real.dist_eq,
      show dR0 zᵢ / dL0 zᵢ - |ρ / μ| = (dR0 zᵢ - |ρ / μ| * dL0 zᵢ) / dL0 zᵢ by
        field_simp [hdL_pos.ne'],
      abs_div, abs_of_pos hdL_pos, div_lt_iff₀ hdL_pos]
    calc |dR0 zᵢ - |ρ / μ| * dL0 zᵢ| ≤ C_err * dL0 zᵢ ^ 2 := hbd
      _ = (C_err * dL0 zᵢ) * dL0 zᵢ := by ring
      _ < r * dL0 zᵢ := mul_lt_mul_of_pos_right (by
          have hm := mul_lt_mul_of_pos_left hf hCerr
          rwa [show C_err * (r / C_err) = r by field_simp [hCerr.ne']] at hm) hdL_pos
  have ht_o_tend : Tendsto t_o atBot atTop := by
    have h1k : 0 < 1 - k / 2 := by linarith
    set B : ℝ := Real.sqrt (2 / (1 - k / 2))
    have hB : 0 < B := Real.sqrt_pos.2 (by positivity)
    rw [Filter.tendsto_atTop]
    intro b
    set M_b : ℝ := Real.exp (k / 2 * max b 0)
    have hM_b : 0 < M_b := Real.exp_pos _
    filter_upwards [hev_full,
      hdR0_tend.eventually (Metric.ball_mem_nhds 0 (div_pos hδ (mul_pos hB hM_b)))] with zᵢ hz hf
    have hdR_pos := hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hform := hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [Real.dist_eq, sub_zero, abs_of_pos hdR_pos] at hf
    have hmod_t := twoRegionModR_bounds hk0 hk2 ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) (t_o zᵢ)
    have hmod_0 := twoRegionModR_bounds hk0 hk2 ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) 0
    have hC_ratio : Real.sqrt (twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) (t_o zᵢ)) /
        Real.sqrt (twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) 0) ≤ B := by
      rw [div_le_iff₀ (Real.sqrt_pos.2 (by linarith [hmod_0.1]))]
      have h1 : Real.sqrt (twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) (t_o zᵢ)) ≤
          Real.sqrt 2 := Real.sqrt_le_sqrt hmod_t.2.2.1.le
      have h2 : Real.sqrt (1 - k / 2) ≤
          Real.sqrt (twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) 0) :=
        Real.sqrt_le_sqrt hmod_0.1
      have hB_eq : B * Real.sqrt (1 - k / 2) = Real.sqrt 2 := by
        dsimp [B]; rw [Real.sqrt_div (by norm_num), div_mul_cancel₀ _ (Real.sqrt_pos.2 h1k).ne']
      calc Real.sqrt (twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) (t_o zᵢ))
          ≤ Real.sqrt 2 := h1
        _ = B * Real.sqrt (1 - k / 2) := hB_eq.symm
        _ ≤ B * Real.sqrt (twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) 0) :=
            mul_le_mul_of_nonneg_left h2 hB.le
    have hexp_ge : M_b ≤ Real.exp (k / 2 * t_o zᵢ) := by
      have hlt : dR0 zᵢ * (B * M_b) < δ := (lt_div_iff₀ (mul_pos hB hM_b)).1 hf
      have hprod : δ ≤ dR0 zᵢ * Real.exp (k / 2 * t_o zᵢ) * B := by
        rw [hform]
        exact mul_le_mul_of_nonneg_left hC_ratio (mul_nonneg hdR_pos.le (Real.exp_pos _).le)
      have hle' : dR0 zᵢ * (B * M_b) ≤ dR0 zᵢ * (B * Real.exp (k / 2 * t_o zᵢ)) := by
        linarith
      exact le_of_mul_le_mul_left (le_of_mul_le_mul_left hle' hdR_pos) hB
    have harg_le : k / 2 * max b 0 ≤ k / 2 * t_o zᵢ := Real.exp_le_exp.1 hexp_ge
    have hle_max : max b 0 ≤ t_o zᵢ := le_of_mul_le_mul_left harg_le (half_pos hk0)
    exact (le_max_left b 0).trans hle_max
  have hlog_err_tend : Tendsto (fun zᵢ ↦
      ((z_o zᵢ - z_μ zᵢ) - ((m / k) * (z_ρ zᵢ - zᵢ) - (2 * ε / k) * Real.log |ρ / μ|)) -
        (ε / k) * (Real.log (twoRegionModL m ε (-ε + δ) (m * ε) 0 /
            twoRegionModL m ε (-ε + δ) (m * ε) (s_L zᵢ)) -
          Real.log (twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) (t_o zᵢ) /
            twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) 0))) atBot (𝓝 0) := by
    have hlim : Tendsto (fun zᵢ ↦ -(2 * ε / k) * Real.log ((dR0 zᵢ / dL0 zᵢ) / |ρ / μ|))
        atBot (𝓝 0) := by
      have hrm : 0 < |ρ / μ| := abs_pos.2 (div_ne_zero hρ.ne hμ.ne')
      have hdiv : Tendsto (fun zᵢ ↦ (dR0 zᵢ / dL0 zᵢ) / |ρ / μ|) atBot (𝓝 1) := by
        simpa only [div_self hrm.ne'] using hratio_tend.div_const |ρ / μ|
      have hlog : Tendsto (fun zᵢ ↦ Real.log ((dR0 zᵢ / dL0 zᵢ) / |ρ / μ|)) atBot (𝓝 0) := by
        have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
        rw [Real.log_one] at h
        exact h
      simpa only [mul_zero] using (tendsto_const_nhds (x := -(2 * ε / k))).mul hlog
    refine hlim.congr' ?_
    filter_upwards [hev_full] with zᵢ hz
    have hdL_pos := hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hdR_pos := hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hzρ_eq := hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hzμ_eq := hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hzo_eq := hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hdL_eq := hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hdR_eq := hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    set D0 := twoRegionModL m ε (-ε + δ) (m * ε) 0
    set Ds := twoRegionModL m ε (-ε + δ) (m * ε) (s_L zᵢ)
    set C0 := twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) 0
    set Ct := twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) (t_o zᵢ)
    have hD0 : 0 < D0 := by linarith [(twoRegionModL_bounds hm0 hm2 ε (-ε + δ) (m * ε) 0).1]
    have hDs : 0 < Ds := by
      linarith [(twoRegionModL_bounds hm0 hm2 ε (-ε + δ) (m * ε) (s_L zᵢ)).1]
    have hC0 : 0 < C0 := by
      linarith [(twoRegionModR_bounds hk0 hk2 ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) 0).1]
    have hCt : 0 < Ct := by
      linarith [(twoRegionModR_bounds hk0 hk2 ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) (t_o zᵢ)).1]
    have hdivL : δ / dL0 zᵢ = Real.exp (m / 2 * s_L zᵢ) * Real.sqrt (D0 / Ds) := by
      rw [hdL_eq, Real.sqrt_div hD0.le]
      field_simp [hδ.ne', (Real.sqrt_pos.2 hD0).ne', (Real.sqrt_pos.2 hDs).ne']
      rw [← Real.exp_add]; simp
    have hdivR : δ / dR0 zᵢ = Real.exp (k / 2 * t_o zᵢ) * Real.sqrt (Ct / C0) := by
      rw [hdR_eq, Real.sqrt_div hCt.le]
      field_simp [hdR_pos.ne', (Real.sqrt_pos.2 hC0).ne', (Real.sqrt_pos.2 hCt).ne']
    have hlogL : Real.log (δ / dL0 zᵢ) = m / 2 * s_L zᵢ + Real.log (D0 / Ds) / 2 := by
      rw [hdivL, Real.log_mul (Real.exp_pos _).ne' (Real.sqrt_pos.2 (div_pos hD0 hDs)).ne',
        Real.log_exp, Real.log_sqrt (div_pos hD0 hDs).le]
    have hlogR : Real.log (δ / dR0 zᵢ) = k / 2 * t_o zᵢ + Real.log (Ct / C0) / 2 := by
      rw [hdivR, Real.log_mul (Real.exp_pos _).ne' (Real.sqrt_pos.2 (div_pos hCt hC0)).ne',
        Real.log_exp, Real.log_sqrt (div_pos hCt hC0).le]
    have hrm : 0 < |ρ / μ| := abs_pos.2 (div_ne_zero hρ.ne hμ.ne')
    have hlog_ratio : Real.log (δ / dR0 zᵢ) - Real.log (δ / dL0 zᵢ) =
        -Real.log ((dR0 zᵢ / dL0 zᵢ) / |ρ / μ|) - Real.log |ρ / μ| := by
      rw [Real.log_div hδ.ne' hdR_pos.ne', Real.log_div hδ.ne' hdL_pos.ne',
        Real.log_div (div_pos hdR_pos hdL_pos).ne' hrm.ne', Real.log_div hdR_pos.ne' hdL_pos.ne']
      ring
    have h_scale : (z_o zᵢ - z_μ zᵢ) - ((m / k) * (z_ρ zᵢ - zᵢ) - (2 * ε / k) * Real.log |ρ / μ|) -
        (ε / k) * (Real.log (D0 / Ds) - Real.log (Ct / C0)) =
        (2 * ε / k) * (k / 2 * t_o zᵢ - m / 2 * s_L zᵢ + Real.log |ρ / μ| -
          (Real.log (D0 / Ds) - Real.log (Ct / C0)) / 2) := by
      rw [show z_o zᵢ - z_μ zᵢ = ε * t_o zᵢ by linarith [hzo_eq],
        show z_ρ zᵢ - zᵢ = ε * s_L zᵢ by linarith [hzρ_eq]]
      have hk_ne : k ≠ 0 := hk0.ne'
      field_simp [hk_ne]; ring
    rw [h_scale]
    have h_inner : k / 2 * t_o zᵢ - m / 2 * s_L zᵢ + Real.log |ρ / μ| -
        (Real.log (D0 / Ds) - Real.log (Ct / C0)) / 2 =
        -Real.log ((dR0 zᵢ / dL0 zᵢ) / |ρ / μ|) := by
      linarith [hlogL, hlogR, hlog_ratio]
    rw [h_inner]; ring
  have hO1_rel : (fun zᵢ ↦ (z_o zᵢ - z_μ zᵢ) -
      ((m / k) * (z_ρ zᵢ - zᵢ) - (2 * ε / k) * Real.log |ρ / μ|)) =O[atBot]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
    have h1m : 0 < 1 - m / 2 := by linarith
    have h1k : 0 < 1 - k / 2 := by linarith
    set M_mod : ℝ := (ε / k) * (Real.log (2 / (1 - m / 2)) + Real.log (2 / (1 - k / 2)))
    have hM_mod : 0 ≤ M_mod := by
      have h1 : 1 ≤ 2 / (1 - m / 2) := (one_le_div h1m).2 (by linarith)
      have h2 : 1 ≤ 2 / (1 - k / 2) := (one_le_div h1k).2 (by linarith)
      exact mul_nonneg (div_pos hε hk0).le (add_nonneg (Real.log_nonneg h1) (Real.log_nonneg h2))
    rw [Asymptotics.isBigO_iff]
    refine ⟨M_mod + 1, ?_⟩
    filter_upwards [hev_full, hlog_err_tend.eventually (Metric.ball_mem_nhds 0 one_pos)]
      with zᵢ _ hlt
    rw [Real.dist_eq, sub_zero] at hlt
    have hD0_b := twoRegionModL_bounds hm0 hm2 ε (-ε + δ) (m * ε) 0
    have hDs_b := twoRegionModL_bounds hm0 hm2 ε (-ε + δ) (m * ε) (s_L zᵢ)
    have hC0_b := twoRegionModR_bounds hk0 hk2 ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) 0
    have hCt_b := twoRegionModR_bounds hk0 hk2 ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) (t_o zᵢ)
    have hD_rat : |Real.log (twoRegionModL m ε (-ε + δ) (m * ε) 0 /
        twoRegionModL m ε (-ε + δ) (m * ε) (s_L zᵢ))| ≤ Real.log (2 / (1 - m / 2)) := by
      have hD0_pos : 0 < twoRegionModL m ε (-ε + δ) (m * ε) 0 := by linarith [hD0_b.1]
      have hDs_pos : 0 < twoRegionModL m ε (-ε + δ) (m * ε) (s_L zᵢ) := by linarith [hDs_b.1]
      have h_hi : twoRegionModL m ε (-ε + δ) (m * ε) 0 /
          twoRegionModL m ε (-ε + δ) (m * ε) (s_L zᵢ) ≤ 2 / (1 - m / 2) := by
        calc twoRegionModL m ε (-ε + δ) (m * ε) 0 /
              twoRegionModL m ε (-ε + δ) (m * ε) (s_L zᵢ)
            ≤ 2 / twoRegionModL m ε (-ε + δ) (m * ε) (s_L zᵢ) := by
              gcongr; exact hD0_b.2.2.1.le
          _ ≤ 2 / (1 - m / 2) := by gcongr; exact hDs_b.1
      have h_lo : (2 / (1 - m / 2))⁻¹ ≤ twoRegionModL m ε (-ε + δ) (m * ε) 0 /
          twoRegionModL m ε (-ε + δ) (m * ε) (s_L zᵢ) := by
        rw [inv_div]
        calc (1 - m / 2) / 2
            ≤ twoRegionModL m ε (-ε + δ) (m * ε) 0 / 2 := by gcongr; exact hD0_b.1
          _ ≤ twoRegionModL m ε (-ε + δ) (m * ε) 0 /
              twoRegionModL m ε (-ε + δ) (m * ε) (s_L zᵢ) :=
              div_le_div_of_nonneg_left hD0_pos.le hDs_pos hDs_b.2.2.1.le
      rw [abs_le]
      exact ⟨by rw [← Real.log_inv]; exact Real.log_le_log (by positivity) h_lo,
        Real.log_le_log (div_pos hD0_pos hDs_pos) h_hi⟩
    have hC_rat : |Real.log (twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) (t_o zᵢ) /
        twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) 0)| ≤
          Real.log (2 / (1 - k / 2)) := by
      have hC0_pos : 0 < twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) 0 := by
        linarith [hC0_b.1]
      have hCt_pos : 0 < twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) (t_o zᵢ) := by
        linarith [hCt_b.1]
      have h_hi : twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) (t_o zᵢ) /
          twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) 0 ≤ 2 / (1 - k / 2) := by
        calc twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) (t_o zᵢ) /
              twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) 0
            ≤ 2 / twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) 0 := by
              gcongr; exact hCt_b.2.2.1.le
          _ ≤ 2 / (1 - k / 2) := by gcongr; exact hC0_b.1
      have h_lo : (2 / (1 - k / 2))⁻¹ ≤
          twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) (t_o zᵢ) /
          twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) 0 := by
        rw [inv_div]
        calc (1 - k / 2) / 2
            ≤ twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) (t_o zᵢ) / 2 := by
              gcongr; exact hCt_b.1
          _ ≤ twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) (t_o zᵢ) /
              twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) 0 :=
              div_le_div_of_nonneg_left hCt_pos.le hC0_pos hC0_b.2.2.1.le
      rw [abs_le]
      exact ⟨by rw [← Real.log_inv]; exact Real.log_le_log (by positivity) h_lo,
        Real.log_le_log (div_pos hCt_pos hC0_pos) h_hi⟩
    have hmod_bd : |(ε / k) * (Real.log (twoRegionModL m ε (-ε + δ) (m * ε) 0 /
        twoRegionModL m ε (-ε + δ) (m * ε) (s_L zᵢ)) -
        Real.log (twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) (t_o zᵢ) /
          twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) 0))| ≤ M_mod := by
      rw [abs_mul, abs_of_pos (div_pos hε hk0)]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hD_rat hC_rat))
        (div_pos hε hk0).le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
    have htri := abs_add_le
      (((z_o zᵢ - z_μ zᵢ) - ((m / k) * (z_ρ zᵢ - zᵢ) - (2 * ε / k) * Real.log |ρ / μ|)) -
        (ε / k) * (Real.log (twoRegionModL m ε (-ε + δ) (m * ε) 0 /
            twoRegionModL m ε (-ε + δ) (m * ε) (s_L zᵢ)) -
          Real.log (twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) (t_o zᵢ) /
            twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) 0)))
      ((ε / k) * (Real.log (twoRegionModL m ε (-ε + δ) (m * ε) 0 /
          twoRegionModL m ε (-ε + δ) (m * ε) (s_L zᵢ)) -
        Real.log (twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) (t_o zᵢ) /
          twoRegionModR k ε ((p_μ zᵢ) 1 - k * μ) ((p_μ zᵢ) 2 - μ) 0)))
    simp only [sub_add_cancel] at htri
    linarith
  have hO1_abs : (fun zᵢ ↦ z_o zᵢ - ((m / k) * (-zᵢ) - (2 * ε / k) * Real.log |ρ / μ|)) =O[atBot]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hshift : Tendsto (fun zᵢ ↦ z_μ zᵢ + (m / k) * z_ρ zᵢ) atBot
        (𝓝 ((μ - k * ε) + (m / k) * (ρ + m * ε))) :=
      hz_μ_tend.add (tendsto_const_nhds.mul hz_ρ_tend)
    have hshift_O1 : (fun zᵢ ↦ z_μ zᵢ + (m / k) * z_ρ zᵢ) =O[atBot] (fun _ : ℝ ↦ (1 : ℝ)) :=
      hshift.isBigO_one ℝ
    refine (hO1_rel.add hshift_O1).congr' (Eventually.of_forall fun zᵢ ↦ by ring) EventuallyEq.rfl
  have hslope_rel : Tendsto (fun zᵢ ↦ (z_o zᵢ - z_μ zᵢ) / (z_ρ zᵢ - zᵢ)) atBot (𝓝 (m / k)) := by
    have hden_top : Tendsto (fun zᵢ ↦ z_ρ zᵢ - zᵢ) atBot atTop :=
      hz_ρ_tend.add_atTop (tendsto_neg_atBot_atTop)
    have hdiv_zero : Tendsto (fun zᵢ ↦
        ((z_o zᵢ - z_μ zᵢ) - ((m / k) * (z_ρ zᵢ - zᵢ) - (2 * ε / k) * Real.log |ρ / μ|)) /
          (z_ρ zᵢ - zᵢ)) atBot (𝓝 0) := by
      have hinv : Tendsto (fun zᵢ ↦ (1 : ℝ) * (z_ρ zᵢ - zᵢ)⁻¹) atBot (𝓝 0) := by
        simpa only [one_div, one_mul] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden_top
      exact ((hO1_rel.mul
        (Asymptotics.isBigO_refl (fun zᵢ ↦ (z_ρ zᵢ - zᵢ)⁻¹) atBot)).trans_tendsto
        hinv).congr fun zᵢ ↦ (div_eq_mul_inv _ _).symm
    have hconst_zero : Tendsto (fun zᵢ ↦ ((2 * ε / k) * Real.log |ρ / μ|) / (z_ρ zᵢ - zᵢ))
        atBot (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden_top
    have hcomb : Tendsto (fun zᵢ ↦ (z_o zᵢ - z_μ zᵢ) / (z_ρ zᵢ - zᵢ) - m / k) atBot (𝓝 0) := by
      have hk_ne : k ≠ 0 := hk0.ne'
      have hsub : Tendsto (fun zᵢ ↦ (z_o zᵢ - z_μ zᵢ) / (z_ρ zᵢ - zᵢ) - m / k)
          atBot (𝓝 ((0 : ℝ) - 0)) := by
        refine (hdiv_zero.sub hconst_zero).congr' ?_
        filter_upwards [hden_top.eventually_ne_atTop 0] with zᵢ hne
        field_simp [hne, hk_ne]; ring
      simpa only [sub_zero] using hsub
    simpa only [sub_add_cancel, zero_add] using hcomb.add_const (m / k)
  have hslope_abs : Tendsto (fun zᵢ ↦ z_o zᵢ / (-zᵢ)) atBot (𝓝 (m / k)) := by
    have hden_top : Tendsto (fun zᵢ : ℝ ↦ -zᵢ) atBot atTop := tendsto_neg_atBot_atTop
    have hdiv_zero : Tendsto (fun zᵢ ↦
        (z_o zᵢ - ((m / k) * (-zᵢ) - (2 * ε / k) * Real.log |ρ / μ|)) / (-zᵢ)) atBot (𝓝 0) := by
      have hinv : Tendsto (fun zᵢ : ℝ ↦ (1 : ℝ) * (-zᵢ)⁻¹) atBot (𝓝 0) := by
        simpa only [one_div, one_mul] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden_top
      exact ((hO1_abs.mul
        (Asymptotics.isBigO_refl (fun zᵢ : ℝ ↦ (-zᵢ)⁻¹) atBot)).trans_tendsto
        hinv).congr fun zᵢ ↦ (div_eq_mul_inv _ _).symm
    have hconst_zero : Tendsto (fun zᵢ ↦ ((2 * ε / k) * Real.log |ρ / μ|) / (-zᵢ)) atBot (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden_top
    have hcomb : Tendsto (fun zᵢ ↦ z_o zᵢ / (-zᵢ) - m / k) atBot (𝓝 0) := by
      have hk_ne : k ≠ 0 := hk0.ne'
      have hsub : Tendsto (fun zᵢ ↦ z_o zᵢ / (-zᵢ) - m / k) atBot (𝓝 ((0 : ℝ) - 0)) := by
        refine (hdiv_zero.sub hconst_zero).congr' ?_
        filter_upwards [eventually_lt_atBot (0 : ℝ)] with zᵢ hz0
        field_simp [hz0.ne, hk_ne]; ring
      simpa only [sub_zero] using hsub
    simpa only [sub_add_cancel, zero_add] using hcomb.add_const (m / k)
  refine ⟨⟨C_err, hCerr, hev_full.mono fun _ h ↦
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩,
    hs_L_tend, hp_ρ_tend, hz_ρ_tend, ht_c_tend, hp_μ_tend, hz_μ_tend, ht_o_tend,
    hdL0_tend, hdR0_tend, hratio_tend, hslope_rel, hslope_abs, hO1_rel, hO1_abs, hlog_err_tend⟩

end Papers.arxiv_2111_12416
