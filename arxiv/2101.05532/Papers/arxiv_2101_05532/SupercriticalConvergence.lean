module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Marc R. Roussel, Santiago
   Schnell, Sebastian Walcher, "On the quasi-steady-state approximation in an open
   Michaelis--Menten reaction mechanism", arXiv:2101.05532, https://arxiv.org/abs/2101.05532,
   DOI: https://doi.org/10.3934/math.2021398. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2101_05532.PoincareCharts
public import Papers.arxiv_2101_05532.Qualitative

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2101_05532.QSS
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Supercritical and Critical First-Quadrant Convergence to $P_1$

Scalar barrier inequalities, time-reparametrization bridges between planar and Poincaré sphere
trajectories, and global first-quadrant and upper-hemisphere convergence to $P_1$ for
$k_2 e_T < k_0$ and $k_2 e_T = k_0$ (`arXiv:2101.05532v1`, §6 Proposition ``
first assertion and Appendix B Remark, line 1038).

## Main declarations

* `Papers.arxiv_2101_05532.ReactionRates.tendsto_equatorP1_of_supercritical_firstQuadrant`,
  `Papers.arxiv_2101_05532.ReactionRates.tendsto_sphereField_equatorP1_of_supercritical`:
  supercritical ($k_2 e_T < k_0$) convergence to `equatorP1` with $c(t) \to e_T$.
* `Papers.arxiv_2101_05532.ReactionRates.tendsto_equatorP1_of_critical_firstQuadrant`,
  `Papers.arxiv_2101_05532.ReactionRates.tendsto_sphereField_equatorP1_of_critical`:
  critical ($k_2 e_T = k_0$) convergence to `equatorP1` with $c(t) \to e_T$.

## Source correspondence

* `openMM1.tex` §6, Proposition `` (lines 731--733): first assertion.
* `openMM1.tex` Appendix B, Remark (line 1038): upper-hemisphere convergence at $k_2 e_T = k_0$.

## Formalization Notes

See `README.md#formalization-notes` for the critical boundary $k_2 e_T = k_0$ saddle-node
remark (`openMM1.tex` lines 1036--1038).
-/

public section

namespace Papers.arxiv_2101_05532

open Filter Function Matrix MeasureTheory Metric ODE Set Topology
open scoped NNReal Topology intervalIntegral

/-! ### 1. Scalar Barrier, Cooperative Trapping, and Time-Reparametrization Helpers -/

private lemma hasDerivAt_sq_min_zero (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (min x 0) ^ 2) (2 * min u 0) u := by
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · simpa [min_eq_left hlt.le] using (hasDerivAt_pow 2 u).congr_of_eventuallyEq
      (Filter.Eventually.mono (Iio_mem_nhds hlt) fun x hx ↦ by simp [min_eq_left hx.le])
  · rw [hasDerivAt_iff_tendsto_slope_zero]; simp only [min_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, sub_zero, zero_add]
    refine squeeze_zero_norm (a := fun t : ℝ ↦ |t|) (fun t ↦ ?_)
      (by simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_pow]
    rcases le_or_gt t 0 with hle | hgt
    · by_cases ht : t = 0
      · simp [ht]
      · rw [min_eq_left hle, sq, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht), one_mul]
    · simp [min_eq_right hgt.le]
  · simpa [min_eq_right hgt.le] using (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds hgt) fun x hx ↦ by simp [min_eq_right hx.le])

lemma nonneg_quadrant_of_deriv_ge {T A B C D : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) {w u₁ u₂ v₁ v₂ : ℝ → ℝ}
    (hw_c : ContinuousOn w (Icc 0 T)) (hw_nn : ∀ t ∈ Icc 0 T, 0 ≤ w t)
    (hu1_c : ContinuousOn u₁ (Icc 0 T)) (hu2_c : ContinuousOn u₂ (Icc 0 T))
    (hu10 : 0 ≤ u₁ 0) (hu20 : 0 ≤ u₂ 0)
    (hu1_d : ∀ t ∈ Ioo 0 T, HasDerivAt u₁ (w t * v₁ t) t)
    (hu2_d : ∀ t ∈ Ioo 0 T, HasDerivAt u₂ (w t * v₂ t) t)
    (hb1 : ∀ t ∈ Ioo 0 T, u₁ t ≤ 0 → A * u₁ t + B * min (u₂ t) 0 ≤ v₁ t)
    (hb2 : ∀ t ∈ Ioo 0 T, u₂ t ≤ 0 → C * u₂ t + D * min (u₁ t) 0 ≤ v₂ t) :
    ∀ t ∈ Icc 0 T, 0 ≤ u₁ t ∧ 0 ≤ u₂ t := by
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_c
  let W : ℝ := |Mw| + 1; have hW_nn : 0 ≤ W := by dsimp [W]; positivity
  let E : ℝ → ℝ := fun t ↦ (min (u₁ t) 0) ^ 2 + (min (u₂ t) 0) ^ 2
  let K : ℝ := W * (2 * A + 2 * C + B + D)
  have hE_c : ContinuousOn E (Icc 0 T) :=
    (((continuous_id.min continuous_const).pow 2).comp_continuousOn hu1_c).add
      (((continuous_id.min continuous_const).pow 2).comp_continuousOn hu2_c)
  have hEd : ∀ t ∈ Ioo 0 T, HasDerivAt E
      (2 * min (u₁ t) 0 * (w t * v₁ t) + 2 * min (u₂ t) 0 * (w t * v₂ t)) t := fun t ht ↦
    ((hasDerivAt_sq_min_zero _).comp t (hu1_d t ht)).add
      ((hasDerivAt_sq_min_zero _).comp t (hu2_d t ht))
  have hterm : ∀ {wt u v P Q m : ℝ}, 0 ≤ P → 0 ≤ Q → m ≤ 0 → 0 ≤ wt → wt ≤ W →
      (u ≤ 0 → P * u + Q * m ≤ v) →
      2 * min u 0 * (wt * v) ≤ 2 * W * P * (min u 0) ^ 2 + 2 * W * Q * (min u 0 * m) :=
    fun {wt u v P Q m} hP hQ hm0 hwt_nn hwt_le hb ↦ by
      by_cases h : u ≤ 0
      · have hm : min u 0 = u := min_eq_left h; have hle := hb h; rw [← hm] at hle
        have hnp : P * min u 0 + Q * m ≤ 0 := add_nonpos (by nlinarith) (by nlinarith)
        have hwl : W * (P * min u 0 + Q * m) ≤ wt * v :=
          (mul_le_mul_of_nonpos_right hwt_le hnp).trans (mul_le_mul_of_nonneg_left hle hwt_nn)
        linarith [mul_le_mul_of_nonpos_left hwl (by linarith : 2 * min u 0 ≤ 0),
          show 2 * min u 0 * (W * (P * min u 0 + Q * m)) =
            2 * W * P * (min u 0) ^ 2 + 2 * W * Q * (min u 0 * m) by ring]
      · simp [min_eq_right (le_of_not_ge h)]
  have hE_zero : EqOn E (fun _ ↦ 0) (Icc 0 T) :=
    TauCeti.eq_zero_on_interval_of_deriv_le_mul (C := K) hE_c
      (fun t ht ↦ (hEd t ht).differentiableAt) (by simp [E, min_eq_right hu10, min_eq_right hu20])
      (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) fun t ht ↦ by
        rw [(hEd t ht).deriv]
        have hw1 := hMw t (Ioo_subset_Icc_self ht); rw [Real.norm_eq_abs] at hw1
        have hwt_le : w t ≤ W := by dsimp [W]; linarith [le_abs_self (w t), le_abs_self Mw]
        have hwt_nn : 0 ≤ w t := hw_nn t (Ioo_subset_Icc_self ht)
        have ht1 := hterm hA hB (min_le_right _ _) hwt_nn hwt_le (hb1 t ht)
        have ht2 := hterm hC hD (min_le_right _ _) hwt_nn hwt_le (hb2 t ht)
        let m₁ := min (u₁ t) 0; let m₂ := min (u₂ t) 0
        change 2 * m₁ * (w t * v₁ t) ≤ 2 * W * A * m₁ ^ 2 + 2 * W * B * (m₁ * m₂) at ht1
        change 2 * m₂ * (w t * v₂ t) ≤ 2 * W * C * m₂ ^ 2 + 2 * W * D * (m₂ * m₁) at ht2
        rw [mul_comm m₂ m₁] at ht2
        have h2m : 2 * (m₁ * m₂) ≤ m₁ ^ 2 + m₂ ^ 2 := by nlinarith [sq_nonneg (m₁ - m₂)]
        have hexpK : K * (m₁ ^ 2 + m₂ ^ 2) = 2 * W * A * m₁ ^ 2 + 2 * W * C * m₂ ^ 2 +
            2 * (W * A * m₂ ^ 2 + W * C * m₁ ^ 2) + W * (B + D) * (m₁ ^ 2 + m₂ ^ 2) := by
          dsimp [K]; ring
        change 2 * m₁ * (w t * v₁ t) + 2 * m₂ * (w t * v₂ t) ≤ K * (m₁ ^ 2 + m₂ ^ 2)
        linarith [mul_le_mul_of_nonneg_left h2m (mul_nonneg hW_nn (add_nonneg hB hD)),
          mul_nonneg (mul_nonneg hW_nn hA) (sq_nonneg m₂),
          mul_nonneg (mul_nonneg hW_nn hC) (sq_nonneg m₁),
          show W * (B + D) * (2 * (m₁ * m₂)) =
            2 * W * B * (m₁ * m₂) + 2 * W * D * (m₁ * m₂) by ring]
  intro t ht; have h0 : (min (u₁ t) 0) ^ 2 + (min (u₂ t) 0) ^ 2 = 0 := hE_zero ht
  have hm1 : min (u₁ t) 0 = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have hm2 : min (u₂ t) 0 = 0 := sq_eq_zero_iff.mp (by nlinarith)
  exact ⟨by linarith [min_le_left (u₁ t) 0], by linarith [min_le_left (u₂ t) 0]⟩

lemma ge_on_Icc_of_deriv_nonneg_below {T₀ t L : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ u ∈ Icc T₀ t, HasDerivWithinAt f (f' u) (Icc T₀ t) u) (hf0 : L ≤ f T₀)
    (hpos : ∀ u ∈ Ioo T₀ t, f u ≤ L → 0 ≤ f' u) (ht : T₀ ≤ t) : L ≤ f t := by
  let g : ℝ → ℝ := fun u ↦ (min (f u - L) 0) ^ 2
  have hg : ∀ u ∈ Icc T₀ t,
      HasDerivWithinAt g (2 * min (f u - L) 0 * f' u) (Icc T₀ t) u := fun u hu ↦ by
    simpa [g, Function.comp_def] using
      (hasDerivAt_sq_min_zero (f u - L)).comp_hasDerivWithinAt u ((hf u hu).sub_const L)
  have hanti : AntitoneOn g (Icc T₀ t) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc T₀ t)
    (fun u hu ↦ (hg u hu).continuousWithinAt)
    (fun u hu ↦ (hg u (interior_subset hu)).mono interior_subset) fun u hu ↦ by
      rw [interior_Icc] at hu; by_cases hle : f u ≤ L
      · nlinarith [min_le_right (f u - L) 0, hpos u hu hle]
      · simp [min_eq_right (sub_nonneg.mpr (le_of_not_ge hle))]
  have hgt : g t = 0 := le_antisymm ((hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht).trans_eq
    (by simp [g, min_eq_right (sub_nonneg.mpr hf0)])) (sq_nonneg _)
  linarith [min_le_left (f t - L) 0, sq_eq_zero_iff.mp hgt]

lemma linear_lower_on_Icc {T₀ t η : ℝ} {f f' : ℝ → ℝ} (ht : T₀ ≤ t)
    (hf : ∀ u ∈ Icc T₀ t, HasDerivWithinAt f (f' u) (Icc T₀ t) u)
    (hge : ∀ u ∈ Icc T₀ t, η ≤ f' u) : f T₀ + η * (t - T₀) ≤ f t := by
  have hd : ∀ u ∈ Icc T₀ t, HasDerivWithinAt (fun s ↦ f s - η * s) (f' u - η) (Icc T₀ t) u :=
    fun u hu ↦ (hf u hu).sub (by simpa using ((hasDerivAt_id' u).const_mul η).hasDerivWithinAt)
  have hle := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc T₀ t)
    (fun u hu ↦ (hd u hu).continuousWithinAt)
    (fun u hu ↦ (hd u (interior_subset hu)).mono interior_subset)
    (fun u hu ↦ sub_nonneg.mpr (hge u (interior_subset hu))) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp only at hle; linarith

lemma eventually_ge_of_deriv_ge_pos {T₀ L η : ℝ} (hη : 0 < η) {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Ici T₀, HasDerivWithinAt f (f' t) (Ici T₀) t)
    (hpos : ∀ t ≥ T₀, f t ≤ L → η ≤ f' t) : ∃ T₁ ≥ T₀, ∀ t ≥ T₁, L ≤ f t := by
  let T_hit : ℝ := T₀ + (max 0 (L - f T₀) / η + 1)
  have hT_gt : T₀ < T_hit := lt_add_of_pos_right T₀ (by positivity)
  obtain ⟨t₁, ht₁, hft₁⟩ : ∃ t₁ ∈ Icc T₀ T_hit, L ≤ f t₁ := by
    by_contra hnot; push Not at hnot
    have hm := linear_lower_on_Icc hT_gt.le (fun u hu ↦ (hf u hu.1).mono Icc_subset_Ici_self)
      fun u hu ↦ hpos u hu.1 (hnot u hu).le
    have hmul : η * (T_hit - T₀) = max 0 (L - f T₀) + η := by
      dsimp [T_hit]; field_simp [hη.ne']; ring
    linarith [hnot T_hit ⟨hT_gt.le, le_rfl⟩, le_max_right 0 (L - f T₀)]
  exact ⟨t₁, ht₁.1, fun t ht ↦ ge_on_Icc_of_deriv_nonneg_below
    (fun u hu ↦ (hf u (ht₁.1.trans hu.1)).mono (fun s hs ↦ ht₁.1.trans hs.1)) hft₁
    (fun u hu hle ↦ hη.le.trans (hpos u (ht₁.1.trans hu.1.le) hle)) ht⟩

private lemma eventually_le_of_deriv_le_neg {T₀ U η : ℝ} (hη : 0 < η) {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Ici T₀, HasDerivWithinAt f (f' t) (Ici T₀) t)
    (hneg : ∀ t ≥ T₀, U ≤ f t → f' t ≤ -η) : ∃ T₁ ≥ T₀, ∀ t ≥ T₁, f t ≤ U := by
  obtain ⟨T₁, hT₁, hge⟩ := eventually_ge_of_deriv_ge_pos (f := fun t ↦ -f t) (L := -U) hη
    (fun t ht ↦ (hf t ht).fun_neg) (fun t ht hle ↦ by linarith [hneg t ht (by linarith)])
  exact ⟨T₁, hT₁, fun t ht ↦ by linarith [hge t ht]⟩

private lemma exists_inv_integral_pos {U₀ c₀ : ℝ} (hU₀ : 0 ≤ U₀) (hc₀ : 0 < c₀) {q : ℝ → ℝ}
    (hq_cont : ContinuousOn q (Ici 0)) (hq_pos : ∀ u ≥ 0, 0 < q u)
    (hq_lb : ∀ u ≥ U₀, c₀ ≤ q u) :
    ∃ ψ : ℝ → ℝ, Monotone ψ ∧ ψ 0 = 0 ∧ (∀ y ≥ 0, 0 ≤ ψ y) ∧ Tendsto ψ atTop atTop ∧
      (∀ y : ℝ, HasDerivAt ψ (q (max (ψ y) 0))⁻¹ y) := by
  let q_ext : ℝ → ℝ := fun u ↦ q (max u 0)
  have hqe_cont : Continuous q_ext :=
    hq_cont.comp_continuous (continuous_id.max continuous_const) fun u ↦ le_max_right u 0
  have hqe_pos : ∀ u : ℝ, 0 < q_ext u := fun u ↦ hq_pos (max u 0) (le_max_right u 0)
  let φ : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, q_ext s
  have hφ' : ∀ u : ℝ, HasStrictDerivAt φ (q_ext u) u := fun u ↦
    intervalIntegral.integral_hasStrictDerivAt_right (hqe_cont.intervalIntegrable 0 u)
      (hqe_cont.stronglyMeasurableAtFilter volume (𝓝 u)) hqe_cont.continuousAt
  have hφ_cont : Continuous φ :=
    Differentiable.continuous fun u ↦ (hφ' u).hasDerivAt.differentiableAt
  have hφ_strict : StrictMono φ := strictMono_of_deriv_pos fun u ↦ by
    rw [(hφ' u).hasDerivAt.deriv]; exact hqe_pos u
  have hφ_top : Tendsto φ atTop atTop :=
    tendsto_atTop_mono' atTop (f₁ := fun u ↦ φ U₀ + c₀ * (u + -U₀))
      (eventually_ge_atTop U₀ |>.mono fun u hu ↦ by
        have hm := intervalIntegral.integral_mono_on hu
          (intervalIntegrable_const (μ := volume) (c := c₀)) (hqe_cont.intervalIntegrable U₀ u)
          fun s hs ↦ by simpa [q_ext, max_eq_left (hU₀.trans hs.1)] using hq_lb s hs.1
        have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hqe_cont.intervalIntegrable 0 U₀) (hqe_cont.intervalIntegrable U₀ u)
        simp only [intervalIntegral.integral_const, smul_eq_mul] at hm; dsimp [φ] at hadj ⊢
        linarith)
      (tendsto_const_nhds.add_atTop (Tendsto.const_mul_atTop hc₀
        (tendsto_id.atTop_add tendsto_const_nhds)))
  have hφ_bot : Tendsto φ atBot atBot := (Tendsto.const_mul_atBot (hq_pos 0 le_rfl)
    tendsto_id).congr' (eventually_le_atBot 0 |>.mono fun u hu ↦ by
      have hc : φ u = ∫ _ in (0 : ℝ)..u, q 0 := intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_ge hu] at hs; simp [q_ext, max_eq_right hs.2]
      rw [hc, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]; rfl)
  have hsurj : Surjective φ := fun y ↦ by
    obtain ⟨a, ha⟩ := (hφ_bot.eventually_le_atBot y).exists
    obtain ⟨b, hb⟩ := eventually_atTop.mp (hφ_top.eventually_ge_atTop y); let b' := max b (a + 1)
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by dsimp [b']; linarith [le_max_right b (a + 1)])
      hφ_cont.continuousOn ⟨ha, hb b' (le_max_left _ _)⟩
    exact ⟨x, hx⟩
  let ψ : ℝ → ℝ := surjInv hsurj; have hφψ : ∀ y, φ (ψ y) = y := surjInv_eq hsurj
  have hφ_zero : φ 0 = 0 := intervalIntegral.integral_same
  refine ⟨ψ, fun a b hab ↦ hφ_strict.le_iff_le.mp (by rwa [hφψ, hφψ]),
    hφ_strict.injective (by rw [hφψ 0, hφ_zero]),
    fun y _ ↦ hφ_strict.le_iff_le.mp (by rwa [hφψ, hφ_zero]),
    tendsto_atTop.mpr fun M ↦ eventually_atTop.mpr
      ⟨φ M, fun y hy ↦ hφ_strict.le_iff_le.mp (by rwa [hφψ])⟩, fun y ↦ ?_⟩
  have hloc := (hφ' (ψ y)).to_localInverse (hqe_pos (ψ y)).ne'
  have hri := (hφ' (ψ y)).eventually_right_inverse (hqe_pos (ψ y)).ne'; rw [hφψ y] at hri hloc
  exact hloc.hasDerivAt.congr_of_eventuallyEq
    (Filter.Eventually.mono hri fun z hz ↦ (hφ_strict.injective (hz.trans (hφψ z).symm)).symm)

namespace ReactionRates

private lemma exists_sqrt_reparam {z : ℝ → ℝ × ℝ} (hz : ContinuousOn z (Ici 0)) :
    let q : ℝ → ℝ := fun u ↦ Real.sqrt (1 + (z u).1 ^ 2 + (z u).2 ^ 2)
    (∀ u, 1 ≤ q u) ∧ ∃ T : ℝ → ℝ, Continuous T ∧ Monotone T ∧ T 0 = 0 ∧ (∀ σ ≥ 0, 0 ≤ T σ) ∧
      Tendsto T atTop atTop ∧ ∀ σ : ℝ, HasDerivAt T (q (max (T σ) 0))⁻¹ σ := by
  intro q
  have hq_ge : ∀ u, 1 ≤ q u := fun u ↦
    Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith [sq_nonneg (z u).1, sq_nonneg (z u).2])
  have hq_cont : ContinuousOn q (Ici 0) := Real.continuous_sqrt.comp_continuousOn <|
    (continuousOn_const.add ((ContinuousOn.fst hz).pow 2)).add ((ContinuousOn.snd hz).pow 2)
  obtain ⟨T, hT_mono, hT0, hT_nn, hT_top, hTd⟩ := exists_inv_integral_pos le_rfl zero_lt_one
    hq_cont (fun u _ ↦ zero_lt_one.trans_le (hq_ge u)) (fun u _ ↦ hq_ge u)
  exact ⟨hq_ge, T, continuous_iff_continuousAt.mpr fun s ↦ (hTd s).continuousAt,
    hT_mono, hT0, hT_nn, hT_top, hTd⟩

lemma sphere_eq_lift_reparam_Ici (r : ReactionRates) {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol r.field univ x₀ x) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ0 : γ 0 = liftUpperHemisphere x₀)
    (hγ : ∀ σ ∈ Ici 0, HasDerivWithinAt γ (r.sphereField (γ σ)) (Ici 0) σ) :
    ∃ T : ℝ → ℝ, T 0 = 0 ∧ (∀ σ ≥ 0, 0 ≤ T σ) ∧ Tendsto T atTop atTop ∧
      ∀ σ ≥ 0, γ σ = liftUpperHemisphere (x (T σ)) := by
  obtain ⟨hq_ge, T, _, _, hT0, hT_nn, hT_top, hTd⟩ := exists_sqrt_reparam hx.continuousOn
  let δ : ℝ → EuclideanSpace ℝ (Fin 3) := fun σ ↦ liftUpperHemisphere (x (T σ))
  have hδ_sol : ODE.IsGlobalForwardODESol r.sphereField univ (liftUpperHemisphere x₀) δ := by
    refine ⟨by simp [δ, hT0, hx.apply_zero], fun _ _ ↦ mem_univ _, fun σ hσ ↦ ?_⟩
    have h1 := r.hasDerivWithinAt_liftUpperHemisphere_of_field
      (fun u hu ↦ hx.hasDerivWithinAt hu) (hT_nn σ hσ)
    refine (h1.scomp σ (hTd σ).hasDerivWithinAt (fun u hu ↦ hT_nn u hu)).congr_deriv ?_
    rw [max_eq_left (hT_nn σ hσ), smul_smul, inv_mul_cancel₀ (zero_lt_one.trans_le (hq_ge _)).ne',
      one_smul]
  exact ⟨T, hT0, hT_nn, hT_top, fun σ hσ ↦ ODE.eqOn_Ici_of_locallyLipschitzOn
    r.locallyLipschitzOn_sphereField ⟨hγ0, fun _ _ ↦ mem_univ _, hγ⟩ hδ_sol hσ⟩

lemma sphere_eq_lift_reparam_Iic (r : ReactionRates) {y : ℝ → ℝ × ℝ}
    (hy : ∀ t ∈ Iic 0, HasDerivWithinAt y (r.field (y t)) (Iic 0) t)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ0 : γ 0 = liftUpperHemisphere (y 0))
    (hγ : ∀ σ : ℝ, HasDerivAt γ (r.sphereField (γ σ)) σ) :
    ∃ T : ℝ → ℝ, Continuous T ∧ Monotone T ∧ T 0 = 0 ∧ (∀ σ ≥ 0, 0 ≤ T σ) ∧
      Tendsto T atTop atTop ∧ ∀ σ ≤ 0, γ σ = liftUpperHemisphere (y (-T (-σ))) := by
  have hyr : ContinuousOn (fun u ↦ y (-u)) (Ici 0) :=
    ContinuousOn.comp (fun t ht ↦ (hy t ht).continuousWithinAt) continuous_neg.continuousOn
      fun _ (hu : 0 ≤ _) ↦ neg_nonpos.mpr hu
  obtain ⟨hq_ge, T, hT_cont, hT_mono, hT0, hT_nn, hT_top, hTd⟩ := exists_sqrt_reparam hyr
  let δ : ℝ → EuclideanSpace ℝ (Fin 3) := fun σ ↦ liftUpperHemisphere (y (-T σ))
  have hlip_neg : LocallyLipschitzOn univ (-r.sphereField) := fun X hX ↦
    let ⟨K, U, hU, hL⟩ := r.locallyLipschitzOn_sphereField hX; ⟨K, U, hU, hL.neg⟩
  have hδ_sol :
      ODE.IsGlobalForwardODESol (-r.sphereField) univ (liftUpperHemisphere (y 0)) δ := by
    refine ⟨by simp [δ, hT0], fun _ _ ↦ mem_univ _, fun σ (hσ : 0 ≤ σ) ↦ ?_⟩
    have h1 := r.hasDerivWithinAt_liftUpperHemisphere_of_field hy (neg_nonpos.mpr (hT_nn σ hσ))
    have hnegT := (hTd σ).fun_neg.hasDerivWithinAt (s := Ici 0)
    rw [max_eq_left (hT_nn σ hσ)] at hnegT
    refine (h1.scomp σ hnegT (fun u hu ↦ neg_nonpos.mpr (hT_nn u hu))).congr_deriv ?_
    rw [smul_smul, neg_mul, inv_mul_cancel₀ (zero_lt_one.trans_le (hq_ge _)).ne', neg_one_smul]; rfl
  have hγ_sol : ODE.IsGlobalForwardODESol (-r.sphereField) univ (liftUpperHemisphere (y 0))
      (fun σ ↦ γ (-σ)) := ⟨by simpa using hγ0, fun _ _ ↦ mem_univ _, fun σ _ ↦
    (by simpa [Function.comp_def] using (hγ (-σ)).scomp σ (hasDerivAt_neg σ) :
      HasDerivAt (fun s ↦ γ (-s)) (-r.sphereField (γ (-σ))) σ).hasDerivWithinAt⟩
  exact ⟨T, hT_cont, hT_mono, hT0, hT_nn, hT_top, fun σ hσ ↦ by
    simpa [δ] using ODE.eqOn_Ici_of_locallyLipschitzOn hlip_neg hγ_sol hδ_sol (neg_nonneg.mpr hσ)⟩

lemma planar_bwd_of_sphere_tendsto_atBot (r : ReactionRates) {x₀ : ℝ × ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ∀ σ : ℝ, HasDerivAt γ (r.sphereField (γ σ)) σ)
    (htend : Tendsto γ atBot (𝓝 (liftUpperHemisphere x₀))) :
    (∀ σ : ℝ, γ σ ∈ poincareSphere ∧ 0 < γ σ 2) ∧ ∃ (S : ℝ → ℝ) (y : ℝ → ℝ × ℝ),
      IsIntegralCurveOn y (fun _ w ↦ r.field w) (Iic 0) ∧
      Tendsto y atBot (𝓝 x₀) ∧ ∀ t ≤ 0, γ (S t) = liftUpperHemisphere (y t) := by
  have hnorm_const : ∀ σ : ℝ, ‖γ σ‖ = ‖γ 0‖ := fun σ ↦
    r.norm_eq_of_hasDerivAt_sphereField convex_univ (mem_univ 0) (fun s _ ↦ hγ s) σ (mem_univ σ)
  have h1 : ‖liftUpperHemisphere x₀‖ = 1 := by
    simpa [poincareSphere_def, mem_sphere_zero_iff_norm] using
      liftUpperHemisphere_mem_poincareSphere x₀
  have hnorm0 : ‖γ 0‖ = 1 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (.of_forall fun σ ↦ (hnorm_const σ).symm)) (h1 ▸ htend.norm)
  have hS_all : ∀ σ : ℝ, γ σ ∈ poincareSphere := fun σ ↦ by
    rw [poincareSphere_def, mem_sphere_zero_iff_norm, hnorm_const σ, hnorm0]
  let c₀ : ℝ := liftUpperHemisphere x₀ 2 / 2
  have hc₀ : 0 < c₀ := half_pos (liftUpperHemisphere_two_pos x₀)
  have hγ2_lim : Tendsto (fun σ ↦ γ σ 2) atBot (𝓝 (liftUpperHemisphere x₀ 2)) :=
    ((EuclideanSpace.proj (2 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.tendsto _).comp htend
  have hc₀_lt : c₀ < liftUpperHemisphere x₀ 2 := by
    dsimp [c₀]; linarith [liftUpperHemisphere_two_pos x₀]
  obtain ⟨σ₀, hσ₀⟩ := (hγ2_lim.eventually (Ioi_mem_nhds hc₀_lt)).exists
  have hpos_all : ∀ σ : ℝ, 0 < γ σ 2 := fun σ ↦
    (r.sphereField_sol_equator_sign ordConnected_univ (fun s _ ↦ (hγ s).hasDerivWithinAt)
      (mem_univ σ₀) (mem_univ σ)).2.1 (hc₀.trans hσ₀)
  obtain ⟨U₁, hU₁⟩ := eventually_atTop.mp <|
    tendsto_neg_atTop_atBot.eventually (hγ2_lim.eventually (Ici_mem_nhds hc₀_lt))
  let q : ℝ → ℝ := fun u ↦ γ (-u) 2
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun s ↦ (hγ s).continuousAt
  have hq_cont : ContinuousOn q (Ici 0) :=
    (((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      hγ_cont).comp continuous_neg).continuousOn
  obtain ⟨ψ, _, _, hψ_nn, hψ_top, hψd⟩ := exists_inv_integral_pos (le_max_right U₁ 0) hc₀ hq_cont
    (fun u _ ↦ hpos_all (-u)) fun u hu ↦ hU₁ u ((le_max_left U₁ 0).trans hu)
  let S : ℝ → ℝ := fun t ↦ -ψ (-t); let y : ℝ → ℝ × ℝ := fun t ↦ centralProj (γ (S t))
  have hS_bot : Tendsto S atBot atBot :=
    tendsto_neg_atTop_atBot.comp (hψ_top.comp tendsto_neg_atBot_atTop)
  refine ⟨fun σ ↦ ⟨hS_all σ, hpos_all σ⟩, S, y, fun t (ht : t ≤ 0) ↦ ?_, ?_,
    fun t _ ↦ (liftUpperHemisphere_centralProj (hS_all (S t)) (hpos_all (S t))).symm⟩
  · have hcp' : HasDerivAt (fun s ↦ centralProj (γ s)) ((γ (S t) 2) • r.field (y t)) (S t) :=
      (r.hasDerivWithinAt_centralProj_of_sphereField (fun s _ ↦ hS_all s)
        (fun s _ ↦ (hpos_all s).ne') (fun s _ ↦ (hγ s).hasDerivWithinAt)
        (mem_univ (S t))).hasDerivAt univ_mem
    have h1 : HasDerivAt (fun s ↦ ψ (-s)) (-(q (max (ψ (-t)) 0))⁻¹) t := by
      simpa [Function.comp_def] using (hψd (-t)).scomp t (hasDerivAt_neg t)
    have hSd := h1.fun_neg; rw [max_eq_left (hψ_nn (-t) (neg_nonneg.mpr ht)), neg_neg] at hSd
    exact ((hcp'.scomp t hSd).congr_deriv <| by
      rw [smul_smul, inv_mul_cancel₀ (hpos_all (S t)).ne', one_smul]).hasDerivWithinAt
  · have hγS := htend.comp hS_bot
    have hp : ∀ i : Fin 3, Tendsto (fun t ↦ γ (S t) i) atBot (𝓝 (liftUpperHemisphere x₀ i)) :=
      fun i ↦ ((EuclideanSpace.proj i :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.tendsto _).comp hγS
    have hne : liftUpperHemisphere x₀ 2 ≠ 0 := (liftUpperHemisphere_two_pos x₀).ne'
    have hlim : Tendsto (fun t ↦ (γ (S t) 0 / γ (S t) 2, γ (S t) 1 / γ (S t) 2)) atBot
        (𝓝 (centralProj (liftUpperHemisphere x₀))) := by
      rw [centralProj_def]; exact ((hp 0).div (hp 2) hne).prodMk_nhds ((hp 1).div (hp 2) hne)
    rw [centralProj_liftUpperHemisphere] at hlim
    exact hlim.congr fun t ↦ (centralProj_def (γ (S t))).symm

/-! ### 2. Supercritical and Critical First-Quadrant Convergence to $P_1$ -/

lemma hasDerivWithinAt_coords_Ici {r : ReactionRates} {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol r.field univ x₀ x) {t : ℝ} (ht : t ∈ Ici 0) :
    HasDerivWithinAt (fun u ↦ (x u).1) (r.sDot (x t).1 (x t).2) (Ici 0) t ∧
      HasDerivWithinAt (fun u ↦ (x u).2) (r.cDot (x t).1 (x t).2) (Ici 0) t := by
  have hd := hx.hasDerivWithinAt ht; rw [field_apply] at hd
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd⟩

lemma tendsto_fst_atTop_of_snd_le {r : ReactionRates} {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol r.field univ x₀ x) {T₁ C η : ℝ} (hT₁ : 0 ≤ T₁) (hη : 0 < η)
    (hbd : ∀ t ≥ T₁, (x t).2 ≤ C ∧ η ≤ r.k0 - r.k2 * (x t).2) :
    Tendsto (fun t ↦ (x t).1) atTop atTop := by
  have hsum_d : ∀ t ∈ Ici T₁, HasDerivWithinAt (fun u ↦ (x u).1 + (x u).2)
      (r.k0 - r.k2 * (x t).2) (Ici T₁) t := fun t ht ↦ by
    obtain ⟨hsd, hcd⟩ := hasDerivWithinAt_coords_Ici hx (hT₁.trans ht)
    exact ((hsd.add hcd).congr_deriv (r.sDot_add_cDot _ _)).mono (Ici_subset_Ici.mpr hT₁)
  have hsum_top : Tendsto (fun t ↦ (x t).1 + (x t).2) atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_ge_atTop T₁ |>.mono fun t ht ↦
      linear_lower_on_Icc (f := fun u ↦ (x u).1 + (x u).2) ht
        (fun u hu ↦ (hsum_d u hu.1).mono Icc_subset_Ici_self) fun u hu ↦ (hbd u hu.1).2) <|
      tendsto_const_nhds.add_atTop (Tendsto.const_mul_atTop hη
        (tendsto_id.atTop_add tendsto_const_nhds))
  exact tendsto_atTop_mono' atTop (eventually_ge_atTop T₁ |>.mono fun t ht ↦
    show (x t).1 + (x t).2 - C ≤ (x t).1 by linarith [(hbd t ht).1])
    (hsum_top.atTop_add tendsto_const_nhds)

private lemma tendsto_c_and_equatorP1_of_tendsto_s {r : ReactionRates} (hr : r.IsNonneg)
    (hsum : 0 < r.km1 + r.k2) (hk1 : 0 < r.k1) (heT : 0 < r.eT) {x₀ : ℝ × ℝ}
    (hx₀ : x₀ ∈ firstQuadrant) {x : ℝ → ℝ × ℝ} (hx : ODE.IsGlobalForwardODESol r.field univ x₀ x)
    (hs_top : Tendsto (fun t ↦ (x t).1) atTop atTop) :
    Tendsto (fun t ↦ (x t).2) atTop (𝓝 r.eT) ∧
      Tendsto (fun t ↦ liftUpperHemisphere (x t)) atTop (𝓝 equatorP1) := by
  obtain ⟨_, _, hk1_nn, _, _⟩ := isNonneg_iff.mp hr
  obtain ⟨T₀, hT₀, hstrip⟩ := r.exists_time_mem_invariantStrip hr hsum heT hx₀ hx
  have hc_lim : Tendsto (fun t ↦ (x t).2) atTop (𝓝 r.eT) := tendsto_order.mpr ⟨fun a ha ↦ by
    let m : ℝ := min (r.eT - a) r.eT; have hm : 0 < m := lt_min (sub_pos.mpr ha) heT
    let S : ℝ := 2 * r.eT * (r.km1 + r.k2) / (r.k1 * m) + 1
    have hS_pos : 0 < S := by dsimp [S]; positivity
    have hdenS : 0 < r.k1 * S + r.km1 + r.k2 := by linarith [mul_pos hk1 hS_pos]
    have hgap : r.eT - r.cNullcline S < m / 2 := by
      have hid : r.eT - r.cNullcline S = r.eT * (r.km1 + r.k2) / (r.k1 * S + r.km1 + r.k2) := by
        rw [cNullcline_apply]; field_simp [hdenS.ne']; ring
      rw [hid, div_lt_div_iff₀ hdenS two_pos]
      have hmul : r.k1 * m * S = 2 * r.eT * (r.km1 + r.k2) + r.k1 * m := by
        dsimp [S]; field_simp [(mul_pos hk1 hm).ne']
      linarith [mul_pos hk1 hm, mul_pos hsum hm]
    let L : ℝ := r.eT - m / 2; have hδ : 0 < r.cNullcline S - L := by dsimp [L]; linarith
    obtain ⟨T₁, hT₁⟩ :=
      eventually_atTop.mp ((eventually_ge_atTop T₀).and (hs_top.eventually_ge_atTop S))
    have hc_d : ∀ t ∈ Ici T₁, HasDerivWithinAt (fun u ↦ (x u).2) (r.cDot (x t).1 (x t).2)
        (Ici T₁) t := fun t ht ↦
      ((hasDerivWithinAt_coords_Ici hx (hT₀.trans ((hT₁ T₁ le_rfl).1.trans ht))).2).mono
        (Ici_subset_Ici.mpr (hT₀.trans (hT₁ T₁ le_rfl).1))
    obtain ⟨T₂, _, hgeL⟩ := eventually_ge_of_deriv_ge_pos (L := L) (mul_pos hsum hδ) hc_d
      fun t ht hle ↦ by
        have hS_le : S ≤ (x t).1 := (hT₁ t ht).2
        have hmono := r.cNullcline_mono hr hS_le hdenS
        have hdent : 0 < r.k1 * (x t).1 + r.km1 + r.k2 := by nlinarith [hk1_nn]
        rw [r.cDot_factorization hdent.ne' (x t).2]
        nlinarith [mul_nonneg (mul_nonneg hk1_nn (hS_pos.le.trans hS_le)) hδ.le]
    exact eventually_atTop.mpr ⟨T₂, fun t ht ↦ by
      have := hgeL t ht; dsimp [L] at this; linarith [min_le_left (r.eT - a) r.eT]⟩,
    fun b hb ↦ (eventually_ge_atTop T₀).mono fun t ht ↦
      lt_of_le_of_lt (mem_invariantStrip_iff.mp (hstrip t ht)).2.2 hb⟩
  have hcs : Tendsto (fun t ↦ (x t).2 / (x t).1) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hc_lim.mul (tendsto_inv_atTop_zero.comp hs_top)
  exact ⟨hc_lim, tendsto_liftUpperHemisphere_equatorP1_of hs_top hcs⟩

/-- In the supercritical influx regime $k_2 e_T < k_0$ under nonnegative generic parameters,
every global forward solution starting in `firstQuadrant` satisfies $s(t) \to +\infty$,
$c(t) \to e_T$, and converges to $P_1$ on `poincareSphere` as $t \to +\infty$. -/
theorem tendsto_equatorP1_of_supercritical_firstQuadrant {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k2 * r.eT < r.k0) {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ firstQuadrant)
    {x : ℝ → ℝ × ℝ} (hx : ODE.IsGlobalForwardODESol r.field univ x₀ x) :
    Tendsto (fun t ↦ (x t).1) atTop atTop ∧ Tendsto (fun t ↦ (x t).2) atTop (𝓝 r.eT) ∧
      Tendsto (fun t ↦ liftUpperHemisphere (x t)) atTop (𝓝 equatorP1) := by
  obtain ⟨_, heT_nn, hk1_nn, hk2_nn, hkm1_nn⟩ := isNonneg_iff.mp hr
  obtain ⟨hk1_ne, hk2_ne, _⟩ := isGeneric_iff.mp hgen
  have hk1 : 0 < r.k1 := lt_of_le_of_ne hk1_nn hk1_ne.symm
  have hk2 : 0 < r.k2 := lt_of_le_of_ne hk2_nn hk2_ne.symm
  have hk0 : 0 < r.k0 := lt_of_le_of_lt (mul_nonneg hk2_nn heT_nn) hcap
  have hsum : 0 < r.km1 + r.k2 := by linarith
  have hQ : ∀ t ≥ 0, x t ∈ firstQuadrant := fun t ht ↦ r.isPositivelyInvariant_firstQuadrant hr x
    (by rwa [hx.apply_zero]) (by rwa [hx.apply_zero]) t ht
  rcases eq_or_lt_of_le heT_nn with heT0 | heT
  · have heT0' : r.eT = 0 := heT0.symm
    have hc_bd : ∀ t ≥ 0, (x t).2 ≤ x₀.2 * Real.exp (-(r.km1 + r.k2) * t) := fun t ht ↦ by
      have hcd : ∀ u ∈ Ioo 0 t, HasDerivAt (fun s ↦ (x s).2) (r.cDot (x u).1 (x u).2) u :=
        fun u hu ↦ ((hasDerivWithinAt_coords_Ici hx hu.1.le).2).hasDerivAt (Ici_mem_nhds hu.1)
      have hle := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht
        (ContinuousOn.snd hx.continuousOn |>.mono Icc_subset_Ici_self) continuousOn_const
        (intervalIntegrable_const (c := -(r.km1 + r.k2))) hcd fun u hu ↦ by
          have hQu := mem_firstQuadrant_iff.mp (hQ u hu.1.le)
          rw [cDot_apply, heT0']; nlinarith [mul_nonneg (mul_nonneg hk1_nn hQu.2) hQu.1]
      rwa [hx.apply_zero, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        show t * -(r.km1 + r.k2) = -(r.km1 + r.k2) * t by ring] at hle
    have hc_lim : Tendsto (fun t ↦ (x t).2) atTop (𝓝 r.eT) := by
      rw [heT0']; refine squeeze_zero'
        (eventually_ge_atTop 0 |>.mono fun t ht ↦ (mem_firstQuadrant_iff.mp (hQ t ht)).2)
        (eventually_ge_atTop 0 |>.mono hc_bd) ?_
      simpa [mul_zero] using tendsto_const_nhds.mul <|
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp <| (eventually_ge_atTop 0).and <|
      hc_lim.eventually (Iic_mem_nhds (by rw [heT0']; positivity : r.eT < r.k0 / (2 * r.k2)))
    have hs_top : Tendsto (fun t ↦ (x t).1) atTop atTop :=
      tendsto_fst_atTop_of_snd_le hx (hT₁ T₁ le_rfl).1 (half_pos hk0) fun u hu ↦
        ⟨(hT₁ u hu).2, by
          have := mul_le_mul_of_nonneg_left (hT₁ u hu).2 hk2.le
          linarith [show r.k2 * (r.k0 / (2 * r.k2)) = r.k0 / 2 by field_simp [hk2.ne']]⟩
    have hcs : Tendsto (fun t ↦ (x t).2 / (x t).1) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hc_lim.mul (tendsto_inv_atTop_zero.comp hs_top)
    exact ⟨hs_top, hc_lim, tendsto_liftUpperHemisphere_equatorP1_of hs_top hcs⟩
  · obtain ⟨T₀, hT₀, hstrip⟩ := r.exists_time_mem_invariantStrip hr hsum heT hx₀ hx
    have hs_top : Tendsto (fun t ↦ (x t).1) atTop atTop :=
      tendsto_fst_atTop_of_snd_le hx hT₀ (sub_pos.mpr hcap) fun u hu ↦
        ⟨(mem_invariantStrip_iff.mp (hstrip u hu)).2.2,
          by nlinarith [(mem_invariantStrip_iff.mp (hstrip u hu)).2.2]⟩
    obtain ⟨hc_lim, hP1⟩ := tendsto_c_and_equatorP1_of_tendsto_s hr hsum hk1 heT hx₀ hx hs_top
    exact ⟨hs_top, hc_lim, hP1⟩

private lemma tendsto_sphereField_of_firstQuadrant {r : ReactionRates} (hr : r.IsNonneg)
    (hconv : ∀ {x₀ : ℝ × ℝ}, x₀ ∈ firstQuadrant → ∀ {x : ℝ → ℝ × ℝ},
      ODE.IsGlobalForwardODESol r.field univ x₀ x → Tendsto (fun t ↦ (x t).2) atTop (𝓝 r.eT) ∧
        Tendsto (fun t ↦ liftUpperHemisphere (x t)) atTop (𝓝 equatorP1))
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ∀ t : ℝ, HasDerivAt γ (r.sphereField (γ t)) t)
    (hS : γ 0 ∈ poincareSphere) (h0 : 0 ≤ γ 0 0) (h1 : 0 ≤ γ 0 1) (h2 : 0 < γ 0 2) :
    Tendsto γ atTop (𝓝 equatorP1) ∧ Tendsto (fun t ↦ (centralProj (γ t)).2) atTop (𝓝 r.eT) := by
  have hx₀ : centralProj (γ 0) ∈ firstQuadrant := by
    rw [mem_firstQuadrant_iff, centralProj_fst, centralProj_snd]
    exact ⟨div_nonneg h0 h2.le, div_nonneg h1 h2.le⟩
  obtain ⟨x, hx, _, _⟩ := r.existsUnique_globalForward_firstQuadrant hr hx₀
  obtain ⟨hc_lim, hP1⟩ := hconv hx₀ hx
  obtain ⟨T, _, _, hT_top, hγ_eq⟩ := r.sphere_eq_lift_reparam_Ici hx
    (liftUpperHemisphere_centralProj hS h2).symm (fun σ _ ↦ (hγ σ).hasDerivWithinAt)
  exact ⟨(hP1.comp hT_top).congr' (eventually_ge_atTop 0 |>.mono fun σ hσ ↦ (hγ_eq σ hσ).symm),
    (hc_lim.comp hT_top).congr' (eventually_ge_atTop 0 |>.mono fun σ hσ ↦ by simp [hγ_eq σ hσ])⟩

/-- In the supercritical influx regime $k_2 e_T < k_0$ under nonnegative generic parameters,
every global trajectory of `sphereField` on `poincareSphere` starting in
$\{X \in S^2 \mid X_1 \ge 0,\; X_2 \ge 0,\; X_3 > 0\}$ converges to `equatorP1` with projected
complex coordinate converging to $e_T$. -/
theorem tendsto_sphereField_equatorP1_of_supercritical {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k2 * r.eT < r.k0) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ t : ℝ, HasDerivAt γ (r.sphereField (γ t)) t) (hS : γ 0 ∈ poincareSphere)
    (h0 : 0 ≤ γ 0 0) (h1 : 0 ≤ γ 0 1) (h2 : 0 < γ 0 2) :
    Tendsto γ atTop (𝓝 equatorP1) ∧ Tendsto (fun t ↦ (centralProj (γ t)).2) atTop (𝓝 r.eT) :=
  tendsto_sphereField_of_firstQuadrant hr (fun {_} hx₀ {_} hx ↦
    (r.tendsto_equatorP1_of_supercritical_firstQuadrant hr hgen hcap hx₀ hx).2) hγ hS h0 h1 h2

/-- In the critical boundary regime $k_2 e_T = k_0$ with nonnegative parameters, $k_1 \neq 0$,
$k_2 \neq 0$, and $e_T > 0$, every global forward solution starting in `firstQuadrant` satisfies
$s(t) \to +\infty$, $c(t) \to e_T$, and converges to $P_1$ on `poincareSphere`. -/
theorem tendsto_equatorP1_of_critical_firstQuadrant {r : ReactionRates} (hr : r.IsNonneg)
    (hk1 : r.k1 ≠ 0) (hk2 : r.k2 ≠ 0) (heT : 0 < r.eT) (hcap : r.k2 * r.eT = r.k0)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ firstQuadrant) {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol r.field univ x₀ x) :
    Tendsto (fun t ↦ (x t).1) atTop atTop ∧ Tendsto (fun t ↦ (x t).2) atTop (𝓝 r.eT) ∧
      Tendsto (fun t ↦ liftUpperHemisphere (x t)) atTop (𝓝 equatorP1) := by
  obtain ⟨_, _, hk1_nn, hk2_nn, hkm1_nn⟩ := isNonneg_iff.mp hr
  have hk1_pos : 0 < r.k1 := lt_of_le_of_ne hk1_nn hk1.symm
  have hk2_pos : 0 < r.k2 := lt_of_le_of_ne hk2_nn hk2.symm
  have hsum : 0 < r.km1 + r.k2 := by linarith
  obtain ⟨T₀, hT₀, hstrip⟩ := r.exists_time_mem_invariantStrip hr hsum heT hx₀ hx
  let φ : ℝ → ℝ := fun t ↦ (x t).1 + (x t).2
  have hφ_d : ∀ t ∈ Ici T₀,
      HasDerivWithinAt φ (r.k2 * (r.eT - (x t).2)) (Ici T₀) t := fun t ht ↦ by
    obtain ⟨hsd, hcd⟩ := hasDerivWithinAt_coords_Ici hx (hT₀.trans ht)
    exact ((hsd.add hcd).congr_deriv (by rw [r.sDot_add_cDot, ← hcap]; ring)).mono
      (Ici_subset_Ici.mpr hT₀)
  have hφ_mono : MonotoneOn φ (Ici T₀) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T₀)
    (fun t ht ↦ (hφ_d t ht).continuousWithinAt)
    (fun t ht ↦ (hφ_d t (interior_subset ht)).mono interior_subset) fun t ht ↦
      mul_nonneg hk2_nn
        (sub_nonneg.mpr (mem_invariantStrip_iff.mp (hstrip t (interior_subset ht))).2.2)
  have hφ_top : Tendsto φ atTop atTop := tendsto_atTop.mpr fun B ↦ by
    by_contra hnb; have hM : ∀ t ≥ T₀, φ t ≤ B := fun t ht ↦ by
      by_contra hgt; push Not at hgt
      exact hnb (eventually_atTop.mpr ⟨t, fun u hu ↦ hgt.le.trans (hφ_mono ht (ht.trans hu) hu)⟩)
    let M' : ℝ := max B 0; have hM'_nn : 0 ≤ M' := le_max_right B 0
    have hdenM : 0 < r.k1 * M' + r.km1 + r.k2 := by linarith [mul_nonneg hk1_nn hM'_nn]
    have hlt_eT : r.cNullcline M' < r.eT := by
      have hid : r.eT - r.cNullcline M' = r.eT * (r.km1 + r.k2) / (r.k1 * M' + r.km1 + r.k2) := by
        rw [cNullcline_apply]; field_simp [hdenM.ne']; ring
      linarith [div_pos (mul_pos heT hsum) hdenM]
    let U : ℝ := (r.cNullcline M' + r.eT) / 2
    have hU_gt : r.cNullcline M' < U := by dsimp [U]; linarith
    have hU_lt : U < r.eT := by dsimp [U]; linarith
    have hc_d : ∀ t ∈ Ici T₀, HasDerivWithinAt (fun u ↦ (x u).2) (r.cDot (x t).1 (x t).2)
        (Ici T₀) t := fun t ht ↦
      ((hasDerivWithinAt_coords_Ici hx (hT₀.trans ht)).2).mono (Ici_subset_Ici.mpr hT₀)
    obtain ⟨T₁, hT₁, hleU⟩ := eventually_le_of_deriv_le_neg (U := U)
      (mul_pos hsum (sub_pos.mpr hU_gt)) hc_d fun t ht hge ↦ by
        have hst := mem_invariantStrip_iff.mp (hstrip t ht)
        have hs_le : (x t).1 ≤ M' := by
          have := hM t ht; dsimp [M', φ] at this ⊢; linarith [hst.2.1, le_max_left B 0]
        have hdent : 0 < r.k1 * (x t).1 + r.km1 + r.k2 := by linarith [mul_nonneg hk1_nn hst.1]
        have hcm := r.cNullcline_mono hr hs_le hdent
        rw [r.cDot_factorization hdent.ne' (x t).2]; nlinarith [mul_nonneg hk1_nn hst.1]
    obtain ⟨T₂, hT₂, hgeB⟩ := eventually_ge_of_deriv_ge_pos (L := B + 1)
      (mul_pos hk2_pos (sub_pos.mpr hU_lt))
      (fun t ht ↦ (hφ_d t (hT₁.trans ht)).mono (Ici_subset_Ici.mpr hT₁))
      (fun t ht _ ↦ mul_le_mul_of_nonneg_left (sub_le_sub_left (hleU t ht) r.eT) hk2_nn)
    linarith [hM T₂ (hT₁.trans hT₂), hgeB T₂ le_rfl]
  have hs_top : Tendsto (fun t ↦ (x t).1) atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_ge_atTop T₀ |>.mono fun t ht ↦
      show φ t - r.eT ≤ (x t).1 by
        dsimp [φ]; linarith [(mem_invariantStrip_iff.mp (hstrip t ht)).2.2])
      (hφ_top.atTop_add tendsto_const_nhds)
  obtain ⟨hc_lim, hP1⟩ := tendsto_c_and_equatorP1_of_tendsto_s hr hsum hk1_pos heT hx₀ hx hs_top
  exact ⟨hs_top, hc_lim, hP1⟩

/-- In the critical boundary regime $k_2 e_T = k_0$ with nonnegative parameters, $k_1 \neq 0$,
$k_2 \neq 0$, and $e_T > 0$, every global trajectory of `sphereField` on `poincareSphere`
starting in $\{X \in S^2 \mid X_1 \ge 0,\; X_2 \ge 0,\; X_3 > 0\}$ converges to `equatorP1`
with projected complex coordinate converging to $e_T$. -/
theorem tendsto_sphereField_equatorP1_of_critical {r : ReactionRates} (hr : r.IsNonneg)
    (hk1 : r.k1 ≠ 0) (hk2 : r.k2 ≠ 0) (heT : 0 < r.eT) (hcap : r.k2 * r.eT = r.k0)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ∀ t : ℝ, HasDerivAt γ (r.sphereField (γ t)) t)
    (hS : γ 0 ∈ poincareSphere) (h0 : 0 ≤ γ 0 0) (h1 : 0 ≤ γ 0 1) (h2 : 0 < γ 0 2) :
    Tendsto γ atTop (𝓝 equatorP1) ∧ Tendsto (fun t ↦ (centralProj (γ t)).2) atTop (𝓝 r.eT) :=
  tendsto_sphereField_of_firstQuadrant hr (fun {_} hx₀ {_} hx ↦
    (r.tendsto_equatorP1_of_critical_firstQuadrant hr hk1 hk2 heT hcap hx₀ hx).2) hγ hS h0 h1 h2


end ReactionRates

end Papers.arxiv_2101_05532
