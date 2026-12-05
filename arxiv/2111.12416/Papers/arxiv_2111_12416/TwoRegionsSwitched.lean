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

public import Papers.arxiv_2111_12416.TwoRegionsDelay

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# True Switched-Flow Analysis for Section 2 Theorem 1

This module analyzes the true switched global flow `twoRegionFlow m k ε` starting from
`\mathbf{p}^a = (0, -\varepsilon, m\varepsilon)` in Section 2 of Penalva,
Desroches, Teruel, and Vich (`arXiv:2111.12416v1`):

1. **Switched slice distance and delay**: `twoRegionSwitchedDistR`, `twoRegionSwitchedDelayTime`,
   and `twoRegionSwitchedDelay`, agreeing with `twoRegionDistR` only while the trajectory remains
   in `{x ≥ 0}`.
2. **Pre-exit crossing into `{x < 0}` (`twoRegionPointA_crosses_left_before_exit`)**: for small
   $\varepsilon > 0$ (both explicitly at $m = k = 1, \varepsilon = 10^{-3}$ and generally for all
   $m > 0, 0 < k < 2$), the unswitched right-zone solution `twoRegionSolR` crosses into
   $\{x < 0\}$ before reaching $d_R = 1$, forcing the true global flow `twoRegionFlow` to switch
   into $\{x < 0\}$ while `twoRegionSwitchedDistR < 1`.
3. **Cone trapping for `0 < k < m < 2` (`twoRegionFlow_pointA_cone_trapping_of_lt`)**: scaling
   homogeneity of `twoRegionFlow` combined with uniform contraction of `planarTwoZoneFlow (-m) k 0`
   yields `twoRegionSwitchedDistR m k ε t p^a ≤ C_d * (ε + ε * t)` for all `ε ≥ 0, t ≥ 0`,
   keeping any unit exit height bounded below away from `0` as `ε → 0^+`.

## Main declarations

* `Papers.arxiv_2111_12416.twoRegionSwitchedDistR`, `twoRegionSwitchedDelayTime`,
  `twoRegionSwitchedDelay`.
* `Papers.arxiv_2111_12416.twoRegionPointA_crosses_left_before_exit`.
* `Papers.arxiv_2111_12416.twoRegionFlow_pointA_cone_trapping_of_lt`.

## Source correspondence & errata

Corresponds to Section 2, Theorem 1 (`\label{thm:du}`, lines 323–340) of
`PDTV.tex`: while the unswitched right-zone formula `\eqref{eq:xR}`
gives $z_d(\varepsilon) \to 0$, for small $\varepsilon > 0$ the trajectory leaves $\{x \ge 0\}$
before reaching $d_R = 1$, and when $0 < k < m < 2$ the attracting cone traps the switched orbit
at $O(\varepsilon + \varepsilon t)$ distance from $\mathcal{S}_\varepsilon^r$.
-/

public section

open Filter Function Set
open scoped Topology

namespace Papers.arxiv_2111_12416

private theorem euclideanThree_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i; exacts [h0, h1, h2]

private theorem euclideanTwo_ext {u v : EuclideanSpace ℝ (Fin 2)}
    (h0 : u.ofLp 0 = v.ofLp 0) (h1 : u.ofLp 1 = v.ofLp 1) : u = v := by
  ext i; fin_cases i; exacts [h0, h1]

private theorem norm_sq_euclideanTwo (w : EuclideanSpace ℝ (Fin 2)) :
    ‖w‖ ^ 2 = w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private theorem hasDerivAt_toLp_three {f g h : ℝ → ℝ} {f' g' h' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 ![f s, g s, h s] : EuclideanSpace ℝ (Fin 3)))
      (WithLp.toLp 2 ![f', g', h']) t := by
  have heq : ∀ a b c : ℝ, (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)) =
      a • PiLp.single 2 0 1 + b • PiLp.single 2 1 1 + c • PiLp.single 2 2 1 :=
    fun _ _ _ ↦ by apply euclideanThree_ext <;> simp
  simp_rw [heq]; exact ((hf.smul_const _).add (hg.smul_const _)).add (hh.smul_const _)

private theorem pointA_def (m ε : ℝ) :
    twoRegionPointA m ε = WithLp.toLp 2 ![0, -ε, m * ε] := rfl

private theorem slicePointR_def (k z₀ ε t : ℝ) :
    twoRegionSlicePointR k z₀ ε t =
      WithLp.toLp 2 ![z₀ + ε * t + k * ε, k * (z₀ + ε * t + k * ε) - ε, z₀ + ε * t] := rfl

/-- Horizontal-slice distance `d_R^{\mathrm{sw}}(t, p)` along the true switched global flow
`twoRegionFlow m k ε t p` to `twoRegionSlicePointR k (p 2) ε t`. -/
@[expose] noncomputable def twoRegionSwitchedDistR (m k ε t : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  dist (twoRegionFlow m k ε t p) (twoRegionSlicePointR k (p 2) ε t)

/-- Definitional expansion of `twoRegionSwitchedDistR`. -/
theorem twoRegionSwitchedDistR_def (m k ε t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    twoRegionSwitchedDistR m k ε t p =
      dist (twoRegionFlow m k ε t p) (twoRegionSlicePointR k (p 2) ε t) := rfl

/-- Minimal positive exit time `t_d^{\mathrm{sw}}(\varepsilon) > 0` where
`twoRegionSwitchedDistR m k ε t (twoRegionPointA m ε) = 1`. -/
@[expose] noncomputable def twoRegionSwitchedDelayTime (m k ε : ℝ) : ℝ :=
  sInf { t : ℝ | 0 < t ∧ twoRegionSwitchedDistR m k ε t (twoRegionPointA m ε) = 1 }

/-- True switched maximal delay `z_d^{\mathrm{sw}}(\varepsilon) =
m\varepsilon + \varepsilon t_d^{\mathrm{sw}}(\varepsilon)` from `\mathbf{p}^a`. -/
@[expose] noncomputable def twoRegionSwitchedDelay (m k ε : ℝ) : ℝ :=
  m * ε + ε * twoRegionSwitchedDelayTime m k ε

/-- Whenever `twoRegionSolR k ε s p` stays in `{0 ≤ x}` across `Set.uIcc 0 t`,
`twoRegionSwitchedDistR` agrees with `twoRegionDistR`. -/
theorem twoRegionSwitchedDistR_eq_twoRegionDistR_of_mem {m k ε t : ℝ} (hk0 : 0 < k) (hk2 : k < 2)
    {p : EuclideanSpace ℝ (Fin 3)} (hmem : ∀ s ∈ Set.uIcc 0 t, 0 ≤ (twoRegionSolR k ε s p) 0) :
    twoRegionSwitchedDistR m k ε t p = twoRegionDistR k ε t p :=
  (twoRegionDistR_eq_dist_twoRegionFlow_of_mem hk0 hk2 hmem).symm

private theorem continuous_twoRegionSwitchedDistR (m k ε : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun t : ℝ ↦ twoRegionSwitchedDistR m k ε t p) := by
  have hflow : Continuous (fun t : ℝ ↦ twoRegionFlow m k ε t p) :=
    (twoRegionFlow m k ε).continuous continuous_id' continuous_const
  have hpt : Continuous (fun t : ℝ ↦ twoRegionSlicePointR k (p 2) ε t) := by
    simp only [slicePointR_def]
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)
  exact hflow.dist hpt

private theorem twoRegionSolR_pointA_apply_zero (m k ε s : ℝ) :
    (twoRegionSolR k ε s (twoRegionPointA m ε)) 0 =
      ε * ((m + k) + s - Real.exp (k / 2 * s) *
        ((m + k) * Real.cos (Dynamics.focusFreq k * s) -
          (k * (m + k) / Real.sqrt (4 - k ^ 2)) * Real.sin (Dynamics.focusFreq k * s))) := by
  have hp0 : (twoRegionPointA m ε) 0 = 0 := rfl
  have hp1 : (twoRegionPointA m ε) 1 = -ε := rfl
  have hp2 : (twoRegionPointA m ε) 2 = m * ε := rfl
  change (twoRegionPointA m ε) 2 + ε * s + k * ε + Real.exp (k / 2 * s) *
      (((twoRegionPointA m ε) 0 - (twoRegionPointA m ε) 2 - k * ε) *
          Real.cos (Dynamics.focusFreq k * s) +
        ((k * ((twoRegionPointA m ε) 2 + k * ε + (twoRegionPointA m ε) 0) -
            2 * ((twoRegionPointA m ε) 1 + ε)) / Real.sqrt (4 - k ^ 2)) *
          Real.sin (Dynamics.focusFreq k * s)) = _
  rw [hp0, hp1, hp2]; ring

private theorem hasDerivAt_twoRegionSolR_pointA_zero {k : ℝ} (hk0 : 0 < k) (hk2 : k < 2)
    (m ε s : ℝ) :
    HasDerivAt (fun t ↦ (twoRegionSolR k ε t (twoRegionPointA m ε)) 0)
      (ε * (1 + ((m + k) / Dynamics.focusFreq k) * Real.exp (k / 2 * s) *
        Real.sin (Dynamics.focusFreq k * s))) s := by
  have hΔ : 0 < 4 - k ^ 2 := by nlinarith
  have hD_ne : Real.sqrt (4 - k ^ 2) ≠ 0 := (Real.sqrt_pos.2 hΔ).ne'
  set ξ := Dynamics.focusFreq k
  have hξ_def : ξ = Real.sqrt (4 - k ^ 2) / 2 := Dynamics.focusFreq_def k
  have hξ_pos : 0 < ξ := by rw [hξ_def]; positivity
  set A : ℝ := m + k
  set B : ℝ := -(k * (m + k) / Real.sqrt (4 - k ^ 2))
  have hosc : HasDerivAt
      (fun t ↦ Real.exp (k / 2 * t) * (A * Real.cos (ξ * t) + B * Real.sin (ξ * t)))
      (Real.exp (k / 2 * s) *
        ((k / 2 * A + ξ * B) * Real.cos (ξ * s) + (k / 2 * B - ξ * A) * Real.sin (ξ * s))) s := by
    have h1 := ((hasDerivAt_id' s).const_mul (k / 2)).exp
    have h2 := (((hasDerivAt_id' s).const_mul ξ).cos.const_mul A).add
      (((hasDerivAt_id' s).const_mul ξ).sin.const_mul B)
    refine (h1.mul h2).congr_deriv ?_
    dsimp; ring
  have hcos_coeff : k / 2 * A + ξ * B = 0 := by
    rw [hξ_def]; dsimp [A, B]; field_simp [hD_ne]; ring
  have hsin_coeff : k / 2 * B - ξ * A = -((m + k) / ξ) := by
    rw [hξ_def]; dsimp [A, B]; field_simp [hD_ne]
    rw [Real.sq_sqrt hΔ.le]; ring
  have hlin : HasDerivAt (fun t ↦ (m + k) + t) 1 s := by
    simpa using (hasDerivAt_id' s).const_add (m + k)
  have hcomb : HasDerivAt
      (fun t ↦ ε * (((m + k) + t) -
        Real.exp (k / 2 * t) * (A * Real.cos (ξ * t) + B * Real.sin (ξ * t))))
      (ε * (1 + ((m + k) / ξ) * Real.exp (k / 2 * s) * Real.sin (ξ * s))) s := by
    refine ((hlin.sub hosc).const_mul ε).congr_deriv ?_
    rw [hcos_coeff, hsin_coeff]; ring
  refine hcomb.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [twoRegionSolR_pointA_apply_zero]
  dsimp [A, B, ξ]; ring

private theorem twoRegionSolR_pointA_pos_Icc {m k ε : ℝ} (hm0 : 0 < m) (hk0 : 0 < k)
    (hk2 : k < 2) (hε : 0 < ε) :
    ∀ s ∈ Icc 0 (Real.pi / Dynamics.focusFreq k),
      0 ≤ (twoRegionSolR k ε s (twoRegionPointA m ε)) 0 ∧
      (0 < s → 0 < (twoRegionSolR k ε s (twoRegionPointA m ε)) 0) := by
  have hΔ : 0 < 4 - k ^ 2 := by nlinarith
  have hξ_pos : 0 < Dynamics.focusFreq k := by rw [Dynamics.focusFreq_def]; positivity
  set f : ℝ → ℝ := fun s ↦ (twoRegionSolR k ε s (twoRegionPointA m ε)) 0
  have hf_cont : ContinuousOn f (Icc 0 (Real.pi / Dynamics.focusFreq k)) :=
    (continuous_iff_continuousAt.2 fun s ↦
      (hasDerivAt_twoRegionSolR_pointA_zero hk0 hk2 m ε s).continuousAt).continuousOn
  have hmono : StrictMonoOn f (Icc 0 (Real.pi / Dynamics.focusFreq k)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / Dynamics.focusFreq k)) hf_cont
      fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(hasDerivAt_twoRegionSolR_pointA_zero hk0 hk2 m ε s).deriv]
    have hsin_nn : 0 ≤ Real.sin (Dynamics.focusFreq k * s) := by
      refine Real.sin_nonneg_of_nonneg_of_le_pi (mul_pos hξ_pos hs.1).le ?_
      exact (mul_le_mul_of_nonneg_left hs.2.le hξ_pos.le).trans_eq
        (mul_div_cancel₀ Real.pi hξ_pos.ne')
    have hmk : 0 ≤ (m + k) / Dynamics.focusFreq k := div_nonneg (by linarith) hξ_pos.le
    have hprod : 0 ≤ (m + k) / Dynamics.focusFreq k * Real.exp (k / 2 * s) *
        Real.sin (Dynamics.focusFreq k * s) :=
      mul_nonneg (mul_nonneg hmk (Real.exp_pos _).le) hsin_nn
    nlinarith
  have hf0 : f 0 = 0 := by
    dsimp [f]; rw [twoRegionSolR_zero, pointA_def]; simp
  intro s hs
  refine ⟨hf0 ▸ hmono.monotoneOn ⟨le_rfl, div_nonneg Real.pi_pos.le hξ_pos.le⟩ hs hs.1,
    fun hs_pos ↦ hf0 ▸ hmono ⟨le_rfl, div_nonneg Real.pi_pos.le hξ_pos.le⟩ hs hs_pos⟩

private theorem twoRegionFlow_pointA_crosses_of_neg_before_exit {m k ε T₀ : ℝ}
    (hm0 : 0 < m) (hk0 : 0 < k) (hk2 : k < 2) (hε : 0 < ε) (hT₀ : 0 < T₀)
    (hx_neg : (twoRegionSolR k ε T₀ (twoRegionPointA m ε)) 0 < 0)
    (hdist_lt : ∀ s ∈ Icc 0 T₀, twoRegionDistR k ε s (twoRegionPointA m ε) < 1) :
    ∃ t_cross ∈ Ioo 0 T₀, ∃ t_neg ∈ Ioo t_cross T₀,
      (∀ s ∈ Icc 0 t_cross, 0 ≤ (twoRegionSolR k ε s (twoRegionPointA m ε)) 0 ∧
        twoRegionFlow m k ε s (twoRegionPointA m ε) =
          twoRegionSolR k ε s (twoRegionPointA m ε)) ∧
      (twoRegionFlow m k ε t_cross (twoRegionPointA m ε)) 0 = 0 ∧
      (twoRegionFlow m k ε t_neg (twoRegionPointA m ε)) 0 < 0 ∧
      ∀ s ∈ Icc 0 t_neg, twoRegionSwitchedDistR m k ε s (twoRegionPointA m ε) < 1 := by
  have hΔ : 0 < 4 - k ^ 2 := by nlinarith
  have hξ_pos : 0 < Dynamics.focusFreq k := by rw [Dynamics.focusFreq_def]; positivity
  set T₁ := Real.pi / Dynamics.focusFreq k
  have hT₁_pos : 0 < T₁ := div_pos Real.pi_pos hξ_pos
  have hpos_Icc := twoRegionSolR_pointA_pos_Icc hm0 hk0 hk2 hε
  have hT₁_lt_T₀ : T₁ < T₀ := by
    by_contra! hle
    have hxT₀ := (hpos_Icc T₀ ⟨hT₀.le, hle⟩).2 hT₀
    linarith
  set xR : ℝ → ℝ := fun s ↦ (twoRegionSolR k ε s (twoRegionPointA m ε)) 0
  set yR : ℝ → ℝ := fun s ↦ (twoRegionSolR k ε s (twoRegionPointA m ε)) 1
  have hxR_cont : Continuous xR := continuous_iff_continuousAt.2 fun s ↦
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_twoRegionSolR hk0 hk2 ε (twoRegionPointA m ε) s)).continuousAt
  set S : Set ℝ := { s ∈ Icc T₁ T₀ | xR s < 0 }
  have hS_ne : S.Nonempty := ⟨T₀, ⟨hT₁_lt_T₀.le, le_rfl⟩, hx_neg⟩
  have hS_bdd : BddBelow S := ⟨T₁, fun _ hs ↦ hs.1.1⟩
  set t_cross := sInf S
  have ht_ge_T₁ : T₁ ≤ t_cross := le_csInf hS_ne fun _ hs ↦ hs.1.1
  have ht_pos : 0 < t_cross := lt_of_lt_of_le hT₁_pos ht_ge_T₁
  have ht_le_T₀ : t_cross ≤ T₀ := csInf_le hS_bdd ⟨⟨hT₁_lt_T₀.le, le_rfl⟩, hx_neg⟩
  have hx_nn_lt : ∀ s ∈ Ico 0 t_cross, 0 ≤ xR s := by
    intro s hs
    rcases le_or_gt s T₁ with hs1 | hs1
    · exact (hpos_Icc s ⟨hs.1, hs1⟩).1
    · by_contra! hlt
      exact absurd (csInf_le hS_bdd ⟨⟨hs1.le, hs.2.le.trans ht_le_T₀⟩, hlt⟩)
        (not_le.2 hs.2)
  have hx_t_cross : xR t_cross = 0 := by
    have hge : 0 ≤ xR t_cross := by
      have hlim : Tendsto xR (𝓝[<] t_cross) (𝓝 (xR t_cross)) :=
        hxR_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT ht_pos] with s hs
      exact hx_nn_lt s ⟨hs.1.le, hs.2⟩
    have hle : xR t_cross ≤ 0 := by
      by_contra! hpos
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 hxR_cont.continuousAt (xR t_cross) hpos
      obtain ⟨s, hsS, hs_lt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : t_cross < t_cross + δ)
      have hst : t_cross ≤ s := csInf_le hS_bdd hsS
      have hdist_s : dist s t_cross < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hst)]; linarith
      have h1 := hδ hdist_s
      rw [Real.dist_eq, abs_lt] at h1
      linarith [hsS.2]
    exact le_antisymm hle hge
  have ht_cross_lt : t_cross < T₀ := lt_of_le_of_ne ht_le_T₀ fun heq ↦ by
    rw [heq] at hx_t_cross; linarith
  have hx_mem_cross : ∀ s ∈ Icc 0 t_cross, 0 ≤ xR s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact hx_t_cross.ge
    · exact hx_nn_lt s ⟨hs.1, hlt⟩
  have hflow_cross : ∀ s ∈ Icc 0 t_cross,
      twoRegionFlow m k ε s (twoRegionPointA m ε) = twoRegionSolR k ε s (twoRegionPointA m ε) :=
    fun s hs ↦ twoRegionFlow_eq_twoRegionSolR_of_mem hk0 hk2 fun r hr ↦ by
      rw [uIcc_of_le hs.1] at hr
      exact hx_mem_cross r ⟨hr.1, hr.2.trans hs.2⟩
  have hy_nn : 0 ≤ yR t_cross := by
    by_contra! hy_neg
    have hdx : HasDerivAt xR (k * xR t_cross - yR t_cross) t_cross :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt t_cross
        (hasDerivAt_twoRegionSolR hk0 hk2 ε (twoRegionPointA m ε) t_cross)).congr_deriv
        (by simp [xR, yR])
    rw [hx_t_cross, mul_zero, zero_sub] at hdx
    have htend : Tendsto (fun s ↦ (xR s - xR t_cross) / (s - t_cross))
        (𝓝[<] t_cross) (𝓝 (-yR t_cross)) := by
      have hsl : Tendsto (slope xR t_cross) (𝓝[<] t_cross) (𝓝 (-yR t_cross)) :=
        (hasDerivAt_iff_tendsto_slope.1 hdx).mono_left
          (nhdsWithin_mono _ fun s (hs : s < t_cross) ↦ ne_of_lt hs)
      exact hsl.congr fun s ↦ by rw [slope_def_field]
    have hpos_d : ∀ᶠ s in 𝓝[<] t_cross, 0 < (xR s - xR t_cross) / (s - t_cross) :=
      htend.eventually (Ioi_mem_nhds (neg_pos.2 hy_neg))
    obtain ⟨s, hfrac, hs_pos⟩ := (hpos_d.and (Ioo_mem_nhdsLT ht_pos)).exists
    have hnum : xR s - xR t_cross < 0 := by
      rcases div_pos_iff.1 hfrac with ⟨_, hgt⟩ | ⟨hnum, _⟩
      · linarith [sub_neg.2 hs_pos.2]
      · exact hnum
    have hxs := hx_nn_lt s ⟨hs_pos.1.le, hs_pos.2⟩
    linarith
  have hy_ne : yR t_cross ≠ 0 := by
    intro hy0
    set g : ℝ → ℝ := fun s ↦ k * xR s - yR s
    have hg_deriv_all : ∀ s : ℝ, HasDerivAt xR (g s) s := fun s ↦
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_twoRegionSolR hk0 hk2 ε (twoRegionPointA m ε) s)).congr_deriv
        (by simp [g, xR, yR])
    have hg_d : HasDerivAt g
        (k * (k * xR t_cross - yR t_cross) - (xR t_cross - (twoRegionSolR k ε t_cross
          (twoRegionPointA m ε)) 2)) t_cross := by
      have hx' := hg_deriv_all t_cross
      have hy' : HasDerivAt yR
          (xR t_cross - (twoRegionSolR k ε t_cross (twoRegionPointA m ε)) 2) t_cross :=
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt t_cross
          (hasDerivAt_twoRegionSolR hk0 hk2 ε (twoRegionPointA m ε) t_cross)).congr_deriv
          (by simp [xR])
      exact ((hx'.const_mul k).sub hy').congr_deriv (by ring)
    have hz_tc : (twoRegionSolR k ε t_cross (twoRegionPointA m ε)) 2 = m * ε + ε * t_cross := rfl
    rw [hx_t_cross, hy0, hz_tc, mul_zero, sub_zero, mul_zero, zero_sub, zero_sub, neg_neg] at hg_d
    have hz_pos : 0 < m * ε + ε * t_cross := by positivity
    have hgt0 : g t_cross = 0 := by simp [g, hx_t_cross, hy0]
    have hg_ev : ∀ᶠ s in 𝓝[>] t_cross, 0 < (g s - g t_cross) / (s - t_cross) := by
      have hsl : Tendsto (slope g t_cross) (𝓝[>] t_cross) (𝓝 (m * ε + ε * t_cross)) :=
        (hasDerivAt_iff_tendsto_slope.1 hg_d).mono_left
          (nhdsWithin_mono _ fun s (hs : t_cross < s) ↦ ne_of_gt hs)
      exact (hsl.congr fun s ↦ by rw [slope_def_field]).eventually (Ioi_mem_nhds hz_pos)
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hg_ev)
    set η := min δ (T₀ - t_cross)
    have hη_pos : 0 < η := lt_min hδ_pos (sub_pos.2 ht_cross_lt)
    have hx_mono : StrictMonoOn xR (Icc t_cross (t_cross + η)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc t_cross (t_cross + η))
        hxR_cont.continuousOn fun s hs ↦ ?_
      rw [interior_Icc] at hs
      rw [(hg_deriv_all s).deriv]
      have hη_le : η ≤ δ := min_le_left _ _
      have hdist_s : dist s t_cross < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 hs.1)]
        linarith [hs.2]
      have hfrac := hδ hdist_s hs.1
      rw [hgt0, sub_zero] at hfrac
      by_contra! hle
      have h1 : g s / (s - t_cross) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle (sub_pos.2 hs.1).le
      linarith
    obtain ⟨s₀, hs₀S, hs₀_lt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : t_cross < t_cross + η)
    have hs₀_ge : t_cross ≤ s₀ := csInf_le hS_bdd hs₀S
    have hs₀_ne : s₀ ≠ t_cross := fun heq ↦ by
      have hxs := hs₀S.2; rw [heq, hx_t_cross] at hxs; exact lt_irrefl _ hxs
    have hx_pos_s₀ := hx_mono ⟨le_rfl, by linarith⟩ ⟨hs₀_ge, hs₀_lt.le⟩
      (lt_of_le_of_ne hs₀_ge hs₀_ne.symm)
    rw [hx_t_cross] at hx_pos_s₀
    linarith [hs₀S.2]
  have hy_pos : 0 < yR t_cross := lt_of_le_of_ne hy_nn hy_ne.symm
  set xF : ℝ → ℝ := fun s ↦ (twoRegionFlow m k ε s (twoRegionPointA m ε)) 0
  have hxF_d : HasDerivAt xF (-yR t_cross) t_cross := by
    refine (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt t_cross
      (hasDerivAt_twoRegionFlow m k ε (twoRegionPointA m ε) t_cross)).congr_deriv ?_)
    have hfl := hflow_cross t_cross ⟨ht_pos.le, le_rfl⟩
    have hx0 : (twoRegionFlow m k ε t_cross (twoRegionPointA m ε)) 0 = 0 := by
      simpa [xR, hfl] using hx_t_cross
    have hy1 : (twoRegionFlow m k ε t_cross (twoRegionPointA m ε)) 1 = yR t_cross := by
      simp [yR, hfl]
    simp [twoRegionVec_apply_zero, hx0, hy1]
  have hxF_tc : xF t_cross = 0 := by
    simpa [xF, xR, hflow_cross t_cross ⟨ht_pos.le, le_rfl⟩] using hx_t_cross
  have hxF_ev : ∀ᶠ s in 𝓝[>] t_cross, (xF s - xF t_cross) / (s - t_cross) < 0 := by
    have hsl : Tendsto (slope xF t_cross) (𝓝[>] t_cross) (𝓝 (-yR t_cross)) :=
      (hasDerivAt_iff_tendsto_slope.1 hxF_d).mono_left
        (nhdsWithin_mono _ fun s (hs : t_cross < s) ↦ ne_of_gt hs)
    exact (hsl.congr fun s ↦ by rw [slope_def_field]).eventually
      (Iio_mem_nhds (neg_lt_zero.2 hy_pos))
  have hsd_tc : twoRegionSwitchedDistR m k ε t_cross (twoRegionPointA m ε) < 1 := by
    rw [twoRegionSwitchedDistR_eq_twoRegionDistR_of_mem hk0 hk2 fun r hr ↦ by
      rw [uIcc_of_le ht_pos.le] at hr; exact hx_mem_cross r hr]
    exact hdist_lt t_cross ⟨ht_pos.le, ht_le_T₀⟩
  obtain ⟨δd, hδd_pos, hδd⟩ := Metric.continuousAt_iff.1
    (continuous_twoRegionSwitchedDistR m k ε (twoRegionPointA m ε)).continuousAt
    (1 - twoRegionSwitchedDistR m k ε t_cross (twoRegionPointA m ε)) (sub_pos.2 hsd_tc)
  set T_hi := min T₀ (t_cross + δd)
  have ht_hi : t_cross < T_hi := lt_min ht_cross_lt (by linarith)
  obtain ⟨t_neg, hfrac, ⟨ht_gt, ht_lt_hi⟩⟩ := (hxF_ev.and (Ioo_mem_nhdsGT ht_hi)).exists
  have ht_lt_T₀ : t_neg < T₀ := ht_lt_hi.trans_le (min_le_left _ _)
  have ht_lt_δd : t_neg < t_cross + δd := ht_lt_hi.trans_le (min_le_right _ _)
  refine ⟨t_cross, ⟨ht_pos, ht_cross_lt⟩, t_neg, ⟨ht_gt, ht_lt_T₀⟩,
    fun s hs ↦ ⟨hx_mem_cross s hs, hflow_cross s hs⟩, hxF_tc, ?_, fun s hs ↦ ?_⟩
  · have hpos_st : 0 < t_neg - t_cross := sub_pos.2 ht_gt
    have hnum_neg : xF t_neg - xF t_cross < 0 :=
      ((div_neg_iff.1 hfrac).resolve_left fun h ↦ by linarith).1
    simpa [xF, hxF_tc] using hnum_neg
  · rcases le_or_gt s t_cross with hle | hgt
    · rw [twoRegionSwitchedDistR_eq_twoRegionDistR_of_mem hk0 hk2 fun r hr ↦ by
        rw [uIcc_of_le hs.1] at hr; exact hx_mem_cross r ⟨hr.1, hr.2.trans hle⟩]
      exact hdist_lt s ⟨hs.1, hle.trans ht_le_T₀⟩
    · have hdist_s : dist s t_cross < δd := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 hgt)]; linarith [hs.2]
      have hval := hδd hdist_s
      rw [Real.dist_eq, abs_lt] at hval
      linarith

private theorem one_add_mul_add_choose_two_le_pow {a : ℝ} (ha : 0 ≤ a) :
    ∀ n : ℕ, 1 + (n : ℝ) * a + ((n : ℝ) * ((n : ℝ) - 1) / 2) * a ^ 2 ≤ (1 + a) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := one_add_mul_add_choose_two_le_pow ha n
    have hmul : (1 + (n : ℝ) * a + ((n : ℝ) * ((n : ℝ) - 1) / 2) * a ^ 2) * (1 + a) ≤
        (1 + a) ^ (n + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih (by linarith)
    have hrem : 0 ≤ ((n : ℝ) * ((n : ℝ) - 1) / 2) * a ^ 3 := by
      cases n with
      | zero => simp
      | succ k =>
        have hk : (0 : ℝ) ≤ (k + 1 : ℕ) := Nat.cast_nonneg _
        have hk1 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) - 1 := by simp
        exact mul_nonneg (div_nonneg (mul_nonneg hk hk1) (by norm_num)) (pow_nonneg ha 3)
    push_cast at hmul ⊢
    linarith

/-- **Switched-flow obstruction for Theorem 1**:
1. At `(m, k, ε) = (1, 1, 1 / 1000)` (satisfying `ε < √(4 - k^2) / (2√2(m + k))`), the unswitched
   solution `twoRegionSolR` crosses into `{x < 0}` before `d_R = 1` (by `T = 4π / √3`), forcing
   the true global flow `twoRegionFlow` to cross `{x = 0}` into `{x < 0}` while
   `twoRegionSwitchedDistR < 1`.
2. In general, for all `0 < m` and `0 < k < 2`, there exists `T_bound > 0` such that for all
   sufficiently small `ε > 0`, `twoRegionFlow` crosses `{x = 0}` transversely into `{x < 0}`
   before reaching unit horizontal distance (`twoRegionSwitchedDistR < 1`). -/
theorem twoRegionPointA_crosses_left_before_exit :
    (let m : ℝ := 1; let k : ℝ := 1; let ε : ℝ := 1 / 1000
     let T₀ : ℝ := 4 * Real.pi / Real.sqrt 3
     ε < Real.sqrt (4 - k ^ 2) / (2 * Real.sqrt 2 * (m + k)) ∧
       (twoRegionSolR k ε T₀ (twoRegionPointA m ε)) 0 < 0 ∧
       (∀ s ∈ Icc 0 T₀, twoRegionDistR k ε s (twoRegionPointA m ε) < 1) ∧
       ∃ t_cross ∈ Ioo 0 T₀, ∃ t_neg ∈ Ioo t_cross T₀,
         (twoRegionFlow m k ε t_cross (twoRegionPointA m ε)) 0 = 0 ∧
         (twoRegionFlow m k ε t_neg (twoRegionPointA m ε)) 0 < 0 ∧
         ∀ s ∈ Icc 0 t_neg, twoRegionSwitchedDistR m k ε s (twoRegionPointA m ε) < 1) ∧
    (∀ {m k : ℝ}, 0 < m → 0 < k → k < 2 →
      ∃ T_bound > 0, ∀ᶠ ε in 𝓝[>] 0,
        ∃ t_cross ∈ Ioo 0 T_bound, ∃ t_neg ∈ Ioo t_cross T_bound,
          (∀ s ∈ Icc 0 t_cross, 0 ≤ (twoRegionSolR k ε s (twoRegionPointA m ε)) 0 ∧
            twoRegionFlow m k ε s (twoRegionPointA m ε) =
              twoRegionSolR k ε s (twoRegionPointA m ε)) ∧
          (twoRegionFlow m k ε t_cross (twoRegionPointA m ε)) 0 = 0 ∧
          (twoRegionFlow m k ε t_neg (twoRegionPointA m ε)) 0 < 0 ∧
          (∀ s ∈ Icc 0 t_neg, twoRegionSwitchedDistR m k ε s (twoRegionPointA m ε) < 1) ∧
          (twoRegionSolR k ε T_bound (twoRegionPointA m ε)) 0 < 0 ∧
          (∀ s ∈ Icc 0 T_bound, twoRegionDistR k ε s (twoRegionPointA m ε) < 1)) := by
  refine ⟨?_, fun {m k} hm0 hk0 hk2 ↦ ?_⟩
  · dsimp only
    set T₀ : ℝ := 4 * Real.pi / Real.sqrt 3
    have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have hsqrt3_lo : (3 / 2 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsqrt3_17 : (17 / 10 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hT₀_pos : 0 < T₀ := div_pos (mul_pos (by norm_num) Real.pi_pos) hsqrt3_pos
    have hT₀_lt : T₀ / 2 < 5 := by
      have hpi : Real.pi ≤ 4 := Real.pi_le_four
      dsimp [T₀]; rw [div_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have hξ : Dynamics.focusFreq 1 * T₀ = 2 * Real.pi := by
      rw [Dynamics.focusFreq_def]; dsimp [T₀]
      norm_num; field_simp [hsqrt3_pos.ne']; ring
    have hx_neg : (twoRegionSolR 1 (1 / 1000) T₀ (twoRegionPointA 1 (1 / 1000))) 0 < 0 := by
      rw [twoRegionSolR_pointA_apply_zero, hξ, Real.cos_two_pi, Real.sin_two_pi]
      have hexp_lt : 1 + T₀ / 2 < Real.exp (1 / 2 * T₀) := by
        linarith [Real.add_one_lt_exp (show (1 / 2 * T₀) ≠ 0 by positivity)]
      have hbr : (1 + 1) + T₀ - Real.exp (1 / 2 * T₀) *
          ((1 + 1) * 1 - 1 * (1 + 1) / Real.sqrt (4 - 1 ^ 2) * 0) < 0 := by linarith
      nlinarith
    have hexp_tenth : Real.exp (1 / 10) ≤ 10 / 9 := by
      have hadd := Real.add_one_le_exp (-(1 / 10 : ℝ))
      have hpos : (0 : ℝ) < Real.exp (-(1 / 10 : ℝ)) := Real.exp_pos _
      rw [show (1 / 10 : ℝ) = -(-(1 / 10)) by norm_num, Real.exp_neg]
      exact (inv_le_comm₀ hpos (by norm_num)).2 (by linarith)
    have hexp5 : Real.exp 5 ≤ (10 / 9 : ℝ) ^ 50 := by
      rw [show (5 : ℝ) = ((50 : ℕ) : ℝ) * (1 / 10) by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_tenth 50
    have hexp5_lt : Real.exp 5 < 195 := lt_of_le_of_lt hexp5 (by norm_num)
    have hdist_lt : ∀ s ∈ Icc 0 T₀,
        twoRegionDistR 1 (1 / 1000) s (twoRegionPointA 1 (1 / 1000)) < 1 := by
      intro s hs
      have hform := (twoRegionDistR_eq zero_lt_one (by norm_num) (1 / 1000)
        (-(1 / 1000)) (1 * (1 / 1000)) s).1
      have hpt : (WithLp.toLp 2 ![0, -(1 / 1000), 1 * (1 / 1000)] :
          EuclideanSpace ℝ (Fin 3)) = twoRegionPointA 1 (1 / 1000) := rfl
      rw [hpt] at hform
      have hamp := twoRegionAmpR_pointA (m := 1) (k := 1) (ε := 1 / 1000)
        zero_lt_one (by norm_num) (by norm_num) (by norm_num)
      have hmod := (twoRegionModR_bounds (k := 1) zero_lt_one (by norm_num) (1 / 1000)
        (-(1 / 1000)) (1 * (1 / 1000)) s).2.2.1
      have hsqrt_mod :
          Real.sqrt (twoRegionModR 1 (1 / 1000) (-(1 / 1000)) (1 * (1 / 1000)) s) <
          Real.sqrt 2 := Real.sqrt_lt_sqrt (by
        linarith [(twoRegionModR_bounds (k := 1) zero_lt_one (by norm_num) (1 / 1000)
          (-(1 / 1000)) (1 * (1 / 1000)) s).1]) hmod
      have hexp_s : Real.exp (1 / 2 * s) < 195 :=
        lt_of_le_of_lt (Real.exp_le_exp.2 (by linarith [hs.2])) hexp5_lt
      have hamp_lt : twoRegionAmpR 1 (1 / 1000) (-(1 / 1000)) (1 * (1 / 1000)) < 4 / 1700 := by
        rw [hamp, show (4 : ℝ) - 1 ^ 2 = 3 by norm_num]
        rw [div_lt_div_iff₀ hsqrt3_pos (by norm_num)]; linarith
      rw [hform]
      have h1 : twoRegionAmpR 1 (1 / 1000) (-(1 / 1000)) (1 * (1 / 1000)) *
          Real.exp (1 / 2 * s) ≤ (4 / 1700) * 195 :=
        mul_le_mul hamp_lt.le hexp_s.le (Real.exp_pos _).le (by norm_num)
      have h2 : twoRegionAmpR 1 (1 / 1000) (-(1 / 1000)) (1 * (1 / 1000)) *
          Real.exp (1 / 2 * s) *
          Real.sqrt (twoRegionModR 1 (1 / 1000) (-(1 / 1000)) (1 * (1 / 1000)) s) ≤
          (4 / 1700 * 195) * (3 / 2) :=
        mul_le_mul h1 (hsqrt_mod.le.trans hsqrt2_lt.le) (Real.sqrt_nonneg _) (by norm_num)
      linarith
    have hε_hi : (1 / 1000 : ℝ) < Real.sqrt (4 - 1 ^ 2) / (2 * Real.sqrt 2 * (1 + 1)) := by
      rw [show (4 : ℝ) - 1 ^ 2 = 3 by norm_num, lt_div_iff₀ (by positivity)]
      nlinarith
    obtain ⟨t_cross, htc, t_neg, htn, _, hfx, hfn, hsd⟩ :=
      twoRegionFlow_pointA_crosses_of_neg_before_exit (m := 1) (k := 1) (ε := 1 / 1000)
        zero_lt_one zero_lt_one (by norm_num) (by norm_num) hT₀_pos hx_neg hdist_lt
    exact ⟨hε_hi, hx_neg, hdist_lt, t_cross, htc, t_neg, htn, hfx, hfn, hsd⟩
  · have hΔ : 0 < 4 - k ^ 2 := by nlinarith
    have hξ_pos : 0 < Dynamics.focusFreq k := by rw [Dynamics.focusFreq_def]; positivity
    set a : ℝ := k * Real.pi / Dynamics.focusFreq k
    have ha_pos : 0 < a := div_pos (mul_pos hk0 Real.pi_pos) hξ_pos
    obtain ⟨n, hn⟩ := exists_nat_gt (1 + 4 / (k * (m + k) * a))
    have hn_ge2 : (2 : ℝ) ≤ n := by
      have : (1 : ℝ) < n :=
        lt_of_le_of_lt (by linarith [show (0 : ℝ) < 4 / (k * (m + k) * a) by positivity]) hn
      have hn1 : 1 < n := by exact_mod_cast this
      exact_mod_cast hn1
    set T_bound : ℝ := (n : ℝ) * (2 * Real.pi / Dynamics.focusFreq k)
    have hT_pos : 0 < T_bound := mul_pos (by linarith) (div_pos (by positivity) hξ_pos)
    have hξT : Dynamics.focusFreq k * T_bound = (n : ℝ) * (2 * Real.pi) := by
      dsimp [T_bound]; field_simp [hξ_pos.ne']
    have hkT : k / 2 * T_bound = (n : ℝ) * a := by
      dsimp [T_bound, a]; ring
    have hpow_gt : (m + k) + T_bound < (m + k) * Real.exp (k / 2 * T_bound) := by
      rw [hkT, Real.exp_nat_mul]
      have h1 : 1 + a < Real.exp a := by linarith [Real.add_one_lt_exp ha_pos.ne']
      have h2 := one_add_mul_add_choose_two_le_pow ha_pos.le n
      have h3 : (1 + a) ^ n ≤ Real.exp a ^ n := pow_le_pow_left₀ (by linarith) h1.le n
      have h4 : (2 / k) * ((n : ℝ) * a) <
          (m + k) * (((n : ℝ) * ((n : ℝ) - 1) / 2) * a ^ 2) := by
        have hgt : 4 / (k * (m + k) * a) < (n : ℝ) - 1 := by linarith
        have hmul := mul_lt_mul_of_pos_left hgt (by positivity : 0 < k * (m + k) * a)
        rw [mul_div_cancel₀ _ (by positivity)] at hmul
        have hna_pos : 0 < (n : ℝ) * a := mul_pos (by linarith) ha_pos
        have hmul2 := mul_lt_mul_of_pos_left hmul (div_pos hna_pos (by positivity : 0 < 2 * k))
        have heq1 : (n : ℝ) * a / (2 * k) * 4 = 2 / k * ((n : ℝ) * a) := by ring
        have heq2 : (n : ℝ) * a / (2 * k) * (k * (m + k) * a * ((n : ℝ) - 1)) =
            (m + k) * (((n : ℝ) * ((n : ℝ) - 1) / 2) * a ^ 2) := by
          field_simp [hk0.ne']
        linarith
      have hT_eq : T_bound = (2 / k) * ((n : ℝ) * a) := by
        dsimp [T_bound, a]; field_simp [hk0.ne', hξ_pos.ne']
      have hmk_pos : 0 < m + k := by linarith
      have h3' := mul_le_mul_of_nonneg_left (h2.trans h3) hmk_pos.le
      calc (m + k) + T_bound = (m + k) + (2 / k) * ((n : ℝ) * a) := by rw [hT_eq]
        _ < (m + k) + (m + k) * (((n : ℝ) * ((n : ℝ) - 1) / 2) * a ^ 2) := by linarith
        _ ≤ (m + k) * (1 + (n : ℝ) * a + ((n : ℝ) * ((n : ℝ) - 1) / 2) * a ^ 2) := by
            nlinarith [mul_nonneg hmk_pos.le (mul_nonneg (Nat.cast_nonneg n) ha_pos.le)]
        _ ≤ (m + k) * Real.exp a ^ n := h3'
    set ε₀ : ℝ := Real.sqrt (4 - k ^ 2) /
        (2 * Real.sqrt 2 * (m + k) * Real.exp (k / 2 * T_bound))
    have hε₀_pos : 0 < ε₀ := by positivity
    refine ⟨T_bound, hT_pos, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε
    have hx_neg : (twoRegionSolR k ε T_bound (twoRegionPointA m ε)) 0 < 0 := by
      rw [twoRegionSolR_pointA_apply_zero, hξT,
        show (n : ℝ) * (2 * Real.pi) = 0 + (n : ℝ) * (2 * Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_zero,
        show (0 : ℝ) + (n : ℝ) * (2 * Real.pi) = ((2 * n : ℕ) : ℝ) * Real.pi by
          push_cast; ring,
        Real.sin_nat_mul_pi]
      have hbr : (m + k) + T_bound -
          Real.exp (k / 2 * T_bound) *
            ((m + k) * 1 - k * (m + k) / Real.sqrt (4 - k ^ 2) * 0) < 0 := by linarith
      nlinarith [hε.1]
    have hdist_lt : ∀ s ∈ Icc 0 T_bound,
        twoRegionDistR k ε s (twoRegionPointA m ε) < 1 := by
      intro s hs
      have hform := (twoRegionDistR_eq hk0 hk2 ε (-ε) (m * ε) s).1
      have hpt : (WithLp.toLp 2 ![0, -ε, m * ε] : EuclideanSpace ℝ (Fin 3)) =
          twoRegionPointA m ε := rfl
      rw [hpt] at hform
      have hamp := twoRegionAmpR_pointA (m := m) hk0 hk2 (by linarith) hε.1.le
      have hmod := twoRegionModR_bounds hk0 hk2 ε (-ε) (m * ε) s
      have hsqrt_mod : Real.sqrt (twoRegionModR k ε (-ε) (m * ε) s) < Real.sqrt 2 :=
        Real.sqrt_lt_sqrt (by linarith [hmod.1]) hmod.2.2.1
      have hexp_s : Real.exp (k / 2 * s) ≤ Real.exp (k / 2 * T_bound) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 (half_pos hk0).le)
      have hD : 0 < Real.sqrt (4 - k ^ 2) := Real.sqrt_pos.2 hΔ
      have hmk_pos : 0 < m + k := by linarith
      have hamp_pos : 0 < twoRegionAmpR k ε (-ε) (m * ε) := by
        rw [hamp]; exact div_pos (mul_pos (mul_pos (by norm_num) hmk_pos) hε.1) hD
      have hamp_nn : 0 ≤ twoRegionAmpR k ε (-ε) (m * ε) := hamp_pos.le
      have hbound : twoRegionAmpR k ε (-ε) (m * ε) * Real.exp (k / 2 * s) *
          Real.sqrt (twoRegionModR k ε (-ε) (m * ε) s) <
          twoRegionAmpR k ε (-ε) (m * ε) * Real.exp (k / 2 * T_bound) * Real.sqrt 2 := by
        calc twoRegionAmpR k ε (-ε) (m * ε) * Real.exp (k / 2 * s) *
              Real.sqrt (twoRegionModR k ε (-ε) (m * ε) s)
            < twoRegionAmpR k ε (-ε) (m * ε) * Real.exp (k / 2 * s) * Real.sqrt 2 :=
              mul_lt_mul_of_pos_left hsqrt_mod (mul_pos hamp_pos (Real.exp_pos _))
          _ ≤ twoRegionAmpR k ε (-ε) (m * ε) * Real.exp (k / 2 * T_bound) * Real.sqrt 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp_s hamp_nn) (Real.sqrt_nonneg _)
      have hrhs : twoRegionAmpR k ε (-ε) (m * ε) * Real.exp (k / 2 * T_bound) *
          Real.sqrt 2 < 1 := by
        rw [hamp]
        have heq : 2 * (m + k) * ε / Real.sqrt (4 - k ^ 2) *
            Real.exp (k / 2 * T_bound) * Real.sqrt 2 = ε / ε₀ := by
          dsimp [ε₀]; field_simp [hD.ne', hmk_pos.ne']
        rw [heq, div_lt_one hε₀_pos]
        exact hε.2
      linarith
    obtain ⟨t_cross, htc, t_neg, htn, hflow_tc, hfx, hfn, hsd⟩ :=
      twoRegionFlow_pointA_crosses_of_neg_before_exit hm0 hk0 hk2 hε.1 hT_pos hx_neg hdist_lt
    exact ⟨t_cross, htc, t_neg, htn, hflow_tc, hfx, hfn, hsd, hx_neg, hdist_lt⟩

private theorem twoRegionFlow_smul_pointA {m k ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) :
    twoRegionFlow m k ε t (twoRegionPointA m ε) =
      ε • twoRegionFlow m k 1 t (twoRegionPointA m 1) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ ε • twoRegionFlow m k 1 s (twoRegionPointA m 1)
  have hγ : ∀ s : ℝ, HasDerivAt γ (twoRegionVec m k ε (γ s)) s := fun s ↦ by
    have hd := (hasDerivAt_twoRegionFlow m k 1 (twoRegionPointA m 1) s).const_smul ε
    refine hd.congr_deriv ?_
    apply euclideanThree_ext
    · simp only [twoRegionVec_apply_zero, PiLp.smul_apply, smul_eq_mul, γ]
      rcases le_total ((twoRegionFlow m k 1 s (twoRegionPointA m 1)) 0) 0 with hx | hx
      · rw [twoRegionMap_of_nonpos hx,
          twoRegionMap_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hε hx)]
        ring
      · rw [twoRegionMap_of_nonneg hx, twoRegionMap_of_nonneg (mul_nonneg hε hx)]; ring
    · simp only [twoRegionVec_apply_one, PiLp.smul_apply, smul_eq_mul, γ]; ring
    · simp [γ]
  have h0 : γ 0 = twoRegionPointA m ε := by
    apply euclideanThree_ext
    · dsimp [γ]; rw [pointA_def, pointA_def]; simp
    · dsimp [γ]; rw [pointA_def, pointA_def]; simp
    · dsimp [γ]; rw [pointA_def, pointA_def]; simp; ring
  simpa [γ, h0] using (eq_twoRegionFlow hγ t).symm

private theorem twoRegionSwitchedDistR_pointA_smul {m k ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) :
    twoRegionSwitchedDistR m k ε t (twoRegionPointA m ε) =
      ε * twoRegionSwitchedDistR m k 1 t (twoRegionPointA m 1) := by
  have hspt : twoRegionSlicePointR k ((twoRegionPointA m ε) 2) ε t =
      ε • twoRegionSlicePointR k ((twoRegionPointA m 1) 2) 1 t := by
    apply euclideanThree_ext
    · rw [slicePointR_def, slicePointR_def, pointA_def, pointA_def]; simp; ring
    · rw [slicePointR_def, slicePointR_def, pointA_def, pointA_def]; simp; ring
    · rw [slicePointR_def, slicePointR_def, pointA_def, pointA_def]; simp; ring
  rw [twoRegionSwitchedDistR, twoRegionFlow_smul_pointA hε t, hspt, dist_eq_norm, ← smul_sub,
    norm_smul, Real.norm_of_nonneg hε, twoRegionSwitchedDistR, dist_eq_norm]

private theorem exists_planarTwoZoneFlow_uniform_contraction {m k : ℝ}
    (hk0 : 0 < k) (hkm : k < m) (hm2 : m < 2) :
    ∃ T > 0, ∀ w : EuclideanSpace ℝ (Fin 2),
      ‖Dynamics.planarTwoZoneFlow (-m) k 0 T w‖ ≤ (1 / 4) * ‖w‖ := by
  have hm0 : 0 < m := hk0.trans hkm
  have hm_abs : |-m| < 2 := by rw [abs_neg, abs_of_pos hm0]; exact hm2
  have hk_abs : |k| < 2 := by rw [abs_of_pos hk0]; exact hkm.trans hm2
  let φ₀ := Dynamics.planarTwoZoneFlow (-m) k 0
  obtain ⟨hstab, hattr⟩ := Dynamics.tendsto_planarTwoZoneFlow_zero_of_add_neg
    hm_abs hk_abs (by linarith)
  obtain ⟨δ, hδ_pos, hδ⟩ := hstab (1 / 4) (by norm_num)
  have hopen : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∃ r > 0, ∃ Tw > 0, ∀ v ∈ Metric.ball w r, ‖φ₀ Tw v‖ < δ := fun w _ ↦ by
    obtain ⟨Tw, hTw, hTw_pos⟩ :=
      ((Metric.tendsto_nhds.1 (hattr w) δ hδ_pos).and (Ioi_mem_atTop (0 : ℝ))).exists
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.1
      ((φ₀.continuous continuous_const continuous_id').continuousAt (x := w))
      (δ - ‖φ₀ Tw w‖) (sub_pos.2 (by simpa [dist_zero_right] using hTw))
    refine ⟨r, hr_pos, Tw, hTw_pos, fun v hv ↦ ?_⟩
    have hd := hr (Metric.mem_ball.1 hv)
    have hnorm := norm_sub_norm_le (φ₀ Tw v) (φ₀ Tw w)
    rw [dist_eq_norm] at hd
    have hTw_norm : ‖φ₀ Tw w‖ < δ := by simpa [dist_zero_right] using hTw
    linarith
  classical
  choose r_w hr_w Tw hTw hball_w using hopen
  let cover : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun w ↦ if hw : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
      then Metric.ball w (r_w w hw) else ∅
  have hcov_open : ∀ w, IsOpen (cover w) := fun w ↦ by
    dsimp [cover]; split_ifs; exacts [Metric.isOpen_ball, isOpen_empty]
  have hcov : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
      ⋃ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, cover w := fun w hw ↦
    mem_iUnion₂.2 ⟨w, hw, by
      dsimp [cover]; simp only [hw, ↓reduceDIte]; exact Metric.mem_ball_self (hr_w w hw)⟩
  obtain ⟨sSet, hs_sub, hs_fin, hs_cov0⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).elim_finite_subcover_image
      (fun w _ ↦ hcov_open w) hcov
  let s := hs_fin.toFinset
  have hs_mem : ∀ w ∈ s, w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun w hw ↦
    hs_sub (hs_fin.mem_toFinset.1 hw)
  have hs_cov : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∃ w₀ : EuclideanSpace ℝ (Fin 2), ∃ hw₀ : w₀ ∈ s,
        w ∈ Metric.ball w₀ (r_w w₀ (hs_mem w₀ hw₀)) := by
    intro w hw
    obtain ⟨w₀, hw₀_set, hw_in⟩ := mem_iUnion₂.1 (hs_cov0 hw)
    have hw₀_s : w₀ ∈ s := hs_fin.mem_toFinset.2 hw₀_set
    have hw₀_m : w₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := hs_mem w₀ hw₀_s
    refine ⟨w₀, hw₀_s, ?_⟩
    dsimp [cover] at hw_in; simpa only [hw₀_m, ↓reduceDIte] using hw_in
  set T : ℝ := 1 + s.sup' (by
    by_cases hs : s.Nonempty
    · exact hs
    · exfalso
      have hw0 : WithLp.toLp 2 ![1, 0] ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
          norm_sq_euclideanTwo]; norm_num
      obtain ⟨w₀, hw₀s, _⟩ := hs_cov _ hw0
      exact hs ⟨w₀, hw₀s⟩) fun w ↦ if hw : w ∈ Metric.sphere 0 1 then Tw w hw else 0
  have hT_pos : 0 < T := by
    have hnon : ∃ w₀ ∈ s, 0 ≤ if hw : w₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
        then Tw w₀ hw else 0 := by
      have hw0 : WithLp.toLp 2 ![1, 0] ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
          norm_sq_euclideanTwo]; norm_num
      obtain ⟨w₀, hw₀s, _⟩ := hs_cov _ hw0
      have hw₀m := hs_mem w₀ hw₀s
      refine ⟨w₀, hw₀s, ?_⟩
      simp only [hw₀m, ↓reduceDIte]; exact (hTw w₀ hw₀m).le
    obtain ⟨w₀, hw₀s, hw₀_nn⟩ := hnon
    have hle := Finset.le_sup' (fun w ↦ if hw : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
      then Tw w hw else 0) hw₀s
    dsimp [T]; linarith
  have hsphere : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖φ₀ T w‖ ≤ 1 / 4 := by
    intro w hw
    obtain ⟨w₀, hw₀s, hwin⟩ := hs_cov w hw
    have hw₀m := hs_mem w₀ hw₀s
    have hTw₀_le : Tw w₀ hw₀m ≤ T := by
      have hle := Finset.le_sup' (fun u ↦ if hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
        then Tw u hu else 0) hw₀s
      simp only [hw₀m, ↓reduceDIte] at hle
      dsimp [T]; linarith
    have hsub_nn : 0 ≤ T - Tw w₀ hw₀m := sub_nonneg.2 hTw₀_le
    have hv : ‖φ₀ (Tw w₀ hw₀m) w‖ < δ := hball_w w₀ hw₀m w hwin
    have hres := hδ (φ₀ (Tw w₀ hw₀m) w) hv (T - Tw w₀ hw₀m) hsub_nn
    rw [← φ₀.map_add, sub_add_cancel] at hres
    exact hres.le
  refine ⟨T, hT_pos, fun w ↦ ?_⟩
  by_cases hw : w = 0
  · subst hw; simp [Dynamics.planarTwoZoneFlow_zero_zero]
  · have hnw : 0 < ‖w‖ := norm_pos_iff.2 hw
    set u : EuclideanSpace ℝ (Fin 2) := ‖w‖⁻¹ • w
    have hu_sph : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hnw.ne']
    have hsm := Dynamics.planarTwoZoneFlow_smul hnw (-m) k 0 T u
    rw [mul_zero, show ‖w‖ • u = w by simp [u, smul_smul, hnw.ne']] at hsm
    rw [hsm, norm_smul, norm_norm]
    exact (mul_le_mul_of_nonneg_left (hsphere u hu_sph) hnw.le).trans_eq (mul_comm _ _)

private theorem planarTwoZone_proj_gronwall {m k T t r : ℝ}
    (hk0 : 0 < k) (hkm : k < m) (ht : 0 ≤ t) (hr0 : 0 ≤ r) (hrT : r ≤ T) :
    let pA₁ := twoRegionPointA m 1
    let proj : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
      fun q ↦ WithLp.toLp 2 ![q 0, q 1]
    let u₀ := proj (twoRegionFlow m k 1 t pA₁)
    let u := fun s ↦ proj (twoRegionFlow m k 1 (t + s) pA₁)
    let v := fun s ↦ Dynamics.planarTwoZoneFlow (-m) k 0 s u₀
    let κ := 2 * max m k + 1
    ‖u r - v r‖ ≤ Real.sqrt (T * Real.exp (κ * T)) * (m + t + T) := by
  intro pA₁ proj u₀ u v κ
  have hm0 : 0 < m := hk0.trans hkm
  have hT_nn : 0 ≤ T := hr0.trans hrT
  have hM_nn : 0 ≤ max m k := le_max_of_le_left hm0.le
  have hκ_pos : 0 < κ := by dsimp [κ]; linarith
  have hR_nn : 0 ≤ m + t + T := by linarith
  set R : ℝ := m + t + T
  let g : ℝ → ℝ := fun s ↦ ‖u s - v s‖ ^ 2
  have hg_d : ∀ s ∈ Icc 0 r, HasDerivAt g
      (2 * ((u s - v s).ofLp 0 *
          (twoRegionMap m k ((u s).ofLp 0) - twoRegionMap m k ((v s).ofLp 0)) -
        (u s - v s).ofLp 1 * (m + t + s))) s := fun s hs ↦ by
    have hfl_u : HasDerivAt (fun τ ↦ twoRegionFlow m k 1 (t + τ) pA₁)
        (twoRegionVec m k 1 (twoRegionFlow m k 1 (t + s) pA₁)) s :=
      ((hasDerivAt_twoRegionFlow m k 1 pA₁ (t + s)).scomp s
        ((hasDerivAt_id' s).const_add t)).congr_deriv (one_smul _ _)
    have hu0 : HasDerivAt (fun τ ↦ (u τ).ofLp 0)
        (twoRegionMap m k ((u s).ofLp 0) - (u s).ofLp 1) s :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt s
        hfl_u).congr_deriv (by simp [u, proj])
    have hu1 : HasDerivAt (fun τ ↦ (u τ).ofLp 1) ((u s).ofLp 0 - (m + t + s)) s := by
      refine ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt s
        hfl_u).congr_deriv ?_
      have hz := twoRegionFlow_apply_two m k 1 (t + s) pA₁
      have hp2 : pA₁ 2 = m := by dsimp [pA₁]; rw [pointA_def]; simp
      change (twoRegionVec m k 1 (twoRegionFlow m k 1 (t + s) pA₁)) 1 = _
      change (twoRegionFlow m k 1 (t + s) pA₁) 0 - (twoRegionFlow m k 1 (t + s) pA₁) 2 = _
      dsimp [proj, u] at hz ⊢
      rw [hz, hp2]; ring
    have hv_d := Dynamics.hasDerivAt_planarTwoZoneFlow (-m) k 0 u₀ s
    have hv0 : HasDerivAt (fun τ ↦ (v τ).ofLp 0)
        (twoRegionMap m k ((v s).ofLp 0) - (v s).ofLp 1) s :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt s
        hv_d).congr_deriv (by simp [v, twoRegionMap_eq_planarTwoZoneSlope])
    have hv1 : HasDerivAt (fun τ ↦ (v τ).ofLp 1) ((v s).ofLp 0) s :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt s
        hv_d).congr_deriv (by simp [v])
    have hsq : g =
        fun τ ↦ ((u τ).ofLp 0 - (v τ).ofLp 0) ^ 2 + ((u τ).ofLp 1 - (v τ).ofLp 1) ^ 2 := by
      funext τ; exact norm_sq_euclideanTwo (u τ - v τ)
    rw [hsq]
    have h0' : HasDerivAt (fun τ ↦ (u τ).ofLp 0 - (v τ).ofLp 0)
        ((twoRegionMap m k ((u s).ofLp 0) - (u s).ofLp 1) -
          (twoRegionMap m k ((v s).ofLp 0) - (v s).ofLp 1)) s := hu0.sub hv0
    have h1' : HasDerivAt (fun τ ↦ (u τ).ofLp 1 - (v τ).ofLp 1)
        (((u s).ofLp 0 - (m + t + s)) - (v s).ofLp 0) s := hu1.sub hv1
    refine ((h0'.pow 2).add (h1'.pow 2)).congr_deriv ?_
    change 2 * ((u s).ofLp 0 - (v s).ofLp 0) ^ 1 * _ +
      2 * ((u s).ofLp 1 - (v s).ofLp 1) ^ 1 * _ = _
    simp only [PiLp.sub_apply]
    ring
  let h : ℝ → ℝ := fun s ↦ Real.exp (-κ * s) * g s - R ^ 2 * s
  have hd_h : ∀ s ∈ Icc 0 r, HasDerivAt h
      (Real.exp (-κ * s) * (2 * ((u s - v s).ofLp 0 *
          (twoRegionMap m k ((u s).ofLp 0) - twoRegionMap m k ((v s).ofLp 0)) -
        (u s - v s).ofLp 1 * (m + t + s)) - κ * g s) - R ^ 2) s := fun s hs ↦ by
    have hexp : HasDerivAt (fun τ ↦ Real.exp (-κ * τ)) (-κ * Real.exp (-κ * s)) s :=
      ((hasDerivAt_id' s).const_mul (-κ)).exp.congr_deriv (by ring)
    have hlin : HasDerivAt (fun τ ↦ R ^ 2 * τ) (R ^ 2) s :=
      ((hasDerivAt_id' s).const_mul (R ^ 2)).congr_deriv (mul_one _)
    exact ((hexp.mul (hg_d s hs)).sub hlin).congr_deriv (by ring)
  have hh_anti : h r ≤ h 0 := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 r)
      (fun s hs ↦ (hd_h s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hd_h s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      ?_ ⟨le_rfl, hr0⟩ ⟨hr0, le_rfl⟩ hr0
    intro s hs
    have hsI : s ∈ Icc 0 r := interior_subset hs
    rw [(hd_h s hsI).deriv]
    have hlip := (lipschitzWith_twoRegionMap m k).dist_le_mul ((u s).ofLp 0) ((v s).ofLp 0)
    rw [Real.coe_toNNReal _ (by positivity), abs_of_pos hm0, abs_of_pos hk0,
      Real.dist_eq, Real.dist_eq] at hlip
    set dx := (u s - v s).ofLp 0
    set dy := (u s - v s).ofLp 1
    have hterm1 : dx * (twoRegionMap m k ((u s).ofLp 0) - twoRegionMap m k ((v s).ofLp 0)) ≤
        max m k * dx ^ 2 := by
      have h1 : |dx * (twoRegionMap m k ((u s).ofLp 0) - twoRegionMap m k ((v s).ofLp 0))| ≤
          max m k * dx ^ 2 := by
        rw [abs_mul]
        calc |dx| * |twoRegionMap m k ((u s).ofLp 0) - twoRegionMap m k ((v s).ofLp 0)|
            ≤ |dx| * (max m k * |dx|) := mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
          _ = max m k * dx ^ 2 := by rw [← sq_abs dx]; ring
      exact (le_abs_self _).trans h1
    have hterm2 : -(dy * (m + t + s)) ≤ (dy ^ 2 + R ^ 2) / 2 := by
      have hms : |m + t + s| ≤ R := by
        rw [abs_of_nonneg (by linarith [hsI.1])]; dsimp [R]; linarith [hsI.2, hrT]
      have h1 : |dy * (m + t + s)| ≤ |dy| * R := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hms (abs_nonneg _)
      have h2 : 2 * |dy| * R ≤ dy ^ 2 + R ^ 2 := by
        nlinarith [sq_nonneg (|dy| - R), sq_abs dy]
      linarith [neg_abs_le (dy * (m + t + s))]
    have hg_bound : 2 * (dx * (twoRegionMap m k ((u s).ofLp 0) -
        twoRegionMap m k ((v s).ofLp 0)) - dy * (m + t + s)) ≤ κ * g s + R ^ 2 := by
      have hgsq : g s = dx ^ 2 + dy ^ 2 := norm_sq_euclideanTwo (u s - v s)
      dsimp [κ]; rw [hgsq]
      nlinarith [sq_nonneg dy]
    have hexp_le : Real.exp (-κ * s) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hκ_pos.le) hsI.1)
    have hexp_pos : 0 < Real.exp (-κ * s) := Real.exp_pos _
    calc Real.exp (-κ * s) * (2 * (dx *
            (twoRegionMap m k ((u s).ofLp 0) - twoRegionMap m k ((v s).ofLp 0)) -
            dy * (m + t + s)) - κ * g s) - R ^ 2
        ≤ Real.exp (-κ * s) * R ^ 2 - R ^ 2 := by gcongr; linarith
      _ ≤ 1 * R ^ 2 - R ^ 2 := by gcongr
      _ = 0 := by ring
  have hg0 : g 0 = 0 := by simp [g, u, v, u₀]
  have hh0 : h 0 = 0 := by simp [h, hg0]
  rw [hh0] at hh_anti
  have hgr : g r ≤ R ^ 2 * r * Real.exp (κ * r) := by
    have h1 : Real.exp (-κ * r) * g r ≤ R ^ 2 * r := by dsimp [h] at hh_anti; linarith
    calc g r = Real.exp (κ * r) * (Real.exp (-κ * r) * g r) := by
          rw [← mul_assoc, ← Real.exp_add, show κ * r + -κ * r = 0 by ring, Real.exp_zero, one_mul]
      _ ≤ Real.exp (κ * r) * (R ^ 2 * r) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = R ^ 2 * r * Real.exp (κ * r) := by ring
  have hr_exp : r * Real.exp (κ * r) ≤ T * Real.exp (κ * T) :=
    mul_le_mul hrT (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hrT hκ_pos.le))
      (Real.exp_pos _).le (by linarith)
  have hsq_le : ‖u r - v r‖ ^ 2 ≤ (Real.sqrt (T * Real.exp (κ * T)) * R) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hT_nn (Real.exp_pos _).le)]
    calc ‖u r - v r‖ ^ 2 = g r := rfl
      _ ≤ R ^ 2 * (r * Real.exp (κ * r)) := by linarith
      _ ≤ R ^ 2 * (T * Real.exp (κ * T)) := mul_le_mul_of_nonneg_left hr_exp (sq_nonneg R)
      _ = (T * Real.exp (κ * T)) * R ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hR_nn)).1 hsq_le

/-- **Cone trapping of the true switched flow for `0 < k < m < 2`**:
there exist constants `C_d > 0` and `z_min > 0` such that along the true global flow
`twoRegionFlow m k ε` started from `\mathbf{p}^a(m, \varepsilon)`,
1. `twoRegionSwitchedDistR m k ε t (twoRegionPointA m ε) ≤ C_d * (ε + ε * t)` for all `ε ≥ 0`,
   `t ≥ 0`;
2. for all sufficiently small `ε > 0`, unit exit `1 ≤ twoRegionSwitchedDistR` forces
   `z_min ≤ m * ε + ε * t` (and hence `z_min ≤ twoRegionSwitchedDelay m k ε` whenever unit exit
   occurs), refuting `z_d^{\mathrm{sw}}(\varepsilon) → 0`. -/
theorem twoRegionFlow_pointA_cone_trapping_of_lt {m k : ℝ}
    (hk0 : 0 < k) (hkm : k < m) (hm2 : m < 2) :
    ∃ C_d > 0, ∃ z_min > 0,
      (∀ ε ≥ 0, ∀ t ≥ 0,
        twoRegionSwitchedDistR m k ε t (twoRegionPointA m ε) ≤ C_d * (ε + ε * t)) ∧
      (∀ᶠ ε in 𝓝[>] 0, ∀ t ≥ 0,
        (1 ≤ twoRegionSwitchedDistR m k ε t (twoRegionPointA m ε) →
          z_min ≤ m * ε + ε * t) ∧
        ((∃ t₀ > 0, twoRegionSwitchedDistR m k ε t₀ (twoRegionPointA m ε) = 1) →
          z_min ≤ twoRegionSwitchedDelay m k ε)) := by
  have hm0 : 0 < m := hk0.trans hkm
  obtain ⟨T, hT_pos, hcontr⟩ := exists_planarTwoZoneFlow_uniform_contraction hk0 hkm hm2
  let proj : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
    fun q ↦ WithLp.toLp 2 ![q 0, q 1]
  let pA₁ := twoRegionPointA m 1
  let w : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ proj (twoRegionFlow m k 1 t pA₁)
  set κ : ℝ := 2 * max m k + 1
  set Cg : ℝ := Real.sqrt (T * Real.exp (κ * T))
  have hCg_nn : 0 ≤ Cg := Real.sqrt_nonneg _
  set L₀ : ℝ := max |-m| |k| + 2
  have hL₀_nn : 0 ≤ L₀ := by positivity
  set C₀ : ℝ := Real.exp (L₀ * T)
  have hC₀_pos : 0 < C₀ := Real.exp_pos _
  set A₁ : ℝ := 2 * Cg
  set B₁ : ℝ := 2 * (Cg * (m + T) + ‖w 0‖)
  have hB₁_pos : 0 < B₁ := by
    have hw0 : ‖w 0‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_euclideanTwo]
      dsimp [w, proj, pA₁]; rw [pointA_def]; simp
    dsimp [B₁]; positivity
  have hstep : ∀ n : ℕ, ‖w ((n : ℝ) * T)‖ ≤ B₁ + A₁ * ((n : ℝ) * T) := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      dsimp [B₁]; linarith [mul_nonneg hCg_nn (by linarith : 0 ≤ m + T)]
    | succ n ih =>
      set t := (n : ℝ) * T
      have ht_nn : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) hT_pos.le
      have hgr := planarTwoZone_proj_gronwall (T := T) (t := t) (r := T) hk0 hkm ht_nn hT_pos.le
        le_rfl
      have htr : t + T = ((n + 1 : ℕ) : ℝ) * T := by push_cast; dsimp [t]; ring
      change ‖w (t + T) - Dynamics.planarTwoZoneFlow (-m) k 0 T (w t)‖ ≤ Cg * (m + t + T) at hgr
      have htri : ‖w (((n + 1 : ℕ) : ℝ) * T)‖ ≤
          ‖Dynamics.planarTwoZoneFlow (-m) k 0 T (w t)‖ +
            ‖w (t + T) - Dynamics.planarTwoZoneFlow (-m) k 0 T (w t)‖ := by
        rw [← htr]
        calc ‖w (t + T)‖ = ‖Dynamics.planarTwoZoneFlow (-m) k 0 T (w t) +
              (w (t + T) - Dynamics.planarTwoZoneFlow (-m) k 0 T (w t))‖ := by
                congr 1; abel
          _ ≤ _ := norm_add_le _ _
      have hc := hcontr (w t)
      have hcalc : (1 / 4) * (B₁ + A₁ * t) + Cg * (m + t + T) ≤ B₁ + A₁ * (t + T) := by
        dsimp [A₁, B₁]
        linarith [norm_nonneg (w 0), mul_nonneg hCg_nn hT_pos.le, mul_nonneg hCg_nn ht_nn,
          mul_nonneg hCg_nn (by linarith : 0 ≤ m + T)]
      have hfin := htri.trans (add_le_add hc hgr)
      have hc2 : (1 / 4) * ‖w t‖ + Cg * (m + t + T) ≤
          (1 / 4) * (B₁ + A₁ * t) + Cg * (m + t + T) := by linarith [ih]
      have hcomb := hfin.trans (hc2.trans hcalc)
      rwa [htr] at hcomb
  set B₂ : ℝ := C₀ * B₁ + Cg * (m + T)
  set A₂ : ℝ := C₀ * A₁ + Cg
  have hB₂_pos : 0 < B₂ := by dsimp [B₂]; positivity
  have hA₂_nn : 0 ≤ A₂ := by dsimp [A₂]; positivity
  have hw_all : ∀ t ≥ 0, ‖w t‖ ≤ B₂ + A₂ * t := by
    intro t ht
    set n : ℕ := ⌊t / T⌋₊
    set r : ℝ := t - (n : ℝ) * T
    have hr_nn : 0 ≤ r :=
      sub_nonneg.2 ((le_div_iff₀ hT_pos).1 (Nat.floor_le (div_nonneg ht hT_pos.le)))
    have hr_lt : r < T := by
      have hlt := (div_lt_iff₀ hT_pos).1 (Nat.lt_floor_add_one (t / T))
      dsimp [r]; linarith
    have hnT_nn : 0 ≤ (n : ℝ) * T := mul_nonneg (Nat.cast_nonneg _) hT_pos.le
    have hgr := planarTwoZone_proj_gronwall (T := T) (t := (n : ℝ) * T) (r := r) hk0 hkm
      hnT_nn hr_nn hr_lt.le
    have hsum : (n : ℝ) * T + r = t := by dsimp [r]; ring
    change ‖w ((n : ℝ) * T + r) - Dynamics.planarTwoZoneFlow (-m) k 0 r (w ((n : ℝ) * T))‖ ≤
      Cg * (m + (n : ℝ) * T + T) at hgr
    have hdist_r : ‖Dynamics.planarTwoZoneFlow (-m) k 0 r (w ((n : ℝ) * T))‖ ≤
        C₀ * ‖w ((n : ℝ) * T)‖ := by
      have hd := Dynamics.dist_planarTwoZoneFlow_le (-m) k 0 r (w ((n : ℝ) * T)) 0
      rw [Dynamics.planarTwoZoneFlow_zero_zero, dist_zero_right, dist_zero_right,
        abs_of_nonneg hr_nn] at hd
      exact hd.trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hr_lt.le hL₀_nn)) (norm_nonneg _))
    have htri : ‖w t‖ ≤
        ‖Dynamics.planarTwoZoneFlow (-m) k 0 r (w ((n : ℝ) * T))‖ +
          ‖w ((n : ℝ) * T + r) - Dynamics.planarTwoZoneFlow (-m) k 0 r (w ((n : ℝ) * T))‖ := by
      rw [← hsum]
      calc ‖w ((n : ℝ) * T + r)‖ =
            ‖Dynamics.planarTwoZoneFlow (-m) k 0 r (w ((n : ℝ) * T)) +
              (w ((n : ℝ) * T + r) -
                Dynamics.planarTwoZoneFlow (-m) k 0 r (w ((n : ℝ) * T)))‖ := by
                congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have h1 := htri.trans (add_le_add (hdist_r.trans
      (mul_le_mul_of_nonneg_left (hstep n) hC₀_pos.le)) hgr)
    have hnT_le : (n : ℝ) * T ≤ t := by dsimp [r] at hr_nn; linarith
    have h2 : C₀ * (B₁ + A₁ * ((n : ℝ) * T)) + Cg * (m + (n : ℝ) * T + T) ≤
        B₂ + A₂ * t := by
      calc C₀ * (B₁ + A₁ * ((n : ℝ) * T)) + Cg * (m + (n : ℝ) * T + T)
          = B₂ + A₂ * ((n : ℝ) * T) := by dsimp [B₂, A₂]; ring
        _ ≤ B₂ + A₂ * t := by linarith [mul_le_mul_of_nonneg_left hnT_le hA₂_nn]
    exact h1.trans h2
  let s : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ proj (twoRegionSlicePointR k (pA₁ 2) 1 t)
  set C_s : ℝ := (m + k) + |k * (m + k) - 1| + 1 + k
  have hC_s_pos : 0 < C_s := by dsimp [C_s]; positivity
  have hs_all : ∀ t ≥ 0, ‖s t‖ ≤ C_s * (1 + t) := fun t ht ↦ by
    have hsq : ‖s t‖ ^ 2 ≤ (|(s t).ofLp 0| + |(s t).ofLp 1|) ^ 2 := by
      rw [norm_sq_euclideanTwo]
      nlinarith [sq_abs ((s t).ofLp 0), sq_abs ((s t).ofLp 1),
        mul_nonneg (abs_nonneg ((s t).ofLp 0)) (abs_nonneg ((s t).ofLp 1))]
    have hnorm_le : ‖s t‖ ≤ |(s t).ofLp 0| + |(s t).ofLp 1| :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
    have hs0_eq : (s t).ofLp 0 = m + k + t := by
      dsimp [s, proj, pA₁]; rw [pointA_def, slicePointR_def]; simp; ring
    have hs1_eq : (s t).ofLp 1 = (k * (m + k) - 1) + k * t := by
      dsimp [s, proj, pA₁]; rw [pointA_def, slicePointR_def]; simp; ring
    have h0_le : |(s t).ofLp 0| ≤ m + k + t := by
      rw [hs0_eq, abs_of_nonneg (by linarith)]
    have h1_le : |(s t).ofLp 1| ≤ |k * (m + k) - 1| + k * t := by
      rw [hs1_eq]
      have hk_t : |k * t| = k * t := abs_of_nonneg (mul_nonneg hk0.le ht)
      linarith [abs_add_le (k * (m + k) - 1) (k * t), hk_t]
    have hcomb : m + k + |k * (m + k) - 1| + (1 + k) * t ≤ C_s * (1 + t) := by
      have hkt : (1 + k) * t ≤ C_s * t := mul_le_mul_of_nonneg_right
        (by dsimp [C_s]; linarith [abs_nonneg (k * (m + k) - 1), hm0]) ht
      dsimp [C_s] at *; linarith [abs_nonneg (k * (m + k) - 1)]
    linarith
  set C_d : ℝ := B₂ + A₂ + C_s
  have hC_d_pos : 0 < C_d := by positivity
  have hdist1 : ∀ t ≥ 0, twoRegionSwitchedDistR m k 1 t pA₁ ≤ C_d * (1 + t) := fun t ht ↦ by
    have hz : (twoRegionFlow m k 1 t pA₁) 2 = (twoRegionSlicePointR k (pA₁ 2) 1 t) 2 := by
      rw [twoRegionFlow_apply_two, slicePointR_def]; simp
    have hdist_eq : twoRegionSwitchedDistR m k 1 t pA₁ = ‖w t - s t‖ := by
      rw [twoRegionSwitchedDistR, dist_horizontal_three hz,
        ← Real.sqrt_sq (norm_nonneg (w t - s t)), norm_sq_euclideanTwo]
      simp [w, s, proj]
    have hw_le : ‖w t‖ ≤ (B₂ + A₂) * (1 + t) := by
      have ht_le := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB₂_pos.le : A₂ ≤ B₂ + A₂) ht
      linarith [hw_all t ht]
    rw [hdist_eq]
    calc ‖w t - s t‖ ≤ ‖w t‖ + ‖s t‖ := norm_sub_le _ _
      _ ≤ (B₂ + A₂) * (1 + t) + C_s * (1 + t) := add_le_add hw_le (hs_all t ht)
      _ = C_d * (1 + t) := by dsimp [C_d]; ring
  have hbound : ∀ ε ≥ 0, ∀ t ≥ 0,
      twoRegionSwitchedDistR m k ε t (twoRegionPointA m ε) ≤ C_d * (ε + ε * t) := by
    intro ε hε t ht
    rw [twoRegionSwitchedDistR_pointA_smul hε t]
    exact (mul_le_mul_of_nonneg_left (hdist1 t ht) hε).trans_eq (by ring)
  set z_min : ℝ := 1 / (2 * C_d)
  have hz_min_pos : 0 < z_min := by positivity
  refine ⟨C_d, hC_d_pos, z_min, hz_min_pos, hbound, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hz_min_pos] with ε hε
  have hε_pos : 0 < ε := hε.1
  have hε_lt : C_d * ε < 1 / 2 := by
    have := mul_lt_mul_of_pos_left hε.2 hC_d_pos
    rwa [show C_d * z_min = 1 / 2 by dsimp [z_min]; field_simp [hC_d_pos.ne']] at this
  have hstep_z : ∀ t ≥ 0, 1 ≤ twoRegionSwitchedDistR m k ε t (twoRegionPointA m ε) →
      z_min ≤ m * ε + ε * t := fun t ht hge ↦ by
    have hb := hbound ε hε_pos.le t ht
    have hmul : 1 / 2 < C_d * (ε * t) := by linarith
    have het : z_min < ε * t := by
      have hzm : C_d * z_min = 1 / 2 := by dsimp [z_min]; field_simp [hC_d_pos.ne']
      exact lt_of_mul_lt_mul_left (by linarith) hC_d_pos.le
    linarith [mul_pos hm0 hε_pos]
  refine fun t ht ↦ ⟨hstep_z t ht, fun ⟨t₀, ht₀_pos, ht₀_eq⟩ ↦ ?_⟩
  set S : Set ℝ := { r : ℝ | 0 < r ∧ twoRegionSwitchedDistR m k ε r (twoRegionPointA m ε) = 1 }
  have hS_ne : S.Nonempty := ⟨t₀, ht₀_pos, ht₀_eq⟩
  have hS_lb : (z_min - m * ε) / ε ≤ twoRegionSwitchedDelayTime m k ε := by
    refine le_csInf hS_ne fun r hr ↦ ?_
    exact (div_le_iff₀ hε_pos).2 (by linarith [hstep_z r hr.1.le hr.2.ge])
  have hmul := mul_le_mul_of_nonneg_left hS_lb hε_pos.le
  rw [mul_div_cancel₀ _ hε_pos.ne'] at hmul
  dsimp [twoRegionSwitchedDelay]
  linarith

end Papers.arxiv_2111_12416
