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

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Appendix B Way-In/Way-Out Entry Segment and Switched Orbit Confinement

This module formalizes Appendix B and Figure 2 of Penalva, Desroches,
Teruel, and Vich (`arXiv:2111.12416v1`) under standard Lean axioms:

1. **Printed vs. corrected entry curve (`PDTV.tex:317, 1021`)**: preserves the printed segment
   `twoRegionEntryCurve` (`dist = |δ + 2ε| ≠ δ` for `ε, δ > 0`), introduces the exact
   `δ`-distance segment `twoRegionEntryCurveCorrected` (`dist = |δ|`), and proves the erratum
   discrepancy `twoRegionDistL_zero_entryCurve_gt`.
2. **Way-in/way-out switched-flow exit law (`twoRegionWayInWayOutExit`)**: proves the exit height
   `z_o` and logarithmic bounds along `twoRegionFlow m k ε` under explicit `{x ≤ 0}` and `{0 ≤ x}`
   half-space confinement hypotheses.
3. **Inhabited switched way-in/way-out orbits (`exists_twoRegionWayInWayOutOrbit`)**: constructs
   the canonical left-zone entry time `twoRegionWayInTime`, proves `twoRegionFlow` crosses
   `{x = 0}` transversely approaching `\mathbf{p}^a(m, \varepsilon)` as `z_i → -∞`, and for
   every `δ` in the nonempty band `(d_R(0, \mathbf{p}^a), d_R(\pi/\xi_k, \mathbf{p}^a))`
   exhibits a true switched orbit exiting at `d_R = δ` while remaining in `{0 ≤ x}`.

## Main declarations

* `Papers.arxiv_2111_12416.twoRegionEntryCurve`, `twoRegionEntryCurveCorrected`,
  `twoRegionDistL_zero_entryCurve_gt`, `twoRegionDistL_zero_entryCurveCorrected`.
* `Papers.arxiv_2111_12416.twoRegionWayInTime`, `twoRegionWayIn_crossing_eventually`.
* `Papers.arxiv_2111_12416.twoRegionDistR_pointA_zero_lt_pi`, `twoRegionWayInWayOutExit`,
  `exists_twoRegionWayInWayOutExit`, `exists_twoRegionWayInWayOutOrbit`.
-/

public section

open Filter Function Set
open scoped Topology

namespace Papers.arxiv_2111_12416

private theorem euclideanThree_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i; exacts [h0, h1, h2]

private theorem pointA_def (m ε : ℝ) :
    twoRegionPointA m ε = WithLp.toLp 2 ![0, -ε, m * ε] := rfl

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

private theorem solR_apply_zero (k ε t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (twoRegionSolR k ε t p) 0 =
      p 2 + ε * t + k * ε + Real.exp (k / 2 * t) *
        ((p 0 - p 2 - k * ε) * Real.cos (Dynamics.focusFreq k * t) +
          ((k * (p 2 + k * ε + p 0) - 2 * (p 1 + ε)) / Real.sqrt (4 - k ^ 2)) *
            Real.sin (Dynamics.focusFreq k * t)) := rfl

private theorem solR_apply_one (k ε t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (twoRegionSolR k ε t p) 1 =
      k * (p 2 + ε * t + k * ε) - ε + Real.exp (k / 2 * t) *
        ((-k * (p 2 + k * ε) + (p 1 + ε)) * Real.cos (Dynamics.focusFreq k * t) +
          ((k ^ 2 * (p 2 + k * ε) - k * (p 1 + ε) + 2 * (p 0 - p 2 - k * ε)) /
            Real.sqrt (4 - k ^ 2)) * Real.sin (Dynamics.focusFreq k * t)) := rfl

/-! ### 1. Printed and corrected Appendix B entry segments (`PDTV.tex:317, 1021`) -/

/-- Entry segment
`\mathcal{R}(z_i) = (z_i - m\varepsilon, \varepsilon - m(z_i - m\varepsilon) + \delta, z_i)`
as printed in `PDTV.tex` Figure 2 (line 317) and Appendix B (`\label{alg:in-out}`, line 1021). -/
@[expose] noncomputable def twoRegionEntryCurve (m ε δ zᵢ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![zᵢ - m * ε, ε - m * (zᵢ - m * ε) + δ, zᵢ]

/-- Horizontal-slice distance from printed `twoRegionEntryCurve m ε δ zᵢ` to
`twoRegionSlicePointL m zᵢ ε 0` equals `|δ + 2 * ε|`. -/
theorem dist_twoRegionEntryCurve_slicePointL (m ε δ zᵢ : ℝ) :
    dist (twoRegionEntryCurve m ε δ zᵢ) (twoRegionSlicePointL m zᵢ ε 0) = |δ + 2 * ε| := by
  rw [dist_horizontal_three (by simp [twoRegionEntryCurve, slicePointL_def])]
  have hd0 : (twoRegionEntryCurve m ε δ zᵢ) 0 - (twoRegionSlicePointL m zᵢ ε 0) 0 = 0 := by
    simp [twoRegionEntryCurve, slicePointL_def]
  have hd1 : (twoRegionEntryCurve m ε δ zᵢ) 1 - (twoRegionSlicePointL m zᵢ ε 0) 1 = δ + 2 * ε := by
    simp [twoRegionEntryCurve, slicePointL_def]; ring
  rw [hd0, hd1, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]

/-- At `t = 0`, `twoRegionDistL m ε 0 (twoRegionEntryCurve m ε δ zᵢ) = |δ + 2 * ε|`. -/
theorem twoRegionDistL_zero_entryCurve (m ε δ zᵢ : ℝ) :
    twoRegionDistL m ε 0 (twoRegionEntryCurve m ε δ zᵢ) = |δ + 2 * ε| := by
  rw [distL_def, twoRegionSolL_zero]
  exact dist_twoRegionEntryCurve_slicePointL m ε δ zᵢ

/-- Erratum counterexample witness (`PDTV.tex`, lines 317 & 1021): for every `ε > 0` and `δ > 0`,
the printed segment `twoRegionEntryCurve m ε δ zᵢ` lies at horizontal slice distance `δ + 2 * ε > δ`
rather than `δ`. -/
theorem twoRegionDistL_zero_entryCurve_gt {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (m zᵢ : ℝ) :
    twoRegionDistL m ε 0 (twoRegionEntryCurve m ε δ zᵢ) = δ + 2 * ε ∧
      δ < twoRegionDistL m ε 0 (twoRegionEntryCurve m ε δ zᵢ) := by
  rw [twoRegionDistL_zero_entryCurve, abs_of_pos (by linarith)]
  exact ⟨rfl, by linarith⟩

/-- Corrected `\delta`-distance entry segment along the tubular neighbourhood of
`\mathcal{S}_\varepsilon^a`, replacing `+\varepsilon` (`PDTV.tex:317, 1021`) by `-\varepsilon`:
`(z_i - m\varepsilon, -m(z_i - m\varepsilon) - \varepsilon + \delta, z_i)`. -/
@[expose] noncomputable def twoRegionEntryCurveCorrected (m ε δ zᵢ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![zᵢ - m * ε, -m * (zᵢ - m * ε) - ε + δ, zᵢ]

/-- Horizontal-slice distance from `twoRegionEntryCurveCorrected m ε δ zᵢ` to
`twoRegionSlicePointL m zᵢ ε 0` equals `|δ|`. -/
theorem dist_twoRegionEntryCurveCorrected_slicePointL (m ε δ zᵢ : ℝ) :
    dist (twoRegionEntryCurveCorrected m ε δ zᵢ) (twoRegionSlicePointL m zᵢ ε 0) = |δ| := by
  rw [dist_horizontal_three (by simp [twoRegionEntryCurveCorrected, slicePointL_def])]
  have hd0 : (twoRegionEntryCurveCorrected m ε δ zᵢ) 0 -
      (twoRegionSlicePointL m zᵢ ε 0) 0 = 0 := by
    simp [twoRegionEntryCurveCorrected, slicePointL_def]
  have hd1 : (twoRegionEntryCurveCorrected m ε δ zᵢ) 1 -
      (twoRegionSlicePointL m zᵢ ε 0) 1 = δ := by
    simp [twoRegionEntryCurveCorrected, slicePointL_def]
  rw [hd0, hd1, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]

/-- At `t = 0`, `twoRegionDistL m ε 0 (twoRegionEntryCurveCorrected m ε δ zᵢ) = |δ|`. -/
theorem twoRegionDistL_zero_entryCurveCorrected (m ε δ zᵢ : ℝ) :
    twoRegionDistL m ε 0 (twoRegionEntryCurveCorrected m ε δ zᵢ) = |δ| := by
  rw [distL_def, twoRegionSolL_zero]
  exact dist_twoRegionEntryCurveCorrected_slicePointL m ε δ zᵢ

/-! ### 2. Left-zone crossing of the corrected entry segment as `zᵢ → -∞` -/

private noncomputable def wayInShiftX (m ε δ s : ℝ) : ℝ :=
  ε * s - m * ε - (2 * δ / Real.sqrt (4 - m ^ 2)) * Real.exp (-m / 2 * s) *
    Real.sin (Dynamics.focusFreq m * s)

private theorem twoRegionSolL_entryCorrected_coords (m ε δ zᵢ s : ℝ) :
    (twoRegionSolL m ε s (twoRegionEntryCurveCorrected m ε δ zᵢ)) 0 =
      zᵢ + wayInShiftX m ε δ s ∧
    (twoRegionSolL m ε s (twoRegionEntryCurveCorrected m ε δ zᵢ)) 1 =
      -m * (zᵢ + ε * s - m * ε) - ε + Real.exp (-m / 2 * s) *
        (δ * Real.cos (Dynamics.focusFreq m * s) +
          (m * δ / Real.sqrt (4 - m ^ 2)) * Real.sin (Dynamics.focusFreq m * s)) ∧
    (twoRegionSolL m ε s (twoRegionEntryCurveCorrected m ε δ zᵢ)) 2 = zᵢ + ε * s := by
  let p := twoRegionEntryCurveCorrected m ε δ zᵢ
  have hp0 : p 0 = zᵢ - m * ε := rfl
  have hp1 : p 1 = -m * (zᵢ - m * ε) - ε + δ := rfl
  have hp2 : p 2 = zᵢ := rfl
  refine ⟨?_, ?_, rfl⟩
  · change p 2 + ε * s - m * ε + Real.exp (-m / 2 * s) *
        ((p 0 - p 2 + m * ε) * Real.cos (Dynamics.focusFreq m * s) +
          ((-m * (p 2 - m * ε + p 0) - 2 * (p 1 + ε)) / Real.sqrt (4 - m ^ 2)) *
            Real.sin (Dynamics.focusFreq m * s)) = _
    rw [hp0, hp1, hp2]; dsimp [wayInShiftX]; ring
  · change -m * (p 2 + ε * s - m * ε) - ε + Real.exp (-m / 2 * s) *
        ((m * (p 2 - m * ε) + (p 1 + ε)) * Real.cos (Dynamics.focusFreq m * s) +
          ((m ^ 2 * (p 2 - m * ε) + m * (p 1 + ε) + 2 * (p 0 - p 2 + m * ε)) /
            Real.sqrt (4 - m ^ 2)) * Real.sin (Dynamics.focusFreq m * s)) = _
    rw [hp0, hp1, hp2]; ring

private theorem hasDerivAt_wayInShiftX {m : ℝ} (hm0 : 0 < m) (hm2 : m < 2) (ε δ s : ℝ) :
    HasDerivAt (wayInShiftX m ε δ)
      (ε - (2 * δ / Real.sqrt (4 - m ^ 2)) * Real.exp (-m / 2 * s) *
        (-(m / 2) * Real.sin (Dynamics.focusFreq m * s) +
          Dynamics.focusFreq m * Real.cos (Dynamics.focusFreq m * s))) s := by
  have hm_abs : |m| < 2 := abs_lt.2 ⟨by linarith, hm2⟩
  have hξ_pos : 0 < Dynamics.focusFreq m := Dynamics.focusFreq_pos hm_abs
  set c := 2 * δ / Real.sqrt (4 - m ^ 2)
  set ξ := Dynamics.focusFreq m
  have hlin : HasDerivAt (fun t ↦ ε * t - m * ε) ε s := by
    simpa using ((hasDerivAt_id' s).const_mul ε).sub_const (m * ε)
  have hexp : HasDerivAt (fun t ↦ Real.exp (-m / 2 * t)) (-m / 2 * Real.exp (-m / 2 * s)) s :=
    ((hasDerivAt_id' s).const_mul (-m / 2)).exp.congr_deriv (by ring)
  have hsin : HasDerivAt (fun t ↦ Real.sin (ξ * t)) (ξ * Real.cos (ξ * s)) s :=
    ((hasDerivAt_id' s).const_mul ξ).sin.congr_deriv (by ring)
  have hosc := (hexp.mul hsin).const_mul c
  refine ((hlin.sub hosc).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by dsimp [wayInShiftX, c, ξ]; ring)).congr_deriv ?_
  dsimp [c, ξ]; ring

/-- First non-negative time at which the left-zone solution starting at
`twoRegionEntryCurveCorrected m ε δ zᵢ` reaches `{x = 0}`. -/
noncomputable def twoRegionWayInTime (m ε δ zᵢ : ℝ) : ℝ :=
  sInf { t : ℝ | 0 ≤ t ∧ 0 ≤ (twoRegionSolL m ε t (twoRegionEntryCurveCorrected m ε δ zᵢ)) 0 }

private theorem wayInShiftX_crossing_of_lt {m ε δ S₀ S₁ zᵢ : ℝ}
    (hm0 : 0 < m) (hm2 : m < 2) (hε : 0 < ε) (hδ : 0 < δ)
    (hS₀_pos : 0 < S₀) (hS₁_ge : S₀ ≤ S₁)
    (hderiv_ge : ∀ s : ℝ, S₀ ≤ s →
      ε / 2 < ε - (2 * δ / Real.sqrt (4 - m ^ 2)) * Real.exp (-m / 2 * s) *
        (-(m / 2) * Real.sin (Dynamics.focusFreq m * s) +
          Dynamics.focusFreq m * Real.cos (Dynamics.focusFreq m * s)))
    (hzᵢ : zᵢ < -(ε * S₁ + 2 * δ / Real.sqrt (4 - m ^ 2))) :
    let t_s := twoRegionWayInTime m ε δ zᵢ;
    S₁ < t_s ∧
      (twoRegionSolL m ε t_s (twoRegionEntryCurveCorrected m ε δ zᵢ)) 0 = 0 ∧
      ∀ s ∈ Icc 0 t_s,
        (twoRegionSolL m ε s (twoRegionEntryCurveCorrected m ε δ zᵢ)) 0 ≤ 0 := by
  intro t_s
  have hΔ : 0 < 4 - m ^ 2 := by nlinarith
  have hD_pos : 0 < Real.sqrt (4 - m ^ 2) := Real.sqrt_pos.2 hΔ
  let f : ℝ → ℝ := fun s ↦ (twoRegionSolL m ε s (twoRegionEntryCurveCorrected m ε δ zᵢ)) 0
  have hf_eq : ∀ s : ℝ, f s = zᵢ + wayInShiftX m ε δ s := fun s ↦
    (twoRegionSolL_entryCorrected_coords m ε δ zᵢ s).1
  have hf_deriv : ∀ s : ℝ, HasDerivAt f
      (ε - (2 * δ / Real.sqrt (4 - m ^ 2)) * Real.exp (-m / 2 * s) *
        (-(m / 2) * Real.sin (Dynamics.focusFreq m * s) +
          Dynamics.focusFreq m * Real.cos (Dynamics.focusFreq m * s))) s := fun s ↦ by
    have h1 := (hasDerivAt_wayInShiftX hm0 hm2 ε δ s).const_add zᵢ
    simpa only [show (fun t ↦ zᵢ + wayInShiftX m ε δ t) = f from (funext hf_eq).symm] using h1
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun s ↦ (hf_deriv s).continuousAt
  have hf_neg_Icc : ∀ s ∈ Icc 0 S₁, f s < 0 := fun s hs ↦ by
    rw [hf_eq]
    have hexp_le : Real.exp (-m / 2 * s) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs.1)
    have hsin_le : -(2 * δ / Real.sqrt (4 - m ^ 2)) * Real.exp (-m / 2 * s) *
        Real.sin (Dynamics.focusFreq m * s) ≤ 2 * δ / Real.sqrt (4 - m ^ 2) := by
      have h1 := le_abs_self (-(2 * δ / Real.sqrt (4 - m ^ 2)) * Real.exp (-m / 2 * s) *
        Real.sin (Dynamics.focusFreq m * s))
      have h2 : |-(2 * δ / Real.sqrt (4 - m ^ 2)) * Real.exp (-m / 2 * s) *
          Real.sin (Dynamics.focusFreq m * s)| ≤ 2 * δ / Real.sqrt (4 - m ^ 2) := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos (by positivity) hD_pos),
          abs_of_pos (Real.exp_pos _)]
        calc (2 * δ / Real.sqrt (4 - m ^ 2)) * Real.exp (-m / 2 * s) *
              |Real.sin (Dynamics.focusFreq m * s)|
            ≤ (2 * δ / Real.sqrt (4 - m ^ 2)) * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity))
                (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
          _ = 2 * δ / Real.sqrt (4 - m ^ 2) := by ring
      linarith
    have hme_nn : 0 ≤ m * ε := by positivity
    have hmul_ε : ε * s ≤ ε * S₁ := mul_le_mul_of_nonneg_left hs.2 hε.le
    dsimp [wayInShiftX]
    linarith
  have hf_strict : StrictMonoOn f (Ici S₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici S₀) hf_cont.continuousOn fun s hs ↦ ?_
    rw [interior_Ici] at hs
    rw [(hf_deriv s).deriv]
    exact (half_pos hε).trans (hderiv_ge s hs.le)
  set T_hi : ℝ := S₁ + 2 * (1 - f S₁) / ε
  have hfS₁_neg : f S₁ < 0 := hf_neg_Icc S₁ ⟨hS₀_pos.le.trans hS₁_ge, le_rfl⟩
  have hT_hi_gt : S₁ < T_hi := by
    have hnum : 0 < 1 - f S₁ := by linarith
    dsimp [T_hi]; linarith [div_pos (mul_pos two_pos hnum) hε]
  have hfT_pos : 0 < f T_hi := by
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f _ hT_hi_gt
      hf_cont.continuousOn (fun s _ ↦ hf_deriv s)
    have hslope : ε / 2 < (f T_hi - f S₁) / (T_hi - S₁) := by
      rw [← hc_eq]; exact hderiv_ge c (hS₁_ge.trans hc_mem.1.le)
    have hdiff : 0 < T_hi - S₁ := sub_pos.2 hT_hi_gt
    have hmul := (lt_div_iff₀ hdiff).1 hslope
    have heq : (ε / 2) * (T_hi - S₁) = 1 - f S₁ := by
      dsimp [T_hi]; field_simp [hε.ne']; ring
    linarith
  let A : Set ℝ := { t : ℝ | 0 ≤ t ∧ 0 ≤ f t }
  have hA_ne : A.Nonempty := ⟨T_hi, (hS₀_pos.le.trans hS₁_ge).trans hT_hi_gt.le, hfT_pos.le⟩
  have hA_bdd : BddBelow A := ⟨0, fun _ ht ↦ ht.1⟩
  have hA_eq : Ici (0 : ℝ) ∩ (f ⁻¹' Ici 0) = A := by ext t; rfl
  have hA_closed : IsClosed A := hA_eq ▸ isClosed_Ici.inter (isClosed_Ici.preimage hf_cont)
  have hmem : t_s ∈ A := hA_closed.csInf_mem hA_ne hA_bdd
  have ht_gt_S₁ : S₁ < t_s := by
    by_contra! hle
    exact (hf_neg_Icc t_s ⟨hmem.1, hle⟩).not_ge hmem.2
  have ht_eq : f t_s = 0 := by
    by_contra! hne
    have hgt0 : 0 < f t_s := lt_of_le_of_ne hmem.2 (Ne.symm hne)
    obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hmem.1 hf_cont.continuousOn
      ⟨(hf_neg_Icc 0 ⟨le_rfl, hS₀_pos.le.trans hS₁_ge⟩).le, hgt0.le⟩
    have hr_le : t_s ≤ r := csInf_le hA_bdd ⟨hr_mem.1, hr_eq.ge⟩
    have hr_lt : r < t_s := hr_mem.2.lt_of_ne fun heq ↦ by rw [heq] at hr_eq; linarith
    linarith
  refine ⟨ht_gt_S₁, ht_eq, fun s hs ↦ ?_⟩
  rcases le_or_gt s S₁ with hs1 | hs1
  · exact (hf_neg_Icc s ⟨hs.1, hs1⟩).le
  · rw [← ht_eq]
    exact hf_strict.monotoneOn (hS₁_ge.trans hs1.le) (hS₁_ge.trans ht_gt_S₁.le) hs.2

/-- For `0 < m < 2`, `0 < ε`, and `0 < δ`, along the corrected entry curve
`twoRegionEntryCurveCorrected m ε δ zᵢ` as `zᵢ → -∞`:
1. `twoRegionWayInTime m ε δ zᵢ → +∞`;
2. eventually, `twoRegionFlow m k ε` stays in `{x ≤ 0}` on `[0, t_s]` matching `twoRegionSolL`
   and reaches `{x = 0}` at `t_s`;
3. the switching point `twoRegionFlow m k ε t_s (twoRegionEntryCurveCorrected m ε δ zᵢ)`
   converges to `twoRegionPointA m ε`. -/
theorem twoRegionWayIn_crossing_eventually {m k ε δ : ℝ}
    (hm0 : 0 < m) (hm2 : m < 2) (hε : 0 < ε) (hδ : 0 < δ) :
    Tendsto (twoRegionWayInTime m ε δ) atBot atTop ∧
    (∀ᶠ zᵢ in atBot,
      let t_s := twoRegionWayInTime m ε δ zᵢ
      let entry := twoRegionEntryCurveCorrected m ε δ zᵢ;
      0 < t_s ∧
      (∀ s ∈ Icc 0 t_s,
        (twoRegionSolL m ε s entry) 0 ≤ 0 ∧
        twoRegionFlow m k ε s entry = twoRegionSolL m ε s entry) ∧
      (twoRegionFlow m k ε t_s entry) 0 = 0) ∧
    Tendsto (fun zᵢ ↦
      twoRegionFlow m k ε (twoRegionWayInTime m ε δ zᵢ)
        (twoRegionEntryCurveCorrected m ε δ zᵢ)) atBot (𝓝 (twoRegionPointA m ε)) := by
  have hm_abs : |m| < 2 := abs_lt.2 ⟨by linarith, hm2⟩
  have hΔ : 0 < 4 - m ^ 2 := by nlinarith
  have hD_pos : 0 < Real.sqrt (4 - m ^ 2) := Real.sqrt_pos.2 hΔ
  have hξ_pos : 0 < Dynamics.focusFreq m := Dynamics.focusFreq_pos hm_abs
  set K : ℝ := (2 * δ / Real.sqrt (4 - m ^ 2)) * (m / 2 + Dynamics.focusFreq m)
  have hK_pos : 0 < K := by positivity
  set S₀ : ℝ := max 1 ((2 / m) * Real.log (2 * (K + 1) / ε))
  have hS₀_pos : 0 < S₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hderiv_ge : ∀ s : ℝ, S₀ ≤ s →
      ε / 2 < ε - (2 * δ / Real.sqrt (4 - m ^ 2)) * Real.exp (-m / 2 * s) *
        (-(m / 2) * Real.sin (Dynamics.focusFreq m * s) +
          Dynamics.focusFreq m * Real.cos (Dynamics.focusFreq m * s)) := by
    intro s hs
    have hlog_le : (2 / m) * Real.log (2 * (K + 1) / ε) ≤ s := (le_max_right _ _).trans hs
    have hm_le : -m / 2 * s ≤ -Real.log (2 * (K + 1) / ε) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_le (half_pos hm0).le
      have hcancel : m / 2 * ((2 / m) * Real.log (2 * (K + 1) / ε)) =
          Real.log (2 * (K + 1) / ε) := by
        field_simp [hm0.ne']
      linarith
    have hexp_le : Real.exp (-m / 2 * s) ≤ ε / (2 * (K + 1)) := by
      calc Real.exp (-m / 2 * s) ≤ Real.exp (-Real.log (2 * (K + 1) / ε)) :=
            Real.exp_le_exp.2 hm_le
        _ = (Real.exp (Real.log (2 * (K + 1) / ε)))⁻¹ := Real.exp_neg _
        _ = (2 * (K + 1) / ε)⁻¹ := by rw [Real.exp_log (by positivity)]
        _ = ε / (2 * (K + 1)) := by rw [inv_div]
    have hcomb_abs :
        |(2 * δ / Real.sqrt (4 - m ^ 2)) * Real.exp (-m / 2 * s) *
          (-(m / 2) * Real.sin (Dynamics.focusFreq m * s) +
            Dynamics.focusFreq m * Real.cos (Dynamics.focusFreq m * s))| ≤
          K * Real.exp (-m / 2 * s) := by
      rw [abs_mul, abs_mul, abs_of_pos (div_pos (by positivity) hD_pos),
        abs_of_pos (Real.exp_pos _)]
      have htrig :
          |-(m / 2) * Real.sin (Dynamics.focusFreq m * s) +
            Dynamics.focusFreq m * Real.cos (Dynamics.focusFreq m * s)| ≤
            m / 2 + Dynamics.focusFreq m := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_neg, abs_of_pos (half_pos hm0)]
          exact mul_le_of_le_one_right (half_pos hm0).le (Real.abs_sin_le_one _)
        · rw [abs_mul, abs_of_pos hξ_pos]
          exact mul_le_of_le_one_right hξ_pos.le (Real.abs_cos_le_one _)
      have hmul : (2 * δ / Real.sqrt (4 - m ^ 2)) * Real.exp (-m / 2 * s) *
            |-(m / 2) * Real.sin (Dynamics.focusFreq m * s) +
              Dynamics.focusFreq m * Real.cos (Dynamics.focusFreq m * s)| ≤
          (2 * δ / Real.sqrt (4 - m ^ 2)) * Real.exp (-m / 2 * s) *
            (m / 2 + Dynamics.focusFreq m) :=
        mul_le_mul_of_nonneg_left htrig
          (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hδ.le) hD_pos.le)
            (Real.exp_pos (-m / 2 * s)).le)
      refine hmul.trans_eq ?_
      dsimp [K]; ring
    have hK_lt : K * Real.exp (-m / 2 * s) < ε / 2 := by
      calc K * Real.exp (-m / 2 * s) ≤ K * (ε / (2 * (K + 1))) :=
            mul_le_mul_of_nonneg_left hexp_le hK_pos.le
        _ = (K / (K + 1)) * (ε / 2) := by field_simp [show K + 1 ≠ 0 by positivity]
        _ < 1 * (ε / 2) := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).2 (by linarith))
            (half_pos hε)
        _ = ε / 2 := one_mul _
    linarith [(abs_le.1 hcomb_abs).2]
  have hS_ev : ∀ S_target : ℝ, ∀ᶠ zᵢ in atBot, S_target < twoRegionWayInTime m ε δ zᵢ ∧
      (twoRegionSolL m ε (twoRegionWayInTime m ε δ zᵢ)
        (twoRegionEntryCurveCorrected m ε δ zᵢ)) 0 = 0 ∧
      ∀ s ∈ Icc 0 (twoRegionWayInTime m ε δ zᵢ),
        (twoRegionSolL m ε s (twoRegionEntryCurveCorrected m ε δ zᵢ)) 0 ≤ 0 := by
    intro S_target
    set S₁ := max S₀ (S_target + 1)
    have hS₁_ge : S₀ ≤ S₁ := le_max_left _ _
    set M₁ := ε * S₁ + 2 * δ / Real.sqrt (4 - m ^ 2)
    filter_upwards [eventually_lt_atBot (-M₁)] with zᵢ hzᵢ
    obtain ⟨ht_gt, ht_eq, hmem⟩ :=
      wayInShiftX_crossing_of_lt hm0 hm2 hε hδ hS₀_pos hS₁_ge hderiv_ge hzᵢ
    exact ⟨lt_of_le_of_lt (by linarith [le_max_right S₀ (S_target + 1)]) ht_gt, ht_eq, hmem⟩
  have htend_top : Tendsto (twoRegionWayInTime m ε δ) atBot atTop :=
    Filter.tendsto_atTop.2 fun b ↦ (hS_ev b).mono fun _ h ↦ h.1.le
  have hev_flow : ∀ᶠ zᵢ in atBot,
      let t_s := twoRegionWayInTime m ε δ zᵢ
      let entry := twoRegionEntryCurveCorrected m ε δ zᵢ;
      0 < t_s ∧
      (∀ s ∈ Icc 0 t_s,
        (twoRegionSolL m ε s entry) 0 ≤ 0 ∧
        twoRegionFlow m k ε s entry = twoRegionSolL m ε s entry) ∧
      (twoRegionFlow m k ε t_s entry) 0 = 0 := by
    filter_upwards [hS_ev 0] with zᵢ ⟨ht_pos, ht_eq, hmem⟩
    have hflow : ∀ s ∈ Icc 0 (twoRegionWayInTime m ε δ zᵢ),
        twoRegionFlow m k ε s (twoRegionEntryCurveCorrected m ε δ zᵢ) =
          twoRegionSolL m ε s (twoRegionEntryCurveCorrected m ε δ zᵢ) := fun s hs ↦
      twoRegionFlow_eq_twoRegionSolL_of_mem hm0 hm2 fun r hr ↦ by
        rw [uIcc_of_le hs.1] at hr
        exact hmem r ⟨hr.1, hr.2.trans hs.2⟩
    refine ⟨ht_pos, fun s hs ↦ ⟨hmem s hs, hflow s hs⟩, ?_⟩
    rw [hflow _ ⟨ht_pos.le, le_rfl⟩, ht_eq]
  refine ⟨htend_top, hev_flow, ?_⟩
  rw [Metric.tendsto_nhds]
  intro r hr
  set C_e : ℝ := (2 * m + 2) * δ / Real.sqrt (4 - m ^ 2) + δ + m * δ / Real.sqrt (4 - m ^ 2)
  have hC_e_pos : 0 < C_e := by positivity
  set S_err : ℝ := max 1 ((2 / m) * Real.log (4 * C_e / r))
  have hS_err_pos : 0 < S_err := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  filter_upwards [hS_ev S_err, hev_flow] with zᵢ ⟨ht_gt, ht_eq, _⟩ ⟨ht_pos, hflow, _⟩
  have hp_eq : twoRegionFlow m k ε (twoRegionWayInTime m ε δ zᵢ)
      (twoRegionEntryCurveCorrected m ε δ zᵢ) =
      twoRegionSolL m ε (twoRegionWayInTime m ε δ zᵢ)
        (twoRegionEntryCurveCorrected m ε δ zᵢ) :=
    (hflow _ ⟨ht_pos.le, le_rfl⟩).2
  rw [hp_eq]
  set t_s := twoRegionWayInTime m ε δ zᵢ
  set e_s := Real.exp (-m / 2 * t_s)
  have he_s_pos : 0 < e_s := Real.exp_pos _
  have he_s_le : e_s ≤ r / (4 * C_e) := by
    have hlog_le : (2 / m) * Real.log (4 * C_e / r) ≤ t_s := (le_max_right _ _).trans ht_gt.le
    have hm_le : -m / 2 * t_s ≤ -Real.log (4 * C_e / r) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_le (half_pos hm0).le
      have hcancel : m / 2 * ((2 / m) * Real.log (4 * C_e / r)) = Real.log (4 * C_e / r) := by
        field_simp [hm0.ne']
      linarith
    calc e_s ≤ Real.exp (-Real.log (4 * C_e / r)) := Real.exp_le_exp.2 hm_le
      _ = (Real.exp (Real.log (4 * C_e / r)))⁻¹ := Real.exp_neg _
      _ = (4 * C_e / r)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = r / (4 * C_e) := by rw [inv_div]
  have hc := twoRegionSolL_entryCorrected_coords m ε δ zᵢ t_s
  have hzm : zᵢ + ε * t_s - m * ε =
      (2 * δ / Real.sqrt (4 - m ^ 2)) * e_s * Real.sin (Dynamics.focusFreq m * t_s) := by
    have h0 := hc.1
    rw [ht_eq] at h0
    dsimp [wayInShiftX] at h0
    linarith
  have hd0 : (twoRegionSolL m ε t_s (twoRegionEntryCurveCorrected m ε δ zᵢ)) 0 -
      (twoRegionPointA m ε) 0 = 0 := by
    rw [ht_eq, pointA_def]; simp
  have hd2 : |(twoRegionSolL m ε t_s (twoRegionEntryCurveCorrected m ε δ zᵢ)) 2 -
      (twoRegionPointA m ε) 2| ≤ (2 * δ / Real.sqrt (4 - m ^ 2)) * e_s := by
    rw [hc.2.2, show (twoRegionPointA m ε) 2 = m * ε from rfl,
      show zᵢ + ε * t_s - m * ε = (2 * δ / Real.sqrt (4 - m ^ 2)) * e_s *
        Real.sin (Dynamics.focusFreq m * t_s) from hzm,
      abs_mul, abs_mul, abs_of_pos (div_pos (by positivity) hD_pos), abs_of_pos he_s_pos]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hd1 : |(twoRegionSolL m ε t_s (twoRegionEntryCurveCorrected m ε δ zᵢ)) 1 -
      (twoRegionPointA m ε) 1| ≤
      (2 * m * δ / Real.sqrt (4 - m ^ 2) + δ + m * δ / Real.sqrt (4 - m ^ 2)) * e_s := by
    rw [hc.2.1, show (twoRegionPointA m ε) 1 = -ε from rfl, hzm]
    have hrew : -m * ((2 * δ / Real.sqrt (4 - m ^ 2)) * e_s *
          Real.sin (Dynamics.focusFreq m * t_s)) - ε +
        e_s * (δ * Real.cos (Dynamics.focusFreq m * t_s) +
          (m * δ / Real.sqrt (4 - m ^ 2)) * Real.sin (Dynamics.focusFreq m * t_s)) - -ε =
        e_s * (-(m * (2 * δ / Real.sqrt (4 - m ^ 2)) * Real.sin (Dynamics.focusFreq m * t_s)) +
          δ * Real.cos (Dynamics.focusFreq m * t_s) +
          (m * δ / Real.sqrt (4 - m ^ 2)) * Real.sin (Dynamics.focusFreq m * t_s)) := by ring
    rw [hrew, abs_mul, abs_of_pos he_s_pos]
    have htri : |-(m * (2 * δ / Real.sqrt (4 - m ^ 2)) * Real.sin (Dynamics.focusFreq m * t_s)) +
          δ * Real.cos (Dynamics.focusFreq m * t_s) +
          (m * δ / Real.sqrt (4 - m ^ 2)) * Real.sin (Dynamics.focusFreq m * t_s)| ≤
        2 * m * δ / Real.sqrt (4 - m ^ 2) + δ + m * δ / Real.sqrt (4 - m ^ 2) := by
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [abs_neg, abs_mul, abs_of_pos (by positivity)]
        exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans_eq (by ring)
      · rw [abs_mul, abs_of_pos hδ]
        exact mul_le_of_le_one_right hδ.le (Real.abs_cos_le_one _)
      · rw [abs_mul, abs_of_pos (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    nlinarith
  set q := twoRegionSolL m ε t_s (twoRegionEntryCurveCorrected m ε δ zᵢ)
  set A : ℝ := 2 * m * δ / Real.sqrt (4 - m ^ 2) + δ + m * δ / Real.sqrt (4 - m ^ 2)
  set B : ℝ := 2 * δ / Real.sqrt (4 - m ^ 2)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hCe : C_e = A + B := by dsimp [C_e, A, B]; ring
  have hnorm_le : dist q (twoRegionPointA m ε) ≤ C_e * e_s := by
    have hsq1 : (q 1 - (twoRegionPointA m ε) 1) ^ 2 ≤ (A * e_s) ^ 2 :=
      sq_le_sq.2 (by rwa [abs_of_pos (mul_pos hA he_s_pos)])
    have hsq2 : (q 2 - (twoRegionPointA m ε) 2) ^ 2 ≤ (B * e_s) ^ 2 :=
      sq_le_sq.2 (by rwa [abs_of_pos (mul_pos hB he_s_pos)])
    have hnorm_sq : dist q (twoRegionPointA m ε) ^ 2 ≤ ((A + B) * e_s) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      rw [hd0, zero_pow two_ne_zero, zero_add]
      have hAB : (A * e_s) ^ 2 + (B * e_s) ^ 2 ≤ ((A + B) * e_s) ^ 2 := by
        nlinarith [mul_nonneg hA.le hB.le, sq_nonneg e_s]
      exact (add_le_add hsq1 hsq2).trans hAB
    rw [hCe]
    exact (sq_le_sq₀ dist_nonneg (mul_pos (add_pos hA hB) he_s_pos).le).1 hnorm_sq
  calc dist q (twoRegionPointA m ε) ≤ C_e * e_s := hnorm_le
    _ ≤ C_e * (r / (4 * C_e)) := mul_le_mul_of_nonneg_left he_s_le hC_e_pos.le
    _ = r / 4 := by field_simp [hC_e_pos.ne']
    _ < r := by linarith

/-! ### 3. Band nonemptiness, switched-flow exit law, and inhabited orbits -/

/-- Nonemptiness of the Appendix B right-half-period exit distance band
`(twoRegionDistR k ε 0 (twoRegionPointA m ε),`
`  twoRegionDistR k ε (π / focusFreq k) (twoRegionPointA m ε))`:
by `twoRegionModR_eq_cos`, `C(π / ξ_k) = C(0)`, while `exp((k/2)(π / ξ_k)) > 1`. -/
theorem twoRegionDistR_pointA_zero_lt_pi {m k ε : ℝ}
    (hm0 : 0 < m) (hk0 : 0 < k) (hk2 : k < 2) (hε : 0 < ε) :
    0 < twoRegionDistR k ε 0 (twoRegionPointA m ε) ∧
    twoRegionDistR k ε 0 (twoRegionPointA m ε) <
      twoRegionDistR k ε (Real.pi / Dynamics.focusFreq k) (twoRegionPointA m ε) := by
  have hΔ : 0 < 4 - k ^ 2 := by nlinarith
  have hk_abs : |k| < 2 := abs_lt.2 ⟨by linarith, hk2⟩
  have hξ_pos : 0 < Dynamics.focusFreq k := Dynamics.focusFreq_pos hk_abs
  have hT₁_pos : 0 < Real.pi / Dynamics.focusFreq k := div_pos Real.pi_pos hξ_pos
  have hpt : (WithLp.toLp 2 ![0, -ε, m * ε] : EuclideanSpace ℝ (Fin 3)) =
      twoRegionPointA m ε := rfl
  have hne : ¬(-ε = -ε ∧ m * ε = -k * ε) := fun h ↦ by
    have : (m + k) * ε = 0 := by linarith [h.2]
    exact (mul_pos (by linarith) hε).ne' this
  have hamp := twoRegionAmpR_pointA (m := m) hk0 hk2 (by linarith) hε.le
  have hamp_pos : 0 < twoRegionAmpR k ε (-ε) (m * ε) := by rw [hamp]; positivity
  have hmod0 : 0 < twoRegionModR k ε (-ε) (m * ε) 0 := by
    linarith [(twoRegionModR_bounds hk0 hk2 ε (-ε) (m * ε) 0).1]
  have hcos_eq : twoRegionModR k ε (-ε) (m * ε) (Real.pi / Dynamics.focusFreq k) =
      twoRegionModR k ε (-ε) (m * ε) 0 := by
    rw [twoRegionModR_eq_cos hk0 hk2 hne, twoRegionModR_eq_cos hk0 hk2 hne, mul_zero, zero_add]
    have harg : Real.sqrt (4 - k ^ 2) * (Real.pi / Dynamics.focusFreq k) = 2 * Real.pi := by
      rw [Dynamics.focusFreq_def]; field_simp [(Real.sqrt_pos.2 hΔ).ne']
    rw [harg, add_assoc, Real.cos_add, Real.cos_two_pi, Real.sin_two_pi]; ring
  have hd0 : twoRegionDistR k ε 0 (twoRegionPointA m ε) =
      twoRegionAmpR k ε (-ε) (m * ε) * Real.sqrt (twoRegionModR k ε (-ε) (m * ε) 0) := by
    have h1 := (twoRegionDistR_eq hk0 hk2 ε (-ε) (m * ε) 0).1
    rw [hpt] at h1
    simpa [mul_zero, Real.exp_zero, mul_one] using h1
  have hdπ : twoRegionDistR k ε (Real.pi / Dynamics.focusFreq k) (twoRegionPointA m ε) =
      twoRegionAmpR k ε (-ε) (m * ε) *
        Real.exp (k / 2 * (Real.pi / Dynamics.focusFreq k)) *
        Real.sqrt (twoRegionModR k ε (-ε) (m * ε) 0) := by
    have h1 := (twoRegionDistR_eq hk0 hk2 ε (-ε) (m * ε) (Real.pi / Dynamics.focusFreq k)).1
    rw [hpt, hcos_eq] at h1
    exact h1
  have hd0_pos : 0 < twoRegionDistR k ε 0 (twoRegionPointA m ε) := by
    rw [hd0]; exact mul_pos hamp_pos (Real.sqrt_pos.2 hmod0)
  have hexp_gt : 1 < Real.exp (k / 2 * (Real.pi / Dynamics.focusFreq k)) :=
    Real.one_lt_exp_iff.2 (mul_pos (half_pos hk0) hT₁_pos)
  refine ⟨hd0_pos, ?_⟩
  rw [hd0, hdπ]
  have h1 : twoRegionAmpR k ε (-ε) (m * ε) * 1 *
      Real.sqrt (twoRegionModR k ε (-ε) (m * ε) 0) <
      twoRegionAmpR k ε (-ε) (m * ε) *
        Real.exp (k / 2 * (Real.pi / Dynamics.focusFreq k)) *
        Real.sqrt (twoRegionModR k ε (-ε) (m * ε) 0) :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hexp_gt hamp_pos) (Real.sqrt_pos.2 hmod0)
  linarith

/-- Way-in/way-out exit height and bounds on `twoRegionFlow`: if the
trajectory from `\mathbf{p}_i = \mathcal{R}_{\mathrm{corr}}(z_i)` stays in `{x ≤ 0}` across
`[0, t_s]`, crosses `{x = 0}` at `t_s`, stays in `{0 ≤ x}` across `[0, t^*]`, and exits the
`\delta`-neighbourhood of `\mathcal{S}_\varepsilon^r` at `t_s + t^*`, then the exit height
`z_o = (\mathrm{twoRegionFlow}\ m\ k\ \varepsilon\ (t_s + t^*)\ \mathbf{p}_i)\ 2` satisfies
`z_o = z_0 + \varepsilon t^* = z_i + \varepsilon (t_s + t^*)` and the logarithmic way-in/way-out
bounds. -/
theorem twoRegionWayInWayOutExit {m k ε δ zᵢ t_s t_star : ℝ}
    (hm0 : 0 < m) (hm2 : m < 2) (hk0 : 0 < k) (hk2 : k < 2) (hε : 0 < ε) (hδ : 0 < δ)
    (ht_s : 0 ≤ t_s) (ht_star : 0 ≤ t_star)
    (hmemL : ∀ s ∈ Icc 0 t_s,
      (twoRegionSolL m ε s (twoRegionEntryCurveCorrected m ε δ zᵢ)) 0 ≤ 0)
    (hcross : (twoRegionFlow m k ε t_s (twoRegionEntryCurveCorrected m ε δ zᵢ)) 0 = 0)
    (hmemR : ∀ s ∈ Icc 0 t_star,
      0 ≤ (twoRegionSolR k ε s
        (twoRegionFlow m k ε t_s (twoRegionEntryCurveCorrected m ε δ zᵢ))) 0)
    (hexit : dist
      (twoRegionFlow m k ε (t_s + t_star) (twoRegionEntryCurveCorrected m ε δ zᵢ))
      (twoRegionSlicePointR k (zᵢ + ε * t_s) ε t_star) = δ) :
    let entry := twoRegionEntryCurveCorrected m ε δ zᵢ
    let p := twoRegionFlow m k ε t_s entry
    let y₀ := p 1
    let z₀ := p 2
    let q := twoRegionFlow m k ε (t_s + t_star) entry
    let z_o := q 2
    let ϑ := twoRegionAmpR k ε y₀ z₀;
    p = twoRegionSolL m ε t_s entry ∧
      q = twoRegionSolR k ε t_star p ∧
      twoRegionDistR k ε t_star p = δ ∧
      z₀ = zᵢ + ε * t_s ∧
      z_o = z₀ + ε * t_star ∧
      z_o = zᵢ + ε * (t_s + t_star) ∧
      0 < ϑ ∧
      z₀ - (2 * ε / k) * Real.log (Real.sqrt 2 * ϑ / δ) < z_o ∧
      z_o ≤ z₀ - (2 * ε / k) * Real.log (Real.sqrt (1 - k / 2) * ϑ / δ) ∧
      (k < 15 / 8 → z_o < z₀ - (2 * ε / k) * Real.log (ϑ / (4 * δ))) := by
  intro entry p y₀ z₀ q z_o ϑ
  have hp_sol : p = twoRegionSolL m ε t_s entry :=
    twoRegionFlow_eq_twoRegionSolL_of_mem hm0 hm2 fun r hr ↦ by
      rw [uIcc_of_le ht_s] at hr; exact hmemL r hr
  have hq_sol : q = twoRegionSolR k ε t_star p := by
    dsimp [q, p]
    rw [add_comm t_s t_star, Flow.map_add]
    exact twoRegionFlow_eq_twoRegionSolR_of_mem hk0 hk2 fun r hr ↦ by
      rw [uIcc_of_le ht_star] at hr; exact hmemR r hr
  have hz₀ : z₀ = zᵢ + ε * t_s := by
    dsimp [z₀, p]; rw [twoRegionFlow_apply_two]; rfl
  have hz_o : z_o = z₀ + ε * t_star := by
    dsimp [z_o, z₀]; rw [hq_sol]; rfl
  have hz_tot : z_o = zᵢ + ε * (t_s + t_star) := by rw [hz_o, hz₀]; ring
  have hdR_eq : twoRegionDistR k ε t_star p = δ := by
    rw [distR_def, ← hq_sol]; dsimp [z₀] at hz₀; rw [hz₀]; exact hexit
  have hp_eq : p = WithLp.toLp 2 ![0, y₀, z₀] := euclideanThree_ext hcross rfl rfl
  have hdist : ϑ * Real.exp (k / 2 * t_star) * Real.sqrt (twoRegionModR k ε y₀ z₀ t_star) = δ := by
    have h1 := (twoRegionDistR_eq hk0 hk2 ε y₀ z₀ t_star).1
    rw [← hp_eq, hdR_eq] at h1
    exact h1.symm
  have hϑ_pos : 0 < ϑ := by
    by_contra hle
    have h0 : ϑ = 0 := le_antisymm (not_lt.1 hle) (Real.sqrt_nonneg _)
    rw [h0, zero_mul, zero_mul] at hdist
    linarith
  have hmod := twoRegionModR_bounds hk0 hk2 ε y₀ z₀ t_star
  have hmod_pos : 0 < twoRegionModR k ε y₀ z₀ t_star := by linarith [hmod.1]
  have hb := twoRegionDistR_log_bounds hk0 hk2 hε hδ hϑ_pos hmod_pos hmod.1 hmod.2.2.1 hdist
  refine ⟨hp_sol, hq_sol, hdR_eq, hz₀, hz_o, hz_tot, hϑ_pos,
    by linarith [hz_o, hb.1], by linarith [hz_o, hb.2.1], fun hk15 ↦ ?_⟩
  linarith [hz_o, hb.2.2 (hmod.2.2.2 hk15)]

/-- Existence of a positive local right-zone exit time `t^* > 0` (`twoRegionDistR`) for any
switching point `p = (0, y_0, z_0) ≠ \mathbf{p}^r` inside the `\delta`-neighbourhood
(`Real.sqrt 2 * \vartheta_R < \delta`). -/
theorem exists_twoRegionWayInWayOutExit {k ε δ y₀ z₀ : ℝ} (hk0 : 0 < k) (hk2 : k < 2)
    (hδ : 0 < δ) (hne : ¬(y₀ = -ε ∧ z₀ = -k * ε))
    (hclose : Real.sqrt 2 * twoRegionAmpR k ε y₀ z₀ < δ) :
    ∃ t_star : ℝ, 0 < t_star ∧
      twoRegionDistR k ε t_star (WithLp.toLp 2 ![0, y₀, z₀]) = δ := by
  have hk_abs : |k| < 2 := abs_lt.2 ⟨by linarith, hk2⟩
  have hϑ_pos : 0 < twoRegionAmpR k ε y₀ z₀ :=
    Real.sqrt_pos.2 (twoRegionAmpRSq_pos hk_abs hne)
  have hex := exists_twoRegionDistR_eq_of_lt_initial hk0 hk2 hδ hϑ_pos hclose
  exact ⟨_, hex.1, hex.2.1⟩

private theorem twoRegionSolR_pointA_dx_ge {m k ε s : ℝ} (hm0 : 0 < m) (hk0 : 0 < k)
    (hk2 : k < 2) (hε : 0 < ε) (hs : s ∈ Icc 0 (Real.pi / Dynamics.focusFreq k)) :
    ε ≤ k * (twoRegionSolR k ε s (twoRegionPointA m ε)) 0 -
      (twoRegionSolR k ε s (twoRegionPointA m ε)) 1 := by
  have hk_abs : |k| < 2 := abs_lt.2 ⟨by linarith, hk2⟩
  have hξ_pos : 0 < Dynamics.focusFreq k := Dynamics.focusFreq_pos hk_abs
  set f : ℝ → ℝ := fun r ↦ (twoRegionSolR k ε r (twoRegionPointA m ε)) 0
  have hd1 : HasDerivAt f (k * f s - (twoRegionSolR k ε s (twoRegionPointA m ε)) 1) s :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_twoRegionSolR hk0 hk2 ε (twoRegionPointA m ε) s)).congr_deriv (by simp [f])
  have hΔ : 0 < 4 - k ^ 2 := by nlinarith
  have hD_ne : Real.sqrt (4 - k ^ 2) ≠ 0 := (Real.sqrt_pos.2 hΔ).ne'
  have hξ_def : Dynamics.focusFreq k = Real.sqrt (4 - k ^ 2) / 2 := Dynamics.focusFreq_def k
  have hp0 : (twoRegionPointA m ε) 0 = 0 := rfl
  have hp1 : (twoRegionPointA m ε) 1 = -ε := rfl
  have hp2 : (twoRegionPointA m ε) 2 = m * ε := rfl
  have hfx_eq : ∀ r : ℝ, f r = ε * ((m + k) + r - Real.exp (k / 2 * r) *
      ((m + k) * Real.cos (Dynamics.focusFreq k * r) -
        (k * (m + k) / Real.sqrt (4 - k ^ 2)) * Real.sin (Dynamics.focusFreq k * r))) := fun r ↦ by
    change (twoRegionPointA m ε) 2 + ε * r + k * ε + Real.exp (k / 2 * r) *
        (((twoRegionPointA m ε) 0 - (twoRegionPointA m ε) 2 - k * ε) *
            Real.cos (Dynamics.focusFreq k * r) +
          ((k * ((twoRegionPointA m ε) 2 + k * ε + (twoRegionPointA m ε) 0) -
              2 * ((twoRegionPointA m ε) 1 + ε)) / Real.sqrt (4 - k ^ 2)) *
            Real.sin (Dynamics.focusFreq k * r)) = _
    rw [hp0, hp1, hp2]; ring
  set ξ := Dynamics.focusFreq k
  have hosc : HasDerivAt
      (fun r ↦ Real.exp (k / 2 * r) * ((m + k) * Real.cos (ξ * r) -
        (k * (m + k) / Real.sqrt (4 - k ^ 2)) * Real.sin (ξ * r)))
      (Real.exp (k / 2 * s) *
        ((k / 2 * (m + k) + ξ * (-(k * (m + k) / Real.sqrt (4 - k ^ 2)))) * Real.cos (ξ * s) +
          (k / 2 * (-(k * (m + k) / Real.sqrt (4 - k ^ 2))) - ξ * (m + k)) *
            Real.sin (ξ * s))) s := by
    have h1 := ((hasDerivAt_id' s).const_mul (k / 2)).exp
    have h2 := (((hasDerivAt_id' s).const_mul ξ).cos.const_mul (m + k)).sub
      (((hasDerivAt_id' s).const_mul ξ).sin.const_mul (k * (m + k) / Real.sqrt (4 - k ^ 2)))
    refine (h1.mul h2).congr_deriv ?_
    dsimp; ring
  have hcos_c : k / 2 * (m + k) + ξ * (-(k * (m + k) / Real.sqrt (4 - k ^ 2))) = 0 := by
    rw [hξ_def]; field_simp [hD_ne]; ring
  have hsin_c : k / 2 * (-(k * (m + k) / Real.sqrt (4 - k ^ 2))) - ξ * (m + k) =
      -((m + k) / ξ) := by
    rw [hξ_def]; field_simp [hD_ne]; rw [Real.sq_sqrt hΔ.le]; ring
  have hd2 : HasDerivAt f
      (ε * (1 + ((m + k) / ξ) * Real.exp (k / 2 * s) * Real.sin (ξ * s))) s := by
    have hcomb := ((((hasDerivAt_id' s).const_add (m + k)).sub hosc).const_mul ε)
    refine (hcomb.congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by dsimp only [Pi.sub_apply]; exact hfx_eq r)).congr_deriv ?_
    rw [hcos_c, hsin_c]; ring
  have heq := hd1.unique hd2
  rw [heq]
  have hsin_nn : 0 ≤ Real.sin (ξ * s) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hξ_pos.le hs.1)
      ((mul_le_mul_of_nonneg_left hs.2 hξ_pos.le).trans_eq (mul_div_cancel₀ Real.pi hξ_pos.ne'))
  have hnonneg : 0 ≤ (m + k) / ξ * Real.exp (k / 2 * s) * Real.sin (ξ * s) :=
    mul_nonneg (mul_nonneg (div_nonneg (by linarith) hξ_pos.le) (Real.exp_pos _).le) hsin_nn
  nlinarith

private theorem continuous_twoRegionDistR_point {k ε t : ℝ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ twoRegionDistR k ε t p) := by
  have h0 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0).continuous
  have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1).continuous
  have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2).continuous
  have hsol : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ twoRegionSolR k ε t p) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · change Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦
        p 2 + ε * t + k * ε + Real.exp (k / 2 * t) *
          ((p 0 - p 2 - k * ε) * Real.cos (Dynamics.focusFreq k * t) +
            ((k * (p 2 + k * ε + p 0) - 2 * (p 1 + ε)) / Real.sqrt (4 - k ^ 2)) *
              Real.sin (Dynamics.focusFreq k * t)))
      fun_prop
    · change Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦
        k * (p 2 + ε * t + k * ε) - ε + Real.exp (k / 2 * t) *
          ((-k * (p 2 + k * ε) + (p 1 + ε)) * Real.cos (Dynamics.focusFreq k * t) +
            ((k ^ 2 * (p 2 + k * ε) - k * (p 1 + ε) + 2 * (p 0 - p 2 - k * ε)) /
              Real.sqrt (4 - k ^ 2)) * Real.sin (Dynamics.focusFreq k * t)))
      fun_prop
    · change Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2 + ε * t)
      fun_prop
  have hpt : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦
      twoRegionSlicePointR k (p 2) ε t) := by
    simp only [slicePointR_def]
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)
  exact hsol.dist hpt

/-- **Inhabited switched way-in/way-out orbits**: for `0 < m, k < 2`,
`ε > 0`, and any tubular radius `δ` in `(d_R(0, \mathbf{p}^a), d_R(\pi / \xi_k, \mathbf{p}^a))`,
for all sufficiently negative `z_i`:
1. the global flow `twoRegionFlow m k ε` starting on `twoRegionEntryCurveCorrected m ε δ zᵢ`
   remains in `{x ≤ 0}` until time `t_s = twoRegionWayInTime m ε δ zᵢ > 0` where it hits `{x = 0}`,
   with the switching point converging to `\mathbf{p}^a(m, \varepsilon)` as `z_i → -∞`;
2. there exists an exit time `t^* ∈ (0, \pi / \xi_k)` such that the outgoing trajectory stays
   in `{0 ≤ x}` across `[0, t^*]` and hits `d_R = δ` at `t_s + t^*`, realizing all bounds of
   `twoRegionWayInWayOutExit`. -/
theorem exists_twoRegionWayInWayOutOrbit {m k ε δ : ℝ}
    (hm0 : 0 < m) (hm2 : m < 2) (hk0 : 0 < k) (hk2 : k < 2) (hε : 0 < ε)
    (hδ_lo : twoRegionDistR k ε 0 (twoRegionPointA m ε) < δ)
    (hδ_hi : δ < twoRegionDistR k ε (Real.pi / Dynamics.focusFreq k) (twoRegionPointA m ε)) :
    (Tendsto (fun zᵢ ↦
      twoRegionFlow m k ε (twoRegionWayInTime m ε δ zᵢ)
        (twoRegionEntryCurveCorrected m ε δ zᵢ)) atBot (𝓝 (twoRegionPointA m ε))) ∧
    (∀ᶠ zᵢ in atBot,
      let t_s := twoRegionWayInTime m ε δ zᵢ
      let entry := twoRegionEntryCurveCorrected m ε δ zᵢ
      let p := twoRegionFlow m k ε t_s entry;
      0 < t_s ∧
      (∀ s ∈ Icc 0 t_s,
        (twoRegionSolL m ε s entry) 0 ≤ 0 ∧
        twoRegionFlow m k ε s entry = twoRegionSolL m ε s entry) ∧
      p 0 = 0 ∧
      ∃ t_star ∈ Ioo 0 (Real.pi / Dynamics.focusFreq k),
        (∀ s ∈ Icc 0 t_star,
          0 ≤ (twoRegionSolR k ε s p) 0 ∧
          twoRegionFlow m k ε (t_s + s) entry = twoRegionSolR k ε s p) ∧
        dist (twoRegionFlow m k ε (t_s + t_star) entry)
          (twoRegionSlicePointR k (zᵢ + ε * t_s) ε t_star) = δ ∧
        (twoRegionFlow m k ε (t_s + t_star) entry) 2 = p 2 + ε * t_star ∧
        (twoRegionFlow m k ε (t_s + t_star) entry) 2 = zᵢ + ε * (t_s + t_star) ∧
        0 < twoRegionAmpR k ε (p 1) (p 2) ∧
        p 2 - (2 * ε / k) * Real.log (Real.sqrt 2 * twoRegionAmpR k ε (p 1) (p 2) / δ) <
          (twoRegionFlow m k ε (t_s + t_star) entry) 2 ∧
        (twoRegionFlow m k ε (t_s + t_star) entry) 2 ≤
          p 2 - (2 * ε / k) *
            Real.log (Real.sqrt (1 - k / 2) * twoRegionAmpR k ε (p 1) (p 2) / δ) ∧
        (k < 15 / 8 → (twoRegionFlow m k ε (t_s + t_star) entry) 2 <
          p 2 - (2 * ε / k) * Real.log (twoRegionAmpR k ε (p 1) (p 2) / (4 * δ)))) := by
  have hk_abs : |k| < 2 := abs_lt.2 ⟨by linarith, hk2⟩
  have hΔ : 0 < 4 - k ^ 2 := by nlinarith
  have hD_pos : 0 < Real.sqrt (4 - k ^ 2) := Real.sqrt_pos.2 hΔ
  have hξ_pos : 0 < Dynamics.focusFreq k := Dynamics.focusFreq_pos hk_abs
  set T₁ := Real.pi / Dynamics.focusFreq k
  have hT₁_pos : 0 < T₁ := div_pos Real.pi_pos hξ_pos
  obtain ⟨hd0_pos, _⟩ := twoRegionDistR_pointA_zero_lt_pi hm0 hk0 hk2 hε
  have hδ_pos : 0 < δ := hd0_pos.trans hδ_lo
  obtain ⟨_, hev_L, hp_tend⟩ := twoRegionWayIn_crossing_eventually (k := k) hm0 hm2 hε hδ_pos
  set E_k : ℝ := Real.exp (k / 2 * T₁)
  have hE_k_pos : 0 < E_k := Real.exp_pos _
  set C_dx : ℝ := 1 + k * (1 + E_k * (2 + (2 * k + 2) / Real.sqrt (4 - k ^ 2))) +
    (k + E_k * (k + 1 + (k ^ 2 + k + 4) / Real.sqrt (4 - k ^ 2)))
  have hC_dx_pos : 0 < C_dx := by positivity
  have hdx_lip : ∀ p : EuclideanSpace ℝ (Fin 3), ∀ s ∈ Icc 0 T₁,
      |(k * (twoRegionSolR k ε s p) 0 - (twoRegionSolR k ε s p) 1) -
        (k * (twoRegionSolR k ε s (twoRegionPointA m ε)) 0 -
          (twoRegionSolR k ε s (twoRegionPointA m ε)) 1)| ≤
        C_dx * dist p (twoRegionPointA m ε) := by
    intro p s hs
    set pA := twoRegionPointA m ε
    set d0 := p 0 - pA 0
    set d1 := p 1 - pA 1
    set d2 := p 2 - pA 2
    set r := dist p pA
    have hd0 : |d0| ≤ r := by
      simpa [d0, r, dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (p - pA) 0
    have hd1 : |d1| ≤ r := by
      simpa [d1, r, dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (p - pA) 1
    have hd2 : |d2| ≤ r := by
      simpa [d2, r, dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (p - pA) 2
    have he_le : Real.exp (k / 2 * s) ≤ E_k :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 (half_pos hk0).le)
    have hx_diff : |(twoRegionSolR k ε s p) 0 - (twoRegionSolR k ε s pA) 0| ≤
        (1 + E_k * (2 + (2 * k + 2) / Real.sqrt (4 - k ^ 2))) * r := by
      have heq : (twoRegionSolR k ε s p) 0 - (twoRegionSolR k ε s pA) 0 =
          d2 + Real.exp (k / 2 * s) * ((d0 - d2) * Real.cos (Dynamics.focusFreq k * s) +
            ((k * (d2 + d0) - 2 * d1) / Real.sqrt (4 - k ^ 2)) *
              Real.sin (Dynamics.focusFreq k * s)) := by
        rw [solR_apply_zero, solR_apply_zero]; dsimp [d0, d1, d2]
        ring
      rw [heq]
      have h1 : |d0 - d2| ≤ 2 * r := (abs_sub d0 d2).trans (by linarith)
      have h2 : |(k * (d2 + d0) - 2 * d1) / Real.sqrt (4 - k ^ 2)| ≤
          ((2 * k + 2) / Real.sqrt (4 - k ^ 2)) * r := by
        rw [abs_div, abs_of_pos hD_pos, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hD_pos]
        have hnum : |k * (d2 + d0) - 2 * d1| ≤ k * (|d2| + |d0|) + 2 * |d1| := by
          refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_pos hk0]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hk0.le
          · rw [abs_mul, abs_two]
        have hk20 : k * (|d2| + |d0|) ≤ 2 * k * r := by nlinarith [hk0]
        linarith
      have hosc : |(d0 - d2) * Real.cos (Dynamics.focusFreq k * s) +
            ((k * (d2 + d0) - 2 * d1) / Real.sqrt (4 - k ^ 2)) *
              Real.sin (Dynamics.focusFreq k * s)| ≤
          (2 + (2 * k + 2) / Real.sqrt (4 - k ^ 2)) * r := by
        have ht1 : |(d0 - d2) * Real.cos (Dynamics.focusFreq k * s)| ≤ 2 * r := by
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans h1
        have ht2 : |((k * (d2 + d0) - 2 * d1) / Real.sqrt (4 - k ^ 2)) *
              Real.sin (Dynamics.focusFreq k * s)| ≤
            ((2 * k + 2) / Real.sqrt (4 - k ^ 2)) * r := by
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans h2
        calc |(d0 - d2) * Real.cos (Dynamics.focusFreq k * s) +
              ((k * (d2 + d0) - 2 * d1) / Real.sqrt (4 - k ^ 2)) *
                Real.sin (Dynamics.focusFreq k * s)|
            ≤ |(d0 - d2) * Real.cos (Dynamics.focusFreq k * s)| +
              |((k * (d2 + d0) - 2 * d1) / Real.sqrt (4 - k ^ 2)) *
                Real.sin (Dynamics.focusFreq k * s)| := abs_add_le _ _
          _ ≤ 2 * r + ((2 * k + 2) / Real.sqrt (4 - k ^ 2)) * r := add_le_add ht1 ht2
          _ = (2 + (2 * k + 2) / Real.sqrt (4 - k ^ 2)) * r := by ring
      have hexp_osc : |Real.exp (k / 2 * s) * ((d0 - d2) * Real.cos (Dynamics.focusFreq k * s) +
            ((k * (d2 + d0) - 2 * d1) / Real.sqrt (4 - k ^ 2)) *
              Real.sin (Dynamics.focusFreq k * s))| ≤
          E_k * (2 + (2 * k + 2) / Real.sqrt (4 - k ^ 2)) * r := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (k / 2 * s) * _ ≤ E_k * ((2 + (2 * k + 2) / Real.sqrt (4 - k ^ 2)) * r) :=
              mul_le_mul he_le hosc (abs_nonneg _) hE_k_pos.le
          _ = _ := by ring
      refine (abs_add_le _ _).trans ?_
      linarith
    have hy_diff : |(twoRegionSolR k ε s p) 1 - (twoRegionSolR k ε s pA) 1| ≤
        (k + E_k * (k + 1 + (k ^ 2 + k + 4) / Real.sqrt (4 - k ^ 2))) * r := by
      have heq : (twoRegionSolR k ε s p) 1 - (twoRegionSolR k ε s pA) 1 =
          k * d2 + Real.exp (k / 2 * s) * ((-k * d2 + d1) * Real.cos (Dynamics.focusFreq k * s) +
            ((k ^ 2 * d2 - k * d1 + 2 * (d0 - d2)) / Real.sqrt (4 - k ^ 2)) *
              Real.sin (Dynamics.focusFreq k * s)) := by
        rw [solR_apply_one, solR_apply_one]; dsimp [d0, d1, d2]
        ring
      rw [heq]
      have hk_d2 : |k * d2| ≤ k * r := by rw [abs_mul, abs_of_pos hk0]; gcongr
      have h1 : |-k * d2 + d1| ≤ (k + 1) * r := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_neg, abs_of_pos hk0]
        nlinarith
      have h2 : |(k ^ 2 * d2 - k * d1 + 2 * (d0 - d2)) / Real.sqrt (4 - k ^ 2)| ≤
          ((k ^ 2 + k + 4) / Real.sqrt (4 - k ^ 2)) * r := by
        rw [abs_div, abs_of_pos hD_pos, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hD_pos]
        have hnum : |k ^ 2 * d2 - k * d1 + 2 * (d0 - d2)| ≤
            k ^ 2 * |d2| + k * |d1| + 2 * (|d0| + |d2|) := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
          · rw [abs_mul, abs_of_nonneg (sq_nonneg k)]
          · rw [abs_mul, abs_of_pos hk0]
          · rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)
        nlinarith
      have hosc : |(-k * d2 + d1) * Real.cos (Dynamics.focusFreq k * s) +
            ((k ^ 2 * d2 - k * d1 + 2 * (d0 - d2)) / Real.sqrt (4 - k ^ 2)) *
              Real.sin (Dynamics.focusFreq k * s)| ≤
          (k + 1 + (k ^ 2 + k + 4) / Real.sqrt (4 - k ^ 2)) * r := by
        have ht1 : |(-k * d2 + d1) * Real.cos (Dynamics.focusFreq k * s)| ≤ (k + 1) * r := by
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans h1
        have ht2 : |((k ^ 2 * d2 - k * d1 + 2 * (d0 - d2)) / Real.sqrt (4 - k ^ 2)) *
              Real.sin (Dynamics.focusFreq k * s)| ≤
            ((k ^ 2 + k + 4) / Real.sqrt (4 - k ^ 2)) * r := by
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans h2
        calc |(-k * d2 + d1) * Real.cos (Dynamics.focusFreq k * s) +
              ((k ^ 2 * d2 - k * d1 + 2 * (d0 - d2)) / Real.sqrt (4 - k ^ 2)) *
                Real.sin (Dynamics.focusFreq k * s)|
            ≤ |(-k * d2 + d1) * Real.cos (Dynamics.focusFreq k * s)| +
              |((k ^ 2 * d2 - k * d1 + 2 * (d0 - d2)) / Real.sqrt (4 - k ^ 2)) *
                Real.sin (Dynamics.focusFreq k * s)| := abs_add_le _ _
          _ ≤ (k + 1) * r + ((k ^ 2 + k + 4) / Real.sqrt (4 - k ^ 2)) * r := add_le_add ht1 ht2
          _ = (k + 1 + (k ^ 2 + k + 4) / Real.sqrt (4 - k ^ 2)) * r := by ring
      have hexp_osc : |Real.exp (k / 2 * s) *
            ((-k * d2 + d1) * Real.cos (Dynamics.focusFreq k * s) +
              ((k ^ 2 * d2 - k * d1 + 2 * (d0 - d2)) / Real.sqrt (4 - k ^ 2)) *
                Real.sin (Dynamics.focusFreq k * s))| ≤
          E_k * (k + 1 + (k ^ 2 + k + 4) / Real.sqrt (4 - k ^ 2)) * r := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (k / 2 * s) * _ ≤
              E_k * ((k + 1 + (k ^ 2 + k + 4) / Real.sqrt (4 - k ^ 2)) * r) :=
                mul_le_mul he_le hosc (abs_nonneg _) hE_k_pos.le
          _ = _ := by ring
      exact ((abs_add_le _ _).trans (add_le_add hk_d2 hexp_osc)).trans_eq (by ring)
    have hsplit : (k * (twoRegionSolR k ε s p) 0 - (twoRegionSolR k ε s p) 1) -
        (k * (twoRegionSolR k ε s pA) 0 - (twoRegionSolR k ε s pA) 1) =
        k * ((twoRegionSolR k ε s p) 0 - (twoRegionSolR k ε s pA) 0) -
          ((twoRegionSolR k ε s p) 1 - (twoRegionSolR k ε s pA) 1) := by ring
    rw [hsplit]
    have h1 : |k * ((twoRegionSolR k ε s p) 0 - (twoRegionSolR k ε s pA) 0)| ≤
        k * ((1 + E_k * (2 + (2 * k + 2) / Real.sqrt (4 - k ^ 2))) * r) := by
      rw [abs_mul, abs_of_pos hk0]
      exact mul_le_mul_of_nonneg_left hx_diff hk0.le
    have hcomb := (abs_sub _ _).trans (add_le_add h1 hy_diff)
    refine hcomb.trans ?_
    have hr_nn : 0 ≤ r := dist_nonneg
    dsimp [C_dx]; nlinarith
  have hp_close : ∀ᶠ zᵢ in atBot,
      dist (twoRegionFlow m k ε (twoRegionWayInTime m ε δ zᵢ)
        (twoRegionEntryCurveCorrected m ε δ zᵢ)) (twoRegionPointA m ε) < ε / (2 * C_dx) :=
    hp_tend.eventually (Metric.ball_mem_nhds _ (by positivity))
  have hd0_ev : ∀ᶠ zᵢ in atBot,
      twoRegionDistR k ε 0 (twoRegionFlow m k ε (twoRegionWayInTime m ε δ zᵢ)
        (twoRegionEntryCurveCorrected m ε δ zᵢ)) < δ :=
    (continuous_twoRegionDistR_point.continuousAt.tendsto.comp hp_tend).eventually
      (Iio_mem_nhds hδ_lo)
  have hdπ_ev : ∀ᶠ zᵢ in atBot,
      δ < twoRegionDistR k ε T₁ (twoRegionFlow m k ε (twoRegionWayInTime m ε δ zᵢ)
        (twoRegionEntryCurveCorrected m ε δ zᵢ)) :=
    (continuous_twoRegionDistR_point.continuousAt.tendsto.comp hp_tend).eventually
      (Ioi_mem_nhds hδ_hi)
  refine ⟨hp_tend, ?_⟩
  filter_upwards [hev_L, hp_close, hd0_ev, hdπ_ev] with zᵢ ⟨ht_s, hmemL, hcross⟩ hclose hd0 hdπ
  set t_s := twoRegionWayInTime m ε δ zᵢ
  set entry := twoRegionEntryCurveCorrected m ε δ zᵢ
  set p := twoRegionFlow m k ε t_s entry
  let xR : ℝ → ℝ := fun s ↦ (twoRegionSolR k ε s p) 0
  have hxR_deriv : ∀ s : ℝ, HasDerivAt xR
      (k * (twoRegionSolR k ε s p) 0 - (twoRegionSolR k ε s p) 1) s := fun s ↦
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_twoRegionSolR hk0 hk2 ε p s)).congr_deriv (by simp)
  have hxR_mono : StrictMonoOn xR (Icc 0 T₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 T₁)
      (continuous_iff_continuousAt.2 fun s ↦ (hxR_deriv s).continuousAt).continuousOn
      fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(hxR_deriv s).deriv]
    have hge_pA := twoRegionSolR_pointA_dx_ge hm0 hk0 hk2 hε ⟨hs.1.le, hs.2.le⟩
    have hlip := hdx_lip p s ⟨hs.1.le, hs.2.le⟩
    have hsmall : C_dx * dist p (twoRegionPointA m ε) < ε / 2 := by
      have hmul := mul_lt_mul_of_pos_left hclose hC_dx_pos
      rwa [show C_dx * (ε / (2 * C_dx)) = ε / 2 by field_simp [hC_dx_pos.ne']] at hmul
    linarith [(abs_le.1 hlip).1]
  have hxR_nonneg : ∀ s ∈ Icc 0 T₁, 0 ≤ (twoRegionSolR k ε s p) 0 := fun s hs ↦ by
    have h0 : xR 0 = 0 := by
      change (twoRegionSolR k ε 0 p) 0 = 0
      rw [twoRegionSolR_zero]; exact hcross
    exact h0 ▸ hxR_mono.monotoneOn ⟨le_rfl, hT₁_pos.le⟩ hs hs.1
  let dR : ℝ → ℝ := fun s ↦ twoRegionDistR k ε s p
  have hdR_cont : Continuous dR := by
    have hsol : Continuous (fun s : ℝ ↦ twoRegionSolR k ε s p) :=
      continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_twoRegionSolR hk0 hk2 ε p s).continuousAt
    have hpt : Continuous (fun s : ℝ ↦ twoRegionSlicePointR k (p 2) ε s) := by
      simp only [slicePointR_def]
      exact (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)
    exact hsol.dist hpt
  obtain ⟨t_star, ht_mem, ht_eq⟩ :=
    intermediate_value_Icc hT₁_pos.le hdR_cont.continuousOn ⟨hd0.le, hdπ.le⟩
  have ht_star_Ioo : t_star ∈ Ioo 0 T₁ :=
    ⟨ht_mem.1.lt_of_ne fun h0 ↦ by rw [← h0] at ht_eq; exact hd0.ne ht_eq,
     ht_mem.2.lt_of_ne fun h1 ↦ by rw [h1] at ht_eq; exact hdπ.ne' ht_eq⟩
  have hmemR : ∀ s ∈ Icc 0 t_star, 0 ≤ (twoRegionSolR k ε s p) 0 := fun s hs ↦
    hxR_nonneg s ⟨hs.1, hs.2.trans ht_mem.2⟩
  have hexit : dist (twoRegionFlow m k ε (t_s + t_star) entry)
      (twoRegionSlicePointR k (zᵢ + ε * t_s) ε t_star) = δ := by
    rw [add_comm t_s t_star, Flow.map_add,
      twoRegionFlow_eq_twoRegionSolR_of_mem hk0 hk2 (fun r hr ↦ by
        rw [uIcc_of_le ht_mem.1] at hr; exact hmemR r hr)]
    have hz₀ : p 2 = zᵢ + ε * t_s := by dsimp [p]; rw [twoRegionFlow_apply_two]; rfl
    rw [← hz₀]
    exact ht_eq
  obtain ⟨_, _, _, _, hz_o1, hz_o2, hϑ_pos, hlog1, hlog2, hlog3⟩ :=
    twoRegionWayInWayOutExit hm0 hm2 hk0 hk2 hε hδ_pos ht_s.le ht_mem.1
      (fun s hs ↦ (hmemL s hs).1) hcross hmemR hexit
  refine ⟨ht_s, hmemL, hcross, t_star, ht_star_Ioo, fun s hs ↦ ⟨hmemR s hs, ?_⟩,
    hexit, hz_o1, hz_o2, hϑ_pos, hlog1, hlog2, hlog3⟩
  rw [add_comm t_s s, Flow.map_add]
  exact twoRegionFlow_eq_twoRegionSolR_of_mem hk0 hk2 fun r hr ↦ by
    rw [uIcc_of_le hs.1] at hr; exact hmemR r ⟨hr.1, hr.2.trans hs.2⟩

end Papers.arxiv_2111_12416
