module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Yang, Shi Jin, Chao-Kai Wen, Jiajia
   Guo, Michail Matthaiou, Bo Gao, "Model-based Learning Network for 3-D Localization in mmWave
   Communications", arXiv:2103.11122 (v1), https://arxiv.org/abs/2103.11122. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.UniversalKriging
public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2103_11122.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Channel-to-Location Mappings, Kinematic Time Derivatives, and WLS/CRLB Operators

Channel-to-location mappings, signal model, FDOA/angle-rate time-derivative identities,
measurement indexing, and generalized/weighted least squares operators for 3-D mmWave CRAN
localization.

## Main declarations

* `receivedSignal`: hybrid-combining received signal model (`paper.tex:252`, eq. `receive`).
* `ueRange`, `ueTdoa`, `ueRangeRate`, `ueFdoa`: LOS range, TDOA, radial velocity, and FDOA maps
  with clock-bias elimination and time-derivative verification.
* `scattererRange`, `scattererTdoa`, `scattererRangeRate`, `scattererFdoa`: single-bounce NLOS
  scatterer path length, TDOA, range rate, and FDOA maps with time-derivative verification.
* `angle_rates_of_velocity`, `hasDerivAt_azChart_elChart_sub`: angular-rate identities from
  kinematic decomposition and chart differentiation.
* `UEMeasIdx`: canonical `(4N - 2)`-element index type for 1-stage UE localization.
* `wlsEstimate`, `crlbMatrix`: weighted least squares estimator and Cramér-Rao lower bound matrix,
  bridged to `ProbabilityTheory.glsEstimator` and `ProbabilityTheory.glsDispersionMatrix`.

## Source correspondence

From `paper.tex` (`arXiv:2103.11122v1`):

* Section II-B (`\label{ra}`, `paper.tex:252`, eq. `receive`): `receivedSignal`.
* Section II-C (`\label{nf}`, `paper.tex:263-342`, eqs. `1`, `2`, `sc0`, `sc1`, `3`, `4`, `sc4`,
  `44`): TDOA and FDOA channel-to-location maps.
* Section IV-A (`paper.tex:409`, `470`, `495`, `537`, `566`): angular rates, `UEMeasIdx`, and WLS
  estimator.
* Appendix B (`\label{D}`, `paper.tex:1482`): `crlbMatrix`.
-/

public section

open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2103_11122

/-! ### 1. Received Signal Model and Channel-to-Location Mappings (`paper.tex:252-331`) -/

/-- Hybrid mmWave received signal vector `r_n(t) ∈ ℂ^Q` at an RRH with `Q` RF chains, `K`
antennas, `L + 1` paths, combining matrix `A`, baseband waveform `s`, complex path gains `α`,
delays `τ`, steering vectors `a(φ, θ)`, Doppler shifts `ν`, and noise `n(t)`
(`paper.tex:252`, eq. `receive`). -/
noncomputable def receivedSignal {Q K L : ℕ} (A : Matrix (Fin Q) (Fin K) ℂ)
    (p_s : ℝ) (s : ℝ → ℂ) (α : Fin (L + 1) → ℂ) (τ ν : Fin (L + 1) → ℝ)
    (arrayVec : Fin (L + 1) → Fin K → ℂ) (n : ℝ → Fin Q → ℂ) (t : ℝ) : Fin Q → ℂ :=
  A *ᵥ (fun k => ∑ l : Fin (L + 1),
    α l * Complex.ofReal (Real.sqrt p_s) * s (t - τ l) * arrayVec l k *
      Complex.exp (2 * Real.pi * Complex.I * ν l * t)) + n t

lemma receivedSignal_def {Q K L : ℕ} (A : Matrix (Fin Q) (Fin K) ℂ)
    (p_s : ℝ) (s : ℝ → ℂ) (α : Fin (L + 1) → ℂ) (τ ν : Fin (L + 1) → ℝ)
    (arrayVec : Fin (L + 1) → Fin K → ℂ) (n : ℝ → Fin Q → ℂ) (t : ℝ) :
    receivedSignal A p_s s α τ ν arrayVec n t =
      A *ᵥ (fun k => ∑ l : Fin (L + 1),
        α l * Complex.ofReal (Real.sqrt p_s) * s (t - τ l) * arrayVec l k *
          Complex.exp (2 * Real.pi * Complex.I * ν l * t)) + n t := by rfl

/-- LOS Euclidean range `r_n(u, b_n) = ‖u - b_n‖` (`paper.tex:272`, eq. `1`). -/
noncomputable def ueRange (u b : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖u - b‖

lemma ueRange_def (u b : EuclideanSpace ℝ (Fin 3)) : ueRange u b = ‖u - b‖ := by rfl

lemma ueRange_nonneg (u b : EuclideanSpace ℝ (Fin 3)) : 0 ≤ ueRange u b := norm_nonneg _

lemma ueRange_pos {u b : EuclideanSpace ℝ (Fin 3)} (h : u ≠ b) : 0 < ueRange u b :=
  norm_pos_iff.mpr (sub_ne_zero.mpr h)

/-- LOS TDOA range difference `r_{n1}(u, b_n, b_1) = ‖u - b_n‖ - ‖u - b_1‖`
(`paper.tex:282`, eq. `2`). -/
noncomputable def ueTdoa (u bₙ b₁ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ueRange u bₙ - ueRange u b₁

lemma ueTdoa_def (u bₙ b₁ : EuclideanSpace ℝ (Fin 3)) :
    ueTdoa u bₙ b₁ = ueRange u bₙ - ueRange u b₁ := by rfl

/-- Elimination of clock bias `ω`: `v_c * (τ_n - τ_1) = r_n - r_1` when `v_c * (τ_k - ω) = r_k`
(`paper.tex:282`, eq. `2`, and `paper.tex:297`, eq. `sc1`). -/
lemma ueTdoa_eq_speed_mul_timeDiff {v_c τₙ τ₁ ω rₙ r₁ : ℝ}
    (hₙ : v_c * (τₙ - ω) = rₙ) (h₁ : v_c * (τ₁ - ω) = r₁) :
    v_c * (τₙ - τ₁) = rₙ - r₁ := by
  calc
    v_c * (τₙ - τ₁) = v_c * (τₙ - ω) - v_c * (τ₁ - ω) := by ring
    _ = rₙ - r₁ := by rw [hₙ, h₁]

/-- LOS radial velocity `rDot_n = ⟪uDot, u - b_n⟫ / ‖u - b_n‖` (`paper.tex:306`, eq. `3`). -/
noncomputable def ueRangeRate (u uDot b : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⟪uDot, u - b⟫ / ueRange u b

lemma ueRangeRate_def (u uDot b : EuclideanSpace ℝ (Fin 3)) :
    ueRangeRate u uDot b = ⟪uDot, u - b⟫ / ueRange u b := by rfl

/-- LOS FDOA range-rate difference `rDot_{n1} = rDot_n - rDot_1` (`paper.tex:315`, eq. `4`). -/
noncomputable def ueFdoa (u uDot bₙ b₁ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ueRangeRate u uDot bₙ - ueRangeRate u uDot b₁

lemma ueFdoa_def (u uDot bₙ b₁ : EuclideanSpace ℝ (Fin 3)) :
    ueFdoa u uDot bₙ b₁ = ueRangeRate u uDot bₙ - ueRangeRate u uDot b₁ := by rfl

/-- FDOA wavelength scaling `λ_c * (ν_n - ν_1) = rDot_n - rDot_1` (`paper.tex:315`, eq. `4`,
and `paper.tex:327`, eq. `44`). -/
lemma fdoa_eq_wavelength_mul_freqDiff {lam_c νₙ ν₁ rDotₙ rDot₁ : ℝ}
    (hₙ : lam_c * νₙ = rDotₙ) (h₁ : lam_c * ν₁ = rDot₁) :
    lam_c * (νₙ - ν₁) = rDotₙ - rDot₁ := by
  calc
    lam_c * (νₙ - ν₁) = lam_c * νₙ - lam_c * ν₁ := by ring
    _ = rDotₙ - rDot₁ := by rw [hₙ, h₁]

/-- Exact time derivative of `t ↦ ueRange (u t) b` equals `ueRangeRate (u t₀) uDot b`
(`paper.tex:306`, eq. `3`). -/
lemma hasDerivAt_ueRange {u : ℝ → EuclideanSpace ℝ (Fin 3)} {uDot b : EuclideanSpace ℝ (Fin 3)}
    {t₀ : ℝ} (hu : HasDerivAt u uDot t₀) (hne : u t₀ ≠ b) :
    HasDerivAt (fun t => ueRange (u t) b) (ueRangeRate (u t₀) uDot b) t₀ := by
  have hsub : HasDerivAt (fun t => u t - b) uDot t₀ := hu.sub_const b
  have hcomp := (hasFDerivAt_norm_euclid (sub_ne_zero.mpr hne)).comp_hasDerivAt t₀ hsub
  refine hcomp.congr_deriv ?_
  simp only [ueRangeRate_def, ueRange_def, innerSL_apply_apply, real_inner_smul_right,
    real_inner_comm]
  ring

/-- Single-bounce NLOS scatterer path length `r^s = ‖u - s‖ + ‖s - b_n‖` (`paper.tex:290`,
eq. `sc0`). -/
noncomputable def scattererRange (u s b : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖u - s‖ + ‖s - b‖

lemma scattererRange_def (u s b : EuclideanSpace ℝ (Fin 3)) :
    scattererRange u s b = ‖u - s‖ + ‖s - b‖ := by rfl

/-- NLOS TDOA parameter `r^s_{n1,l} = r^s_{n,l} - r_1` (`paper.tex:297`, eq. `sc1`). -/
noncomputable def scattererTdoa (u s bₙ b₁ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  scattererRange u s bₙ - ueRange u b₁

lemma scattererTdoa_def (u s bₙ b₁ : EuclideanSpace ℝ (Fin 3)) :
    scattererTdoa u s bₙ b₁ = scattererRange u s bₙ - ueRange u b₁ := by rfl

/-- NLOS scatterer range rate `rDot^s = ⟪uDot - sDot, u - s⟫ / ‖u - s‖ +
⟪sDot, s - b_n⟫ / ‖s - b_n‖` (`paper.tex:321`, eq. `sc4`). -/
noncomputable def scattererRangeRate (u uDot s sDot b : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⟪uDot - sDot, u - s⟫ / ‖u - s‖ + ⟪sDot, s - b⟫ / ‖s - b‖

lemma scattererRangeRate_def (u uDot s sDot b : EuclideanSpace ℝ (Fin 3)) :
    scattererRangeRate u uDot s sDot b =
      ⟪uDot - sDot, u - s⟫ / ‖u - s‖ + ⟪sDot, s - b⟫ / ‖s - b‖ := by rfl

/-- NLOS FDOA parameter `rDot^s_{n1,l} = rDot^s_{n,l} - rDot_1` (`paper.tex:327`, eq. `44`). -/
noncomputable def scattererFdoa (u uDot s sDot bₙ b₁ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  scattererRangeRate u uDot s sDot bₙ - ueRangeRate u uDot b₁

lemma scattererFdoa_def (u uDot s sDot bₙ b₁ : EuclideanSpace ℝ (Fin 3)) :
    scattererFdoa u uDot s sDot bₙ b₁ =
      scattererRangeRate u uDot s sDot bₙ - ueRangeRate u uDot b₁ := by rfl

/-- Exact time derivative of `t ↦ scattererRange (u t) (s t) b` equals
`scattererRangeRate (u t₀) uDot (s t₀) sDot b` (`paper.tex:321`, eq. `sc4`). -/
lemma hasDerivAt_scattererRange {u s : ℝ → EuclideanSpace ℝ (Fin 3)}
    {uDot sDot b : EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ}
    (hu : HasDerivAt u uDot t₀) (hs : HasDerivAt s sDot t₀)
    (hus : u t₀ ≠ s t₀) (hsb : s t₀ ≠ b) :
    HasDerivAt (fun t => scattererRange (u t) (s t) b)
      (scattererRangeRate (u t₀) uDot (s t₀) sDot b) t₀ := by
  have h1 : HasDerivAt (fun t => ‖u t - s t‖)
      (⟪uDot - sDot, u t₀ - s t₀⟫ / ‖u t₀ - s t₀‖) t₀ := by
    have hcomp := (hasFDerivAt_norm_euclid (sub_ne_zero.mpr hus)).comp_hasDerivAt t₀ (hu.sub hs)
    refine hcomp.congr_deriv ?_
    simp only [innerSL_apply_apply, real_inner_smul_right, real_inner_comm]
    ring
  have h2 : HasDerivAt (fun t => ‖s t - b‖) (⟪sDot, s t₀ - b⟫ / ‖s t₀ - b‖) t₀ := by
    have hcomp :=
      (hasFDerivAt_norm_euclid (sub_ne_zero.mpr hsb)).comp_hasDerivAt t₀ (hs.sub_const b)
    refine hcomp.congr_deriv ?_
    simp only [innerSL_apply_apply, real_inner_smul_right, real_inner_comm]
    ring
  simp only [scattererRange_def, scattererRangeRate_def]
  exact h1.add h2

/-- Kinematic decomposition `uDot = rDot • a + r • ((φDot cos θ) • c + θDot • d)`
(`paper.tex:470`) and exact angular-rate formulas (`paper.tex:566`). -/
lemma angle_rates_of_velocity {r rDot φ φDot θ θDot : ℝ}
    {uDot : EuclideanSpace ℝ (Fin 3)}
    (hr : r ≠ 0) (hcos : Real.cos θ ≠ 0)
    (hvel : uDot = rDot • unitDir φ θ +
      r • ((φDot * Real.cos θ) • azOrthVec φ + θDot • elOrthVec φ θ)) :
    φDot = ⟪azOrthVec φ, uDot⟫ / (r * Real.cos θ) ∧
      θDot = ⟪elOrthVec φ θ, uDot⟫ / r ∧
      rDot = ⟪unitDir φ θ, uDot⟫ := by
  have hc : ⟪azOrthVec φ, uDot⟫ = r * (φDot * Real.cos θ) := by
    rw [hvel, inner_add_right, inner_smul_right, inner_smul_right, inner_add_right,
      inner_smul_right, inner_smul_right, inner_azOrthVec_unitDir, inner_azOrthVec_self,
      inner_azOrthVec_elOrthVec]
    ring
  have hd : ⟪elOrthVec φ θ, uDot⟫ = r * θDot := by
    rw [hvel, inner_add_right, inner_smul_right, inner_smul_right, inner_add_right,
      inner_smul_right, inner_smul_right, inner_elOrthVec_unitDir, inner_elOrthVec_azOrthVec,
      inner_elOrthVec_self]
    ring
  have ha : ⟪unitDir φ θ, uDot⟫ = rDot := by
    rw [hvel, inner_add_right, inner_smul_right, inner_smul_right, inner_add_right,
      inner_smul_right, inner_smul_right, inner_unitDir_self, inner_unitDir_azOrthVec,
      inner_unitDir_elOrthVec]
    ring
  refine ⟨?_, ?_, ha.symm⟩
  · rw [hc]
    field_simp [hr, hcos]
  · rw [hd]
    field_simp [hr]

/-- Time derivatives of `azChart φ₀ (u t - b)` and `elChart (u t - b)` match `paper.tex:566`:
`φDot = ⟪c, uDot⟫ / (r cos θ)` and `θDot = ⟪d, uDot⟫ / r`. -/
lemma hasDerivAt_azChart_elChart_sub {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    {uDot b : EuclideanSpace ℝ (Fin 3)} {t₀ r φ₀ θ₀ : ℝ}
    (hu : HasDerivAt u uDot t₀) (hr : 0 < r)
    (hθ : θ₀ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hrel : u t₀ - b = r • unitDir φ₀ θ₀) :
    HasDerivAt (fun t => azChart φ₀ (u t - b))
      (⟪azOrthVec φ₀, uDot⟫ / (r * Real.cos θ₀)) t₀ ∧
      HasDerivAt (fun t => elChart (u t - b))
        (⟪elOrthVec φ₀ θ₀, uDot⟫ / r) t₀ := by
  have hcos : 0 < Real.cos θ₀ := Real.cos_pos_of_mem_Ioo hθ
  have hsub : HasDerivAt (fun t => u t - b) uDot t₀ := hu.sub_const b
  have haz := hasFDerivAt_azChart (r := r) (φ₀ := φ₀) (θ₀ := θ₀) hr hcos
  rw [← hrel] at haz
  have hφ := haz.comp_hasDerivAt t₀ hsub
  have hel := hasFDerivAt_elChart (r := r) (φ₀ := φ₀) (θ₀ := θ₀) hr hθ
  rw [← hrel] at hel
  have hθd := hel.comp_hasDerivAt t₀ hsub
  refine ⟨?_, ?_⟩
  · refine hφ.congr_deriv ?_
    simp [innerSL_apply_apply, div_eq_inv_mul]
  · refine hθd.congr_deriv ?_
    simp [innerSL_apply_apply, div_eq_inv_mul]

/-! ### 2. Measurement Indexing, WLS Estimator, and CRLB Matrix -/

/-- Canonical `(4N - 2)`-row/column index type for the 1-stage UE localization system
(`paper.tex:409, 495, 798`):
- `Sum.inl (i, 0)`: TDOA row/coordinate for RRH `i` with `i.val ≠ 0` (`n = 2, ..., N_a`)
- `Sum.inl (i, 1)`: FDOA row/coordinate for RRH `i` with `i.val ≠ 0` (`n = 2, ..., N_a`)
- `Sum.inr (j, 0)`: azimuth AOA row/coordinate for RRH `j` (`n = 1, ..., N_a`)
- `Sum.inr (j, 1)`: elevation AOA row/coordinate for RRH `j` (`n = 1, ..., N_a`). -/
abbrev UEMeasIdx (N : ℕ) : Type :=
  ({i : Fin N // i.val ≠ 0} × Fin 2) ⊕ (Fin N × Fin 2)

lemma card_ueMeasIdx (N : ℕ) (hN : 1 ≤ N) :
    Fintype.card (UEMeasIdx N) = 4 * N - 2 := by
  simp only [UEMeasIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hcard : Fintype.card {i : Fin N // i.val ≠ 0} = N - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have h1 : Fintype.card {i : Fin N // i.val = 0} = 1 := by
      refine Fintype.card_eq_one_iff.mpr ⟨⟨⟨0, hN⟩, rfl⟩, fun ⟨x, hx⟩ => ?_⟩
      ext
      exact hx
    rw [h1]
  rw [hcard]
  omega

/-- Weighted least squares (WLS) estimator `x = (Gᵀ W G)⁻¹ Gᵀ W h` (`paper.tex:537`, eq. `21`). -/
noncomputable def wlsEstimate {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    (W : Matrix m m ℝ) (G : Matrix m p ℝ) (h : m → ℝ) : p → ℝ :=
  (Gᵀ * W * G)⁻¹ *ᵥ (Gᵀ *ᵥ (W *ᵥ h))

lemma wlsEstimate_def {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    (W : Matrix m m ℝ) (G : Matrix m p ℝ) (h : m → ℝ) :
    wlsEstimate W G h = (Gᵀ * W * G)⁻¹ *ᵥ (Gᵀ *ᵥ (W *ᵥ h)) := by rfl

lemma wlsEstimate_apply {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    (W : Matrix m m ℝ) (G : Matrix m p ℝ) (h : m → ℝ) (j : p) :
    wlsEstimate W G h j = ((Gᵀ * W * G)⁻¹ *ᵥ (Gᵀ *ᵥ (W *ᵥ h))) j := by rfl

/-- Exact bridge between `wlsEstimate W G h` and `ProbabilityTheory.glsEstimator W⁻¹ G h`
when `W` is invertible. -/
lemma wlsEstimate_eq_glsEstimator {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p]
    {W : Matrix m m ℝ} (hW : IsUnit W) (G : Matrix m p ℝ) (h : m → ℝ) :
    wlsEstimate W G h = ProbabilityTheory.glsEstimator W⁻¹ G h := by
  let _ : Invertible W := hW.invertible
  rw [wlsEstimate_def, ProbabilityTheory.glsEstimator_def,
    ProbabilityTheory.glsDispersionMatrix_def, ProbabilityTheory.glsGramMatrix_def,
    Matrix.inv_inv_of_invertible]

/-- Exact noiseless recovery: when `h = G *ᵥ x` and `Gᵀ W G` is invertible,
`wlsEstimate W G h = x`. -/
lemma wlsEstimate_mulVec_exact {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    {W : Matrix m m ℝ} {G : Matrix m p ℝ} (hGWG : IsUnit (Gᵀ * W * G)) (x : p → ℝ) :
    wlsEstimate W G (G *ᵥ x) = x := by
  let _ : Invertible (Gᵀ * W * G) := hGWG.invertible
  rw [wlsEstimate_def]
  calc
    (Gᵀ * W * G)⁻¹ *ᵥ (Gᵀ *ᵥ (W *ᵥ (G *ᵥ x)))
      = (Gᵀ * W * G)⁻¹ *ᵥ ((Gᵀ * W * G) *ᵥ x) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = ((Gᵀ * W * G)⁻¹ * (Gᵀ * W * G)) *ᵥ x := by
          rw [Matrix.mulVec_mulVec]
    _ = x := by
          rw [Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hGWG),
            Matrix.one_mulVec]

/-- Cramér-Rao lower bound matrix `(Dᵀ Q⁻¹ D)⁻¹` for measurement Jacobian `D` and noise
covariance `Q` (`paper.tex:1482`, eq. `b1`). -/
noncomputable def crlbMatrix {m p : Type*} [Fintype m] [Fintype p]
    [DecidableEq m] [DecidableEq p]
    (D : Matrix m p ℝ) (Q : Matrix m m ℝ) : Matrix p p ℝ :=
  (Dᵀ * Q⁻¹ * D)⁻¹

lemma crlbMatrix_def {m p : Type*} [Fintype m] [Fintype p]
    [DecidableEq m] [DecidableEq p]
    (D : Matrix m p ℝ) (Q : Matrix m m ℝ) :
    crlbMatrix D Q = (Dᵀ * Q⁻¹ * D)⁻¹ := by rfl

lemma crlbMatrix_eq_glsDispersionMatrix {m p : Type*} [Fintype m] [Fintype p]
    [DecidableEq m] [DecidableEq p]
    (D : Matrix m p ℝ) (Q : Matrix m m ℝ) :
    crlbMatrix D Q = ProbabilityTheory.glsDispersionMatrix Q D := by
  rw [crlbMatrix_def, ProbabilityTheory.glsDispersionMatrix_def,
    ProbabilityTheory.glsGramMatrix_def]

end Papers.arxiv_2103_11122
