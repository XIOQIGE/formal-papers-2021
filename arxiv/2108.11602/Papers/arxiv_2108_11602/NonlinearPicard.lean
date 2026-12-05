module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Del Zotto, "Enhanced Dissipation
   and Transition Threshold for the Poiseuille Flow in a Periodic Strip", arXiv:2108.11602,
   https://arxiv.org/abs/2108.11602, DOI: https://doi.org/10.1137/21m1444011. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11602.NonlinearContraction

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Local Mild Solutions, Picard Contraction, Uniqueness, and Shear A Priori Bounds

Local-in-time mild-energy existence, uniqueness, and a priori shear Reynolds bounds for the
2D Poiseuille perturbation vorticity system `\eqref{IVP Poiseuille}` via Picard iteration in
$C([0, T]; L^2) \cap L^2([0, T]; H^1)$ under standard Lean axioms (`arXiv:2108.11602`).
-/

public noncomputable section

namespace Papers.arxiv_2108_11602

open MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace

/-! ### 5. Local Existence via Picard Iteration -/

/-- Explicit local existence step time `localStepBound ν M_ω M_u > 0`. -/
def localStepBound (ν M_ω M_u : ℝ) : ℝ :=
  let R_ω := 2 * M_ω + 1; let R_H := ν ^ (-(1 : ℝ) / 2) * R_ω; let R_u := M_u + 1
  min (contractionStepBound ν R_ω R_H R_u)
    (min ((shearAdvectL1Coeff R_ω R_H R_u + advectL1Coeff R_ω R_H + 1) ^ (-(8 : ℝ) / 3))
      (((2 * ν)⁻¹ * reynoldsL2Coeff R_ω R_H ^ 2 + 1) ^ (-(4 : ℝ) / 3)))

/-- Definitional formula for `localStepBound`. -/
lemma localStepBound_def (ν M_ω M_u : ℝ) :
    localStepBound ν M_ω M_u =
      let R_ω := 2 * M_ω + 1; let R_H := ν ^ (-(1 : ℝ) / 2) * R_ω; let R_u := M_u + 1
      min (contractionStepBound ν R_ω R_H R_u)
        (min ((shearAdvectL1Coeff R_ω R_H R_u + advectL1Coeff R_ω R_H + 1) ^ (-(8 : ℝ) / 3))
          (((2 * ν)⁻¹ * reynoldsL2Coeff R_ω R_H ^ 2 + 1) ^ (-(4 : ℝ) / 3))) := by rfl

/-- Positivity of `localStepBound` for $\nu > 0$ and $M_\omega, M_u \ge 0$. -/
theorem localStepBound_pos {ν : ℝ} (hν : 0 < ν) {M_ω M_u : ℝ} (hMω : 0 ≤ M_ω)
    (_hMu : 0 ≤ M_u) : 0 < localStepBound ν M_ω M_u := by
  have h1 : 0 ≤ shearAdvectL1Coeff (2 * M_ω + 1) (ν ^ (-(1 : ℝ) / 2) * (2 * M_ω + 1))
      (M_u + 1) := shearAdvectL1Coeff_nonneg _ (by positivity) _
  have h2 : 0 ≤ advectL1Coeff (2 * M_ω + 1) (ν ^ (-(1 : ℝ) / 2) * (2 * M_ω + 1)) :=
    advectL1Coeff_nonneg (by linarith) (by positivity)
  refine lt_min (contractionStepBound_pos hν (by linarith) (by positivity) (M_u + 1))
    (lt_min (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by positivity) _))

/-- Antitonicity of `localStepBound` in its third argument $M_u \ge 0$. -/
theorem localStepBound_antitone_right {ν : ℝ} (hν : 0 < ν) {M_ω M_u₁ M_u₂ : ℝ}
    (hMω : 0 ≤ M_ω) (hMu₁ : 0 ≤ M_u₁) (hMu : M_u₁ ≤ M_u₂) :
    localStepBound ν M_ω M_u₂ ≤ localStepBound ν M_ω M_u₁ := by
  let R_ω := 2 * M_ω + 1
  let R_H := ν ^ (-(1 : ℝ) / 2) * R_ω
  have hRω : 0 ≤ R_ω := by linarith
  have hRH : 0 ≤ R_H := mul_nonneg (Real.rpow_nonneg hν.le _) hRω
  have hRu : M_u₁ + 1 ≤ M_u₂ + 1 := by linarith
  have hRu2_nn : 0 ≤ (2 * Real.pi)⁻¹ * (M_u₂ + 1) := mul_nonneg (by positivity) (by linarith)
  have hsqrt : Real.sqrt ((2 * Real.pi)⁻¹ * (M_u₁ + 1) * R_ω) ≤
      Real.sqrt ((2 * Real.pi)⁻¹ * (M_u₂ + 1) * R_ω) :=
    Real.sqrt_le_sqrt (mul_le_mul (mul_le_mul_of_nonneg_left hRu (by positivity))
      le_rfl hRω hRu2_nn)
  have hcon_coeff : contractionCoeff ν R_ω R_H (M_u₁ + 1) ≤
      contractionCoeff ν R_ω R_H (M_u₂ + 1) := by
    have hterm : Real.sqrt ((2 * Real.pi)⁻¹ * (M_u₁ + 1) * R_ω) * ν ^ (-(1 : ℝ) / 2) ≤
        Real.sqrt ((2 * Real.pi)⁻¹ * (M_u₂ + 1) * R_ω) * ν ^ (-(1 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hsqrt (Real.rpow_nonneg hν.le _)
    rw [contractionCoeff_def, contractionCoeff_def]
    dsimp only
    linarith [hterm]
  have hcon_pos : 0 < 18 * contractionCoeff ν R_ω R_H (M_u₁ + 1) :=
    mul_pos (by norm_num) (contractionCoeff_pos hν hRω hRH)
  have hcon_rpow : (18 * contractionCoeff ν R_ω R_H (M_u₂ + 1)) ^ (-(8 : ℝ) / 3) ≤
      (18 * contractionCoeff ν R_ω R_H (M_u₁ + 1)) ^ (-(8 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_nonpos hcon_pos (mul_le_mul_of_nonneg_left hcon_coeff (by norm_num))
      (by norm_num)
  have hcon : contractionStepBound ν R_ω R_H (M_u₂ + 1) ≤
      contractionStepBound ν R_ω R_H (M_u₁ + 1) := by
    rw [contractionStepBound_def, contractionStepBound_def]
    exact le_min (min_le_left _ _) ((min_le_right _ _).trans hcon_rpow)
  have hshear : shearAdvectL1Coeff R_ω R_H (M_u₁ + 1) ≤
      shearAdvectL1Coeff R_ω R_H (M_u₂ + 1) := by
    rw [shearAdvectL1Coeff_def, shearAdvectL1Coeff_def]
    exact mul_le_mul_of_nonneg_right hsqrt hRH
  have hadv_pos : 0 < shearAdvectL1Coeff R_ω R_H (M_u₁ + 1) + advectL1Coeff R_ω R_H + 1 := by
    have h1 := shearAdvectL1Coeff_nonneg R_ω hRH (M_u₁ + 1)
    have h2 := advectL1Coeff_nonneg hRω hRH
    linarith
  have hadv_rpow :
      (shearAdvectL1Coeff R_ω R_H (M_u₂ + 1) + advectL1Coeff R_ω R_H + 1) ^ (-(8 : ℝ) / 3) ≤
        (shearAdvectL1Coeff R_ω R_H (M_u₁ + 1) + advectL1Coeff R_ω R_H + 1) ^
          (-(8 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_nonpos hadv_pos (by linarith [hshear]) (by norm_num)
  rw [localStepBound_def, localStepBound_def]
  dsimp only
  exact le_min ((min_le_left _ _).trans hcon)
    (le_min (((min_le_right _ _).trans (min_le_left _ _)).trans hadv_rpow)
      ((min_le_right _ _).trans (min_le_right _ _)))

private lemma ae_norm_stripPartialY_sub_le {ν T : ℝ} {ω₁ ω₂ u₁ u₂ : ℝ → StripL2}
    (hω₁ : ContinuousOn ω₁ (Set.Icc 0 T)) (hω₂ : ContinuousOn ω₂ (Set.Icc 0 T))
    (hu₁ : ∀ t ∈ Set.Icc 0 T, projNonzeroL2 (u₁ t) = 0 ∧ MemStripH1 (u₁ t) ∧
      stripPartialY (u₁ t) = -projZeroL2 (ω₁ t)) (hu₂ : ∀ t ∈ Set.Icc 0 T,
      projNonzeroL2 (u₂ t) = 0 ∧ MemStripH1 (u₂ t) ∧ stripPartialY (u₂ t) = -projZeroL2 (ω₂ t)) :
    ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T),
      ‖stripPartialY (u₁ τ - u₂ τ)‖ ≤ picardDiffEnergy ν T (fun s ↦ ω₁ s - ω₂ s) :=
  (ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ by
    have h1 := hu₁ τ ⟨hτ.1.le, hτ.2⟩; have h2 := hu₂ τ ⟨hτ.1.le, hτ.2⟩
    rw [stripPartialY_sub h1.2.1 h2.2.1, h1.2.2, h2.2.2, neg_sub_neg, ← map_sub,
      picardDiffEnergy_def]
    exact ((norm_projZeroL2_apply_le _).trans (by
      rw [norm_sub_rev]; exact norm_le_supIcc (hω₁.sub hω₂) ⟨hτ.1.le, hτ.2⟩)).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))

private lemma norm_shearVelDuhamel_reynolds_sub_le {ν T R_ω R_H : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (hRω : 0 ≤ R_ω) (hRH : 0 ≤ R_H) (u_s₀ : StripL2) {ω₁ ω₂ : ℝ → StripL2}
    (hω₁_c : ContinuousOn ω₁ (Set.Icc 0 T)) (hω₂_c : ContinuousOn ω₂ (Set.Icc 0 T))
    (hω₁_h1 : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), MemStripH1 (ω₁ τ))
    (hω₂_h1 : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), MemStripH1 (ω₂ τ))
    (hg₁ : IntegrableOn (fun τ ↦ stripGradNormSq (ω₁ τ)) (Set.Ioc 0 T) volume)
    (hg₂ : IntegrableOn (fun τ ↦ stripGradNormSq (ω₂ τ)) (Set.Ioc 0 T) volume)
    (hω₁_bd : ∀ τ ∈ Set.Icc 0 T, ‖ω₁ τ‖ ≤ R_ω) (hω₂_bd : ∀ τ ∈ Set.Icc 0 T, ‖ω₂ τ‖ ≤ R_ω)
    (hg₂_bd : Real.sqrt (∫ τ in (0 : ℝ)..T, stripGradNormSq (ω₂ τ)) ≤ R_H)
    (hR₁ : MemLp (fun τ ↦ stripReynoldsStress (ω₁ τ)) 2 (volume.restrict (Set.Ioc 0 T)))
    (hR₂ : MemLp (fun τ ↦ stripReynoldsStress (ω₂ τ)) 2 (volume.restrict (Set.Ioc 0 T)))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖shearVelDuhamel ν hν u_s₀ (fun τ ↦ stripReynoldsStress (ω₁ τ)) t -
        shearVelDuhamel ν hν u_s₀ (fun τ ↦ stripReynoldsStress (ω₂ τ)) t‖ ≤
      (2 * ν) ^ (-(1 : ℝ) / 2) * reynoldsDiffCoeff ν R_ω R_H * T ^ ((3 : ℝ) / 8) *
        picardDiffEnergy ν T (fun τ ↦ ω₁ τ - ω₂ τ) := by
  let hr := fun {g : ℝ → StripL2} (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 T))) ↦
    (stripModeCLM 0).comp_memLp' (hg.mono_measure (Measure.restrict_mono
      (Set.Ioc_subset_Ioc_right ht.2) le_rfl))
  have h1 := norm_shearVelDuhamel_sub_le ν hν u_s₀ ht.1 (hr hR₁) (hr hR₂)
  simp_rw [map_sub, projZeroL2_stripReynoldsStress] at h1
  exact h1.trans ((mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (setIntegral_sq_mono ht.1 ht.2
    (hR₁.sub hR₂))).trans (reynoldsStress_sub_integral_sq_le hν hT hRω hRH hω₁_c hω₂_c hω₁_h1
    hω₂_h1 hg₁ hg₂ hω₁_bd hω₂_bd hg₂_bd).2) (Real.rpow_nonneg (by positivity) _)).trans_eq
    (by ring))

private lemma memStripH1_of_tendsto {wₙ : ℕ → StripL2} {w gx gy : StripL2}
    (hwₙ : ∀ n, MemStripH1 (wₙ n)) (hw : Tendsto wₙ atTop (𝓝 w))
    (hgx : Tendsto (fun n ↦ stripPartialX (wₙ n)) atTop (𝓝 gx))
    (hgy : Tendsto (fun n ↦ stripPartialY (wₙ n)) atTop (𝓝 gy)) :
    MemStripH1 w ∧ stripPartialX w = gx ∧ stripPartialY w = gy := by
  have hx : ∀ j : ℤ, stripModeCLM j gx = (Complex.I * (j : ℂ)) • stripModeCLM j w := fun j ↦
    tendsto_nhds_unique (((stripModeCLM j).continuous.tendsto _).comp hgx)
      ((((continuous_const_smul (Complex.I * (j : ℂ))).tendsto _).comp (((stripModeCLM j
        ).continuous.tendsto _).comp hw)).congr fun n ↦ by dsimp only [Function.comp_def]; rw
        [stripModeCLM_stripPartialX (memStripH1x_of_memStripH1 (hwₙ n))])
  have hy : ∀ j : ℤ, MemModeH1 (stripModeCLM j w) ∧ modeDerivY (stripModeCLM j w) =
      stripModeCLM j gy := fun j ↦ memModeH1_iff_weakDeriv.mpr fun φ ↦
    tendsto_nhds_unique ((((stripModeCLM j).continuous.tendsto _).comp hw).inner
        (tendsto_const_nhds (x := modeDerivY (φ.toLp 2 volume))))
      (((((stripModeCLM j).continuous.tendsto _).comp hgy).inner
        (tendsto_const_nhds (x := φ.toLp 2 volume))).neg.congr fun n ↦ by
        dsimp only [Function.comp_def]; rw [stripModeCLM_stripPartialY (hwₙ n) j]
        exact (memModeH1_iff_weakDeriv.mp ⟨(memStripH1_iff.mp (hwₙ n)).1 j, rfl⟩ φ).symm)
  have hw1 : MemStripH1 w := memStripH1_iff.mpr ⟨fun j ↦ (hy j).1, Summable.add
    ((summable_norm_stripModeCLM_sq gx).congr fun j ↦ by rw [hx j, norm_smul, Complex.norm_mul,
      Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow, ← sq_abs (j : ℝ), mul_comm])
    ((summable_norm_stripModeCLM_sq gy).congr fun j ↦ by rw [(hy j).2])⟩
  exact ⟨hw1, stripL2_ext_modes fun j ↦ by rw [stripModeCLM_stripPartialX
    (memStripH1x_of_memStripH1 hw1), hx j],
    stripL2_ext_modes fun j ↦ by rw [stripModeCLM_stripPartialY hw1, (hy j).2]⟩

private def picardPair (ν : ℝ) (hν : 0 < ν) (ω₀ u_s₀ : StripL2) : ℕ → (ℝ → StripL2) × (ℝ → StripL2)
  | 0 => (fun t ↦ duhamelMild ν hν ω₀ 0 t, fun t ↦ shearVelDuhamel ν hν u_s₀ 0 t)
  | n + 1 => let p := picardPair ν hν ω₀ u_s₀ n
    (fun t ↦ duhamelMild ν hν ω₀ (fun τ ↦ stripTotalNonlinearForcing (p.2 τ) (p.1 τ)) t,
     fun t ↦ shearVelDuhamel ν hν u_s₀ (fun τ ↦ stripReynoldsStress (p.1 τ)) t)

private lemma local_geometric_seq {e : ℕ → ℝ} (hnn : ∀ n, 0 ≤ e n)
    (hrec : ∀ m, e (m + 2) ≤ (1 / 3) * e (m + 1) + (1 / 18) * e m) :
    ∀ n, e n ≤ max (e 0) (2 * e 1) * ((1 : ℝ) / 2) ^ n := fun n ↦ by
  let C := max (e 0) (2 * e 1); have hC : 0 ≤ C := (hnn 0).trans (le_max_left _ _)
  suffices h : e n ≤ C * (1 / 2 : ℝ) ^ n ∧ e (n + 1) ≤ C * (1 / 2 : ℝ) ^ (n + 1) from h.1
  induction n with
  | zero => exact ⟨by simp [C], by rw [pow_one]; linarith [le_max_right (e 0) (2 * e 1)]⟩
  | succ m hm =>
    have h1 : (1 / 3 : ℝ) * (C * (1 / 2) ^ (m + 1)) + (1 / 18) * (C * (1 / 2) ^ m) =
        (8 / 9) * (C * (1 / 2) ^ (m + 2)) := by ring
    have h2 : 0 ≤ C * (1 / 2 : ℝ) ^ (m + 2) := by positivity
    exact ⟨hm.2, (hrec m).trans (by linarith [hm.1, hm.2])⟩

private lemma picardPair_invariant {ν : ℝ} (hν : 0 < ν) {M_ω M_u : ℝ} (hMω : 0 ≤ M_ω)
    (hMu : 0 ≤ M_u) {ω₀ u_s₀ : StripL2} (hω₀ : ‖ω₀‖ ≤ M_ω) (hu₀ : ‖u_s₀‖ ≤ M_u)
    (hu₀_h1 : MemStripH1 u_s₀) (hdy₀ : stripPartialY u_s₀ = -projZeroL2 ω₀) {T : ℝ}
    (hT : 0 ≤ T) (hT_bd : T ≤ localStepBound ν M_ω M_u) :
    let R_ω := 2 * M_ω + 1; let R_H := ν ^ (-(1 : ℝ) / 2) * R_ω; let R_u := M_u + 1
    let ωₙ := fun n ↦ (picardPair ν hν ω₀ u_s₀ n).1
    let uₙ := fun n ↦ (picardPair ν hν ω₀ u_s₀ n).2
    ∀ n, ContinuousOn (ωₙ n) (Set.Icc 0 T) ∧ ContinuousOn (uₙ n) (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, projNonzeroL2 (uₙ n t) = 0 ∧ MemStripH1 (uₙ n t) ∧
        stripPartialY (uₙ n t) = -projZeroL2 (ωₙ n t)) ∧
      (∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), MemStripH1 (ωₙ n τ)) ∧
      IntegrableOn (fun τ ↦ stripGradNormSq (ωₙ n τ)) (Set.Ioc 0 T) volume ∧
      (∀ t ∈ Set.Icc 0 T, ‖ωₙ n t‖ ≤ R_ω) ∧
      Real.sqrt (∫ τ in (0 : ℝ)..T, stripGradNormSq (ωₙ n τ)) ≤ R_H ∧
      (∀ t ∈ Set.Icc 0 T, ‖uₙ n t‖ ≤ R_u) := by
  intro R_ω R_H R_u ωₙ uₙ n; let μ := volume.restrict (Set.Ioc 0 T)
  have hRω : 0 ≤ R_ω := (by linarith); have hRu : 0 ≤ R_u := (by linarith)
  have hRH : 0 ≤ R_H := mul_nonneg (Real.rpow_nonneg hν.le _) hRω
  have hRH_sq : R_H ^ 2 = ν⁻¹ * R_ω ^ 2 := by dsimp only [R_H]; rw [mul_pow, rpow_neg_half_sq hν.le]
  have hT_1 : T ≤ 1 := hT_bd.trans ((min_le_left _ _).trans
    (by rw [contractionStepBound_def]; exact min_le_left _ _))
  have hrp : ∀ {c α : ℝ}, 0 < c → 0 < α → T ≤ c ^ (-α⁻¹) → c * T ^ α ≤ 1 := fun hc hα hle ↦ by
    have h1 := Real.rpow_le_rpow hT hle hα.le
    rw [← Real.rpow_mul hc.le, neg_mul, inv_mul_cancel₀ hα.ne', Real.rpow_neg_one] at h1
    exact (mul_le_mul_of_nonneg_left h1 hc.le).trans_eq (mul_inv_cancel₀ hc.ne')
  have hT_F : (shearAdvectL1Coeff R_ω R_H R_u + advectL1Coeff R_ω R_H + 1) * T ^ ((3 : ℝ) / 8) ≤
      1 := hrp (by
    have := shearAdvectL1Coeff_nonneg R_ω hRH R_u
    have := advectL1Coeff_nonneg hRω hRH; positivity) (by norm_num) ((hT_bd.trans
    ((min_le_right _ _).trans (min_le_left _ _))).trans_eq
    (by dsimp only [R_ω, R_H, R_u]; norm_num))
  have hT_R : (2 * ν)⁻¹ * reynoldsL2Coeff R_ω R_H ^ 2 * T ^ ((3 : ℝ) / 4) ≤ 1 := by
    have h1 := hrp (by positivity : 0 < (2 * ν)⁻¹ * reynoldsL2Coeff R_ω R_H ^ 2 + 1)
      (by norm_num : (0 : ℝ) < 3 / 4) ((hT_bd.trans ((min_le_right _ _).trans
        (min_le_right _ _))).trans_eq (by dsimp only [R_ω, R_H]; norm_num))
    nlinarith [Real.rpow_nonneg hT ((3 : ℝ) / 4)]
  induction n with
  | zero =>
    refine ⟨continuousOn_duhamelMild_Icc ν hν ω₀ hT integrableOn_zero,
      continuousOn_shearVelDuhamel_Icc ν hν u_s₀ hT (by simp only [Pi.zero_apply, map_zero]; exact
        MemLp.zero),
      fun _ ht ↦ memStripH1_and_stripPartialY_shearVelDuhamel_zero ν hν hu₀_h1 hdy₀ ht,
      ae_memStripH1_duhamelMild ν hν hT ω₀ integrableOn_zero,
      integrableOn_stripGradNormSq_duhamelMild ν hν hT ω₀ integrableOn_zero,
      fun _ ht ↦ (norm_duhamelMild_le ν hν ω₀ (integrableOn_zero.mono_set
        (Set.Ioc_subset_Ioc_right ht.2))).trans (by simp [R_ω]; linarith), ?_, fun _ ht ↦ ?_⟩
    · have hen := duhamelMild_energy_le ν hν ω₀ le_rfl hT integrableOn_zero
      simp only [norm_zero, intervalIntegral.integral_zero, add_zero, duhamelMild_zero] at hen
      rw [show (fun _ : ℝ ↦ (0 : StripL2)) = 0 from rfl] at hen
      refine Real.sqrt_le_iff.mpr ⟨hRH, hRH_sq ▸ (le_inv_mul_iff₀ hν).mpr ?_⟩
      dsimp only [ωₙ, picardPair]; nlinarith [sq_nonneg ‖duhamelMild ν hν ω₀ 0 T‖,
        pow_le_pow_left₀ (norm_nonneg _) hω₀ 2, show 2 * M_ω ^ 2 ≤ R_ω ^ 2 by
          dsimp only [R_ω]; nlinarith]
    · have hsq := norm_shearVelDuhamel_sq_le_of_memLp ν hν u_s₀ ht.1 MemLp.zero
      simp only [Pi.zero_apply, norm_zero, zero_pow two_ne_zero, intervalIntegral.integral_zero,
        mul_zero, add_zero] at hsq
      exact le_of_sq_le_sq (hsq.trans (pow_le_pow_left₀ (norm_nonneg _)
        ((norm_projZeroL2_apply_le _).trans (by linarith [hu₀])) 2)) hRu
  | succ m hm =>
    obtain ⟨hωc, huc, huh, hωh, hg, hωb, hgb, hub⟩ := hm
    have hωb_ae := ae_bd_Ioc hωb; have huh_ae := ae_u_bounds huh hub hωb
    obtain ⟨hR_lp, hR_bd⟩ := memLp_reynoldsStress_and_integral_sq_le hT hRω hRH
      (aemeas_of_cont hωc) hωh hg hωb_ae hgb
    obtain ⟨hF_i, hF_bd⟩ := integrableOn_stripTotalNonlinearForcing_and_integral_le hT hRω hRH hRu
      (aemeas_of_cont hωc) (aemeas_of_cont huc) hωh huh_ae hg hωb_ae hgb
    have hF1 : ∫ τ in (0 : ℝ)..T, ‖stripTotalNonlinearForcing (uₙ m τ) (ωₙ m τ)‖ ≤ 1 := by
      have h12 := rpow_le_of_le_one hT hT_1 (by norm_num : (0 : ℝ) < 3 / 8)
        (by norm_num : (3 : ℝ) / 8 ≤ 1 / 2)
      have hcs : 0 ≤ shearAdvectL1Coeff R_ω R_H R_u := shearAdvectL1Coeff_nonneg R_ω hRH R_u
      have hca : 0 ≤ advectL1Coeff R_ω R_H := advectL1Coeff_nonneg hRω hRH
      nlinarith [Real.rpow_nonneg hT ((3 : ℝ) / 8)]
    have hF0 : ∀ᵐ τ ∂μ, projZeroL2 (stripTotalNonlinearForcing (uₙ m τ) (ωₙ m τ)) =
        -projZeroL2 (stripAdvectNonzero (ωₙ m τ)) := huh_ae.mono fun _ hu ↦
      projZeroL2_stripTotalNonlinearForcing_eq hu.1
        (eLpNorm_top_ne_top_of_projNonzeroL2_eq_zero hu.1 hu.2.1)
    refine ⟨continuousOn_duhamelMild_Icc ν hν ω₀ hT hF_i, continuousOn_shearVelDuhamel_Icc ν hν
      u_s₀ hT ((stripModeCLM 0).comp_memLp' hR_lp), fun _ ht ↦
      memStripH1_and_stripPartialY_shearVelDuhamel_picard ν hν hu₀_h1 hdy₀ hωh hF_i hF0
      ((stripModeCLM 0).comp_memLp' hR_lp) ht, ae_memStripH1_duhamelMild ν hν hT ω₀ hF_i,
      integrableOn_stripGradNormSq_duhamelMild ν hν hT ω₀ hF_i, fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩
    · refine (norm_duhamelMild_le ν hν ω₀ (hF_i.mono_set (Set.Ioc_subset_Ioc_right ht.2))).trans ?_
      rw [intervalIntegral.integral_of_le hT] at hF1
      linarith [(setIntegral_mono_set hF_i.norm (.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun _ h ↦ Set.Ioc_subset_Ioc_right ht.2 h)).trans hF1, hω₀]
    · have hen := duhamelMild_energy_le ν hν ω₀ le_rfl hT hF_i; rw [duhamelMild_zero] at hen
      have h1 : ‖ω₀‖ + ∫ τ in (0 : ℝ)..T, ‖stripTotalNonlinearForcing (uₙ m τ) (ωₙ m τ)‖ ≤ R_ω :=
        (by linarith [hω₀])
      refine Real.sqrt_le_iff.mpr ⟨hRH, hRH_sq ▸ (le_inv_mul_iff₀ hν).mpr ?_⟩
      dsimp only [ωₙ, picardPair]; nlinarith [sq_nonneg ‖duhamelMild ν hν ω₀ (fun τ ↦
        stripTotalNonlinearForcing (uₙ m τ) (ωₙ m τ)) T‖, pow_le_pow_left₀ (add_nonneg
        (norm_nonneg _) (intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _)) h1 2]
    · have hsq := norm_shearVelDuhamel_sq_le_of_memLp ν hν u_s₀ ht.1
        (hR_lp.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl))
      have hbd1 : (2 * ν)⁻¹ * ∫ s in (0 : ℝ)..t, ‖stripReynoldsStress (ωₙ m s)‖ ^ 2 ≤ 1 :=
        (mul_le_mul_of_nonneg_left ((setIntegral_sq_mono ht.1 ht.2 hR_lp).trans hR_bd)
          (by positivity)).trans (by nlinarith [hT_R])
      exact le_of_sq_le_sq (hsq.trans (by
        nlinarith [pow_le_pow_left₀ (norm_nonneg _)
          ((norm_projZeroL2_apply_le _).trans hu₀) 2])) hRu

private lemma picardPair_contraction {ν : ℝ} (hν : 0 < ν) {M_ω M_u : ℝ} (hMω : 0 ≤ M_ω)
    (hMu : 0 ≤ M_u) {ω₀ u_s₀ : StripL2} (hω₀ : ‖ω₀‖ ≤ M_ω) (hu₀ : ‖u_s₀‖ ≤ M_u)
    (hu₀_h1 : MemStripH1 u_s₀) (hdy₀ : stripPartialY u_s₀ = -projZeroL2 ω₀) {T : ℝ}
    (hT : 0 ≤ T) (hT_bd : T ≤ localStepBound ν M_ω M_u) :
    let ωₙ := fun n ↦ (picardPair ν hν ω₀ u_s₀ n).1
    let e := fun n ↦ picardDiffEnergy ν T (fun τ ↦ ωₙ (n + 1) τ - ωₙ n τ)
    ∀ n, e n ≤ max (e 0) (2 * e 1) * ((1 : ℝ) / 2) ^ n := by
  intro ωₙ e; have hInv := picardPair_invariant hν hMω hMu hω₀ hu₀ hu₀_h1 hdy₀ hT hT_bd
  let R_ω := 2 * M_ω + 1; let R_H := ν ^ (-(1 : ℝ) / 2) * R_ω; let R_u := M_u + 1
  let uₙ := fun n ↦ (picardPair ν hν ω₀ u_s₀ n).2
  have hRω : 0 ≤ R_ω := (by linarith); have hRu : 0 ≤ R_u := (by linarith)
  have hRH : 0 ≤ R_H := mul_nonneg (Real.rpow_nonneg hν.le _) hRω
  have hF_i : ∀ n, IntegrableOn (fun τ ↦ stripTotalNonlinearForcing (uₙ n τ) (ωₙ n τ))
      (Set.Ioc 0 T) volume := fun n ↦ have ⟨hc, huc, hh, h1, hg, hb, hgb, hub⟩ := hInv n
    (integrableOn_stripTotalNonlinearForcing_and_integral_le hT hRω hRH hRu (aemeas_of_cont hc)
      (aemeas_of_cont huc) h1 (ae_u_bounds hh hub hb) hg (ae_bd_Ioc hb) hgb).1
  have hR_lp : ∀ n, MemLp (fun τ ↦ stripReynoldsStress (ωₙ n τ)) 2
      (volume.restrict (Set.Ioc 0 T)) := fun n ↦ have ⟨hc, _, _, h1, hg, hb, hgb, _⟩ := hInv n
    (memLp_reynoldsStress_and_integral_sq_le hT hRω hRH (aemeas_of_cont hc) h1 hg (ae_bd_Ioc hb)
      hgb).1
  have he_nn : ∀ n, 0 ≤ e n := fun n ↦ by
    dsimp only [e]; rw [picardDiffEnergy_def]
    exact add_nonneg (supIcc_nonneg hT ((hInv (n + 1)).1.sub (hInv n).1)) (Real.sqrt_nonneg _)
  refine local_geometric_seq he_nn fun m ↦ ?_
  obtain ⟨hc1, huc1, hh1, hω1, hg1, _, hgb1, _⟩ := hInv (m + 2)
  obtain ⟨hc2, huc2, hh2, hω2, hg2, hb2, hgb2, hub2⟩ := hInv (m + 1)
  obtain ⟨hc0, _, _, hω0, hg0, hb0, hgb0, _⟩ := hInv m
  exact picard_contraction_step_le hν hT (hT_bd.trans (min_le_left _ _)) hRω hRH hRu (he_nn m) ω₀
    hc1 hc2 (aemeas_of_cont huc1) (aemeas_of_cont huc2) hω1 hω2 ((ae_restrict_mem
    measurableSet_Ioc).mono fun _ hτ ↦ ⟨(hh1 _ ⟨hτ.1.le, hτ.2⟩).1, (hh1 _ ⟨hτ.1.le, hτ.2⟩).2.1⟩)
    (ae_u_bounds hh2 hub2 hb2) hg1 hg2 hb2 hgb1 hgb2 (hF_i (m + 2)) (hF_i (m + 1))
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hτ ↦ norm_shearVelDuhamel_reynolds_sub_le hν hT
      hRω hRH u_s₀ hc2 hc0 hω2 hω0 hg2 hg0 hb2 hb0 hgb0 (hR_lp (m + 1)) (hR_lp m)
      ⟨hτ.1.le, hτ.2⟩) (ae_norm_stripPartialY_sub_le hc1 hc2 hh1 hh2)

private lemma abstract_vorticity_unif_limit {ν T C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (ωₙ : ℕ → ℝ → StripL2) (hωc : ∀ n, ContinuousOn (ωₙ n) (Set.Icc 0 T))
    (he_bd : ∀ n, picardDiffEnergy ν T (fun τ ↦ ωₙ (n + 1) τ - ωₙ n τ) ≤ C₀ * (1 / 2 : ℝ) ^ n) :
    let ω : ℝ → StripL2 := fun t ↦ limUnder atTop (fun n ↦ ωₙ n t)
    (∀ t ∈ Set.Icc 0 T, Tendsto (fun n ↦ ωₙ n t) atTop (𝓝 (ω t))) ∧
      (∀ n, ∀ t ∈ Set.Icc 0 T, ‖ω t - ωₙ n t‖ ≤ 2 * C₀ * (1 / 2 : ℝ) ^ n) ∧
      ContinuousOn ω (Set.Icc 0 T) := by
  intro ω
  have hω_lim : ∀ t ∈ Set.Icc 0 T, Tendsto (fun n ↦ ωₙ n t) atTop (𝓝 (ω t)) := fun _ ht ↦
    (cauchySeq_of_le_geometric (1 / 2) C₀ (by norm_num) fun n ↦ by
      rw [dist_eq_norm, norm_sub_rev]; exact (norm_le_supIcc (v := fun τ ↦ ωₙ (n + 1) τ - ωₙ n τ)
        ((hωc (n + 1)).sub (hωc n)) ht).trans (((le_add_of_nonneg_right
        (Real.sqrt_nonneg _)).trans_eq (picardDiffEnergy_def ν T _).symm).trans
        (he_bd n))).tendsto_limUnder
  have hω_tail : ∀ n, ∀ t ∈ Set.Icc 0 T, ‖ω t - ωₙ n t‖ ≤ 2 * C₀ * ((1 : ℝ) / 2) ^ n := by
    intro n t ht
    have hdiff : ∀ d, ‖ωₙ (n + d) t - ωₙ n t‖ ≤
        C₀ * ((1 : ℝ) / 2) ^ n * ∑ i ∈ Finset.range d, ((1 : ℝ) / 2) ^ i := fun d ↦ by
      induction d with
      | zero => simp
      | succ d hd =>
        rw [Finset.sum_range_succ, mul_add, ← Nat.add_assoc]
        have hstep := (norm_le_supIcc (v := fun τ ↦ ωₙ (n + d + 1) τ - ωₙ (n + d) τ)
          ((hωc (n + d + 1)).sub (hωc (n + d))) ht).trans
          (((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans_eq
            (picardDiffEnergy_def ν T _).symm).trans (he_bd (n + d)))
        have h1 : ‖ωₙ (n + d + 1) t - ωₙ n t‖ ≤ ‖ωₙ (n + d + 1) t - ωₙ (n + d) t‖ +
            ‖ωₙ (n + d) t - ωₙ n t‖ := (show ωₙ (n + d + 1) t - ωₙ n t = (ωₙ (n + d + 1) t -
          ωₙ (n + d) t) + (ωₙ (n + d) t - ωₙ n t) by abel) ▸ norm_add_le _ _
        refine h1.trans (by linarith [show C₀ * (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ d =
          C₀ * (1 / 2 : ℝ) ^ (n + d) by rw [pow_add, mul_assoc]])
    refine le_of_tendsto (((hω_lim t ht).comp (tendsto_add_atTop_nat n)).sub_const (ωₙ n t)).norm
      (.of_forall fun d ↦ by
        dsimp only [Function.comp_def]; rw [add_comm d n]
        exact (hdiff d).trans
          ((mul_le_mul_of_nonneg_left (sum_geometric_two_le d) (by positivity)).trans_eq (by ring)))
  have hω_unif : TendstoUniformlyOn (fun n ↦ ωₙ n) ω atTop (Set.Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (by simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 : ℝ) / 2 < 1)).const_mul (2 * C₀)) ε hε
    refine eventually_atTop.mpr ⟨N, fun n hn t ht ↦ ?_⟩; rw [dist_eq_norm]
    have h1 := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact (hω_tail n t ht).trans_lt h1
  exact ⟨hω_lim, hω_tail, hω_unif.continuousOn (Eventually.of_forall hωc).frequently⟩

private lemma abstract_grad_limit {ν T R_ω R_H C₀ : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (hRH : 0 ≤ R_H) (hC₀ : 0 ≤ C₀) (ωₙ : ℕ → ℝ → StripL2) (ω : ℝ → StripL2)
    (hωc : ∀ n, ContinuousOn (ωₙ n) (Set.Icc 0 T))
    (hω_h1n : ∀ n, ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), MemStripH1 (ωₙ n τ))
    (hg_n : ∀ n, IntegrableOn (fun τ ↦ stripGradNormSq (ωₙ n τ)) (Set.Ioc 0 T) volume)
    (hωb_n : ∀ n, ∀ t ∈ Set.Icc 0 T, ‖ωₙ n t‖ ≤ R_ω)
    (hgb_n : ∀ n, Real.sqrt (∫ τ in (0 : ℝ)..T, stripGradNormSq (ωₙ n τ)) ≤ R_H)
    (he_bd : ∀ n, picardDiffEnergy ν T (fun τ ↦ ωₙ (n + 1) τ - ωₙ n τ) ≤ C₀ * (1 / 2 : ℝ) ^ n)
    (hω_lim : ∀ t ∈ Set.Icc 0 T, Tendsto (fun n ↦ ωₙ n t) atTop (𝓝 (ω t)))
    (hω_tail : ∀ n, ∀ t ∈ Set.Icc 0 T, ‖ω t - ωₙ n t‖ ≤ 2 * C₀ * (1 / 2 : ℝ) ^ n)
    (hω_cont : ContinuousOn ω (Set.Icc 0 T)) :
    (∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), MemStripH1 (ω τ)) ∧
      IntegrableOn (fun τ ↦ stripGradNormSq (ω τ)) (Set.Ioc 0 T) volume ∧
      (∀ t ∈ Set.Icc 0 T, ‖ω t‖ ≤ R_ω) ∧
      Real.sqrt (∫ τ in (0 : ℝ)..T, stripGradNormSq (ω τ)) ≤ R_H ∧
      Tendsto (fun n ↦ picardDiffEnergy ν T (fun τ ↦ ω τ - ωₙ n τ)) atTop (𝓝 0) := by
  let μ := volume.restrict (Set.Ioc 0 T)
  have hmem_lp : ∀ {g : StripL2 → StripL2} (hm : ∀ n, AEStronglyMeasurable (fun τ ↦ g (ωₙ n τ)) μ)
      (hle : ∀ w, ‖g w‖ ^ 2 ≤ stripGradNormSq w), ∀ n, MemLp (fun τ ↦ g (ωₙ n τ)) 2 μ :=
    fun hm hle n ↦ (memLp_two_iff_integrable_sq_norm (hm n)).mpr ((hg_n n).mono' ((hm n).norm.pow 2)
      (.of_forall fun τ ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle _))
  have hGX_lp := hmem_lp (g := stripPartialX) (fun n ↦ aestronglyMeasurable_stripPartialX_comp
    (aemeas_of_cont (hωc n)) ((hω_h1n n).mono fun _ h ↦ memStripH1x_of_memStripH1 h))
    (fun w ↦ by rw [stripGradNormSq_def]; exact le_add_of_nonneg_right (sq_nonneg _))
  have hGY_lp := hmem_lp (g := stripPartialY) (fun n ↦ aestronglyMeasurable_stripPartialY_comp
    (aemeas_of_cont (hωc n)) (hω_h1n n))
    (fun w ↦ by rw [stripGradNormSq_def]; exact le_add_of_nonneg_left (sq_nonneg _))
  let GXₙ : ℕ → Lp StripL2 2 μ := fun n ↦ (hGX_lp n).toLp _
  let GYₙ : ℕ → Lp StripL2 2 μ := fun n ↦ (hGY_lp n).toLp _
  have hsq_eq : ∀ {A B : Lp StripL2 2 μ} {f : ℝ → ℝ}, (∀ᵐ τ ∂μ, f τ = ‖A τ‖ ^ 2 + ‖B τ‖ ^ 2) →
      ∫ τ in (0 : ℝ)..T, f τ = ‖A‖ ^ 2 + ‖B‖ ^ 2 := fun h ↦ by
    rw [lp_norm_sq_eq, lp_norm_sq_eq, ← integral_add (Lp.memLp _).norm.integrable_sq
      (Lp.memLp _).norm.integrable_sq, intervalIntegral.integral_of_le hT]
    exact integral_congr_ae h
  have hG_sub : ∀ {u : ℝ → StripL2} {GX' GY' : Lp StripL2 2 μ},
      (∀ᵐ τ ∂μ, MemStripH1 (u τ) ∧ stripPartialX (u τ) = GX' τ ∧ stripPartialY (u τ) = GY' τ) →
      ∀ n : ℕ, ‖GX' - GXₙ n‖ ^ 2 + ‖GY' - GYₙ n‖ ^ 2 =
        ∫ τ in (0 : ℝ)..T, stripGradNormSq (u τ - ωₙ n τ) := fun {u GX' GY'} hu_h1 n ↦
    (hsq_eq (by
      filter_upwards [Lp.coeFn_sub GX' (GXₙ n), (hGX_lp n).coeFn_toLp, Lp.coeFn_sub GY' (GYₙ n),
        (hGY_lp n).coeFn_toLp, hu_h1, hω_h1n n] with τ hx hxn hy hyn hus hnh1
      dsimp only [GXₙ, GYₙ] at hx hy ⊢
      rw [hx, Pi.sub_apply, hxn, hy, Pi.sub_apply, hyn, ← hus.2.1, ← hus.2.2, stripGradNormSq_def,
        stripPartialX_sub (memStripH1x_of_memStripH1 hus.1) (memStripH1x_of_memStripH1 hnh1),
        stripPartialY_sub hus.1 hnh1])).symm
  have hG_diff : ∀ n, ‖GXₙ (n + 1) - GXₙ n‖ ^ 2 + ‖GYₙ (n + 1) - GYₙ n‖ ^ 2 =
      ∫ τ in (0 : ℝ)..T, stripGradNormSq (ωₙ (n + 1) τ - ωₙ n τ) := fun n ↦ hG_sub
    ((hω_h1n (n + 1)).mp ((hGX_lp (n + 1)).coeFn_toLp.mp ((hGY_lp (n + 1)).coeFn_toLp.mono
      fun _ hy hx h1 ↦ ⟨h1, hx.symm, hy.symm⟩))) n
  have h_cau : ∀ {G : ℕ → Lp StripL2 2 μ}, (∀ n, ‖G (n + 1) - G n‖ ^ 2 ≤
      ∫ τ in (0 : ℝ)..T, stripGradNormSq (ωₙ (n + 1) τ - ωₙ n τ)) → CauchySeq G := fun hG ↦
    cauchySeq_of_le_geometric (1 / 2) (ν ^ (-(1 : ℝ) / 2) * C₀) (by norm_num) fun n ↦ by
      rw [dist_eq_norm, norm_sub_rev]
      exact (Real.le_sqrt_of_sq_le (hG n)).trans ((sqrt_grad_le_picardDiffEnergy hν hT
        (v := fun τ ↦ ωₙ (n + 1) τ - ωₙ n τ) ((hωc (n + 1)).sub (hωc n))).trans
        ((mul_le_mul_of_nonneg_left (he_bd n) (Real.rpow_nonneg hν.le _)).trans_eq (by ring)))
  let GX := limUnder atTop GXₙ; let GY := limUnder atTop GYₙ
  have hGX_t := (h_cau fun n ↦ (le_add_of_nonneg_right (sq_nonneg _)).trans_eq
    (hG_diff n)).tendsto_limUnder
  have hGY_t := (h_cau fun n ↦ (le_add_of_nonneg_left (sq_nonneg _)).trans_eq
    (hG_diff n)).tendsto_limUnder
  obtain ⟨ns₁, hns₁, hae₁⟩ := (tendstoInMeasure_of_tendsto_Lp hGX_t).exists_seq_tendsto_ae
  obtain ⟨ns₂, hns₂, hae₂⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hGY_t.comp hns₁.tendsto_atTop)).exists_seq_tendsto_ae
  have hω_sub_h1 : ∀ᵐ τ ∂μ, MemStripH1 (ω τ) ∧ stripPartialX (ω τ) = GX τ ∧
      stripPartialY (ω τ) = GY τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_all_iff.mpr fun k ↦ hω_h1n (ns₁ (ns₂ k)),
      ae_all_iff.mpr fun k ↦ (hGX_lp (ns₁ (ns₂ k))).coeFn_toLp,
      ae_all_iff.mpr fun k ↦ (hGY_lp (ns₁ (ns₂ k))).coeFn_toLp, hae₁, hae₂]
      with τ hτ hh1 hcx hcy hx hy
    exact memStripH1_of_tendsto hh1 ((hω_lim τ ⟨hτ.1.le, hτ.2⟩).comp
      (hns₁.tendsto_atTop.comp hns₂.tendsto_atTop))
      ((hx.comp hns₂.tendsto_atTop).congr fun k ↦ hcx k) (hy.congr fun k ↦ hcy k)
  have hg_int : IntegrableOn (fun τ ↦ stripGradNormSq (ω τ)) (Set.Ioc 0 T) volume :=
    (((Lp.memLp GX).norm.integrable_sq).add ((Lp.memLp GY).norm.integrable_sq)).congr
      (hω_sub_h1.mono fun τ h ↦ by dsimp only [Pi.add_apply]; rw [stripGradNormSq_def, h.2.1,
        h.2.2])
  have hg_bd : Real.sqrt (∫ τ in (0 : ℝ)..T, stripGradNormSq (ω τ)) ≤ R_H := by
    have hnorm_sq : ∫ τ in (0 : ℝ)..T, stripGradNormSq (ω τ) = ‖GX‖ ^ 2 + ‖GY‖ ^ 2 := hsq_eq
      (hω_sub_h1.mono fun τ h ↦ by rw [stripGradNormSq_def, h.2.1, h.2.2])
    exact Real.sqrt_le_iff.mpr ⟨hRH, hnorm_sq ▸ le_of_tendsto ((hGX_t.norm.pow 2).add
      (hGY_t.norm.pow 2)) (.of_forall fun n ↦
        (hsq_eq (A := GXₙ n) (B := GYₙ n) (f := fun τ ↦ stripGradNormSq (ωₙ n τ))
          ((hGX_lp n).coeFn_toLp.mp ((hGY_lp n).coeFn_toLp.mono fun _ hy hx ↦ by
            rw [stripGradNormSq_def, hx, hy]))) ▸ (Real.sqrt_le_iff.mp (hgb_n n)).2)⟩
  have hE_t : Tendsto (fun n ↦ picardDiffEnergy ν T (fun τ ↦ ω τ - ωₙ n τ)) atTop (𝓝 0) := by
    have hsup := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 : ℝ) / 2 < 1)).const_mul (2 * C₀))
      (fun n ↦ supIcc_nonneg hT (v := fun τ ↦ ω τ - ωₙ n τ) (hω_cont.sub (hωc n)))
      (fun n ↦ supIcc_le (by positivity) (hω_tail n))
    have hgrad : Tendsto (fun n ↦ Real.sqrt (ν * ∫ τ in (0 : ℝ)..T, stripGradNormSq (ω τ - ωₙ n τ)))
        atTop (𝓝 0) := by
      simp_rw [← hG_sub hω_sub_h1]
      simpa [GX, GY] using ((((tendsto_const_nhds (x := GX) |>.sub hGX_t).norm.pow 2).add
        ((tendsto_const_nhds (x := GY) |>.sub hGY_t).norm.pow 2)).const_mul ν).sqrt
    simpa only [picardDiffEnergy_def, add_zero] using hsup.add hgrad
  exact ⟨hω_sub_h1.mono fun _ h ↦ h.1, hg_int, fun t ht ↦
    le_of_tendsto (hω_lim t ht).norm (.of_forall fun n ↦ hωb_n n t ht), hg_bd, hE_t⟩

/-- Local existence of `IsLocalPoiseuilleSolution` on $[0, T]$ up to `localStepBound`. -/
theorem exists_local_poiseuille_solution {ν : ℝ} (hν : 0 < ν) {M_ω M_u : ℝ} (hMω : 0 ≤ M_ω)
    (hMu : 0 ≤ M_u) {ω₀ u_s₀ : StripL2} (hω₀ : ‖ω₀‖ ≤ M_ω) (hu₀ : ‖u_s₀‖ ≤ M_u)
    (hu₀_nz : projNonzeroL2 u_s₀ = 0) (hu₀_h1 : MemStripH1 u_s₀)
    (hdy₀ : stripPartialY u_s₀ = -projZeroL2 ω₀) {T : ℝ} (hT0 : 0 < T)
    (hT_bd : T ≤ localStepBound ν M_ω M_u) :
    ∃ ω u_s : ℝ → StripL2, IsLocalPoiseuilleSolution ν hν T ω₀ u_s₀ ω u_s := by
  have hT := hT0.le; let R_ω := 2 * M_ω + 1; let R_H := ν ^ (-(1 : ℝ) / 2) * R_ω
  let R_u := M_u + 1; let μ := volume.restrict (Set.Ioc 0 T)
  have hRω : 0 ≤ R_ω := (by linarith); have hRu : 0 ≤ R_u := (by linarith)
  have hRH : 0 ≤ R_H := mul_nonneg (Real.rpow_nonneg hν.le _) hRω
  let ωₙ := fun n ↦ (picardPair ν hν ω₀ u_s₀ n).1
  let uₙ := fun n ↦ (picardPair ν hν ω₀ u_s₀ n).2
  have hInv := picardPair_invariant hν hMω hMu hω₀ hu₀ hu₀_h1 hdy₀ hT hT_bd
  have he_bd := picardPair_contraction hν hMω hMu hω₀ hu₀ hu₀_h1 hdy₀ hT hT_bd
  let e : ℕ → ℝ := fun n ↦ picardDiffEnergy ν T (fun τ ↦ ωₙ (n + 1) τ - ωₙ n τ)
  let C₀ := max (e 0) (2 * e 1)
  have hC₀ : 0 ≤ C₀ := (by
    dsimp only [e]; rw [picardDiffEnergy_def]
    exact add_nonneg (supIcc_nonneg hT ((hInv 1).1.sub (hInv 0).1))
      (Real.sqrt_nonneg _) : 0 ≤ e 0).trans (le_max_left _ _)
  let ω : ℝ → StripL2 := fun t ↦ limUnder atTop (fun n ↦ ωₙ n t)
  obtain ⟨hω_lim, hω_tail, hω_cont⟩ :=
    abstract_vorticity_unif_limit hC₀ ωₙ (fun n ↦ (hInv n).1) he_bd
  obtain ⟨hω_h1, hg_int, hω_bd, hg_bd, hE_t⟩ := abstract_grad_limit hν hT hRH hC₀ ωₙ ω
    (fun n ↦ (hInv n).1) (fun n ↦ (hInv n).2.2.2.1) (fun n ↦ (hInv n).2.2.2.2.1)
    (fun n ↦ (hInv n).2.2.2.2.2.1) (fun n ↦ (hInv n).2.2.2.2.2.2.1) he_bd hω_lim hω_tail hω_cont
  have hω_bd_ae := ae_bd_Ioc hω_bd
  obtain ⟨hR_lp, _⟩ := memLp_reynoldsStress_and_integral_sq_le hT hRω hRH (aemeas_of_cont hω_cont)
    hω_h1 hg_int hω_bd_ae hg_bd
  have hR_all : ∀ n, MemLp (fun τ ↦ stripReynoldsStress (ωₙ n τ)) 2 μ := fun n ↦
    (memLp_reynoldsStress_and_integral_sq_le hT hRω hRH (aemeas_of_cont (hInv n).1)
      (hInv n).2.2.2.1 (hInv n).2.2.2.2.1 (ae_bd_Ioc (hInv n).2.2.2.2.2.1)
      (hInv n).2.2.2.2.2.2.1).1
  let u_s : ℝ → StripL2 := fun t ↦ shearVelDuhamel ν hν u_s₀ (fun τ ↦ stripReynoldsStress (ω τ)) t
  have hu_cont := continuousOn_shearVelDuhamel_Icc ν hν u_s₀ hT ((stripModeCLM 0).comp_memLp' hR_lp)
  have hu_unif : ∀ n, ∀ t ∈ Set.Icc 0 T, ‖u_s t - uₙ (n + 1) t‖ ≤
      (2 * ν) ^ (-(1 : ℝ) / 2) * reynoldsDiffCoeff ν R_ω R_H * T ^ ((3 : ℝ) / 8) *
        picardDiffEnergy ν T (fun τ ↦ ω τ - ωₙ n τ) := fun n t ht ↦
    norm_shearVelDuhamel_reynolds_sub_le hν hT hRω hRH u_s₀ hω_cont (hInv n).1 hω_h1
      (hInv n).2.2.2.1 hg_int (hInv n).2.2.2.2.1 hω_bd (hInv n).2.2.2.2.2.1
      (hInv n).2.2.2.2.2.2.1 hR_lp (hR_all n) ht
  have hu_lim : ∀ t ∈ Set.Icc 0 T, Tendsto (fun n ↦ uₙ (n + 1) t) atTop (𝓝 (u_s t)) := fun t ht ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hg_lim : Tendsto (fun n ↦ (2 * ν) ^ (-(1 : ℝ) / 2) * reynoldsDiffCoeff ν R_ω R_H *
        T ^ ((3 : ℝ) / 8) * picardDiffEnergy ν T (fun τ ↦ ω τ - ωₙ n τ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hE_t.const_mul
        ((2 * ν) ^ (-(1 : ℝ) / 2) * reynoldsDiffCoeff ν R_ω R_H * T ^ ((3 : ℝ) / 8))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg_lim
      (fun _ ↦ norm_nonneg _) (fun n ↦ by rw [norm_sub_rev]; exact hu_unif n t ht)
  have hu_reg : ∀ t ∈ Set.Icc 0 T,
      projNonzeroL2 (u_s t) = 0 ∧ MemStripH1 (u_s t) ∧ stripPartialY (u_s t) = -projZeroL2 (ω t) :=
    fun t ht ↦ by
      have hm := memStripH1_of_tendsto (fun n ↦ ((hInv (n + 1)).2.2.1 t ht).2.1) (hu_lim t ht)
        (tendsto_const_nhds.congr fun n ↦ (by rw [← stripPartialX_projNonzeroL2,
          ((hInv (n + 1)).2.2.1 t ht).1, stripPartialX_zero] :
          stripPartialX (uₙ (n + 1) t) = 0).symm)
        ((projZeroL2.continuous.tendsto _ |>.comp (hω_lim t ht |>.comp
          (tendsto_add_atTop_nat 1))).neg.congr fun n ↦ ((hInv (n + 1)).2.2.1 t ht).2.2.symm)
      exact ⟨projNonzeroL2_shearVelDuhamel ν hν u_s₀ _ t, hm.1, hm.2.2⟩
  have hu_h1_ae := ae_u_bounds hu_reg (fun t ht ↦ le_of_tendsto (hu_lim t ht).norm
    (.of_forall fun n ↦ (hInv (n + 1)).2.2.2.2.2.2.2 t ht)) hω_bd
  let F : ℝ → StripL2 := fun τ ↦ stripTotalNonlinearForcing (u_s τ) (ω τ)
  let Fₙ : ℕ → ℝ → StripL2 := fun n τ ↦ stripTotalNonlinearForcing (uₙ n τ) (ωₙ n τ)
  obtain ⟨hF_i, _⟩ := integrableOn_stripTotalNonlinearForcing_and_integral_le hT hRω hRH hRu
    (aemeas_of_cont hω_cont) (aemeas_of_cont hu_cont) hω_h1 hu_h1_ae hg_int hω_bd_ae hg_bd
  have hF_all : ∀ n, IntegrableOn (Fₙ n) (Set.Ioc 0 T) volume := fun n ↦
    (integrableOn_stripTotalNonlinearForcing_and_integral_le hT hRω hRH hRu (aemeas_of_cont
      (hInv n).1) (aemeas_of_cont (hInv n).2.1) (hInv n).2.2.2.1 (ae_u_bounds (hInv n).2.2.1
      (hInv n).2.2.2.2.2.2.2 (hInv n).2.2.2.2.2.1) (hInv n).2.2.2.2.1 (ae_bd_Ioc
      (hInv n).2.2.2.2.2.1) (hInv n).2.2.2.2.2.2.1).1
  have hF_conv : Tendsto (fun m ↦ ∫ τ in (0 : ℝ)..T, ‖F τ - Fₙ (m + 1) τ‖) atTop (𝓝 0) := by
    have hE1 := hE_t.comp (tendsto_add_atTop_nat 1)
    have hF_rhs : Tendsto (fun m ↦ contractionCoeff ν R_ω R_H R_u *
        (T ^ ((11 : ℝ) / 16) * ((picardDiffEnergy ν T (fun τ ↦ ω τ - ωₙ m τ) +
          picardDiffEnergy ν T (fun τ ↦ ω τ - ωₙ (m + 1) τ)) / 2) +
          (T ^ ((3 : ℝ) / 8) + T ^ ((1 : ℝ) / 2)) *
            picardDiffEnergy ν T (fun τ ↦ ω τ - ωₙ (m + 1) τ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, add_zero, zero_div, mul_zero] using
        ((((hE_t.add hE1).div_const 2).const_mul (T ^ ((11 : ℝ) / 16))).add
          (hE1.const_mul (T ^ ((3 : ℝ) / 8) + T ^ ((1 : ℝ) / 2)))).const_mul
          (contractionCoeff ν R_ω R_H R_u)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hF_rhs
      (fun _ ↦ intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _) fun m ↦ ?_
    obtain ⟨hωc1, huc1, huh1, hωh1, hg1, hωb1, hgb1, hub1⟩ := hInv (m + 1)
    exact (forcing_sub_integral_le hν hT hRω hRH hRu (by
      rw [picardDiffEnergy_def]
      exact add_nonneg (supIcc_nonneg hT (hω_cont.sub (hInv m).1)) (Real.sqrt_nonneg _))
      hω_cont hωc1 (aemeas_of_cont hu_cont)
      (aemeas_of_cont huc1) hω_h1 hωh1 (hu_h1_ae.mono fun _ h ↦ ⟨h.1, h.2.1⟩)
      (ae_u_bounds huh1 hub1 hωb1) hg_int hg1 hωb1 hg_bd hgb1 ((ae_restrict_mem
      measurableSet_Ioc).mono fun τ hτ ↦ hu_unif m τ ⟨hτ.1.le, hτ.2⟩)
      (ae_norm_stripPartialY_sub_le hω_cont hωc1 hu_reg huh1)).2
  have hω_duh : ∀ t ∈ Set.Icc 0 T, ω t = duhamelMild ν hν ω₀ F t := fun t ht ↦ by
    let w₀ := duhamelMild ν hν ω₀ F t
    refine tendsto_nhds_unique ((hω_lim t ht).comp (tendsto_add_atTop_nat 2))
      (tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds hF_conv (fun _ ↦ norm_nonneg _) fun m ↦ ?_))
    change ‖duhamelMild ν hν ω₀ (Fₙ (m + 1)) t - w₀‖ ≤ _; rw [norm_sub_rev]; dsimp only [w₀]
    rw [duhamelMild_sub_eq ν hν ω₀ ω₀ (hF_i.mono_set (Set.Ioc_subset_Ioc_right ht.2))
      ((hF_all (m + 1)).mono_set (Set.Ioc_subset_Ioc_right ht.2))]
    refine (norm_duhamelMild_le ν hν (ω₀ - ω₀)
      ((hF_i.sub (hF_all (m + 1))).mono_set (Set.Ioc_subset_Ioc_right ht.2))).trans ?_
    rw [sub_self, norm_zero, zero_add, intervalIntegral.integral_of_le hT]
    exact setIntegral_mono_set (hF_i.sub (hF_all (m + 1))).norm
      (.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ h ↦ Set.Ioc_subset_Ioc_right
      ht.2 h)
  refine ⟨ω, u_s, (isLocalPoiseuilleSolution_iff _ _ _ _ _ _ _).mpr
    ⟨?_, ?_, hω_cont, hu_cont, hu_reg, hF_i, hR_lp, hω_duh, fun _ _ ↦ rfl, ?_, ?_⟩⟩
  · rw [hω_duh 0 ⟨le_rfl, hT⟩, duhamelMild_zero]
  · have h0 : projZeroL2 u_s₀ = u_s₀ := by
      rw [← add_zero (projZeroL2 u_s₀), ← hu₀_nz, projZeroL2_add_projNonzeroL2]
    change shearVelDuhamel ν hν u_s₀ _ 0 = u_s₀; rw [shearVelDuhamel_zero, h0]
  · intro s t hs hst htT
    have hst_sub : Set.Ioc s t ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc hs htT
    have hen := duhamelMild_energy_le_of_inner_nonpos ν hν ω₀ hs hst
      (hF_i.mono_set (Set.Ioc_subset_Ioc_right htT)) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae_restrict_of_subset hst_sub hω_h1] with τ hτ h1
        have hτT : τ ∈ Set.Icc 0 T := ⟨hs.trans hτ.1.le, hτ.2.trans htT⟩
        rw [← hω_duh τ hτT, inner_stripTotalNonlinearForcing_self (hu_reg τ hτT).1
          (eLpNorm_top_ne_top_of_projNonzeroL2_eq_zero (hu_reg τ hτT).1 (hu_reg τ hτT).2.1) h1
          (vel_ne_top h1)])
    have heq_int : ∫ τ in s..t, stripGradNormSq (duhamelMild ν hν ω₀ F τ) =
        ∫ τ in s..t, stripGradNormSq (ω τ) := intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [Set.uIcc_of_le hst] at hτ; rw [← hω_duh τ ⟨hs.trans hτ.1, hτ.2.trans htT⟩]
    rw [heq_int, ← hω_duh t ⟨hs.trans hst, htT⟩, ← hω_duh s ⟨hs, hst.trans htT⟩] at hen
    exact ⟨hg_int.mono_set hst_sub, hen⟩
  · intro t ht
    have hRt := hR_lp.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl)
    have hrb := integrableOn_reynoldsBound_sq ht.1 hRω hRH (aemeas_of_cont (hω_cont.mono
      (Set.Icc_subset_Icc_right ht.2))) (ae_restrict_of_ae_restrict_of_subset
      (Set.Ioc_subset_Ioc_right ht.2) hω_h1) (hg_int.mono_set (Set.Ioc_subset_Ioc_right ht.2))
      (ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right ht.2) hω_bd_ae)
      (Real.sqrt_le_iff.mpr ⟨hRH, by
        have h1 := (Real.sqrt_le_iff.mp hg_bd).2
        rw [intervalIntegral.integral_of_le hT] at h1; rw [intervalIntegral.integral_of_le ht.1]
        exact (setIntegral_mono_set hg_int (.of_forall fun _ ↦ stripGradNormSq_nonneg _)
          (Eventually.of_forall fun _ h ↦ Set.Ioc_subset_Ioc_right ht.2 h)).trans h1⟩)
    have hint_le : ∫ τ in (0 : ℝ)..t, ‖stripReynoldsStress (ω τ)‖ ^ 2 ≤
        ∫ τ in (0 : ℝ)..t, (stripPairLinfty (stripVelNonzeroX (ω τ))
          (stripVelNonzeroY (ω τ))).toReal ^ 2 * ‖projNonzeroL2 (ω τ)‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      refine integral_mono_ae hRt.norm.integrable_sq hrb ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right ht.2) hω_h1]
        with τ h1
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_stripReynoldsStress_le (vel_ne_top h1)) 2
    exact (norm_shearVelDuhamel_sq_le_of_memLp ν hν u_s₀ ht.1 hRt).trans (add_le_add
      (pow_le_pow_left₀ (norm_nonneg _) (norm_projZeroL2_apply_le _) 2)
      (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (by positivity : 0 ≤ 2 * ν))))

/-! ### 6. A Priori Shear Norm Bound and Local Uniqueness -/

/-- Universal numerical constant $2^{-5/4} C_{\mathrm{BS}}^2$ for the local Reynolds shear bound. -/
def reynoldsShearConst : ℝ := 2 ^ (-(5 : ℝ) / 4) * biotSavartLinftyConst ^ 2

/-- Definitional formula for `reynoldsShearConst`. -/
lemma reynoldsShearConst_def :
    reynoldsShearConst = 2 ^ (-(5 : ℝ) / 4) * biotSavartLinftyConst ^ 2 := by rfl

/-- Positivity of `reynoldsShearConst`. -/
theorem reynoldsShearConst_pos : 0 < reynoldsShearConst :=
  mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (sq_pos_of_pos biotSavartLinftyConst_pos)

/-- A priori $L^2$ vorticity contraction and shear Reynolds growth bound on $[0, T]$. -/
theorem apriori_shear_norm_le_of_local {ν : ℝ} {hν : 0 < ν} {T : ℝ} {ω₀ u_s₀ : StripL2}
    {ω u_s : ℝ → StripL2} (hsol : IsLocalPoiseuilleSolution ν hν T ω₀ u_s₀ ω u_s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : ‖ω t‖ ≤ ‖ω₀‖ ∧ ‖u_s t‖ ^ 2 ≤ ‖u_s₀‖ ^ 2 +
      reynoldsShearConst * ν ^ (-(5 : ℝ) / 4) * ‖ω₀‖ ^ 4 * T ^ ((3 : ℝ) / 4) := by
  refine ⟨(hsol.norm_le ht).1, ?_⟩
  let R_H := (2 * ν) ^ (-(1 : ℝ) / 2) * ‖ω₀‖; have hst := hsol.mono ht.2
  have hsol' := (isLocalPoiseuilleSolution_iff _ _ _ _ _ _ _).mp hsol
  have hst' := (isLocalPoiseuilleSolution_iff _ _ _ _ _ _ _).mp hst
  have hω_h1 := hst.ae_memStripH1 ht.1; have hω_bd := ae_bd_Ioc fun _ hτ ↦ (hst.norm_le hτ).1
  have hg_int := (hsol'.2.2.2.2.2.2.2.2.2.1 0 t le_rfl ht.1 ht.2).1
  have hRH : 0 ≤ R_H := mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _)
  have hg_bd : Real.sqrt (∫ τ in (0 : ℝ)..t, stripGradNormSq (ω τ)) ≤ R_H :=
    Real.sqrt_le_iff.mpr ⟨hRH, (hsol.norm_le ht).2.trans_eq
      (by dsimp only [R_H]; rw [mul_pow, rpow_neg_half_sq (by positivity)])⟩
  have hrb := integrableOn_reynoldsBound_sq ht.1 (norm_nonneg _) hRH (aemeas_of_cont hst'.2.2.1)
    hω_h1 hg_int hω_bd hg_bd
  obtain ⟨h14, h14_l⟩ := integral_rpow_grad_le_of_sqrt_le (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num) ht.1 hRH (fun τ ↦ stripGradNormSq_nonneg (ω τ)) hg_int hg_bd
  have hmono := intervalIntegral_mono_const_mul ht.1 hrb h14
    (hω_h1.mp (hω_bd.mono fun _ hbd h1 ↦ reynoldsBound_pt (norm_nonneg _) h1 hbd))
  have hle := hmono.trans (mul_le_mul_of_nonneg_left (h14_l.trans (by
    norm_num; exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.1 ht.2 (by norm_num))
      (Real.rpow_nonneg hRH _))) (by positivity))
  refine (hsol'.2.2.2.2.2.2.2.2.2.2 t ht).trans (add_le_add le_rfl
    ((mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (2 * ν)⁻¹)).trans_eq ?_))
  rw [show R_H ^ ((1 : ℝ) / 2) = 2 ^ (-(1 : ℝ) / 4) * ν ^ (-(1 : ℝ) / 4) * ‖ω₀‖ ^ ((1 : ℝ) / 2)
    by dsimp only [R_H]; rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (norm_nonneg _),
      ← Real.rpow_mul (by positivity), Real.mul_rpow zero_le_two hν.le]; norm_num]
  have hpw : ∀ {x : ℝ} (hx : 0 < x), x⁻¹ * x ^ (-(1 : ℝ) / 4) = x ^ (-(5 : ℝ) / 4) := fun hx ↦ by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hx]; norm_num
  have hω4 : ‖ω₀‖ ^ ((7 : ℝ) / 2) * ‖ω₀‖ ^ ((1 : ℝ) / 2) = ‖ω₀‖ ^ 4 := by
    rw [← Real.rpow_add' (norm_nonneg _) (by norm_num)]; norm_num
  rw [mul_inv_rev, reynoldsShearConst, ← hpw zero_lt_two, ← hpw hν, ← hω4]; ring

private lemma ae_shift_Ioc {a τ₀ T : ℝ} (ha : 0 ≤ a) (hb : a + τ₀ ≤ T) {p : ℝ → Prop}
    (hp : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), p τ) :
    ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 τ₀), p (a + τ) :=
  (ae_restrict_iff' measurableSet_Ioc).mpr (((measurePreserving_add_left (volume : Measure ℝ)
    a).quasiMeasurePreserving.ae ((ae_restrict_iff' measurableSet_Ioc).mp hp)).mono fun _ h hτ ↦
    h ⟨by linarith [ha, hτ.1], by linarith [hτ.2, hb]⟩)

private lemma integrableOn_shift_Ioc {E : Type*} [NormedAddCommGroup E] {a τ₀ : ℝ}
    (hτ₀ : 0 ≤ τ₀) {f : ℝ → E} (hf : IntegrableOn f (Set.Ioc a (a + τ₀)) volume) :
    IntegrableOn (fun τ ↦ f (a + τ)) (Set.Ioc 0 τ₀) volume := by
  have h1 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : a ≤ a + τ₀)).mpr
    hf).comp_add_left a
  rw [sub_self,
    add_sub_cancel_left] at h1; exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ₀).mp h1

/-- Local uniqueness for `IsLocalPoiseuilleSolution` on $[0, T]$. -/
theorem eqOn_of_isLocalPoiseuilleSolution {ν : ℝ} {hν : 0 < ν} {T : ℝ} {ω₀ u_s₀ : StripL2}
    {ω₁ u₁ ω₂ u₂ : ℝ → StripL2} (h₁ : IsLocalPoiseuilleSolution ν hν T ω₀ u_s₀ ω₁ u₁)
    (h₂ : IsLocalPoiseuilleSolution ν hν T ω₀ u_s₀ ω₂ u₂) :
    Set.EqOn ω₁ ω₂ (Set.Icc 0 T) ∧ Set.EqOn u₁ u₂ (Set.Icc 0 T) := by
  by_cases hT : 0 ≤ T
  · have h₁' := (isLocalPoiseuilleSolution_iff _ _ _ _ _ _ _).mp h₁
    have h₂' := (isLocalPoiseuilleSolution_iff _ _ _ _ _ _ _).mp h₂
    obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn h₂'.2.2.2.1
    let R_ω := ‖ω₀‖; let R_H := (2 * ν) ^ (-(1 : ℝ) / 2) * R_ω; let R_u := max 0 C₂
    have hRω : 0 ≤ R_ω := norm_nonneg _; have hRu : 0 ≤ R_u := le_max_left _ _
    have hRH : 0 ≤ R_H := mul_nonneg (Real.rpow_nonneg (by positivity) _) hRω
    let δ := contractionStepBound ν R_ω R_H R_u
    have hδ : 0 < δ := contractionStepBound_pos hν hRω hRH R_u
    have hstep : ∀ a ∈ Set.Icc 0 T, Set.EqOn ω₁ ω₂ (Set.Icc 0 a) → Set.EqOn u₁ u₂ (Set.Icc 0 a) →
        Set.EqOn ω₁ ω₂ (Set.Icc 0 (min (a + δ) T)) ∧
          Set.EqOn u₁ u₂ (Set.Icc 0 (min (a + δ) T)) := by
      intro a ha heqω hequ
      let τ₀ := min (a + δ) T - a; let μ := volume.restrict (Set.Ioc 0 τ₀)
      have hτ₀ : 0 ≤ τ₀ := sub_nonneg.mpr (le_min (by linarith [hδ]) ha.2)
      have hτ₀_bd : τ₀ ≤ δ := sub_le_iff_le_add'.mpr (min_le_left _ _)
      have hab : a + τ₀ ≤ T := (add_sub_cancel a _).symm ▸ min_le_right _ _
      let ω₁' := fun τ ↦ ω₁ (a + τ); let ω₂' := fun τ ↦ ω₂ (a + τ)
      let u₁' := fun τ ↦ u₁ (a + τ); let u₂' := fun τ ↦ u₂ (a + τ)
      let dR := fun s ↦ stripReynoldsStress (ω₁ s) - stripReynoldsStress (ω₂ s)
      let dR' := fun s ↦ stripReynoldsStress (ω₁' s) - stripReynoldsStress (ω₂' s)
      have hωa : ω₂ a = ω₁ a := (heqω ⟨ha.1, le_rfl⟩).symm
      have hmap : Set.MapsTo (fun τ ↦ a + τ) (Set.Icc 0 τ₀) (Set.Icc 0 T) :=
        fun _ hτ ↦ ⟨by linarith [ha.1, hτ.1], by linarith [hτ.2, hab]⟩
      let hc : ∀ {f : ℝ → StripL2}, ContinuousOn f (Set.Icc 0 T) →
          ContinuousOn (fun τ ↦ f (a + τ)) (Set.Icc 0 τ₀) := fun hf ↦
        hf.comp (continuous_const.add continuous_id).continuousOn hmap
      have hω₁_c := hc h₁'.2.2.1; have hω₂_c := hc h₂'.2.2.1
      have hu₁_c := hc h₁'.2.2.2.1; have hu₂_c := hc h₂'.2.2.2.1
      have hω₁_h1 := ae_shift_Ioc ha.1 hab (h₁.ae_memStripH1 hT)
      have hω₂_h1 := ae_shift_Ioc ha.1 hab (h₂.ae_memStripH1 hT)
      let hu₁_reg : ∀ τ ∈ Set.Icc 0 τ₀, projNonzeroL2 (u₁' τ) = 0 ∧ MemStripH1 (u₁' τ) ∧
          stripPartialY (u₁' τ) = -projZeroL2 (ω₁' τ) := fun _ hτ ↦ h₁'.2.2.2.2.1 _ (hmap hτ)
      let hu₂_reg : ∀ τ ∈ Set.Icc 0 τ₀, projNonzeroL2 (u₂' τ) = 0 ∧ MemStripH1 (u₂' τ) ∧
          stripPartialY (u₂' τ) = -projZeroL2 (ω₂' τ) := fun _ hτ ↦ h₂'.2.2.2.2.1 _ (hmap hτ)
      have hg₁ := integrableOn_shift_Ioc hτ₀
        (h₁'.2.2.2.2.2.2.2.2.2.1 a (a + τ₀) ha.1 (by linarith) hab).1
      have hg₂ := integrableOn_shift_Ioc hτ₀
        (h₂'.2.2.2.2.2.2.2.2.2.1 a (a + τ₀) ha.1 (by linarith) hab).1
      have hg_sq_le : ∀ {ωᵢ uᵢ : ℝ → StripL2}, IsLocalPoiseuilleSolution ν hν T ω₀ u_s₀ ωᵢ uᵢ →
          Real.sqrt (∫ τ in (0 : ℝ)..τ₀, stripGradNormSq (ωᵢ (a + τ))) ≤ R_H := fun {ωᵢ} _ hi ↦ by
        have hi' := (isLocalPoiseuilleSolution_iff _ _ _ _ _ _ _).mp hi
        have hen := (hi'.2.2.2.2.2.2.2.2.2.1 a (a + τ₀) ha.1 (by linarith) hab).2
        have hwa := (hi.norm_le ha).1
        rw [intervalIntegral.integral_comp_add_left (fun s ↦ stripGradNormSq (ωᵢ s)) a, add_zero]
        exact Real.sqrt_le_iff.mpr ⟨hRH, (by dsimp only [R_H]; rw [mul_pow,
          rpow_neg_half_sq (by positivity)] : R_H ^ 2 = (2 * ν)⁻¹ * R_ω ^ 2) ▸
          (le_inv_mul_iff₀ (by positivity : 0 < 2 * ν)).mpr
            (by nlinarith [sq_nonneg ‖ωᵢ (a + τ₀)‖, pow_le_pow_left₀ (norm_nonneg _) hwa 2])⟩
      have hu_sq_bd : ∀ τ ∈ Set.Icc 0 τ₀, ‖u₁' τ - u₂' τ‖ ^ 2 ≤
          (2 * ν)⁻¹ * ∫ s in (0 : ℝ)..τ, ‖dR' s‖ ^ 2 := fun τ hτ ↦ by
        have haτ : a + τ ∈ Set.Icc 0 T := hmap hτ
        have hR₁ := h₁'.2.2.2.2.2.2.1.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right
          haτ.2) le_rfl)
        have hR₂ := h₂'.2.2.2.2.2.2.1.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right
          haτ.2) le_rfl)
        have hsub : u₁' τ - u₂' τ = shearVelDuhamel ν hν 0 dR (a + τ) := by
          dsimp only [u₁', u₂', dR]; rw [h₁'.2.2.2.2.2.2.2.2.1 _ haτ, h₂'.2.2.2.2.2.2.2.2.1 _ haτ,
            shearVelDuhamel_sub ν hν u_s₀ u_s₀ ((stripModeCLM 0).comp_memLp' hR₁)
              ((stripModeCLM 0).comp_memLp' hR₂), sub_self]; rfl
        have hsq := norm_shearVelDuhamel_sq_le_of_memLp ν hν 0 haτ.1 (hR₁.sub hR₂)
        change ‖shearVelDuhamel ν hν 0 dR (a + τ)‖ ^ 2 ≤
          ‖projZeroL2 (0 : StripL2)‖ ^ 2 + (2 * ν)⁻¹ * ∫ s in (0 : ℝ)..(a + τ), ‖dR s‖ ^ 2 at hsq
        rw [← hsub, map_zero, norm_zero, zero_pow two_ne_zero, zero_add] at hsq
        have h0a : ∫ s in (0 : ℝ)..a, ‖dR s‖ ^ 2 = 0 := intervalIntegral.integral_zero_ae
          (.of_forall fun s hs ↦ by rw [Set.uIoc_of_le ha.1] at hs; dsimp only [dR]; rw [heqω
            ⟨hs.1.le, hs.2⟩, sub_self, norm_zero, zero_pow two_ne_zero])
        have ha1 : IntervalIntegrable (fun s ↦ ‖dR s‖ ^ 2) volume 0 a :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.1).mpr
            ((hR₁.sub hR₂).norm.integrable_sq.mono_measure
              (Measure.restrict_mono (Set.Ioc_subset_Ioc_right (by linarith [hτ.1])) le_rfl))
        have ha2 : IntervalIntegrable (fun s ↦ ‖dR s‖ ^ 2) volume a (a + τ) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [hτ.1])).mpr
            ((hR₁.sub hR₂).norm.integrable_sq.mono_measure
              (Measure.restrict_mono (Set.Ioc_subset_Ioc_left ha.1) le_rfl))
        have hcomp : ∫ s in a..(a + τ), ‖dR s‖ ^ 2 = ∫ s in (0 : ℝ)..τ, ‖dR' s‖ ^ 2 := by
          have hc := intervalIntegral.integral_comp_add_left
            (fun s ↦ ‖dR s‖ ^ 2) a (a := 0) (b := τ)
          rw [add_zero] at hc
          exact hc.symm
        refine hsq.trans_eq ?_
        rw [← intervalIntegral.integral_add_adjacent_intervals ha1 ha2, h0a, zero_add, hcomp]
      have hdu_l2 : ∀ᵐ τ ∂μ, ‖u₁' τ - u₂' τ‖ ≤
          (2 * ν) ^ (-(1 : ℝ) / 2) * Real.sqrt (∫ s in (0 : ℝ)..τ₀, ‖dR' s‖ ^ 2) :=
        (ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ by
          have hR_τ₀ := (reynoldsStress_sub_integral_sq_le hν hτ₀ hRω hRH hω₁_c hω₂_c hω₁_h1
            hω₂_h1 hg₁ hg₂ (fun _ h ↦ (h₁.norm_le (hmap h)).1) (fun _ h ↦ (h₂.norm_le (hmap h)).1)
            (hg_sq_le h₂)).1
          refine le_of_sq_le_sq (((hu_sq_bd τ ⟨hτ.1.le, hτ.2⟩).trans (mul_le_mul_of_nonneg_left
            (setIntegral_sq_mono hτ.1.le hτ.2 hR_τ₀) (by positivity))).trans_eq ?_) (by positivity)
          rw [mul_pow, rpow_neg_half_sq (by positivity),
            Real.sq_sqrt (intervalIntegral.integral_nonneg hτ₀ fun _ _ ↦ sq_nonneg _)]
      have hcon := picard_contraction_le hν hτ₀ hτ₀_bd hRω hRH hRu (ω₁ a) hω₁_c hω₂_c
        (aemeas_of_cont hu₁_c) (aemeas_of_cont hu₂_c) hω₁_h1 hω₂_h1
        ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ ⟨(hu₁_reg τ ⟨hτ.1.le, hτ.2⟩).1,
          (hu₁_reg τ ⟨hτ.1.le, hτ.2⟩).2.1⟩) ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦
          let haτ := hmap ⟨hτ.1.le, hτ.2⟩; let h := hu₂_reg τ ⟨hτ.1.le, hτ.2⟩
          ⟨h.1, h.2.1, (hC₂ _ haτ).trans (le_max_right _ _), by
            rw [h.2.2, norm_neg]
            exact (norm_projZeroL2_apply_le _).trans (h₂.norm_le haτ).1⟩) hg₁ hg₂
        (fun _ h ↦ (h₁.norm_le (hmap h)).1) (fun _ h ↦ (h₂.norm_le (hmap h)).1)
        (hg_sq_le h₁) (hg_sq_le h₂)
        (integrableOn_shift_Ioc hτ₀ (h₁'.2.2.2.2.2.1.mono_set (Set.Ioc_subset_Ioc ha.1 hab)))
        (integrableOn_shift_Ioc hτ₀ (h₂'.2.2.2.2.2.1.mono_set (Set.Ioc_subset_Ioc ha.1 hab)))
        hdu_l2 (ae_norm_stripPartialY_sub_le hω₁_c hω₂_c hu₁_reg hu₂_reg)
      let D : ℝ → StripL2 := fun τ ↦ duhamelMild ν hν (ω₁ a) (fun s ↦
        stripTotalNonlinearForcing (u₁' s) (ω₁' s)) τ -
        duhamelMild ν hν (ω₁ a) (fun s ↦ stripTotalNonlinearForcing (u₂' s) (ω₂' s)) τ
      have hω_eq : ∀ τ ∈ Set.Icc 0 τ₀, D τ = ω₁' τ - ω₂' τ := fun τ hτ ↦ by
        have haτ : a + τ ≤ T := by linarith [hτ.2, hab]
        have hf1 := duhamelMild_add ν hν ω₀ ha.1 hτ.1 (h₁'.2.2.2.2.2.1.mono_set
          (Set.Ioc_subset_Ioc_right haτ))
        have hf2 := duhamelMild_add ν hν ω₀ ha.1 hτ.1 (h₂'.2.2.2.2.2.1.mono_set
          (Set.Ioc_subset_Ioc_right haτ))
        rw [← h₁'.2.2.2.2.2.2.2.1 a ha, ← h₁'.2.2.2.2.2.2.2.1 (a + τ) ⟨by linarith [ha.1, hτ.1],
          haτ⟩] at hf1
        rw [← h₂'.2.2.2.2.2.2.2.1 a ha, ← h₂'.2.2.2.2.2.2.2.1 (a + τ) ⟨by linarith [ha.1, hτ.1],
          haτ⟩] at hf2
        dsimp only [D, u₁', ω₁', u₂', ω₂']; rw [hωa] at hf2; simp_rw [add_comm _ a] at hf1 hf2
        rw [← hf1, ← hf2]
      have hE_eq : picardDiffEnergy ν τ₀ D = picardDiffEnergy ν τ₀ (fun τ ↦ ω₁' τ - ω₂' τ) := by
        have hiSup : (⨆ t ∈ Set.Icc 0 τ₀, ‖D t‖) = ⨆ t ∈ Set.Icc 0 τ₀, ‖ω₁' t - ω₂' t‖ :=
          iSup_congr fun τ ↦ iSup_congr fun hτ ↦ congrArg norm (hω_eq τ hτ)
        have hint : (∫ τ in (0 : ℝ)..τ₀, stripGradNormSq (D τ)) =
            ∫ τ in (0 : ℝ)..τ₀, stripGradNormSq (ω₁' τ - ω₂' τ) :=
          intervalIntegral.integral_congr fun τ hτ ↦ by
            rw [Set.uIcc_of_le hτ₀] at hτ
            exact congrArg stripGradNormSq (hω_eq τ hτ)
        rw [picardDiffEnergy_def, picardDiffEnergy_def, hiSup, hint]
      rw [hE_eq] at hcon
      have hsub_c : ContinuousOn (fun τ ↦ ω₁' τ - ω₂' τ) (Set.Icc 0 τ₀) := hω₁_c.sub hω₂_c
      have hEz : picardDiffEnergy ν τ₀ (fun τ ↦ ω₁' τ - ω₂' τ) = 0 := by
        refine le_antisymm (by linarith) ?_
        rw [picardDiffEnergy_def]
        exact add_nonneg (supIcc_nonneg hτ₀ hsub_c) (Real.sqrt_nonneg _)
      have hω_sub : ∀ τ ∈ Set.Icc 0 τ₀, ω₁' τ = ω₂' τ := fun τ hτ ↦ sub_eq_zero.mp
        (norm_le_zero_iff.mp (((norm_le_supIcc hsub_c hτ).trans
          ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans_eq
            (picardDiffEnergy_def _ _ _).symm)).trans hEz.le))
      have hu_sub : ∀ τ ∈ Set.Icc 0 τ₀, u₁' τ = u₂' τ := fun τ hτ ↦ by
        have hsq := hu_sq_bd τ hτ
        rw [intervalIntegral.integral_zero_ae (.of_forall fun s hs ↦ by
          rw [Set.uIoc_of_le hτ.1] at hs; dsimp only [dR']; rw [hω_sub s ⟨hs.1.le, hs.2.trans
            hτ.2⟩, sub_self, norm_zero, zero_pow two_ne_zero]), mul_zero,
          ← zero_pow two_ne_zero] at hsq
        exact sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_sq_le_sq hsq le_rfl))
      exact ⟨fun t ht ↦ (le_or_gt t a).elim (fun h ↦ heqω ⟨ht.1, h⟩) fun _ ↦
        (show t = a + (t - a) by ring) ▸ hω_sub _ ⟨by linarith, sub_le_sub_right ht.2 a⟩,
        fun t ht ↦ (le_or_gt t a).elim (fun h ↦ hequ ⟨ht.1, h⟩) fun _ ↦
          (show t = a + (t - a) by ring) ▸ hu_sub _ ⟨by linarith, sub_le_sub_right ht.2 a⟩⟩
    have hnat : ∀ n : ℕ, Set.EqOn ω₁ ω₂ (Set.Icc 0 (min ((n : ℝ) * δ) T)) ∧
        Set.EqOn u₁ u₂ (Set.Icc 0 (min ((n : ℝ) * δ) T)) := fun n ↦ by
      induction n with
      | zero => simp only [Nat.cast_zero, zero_mul, min_eq_left hT]; exact ⟨fun t ht ↦ by
          have : t = 0 := le_antisymm ht.2 ht.1; subst this; rw [h₁'.1, h₂'.1], fun t ht ↦ by
          have : t = 0 := le_antisymm ht.2 ht.1; subst this; rw [h₁'.2.1, h₂'.2.1]⟩
      | succ k hk =>
        have hs := hstep _ ⟨le_min (mul_nonneg (Nat.cast_nonneg k) hδ.le) hT, min_le_right _ _⟩
          hk.1 hk.2
        rwa [show min (min ((k : ℝ) * δ) T + δ) T = min (((k + 1 : ℕ) : ℝ) * δ) T by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← min_add_add_right, min_assoc,
            min_eq_right (le_add_of_nonneg_right hδ.le)]] at hs
    obtain ⟨N, hN⟩ := exists_nat_ge (T / δ)
    simpa only [min_eq_right ((div_le_iff₀ hδ).mp hN)] using hnat N
  · rw [Set.Icc_eq_empty hT]; exact ⟨Set.eqOn_empty _ _, Set.eqOn_empty _ _⟩

end Papers.arxiv_2108_11602
