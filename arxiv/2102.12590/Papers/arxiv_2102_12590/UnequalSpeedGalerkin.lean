module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamilu Hassan, Salim Messaoudi, Toufic
   Arwadi, Mohammad Hindi, "Theoretical and numerical study of the decay in a viscoelastic
   Bresse System", arXiv:2102.12590, https://arxiv.org/abs/2102.12590. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_12590.Lyapunov
public import Papers.arxiv_2102_12590.SecondOrderEnergy
public import Papers.arxiv_2102_12590.WeakWellPosedness

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Galerkin Differentiated System `(P_*)` and Initial Data Bounds (`arXiv:2102.12590v1`)

This module constructs finite-mode Galerkin solutions of the time-differentiated system `(P_*)`
(`IsDiffSystemSolution`) and establishes a uniform-in-`N` initial second-order energy bound for
**Theorem 5.1** (`\label{t1s5}`, `\eqref{e5s5}`, `main.tex:930-964`):
1. `isDiffSystemSolution_singleMode` and `exists_isDiffSystemSolution_galerkin`: every finite-mode
   Galerkin truncation solves `(P_*)` on `[0, ∞)` under `(A1)` continuity alone.
2. `galerkin_initial_energyStar_le`: uniform-in-`N` upper bound on
   `E_{*,N}(0) + ‖ψ_{N,0}''‖²` from the `H² × H¹` initial data of any strong solution.
-/

public section

namespace Papers.arxiv_2102_12590

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace ENNReal Topology

/-! ### 1. Differentiated System `(P_*)` for Single Modes and Galerkin Partial Sums -/

private noncomputable def gExtU (g : ℝ → ℝ) (u : ℝ) : ℝ := g (max u 0)

private lemma continuous_gExtU {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) : Continuous (gExtU g) :=
  hg.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ 0

private lemma gExtU_of_nonneg (g : ℝ → ℝ) {u : ℝ} (hu : 0 ≤ u) : gExtU g u = g u := by
  simp [gExtU, max_eq_left hu]

private lemma dtH1_zero_u {L : ℝ} (t : ℝ) : dtH1 (fun _ : ℝ ↦ (0 : SpaceH2 L)) t = 0 := by
  rw [dtH1_def]; simp only [map_zero]
  exact congrFun (derivWithin_zero (𝕜 := ℝ) (F := SpaceH1 L) (s := Ici 0)) t

private lemma dtH1_add_u {L : ℝ} {u v : ℝ → SpaceH2 L}
    (hu : DifferentiableOn ℝ (fun τ ↦ h2ToH1L L (u τ)) (Ici 0))
    (hv : DifferentiableOn ℝ (fun τ ↦ h2ToH1L L (v τ)) (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    dtH1 (fun τ ↦ u τ + v τ) t = dtH1 u t + dtH1 v t := by
  rw [dtH1_def, dtH1_def, dtH1_def]
  have hd : HasDerivWithinAt (fun τ ↦ h2ToH1L L (u τ + v τ))
      (derivWithin (fun τ ↦ h2ToH1L L (u τ)) (Ici 0) t +
        derivWithin (fun τ ↦ h2ToH1L L (v τ)) (Ici 0) t) (Ici 0) t :=
    ((hu t ht).hasDerivWithinAt.add (hv t ht).hasDerivWithinAt).congr
      (fun _ _ ↦ by simp only [Pi.add_apply, map_add])
      (by simp only [Pi.add_apply, map_add])
  exact hd.derivWithin (uniqueDiffOn_Ici 0 t ht)

private lemma dttL2_zero_u {L : ℝ} (t : ℝ) : dttL2 (fun _ : ℝ ↦ (0 : SpaceH2 L)) t = 0 := by
  rw [dttL2_def, dtL2_def]; simp only [dtH1_zero_u, map_zero]
  exact congrFun (derivWithin_zero (𝕜 := ℝ) (F := SpaceL2 L) (s := Ici 0)) t

private lemma dttL2_add_u {L : ℝ} {u v : ℝ → SpaceH2 L}
    (hu : DifferentiableOn ℝ (fun τ ↦ h2ToH1L L (u τ)) (Ici 0))
    (hv : DifferentiableOn ℝ (fun τ ↦ h2ToH1L L (v τ)) (Ici 0))
    (hu2 : DifferentiableOn ℝ (fun τ ↦ h1ValL L (dtH1 u τ)) (Ici 0))
    (hv2 : DifferentiableOn ℝ (fun τ ↦ h1ValL L (dtH1 v τ)) (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    dttL2 (fun τ ↦ u τ + v τ) t = dttL2 u t + dttL2 v t := by
  rw [dttL2_def, dttL2_def, dttL2_def, dtL2_def, dtL2_def, dtL2_def]
  have hd : HasDerivWithinAt (fun τ ↦ h1ValL L (dtH1 (fun s ↦ u s + v s) τ))
      (derivWithin (fun τ ↦ h1ValL L (dtH1 u τ)) (Ici 0) t +
        derivWithin (fun τ ↦ h1ValL L (dtH1 v τ)) (Ici 0) t) (Ici 0) t :=
    ((hu2 t ht).hasDerivWithinAt.add (hv2 t ht).hasDerivWithinAt).congr
      (fun τ hτ ↦ by simp only [Pi.add_apply]; rw [dtH1_add_u hu hv hτ, map_add])
      (by simp only [Pi.add_apply]; rw [dtH1_add_u hu hv ht, map_add])
  exact hd.derivWithin (uniqueDiffOn_Ici 0 t ht)

private lemma hasDerivWithinAt_mode_mem_integral {P : BresseParams} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (n : ℕ) (Y₀ : ModeVec) {t : ℝ} (ht : 0 ≤ t) :
    let Y := modeState P g n Y₀
    HasDerivWithinAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, g (τ - s) * Y s 2)
      (g t * Y 0 2 + ∫ s in (0 : ℝ)..t, g (t - s) * Y s 3) (Ici 0) t := by
  dsimp only
  set Y := modeState P g n Y₀
  have hY : Continuous Y := continuous_modeState P hg n Y₀
  have hc2 : Continuous (fun s ↦ Y s 2) := (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp hY
  have hc3 : Continuous (fun s ↦ Y s 3) := (EuclideanSpace.proj (𝕜 := ℝ) 3).continuous.comp hY
  have hd2 : ∀ s ≥ 0, HasDerivWithinAt (fun τ ↦ Y τ 2) (Y s 3) (Ici 0) s := fun s hs ↦
    (hasDerivWithinAt_modeState_coord P hg n Y₀ 2 hs).congr_deriv (modeRHS_two_eq P hg n hY s)
  let y₂E : ℝ → ℝ := fun s ↦ if 0 ≤ s then Y s 2 else Y 0 2 + s * Y 0 3
  let y₃E : ℝ → ℝ := fun s ↦ if 0 ≤ s then Y s 3 else Y 0 3
  have hy₂E_cont : Continuous y₂E := by
    have hIic : ContinuousOn y₂E (Iic 0) :=
      ((continuousOn_const (c := Y 0 2)).add
        (continuousOn_id.mul (continuousOn_const (c := Y 0 3)))).congr
        fun s (hs : s ≤ 0) ↦ by
          rcases eq_or_lt_of_le hs with rfl | hlt
          · simp [y₂E]
          · simp [y₂E, not_le.mpr hlt]
    have hIci : ContinuousOn y₂E (Ici 0) := hc2.continuousOn.congr
      fun s (hs : 0 ≤ s) ↦ by simp [y₂E, hs]
    exact continuous_iff_continuousAt.mpr fun s ↦ by
      rcases lt_trichotomy s 0 with hlt | rfl | hgt
      · exact (hIic s hlt.le).continuousAt (Iic_mem_nhds hlt)
      · exact continuousAt_iff_continuous_left_right.mpr ⟨hIic 0 le_rfl, hIci 0 le_rfl⟩
      · exact (hIci s hgt.le).continuousAt (Ici_mem_nhds hgt)
  have hy₃E_cont : Continuous y₃E := by
    have hIic : ContinuousOn y₃E (Iic 0) :=
      (continuousOn_const (c := Y 0 3)).congr fun s (hs : s ≤ 0) ↦ by
        rcases eq_or_lt_of_le hs with rfl | hlt
        · simp [y₃E]
        · simp [y₃E, not_le.mpr hlt]
    have hIci : ContinuousOn y₃E (Ici 0) := hc3.continuousOn.congr
      fun s (hs : 0 ≤ s) ↦ by simp [y₃E, hs]
    exact continuous_iff_continuousAt.mpr fun s ↦ by
      rcases lt_trichotomy s 0 with hlt | rfl | hgt
      · exact (hIic s hlt.le).continuousAt (Iic_mem_nhds hlt)
      · exact continuousAt_iff_continuous_left_right.mpr ⟨hIic 0 le_rfl, hIci 0 le_rfl⟩
      · exact (hIci s hgt.le).continuousAt (Ici_mem_nhds hgt)
  have hdy₂E : ∀ s, HasDerivAt y₂E (y₃E s) s := fun s ↦ by
    rcases lt_trichotomy s 0 with hlt | rfl | hgt
    · have h0 : HasDerivAt (fun x : ℝ ↦ Y 0 2 + x * Y 0 3) (Y 0 3) s := by
        simpa using ((hasDerivAt_id s).mul_const (Y 0 3)).const_add (Y 0 2)
      have hev : y₂E =ᶠ[𝓝 s] fun x : ℝ ↦ Y 0 2 + x * Y 0 3 := by
        filter_upwards [Iio_mem_nhds hlt] with x (hx : x < 0)
        simp [y₂E, not_le.mpr hx]
      simpa [y₃E, not_le.mpr hlt] using h0.congr_of_eventuallyEq hev
    · have h_ici : HasDerivWithinAt y₂E (y₃E 0) (Ici 0) 0 := by
        simpa [y₃E] using (hd2 0 le_rfl).congr
          (fun x (hx : 0 ≤ x) ↦ by simp [y₂E, hx]) (by simp [y₂E])
      have h_iic : HasDerivWithinAt y₂E (y₃E 0) (Iic 0) 0 := by
        have h0 : HasDerivWithinAt (fun x : ℝ ↦ Y 0 2 + x * Y 0 3) (Y 0 3) (Iic 0) 0 := by
          simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (Y 0 3)).const_add
            (Y 0 2)).hasDerivWithinAt
        simpa [y₃E] using h0.congr (fun x (hx : x ≤ 0) ↦ by
          rcases eq_or_lt_of_le hx with rfl | hlt
          · simp [y₂E]
          · simp [y₂E, not_le.mpr hlt]) (by simp [y₂E])
      have hunion := h_ici.union h_iic
      rw [Ici_union_Iic, hasDerivWithinAt_univ] at hunion
      exact hunion
    · have hev : y₂E =ᶠ[𝓝 s] fun x ↦ Y x 2 := by
        filter_upwards [Ioi_mem_nhds hgt] with x (hx : 0 < x)
        simp [y₂E, hx.le]
      simpa [y₃E, hgt.le] using ((hd2 s hgt.le).hasDerivAt (Ici_mem_nhds hgt)).congr_of_eventuallyEq
        hev
  set T := t + 1
  have h0T : (0 : ℝ) ≤ T := by linarith
  let F : ℝ → ℝ → ℝ := fun u τ ↦ gExtU g u * y₂E (τ - u)
  let Ft : ℝ → ℝ → ℝ := fun u τ ↦ gExtU g u * y₃E (τ - u)
  have hF_cont : Continuous F.uncurry :=
    ((continuous_gExtU hg).comp continuous_fst).mul
      (hy₂E_cont.comp (continuous_snd.sub continuous_fst))
  have hFt_cont : Continuous Ft.uncurry :=
    ((continuous_gExtU hg).comp continuous_fst).mul
      (hy₃E_cont.comp (continuous_snd.sub continuous_fst))
  have hdF : ∀ u ∈ Icc 0 T, ∀ τ ∈ Icc 0 T,
      HasDerivWithinAt (fun r ↦ F u r) (Ft u τ) (Icc 0 T) τ := fun u _ τ _ ↦ by
    have hd_sub : HasDerivAt (fun r : ℝ ↦ r - u) 1 τ := (hasDerivAt_id τ).sub_const u
    have hc1 : HasDerivAt (fun r : ℝ ↦ y₂E (r - u)) (y₃E (τ - u)) τ := by
      simpa [Function.comp_def] using (hdy₂E (τ - u)).scomp τ hd_sub
    exact (hc1.hasDerivWithinAt).const_mul (gExtU g u)
  have hd_leib := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
    hF_cont.continuousOn hFt_cont.continuousOn hdF ⟨le_rfl, h0T⟩ ⟨ht, by linarith⟩
    self_mem_nhdsWithin (hasDerivWithinAt_id t (Icc 0 T))
  have hnhds : Icc 0 T ∈ 𝓝[Ici 0] t :=
    mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, show t < T by linarith, fun τ hτ ↦ ⟨hτ.2, hτ.1.le⟩⟩
  have hd_Ici : HasDerivWithinAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, F u τ)
      (F t t * 1 + ∫ u in (0 : ℝ)..t, Ft u t) (Ici 0) t :=
    hd_leib.mono_of_mem_nhdsWithin hnhds
  have hcongr : ∀ τ ≥ 0, (∫ u in (0 : ℝ)..τ, F u τ) = ∫ s in (0 : ℝ)..τ, g (τ - s) * Y s 2 := by
    intro τ hτ
    have hsub := intervalIntegral.integral_comp_sub_left (fun u ↦ F u τ) τ (a := 0) (b := τ)
    rw [sub_self, sub_zero] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hτ] at hs
    simp [F, gExtU_of_nonneg g (sub_nonneg.mpr hs.2), sub_sub_cancel, y₂E, hs.1]
  refine (hd_Ici.congr (fun τ hτ ↦ (hcongr τ hτ).symm) (hcongr t ht).symm).congr_deriv ?_
  have hFtt : F t t * 1 = g t * Y 0 2 := by simp [F, gExtU_of_nonneg g ht, y₂E]
  have hInt : (∫ u in (0 : ℝ)..t, Ft u t) = ∫ s in (0 : ℝ)..t, g (t - s) * Y s 3 := by
    have hsub := intervalIntegral.integral_comp_sub_left (fun u ↦ Ft u t) t (a := 0) (b := t)
    rw [sub_self, sub_zero] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    simp [Ft, gExtU_of_nonneg g (sub_nonneg.mpr hs.2), sub_sub_cancel, y₃E, hs.1]
  rw [hFtt, hInt]

private lemma continuousOn_mode_mem_integral {P : BresseParams} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (n : ℕ) (Y₀ : ModeVec) :
    let Y := modeState P g n Y₀
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, g (t - s) * Y s 2) (Ici 0) ∧
    ContinuousOn (fun t ↦ g t * Y 0 2 + ∫ s in (0 : ℝ)..t, g (t - s) * Y s 3) (Ici 0) := by
  dsimp only
  set Y := modeState P g n Y₀
  have hY : Continuous Y := continuous_modeState P hg n Y₀
  have hc2 : Continuous (fun s ↦ Y s 2) := (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp hY
  have hc3 : Continuous (fun s ↦ Y s 3) := (EuclideanSpace.proj (𝕜 := ℝ) 3).continuous.comp hY
  have hgE := continuous_gExtU hg
  have hF2 : Continuous (fun p : ℝ × ℝ ↦ gExtU g (p.1 - p.2) * Y p.2 2) :=
    (hgE.comp (continuous_fst.sub continuous_snd)).mul (hc2.comp continuous_snd)
  have hF3 : Continuous (fun p : ℝ × ℝ ↦ gExtU g (p.1 - p.2) * Y p.2 3) :=
    (hgE.comp (continuous_fst.sub continuous_snd)).mul (hc3.comp continuous_snd)
  have hI2 : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, gExtU g (t - s) * Y s 2) (Ici 0) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hF2
      continuous_id).continuousOn
  have hI3 : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, gExtU g (t - s) * Y s 3) (Ici 0) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hF3
      continuous_id).continuousOn
  refine ⟨hI2.congr fun t (ht : 0 ≤ t) ↦ intervalIntegral.integral_congr fun s hs ↦ ?_,
    (hg.mul continuousOn_const).add
      (hI3.congr fun t (ht : 0 ≤ t) ↦ intervalIntegral.integral_congr fun s hs ↦ ?_)⟩
  · rw [uIcc_of_le ht] at hs; rw [gExtU_of_nonneg g (sub_nonneg.mpr hs.2)]
  · rw [uIcc_of_le ht] at hs; rw [gExtU_of_nonneg g (sub_nonneg.mpr hs.2)]

private noncomputable def modeStepA (P : BresseParams) (n : ℕ) (Z : Fin 6 → ℝ) (m : ℝ) :
    Fin 6 → ℝ :=
  let ω := modeFreq P.L n
  fun i ↦ match i with
  | 0 => Z 1
  | 1 => (-(P.k₁ * ω ^ 2 + P.l ^ 2 * P.k₃) * Z 0 - P.k₁ * ω * Z 2 -
      P.l * (P.k₁ + P.k₃) * ω * Z 4) / P.ρ₁
  | 2 => Z 3
  | 3 => (-P.k₁ * ω * Z 0 - (P.k₂ * ω ^ 2 + P.k₁) * Z 2 - P.l * P.k₁ * Z 4) / P.ρ₂ +
      (ω ^ 2 / P.ρ₂) * m
  | 4 => Z 5
  | 5 => (-P.l * (P.k₁ + P.k₃) * ω * Z 0 - P.l * P.k₁ * Z 2 -
      (P.k₃ * ω ^ 2 + P.l ^ 2 * P.k₁) * Z 4) / P.ρ₁

private lemma hasDerivWithinAt_modeStepA (P : BresseParams) (n : ℕ)
    {Z dZ : ℝ → Fin 6 → ℝ} {M dM : ℝ → ℝ}
    (hZ : ∀ i : Fin 6, ∀ t ≥ 0, HasDerivWithinAt (fun τ ↦ Z τ i) (dZ t i) (Ici 0) t)
    (hM : ∀ t ≥ 0, HasDerivWithinAt M (dM t) (Ici 0) t) :
    ∀ i : Fin 6, ∀ t ≥ 0, HasDerivWithinAt (fun τ ↦ modeStepA P n (Z τ) (M τ) i)
      (modeStepA P n (dZ t) (dM t) i) (Ici 0) t := by
  intro i t ht
  fin_cases i
  · exact hZ 1 t ht
  · dsimp only [modeStepA]
    exact (((((hZ 0 t ht).const_mul _).sub ((hZ 2 t ht).const_mul _)).sub
      ((hZ 4 t ht).const_mul _)).div_const _).congr_deriv (by ring)
  · exact hZ 3 t ht
  · dsimp only [modeStepA]
    exact ((((((hZ 0 t ht).const_mul _).sub ((hZ 2 t ht).const_mul _)).sub
      ((hZ 4 t ht).const_mul _)).div_const _).add ((hM t ht).const_mul _)).congr_deriv (by ring)
  · exact hZ 5 t ht
  · dsimp only [modeStepA]
    exact (((((hZ 0 t ht).const_mul _).sub ((hZ 2 t ht).const_mul _)).sub
      ((hZ 4 t ht).const_mul _)).div_const _).congr_deriv (by ring)

private lemma continuousOn_modeStepA (P : BresseParams) (n : ℕ)
    {Z : ℝ → Fin 6 → ℝ} {M : ℝ → ℝ}
    (hZ : ∀ i : Fin 6, ContinuousOn (fun t ↦ Z t i) (Ici 0))
    (hM : ContinuousOn M (Ici 0)) :
    ∀ i : Fin 6, ContinuousOn (fun t ↦ modeStepA P n (Z t) (M t) i) (Ici 0) := fun i ↦ by
  fin_cases i
  · exact hZ 1
  · dsimp only [modeStepA]
    exact (((((hZ 0).const_mul _).sub ((hZ 2).const_mul _)).sub
      ((hZ 4).const_mul _)).div_const _)
  · exact hZ 3
  · dsimp only [modeStepA]
    exact (((((hZ 0).const_mul _).sub ((hZ 2).const_mul _)).sub
      ((hZ 4).const_mul _)).div_const _).add (hM.const_mul _)
  · exact hZ 5
  · dsimp only [modeStepA]
    exact (((((hZ 0).const_mul _).sub ((hZ 2).const_mul _)).sub
      ((hZ 4).const_mul _)).div_const _)

private lemma dtH1_smul_const_u {L : ℝ} {f f' : ℝ → ℝ} (v : SpaceH2 L)
    (hf : ∀ t ≥ 0, HasDerivWithinAt f (f' t) (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    dtH1 (fun τ ↦ f τ • v) t = f' t • h2ToH1L L v := by
  rw [dtH1_def]
  have hd : HasDerivWithinAt (fun τ ↦ h2ToH1L L (f τ • v)) (f' t • h2ToH1L L v) (Ici 0) t := by
    simpa [map_smul] using (hf t ht).smul_const (h2ToH1L L v)
  exact hd.derivWithin (uniqueDiffOn_Ici 0 t ht)

private lemma singleMode_diff_pde1 (P : BresseParams) (n : ℕ)
    {Y : ℝ → ModeVec} {d1 d2 : ℝ → Fin 6 → ℝ}
    (hode_eq : ∀ t ≥ 0, P.ρ₁ * d2 t 1 =
      -(P.k₁ * modeFreq P.L n ^ 2 + P.l ^ 2 * P.k₃) * d1 t 0 -
        P.k₁ * modeFreq P.L n * d1 t 2 -
        P.l * (P.k₁ + P.k₃) * modeFreq P.L n * d1 t 4)
    (hdt_φ : ∀ t ≥ 0, dtH1 (fun τ ↦ Y τ 0 • sinModeH2 P.hL n) t = d1 t 0 • sinModeH1 P.hL n)
    (hdt_ψ : ∀ t ≥ 0, dtH1 (fun τ ↦ Y τ 2 • cosModeH2 P.hL n) t = d1 t 2 • cosModeH1 P.hL n)
    (hdt_w : ∀ t ≥ 0, dtH1 (fun τ ↦ Y τ 4 • cosModeH2 P.hL n) t = d1 t 4 • cosModeH1 P.hL n)
    {v : SpaceH1 P.L} (hv : v ∈ DirichletH1 P.L) {t : ℝ} (ht : 0 ≤ t) :
    P.ρ₁ * ⟪d2 t 1 • sinModeL2 P.hL n, h1ValL P.L v⟫_ℝ +
      P.k₁ * ⟪h1DerivL P.L (dtH1 (fun τ ↦ Y τ 0 • sinModeH2 P.hL n) t) +
          h1ValL P.L (dtH1 (fun τ ↦ Y τ 2 • cosModeH2 P.hL n) t) +
          P.l • h1ValL P.L (dtH1 (fun τ ↦ Y τ 4 • cosModeH2 P.hL n) t),
        h1DerivL P.L v⟫_ℝ -
      P.l * P.k₃ * ⟪h1DerivL P.L (dtH1 (fun τ ↦ Y τ 4 • cosModeH2 P.hL n) t) -
          P.l • h1ValL P.L (dtH1 (fun τ ↦ Y τ 0 • sinModeH2 P.hL n) t),
        h1ValL P.L v⟫_ℝ = 0 := by
  rw [hdt_φ t ht, hdt_ψ t ht, hdt_w t ht]
  simp only [map_smul, h1DerivL_sinModeH1, h1ValL_cosModeH1, h1DerivL_cosModeH1,
    h1ValL_sinModeH1, smul_smul, inner_smul_left, inner_add_left, inner_sub_left,
    RCLike.conj_to_real]
  have hibp := inner_h1DerivL_cosModeL2 P.hL hv n
  rw [real_inner_comm (cosModeL2 P.hL n) (h1DerivL P.L v),
    real_inner_comm (sinModeL2 P.hL n) (h1ValL P.L v)] at hibp
  rw [hibp]
  have hode := hode_eq t ht
  linear_combination ⟪sinModeL2 P.hL n, h1ValL P.L v⟫_ℝ * hode

private lemma singleMode_diff_pde2 (P : BresseParams) (g : ℝ → ℝ) (n : ℕ) (Y₀ : ModeVec)
    {Y : ℝ → ModeVec} {d1 d2 : ℝ → Fin 6 → ℝ}
    (hd1_2 : ∀ s ≥ 0, d1 s 2 = Y s 3)
    (hode_eq : ∀ t ≥ 0, P.ρ₂ * d2 t 3 =
      (-P.k₁ * modeFreq P.L n * d1 t 0 - (P.k₂ * modeFreq P.L n ^ 2 + P.k₁) * d1 t 2 -
        P.l * P.k₁ * d1 t 4) +
      modeFreq P.L n ^ 2 * (g t * Y₀ 2 + ∫ s in (0 : ℝ)..t, g (t - s) * Y s 3))
    (hdt_φ : ∀ t ≥ 0, dtH1 (fun τ ↦ Y τ 0 • sinModeH2 P.hL n) t = d1 t 0 • sinModeH1 P.hL n)
    (hdt_ψ : ∀ t ≥ 0, dtH1 (fun τ ↦ Y τ 2 • cosModeH2 P.hL n) t = d1 t 2 • cosModeH1 P.hL n)
    (hdt_w : ∀ t ≥ 0, dtH1 (fun τ ↦ Y τ 4 • cosModeH2 P.hL n) t = d1 t 4 • cosModeH1 P.hL n)
    (v : SpaceH1 P.L) {t : ℝ} (ht : 0 ≤ t) :
    P.ρ₂ * ⟪d2 t 3 • cosModeL2 P.hL n, h1ValL P.L v⟫_ℝ +
      P.k₂ * ⟪h1DerivL P.L (dtH1 (fun τ ↦ Y τ 2 • cosModeH2 P.hL n) t), h1DerivL P.L v⟫_ℝ +
      P.k₁ * ⟪h1DerivL P.L (dtH1 (fun τ ↦ Y τ 0 • sinModeH2 P.hL n) t) +
          h1ValL P.L (dtH1 (fun τ ↦ Y τ 2 • cosModeH2 P.hL n) t) +
          P.l • h1ValL P.L (dtH1 (fun τ ↦ Y τ 4 • cosModeH2 P.hL n) t),
        h1ValL P.L v⟫_ℝ -
      (∫ s in (0 : ℝ)..t,
        g (t - s) * ⟪h1DerivL P.L (dtH1 (fun τ ↦ Y τ 2 • cosModeH2 P.hL n) s),
          h1DerivL P.L v⟫_ℝ) +
      g t * ⟪h2Deriv2L P.L (Y₀ 2 • cosModeH2 P.hL n), h1ValL P.L v⟫_ℝ = 0 := by
  rw [hdt_φ t ht, hdt_ψ t ht, hdt_w t ht]
  have hint_eq : (∫ s in (0 : ℝ)..t,
      g (t - s) * ⟪h1DerivL P.L (dtH1 (fun τ ↦ Y τ 2 • cosModeH2 P.hL n) s),
        h1DerivL P.L v⟫_ℝ) =
      (∫ s in (0 : ℝ)..t, g (t - s) * Y s 3) *
        (-(modeFreq P.L n * ⟪sinModeL2 P.hL n, h1DerivL P.L v⟫_ℝ)) := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    rw [hdt_ψ s hs.1, hd1_2 s hs.1, map_smul, h1DerivL_cosModeH1, smul_smul, inner_smul_left,
      RCLike.conj_to_real]
    ring
  rw [hint_eq]
  simp only [map_smul, h1DerivL_sinModeH1, h1ValL_cosModeH1, h1DerivL_cosModeH1,
    smul_smul, inner_smul_left, inner_add_left, RCLike.conj_to_real]
  rw [h2Deriv2L_cosModeH2 P.hL n, inner_smul_left, RCLike.conj_to_real]
  have hibp := inner_h1DerivL_sinModeL2 P.hL v n
  rw [real_inner_comm (sinModeL2 P.hL n) (h1DerivL P.L v),
    real_inner_comm (cosModeL2 P.hL n) (h1ValL P.L v)] at hibp
  rw [hibp]
  have hode := hode_eq t ht
  linear_combination ⟪cosModeL2 P.hL n, h1ValL P.L v⟫_ℝ * hode

private lemma singleMode_diff_pde3 (P : BresseParams) (n : ℕ)
    {Y : ℝ → ModeVec} {d1 d2 : ℝ → Fin 6 → ℝ}
    (hode_eq : ∀ t ≥ 0, P.ρ₁ * d2 t 5 =
      -P.l * (P.k₁ + P.k₃) * modeFreq P.L n * d1 t 0 - P.l * P.k₁ * d1 t 2 -
        (P.k₃ * modeFreq P.L n ^ 2 + P.l ^ 2 * P.k₁) * d1 t 4)
    (hdt_φ : ∀ t ≥ 0, dtH1 (fun τ ↦ Y τ 0 • sinModeH2 P.hL n) t = d1 t 0 • sinModeH1 P.hL n)
    (hdt_ψ : ∀ t ≥ 0, dtH1 (fun τ ↦ Y τ 2 • cosModeH2 P.hL n) t = d1 t 2 • cosModeH1 P.hL n)
    (hdt_w : ∀ t ≥ 0, dtH1 (fun τ ↦ Y τ 4 • cosModeH2 P.hL n) t = d1 t 4 • cosModeH1 P.hL n)
    (v : SpaceH1 P.L) {t : ℝ} (ht : 0 ≤ t) :
    P.ρ₁ * ⟪d2 t 5 • cosModeL2 P.hL n, h1ValL P.L v⟫_ℝ +
      P.k₃ * ⟪h1DerivL P.L (dtH1 (fun τ ↦ Y τ 4 • cosModeH2 P.hL n) t) -
          P.l • h1ValL P.L (dtH1 (fun τ ↦ Y τ 0 • sinModeH2 P.hL n) t),
        h1DerivL P.L v⟫_ℝ +
      P.l * P.k₁ * ⟪h1DerivL P.L (dtH1 (fun τ ↦ Y τ 0 • sinModeH2 P.hL n) t) +
          h1ValL P.L (dtH1 (fun τ ↦ Y τ 2 • cosModeH2 P.hL n) t) +
          P.l • h1ValL P.L (dtH1 (fun τ ↦ Y τ 4 • cosModeH2 P.hL n) t),
        h1ValL P.L v⟫_ℝ = 0 := by
  rw [hdt_φ t ht, hdt_ψ t ht, hdt_w t ht]
  simp only [map_smul, h1DerivL_sinModeH1, h1ValL_cosModeH1, h1DerivL_cosModeH1,
    h1ValL_sinModeH1, smul_smul, inner_smul_left, inner_add_left, inner_sub_left,
    RCLike.conj_to_real]
  have hibp := inner_h1DerivL_sinModeL2 P.hL v n
  rw [real_inner_comm (sinModeL2 P.hL n) (h1DerivL P.L v),
    real_inner_comm (cosModeL2 P.hL n) (h1ValL P.L v)] at hibp
  rw [hibp]
  have hode := hode_eq t ht
  linear_combination ⟪cosModeL2 P.hL n, h1ValL P.L v⟫_ℝ * hode

/-- Single-mode solution of the differentiated system `(P_*)` under `(A1)` continuity alone. -/
theorem isDiffSystemSolution_singleMode (P : BresseParams) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (n : ℕ) (Y₀ : ModeVec) :
    ∃ (φ_tt ψ_tt w_tt : ℝ → SpaceH1 P.L) (φ_ttt ψ_ttt w_ttt : ℝ → SpaceL2 P.L),
      IsDiffSystemSolution P g (Y₀ 2 • cosModeH2 P.hL n)
        (fun t ↦ modeState P g n Y₀ t 0 • sinModeH2 P.hL n)
        (fun t ↦ modeState P g n Y₀ t 2 • cosModeH2 P.hL n)
        (fun t ↦ modeState P g n Y₀ t 4 • cosModeH2 P.hL n)
        φ_tt ψ_tt w_tt φ_ttt ψ_ttt w_ttt := by
  set ω : ℝ := modeFreq P.L n
  set Y := modeState P g n Y₀
  have hY : Continuous Y := continuous_modeState P hg n Y₀
  have hcY : ∀ i : Fin 6, ContinuousOn (fun t ↦ Y t i) (Ici 0) := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hY).continuousOn
  let I_mem : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g (t - s) * Y s 2
  let I_mem' : ℝ → ℝ := fun t ↦ g t * Y 0 2 + ∫ s in (0 : ℝ)..t, g (t - s) * Y s 3
  let d1 : ℝ → Fin 6 → ℝ := fun t ↦ modeStepA P n (fun i ↦ Y t i) (I_mem t)
  let d2 : ℝ → Fin 6 → ℝ := fun t ↦ modeStepA P n (d1 t) (I_mem' t)
  have hI_deriv : ∀ t ≥ 0, HasDerivWithinAt I_mem (I_mem' t) (Ici 0) t :=
    fun t ht ↦ hasDerivWithinAt_mode_mem_integral hg n Y₀ ht
  obtain ⟨hI_cont, hI'_cont⟩ := continuousOn_mode_mem_integral hg n Y₀
  have hd1_Y : ∀ i : Fin 6, ∀ t ≥ 0, HasDerivWithinAt (fun τ ↦ Y τ i) (d1 t i) (Ici 0) t := by
    intro i t ht
    refine (hasDerivWithinAt_modeState_coord P hg n Y₀ i ht).congr_deriv ?_
    fin_cases i
    · change modeRHS P g n Y t 0 = d1 t 0
      rw [modeRHS_zero_eq P hg n hY t]; rfl
    · change modeRHS P g n Y t 1 = d1 t 1
      rw [modeRHS_one_eq P hg n hY t]; rfl
    · change modeRHS P g n Y t 2 = d1 t 2
      rw [modeRHS_two_eq P hg n hY t]; rfl
    · change modeRHS P g n Y t 3 = d1 t 3
      rw [modeRHS_three_eq P hg n hY ht]; rfl
    · change modeRHS P g n Y t 4 = d1 t 4
      rw [modeRHS_four_eq P hg n hY t]; rfl
    · change modeRHS P g n Y t 5 = d1 t 5
      rw [modeRHS_five_eq P hg n hY t]; rfl
  have hd2_Y : ∀ i : Fin 6, ∀ t ≥ 0, HasDerivWithinAt (fun τ ↦ d1 τ i) (d2 t i) (Ici 0) t :=
    hasDerivWithinAt_modeStepA P n hd1_Y hI_deriv
  have hd1_cont : ∀ i : Fin 6, ContinuousOn (fun t ↦ d1 t i) (Ici 0) :=
    continuousOn_modeStepA P n hcY hI_cont
  have hd2_cont : ∀ i : Fin 6, ContinuousOn (fun t ↦ d2 t i) (Ici 0) :=
    continuousOn_modeStepA P n hd1_cont hI'_cont
  have hdt_φ : ∀ t ≥ 0, dtH1 (fun τ ↦ Y τ 0 • sinModeH2 P.hL n) t =
      d1 t 0 • sinModeH1 P.hL n := fun t ht ↦
    (dtH1_smul_const_u _ (hd1_Y 0) ht).trans (by rw [h2ToH1L_sinModeH2])
  have hdt_ψ : ∀ t ≥ 0, dtH1 (fun τ ↦ Y τ 2 • cosModeH2 P.hL n) t =
      d1 t 2 • cosModeH1 P.hL n := fun t ht ↦
    (dtH1_smul_const_u _ (hd1_Y 2) ht).trans (by rw [h2ToH1L_cosModeH2])
  have hdt_w : ∀ t ≥ 0, dtH1 (fun τ ↦ Y τ 4 • cosModeH2 P.hL n) t =
      d1 t 4 • cosModeH1 P.hL n := fun t ht ↦
    (dtH1_smul_const_u _ (hd1_Y 4) ht).trans (by rw [h2ToH1L_cosModeH2])
  have hdtt_φ : ∀ t ≥ 0, dttL2 (fun τ ↦ Y τ 0 • sinModeH2 P.hL n) t =
      d1 t 1 • sinModeL2 P.hL n := fun t ht ↦ by
    rw [dttL2_def, dtL2_def]
    have hd : HasDerivWithinAt (fun τ ↦ h1ValL P.L (dtH1 (fun s ↦ Y s 0 • sinModeH2 P.hL n) τ))
        (d1 t 1 • sinModeL2 P.hL n) (Ici 0) t :=
      ((hd2_Y 0 t ht).smul_const (sinModeL2 P.hL n)).congr
        (fun τ hτ ↦ by rw [hdt_φ τ hτ, map_smul, h1ValL_sinModeH1])
        (by rw [hdt_φ t ht, map_smul, h1ValL_sinModeH1])
    exact hd.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hdtt_ψ : ∀ t ≥ 0, dttL2 (fun τ ↦ Y τ 2 • cosModeH2 P.hL n) t =
      d1 t 3 • cosModeL2 P.hL n := fun t ht ↦ by
    rw [dttL2_def, dtL2_def]
    have hd : HasDerivWithinAt (fun τ ↦ h1ValL P.L (dtH1 (fun s ↦ Y s 2 • cosModeH2 P.hL n) τ))
        (d1 t 3 • cosModeL2 P.hL n) (Ici 0) t :=
      ((hd2_Y 2 t ht).smul_const (cosModeL2 P.hL n)).congr
        (fun τ hτ ↦ by rw [hdt_ψ τ hτ, map_smul, h1ValL_cosModeH1])
        (by rw [hdt_ψ t ht, map_smul, h1ValL_cosModeH1])
    exact hd.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hdtt_w : ∀ t ≥ 0, dttL2 (fun τ ↦ Y τ 4 • cosModeH2 P.hL n) t =
      d1 t 5 • cosModeL2 P.hL n := fun t ht ↦ by
    rw [dttL2_def, dtL2_def]
    have hd : HasDerivWithinAt (fun τ ↦ h1ValL P.L (dtH1 (fun s ↦ Y s 4 • cosModeH2 P.hL n) τ))
        (d1 t 5 • cosModeL2 P.hL n) (Ici 0) t :=
      ((hd2_Y 4 t ht).smul_const (cosModeL2 P.hL n)).congr
        (fun τ hτ ↦ by rw [hdt_w τ hτ, map_smul, h1ValL_cosModeH1])
        (by rw [hdt_w t ht, map_smul, h1ValL_cosModeH1])
    exact hd.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hode1 : ∀ t ≥ 0, P.ρ₁ * d2 t 1 =
      -(P.k₁ * modeFreq P.L n ^ 2 + P.l ^ 2 * P.k₃) * d1 t 0 -
        P.k₁ * modeFreq P.L n * d1 t 2 -
        P.l * (P.k₁ + P.k₃) * modeFreq P.L n * d1 t 4 := fun t _ ↦ by
    dsimp only [d2, modeStepA]; field_simp [P.hρ₁.ne']
  have hode2 : ∀ t ≥ 0, P.ρ₂ * d2 t 3 =
      (-P.k₁ * modeFreq P.L n * d1 t 0 - (P.k₂ * modeFreq P.L n ^ 2 + P.k₁) * d1 t 2 -
        P.l * P.k₁ * d1 t 4) +
      modeFreq P.L n ^ 2 * (g t * Y₀ 2 + ∫ s in (0 : ℝ)..t, g (t - s) * Y s 3) := fun t _ ↦ by
    dsimp only [d2, modeStepA, I_mem', Y]; rw [modeState_zero]; field_simp [P.hρ₂.ne']
  have hode3 : ∀ t ≥ 0, P.ρ₁ * d2 t 5 =
      -P.l * (P.k₁ + P.k₃) * modeFreq P.L n * d1 t 0 - P.l * P.k₁ * d1 t 2 -
        (P.k₃ * modeFreq P.L n ^ 2 + P.l ^ 2 * P.k₁) * d1 t 4 := fun t _ ↦ by
    dsimp only [d2, modeStepA]; field_simp [P.hρ₁.ne']
  refine ⟨_, _, _, _, _, _,
    { diff_φ := fun t ht ↦ by
        simpa [map_smul] using ((hd1_Y 0 t ht).smul_const
          (h2ToH1L P.L (sinModeH2 P.hL n))).differentiableWithinAt
      diff_ψ := fun t ht ↦ by
        simpa [map_smul] using ((hd1_Y 2 t ht).smul_const
          (h2ToH1L P.L (cosModeH2 P.hL n))).differentiableWithinAt
      diff_w := fun t ht ↦ by
        simpa [map_smul] using ((hd1_Y 4 t ht).smul_const
          (h2ToH1L P.L (cosModeH2 P.hL n))).differentiableWithinAt
      mem_dt_φ := fun t ht ↦
        hdt_φ t ht ▸ Submodule.smul_mem _ _ (sinModeH1_mem_dirichletH1 P.hL n)
      mem_dt_ψ := fun t ht ↦
        hdt_ψ t ht ▸ Submodule.smul_mem _ _ (cosModeH1_mem_meanZeroH1 P.hL n)
      mem_dt_w := fun t ht ↦
        hdt_w t ht ▸ Submodule.smul_mem _ _ (cosModeH1_mem_meanZeroH1 P.hL n)
      cont_dt_φ := ((hd1_cont 0).smul continuousOn_const).congr fun t ht ↦ hdt_φ t ht
      cont_dt_ψ := ((hd1_cont 2).smul continuousOn_const).congr fun t ht ↦ hdt_ψ t ht
      cont_dt_w := ((hd1_cont 4).smul continuousOn_const).congr fun t ht ↦ hdt_w t ht
      mem_dtt_φ := fun _ _ ↦ Submodule.smul_mem _ _ (sinModeH1_mem_dirichletH1 P.hL n)
      mem_dtt_ψ := fun _ _ ↦ Submodule.smul_mem _ _ (cosModeH1_mem_meanZeroH1 P.hL n)
      mem_dtt_w := fun _ _ ↦ Submodule.smul_mem _ _ (cosModeH1_mem_meanZeroH1 P.hL n)
      hasDeriv_dt_φ := fun t ht ↦
        ((hd2_Y 0 t ht).smul_const (sinModeH1 P.hL n)).congr
          (fun τ hτ ↦ hdt_φ τ hτ) (hdt_φ t ht)
      hasDeriv_dt_ψ := fun t ht ↦
        ((hd2_Y 2 t ht).smul_const (cosModeH1 P.hL n)).congr
          (fun τ hτ ↦ hdt_ψ τ hτ) (hdt_ψ t ht)
      hasDeriv_dt_w := fun t ht ↦
        ((hd2_Y 4 t ht).smul_const (cosModeH1 P.hL n)).congr
          (fun τ hτ ↦ hdt_w τ hτ) (hdt_w t ht)
      cont_dtt_φ := (hd1_cont 1).smul continuousOn_const
      cont_dtt_ψ := (hd1_cont 3).smul continuousOn_const
      cont_dtt_w := (hd1_cont 5).smul continuousOn_const
      hasDeriv_dtt_φ := fun t ht ↦
        ((hd2_Y 1 t ht).smul_const (sinModeL2 P.hL n)).congr
          (fun τ hτ ↦ hdtt_φ τ hτ) (hdtt_φ t ht)
      hasDeriv_dtt_ψ := fun t ht ↦
        ((hd2_Y 3 t ht).smul_const (cosModeL2 P.hL n)).congr
          (fun τ hτ ↦ hdtt_ψ τ hτ) (hdtt_ψ t ht)
      hasDeriv_dtt_w := fun t ht ↦
        ((hd2_Y 5 t ht).smul_const (cosModeL2 P.hL n)).congr
          (fun τ hτ ↦ hdtt_w τ hτ) (hdtt_w t ht)
      diff_pde1 := fun v hv t ht ↦ singleMode_diff_pde1 P n hode1 hdt_φ hdt_ψ hdt_w hv ht
      diff_pde2 := fun v hv t ht ↦
        singleMode_diff_pde2 P g n Y₀ (fun _ _ ↦ rfl) hode2 hdt_φ hdt_ψ hdt_w v ht
      diff_pde3 := fun v hv t ht ↦ singleMode_diff_pde3 P n hode3 hdt_φ hdt_ψ hdt_w v ht
      ic_ψ := by dsimp only [Y]; rw [modeState_zero] }⟩

private lemma isDiffSystemSolution_zero (P : BresseParams) (g : ℝ → ℝ) :
    IsDiffSystemSolution P g 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) where
  diff_φ := by simpa only [map_zero] using differentiableOn_const (0 : SpaceH1 P.L)
  diff_ψ := by simpa only [map_zero] using differentiableOn_const (0 : SpaceH1 P.L)
  diff_w := by simpa only [map_zero] using differentiableOn_const (0 : SpaceH1 P.L)
  mem_dt_φ t _ := (dtH1_zero_u t).symm ▸ Submodule.zero_mem _
  mem_dt_ψ t _ := (dtH1_zero_u t).symm ▸ Submodule.zero_mem _
  mem_dt_w t _ := (dtH1_zero_u t).symm ▸ Submodule.zero_mem _
  cont_dt_φ := continuousOn_const.congr fun t _ ↦ dtH1_zero_u t
  cont_dt_ψ := continuousOn_const.congr fun t _ ↦ dtH1_zero_u t
  cont_dt_w := continuousOn_const.congr fun t _ ↦ dtH1_zero_u t
  mem_dtt_φ _ _ := Submodule.zero_mem _
  mem_dtt_ψ _ _ := Submodule.zero_mem _
  mem_dtt_w _ _ := Submodule.zero_mem _
  hasDeriv_dt_φ t _ :=
    (hasDerivWithinAt_const t (Ici 0) (0 : SpaceH1 P.L)).congr
      (fun τ _ ↦ dtH1_zero_u τ) (dtH1_zero_u t)
  hasDeriv_dt_ψ t _ :=
    (hasDerivWithinAt_const t (Ici 0) (0 : SpaceH1 P.L)).congr
      (fun τ _ ↦ dtH1_zero_u τ) (dtH1_zero_u t)
  hasDeriv_dt_w t _ :=
    (hasDerivWithinAt_const t (Ici 0) (0 : SpaceH1 P.L)).congr
      (fun τ _ ↦ dtH1_zero_u τ) (dtH1_zero_u t)
  cont_dtt_φ := continuousOn_const
  cont_dtt_ψ := continuousOn_const
  cont_dtt_w := continuousOn_const
  hasDeriv_dtt_φ t _ :=
    (hasDerivWithinAt_const t (Ici 0) (0 : SpaceL2 P.L)).congr
      (fun τ _ ↦ dttL2_zero_u τ) (dttL2_zero_u t)
  hasDeriv_dtt_ψ t _ :=
    (hasDerivWithinAt_const t (Ici 0) (0 : SpaceL2 P.L)).congr
      (fun τ _ ↦ dttL2_zero_u τ) (dttL2_zero_u t)
  hasDeriv_dtt_w t _ :=
    (hasDerivWithinAt_const t (Ici 0) (0 : SpaceL2 P.L)).congr
      (fun τ _ ↦ dttL2_zero_u τ) (dttL2_zero_u t)
  diff_pde1 _ _ t _ := by simp [dtH1_zero_u]
  diff_pde2 _ _ t _ := by simp [dtH1_zero_u]
  diff_pde3 _ _ t _ := by simp [dtH1_zero_u]
  ic_ψ := rfl

private lemma diff2_of_hasDeriv_dt {L : ℝ} {u : ℝ → SpaceH2 L} {u_tt : ℝ → SpaceH1 L}
    (hd : ∀ t ≥ 0, HasDerivWithinAt (dtH1 u) (u_tt t) (Ici 0) t) :
    DifferentiableOn ℝ (fun t ↦ h1ValL L (dtH1 u t)) (Ici 0) := fun t ht ↦
  ((h1ValL L).hasFDerivAt.comp_hasDerivWithinAt t (hd t ht)).differentiableWithinAt

private lemma isDiffSystemSolution_add {P : BresseParams} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) {ψ₀ ψ₀' : SpaceH2 P.L}
    {φ ψ w φ' ψ' w' : ℝ → SpaceH2 P.L}
    {φ_tt ψ_tt w_tt φ_tt' ψ_tt' w_tt' : ℝ → SpaceH1 P.L}
    {φ_ttt ψ_ttt w_ttt φ_ttt' ψ_ttt' w_ttt' : ℝ → SpaceL2 P.L}
    (h1 : IsDiffSystemSolution P g ψ₀ φ ψ w φ_tt ψ_tt w_tt φ_ttt ψ_ttt w_ttt)
    (h2 : IsDiffSystemSolution P g ψ₀' φ' ψ' w' φ_tt' ψ_tt' w_tt' φ_ttt' ψ_ttt' w_ttt') :
    IsDiffSystemSolution P g (ψ₀ + ψ₀')
      (fun t ↦ φ t + φ' t) (fun t ↦ ψ t + ψ' t) (fun t ↦ w t + w' t)
      (fun t ↦ φ_tt t + φ_tt' t) (fun t ↦ ψ_tt t + ψ_tt' t) (fun t ↦ w_tt t + w_tt' t)
      (fun t ↦ φ_ttt t + φ_ttt' t) (fun t ↦ ψ_ttt t + ψ_ttt' t)
      (fun t ↦ w_ttt t + w_ttt' t) := by
  have hd2_φ := diff2_of_hasDeriv_dt h1.hasDeriv_dt_φ
  have hd2_φ' := diff2_of_hasDeriv_dt h2.hasDeriv_dt_φ
  have hd2_ψ := diff2_of_hasDeriv_dt h1.hasDeriv_dt_ψ
  have hd2_ψ' := diff2_of_hasDeriv_dt h2.hasDeriv_dt_ψ
  have hd2_w := diff2_of_hasDeriv_dt h1.hasDeriv_dt_w
  have hd2_w' := diff2_of_hasDeriv_dt h2.hasDeriv_dt_w
  refine
    { diff_φ := (h1.diff_φ.fun_add h2.diff_φ).congr fun _ _ ↦ map_add _ _ _
      diff_ψ := (h1.diff_ψ.fun_add h2.diff_ψ).congr fun _ _ ↦ map_add _ _ _
      diff_w := (h1.diff_w.fun_add h2.diff_w).congr fun _ _ ↦ map_add _ _ _
      mem_dt_φ := fun t ht ↦ dtH1_add_u h1.diff_φ h2.diff_φ ht ▸
        Submodule.add_mem _ (h1.mem_dt_φ t ht) (h2.mem_dt_φ t ht)
      mem_dt_ψ := fun t ht ↦ dtH1_add_u h1.diff_ψ h2.diff_ψ ht ▸
        Submodule.add_mem _ (h1.mem_dt_ψ t ht) (h2.mem_dt_ψ t ht)
      mem_dt_w := fun t ht ↦ dtH1_add_u h1.diff_w h2.diff_w ht ▸
        Submodule.add_mem _ (h1.mem_dt_w t ht) (h2.mem_dt_w t ht)
      cont_dt_φ :=
        (h1.cont_dt_φ.fun_add h2.cont_dt_φ).congr fun _ ht ↦ dtH1_add_u h1.diff_φ h2.diff_φ ht
      cont_dt_ψ :=
        (h1.cont_dt_ψ.fun_add h2.cont_dt_ψ).congr fun _ ht ↦ dtH1_add_u h1.diff_ψ h2.diff_ψ ht
      cont_dt_w :=
        (h1.cont_dt_w.fun_add h2.cont_dt_w).congr fun _ ht ↦ dtH1_add_u h1.diff_w h2.diff_w ht
      mem_dtt_φ := fun t ht ↦ Submodule.add_mem _ (h1.mem_dtt_φ t ht) (h2.mem_dtt_φ t ht)
      mem_dtt_ψ := fun t ht ↦ Submodule.add_mem _ (h1.mem_dtt_ψ t ht) (h2.mem_dtt_ψ t ht)
      mem_dtt_w := fun t ht ↦ Submodule.add_mem _ (h1.mem_dtt_w t ht) (h2.mem_dtt_w t ht)
      hasDeriv_dt_φ := fun t ht ↦
        ((h1.hasDeriv_dt_φ t ht).fun_add (h2.hasDeriv_dt_φ t ht)).congr
          (fun τ hτ ↦ dtH1_add_u h1.diff_φ h2.diff_φ hτ)
          (dtH1_add_u h1.diff_φ h2.diff_φ ht)
      hasDeriv_dt_ψ := fun t ht ↦
        ((h1.hasDeriv_dt_ψ t ht).fun_add (h2.hasDeriv_dt_ψ t ht)).congr
          (fun τ hτ ↦ dtH1_add_u h1.diff_ψ h2.diff_ψ hτ)
          (dtH1_add_u h1.diff_ψ h2.diff_ψ ht)
      hasDeriv_dt_w := fun t ht ↦
        ((h1.hasDeriv_dt_w t ht).fun_add (h2.hasDeriv_dt_w t ht)).congr
          (fun τ hτ ↦ dtH1_add_u h1.diff_w h2.diff_w hτ)
          (dtH1_add_u h1.diff_w h2.diff_w ht)
      cont_dtt_φ := h1.cont_dtt_φ.fun_add h2.cont_dtt_φ
      cont_dtt_ψ := h1.cont_dtt_ψ.fun_add h2.cont_dtt_ψ
      cont_dtt_w := h1.cont_dtt_w.fun_add h2.cont_dtt_w
      hasDeriv_dtt_φ := fun t ht ↦
        ((h1.hasDeriv_dtt_φ t ht).fun_add (h2.hasDeriv_dtt_φ t ht)).congr
          (fun τ hτ ↦ dttL2_add_u h1.diff_φ h2.diff_φ hd2_φ hd2_φ' hτ)
          (dttL2_add_u h1.diff_φ h2.diff_φ hd2_φ hd2_φ' ht)
      hasDeriv_dtt_ψ := fun t ht ↦
        ((h1.hasDeriv_dtt_ψ t ht).fun_add (h2.hasDeriv_dtt_ψ t ht)).congr
          (fun τ hτ ↦ dttL2_add_u h1.diff_ψ h2.diff_ψ hd2_ψ hd2_ψ' hτ)
          (dttL2_add_u h1.diff_ψ h2.diff_ψ hd2_ψ hd2_ψ' ht)
      hasDeriv_dtt_w := fun t ht ↦
        ((h1.hasDeriv_dtt_w t ht).fun_add (h2.hasDeriv_dtt_w t ht)).congr
          (fun τ hτ ↦ dttL2_add_u h1.diff_w h2.diff_w hd2_w hd2_w' hτ)
          (dttL2_add_u h1.diff_w h2.diff_w hd2_w hd2_w' ht)
      diff_pde1 := fun v hv t ht ↦ ?_
      diff_pde2 := fun v hv t ht ↦ ?_
      diff_pde3 := fun v hv t ht ↦ ?_
      ic_ψ := congrArg₂ (· + ·) h1.ic_ψ h2.ic_ψ }
  · have he := congrArg₂ (· + ·) (h1.diff_pde1 v hv t ht) (h2.diff_pde1 v hv t ht)
    simp only [inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real] at he
    rw [dtH1_add_u h1.diff_φ h2.diff_φ ht, dtH1_add_u h1.diff_ψ h2.diff_ψ ht,
      dtH1_add_u h1.diff_w h2.diff_w ht]
    simp only [map_add, smul_add, inner_add_left, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real]
    linarith only [he]
  · have hg_sub : ContinuousOn (fun s ↦ g (t - s)) (Icc 0 t) :=
      hg.comp (continuous_const.sub continuous_id).continuousOn fun _ hs ↦ sub_nonneg.mpr hs.2
    have hi1 : IntervalIntegrable
        (fun s ↦ g (t - s) * ⟪h1DerivL P.L (dtH1 ψ s), h1DerivL P.L v⟫_ℝ) volume 0 t :=
      (hg_sub.mul (((h1DerivL P.L).continuous.comp_continuousOn
        (h1.cont_dt_ψ.mono Icc_subset_Ici_self)).inner
          continuousOn_const)).intervalIntegrable_of_Icc (μ := volume) ht
    have hi2 : IntervalIntegrable
        (fun s ↦ g (t - s) * ⟪h1DerivL P.L (dtH1 ψ' s), h1DerivL P.L v⟫_ℝ) volume 0 t :=
      (hg_sub.mul (((h1DerivL P.L).continuous.comp_continuousOn
        (h2.cont_dt_ψ.mono Icc_subset_Ici_self)).inner
          continuousOn_const)).intervalIntegrable_of_Icc (μ := volume) ht
    have hint : (∫ s in (0 : ℝ)..t,
        g (t - s) * ⟪h1DerivL P.L (dtH1 (fun τ ↦ ψ τ + ψ' τ) s), h1DerivL P.L v⟫_ℝ) =
        (∫ s in (0 : ℝ)..t, g (t - s) * ⟪h1DerivL P.L (dtH1 ψ s), h1DerivL P.L v⟫_ℝ) +
          ∫ s in (0 : ℝ)..t, g (t - s) * ⟪h1DerivL P.L (dtH1 ψ' s), h1DerivL P.L v⟫_ℝ := by
      rw [← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      rw [dtH1_add_u h1.diff_ψ h2.diff_ψ hs.1, map_add, inner_add_left]; ring
    have he := congrArg₂ (· + ·) (h1.diff_pde2 v hv t ht) (h2.diff_pde2 v hv t ht)
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real] at he
    rw [dtH1_add_u h1.diff_φ h2.diff_φ ht, dtH1_add_u h1.diff_ψ h2.diff_ψ ht,
      dtH1_add_u h1.diff_w h2.diff_w ht, hint]
    simp only [map_add, smul_add, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    linarith only [he]
  · have he := congrArg₂ (· + ·) (h1.diff_pde3 v hv t ht) (h2.diff_pde3 v hv t ht)
    simp only [inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real] at he
    rw [dtH1_add_u h1.diff_φ h2.diff_φ ht, dtH1_add_u h1.diff_ψ h2.diff_ψ ht,
      dtH1_add_u h1.diff_w h2.diff_w ht]
    simp only [map_add, smul_add, inner_add_left, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real]
    linarith only [he]

/-- Every `N`-mode Galerkin truncation solves the differentiated system `(P_*)` on `[0, ∞)`
whenever `g` is continuous on `[0, ∞)`. -/
theorem exists_isDiffSystemSolution_galerkin {P : BresseParams} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (Y₀ : ℕ → ModeVec) (N : ℕ) :
    ∃ (φ_tt ψ_tt w_tt : ℝ → SpaceH1 P.L) (φ_ttt ψ_ttt w_ttt : ℝ → SpaceL2 P.L),
      IsDiffSystemSolution P g
        (∑ n ∈ Finset.range N, Y₀ n 2 • cosModeH2 P.hL n)
        (galerkinPhi P g Y₀ N) (galerkinPsi P g Y₀ N) (galerkinW P g Y₀ N)
        φ_tt ψ_tt w_tt φ_ttt ψ_ttt w_ttt := by
  induction N with
  | zero =>
    have h0 : galerkinPhi P g Y₀ 0 = fun _ ↦ 0 :=
      funext fun _ ↦ by rw [galerkinPhi_def, Finset.range_zero, Finset.sum_empty]
    have h1 : galerkinPsi P g Y₀ 0 = fun _ ↦ 0 :=
      funext fun _ ↦ by rw [galerkinPsi_def, Finset.range_zero, Finset.sum_empty]
    have h2 : galerkinW P g Y₀ 0 = fun _ ↦ 0 :=
      funext fun _ ↦ by rw [galerkinW_def, Finset.range_zero, Finset.sum_empty]
    rw [h0, h1, h2, Finset.range_zero, Finset.sum_empty]
    exact ⟨_, _, _, _, _, _, isDiffSystemSolution_zero P g⟩
  | succ N ih =>
    obtain ⟨φ_tt, ψ_tt, w_tt, φ_ttt, ψ_ttt, w_ttt, hih⟩ := ih
    obtain ⟨φs_tt, ψs_tt, ws_tt, φs_ttt, ψs_ttt, ws_ttt, hm⟩ :=
      isDiffSystemSolution_singleMode P hg N (Y₀ N)
    rw [show (fun t ↦ modeState P g N (Y₀ N) t 0 • sinModeH2 P.hL N) =
          modeStrongPhi P g Y₀ N from (funext (modeStrongPhi_def P g Y₀ N)).symm,
      show (fun t ↦ modeState P g N (Y₀ N) t 2 • cosModeH2 P.hL N) =
          modeStrongPsi P g Y₀ N from (funext (modeStrongPsi_def P g Y₀ N)).symm,
      show (fun t ↦ modeState P g N (Y₀ N) t 4 • cosModeH2 P.hL N) =
          modeStrongW P g Y₀ N from (funext (modeStrongW_def P g Y₀ N)).symm] at hm
    rw [show galerkinPhi P g Y₀ (N + 1) =
          fun t ↦ galerkinPhi P g Y₀ N t + modeStrongPhi P g Y₀ N t
        from funext fun _ ↦ by rw [galerkinPhi_def, galerkinPhi_def, Finset.sum_range_succ],
      show galerkinPsi P g Y₀ (N + 1) =
          fun t ↦ galerkinPsi P g Y₀ N t + modeStrongPsi P g Y₀ N t
        from funext fun _ ↦ by rw [galerkinPsi_def, galerkinPsi_def, Finset.sum_range_succ],
      show galerkinW P g Y₀ (N + 1) =
          fun t ↦ galerkinW P g Y₀ N t + modeStrongW P g Y₀ N t
        from funext fun _ ↦ by rw [galerkinW_def, galerkinW_def, Finset.sum_range_succ],
      Finset.sum_range_succ]
    exact ⟨_, _, _, _, _, _, isDiffSystemSolution_add hg hih hm⟩

/-! ### 2. Uniform Initial-Data Bound for Galerkin Second-Order Energies -/

private lemma dtH1_galerkinPhi_zero {P : BresseParams} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (Y₀ : ℕ → ModeVec) (N : ℕ) :
    dtH1 (galerkinPhi P g Y₀ N) 0 = ∑ n ∈ Finset.range N, Y₀ n 1 • sinModeH1 P.hL n := by
  induction N with
  | zero =>
    have h0 : galerkinPhi P g Y₀ 0 = fun _ ↦ 0 :=
      funext fun _ ↦ by rw [galerkinPhi_def, Finset.range_zero, Finset.sum_empty]
    rw [h0, dtH1_zero_u, Finset.range_zero, Finset.sum_empty]
  | succ N ih =>
    have h1 := (isStrongSolution_galerkin (P := P) hg Y₀ N).diff_φ
    have h2 := (isStrongSolution_singleMode P hg N (Y₀ N 0) (Y₀ N 1) (Y₀ N 2) (Y₀ N 3)
      (Y₀ N 4) (Y₀ N 5)).diff_φ
    have h2' : DifferentiableOn ℝ (fun τ ↦ h2ToH1L P.L (modeStrongPhi P g Y₀ N τ)) (Ici 0) := by
      have heq : (fun τ ↦ h2ToH1L P.L (modeStrongPhi P g Y₀ N τ)) =
          fun τ ↦ h2ToH1L P.L (modePhi P g N (Y₀ N 0) (Y₀ N 1) (Y₀ N 2) (Y₀ N 3)
            (Y₀ N 4) (Y₀ N 5) τ • sinModeH2 P.hL N) :=
        funext fun τ ↦ by rw [modeStrongPhi_def, modePhi_def, eq_mkModeVec (Y₀ N)]
      rw [heq]; exact h2
    have hdt_single : dtH1 (modeStrongPhi P g Y₀ N) 0 = Y₀ N 1 • sinModeH1 P.hL N := by
      have hY := continuous_modeState P hg N (Y₀ N)
      have heq : modeStrongPhi P g Y₀ N = fun τ ↦ modeState P g N (Y₀ N) τ 0 • sinModeH2 P.hL N :=
        funext (modeStrongPhi_def P g Y₀ N)
      rw [heq]
      exact (dtH1_smul_const_u (sinModeH2 P.hL N) (fun t ht ↦
        (hasDerivWithinAt_modeState_coord P hg N (Y₀ N) 0 ht).congr_deriv
          (modeRHS_zero_eq P hg N hY t)) le_rfl).trans
        (by rw [modeState_zero, h2ToH1L_sinModeH2])
    rw [show galerkinPhi P g Y₀ (N + 1) =
        fun t ↦ galerkinPhi P g Y₀ N t + modeStrongPhi P g Y₀ N t
      from funext fun _ ↦ by rw [galerkinPhi_def, galerkinPhi_def, Finset.sum_range_succ],
      dtH1_add_u h1 h2' le_rfl, ih, hdt_single, Finset.sum_range_succ]

private lemma dtH1_galerkinPsi_zero {P : BresseParams} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (Y₀ : ℕ → ModeVec) (N : ℕ) :
    dtH1 (galerkinPsi P g Y₀ N) 0 = ∑ n ∈ Finset.range N, Y₀ n 3 • cosModeH1 P.hL n := by
  induction N with
  | zero =>
    have h0 : galerkinPsi P g Y₀ 0 = fun _ ↦ 0 :=
      funext fun _ ↦ by rw [galerkinPsi_def, Finset.range_zero, Finset.sum_empty]
    rw [h0, dtH1_zero_u, Finset.range_zero, Finset.sum_empty]
  | succ N ih =>
    have h1 := (isStrongSolution_galerkin (P := P) hg Y₀ N).diff_ψ
    have h2 := (isStrongSolution_singleMode P hg N (Y₀ N 0) (Y₀ N 1) (Y₀ N 2) (Y₀ N 3)
      (Y₀ N 4) (Y₀ N 5)).diff_ψ
    have h2' : DifferentiableOn ℝ (fun τ ↦ h2ToH1L P.L (modeStrongPsi P g Y₀ N τ)) (Ici 0) := by
      have heq : (fun τ ↦ h2ToH1L P.L (modeStrongPsi P g Y₀ N τ)) =
          fun τ ↦ h2ToH1L P.L (modePsi P g N (Y₀ N 0) (Y₀ N 1) (Y₀ N 2) (Y₀ N 3)
            (Y₀ N 4) (Y₀ N 5) τ • cosModeH2 P.hL N) :=
        funext fun τ ↦ by rw [modeStrongPsi_def, modePsi_def, eq_mkModeVec (Y₀ N)]
      rw [heq]; exact h2
    have hdt_single : dtH1 (modeStrongPsi P g Y₀ N) 0 = Y₀ N 3 • cosModeH1 P.hL N := by
      have hY := continuous_modeState P hg N (Y₀ N)
      have heq : modeStrongPsi P g Y₀ N = fun τ ↦ modeState P g N (Y₀ N) τ 2 • cosModeH2 P.hL N :=
        funext (modeStrongPsi_def P g Y₀ N)
      rw [heq]
      exact (dtH1_smul_const_u (cosModeH2 P.hL N) (fun t ht ↦
        (hasDerivWithinAt_modeState_coord P hg N (Y₀ N) 2 ht).congr_deriv
          (modeRHS_two_eq P hg N hY t)) le_rfl).trans
        (by rw [modeState_zero, h2ToH1L_cosModeH2])
    rw [show galerkinPsi P g Y₀ (N + 1) =
        fun t ↦ galerkinPsi P g Y₀ N t + modeStrongPsi P g Y₀ N t
      from funext fun _ ↦ by rw [galerkinPsi_def, galerkinPsi_def, Finset.sum_range_succ],
      dtH1_add_u h1 h2' le_rfl, ih, hdt_single, Finset.sum_range_succ]

private lemma dtH1_galerkinW_zero {P : BresseParams} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (Y₀ : ℕ → ModeVec) (N : ℕ) :
    dtH1 (galerkinW P g Y₀ N) 0 = ∑ n ∈ Finset.range N, Y₀ n 5 • cosModeH1 P.hL n := by
  induction N with
  | zero =>
    have h0 : galerkinW P g Y₀ 0 = fun _ ↦ 0 :=
      funext fun _ ↦ by rw [galerkinW_def, Finset.range_zero, Finset.sum_empty]
    rw [h0, dtH1_zero_u, Finset.range_zero, Finset.sum_empty]
  | succ N ih =>
    have h1 := (isStrongSolution_galerkin (P := P) hg Y₀ N).diff_w
    have h2 := (isStrongSolution_singleMode P hg N (Y₀ N 0) (Y₀ N 1) (Y₀ N 2) (Y₀ N 3)
      (Y₀ N 4) (Y₀ N 5)).diff_w
    have h2' : DifferentiableOn ℝ (fun τ ↦ h2ToH1L P.L (modeStrongW P g Y₀ N τ)) (Ici 0) := by
      have heq : (fun τ ↦ h2ToH1L P.L (modeStrongW P g Y₀ N τ)) =
          fun τ ↦ h2ToH1L P.L (modeW P g N (Y₀ N 0) (Y₀ N 1) (Y₀ N 2) (Y₀ N 3)
            (Y₀ N 4) (Y₀ N 5) τ • cosModeH2 P.hL N) :=
        funext fun τ ↦ by rw [modeStrongW_def, modeW_def, eq_mkModeVec (Y₀ N)]
      rw [heq]; exact h2
    have hdt_single : dtH1 (modeStrongW P g Y₀ N) 0 = Y₀ N 5 • cosModeH1 P.hL N := by
      have hY := continuous_modeState P hg N (Y₀ N)
      have heq : modeStrongW P g Y₀ N = fun τ ↦ modeState P g N (Y₀ N) τ 4 • cosModeH2 P.hL N :=
        funext (modeStrongW_def P g Y₀ N)
      rw [heq]
      exact (dtH1_smul_const_u (cosModeH2 P.hL N) (fun t ht ↦
        (hasDerivWithinAt_modeState_coord P hg N (Y₀ N) 4 ht).congr_deriv
          (modeRHS_four_eq P hg N hY t)) le_rfl).trans
        (by rw [modeState_zero, h2ToH1L_cosModeH2])
    rw [show galerkinW P g Y₀ (N + 1) =
        fun t ↦ galerkinW P g Y₀ N t + modeStrongW P g Y₀ N t
      from funext fun _ ↦ by rw [galerkinW_def, galerkinW_def, Finset.sum_range_succ],
      dtH1_add_u h1 h2' le_rfl, ih, hdt_single, Finset.sum_range_succ]

private lemma isStrongSolution_modeStrong {P : BresseParams} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (Y₀ : ℕ → ModeVec) (N : ℕ) :
    IsStrongSolution P g (Y₀ N 0 • sinModeH2 P.hL N) (Y₀ N 1 • sinModeH1 P.hL N)
      (Y₀ N 2 • cosModeH2 P.hL N) (Y₀ N 3 • cosModeH1 P.hL N) (Y₀ N 4 • cosModeH2 P.hL N)
      (Y₀ N 5 • cosModeH1 P.hL N) (modeStrongPhi P g Y₀ N) (modeStrongPsi P g Y₀ N)
      (modeStrongW P g Y₀ N) := by
  have hS2 := isStrongSolution_singleMode P hg N (Y₀ N 0) (Y₀ N 1) (Y₀ N 2) (Y₀ N 3)
    (Y₀ N 4) (Y₀ N 5)
  have hφ_eq : (fun τ ↦ modePhi P g N (Y₀ N 0) (Y₀ N 1) (Y₀ N 2) (Y₀ N 3) (Y₀ N 4)
      (Y₀ N 5) τ • sinModeH2 P.hL N) = modeStrongPhi P g Y₀ N :=
    funext fun τ ↦ ((modeStrongPhi_def P g Y₀ N τ).trans
      (by rw [modePhi_def, eq_mkModeVec (Y₀ N)])).symm
  have hψ_eq : (fun τ ↦ modePsi P g N (Y₀ N 0) (Y₀ N 1) (Y₀ N 2) (Y₀ N 3) (Y₀ N 4)
      (Y₀ N 5) τ • cosModeH2 P.hL N) = modeStrongPsi P g Y₀ N :=
    funext fun τ ↦ ((modeStrongPsi_def P g Y₀ N τ).trans
      (by rw [modePsi_def, eq_mkModeVec (Y₀ N)])).symm
  have hw_eq : (fun τ ↦ modeW P g N (Y₀ N 0) (Y₀ N 1) (Y₀ N 2) (Y₀ N 3) (Y₀ N 4)
      (Y₀ N 5) τ • cosModeH2 P.hL N) = modeStrongW P g Y₀ N :=
    funext fun τ ↦ ((modeStrongW_def P g Y₀ N τ).trans
      (by rw [modeW_def, eq_mkModeVec (Y₀ N)])).symm
  rw [hφ_eq, hψ_eq, hw_eq] at hS2
  exact hS2

private lemma dttL2_modeStrong_zero {P : BresseParams} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (Y₀ : ℕ → ModeVec) (N : ℕ) (j₀ j₁ : Fin 6)
    (e2 : SpaceH2 P.L) (e1 : SpaceH1 P.L) (e0 : SpaceL2 P.L)
    (he21 : h2ToH1L P.L e2 = e1) (he10 : h1ValL P.L e1 = e0)
    (f : ℝ → SpaceH2 P.L) (hf : ∀ τ, f τ = modeState P g N (Y₀ N) τ j₀ • e2)
    (hrhs : ∀ τ ≥ 0, HasDerivWithinAt (fun r ↦ modeState P g N (Y₀ N) r j₀)
      (modeState P g N (Y₀ N) τ j₁) (Ici 0) τ) :
    dttL2 f 0 = modeRHS P g N (modeState P g N (Y₀ N)) 0 j₁ • e0 := by
  have hdt : ∀ t ≥ 0, dtH1 f t = modeState P g N (Y₀ N) t j₁ • e1 := fun t ht ↦ by
    rw [funext hf]
    exact (dtH1_smul_const_u e2 hrhs ht).trans (by rw [he21])
  rw [dttL2_def, dtL2_def]
  have hd : HasDerivWithinAt (fun τ ↦ h1ValL P.L (dtH1 f τ))
      (modeRHS P g N (modeState P g N (Y₀ N)) 0 j₁ • e0) (Ici 0) 0 :=
    ((hasDerivWithinAt_modeState_coord P hg N (Y₀ N) j₁ le_rfl).smul_const e0).congr
      (fun τ hτ ↦ by rw [hdt τ hτ, map_smul, he10])
      (by rw [hdt 0 le_rfl, map_smul, he10])
  exact hd.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)

private lemma dttL2_galerkinPhi_zero {P : BresseParams} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (Y₀ : ℕ → ModeVec) (N : ℕ) :
    dttL2 (galerkinPhi P g Y₀ N) 0 =
      ∑ n ∈ Finset.range N, modeRHS P g n (modeState P g n (Y₀ n)) 0 1 • sinModeL2 P.hL n := by
  induction N with
  | zero =>
    have h0 : galerkinPhi P g Y₀ 0 = fun _ ↦ 0 :=
      funext fun _ ↦ by rw [galerkinPhi_def, Finset.range_zero, Finset.sum_empty]
    rw [h0, dttL2_zero_u, Finset.range_zero, Finset.sum_empty]
  | succ N ih =>
    have hS1 := isStrongSolution_galerkin (P := P) hg Y₀ N
    have hS2' := isStrongSolution_modeStrong (P := P) hg Y₀ N
    have hY := continuous_modeState P hg N (Y₀ N)
    have hdtt_single := dttL2_modeStrong_zero hg Y₀ N 0 1 (sinModeH2 P.hL N)
      (sinModeH1 P.hL N) (sinModeL2 P.hL N) (h2ToH1L_sinModeH2 P.hL N) (h1ValL_sinModeH1 P.hL N)
      (modeStrongPhi P g Y₀ N) (modeStrongPhi_def P g Y₀ N) fun τ hτ ↦
      (hasDerivWithinAt_modeState_coord P hg N (Y₀ N) 0 hτ).congr_deriv
        (modeRHS_zero_eq P hg N hY τ)
    rw [show galerkinPhi P g Y₀ (N + 1) =
        fun t ↦ galerkinPhi P g Y₀ N t + modeStrongPhi P g Y₀ N t
      from funext fun _ ↦ by rw [galerkinPhi_def, galerkinPhi_def, Finset.sum_range_succ],
      dttL2_add_u hS1.diff_φ hS2'.diff_φ hS1.diff2_φ hS2'.diff2_φ le_rfl,
      ih, hdtt_single, Finset.sum_range_succ]

private lemma dttL2_galerkinPsi_zero {P : BresseParams} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (Y₀ : ℕ → ModeVec) (N : ℕ) :
    dttL2 (galerkinPsi P g Y₀ N) 0 =
      ∑ n ∈ Finset.range N, modeRHS P g n (modeState P g n (Y₀ n)) 0 3 • cosModeL2 P.hL n := by
  induction N with
  | zero =>
    have h0 : galerkinPsi P g Y₀ 0 = fun _ ↦ 0 :=
      funext fun _ ↦ by rw [galerkinPsi_def, Finset.range_zero, Finset.sum_empty]
    rw [h0, dttL2_zero_u, Finset.range_zero, Finset.sum_empty]
  | succ N ih =>
    have hS1 := isStrongSolution_galerkin (P := P) hg Y₀ N
    have hS2' := isStrongSolution_modeStrong (P := P) hg Y₀ N
    have hY := continuous_modeState P hg N (Y₀ N)
    have hdtt_single := dttL2_modeStrong_zero hg Y₀ N 2 3 (cosModeH2 P.hL N)
      (cosModeH1 P.hL N) (cosModeL2 P.hL N) (h2ToH1L_cosModeH2 P.hL N) (h1ValL_cosModeH1 P.hL N)
      (modeStrongPsi P g Y₀ N) (modeStrongPsi_def P g Y₀ N) fun τ hτ ↦
      (hasDerivWithinAt_modeState_coord P hg N (Y₀ N) 2 hτ).congr_deriv
        (modeRHS_two_eq P hg N hY τ)
    rw [show galerkinPsi P g Y₀ (N + 1) =
        fun t ↦ galerkinPsi P g Y₀ N t + modeStrongPsi P g Y₀ N t
      from funext fun _ ↦ by rw [galerkinPsi_def, galerkinPsi_def, Finset.sum_range_succ],
      dttL2_add_u hS1.diff_ψ hS2'.diff_ψ hS1.diff2_ψ hS2'.diff2_ψ le_rfl,
      ih, hdtt_single, Finset.sum_range_succ]

private lemma dttL2_galerkinW_zero {P : BresseParams} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (Y₀ : ℕ → ModeVec) (N : ℕ) :
    dttL2 (galerkinW P g Y₀ N) 0 =
      ∑ n ∈ Finset.range N, modeRHS P g n (modeState P g n (Y₀ n)) 0 5 • cosModeL2 P.hL n := by
  induction N with
  | zero =>
    have h0 : galerkinW P g Y₀ 0 = fun _ ↦ 0 :=
      funext fun _ ↦ by rw [galerkinW_def, Finset.range_zero, Finset.sum_empty]
    rw [h0, dttL2_zero_u, Finset.range_zero, Finset.sum_empty]
  | succ N ih =>
    have hS1 := isStrongSolution_galerkin (P := P) hg Y₀ N
    have hS2' := isStrongSolution_modeStrong (P := P) hg Y₀ N
    have hY := continuous_modeState P hg N (Y₀ N)
    have hdtt_single := dttL2_modeStrong_zero hg Y₀ N 4 5 (cosModeH2 P.hL N)
      (cosModeH1 P.hL N) (cosModeL2 P.hL N) (h2ToH1L_cosModeH2 P.hL N) (h1ValL_cosModeH1 P.hL N)
      (modeStrongW P g Y₀ N) (modeStrongW_def P g Y₀ N) fun τ hτ ↦
      (hasDerivWithinAt_modeState_coord P hg N (Y₀ N) 4 hτ).congr_deriv
        (modeRHS_four_eq P hg N hY τ)
    rw [show galerkinW P g Y₀ (N + 1) =
        fun t ↦ galerkinW P g Y₀ N t + modeStrongW P g Y₀ N t
      from funext fun _ ↦ by rw [galerkinW_def, galerkinW_def, Finset.sum_range_succ],
      dttL2_add_u hS1.diff_w hS2'.diff_w hS1.diff2_w hS2'.diff2_w le_rfl,
      ih, hdtt_single, Finset.sum_range_succ]

private lemma one_add_sq_sq_le_two_mul_one_add_pow4 (ω : ℝ) :
    (1 + ω ^ 2) ^ 2 ≤ 2 * (1 + ω ^ 4) := by
  nlinarith [sq_nonneg (ω ^ 2 - 1)]

private lemma sq_le_one_add_pow4 (ω : ℝ) : ω ^ 2 ≤ 1 + ω ^ 4 := by
  nlinarith [sq_nonneg (ω ^ 2 - 1)]

private lemma add_sq_sq_three_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

private lemma modeRHS_zero_one_sq_le {P : BresseParams} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (n : ℕ) (Y₀ : ModeVec) :
    let ω := modeFreq P.L n
    let C₁ := 3 * (2 * (P.k₁ + P.l ^ 2 * P.k₃) ^ 2 + P.k₁ ^ 2 +
      (P.l * (P.k₁ + P.k₃)) ^ 2) / P.ρ₁ ^ 2
    (modeRHS P g n (modeState P g n Y₀) 0 1) ^ 2 ≤
      C₁ * (1 + ω ^ 4) * (Y₀ 0 ^ 2 + Y₀ 2 ^ 2 + Y₀ 4 ^ 2) := by
  dsimp only
  set ω := modeFreq P.L n
  rw [modeRHS_one_eq P hg n (continuous_modeState P hg n Y₀) 0, modeState_zero, div_pow]
  have h1 := add_sq_sq_three_le (-(P.k₁ * ω ^ 2 + P.l ^ 2 * P.k₃) * Y₀ 0)
    (-P.k₁ * ω * Y₀ 2) (-P.l * (P.k₁ + P.k₃) * ω * Y₀ 4)
  have hneg : (-(P.k₁ * ω ^ 2 + P.l ^ 2 * P.k₃) * Y₀ 0 - P.k₁ * ω * Y₀ 2 -
      P.l * (P.k₁ + P.k₃) * ω * Y₀ 4) ^ 2 ≤
      3 * ((P.k₁ * ω ^ 2 + P.l ^ 2 * P.k₃) ^ 2 * Y₀ 0 ^ 2 +
        (P.k₁ ^ 2 * ω ^ 2) * Y₀ 2 ^ 2 +
        ((P.l * (P.k₁ + P.k₃)) ^ 2 * ω ^ 2) * Y₀ 4 ^ 2) := by
    linarith only [h1,
      show (-(P.k₁ * ω ^ 2 + P.l ^ 2 * P.k₃) * Y₀ 0 - P.k₁ * ω * Y₀ 2 -
          P.l * (P.k₁ + P.k₃) * ω * Y₀ 4) =
        -(P.k₁ * ω ^ 2 + P.l ^ 2 * P.k₃) * Y₀ 0 + (-P.k₁ * ω * Y₀ 2) +
          (-P.l * (P.k₁ + P.k₃) * ω * Y₀ 4) by ring,
      show (-(P.k₁ * ω ^ 2 + P.l ^ 2 * P.k₃) * Y₀ 0) ^ 2 =
        (P.k₁ * ω ^ 2 + P.l ^ 2 * P.k₃) ^ 2 * Y₀ 0 ^ 2 by ring,
      show (-P.k₁ * ω * Y₀ 2) ^ 2 = (P.k₁ ^ 2 * ω ^ 2) * Y₀ 2 ^ 2 by ring,
      show (-P.l * (P.k₁ + P.k₃) * ω * Y₀ 4) ^ 2 =
        ((P.l * (P.k₁ + P.k₃)) ^ 2 * ω ^ 2) * Y₀ 4 ^ 2 by ring]
  have ha : (P.k₁ * ω ^ 2 + P.l ^ 2 * P.k₃) ^ 2 ≤
      2 * (P.k₁ + P.l ^ 2 * P.k₃) ^ 2 * (1 + ω ^ 4) := by
    have hs : P.k₁ * ω ^ 2 + P.l ^ 2 * P.k₃ ≤ (P.k₁ + P.l ^ 2 * P.k₃) * (1 + ω ^ 2) := by
      have hk := P.hk₁.le; have hk3 := P.hk₃.le; have hl := sq_nonneg P.l
      have h1_nn : 0 ≤ P.k₁ * 1 := mul_nonneg hk zero_le_one
      have h2_nn : 0 ≤ P.l ^ 2 * P.k₃ * ω ^ 2 := mul_nonneg (mul_nonneg hl hk3) (sq_nonneg ω)
      linarith only [h1_nn, h2_nn, show (P.k₁ + P.l ^ 2 * P.k₃) * (1 + ω ^ 2) =
        P.k₁ * ω ^ 2 + P.l ^ 2 * P.k₃ + P.k₁ * 1 + P.l ^ 2 * P.k₃ * ω ^ 2 by ring]
    have hnn : 0 ≤ P.k₁ * ω ^ 2 + P.l ^ 2 * P.k₃ := by
      have := P.hk₁; have := P.hk₃; positivity
    have hp := pow_le_pow_left₀ hnn hs 2
    rw [mul_pow] at hp
    exact hp.trans ((mul_le_mul_of_nonneg_left (one_add_sq_sq_le_two_mul_one_add_pow4 ω)
      (sq_nonneg _)).trans_eq (by ring))
  have hb : P.k₁ ^ 2 * ω ^ 2 ≤ P.k₁ ^ 2 * (1 + ω ^ 4) :=
    mul_le_mul_of_nonneg_left (sq_le_one_add_pow4 ω) (sq_nonneg _)
  have hc : (P.l * (P.k₁ + P.k₃)) ^ 2 * ω ^ 2 ≤ (P.l * (P.k₁ + P.k₃)) ^ 2 * (1 + ω ^ 4) :=
    mul_le_mul_of_nonneg_left (sq_le_one_add_pow4 ω) (sq_nonneg _)
  have ha0 := mul_le_mul_of_nonneg_right ha (sq_nonneg (Y₀ 0))
  have hb2 := mul_le_mul_of_nonneg_right hb (sq_nonneg (Y₀ 2))
  have hc4 := mul_le_mul_of_nonneg_right hc (sq_nonneg (Y₀ 4))
  have hω4 : 0 ≤ 1 + ω ^ 4 := by positivity
  have hsum : 2 * (P.k₁ + P.l ^ 2 * P.k₃) ^ 2 * (1 + ω ^ 4) * Y₀ 0 ^ 2 +
      P.k₁ ^ 2 * (1 + ω ^ 4) * Y₀ 2 ^ 2 +
      (P.l * (P.k₁ + P.k₃)) ^ 2 * (1 + ω ^ 4) * Y₀ 4 ^ 2 ≤
      (2 * (P.k₁ + P.l ^ 2 * P.k₃) ^ 2 + P.k₁ ^ 2 + (P.l * (P.k₁ + P.k₃)) ^ 2) *
        (1 + ω ^ 4) * (Y₀ 0 ^ 2 + Y₀ 2 ^ 2 + Y₀ 4 ^ 2) := by
    have hp1 : 0 ≤ 2 * (P.k₁ + P.l ^ 2 * P.k₃) ^ 2 * (1 + ω ^ 4) := by positivity
    have hp2 : 0 ≤ P.k₁ ^ 2 * (1 + ω ^ 4) := by positivity
    have hp3 : 0 ≤ (P.l * (P.k₁ + P.k₃)) ^ 2 * (1 + ω ^ 4) := by positivity
    nlinarith only [hp1, hp2, hp3, sq_nonneg (Y₀ 0), sq_nonneg (Y₀ 2), sq_nonneg (Y₀ 4)]
  refine div_le_of_le_mul₀ (sq_nonneg P.ρ₁) (by positivity) ?_
  calc (-(P.k₁ * ω ^ 2 + P.l ^ 2 * P.k₃) * Y₀ 0 - P.k₁ * ω * Y₀ 2 -
        P.l * (P.k₁ + P.k₃) * ω * Y₀ 4) ^ 2
      ≤ 3 * ((2 * (P.k₁ + P.l ^ 2 * P.k₃) ^ 2 + P.k₁ ^ 2 + (P.l * (P.k₁ + P.k₃)) ^ 2) *
          (1 + ω ^ 4) * (Y₀ 0 ^ 2 + Y₀ 2 ^ 2 + Y₀ 4 ^ 2)) := by
        linarith only [hneg, ha0, hb2, hc4, hsum]
    _ = (3 * (2 * (P.k₁ + P.l ^ 2 * P.k₃) ^ 2 + P.k₁ ^ 2 + (P.l * (P.k₁ + P.k₃)) ^ 2) / P.ρ₁ ^ 2) *
          (1 + ω ^ 4) * (Y₀ 0 ^ 2 + Y₀ 2 ^ 2 + Y₀ 4 ^ 2) * P.ρ₁ ^ 2 := by
        field_simp [P.hρ₁.ne']

private lemma modeRHS_zero_three_sq_le {P : BresseParams} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (n : ℕ) (Y₀ : ModeVec) :
    let ω := modeFreq P.L n
    let C₃ := 3 * (P.k₁ ^ 2 + 2 * (P.k₂ + P.k₁) ^ 2 + (P.l * P.k₁) ^ 2) / P.ρ₂ ^ 2
    (modeRHS P g n (modeState P g n Y₀) 0 3) ^ 2 ≤
      C₃ * (1 + ω ^ 4) * (Y₀ 0 ^ 2 + Y₀ 2 ^ 2 + Y₀ 4 ^ 2) := by
  dsimp only
  set ω := modeFreq P.L n
  rw [modeRHS_three_eq P hg n (continuous_modeState P hg n Y₀) le_rfl,
    intervalIntegral.integral_same, mul_zero, add_zero, modeState_zero, div_pow]
  have h1 := add_sq_sq_three_le (-P.k₁ * ω * Y₀ 0) (-(P.k₂ * ω ^ 2 + P.k₁) * Y₀ 2)
    (-P.l * P.k₁ * Y₀ 4)
  have hneg : (-P.k₁ * ω * Y₀ 0 - (P.k₂ * ω ^ 2 + P.k₁) * Y₀ 2 - P.l * P.k₁ * Y₀ 4) ^ 2 ≤
      3 * ((P.k₁ ^ 2 * ω ^ 2) * Y₀ 0 ^ 2 + (P.k₂ * ω ^ 2 + P.k₁) ^ 2 * Y₀ 2 ^ 2 +
        (P.l * P.k₁) ^ 2 * Y₀ 4 ^ 2) := by
    linarith only [h1,
      show (-P.k₁ * ω * Y₀ 0 - (P.k₂ * ω ^ 2 + P.k₁) * Y₀ 2 - P.l * P.k₁ * Y₀ 4) =
        (-P.k₁ * ω * Y₀ 0) + (-(P.k₂ * ω ^ 2 + P.k₁) * Y₀ 2) + (-P.l * P.k₁ * Y₀ 4) by ring,
      show (-P.k₁ * ω * Y₀ 0) ^ 2 = (P.k₁ ^ 2 * ω ^ 2) * Y₀ 0 ^ 2 by ring,
      show (-(P.k₂ * ω ^ 2 + P.k₁) * Y₀ 2) ^ 2 = (P.k₂ * ω ^ 2 + P.k₁) ^ 2 * Y₀ 2 ^ 2 by ring,
      show (-P.l * P.k₁ * Y₀ 4) ^ 2 = (P.l * P.k₁) ^ 2 * Y₀ 4 ^ 2 by ring]
  have ha : P.k₁ ^ 2 * ω ^ 2 ≤ P.k₁ ^ 2 * (1 + ω ^ 4) :=
    mul_le_mul_of_nonneg_left (sq_le_one_add_pow4 ω) (sq_nonneg _)
  have hb : (P.k₂ * ω ^ 2 + P.k₁) ^ 2 ≤ 2 * (P.k₂ + P.k₁) ^ 2 * (1 + ω ^ 4) := by
    have hs : P.k₂ * ω ^ 2 + P.k₁ ≤ (P.k₂ + P.k₁) * (1 + ω ^ 2) := by
      have hk2 := P.hk₂.le; have hk1 := P.hk₁.le
      have h1_nn : 0 ≤ P.k₂ * 1 := mul_nonneg hk2 zero_le_one
      have h2_nn : 0 ≤ P.k₁ * ω ^ 2 := mul_nonneg hk1 (sq_nonneg ω)
      linarith only [h1_nn, h2_nn, show (P.k₂ + P.k₁) * (1 + ω ^ 2) =
        P.k₂ * ω ^ 2 + P.k₁ + P.k₂ * 1 + P.k₁ * ω ^ 2 by ring]
    have hnn : 0 ≤ P.k₂ * ω ^ 2 + P.k₁ := by have := P.hk₂; have := P.hk₁; positivity
    have hp := pow_le_pow_left₀ hnn hs 2
    rw [mul_pow] at hp
    exact hp.trans ((mul_le_mul_of_nonneg_left (one_add_sq_sq_le_two_mul_one_add_pow4 ω)
      (sq_nonneg _)).trans_eq (by ring))
  have hc : (P.l * P.k₁) ^ 2 * 1 ≤ (P.l * P.k₁) ^ 2 * (1 + ω ^ 4) :=
    mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (ω ^ 2)]) (sq_nonneg _)
  have ha0 := mul_le_mul_of_nonneg_right ha (sq_nonneg (Y₀ 0))
  have hb2 := mul_le_mul_of_nonneg_right hb (sq_nonneg (Y₀ 2))
  have hc4 := mul_le_mul_of_nonneg_right (by simpa using hc) (sq_nonneg (Y₀ 4))
  have hsum : P.k₁ ^ 2 * (1 + ω ^ 4) * Y₀ 0 ^ 2 +
      2 * (P.k₂ + P.k₁) ^ 2 * (1 + ω ^ 4) * Y₀ 2 ^ 2 +
      (P.l * P.k₁) ^ 2 * (1 + ω ^ 4) * Y₀ 4 ^ 2 ≤
      (P.k₁ ^ 2 + 2 * (P.k₂ + P.k₁) ^ 2 + (P.l * P.k₁) ^ 2) *
        (1 + ω ^ 4) * (Y₀ 0 ^ 2 + Y₀ 2 ^ 2 + Y₀ 4 ^ 2) := by
    have hω4 : 0 ≤ 1 + ω ^ 4 := by positivity
    have hp1 : 0 ≤ P.k₁ ^ 2 * (1 + ω ^ 4) := by positivity
    have hp2 : 0 ≤ 2 * (P.k₂ + P.k₁) ^ 2 * (1 + ω ^ 4) := by positivity
    have hp3 : 0 ≤ (P.l * P.k₁) ^ 2 * (1 + ω ^ 4) := by positivity
    nlinarith only [hp1, hp2, hp3, sq_nonneg (Y₀ 0), sq_nonneg (Y₀ 2), sq_nonneg (Y₀ 4)]
  refine div_le_of_le_mul₀ (sq_nonneg P.ρ₂) (by positivity) ?_
  calc (-P.k₁ * ω * Y₀ 0 - (P.k₂ * ω ^ 2 + P.k₁) * Y₀ 2 - P.l * P.k₁ * Y₀ 4) ^ 2
      ≤ 3 * ((P.k₁ ^ 2 + 2 * (P.k₂ + P.k₁) ^ 2 + (P.l * P.k₁) ^ 2) *
          (1 + ω ^ 4) * (Y₀ 0 ^ 2 + Y₀ 2 ^ 2 + Y₀ 4 ^ 2)) := by
        linarith only [hneg, ha0, hb2, hc4, hsum]
    _ = (3 * (P.k₁ ^ 2 + 2 * (P.k₂ + P.k₁) ^ 2 + (P.l * P.k₁) ^ 2) / P.ρ₂ ^ 2) *
          (1 + ω ^ 4) * (Y₀ 0 ^ 2 + Y₀ 2 ^ 2 + Y₀ 4 ^ 2) * P.ρ₂ ^ 2 := by
        field_simp [P.hρ₂.ne']

private lemma modeRHS_zero_five_sq_le {P : BresseParams} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (n : ℕ) (Y₀ : ModeVec) :
    let ω := modeFreq P.L n
    let C₅ := 3 * ((P.l * (P.k₁ + P.k₃)) ^ 2 + (P.l * P.k₁) ^ 2 +
      2 * (P.k₃ + P.l ^ 2 * P.k₁) ^ 2) / P.ρ₁ ^ 2
    (modeRHS P g n (modeState P g n Y₀) 0 5) ^ 2 ≤
      C₅ * (1 + ω ^ 4) * (Y₀ 0 ^ 2 + Y₀ 2 ^ 2 + Y₀ 4 ^ 2) := by
  dsimp only
  set ω := modeFreq P.L n
  rw [modeRHS_five_eq P hg n (continuous_modeState P hg n Y₀) 0, modeState_zero, div_pow]
  have h1 := add_sq_sq_three_le (-P.l * (P.k₁ + P.k₃) * ω * Y₀ 0) (-P.l * P.k₁ * Y₀ 2)
    (-(P.k₃ * ω ^ 2 + P.l ^ 2 * P.k₁) * Y₀ 4)
  have hneg : (-P.l * (P.k₁ + P.k₃) * ω * Y₀ 0 - P.l * P.k₁ * Y₀ 2 -
      (P.k₃ * ω ^ 2 + P.l ^ 2 * P.k₁) * Y₀ 4) ^ 2 ≤
      3 * (((P.l * (P.k₁ + P.k₃)) ^ 2 * ω ^ 2) * Y₀ 0 ^ 2 +
        (P.l * P.k₁) ^ 2 * Y₀ 2 ^ 2 +
        (P.k₃ * ω ^ 2 + P.l ^ 2 * P.k₁) ^ 2 * Y₀ 4 ^ 2) := by
    linarith only [h1,
      show (-P.l * (P.k₁ + P.k₃) * ω * Y₀ 0 - P.l * P.k₁ * Y₀ 2 -
          (P.k₃ * ω ^ 2 + P.l ^ 2 * P.k₁) * Y₀ 4) =
        (-P.l * (P.k₁ + P.k₃) * ω * Y₀ 0) + (-P.l * P.k₁ * Y₀ 2) +
          (-(P.k₃ * ω ^ 2 + P.l ^ 2 * P.k₁) * Y₀ 4) by ring,
      show (-P.l * (P.k₁ + P.k₃) * ω * Y₀ 0) ^ 2 =
        ((P.l * (P.k₁ + P.k₃)) ^ 2 * ω ^ 2) * Y₀ 0 ^ 2 by ring,
      show (-P.l * P.k₁ * Y₀ 2) ^ 2 = (P.l * P.k₁) ^ 2 * Y₀ 2 ^ 2 by ring,
      show (-(P.k₃ * ω ^ 2 + P.l ^ 2 * P.k₁) * Y₀ 4) ^ 2 =
        (P.k₃ * ω ^ 2 + P.l ^ 2 * P.k₁) ^ 2 * Y₀ 4 ^ 2 by ring]
  have ha : (P.l * (P.k₁ + P.k₃)) ^ 2 * ω ^ 2 ≤ (P.l * (P.k₁ + P.k₃)) ^ 2 * (1 + ω ^ 4) :=
    mul_le_mul_of_nonneg_left (sq_le_one_add_pow4 ω) (sq_nonneg _)
  have hb : (P.l * P.k₁) ^ 2 * 1 ≤ (P.l * P.k₁) ^ 2 * (1 + ω ^ 4) :=
    mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (ω ^ 2)]) (sq_nonneg _)
  have hc : (P.k₃ * ω ^ 2 + P.l ^ 2 * P.k₁) ^ 2 ≤
      2 * (P.k₃ + P.l ^ 2 * P.k₁) ^ 2 * (1 + ω ^ 4) := by
    have hs : P.k₃ * ω ^ 2 + P.l ^ 2 * P.k₁ ≤ (P.k₃ + P.l ^ 2 * P.k₁) * (1 + ω ^ 2) := by
      have hk3 := P.hk₃.le; have hk1 := P.hk₁.le; have hl := sq_nonneg P.l
      have h1_nn : 0 ≤ P.k₃ * 1 := mul_nonneg hk3 zero_le_one
      have h2_nn : 0 ≤ P.l ^ 2 * P.k₁ * ω ^ 2 := mul_nonneg (mul_nonneg hl hk1) (sq_nonneg ω)
      linarith only [h1_nn, h2_nn, show (P.k₃ + P.l ^ 2 * P.k₁) * (1 + ω ^ 2) =
        P.k₃ * ω ^ 2 + P.l ^ 2 * P.k₁ + P.k₃ * 1 + P.l ^ 2 * P.k₁ * ω ^ 2 by ring]
    have hnn : 0 ≤ P.k₃ * ω ^ 2 + P.l ^ 2 * P.k₁ := by
      have := P.hk₃; have := P.hk₁; positivity
    have hp := pow_le_pow_left₀ hnn hs 2
    rw [mul_pow] at hp
    exact hp.trans ((mul_le_mul_of_nonneg_left (one_add_sq_sq_le_two_mul_one_add_pow4 ω)
      (sq_nonneg _)).trans_eq (by ring))
  have ha0 := mul_le_mul_of_nonneg_right ha (sq_nonneg (Y₀ 0))
  have hb2 := mul_le_mul_of_nonneg_right (by simpa using hb) (sq_nonneg (Y₀ 2))
  have hc4 := mul_le_mul_of_nonneg_right hc (sq_nonneg (Y₀ 4))
  have hsum : (P.l * (P.k₁ + P.k₃)) ^ 2 * (1 + ω ^ 4) * Y₀ 0 ^ 2 +
      (P.l * P.k₁) ^ 2 * (1 + ω ^ 4) * Y₀ 2 ^ 2 +
      2 * (P.k₃ + P.l ^ 2 * P.k₁) ^ 2 * (1 + ω ^ 4) * Y₀ 4 ^ 2 ≤
      ((P.l * (P.k₁ + P.k₃)) ^ 2 + (P.l * P.k₁) ^ 2 + 2 * (P.k₃ + P.l ^ 2 * P.k₁) ^ 2) *
        (1 + ω ^ 4) * (Y₀ 0 ^ 2 + Y₀ 2 ^ 2 + Y₀ 4 ^ 2) := by
    have hω4 : 0 ≤ 1 + ω ^ 4 := by positivity
    have hp1 : 0 ≤ (P.l * (P.k₁ + P.k₃)) ^ 2 * (1 + ω ^ 4) := by positivity
    have hp2 : 0 ≤ (P.l * P.k₁) ^ 2 * (1 + ω ^ 4) := by positivity
    have hp3 : 0 ≤ 2 * (P.k₃ + P.l ^ 2 * P.k₁) ^ 2 * (1 + ω ^ 4) := by positivity
    nlinarith only [hp1, hp2, hp3, sq_nonneg (Y₀ 0), sq_nonneg (Y₀ 2), sq_nonneg (Y₀ 4)]
  refine div_le_of_le_mul₀ (sq_nonneg P.ρ₁) (by positivity) ?_
  calc (-P.l * (P.k₁ + P.k₃) * ω * Y₀ 0 - P.l * P.k₁ * Y₀ 2 -
        (P.k₃ * ω ^ 2 + P.l ^ 2 * P.k₁) * Y₀ 4) ^ 2
      ≤ 3 * (((P.l * (P.k₁ + P.k₃)) ^ 2 + (P.l * P.k₁) ^ 2 +
            2 * (P.k₃ + P.l ^ 2 * P.k₁) ^ 2) *
          (1 + ω ^ 4) * (Y₀ 0 ^ 2 + Y₀ 2 ^ 2 + Y₀ 4 ^ 2)) := by
        linarith only [hneg, ha0, hb2, hc4, hsum]
    _ = (3 * ((P.l * (P.k₁ + P.k₃)) ^ 2 + (P.l * P.k₁) ^ 2 +
            2 * (P.k₃ + P.l ^ 2 * P.k₁) ^ 2) / P.ρ₁ ^ 2) *
          (1 + ω ^ 4) * (Y₀ 0 ^ 2 + Y₀ 2 ^ 2 + Y₀ 4 ^ 2) * P.ρ₁ ^ 2 := by
        field_simp [P.hρ₁.ne']

private lemma h1ValL_norm_sq_le {L : ℝ} (u : SpaceH1 L) : ‖h1ValL L u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, ← h1ValL_apply]
  linarith [sq_nonneg ‖TauCeti.W1p.gradient u‖]

private lemma h1DerivL_norm_sq_le {L : ℝ} (u : SpaceH1 L) : ‖h1DerivL L u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, ← h1DerivL_apply]
  linarith [sq_nonneg ‖TauCeti.W1p.value u‖]

private lemma energyStar_zero_combine {P : BresseParams}
    {C₁ C₃ C₅ S_even S_odd K_even K_odd : ℝ}
    {vφ vψ vw : SpaceH1 P.L} {aφ aψ aw hpsi : SpaceL2 P.L}
    (hK_even : K_even = (1 / 2 : ℝ) * (P.ρ₁ * C₁ + P.ρ₂ * C₃ + P.ρ₁ * C₅) + 1)
    (hK_odd : K_odd = (1 / 2 : ℝ) * (P.k₂ + 2 * P.k₃ + 3 * P.k₁ +
      (2 * P.k₃ + 3 * P.k₁) * P.l ^ 2 + 3 * P.k₁))
    (hdtt_φ : ‖aφ‖ ^ 2 ≤ C₁ * S_even) (hdtt_ψ : ‖aψ‖ ^ 2 ≤ C₃ * S_even)
    (hdtt_w : ‖aw‖ ^ 2 ≤ C₅ * S_even) (hdtφ_sq : ‖vφ‖ ^ 2 ≤ S_odd)
    (hdtψ_sq : ‖vψ‖ ^ 2 ≤ S_odd) (hdtw_sq : ‖vw‖ ^ 2 ≤ S_odd)
    (hψxx : ‖hpsi‖ ^ 2 ≤ S_even) :
    (1 / 2 : ℝ) *
        (P.ρ₁ * ‖aφ‖ ^ 2 + P.ρ₂ * ‖aψ‖ ^ 2 + P.ρ₁ * ‖aw‖ ^ 2 +
          P.k₂ * ‖h1DerivL P.L vψ‖ ^ 2 +
          P.k₃ * ‖h1DerivL P.L vw - P.l • h1ValL P.L vφ‖ ^ 2 +
          P.k₁ * ‖h1DerivL P.L vφ + h1ValL P.L vψ + P.l • h1ValL P.L vw‖ ^ 2) +
        ‖hpsi‖ ^ 2 ≤ K_even * S_even + K_odd * S_odd := by
  have h_bend : ‖h1DerivL P.L vψ‖ ^ 2 ≤ ‖vψ‖ ^ 2 := h1DerivL_norm_sq_le vψ
  have h_ax : ‖h1DerivL P.L vw - P.l • h1ValL P.L vφ‖ ^ 2 ≤
      2 * ‖vw‖ ^ 2 + 2 * P.l ^ 2 * ‖vφ‖ ^ 2 := by
    have htri := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le (h1DerivL P.L vw) (P.l • h1ValL P.L vφ)) 2
    rw [norm_smul, Real.norm_of_nonneg P.hl.le] at htri
    have h2 : (‖h1DerivL P.L vw‖ + P.l * ‖h1ValL P.L vφ‖) ^ 2 ≤
        2 * ‖h1DerivL P.L vw‖ ^ 2 + 2 * P.l ^ 2 * ‖h1ValL P.L vφ‖ ^ 2 := by
      nlinarith only [sq_nonneg (‖h1DerivL P.L vw‖ - P.l * ‖h1ValL P.L vφ‖)]
    linarith only [htri, h2,
      mul_le_mul_of_nonneg_left (h1DerivL_norm_sq_le vw) (zero_le_two : (0 : ℝ) ≤ 2),
      mul_le_mul_of_nonneg_left (h1ValL_norm_sq_le vφ) (by positivity : 0 ≤ 2 * P.l ^ 2)]
  have h_sh : ‖h1DerivL P.L vφ + h1ValL P.L vψ + P.l • h1ValL P.L vw‖ ^ 2 ≤
      3 * ‖vφ‖ ^ 2 + 3 * ‖vψ‖ ^ 2 + 3 * P.l ^ 2 * ‖vw‖ ^ 2 := by
    have := P.hl
    have htri := pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le (h1DerivL P.L vφ + h1ValL P.L vψ) (P.l • h1ValL P.L vw)) 2
    have htri2 := norm_add_le (h1DerivL P.L vφ) (h1ValL P.L vψ)
    rw [norm_smul, Real.norm_of_nonneg P.hl.le] at htri
    have htri' : ‖h1DerivL P.L vφ + h1ValL P.L vψ + P.l • h1ValL P.L vw‖ ^ 2 ≤
        (‖h1DerivL P.L vφ‖ + ‖h1ValL P.L vψ‖ + P.l * ‖h1ValL P.L vw‖) ^ 2 :=
      htri.trans (pow_le_pow_left₀ (by positivity) (by linarith only [htri2]) 2)
    have h3 := add_sq_sq_three_le
      ‖h1DerivL P.L vφ‖ ‖h1ValL P.L vψ‖ (P.l * ‖h1ValL P.L vw‖)
    rw [mul_pow] at h3
    linarith only [htri', h3,
      mul_le_mul_of_nonneg_left (h1DerivL_norm_sq_le vφ) (by positivity : 0 ≤ (3 : ℝ)),
      mul_le_mul_of_nonneg_left (h1ValL_norm_sq_le vψ) (by positivity : 0 ≤ (3 : ℝ)),
      mul_le_mul_of_nonneg_left (h1ValL_norm_sq_le vw) (by positivity : 0 ≤ 3 * P.l ^ 2)]
  have m1 := mul_le_mul_of_nonneg_left hdtt_φ P.hρ₁.le
  have m2 := mul_le_mul_of_nonneg_left hdtt_ψ P.hρ₂.le
  have m3 := mul_le_mul_of_nonneg_left hdtt_w P.hρ₁.le
  have m4 := mul_le_mul_of_nonneg_left (h_bend.trans hdtψ_sq) P.hk₂.le
  have m5 := mul_le_mul_of_nonneg_left (h_ax.trans
    (show 2 * ‖vw‖ ^ 2 + 2 * P.l ^ 2 * ‖vφ‖ ^ 2 ≤ 2 * S_odd + 2 * P.l ^ 2 * S_odd by
      linarith only [mul_le_mul_of_nonneg_left hdtw_sq (zero_le_two : (0 : ℝ) ≤ 2),
        mul_le_mul_of_nonneg_left hdtφ_sq (by positivity : 0 ≤ 2 * P.l ^ 2)])) P.hk₃.le
  have m6 := mul_le_mul_of_nonneg_left (h_sh.trans
    (show 3 * ‖vφ‖ ^ 2 + 3 * ‖vψ‖ ^ 2 + 3 * P.l ^ 2 * ‖vw‖ ^ 2 ≤
        3 * S_odd + 3 * S_odd + 3 * P.l ^ 2 * S_odd by
      linarith only [mul_le_mul_of_nonneg_left hdtφ_sq (by positivity : 0 ≤ (3 : ℝ)),
        mul_le_mul_of_nonneg_left hdtψ_sq (by positivity : 0 ≤ (3 : ℝ)),
        mul_le_mul_of_nonneg_left hdtw_sq (by positivity : 0 ≤ 3 * P.l ^ 2)])) P.hk₁.le
  have h_eq : (1 / 2 : ℝ) * (P.ρ₁ * (C₁ * S_even) + P.ρ₂ * (C₃ * S_even) +
        P.ρ₁ * (C₅ * S_even)) +
      (1 / 2 : ℝ) * (P.k₂ * S_odd + P.k₃ * (2 * S_odd + 2 * P.l ^ 2 * S_odd) +
        P.k₁ * (3 * S_odd + 3 * S_odd + 3 * P.l ^ 2 * S_odd)) + S_even =
      K_even * S_even + K_odd * S_odd := by
    rw [hK_even, hK_odd]; ring
  linarith only [m1, m2, m3, m4, m5, m6, hψxx, h_eq]

/-- Uniform-in-`N` upper bound on the initial second-order energy and Hessian norm
`E_{*,N}(0) + ‖ψ_{N,0}''‖²` for Galerkin truncations of any strong solution of `(P)`. -/
theorem galerkin_initial_energyStar_le {P : BresseParams} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0))
    {φ₀ : SpaceH2 P.L} {φ₁ : SpaceH1 P.L}
    {ψ₀ : SpaceH2 P.L} {ψ₁ : SpaceH1 P.L}
    {w₀ : SpaceH2 P.L} {w₁ : SpaceH1 P.L}
    {φ ψ w : ℝ → SpaceH2 P.L}
    (hS : IsStrongSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w) :
    let Y₀ := initialModalState P (h2ToH1L P.L φ₀) (h1ValL P.L φ₁)
      (h2ToH1L P.L ψ₀) (h1ValL P.L ψ₁) (h2ToH1L P.L w₀) (h1ValL P.L w₁)
    ∃ EStar₀_bd : ℝ, 0 ≤ EStar₀_bd ∧ ∀ N : ℕ,
      energyStar P g (galerkinPhi P g Y₀ N) (galerkinPsi P g Y₀ N) (galerkinW P g Y₀ N) 0 +
        ‖h2Deriv2L P.L (∑ n ∈ Finset.range N, Y₀ n 2 • cosModeH2 P.hL n)‖ ^ 2 ≤ EStar₀_bd := by
  dsimp only
  let Y₀ := initialModalState P (h2ToH1L P.L φ₀) (h1ValL P.L φ₁)
    (h2ToH1L P.L ψ₀) (h1ValL P.L ψ₁) (h2ToH1L P.L w₀) (h1ValL P.L w₁)
  have hφ₀ : φ₀ ∈ DirichletH2 P.L := hS.ic_φ ▸ hS.mem_φ 0 le_rfl
  have hφ₁ : φ₁ ∈ DirichletH1 P.L := hS.ic_φt ▸ hS.mem_dt_φ 0 le_rfl
  have hψ₀ : ψ₀ ∈ MeanZeroNeumannH2 P.L := hS.ic_ψ ▸ hS.mem_ψ 0 le_rfl
  have hψ₁ : ψ₁ ∈ MeanZeroH1 P.L := hS.ic_ψt ▸ hS.mem_dt_ψ 0 le_rfl
  have hw₀ : w₀ ∈ MeanZeroNeumannH2 P.L := hS.ic_w ▸ hS.mem_w 0 le_rfl
  have hw₁ : w₁ ∈ MeanZeroH1 P.L := hS.ic_wt ▸ hS.mem_dt_w 0 le_rfl
  have hsum := summable_initialModalState_strong hφ₀ hφ₁ hψ₀ hψ₁ hw₀ hw₁
  let C₁ : ℝ := 3 * (2 * (P.k₁ + P.l ^ 2 * P.k₃) ^ 2 + P.k₁ ^ 2 +
    (P.l * (P.k₁ + P.k₃)) ^ 2) / P.ρ₁ ^ 2
  let C₃ : ℝ := 3 * (P.k₁ ^ 2 + 2 * (P.k₂ + P.k₁) ^ 2 + (P.l * P.k₁) ^ 2) / P.ρ₂ ^ 2
  let C₅ : ℝ := 3 * ((P.l * (P.k₁ + P.k₃)) ^ 2 + (P.l * P.k₁) ^ 2 +
    2 * (P.k₃ + P.l ^ 2 * P.k₁) ^ 2) / P.ρ₁ ^ 2
  let K_even : ℝ := (1 / 2 : ℝ) * (P.ρ₁ * C₁ + P.ρ₂ * C₃ + P.ρ₁ * C₅) + 1
  let K_odd : ℝ := (1 / 2 : ℝ) * (P.k₂ + 2 * P.k₃ + 3 * P.k₁ +
    (2 * P.k₃ + 3 * P.k₁) * P.l ^ 2 + 3 * P.k₁)
  let K : ℝ := max K_even K_odd
  have hK_nn : 0 ≤ K := by
    have := P.hk₁; have := P.hk₂; have := P.hk₃; have := P.hρ₁; have := P.hρ₂
    exact le_trans (by positivity) (le_max_left K_even K_odd)
  let S : ℝ := ∑' n : ℕ,
    ((1 + modeFreq P.L n ^ 4) * (Y₀ n 0 ^ 2 + Y₀ n 2 ^ 2 + Y₀ n 4 ^ 2) +
      (1 + modeFreq P.L n ^ 2) * (Y₀ n 1 ^ 2 + Y₀ n 3 ^ 2 + Y₀ n 5 ^ 2))
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  refine ⟨K * S, mul_nonneg hK_nn hS_nn, fun N ↦ ?_⟩
  rw [energyStar_def, energy_def, ← dttL2_def, ← dttL2_def, ← dttL2_def,
    intervalIntegral.integral_same, sub_zero, memoryConv_zero, mul_zero, add_zero]
  rw [dttL2_galerkinPhi_zero hg, dttL2_galerkinPsi_zero hg, dttL2_galerkinW_zero hg,
    dtH1_galerkinPhi_zero hg, dtH1_galerkinPsi_zero hg, dtH1_galerkinW_zero hg]
  let S_even := ∑ n ∈ Finset.range N,
    (1 + modeFreq P.L n ^ 4) * (Y₀ n 0 ^ 2 + Y₀ n 2 ^ 2 + Y₀ n 4 ^ 2)
  let S_odd := ∑ n ∈ Finset.range N,
    (1 + modeFreq P.L n ^ 2) * (Y₀ n 1 ^ 2 + Y₀ n 3 ^ 2 + Y₀ n 5 ^ 2)
  have hdtt_φ : ‖∑ n ∈ Finset.range N,
      modeRHS P g n (modeState P g n (Y₀ n)) 0 1 • sinModeL2 P.hL n‖ ^ 2 ≤ C₁ * S_even := by
    dsimp only [S_even]
    rw [norm_finset_sum_sq_of_pairwise_orthog (fun m n hmn ↦ by
      dsimp only; rw [inner_smul_left, inner_smul_right, (orthonormal_sinModeL2 P.hL).2 hmn]; simp),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [norm_smul, (orthonormal_sinModeL2 P.hL).1 n, mul_one, Real.norm_eq_abs, sq_abs, ← mul_assoc]
    exact modeRHS_zero_one_sq_le hg n (Y₀ n)
  have hdtt_ψ : ‖∑ n ∈ Finset.range N,
      modeRHS P g n (modeState P g n (Y₀ n)) 0 3 • cosModeL2 P.hL n‖ ^ 2 ≤ C₃ * S_even := by
    dsimp only [S_even]
    rw [norm_finset_sum_sq_of_pairwise_orthog (fun m n hmn ↦ by
      dsimp only; rw [inner_smul_left, inner_smul_right, (orthonormal_cosModeL2 P.hL).2 hmn]; simp),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [norm_smul, (orthonormal_cosModeL2 P.hL).1 n, mul_one, Real.norm_eq_abs, sq_abs, ← mul_assoc]
    exact modeRHS_zero_three_sq_le hg n (Y₀ n)
  have hdtt_w : ‖∑ n ∈ Finset.range N,
      modeRHS P g n (modeState P g n (Y₀ n)) 0 5 • cosModeL2 P.hL n‖ ^ 2 ≤ C₅ * S_even := by
    dsimp only [S_even]
    rw [norm_finset_sum_sq_of_pairwise_orthog (fun m n hmn ↦ by
      dsimp only; rw [inner_smul_left, inner_smul_right, (orthonormal_cosModeL2 P.hL).2 hmn]; simp),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [norm_smul, (orthonormal_cosModeL2 P.hL).1 n, mul_one, Real.norm_eq_abs, sq_abs, ← mul_assoc]
    exact modeRHS_zero_five_sq_le hg n (Y₀ n)
  have hdtφ_sq : ‖∑ n ∈ Finset.range N, Y₀ n 1 • sinModeH1 P.hL n‖ ^ 2 ≤ S_odd := by
    dsimp only [S_odd]
    rw [norm_finset_sum_sq_h1_sin P.hL]
    refine Finset.sum_le_sum fun n _ ↦
      mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (Y₀ n 3), sq_nonneg (Y₀ n 5)])
        (by positivity)
  have hdtψ_sq : ‖∑ n ∈ Finset.range N, Y₀ n 3 • cosModeH1 P.hL n‖ ^ 2 ≤ S_odd := by
    dsimp only [S_odd]
    rw [norm_finset_sum_sq_h1_cos P.hL]
    refine Finset.sum_le_sum fun n _ ↦
      mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (Y₀ n 1), sq_nonneg (Y₀ n 5)])
        (by positivity)
  have hdtw_sq : ‖∑ n ∈ Finset.range N, Y₀ n 5 • cosModeH1 P.hL n‖ ^ 2 ≤ S_odd := by
    dsimp only [S_odd]
    rw [norm_finset_sum_sq_h1_cos P.hL]
    refine Finset.sum_le_sum fun n _ ↦
      mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (Y₀ n 1), sq_nonneg (Y₀ n 3)])
        (by positivity)
  have hψxx : ‖h2Deriv2L P.L (∑ n ∈ Finset.range N, Y₀ n 2 • cosModeH2 P.hL n)‖ ^ 2 ≤ S_even := by
    dsimp only [S_even]
    rw [map_sum]
    simp_rw [map_smul, h2Deriv2L_cosModeH2 P.hL, smul_smul]
    rw [norm_finset_sum_sq_of_pairwise_orthog (fun m n hmn ↦ by
      dsimp only; rw [inner_smul_left, inner_smul_right, (orthonormal_cosModeL2 P.hL).2 hmn]; simp)]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [norm_smul, (orthonormal_cosModeL2 P.hL).1 n, mul_one, Real.norm_eq_abs, sq_abs]
    have h1 : (Y₀ n 2 * -(modeFreq P.L n ^ 2)) ^ 2 = modeFreq P.L n ^ 4 * Y₀ n 2 ^ 2 := by ring
    rw [h1]
    exact mul_le_mul (by linarith [zero_le_one' ℝ])
      (by linarith [sq_nonneg (Y₀ n 0), sq_nonneg (Y₀ n 4)]) (sq_nonneg _) (by positivity)
  have hcomb := energyStar_zero_combine (K_even := K_even) (K_odd := K_odd) rfl rfl
    hdtt_φ hdtt_ψ hdtt_w hdtφ_sq hdtψ_sq hdtw_sq hψxx
  have hS_even_nn : 0 ≤ S_even := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hS_odd_nn : 0 ≤ S_odd := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hsum_le : S_even + S_odd ≤ S := by
    dsimp only [S_even, S_odd, S]
    rw [← Finset.sum_add_distrib]
    exact hsum.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity)
  calc _ ≤ K_even * S_even + K_odd * S_odd := hcomb
    _ ≤ K * S_even + K * S_odd := by
        linarith only [mul_le_mul_of_nonneg_right (le_max_left K_even K_odd) hS_even_nn,
          mul_le_mul_of_nonneg_right (le_max_right K_even K_odd) hS_odd_nn]
    _ = K * (S_even + S_odd) := by ring
    _ ≤ K * S := mul_le_mul_of_nonneg_left hsum_le hK_nn

end Papers.arxiv_2102_12590
end
