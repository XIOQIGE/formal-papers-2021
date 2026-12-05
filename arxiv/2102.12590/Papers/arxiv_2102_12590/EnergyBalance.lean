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

public import Papers.arxiv_2102_12590.WeakWellPosedness

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# First-Order Energy Dissipation Identity and Monotonicity (`arXiv:2102.12590v1`, Lemma 2.2)

This module formalizes **Lemma 2.2** (`\label{l2s2}`, `\eqref{e2s2}`, `main.tex:431-452`):
1. `Papers.«arxiv-2102.12590».hasDerivWithinAt_energy_strong`: along any strong solution of `(P)`
   on `[0, ∞)`, `E(t)` is right-differentiable with derivative
   `E'(t) = -(1 / 2) g(t) ‖ψ_x(t)‖² + (1 / 2) (g' ∘ ψ_x)(t) ≤ 0`.
2. `Papers.«arxiv-2102.12590».antitoneOn_energy_strong`: monotonicity `E(t₂) ≤ E(t₁)` for
   `0 ≤ t₁ ≤ t₂` along strong solutions.
3. `Papers.«arxiv-2102.12590».antitoneOn_energy_weak`: monotonicity `E(t₂) ≤ E(t₁)` for
   `0 ≤ t₁ ≤ t₂` along arbitrary weak solutions, deduced by uniform-on-`[0, T]` Galerkin
   approximation (`exists_galerkin_strongSolution_approx`).
4. `Papers.«arxiv-2102.12590».energy_le_energy_zero_strong` and `energy_le_energy_zero_weak`:
   energy bound `E(t) ≤ E(0)` for all `t ≥ 0`.
-/

public section

namespace Papers.arxiv_2102_12590

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace ENNReal Topology

/-! ### 1. Right-Sided Time Derivative of `(g ∘ v)(t)` and `E(t)` (`\label{l2s2}`) -/

private noncomputable def gExtEB (g : ℝ → ℝ) (u : ℝ) : ℝ := g (max u 0)

private lemma continuous_gExtEB {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) :
    Continuous (gExtEB g) :=
  hg.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ 0

private lemma gExtEB_of_nonneg (g : ℝ → ℝ) {u : ℝ} (hu : 0 ≤ u) : gExtEB g u = g u := by
  simp [gExtEB, max_eq_left hu]

private lemma hasDerivWithinAt_norm_sq_eb {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : ℝ → E} {u' : E} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun τ ↦ ‖u τ‖ ^ 2) (2 * ⟪u', u t⟫_ℝ) s t := by
  have hd : HasDerivWithinAt (fun τ ↦ ⟪u τ, u τ⟫_ℝ) (⟪u t, u'⟫_ℝ + ⟪u', u t⟫_ℝ) s t :=
    hu.inner ℝ hu
  refine (hd.congr (fun τ _ ↦ (real_inner_self_eq_norm_sq (u τ)).symm)
    (real_inner_self_eq_norm_sq (u t)).symm).congr_deriv ?_
  rw [real_inner_comm (u t) u']; ring

private lemma hilbert_memoryConv_hasDerivWithinAt_eb {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {v v' : ℝ → H}
    (hv : ContinuousOn v (Ici 0)) (hv' : ContinuousOn v' (Ici 0))
    (hdv : ∀ t ≥ 0, HasDerivWithinAt v (v' t) (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, g (τ - s) * ‖v τ - v s‖ ^ 2)
      ((∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) * ‖v t - v s‖ ^ 2) +
        2 * ⟪v' t, ∫ s in (0 : ℝ)..t, g (t - s) • (v t - v s)⟫_ℝ) (Ici 0) t := by
  set T := t + 1
  have h0T : (0 : ℝ) ≤ T := by linarith
  let vE : ℝ → H := fun s ↦ if 0 ≤ s then v s else v 0 + s • v' 0
  let vE' : ℝ → H := fun s ↦ if 0 ≤ s then v' s else v' 0
  have hvE_cont : Continuous vE := by
    have hIic : ContinuousOn vE (Iic 0) :=
      ((continuousOn_const (c := v 0)).add
        (continuousOn_id.smul (continuousOn_const (c := v' 0)))).congr
        fun s (hs : s ≤ 0) ↦ by
          rcases eq_or_lt_of_le hs with rfl | hlt
          · simp [vE]
          · simp [vE, not_le.mpr hlt]
    have hIci : ContinuousOn vE (Ici 0) := hv.congr fun s (hs : 0 ≤ s) ↦ by simp [vE, hs]
    exact continuous_iff_continuousAt.mpr fun s ↦ by
      rcases lt_trichotomy s 0 with hlt | rfl | hgt
      · exact (hIic s hlt.le).continuousAt (Iic_mem_nhds hlt)
      · exact continuousAt_iff_continuous_left_right.mpr ⟨hIic 0 le_rfl, hIci 0 le_rfl⟩
      · exact (hIci s hgt.le).continuousAt (Ici_mem_nhds hgt)
  have hvE'_cont : Continuous vE' := by
    have hIic : ContinuousOn vE' (Iic 0) :=
      (continuousOn_const (c := v' 0)).congr fun s (hs : s ≤ 0) ↦ by
        rcases eq_or_lt_of_le hs with rfl | hlt
        · simp [vE']
        · simp [vE', not_le.mpr hlt]
    have hIci : ContinuousOn vE' (Ici 0) := hv'.congr fun s (hs : 0 ≤ s) ↦ by simp [vE', hs]
    exact continuous_iff_continuousAt.mpr fun s ↦ by
      rcases lt_trichotomy s 0 with hlt | rfl | hgt
      · exact (hIic s hlt.le).continuousAt (Iic_mem_nhds hlt)
      · exact continuousAt_iff_continuous_left_right.mpr ⟨hIic 0 le_rfl, hIci 0 le_rfl⟩
      · exact (hIci s hgt.le).continuousAt (Ici_mem_nhds hgt)
  have hdvE : ∀ s, HasDerivAt vE (vE' s) s := by
    intro s
    rcases lt_trichotomy s 0 with hlt | rfl | hgt
    · have h0 : HasDerivAt (fun x : ℝ ↦ v 0 + x • v' 0) (v' 0) s := by
        simpa using ((hasDerivAt_id s).smul_const (v' 0)).const_add (v 0)
      have hev : vE =ᶠ[𝓝 s] fun x : ℝ ↦ v 0 + x • v' 0 := by
        filter_upwards [Iio_mem_nhds hlt] with x (hx : x < 0)
        simp [vE, not_le.mpr hx]
      simpa [vE', not_le.mpr hlt] using h0.congr_of_eventuallyEq hev
    · have h_ici : HasDerivWithinAt vE (vE' 0) (Ici 0) 0 := by
        simpa [vE'] using (hdv 0 le_rfl).congr
          (fun x (hx : 0 ≤ x) ↦ by simp [vE, hx]) (by simp [vE])
      have h_iic : HasDerivWithinAt vE (vE' 0) (Iic 0) 0 := by
        have h0 : HasDerivWithinAt (fun x : ℝ ↦ v 0 + x • v' 0) (v' 0) (Iic 0) 0 := by
          simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (v' 0)).const_add (v 0)).hasDerivWithinAt
        simpa [vE'] using h0.congr (fun x (hx : x ≤ 0) ↦ by
          rcases eq_or_lt_of_le hx with rfl | hlt
          · simp [vE]
          · simp [vE, not_le.mpr hlt]) (by simp [vE])
      have hunion := h_ici.union h_iic
      rw [Ici_union_Iic, hasDerivWithinAt_univ] at hunion
      exact hunion
    · have hev : vE =ᶠ[𝓝 s] v := by
        filter_upwards [Ioi_mem_nhds hgt] with x (hx : 0 < x)
        simp [vE, hx.le]
      simpa [vE', hgt.le] using ((hdv s hgt.le).hasDerivAt (Ici_mem_nhds hgt)).congr_of_eventuallyEq
        hev
  let F : ℝ → ℝ → ℝ := fun u τ ↦ gExtEB g u * ‖vE τ - vE (τ - u)‖ ^ 2
  let Ft : ℝ → ℝ → ℝ := fun u τ ↦
    gExtEB g u * (2 * ⟪vE' τ - vE' (τ - u), vE τ - vE (τ - u)⟫_ℝ)
  have hF_cont : Continuous F.uncurry :=
    ((continuous_gExtEB hA1.continuousOn).comp continuous_fst).mul
      (((hvE_cont.comp continuous_snd).sub
        (hvE_cont.comp (continuous_snd.sub continuous_fst))).norm.pow 2)
  have hFt_cont : Continuous Ft.uncurry :=
    ((continuous_gExtEB hA1.continuousOn).comp continuous_fst).mul
      (continuous_const.mul
        (((hvE'_cont.comp continuous_snd).sub
          (hvE'_cont.comp (continuous_snd.sub continuous_fst))).inner
          ((hvE_cont.comp continuous_snd).sub
            (hvE_cont.comp (continuous_snd.sub continuous_fst)))))
  have hdF : ∀ u ∈ Icc 0 T, ∀ τ ∈ Icc 0 T,
      HasDerivWithinAt (fun r ↦ F u r) (Ft u τ) (Icc 0 T) τ := by
    intro u _ τ _
    have hd_sub : HasDerivAt (fun r : ℝ ↦ r - u) 1 τ := (hasDerivAt_id τ).sub_const u
    have hc1 : HasDerivAt (fun r : ℝ ↦ vE (r - u)) (vE' (τ - u)) τ := by
      simpa [Function.comp_def] using (hdvE (τ - u)).scomp τ hd_sub
    have hd_diff : HasDerivAt (fun r ↦ vE r - vE (r - u)) (vE' τ - vE' (τ - u)) τ :=
      (hdvE τ).sub hc1
    have hd_sq : HasDerivWithinAt (fun r ↦ ‖vE r - vE (r - u)‖ ^ 2)
        (2 * ⟪vE' τ - vE' (τ - u), vE τ - vE (τ - u)⟫_ℝ) (Icc 0 T) τ :=
      hasDerivWithinAt_norm_sq_eb hd_diff.hasDerivWithinAt
    exact hd_sq.const_mul (gExtEB g u)
  have hd_leib := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
    hF_cont.continuousOn hFt_cont.continuousOn hdF ⟨le_rfl, h0T⟩ ⟨ht, by linarith⟩
    self_mem_nhdsWithin (hasDerivWithinAt_id t (Icc 0 T))
  have hnhds : Icc 0 T ∈ 𝓝[Ici 0] t :=
    mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, show t < T by linarith, fun τ hτ ↦ ⟨hτ.2, hτ.1.le⟩⟩
  have hd_Ici : HasDerivWithinAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, F u τ)
      (F t t * 1 + ∫ u in (0 : ℝ)..t, Ft u t) (Ici 0) t :=
    hd_leib.mono_of_mem_nhdsWithin hnhds
  have hcongr_fun : ∀ τ ≥ 0, (∫ u in (0 : ℝ)..τ, F u τ) =
      ∫ s in (0 : ℝ)..τ, g (τ - s) * ‖v τ - v s‖ ^ 2 := by
    intro τ hτ
    have hsub := intervalIntegral.integral_comp_sub_left (fun u ↦ F u τ) τ (a := 0) (b := τ)
    rw [sub_self, sub_zero] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hτ] at hs
    simp [F, gExtEB_of_nonneg g (sub_nonneg.mpr hs.2), sub_sub_cancel, vE, hτ, hs.1]
  refine (hd_Ici.congr (fun τ hτ ↦ (hcongr_fun τ hτ).symm) (hcongr_fun t ht).symm).congr_deriv ?_
  let G1 : ℝ → ℝ := fun u ↦ 2 * ⟪vE' t, gExtEB g u • (vE t - vE (t - u))⟫_ℝ
  let G2 : ℝ → ℝ := fun u ↦ gExtEB g u * (-2 * ⟪vE t - vE (t - u), vE' (t - u)⟫_ℝ)
  have hFt_split : (fun u ↦ Ft u t) = fun u ↦ G1 u + G2 u := by
    ext u; dsimp [Ft, G1, G2]
    rw [inner_sub_left, inner_smul_right,
      real_inner_comm (vE t - vE (t - u)) (vE' (t - u))]
    ring
  have hG1_int : IntervalIntegrable G1 volume 0 t :=
    (continuous_const.mul (continuous_const.inner
      ((continuous_gExtEB hA1.continuousOn).smul
        (continuous_const.sub (hvE_cont.comp (continuous_const.sub continuous_id)))))
      ).intervalIntegrable 0 t
  have hG2_int : IntervalIntegrable G2 volume 0 t :=
    ((continuous_gExtEB hA1.continuousOn).mul
      (continuous_const.mul
        ((continuous_const.sub (hvE_cont.comp (continuous_const.sub continuous_id))).inner
          (hvE'_cont.comp (continuous_const.sub continuous_id))))).intervalIntegrable 0 t
  rw [hFt_split, intervalIntegral.integral_add hG1_int hG2_int]
  have hI1 : ∫ u in (0 : ℝ)..t, G1 u =
      2 * ⟪v' t, ∫ s in (0 : ℝ)..t, g (t - s) • (v t - v s)⟫_ℝ := by
    simp only [G1, intervalIntegral.integral_const_mul]
    have hv't : vE' t = v' t := by simp [vE', ht]
    rw [hv't]; congr 1
    have hsm_int : IntervalIntegrable (fun u ↦ gExtEB g u • (vE t - vE (t - u))) volume 0 t :=
      ((continuous_gExtEB hA1.continuousOn).smul
        (continuous_const.sub (hvE_cont.comp (continuous_const.sub continuous_id)))
        ).intervalIntegrable 0 t
    have hclm := (innerSL ℝ (v' t)).intervalIntegral_comp_comm hsm_int
    simp only [innerSL_apply_apply] at hclm
    rw [hclm]; congr 1
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun u ↦ gExtEB g u • (vE t - vE (t - u))) t (a := 0) (b := t)
    rw [sub_self, sub_zero] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    simp [gExtEB_of_nonneg g (sub_nonneg.mpr hs.2), sub_sub_cancel, vE, ht, hs.1]
  have hI2 : ∫ u in (0 : ℝ)..t, G2 u =
      -g t * ‖v t - v 0‖ ^ 2 + ∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) * ‖v t - v s‖ ^ 2 := by
    rcases eq_or_lt_of_le ht with rfl | _
    · simp
    · let V : ℝ → ℝ := fun u ↦ ‖vE t - vE (t - u)‖ ^ 2
      let V' : ℝ → ℝ := fun u ↦ 2 * ⟪vE t - vE (t - u), vE' (t - u)⟫_ℝ
      have hV_cont : ContinuousOn V (uIcc 0 t) :=
        ((continuous_const.sub (hvE_cont.comp (continuous_const.sub continuous_id))).norm.pow 2
          ).continuousOn
      have hg_cont : ContinuousOn g (uIcc 0 t) := by
        rw [uIcc_of_le ht]; exact hA1.continuousOn.mono fun u hu ↦ hu.1
      have hdV : ∀ u ∈ Ioo (min 0 t) (max 0 t), HasDerivAt V (V' u) u := fun u hu ↦ by
        have hd_csub : HasDerivAt (fun r : ℝ ↦ t - r) (-1) u := (hasDerivAt_id u).const_sub t
        have hc2 := (hdvE (t - u)).scomp u hd_csub
        have hd1 : HasDerivAt (fun r ↦ vE t - vE (t - r)) (vE' (t - u)) u := by
          have hsub := (hasDerivAt_const u (vE t)).sub hc2
          exact hsub.congr_deriv (by simp)
        have hd2 := (hasDerivWithinAt_norm_sq_eb hd1.hasDerivWithinAt).hasDerivAt
          (Ioo_mem_nhds hu.1 hu.2)
        refine hd2.congr_deriv ?_; dsimp [V']; rw [real_inner_comm]
      have hdg : ∀ u ∈ Ioo (min 0 t) (max 0 t), HasDerivAt g (kernelDeriv g u) u := by
        rw [min_eq_left ht, max_eq_right ht]; intro u hu
        rw [kernelDeriv_eq_deriv_of_pos g hu.1]
        exact (hA1.differentiableAt_of_pos hu.1).hasDerivAt
      have hV'_int : IntervalIntegrable V' volume 0 t :=
        (continuous_const.mul
          ((continuous_const.sub (hvE_cont.comp (continuous_const.sub continuous_id))).inner
            (hvE'_cont.comp (continuous_const.sub continuous_id)))).intervalIntegrable 0 t
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        hg_cont hV_cont hdg hdV (hA1.intervalIntegrable_kernelDeriv le_rfl ht) hV'_int
      have hG2_eq : ∫ u in (0 : ℝ)..t, G2 u = -(∫ u in (0 : ℝ)..t, g u * V' u) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le ht] at hu; simp only [G2, V', gExtEB_of_nonneg g hu.1]; ring
      rw [hG2_eq, hibp, show V t = ‖v t - v 0‖ ^ 2 by simp [V, vE, ht],
        show V 0 = 0 by simp [V], mul_zero, sub_zero]
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun u ↦ kernelDeriv g u * V u) t (a := 0) (b := t)
      rw [sub_self, sub_zero] at hsub; rw [← hsub]
      have hint_eq : (∫ x in (0 : ℝ)..t, kernelDeriv g (t - x) * V (t - x)) =
          ∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) * ‖v t - v s‖ ^ 2 := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht] at hs; simp [V, sub_sub_cancel, vE, ht, hs.1]
      rw [hint_eq]; ring
  have hFtt : F t t * 1 = g t * ‖v t - v 0‖ ^ 2 := by simp [F, gExtEB_of_nonneg g ht, vE, ht]
  rw [hFtt, hI1, hI2]; ring

private lemma hasDerivWithinAt_integral_g_eb {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, g s) (g t) (Ici 0) t := by
  have hsm : StronglyMeasurableAtFilter (gExtEB g) (𝓝 (t : ℝ)) volume :=
    (continuous_gExtEB hA1.continuousOn).stronglyMeasurable.stronglyMeasurableAtFilter
  have hint := (intervalIntegral.integral_hasDerivAt_right
    ((continuous_gExtEB hA1.continuousOn).intervalIntegrable 0 t) hsm
    (continuous_gExtEB hA1.continuousOn).continuousAt).hasDerivWithinAt (s := Ici 0)
  have hcongr : ∀ τ ∈ Ici (0 : ℝ),
      (∫ s in (0 : ℝ)..τ, g s) = ∫ s in (0 : ℝ)..τ, gExtEB g s :=
    fun τ (hτ : 0 ≤ τ) ↦ intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hτ] at hs; exact (gExtEB_of_nonneg g hs.1).symm
  have h0 := hint.congr hcongr (hcongr t ht)
  rwa [gExtEB_of_nonneg g ht] at h0

/-- **Lemma 2.2 (Energy Identity)** (`\label{l2s2}`, `\eqref{e2s2}`, `main.tex:431-452`):
along any strong solution `(φ, ψ, w)` of `(P)` under `(A1)`, the first-order energy `E(t)` is
right-differentiable on `[0, ∞)` with derivative
`E'(t) = -(1 / 2) g(t) ‖ψ_x(t)‖² + (1 / 2) (g' ∘ ψ_x)(t)`. -/
theorem hasDerivWithinAt_energy_strong {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g)
    {φ₀ : SpaceH2 P.L} {φ₁ : SpaceH1 P.L}
    {ψ₀ : SpaceH2 P.L} {ψ₁ : SpaceH1 P.L}
    {w₀ : SpaceH2 P.L} {w₁ : SpaceH1 P.L}
    {φ ψ w : ℝ → SpaceH2 P.L}
    (hS : IsStrongSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
        (fun τ ↦ h2ToH1L P.L (w τ)))
      (energyDeriv P g (fun τ ↦ h2ToH1L P.L (ψ τ)) t) (Ici 0) t := by
  let φ₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (φ τ)
  let ψ₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (ψ τ)
  let w₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (w τ)
  have hdt_step : ∀ {f : ℝ → SpaceH2 P.L},
      DifferentiableOn ℝ (fun τ ↦ h2ToH1L P.L (f τ)) (Ici 0) →
      ∀ τ ≥ 0, HasDerivWithinAt (fun τ ↦ h2ToH1L P.L (f τ)) (dtH1 f τ) (Ici 0) τ :=
    fun hf τ hτ ↦ by rw [dtH1_def]; exact (hf τ hτ).hasDerivWithinAt
  have hd_dtφ : HasDerivWithinAt (fun τ ↦ h1ValL P.L (dtH1 φ τ)) (dttL2 φ t) (Ici 0) t := by
    rw [dttL2_def, dtL2_def]; exact (hS.diff2_φ t ht).hasDerivWithinAt
  have hd_dtψ : HasDerivWithinAt (fun τ ↦ h1ValL P.L (dtH1 ψ τ)) (dttL2 ψ t) (Ici 0) t := by
    rw [dttL2_def, dtL2_def]; exact (hS.diff2_ψ t ht).hasDerivWithinAt
  have hd_dtw : HasDerivWithinAt (fun τ ↦ h1ValL P.L (dtH1 w τ)) (dttL2 w t) (Ici 0) t := by
    rw [dttL2_def, dtL2_def]; exact (hS.diff2_w t ht).hasDerivWithinAt
  have h_k1 : HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * (P.ρ₁ * ‖h1ValL P.L (dtH1 φ τ)‖ ^ 2))
      (P.ρ₁ * ⟪dttL2 φ t, h1ValL P.L (dtH1 φ t)⟫_ℝ) (Ici 0) t :=
    (((hasDerivWithinAt_norm_sq_eb hd_dtφ).const_mul P.ρ₁).const_mul (1 / 2 : ℝ)).congr_deriv
      (by ring)
  have h_k2 : HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * (P.ρ₂ * ‖h1ValL P.L (dtH1 ψ τ)‖ ^ 2))
      (P.ρ₂ * ⟪dttL2 ψ t, h1ValL P.L (dtH1 ψ t)⟫_ℝ) (Ici 0) t :=
    (((hasDerivWithinAt_norm_sq_eb hd_dtψ).const_mul P.ρ₂).const_mul (1 / 2 : ℝ)).congr_deriv
      (by ring)
  have h_k3 : HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * (P.ρ₁ * ‖h1ValL P.L (dtH1 w τ)‖ ^ 2))
      (P.ρ₁ * ⟪dttL2 w t, h1ValL P.L (dtH1 w t)⟫_ℝ) (Ici 0) t :=
    (((hasDerivWithinAt_norm_sq_eb hd_dtw).const_mul P.ρ₁).const_mul (1 / 2 : ℝ)).congr_deriv
      (by ring)
  have hd_ψx : ∀ s ≥ 0, HasDerivWithinAt (fun τ ↦ h1DerivL P.L (ψ₁t τ))
      (h1DerivL P.L (dtH1 ψ s)) (Ici 0) s := fun s hs ↦
    (h1DerivL P.L).hasFDerivAt.comp_hasDerivWithinAt s (hdt_step hS.diff_ψ s hs)
  have h_gint : HasDerivWithinAt (fun τ ↦ P.k₂ - ∫ s in (0 : ℝ)..τ, g s) (-g t) (Ici 0) t := by
    simpa using (hasDerivWithinAt_integral_g_eb hA1 ht).const_sub P.k₂
  have h_bend : HasDerivWithinAt
      (fun τ ↦ (1 / 2 : ℝ) * ((P.k₂ - ∫ s in (0 : ℝ)..τ, g s) * ‖h1DerivL P.L (ψ₁t τ)‖ ^ 2))
      (-(1 / 2 : ℝ) * g t * ‖h1DerivL P.L (ψ₁t t)‖ ^ 2 +
        (P.k₂ - ∫ s in (0 : ℝ)..t, g s) *
          ⟪h1DerivL P.L (dtH1 ψ t), h1DerivL P.L (ψ₁t t)⟫_ℝ) (Ici 0) t :=
    ((h_gint.mul (hasDerivWithinAt_norm_sq_eb (hd_ψx t ht))).const_mul (1 / 2 : ℝ)).congr_deriv
      (by ring)
  let A : ℝ → SpaceL2 P.L := fun τ ↦ h1DerivL P.L (w₁t τ) - P.l • h1ValL P.L (φ₁t τ)
  have hd_A : HasDerivWithinAt A
      (h1DerivL P.L (dtH1 w t) - P.l • h1ValL P.L (dtH1 φ t)) (Ici 0) t :=
    ((h1DerivL P.L).hasFDerivAt.comp_hasDerivWithinAt t (hdt_step hS.diff_w t ht)).sub
      (((h1ValL P.L).hasFDerivAt.comp_hasDerivWithinAt t (hdt_step hS.diff_φ t ht)).const_smul P.l)
  have h_ax : HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * (P.k₃ * ‖A τ‖ ^ 2))
      (P.k₃ * ⟪h1DerivL P.L (dtH1 w t) - P.l • h1ValL P.L (dtH1 φ t), A t⟫_ℝ) (Ici 0) t :=
    (((hasDerivWithinAt_norm_sq_eb hd_A).const_mul P.k₃).const_mul (1 / 2 : ℝ)).congr_deriv
      (by ring)
  let B : ℝ → SpaceL2 P.L := fun τ ↦
    h1DerivL P.L (φ₁t τ) + h1ValL P.L (ψ₁t τ) + P.l • h1ValL P.L (w₁t τ)
  have hd_B : HasDerivWithinAt B
      (h1DerivL P.L (dtH1 φ t) + h1ValL P.L (dtH1 ψ t) + P.l • h1ValL P.L (dtH1 w t)) (Ici 0) t :=
    (((h1DerivL P.L).hasFDerivAt.comp_hasDerivWithinAt t (hdt_step hS.diff_φ t ht)).add
      ((h1ValL P.L).hasFDerivAt.comp_hasDerivWithinAt t (hdt_step hS.diff_ψ t ht))).add
      (((h1ValL P.L).hasFDerivAt.comp_hasDerivWithinAt t (hdt_step hS.diff_w t ht)).const_smul P.l)
  have h_sh : HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * (P.k₁ * ‖B τ‖ ^ 2))
      (P.k₁ * ⟪h1DerivL P.L (dtH1 φ t) + h1ValL P.L (dtH1 ψ t) +
        P.l • h1ValL P.L (dtH1 w t), B t⟫_ℝ) (Ici 0) t :=
    (((hasDerivWithinAt_norm_sq_eb hd_B).const_mul P.k₁).const_mul (1 / 2 : ℝ)).congr_deriv
      (by ring)
  have hcont_ψx1 : ContinuousOn (fun τ ↦ h1DerivL P.L (ψ₁t τ)) (Ici 0) :=
    (h1DerivL P.L).continuous.comp_continuousOn
      ((h2ToH1L P.L).continuous.comp_continuousOn hS.cont_ψ)
  have hcont_dtψx : ContinuousOn (fun τ ↦ h1DerivL P.L (dtH1 ψ τ)) (Ici 0) :=
    (h1DerivL P.L).continuous.comp_continuousOn hS.cont_dt_ψ
  have h_mem := (hilbert_memoryConv_hasDerivWithinAt_eb hA1 hcont_ψx1 hcont_dtψx
    hd_ψx ht).const_mul (1 / 2 : ℝ)
  have hsum := (((((h_k1.fun_add h_k2).fun_add h_k3).fun_add h_bend).fun_add h_ax).fun_add
    h_sh).fun_add h_mem
  have heq_fun : ∀ τ ∈ Ici (0 : ℝ),
      ((1 / 2 : ℝ) * (P.ρ₁ * ‖h1ValL P.L (dtH1 φ τ)‖ ^ 2) +
        (1 / 2 : ℝ) * (P.ρ₂ * ‖h1ValL P.L (dtH1 ψ τ)‖ ^ 2) +
        (1 / 2 : ℝ) * (P.ρ₁ * ‖h1ValL P.L (dtH1 w τ)‖ ^ 2) +
        (1 / 2 : ℝ) * ((P.k₂ - ∫ s in (0 : ℝ)..τ, g s) * ‖h1DerivL P.L (ψ₁t τ)‖ ^ 2) +
        (1 / 2 : ℝ) * (P.k₃ * ‖A τ‖ ^ 2) +
        (1 / 2 : ℝ) * (P.k₁ * ‖B τ‖ ^ 2) +
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..τ,
          g (τ - s) * ‖h1DerivL P.L (ψ₁t τ) - h1DerivL P.L (ψ₁t s)‖ ^ 2) =
      energy P g φ₁t ψ₁t w₁t τ := fun τ hτ ↦ by
    rw [energy_def, dtL2_comp_h2ToH1L hS.diff_φ hτ, dtL2_comp_h2ToH1L hS.diff_ψ hτ,
      dtL2_comp_h2ToH1L hS.diff_w hτ, memoryConv_def]
    dsimp only [A, B]; ring
  refine (hsum.congr (fun τ hτ ↦ (heq_fun τ hτ).symm) (heq_fun t ht).symm).congr_deriv ?_
  have hpde1 := congrArg (fun u ↦ ⟪u, h1ValL P.L (dtH1 φ t)⟫_ℝ) (hS.pde1 t ht)
  have hpde2 := congrArg (fun u ↦ ⟪u, h1ValL P.L (dtH1 ψ t)⟫_ℝ) (hS.pde2 t ht)
  have hpde3 := congrArg (fun u ↦ ⟪u, h1ValL P.L (dtH1 w t)⟫_ℝ) (hS.pde3 t ht)
  simp only [inner_sub_left, inner_add_left, inner_smul_left, inner_zero_left,
    RCLike.conj_to_real] at hpde1 hpde2 hpde3
  have hibp_φ' : ⟪h2Deriv2L P.L (φ t), h1ValL P.L (dtH1 φ t)⟫_ℝ =
      -⟪h1DerivL P.L (φ₁t t), h1DerivL P.L (dtH1 φ t)⟫_ℝ := by
    have h := inner_h1Deriv_eq_neg_inner_h1Val_of_mem_dirichletH1 P.hL
      (h2DerivH1L P.L (φ t)) (hS.mem_dt_φ t ht)
    rwa [h1DerivL_h2DerivH1L, h1ValL_h2DerivH1L] at h
  have hibp_ψ_el : ⟪h1DerivL P.L (ψ₁t t), h1ValL P.L (dtH1 φ t)⟫_ℝ =
      -⟪h1ValL P.L (ψ₁t t), h1DerivL P.L (dtH1 φ t)⟫_ℝ :=
    inner_h1Deriv_eq_neg_inner_h1Val_of_mem_dirichletH1 P.hL (ψ₁t t) (hS.mem_dt_φ t ht)
  have hibp_w_el : ⟪h1DerivL P.L (w₁t t), h1ValL P.L (dtH1 φ t)⟫_ℝ =
      -⟪h1ValL P.L (w₁t t), h1DerivL P.L (dtH1 φ t)⟫_ℝ :=
    inner_h1Deriv_eq_neg_inner_h1Val_of_mem_dirichletH1 P.hL (w₁t t) (hS.mem_dt_φ t ht)
  have hibp_ψ2 : ∀ s ≥ 0, ⟪h2Deriv2L P.L (ψ s), h1ValL P.L (dtH1 ψ t)⟫_ℝ =
      -⟪h1DerivL P.L (ψ₁t s), h1DerivL P.L (dtH1 ψ t)⟫_ℝ := by
    intro s hs
    have hzψ : h2DerivH1L P.L (ψ s) ∈ DirichletH1 P.L :=
      mem_neumannH2_iff.mp (mem_meanZeroNeumannH2_iff.mp (hS.mem_ψ s hs)).1
    have h := inner_h1Deriv_eq_neg_inner_h1Val_of_mem_dirichletH1 P.hL (dtH1 ψ t) hzψ
    rw [h1ValL_h2DerivH1L, h1DerivL_h2DerivH1L] at h
    rw [real_inner_comm (h1ValL P.L (dtH1 ψ t)), real_inner_comm (h1DerivL P.L (dtH1 ψ t))]
    linarith
  have hmem_pde2 : ⟪∫ s in (0 : ℝ)..t, g (t - s) • h2Deriv2L P.L (ψ s), h1ValL P.L (dtH1 ψ t)⟫_ℝ =
      -∫ s in (0 : ℝ)..t, g (t - s) * ⟪h1DerivL P.L (ψ₁t s), h1DerivL P.L (dtH1 ψ t)⟫_ℝ := by
    have hcont_int : ContinuousOn (fun s ↦ g (t - s) • h2Deriv2L P.L (ψ s)) (Icc 0 t) :=
      (hA1.continuousOn.comp (continuousOn_const.sub continuousOn_id)
        fun _ (hs : _ ∈ Icc 0 t) ↦ sub_nonneg.mpr hs.2).smul
        ((h2Deriv2L P.L).continuous.comp_continuousOn (hS.cont_ψ.mono Icc_subset_Ici_self))
    have hclm := ((innerSL ℝ (h1ValL P.L (dtH1 ψ t))).intervalIntegral_comp_comm
      (hcont_int.intervalIntegrable_of_Icc (μ := volume) ht)).symm
    rw [real_inner_comm, ← innerSL_apply_apply ℝ, hclm, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    rw [innerSL_apply_apply, inner_smul_right, real_inner_comm (h2Deriv2L P.L (ψ s)),
      hibp_ψ2 s hs.1]
    ring
  let zB : SpaceH1 P.L := h2DerivH1L P.L (w t) - P.l • φ₁t t
  have hzB : zB ∈ DirichletH1 P.L :=
    Submodule.sub_mem _ (mem_neumannH2_iff.mp (mem_meanZeroNeumannH2_iff.mp (hS.mem_w t ht)).1)
      (Submodule.smul_mem _ P.l (mem_dirichletH2_iff.mp (hS.mem_φ t ht)))
  have hibp_w3 : ⟪h2Deriv2L P.L (w t), h1ValL P.L (dtH1 w t)⟫_ℝ -
      P.l * ⟪h1DerivL P.L (φ₁t t), h1ValL P.L (dtH1 w t)⟫_ℝ =
      -⟪A t, h1DerivL P.L (dtH1 w t)⟫_ℝ := by
    have h1 : h1DerivL P.L zB = h2Deriv2L P.L (w t) - P.l • h1DerivL P.L (φ₁t t) := by
      rw [map_sub, map_smul, h1DerivL_h2DerivH1L]
    have h2 : h1ValL P.L zB = A t := by
      dsimp only [zB, A]; rw [map_sub, map_smul, h1ValL_h2DerivH1L]
    have h := inner_h1Deriv_eq_neg_inner_h1Val_of_mem_dirichletH1 P.hL (dtH1 w t) hzB
    rw [h2, h1] at h
    have h_lhs : ⟪h1DerivL P.L (dtH1 w t), A t⟫_ℝ = ⟪A t, h1DerivL P.L (dtH1 w t)⟫_ℝ :=
      real_inner_comm _ _
    have h_rhs :
        ⟪h1ValL P.L (dtH1 w t), h2Deriv2L P.L (w t) - P.l • h1DerivL P.L (φ₁t t)⟫_ℝ =
          ⟪h2Deriv2L P.L (w t), h1ValL P.L (dtH1 w t)⟫_ℝ -
            P.l * ⟪h1DerivL P.L (φ₁t t), h1ValL P.L (dtH1 w t)⟫_ℝ := by
      rw [inner_sub_right, inner_smul_right, real_inner_comm (h1ValL P.L (dtH1 w t)),
        real_inner_comm (h1ValL P.L (dtH1 w t))]
    linarith
  have hint_mem : ⟪h1DerivL P.L (dtH1 ψ t),
      ∫ s in (0 : ℝ)..t, g (t - s) • (h1DerivL P.L (ψ₁t t) - h1DerivL P.L (ψ₁t s))⟫_ℝ =
      (∫ s in (0 : ℝ)..t, g s) * ⟪h1DerivL P.L (dtH1 ψ t), h1DerivL P.L (ψ₁t t)⟫_ℝ -
        ∫ s in (0 : ℝ)..t, g (t - s) *
          ⟪h1DerivL P.L (ψ₁t s), h1DerivL P.L (dtH1 ψ t)⟫_ℝ := by
    have hcont_g : ContinuousOn (fun s ↦ g (t - s)) (Icc 0 t) :=
      hA1.continuousOn.comp (continuousOn_const.sub continuousOn_id)
        fun _ (hs : _ ∈ Icc 0 t) ↦ sub_nonneg.mpr hs.2
    have hcont_ψx : ContinuousOn (fun s ↦ h1DerivL P.L (ψ₁t s)) (Icc 0 t) :=
      (h1DerivL P.L).continuous.comp_continuousOn
        ((h2ToH1L P.L).continuous.comp_continuousOn (hS.cont_ψ.mono Icc_subset_Ici_self))
    have hint_sm : IntervalIntegrable
        (fun s ↦ g (t - s) • (h1DerivL P.L (ψ₁t t) - h1DerivL P.L (ψ₁t s))) volume 0 t :=
      (hcont_g.smul ((continuousOn_const (c := h1DerivL P.L (ψ₁t t))).sub hcont_ψx)
        ).intervalIntegrable_of_Icc (μ := volume) ht
    have hclm := ((innerSL ℝ (h1DerivL P.L (dtH1 ψ t))).intervalIntegral_comp_comm hint_sm).symm
    change innerSL ℝ (h1DerivL P.L (dtH1 ψ t)) _ = _
    rw [hclm]
    have hsub := intervalIntegral.integral_comp_sub_left g t (a := 0) (b := t)
    rw [sub_self, sub_zero] at hsub
    have hmul_eq : (∫ s in (0 : ℝ)..t, g s) *
        ⟪h1DerivL P.L (dtH1 ψ t), h1DerivL P.L (ψ₁t t)⟫_ℝ =
        ∫ s in (0 : ℝ)..t,
          g (t - s) * ⟪h1DerivL P.L (dtH1 ψ t), h1DerivL P.L (ψ₁t t)⟫_ℝ := by
      rw [← hsub, intervalIntegral.integral_mul_const]
    have hint1 : IntervalIntegrable
        (fun s ↦ g (t - s) * ⟪h1DerivL P.L (dtH1 ψ t), h1DerivL P.L (ψ₁t t)⟫_ℝ) volume 0 t :=
      (hcont_g.mul continuousOn_const).intervalIntegrable_of_Icc (μ := volume) ht
    have hint2 : IntervalIntegrable
        (fun s ↦ g (t - s) * ⟪h1DerivL P.L (ψ₁t s), h1DerivL P.L (dtH1 ψ t)⟫_ℝ) volume 0 t :=
      (hcont_g.mul (hcont_ψx.inner (continuousOn_const (c := h1DerivL P.L (dtH1 ψ t))))
        ).intervalIntegrable_of_Icc (μ := volume) ht
    rw [hmul_eq, ← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [innerSL_apply_apply, inner_smul_right, inner_sub_right,
      real_inner_comm (h1DerivL P.L (ψ₁t s))]; ring
  have hp1_eq : P.ρ₁ * ⟪dttL2 φ t, h1ValL P.L (dtH1 φ t)⟫_ℝ =
      -P.k₁ * (⟪h1DerivL P.L (φ₁t t), h1DerivL P.L (dtH1 φ t)⟫_ℝ +
        ⟪h1ValL P.L (ψ₁t t), h1DerivL P.L (dtH1 φ t)⟫_ℝ +
        P.l * ⟪h1ValL P.L (w₁t t), h1DerivL P.L (dtH1 φ t)⟫_ℝ) +
      P.l * P.k₃ * ⟪A t, h1ValL P.L (dtH1 φ t)⟫_ℝ := by
    rw [hibp_φ', hibp_ψ_el, h2ValL_apply] at hpde1
    nth_rw 1 [hibp_w_el] at hpde1
    dsimp only [A, φ₁t, ψ₁t, w₁t] at hpde1 ⊢
    simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real] at hpde1 ⊢
    linarith
  have hp2_eq : P.ρ₂ * ⟪dttL2 ψ t, h1ValL P.L (dtH1 ψ t)⟫_ℝ =
      -P.k₂ * ⟪h1DerivL P.L (ψ₁t t), h1DerivL P.L (dtH1 ψ t)⟫_ℝ -
      P.k₁ * ⟪B t, h1ValL P.L (dtH1 ψ t)⟫_ℝ +
      ∫ s in (0 : ℝ)..t, g (t - s) * ⟪h1DerivL P.L (ψ₁t s), h1DerivL P.L (dtH1 ψ t)⟫_ℝ := by
    rw [hibp_ψ2 t ht, hmem_pde2, h2ValL_apply, h2ValL_apply] at hpde2
    dsimp only [B, φ₁t, ψ₁t, w₁t] at hpde2 ⊢
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real] at hpde2 ⊢
    linarith
  have hp3_eq : P.ρ₁ * ⟪dttL2 w t, h1ValL P.L (dtH1 w t)⟫_ℝ =
      -P.k₃ * ⟪A t, h1DerivL P.L (dtH1 w t)⟫_ℝ -
      P.l * P.k₁ * ⟪B t, h1ValL P.L (dtH1 w t)⟫_ℝ := by
    have hpde3' : P.ρ₁ * ⟪dttL2 w t, h1ValL P.L (dtH1 w t)⟫_ℝ -
        P.k₃ * (⟪h2Deriv2L P.L (w t), h1ValL P.L (dtH1 w t)⟫_ℝ -
          P.l * ⟪h1DerivL P.L (φ₁t t), h1ValL P.L (dtH1 w t)⟫_ℝ) +
        P.l * P.k₁ * ⟪B t, h1ValL P.L (dtH1 w t)⟫_ℝ = 0 := by
      rw [h2ValL_apply, h2ValL_apply] at hpde3
      dsimp only [B, φ₁t, ψ₁t, w₁t] at hpde3 ⊢
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real] at hpde3 ⊢
      linarith
    rw [hibp_w3] at hpde3'
    linarith
  have h_ax_id : ⟪h1DerivL P.L (dtH1 w t) - P.l • h1ValL P.L (dtH1 φ t), A t⟫_ℝ =
      ⟪A t, h1DerivL P.L (dtH1 w t)⟫_ℝ - P.l * ⟪A t, h1ValL P.L (dtH1 φ t)⟫_ℝ := by
    rw [real_inner_comm, inner_sub_right, inner_smul_right]
  have h_sh_id : ⟪h1DerivL P.L (dtH1 φ t) + h1ValL P.L (dtH1 ψ t) + P.l • h1ValL P.L (dtH1 w t),
      B t⟫_ℝ =
      ⟪B t, h1DerivL P.L (dtH1 φ t)⟫_ℝ + ⟪B t, h1ValL P.L (dtH1 ψ t)⟫_ℝ +
        P.l * ⟪B t, h1ValL P.L (dtH1 w t)⟫_ℝ := by
    rw [real_inner_comm, inner_add_right, inner_add_right, inner_smul_right]
  have hsym_ψ : ⟪h1DerivL P.L (ψ₁t t), h1DerivL P.L (dtH1 ψ t)⟫_ℝ =
      ⟪h1DerivL P.L (dtH1 ψ t), h1DerivL P.L (ψ₁t t)⟫_ℝ := real_inner_comm _ _
  rw [energyDeriv_def, memoryConv_def, hint_mem, h_ax_id, h_sh_id, hp1_eq, hp2_eq, hp3_eq, hsym_ψ]
  dsimp only [B, φ₁t, ψ₁t, w₁t]
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
  ring

/-! ### 2. Monotonicity of Energy for Strong and Weak Solutions (`\label{l2s2}`) -/

/-- **Lemma 2.2 (Strong Energy Monotonicity)** (`\label{l2s2}`): along any strong solution of `(P)`
under `(A1)`, `E(t)` is antitone on `[0, ∞)`. -/
theorem antitoneOn_energy_strong {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g)
    {φ₀ : SpaceH2 P.L} {φ₁ : SpaceH1 P.L}
    {ψ₀ : SpaceH2 P.L} {ψ₁ : SpaceH1 P.L}
    {w₀ : SpaceH2 P.L} {w₁ : SpaceH1 P.L}
    {φ ψ w : ℝ → SpaceH2 P.L}
    (hS : IsStrongSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w) :
    AntitoneOn
      (energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
        (fun τ ↦ h2ToH1L P.L (w τ)))
      (Ici 0) := by
  let ψ₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (ψ τ)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := energyDeriv P g ψ₁t) (convex_Ici 0)
    (fun s hs ↦ (hasDerivWithinAt_energy_strong hA1 hS hs).continuousWithinAt)
    (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · rw [interior_Ici] at hs ⊢
    exact (hasDerivWithinAt_energy_strong hA1 hS hs.le).mono Ioi_subset_Ici_self
  · rw [interior_Ici] at hs
    exact energyDeriv_nonpos hA1 ψ₁t hs.le

/-- **Lemma 2.2 (Weak Energy Monotonicity)** (`\label{l2s2}`): along any weak solution of `(P)`
under `(A1)`, `E(t)` is antitone on `[0, ∞)` (obtained by passing to the limit along Galerkin
strong approximations). -/
theorem antitoneOn_energy_weak {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g)
    {φ₀ : SpaceH1 P.L} {φ₁ : SpaceL2 P.L}
    {ψ₀ : SpaceH1 P.L} {ψ₁ : SpaceL2 P.L}
    {w₀ : SpaceH1 P.L} {w₁ : SpaceL2 P.L}
    {φ ψ w : ℝ → SpaceH1 P.L}
    (hW : IsWeakSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w) :
    AntitoneOn (energy P g φ ψ w) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  obtain ⟨hS_N, hconv⟩ := exists_galerkin_strongSolution_approx hA1 hW
  let Y₀ := initialModalState P φ₀ φ₁ ψ₀ ψ₁ w₀ w₁
  let EN : ℕ → ℝ → ℝ := fun N τ ↦
    energy P g (fun s ↦ h2ToH1L P.L (galerkinPhi P g Y₀ N s))
      (fun s ↦ h2ToH1L P.L (galerkinPsi P g Y₀ N s))
      (fun s ↦ h2ToH1L P.L (galerkinW P g Y₀ N s)) τ
  have ht₁_mem : t₁ ∈ Icc (0 : ℝ) t₂ := ⟨ht₁, ht₁₂⟩
  have ht₂_mem : t₂ ∈ Icc (0 : ℝ) t₂ := ⟨ht₂, le_rfl⟩
  have hlim1 : Tendsto (fun N ↦ EN N t₁) atTop (𝓝 (energy P g φ ψ w t₁)) :=
    ((hconv t₂ ht₂).2.2.2).tendsto_at ht₁_mem
  have hlim2 : Tendsto (fun N ↦ EN N t₂) atTop (𝓝 (energy P g φ ψ w t₂)) :=
    ((hconv t₂ ht₂).2.2.2).tendsto_at ht₂_mem
  exact le_of_tendsto_of_tendsto' hlim2 hlim1 fun N ↦
    antitoneOn_energy_strong hA1 (hS_N N) ht₁ ht₂ ht₁₂

/-- Energy bound `E(t) ≤ E(0)` for `t ≥ 0` along strong solutions (`\label{l2s2}`). -/
theorem energy_le_energy_zero_strong {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g)
    {φ₀ : SpaceH2 P.L} {φ₁ : SpaceH1 P.L}
    {ψ₀ : SpaceH2 P.L} {ψ₁ : SpaceH1 P.L}
    {w₀ : SpaceH2 P.L} {w₁ : SpaceH1 P.L}
    {φ ψ w : ℝ → SpaceH2 P.L}
    (hS : IsStrongSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w)
    {t : ℝ} (ht : 0 ≤ t) :
    energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
      (fun τ ↦ h2ToH1L P.L (w τ)) t ≤
    energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
      (fun τ ↦ h2ToH1L P.L (w τ)) 0 :=
  antitoneOn_energy_strong hA1 hS le_rfl ht ht

/-- Energy bound `E(t) ≤ E(0)` for `t ≥ 0` along weak solutions (`\label{l2s2}`). -/
theorem energy_le_energy_zero_weak {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g)
    {φ₀ : SpaceH1 P.L} {φ₁ : SpaceL2 P.L}
    {ψ₀ : SpaceH1 P.L} {ψ₁ : SpaceL2 P.L}
    {w₀ : SpaceH1 P.L} {w₁ : SpaceL2 P.L}
    {φ ψ w : ℝ → SpaceH1 P.L}
    (hW : IsWeakSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w)
    {t : ℝ} (ht : 0 ≤ t) :
    energy P g φ ψ w t ≤ energy P g φ ψ w 0 :=
  antitoneOn_energy_weak hA1 hW le_rfl ht ht

end Papers.arxiv_2102_12590
end
