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

public import Papers.arxiv_2102_12590.EnergyDissipation

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weak Well-Posedness (Theorem 2.1) and Galerkin Strong Approximation

This module formalizes global existence and uniqueness of weak solutions
(`exists_unique_weakSolution`, Theorem 2.1 `\label{t1s2}`) and uniform-on-`[0, T]` Galerkin
strong-solution approximation (`exists_galerkin_strongSolution_approx`) for the viscoelastic
Bresse system of `arXiv:2102.12590v1`.
-/

public section

namespace Papers.arxiv_2102_12590

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped InnerProductSpace ENNReal Topology

private lemma tendstoUniformlyOn_pair {α β γ ι : Type*} [PseudoMetricSpace β]
    [PseudoMetricSpace γ] {F : ι → α → β} {G : ι → α → γ} {f : α → β} {g : α → γ}
    {p : Filter ι} {s : Set α}
    (hF : TendstoUniformlyOn F f p s) (hG : TendstoUniformlyOn G g p s) :
    TendstoUniformlyOn (fun i x ↦ (F i x, G i x)) (fun x ↦ (f x, g x)) p s := by
  rw [Metric.tendstoUniformlyOn_iff] at hF hG ⊢
  intro ε hε
  filter_upwards [hF ε hε, hG ε hε] with i hFi hGi x hx
  simpa only [Prod.dist_eq] using max_lt (hFi x hx) (hGi x hx)

private lemma abs_norm_sq_sub_norm_sq_le {E : Type*} [NormedAddCommGroup E]
    {u₁ u₂ : E} {R D : ℝ} (h₁ : ‖u₁‖ ≤ R) (h₂ : ‖u₂‖ ≤ R) (hd : ‖u₁ - u₂‖ ≤ D) :
    |‖u₁‖ ^ 2 - ‖u₂‖ ^ 2| ≤ 2 * R * D := by
  have hR : 0 ≤ R := (norm_nonneg u₁).trans h₁
  have hD : 0 ≤ D := (norm_nonneg (u₁ - u₂)).trans hd
  rw [sq_sub_sq, mul_comm, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc |‖u₁‖ - ‖u₂‖| * (‖u₁‖ + ‖u₂‖)
      ≤ D * (2 * R) := mul_le_mul ((abs_norm_sub_norm_le u₁ u₂).trans hd)
        ((add_le_add h₁ h₂).trans_eq (two_mul R).symm) (by positivity) hD
    _ = 2 * R * D := by ring

private lemma continuousOn_Ici_iff_forall_Icc {E : Type*} [TopologicalSpace E]
    {f : ℝ → E} : ContinuousOn f (Ici 0) ↔ ∀ T ≥ 0, ContinuousOn f (Icc 0 T) := by
  refine ⟨fun hf T _ ↦ hf.mono Icc_subset_Ici_self, fun h T (hT : 0 ≤ T) ↦ ?_⟩
  have hmem : Icc 0 (T + 1) ∈ 𝓝[Ici 0] T :=
    mem_nhdsWithin.mpr ⟨Iio (T + 1), isOpen_Iio, show T < T + 1 by linarith,
      fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
  exact ((h (T + 1) (by linarith)) T ⟨hT, by linarith⟩).mono_of_mem_nhdsWithin hmem

private lemma tendstoUniformlyOn_const_smul {α E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ι → α → E} {f : α → E} {p : Filter ι} {s : Set α}
    (c : ℝ) (hF : TendstoUniformlyOn F f p s) :
    TendstoUniformlyOn (fun i x ↦ c • F i x) (fun x ↦ c • f x) p s :=
  (c • ContinuousLinearMap.id ℝ E).uniformContinuous.comp_tendstoUniformlyOn hF

private lemma tendstoUniformlyOn_const_mul {α ι : Type*} {F : ι → α → ℝ} {f : α → ℝ}
    {p : Filter ι} {s : Set α} (c : ℝ) (hF : TendstoUniformlyOn F f p s) :
    TendstoUniformlyOn (fun i x ↦ c * F i x) (fun x ↦ c * f x) p s :=
  tendstoUniformlyOn_const_smul c hF

private lemma tendstoUniformlyOn_inner_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : ℕ → ℝ → E} {f : ℝ → E} {s : Set ℝ} (y : E)
    (hF : TendstoUniformlyOn F f atTop s) :
    TendstoUniformlyOn (fun N τ ↦ ⟪F N τ, y⟫_ℝ) (fun τ ↦ ⟪f τ, y⟫_ℝ) atTop s := by
  have h0 := (innerSL ℝ y).uniformContinuous.comp_tendstoUniformlyOn hF
  refine (h0.congr (Eventually.of_forall fun N τ _ ↦ ?_)).congr_right fun τ _ ↦ ?_
  · change (innerSL ℝ y) (F N τ) = ⟪F N τ, y⟫_ℝ
    rw [innerSL_apply_apply, real_inner_comm]
  · change (innerSL ℝ y) (f τ) = ⟪f τ, y⟫_ℝ
    rw [innerSL_apply_apply, real_inner_comm]

private lemma tendstoUniformlyOn_norm_sq {E : Type*} [NormedAddCommGroup E]
    {F : ℕ → ℝ → E} {f : ℝ → E} {T : ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hF : TendstoUniformlyOn F f atTop (Icc 0 T)) :
    TendstoUniformlyOn (fun N t ↦ ‖F N t‖ ^ 2) (fun t ↦ ‖f t‖ ^ 2) atTop (Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff] at hF ⊢
  intro ε hε
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  let B₀ : ℝ := max B 0 + 1
  let R : ℝ := B₀ + 1
  have hR : 0 < R := by positivity
  let C : ℝ := 2 * R + 1
  have hC : 0 < C := by positivity
  filter_upwards [hF 1 zero_lt_one, hF (ε / C) (div_pos hε hC)] with N hN1 hN2 t ht
  have ht_f₀ : ‖f t‖ ≤ B₀ := (hB t ht).trans ((le_max_left _ _).trans (by dsimp [B₀]; linarith))
  have ht_f : ‖f t‖ ≤ R := ht_f₀.trans (by dsimp [R]; linarith)
  have h1 := hN1 t ht
  have h2 := hN2 t ht
  rw [dist_comm, dist_eq_norm] at h1 h2
  have ht_F : ‖F N t‖ ≤ R := by linarith [norm_sub_norm_le (F N t) (f t)]
  have hbd := abs_norm_sq_sub_norm_sq_le ht_F ht_f h2.le
  rw [dist_comm, dist_eq_norm, Real.norm_eq_abs]
  calc |‖F N t‖ ^ 2 - ‖f t‖ ^ 2|
      ≤ 2 * R * (ε / C) := hbd
    _ < ε := by
        calc 2 * R * (ε / C) = ε * ((2 * R) / C) := by ring
          _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hC).mpr (by dsimp [C]; linarith)) hε
          _ = ε := mul_one ε

private lemma tendstoUniformlyOn_bounded_mul {a : ℝ → ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {T : ℝ}
    (ha : ContinuousOn a (Icc 0 T)) (hF : TendstoUniformlyOn F f atTop (Icc 0 T)) :
    TendstoUniformlyOn (fun N t ↦ a t * F N t) (fun t ↦ a t * f t) atTop (Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff] at hF ⊢
  intro ε hε
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  let M : ℝ := max B 0 + 1
  have hM : 0 < M := by positivity
  filter_upwards [hF (ε / M) (div_pos hε hM)] with N hN t ht
  have hM1 : B ≤ M := (le_max_left B 0).trans (by dsimp [M]; linarith)
  have ha_bd : |a t| ≤ M := by simpa only [Real.norm_eq_abs] using (hB t ht).trans hM1
  have hN' := hN t ht
  rw [dist_comm, dist_eq_norm, Real.norm_eq_abs] at hN' ⊢
  rw [← mul_sub, abs_mul]
  calc |a t| * |F N t - f t|
      ≤ M * |F N t - f t| := mul_le_mul_of_nonneg_right ha_bd (abs_nonneg _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hN' hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

private lemma tendstoUniformlyOn_memoryConv_of_unif {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {uN : ℕ → ℝ → SpaceL2 P.L} {u : ℝ → SpaceL2 P.L} {T : ℝ}
    (huN_c : ∀ N, ContinuousOn (uN N) (Icc 0 T)) (hu_c : ContinuousOn u (Icc 0 T))
    (hu_u : TendstoUniformlyOn uN u atTop (Icc 0 T)) :
    TendstoUniformlyOn (fun N t ↦ memoryConv g (uN N) t) (memoryConv g u) atTop (Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff] at hu_u ⊢
  intro ε hε
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_c
  let R : ℝ := max B 0 + 1
  let M : ℝ := R + 1
  have hM : 0 < M := by positivity
  let C : ℝ := (kernelMass g + 1) * (8 * M) + 1
  have hC : 0 < C := by have := hA1.kernelMass_nonneg; positivity
  filter_upwards [hu_u 1 zero_lt_one, hu_u (ε / C) (div_pos hε hC)] with N hN1 hN2 t ht
  have hu_bd_R : ∀ s ∈ Icc 0 T, ‖u s‖ ≤ R := fun s hs ↦
    (hB s hs).trans ((le_max_left _ _).trans (by dsimp [R]; linarith))
  have hu_bd : ∀ s ∈ Icc 0 T, ‖u s‖ ≤ M := fun s hs ↦
    (hu_bd_R s hs).trans (by dsimp [M]; linarith)
  have huN_bd : ∀ s ∈ Icc 0 T, ‖uN N s‖ ≤ M := fun s hs ↦ by
    have h1 := hN1 s hs
    rw [dist_comm, dist_eq_norm] at h1
    linarith [norm_sub_norm_le (uN N s) (u s), hu_bd_R s hs]
  have hsub_g : ContinuousOn (fun s ↦ g (t - s)) (Icc 0 t) :=
    hA1.continuousOn.comp (continuous_const.sub continuous_id).continuousOn
      fun _ hs ↦ sub_nonneg.mpr hs.2
  have huN_t : ContinuousOn (fun s ↦ ‖uN N t - uN N s‖ ^ 2) (Icc 0 t) :=
    (continuousOn_const.sub ((huN_c N).mono (Icc_subset_Icc_right ht.2))).norm.pow 2
  have hu_t : ContinuousOn (fun s ↦ ‖u t - u s‖ ^ 2) (Icc 0 t) :=
    (continuousOn_const.sub (hu_c.mono (Icc_subset_Icc_right ht.2))).norm.pow 2
  have hint_uN := (hsub_g.mul huN_t).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hint_u := (hsub_g.mul hu_t).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hsub_int :
      (∫ s in (0 : ℝ)..t, g (t - s) * ‖uN N t - uN N s‖ ^ 2) -
        (∫ s in (0 : ℝ)..t, g (t - s) * ‖u t - u s‖ ^ 2) =
      ∫ s in (0 : ℝ)..t, (g (t - s) * ‖uN N t - uN N s‖ ^ 2 - g (t - s) * ‖u t - u s‖ ^ 2) :=
    (intervalIntegral.integral_sub hint_uN hint_u).symm
  rw [dist_comm, dist_eq_norm, Real.norm_eq_abs, memoryConv_def, memoryConv_def,
    hsub_int, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans_lt ?_
  have hpt : ∀ s ∈ Icc 0 t,
      ‖g (t - s) * ‖uN N t - uN N s‖ ^ 2 - g (t - s) * ‖u t - u s‖ ^ 2‖ ≤
        g (t - s) * (8 * M * (ε / C)) := fun s hs ↦ by
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hdt : ‖uN N t - u t‖ ≤ ε / C := by
      have h := hN2 t ht; rw [dist_comm, dist_eq_norm] at h; exact h.le
    have hds : ‖uN N s - u s‖ ≤ ε / C := by
      have h := hN2 s hsT; rw [dist_comm, dist_eq_norm] at h; exact h.le
    have hdiff : ‖(uN N t - uN N s) - (u t - u s)‖ ≤ 2 * (ε / C) := by
      rw [show (uN N t - uN N s) - (u t - u s) = (uN N t - u t) - (uN N s - u s) by abel]
      exact (norm_sub_le _ _).trans (by linarith)
    have h1 : ‖uN N t - uN N s‖ ≤ 2 * M :=
      (norm_sub_le _ _).trans (by linarith [huN_bd t ht, huN_bd s hsT])
    have h2 : ‖u t - u s‖ ≤ 2 * M :=
      (norm_sub_le _ _).trans (by linarith [hu_bd t ht, hu_bd s hsT])
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul,
      abs_of_nonneg (hA1.nonneg _ (sub_nonneg.mpr hs.2))]
    refine mul_le_mul_of_nonneg_left ?_ (hA1.nonneg _ (sub_nonneg.mpr hs.2))
    exact (abs_norm_sq_sub_norm_sq_le h1 h2 hdiff).trans_eq (by ring)
  refine (intervalIntegral.integral_mono_on ht.1
    (((hsub_g.mul huN_t).sub (hsub_g.mul hu_t)).norm.intervalIntegrable_of_Icc ht.1)
    ((hsub_g.mul_const _).intervalIntegrable_of_Icc ht.1) hpt).trans_lt ?_
  rw [intervalIntegral.integral_mul_const]
  have hsub := intervalIntegral.integral_comp_sub_left g t (a := 0) (b := t)
  simp only [sub_self, sub_zero] at hsub
  rw [hsub]
  have hki := integral_kernel_le_kernelMass hA1 ht.1
  calc (∫ s in (0 : ℝ)..t, g s) * (8 * M * (ε / C))
      ≤ kernelMass g * (8 * M * (ε / C)) := mul_le_mul_of_nonneg_right hki (by positivity)
    _ < ((kernelMass g + 1) * (8 * M)) * (ε / C) := by
        have h1 : kernelMass g < kernelMass g + 1 := lt_add_one _
        have hm : 0 < 8 * M := by positivity
        have he : 0 < ε / C := div_pos hε hC
        nlinarith
    _ < C * (ε / C) :=
        mul_lt_mul_of_pos_right (by dsimp [C]; linarith) (div_pos hε hC)
    _ = ε := mul_div_cancel₀ ε hC.ne'

private lemma tendstoUniformlyOn_energy_of_conv {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g)
    {φN ψN wN : ℕ → ℝ → SpaceH1 P.L} {φ ψ w : ℝ → SpaceH1 P.L}
    {φt ψt wt : ℝ → SpaceL2 P.L} {T : ℝ} (hT : 0 ≤ T)
    (hφ_c : ∀ N, ContinuousOn (φN N) (Icc 0 T))
    (hψ_c : ∀ N, ContinuousOn (ψN N) (Icc 0 T))
    (hw_c : ∀ N, ContinuousOn (wN N) (Icc 0 T))
    (hφt_c : ∀ N, ContinuousOn (dtL2 (φN N)) (Icc 0 T))
    (hψt_c : ∀ N, ContinuousOn (dtL2 (ψN N)) (Icc 0 T))
    (hwt_c : ∀ N, ContinuousOn (dtL2 (wN N)) (Icc 0 T))
    (hφ_u : TendstoUniformlyOn φN φ atTop (Icc 0 T))
    (hψ_u : TendstoUniformlyOn ψN ψ atTop (Icc 0 T))
    (hw_u : TendstoUniformlyOn wN w atTop (Icc 0 T))
    (hφt_u : TendstoUniformlyOn (fun N t ↦ dtL2 (φN N) t) φt atTop (Icc 0 T))
    (hψt_u : TendstoUniformlyOn (fun N t ↦ dtL2 (ψN N) t) ψt atTop (Icc 0 T))
    (hwt_u : TendstoUniformlyOn (fun N t ↦ dtL2 (wN N) t) wt atTop (Icc 0 T))
    (hdt : ∀ t ∈ Icc 0 T, dtL2 φ t = φt t ∧ dtL2 ψ t = ψt t ∧ dtL2 w t = wt t) :
    TendstoUniformlyOn (fun N t ↦ energy P g (φN N) (ψN N) (wN N) t)
      (energy P g φ ψ w) atTop (Icc 0 T) := by
  have hcont_φ : ContinuousOn φ (Icc 0 T) := hφ_u.continuousOn (Frequently.of_forall hφ_c)
  have hcont_ψ : ContinuousOn ψ (Icc 0 T) := hψ_u.continuousOn (Frequently.of_forall hψ_c)
  have hcont_w : ContinuousOn w (Icc 0 T) := hw_u.continuousOn (Frequently.of_forall hw_c)
  have hcont_φt : ContinuousOn φt (Icc 0 T) := hφt_u.continuousOn (Frequently.of_forall hφt_c)
  have hcont_ψt : ContinuousOn ψt (Icc 0 T) := hψt_u.continuousOn (Frequently.of_forall hψt_c)
  have hcont_wt : ContinuousOn wt (Icc 0 T) := hwt_u.continuousOn (Frequently.of_forall hwt_c)
  have t1 := tendstoUniformlyOn_const_mul P.ρ₁ (tendstoUniformlyOn_norm_sq hcont_φt hφt_u)
  have t2 := tendstoUniformlyOn_const_mul P.ρ₂ (tendstoUniformlyOn_norm_sq hcont_ψt hψt_u)
  have t3 := tendstoUniformlyOn_const_mul P.ρ₁ (tendstoUniformlyOn_norm_sq hcont_wt hwt_u)
  have hψx_u : TendstoUniformlyOn (fun N t ↦ h1DerivL P.L (ψN N t))
      (fun t ↦ h1DerivL P.L (ψ t)) atTop (Icc 0 T) :=
    (h1DerivL P.L).uniformContinuous.comp_tendstoUniformlyOn hψ_u
  have hψx_c : ContinuousOn (fun t ↦ h1DerivL P.L (ψ t)) (Icc 0 T) :=
    (h1DerivL P.L).continuous.comp_continuousOn hcont_ψ
  have hprim_g : ContinuousOn (fun t ↦ P.k₂ - ∫ s in (0 : ℝ)..t, g s) (Icc 0 T) := by
    have h0 := intervalIntegral.continuousOn_primitive_interval'
      ((hA1.continuousOn.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) hT)
      left_mem_uIcc
    rw [uIcc_of_le hT] at h0
    exact continuousOn_const.sub h0
  have t4 := tendstoUniformlyOn_bounded_mul hprim_g (tendstoUniformlyOn_norm_sq hψx_c hψx_u)
  have hB_u := ((h1DerivL P.L).uniformContinuous.comp_tendstoUniformlyOn hw_u).sub
    (tendstoUniformlyOn_const_smul P.l
      ((h1ValL P.L).uniformContinuous.comp_tendstoUniformlyOn hφ_u))
  have hB_c : ContinuousOn (fun t ↦ h1DerivL P.L (w t) - P.l • h1ValL P.L (φ t)) (Icc 0 T) :=
    ((h1DerivL P.L).continuous.comp_continuousOn hcont_w).sub
      ((continuousOn_const (c := P.l)).smul
        ((h1ValL P.L).continuous.comp_continuousOn hcont_φ))
  have t5 := tendstoUniformlyOn_const_mul P.k₃ (tendstoUniformlyOn_norm_sq hB_c hB_u)
  have hD_u := (((h1DerivL P.L).uniformContinuous.comp_tendstoUniformlyOn hφ_u).add
    ((h1ValL P.L).uniformContinuous.comp_tendstoUniformlyOn hψ_u)).add
    (tendstoUniformlyOn_const_smul P.l
      ((h1ValL P.L).uniformContinuous.comp_tendstoUniformlyOn hw_u))
  have hD_c : ContinuousOn
      (fun t ↦ h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)) (Icc 0 T) :=
    (((h1DerivL P.L).continuous.comp_continuousOn hcont_φ).add
      ((h1ValL P.L).continuous.comp_continuousOn hcont_ψ)).add
      ((continuousOn_const (c := P.l)).smul
        ((h1ValL P.L).continuous.comp_continuousOn hcont_w))
  have t6 := tendstoUniformlyOn_const_mul P.k₁ (tendstoUniformlyOn_norm_sq hD_c hD_u)
  have t7 := tendstoUniformlyOn_const_mul (1 / 2 : ℝ) (tendstoUniformlyOn_memoryConv_of_unif hA1
    (fun N ↦ (h1DerivL P.L).continuous.comp_continuousOn (hψ_c N)) hψx_c hψx_u)
  have hall := (tendstoUniformlyOn_const_mul (1 / 2 : ℝ)
    (((((t1.add t2).add t3).add t4).add t5).add t6)).add t7
  refine (hall.congr (Eventually.of_forall fun N t _ ↦
    (energy_def P g (φN N) (ψN N) (wN N) t).symm)).congr_right fun t ht ↦ ?_
  rw [energy_def, (hdt t ht).1, (hdt t ht).2.1, (hdt t ht).2.2]
  simp only [Pi.add_apply]

private lemma weak_galerkin_convergence {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {Y₀ : ℕ → ModeVec}
    (hY₀ : Summable fun n ↦ (1 + modeFreq P.L n ^ 2) * (Y₀ n 0 ^ 2 + Y₀ n 2 ^ 2 + Y₀ n 4 ^ 2) +
      Y₀ n 1 ^ 2 + Y₀ n 3 ^ 2 + Y₀ n 5 ^ 2) :
    let φ : ℝ → SpaceH1 P.L := fun t ↦ ∑' n, modeState P g n (Y₀ n) t 0 • sinModeH1 P.hL n
    let ψ : ℝ → SpaceH1 P.L := fun t ↦ ∑' n, modeState P g n (Y₀ n) t 2 • cosModeH1 P.hL n
    let w : ℝ → SpaceH1 P.L := fun t ↦ ∑' n, modeState P g n (Y₀ n) t 4 • cosModeH1 P.hL n
    let φt : ℝ → SpaceL2 P.L := fun t ↦ ∑' n, modeState P g n (Y₀ n) t 1 • sinModeL2 P.hL n
    let ψt : ℝ → SpaceL2 P.L := fun t ↦ ∑' n, modeState P g n (Y₀ n) t 3 • cosModeL2 P.hL n
    let wt : ℝ → SpaceL2 P.L := fun t ↦ ∑' n, modeState P g n (Y₀ n) t 5 • cosModeL2 P.hL n
    (∀ T ≥ 0,
      TendstoUniformlyOn (fun N t ↦ h2ToH1L P.L (galerkinPhi P g Y₀ N t)) φ atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun N t ↦ h2ToH1L P.L (galerkinPsi P g Y₀ N t)) ψ atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun N t ↦ h2ToH1L P.L (galerkinW P g Y₀ N t)) w atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun N t ↦ dtL2 (fun τ ↦ h2ToH1L P.L (galerkinPhi P g Y₀ N τ)) t)
        φt atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun N t ↦ dtL2 (fun τ ↦ h2ToH1L P.L (galerkinPsi P g Y₀ N τ)) t)
        ψt atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun N t ↦ dtL2 (fun τ ↦ h2ToH1L P.L (galerkinW P g Y₀ N τ)) t)
        wt atTop (Icc 0 T)) ∧
    (∀ t ≥ 0, dtL2 φ t = φt t ∧ dtL2 ψ t = ψt t ∧ dtL2 w t = wt t) ∧
    (∀ T ≥ 0,
      TendstoUniformlyOn
        (fun N t ↦ energy P g (fun τ ↦ h2ToH1L P.L (galerkinPhi P g Y₀ N τ))
          (fun τ ↦ h2ToH1L P.L (galerkinPsi P g Y₀ N τ))
          (fun τ ↦ h2ToH1L P.L (galerkinW P g Y₀ N τ)) t)
        (energy P g φ ψ w) atTop (Icc 0 T)) := by
  dsimp only
  set φ : ℝ → SpaceH1 P.L := fun t ↦ ∑' n, modeState P g n (Y₀ n) t 0 • sinModeH1 P.hL n
  set ψ : ℝ → SpaceH1 P.L := fun t ↦ ∑' n, modeState P g n (Y₀ n) t 2 • cosModeH1 P.hL n
  set w : ℝ → SpaceH1 P.L := fun t ↦ ∑' n, modeState P g n (Y₀ n) t 4 • cosModeH1 P.hL n
  set φt : ℝ → SpaceL2 P.L := fun t ↦ ∑' n, modeState P g n (Y₀ n) t 1 • sinModeL2 P.hL n
  set ψt : ℝ → SpaceL2 P.L := fun t ↦ ∑' n, modeState P g n (Y₀ n) t 3 • cosModeL2 P.hL n
  set wt : ℝ → SpaceL2 P.L := fun t ↦ ∑' n, modeState P g n (Y₀ n) t 5 • cosModeL2 P.hL n
  have hgalN : ∀ N, IsStrongSolution P g
      (∑ n ∈ Finset.range N, Y₀ n 0 • sinModeH2 P.hL n)
      (∑ n ∈ Finset.range N, Y₀ n 1 • sinModeH1 P.hL n)
      (∑ n ∈ Finset.range N, Y₀ n 2 • cosModeH2 P.hL n)
      (∑ n ∈ Finset.range N, Y₀ n 3 • cosModeH1 P.hL n)
      (∑ n ∈ Finset.range N, Y₀ n 4 • cosModeH2 P.hL n)
      (∑ n ∈ Finset.range N, Y₀ n 5 • cosModeH1 P.hL n)
      (galerkinPhi P g Y₀ N) (galerkinPsi P g Y₀ N) (galerkinW P g Y₀ N) :=
    fun N ↦ isStrongSolution_galerkin hA1.continuousOn Y₀ N
  have hφN_eq : ∀ N t, h2ToH1L P.L (galerkinPhi P g Y₀ N t) =
      ∑ n ∈ Finset.range N, modeState P g n (Y₀ n) t 0 • sinModeH1 P.hL n := fun N t ↦ by
    rw [galerkinPhi_def, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [modeStrongPhi_def, map_smul, h2ToH1L_sinModeH2]
  have hψN_eq : ∀ N t, h2ToH1L P.L (galerkinPsi P g Y₀ N t) =
      ∑ n ∈ Finset.range N, modeState P g n (Y₀ n) t 2 • cosModeH1 P.hL n := fun N t ↦ by
    rw [galerkinPsi_def, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [modeStrongPsi_def, map_smul, h2ToH1L_cosModeH2]
  have hwN_eq : ∀ N t, h2ToH1L P.L (galerkinW P g Y₀ N t) =
      ∑ n ∈ Finset.range N, modeState P g n (Y₀ n) t 4 • cosModeH1 P.hL n := fun N t ↦ by
    rw [galerkinW_def, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [modeStrongW_def, map_smul, h2ToH1L_cosModeH2]
  have hdtφN_eq : ∀ N, ∀ t ≥ 0,
      dtL2 (fun τ ↦ h2ToH1L P.L (galerkinPhi P g Y₀ N τ)) t =
        ∑ n ∈ Finset.range N, modeState P g n (Y₀ n) t 1 • sinModeL2 P.hL n := fun N t ht ↦ by
    rw [dtL2_comp_h2ToH1L (hgalN N).diff_φ ht, dtH1_def]
    have hd : HasDerivWithinAt (fun τ ↦ h2ToH1L P.L (galerkinPhi P g Y₀ N τ))
        (∑ n ∈ Finset.range N, modeState P g n (Y₀ n) t 1 • sinModeH1 P.hL n) (Ici 0) t := by
      have hd0 := HasDerivWithinAt.sum fun n (_ : n ∈ Finset.range N) ↦
        (hasDerivWithinAt_modeState_coord P hA1.continuousOn n (Y₀ n) 0 ht).smul_const
          (sinModeH1 P.hL n)
      refine hd0.congr (fun τ _ ↦ by rw [Finset.sum_apply, hφN_eq N τ])
        (by rw [Finset.sum_apply, hφN_eq N t]) |>.congr_deriv ?_
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [modeRHS_zero_eq P hA1.continuousOn n
        (continuous_modeState P hA1.continuousOn n (Y₀ n)) t]
    rw [hd.derivWithin (uniqueDiffOn_Ici 0 t ht), map_sum]
    simp_rw [map_smul, h1ValL_sinModeH1]
  have hdtψN_eq : ∀ N, ∀ t ≥ 0,
      dtL2 (fun τ ↦ h2ToH1L P.L (galerkinPsi P g Y₀ N τ)) t =
        ∑ n ∈ Finset.range N, modeState P g n (Y₀ n) t 3 • cosModeL2 P.hL n := fun N t ht ↦ by
    rw [dtL2_comp_h2ToH1L (hgalN N).diff_ψ ht, dtH1_def]
    have hd : HasDerivWithinAt (fun τ ↦ h2ToH1L P.L (galerkinPsi P g Y₀ N τ))
        (∑ n ∈ Finset.range N, modeState P g n (Y₀ n) t 3 • cosModeH1 P.hL n) (Ici 0) t := by
      have hd0 := HasDerivWithinAt.sum fun n (_ : n ∈ Finset.range N) ↦
        (hasDerivWithinAt_modeState_coord P hA1.continuousOn n (Y₀ n) 2 ht).smul_const
          (cosModeH1 P.hL n)
      refine hd0.congr (fun τ _ ↦ by rw [Finset.sum_apply, hψN_eq N τ])
        (by rw [Finset.sum_apply, hψN_eq N t]) |>.congr_deriv ?_
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [modeRHS_two_eq P hA1.continuousOn n
        (continuous_modeState P hA1.continuousOn n (Y₀ n)) t]
    rw [hd.derivWithin (uniqueDiffOn_Ici 0 t ht), map_sum]
    simp_rw [map_smul, h1ValL_cosModeH1]
  have hdtwN_eq : ∀ N, ∀ t ≥ 0,
      dtL2 (fun τ ↦ h2ToH1L P.L (galerkinW P g Y₀ N τ)) t =
        ∑ n ∈ Finset.range N, modeState P g n (Y₀ n) t 5 • cosModeL2 P.hL n := fun N t ht ↦ by
    rw [dtL2_comp_h2ToH1L (hgalN N).diff_w ht, dtH1_def]
    have hd : HasDerivWithinAt (fun τ ↦ h2ToH1L P.L (galerkinW P g Y₀ N τ))
        (∑ n ∈ Finset.range N, modeState P g n (Y₀ n) t 5 • cosModeH1 P.hL n) (Ici 0) t := by
      have hd0 := HasDerivWithinAt.sum fun n (_ : n ∈ Finset.range N) ↦
        (hasDerivWithinAt_modeState_coord P hA1.continuousOn n (Y₀ n) 4 ht).smul_const
          (cosModeH1 P.hL n)
      refine hd0.congr (fun τ _ ↦ by rw [Finset.sum_apply, hwN_eq N τ])
        (by rw [Finset.sum_apply, hwN_eq N t]) |>.congr_deriv ?_
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [modeRHS_four_eq P hA1.continuousOn n
        (continuous_modeState P hA1.continuousOn n (Y₀ n)) t]
    rw [hd.derivWithin (uniqueDiffOn_Ici 0 t ht), map_sum]
    simp_rw [map_smul, h1ValL_cosModeH1]
  have hconv : ∀ T ≥ 0,
      TendstoUniformlyOn (fun N t ↦ h2ToH1L P.L (galerkinPhi P g Y₀ N t)) φ atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun N t ↦ h2ToH1L P.L (galerkinPsi P g Y₀ N t)) ψ atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun N t ↦ h2ToH1L P.L (galerkinW P g Y₀ N t)) w atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun N t ↦ dtL2 (fun τ ↦ h2ToH1L P.L (galerkinPhi P g Y₀ N τ)) t)
        φt atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun N t ↦ dtL2 (fun τ ↦ h2ToH1L P.L (galerkinPsi P g Y₀ N τ)) t)
        ψt atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun N t ↦ dtL2 (fun τ ↦ h2ToH1L P.L (galerkinW P g Y₀ N τ)) t)
        wt atTop (Icc 0 T) := by
    intro T _
    obtain ⟨M, hMs, hMnn, hMb⟩ := exists_weak_mode_domination hA1 hY₀ T
    have hc0 : TendstoUniformlyOn (fun N t ↦ h2ToH1L P.L (galerkinPhi P g Y₀ N t))
        φ atTop (Icc 0 T) := by
      have h0 := (summable_and_tendstoUniformlyOn_of_finset_norm_sq
        (f := fun t n ↦ modeState P g n (Y₀ n) t 0 • sinModeH1 P.hL n) (s := Icc 0 T)
        hMs hMnn fun t ht I ↦ (norm_finset_sum_sq_h1_sin P.hL _ I).le.trans
          (Finset.sum_le_sum fun n _ ↦ by
            have hb := hMb t ht n
            nlinarith [sq_nonneg (modeFreq P.L n), sq_nonneg (modeState P g n (Y₀ n) t 2),
              sq_nonneg (modeState P g n (Y₀ n) t 4), sq_nonneg (modeState P g n (Y₀ n) t 1),
              sq_nonneg (modeState P g n (Y₀ n) t 3),
              sq_nonneg (modeState P g n (Y₀ n) t 5)])).2
      exact h0.congr (Eventually.of_forall fun N t _ ↦ (hφN_eq N t).symm)
    have hc2 : TendstoUniformlyOn (fun N t ↦ h2ToH1L P.L (galerkinPsi P g Y₀ N t))
        ψ atTop (Icc 0 T) := by
      have h0 := (summable_and_tendstoUniformlyOn_of_finset_norm_sq
        (f := fun t n ↦ modeState P g n (Y₀ n) t 2 • cosModeH1 P.hL n) (s := Icc 0 T)
        hMs hMnn fun t ht I ↦ (norm_finset_sum_sq_h1_cos P.hL _ I).le.trans
          (Finset.sum_le_sum fun n _ ↦ by
            have hb := hMb t ht n
            nlinarith [sq_nonneg (modeFreq P.L n), sq_nonneg (modeState P g n (Y₀ n) t 0),
              sq_nonneg (modeState P g n (Y₀ n) t 4), sq_nonneg (modeState P g n (Y₀ n) t 1),
              sq_nonneg (modeState P g n (Y₀ n) t 3),
              sq_nonneg (modeState P g n (Y₀ n) t 5)])).2
      exact h0.congr (Eventually.of_forall fun N t _ ↦ (hψN_eq N t).symm)
    have hc4 : TendstoUniformlyOn (fun N t ↦ h2ToH1L P.L (galerkinW P g Y₀ N t))
        w atTop (Icc 0 T) := by
      have h0 := (summable_and_tendstoUniformlyOn_of_finset_norm_sq
        (f := fun t n ↦ modeState P g n (Y₀ n) t 4 • cosModeH1 P.hL n) (s := Icc 0 T)
        hMs hMnn fun t ht I ↦ (norm_finset_sum_sq_h1_cos P.hL _ I).le.trans
          (Finset.sum_le_sum fun n _ ↦ by
            have hb := hMb t ht n
            nlinarith [sq_nonneg (modeFreq P.L n), sq_nonneg (modeState P g n (Y₀ n) t 0),
              sq_nonneg (modeState P g n (Y₀ n) t 2), sq_nonneg (modeState P g n (Y₀ n) t 1),
              sq_nonneg (modeState P g n (Y₀ n) t 3),
              sq_nonneg (modeState P g n (Y₀ n) t 5)])).2
      exact h0.congr (Eventually.of_forall fun N t _ ↦ (hwN_eq N t).symm)
    have hc1 : TendstoUniformlyOn (fun N t ↦ dtL2 (fun τ ↦ h2ToH1L P.L (galerkinPhi P g Y₀ N τ)) t)
        φt atTop (Icc 0 T) := by
      have h0 := (summable_and_tendstoUniformlyOn_of_finset_norm_sq
        (f := fun t n ↦ modeState P g n (Y₀ n) t 1 • sinModeL2 P.hL n) (s := Icc 0 T)
        hMs hMnn fun t ht I ↦ by
          rw [norm_finset_sum_sq_of_pairwise_orthog (fun m n hmn ↦ by
            dsimp only
            rw [inner_smul_left, inner_smul_right, (orthonormal_sinModeL2 P.hL).2 hmn]; simp)]
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [norm_smul, (orthonormal_sinModeL2 P.hL).1 n, mul_one, Real.norm_eq_abs, sq_abs]
          have hb := hMb t ht n
          have hpos : 0 ≤ (1 + modeFreq P.L n ^ 2) *
              (modeState P g n (Y₀ n) t 0 ^ 2 + modeState P g n (Y₀ n) t 2 ^ 2 +
                modeState P g n (Y₀ n) t 4 ^ 2) := by positivity
          linarith [sq_nonneg (modeState P g n (Y₀ n) t 3),
            sq_nonneg (modeState P g n (Y₀ n) t 5)]).2
      exact h0.congr (Eventually.of_forall fun N t ht ↦ (hdtφN_eq N t ht.1).symm)
    have hc3 : TendstoUniformlyOn (fun N t ↦ dtL2 (fun τ ↦ h2ToH1L P.L (galerkinPsi P g Y₀ N τ)) t)
        ψt atTop (Icc 0 T) := by
      have h0 := (summable_and_tendstoUniformlyOn_of_finset_norm_sq
        (f := fun t n ↦ modeState P g n (Y₀ n) t 3 • cosModeL2 P.hL n) (s := Icc 0 T)
        hMs hMnn fun t ht I ↦ by
          rw [norm_finset_sum_sq_of_pairwise_orthog (fun m n hmn ↦ by
            dsimp only
            rw [inner_smul_left, inner_smul_right, (orthonormal_cosModeL2 P.hL).2 hmn]; simp)]
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [norm_smul, (orthonormal_cosModeL2 P.hL).1 n, mul_one, Real.norm_eq_abs, sq_abs]
          have hb := hMb t ht n
          have hpos : 0 ≤ (1 + modeFreq P.L n ^ 2) *
              (modeState P g n (Y₀ n) t 0 ^ 2 + modeState P g n (Y₀ n) t 2 ^ 2 +
                modeState P g n (Y₀ n) t 4 ^ 2) := by positivity
          linarith [sq_nonneg (modeState P g n (Y₀ n) t 1),
            sq_nonneg (modeState P g n (Y₀ n) t 5)]).2
      exact h0.congr (Eventually.of_forall fun N t ht ↦ (hdtψN_eq N t ht.1).symm)
    have hc5 : TendstoUniformlyOn (fun N t ↦ dtL2 (fun τ ↦ h2ToH1L P.L (galerkinW P g Y₀ N τ)) t)
        wt atTop (Icc 0 T) := by
      have h0 := (summable_and_tendstoUniformlyOn_of_finset_norm_sq
        (f := fun t n ↦ modeState P g n (Y₀ n) t 5 • cosModeL2 P.hL n) (s := Icc 0 T)
        hMs hMnn fun t ht I ↦ by
          rw [norm_finset_sum_sq_of_pairwise_orthog (fun m n hmn ↦ by
            dsimp only
            rw [inner_smul_left, inner_smul_right, (orthonormal_cosModeL2 P.hL).2 hmn]; simp)]
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [norm_smul, (orthonormal_cosModeL2 P.hL).1 n, mul_one, Real.norm_eq_abs, sq_abs]
          have hb := hMb t ht n
          have hpos : 0 ≤ (1 + modeFreq P.L n ^ 2) *
              (modeState P g n (Y₀ n) t 0 ^ 2 + modeState P g n (Y₀ n) t 2 ^ 2 +
                modeState P g n (Y₀ n) t 4 ^ 2) := by positivity
          linarith [sq_nonneg (modeState P g n (Y₀ n) t 1),
            sq_nonneg (modeState P g n (Y₀ n) t 3)]).2
      exact h0.congr (Eventually.of_forall fun N t ht ↦ (hdtwN_eq N t ht.1).symm)
    exact ⟨hc0, hc2, hc4, hc1, hc3, hc5⟩
  have hdt : ∀ t ≥ 0, dtL2 φ t = φt t ∧ dtL2 ψ t = ψt t ∧ dtL2 w t = wt t := by
    intro t ht
    have hW_N := fun N ↦ (hgalN N).toIsWeakSolution hA1.continuousOn
    refine ⟨?_, ?_, ?_⟩
    · have hd := hasDerivWithinAt_of_tendstoUniformlyOn
        (fun τ hτ ↦ (((h1ValL P.L).continuous.tendsto _).comp
          (((hconv τ hτ).1).tendsto_at ⟨hτ, le_rfl⟩)))
        (fun T hT ↦ (hconv T hT).2.2.2.1)
        (fun N ↦ (hW_N N).cont_dt_φ)
        (fun N τ hτ ↦ by rw [dtL2_def]; exact ((hW_N N).diff_φ τ hτ).hasDerivWithinAt) ht
      rw [dtL2_def]; exact hd.derivWithin (uniqueDiffOn_Ici 0 t ht)
    · have hd := hasDerivWithinAt_of_tendstoUniformlyOn
        (fun τ hτ ↦ (((h1ValL P.L).continuous.tendsto _).comp
          (((hconv τ hτ).2.1).tendsto_at ⟨hτ, le_rfl⟩)))
        (fun T hT ↦ (hconv T hT).2.2.2.2.1)
        (fun N ↦ (hW_N N).cont_dt_ψ)
        (fun N τ hτ ↦ by rw [dtL2_def]; exact ((hW_N N).diff_ψ τ hτ).hasDerivWithinAt) ht
      rw [dtL2_def]; exact hd.derivWithin (uniqueDiffOn_Ici 0 t ht)
    · have hd := hasDerivWithinAt_of_tendstoUniformlyOn
        (fun τ hτ ↦ (((h1ValL P.L).continuous.tendsto _).comp
          (((hconv τ hτ).2.2.1).tendsto_at ⟨hτ, le_rfl⟩)))
        (fun T hT ↦ (hconv T hT).2.2.2.2.2)
        (fun N ↦ (hW_N N).cont_dt_w)
        (fun N τ hτ ↦ by rw [dtL2_def]; exact ((hW_N N).diff_w τ hτ).hasDerivWithinAt) ht
      rw [dtL2_def]; exact hd.derivWithin (uniqueDiffOn_Ici 0 t ht)
  refine ⟨hconv, hdt, fun T hT ↦ ?_⟩
  have hW_N := fun N ↦ (hgalN N).toIsWeakSolution hA1.continuousOn
  exact tendstoUniformlyOn_energy_of_conv hA1 hT
    (fun N ↦ ((hW_N N).cont_φ).mono Icc_subset_Ici_self)
    (fun N ↦ ((hW_N N).cont_ψ).mono Icc_subset_Ici_self)
    (fun N ↦ ((hW_N N).cont_w).mono Icc_subset_Ici_self)
    (fun N ↦ ((hW_N N).cont_dt_φ).mono Icc_subset_Ici_self)
    (fun N ↦ ((hW_N N).cont_dt_ψ).mono Icc_subset_Ici_self)
    (fun N ↦ ((hW_N N).cont_dt_w).mono Icc_subset_Ici_self)
    (hconv T hT).1 (hconv T hT).2.1 (hconv T hT).2.2.1
    (hconv T hT).2.2.2.1 (hconv T hT).2.2.2.2.1 (hconv T hT).2.2.2.2.2
    fun t ht ↦ hdt t ht.1

private lemma isWeakSolution_modalLimit {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g)
    {φ₀ : SpaceH1 P.L} (hφ₀ : φ₀ ∈ DirichletH1 P.L) (φ₁ : SpaceL2 P.L)
    {ψ₀ : SpaceH1 P.L} (hψ₀ : ψ₀ ∈ MeanZeroH1 P.L) {ψ₁ : SpaceL2 P.L} (hψ₁ : ψ₁ ∈ MeanZeroL2 P.L)
    {w₀ : SpaceH1 P.L} (hw₀ : w₀ ∈ MeanZeroH1 P.L) {w₁ : SpaceL2 P.L} (hw₁ : w₁ ∈ MeanZeroL2 P.L) :
    let Y₀ := initialModalState P φ₀ φ₁ ψ₀ ψ₁ w₀ w₁
    let φ : ℝ → SpaceH1 P.L := fun t ↦ ∑' n, modeState P g n (Y₀ n) t 0 • sinModeH1 P.hL n
    let ψ : ℝ → SpaceH1 P.L := fun t ↦ ∑' n, modeState P g n (Y₀ n) t 2 • cosModeH1 P.hL n
    let w : ℝ → SpaceH1 P.L := fun t ↦ ∑' n, modeState P g n (Y₀ n) t 4 • cosModeH1 P.hL n
    IsWeakSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w := by
  dsimp only
  let Y₀ := initialModalState P φ₀ φ₁ ψ₀ ψ₁ w₀ w₁
  have hY₀ := summable_initialModalState_weak hφ₀ φ₁ hψ₀ hψ₁ hw₀ hw₁
  obtain ⟨hconv, hdt, _⟩ := weak_galerkin_convergence hA1 hY₀
  let φ : ℝ → SpaceH1 P.L := fun t ↦ ∑' n, modeState P g n (Y₀ n) t 0 • sinModeH1 P.hL n
  let ψ : ℝ → SpaceH1 P.L := fun t ↦ ∑' n, modeState P g n (Y₀ n) t 2 • cosModeH1 P.hL n
  let w : ℝ → SpaceH1 P.L := fun t ↦ ∑' n, modeState P g n (Y₀ n) t 4 • cosModeH1 P.hL n
  let φt : ℝ → SpaceL2 P.L := fun t ↦ ∑' n, modeState P g n (Y₀ n) t 1 • sinModeL2 P.hL n
  let ψt : ℝ → SpaceL2 P.L := fun t ↦ ∑' n, modeState P g n (Y₀ n) t 3 • cosModeL2 P.hL n
  let wt : ℝ → SpaceL2 P.L := fun t ↦ ∑' n, modeState P g n (Y₀ n) t 5 • cosModeL2 P.hL n
  have hW_N := fun N ↦
    (isStrongSolution_galerkin (P := P) hA1.continuousOn Y₀ N).toIsWeakSolution hA1.continuousOn
  have hcont_φ : ContinuousOn φ (Ici 0) := continuousOn_Ici_iff_forall_Icc.mpr fun T hT ↦
    ((hconv T hT).1).continuousOn
      (Frequently.of_forall fun N ↦ ((hW_N N).cont_φ).mono Icc_subset_Ici_self)
  have hcont_ψ : ContinuousOn ψ (Ici 0) := continuousOn_Ici_iff_forall_Icc.mpr fun T hT ↦
    ((hconv T hT).2.1).continuousOn
      (Frequently.of_forall fun N ↦ ((hW_N N).cont_ψ).mono Icc_subset_Ici_self)
  have hcont_w : ContinuousOn w (Ici 0) := continuousOn_Ici_iff_forall_Icc.mpr fun T hT ↦
    ((hconv T hT).2.2.1).continuousOn
      (Frequently.of_forall fun N ↦ ((hW_N N).cont_w).mono Icc_subset_Ici_self)
  have hcont_φt : ContinuousOn φt (Ici 0) := continuousOn_Ici_iff_forall_Icc.mpr fun T hT ↦
    ((hconv T hT).2.2.2.1).continuousOn
      (Frequently.of_forall fun N ↦ ((hW_N N).cont_dt_φ).mono Icc_subset_Ici_self)
  have hcont_ψt : ContinuousOn ψt (Ici 0) := continuousOn_Ici_iff_forall_Icc.mpr fun T hT ↦
    ((hconv T hT).2.2.2.2.1).continuousOn
      (Frequently.of_forall fun N ↦ ((hW_N N).cont_dt_ψ).mono Icc_subset_Ici_self)
  have hcont_wt : ContinuousOn wt (Ici 0) := continuousOn_Ici_iff_forall_Icc.mpr fun T hT ↦
    ((hconv T hT).2.2.2.2.2).continuousOn
      (Frequently.of_forall fun N ↦ ((hW_N N).cont_dt_w).mono Icc_subset_Ici_self)
  have hW : IsWeakSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w :=
    { mem_φ := fun t ht ↦ (isClosed_dirichletH1 P.L).mem_of_tendsto
        (((hconv t ht).1).tendsto_at ⟨ht, le_rfl⟩)
        (Eventually.of_forall fun N ↦ (hW_N N).mem_φ t ht)
      mem_ψ := fun t ht ↦ (isClosed_meanZeroH1 P.L).mem_of_tendsto
        (((hconv t ht).2.1).tendsto_at ⟨ht, le_rfl⟩)
        (Eventually.of_forall fun N ↦ (hW_N N).mem_ψ t ht)
      mem_w := fun t ht ↦ (isClosed_meanZeroH1 P.L).mem_of_tendsto
        (((hconv t ht).2.2.1).tendsto_at ⟨ht, le_rfl⟩)
        (Eventually.of_forall fun N ↦ (hW_N N).mem_w t ht)
      cont_φ := hcont_φ
      cont_ψ := hcont_ψ
      cont_w := hcont_w
      diff_φ := fun t ht ↦ by
        have hd := hasDerivWithinAt_of_tendstoUniformlyOn
          (fun τ hτ ↦ (((h1ValL P.L).continuous.tendsto _).comp
            (((hconv τ hτ).1).tendsto_at ⟨hτ, le_rfl⟩)))
          (fun T hT ↦ (hconv T hT).2.2.2.1)
          (fun N ↦ (hW_N N).cont_dt_φ)
          (fun N τ hτ ↦ by rw [dtL2_def]; exact ((hW_N N).diff_φ τ hτ).hasDerivWithinAt) ht
        exact hd.differentiableWithinAt
      diff_ψ := fun t ht ↦ by
        have hd := hasDerivWithinAt_of_tendstoUniformlyOn
          (fun τ hτ ↦ (((h1ValL P.L).continuous.tendsto _).comp
            (((hconv τ hτ).2.1).tendsto_at ⟨hτ, le_rfl⟩)))
          (fun T hT ↦ (hconv T hT).2.2.2.2.1)
          (fun N ↦ (hW_N N).cont_dt_ψ)
          (fun N τ hτ ↦ by rw [dtL2_def]; exact ((hW_N N).diff_ψ τ hτ).hasDerivWithinAt) ht
        exact hd.differentiableWithinAt
      diff_w := fun t ht ↦ by
        have hd := hasDerivWithinAt_of_tendstoUniformlyOn
          (fun τ hτ ↦ (((h1ValL P.L).continuous.tendsto _).comp
            (((hconv τ hτ).2.2.1).tendsto_at ⟨hτ, le_rfl⟩)))
          (fun T hT ↦ (hconv T hT).2.2.2.2.2)
          (fun N ↦ (hW_N N).cont_dt_w)
          (fun N τ hτ ↦ by rw [dtL2_def]; exact ((hW_N N).diff_w τ hτ).hasDerivWithinAt) ht
        exact hd.differentiableWithinAt
      cont_dt_φ := hcont_φt.congr fun t ht ↦ (hdt t ht).1
      cont_dt_ψ := hcont_ψt.congr fun t ht ↦ (hdt t ht).2.1
      cont_dt_w := hcont_wt.congr fun t ht ↦ (hdt t ht).2.2
      mem_dt_ψ := fun t ht ↦ by
        rw [(hdt t ht).2.1]
        exact (isClosed_meanZeroL2 P.L).mem_of_tendsto
          (((hconv t ht).2.2.2.2.1).tendsto_at ⟨ht, le_rfl⟩)
          (Eventually.of_forall fun N ↦ (hW_N N).mem_dt_ψ t ht)
      mem_dt_w := fun t ht ↦ by
        rw [(hdt t ht).2.2]
        exact (isClosed_meanZeroL2 P.L).mem_of_tendsto
          (((hconv t ht).2.2.2.2.2).tendsto_at ⟨ht, le_rfl⟩)
          (Eventually.of_forall fun N ↦ (hW_N N).mem_dt_w t ht)
      weak_pde1 := fun v hv t ht ↦ by
        let G : ℕ → ℝ → ℝ := fun N τ ↦
          -P.k₁ * ⟪h1DerivL P.L (h2ToH1L P.L (galerkinPhi P g Y₀ N τ)) +
            h1ValL P.L (h2ToH1L P.L (galerkinPsi P g Y₀ N τ)) +
            P.l • h1ValL P.L (h2ToH1L P.L (galerkinW P g Y₀ N τ)), h1DerivL P.L v⟫_ℝ +
          P.l * P.k₃ * ⟪h1DerivL P.L (h2ToH1L P.L (galerkinW P g Y₀ N τ)) -
            P.l • h1ValL P.L (h2ToH1L P.L (galerkinPhi P g Y₀ N τ)), h1ValL P.L v⟫_ℝ
        let G_lim : ℝ → ℝ := fun τ ↦
          -P.k₁ * ⟪h1DerivL P.L (φ τ) + h1ValL P.L (ψ τ) + P.l • h1ValL P.L (w τ),
            h1DerivL P.L v⟫_ℝ +
          P.l * P.k₃ * ⟪h1DerivL P.L (w τ) - P.l • h1ValL P.L (φ τ), h1ValL P.L v⟫_ℝ
        have hG_unif : ∀ T ≥ 0, TendstoUniformlyOn G G_lim atTop (Icc 0 T) := fun T hT ↦ by
          have c1 := (hconv T hT).1; have c2 := (hconv T hT).2.1; have c3 := (hconv T hT).2.2.1
          have d1 := ((h1DerivL P.L).uniformContinuous.comp_tendstoUniformlyOn c1)
          have v2 := ((h1ValL P.L).uniformContinuous.comp_tendstoUniformlyOn c2)
          have v3 := ((h1ValL P.L).uniformContinuous.comp_tendstoUniformlyOn c3)
          have d3 := ((h1DerivL P.L).uniformContinuous.comp_tendstoUniformlyOn c3)
          have v1 := ((h1ValL P.L).uniformContinuous.comp_tendstoUniformlyOn c1)
          have hD := (d1.add v2).add (tendstoUniformlyOn_const_smul P.l v3)
          have hB := d3.sub (tendstoUniformlyOn_const_smul P.l v1)
          have h1 := tendstoUniformlyOn_const_mul (-P.k₁)
            (tendstoUniformlyOn_inner_const (h1DerivL P.L v) hD)
          have h2 := tendstoUniformlyOn_const_mul (P.l * P.k₃)
            (tendstoUniformlyOn_inner_const (h1ValL P.L v) hB)
          exact h1.add h2
        have hG_cont : ∀ N, ContinuousOn (G N) (Ici 0) := fun N ↦ by
          have c1 := (hW_N N).cont_φ; have c2 := (hW_N N).cont_ψ; have c3 := (hW_N N).cont_w
          dsimp [G]; fun_prop
        exact hasDerivWithinAt_of_tendstoUniformlyOn
          (fun τ hτ ↦ by
            have h0 := (((innerSL ℝ (h1ValL P.L v)).continuous.tendsto _).comp
              (((hconv τ hτ).2.2.2.1).tendsto_at ⟨hτ, le_rfl⟩)).const_mul P.ρ₁
            have hdt_φ : dtL2 φ τ = φt τ := (hdt τ hτ).1
            change Tendsto
              (fun N ↦ P.ρ₁ * ⟪h1ValL P.L v,
                dtL2 (fun τ₁ ↦ h2ToH1L P.L (galerkinPhi P g Y₀ N τ₁)) τ⟫_ℝ)
              atTop (𝓝 (P.ρ₁ * ⟪h1ValL P.L v, φt τ⟫_ℝ)) at h0
            rw [← hdt_φ, real_inner_comm] at h0
            exact h0.congr fun N ↦ congrArg (P.ρ₁ * ·) (real_inner_comm _ _))
          hG_unif hG_cont (fun N τ hτ ↦ (hW_N N).weak_pde1 v hv τ hτ) ht
      weak_pde2 := fun v hv t ht ↦ by
        let G : ℕ → ℝ → ℝ := fun N τ ↦
          -P.k₂ * ⟪h1DerivL P.L (h2ToH1L P.L (galerkinPsi P g Y₀ N τ)), h1DerivL P.L v⟫_ℝ -
          P.k₁ * ⟪h1DerivL P.L (h2ToH1L P.L (galerkinPhi P g Y₀ N τ)) +
            h1ValL P.L (h2ToH1L P.L (galerkinPsi P g Y₀ N τ)) +
            P.l • h1ValL P.L (h2ToH1L P.L (galerkinW P g Y₀ N τ)), h1ValL P.L v⟫_ℝ +
          ∫ s in (0 : ℝ)..τ, g (τ - s) *
            ⟪h1DerivL P.L (h2ToH1L P.L (galerkinPsi P g Y₀ N s)), h1DerivL P.L v⟫_ℝ
        let G_lim : ℝ → ℝ := fun τ ↦
          -P.k₂ * ⟪h1DerivL P.L (ψ τ), h1DerivL P.L v⟫_ℝ -
          P.k₁ * ⟪h1DerivL P.L (φ τ) + h1ValL P.L (ψ τ) + P.l • h1ValL P.L (w τ),
            h1ValL P.L v⟫_ℝ +
          ∫ s in (0 : ℝ)..τ, g (τ - s) * ⟪h1DerivL P.L (ψ s), h1DerivL P.L v⟫_ℝ
        have hG_unif : ∀ T ≥ 0, TendstoUniformlyOn G G_lim atTop (Icc 0 T) := fun T hT ↦ by
          have c1 := (hconv T hT).1; have c2 := (hconv T hT).2.1; have c3 := (hconv T hT).2.2.1
          have d2 := ((h1DerivL P.L).uniformContinuous.comp_tendstoUniformlyOn c2)
          have h1 := tendstoUniformlyOn_const_mul (-P.k₂)
            (tendstoUniformlyOn_inner_const (h1DerivL P.L v) d2)
          have hD := (((h1DerivL P.L).uniformContinuous.comp_tendstoUniformlyOn c1).add
            ((h1ValL P.L).uniformContinuous.comp_tendstoUniformlyOn c2)).add
            (tendstoUniformlyOn_const_smul P.l
              ((h1ValL P.L).uniformContinuous.comp_tendstoUniformlyOn c3))
          have h2 := tendstoUniformlyOn_const_mul P.k₁
            (tendstoUniformlyOn_inner_const (h1ValL P.L v) hD)
          have h3 : TendstoUniformlyOn
              (fun N τ ↦ ∫ s in (0 : ℝ)..τ, g (τ - s) *
                ⟪h1DerivL P.L (h2ToH1L P.L (galerkinPsi P g Y₀ N s)), h1DerivL P.L v⟫_ℝ)
              (fun τ ↦ ∫ s in (0 : ℝ)..τ, g (τ - s) * ⟪h1DerivL P.L (ψ s), h1DerivL P.L v⟫_ℝ)
              atTop (Icc 0 T) := by
            rw [Metric.tendstoUniformlyOn_iff] at d2 ⊢
            intro ε hε
            let M_g : ℝ := (kernelMass g + 1) * (‖h1DerivL P.L v‖ + 1)
            have hMg_pos : 0 < M_g := by have := hA1.kernelMass_nonneg; positivity
            obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (d2 (ε / M_g) (div_pos hε hMg_pos))
            refine eventually_atTop.mpr ⟨N₀, fun N hN τ hτ ↦ ?_⟩
            have hsub_g : ContinuousOn (fun s ↦ g (τ - s)) (Icc 0 τ) :=
              hA1.continuousOn.comp (continuous_const.sub continuous_id).continuousOn
                fun _ hs ↦ sub_nonneg.mpr hs.2
            have h1c : ContinuousOn (fun s ↦
                ⟪h1DerivL P.L (h2ToH1L P.L (galerkinPsi P g Y₀ N s)), h1DerivL P.L v⟫_ℝ)
                (Icc 0 τ) :=
              (((h1DerivL P.L).continuous.comp_continuousOn
                (((hW_N N).cont_ψ).mono Icc_subset_Ici_self)).inner continuousOn_const)
            have h2c : ContinuousOn (fun s ↦ ⟪h1DerivL P.L (ψ s), h1DerivL P.L v⟫_ℝ)
                (Icc 0 τ) :=
              (((h1DerivL P.L).continuous.comp_continuousOn
                (hcont_ψ.mono Icc_subset_Ici_self)).inner continuousOn_const)
            have hint1 := (hsub_g.mul h1c).intervalIntegrable_of_Icc (μ := volume) hτ.1
            have hint2 := (hsub_g.mul h2c).intervalIntegrable_of_Icc (μ := volume) hτ.1
            have hsub_int :
                (∫ s in (0 : ℝ)..τ,
                    g (τ - s) * ⟪h1DerivL P.L (h2ToH1L P.L (galerkinPsi P g Y₀ N s)),
                      h1DerivL P.L v⟫_ℝ) -
                  (∫ s in (0 : ℝ)..τ, g (τ - s) * ⟪h1DerivL P.L (ψ s), h1DerivL P.L v⟫_ℝ) =
                ∫ s in (0 : ℝ)..τ,
                  (g (τ - s) * ⟪h1DerivL P.L (h2ToH1L P.L (galerkinPsi P g Y₀ N s)),
                      h1DerivL P.L v⟫_ℝ -
                    g (τ - s) * ⟪h1DerivL P.L (ψ s), h1DerivL P.L v⟫_ℝ) :=
              (intervalIntegral.integral_sub hint1 hint2).symm
            rw [dist_comm, dist_eq_norm, hsub_int]
            refine (intervalIntegral.norm_integral_le_integral_norm hτ.1).trans_lt ?_
            have hpt : ∀ s ∈ Icc 0 τ,
                ‖g (τ - s) * ⟪h1DerivL P.L (h2ToH1L P.L (galerkinPsi P g Y₀ N s)),
                    h1DerivL P.L v⟫_ℝ -
                  g (τ - s) * ⟪h1DerivL P.L (ψ s), h1DerivL P.L v⟫_ℝ‖ ≤
                  g (τ - s) * ((ε / M_g) * ‖h1DerivL P.L v‖) := fun s hs ↦ by
              rw [Real.norm_eq_abs, ← mul_sub, ← inner_sub_left, abs_mul,
                abs_of_nonneg (hA1.nonneg _ (sub_nonneg.mpr hs.2))]
              refine mul_le_mul_of_nonneg_left ?_ (hA1.nonneg _ (sub_nonneg.mpr hs.2))
              have hd := hN₀ N hN s ⟨hs.1, hs.2.trans hτ.2⟩
              rw [dist_comm, dist_eq_norm] at hd
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right hd.le (norm_nonneg _))
            refine (intervalIntegral.integral_mono_on hτ.1
              (((hsub_g.mul h1c).sub (hsub_g.mul h2c)).norm.intervalIntegrable_of_Icc hτ.1)
              ((hsub_g.mul_const _).intervalIntegrable_of_Icc hτ.1) hpt).trans_lt ?_
            rw [intervalIntegral.integral_mul_const]
            have hsub := intervalIntegral.integral_comp_sub_left g τ (a := 0) (b := τ)
            simp only [sub_self, sub_zero] at hsub
            rw [hsub]
            have hki := integral_kernel_le_kernelMass hA1 hτ.1
            calc (∫ s in (0 : ℝ)..τ, g s) * ((ε / M_g) * ‖h1DerivL P.L v‖)
                ≤ kernelMass g * ((ε / M_g) * ‖h1DerivL P.L v‖) :=
                  mul_le_mul_of_nonneg_right hki (by positivity)
              _ < (kernelMass g + 1) * ((ε / M_g) * (‖h1DerivL P.L v‖ + 1)) := by
                  have hpos1 : 0 < ε / M_g := div_pos hε hMg_pos
                  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (lt_add_one _)
                    (mul_le_mul_of_nonneg_left (lt_add_one _).le hpos1.le)
                    hA1.kernelMass_nonneg (by positivity)
              _ = ε := by
                  have hkm1 : kernelMass g + 1 ≠ 0 := by linarith [hA1.kernelMass_nonneg]
                  dsimp [M_g]; field_simp [hMg_pos.ne', hkm1]
          exact (h1.sub h2).add h3
        have hG_cont : ∀ N, ContinuousOn (G N) (Ici 0) := fun N ↦ by
          have c1 := (hW_N N).cont_φ; have c2 := (hW_N N).cont_ψ; have c3 := (hW_N N).cont_w
          refine (by fun_prop : ContinuousOn (fun τ ↦
            -P.k₂ * ⟪h1DerivL P.L (h2ToH1L P.L (galerkinPsi P g Y₀ N τ)), h1DerivL P.L v⟫_ℝ -
            P.k₁ * ⟪h1DerivL P.L (h2ToH1L P.L (galerkinPhi P g Y₀ N τ)) +
              h1ValL P.L (h2ToH1L P.L (galerkinPsi P g Y₀ N τ)) +
              P.l • h1ValL P.L (h2ToH1L P.L (galerkinW P g Y₀ N τ)),
              h1ValL P.L v⟫_ℝ) (Ici 0)).add ?_
          rw [continuousOn_Ici_iff_forall_Icc]; intro T hT
          let F_k : ℝ → ℝ → ℝ := fun s τ ↦ g (max (τ - s) 0) *
            ⟪h1DerivL P.L (h2ToH1L P.L (galerkinPsi P g Y₀ N s)), h1DerivL P.L v⟫_ℝ
          have hFk : ContinuousOn F_k.uncurry (Icc 0 T ×ˢ Icc 0 T) :=
            ((hA1.continuousOn.comp_continuous
                ((continuous_snd.sub continuous_fst).max continuous_const)
                fun _ ↦ le_max_right _ _).continuousOn).mul
              ((((h1DerivL P.L).continuous.comp_continuousOn
                (c2.mono Icc_subset_Ici_self)).inner continuousOn_const).comp
                continuousOn_fst fun p hp ↦ hp.1)
          have h0 := intervalIntegral.continuousOn_integral_upper_of_continuousOn
            (a := 0) hFk ⟨le_rfl, hT⟩ continuousOn_id fun τ hτ ↦ hτ
          refine h0.congr fun τ hτ ↦ ?_
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le hτ.1] at hs
          simp [F_k, max_eq_left (sub_nonneg.mpr hs.2)]
        exact hasDerivWithinAt_of_tendstoUniformlyOn
          (fun τ hτ ↦ by
            have h0 := (((innerSL ℝ (h1ValL P.L v)).continuous.tendsto _).comp
              (((hconv τ hτ).2.2.2.2.1).tendsto_at ⟨hτ, le_rfl⟩)).const_mul P.ρ₂
            have hdt_ψ : dtL2 ψ τ = ψt τ := (hdt τ hτ).2.1
            change Tendsto
              (fun N ↦ P.ρ₂ * ⟪h1ValL P.L v,
                dtL2 (fun τ₁ ↦ h2ToH1L P.L (galerkinPsi P g Y₀ N τ₁)) τ⟫_ℝ)
              atTop (𝓝 (P.ρ₂ * ⟪h1ValL P.L v, ψt τ⟫_ℝ)) at h0
            rw [← hdt_ψ, real_inner_comm] at h0
            exact h0.congr fun N ↦ congrArg (P.ρ₂ * ·) (real_inner_comm _ _))
          hG_unif hG_cont (fun N τ hτ ↦ (hW_N N).weak_pde2 v hv τ hτ) ht
      weak_pde3 := fun v hv t ht ↦ by
        let G : ℕ → ℝ → ℝ := fun N τ ↦
          -P.k₃ * ⟪h1DerivL P.L (h2ToH1L P.L (galerkinW P g Y₀ N τ)) -
            P.l • h1ValL P.L (h2ToH1L P.L (galerkinPhi P g Y₀ N τ)), h1DerivL P.L v⟫_ℝ -
          P.l * P.k₁ * ⟪h1DerivL P.L (h2ToH1L P.L (galerkinPhi P g Y₀ N τ)) +
            h1ValL P.L (h2ToH1L P.L (galerkinPsi P g Y₀ N τ)) +
            P.l • h1ValL P.L (h2ToH1L P.L (galerkinW P g Y₀ N τ)), h1ValL P.L v⟫_ℝ
        let G_lim : ℝ → ℝ := fun τ ↦
          -P.k₃ * ⟪h1DerivL P.L (w τ) - P.l • h1ValL P.L (φ τ), h1DerivL P.L v⟫_ℝ -
          P.l * P.k₁ * ⟪h1DerivL P.L (φ τ) + h1ValL P.L (ψ τ) + P.l • h1ValL P.L (w τ),
            h1ValL P.L v⟫_ℝ
        have hG_unif : ∀ T ≥ 0, TendstoUniformlyOn G G_lim atTop (Icc 0 T) := fun T hT ↦ by
          have c1 := (hconv T hT).1; have c2 := (hconv T hT).2.1; have c3 := (hconv T hT).2.2.1
          have d1 := ((h1DerivL P.L).uniformContinuous.comp_tendstoUniformlyOn c1)
          have v2 := ((h1ValL P.L).uniformContinuous.comp_tendstoUniformlyOn c2)
          have v3 := ((h1ValL P.L).uniformContinuous.comp_tendstoUniformlyOn c3)
          have d3 := ((h1DerivL P.L).uniformContinuous.comp_tendstoUniformlyOn c3)
          have v1 := ((h1ValL P.L).uniformContinuous.comp_tendstoUniformlyOn c1)
          have hD := (d1.add v2).add (tendstoUniformlyOn_const_smul P.l v3)
          have hB := d3.sub (tendstoUniformlyOn_const_smul P.l v1)
          have h1 := tendstoUniformlyOn_const_mul (-P.k₃)
            (tendstoUniformlyOn_inner_const (h1DerivL P.L v) hB)
          have h2 := tendstoUniformlyOn_const_mul (P.l * P.k₁)
            (tendstoUniformlyOn_inner_const (h1ValL P.L v) hD)
          exact h1.sub h2
        have hG_cont : ∀ N, ContinuousOn (G N) (Ici 0) := fun N ↦ by
          have c1 := (hW_N N).cont_φ; have c2 := (hW_N N).cont_ψ; have c3 := (hW_N N).cont_w
          dsimp [G]; fun_prop
        exact hasDerivWithinAt_of_tendstoUniformlyOn
          (fun τ hτ ↦ by
            have h0 := (((innerSL ℝ (h1ValL P.L v)).continuous.tendsto _).comp
              (((hconv τ hτ).2.2.2.2.2).tendsto_at ⟨hτ, le_rfl⟩)).const_mul P.ρ₁
            have hdt_w : dtL2 w τ = wt τ := (hdt τ hτ).2.2
            change Tendsto
              (fun N ↦ P.ρ₁ * ⟪h1ValL P.L v,
                dtL2 (fun τ₁ ↦ h2ToH1L P.L (galerkinW P g Y₀ N τ₁)) τ⟫_ℝ)
              atTop (𝓝 (P.ρ₁ * ⟪h1ValL P.L v, wt τ⟫_ℝ)) at h0
            rw [← hdt_w, real_inner_comm] at h0
            exact h0.congr fun N ↦ congrArg (P.ρ₁ * ·) (real_inner_comm _ _))
          hG_unif hG_cont (fun N τ hτ ↦ (hW_N N).weak_pde3 v hv τ hτ) ht
      ic_φ := by
        have h0 : φ 0 = ∑' n, Y₀ n 0 • sinModeH1 P.hL n := by
          dsimp only [φ]; refine tsum_congr fun n ↦ ?_; rw [modeState_zero]
        rw [h0]; simp_rw [Y₀, initialModalState_def, mkModeVec_zero]
        exact (hasSum_sinModeH1 P.hL hφ₀).tsum_eq
      ic_φt := by
        have hdt0 : dtL2 φ 0 = φt 0 := (hdt 0 le_rfl).1
        rw [hdt0]
        have h0 : φt 0 = ∑' n, Y₀ n 1 • sinModeL2 P.hL n := by
          dsimp only [φt]; refine tsum_congr fun n ↦ ?_; rw [modeState_zero]
        rw [h0]
        have hrep : HasSum (fun n ↦ ⟪φ₁, sinModeL2 P.hL n⟫_ℝ • sinModeL2 P.hL n) φ₁ := by
          simpa only [HilbertBasis.repr_apply_apply, sinHilbertBasis_apply,
            real_inner_comm (sinModeL2 P.hL _) φ₁] using (sinHilbertBasis P.hL).hasSum_repr φ₁
        simp_rw [Y₀, initialModalState_def, mkModeVec_one]; exact hrep.tsum_eq
      ic_ψ := by
        have h0 : ψ 0 = ∑' n, Y₀ n 2 • cosModeH1 P.hL n := by
          dsimp only [ψ]; refine tsum_congr fun n ↦ ?_; rw [modeState_zero]
        rw [h0]; simp_rw [Y₀, initialModalState_def, mkModeVec_two]
        exact (hasSum_cosModeH1 P.hL hψ₀).tsum_eq
      ic_ψt := by
        have hdt0 : dtL2 ψ 0 = ψt 0 := (hdt 0 le_rfl).2.1
        rw [hdt0]
        have h0 : ψt 0 = ∑' n, Y₀ n 3 • cosModeL2 P.hL n := by
          dsimp only [ψt]; refine tsum_congr fun n ↦ ?_; rw [modeState_zero]
        rw [h0]; simp_rw [Y₀, initialModalState_def, mkModeVec_three]
        exact (hasSum_cosModeL2 P.hL hψ₁).tsum_eq
      ic_w := by
        have h0 : w 0 = ∑' n, Y₀ n 4 • cosModeH1 P.hL n := by
          dsimp only [w]; refine tsum_congr fun n ↦ ?_; rw [modeState_zero]
        rw [h0]; simp_rw [Y₀, initialModalState_def, mkModeVec_four]
        exact (hasSum_cosModeH1 P.hL hw₀).tsum_eq
      ic_wt := by
        have hdt0 : dtL2 w 0 = wt 0 := (hdt 0 le_rfl).2.2
        rw [hdt0]
        have h0 : wt 0 = ∑' n, Y₀ n 5 • cosModeL2 P.hL n := by
          dsimp only [wt]; refine tsum_congr fun n ↦ ?_; rw [modeState_zero]
        rw [h0]; simp_rw [Y₀, initialModalState_def, mkModeVec_five]
        exact (hasSum_cosModeL2 P.hL hw₁).tsum_eq }
  exact hW

/-- **Theorem 2.1 (Weak Well-Posedness)** (`\label{t1s2}`, `main.tex:429`): for initial data
`(φ₀, φ₁) ∈ H¹_0 × L²` and `(ψ₀, ψ₁), (w₀, w₁) ∈ H¹_* × L²_*` under `(A1)`, there exists a
unique global weak solution `(φ, ψ, w)` on `[0, ∞)`. -/
theorem exists_unique_weakSolution {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g)
    {φ₀ : SpaceH1 P.L} (hφ₀ : φ₀ ∈ DirichletH1 P.L) (φ₁ : SpaceL2 P.L)
    {ψ₀ : SpaceH1 P.L} (hψ₀ : ψ₀ ∈ MeanZeroH1 P.L) {ψ₁ : SpaceL2 P.L} (hψ₁ : ψ₁ ∈ MeanZeroL2 P.L)
    {w₀ : SpaceH1 P.L} (hw₀ : w₀ ∈ MeanZeroH1 P.L) {w₁ : SpaceL2 P.L} (hw₁ : w₁ ∈ MeanZeroL2 P.L) :
    ∃ φ ψ w : ℝ → SpaceH1 P.L,
      IsWeakSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w ∧
      ∀ φ' ψ' w' : ℝ → SpaceH1 P.L,
        IsWeakSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ' ψ' w' →
        ∀ t ≥ 0, φ t = φ' t ∧ ψ t = ψ' t ∧ w t = w' t :=
  ⟨_, _, _, isWeakSolution_modalLimit hA1 hφ₀ φ₁ hψ₀ hψ₁ hw₀ hw₁,
    fun _ _ _ hW' _ ht ↦ unique_weakSolution hA1.continuousOn
      (isWeakSolution_modalLimit hA1 hφ₀ φ₁ hψ₀ hψ₁ hw₀ hw₁) hW' ht⟩

/-- **Galerkin Strong Approximation of Weak Solutions**: every weak solution `(φ, ψ, w)` is the
uniform-on-`[0, T]` limit of finite-mode Galerkin strong solutions `(galerkinPhi, galerkinPsi,
galerkinW)`, with uniform convergence of the energy `E_N(t) → E(t)` on every `[0, T]`. -/
theorem exists_galerkin_strongSolution_approx {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g)
    {φ₀ : SpaceH1 P.L} {φ₁ : SpaceL2 P.L}
    {ψ₀ : SpaceH1 P.L} {ψ₁ : SpaceL2 P.L}
    {w₀ : SpaceH1 P.L} {w₁ : SpaceL2 P.L}
    {φ ψ w : ℝ → SpaceH1 P.L}
    (hW : IsWeakSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w) :
    let Y₀ := initialModalState P φ₀ φ₁ ψ₀ ψ₁ w₀ w₁
    (∀ N, IsStrongSolution P g
      (∑ n ∈ Finset.range N, Y₀ n 0 • sinModeH2 P.hL n)
      (∑ n ∈ Finset.range N, Y₀ n 1 • sinModeH1 P.hL n)
      (∑ n ∈ Finset.range N, Y₀ n 2 • cosModeH2 P.hL n)
      (∑ n ∈ Finset.range N, Y₀ n 3 • cosModeH1 P.hL n)
      (∑ n ∈ Finset.range N, Y₀ n 4 • cosModeH2 P.hL n)
      (∑ n ∈ Finset.range N, Y₀ n 5 • cosModeH1 P.hL n)
      (galerkinPhi P g Y₀ N) (galerkinPsi P g Y₀ N) (galerkinW P g Y₀ N)) ∧
    (∀ T ≥ 0,
      TendstoUniformlyOn (fun N t ↦ h2ToH1L P.L (galerkinPhi P g Y₀ N t)) φ atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun N t ↦ h2ToH1L P.L (galerkinPsi P g Y₀ N t)) ψ atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun N t ↦ h2ToH1L P.L (galerkinW P g Y₀ N t)) w atTop (Icc 0 T) ∧
      TendstoUniformlyOn
        (fun N t ↦ energy P g (fun τ ↦ h2ToH1L P.L (galerkinPhi P g Y₀ N τ))
          (fun τ ↦ h2ToH1L P.L (galerkinPsi P g Y₀ N τ))
          (fun τ ↦ h2ToH1L P.L (galerkinW P g Y₀ N τ)) t)
        (energy P g φ ψ w) atTop (Icc 0 T)) := by
  dsimp only
  let Y₀ := initialModalState P φ₀ φ₁ ψ₀ ψ₁ w₀ w₁
  have hφ₀ : φ₀ ∈ DirichletH1 P.L := hW.ic_φ ▸ hW.mem_φ 0 le_rfl
  have hψ₀ : ψ₀ ∈ MeanZeroH1 P.L := hW.ic_ψ ▸ hW.mem_ψ 0 le_rfl
  have hψ₁ : ψ₁ ∈ MeanZeroL2 P.L := hW.ic_ψt ▸ hW.mem_dt_ψ 0 le_rfl
  have hw₀ : w₀ ∈ MeanZeroH1 P.L := hW.ic_w ▸ hW.mem_w 0 le_rfl
  have hw₁ : w₁ ∈ MeanZeroL2 P.L := hW.ic_wt ▸ hW.mem_dt_w 0 le_rfl
  have hWs := isWeakSolution_modalLimit hA1 hφ₀ φ₁ hψ₀ hψ₁ hw₀ hw₁
  have hY₀ := summable_initialModalState_weak hφ₀ φ₁ hψ₀ hψ₁ hw₀ hw₁
  obtain ⟨hconv, _, hconvE⟩ := weak_galerkin_convergence hA1 hY₀
  let φs : ℝ → SpaceH1 P.L := fun t ↦ ∑' n, modeState P g n (Y₀ n) t 0 • sinModeH1 P.hL n
  let ψs : ℝ → SpaceH1 P.L := fun t ↦ ∑' n, modeState P g n (Y₀ n) t 2 • cosModeH1 P.hL n
  let ws : ℝ → SpaceH1 P.L := fun t ↦ ∑' n, modeState P g n (Y₀ n) t 4 • cosModeH1 P.hL n
  have heq : ∀ t ≥ 0, φs t = φ t ∧ ψs t = ψ t ∧ ws t = w t := fun t ht ↦
    unique_weakSolution hA1.continuousOn hWs hW ht
  refine ⟨fun N ↦ isStrongSolution_galerkin hA1.continuousOn Y₀ N, fun T hT ↦ ?_⟩
  refine ⟨((hconv T hT).1).congr_right fun t ht ↦ (heq t ht.1).1,
    ((hconv T hT).2.1).congr_right fun t ht ↦ (heq t ht.1).2.1,
    ((hconv T hT).2.2.1).congr_right fun t ht ↦ (heq t ht.1).2.2,
    (hconvE T hT).congr_right fun t ht ↦ ?_⟩
  change energy P g φs ψs ws t = energy P g φ ψ w t
  rw [energy_def, energy_def]
  have hφ_eq : ∀ τ ≥ 0, h1ValL P.L (φs τ) = h1ValL P.L (φ τ) := fun τ hτ ↦
    congrArg (h1ValL P.L) (heq τ hτ).1
  have hψ_eq : ∀ τ ≥ 0, h1ValL P.L (ψs τ) = h1ValL P.L (ψ τ) := fun τ hτ ↦
    congrArg (h1ValL P.L) (heq τ hτ).2.1
  have hw_eq : ∀ τ ≥ 0, h1ValL P.L (ws τ) = h1ValL P.L (w τ) := fun τ hτ ↦
    congrArg (h1ValL P.L) (heq τ hτ).2.2
  have hdtφ : dtL2 φs t = dtL2 φ t := by
    rw [dtL2_def, dtL2_def]
    exact derivWithin_congr (fun τ hτ ↦ hφ_eq τ hτ) (hφ_eq t ht.1)
  have hdtψ : dtL2 ψs t = dtL2 ψ t := by
    rw [dtL2_def, dtL2_def]
    exact derivWithin_congr (fun τ hτ ↦ hψ_eq τ hτ) (hψ_eq t ht.1)
  have hdtw : dtL2 ws t = dtL2 w t := by
    rw [dtL2_def, dtL2_def]
    exact derivWithin_congr (fun τ hτ ↦ hw_eq τ hτ) (hw_eq t ht.1)
  rw [hdtφ, hdtψ, hdtw, (heq t ht.1).1, (heq t ht.1).2.1, (heq t ht.1).2.2, memoryConv_def,
    memoryConv_def]
  congr 2
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  rw [(heq t ht.1).2.1, (heq s hs.1).2.1]

end Papers.arxiv_2102_12590
end
