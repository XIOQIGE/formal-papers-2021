module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vo Anh Khoa, "Convergence of a spectral
   regularization of a time-reversed reaction-diffusion problem with high-order Sobolev-Gevrey
   smoothness", arXiv:2109.02870, https://arxiv.org/abs/2109.02870, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126666. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02870.SpectralCutoff

/-!
# Spectral Regularization for Locally Lipschitz Reaction-Diffusion Equations

This module re-exports `Papers.arxiv_2109_02870.SpectralCutoff` (cut-off nonlinearities,
forward time-evolution maps, linear variational source condition `thm3_linear_vsc`, and Case 1
globally Lipschitz convergence and stability rates `thm3_repaired_rate`, `cor1_repaired`,
`thm4_repaired`) and completes Case 2 (locally Lipschitz reaction-diffusion equations,
`thm5_repaired_rate`, `thm7_repaired`) together with the biological spruce-budworm and
multi-species mass-action kinetics network applications (`rem_based_on_thm5_budworm`,
`rem_based_on_thm5_multispecies`).

## Main declarations

* Case 2 (locally Lipschitz `F`) and initial-time logarithmic rate:
  `Papers.arxiv_2109_02870.cutoffParamCase2`, `Papers.arxiv_2109_02870.cutoffParamCase2_def`,
  `Papers.arxiv_2109_02870.one_le_cutoffParamCase2`,
  `Papers.arxiv_2109_02870.thm5_repaired_rate`,
  `Papers.arxiv_2109_02870.thm7_repaired`.
* Biological and chemical-reaction network applications:
  `Papers.arxiv_2109_02870.budwormF`, `Papers.arxiv_2109_02870.budwormF_def`,
  `Papers.arxiv_2109_02870.continuous_budwormF`,
  `Papers.arxiv_2109_02870.abs_budwormF_sub_le`,
  `Papers.arxiv_2109_02870.rem_based_on_thm5_budworm`,
  `Papers.arxiv_2109_02870.massActionF`, `Papers.arxiv_2109_02870.massActionF_def`,
  `Papers.arxiv_2109_02870.continuous_massActionF`,
  `Papers.arxiv_2109_02870.massActionLipConst`,
  `Papers.arxiv_2109_02870.massActionLipConst_nonneg`,
  `Papers.arxiv_2109_02870.memLp_massActionReal`, `Papers.arxiv_2109_02870.massActionReal`,
  `Papers.arxiv_2109_02870.toL2_massActionReal_ae_eq`,
  `Papers.arxiv_2109_02870.rem_based_on_thm5_multispecies`.

## Source correspondence

* `prob4.tex` (Section 2):
  - Theorem `\label{thm:5}`: `Papers.arxiv_2109_02870.thm5_repaired_rate`.
  - Remark `\label{rem:Based-on-the}`: `Papers.arxiv_2109_02870.rem_based_on_thm5_budworm`,
    `Papers.arxiv_2109_02870.rem_based_on_thm5_multispecies`.
  - Theorem `\label{thm:7}`: `Papers.arxiv_2109_02870.thm7_repaired`.

## Formalization Notes

* In `prob4.tex` (`thm:5`), verifying condition `(C₂)` directly with the growing Lipschitz constant
  `L(M_ε) = O(√(log ε⁻¹))` gives `exp(L(M_ε) (T - t)) = exp(O(√(log ε⁻¹)))` on `(0, T)` unless a
  two-stage backward bootstrap first confines `‖u_ε(τ) - u(τ)‖_{H^s} ≤ 1` on `[τ_*, T]` using the
  uniform `L₀ = L(C_emb (M_u + 1))` Lipschitz bound and then propagates across `[t, τ_*]` where
  `L(M_ε) (τ_* - t) = O(1)`; in addition, `F_{M_ε}(u) = F(u)` requires `‖u‖_∞ ≤ M_ε`, made explicit
  via `embeddingConst L s * M_u ≤ M_ε ε t`.
* In `prob4.tex` (`thm:7`), taking `min (T / 2) t_*` keeps the balanced time parameter `t_ε`
  strictly inside `(0, T)` for all `T > 0` and `ε ∈ (0, ε₀)`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2109_02870

/-! ### 4. Case 2 (`thm:5`, `thm:7`) -/

section Case2LocallyLipschitz

open PeriodicBox hiding mul_assoc mul_comm mul_zero mul_add mul_sub add_mul sub_mul

variable {d : ℕ}

/-- Spectral cut-off parameter `C_ε ≥ 1` for locally Lipschitz nonlinearities (`thm:5`). -/
def cutoffParamCase2 (T t s M_G β ε : ℝ) : ℝ :=
  max 1 ((2 / (T + t + s / 2)) *
    Real.log (max M_G 1 * Real.exp (s / 2) / ε ^ (1 / 2 - β)))

/-- Definitional formula for `Papers.arxiv_2109_02870.cutoffParamCase2`. -/
theorem cutoffParamCase2_def (T t s M_G β ε : ℝ) :
    cutoffParamCase2 T t s M_G β ε =
      max 1 ((2 / (T + t + s / 2)) *
        Real.log (max M_G 1 * Real.exp (s / 2) / ε ^ (1 / 2 - β))) := rfl

/-- `cutoffParamCase2` is always at least `1`. -/
theorem one_le_cutoffParamCase2 (T t s M_G β ε : ℝ) :
    1 ≤ cutoffParamCase2 T t s M_G β ε := le_max_left _ _

private lemma cutoffParamCase2_eq_sqrt {T t s M_G β ε : ℝ} (hε : 0 < ε) :
    cutoffParamCase2 T t s M_G β ε =
      max 1 ((2 / (T + t + s / 2)) *
        Real.log (max M_G 1 * Real.exp (s / 2) / Real.sqrt (ε ^ (1 - 2 * β)))) := by
  rw [cutoffParamCase2_def, Real.sqrt_eq_rpow, ← Real.rpow_mul hε.le,
    show (1 - 2 * β) * (1 / 2 : ℝ) = 1 / 2 - β by ring]

private lemma isBackwardHeatCutMild_restrict_right {a b : Fin d → ℝ} {hab : ∀ j, a j < b j}
    {s : ℝ} {hs : (d : ℝ) / 2 < s} {Fε : ℝ → ℝ} {hFεc : Continuous Fε} {t₀ t₁ T C_cut : ℝ}
    (ht₀₁ : t₀ ≤ t₁) {gTε : realSubmodule (fun j ↦ b j - a j) 0}
    {uε : ℝ → realSubmodule (fun j ↦ b j - a j) s}
    (huε : IsBackwardHeatCutMild a b hab hs Fε hFεc t₀ T C_cut gTε uε) :
    IsBackwardHeatCutMild a b hab hs Fε hFεc t₁ T C_cut gTε uε := by
  rw [isBackwardHeatCutMild_def] at huε ⊢
  exact ⟨huε.1.mono (Icc_subset_Icc_left ht₀₁), fun t ht ↦ huε.2 t (Icc_subset_Icc_left ht₀₁ ht)⟩

private lemma isBackwardHeatCutMild_restrict_left {a b : Fin d → ℝ} {hab : ∀ j, a j < b j}
    {s : ℝ} {hs : (d : ℝ) / 2 < s} {Fε : ℝ → ℝ} {hFεc : Continuous Fε} {t₀ t₁ T C_cut : ℝ}
    (ht₀₁ : t₀ ≤ t₁) (ht₁T : t₁ ≤ T) {gTε : realSubmodule (fun j ↦ b j - a j) 0}
    {uε : ℝ → realSubmodule (fun j ↦ b j - a j) s}
    (huε : IsBackwardHeatCutMild a b hab hs Fε hFεc t₀ T C_cut gTε uε) :
    IsBackwardHeatCutMild a b hab hs Fε hFεc t₀ t₁ C_cut
      (inclusionReal (fun j ↦ b j - a j) (nonneg_of_div_two_lt hs) (uε t₁)) uε := by
  let L := fun j ↦ b j - a j
  have hs0 := nonneg_of_div_two_lt hs
  let ι := inclusionReal L hs0
  have huε_d := (isBackwardHeatCutMild_def a b hab hs Fε hFεc t₀ T C_cut gTε uε).1 huε
  rw [isBackwardHeatCutMild_def]
  refine ⟨huε_d.1.mono (Icc_subset_Icc_right ht₁T), fun t ht ↦ ?_⟩
  have hinc (r₁ r₂ : ℝ) (y : realSubmodule L 0) : backwardHeatCutLiftReal L 0 s r₁ C_cut
      (ι (backwardHeatCutLiftReal L 0 s r₂ C_cut y)) =
      backwardHeatCutLiftReal L 0 s (r₁ + r₂) C_cut y := by
    apply Subtype.ext; ext k; dsimp only [ι]
    simp only [coe_backwardHeatCutLiftReal, coe_inclusionReal, backwardHeatCutLift_coeff,
      inclusion_coeff]
    split_ifs
    · rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; congr 3; ring
    · simp
  have hint_t₁T := intervalIntegrable_backwardHeatCutLiftReal_realCompose (hab := hab)
    (C := C_cut) hs hFεc ⟨ht₀₁, ht₁T⟩ huε_d.1
  have hint_tT := intervalIntegrable_backwardHeatCutLiftReal_realCompose (hab := hab)
    (C := C_cut) hs hFεc ⟨ht.1, ht.2.trans ht₁T⟩ huε_d.1
  let Φ : realSubmodule L 0 →L[ℝ] realSubmodule L s := backwardHeatCutLiftReal L 0 s (t₁ - t) C_cut
  have h1 := congrArg (Φ.comp ι) (huε_d.2 t₁ ⟨ht₀₁, ht₁T⟩)
  rw [ContinuousLinearMap.comp_apply, map_sub, ContinuousLinearMap.comp_apply,
    hinc (t₁ - t) (T - t₁) gTε, show (t₁ - t) + (T - t₁) = T - t by ring,
    ← ContinuousLinearMap.intervalIntegral_comp_comm (Φ.comp ι) hint_t₁T] at h1
  have hint_eq : (∫ τ in t₁..T, (Φ.comp ι) (backwardHeatCutLiftReal L 0 s (τ - t₁) C_cut
      (realComposeReal a b hab hs Fε hFεc (uε τ)))) = ∫ τ in t₁..T,
      backwardHeatCutLiftReal L 0 s (τ - t) C_cut (realComposeReal a b hab hs Fε hFεc (uε τ)) :=
    intervalIntegral.integral_congr fun τ _ ↦ by
      rw [ContinuousLinearMap.comp_apply, hinc (t₁ - t) (τ - t₁),
        show t₁ - t + (τ - t₁) = τ - t by ring]
  rw [hint_eq] at h1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint_tT.mono_set (by rw [uIcc_of_le ht.2, uIcc_of_le (ht.2.trans ht₁T)]
                          exact Icc_subset_Icc_right ht₁T))
    (hint_tT.mono_set (by rw [uIcc_of_le ht₁T, uIcc_of_le (ht.2.trans ht₁T)]
                          exact Icc_subset_Icc_left ht.2))
  have h2 := huε_d.2 t ⟨ht.1, ht.2.trans ht₁T⟩
  rw [← hsplit] at h2; rw [h2, h1]; abel

private lemma realComposeReal_cutoff_eq_F {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) {F : ℝ → ℝ} (hFc : Continuous F) {ℓ M : ℝ}
    (hM : embeddingConst (fun j ↦ b j - a j) s * M ≤ ℓ)
    {w : realSubmodule (fun j ↦ b j - a j) s} (hw : ‖w‖ ≤ M) :
    realComposeReal a b hab hs (cutoffNonlinear F ℓ) (continuous_cutoffNonlinear hFc ℓ) w =
      realComposeReal a b hab hs F hFc w := by
  apply Subtype.ext; apply (toL2 a b hab).injective; apply Lp.ext
  filter_upwards [toL2_realCompose_ae_eq a b hab hs (cutoffNonlinear F ℓ)
      (continuous_cutoffNonlinear hFc ℓ) w.1, toL2_realCompose_ae_eq a b hab hs F hFc w.1] with
    x hx1 hx2
  rw [coe_realComposeReal, coe_realComposeReal, hx1, hx2, ← realEval_def a b w x]
  rw [cutoffNonlinear_of_abs_le (((abs_realEval_le a b hs w x).trans
    (mul_le_mul_of_nonneg_left hw (embeddingConst_nonneg _ _))).trans hM)]

private lemma realComposeReal_sub_cutoff_zero {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) {F : ℝ → ℝ} (hFc : Continuous F) {t₀ t₁ ℓ M : ℝ}
    (hM : embeddingConst (fun j ↦ b j - a j) s * M ≤ ℓ)
    {u : ℝ → realSubmodule (fun j ↦ b j - a j) s} (hbd : ∀ τ ∈ Icc t₀ t₁, ‖u τ‖ ≤ M) :
    ∀ τ ∈ Icc t₀ t₁, ‖realComposeReal a b hab hs F hFc (u τ) - realComposeReal a b hab hs
        (cutoffNonlinear F ℓ) (continuous_cutoffNonlinear hFc ℓ) (u τ)‖ ≤ 0 := fun τ hτ ↦ by
  rw [realComposeReal_cutoff_eq_F hab hs hFc hM (hbd τ hτ), sub_self, norm_zero]

private lemma isBackwardHeatCutMild_cutoff_congr {a b : Fin d → ℝ} {hab : ∀ j, a j < b j}
    {s : ℝ} {hs : (d : ℝ) / 2 < s} {F : ℝ → ℝ} (hFc : Continuous F) {t₀ T C_cut ℓ₁ ℓ₂ M : ℝ}
    {gTε : realSubmodule (fun j ↦ b j - a j) 0} {uε : ℝ → realSubmodule (fun j ↦ b j - a j) s}
    (huε : IsBackwardHeatCutMild a b hab hs (cutoffNonlinear F ℓ₁)
      (continuous_cutoffNonlinear hFc ℓ₁) t₀ T C_cut gTε uε)
    (hbd : ∀ τ ∈ Icc t₀ T, ‖uε τ‖ ≤ M)
    (hM1 : embeddingConst (fun j ↦ b j - a j) s * M ≤ ℓ₁)
    (hM2 : embeddingConst (fun j ↦ b j - a j) s * M ≤ ℓ₂) :
    IsBackwardHeatCutMild a b hab hs (cutoffNonlinear F ℓ₂)
      (continuous_cutoffNonlinear hFc ℓ₂) t₀ T C_cut gTε uε := by
  rw [isBackwardHeatCutMild_def] at huε ⊢
  refine ⟨huε.1, fun t ht ↦ ?_⟩
  rw [huε.2 t ht]; congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le ht.2] at hτ
  have hw := hbd τ ⟨ht.1.trans hτ.1, hτ.2⟩
  rw [realComposeReal_cutoff_eq_F hab hs hFc hM1 hw, realComposeReal_cutoff_eq_F hab hs hFc hM2 hw]

private lemma isForwardHeatMild_cutoff_eq {a b : Fin d → ℝ} {hab : ∀ j, a j < b j} {s : ℝ}
    {hs : (d : ℝ) / 2 < s} {F : ℝ → ℝ} (hFc : Continuous F) {t₀ T ℓ M : ℝ}
    {u : ℝ → realSubmodule (fun j ↦ b j - a j) s}
    (hu : IsForwardHeatMild a b hab hs F hFc t₀ T u)
    (hM : embeddingConst (fun j ↦ b j - a j) s * M ≤ ℓ) (hbd : ∀ τ ∈ Icc t₀ T, ‖u τ‖ ≤ M) :
    IsForwardHeatMild a b hab hs (cutoffNonlinear F ℓ)
      (continuous_cutoffNonlinear hFc ℓ) t₀ T u := by
  rw [isForwardHeatMild_def] at hu ⊢
  refine ⟨hu.1, fun t₁ t₂ ht₁ ht₂ ht₁₂ ↦ ?_⟩
  rw [hu.2 t₁ t₂ ht₁ ht₂ ht₁₂]; congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le ht₁₂] at hτ
  rw [← realComposeReal_cutoff_eq_F hab hs hFc hM (hbd τ ⟨ht₁.1.trans hτ.1, hτ.2.trans ht₂.2⟩)]

private lemma norm_at_right_endpoint_le {a b : Fin d → ℝ} {hab : ∀ j, a j < b j} {s : ℝ}
    {hs : (d : ℝ) / 2 < s} {Fε : ℝ → ℝ} {hFεc : Continuous Fε} {t₀ T C_cut M_G δ : ℝ}
    (hC : 1 ≤ C_cut) {gTε : realSubmodule (fun j ↦ b j - a j) 0}
    {u uε : ℝ → realSubmodule (fun j ↦ b j - a j) s}
    (hu : IsForwardHeatMild a b hab hs Fε hFεc t₀ T u)
    (huε : IsBackwardHeatCutMild a b hab hs Fε hFεc t₀ T C_cut gTε uε)
    (ht₀T : t₀ ≤ T) (hT0 : 0 ≤ T)
    (hT_bd : ‖inclusionReal (fun j ↦ b j - a j) (nonneg_of_div_two_lt hs) (u T) - gTε‖ ≤ δ)
    (huT_gev : MemGevrey (fun j ↦ b j - a j) s T 1 (u T).1 ∧
      gevreyNorm (fun j ↦ b j - a j) s T 1 (u T).1 ≤ M_G) :
    ‖uε T - u T‖ ≤ Real.exp (-T * C_cut) * M_G + C_cut ^ (s / 2) * δ := by
  let L := fun j ↦ b j - a j
  have hs0 := nonneg_of_div_two_lt hs
  have huT := backwardHeatCutLiftReal_of_isForwardHeatMild hu C_cut ⟨ht₀T, le_rfl⟩
  have huεT := ((isBackwardHeatCutMild_def a b hab hs Fε hFεc t₀ T C_cut gTε uε).1 huε).2
    T ⟨ht₀T, le_rfl⟩
  rw [sub_self, intervalIntegral.integral_same, sub_zero] at huT huεT
  have h1 : ‖u T - spectralCutProjReal L s C_cut (u T)‖ ≤ Real.exp (-T * C_cut) * M_G := by
    have h := norm_sub_spectralCutProjReal_le_of_memGevrey huT_gev.1 hT0 one_pos hC
    rw [Real.rpow_one] at h; exact h.trans (mul_le_mul_of_nonneg_left huT_gev.2 (Real.exp_pos _).le)
  have h2 : ‖spectralCutProjReal L s C_cut (u T) - uε T‖ ≤ C_cut ^ (s / 2) * δ := by
    rw [huT, huεT, ← map_sub]
    have h := norm_backwardHeatCutLiftReal_le (L := L) (r := 0) (s := s) le_rfl hC hs0
      (inclusionReal L hs0 (u T) - gTε)
    rw [sub_zero, MulZeroClass.zero_mul, Real.exp_zero, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left hT_bd (Real.rpow_nonneg (zero_le_one.trans hC) _))
  rw [norm_sub_rev]
  exact (norm_sub_le_norm_sub_add_norm_sub (u T) (spectralCutProjReal L s C_cut (u T))
    (uε T)).trans (add_le_add h1 h2)

private lemma thm5_bootstrap {a b : Fin d → ℝ} {hab : ∀ j, a j < b j} {s : ℝ}
    {hs : (d : ℝ) / 2 < s} {T : ℝ} (hT : 0 < T) {F : ℝ → ℝ} (hFc : Continuous F)
    {M_G M_u R₀ L₀ C_cut ε M_eff t τ_star : ℝ}
    (hR₀ : R₀ = embeddingConst (fun j ↦ b j - a j) s * (M_u + 1)) (hMG : 0 ≤ M_G) (hL₀ : 0 ≤ L₀)
    (hF₀_lip : ∀ ξ₁ ξ₂, |cutoffNonlinear F R₀ ξ₁ - cutoffNonlinear F R₀ ξ₂| ≤ L₀ * |ξ₁ - ξ₂|)
    (hC1 : 1 ≤ C_cut) (hε0 : 0 < ε) (ht0 : 0 < t) (hR₀_lt : R₀ < M_eff)
    (ht_star : t ≤ τ_star) (hτ_lt : τ_star < T)
    (hamp_small : C_cut ^ (s / 2) * Real.exp ((T - t) * C_cut) * ε * Real.exp (L₀ * T) < 1 / 4)
    (hexp_K : Real.exp (-τ_star * C_cut) * (M_G + 1) * (1 + T * L₀ * Real.exp (L₀ * T)) < 1 / 4)
    {gTε : realSubmodule (fun j ↦ b j - a j) 0} {u uε : ℝ → realSubmodule (fun j ↦ b j - a j) s}
    (hu : IsForwardHeatMild a b hab hs F hFc 0 T u) (hu_bd : ∀ τ ∈ Icc 0 T, ‖u τ‖ ≤ M_u)
    (hu_gev : ∀ τ ∈ Icc t T, MemGevrey (fun j ↦ b j - a j) s τ 1 (u τ).1 ∧
      gevreyNorm (fun j ↦ b j - a j) s τ 1 (u τ).1 ≤ M_G)
    (hgT : ‖inclusionReal (fun j ↦ b j - a j) (nonneg_of_div_two_lt hs) (u T) - gTε‖ ≤ ε)
    (huε : IsBackwardHeatCutMild a b hab hs (cutoffNonlinear F M_eff)
      (continuous_cutoffNonlinear hFc M_eff) t T C_cut gTε uε) :
    ∀ τ ∈ Icc τ_star T, ‖uε τ - u τ‖ ≤ 1 := by
  have hτ_nn : 0 < τ_star := lt_of_lt_of_le ht0 ht_star
  have hRM₀ : embeddingConst (fun j ↦ b j - a j) s * M_u ≤ R₀ := by
    rw [hR₀]; exact mul_le_mul_of_nonneg_left (by linarith) (embeddingConst_nonneg _ _)
  have hT_close : ‖uε T - u T‖ < 1 / 2 := by
    have ht_le_T := ht_star.trans hτ_lt.le
    have huε_T := norm_at_right_endpoint_le hC1
      (isForwardHeatMild_cutoff_eq hFc (isForwardHeatMild_mono ht0.le hu) (hRM₀.trans hR₀_lt.le)
        (fun τ hτ ↦ hu_bd τ (Icc_subset_Icc_left ht0.le hτ)))
      huε ht_le_T hT.le hgT (hu_gev T ⟨ht_le_T, le_rfl⟩)
    have hT1 : Real.exp (-T * C_cut) * M_G < 1 / 4 := by
      have h1 := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith : -T ≤ -τ_star)
        (zero_le_one.trans hC1))
      have h2 : 1 ≤ 1 + T * L₀ * Real.exp (L₀ * T) :=
        le_add_of_nonneg_right (mul_nonneg (mul_nonneg hT.le hL₀) (Real.exp_pos _).le)
      exact ((mul_le_mul_of_nonneg_right h1 hMG).trans ((mul_le_mul_of_nonneg_left (by linarith)
        (Real.exp_pos _).le).trans (le_mul_of_one_le_right (by positivity) h2))).trans_lt hexp_K
    have hT2 : C_cut ^ (s / 2) * ε < 1 / 4 :=
      ((mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Real.rpow_nonneg
        (zero_le_one.trans hC1) _) (Real.one_le_exp (mul_nonneg (by linarith [ht_le_T])
        (zero_le_one.trans hC1)))) hε0.le).trans (le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp (mul_nonneg hL₀ hT.le)))).trans_lt hamp_small
    linarith
  by_contra hnot; push Not at hnot
  obtain ⟨τ_bad, hτ_bad, hgt1⟩ := hnot
  let S : Set ℝ := {τ ∈ Icc τ_star T | 1 ≤ ‖uε τ - u τ‖}
  have hcont_fn : ∀ a₀, τ_star ≤ a₀ → ContinuousOn (fun τ ↦ ‖uε τ - u τ‖) (Icc a₀ T) :=
    fun a₀ ha₀ ↦ (((isBackwardHeatCutMild_def a b hab hs (cutoffNonlinear F M_eff)
        (continuous_cutoffNonlinear hFc M_eff) t T C_cut gTε uε).1 huε).1.mono
      (Icc_subset_Icc_left (ht_star.trans ha₀)) |>.sub
      (((isForwardHeatMild_def a b hab hs F hFc 0 T u).1 hu).1.mono
        (Icc_subset_Icc_left (hτ_nn.le.trans ha₀)))).norm
  have hS_closed : IsClosed S :=
    (hcont_fn τ_star le_rfl).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_bdd : BddAbove S := ⟨T, fun _ hτ ↦ hτ.1.2⟩
  let τ₀ : ℝ := sSup S
  have hτ₀_mem : τ₀ ∈ S := hS_closed.csSup_mem ⟨τ_bad, hτ_bad, hgt1.le⟩ hS_bdd
  have hτ₀_lt : τ₀ < T := lt_of_le_of_ne hτ₀_mem.1.2 fun hEq ↦ by
    rw [hEq] at hτ₀_mem; linarith [hτ₀_mem.2]
  have hτ₀_bd : ∀ τ ∈ Icc τ₀ T, ‖uε τ - u τ‖ ≤ 1 := fun τ hτ ↦ by
    rcases eq_or_lt_of_le hτ.1 with rfl | hgt
    · by_contra hgt_1; push Not at hgt_1
      obtain ⟨τ', hτ'1, hτ'2⟩ := intermediate_value_Icc' hτ₀_lt.le
        (hcont_fn τ₀ hτ₀_mem.1.1) ⟨by linarith [hT_close], hgt_1.le⟩
      have hτ'_gt : τ₀ < τ' := lt_of_le_of_ne hτ'1.1 fun hEq ↦ by rw [← hEq] at hτ'2; linarith
      exact not_lt_of_ge (le_csSup hS_bdd ⟨⟨hτ₀_mem.1.1.trans hτ'1.1, hτ'1.2⟩, hτ'2.ge⟩) hτ'_gt
    · by_contra hgt_1; push Not at hgt_1
      exact not_lt_of_ge (le_csSup hS_bdd ⟨⟨hτ₀_mem.1.1.trans hτ.1, hτ.2⟩, hgt_1.le⟩) hgt
  have huε_bd0 : ∀ τ ∈ Icc τ₀ T, ‖uε τ‖ ≤ M_u + 1 := fun τ hτ ↦ by
    have htri : ‖uε τ‖ ≤ ‖u τ‖ + ‖uε τ - u τ‖ := calc
      ‖uε τ‖ = ‖u τ + (uε τ - u τ)‖ := by congr 1; abel
      _ ≤ ‖u τ‖ + ‖uε τ - u τ‖ := norm_add_le _ _
    linarith [hu_bd τ ⟨hτ_nn.le.trans (hτ₀_mem.1.1.trans hτ.1), hτ.2⟩, hτ₀_bd τ hτ]
  have huε_R₀ := isBackwardHeatCutMild_cutoff_congr hFc
    (isBackwardHeatCutMild_restrict_right (ht_star.trans hτ₀_mem.1.1) huε) huε_bd0
    (by rw [← hR₀]; exact hR₀_lt.le) (by rw [← hR₀])
  have hF_diff0 := realComposeReal_sub_cutoff_zero hab hs hFc hRM₀
    (fun τ (hτ : τ ∈ Icc τ₀ T) ↦ hu_bd τ ⟨hτ_nn.le.trans (hτ₀_mem.1.1.trans hτ.1), hτ.2⟩)
  have hbd0 := norm_sub_backwardHeatCut_le (hτ_nn.le.trans hτ₀_mem.1.1) hC1
    (isForwardHeatMild_mono (hτ_nn.le.trans hτ₀_mem.1.1) hu) huε_R₀ hL₀ le_rfl hF₀_lip hgT
    hF_diff0 (fun τ hτ ↦ hu_gev τ ⟨ht_star.trans (hτ₀_mem.1.1.trans hτ.1), hτ.2⟩)
    ⟨le_rfl, hτ₀_lt.le⟩
  have hTτ₀ : T - τ₀ ≤ T := by linarith [hτ_nn, hτ₀_mem.1.1]
  have hexp_L₀ : Real.exp (L₀ * (T - τ₀)) ≤ Real.exp (L₀ * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hTτ₀ hL₀)
  have hamp_τ₀ : C_cut ^ (s / 2) * Real.exp ((T - τ₀) * C_cut) * ε * Real.exp (L₀ * (T - τ₀)) <
      1 / 4 :=
    (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (by linarith [hτ₀_mem.1.1, ht_star]) (zero_le_one.trans hC1)))
      (Real.rpow_nonneg (zero_le_one.trans hC1) _)) hε0.le) hexp_L₀
      (Real.exp_pos _).le (by positivity)).trans_lt hamp_small
  have htail_τ₀ : Real.exp (-τ₀ * C_cut) * M_G +
      (T - τ₀) * L₀ * M_G * Real.exp (-τ₀ * C_cut) * Real.exp (L₀ * (T - τ₀)) < 1 / 4 := by
    have hexp_τ₀ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith [hτ₀_mem.1.1])
      (zero_le_one.trans hC1) : -τ₀ * C_cut ≤ -τ_star * C_cut)
    calc
      _ = Real.exp (-τ₀ * C_cut) * M_G * (1 + (T - τ₀) * L₀ * Real.exp (L₀ * (T - τ₀))) := by ring
      _ ≤ Real.exp (-τ_star * C_cut) * (M_G + 1) * (1 + T * L₀ * Real.exp (L₀ * T)) :=
          mul_le_mul (mul_le_mul hexp_τ₀ (by linarith) hMG (Real.exp_pos _).le)
            (add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_right hTτ₀ hL₀) hexp_L₀
              (Real.exp_pos _).le (mul_nonneg hT.le hL₀)))
            (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by linarith [hτ₀_lt]) hL₀)
              (Real.exp_pos _).le)) (by positivity)
      _ < 1 / 4 := hexp_K
  rw [norm_sub_rev] at hbd0
  have hlt1 : ‖uε τ₀ - u τ₀‖ < 1 / 2 := hbd0.trans_lt (by
    rw [show Real.exp (-τ₀ * C_cut) * M_G + (C_cut ^ (s / 2) * Real.exp ((T - τ₀) * C_cut) * ε +
        (T - τ₀) * (C_cut ^ (s / 2) * Real.exp (T * C_cut) * 0 + L₀ * M_G) *
          Real.exp (-τ₀ * C_cut)) * Real.exp (L₀ * (T - τ₀)) =
        (Real.exp (-τ₀ * C_cut) * M_G + (T - τ₀) * L₀ * M_G * Real.exp (-τ₀ * C_cut) *
          Real.exp (L₀ * (T - τ₀))) + C_cut ^ (s / 2) * Real.exp ((T - τ₀) * C_cut) * ε *
          Real.exp (L₀ * (T - τ₀)) by ring]
    linarith)
  linarith [hτ₀_mem.2]

private lemma thm5_stage2 {a b : Fin d → ℝ} {hab : ∀ j, a j < b j} {s : ℝ}
    {hs : (d : ℝ) / 2 < s} {T : ℝ} (hT : 0 < T) {F : ℝ → ℝ} (hFc : Continuous F)
    {M_G M_u R₀ L₀ L_eff K_L2 C_cut ε η M_eff t τ_star C_tail C_amp : ℝ}
    (hR₀ : R₀ = embeddingConst (fun j ↦ b j - a j) s * (M_u + 1))
    (hMG : 0 ≤ M_G) (hL₀ : 0 ≤ L₀) (hL_eff : 0 ≤ L_eff)
    (hF₀_lip : ∀ ξ₁ ξ₂, |cutoffNonlinear F R₀ ξ₁ - cutoffNonlinear F R₀ ξ₂| ≤ L₀ * |ξ₁ - ξ₂|)
    (hFε_lip : ∀ ξ₁ ξ₂, |cutoffNonlinear F M_eff ξ₁ - cutoffNonlinear F M_eff ξ₂| ≤
      L_eff * |ξ₁ - ξ₂|)
    (hC1 : 1 ≤ C_cut) (hε0 : 0 < ε) (hεη : ε ≤ η) (hη0 : 0 < η) (ht : t ∈ Ioo 0 T)
    (hR₀_lt : R₀ < M_eff) (htk : t < τ_star) (hτ_lt : τ_star < T)
    (hL_eff_bd : L_eff * (τ_star - t) ≤ K_L2)
    (htail_η : Real.exp (-t * C_cut) ≤ C_tail * η ^ (t / (T + t + s / 2)))
    (hamp_η : C_cut ^ (s / 2) * Real.exp ((T - t) * C_cut) * η ≤
      C_amp * η ^ (t / (T + t + s / 2)))
    {gTε : realSubmodule (fun j ↦ b j - a j) 0} {u uε : ℝ → realSubmodule (fun j ↦ b j - a j) s}
    (hu : IsForwardHeatMild a b hab hs F hFc 0 T u) (hu_bd : ∀ τ ∈ Icc 0 T, ‖u τ‖ ≤ M_u)
    (hu_gev : ∀ τ ∈ Icc t T, MemGevrey (fun j ↦ b j - a j) s τ 1 (u τ).1 ∧
      gevreyNorm (fun j ↦ b j - a j) s τ 1 (u τ).1 ≤ M_G)
    (hgT : ‖inclusionReal (fun j ↦ b j - a j) (nonneg_of_div_two_lt hs) (u T) - gTε‖ ≤ ε)
    (huε : IsBackwardHeatCutMild a b hab hs (cutoffNonlinear F M_eff)
      (continuous_cutoffNonlinear hFc M_eff) t T C_cut gTε uε)
    (hboot : ∀ τ ∈ Icc τ_star T, ‖uε τ - u τ‖ ≤ 1) :
    ‖uε t - u t‖ ≤ (C_tail * M_G + (C_amp * Real.exp (L₀ * T) +
      C_tail * M_G * (1 + T * L₀ * Real.exp (L₀ * T)) + K_L2 * M_G * C_tail) *
      Real.exp K_L2) * η ^ (t / (T + t + s / 2)) := by
  let L := fun j ↦ b j - a j
  have hs0 := nonneg_of_div_two_lt hs; let ι := inclusionReal L hs0
  have hτ_nn : 0 < τ_star := ht.1.trans htk
  have hηp : 0 < η ^ (t / (T + t + s / 2)) := Real.rpow_pos_of_pos hη0 _
  have hCtail : 0 ≤ C_tail :=
    nonneg_of_mul_nonneg_left ((Real.exp_pos (-t * C_cut)).le.trans htail_η) hηp
  have hCamp : 0 ≤ C_amp := nonneg_of_mul_nonneg_left ((mul_nonneg (mul_nonneg
    (Real.rpow_nonneg (zero_le_one.trans hC1) _) (Real.exp_pos _).le) hη0.le).trans hamp_η) hηp
  have hKL2 : 0 ≤ K_L2 := (mul_nonneg hL_eff (sub_nonneg.2 htk.le)).trans hL_eff_bd
  have hRM₀ : embeddingConst L s * M_u ≤ R₀ := by
    dsimp only [L]; rw [hR₀]
    exact mul_le_mul_of_nonneg_left (by linarith) (embeddingConst_nonneg _ _)
  have huε_bd_star : ∀ τ ∈ Icc τ_star T, ‖uε τ‖ ≤ M_u + 1 := fun τ hτ ↦ by
    have htri : ‖uε τ‖ ≤ ‖u τ‖ + ‖uε τ - u τ‖ := calc
      ‖uε τ‖ = ‖u τ + (uε τ - u τ)‖ := by congr 1; abel
      _ ≤ ‖u τ‖ + ‖uε τ - u τ‖ := norm_add_le _ _
    linarith [hu_bd τ ⟨hτ_nn.le.trans hτ.1, hτ.2⟩, hboot τ hτ]
  have huε_R₀_star := isBackwardHeatCutMild_cutoff_congr hFc
    (isBackwardHeatCutMild_restrict_right htk.le huε) huε_bd_star
    (by rw [← hR₀]; exact hR₀_lt.le) (by rw [← hR₀])
  have hF_diff_star := realComposeReal_sub_cutoff_zero hab hs hFc hRM₀
    (fun τ (hτ : τ ∈ Icc τ_star T) ↦ hu_bd τ ⟨hτ_nn.le.trans hτ.1, hτ.2⟩)
  have htail_L2_fn : ∀ τ ∈ Icc τ_star T, ‖ι (u τ - spectralCutProjReal L s C_cut (u τ))‖ ≤
      C_cut ^ (-s / 2) * (Real.exp (-τ * C_cut) * M_G) := fun τ hτ ↦ by
    have hker : spectralCutProjReal L s C_cut (u τ - spectralCutProjReal L s C_cut (u τ)) = 0 := by
      rw [map_sub, spectralCutProjReal_idem, sub_self]
    have h1 := norm_inclusionReal_le_of_spectralCutProjReal_eq_zero (hrs := hs0) hC1 hker
    rw [sub_zero] at h1
    have hτ_gev := hu_gev τ ⟨htk.le.trans hτ.1, hτ.2⟩
    have h2 := norm_sub_spectralCutProjReal_le_of_memGevrey hτ_gev.1 (hτ_nn.le.trans hτ.1)
      one_pos hC1
    rw [Real.rpow_one] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left
      (h2.trans (mul_le_mul_of_nonneg_left hτ_gev.2 (Real.exp_pos _).le))
      (Real.rpow_nonneg (zero_le_one.trans hC1) _))
  let η_L2 : ℝ := C_cut ^ (-s / 2) * L₀ * M_G
  have hsrc_star : ∀ τ ∈ Icc τ_star T, Real.exp (τ * max C_cut 0) *
      (‖realComposeReal a b hab hs F hFc (u τ) - realComposeReal a b hab hs
          (cutoffNonlinear F R₀) (continuous_cutoffNonlinear hFc R₀) (u τ)‖ +
        L₀ * ‖ι (u τ - spectralCutProjReal L s C_cut (u τ))‖) ≤ η_L2 := fun τ hτ ↦ by
    rw [max_eq_left (zero_le_one.trans hC1)]
    have hexp1 : Real.exp (τ * C_cut) * Real.exp (-τ * C_cut) = 1 := by
      rw [← Real.exp_add, show τ * C_cut + -τ * C_cut = 0 by ring, Real.exp_zero]
    exact (mul_le_mul_of_nonneg_left (add_le_add (hF_diff_star τ hτ)
      (mul_le_mul_of_nonneg_left (htail_L2_fn τ hτ) hL₀)) (Real.exp_pos _).le).trans_eq (by
        rw [show Real.exp (τ * C_cut) * (0 + L₀ * (C_cut ^ (-s / 2) *
          (Real.exp (-τ * C_cut) * M_G))) = η_L2 * (Real.exp (τ * C_cut) *
          Real.exp (-τ * C_cut)) by dsimp only [η_L2]; ring, hexp1, mul_one])
  have hL2_proj := norm_spectralCutProjReal_sub_backwardHeatCut_le_L2
    (isForwardHeatMild_mono hτ_nn.le hu) huε_R₀_star hL₀ hF₀_lip hgT hsrc_star ⟨le_rfl, hτ_lt.le⟩
  rw [max_eq_left (zero_le_one.trans hC1)] at hL2_proj
  let δ_star : ℝ := C_cut ^ (-s / 2) * Real.exp (-τ_star * C_cut) * M_G *
      (1 + T * L₀ * Real.exp (L₀ * T)) + Real.exp ((T - τ_star) * C_cut) * ε * Real.exp (L₀ * T)
  have hδ_star : ‖ι (u τ_star) - ι (uε τ_star)‖ ≤ δ_star := by
    have hsplit : ι (u τ_star) - ι (uε τ_star) = ι (u τ_star - spectralCutProjReal L s C_cut
        (u τ_star)) + ι (spectralCutProjReal L s C_cut (u τ_star) - uε τ_star) := by
      rw [← map_sub, ← map_add]; congr 1; abel
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have h3 : (T - τ_star) * η_L2 * Real.exp (-τ_star * C_cut) ≤
        T * η_L2 * Real.exp (-τ_star * C_cut) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [hτ_nn]) (by positivity))
        (Real.exp_pos _).le
    have h4 : (Real.exp ((T - τ_star) * C_cut) * ε + (T - τ_star) * η_L2 *
          Real.exp (-τ_star * C_cut)) * Real.exp (L₀ * (T - τ_star)) ≤
        (Real.exp ((T - τ_star) * C_cut) * ε + T * η_L2 * Real.exp (-τ_star * C_cut)) *
          Real.exp (L₀ * T) :=
      mul_le_mul (add_le_add le_rfl h3) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
        (by linarith [hτ_nn]) hL₀)) (Real.exp_pos _).le
        (add_nonneg (mul_nonneg (Real.exp_pos _).le hε0.le)
          (mul_nonneg (mul_nonneg hT.le (by positivity)) (Real.exp_pos _).le))
    exact (add_le_add (htail_L2_fn τ_star ⟨le_rfl, hτ_lt.le⟩) (hL2_proj.trans h4)).trans_eq
      (by dsimp only [δ_star, η_L2]; ring)
  have hu_t_star : IsForwardHeatMild a b hab hs F hFc t τ_star u := by
    rw [isForwardHeatMild_def] at hu ⊢
    exact ⟨hu.1.mono (Icc_subset_Icc ht.1.le hτ_lt.le), fun τ₁ τ₂ h1 h2 h12 ↦ hu.2 τ₁ τ₂
      (Icc_subset_Icc ht.1.le hτ_lt.le h1) (Icc_subset_Icc ht.1.le hτ_lt.le h2) h12⟩
  have hbd_stage2 := norm_sub_backwardHeatCut_le ht.1.le hC1 hu_t_star
    (isBackwardHeatCutMild_restrict_left htk.le hτ_lt.le huε) hL_eff le_rfl hFε_lip hδ_star
    (realComposeReal_sub_cutoff_zero hab hs hFc (hRM₀.trans hR₀_lt.le) (fun τ (hτ : τ ∈ Icc t
      τ_star) ↦ hu_bd τ ⟨ht.1.le.trans hτ.1, hτ.2.trans hτ_lt.le⟩))
    (fun τ hτ ↦ hu_gev τ ⟨hτ.1, hτ.2.trans hτ_lt.le⟩) ⟨le_rfl, htk.le⟩
  have hCpow : C_cut ^ (s / 2) * C_cut ^ (-s / 2) = 1 := by
    rw [← Real.rpow_add (zero_lt_one.trans_le hC1), show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero]
  have hexp_τt : Real.exp ((τ_star - t) * C_cut) * Real.exp (-τ_star * C_cut) =
      Real.exp (-t * C_cut) := by rw [← Real.exp_add]; congr 1; ring
  have hexp_Tτ : Real.exp ((τ_star - t) * C_cut) * Real.exp ((T - τ_star) * C_cut) =
      Real.exp ((T - t) * C_cut) := by rw [← Real.exp_add]; congr 1; ring
  have hamp_ε : C_cut ^ (s / 2) * Real.exp ((T - t) * C_cut) * ε ≤
      C_amp * η ^ (t / (T + t + s / 2)) :=
    (mul_le_mul_of_nonneg_left hεη (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hC1) _)
      (Real.exp_pos _).le)).trans hamp_η
  have hterm2_bd : C_cut ^ (s / 2) * Real.exp ((τ_star - t) * C_cut) * δ_star ≤
      (C_amp * Real.exp (L₀ * T) + C_tail * M_G * (1 + T * L₀ * Real.exp (L₀ * T))) *
        η ^ (t / (T + t + s / 2)) := by
    calc
      C_cut ^ (s / 2) * Real.exp ((τ_star - t) * C_cut) * δ_star
        = Real.exp (-t * C_cut) * M_G * (1 + T * L₀ * Real.exp (L₀ * T)) +
            C_cut ^ (s / 2) * Real.exp ((T - t) * C_cut) * ε * Real.exp (L₀ * T) := by
          dsimp only [δ_star]
          rw [show C_cut ^ (s / 2) * Real.exp ((τ_star - t) * C_cut) * (C_cut ^ (-s / 2) *
              Real.exp (-τ_star * C_cut) * M_G * (1 + T * L₀ * Real.exp (L₀ * T)) +
              Real.exp ((T - τ_star) * C_cut) * ε * Real.exp (L₀ * T)) =
              (C_cut ^ (s / 2) * C_cut ^ (-s / 2)) * (Real.exp ((τ_star - t) * C_cut) *
              Real.exp (-τ_star * C_cut)) * M_G * (1 + T * L₀ * Real.exp (L₀ * T)) +
              C_cut ^ (s / 2) * (Real.exp ((τ_star - t) * C_cut) *
              Real.exp ((T - τ_star) * C_cut)) * ε * Real.exp (L₀ * T) by ring,
            hCpow, one_mul, hexp_τt, hexp_Tτ]
      _ ≤ (C_amp * Real.exp (L₀ * T) + C_tail * M_G * (1 + T * L₀ * Real.exp (L₀ * T))) *
            η ^ (t / (T + t + s / 2)) :=
          (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htail_η hMG)
            (by positivity)) (mul_le_mul_of_nonneg_right hamp_ε (Real.exp_pos _).le)).trans_eq
            (by ring)
  have hterm3_bd : (τ_star - t) * L_eff * M_G * Real.exp (-t * C_cut) ≤
      K_L2 * M_G * C_tail * η ^ (t / (T + t + s / 2)) :=
    (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith : (τ_star - t) * L_eff ≤ K_L2) hMG)
      htail_η (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  rw [norm_sub_rev]
  refine hbd_stage2.trans ?_
  calc
    Real.exp (-t * C_cut) * M_G + (C_cut ^ (s / 2) * Real.exp ((τ_star - t) * C_cut) * δ_star +
        (τ_star - t) * (C_cut ^ (s / 2) * Real.exp (τ_star * C_cut) * 0 + L_eff * M_G) *
          Real.exp (-t * C_cut)) * Real.exp (L_eff * (τ_star - t))
      = Real.exp (-t * C_cut) * M_G + (C_cut ^ (s / 2) * Real.exp ((τ_star - t) * C_cut) *
          δ_star + (τ_star - t) * L_eff * M_G * Real.exp (-t * C_cut)) *
          Real.exp (L_eff * (τ_star - t)) := by ring
    _ ≤ (C_tail * M_G + (C_amp * Real.exp (L₀ * T) + C_tail * M_G *
          (1 + T * L₀ * Real.exp (L₀ * T)) + K_L2 * M_G * C_tail) * Real.exp K_L2) *
          η ^ (t / (T + t + s / 2)) :=
        (add_le_add (mul_le_mul_of_nonneg_right htail_η hMG) (mul_le_mul
          (add_le_add hterm2_bd hterm3_bd) (Real.exp_le_exp.2 hL_eff_bd) (Real.exp_pos _).le
          (add_nonneg (mul_nonneg (by positivity) hηp.le)
            (mul_nonneg (by positivity) hηp.le)))).trans_eq (by ring)

private lemma thm5_leff_small_bd {T t β K_boot c_low C_cut K_L2 L_eff ε : ℝ}
    (hT : 0 < T) (hβ0 : 0 ≤ β) (hK : 0 ≤ K_boot) (hcl : 0 < c_low)
    (hL_nn : 0 ≤ L_eff) (hlog1 : 1 < Real.log ε⁻¹) (hε0 : 0 < ε) (ht_half : t < T / 2)
    (hC_lb : c_low * Real.log ε⁻¹ ≤ C_cut) (hKL2 : K_L2 = K_boot * Real.sqrt (β / T) / c_low)
    (hlip : L_eff ^ 2 ≤ (1 / (2 * (t - T))) * Real.log (ε ^ β))
    (hτ_diff : K_boot / C_cut - t ≤ K_boot / C_cut) (htk : t < K_boot / C_cut) :
    L_eff * (K_boot / C_cut - t) ≤ K_L2 := by
  have hsq_le : L_eff ^ 2 ≤ (β / T) * Real.log ε⁻¹ := by
    have h1 : (1 / (2 * (t - T))) * Real.log (ε ^ β) = (β / (2 * (T - t))) * Real.log ε⁻¹ := by
      rw [show 2 * (t - T) = -(2 * (T - t)) by ring, one_div, inv_neg,
        Real.log_rpow hε0, Real.log_inv]
      ring
    exact hlip.trans (h1.le.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hβ0 hT (by linarith)) (by linarith)))
  have hL_le : L_eff ≤ Real.sqrt (β / T) * Real.log ε⁻¹ := by
    have h1 := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq hL_nn, Real.sqrt_mul (div_nonneg hβ0 hT.le)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩) (Real.sqrt_nonneg _))
  have hdiv_le : K_boot / C_cut - t ≤ K_boot / (c_low * Real.log ε⁻¹) :=
    hτ_diff.trans (div_le_div_of_nonneg_left hK (mul_pos hcl (by linarith)) hC_lb)
  calc
    L_eff * (K_boot / C_cut - t)
      ≤ (Real.sqrt (β / T) * Real.log ε⁻¹) * (K_boot / (c_low * Real.log ε⁻¹)) :=
        mul_le_mul hL_le hdiv_le (by linarith) (by positivity)
    _ = (Real.sqrt (β / T) * K_boot / c_low) * (Real.log ε⁻¹ / Real.log ε⁻¹) := by ring
    _ = K_L2 := by rw [div_self (by linarith), mul_one, hKL2]; ring

private lemma thm5_leff_large_bd {T t β ε₁ ε L_eff K_L1 : ℝ} (ht : t ∈ Ioo 0 T)
    (hβ0 : 0 ≤ β) (hε₁ : 0 < ε₁) (hε₁_le : ε₁ ≤ ε) (hεlt : ε < 1) (hε₁_le1 : ε₁ ≤ 1)
    (hL_nn : 0 ≤ L_eff) (hKL1 : K_L1 = Real.sqrt (T * β / 2 * Real.log ε₁⁻¹))
    (hlip : L_eff ^ 2 ≤ (1 / (2 * (t - T))) * Real.log (ε ^ β)) :
    L_eff * (T - t) ≤ K_L1 := by
  have hε0 : 0 < ε := hε₁.trans_le hε₁_le
  have hTt_pos : 0 < T - t := by linarith [ht.2]
  have hlog_ε : Real.log ε⁻¹ ≤ Real.log ε₁⁻¹ :=
    Real.log_le_log (inv_pos.2 hε0) (inv_anti₀ hε₁ hε₁_le)
  have hlog1_nn : 0 ≤ Real.log ε₁⁻¹ := Real.log_nonneg ((one_le_inv₀ hε₁).2 hε₁_le1)
  have hsq : (L_eff * (T - t)) ^ 2 ≤ T * β / 2 * Real.log ε₁⁻¹ := by
    have h2 : (1 / (2 * (t - T))) * Real.log (ε ^ β) * (T - t) ^ 2 =
        (T - t) * β / 2 * Real.log ε⁻¹ := by
      rw [show 2 * (t - T) = -(2 * (T - t)) by ring, one_div, inv_neg,
        Real.log_rpow hε0, Real.log_inv]
      field_simp [hTt_pos.ne']
    have hlog_nn : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε0).2 hεlt.le)
    calc
      (L_eff * (T - t)) ^ 2 = L_eff ^ 2 * (T - t) ^ 2 := by ring
      _ ≤ (T - t) * β / 2 * Real.log ε⁻¹ :=
          (mul_le_mul_of_nonneg_right hlip (sq_nonneg _)).trans_eq h2
      _ ≤ T * β / 2 * Real.log ε⁻¹ :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith [ht.1]) hβ0) zero_le_two) hlog_nn
      _ ≤ T * β / 2 * Real.log ε₁⁻¹ :=
          mul_le_mul_of_nonneg_left hlog_ε (div_nonneg (mul_nonneg (by linarith [ht.1]) hβ0)
            zero_le_two)
  rw [hKL1]
  exact (Real.sqrt_sq (mul_nonneg hL_nn hTt_pos.le)).symm.trans_le (Real.sqrt_le_sqrt hsq)

private lemma thm5_large_eps_bound {T t s β C_cut L_eff K_L1 M_G C_tail C_amp ε₁ ε η u_err : ℝ}
    (ht : t ∈ Ioo 0 T) (hs0 : 0 ≤ s) (hC1 : 1 ≤ C_cut)
    (hKL1 : 0 ≤ K_L1) (hMG : 0 ≤ M_G) (hCtail : Real.exp (T + s / 4) ≤ C_tail)
    (hCamp : 0 ≤ C_amp) (hε₁ : 0 < ε₁) (hε₁_le : ε₁ ≤ ε) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη0 : 0 < η) (hη1 : η < 1) (hβ0 : 0 ≤ β)
    (hL_Tt : L_eff * (T - t) ≤ K_L1)
    (hamp_ε : C_cut ^ (s / 2) * Real.exp ((T - t) * C_cut) * ε ≤
      C_amp * η ^ (t / (T + t + s / 2)))
    (hpow_eq : η ^ (t / (T + t + s / 2)) = ε ^ (t * (1 - 2 * β) / (T + t + s / 2)))
    (hbd : u_err ≤ Real.exp (-t * C_cut) * M_G +
      (C_cut ^ (s / 2) * Real.exp ((T - t) * C_cut) * ε +
        (T - t) * (C_cut ^ (s / 2) * Real.exp (T * C_cut) * 0 + L_eff * M_G) *
          Real.exp (-t * C_cut)) * Real.exp (L_eff * (T - t))) :
    u_err ≤ (C_tail * M_G + (C_amp + K_L1 * M_G * C_tail) * Real.exp K_L1) *
      ε₁ ^ (-(1 / 2 : ℝ)) * η ^ (t / (T + t + s / 2)) := by
  have hη_lb : ε₁ ^ (1 / 2 : ℝ) ≤ η ^ (t / (T + t + s / 2)) := by
    have h1 : ε₁ ^ (1 / 2 : ℝ) ≤ ε ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hε₁.le hε₁_le (by norm_num)
    have h2 : ε ^ (1 / 2 : ℝ) ≤ ε ^ (t * (1 - 2 * β) / (T + t + s / 2)) := by
      refine Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le ?_
      have hA : 0 < T + t + s / 2 := by linarith [ht.1, ht.2, hs0]
      rw [div_le_div_iff₀ hA two_pos]; nlinarith [ht.1, ht.2, hs0, hβ0]
    exact h1.trans (h2.trans_eq hpow_eq.symm)
  have h1_le_mul : 1 ≤ ε₁ ^ (-(1 / 2 : ℝ)) * η ^ (t / (T + t + s / 2)) := by
    rw [Real.rpow_neg hε₁.le]
    have hmul := mul_le_mul_of_nonneg_left hη_lb
      (inv_pos.2 (Real.rpow_pos_of_pos hε₁ (1 / 2 : ℝ))).le
    rwa [inv_mul_cancel₀ (Real.rpow_pos_of_pos hε₁ (1 / 2 : ℝ)).ne'] at hmul
  have htail_bd : Real.exp (-t * C_cut) ≤ C_tail :=
    ((Real.exp_le_one_iff.2 (by nlinarith [ht.1, zero_le_one.trans hC1])).trans
      (Real.one_le_exp (by linarith [ht.1, ht.2, hs0]))).trans hCtail
  have hCtail_nn : 0 ≤ C_tail := (Real.exp_pos _).le.trans hCtail
  have hamp_1 : C_cut ^ (s / 2) * Real.exp ((T - t) * C_cut) * ε ≤ C_amp := by
    have hηp : η ^ (t / (T + t + s / 2)) ≤ 1 :=
      Real.rpow_le_one hη0.le hη1.le (div_nonneg ht.1.le (by linarith [ht.1, ht.2, hs0]))
    exact hamp_ε.trans (mul_le_of_le_one_right hCamp hηp)
  refine hbd.trans ?_
  calc
    Real.exp (-t * C_cut) * M_G +
        (C_cut ^ (s / 2) * Real.exp ((T - t) * C_cut) * ε +
          (T - t) * (C_cut ^ (s / 2) * Real.exp (T * C_cut) * 0 + L_eff * M_G) *
            Real.exp (-t * C_cut)) * Real.exp (L_eff * (T - t))
      = Real.exp (-t * C_cut) * M_G + (C_cut ^ (s / 2) * Real.exp ((T - t) * C_cut) * ε +
          L_eff * (T - t) * M_G * Real.exp (-t * C_cut)) *
          Real.exp (L_eff * (T - t)) := by ring
    _ ≤ C_tail * M_G + (C_amp + K_L1 * M_G * C_tail) * Real.exp K_L1 := by
        have h_term : L_eff * (T - t) * M_G * Real.exp (-t * C_cut) ≤
            K_L1 * M_G * C_tail :=
          mul_le_mul (mul_le_mul_of_nonneg_right hL_Tt hMG) htail_bd (Real.exp_pos _).le
            (mul_nonneg hKL1 hMG)
        exact add_le_add (mul_le_mul_of_nonneg_right htail_bd hMG)
          (mul_le_mul (add_le_add hamp_1 h_term) (Real.exp_le_exp.2 hL_Tt) (Real.exp_pos _).le
            (add_nonneg hCamp (mul_nonneg (mul_nonneg hKL1 hMG) hCtail_nn)))
    _ ≤ (C_tail * M_G + (C_amp + K_L1 * M_G * C_tail) * Real.exp K_L1) *
          (ε₁ ^ (-(1 / 2 : ℝ)) * η ^ (t / (T + t + s / 2))) :=
        le_mul_of_one_le_right (add_nonneg (mul_nonneg hCtail_nn hMG)
          (mul_nonneg (add_nonneg hCamp (mul_nonneg (mul_nonneg hKL1 hMG) hCtail_nn))
            (Real.exp_pos _).le)) h1_le_mul
    _ = (C_tail * M_G + (C_amp + K_L1 * M_G * C_tail) * Real.exp K_L1) *
          ε₁ ^ (-(1 / 2 : ℝ)) * η ^ (t / (T + t + s / 2)) := by ring

private lemma thm5_small_eps_params {T t s M_G β L₀ C_amp K_boot c_low C_cut ε η : ℝ}
    (hT : 0 < T) (ht : t ∈ Ioo 0 T) (hs0 : 0 ≤ s) (hβ : β ∈ Ioo 0 (1 / 2))
    (hCamp : 0 ≤ C_amp) (hK : 0 < K_boot) (hcl_eq : c_low = (1 - 2 * β) / (2 * T + s / 2))
    (hC_eq : C_cut = cutoffParamCase2 T t s M_G β ε) (hη_eq : η = ε ^ (1 - 2 * β))
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hε_exp : ε < Real.exp (-1 - 2 * K_boot / (T * c_low)))
    (hε_pow : ε < ((4 * C_amp * Real.exp (L₀ * T) + 1)⁻¹) ^ (1 / (2 * β)))
    (hamp_η : C_cut ^ (s / 2) * Real.exp ((T - t) * C_cut) * η ≤
      C_amp * η ^ (t / (T + t + s / 2))) :
    1 < Real.log ε⁻¹ ∧ c_low * Real.log ε⁻¹ ≤ C_cut ∧ K_boot / C_cut < T / 2 ∧
      C_cut ^ (s / 2) * Real.exp ((T - t) * C_cut) * ε * Real.exp (L₀ * T) < 1 / 4 := by
  have hcl : 0 < c_low := by rw [hcl_eq]; exact div_pos (by linarith [hβ.2]) (by linarith)
  have hC1 : 1 ≤ C_cut := by rw [hC_eq]; exact one_le_cutoffParamCase2 _ _ _ _ _ _
  have hlog_lb : 1 + 2 * K_boot / (T * c_low) < Real.log ε⁻¹ := by
    rw [Real.log_inv]; linarith [(Real.log_lt_iff_lt_exp hε0).2 hε_exp]
  have hlog1 : 1 < Real.log ε⁻¹ := by linarith [show 0 < 2 * K_boot / (T * c_low) by positivity]
  have hC_lb : c_low * Real.log ε⁻¹ ≤ C_cut := by
    have hA_pos : 0 < T + t + s / 2 := by linarith [ht.1, ht.2]
    have h1 : (ε ^ (1 / 2 - β))⁻¹ ≤ max M_G 1 * Real.exp (s / 2) / ε ^ (1 / 2 - β) := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le (le_max_right _ _)
        (Real.one_le_exp (by linarith))) (Real.rpow_pos_of_pos hε0 _).le
    have hlog_sub := Real.log_le_log (inv_pos.2 (Real.rpow_pos_of_pos hε0 _)) h1
    rw [Real.log_inv, Real.log_rpow hε0, show -((1 / 2 - β) * Real.log ε) =
      (1 / 2 - β) * Real.log ε⁻¹ by rw [Real.log_inv]; ring] at hlog_sub
    have hdiv := div_le_div_of_nonneg_left zero_le_two hA_pos
      (by linarith [ht.2] : T + t + s / 2 ≤ 2 * T + s / 2)
    rw [hC_eq, cutoffParamCase2_def]
    exact ((by rw [hcl_eq]; ring : c_low * Real.log ε⁻¹ = (2 / (2 * T + s / 2)) *
      ((1 / 2 - β) * Real.log ε⁻¹)) ▸ mul_le_mul hdiv hlog_sub (mul_nonneg
      (by linarith [hβ.2]) (zero_le_one.trans hlog1.le)) (div_pos two_pos hA_pos).le).trans
      (le_max_right _ _)
  have hK_half : K_boot / C_cut < T / 2 := by
    have hC_gt : 2 * K_boot / T < C_cut := by
      have h2 := mul_lt_mul_of_pos_left (by linarith : 2 * K_boot / (T * c_low) < Real.log ε⁻¹) hcl
      rw [show c_low * (2 * K_boot / (T * c_low)) = 2 * K_boot / T by
        field_simp [hcl.ne', hT.ne']] at h2
      exact h2.trans_le hC_lb
    rw [div_lt_div_iff₀ (zero_lt_one.trans_le hC1) two_pos]
    linarith [(div_lt_iff₀ hT).1 hC_gt]
  have hamp_small : C_cut ^ (s / 2) * Real.exp ((T - t) * C_cut) * ε * Real.exp (L₀ * T) <
      1 / 4 := by
    have h2β : 0 < 2 * β := by linarith [hβ.1]
    have hpow_lt : ε ^ (2 * β) < (4 * C_amp * Real.exp (L₀ * T) + 1)⁻¹ := by
      have h1 := Real.rpow_lt_rpow hε0.le hε_pow h2β
      rwa [← Real.rpow_mul (inv_pos.2 (by positivity)).le, one_div_mul_cancel h2β.ne',
        Real.rpow_one] at h1
    have hε_amp : C_amp * Real.exp (L₀ * T) * ε ^ (2 * β) < 1 / 4 := by
      have hmul := mul_lt_mul_of_pos_left hpow_lt (show 0 < 4 * C_amp * Real.exp (L₀ * T) + 1 by
        positivity)
      rw [mul_inv_cancel₀ (by positivity)] at hmul
      linarith [Real.rpow_nonneg hε0.le (2 * β)]
    have hε_prod : ε = η * ε ^ (2 * β) := by
      rw [hη_eq, ← Real.rpow_add hε0]; ring_nf; rw [Real.rpow_one]
    have hη0 : 0 < η := by rw [hη_eq]; exact Real.rpow_pos_of_pos hε0 _
    have hη1 : η < 1 := by rw [hη_eq]; exact Real.rpow_lt_one hε0.le hε1 (by linarith [hβ.2])
    have hη_le1 : η ^ (t / (T + t + s / 2)) ≤ 1 :=
      Real.rpow_le_one hη0.le hη1.le (div_nonneg ht.1.le (by linarith [ht.1, ht.2]))
    have h1 : C_cut ^ (s / 2) * Real.exp ((T - t) * C_cut) * ε ≤ C_amp * ε ^ (2 * β) := by
      calc
        C_cut ^ (s / 2) * Real.exp ((T - t) * C_cut) * ε
          = (C_cut ^ (s / 2) * Real.exp ((T - t) * C_cut) * η) * ε ^ (2 * β) := by
            conv_lhs => rw [hε_prod]
            ring
        _ ≤ (C_amp * η ^ (t / (T + t + s / 2))) * ε ^ (2 * β) :=
            mul_le_mul_of_nonneg_right hamp_η (Real.rpow_nonneg hε0.le _)
        _ ≤ C_amp * ε ^ (2 * β) :=
            mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hCamp hη_le1)
              (Real.rpow_nonneg hε0.le _)
    exact ((mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq (by ring)).trans_lt hε_amp
  exact ⟨hlog1, hC_lb, hK_half, hamp_small⟩

/-- **Uniform Hölder convergence rate on `(0, T)` for locally Lipschitz `F`** (`thm:5`):
given locally Lipschitz `F` with bound `L_fn R` on `[-R, R]`, `β ∈ (0, 1 / 2)`, cutoff level
`M_ε ε t` satisfying `L_fn (M_ε ε t) ^ 2 ≤ (1 / (2 (t - T))) log (ε ^ β)` and
`embeddingConst L s * M_u ≤ M_ε ε t` on `(0, ε₀) × (0, T)`, the regularized backward solution
`uε` with `cutoffNonlinear F (M_ε ε t)` and cutoff `cutoffParamCase2 T t s M_G β ε` converges to
`u t` in `Hˢ` at rate `O(ε ^ (t (1 - 2 β) / (T + t + s / 2)))` uniformly in `t ∈ (0, T)`. -/
theorem thm5_repaired_rate {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) {T : ℝ} (hT : 0 < T) {F : ℝ → ℝ} (hFc : Continuous F)
    {L_fn : ℝ → ℝ} (hL_nn : ∀ R ≥ 0, 0 ≤ L_fn R)
    (hF_loc : ∀ R ≥ 0, ∀ ξ₁ ξ₂, |ξ₁| ≤ R → |ξ₂| ≤ R → |F ξ₁ - F ξ₂| ≤ L_fn R * |ξ₁ - ξ₂|)
    {β : ℝ} (hβ : β ∈ Ioo 0 (1 / 2)) {M_G M_u ε₀ : ℝ} (hε₀ : ε₀ ∈ Ioc 0 1)
    {M_ε : ℝ → ℝ → ℝ}
    (hM_pos : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Ioo 0 T, 0 < M_ε ε t)
    (hM_lip : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Ioo 0 T,
      L_fn (M_ε ε t) ^ 2 ≤ (1 / (2 * (t - T))) * Real.log (ε ^ β))
    (hM_large : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Ioo 0 T,
      embeddingConst (fun j ↦ b j - a j) s * M_u ≤ M_ε ε t)
    {u : ℝ → realSubmodule (fun j ↦ b j - a j) s}
    (hu : IsForwardHeatMild a b hab hs F hFc 0 T u)
    (hu_bd : ∀ τ ∈ Icc 0 T, ‖u τ‖ ≤ M_u)
    (hu_gev : ∀ τ ∈ Ioo 0 T,
      MemGevrey (fun j ↦ b j - a j) s τ 1 (u τ).1 ∧
        gevreyNorm (fun j ↦ b j - a j) s τ 1 (u τ).1 ≤ M_G) :
    ∃ C > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Ioo 0 T,
      ∀ gTε : realSubmodule (fun j ↦ b j - a j) 0,
        ‖inclusionReal (fun j ↦ b j - a j) (nonneg_of_div_two_lt hs) (u T) - gTε‖ ≤ ε →
        ∀ uε : ℝ → realSubmodule (fun j ↦ b j - a j) s,
          IsBackwardHeatCutMild a b hab hs (cutoffNonlinear F (M_ε ε t))
            (continuous_cutoffNonlinear hFc (M_ε ε t)) t T
            (cutoffParamCase2 T t s M_G β ε) gTε uε →
          ‖uε t - u t‖ ≤ C * ε ^ (t * (1 - 2 * β) / (T + t + s / 2)) := by
  let L := fun j ↦ b j - a j
  have hs0 := nonneg_of_div_two_lt hs
  have hMG : 0 ≤ M_G :=
    (gevreyNorm_nonneg _ _ _ _ _).trans (hu_gev (T / 2) ⟨by linarith, by linarith⟩).2
  have hMu : 0 ≤ M_u := (norm_nonneg (u 0)).trans (hu_bd 0 ⟨le_rfl, hT.le⟩)
  have h1_2β : 0 < 1 - 2 * β := by linarith [hβ.2]
  have h2β_pos : 0 < 2 * β := by linarith [hβ.1]
  let R₀ : ℝ := embeddingConst L s * (M_u + 1)
  have hR₀ : 0 ≤ R₀ := mul_nonneg (embeddingConst_nonneg _ _) (by linarith)
  let L₀ : ℝ := L_fn R₀
  have hL₀ : 0 ≤ L₀ := hL_nn R₀ hR₀
  have hF₀_lip := abs_cutoffNonlinear_sub_le hR₀ hL₀ (hF_loc R₀ hR₀)
  let B_hi : ℝ := max M_G 1 * Real.exp (s / 2)
  have hBhi1 : 1 ≤ B_hi :=
    one_le_mul_of_one_le_of_one_le (le_max_right _ _) (Real.one_le_exp (by linarith))
  let C_tail : ℝ := Real.exp (T + s / 4)
  let C_amp : ℝ := B_hi ^ 2 * Real.exp (T + s / 2)
  let K_boot : ℝ := Real.log (4 * (M_G + 1) * (1 + T * L₀ * Real.exp (L₀ * T)) + 4)
  have hK_boot_pos : 0 < K_boot := Real.log_pos (by
    have h1 : 1 ≤ 1 + T * L₀ * Real.exp (L₀ * T) :=
      le_add_of_nonneg_right (mul_nonneg (mul_nonneg hT.le hL₀) (Real.exp_pos _).le)
    nlinarith)
  let c_low : ℝ := (1 - 2 * β) / (2 * T + s / 2)
  have hc_low : 0 < c_low := by positivity
  let ε₁ : ℝ := min (min ε₀ (Real.exp (-1 - 2 * K_boot / (T * c_low))))
    (((4 * C_amp * Real.exp (L₀ * T) + 1)⁻¹) ^ (1 / (2 * β)))
  have hε₁_pos : 0 < ε₁ := lt_min (lt_min hε₀.1 (Real.exp_pos _))
    (Real.rpow_pos_of_pos (inv_pos.2 (by positivity)) _)
  let K_L1 : ℝ := Real.sqrt (T * β / 2 * Real.log ε₁⁻¹)
  let K_L2 : ℝ := K_boot * Real.sqrt (β / T) / c_low
  let C_tail_eps : ℝ :=
    (C_tail * M_G + (C_amp + K_L1 * M_G * C_tail) * Real.exp K_L1) * ε₁ ^ (-(1 / 2 : ℝ))
  let C_boot : ℝ := C_tail * M_G + (C_amp + T * L₀ * M_G * C_tail) * Real.exp (L₀ * T)
  let C_stage2 : ℝ := C_tail * M_G + (C_amp * Real.exp (L₀ * T) +
    C_tail * M_G * (1 + T * L₀ * Real.exp (L₀ * T)) + K_L2 * M_G * C_tail) * Real.exp K_L2
  let C : ℝ := max C_tail_eps (max C_boot C_stage2) + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ C_tail_eps := by positivity
    dsimp only [C]; linarith [le_max_left C_tail_eps (max C_boot C_stage2)]
  refine ⟨C, hC_pos, fun ε hε t ht gTε hgT uε huε ↦ ?_⟩
  have hε1_lt : ε < 1 := hε.2.trans_le hε₀.2
  let η : ℝ := ε ^ (1 - 2 * β)
  have hη0 : 0 < η := Real.rpow_pos_of_pos hε.1 _
  have hη1 : η < 1 := Real.rpow_lt_one hε.1.le hε1_lt h1_2β
  have hpow_eq : η ^ (t / (T + t + s / 2)) = ε ^ (t * (1 - 2 * β) / (T + t + s / 2)) := by
    dsimp only [η]; rw [← Real.rpow_mul hε.1.le]; congr 1; ring
  let C_cut : ℝ := cutoffParamCase2 T t s M_G β ε
  have hC1 : 1 ≤ C_cut := one_le_cutoffParamCase2 T t s M_G β ε
  have hC_sqrt := cutoffParamCase2_eq_sqrt (T := T) (t := t) (s := s) (M_G := M_G) (β := β) hε.1
  have htail_η : Real.exp (-t * C_cut) ≤ C_tail * η ^ (t / (T + t + s / 2)) := by
    have h := cutoff_exp_tail_le ht hs0 zero_lt_one hBhi1 hη0 hη1
    dsimp only at h
    change C_cut = max 1 ((2 / (T + t + s / 2)) * Real.log (B_hi / Real.sqrt η)) at hC_sqrt
    dsimp only [C_tail]
    simpa only [← hC_sqrt, inv_one, max_self, one_mul] using h
  have hamp_η : C_cut ^ (s / 2) * Real.exp ((T - t) * C_cut) * η ≤
      C_amp * η ^ (t / (T + t + s / 2)) := by
    have h := cutoff_amp_le ht hs0 (zero_lt_one.trans_le hBhi1) hBhi1 le_rfl hη0 hη1
    have hr := rpow_neg_theta_mul_le ht hs0 hη0.le le_rfl hη1
    dsimp only at h hr
    change C_cut = max 1 ((2 / (T + t + s / 2)) * Real.log (B_hi / Real.sqrt η)) at hC_sqrt
    rw [← hC_sqrt] at h
    exact ((mul_le_mul_of_nonneg_right h hη0.le).trans_eq (_root_.mul_assoc _ _ _)).trans
      (mul_le_mul_of_nonneg_left hr (by positivity))
  have hε_le_η : ε ≤ η := (Real.rpow_one ε).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge hε.1 hε1_lt.le (by linarith [hβ.1]))
  have hamp_ε : C_cut ^ (s / 2) * Real.exp ((T - t) * C_cut) * ε ≤
      C_amp * η ^ (t / (T + t + s / 2)) :=
    (mul_le_mul_of_nonneg_left hε_le_η (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hC1) _)
      (Real.exp_pos _).le)).trans hamp_η
  have hu_t := isForwardHeatMild_mono ht.1.le hu
  have hu_gev_end := memGevrey_endpoint_of_continuousOn hT
    ((isForwardHeatMild_def a b hab hs F hFc 0 T u).1 hu).1 hu_gev
  have hu_gev_Icc : ∀ τ ∈ Icc t T,
      MemGevrey L s τ 1 (u τ).1 ∧ gevreyNorm L s τ 1 (u τ).1 ≤ M_G := fun τ hτ ↦ by
    rcases eq_or_lt_of_le hτ.2 with rfl | hτT
    · exact hu_gev_end
    · exact hu_gev τ ⟨ht.1.trans_le hτ.1, hτT⟩
  have hF_bd : 0 < M_ε ε t := hM_pos ε hε t ht
  have hL_eff_nn : 0 ≤ L_fn (M_ε ε t) := hL_nn (M_ε ε t) hF_bd.le
  have hFε_lip := abs_cutoffNonlinear_sub_le hF_bd.le hL_eff_nn (hF_loc (M_ε ε t) hF_bd.le)
  have hF_diff_zero := realComposeReal_sub_cutoff_zero hab hs hFc (hM_large ε hε t ht)
    (fun τ (hτ : τ ∈ Icc t T) ↦ hu_bd τ (Icc_subset_Icc_left ht.1.le hτ))
  by_cases hε_small : ε < ε₁
  · obtain ⟨hlog1, hC_lb, hK_half, hamp_ε_small⟩ := thm5_small_eps_params hT ht hs0 hβ
      (by positivity) hK_boot_pos rfl rfl rfl hε.1 hε1_lt
      (hε_small.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      (hε_small.trans_le (min_le_right _ _)) hamp_η
    by_cases hM_small : M_ε ε t ≤ R₀
    · have hFε_L₀ := abs_cutoffNonlinear_sub_le hF_bd.le hL₀ fun ξ₁ ξ₂ h1 h2 ↦
        hF_loc R₀ hR₀ ξ₁ ξ₂ (h1.trans hM_small) (h2.trans hM_small)
      have hbd := norm_sub_backwardHeatCut_le ht.1.le hC1 hu_t huε hL₀ le_rfl hFε_L₀ hgT
        hF_diff_zero hu_gev_Icc ⟨le_rfl, ht.2.le⟩
      rw [norm_sub_rev] at hbd
      rw [← hpow_eq]
      refine (rate_combine_bound hT ht hL₀ hMG (Real.exp_pos _).le (by positivity)
        (Real.rpow_nonneg hη0.le _) hbd htail_η hamp_ε).trans
        (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hη0.le _))
      dsimp only [C]; linarith [le_max_left C_boot C_stage2, le_max_right C_tail_eps
        (max C_boot C_stage2)]
    · have hR₀_lt : R₀ < M_ε ε t := lt_of_not_ge hM_small
      let τ_star : ℝ := max t (K_boot / C_cut)
      have hτ_lt : τ_star < T := max_lt ht.2 (hK_half.trans (half_lt_self hT))
      have hτ_ge_K : K_boot ≤ τ_star * C_cut := by
        have h2 := mul_le_mul_of_nonneg_right (le_max_right t (K_boot / C_cut))
          (zero_le_one.trans hC1)
        rwa [div_mul_cancel₀ _ (zero_lt_one.trans_le hC1).ne'] at h2
      have hexp_K : Real.exp (-τ_star * C_cut) * (M_G + 1) * (1 + T * L₀ * Real.exp (L₀ * T)) <
          1 / 4 := by
        have h1 : Real.exp (-τ_star * C_cut) ≤
            (4 * (M_G + 1) * (1 + T * L₀ * Real.exp (L₀ * T)) + 4)⁻¹ :=
          (Real.exp_le_exp.2 (neg_le_neg hτ_ge_K |>.trans_eq' (by ring))).trans_eq
            (by rw [Real.exp_neg, Real.exp_log (by positivity)])
        have hp : 0 < 4 * (M_G + 1) * (1 + T * L₀ * Real.exp (L₀ * T)) + 4 := by positivity
        have h3 : (M_G + 1) * (1 + T * L₀ * Real.exp (L₀ * T)) *
            (4 * (M_G + 1) * (1 + T * L₀ * Real.exp (L₀ * T)) + 4)⁻¹ < 1 / 4 := by
          rw [← div_eq_mul_inv, div_lt_div_iff₀ hp (by norm_num)]; nlinarith
        calc
          Real.exp (-τ_star * C_cut) * (M_G + 1) * (1 + T * L₀ * Real.exp (L₀ * T))
            ≤ (4 * (M_G + 1) * (1 + T * L₀ * Real.exp (L₀ * T)) + 4)⁻¹ *
                ((M_G + 1) * (1 + T * L₀ * Real.exp (L₀ * T))) := by
              rw [_root_.mul_assoc]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (M_G + 1) * (1 + T * L₀ * Real.exp (L₀ * T)) *
                (4 * (M_G + 1) * (1 + T * L₀ * Real.exp (L₀ * T)) + 4)⁻¹ := by ring
          _ < 1 / 4 := h3
      have hboot := thm5_bootstrap hT hFc rfl hMG hL₀ hF₀_lip hC1 hε.1 ht.1 hR₀_lt
        (le_max_left _ _) hτ_lt hamp_ε_small hexp_K hu hu_bd hu_gev_Icc hgT huε
      rcases le_or_gt (K_boot / C_cut) t with hkt | htk
      · have huε_R₀ := isBackwardHeatCutMild_cutoff_congr hFc huε (fun τ hτ ↦ by
          have htri : ‖uε τ‖ ≤ ‖u τ‖ + ‖uε τ - u τ‖ := calc
            ‖uε τ‖ = ‖u τ + (uε τ - u τ)‖ := by congr 1; abel
            _ ≤ ‖u τ‖ + ‖uε τ - u τ‖ := norm_add_le _ _
          linarith [hu_bd τ (Icc_subset_Icc_left ht.1.le hτ),
            hboot τ (by simpa only [max_eq_left hkt] using hτ)]) hR₀_lt.le le_rfl
        have hF_diff0 := realComposeReal_sub_cutoff_zero (M := M_u) (ℓ := R₀) hab hs hFc
          (mul_le_mul_of_nonneg_left (by linarith) (embeddingConst_nonneg _ _))
          (fun τ (hτ : τ ∈ Icc t T) ↦ hu_bd τ (Icc_subset_Icc_left ht.1.le hτ))
        have hbd := norm_sub_backwardHeatCut_le ht.1.le hC1 hu_t huε_R₀ hL₀ le_rfl hF₀_lip hgT
          hF_diff0 hu_gev_Icc ⟨le_rfl, ht.2.le⟩
        rw [norm_sub_rev] at hbd
        rw [← hpow_eq]
        refine (rate_combine_bound hT ht hL₀ hMG (Real.exp_pos _).le (by positivity)
          (Real.rpow_nonneg hη0.le _) hbd htail_η hamp_ε).trans
          (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hη0.le _))
        dsimp only [C]; linarith [le_max_left C_boot C_stage2, le_max_right C_tail_eps
          (max C_boot C_stage2)]
      · have hτ_eq : τ_star = K_boot / C_cut := max_eq_right htk.le
        have hL_eff_bd : L_fn (M_ε ε t) * (τ_star - t) ≤ K_L2 := by
          rw [hτ_eq]
          exact thm5_leff_small_bd hT hβ.1.le hK_boot_pos.le hc_low hL_eff_nn hlog1 hε.1
            (htk.trans hK_half) hC_lb rfl (hM_lip ε hε t ht) (by linarith [ht.1]) htk
        have hs2 := thm5_stage2 hT hFc rfl hMG hL₀ hL_eff_nn hF₀_lip hFε_lip hC1 hε.1 hε_le_η hη0
          ht hR₀_lt (lt_max_of_lt_right htk) hτ_lt hL_eff_bd htail_η hamp_η hu hu_bd hu_gev_Icc
          hgT huε hboot
        rw [← hpow_eq]
        refine hs2.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hη0.le _))
        dsimp only [C]; linarith [le_max_right C_boot C_stage2, le_max_right C_tail_eps
          (max C_boot C_stage2)]
  · have hε1_le_ε : ε₁ ≤ ε := le_of_not_gt hε_small
    have hε₁_le1 : ε₁ ≤ 1 := (min_le_left _ _).trans ((min_le_left _ _).trans hε₀.2)
    have hL_eff_Tt : L_fn (M_ε ε t) * (T - t) ≤ K_L1 :=
      thm5_leff_large_bd ht hβ.1.le hε₁_pos hε1_le_ε hε1_lt hε₁_le1 hL_eff_nn rfl
        (hM_lip ε hε t ht)
    have hbd := norm_sub_backwardHeatCut_le ht.1.le hC1 hu_t huε hL_eff_nn le_rfl hFε_lip hgT
      hF_diff_zero hu_gev_Icc ⟨le_rfl, ht.2.le⟩
    rw [norm_sub_rev] at hbd
    rw [← hpow_eq]
    refine (thm5_large_eps_bound (β := β) ht hs0 hC1 (Real.sqrt_nonneg _) hMG le_rfl
      (by positivity) hε₁_pos hε1_le_ε hε.1 hε1_lt hη0 hη1 hβ.1.le hL_eff_Tt hamp_ε hpow_eq
      hbd).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hη0.le _))
    dsimp only [C]; linarith [le_max_left C_tail_eps (max C_boot C_stage2)]

/-- **Initial-time logarithmic convergence rate (`thm:7`, Case 2)**: combining `thm5_repaired_rate`
with the balanced time selection `t_ε ∈ (0, T)` yields initial-time error
`O((T + s / 2) / (√((T + s / 2 + 1)² + 4 (T + s / 2)(1 - 2β) log(ε⁻¹)) + T + s / 2 - 1))`. -/
theorem thm7_repaired {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) {T : ℝ} (hT : 0 < T) {F : ℝ → ℝ} (hFc : Continuous F)
    {L_fn : ℝ → ℝ} (hL_nn : ∀ R ≥ 0, 0 ≤ L_fn R)
    (hF_loc : ∀ R ≥ 0, ∀ ξ₁ ξ₂, |ξ₁| ≤ R → |ξ₂| ≤ R → |F ξ₁ - F ξ₂| ≤ L_fn R * |ξ₁ - ξ₂|)
    {β : ℝ} (hβ : β ∈ Ioo 0 (1 / 2)) {M_G M_u ε₀ : ℝ} (hε₀ : ε₀ ∈ Ioc 0 1)
    {M_ε : ℝ → ℝ → ℝ}
    (hM_pos : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Ioo 0 T, 0 < M_ε ε t)
    (hM_lip : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Ioo 0 T,
      L_fn (M_ε ε t) ^ 2 ≤ (1 / (2 * (t - T))) * Real.log (ε ^ β))
    (hM_large : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Ioo 0 T,
      embeddingConst (fun j ↦ b j - a j) s * M_u ≤ M_ε ε t)
    {M₁ : ℝ} {u : ℝ → realSubmodule (fun j ↦ b j - a j) s}
    (hu : IsForwardHeatMild a b hab hs F hFc 0 T u)
    (hu_bd : ∀ τ ∈ Icc 0 T, ‖u τ‖ ≤ M_u)
    (hu_gev : ∀ τ ∈ Ioo 0 T,
      MemGevrey (fun j ↦ b j - a j) s τ 1 (u τ).1 ∧
        gevreyNorm (fun j ↦ b j - a j) s τ 1 (u τ).1 ≤ M_G)
    (hu_lip0 : ∀ t ∈ Ioo 0 T, ‖u t - u 0‖ ≤ M₁ * t) :
    ∃ C > 0, ∀ ε ∈ Ioo 0 ε₀, ∃ t_ε ∈ Ioo 0 T,
      ∀ gTε : realSubmodule (fun j ↦ b j - a j) 0,
        ‖inclusionReal (fun j ↦ b j - a j) (nonneg_of_div_two_lt hs) (u T) - gTε‖ ≤ ε →
        ∀ uε : ℝ → realSubmodule (fun j ↦ b j - a j) s,
          IsBackwardHeatCutMild a b hab hs (cutoffNonlinear F (M_ε ε t_ε))
            (continuous_cutoffNonlinear hFc (M_ε ε t_ε)) t_ε T
            (cutoffParamCase2 T t_ε s M_G β ε) gTε uε →
          ‖uε t_ε - u 0‖ ≤
            C * (T + s / 2) /
              (Real.sqrt ((T + s / 2 + 1) ^ 2 +
                4 * (T + s / 2) * (1 - 2 * β) * Real.log ε⁻¹) + T + s / 2 - 1) := by
  obtain ⟨C₅, hC₅, hrate⟩ := thm5_repaired_rate hab hs hT hFc hL_nn hF_loc hβ hε₀
    hM_pos hM_lip hM_large hu hu_bd hu_gev
  refine ⟨max C₅ M₁ * max 2 (2 / T + 1) * 2, by positivity, fun ε hε ↦ ?_⟩
  let η : ℝ := ε ^ (1 - 2 * β)
  have hη0 : 0 < η := Real.rpow_pos_of_pos hε.1 _
  have hη1 : η < 1 := Real.rpow_lt_one hε.1.le (hε.2.trans_le hε₀.2) (by linarith [hβ.2])
  obtain ⟨t_ε, ht_ε, hbal⟩ := exists_time_balance_le (A₀ := T + s / 2) hT
    (by linarith [nonneg_of_div_two_lt hs]) hη0 hη1
  have hlog_η : Real.log η⁻¹ = (1 - 2 * β) * Real.log ε⁻¹ := by
    dsimp only [η]; rw [← Real.rpow_neg hε.1.le, Real.log_rpow hε.1, Real.log_inv]; ring
  refine ⟨t_ε, ht_ε, fun gTε hgT uε huε ↦ ?_⟩
  have htri : ‖uε t_ε - u 0‖ ≤ C₅ * ε ^ (t_ε * (1 - 2 * β) / (T + t_ε + s / 2)) + M₁ * t_ε :=
    (norm_sub_le_norm_sub_add_norm_sub (uε t_ε) (u t_ε) (u 0)).trans
      (add_le_add (hrate ε hε t_ε ht_ε gTε hgT uε huε) (hu_lip0 t_ε ht_ε))
  have hcomb := initial_time_combine (T := T) (s := s) (η := η) hC₅ ht_ε.1 hη0.le htri
    (by dsimp only [η]; rw [← Real.rpow_mul hε.1.le]; congr 1; ring) hbal
  rw [hlog_η, show 4 * (T + s / 2) * ((1 - 2 * β) * Real.log ε⁻¹) =
    4 * (T + s / 2) * (1 - 2 * β) * Real.log ε⁻¹ by ring] at hcomb
  exact hcomb

end Case2LocallyLipschitz

/-! ### 5. Biological and Chemical-Reaction Network Applications (Remarks after `thm:5`) -/

section ExamplesAndApplications

open MeasureTheory
open PeriodicBox hiding mul_assoc mul_comm mul_zero mul_add mul_sub add_mul sub_mul

variable {d : ℕ}

/-- Spruce-budworm population nonlinearity `F(u) = u (1 - u) - u^2 / (1 + u^2)`. -/
def budwormF (u : ℝ) : ℝ := u * (1 - u) - u ^ 2 / (1 + u ^ 2)

/-- Definitional formula for `Papers.arxiv_2109_02870.budwormF`. -/
theorem budwormF_def (u : ℝ) : budwormF u = u * (1 - u) - u ^ 2 / (1 + u ^ 2) := rfl

/-- Continuity of `budwormF` on `ℝ`. -/
theorem continuous_budwormF : Continuous budwormF := by
  unfold budwormF; fun_prop (disch := intro u; positivity)

/-- Local Lipschitz bound `|budwormF ξ₁ - budwormF ξ₂| ≤ (1 + 4 M) |ξ₁ - ξ₂|` on `[-M, M]`. -/
theorem abs_budwormF_sub_le {M : ℝ} {ξ₁ ξ₂ : ℝ} (h₁ : |ξ₁| ≤ M) (h₂ : |ξ₂| ≤ M) :
    |budwormF ξ₁ - budwormF ξ₂| ≤ (1 + 4 * M) * |ξ₁ - ξ₂| := by
  have hd₁ : 1 ≤ 1 + ξ₁ ^ 2 := by nlinarith
  have hd₂ : 1 ≤ 1 + ξ₂ ^ 2 := by nlinarith
  have hdiff : budwormF ξ₁ - budwormF ξ₂ =
      (1 - (ξ₁ + ξ₂) - (ξ₁ + ξ₂) / ((1 + ξ₁ ^ 2) * (1 + ξ₂ ^ 2))) * (ξ₁ - ξ₂) := by
    dsimp only [budwormF]
    field_simp [show 1 + ξ₁ ^ 2 ≠ 0 by positivity, show 1 + ξ₂ ^ 2 ≠ 0 by positivity]; ring
  have hsum : |ξ₁ + ξ₂| ≤ 2 * M := (abs_add_le _ _).trans (by linarith)
  have hdiv : |(ξ₁ + ξ₂) / ((1 + ξ₁ ^ 2) * (1 + ξ₂ ^ 2))| ≤ 2 * M := by
    rw [abs_div, abs_of_pos (by nlinarith : 0 < (1 + ξ₁ ^ 2) * (1 + ξ₂ ^ 2))]
    exact (div_le_self (abs_nonneg _) (by nlinarith)).trans hsum
  have h1 : |1 - (ξ₁ + ξ₂)| ≤ 1 + 2 * M :=
    (abs_sub _ _).trans (by norm_num; linarith)
  have hfac : |1 - (ξ₁ + ξ₂) - (ξ₁ + ξ₂) / ((1 + ξ₁ ^ 2) * (1 + ξ₂ ^ 2))| ≤ 1 + 4 * M :=
    ((abs_sub _ _).trans (add_le_add h1 hdiv)).trans_eq (by ring)
  rw [hdiff, abs_mul]; exact mul_le_mul_of_nonneg_right hfac (abs_nonneg _)

/-- **Spruce-budworm remark (`rem_based_on_thm5_budworm`)**: verifies the local Lipschitz constant
`L(M) = 1 + 4 M` for `budwormF`, the parameter bound
`(1 + 4 M_ε)^2 ≤ (1 / (2 (t - T))) log (ε^β)` when `ε < exp (2 (t - T) / β)` and
`0 < M_ε ≤ (√((1 / (2 (t - T))) log (ε^β)) - 1) / 4`, and the `thm5_repaired_rate` rate for
`budwormF`. -/
theorem rem_based_on_thm5_budworm :
    (∀ {t T β ε M_ε : ℝ}, t < T → β ∈ Ioo 0 (1 / 2) → 0 < ε →
      ε < Real.exp (2 * (t - T) / β) → 0 < M_ε →
      M_ε ≤ (Real.sqrt ((1 / (2 * (t - T))) * Real.log (ε ^ β)) - 1) / 4 →
      (1 + 4 * M_ε) ^ 2 ≤ (1 / (2 * (t - T))) * Real.log (ε ^ β) ∧
        ∀ ξ₁ ξ₂, |ξ₁| ≤ M_ε → |ξ₂| ≤ M_ε →
          |budwormF ξ₁ - budwormF ξ₂| ≤ (1 + 4 * M_ε) * |ξ₁ - ξ₂|) ∧
    (∀ {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) {s : ℝ} (hs : (d : ℝ) / 2 < s)
      {T : ℝ}, 0 < T → ∀ {β : ℝ}, β ∈ Ioo 0 (1 / 2) → ∀ {M_G M_u ε₀ : ℝ},
      ε₀ ∈ Ioc 0 1 → ∀ {M_ε : ℝ → ℝ → ℝ},
      (∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Ioo 0 T, 0 < M_ε ε t) →
      (∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Ioo 0 T,
        ε < Real.exp (2 * (t - T) / β) ∧
          M_ε ε t ≤ (Real.sqrt ((1 / (2 * (t - T))) * Real.log (ε ^ β)) - 1) / 4) →
      (∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Ioo 0 T,
        embeddingConst (fun j ↦ b j - a j) s * M_u ≤ M_ε ε t) →
      ∀ {u : ℝ → realSubmodule (fun j ↦ b j - a j) s},
      IsForwardHeatMild a b hab hs budwormF continuous_budwormF 0 T u →
      (∀ τ ∈ Icc 0 T, ‖u τ‖ ≤ M_u) →
      (∀ τ ∈ Ioo 0 T, MemGevrey (fun j ↦ b j - a j) s τ 1 (u τ).1 ∧
        gevreyNorm (fun j ↦ b j - a j) s τ 1 (u τ).1 ≤ M_G) →
      ∃ C > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Ioo 0 T,
        ∀ gTε : realSubmodule (fun j ↦ b j - a j) 0,
          ‖inclusionReal (fun j ↦ b j - a j) (nonneg_of_div_two_lt hs) (u T) - gTε‖ ≤ ε →
          ∀ uε : ℝ → realSubmodule (fun j ↦ b j - a j) s,
            IsBackwardHeatCutMild a b hab hs (cutoffNonlinear budwormF (M_ε ε t))
              (continuous_cutoffNonlinear continuous_budwormF (M_ε ε t)) t T
              (cutoffParamCase2 T t s M_G β ε) gTε uε →
            ‖uε t - u t‖ ≤ C * ε ^ (t * (1 - 2 * β) / (T + t + s / 2))) := by
  have h1 : ∀ {t T β ε M_ε : ℝ}, t < T → β ∈ Ioo 0 (1 / 2) → 0 < ε →
      ε < Real.exp (2 * (t - T) / β) → 0 < M_ε →
      M_ε ≤ (Real.sqrt ((1 / (2 * (t - T))) * Real.log (ε ^ β)) - 1) / 4 →
      (1 + 4 * M_ε) ^ 2 ≤ (1 / (2 * (t - T))) * Real.log (ε ^ β) ∧
        ∀ ξ₁ ξ₂, |ξ₁| ≤ M_ε → |ξ₂| ≤ M_ε →
          |budwormF ξ₁ - budwormF ξ₂| ≤ (1 + 4 * M_ε) * |ξ₁ - ξ₂| := by
    intro t T β ε M_ε htT hβ hε0 hε_exp hMpos hMle
    have hmul : β * Real.log ε < 2 * (t - T) := by
      have := mul_lt_mul_of_pos_left ((Real.log_lt_iff_lt_exp hε0).2 hε_exp) hβ.1
      rwa [mul_div_cancel₀ _ hβ.1.ne'] at this
    have hA_gt : 1 < (1 / (2 * (t - T))) * Real.log (ε ^ β) := by
      rw [Real.log_rpow hε0, one_div_mul_eq_div]
      exact (one_lt_div_of_neg (by linarith)).2 hmul
    refine ⟨(pow_le_pow_left₀ (by linarith) (by linarith : 1 + 4 * M_ε ≤ Real.sqrt ((1 /
      (2 * (t - T))) * Real.log (ε ^ β))) 2).trans_eq (Real.sq_sqrt (by linarith)),
      fun ξ₁ ξ₂ h₁ h₂ ↦ abs_budwormF_sub_le h₁ h₂⟩
  refine ⟨@h1, ?_⟩
  intro a b hab s hs T hT β hβ M_G M_u ε₀ hε₀ M_ε hM_pos hM_le hM_large u hu hu_bd hu_gev
  exact thm5_repaired_rate hab hs hT continuous_budwormF (L_fn := fun R ↦ 1 + 4 * R)
    (fun R hR ↦ by linarith) (fun R _ ξ₁ ξ₂ h₁ h₂ ↦ abs_budwormF_sub_le h₁ h₂) hβ hε₀ hM_pos
    (fun ε hε t ht ↦ (h1 ht.2 hβ hε.1 (hM_le ε hε t ht).1 (hM_pos ε hε t ht)
      (hM_le ε hε t ht).2).1) hM_large hu hu_bd hu_gev

/-- Multi-species mass-action kinetics nonlinearity
`F_l(u) = ∑_r (η_{l,r} - α_{l,r}) ∏_j u_j^{α_{j,r}}`. -/
def massActionF {L_spec R_react : ℕ} (α η : Fin L_spec → Fin R_react → ℕ)
    (u : Fin L_spec → ℝ) (l : Fin L_spec) : ℝ :=
  ∑ r : Fin R_react, ((η l r : ℝ) - (α l r : ℝ)) * ∏ j : Fin L_spec, u j ^ α j r

/-- Definitional formula for `Papers.arxiv_2109_02870.massActionF`. -/
theorem massActionF_def {L_spec R_react : ℕ} (α η : Fin L_spec → Fin R_react → ℕ)
    (u : Fin L_spec → ℝ) (l : Fin L_spec) :
    massActionF α η u l =
      ∑ r : Fin R_react, ((η l r : ℝ) - (α l r : ℝ)) * ∏ j : Fin L_spec, u j ^ α j r := rfl

/-- Continuity of `u ↦ massActionF α η u l`. -/
theorem continuous_massActionF {L_spec R_react : ℕ} (α η : Fin L_spec → Fin R_react → ℕ)
    (l : Fin L_spec) : Continuous fun u : Fin L_spec → ℝ ↦ massActionF α η u l := by
  unfold massActionF; fun_prop

/-- Box Lipschitz constant for `massActionF α η` on `∏ j, [-M, M]`. -/
def massActionLipConst {L_spec R_react : ℕ} (α η : Fin L_spec → Fin R_react → ℕ)
    (M : ℝ) : ℝ :=
  ∑ l : Fin L_spec, ∑ r : Fin R_react,
    |(η l r : ℝ) - (α l r : ℝ)| * max M 1 ^ (∑ j : Fin L_spec, α j r) *
      ∑ j : Fin L_spec, (α j r : ℝ)

theorem massActionLipConst_nonneg {L_spec R_react : ℕ} (α η : Fin L_spec → Fin R_react → ℕ)
    (M : ℝ) : 0 ≤ massActionLipConst α η M := by
  dsimp only [massActionLipConst]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg
    (abs_nonneg _) (pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _))
    (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

private lemma abs_finset_prod_pow_sub_le {L_spec : ℕ} (e : Fin L_spec → ℕ) {M : ℝ}
    {u v : Fin L_spec → ℝ} (hu : ∀ j, |u j| ≤ M) (hv : ∀ j, |v j| ≤ M)
    (S : Finset (Fin L_spec)) :
    |∏ j ∈ S, u j ^ e j - ∏ j ∈ S, v j ^ e j| ≤
      max M 1 ^ (∑ j ∈ S, e j) * ∑ j ∈ S, (e j : ℝ) * |u j - v j| := by
  classical
  let B : ℝ := max M 1
  have hB1 : 1 ≤ B := le_max_right _ _; have hB0 : 0 ≤ B := zero_le_one.trans hB1
  have hMB : M ≤ B := le_max_left _ _
  induction S using Finset.induction with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj,
      Finset.sum_insert hj, pow_add]
    have hpow_j : |u j ^ e j - v j ^ e j| ≤ (e j : ℝ) * B ^ e j * |u j - v j| := by
      refine (abs_pow_sub_pow_le (u j) (v j) (e j)).trans ?_
      have hpow_le : max |u j| |v j| ^ (e j - 1) ≤ B ^ e j :=
        (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) ((max_le (hu j) (hv j)).trans hMB)
          _).trans (pow_le_pow_right₀ hB1 (Nat.sub_le _ _))
      exact (mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (abs_nonneg _)
        (Nat.cast_nonneg _))).trans_eq (by ring)
    have hPu : |∏ i ∈ S, u i ^ e i| ≤ B ^ (∑ i ∈ S, e i) := by
      rw [Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((hu i).trans hMB) _
    have hvv : |v j ^ e j| ≤ B ^ e j := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((hv j).trans hMB) _
    rw [show u j ^ e j * ∏ i ∈ S, u i ^ e i - v j ^ e j * ∏ i ∈ S, v i ^ e i =
      (u j ^ e j - v j ^ e j) * ∏ i ∈ S, u i ^ e i +
        v j ^ e j * (∏ i ∈ S, u i ^ e i - ∏ i ∈ S, v i ^ e i) by ring]
    refine ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])).trans ?_
    exact (add_le_add (mul_le_mul hpow_j hPu (abs_nonneg _) (by positivity))
      (mul_le_mul hvv ih (abs_nonneg _) (by positivity))).trans_eq (by ring)

/-- Square-integrability of `x ↦ (massActionF α η (fun j ↦ realEval a b (u j) x) l : ℂ)` on
`boxDomain a b`. -/
theorem memLp_massActionReal {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) {L_spec R_react : ℕ} (α η : Fin L_spec → Fin R_react → ℕ)
    (u : Fin L_spec → realSubmodule (fun j ↦ b j - a j) s) (l : Fin L_spec) :
    MemLp (fun x ↦ (massActionF α η (fun j ↦ realEval a b (u j) x) l : ℂ)) 2
      (volume.restrict (boxDomain a b)) := by
  have : IsFiniteMeasure (volume.restrict (boxDomain a b)) := isFiniteMeasure_boxDomain hab
  let C : ℝ := ∑ r : Fin R_react, |(η l r : ℝ) - (α l r : ℝ)| *
    ∏ j : Fin L_spec, (embeddingConst (fun m ↦ b m - a m) s * ‖u j‖) ^ α j r
  refine MemLp.of_bound ?_ C (Eventually.of_forall fun x ↦ ?_)
  · exact (Complex.continuous_ofReal.comp ((continuous_massActionF α η l).comp
      (continuous_pi fun j ↦ continuous_realEval a b hs (u j)))).aestronglyMeasurable
  · rw [Complex.norm_real, Real.norm_eq_abs, massActionF_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    rw [abs_mul, Finset.abs_prod]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) ?_)
      (abs_nonneg _)
    intro j _; rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_realEval_le a b hs (u j) x) _

/-- `L²` multi-species mass-action composition operator on `Fin L_spec → realSubmodule (b - a) s`,
producing a conjugation-invariant `L²` (`realSubmodule _ 0`) output vector. -/
def massActionReal (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {L_spec R_react : ℕ} (α η : Fin L_spec → Fin R_react → ℕ)
    (u : Fin L_spec → realSubmodule (fun j ↦ b j - a j) s) (l : Fin L_spec) :
    realSubmodule (fun j ↦ b j - a j) 0 :=
  ⟨(toL2 a b hab).symm ((memLp_massActionReal hab hs α η u l).toLp _), by
    rw [mem_realSubmodule]
    apply (toL2 a b hab).injective; apply Lp.ext
    filter_upwards [toL2_conj a b hab
        ((toL2 a b hab).symm ((memLp_massActionReal hab hs α η u l).toLp _)),
      (memLp_massActionReal hab hs α η u l).coeFn_toLp] with x h1 h2
    rw [LinearIsometryEquiv.apply_symm_apply] at h1
    rw [LinearIsometryEquiv.apply_symm_apply, h1, h2, Complex.conj_ofReal]⟩

/-- Almost-everywhere pointwise identification of `massActionReal` on `boxDomain a b`. -/
theorem toL2_massActionReal_ae_eq (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) {L_spec R_react : ℕ} (α η : Fin L_spec → Fin R_react → ℕ)
    (u : Fin L_spec → realSubmodule (fun j ↦ b j - a j) s) (l : Fin L_spec) :
    (toL2 a b hab (massActionReal a b hab hs α η u l).1 : (Fin d → ℝ) → ℂ) =ᵐ[
      volume.restrict (boxDomain a b)]
      fun x ↦ (massActionF α η (fun j ↦ realEval a b (u j) x) l : ℂ) := by
  dsimp only [massActionReal]
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (memLp_massActionReal hab hs α η u l).coeFn_toLp

/-- **Multi-species reaction-diffusion network remark (`rem_based_on_thm5_multispecies`)**:
proves both the pointwise box local Lipschitz bound for `massActionF` and the `L²` local Lipschitz
bound for `massActionReal` on bounded `Hˢ` balls `‖u j‖, ‖v j‖ ≤ M_u`. -/
theorem rem_based_on_thm5_multispecies {L_spec R_react : ℕ}
    (α η : Fin L_spec → Fin R_react → ℕ) :
    (∀ {M : ℝ}, 0 ≤ M → ∀ u v : Fin L_spec → ℝ, (∀ j, |u j| ≤ M) → (∀ j, |v j| ≤ M) →
      ∀ l, |massActionF α η u l - massActionF α η v l| ≤
        massActionLipConst α η M * ∑ j : Fin L_spec, |u j - v j|) ∧
    (∀ {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) {s : ℝ} (hs : (d : ℝ) / 2 < s)
      {M_u : ℝ}, 0 ≤ M_u →
      ∀ (u v : Fin L_spec → realSubmodule (fun j ↦ b j - a j) s),
      (∀ j, ‖u j‖ ≤ M_u) → (∀ j, ‖v j‖ ≤ M_u) →
      ∀ l, ‖massActionReal a b hab hs α η u l - massActionReal a b hab hs α η v l‖ ≤
        massActionLipConst α η (embeddingConst (fun m ↦ b m - a m) s * M_u) *
          ∑ j : Fin L_spec, ‖inclusionReal (fun m ↦ b m - a m) (nonneg_of_div_two_lt hs)
            (u j - v j)‖) := by
  have hpt : ∀ {M : ℝ}, 0 ≤ M → ∀ u v : Fin L_spec → ℝ,
      (∀ j, |u j| ≤ M) → (∀ j, |v j| ≤ M) →
      ∀ l, |massActionF α η u l - massActionF α η v l| ≤
        massActionLipConst α η M * ∑ j : Fin L_spec, |u j - v j| := by
    intro M hM u v hu hv l
    rw [massActionF_def, massActionF_def, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ r : Fin R_react,
        |((η l r : ℝ) - (α l r : ℝ)) * ∏ j, u j ^ α j r -
            ((η l r : ℝ) - (α l r : ℝ)) * ∏ j, v j ^ α j r| ≤
          |(η l r : ℝ) - (α l r : ℝ)| * max M 1 ^ (∑ j, α j r) *
            (∑ j, (α j r : ℝ)) * ∑ j, |u j - v j| := fun r ↦ by
      rw [← _root_.mul_sub, abs_mul]
      have hs : ∑ j : Fin L_spec, (α j r : ℝ) * |u j - v j| ≤
          (∑ j : Fin L_spec, (α j r : ℝ)) * ∑ j : Fin L_spec, |u j - v j| := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun j ↦ |u j - v j|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ j)) (Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_left ((abs_finset_prod_pow_sub_le (fun j ↦ α j r) hu hv
        Finset.univ).trans (mul_le_mul_of_nonneg_left hs (pow_nonneg (le_trans zero_le_one
        (le_max_right _ _)) _))) (abs_nonneg _)).trans_eq (by ring)
    refine (Finset.sum_le_sum fun r _ ↦ hterm r).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    dsimp only [massActionLipConst]
    exact Finset.single_le_sum (f := fun l' ↦ ∑ r : Fin R_react,
      |(η l' r : ℝ) - (α l' r : ℝ)| * max M 1 ^ (∑ j : Fin L_spec, α j r) *
        ∑ j : Fin L_spec, (α j r : ℝ))
      (fun l' _ ↦ Finset.sum_nonneg fun r _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _)
        (pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _))
        (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)) (Finset.mem_univ l)
  refine ⟨@hpt, ?_⟩
  intro a b hab s hs M_u hMu u v hu hv l
  let L := fun m ↦ b m - a m
  have hs0 := nonneg_of_div_two_lt hs
  let R : ℝ := embeddingConst L s * M_u
  have hR : 0 ≤ R := mul_nonneg (embeddingConst_nonneg _ _) hMu
  let K : ℝ := massActionLipConst α η R
  have hK : 0 ≤ K := massActionLipConst_nonneg α η R
  let μ := volume.restrict (boxDomain a b)
  let f := toL2 a b hab (massActionReal a b hab hs α η u l - massActionReal a b hab hs α η v l).1
  let g : Fin L_spec → Lp ℂ 2 μ := fun j ↦ toL2 a b hab (inclusionReal L hs0 (u j - v j)).1
  have h_ae : ∀ᵐ x ∂μ, ‖f x‖ ≤ ∑ j : Fin L_spec, K * ‖g j x‖ := by
    have h_ev : ∀ᵐ x ∂μ, (∀ j, (g j : (Fin d → ℝ) → ℂ) x = eval a b (u j - v j).1 x) :=
      ae_all_iff.2 fun j ↦ by
        have h := toL2_inclusion_ae_eq_eval a b hab hs (u j - v j).1
        dsimp only [g, L]; rw [coe_inclusionReal]; exact h
    filter_upwards [Lp.coeFn_sub (toL2 a b hab (massActionReal a b hab hs α η u l).1)
        (toL2 a b hab (massActionReal a b hab hs α η v l).1),
      toL2_massActionReal_ae_eq a b hab hs α η u l,
      toL2_massActionReal_ae_eq a b hab hs α η v l, h_ev] with x hsub hu_ae hv_ae hg_ae
    have hf_x : f x = (massActionF α η (fun j ↦ realEval a b (u j) x) l : ℂ) -
        (massActionF α η (fun j ↦ realEval a b (v j) x) l : ℂ) := by
      dsimp only [f]; rw [Submodule.coe_sub, map_sub, hsub, Pi.sub_apply, hu_ae, hv_ae]
    rw [hf_x, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Finset.mul_sum]
    have hub : ∀ j, |realEval a b (u j) x| ≤ R := fun j ↦ (abs_realEval_le a b hs (u j) x).trans
      (mul_le_mul_of_nonneg_left (hu j) (embeddingConst_nonneg _ _))
    have hvb : ∀ j, |realEval a b (v j) x| ≤ R := fun j ↦ (abs_realEval_le a b hs (v j) x).trans
      (mul_le_mul_of_nonneg_left (hv j) (embeddingConst_nonneg _ _))
    refine (hpt hR _ _ hub hvb l).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
      hK)
    rw [hg_ae j, Submodule.coe_sub, eval_sub a b hs, eval_coe_realSubmodule, eval_coe_realSubmodule,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have he_le : eLpNorm f 2 μ ≤ ∑ j : Fin L_spec, ENNReal.ofReal K * eLpNorm (g j) 2 μ := by
    have he1 := eLpNorm_mono_ae_real (p := 2) (μ := μ) (g := fun x ↦ ∑ j : Fin L_spec, K * ‖g j x‖)
      (Lp.aestronglyMeasurable _) h_ae
    have he2 := eLpNorm_sum_le (μ := μ) (s := Finset.univ)
      (f := fun j x ↦ K * ‖g j x‖) (p := 2) one_le_two
    have he_fun : (∑ j : Fin L_spec, fun x ↦ K * ‖g j x‖) =
        fun x ↦ ∑ j : Fin L_spec, K * ‖g j x‖ := funext fun x ↦ Finset.sum_apply x Finset.univ _
    rw [he_fun] at he2
    have he3 : ∀ j : Fin L_spec,
        eLpNorm (fun x ↦ K * ‖g j x‖) 2 μ = ENNReal.ofReal K * eLpNorm (g j) 2 μ := fun j ↦ by
      change eLpNorm (K • fun x ↦ ‖g j x‖) 2 μ = _
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hK,
        eLpNorm_norm (g j) (Lp.aestronglyMeasurable _)]
    exact he1.trans (he2.trans_eq (Finset.sum_congr rfl fun j _ ↦ he3 j))
  have hf_norm : ‖massActionReal a b hab hs α η u l - massActionReal a b hab hs α η v l‖ = ‖f‖ := by
    dsimp only [f]; exact (norm_toL2 a b hab _).symm
  have hg_norm : ∀ j, ‖inclusionReal L hs0 (u j - v j)‖ = ‖g j‖ := fun j ↦ by
    dsimp only [g]; exact (norm_toL2 a b hab _).symm
  rw [hf_norm, Lp.norm_def]
  have hsum_ne : ∑ j : Fin L_spec, ENNReal.ofReal K * eLpNorm (g j) 2 μ ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun j _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)
  refine (ENNReal.toReal_mono hsum_ne he_le).trans_eq ?_
  rw [ENNReal.toReal_sum fun j _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK, hg_norm j, Lp.norm_def]

end ExamplesAndApplications

end Papers.arxiv_2109_02870

