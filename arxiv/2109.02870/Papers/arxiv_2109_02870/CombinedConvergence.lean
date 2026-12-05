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

public import PaperLib.Analysis.Sobolev.PeriodicBox.PowerSeries
public import Papers.arxiv_2109_02870.IterativeScheme
public import Papers.arxiv_2109_02870.SpectralRegularization

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Combined Convergence, Semi-Discrete Discrepancy, and Joint Non-Vacuity Witnesses

This module connects the continuous-time spectral cut-off regularization theory
(`Papers.arxiv_2109_02870.SpectralRegularization`) with the semi-discrete stabilized iterative
scheme (`Papers.arxiv_2109_02870.IterativeScheme`), disproves the unrepaired combined error
estimate, proves the repaired combined convergence theorem with explicit time-discretization
discrepancy bounds, and provides concrete joint intended-domain witnesses verifying all hypotheses
and nontrivial conclusions across Sections 2 and 3 simultaneously.

## Main declarations

* Cut-off monotonicity, interior time grid, and integral Duhamel representation:
  `Papers.arxiv_2109_02870.monotone_cutoffNonlinear`,
  `Papers.arxiv_2109_02870.timeGrid_mem_Ioo`,
  `Papers.arxiv_2109_02870.backwardDuhamelOp_eq_integral`.
* Disproof of the unrepaired combined error bound and repaired combined convergence theorem:
  `Papers.arxiv_2109_02870.cor2_erratum_disproof`,
  `Papers.arxiv_2109_02870.cor2_repaired`.
* Concrete joint intended-domain non-vacuity witnesses on `(0, 2π)` (`d = 1`, `s = 1 > 1 / 2`):
  `Papers.arxiv_2109_02870.section2_case1_joint_witness`,
  `Papers.arxiv_2109_02870.section2_3_nonlinear_joint_witness`,
  `Papers.arxiv_2109_02870.budworm_joint_witness`.

## Source correspondence

* `prob4.tex` (Section 3, lines 1036–1056):
  - Corollary 2 (lines 1036–1042): `Papers.arxiv_2109_02870.cor2_erratum_disproof`,
    `Papers.arxiv_2109_02870.cor2_repaired`.
  - Joint intended-domain witnesses across `\label{thm:3}`, Corollary 1, and Corollary 2:
    `Papers.arxiv_2109_02870.section2_case1_joint_witness`,
    `Papers.arxiv_2109_02870.section2_3_nonlinear_joint_witness`,
    `Papers.arxiv_2109_02870.budworm_joint_witness`.

## Formalization Notes

* In `prob4.tex` (lines 1036–1042), Corollary 2 claims
  `‖u_ε^{r, n} - u(·, t_n)‖_{H^p(Ω)} ≤ C (μ̄^r + ε^{t_n (1 - 2β) / (T + t_n + p / 2)})` by
  identifying the limit `ū_ε^n` of the single-step semi-discrete iteration at `t_n` with the
  continuous-time regularized mild solution `u_ε(·, t_n)` on `[t_n, T]`. Because the semi-discrete
  Duhamel operator integrates `e^{(τ - t_n)(I - Δ)} Π_{C_ε} F_{M_ε}(ū_ε^n)` with `F_{M_ε}` frozen
  at `ū_ε^n` rather than `F_{M_ε}(u_ε(τ))`, a persistent `O(T - t_n)` discretization discrepancy
  `ū_ε^n - u_ε(t_n)` remains whenever `u(τ)` varies in time and `F ≠ 0`. Theorem
  `Papers.arxiv_2109_02870.cor2_erratum_disproof` disproves the unrepaired bound even for
  noiseless terminal data (`g_{T, ε} = u(T)`), while
  `Papers.arxiv_2109_02870.cor2_repaired` establishes the exact combined error estimate
  incorporating `‖ū_ε^n - u_ε(t_n)‖` together with the quantitative oscillation bound
  `‖ū_ε^n - u_ε(t_n)‖ ≤ C_ε^{s / 2} γ̄(t_n, T, C_ε) L₁ M_osc`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2109_02870

/-! ### 1. Cut-off Monotonicity, Integral Duhamel Identity, and Repaired Combined Convergence -/

section CombinedConvergenceTheory

open PeriodicBox hiding mul mul_zero zero_mul mul_comm mul_assoc mul_add add_mul mul_sub sub_mul
  smul_mul mul_smul

variable {d : ℕ}

/-- Monotonicity of `cutoffNonlinear F ℓ` on `ℝ` when `0 ≤ ℓ` and `F` is monotone on `[-ℓ, ℓ]`. -/
theorem monotone_cutoffNonlinear {F : ℝ → ℝ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hF : MonotoneOn F (Icc (-ℓ) ℓ)) : Monotone (cutoffNonlinear F ℓ) := fun _ _ hxy ↦ by
  rw [cutoffNonlinear_def, cutoffNonlinear_def]
  exact hF ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    (max_le_max le_rfl (min_le_min le_rfl hxy))

/-- For `0 < T`, `2 ≤ N`, and `1 ≤ n ≤ N - 1`, `timeGrid T N n` lies strictly inside `(0, T)`. -/
theorem timeGrid_mem_Ioo {T : ℝ} (hT : 0 < T) {N n : ℕ} (hN : 2 ≤ N) (hn1 : 1 ≤ n)
    (hnN : n ≤ N - 1) : timeGrid T N n ∈ Ioo 0 T := by
  have hn_lt : (n : ℝ) < (N : ℝ) := by exact_mod_cast (show n < N by omega)
  have hdiv : 0 < T / (N : ℝ) := div_pos hT (Nat.cast_pos.2 (by omega))
  refine ⟨?_, (timeGrid_mem_Ico hT (by omega) hn1 (by omega)).2⟩
  rw [timeGrid_def, sub_pos]
  exact (mul_lt_mul_of_pos_right hn_lt hdiv).trans_eq
    (mul_div_cancel₀ T (Nat.cast_ne_zero.2 (by omega)))

/-- Integral representation of `backwardDuhamelOp` on constant-in-time `L²` inputs:
`backwardDuhamelOp L s t T C y = ∫ τ in t..T, backwardHeatCutLiftReal L 0 s (τ - t) C y`. -/
theorem backwardDuhamelOp_eq_integral (L : Fin d → ℝ) (s t T C : ℝ) (y : realSubmodule L 0) :
    backwardDuhamelOp L s t T C y =
      ∫ τ in t..T, backwardHeatCutLiftReal L 0 s (τ - t) C y := by
  let G : ℝ → realSubmodule L s := fun τ ↦ backwardHeatCutLiftReal L 0 s (τ - t) C y
  have hG_cont : Continuous G :=
    (continuous_backwardHeatCutLiftReal_apply L 0 s C y).comp (continuous_id.sub continuous_const)
  apply Subtype.ext; ext k
  let φk : realSubmodule L s →L[ℝ] ℂ :=
    ((coeffCLM L s k).restrictScalars ℝ).comp (Submodule.subtypeL (realSubmodule L s))
  have hcomm : ((∫ τ in t..T, G τ : realSubmodule L s) : PeriodicBoxSobolev L s).coeff k =
      ∫ τ in t..T, (G τ).1.coeff k := by
    simpa only [φk, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      Submodule.subtypeL_apply, coeffCLM_apply] using
      (φk.intervalIntegral_comp_comm (hG_cont.intervalIntegrable t T)).symm
  rw [hcomm, backwardDuhamelOp_coeff]
  have hcongr : (∫ τ in t..T, (G τ).1.coeff k) = ∫ τ in t..T,
      if 1 + freqSq L k ≤ C then (Real.exp ((τ - t) * (1 + freqSq L k)) : ℂ) * y.1.coeff k
      else 0 := intervalIntegral.integral_congr fun τ _ ↦ by
    dsimp only [G]; rw [coe_backwardHeatCutLiftReal, backwardHeatCutLift_coeff]
  rw [hcongr]; split_ifs with hk
  · rw [intervalIntegral.integral_mul_const]
    have hreal : (∫ τ in t..T, (Real.exp ((τ - t) * (1 + freqSq L k)) : ℂ)) =
        (gammaCoeff t T (1 + freqSq L k) : ℂ) := by
      rw [gammaCoeff_def]
      simpa only [Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.intervalIntegral_comp_comm (μ := volume)
          ((by fun_prop : Continuous fun τ : ℝ ↦
            Real.exp ((τ - t) * (1 + freqSq L k))).intervalIntegrable t T)
    rw [hreal]
  · simp

private lemma norm_discretization_discrepancy_le {a b : Fin d → ℝ} {hab : ∀ j, a j < b j}
    {s : ℝ} {hs : (d : ℝ) / 2 < s} {F_cut : ℝ → ℝ} {hFc : Continuous F_cut}
    {t T C_cut L₁ : ℝ} (htT : t ≤ T) (hC : 1 ≤ C_cut) (hL₁ : 0 ≤ L₁)
    (hF_lip : ∀ ξ₁ ξ₂, |F_cut ξ₁ - F_cut ξ₂| ≤ L₁ * |ξ₁ - ξ₂|)
    {gTε : realSubmodule (fun j ↦ b j - a j) 0} {uε : ℝ → realSubmodule (fun j ↦ b j - a j) s}
    (huε : IsBackwardHeatCutMild a b hab hs F_cut hFc t T C_cut gTε uε)
    {u_bar : realSubmodule (fun j ↦ b j - a j) s}
    (hfix : u_bar = backwardHeatCutLiftReal (fun j ↦ b j - a j) 0 s (T - t) C_cut gTε -
      backwardDuhamelOp (fun j ↦ b j - a j) s t T C_cut
        (realComposeReal a b hab hs F_cut hFc u_bar)) :
    (∀ M_osc ≥ 0, (∀ τ ∈ Icc t T, ‖uε τ - u_bar‖ ≤ M_osc) →
      ‖u_bar - uε t‖ ≤ C_cut ^ (s / 2) * gammaBar t T C_cut * L₁ * M_osc) ∧
    (L₁ = 0 → u_bar = uε t) := by
  let L := fun j ↦ b j - a j; have hs0 := nonneg_of_div_two_lt hs
  have hC0 : 0 < C_cut := zero_lt_one.trans_le hC
  have huε_d := (isBackwardHeatCutMild_def a b hab hs F_cut hFc t T C_cut gTε uε).1 huε
  have hbd_osc : ∀ M_osc ≥ 0, (∀ τ ∈ Icc t T, ‖uε τ - u_bar‖ ≤ M_osc) →
      ‖u_bar - uε t‖ ≤ C_cut ^ (s / 2) * gammaBar t T C_cut * L₁ * M_osc := by
    intro M_osc _ hosc
    have hi1 := intervalIntegrable_backwardHeatCutLiftReal_realCompose (hab := hab) (C := C_cut)
      hs hFc ⟨le_rfl, htT⟩ huε_d.1
    let y_bar := realComposeReal a b hab hs F_cut hFc u_bar
    have hi2 : IntervalIntegrable
        (fun τ ↦ backwardHeatCutLiftReal L 0 s (τ - t) C_cut y_bar) volume t T :=
      ((continuous_backwardHeatCutLiftReal_apply L 0 s C_cut y_bar).comp
        (continuous_id.sub continuous_const)).intervalIntegrable t T
    have hdiff : u_bar - uε t = ∫ τ in t..T, backwardHeatCutLiftReal L 0 s (τ - t) C_cut
        (realComposeReal a b hab hs F_cut hFc (uε τ) - y_bar) := by
      rw [hfix, huε_d.2 t ⟨le_rfl, htT⟩, sub_sub_sub_cancel_left,
        backwardDuhamelOp_eq_integral L s t T C_cut y_bar, ← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.integral_congr fun τ _ ↦ (map_sub _ _ _).symm
    let B : ℝ := C_cut ^ (s / 2) * L₁ * M_osc
    have hint_rhs : IntervalIntegrable (fun τ ↦ B * Real.exp ((τ - t) * C_cut)) volume t T :=
      (by fun_prop : Continuous fun τ : ℝ ↦ B * Real.exp ((τ - t) * C_cut)).intervalIntegrable t T
    have hhi_sub : IntervalIntegrable (fun τ ↦ backwardHeatCutLiftReal L 0 s (τ - t) C_cut
        (realComposeReal a b hab hs F_cut hFc (uε τ) - y_bar)) volume t T := by
      simpa only [map_sub] using hi1.sub hi2
    rw [hdiff]
    refine (intervalIntegral.norm_integral_le_integral_norm htT).trans ?_
    refine (intervalIntegral.integral_mono_on htT hhi_sub.norm hint_rhs fun τ hτ ↦ ?_).trans ?_
    · have hlift := norm_backwardHeatCutLiftReal_le (sub_nonneg.2 hτ.1) hC hs0
        (realComposeReal a b hab hs F_cut hFc (uε τ) - y_bar)
      rw [sub_zero] at hlift
      have hcomp_le : ‖realComposeReal a b hab hs F_cut hFc (uε τ) - y_bar‖ ≤ L₁ * M_osc :=
        (norm_realComposeReal_sub_le a b hab hs F_cut hFc (uε τ) u_bar hL₁ hF_lip).trans
          (mul_le_mul_of_nonneg_left ((norm_inclusionReal_le hs0 _).trans (hosc τ hτ)) hL₁)
      exact (hlift.trans (mul_le_mul_of_nonneg_left hcomp_le
        (mul_nonneg (Real.rpow_nonneg hC0.le _) (Real.exp_pos _).le))).trans_eq
        (by dsimp only [B]; ring)
    · rw [intervalIntegral.integral_const_mul, ← gammaCoeff_def, ← gammaBar_eq_gammaCoeff hC0.ne']
      dsimp only [B]; ring_nf; exact le_rfl
  refine ⟨hbd_osc, fun hL0 ↦ ?_⟩
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (huε_d.1.sub continuousOn_const : ContinuousOn (fun τ ↦ uε τ - u_bar) (Icc t T))
  have hzero := hbd_osc (max M₀ 0) (le_max_right _ _)
    fun τ hτ ↦ (hM₀ τ hτ).trans (le_max_left _ _)
  rw [hL0, mul_zero, zero_mul] at hzero; exact sub_eq_zero.1 (norm_le_zero_iff.1 hzero)

/-- **Combined spectral regularization and iterative convergence on `[0, T]`** (`cor2_repaired`):
under the assumptions of `thm5_repaired_rate` together with local monotonicity of `F` on `[-R, R]`,
there exists `C₅ > 0` such that at each interior time-grid point `t_n = timeGrid T N n`
(`2 ≤ N`, `1 ≤ n ≤ N - 1`) and noise level `ε ∈ (0, ε₀)`, both the continuous-time regularized
solution `uε` and the unique semi-discrete fixed point `u_bar` exist, `iterSol` converges
geometrically to `u_bar` (`O((K / (K + 1)) ^ r)`) with `O(1 / R)` Cesàro rate, the total error
`‖iterSol ... r - u t_n‖` decomposes into the geometric iteration error, the time-discretization
discrepancy `‖u_bar - uε t_n‖`, and the `O(ε ^ (t_n (1 - 2 β) / (T + t_n + s / 2)))` regularization
error, and `‖u_bar - uε t_n‖ ≤ C_cut ^ (s / 2) * gammaBar t_n T C_cut * L₁ * M_osc` for any
oscillation bound `M_osc` of `uε - u_bar` on `[t_n, T]`. -/
theorem cor2_repaired {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 2 ≤ N)
    {F : ℝ → ℝ} (hFc : Continuous F) {L_fn : ℝ → ℝ} (hL_nn : ∀ R ≥ 0, 0 ≤ L_fn R)
    (hF_loc : ∀ R ≥ 0, ∀ ξ₁ ξ₂, |ξ₁| ≤ R → |ξ₂| ≤ R → |F ξ₁ - F ξ₂| ≤ L_fn R * |ξ₁ - ξ₂|)
    (hF_mono : ∀ R ≥ 0, MonotoneOn F (Icc (-R) R))
    {β : ℝ} (hβ : β ∈ Ioo 0 (1 / 2)) {M_G M_u ε₀ : ℝ} (hε₀ : ε₀ ∈ Ioc 0 1) {M_ε : ℝ → ℝ → ℝ}
    (hM_pos : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Ioo 0 T, 0 < M_ε ε t)
    (hM_lip : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Ioo 0 T,
      L_fn (M_ε ε t) ^ 2 ≤ (1 / (2 * (t - T))) * Real.log (ε ^ β))
    (hM_large : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Ioo 0 T,
      embeddingConst (fun j ↦ b j - a j) s * M_u ≤ M_ε ε t)
    {u : ℝ → realSubmodule (fun j ↦ b j - a j) s}
    (hu : IsForwardHeatMild a b hab hs F hFc 0 T u) (hu_bd : ∀ τ ∈ Icc 0 T, ‖u τ‖ ≤ M_u)
    (hu_gev : ∀ τ ∈ Ioo 0 T, MemGevrey (fun j ↦ b j - a j) s τ 1 (u τ).1 ∧
      gevreyNorm (fun j ↦ b j - a j) s τ 1 (u τ).1 ≤ M_G) :
    let L := fun j ↦ b j - a j
    ∃ C₅ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ n : ℕ, 1 ≤ n ∧ n ≤ N - 1 →
      ∀ gTε : realSubmodule L 0,
        ‖inclusionReal L (nonneg_of_div_two_lt hs) (u T) - gTε‖ ≤ ε →
        let t_n := timeGrid T N n; let C_cut := cutoffParamCase2 T t_n s M_G β ε
        let L₁ := L_fn (M_ε ε t_n); let K := stabConst L₁ t_n T C_cut
        let F_cut := cutoffNonlinear F (M_ε ε t_n)
        let hF_cut_c := continuous_cutoffNonlinear hFc (M_ε ε t_n)
        ∃ (uε : ℝ → realSubmodule L s) (u_bar : realSubmodule L s) (C_geom C_ces : ℝ),
          0 ≤ C_geom ∧ 0 ≤ C_ces ∧
          IsBackwardHeatCutMild a b hab hs F_cut hF_cut_c t_n T C_cut gTε uε ∧
          (u_bar = backwardHeatCutLiftReal L 0 s (T - t_n) C_cut gTε -
            backwardDuhamelOp L s t_n T C_cut (realComposeReal a b hab hs F_cut hF_cut_c u_bar)) ∧
          (∀ w : realSubmodule L s,
            w = backwardHeatCutLiftReal L 0 s (T - t_n) C_cut gTε -
              backwardDuhamelOp L s t_n T C_cut
                (realComposeReal a b hab hs F_cut hF_cut_c w) → w = u_bar) ∧
          (∀ r : ℕ, ‖iterSol a b hab hs F_cut hF_cut_c t_n T C_cut K gTε r - u_bar‖ ≤
            C_geom * (K / (K + 1)) ^ r) ∧
          (∀ R : ℕ, 1 ≤ R →
            ‖cesaroMean (iterSol a b hab hs F_cut hF_cut_c t_n T C_cut K gTε) R - u_bar‖ ≤
              C_ces / (R : ℝ)) ∧
          (∀ r : ℕ, ‖iterSol a b hab hs F_cut hF_cut_c t_n T C_cut K gTε r - u t_n‖ ≤
            C_geom * (K / (K + 1)) ^ r + ‖u_bar - uε t_n‖ +
              C₅ * ε ^ (t_n * (1 - 2 * β) / (T + t_n + s / 2))) ∧
          (∀ M_osc ≥ 0, (∀ τ ∈ Icc t_n T, ‖uε τ - u_bar‖ ≤ M_osc) →
            ‖u_bar - uε t_n‖ ≤ C_cut ^ (s / 2) * gammaBar t_n T C_cut * L₁ * M_osc) ∧
          (L₁ = 0 → u_bar = uε t_n) := by
  obtain ⟨C₅, hC₅, hrate₅⟩ := thm5_repaired_rate hab hs hT hFc hL_nn hF_loc hβ hε₀
    hM_pos hM_lip hM_large hu hu_bd hu_gev
  refine ⟨C₅, hC₅, fun ε hε n hn gTε hgT ↦ ?_⟩
  let t_n := timeGrid T N n; have ht_n : t_n ∈ Ioo 0 T := timeGrid_mem_Ioo hT hN hn.1 hn.2
  let M_cur := M_ε ε t_n; have hM_cur_nn : 0 ≤ M_cur := (hM_pos ε hε t_n ht_n).le
  let L₁ := L_fn M_cur; have hL₁_nn : 0 ≤ L₁ := hL_nn M_cur hM_cur_nn
  let F_cut := cutoffNonlinear F M_cur; let hF_cut_c := continuous_cutoffNonlinear hFc M_cur
  have hF_cut_lip := abs_cutoffNonlinear_sub_le hM_cur_nn hL₁_nn (hF_loc M_cur hM_cur_nn)
  have hF_cut_mono := monotone_cutoffNonlinear hM_cur_nn (hF_mono M_cur hM_cur_nn)
  let C_cut := cutoffParamCase2 T t_n s M_G β ε
  have hC1 : 1 ≤ C_cut := one_le_cutoffParamCase2 T t_n s M_G β ε
  obtain ⟨uε, huε, _⟩ := exists_unique_backwardHeatCut_mild hab hs F_cut hF_cut_c hL₁_nn
    hF_cut_lip ht_n.2.le C_cut gTε
  have herr_cont := hrate₅ ε hε t_n ht_n gTε hgT uε huε
  obtain ⟨u_bar, hfix, huniq, ⟨C_geom, hCg, hgeom⟩, ⟨C_ces, hCces, hces⟩⟩ :=
    thm10_repaired a b hab hs F_cut hF_cut_c hF_cut_mono hL₁_nn hF_cut_lip ht_n.1.le ht_n.2 hC1 gTε
  obtain ⟨hdisc, hdisc0⟩ := norm_discretization_discrepancy_le ht_n.2.le hC1 hL₁_nn hF_cut_lip
    huε hfix
  refine ⟨uε, u_bar, C_geom, C_ces, hCg, hCces, huε, hfix, huniq, hgeom, hces,
    fun r ↦ ?_, hdisc, hdisc0⟩
  let it_r := iterSol a b hab hs F_cut hF_cut_c t_n T C_cut (stabConst L₁ t_n T C_cut) gTε r
  refine ((norm_sub_le_norm_sub_add_norm_sub it_r u_bar (u t_n)).trans ?_).trans
    (add_le_add (add_le_add (hgeom r) le_rfl) herr_cont)
  rw [add_assoc]; exact add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub u_bar (uε t_n) (u t_n))

end CombinedConvergenceTheory

/-! ### 2. Spatially Constant Mode Infrastructure on `(0, 2π)` -/

section ConstantModeHelpers

open PeriodicBox hiding mul mul_zero zero_mul mul_comm mul_assoc mul_add add_mul mul_sub sub_mul
  smul_mul mul_smul

private lemma twoPi_L_eq :
    (fun j : Fin 1 ↦ (![2 * Real.pi] : Fin 1 → ℝ) j - (![0] : Fin 1 → ℝ) j) = ![2 * Real.pi] := by
  ext j; fin_cases j; simp

private lemma boxVol_twoPi_sub :
    boxVol (fun j : Fin 1 ↦ (![2 * Real.pi] : Fin 1 → ℝ) j - (![0] : Fin 1 → ℝ) j) =
      2 * Real.pi := by
  rw [twoPi_L_eq, boxVol_def, Fin.prod_univ_one, Matrix.cons_val_zero,
    safeLen_of_pos (by positivity)]

private lemma freqSq_twoPi_sub (k : Fin 1 → ℤ) :
    freqSq (fun j : Fin 1 ↦ (![2 * Real.pi] : Fin 1 → ℝ) j - (![0] : Fin 1 → ℝ) j) k =
      (k 0 : ℝ) ^ 2 := by
  rw [twoPi_L_eq, freqSq_def, Fin.sum_univ_one, freq_of_pos (mul_pos two_pos Real.pi_pos)]
  simp only [Matrix.cons_val_zero]
  rw [mul_div_cancel_left₀ _ (mul_pos two_pos Real.pi_pos).ne']

private lemma embeddingConst_twoPi_mul_sqrt_le :
    embeddingConst (fun j : Fin 1 ↦ (![2 * Real.pi] : Fin 1 → ℝ) j - (![0] : Fin 1 → ℝ) j) 1 *
      Real.sqrt (2 * Real.pi) ≤ 3 := by
  let L : Fin 1 → ℝ := fun j ↦ (![2 * Real.pi] : Fin 1 → ℝ) j - (![0] : Fin 1 → ℝ) j
  have hsum : Summable fun k : Fin 1 → ℤ ↦ (1 + freqSq L k) ^ (-1 : ℝ) :=
    summable_inv_one_add_freqSq_rpow L (by norm_num : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ))
  have htsum_le : (∑' k : Fin 1 → ℤ, (1 + freqSq L k) ^ (-1 : ℝ)) ≤ 5 := by
    refine hsum.tsum_le_of_sum_le fun S ↦ ?_
    classical
    let M : ℕ := S.sup fun k ↦ (k 0).natAbs
    let posSet : Finset ℤ := (Finset.range M).image fun n : ℕ ↦ ((n + 1 : ℕ) : ℤ)
    let negSet : Finset ℤ := (Finset.range M).image fun n : ℕ ↦ -((n + 1 : ℕ) : ℤ)
    let T_M : Finset ℤ := insert 0 (posSet ∪ negSet)
    have hinj : ∀ k₁ ∈ S, ∀ k₂ ∈ S, k₁ 0 = k₂ 0 → k₁ = k₂ :=
      fun k₁ _ k₂ _ h ↦ funext fun j ↦ by fin_cases j; exact h
    have hsub : S.image (fun k ↦ k 0) ⊆ T_M := fun z hz ↦ by
      obtain ⟨k, hkS, rfl⟩ := Finset.mem_image.1 hz
      have hkM : (k 0).natAbs ≤ M := Finset.le_sup (f := fun k : Fin 1 → ℤ ↦ (k 0).natAbs) hkS
      rcases lt_trichotomy (k 0) 0 with hlt | h0 | hgt
      · refine Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.2
          ⟨(k 0).natAbs - 1, Finset.mem_range.2 (by omega), ?_⟩))
        have habs : ((k 0).natAbs : ℤ) = -k 0 := Int.ofNat_natAbs_of_nonpos hlt.le
        omega
      · exact h0 ▸ Finset.mem_insert_self 0 _
      · refine Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.2
          ⟨(k 0).natAbs - 1, Finset.mem_range.2 (by omega), ?_⟩))
        have habs : ((k 0).natAbs : ℤ) = k 0 := Int.natAbs_of_nonneg hgt.le
        omega
    let g : ℤ → ℝ := fun z ↦ (1 + (z : ℝ) ^ 2)⁻¹
    have hrange_le : ∑ n ∈ Finset.range M, (1 + ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 := by
      let φ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1 / 2)⁻¹
      have hterm : ∀ n : ℕ, (1 + ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ φ n - φ (n + 1) := fun n ↦ by
        have hp1 : 0 < (n : ℝ) + 1 / 2 := by positivity
        have hp2 : 0 < (n : ℝ) + 3 / 2 := by positivity
        rw [show φ n - φ (n + 1) = (((n : ℝ) + 1 / 2) * ((n : ℝ) + 3 / 2))⁻¹ by
          dsimp only [φ]; push_cast; field_simp [hp1.ne', hp2.ne']; ring]
        exact inv_anti₀ (mul_pos hp1 hp2) (by push_cast; nlinarith)
      refine (Finset.sum_le_sum fun n _ ↦ hterm n).trans ?_
      rw [Finset.sum_range_sub' φ M]
      have hφM : 0 ≤ φ M := by dsimp only [φ]; positivity
      have hφ0 : φ 0 = 2 := by dsimp only [φ]; norm_num
      linarith
    have hpos_le : ∑ z ∈ posSet, g z ≤ 2 := by
      rw [Finset.sum_image fun a _ b _ h ↦ by omega]
      simpa only [g, Int.cast_natCast] using hrange_le
    have hneg_le : ∑ z ∈ negSet, g z ≤ 2 := by
      rw [Finset.sum_image fun a _ b _ h ↦ by omega]
      simpa only [g, Int.cast_neg, Int.cast_natCast, neg_sq] using hrange_le
    have hdisj : Disjoint posSet negSet := Finset.disjoint_left.2 fun z hp hn ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hp; obtain ⟨_, _, hb⟩ := Finset.mem_image.1 hn; omega
    have h0_not : (0 : ℤ) ∉ posSet ∪ negSet := fun hmem ↦ by
      rcases Finset.mem_union.1 hmem with hp | hn
      · obtain ⟨_, _, ha⟩ := Finset.mem_image.1 hp; omega
      · obtain ⟨_, _, hb⟩ := Finset.mem_image.1 hn; omega
    rw [show ∑ k ∈ S, (1 + freqSq L k) ^ (-1 : ℝ) = ∑ z ∈ S.image (fun k ↦ k 0), g z by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [freqSq_twoPi_sub, Real.rpow_neg_one]]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ by
      dsimp only [g]; positivity).trans ?_
    dsimp only [T_M]; rw [Finset.sum_insert h0_not, Finset.sum_union hdisj]
    have hg0 : g 0 = 1 := by dsimp only [g]; norm_num
    linarith
  have hsq : (embeddingConst L 1 * Real.sqrt (2 * Real.pi)) ^ 2 ≤ 3 ^ 2 := by
    rw [mul_pow, embeddingConst_sq, boxVol_twoPi_sub, Real.sq_sqrt (by positivity),
      show (2 * Real.pi)⁻¹ * (∑' k, (1 + freqSq L k) ^ (-1 : ℝ)) * (2 * Real.pi) =
        ((2 * Real.pi)⁻¹ * (2 * Real.pi)) * ∑' k, (1 + freqSq L k) ^ (-1 : ℝ) by ring,
      inv_mul_cancel₀ (mul_pos two_pos Real.pi_pos).ne', one_mul]
    linarith
  exact (pow_le_pow_iff_left₀ (mul_nonneg (embeddingConst_nonneg _ _) (Real.sqrt_nonneg _))
    (by norm_num) two_ne_zero).1 hsq

private lemma unitReal_ne_zero {d : ℕ} (L : Fin d → ℝ) (s : ℝ) : unitReal L s ≠ 0 := fun h0 ↦ by
  have hc := congrArg (fun z : realSubmodule L s ↦ z.1.coeff 0) h0; simp at hc

private lemma smul_unitReal_ne_zero {d : ℕ} (L : Fin d → ℝ) (s : ℝ) {c : ℝ} (hc : c ≠ 0) :
    c • unitReal L s ≠ 0 := fun h0 ↦ unitReal_ne_zero L s (smul_eq_zero.1 h0 |>.resolve_left hc)

private lemma inclusionReal_smul_unitReal {d : ℕ} (L : Fin d → ℝ) {r s : ℝ} (hrs : r ≤ s)
    (c : ℝ) : inclusionReal L hrs (c • unitReal L s) = c • unitReal L r := by
  apply Subtype.ext; ext k; simp [coe_inclusionReal, inclusion_coeff, real_smul_coeff]

private lemma heatSemigroupReal_unitReal {d : ℕ} (L : Fin d → ℝ) (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    heatSemigroupReal L s δ (unitReal L s) = Real.exp (-δ) • unitReal L s := by
  apply Subtype.ext; ext k
  rw [coe_heatSemigroupReal, heatSemigroup_coeff hδ, Submodule.coe_smul_of_tower, real_smul_coeff,
    unitReal_coeff]
  split_ifs with hk <;> [subst hk; skip] <;> simp

private lemma realEval_smul_eq {d : ℕ} (a b : Fin d → ℝ) {s : ℝ} (c : ℝ)
    (u : realSubmodule (fun j ↦ b j - a j) s) (x : Fin d → ℝ) :
    realEval a b (c • u) x = c * realEval a b u x := by
  have he : eval a b ((c • u : realSubmodule _ s) : PeriodicBoxSobolev _ s) x =
      (c : ℂ) * eval a b u.1 x := by
    rw [Submodule.coe_smul_of_tower, ← Complex.coe_smul, eval_smul]
  rw [realEval_def, he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, MulZeroClass.zero_mul,
    sub_zero, ← realEval_def]

private lemma realComposeReal_smul_unitReal {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ j, a j < b j)
    {s : ℝ} (hs : (d : ℝ) / 2 < s) (F : ℝ → ℝ) (hFc : Continuous F) (c : ℝ) :
    realComposeReal a b hab hs F hFc (c • unitReal (fun j ↦ b j - a j) s) =
      F c • unitReal (fun j ↦ b j - a j) 0 := by
  let L := fun j ↦ b j - a j; apply Subtype.ext; apply (toL2 a b hab).injective; apply Lp.ext
  have hsmul : (toL2 a b hab ((F c • unitReal L 0 : realSubmodule L 0) :
      PeriodicBoxSobolev L 0) : (Fin d → ℝ) → ℂ) =ᵐ[volume.restrict (boxDomain a b)]
      fun x ↦ (F c : ℂ) * toL2 a b hab (single L 0 0 1) x := by
    rw [Submodule.coe_smul_of_tower, ← Complex.coe_smul, map_smul, coe_unitReal]
    exact Lp.coeFn_smul (F c : ℂ) (toL2 a b hab (single L 0 0 1))
  filter_upwards [toL2_realCompose_ae_eq a b hab hs F hFc (c • unitReal L s).1,
    hsmul, toL2_single a b hab (0 : Fin d → ℤ) (1 : ℂ)] with x hx1 hx2 hx3
  rw [coe_realComposeReal, hx1, ← realEval_def a b (c • unitReal L s) x,
    realEval_smul_eq a b c (unitReal L s) x, realEval_unitReal, mul_one, hx2, hx3,
    boxChar_zero, mul_one, mul_one]

private lemma isForwardHeatMild_smul_unitReal {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ j, a j < b j)
    {s : ℝ} (hs : (d : ℝ) / 2 < s) (F : ℝ → ℝ) (hFc : Continuous F) {t₀ T : ℝ}
    {c : ℝ → ℝ} (hc_cont : ContinuousOn c (Icc t₀ T))
    (hc_duh : ∀ t₁ t₂ : ℝ, t₁ ∈ Icc t₀ T → t₂ ∈ Icc t₀ T → t₁ ≤ t₂ →
      c t₂ = Real.exp (-(t₂ - t₁)) * c t₁ + ∫ τ in t₁..t₂, Real.exp (-(t₂ - τ)) * F (c τ)) :
    IsForwardHeatMild a b hab hs F hFc t₀ T (fun τ ↦ c τ • unitReal (fun j ↦ b j - a j) s) := by
  let L := fun j ↦ b j - a j; rw [isForwardHeatMild_def]
  refine ⟨hc_cont.smul continuousOn_const, fun t₁ t₂ ht₁ ht₂ ht₁₂ ↦ ?_⟩
  rw [inclusionReal_smul_unitReal, inclusionReal_smul_unitReal, map_smul,
    heatSemigroupReal_unitReal L 0 (sub_nonneg.2 ht₁₂), smul_smul, mul_comm (c t₁)]
  have hcongr : (∫ τ in t₁..t₂, heatSemigroupReal L 0 (t₂ - τ)
      (realComposeReal a b hab hs F hFc (c τ • unitReal L s))) =
      ∫ τ in t₁..t₂, (Real.exp (-(t₂ - τ)) * F (c τ)) • unitReal L 0 :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le ht₁₂] at hτ
      rw [realComposeReal_smul_unitReal, map_smul,
        heatSemigroupReal_unitReal L 0 (sub_nonneg.2 hτ.2), smul_smul, mul_comm (F (c τ))]
  rw [hcongr, intervalIntegral.integral_smul_const, ← add_smul, ← hc_duh t₁ t₂ ht₁ ht₂ ht₁₂]

private lemma memGevrey_and_gevreyNorm_smul_unitReal {d : ℕ} (L : Fin d → ℝ) (s σ c : ℝ) :
    MemGevrey L s σ 1 (c • unitReal L s).1 ∧
      gevreyNorm L s σ 1 (c • unitReal L s).1 = |c| * Real.sqrt (boxVol L) * Real.exp σ := by
  have hmem_unit : MemGevrey L s σ 1 (unitReal L s).1 := by
    rw [memGevrey_def]; refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    rw [Finset.mem_singleton] at hk; simp [hk]
  have hnorm_unit : gevreyNorm L s σ 1 (unitReal L s).1 =
      Real.sqrt (boxVol L) * Real.exp σ := by
    rw [gevreyNorm_def, gevreyNormSq_def, tsum_eq_single (0 : Fin d → ℤ)]
    · simp only [unitReal_coeff, ↓reduceIte, norm_one, one_pow, mul_one, gevreyWeight_def,
        sobolevWeight_zero_right, freqSq_zero, add_zero, Real.one_rpow, one_mul]
      rw [Real.sqrt_mul (boxVol_pos L).le, Real.sqrt_sq (Real.exp_pos σ).le]
    · intro k hk; simp [hk]
  rw [Submodule.coe_smul_of_tower, ← Complex.coe_smul]
  refine ⟨memGevrey_smul (c : ℂ) hmem_unit, ?_⟩
  rw [gevreyNorm_smul, Complex.norm_real, Real.norm_eq_abs, hnorm_unit, _root_.mul_assoc]

private lemma smul_unitReal_twoPi_norm_and_gev_le {T τ c : ℝ} (hc_abs : |c| ≤ 1) (hτT : τ ≤ T) :
    let L : Fin 1 → ℝ := fun j ↦ (![2 * Real.pi] : Fin 1 → ℝ) j - (![0] : Fin 1 → ℝ) j
    ‖c • unitReal L 1‖ ≤ Real.sqrt (2 * Real.pi) ∧
      MemGevrey L 1 τ 1 (c • unitReal L 1).1 ∧
      gevreyNorm L 1 τ 1 (c • unitReal L 1).1 ≤ Real.sqrt (2 * Real.pi) * Real.exp T := by
  intro L; obtain ⟨hm, hn⟩ := memGevrey_and_gevreyNorm_smul_unitReal L 1 τ c
  refine ⟨?_, hm, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, norm_unitReal, boxVol_twoPi_sub]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) hc_abs
  · rw [hn, boxVol_twoPi_sub]
    exact mul_le_mul (mul_le_of_le_one_left (Real.sqrt_nonneg _) hc_abs)
      (Real.exp_le_exp.2 hτT) (Real.exp_pos _).le (Real.sqrt_nonneg _)

private lemma log_rpow_quarter_bound {T K ε t : ℝ} (hK : 0 < K)
    (hε : ε ∈ Ioo 0 (Real.exp (-8 * T * K))) (ht : t ∈ Ioo 0 T) :
    K ≤ (1 / (2 * (t - T))) * Real.log (ε ^ (1 / 4 : ℝ)) := by
  have hlog : Real.log ε < -8 * T * K := (Real.log_lt_iff_lt_exp hε.1).2 hε.2
  have hTt : 0 < T - t := sub_pos.2 ht.2; have h8Tt : 0 < 8 * (T - t) := by positivity
  have hprod : 8 * (T - t) * K ≤ -Real.log ε := by
    have hle : 8 * (T - t) * K ≤ 8 * T * K := mul_le_mul_of_nonneg_right (by linarith [ht.1]) hK.le
    linarith
  refine ((le_div_iff₀' h8Tt).2 hprod).trans_eq ?_
  rw [show 2 * (t - T) = -(2 * (T - t)) by ring, Real.log_rpow hε.1]
  field_simp [hTt.ne']; ring

private lemma quarter_ten_lip_hyp {ε : ℝ} (hε : ε ∈ Ioo 0 (Real.exp (-40))) {t : ℝ}
    (ht : t ∈ Ioo 0 1) :
    let L : Fin 1 → ℝ := fun j ↦ (![2 * Real.pi] : Fin 1 → ℝ) j - (![0] : Fin 1 → ℝ) j
    (0 : ℝ) < 10 ∧ (2 : ℝ) ^ 2 ≤ (1 / (2 * (t - 1))) * Real.log (ε ^ (1 / 4 : ℝ)) ∧
      embeddingConst L 1 * Real.sqrt (2 * Real.pi) ≤ 10 :=
  ⟨by norm_num,
    by rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
       exact log_rpow_quarter_bound (by norm_num : (0 : ℝ) < 4)
         ⟨hε.1, hε.2.trans_le (Real.exp_le_exp.2 (by norm_num))⟩ ht,
    embeddingConst_twoPi_mul_sqrt_le.trans (by norm_num)⟩

private lemma add_noise_unitReal_twoPi (y : realSubmodule
    (fun j : Fin 1 ↦ (![2 * Real.pi] : Fin 1 → ℝ) j - (![0] : Fin 1 → ℝ) j) 0)
    {ε : ℝ} (hε : 0 < ε) :
    let L : Fin 1 → ℝ := fun j ↦ (![2 * Real.pi] : Fin 1 → ℝ) j - (![0] : Fin 1 → ℝ) j
    let gTε := y + (ε / (2 * Real.sqrt (2 * Real.pi))) • unitReal L 0
    gTε ≠ y ∧ ‖y - gTε‖ ≤ ε := by
  intro L gTε
  have hδ : 0 < ε / (2 * Real.sqrt (2 * Real.pi)) := div_pos hε (by positivity)
  refine ⟨fun heq ↦ smul_unitReal_ne_zero L 0 hδ.ne' (add_eq_left.1 heq), ?_⟩
  dsimp only [gTε]
  rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hδ.le, norm_unitReal,
    boxVol_twoPi_sub, div_mul_eq_mul_div,
    mul_div_mul_right _ _ (Real.sqrt_pos.2 (by positivity)).ne']
  linarith

end ConstantModeHelpers

/-! ### 3. Disproof of the Unrepaired Combined Error Bound (`prob4.tex:1036-1042`) -/

section ErratumDisproof

open PeriodicBox hiding mul mul_zero zero_mul mul_comm mul_assoc mul_add add_mul mul_sub sub_mul
  smul_mul mul_smul

private lemma erratum_fixed_point_and_gap :
    let a : Fin 1 → ℝ := ![0]; let b : Fin 1 → ℝ := ![2 * Real.pi]
    let L : Fin 1 → ℝ := fun j ↦ b j - a j
    let hab : ∀ j, a j < b j := Fin.forall_fin_one.2 (by dsimp [a, b]; positivity)
    let hs : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ) := by norm_num
    let F : ℝ → ℝ := fun w ↦ 2 * w; let hFc : Continuous F := continuous_const.mul continuous_id
    ∃ u_bar_ex : realSubmodule L 1,
      0 < ‖u_bar_ex - Real.exp (1 / 2 - 1) • unitReal L 1‖ ∧
      ∀ C_cut : ℝ, 1 ≤ C_cut →
        u_bar_ex = backwardHeatCutLiftReal L 0 1 (1 - 1 / 2) C_cut (unitReal L 0) -
          backwardDuhamelOp L 1 (1 / 2) 1 C_cut
            (realComposeReal a b hab hs (cutoffNonlinear F 10)
              (continuous_cutoffNonlinear hFc 10) u_bar_ex) := by
  intro a b L hab hs F hFc
  let e_half : ℝ := Real.exp (1 / 2)
  have he_gt1 : 1 < e_half := Real.one_lt_exp_iff.2 (by norm_num)
  have he_pos : 0 < e_half := zero_lt_one.trans he_gt1
  have hden_pos : 0 < 2 * e_half - 1 := by linarith
  let c_bar : ℝ := e_half / (2 * e_half - 1)
  have hc_bar_pos : 0 < c_bar := div_pos he_pos hden_pos
  have hc_bar_lt1 : c_bar < 1 := (div_lt_one hden_pos).2 (by linarith)
  let u_bar_ex : realSubmodule L 1 := c_bar • unitReal L 1
  refine ⟨u_bar_ex, ?_, fun C_cut hC1 ↦ ?_⟩
  · have hprod_pos : 0 < (c_bar - Real.exp (1 / 2 - 1)) * ((2 * e_half - 1) * e_half) := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.exp_neg]
      have hid : (c_bar - e_half⁻¹) * ((2 * e_half - 1) * e_half) = (e_half - 1) ^ 2 := by
        dsimp only [c_bar]
        calc
          (e_half / (2 * e_half - 1) - e_half⁻¹) * ((2 * e_half - 1) * e_half)
            = (e_half / (2 * e_half - 1) * (2 * e_half - 1)) * e_half -
                (2 * e_half - 1) * (e_half⁻¹ * e_half) := by ring
          _ = (e_half - 1) ^ 2 := by
              rw [div_mul_cancel₀ _ hden_pos.ne', inv_mul_cancel₀ he_pos.ne']; ring
      change 0 < (c_bar - e_half⁻¹) * ((2 * e_half - 1) * e_half)
      rw [hid]; exact sq_pos_of_pos (sub_pos.2 he_gt1)
    have hdiff_c : 0 < c_bar - Real.exp (1 / 2 - 1) :=
      pos_of_mul_pos_left hprod_pos (mul_pos hden_pos he_pos).le
    dsimp only [u_bar_ex]
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hdiff_c, norm_unitReal,
      boxVol_twoPi_sub]
    exact mul_pos hdiff_c (Real.sqrt_pos.2 (mul_pos two_pos Real.pi_pos))
  · have hcomp : realComposeReal a b hab hs (cutoffNonlinear F 10)
        (continuous_cutoffNonlinear hFc 10) u_bar_ex = (2 * c_bar) • unitReal L 0 := by
      dsimp only [u_bar_ex]
      rw [realComposeReal_smul_unitReal,
        cutoffNonlinear_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
    rw [hcomp]; apply Subtype.ext; ext k
    simp only [u_bar_ex, Submodule.coe_sub, Submodule.coe_smul_of_tower, sub_coeff,
      real_smul_coeff, coe_backwardHeatCutLiftReal, backwardHeatCutLift_coeff,
      backwardDuhamelOp_coeff, unitReal_coeff]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [freqSq_zero, add_zero, hC1, ↓reduceIte, mul_one,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      rw [gammaCoeff_eq_div one_ne_zero, div_one, show (1 - 1 / 2 : ℝ) * 1 = 1 / 2 by norm_num,
        ← Complex.ofReal_mul, ← Complex.ofReal_sub]
      congr 1; change c_bar = e_half - (e_half - 1) * (2 * c_bar)
      rw [eq_sub_iff_add_eq]; dsimp only [c_bar]
      calc
        e_half / (2 * e_half - 1) + (e_half - 1) * (2 * (e_half / (2 * e_half - 1)))
          = e_half / (2 * e_half - 1) * (2 * e_half - 1) := by ring
        _ = e_half := div_mul_cancel₀ _ hden_pos.ne'
    · simp [hk0]

/-- **Counterexample to the unrepaired combined error bound** (`prob4.tex:1036-1042`):
on `(0, 2π)` (`d = 1`, `s = 1`, `T = 1`, `N = 2`, `n = 1`, `t₁ = timeGrid 1 2 1 = 1 / 2`) with
`F(w) = 2 w`, `u(τ) = exp(τ - 1) • unitReal L 1`, noiseless terminal data
`gTε = inclusionReal L _ (u 1) = unitReal L 0`, `β = 1 / 4`, `ε₀ = exp(-40) < exp(-20)`
(required so `L_fn^2 ≤ (1 / (2 (t - 1))) log(ε^β)` holds uniformly across all `t ∈ (0, 1)`), and
`M_ε = 10`, all hypotheses of `thm5_repaired_rate` and `thm10_repaired` hold, yet for every
`C > 0` and every `μ_bar ∈ (0, 1)` there exist `ε ∈ (0, ε₀)` (also `< exp(-20)`) and `R₀ : ℕ` such
that for all `r ≥ R₀` (hence arbitrarily large `r`), `iterSol ... r` strictly violates
`C * (μ_bar ^ r + ε ^ (t₁ (1 - 2 β) / (1 + t₁ + 1 / 2)))`. -/
theorem cor2_erratum_disproof :
    let a : Fin 1 → ℝ := ![0]; let b : Fin 1 → ℝ := ![2 * Real.pi]
    let L : Fin 1 → ℝ := fun j ↦ b j - a j
    let hab : ∀ j, a j < b j := Fin.forall_fin_one.2 (by dsimp [a, b]; positivity)
    let hs : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ) := by norm_num
    let F : ℝ → ℝ := fun w ↦ 2 * w; let hFc : Continuous F := continuous_const.mul continuous_id
    let L_fn : ℝ → ℝ := fun _ ↦ 2
    let u : ℝ → realSubmodule L 1 := fun τ ↦ Real.exp (τ - 1) • unitReal L 1
    let gTε : realSubmodule L 0 := unitReal L 0
    let β : ℝ := 1 / 4; let ε₀ : ℝ := Real.exp (-40); let M_ε : ℝ → ℝ → ℝ := fun _ _ ↦ 10
    let M_u : ℝ := Real.sqrt (2 * Real.pi); let M_G : ℝ := Real.sqrt (2 * Real.pi) * Real.exp 1
    let t₁ : ℝ := timeGrid 1 2 1
    t₁ = 1 / 2 ∧ IsForwardHeatMild a b hab hs F hFc 0 1 u ∧
    (∀ τ ∈ Icc 0 1, ‖u τ‖ ≤ M_u) ∧
    (∀ τ ∈ Ioo 0 1, MemGevrey L 1 τ 1 (u τ).1 ∧ gevreyNorm L 1 τ 1 (u τ).1 ≤ M_G) ∧
    inclusionReal L (nonneg_of_div_two_lt hs) (u 1) = gTε ∧
    (∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Ioo 0 1,
      0 < M_ε ε t ∧ L_fn (M_ε ε t) ^ 2 ≤ (1 / (2 * (t - 1))) * Real.log (ε ^ β) ∧
      embeddingConst L 1 * M_u ≤ M_ε ε t) ∧
    (∀ ε ∈ Ioo 0 ε₀, Monotone (cutoffNonlinear F (M_ε ε t₁)) ∧
      ∀ ξ₁ ξ₂, |cutoffNonlinear F (M_ε ε t₁) ξ₁ - cutoffNonlinear F (M_ε ε t₁) ξ₂| ≤
        L_fn (M_ε ε t₁) * |ξ₁ - ξ₂|) ∧
    ∀ C > 0, ∀ μ_bar ∈ Ioo (0 : ℝ) 1, ∃ ε ∈ Ioo 0 ε₀, ε < Real.exp (-20) ∧
      ∃ R₀ : ℕ, ∀ r ≥ R₀,
        let C_cut := cutoffParamCase2 1 t₁ 1 M_G β ε
        let K := stabConst (L_fn (M_ε ε t₁)) t₁ 1 C_cut
        let hF_cut_c := continuous_cutoffNonlinear hFc (M_ε ε t₁)
        ‖iterSol a b hab hs (cutoffNonlinear F (M_ε ε t₁)) hF_cut_c t₁ 1 C_cut K gTε r - u t₁‖ >
          C * (μ_bar ^ r + ε ^ (t₁ * (1 - 2 * β) / (1 + t₁ + 1 / 2))) := by
  intro a b L hab hs F hFc L_fn u gTε β ε₀ M_ε M_u M_G t₁
  have ht₁_eq : t₁ = 1 / 2 := by dsimp only [t₁]; rw [timeGrid_def]; norm_num
  have hu_mild : IsForwardHeatMild a b hab hs F hFc 0 1 u := by
    refine isForwardHeatMild_smul_unitReal a b hab hs F hFc
      (Real.continuous_exp.comp (continuous_id.sub continuous_const)).continuousOn
      fun τ₁ τ₂ _ _ _ ↦ ?_
    have hcongr : (∫ τ in τ₁..τ₂, Real.exp (-(τ₂ - τ)) * F (Real.exp (τ - 1))) =
        (2 * Real.exp (-τ₂ - 1)) * ∫ τ in τ₁..τ₂, Real.exp (2 * τ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      dsimp only [F]
      calc Real.exp (-(τ₂ - τ)) * (2 * Real.exp (τ - 1))
          = 2 * (Real.exp (-(τ₂ - τ)) * Real.exp (τ - 1)) := by ring
        _ = 2 * (Real.exp (-τ₂ - 1) * Real.exp (2 * τ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
        _ = 2 * Real.exp (-τ₂ - 1) * Real.exp (2 * τ) := by ring
    rw [hcongr, intervalIntegral.integral_comp_mul_left (f := Real.exp) two_ne_zero,
      integral_exp, smul_eq_mul]
    have h1 : 2 * Real.exp (-τ₂ - 1) * (2⁻¹ * (Real.exp (2 * τ₂) - Real.exp (2 * τ₁))) =
        Real.exp (-τ₂ - 1) * Real.exp (2 * τ₂) - Real.exp (-τ₂ - 1) * Real.exp (2 * τ₁) := by
      ring
    rw [h1, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
      show -τ₂ - 1 + 2 * τ₂ = τ₂ - 1 by ring,
      show -τ₂ - 1 + 2 * τ₁ = -(τ₂ - τ₁) + (τ₁ - 1) by ring]
    ring
  have hexp_le1 : ∀ τ ∈ Icc (0 : ℝ) 1, |Real.exp (τ - 1)| ≤ 1 := fun τ hτ ↦ by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.2 (by linarith [hτ.2])
  have hu_bd : ∀ τ ∈ Icc 0 1, ‖u τ‖ ≤ M_u := fun τ hτ ↦
    (smul_unitReal_twoPi_norm_and_gev_le (hexp_le1 τ hτ) hτ.2).1
  have hu_gev : ∀ τ ∈ Ioo 0 1, MemGevrey L 1 τ 1 (u τ).1 ∧
      gevreyNorm L 1 τ 1 (u τ).1 ≤ M_G := fun τ hτ ↦
    (smul_unitReal_twoPi_norm_and_gev_le (hexp_le1 τ (Ioo_subset_Icc_self hτ)) hτ.2.le).2
  have hgT_eq : inclusionReal L (nonneg_of_div_two_lt hs) (u 1) = gTε := by
    dsimp only [u, gTε]; rw [sub_self, Real.exp_zero, inclusionReal_smul_unitReal, one_smul]
  have hM_hyp : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Ioo 0 1,
      0 < M_ε ε t ∧ L_fn (M_ε ε t) ^ 2 ≤ (1 / (2 * (t - 1))) * Real.log (ε ^ β) ∧
      embeddingConst L 1 * M_u ≤ M_ε ε t := fun _ hε _ ht ↦ quarter_ten_lip_hyp hε ht
  have hF_cut_props : Monotone (cutoffNonlinear F 10) ∧
      ∀ ξ₁ ξ₂, |cutoffNonlinear F 10 ξ₁ - cutoffNonlinear F 10 ξ₂| ≤ 2 * |ξ₁ - ξ₂| :=
    ⟨monotone_cutoffNonlinear (by norm_num) (fun x _ y _ hxy ↦ by dsimp only [F]; linarith),
      abs_cutoffNonlinear_sub_le (by norm_num) (by norm_num)
        (fun ξ₁ ξ₂ _ _ ↦ by dsimp only [F]; rw [← _root_.mul_sub, abs_mul]; norm_num)⟩
  refine ⟨ht₁_eq, hu_mild, hu_bd, hu_gev, hgT_eq, hM_hyp,
    fun _ _ ↦ hF_cut_props, fun C hC_pos μ_bar hμ_bar ↦ ?_⟩
  obtain ⟨u_bar_ex, hΔ₀_pos', hfix_ex⟩ := erratum_fixed_point_and_gap
  let Δ₀ : ℝ := ‖u_bar_ex - u t₁‖
  have hΔ₀_pos : 0 < Δ₀ := by dsimp only [Δ₀, u]; rwa [ht₁_eq]
  let q : ℝ := min (1 / 2) (Δ₀ / (4 * C))
  have hq_pos : 0 < q := lt_min (by norm_num) (div_pos hΔ₀_pos (by positivity))
  let ε : ℝ := min (ε₀ / 2) (q ^ (8 : ℕ))
  have hε_pos : 0 < ε := lt_min (half_pos (Real.exp_pos _)) (pow_pos hq_pos 8)
  have hε_lt_ε₀ : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self (Real.exp_pos _))
  have hε_rate : C * ε ^ (t₁ * (1 - 2 * β) / (1 + t₁ + 1 / 2)) ≤ Δ₀ / 4 := by
    rw [show t₁ * (1 - 2 * β) / (1 + t₁ + 1 / 2) = 1 / 8 by rw [ht₁_eq]; dsimp only [β]; norm_num]
    have hpow_le : ε ^ (1 / 8 : ℝ) ≤ q :=
      (Real.rpow_le_rpow hε_pos.le (min_le_right _ _) (by norm_num)).trans_eq
        (by rw [← Real.rpow_natCast q 8, ← Real.rpow_mul hq_pos.le]; norm_num)
    exact (mul_le_mul_of_nonneg_left (hpow_le.trans (min_le_right _ _)) hC_pos.le).trans_eq
      (by field_simp [hC_pos.ne'])
  let C_cut : ℝ := cutoffParamCase2 1 t₁ 1 M_G β ε
  have hC1 : 1 ≤ C_cut := one_le_cutoffParamCase2 1 t₁ 1 M_G β ε
  let K : ℝ := stabConst 2 t₁ 1 C_cut
  have ht₁_0 : 0 ≤ t₁ := by rw [ht₁_eq]; norm_num
  have ht₁_1 : t₁ < 1 := by rw [ht₁_eq]; norm_num
  obtain ⟨u_bar, _, huniq, ⟨C_geom, _, hgeom⟩, _⟩ :=
    thm10_repaired a b hab hs (cutoffNonlinear F 10) (continuous_cutoffNonlinear hFc 10)
      hF_cut_props.1 (by norm_num : (0 : ℝ) ≤ 2) hF_cut_props.2 ht₁_0 ht₁_1 hC1 gTε
  have hubar_eq : u_bar = u_bar_ex :=
    (huniq u_bar_ex (by simpa only [← ht₁_eq] using hfix_ex C_cut hC1)).symm
  have hμK : K / (K + 1) ∈ Ioo (0 : ℝ) 1 :=
    ratio_mem_Ioo_of_pos (stabConst_pos 2 t₁ zero_lt_one (zero_lt_one.trans_le hC1))
  have htend1 : Tendsto (fun r : ℕ ↦ C_geom * (K / (K + 1)) ^ r) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hμK.1.le hμK.2).const_mul C_geom
  have htend2 : Tendsto (fun r : ℕ ↦ C * μ_bar ^ r) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hμ_bar.1.le hμ_bar.2).const_mul C
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1
    ((htend1.eventually (gt_mem_nhds (by positivity : 0 < Δ₀ / 3))).and
      (htend2.eventually (gt_mem_nhds (by positivity : 0 < Δ₀ / 3))))
  refine ⟨ε, ⟨hε_pos, hε_lt_ε₀⟩, hε_lt_ε₀.trans (Real.exp_lt_exp.2 (by norm_num)),
    R₀, fun r hr ↦ ?_⟩
  have hlt1 : C_geom * (K / (K + 1)) ^ r < Δ₀ / 3 := (hR₀ r hr).1
  have hlt2 : C * μ_bar ^ r < Δ₀ / 3 := (hR₀ r hr).2
  let it_r := iterSol a b hab hs (cutoffNonlinear F 10) (continuous_cutoffNonlinear hFc 10)
    t₁ 1 C_cut K gTε r
  have hit_close : ‖it_r - u_bar_ex‖ < Δ₀ / 3 := by
    rw [← hubar_eq]; exact (hgeom r).trans_lt hlt1
  have htri : Δ₀ ≤ ‖it_r - u_bar_ex‖ + ‖it_r - u t₁‖ := by
    dsimp only [Δ₀]; rw [norm_sub_rev it_r u_bar_ex]
    exact norm_sub_le_norm_sub_add_norm_sub u_bar_ex it_r (u t₁)
  change C * (μ_bar ^ r + ε ^ (t₁ * (1 - 2 * β) / (1 + t₁ + 1 / 2))) < ‖it_r - u t₁‖
  rw [mul_add]; linarith

end ErratumDisproof

/-! ### 4. Concrete Joint Intended-Domain Non-Vacuity Witnesses -/

section JointWitnesses

open PeriodicBox hiding mul mul_zero zero_mul mul_comm mul_assoc mul_add add_mul mul_sub sub_mul
  smul_mul mul_smul

/-- **Joint Case 1 intended-domain witness on `(0, 2π)` (`d = 1`, `s = 1 > 1 / 2`)**:
using `PeriodicBox.cosineForwardHeatWitness` (`u(t) = exp(-2 t) • realCosineMode 1`, nonzero and
non-constant in both space and time, `F = 0`), simultaneously verifies all hypotheses and
nontrivial conclusions (`u t ≠ 0`, `gTε ≠ inclusionReal _ _ (u 1)`) of `thm3_linear_vsc`,
`thm3_repaired_rate`, `cor1_repaired`, and `thm4_repaired`. -/
theorem section2_case1_joint_witness :
    let a : Fin 1 → ℝ := ![0]; let b : Fin 1 → ℝ := ![2 * Real.pi]
    let L : Fin 1 → ℝ := fun j ↦ b j - a j
    let hab : ∀ j, a j < b j := Fin.forall_fin_one.2 (by dsimp [a, b]; positivity)
    let hs : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ) := by norm_num
    let hs0 := nonneg_of_div_two_lt hs; let F : ℝ → ℝ := fun _ ↦ 0
    ∃ (u : ℝ → realSubmodule L 1) (M_G M₁ : ℝ),
      0 < M_G ∧ 0 < M₁ ∧ (∀ t : ℝ, u t ≠ 0) ∧ u 0 ≠ u 1 ∧
      (∃ x₁ ∈ boxDomain a b, ∃ x₂ ∈ boxDomain a b,
        realEval a b (u 0) x₁ ≠ realEval a b (u 0) x₂) ∧
      IsForwardHeatMild a b hab hs F continuous_const 0 1 u ∧
      (∀ τ ∈ Ioo 0 1, MemGevrey L 1 τ 1 (u τ).1 ∧ gevreyNorm L 1 τ 1 (u τ).1 ≤ M_G) ∧
      (∀ t ∈ Ioo 0 1, ‖u t - u 0‖ ≤ M₁ * t) ∧
      (let ψ := linearVscIndexFn L 1 (1 / 2) 1 (u (1 / 2))
       InnerProductSpace.IsVariationalSourceCond
          (forwardHeatMap a b hs0 (1 / 2) 1) Set.univ (u (1 / 2)) ψ ∧
        InnerProductSpace.IsConcaveIndexFunction ψ ∧
        ∀ Δ > 0, ∃ C > 0, ∀ δ ∈ Icc 0 Δ,
          ψ δ ≤ C * δ ^ ((1 / 2 : ℝ) / (1 + 1 / 2 + 1 / 2))) ∧
      (∃ C₃ > 0, ∃ C₁ > 0, ∃ C₄ > 0, ∀ ε ∈ Ioo (0 : ℝ) 1,
        ∃ gTε : realSubmodule L 0,
          gTε ≠ inclusionReal L hs0 (u 1) ∧ ‖inclusionReal L hs0 (u 1) - gTε‖ ≤ ε ∧
          (∃ uε : ℝ → realSubmodule L 1,
            IsBackwardHeatCutMild a b hab hs F continuous_const (1 / 2) 1
              (cutoffParamCase1 1 (1 / 2) 1 M_G 0 ε) gTε uε ∧
            ‖uε (1 / 2) - u (1 / 2)‖ ≤ C₃ * ε ^ ((1 / 2 : ℝ) / (1 + 1 / 2 + 1 / 2))) ∧
          (∃ u₁ u₂ : ℝ → realSubmodule L 1,
            IsBackwardHeatCutMild a b hab hs F continuous_const (1 / 2) 1
              (cutoffParamCase1 1 (1 / 2) 1 M_G 0 ε) (inclusionReal L hs0 (u 1)) u₁ ∧
            IsBackwardHeatCutMild a b hab hs F continuous_const (1 / 2) 1
              (cutoffParamCase1 1 (1 / 2) 1 M_G 0 ε) gTε u₂ ∧
            ‖u₁ (1 / 2) - u₂ (1 / 2)‖ ≤
              ‖inclusionReal L hs0 (u 1) - gTε‖ ^ ((1 / 2 : ℝ) / (1 + 1 / 2 + 1 / 2)) * C₁) ∧
          (∃ t_ε ∈ Ioo (0 : ℝ) 1, ∃ uε₀ : ℝ → realSubmodule L 1,
            IsBackwardHeatCutMild a b hab hs F continuous_const t_ε 1
              (cutoffParamCase1 1 t_ε 1 M_G 0 ε) gTε uε₀ ∧
            ‖uε₀ t_ε - u 0‖ ≤ C₄ * (1 + 1 / 2) /
              (Real.sqrt ((1 + 1 / 2 + 1) ^ 2 + 4 * (1 + 1 / 2) * Real.log ε⁻¹) +
                1 + 1 / 2 - 1))) := by
  intro a b L hab hs hs0 F
  obtain ⟨u, hu_prop, hu_mild, hu_gev_cos⟩ := cosineForwardHeatWitness hs (T := 1)
  let M_G : ℝ := 2 * Real.sqrt Real.pi * (2 : ℝ) ^ ((1 : ℝ) / 2)
  have hMG_pos : 0 < M_G := by positivity
  have hu_smul : ∀ t : ℝ, u t = Real.exp (-2 * t) • u 0 := fun t ↦ by
    apply Subtype.ext; ext k
    rw [Submodule.coe_smul_of_tower, real_smul_coeff, congrFun (hu_prop t).2 k,
      congrFun (hu_prop 0).2 k, real_smul_coeff, real_smul_coeff, mul_zero, Real.exp_zero,
      Complex.ofReal_one, one_mul]
  let M₁ : ℝ := 2 * ‖u 0‖
  have hM₁_pos : 0 < M₁ := mul_pos two_pos (norm_pos_iff.2 (hu_prop 0).1)
  have hne_1 : (fun _ : Fin 1 ↦ (1 : ℤ)) ≠ (fun _ : Fin 1 ↦ (-1 : ℤ)) := by
    intro heq; have h := congrFun heq 0; norm_num at h
  have hu_time_ne : u 0 ≠ u 1 := fun h01 ↦ by
    have hc := congrArg (fun z : realSubmodule L 1 ↦ z.1.coeff (fun _ ↦ 1)) h01
    rw [congrFun (hu_prop 0).2 (fun _ ↦ 1), congrFun (hu_prop 1).2 (fun _ ↦ 1)] at hc
    simp only [real_smul_coeff, realCosineMode_def, add_coeff, single_coeff, hne_1, ↓reduceIte,
      add_zero, mul_one, mul_zero, Real.exp_zero, Complex.ofReal_inj] at hc
    linarith [Real.exp_lt_one_iff.2 (by norm_num : (-2 : ℝ) < 0)]
  have hu_space_nc : ∃ x₁ ∈ boxDomain a b, ∃ x₂ ∈ boxDomain a b,
      realEval a b (u 0) x₁ ≠ realEval a b (u 0) x₂ := by
    have heval_formula : ∀ x : Fin 1 → ℝ, realEval a b (u 0) x = 2 * Real.cos (x 0) := fun x ↦ by
      rw [realEval_def, ← (hasSum_eval a b hs (u 0).1 x).tsum_eq,
        tsum_eq_sum (s := {fun _ ↦ 1, fun _ ↦ -1}) fun k hk ↦ ?_]
      · rw [Finset.sum_pair hne_1, congrFun (hu_prop 0).2 (fun _ ↦ 1),
          congrFun (hu_prop 0).2 (fun _ ↦ -1)]
        simp only [real_smul_coeff, mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul,
          realCosineMode_def, add_coeff, single_coeff, hne_1, hne_1.symm, ↓reduceIte, add_zero,
          zero_add]
        have hchar : ∀ m : ℤ, (boxChar a b (fun _ ↦ m) x).re = Real.cos ((m : ℝ) * x 0) :=
          fun m ↦ by
            rw [boxChar_def, Fin.sum_univ_one]
            have hf : freq L (fun _ ↦ m) 0 = (m : ℝ) := by
              dsimp only [L]; rw [twoPi_L_eq, freq_of_pos (mul_pos two_pos Real.pi_pos)]
              simp only [Matrix.cons_val_zero]
              exact mul_div_cancel_left₀ _ (mul_pos two_pos Real.pi_pos).ne'
            have ha0 : a 0 = 0 := rfl
            rw [hf, ha0, sub_zero, Complex.ofReal_mul,
              show Complex.I * ((m : ℝ) * (x 0 : ℂ)) = (((m : ℝ) * x 0 : ℝ) : ℂ) * Complex.I by
                push_cast; ring, Complex.exp_ofReal_mul_I_re]
        rw [Complex.add_re, hchar 1, hchar (-1)]
        simp only [Int.cast_one, Int.cast_neg, one_mul, neg_mul, Real.cos_neg]; ring
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [congrFun (hu_prop 0).2 k, real_smul_coeff, realCosineMode_def]; simp [hk.1, hk.2]
    refine ⟨![Real.pi / 2], ?_, ![Real.pi], ?_, ?_⟩
    · rw [mem_boxDomain]; refine Fin.forall_fin_one.2 ?_
      dsimp only [a, b]; simp only [Matrix.cons_val_zero]
      exact ⟨half_pos Real.pi_pos, by linarith [Real.pi_pos]⟩
    · rw [mem_boxDomain]; refine Fin.forall_fin_one.2 ?_
      dsimp only [a, b]; simp only [Matrix.cons_val_zero]
      exact ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
    · rw [heval_formula, heval_formula]
      simp only [Matrix.cons_val_zero, Real.cos_pi_div_two, Real.cos_pi]; norm_num
  have hu_gev : ∀ τ ∈ Ioo 0 1, MemGevrey L 1 τ 1 (u τ).1 ∧
      gevreyNorm L 1 τ 1 (u τ).1 ≤ M_G := fun τ hτ ↦ by
    obtain ⟨hm_cos, hn_cos⟩ := hu_gev_cos τ hτ.1.le
    have hL_eq : L = ![2 * Real.pi] := twoPi_L_eq
    refine ⟨by rw [memGevrey_def]; rw [memGevrey_def] at hm_cos
               simpa only [(hu_prop τ).2, hL_eq] using hm_cos, ?_⟩
    rw [gevreyNorm_def, gevreyNormSq_def]; rw [gevreyNorm_def, gevreyNormSq_def] at hn_cos
    exact (by simpa only [(hu_prop τ).2, hL_eq] using hn_cos : _ = M_G).le
  have hu_lip0 : ∀ t ∈ Ioo 0 1, ‖u t - u 0‖ ≤ M₁ * t := fun t ht ↦ by
    rw [show u t - u 0 = (Real.exp (-2 * t) - 1) • u 0 by rw [hu_smul t, sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs]
    have hexp_lb := Real.add_one_le_exp (-2 * t)
    have hexp_ub : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht.1])
    have habs : |Real.exp (-2 * t) - 1| ≤ 2 * t := abs_le.2 ⟨by linarith, by linarith⟩
    exact (mul_le_mul_of_nonneg_right habs (norm_nonneg _)).trans_eq (by dsimp only [M₁]; ring)
  have hvsc := thm3_linear_vsc hab hs zero_lt_one (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1) hu_mild
  have hF_lip : ∀ ξ₁ ξ₂ : ℝ, |F ξ₁ - F ξ₂| ≤ 0 * |ξ₁ - ξ₂| := fun _ _ ↦ by simp [F]
  obtain ⟨C₃, hC₃, hrate₃⟩ := thm3_repaired_rate hab hs zero_lt_one continuous_const le_rfl
    hF_lip hu_mild hu_gev
  obtain ⟨_, C₁, hC₁, hrate₁⟩ := cor1_repaired hab hs (T := 1) continuous_const le_rfl hF_lip M_G
  obtain ⟨C₄, hC₄, hrate₄⟩ := thm4_repaired hab hs zero_lt_one continuous_const le_rfl
    hF_lip hu_mild hu_gev hu_lip0
  refine ⟨u, M_G, M₁, hMG_pos, hM₁_pos, fun t ↦ (hu_prop t).1, hu_time_ne, hu_space_nc,
    hu_mild, hu_gev, hu_lip0, hvsc, C₃, hC₃, C₁, hC₁, C₄, hC₄, fun ε hε ↦ ?_⟩
  let gTε := inclusionReal L hs0 (u 1) + (ε / (2 * Real.sqrt (2 * Real.pi))) • unitReal L 0
  obtain ⟨hgT_ne, hgT_dist⟩ := add_noise_unitReal_twoPi (inclusionReal L hs0 (u 1)) hε.1
  obtain ⟨uε, huε, _⟩ := exists_unique_backwardHeatCut_mild hab hs F continuous_const le_rfl
    hF_lip (by norm_num : (1 / 2 : ℝ) ≤ 1) (cutoffParamCase1 1 (1 / 2) 1 M_G 0 ε) gTε
  obtain ⟨u₁, hu₁, _⟩ := exists_unique_backwardHeatCut_mild hab hs F continuous_const le_rfl
    hF_lip (by norm_num : (1 / 2 : ℝ) ≤ 1) (cutoffParamCase1 1 (1 / 2) 1 M_G 0 ε)
    (inclusionReal L hs0 (u 1))
  obtain ⟨t_ε, ht_ε, hbd₄⟩ := hrate₄ ε hε
  obtain ⟨uε₀, huε₀, _⟩ := exists_unique_backwardHeatCut_mild hab hs F continuous_const le_rfl
    hF_lip ht_ε.2.le (cutoffParamCase1 1 t_ε 1 M_G 0 ε) gTε
  exact ⟨gTε, hgT_ne, hgT_dist,
    ⟨uε, huε, hrate₃ ε hε (1 / 2) (by norm_num) gTε hgT_dist uε huε⟩,
    ⟨u₁, uε, hu₁, huε,
      hrate₁ ε hε (1 / 2) (by norm_num) (inclusionReal L hs0 (u 1)) gTε hgT_dist u₁ uε hu₁ huε⟩,
    ⟨t_ε, ht_ε, uε₀, huε₀, hbd₄ gTε hgT_dist uε₀ huε₀⟩⟩

/-- **Joint Sections 2–3 nonlinear intended-domain witness on `(0, 2π)` (`d = 1`, `s = 1`)**:
for strictly nonlinear monotone `F(w) = michaelisMenten 2 1 (max w 0)` (`F 0 = 0`, `F 1 = 1`,
`F 2 = 4 / 3`) and steady nonzero solution `u(τ) = unitReal L 1 ≠ 0` on `[0, 1]`, simultaneously
verifies all hypotheses and conclusions of `thm3_repaired_rate`, `cor1_repaired`, `thm4_repaired`,
`thm5_repaired_rate`, `thm7_repaired`, `thm9_repaired`, `thm10_repaired`, and `cor2_repaired`. -/
theorem section2_3_nonlinear_joint_witness :
    let a : Fin 1 → ℝ := ![0]; let b : Fin 1 → ℝ := ![2 * Real.pi]
    let L : Fin 1 → ℝ := fun j ↦ b j - a j
    let hab : ∀ j, a j < b j := Fin.forall_fin_one.2 (by dsimp [a, b]; positivity)
    let hs : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ) := by norm_num
    let hs0 := nonneg_of_div_two_lt hs
    let F : ℝ → ℝ := fun w ↦ michaelisMenten 2 1 (max w 0)
    let hFc : Continuous F := continuous_michaelisMenten_max zero_lt_one
    let L_fn : ℝ → ℝ := fun _ ↦ 2; let u : ℝ → realSubmodule L 1 := fun _ ↦ unitReal L 1
    let β : ℝ := 1 / 4; let ε₀ : ℝ := Real.exp (-40); let M_ε : ℝ → ℝ → ℝ := fun _ _ ↦ 10
    let M_u : ℝ := Real.sqrt (2 * Real.pi); let M_G : ℝ := Real.sqrt (2 * Real.pi) * Real.exp 1
    let t₁ : ℝ := timeGrid 1 2 1
    (F 0 = 0 ∧ F 1 = 1 ∧ F 2 = 4 / 3) ∧ (∀ τ : ℝ, u τ ≠ 0) ∧ Monotone F ∧
    (∀ ξ₁ ξ₂, |F ξ₁ - F ξ₂| ≤ 2 * |ξ₁ - ξ₂|) ∧ IsForwardHeatMild a b hab hs F hFc 0 1 u ∧
    (∀ τ ∈ Icc 0 1, ‖u τ‖ ≤ M_u) ∧
    (∀ τ ∈ Ioo 0 1, MemGevrey L 1 τ 1 (u τ).1 ∧ gevreyNorm L 1 τ 1 (u τ).1 ≤ M_G) ∧
    (∀ t ∈ Ioo 0 1, ‖u t - u 0‖ ≤ 0 * t) ∧
    (∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Ioo 0 1,
      0 < M_ε ε t ∧ L_fn (M_ε ε t) ^ 2 ≤ (1 / (2 * (t - 1))) * Real.log (ε ^ β) ∧
      embeddingConst L 1 * M_u ≤ M_ε ε t) ∧
    ∃ C₃ > 0, ∃ C₁ > 0, ∃ C₄ > 0, ∃ C₅ > 0, ∃ C₇ > 0, ∃ C_cor2 > 0, ∀ ε ∈ Ioo 0 ε₀,
      let gTε : realSubmodule L 0 := (1 + ε / (2 * Real.sqrt (2 * Real.pi))) • unitReal L 0
      let C_cut2 := cutoffParamCase2 1 t₁ 1 M_G β ε; let K := stabConst 2 t₁ 1 C_cut2
      let F_cut := cutoffNonlinear F (M_ε ε t₁)
      let hF_cut_c := continuous_cutoffNonlinear hFc (M_ε ε t₁)
      gTε ≠ inclusionReal L hs0 (u 1) ∧ ‖inclusionReal L hs0 (u 1) - gTε‖ ≤ ε ∧
      (∃ M_bd, ∀ r : ℕ, ‖iterSol a b hab hs F_cut hF_cut_c t₁ 1 C_cut2 K gTε r‖ ≤ M_bd) ∧
      (∃ uε₁ : ℝ → realSubmodule L 1,
        IsBackwardHeatCutMild a b hab hs F hFc t₁ 1 (cutoffParamCase1 1 t₁ 1 M_G 2 ε) gTε uε₁ ∧
        ‖uε₁ t₁ - u t₁‖ ≤ C₃ * ε ^ (t₁ / (1 + t₁ + 1 / 2))) ∧
      (∃ u₁ u₂ : ℝ → realSubmodule L 1,
        IsBackwardHeatCutMild a b hab hs F hFc t₁ 1
          (cutoffParamCase1 1 t₁ 1 M_G 2 ε) (inclusionReal L hs0 (u 1)) u₁ ∧
        IsBackwardHeatCutMild a b hab hs F hFc t₁ 1
          (cutoffParamCase1 1 t₁ 1 M_G 2 ε) gTε u₂ ∧
        ‖u₁ t₁ - u₂ t₁‖ ≤ ‖inclusionReal L hs0 (u 1) - gTε‖ ^ (t₁ / (1 + t₁ + 1 / 2)) * C₁) ∧
      (∃ t_ε4 ∈ Ioo (0 : ℝ) 1, ∃ uε₄ : ℝ → realSubmodule L 1,
        IsBackwardHeatCutMild a b hab hs F hFc t_ε4 1
          (cutoffParamCase1 1 t_ε4 1 M_G 2 ε) gTε uε₄ ∧
        ‖uε₄ t_ε4 - u 0‖ ≤ C₄ * (1 + 1 / 2) /
          (Real.sqrt ((1 + 1 / 2 + 1) ^ 2 + 4 * (1 + 1 / 2) * Real.log ε⁻¹) + 1 + 1 / 2 - 1)) ∧
      (∃ t_ε7 ∈ Ioo (0 : ℝ) 1, ∃ uε₇ : ℝ → realSubmodule L 1,
        IsBackwardHeatCutMild a b hab hs (cutoffNonlinear F (M_ε ε t_ε7))
          (continuous_cutoffNonlinear hFc (M_ε ε t_ε7)) t_ε7 1
          (cutoffParamCase2 1 t_ε7 1 M_G β ε) gTε uε₇ ∧
        ‖uε₇ t_ε7 - u 0‖ ≤ C₇ * (1 + 1 / 2) /
          (Real.sqrt ((1 + 1 / 2 + 1) ^ 2 +
            4 * (1 + 1 / 2) * (1 - 2 * β) * Real.log ε⁻¹) + 1 + 1 / 2 - 1)) ∧
      (∃ (uε : ℝ → realSubmodule L 1) (u_bar : realSubmodule L 1) (C_geom C_ces : ℝ),
        0 ≤ C_geom ∧ 0 ≤ C_ces ∧
        IsBackwardHeatCutMild a b hab hs F_cut hF_cut_c t₁ 1 C_cut2 gTε uε ∧
        ‖uε t₁ - u t₁‖ ≤ C₅ * ε ^ (t₁ * (1 - 2 * β) / (1 + t₁ + 1 / 2)) ∧
        (u_bar = backwardHeatCutLiftReal L 0 1 (1 - t₁) C_cut2 gTε -
          backwardDuhamelOp L 1 t₁ 1 C_cut2 (realComposeReal a b hab hs F_cut hF_cut_c u_bar)) ∧
        (∀ r : ℕ, ‖iterSol a b hab hs F_cut hF_cut_c t₁ 1 C_cut2 K gTε r - u_bar‖ ≤
          C_geom * (K / (K + 1)) ^ r) ∧
        (∀ R : ℕ, 1 ≤ R →
          ‖cesaroMean (iterSol a b hab hs F_cut hF_cut_c t₁ 1 C_cut2 K gTε) R - u_bar‖ ≤
            C_ces / (R : ℝ)) ∧
        (∀ r : ℕ, ‖iterSol a b hab hs F_cut hF_cut_c t₁ 1 C_cut2 K gTε r - u t₁‖ ≤
          C_geom * (K / (K + 1)) ^ r + ‖u_bar - uε t₁‖ +
            C_cor2 * ε ^ (t₁ * (1 - 2 * β) / (1 + t₁ + 1 / 2))) ∧
        (∀ M_osc ≥ 0, (∀ τ ∈ Icc t₁ 1, ‖uε τ - u_bar‖ ≤ M_osc) →
          ‖u_bar - uε t₁‖ ≤ C_cut2 ^ ((1 : ℝ) / 2) * gammaBar t₁ 1 C_cut2 * 2 * M_osc)) := by
  intro a b L hab hs hs0 F hFc L_fn u β ε₀ M_ε M_u M_G t₁
  have hF_vals : F 0 = 0 ∧ F 1 = 1 ∧ F 2 = 4 / 3 := by
    dsimp only [F]; simp only [michaelisMenten_def]; norm_num
  have hu_ne : ∀ τ : ℝ, u τ ≠ 0 := fun _ ↦ unitReal_ne_zero L 1
  have hF_mono : Monotone F := fun x y hxy ↦
    (rem_michaelis_menten two_pos zero_lt_one (M := max x 0 ⊔ max y 0)).2.1
      (le_max_right x 0) (le_max_right y 0) (max_le_max hxy le_rfl)
  have hF_lip : ∀ ξ₁ ξ₂, |F ξ₁ - F ξ₂| ≤ 2 * |ξ₁ - ξ₂| := fun ξ₁ ξ₂ ↦ by
    have hbd := (rem_michaelis_menten (a := 2) (b := 1) two_pos zero_lt_one
      (M := max (max ξ₁ 0) (max ξ₂ 0))).2.2 (max ξ₁ 0)
      ⟨le_max_right _ _, le_max_left _ _⟩ (max ξ₂ 0) ⟨le_max_right _ _, le_max_right _ _⟩
    rw [div_one] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs ξ₁ ξ₂ 0) zero_le_two)
  have hu_mild : IsForwardHeatMild a b hab hs F hFc 0 1 u := by
    rw [show u = fun _ : ℝ ↦ (1 : ℝ) • unitReal L 1 by ext τ; simp [u]]
    refine isForwardHeatMild_smul_unitReal a b hab hs F hFc continuousOn_const
      fun τ₁ τ₂ _ _ _ ↦ ?_
    simp only [hF_vals.2.1, mul_one]
    have hcongr : (∫ τ in τ₁..τ₂, Real.exp (-(τ₂ - τ))) = ∫ τ in τ₁..τ₂, Real.exp (τ - τ₂) :=
      intervalIntegral.integral_congr fun τ _ ↦ by congr 1; ring
    rw [hcongr, intervalIntegral.integral_comp_sub_right Real.exp τ₂, integral_exp, sub_self,
      Real.exp_zero, show τ₁ - τ₂ = -(τ₂ - τ₁) by ring]
    ring
  have hu_bd : ∀ τ ∈ Icc 0 1, ‖u τ‖ ≤ M_u := fun _ _ ↦ by
    dsimp only [u, M_u]; rw [norm_unitReal, boxVol_twoPi_sub]
  have hu_gev : ∀ τ ∈ Ioo 0 1, MemGevrey L 1 τ 1 (u τ).1 ∧
      gevreyNorm L 1 τ 1 (u τ).1 ≤ M_G := fun τ hτ ↦ by
    dsimp only [u]; rw [← one_smul ℝ (unitReal L 1)]
    exact (smul_unitReal_twoPi_norm_and_gev_le (by norm_num : |(1 : ℝ)| ≤ 1) hτ.2.le).2
  have hu_lip0 : ∀ t ∈ Ioo 0 1, ‖u t - u 0‖ ≤ 0 * t := fun _ _ ↦ by simp [u]
  have hM_hyp : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Ioo 0 1,
      0 < M_ε ε t ∧ L_fn (M_ε ε t) ^ 2 ≤ (1 / (2 * (t - 1))) * Real.log (ε ^ β) ∧
      embeddingConst L 1 * M_u ≤ M_ε ε t := fun _ hε _ ht ↦ quarter_ten_lip_hyp hε ht
  have hβ_mem : β ∈ Ioo (0 : ℝ) (1 / 2) := by dsimp only [β]; constructor <;> norm_num
  have hε₀_mem : ε₀ ∈ Ioc (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by norm_num)⟩
  have hL_nn : ∀ R ≥ 0, 0 ≤ L_fn R := fun _ _ ↦ by dsimp only [L_fn]; norm_num
  have hF_loc : ∀ R ≥ 0, ∀ ξ₁ ξ₂, |ξ₁| ≤ R → |ξ₂| ≤ R → |F ξ₁ - F ξ₂| ≤ L_fn R * |ξ₁ - ξ₂| :=
    fun _ _ ξ₁ ξ₂ _ _ ↦ hF_lip ξ₁ ξ₂
  obtain ⟨C₃, hC₃, hrate₃⟩ := thm3_repaired_rate hab hs zero_lt_one hFc zero_le_two
    hF_lip hu_mild hu_gev
  obtain ⟨_, C₁, hC₁, hrate₁⟩ := cor1_repaired hab hs (T := 1) hFc zero_le_two hF_lip M_G
  obtain ⟨C₄, hC₄, hrate₄⟩ := thm4_repaired hab hs zero_lt_one hFc zero_le_two
    hF_lip hu_mild hu_gev hu_lip0
  obtain ⟨C₅, hC₅, hrate₅⟩ := thm5_repaired_rate hab hs zero_lt_one hFc hL_nn hF_loc hβ_mem
    hε₀_mem (fun ε hε t ht ↦ (hM_hyp ε hε t ht).1) (fun ε hε t ht ↦ (hM_hyp ε hε t ht).2.1)
    (fun ε hε t ht ↦ (hM_hyp ε hε t ht).2.2) hu_mild hu_bd hu_gev
  obtain ⟨C₇, hC₇, hrate₇⟩ := thm7_repaired hab hs zero_lt_one hFc hL_nn hF_loc hβ_mem
    hε₀_mem (fun ε hε t ht ↦ (hM_hyp ε hε t ht).1) (fun ε hε t ht ↦ (hM_hyp ε hε t ht).2.1)
    (fun ε hε t ht ↦ (hM_hyp ε hε t ht).2.2) hu_mild hu_bd hu_gev hu_lip0
  obtain ⟨C_cor2, hC_cor2, hrate_cor2⟩ := cor2_repaired hab hs zero_lt_one (N := 2) le_rfl hFc
    hL_nn hF_loc (fun R _ ↦ hF_mono.monotoneOn _) hβ_mem hε₀_mem
    (fun ε hε t ht ↦ (hM_hyp ε hε t ht).1) (fun ε hε t ht ↦ (hM_hyp ε hε t ht).2.1)
    (fun ε hε t ht ↦ (hM_hyp ε hε t ht).2.2) hu_mild hu_bd hu_gev
  refine ⟨hF_vals, hu_ne, hF_mono, hF_lip, hu_mild, hu_bd, hu_gev, hu_lip0, hM_hyp,
    C₃, hC₃, C₁, hC₁, C₄, hC₄, C₅, hC₅, C₇, hC₇, C_cor2, hC_cor2, fun ε hε ↦ ?_⟩
  have hε01 : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε.1, hε.2.trans_le hε₀_mem.2⟩
  have ht₁_mem : t₁ ∈ Ioo (0 : ℝ) 1 := timeGrid_mem_Ioo zero_lt_one (N := 2) le_rfl le_rfl le_rfl
  let gTε : realSubmodule L 0 := (1 + ε / (2 * Real.sqrt (2 * Real.pi))) • unitReal L 0
  have hu1_inc : inclusionReal L hs0 (u 1) = unitReal L 0 := by
    dsimp only [u]; rw [← one_smul ℝ (unitReal L 1), inclusionReal_smul_unitReal, one_smul]
  have hgT_eq : gTε = inclusionReal L hs0 (u 1) +
      (ε / (2 * Real.sqrt (2 * Real.pi))) • unitReal L 0 := by
    rw [hu1_inc]; dsimp only [gTε]; rw [add_smul, one_smul]
  obtain ⟨hgT_ne, hgT_dist⟩ := add_noise_unitReal_twoPi (inclusionReal L hs0 (u 1)) hε.1
  rw [← hgT_eq] at hgT_ne hgT_dist
  have hF_cut_mono := monotone_cutoffNonlinear (by norm_num : (0 : ℝ) ≤ 10) (hF_mono.monotoneOn _)
  have hF_cut_lip := abs_cutoffNonlinear_sub_le (by norm_num : (0 : ℝ) ≤ 10) zero_le_two
    (fun ξ₁ ξ₂ _ _ ↦ hF_lip ξ₁ ξ₂)
  have h9 := thm9_repaired a b hab hs (cutoffNonlinear F 10) (continuous_cutoffNonlinear hFc 10)
    hF_cut_mono zero_le_two hF_cut_lip ht₁_mem.1.le ht₁_mem.2
    (one_le_cutoffParamCase2 1 t₁ 1 M_G β ε) gTε
  obtain ⟨uε₁, huε₁, _⟩ := exists_unique_backwardHeatCut_mild hab hs F hFc zero_le_two hF_lip
    ht₁_mem.2.le (cutoffParamCase1 1 t₁ 1 M_G 2 ε) gTε
  obtain ⟨u₁, hu₁, _⟩ := exists_unique_backwardHeatCut_mild hab hs F hFc zero_le_two hF_lip
    ht₁_mem.2.le (cutoffParamCase1 1 t₁ 1 M_G 2 ε) (inclusionReal L hs0 (u 1))
  obtain ⟨t_ε4, ht_ε4, hbd₄⟩ := hrate₄ ε hε01
  obtain ⟨uε₄, huε₄, _⟩ := exists_unique_backwardHeatCut_mild hab hs F hFc zero_le_two hF_lip
    ht_ε4.2.le (cutoffParamCase1 1 t_ε4 1 M_G 2 ε) gTε
  obtain ⟨t_ε7, ht_ε7, hbd₇⟩ := hrate₇ ε hε
  obtain ⟨uε₇, huε₇, _⟩ := exists_unique_backwardHeatCut_mild hab hs
    (cutoffNonlinear F (M_ε ε t_ε7)) (continuous_cutoffNonlinear hFc (M_ε ε t_ε7))
    zero_le_two hF_cut_lip ht_ε7.2.le (cutoffParamCase2 1 t_ε7 1 M_G β ε) gTε
  obtain ⟨uε, u_bar, C_geom, C_ces, hCg, hCces, huε, hfix, _, hgeom, hces, htot, hdisc, _⟩ :=
    hrate_cor2 ε hε 1 ⟨le_rfl, le_rfl⟩ gTε hgT_dist
  exact ⟨hgT_ne, hgT_dist, h9,
    ⟨uε₁, huε₁, hrate₃ ε hε01 t₁ ht₁_mem gTε hgT_dist uε₁ huε₁⟩,
    ⟨u₁, uε₁, hu₁, huε₁,
      hrate₁ ε hε01 t₁ ht₁_mem (inclusionReal L hs0 (u 1)) gTε hgT_dist u₁ uε₁ hu₁ huε₁⟩,
    ⟨t_ε4, ht_ε4, uε₄, huε₄, hbd₄ gTε hgT_dist uε₄ huε₄⟩,
    ⟨t_ε7, ht_ε7, uε₇, huε₇, hbd₇ gTε hgT_dist uε₇ huε₇⟩,
    ⟨uε, u_bar, C_geom, C_ces, hCg, hCces, huε,
      hrate₅ ε hε t₁ ht₁_mem gTε hgT_dist uε huε, hfix, hgeom, hces, htot, hdisc⟩⟩

private lemma exists_budworm_scalar_ode :
    ∃ c : ℝ → ℝ, c 0 = 1 / 2 ∧ ContinuousOn c (Icc 0 (1 / 4)) ∧
      (∀ t ∈ Icc 0 (1 / 4), 1 / 4 ≤ c t ∧ c t ≤ 5 / 8) ∧
      ∀ t₁ t₂ : ℝ, t₁ ∈ Icc 0 (1 / 4) → t₂ ∈ Icc 0 (1 / 4) → t₁ ≤ t₂ →
        c t₂ = Real.exp (-(t₂ - t₁)) * c t₁ +
          ∫ τ in t₁..t₂, Real.exp (-(t₂ - τ)) * budwormF (c τ) := by
  let T : ℝ := 1 / 4; let clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)
  let g_clamp (x : ℝ) : ℝ := budwormF (clamp01 x)
  have hclamp_lip : ∀ x₁ x₂ : ℝ, |clamp01 x₁ - clamp01 x₂| ≤ |x₁ - x₂| := fun x₁ x₂ ↦ by
    have hmin : |min 1 x₁ - min 1 x₂| ≤ |x₁ - x₂| := by
      have h := abs_max_sub_max_le_abs (-x₁) (-x₂) (-1)
      rwa [max_comm (-x₁), max_comm (-x₂), max_neg_neg, max_neg_neg,
        show -min 1 x₁ - -min 1 x₂ = -(min 1 x₁ - min 1 x₂) by ring, abs_neg,
        show -x₁ - -x₂ = -(x₁ - x₂) by ring, abs_neg] at h
    have hmax0 : |clamp01 x₁ - clamp01 x₂| ≤ |min 1 x₁ - min 1 x₂| := by
      simpa only [clamp01, max_comm (0 : ℝ)] using abs_max_sub_max_le_abs (min 1 x₁) (min 1 x₂) 0
    exact hmax0.trans hmin
  have hg_lip : ∀ x₁ x₂ : ℝ, |g_clamp x₁ - g_clamp x₂| ≤ 5 * |x₁ - x₂| := fun x₁ x₂ ↦ by
    have hbd : ∀ x : ℝ, |clamp01 x| ≤ 1 := fun x ↦
      abs_le.2 ⟨by linarith [le_max_left 0 (min 1 x)], max_le zero_le_one (min_le_left 1 x)⟩
    have hbf : |g_clamp x₁ - g_clamp x₂| ≤ 5 * |clamp01 x₁ - clamp01 x₂| := by
      simpa only [g_clamp, show 1 + 4 * (1 : ℝ) = 5 by norm_num] using
        abs_budwormF_sub_le (hbd x₁) (hbd x₂)
    exact hbf.trans (mul_le_mul_of_nonneg_left (hclamp_lip x₁ x₂) (by norm_num))
  have hg_abs_le : ∀ x : ℝ, |g_clamp x| ≤ 1 / 2 := fun x ↦ by
    let z := clamp01 x
    have hz0 : 0 ≤ z := le_max_left 0 (min 1 x)
    have hz1 : z ≤ 1 := max_le zero_le_one (min_le_left 1 x)
    have hp1 : 0 ≤ z * (1 - z) := mul_nonneg hz0 (by linarith)
    have hp2 : z * (1 - z) ≤ 1 / 4 := by nlinarith [sq_nonneg (z - 1 / 2)]
    have hq1 : 0 ≤ z ^ 2 / (1 + z ^ 2) := div_nonneg (sq_nonneg z) (by positivity)
    have hq2 : z ^ 2 / (1 + z ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith [sq_nonneg z]
    change |budwormF z| ≤ 1 / 2; rw [budwormF_def]; exact abs_le.2 ⟨by linarith, by linarith⟩
  let S_op (r : ℝ) : ℝ →L[ℝ] ℝ := Real.exp (-r) • ContinuousLinearMap.id ℝ ℝ
  have hS_cont : ∀ y : ℝ, ContinuousOn (fun t ↦ S_op t y) (Icc 0 T) := fun _ ↦
    ((Real.continuous_exp.comp continuous_neg).smul continuous_const).continuousOn
  have hS_norm : ∀ t ∈ Icc 0 T, ∀ y : ℝ, ‖S_op t y‖ ≤ 1 * ‖y‖ := fun t ht y ↦ by
    dsimp only [S_op]
    rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.2 (by linarith [ht.1])) (norm_nonneg y)
  obtain ⟨c, hc_cont, hc_vol, _⟩ := exists_unique_nonlinear_volterra
    (by dsimp only [T]; norm_num : 0 ≤ T) zero_le_one (by norm_num : (0 : ℝ) ≤ 5)
    hS_cont hS_norm (B := fun _ x ↦ g_clamp x) (fun _ ↦ continuousOn_const)
    (fun _ _ x₁ x₂ ↦ by simpa only [Real.norm_eq_abs] using hg_lip x₁ x₂)
    (f := fun t ↦ Real.exp (-t) * (1 / 2))
    (((Real.continuous_exp.comp continuous_neg).mul continuous_const).continuousOn)
  have hc0 : c 0 = 1 / 2 := by
    have h0 := hc_vol 0 ⟨le_rfl, by dsimp only [T]; norm_num⟩
    rwa [neg_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same, add_zero] at h0
  have hc_bounds : ∀ t ∈ Icc 0 T, 1 / 4 ≤ c t ∧ c t ≤ 5 / 8 := fun t ht ↦ by
    have hvt := hc_vol t ht
    have hint_le : |∫ τ in (0 : ℝ)..t, S_op (t - τ) (g_clamp (c τ))| ≤ 1 / 8 := by
      have h1 : ‖∫ τ in (0 : ℝ)..t, S_op (t - τ) (g_clamp (c τ))‖ ≤ (1 / 2 : ℝ) * |t - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
          rw [uIoc_of_le ht.1] at hτ; dsimp only [S_op]
          rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
            abs_of_pos (Real.exp_pos _)]
          exact (mul_le_mul (Real.exp_le_one_iff.2 (by linarith [hτ.2])) (hg_abs_le (c τ))
            (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at h1
      exact h1.trans (by dsimp only [T] at ht; linarith [ht.2])
    rcases abs_le.1 hint_le with ⟨hlo, hhi⟩
    have hexp_hi : Real.exp (-t) * (1 / 2) ≤ 1 / 2 :=
      mul_le_of_le_one_left (by norm_num) (Real.exp_le_one_iff.2 (by linarith [ht.1]))
    have hexp_lo : 3 / 8 ≤ Real.exp (-t) * (1 / 2) := by
      dsimp only [T] at ht; linarith [Real.add_one_le_exp (-t), ht.2]
    exact ⟨by linarith, by linarith⟩
  have hg_on_c : ∀ τ ∈ Icc 0 T, g_clamp (c τ) = budwormF (c τ) := fun τ hτ ↦ by
    obtain ⟨h1, h2⟩ := hc_bounds τ hτ; dsimp only [g_clamp, clamp01]
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  refine ⟨c, hc0, hc_cont, hc_bounds, fun t₁ t₂ ht₁ ht₂ ht₁₂ ↦ ?_⟩
  have hv1 := hc_vol t₁ ht₁; have hv2 := hc_vol t₂ ht₂
  have hcont_F : ContinuousOn (fun τ ↦ budwormF (c τ)) (Icc 0 T) :=
    continuous_budwormF.comp_continuousOn hc_cont
  have hint_sub : ∀ r p q : ℝ, p ∈ Icc 0 T → q ∈ Icc 0 T → p ≤ q →
      IntervalIntegrable (fun τ ↦ Real.exp (-(r - τ)) * budwormF (c τ)) volume p q :=
    fun r p q hp hq hpq ↦
      ((Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).continuousOn.mul
        (hcont_F.mono (by rw [uIcc_of_le hpq]; exact Icc_subset_Icc hp.1 hq.2))).intervalIntegrable
  have hrw_int : ∀ r ∈ Icc 0 T, (∫ τ in (0 : ℝ)..r, S_op (r - τ) (g_clamp (c τ))) =
      ∫ τ in (0 : ℝ)..r, Real.exp (-(r - τ)) * budwormF (c τ) := fun r hr ↦
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le hr.1] at hτ; dsimp only [S_op]
      rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hg_on_c τ ⟨hτ.1, hτ.2.trans hr.2⟩]
  rw [hrw_int t₁ ht₁] at hv1; rw [hrw_int t₂ ht₂] at hv2
  have hmul_int : Real.exp (-(t₂ - t₁)) *
      (∫ τ in (0 : ℝ)..t₁, Real.exp (-(t₁ - τ)) * budwormF (c τ)) =
      ∫ τ in (0 : ℝ)..t₁, Real.exp (-(t₂ - τ)) * budwormF (c τ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun τ _ ↦ by
      rw [← _root_.mul_assoc, ← Real.exp_add]; congr 2; ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint_sub t₂ 0 t₁ ⟨le_rfl, ht₂.1.trans ht₂.2⟩ ht₁ ht₁.1) (hint_sub t₂ t₁ t₂ ht₁ ht₂ ht₁₂)
  rw [hv2, hv1, mul_add, ← _root_.mul_assoc, ← Real.exp_add,
    show -(t₂ - t₁) + -t₁ = -t₂ by ring, hmul_int, add_assoc, hsplit]

/-- **Spruce-budworm intended-domain witness on `(0, 2π)` (`d = 1`, `s = 1`, `T = 1 / 4`)**:
constructs a genuine nonzero time-varying solution `u(t) = c(t) • unitReal L 1 ≠ 0` (`c 0 = 1 / 2`)
of `IsForwardHeatMild` with `budwormF` on `[0, 1 / 4]` via
`PeriodicBox.exists_unique_nonlinear_volterra` on `X = Y = ℝ`, and simultaneously verifies all
hypotheses and convergence conclusions of `rem_based_on_thm5_budworm` and `thm5_repaired_rate`. -/
theorem budworm_joint_witness :
    let a : Fin 1 → ℝ := ![0]; let b : Fin 1 → ℝ := ![2 * Real.pi]
    let L : Fin 1 → ℝ := fun j ↦ b j - a j
    let hab : ∀ j, a j < b j := Fin.forall_fin_one.2 (by dsimp [a, b]; positivity)
    let hs : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ) := by norm_num
    let hs0 := nonneg_of_div_two_lt hs; let T : ℝ := 1 / 4; let β : ℝ := 1 / 4
    let ε₀ : ℝ := Real.exp (-340); let M_ε : ℝ → ℝ → ℝ := fun _ _ ↦ 3
    let M_u : ℝ := Real.sqrt (2 * Real.pi)
    let M_G : ℝ := Real.sqrt (2 * Real.pi) * Real.exp (1 / 4)
    ∃ c : ℝ → ℝ,
      c 0 = 1 / 2 ∧ (∀ t ∈ Icc 0 T, 1 / 4 ≤ c t ∧ c t ≤ 5 / 8) ∧
      let u : ℝ → realSubmodule L 1 := fun t ↦ c t • unitReal L 1
      (∀ t ∈ Icc 0 T, u t ≠ 0) ∧
      IsForwardHeatMild a b hab hs budwormF continuous_budwormF 0 T u ∧
      (∀ τ ∈ Icc 0 T, ‖u τ‖ ≤ M_u) ∧
      (∀ τ ∈ Ioo 0 T, MemGevrey L 1 τ 1 (u τ).1 ∧ gevreyNorm L 1 τ 1 (u τ).1 ≤ M_G) ∧
      (∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Ioo 0 T,
        0 < M_ε ε t ∧ ε < Real.exp (2 * (t - T) / β) ∧
        M_ε ε t ≤ (Real.sqrt ((1 / (2 * (t - T))) * Real.log (ε ^ β)) - 1) / 4 ∧
        (1 + 4 * M_ε ε t) ^ 2 ≤ (1 / (2 * (t - T))) * Real.log (ε ^ β) ∧
        embeddingConst L 1 * M_u ≤ M_ε ε t) ∧
      ∃ C_bud > 0, ∃ C₅ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Ioo 0 T,
        ∀ gTε : realSubmodule L 0, ‖inclusionReal L hs0 (u T) - gTε‖ ≤ ε →
          ∃ uε : ℝ → realSubmodule L 1,
            IsBackwardHeatCutMild a b hab hs (cutoffNonlinear budwormF (M_ε ε t))
              (continuous_cutoffNonlinear continuous_budwormF (M_ε ε t)) t T
              (cutoffParamCase2 T t 1 M_G β ε) gTε uε ∧
            ‖uε t - u t‖ ≤ C_bud * ε ^ (t * (1 - 2 * β) / (T + t + 1 / 2)) ∧
            ‖uε t - u t‖ ≤ C₅ * ε ^ (t * (1 - 2 * β) / (T + t + 1 / 2)) := by
  intro a b L hab hs hs0 T β ε₀ M_ε M_u M_G
  obtain ⟨c, hc0, hc_cont, hc_bounds, hc_duh⟩ := exists_budworm_scalar_ode
  let u : ℝ → realSubmodule L 1 := fun t ↦ c t • unitReal L 1
  have hu_ne : ∀ t ∈ Icc 0 T, u t ≠ 0 := fun t ht ↦
    smul_unitReal_ne_zero L 1 (by linarith [(hc_bounds t ht).1])
  have hu_mild : IsForwardHeatMild a b hab hs budwormF continuous_budwormF 0 T u :=
    isForwardHeatMild_smul_unitReal a b hab hs budwormF continuous_budwormF hc_cont hc_duh
  have hu_bd : ∀ τ ∈ Icc 0 T, ‖u τ‖ ≤ M_u := fun τ hτ ↦
    (smul_unitReal_twoPi_norm_and_gev_le (abs_le.2 ⟨by linarith [(hc_bounds τ hτ).1],
      by linarith [(hc_bounds τ hτ).2]⟩) hτ.2).1
  have hu_gev : ∀ τ ∈ Ioo 0 T, MemGevrey L 1 τ 1 (u τ).1 ∧
      gevreyNorm L 1 τ 1 (u τ).1 ≤ M_G := fun τ hτ ↦
    (smul_unitReal_twoPi_norm_and_gev_le (abs_le.2 ⟨by linarith [(hc_bounds τ ⟨hτ.1.le,
      hτ.2.le⟩).1], by linarith [(hc_bounds τ ⟨hτ.1.le, hτ.2.le⟩).2]⟩) hτ.2.le).2
  have hM_hyp : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Ioo 0 T,
      0 < M_ε ε t ∧ ε < Real.exp (2 * (t - T) / β) ∧
      M_ε ε t ≤ (Real.sqrt ((1 / (2 * (t - T))) * Real.log (ε ^ β)) - 1) / 4 ∧
      (1 + 4 * M_ε ε t) ^ 2 ≤ (1 / (2 * (t - T))) * Real.log (ε ^ β) ∧
      embeddingConst L 1 * M_u ≤ M_ε ε t := fun ε hε t ht ↦ by
    have h169 : (169 : ℝ) ≤ (1 / (2 * (t - T))) * Real.log (ε ^ β) := by
      dsimp only [T, β] at ht ⊢
      exact log_rpow_quarter_bound (by norm_num : (0 : ℝ) < 169)
        ⟨hε.1, hε.2.trans_le (Real.exp_le_exp.2 (by norm_num))⟩ ht
    have hsqrt13 : 13 ≤ Real.sqrt ((1 / (2 * (t - T))) * Real.log (ε ^ β)) := by
      rw [show (13 : ℝ) = Real.sqrt (13 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    exact ⟨by dsimp only [M_ε]; norm_num,
      hε.2.trans_le (Real.exp_le_exp.2 (by dsimp only [T, β] at ht ⊢; linarith [ht.1])),
      by dsimp only [M_ε]; linarith, by dsimp only [M_ε]; linarith,
      embeddingConst_twoPi_mul_sqrt_le⟩
  have hβ_mem : β ∈ Ioo (0 : ℝ) (1 / 2) := by dsimp only [β]; constructor <;> norm_num
  have hε₀_mem : ε₀ ∈ Ioc (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by norm_num)⟩
  obtain ⟨C_bud, hC_bud, hrate_bud⟩ := rem_based_on_thm5_budworm.2 hab hs
    (by dsimp only [T]; norm_num) hβ_mem hε₀_mem (fun ε hε t ht ↦ (hM_hyp ε hε t ht).1)
    (fun ε hε t ht ↦ ⟨(hM_hyp ε hε t ht).2.1, (hM_hyp ε hε t ht).2.2.1⟩)
    (fun ε hε t ht ↦ (hM_hyp ε hε t ht).2.2.2.2) hu_mild hu_bd hu_gev
  obtain ⟨C₅, hC₅, hrate₅⟩ := thm5_repaired_rate hab hs (by dsimp only [T]; norm_num)
    continuous_budwormF (L_fn := fun R ↦ 1 + 4 * R) (fun R hR ↦ by linarith)
    (fun R _ ξ₁ ξ₂ h₁ h₂ ↦ abs_budwormF_sub_le h₁ h₂) hβ_mem hε₀_mem
    (fun ε hε t ht ↦ (hM_hyp ε hε t ht).1) (fun ε hε t ht ↦ (hM_hyp ε hε t ht).2.2.2.1)
    (fun ε hε t ht ↦ (hM_hyp ε hε t ht).2.2.2.2) hu_mild hu_bd hu_gev
  refine ⟨c, hc0, hc_bounds, hu_ne, hu_mild, hu_bd, hu_gev, hM_hyp,
    C_bud, hC_bud, C₅, hC₅, fun ε hε t ht gTε hgT ↦ ?_⟩
  have hFε_lip := abs_cutoffNonlinear_sub_le (by norm_num : (0 : ℝ) ≤ 3)
    (by norm_num : (0 : ℝ) ≤ 1 + 4 * 3) (fun ξ₁ ξ₂ h₁ h₂ ↦ abs_budwormF_sub_le h₁ h₂)
  obtain ⟨uε, huε, _⟩ := exists_unique_backwardHeatCut_mild hab hs
    (cutoffNonlinear budwormF 3) (continuous_cutoffNonlinear continuous_budwormF 3)
    (by norm_num : (0 : ℝ) ≤ 1 + 4 * 3) hFε_lip ht.2.le (cutoffParamCase2 T t 1 M_G β ε) gTε
  exact ⟨uε, huε, hrate_bud ε hε t ht gTε hgT uε huε, hrate₅ ε hε t ht gTε hgT uε huε⟩

end JointWitnesses

end Papers.arxiv_2109_02870
