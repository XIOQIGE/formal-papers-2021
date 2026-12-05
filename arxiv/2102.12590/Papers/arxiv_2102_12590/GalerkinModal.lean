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

public import Papers.arxiv_2102_12590.Existence
public import Papers.arxiv_2102_12590.MemoryInequalities

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Modal Projection, Uniqueness, and Galerkin Orthogonal Series

This module provides the modal projection (`weakModalState_eq_modeState`), uniqueness of weak
solutions (`unique_weakSolution`), finite-mode Galerkin strong solutions
(`isStrongSolution_galerkin`), and Hilbert-space orthogonal Fourier convergence bounds used in
Section 2 of `arXiv:2102.12590v1`.
-/

public section

namespace Papers.arxiv_2102_12590

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped InnerProductSpace ENNReal Topology

/-! ### 1. Modal Projection of Weak Solutions and Uniqueness -/

/-- Initial modal coordinate vector `Y₀(n)` extracted from weak initial data. -/
noncomputable def initialModalState (P : BresseParams)
    (φ₀ : SpaceH1 P.L) (φ₁ : SpaceL2 P.L)
    (ψ₀ : SpaceH1 P.L) (ψ₁ : SpaceL2 P.L)
    (w₀ : SpaceH1 P.L) (w₁ : SpaceL2 P.L) (n : ℕ) : ModeVec :=
  mkModeVec
    ⟪h1ValL P.L φ₀, sinModeL2 P.hL n⟫_ℝ
    ⟪φ₁, sinModeL2 P.hL n⟫_ℝ
    ⟪h1ValL P.L ψ₀, cosModeL2 P.hL n⟫_ℝ
    ⟪ψ₁, cosModeL2 P.hL n⟫_ℝ
    ⟪h1ValL P.L w₀, cosModeL2 P.hL n⟫_ℝ
    ⟪w₁, cosModeL2 P.hL n⟫_ℝ

/-- Modal coordinate vector `Y_n(t)` projected from a weak trajectory `(φ, ψ, w)`. -/
noncomputable def weakModalState (P : BresseParams)
    (φ ψ w : ℝ → SpaceH1 P.L) (n : ℕ) (t : ℝ) : ModeVec :=
  mkModeVec
    ⟪h1ValL P.L (φ t), sinModeL2 P.hL n⟫_ℝ
    ⟪dtL2 φ t, sinModeL2 P.hL n⟫_ℝ
    ⟪h1ValL P.L (ψ t), cosModeL2 P.hL n⟫_ℝ
    ⟪dtL2 ψ t, cosModeL2 P.hL n⟫_ℝ
    ⟪h1ValL P.L (w t), cosModeL2 P.hL n⟫_ℝ
    ⟪dtL2 w t, cosModeL2 P.hL n⟫_ℝ

private lemma continuousOn_weakModalState {P : BresseParams} {g : ℝ → ℝ}
    {φ₀ : SpaceH1 P.L} {φ₁ : SpaceL2 P.L}
    {ψ₀ : SpaceH1 P.L} {ψ₁ : SpaceL2 P.L}
    {w₀ : SpaceH1 P.L} {w₁ : SpaceL2 P.L}
    {φ ψ w : ℝ → SpaceH1 P.L}
    (hW : IsWeakSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w) (n : ℕ) :
    ContinuousOn (weakModalState P φ ψ w n) (Ici 0) :=
  continuousOn_mkModeVec
    (((h1ValL P.L).continuous.comp_continuousOn hW.cont_φ).inner continuousOn_const)
    (hW.cont_dt_φ.inner continuousOn_const)
    (((h1ValL P.L).continuous.comp_continuousOn hW.cont_ψ).inner continuousOn_const)
    (hW.cont_dt_ψ.inner continuousOn_const)
    (((h1ValL P.L).continuous.comp_continuousOn hW.cont_w).inner continuousOn_const)
    (hW.cont_dt_w.inner continuousOn_const)

private lemma hasDerivWithinAt_inner_dtL2 {L : ℝ} {u : ℝ → SpaceH1 L}
    (hdiff : DifferentiableOn ℝ (fun τ ↦ h1ValL L (u τ)) (Ici 0))
    (v : SpaceL2 L) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ ⟪h1ValL L (u τ), v⟫_ℝ) ⟪dtL2 u t, v⟫_ℝ (Ici 0) t := by
  have hd : HasDerivWithinAt (fun τ ↦ h1ValL L (u τ)) (dtL2 u t) (Ici 0) t := by
    rw [dtL2_def]; exact (hdiff t ht).hasDerivWithinAt
  have h0 := (innerSL ℝ v).hasFDerivAt.comp_hasDerivWithinAt t hd
  refine (h0.congr (fun τ _ ↦ ?_) ?_).congr_deriv ?_ <;>
    simp only [Function.comp_apply, innerSL_apply_apply, real_inner_comm]

private lemma hasDerivWithinAt_weakModalState_coord {P : BresseParams} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0))
    {φ₀ : SpaceH1 P.L} {φ₁ : SpaceL2 P.L}
    {ψ₀ : SpaceH1 P.L} {ψ₁ : SpaceL2 P.L}
    {w₀ : SpaceH1 P.L} {w₁ : SpaceL2 P.L}
    {φ ψ w : ℝ → SpaceH1 P.L}
    (hW : IsWeakSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w)
    (n : ℕ) {YE : ℝ → ModeVec} (hYE : Continuous YE)
    (hYE_eq : ∀ s ≥ 0, YE s = weakModalState P φ ψ w n s)
    (i : Fin 6) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ weakModalState P φ ψ w n τ i)
      (modeRHS P g n YE t i) (Ici 0) t := by
  have hcoord : ∀ s ≥ 0, ∀ j : Fin 6, YE s j = weakModalState P φ ψ w n s j :=
    fun s hs j ↦ congrArg (fun V : ModeVec ↦ V j) (hYE_eq s hs)
  fin_cases i
  · change HasDerivWithinAt (fun τ ↦ weakModalState P φ ψ w n τ 0)
      (modeRHS P g n YE t 0) (Ici 0) t
    rw [modeRHS_zero_eq P hg n hYE t, hcoord t ht 1]
    simpa [weakModalState] using hasDerivWithinAt_inner_dtL2 hW.diff_φ (sinModeL2 P.hL n) ht
  · change HasDerivWithinAt (fun τ ↦ weakModalState P φ ψ w n τ 1)
      (modeRHS P g n YE t 1) (Ici 0) t
    rw [modeRHS_one_eq P hg n hYE t, hcoord t ht 0, hcoord t ht 2, hcoord t ht 4]
    have hpde := (hW.weak_pde1 (sinModeH1 P.hL n) (sinModeH1_mem_dirichletH1 P.hL n) t ht
      ).const_mul P.ρ₁⁻¹
    have hcongr : ∀ τ, P.ρ₁⁻¹ * (P.ρ₁ * ⟪dtL2 φ τ, h1ValL P.L (sinModeH1 P.hL n)⟫_ℝ) =
        weakModalState P φ ψ w n τ 1 := fun τ ↦ by
      rw [h1ValL_sinModeH1, inv_mul_cancel_left₀ P.hρ₁.ne']; simp [weakModalState]
    refine (hpde.congr (fun τ _ ↦ (hcongr τ).symm) (hcongr t).symm).congr_deriv ?_
    rw [h1ValL_sinModeH1, h1DerivL_sinModeH1, inner_add_left, inner_add_left, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real, inner_h1DerivL_cosModeL2 P.hL (hW.mem_φ t ht) n,
      inner_h1DerivL_sinModeL2 P.hL (w t) n]
    simp only [weakModalState, mkModeVec_zero, mkModeVec_two, mkModeVec_four]
    field_simp [P.hρ₁.ne']; ring
  · change HasDerivWithinAt (fun τ ↦ weakModalState P φ ψ w n τ 2)
      (modeRHS P g n YE t 2) (Ici 0) t
    rw [modeRHS_two_eq P hg n hYE t, hcoord t ht 3]
    simpa [weakModalState] using hasDerivWithinAt_inner_dtL2 hW.diff_ψ (cosModeL2 P.hL n) ht
  · change HasDerivWithinAt (fun τ ↦ weakModalState P φ ψ w n τ 3)
      (modeRHS P g n YE t 3) (Ici 0) t
    rw [modeRHS_three_eq P hg n hYE ht, hcoord t ht 0, hcoord t ht 2, hcoord t ht 4]
    have hpde := (hW.weak_pde2 (cosModeH1 P.hL n) (cosModeH1_mem_meanZeroH1 P.hL n) t ht
      ).const_mul P.ρ₂⁻¹
    have hcongr : ∀ τ, P.ρ₂⁻¹ * (P.ρ₂ * ⟪dtL2 ψ τ, h1ValL P.L (cosModeH1 P.hL n)⟫_ℝ) =
        weakModalState P φ ψ w n τ 3 := fun τ ↦ by
      rw [h1ValL_cosModeH1, inv_mul_cancel_left₀ P.hρ₂.ne']; simp [weakModalState]
    refine (hpde.congr (fun τ _ ↦ (hcongr τ).symm) (hcongr t).symm).congr_deriv ?_
    rw [h1ValL_cosModeH1, h1DerivL_cosModeH1, inner_smul_right,
      inner_h1DerivL_sinModeL2 P.hL (ψ t) n, inner_add_left, inner_add_left, inner_smul_left,
      RCLike.conj_to_real, inner_h1DerivL_cosModeL2 P.hL (hW.mem_φ t ht) n]
    have hmem_int : (∫ s in (0 : ℝ)..t,
        g (t - s) * ⟪h1DerivL P.L (ψ s), -(modeFreq P.L n) • sinModeL2 P.hL n⟫_ℝ) =
        modeFreq P.L n ^ 2 * ∫ s in (0 : ℝ)..t, g (t - s) * YE s 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      rw [hcoord s hs.1 2, inner_smul_right, inner_h1DerivL_sinModeL2 P.hL (ψ s) n]
      simp only [weakModalState, mkModeVec_two]; ring
    rw [hmem_int]
    simp only [weakModalState, mkModeVec_zero, mkModeVec_two, mkModeVec_four]
    field_simp [P.hρ₂.ne']; ring
  · change HasDerivWithinAt (fun τ ↦ weakModalState P φ ψ w n τ 4)
      (modeRHS P g n YE t 4) (Ici 0) t
    rw [modeRHS_four_eq P hg n hYE t, hcoord t ht 5]
    simpa [weakModalState] using hasDerivWithinAt_inner_dtL2 hW.diff_w (cosModeL2 P.hL n) ht
  · change HasDerivWithinAt (fun τ ↦ weakModalState P φ ψ w n τ 5)
      (modeRHS P g n YE t 5) (Ici 0) t
    rw [modeRHS_five_eq P hg n hYE t, hcoord t ht 0, hcoord t ht 2, hcoord t ht 4]
    have hpde := (hW.weak_pde3 (cosModeH1 P.hL n) (cosModeH1_mem_meanZeroH1 P.hL n) t ht
      ).const_mul P.ρ₁⁻¹
    have hcongr : ∀ τ, P.ρ₁⁻¹ * (P.ρ₁ * ⟪dtL2 w τ, h1ValL P.L (cosModeH1 P.hL n)⟫_ℝ) =
        weakModalState P φ ψ w n τ 5 := fun τ ↦ by
      rw [h1ValL_cosModeH1, inv_mul_cancel_left₀ P.hρ₁.ne']; simp [weakModalState]
    refine (hpde.congr (fun τ _ ↦ (hcongr τ).symm) (hcongr t).symm).congr_deriv ?_
    rw [h1ValL_cosModeH1, h1DerivL_cosModeH1, inner_sub_left, inner_smul_left, inner_smul_right,
      inner_smul_right, RCLike.conj_to_real, inner_h1DerivL_sinModeL2 P.hL (w t) n,
      inner_add_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      inner_h1DerivL_cosModeL2 P.hL (hW.mem_φ t ht) n]
    simp only [weakModalState, mkModeVec_zero, mkModeVec_two, mkModeVec_four]
    field_simp [P.hρ₁.ne']; ring

/-- Every weak solution projects mode-by-mode onto `modeState` for all `t ≥ 0`. -/
theorem weakModalState_eq_modeState {P : BresseParams} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0))
    {φ₀ : SpaceH1 P.L} {φ₁ : SpaceL2 P.L}
    {ψ₀ : SpaceH1 P.L} {ψ₁ : SpaceL2 P.L}
    {w₀ : SpaceH1 P.L} {w₁ : SpaceL2 P.L}
    {φ ψ w : ℝ → SpaceH1 P.L}
    (hW : IsWeakSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    weakModalState P φ ψ w n t =
      modeState P g n (initialModalState P φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ n) t := by
  let Y := weakModalState P φ ψ w n
  let Y₀ := initialModalState P φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ n
  let YE : ℝ → ModeVec := fun s ↦ Y (max s 0)
  have hYE_cont : Continuous YE := (continuousOn_weakModalState hW n).comp_continuous
    (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  have hYE_eq : ∀ s ≥ 0, YE s = Y s := fun s hs ↦ by simp [YE, max_eq_left hs]
  have hY0 : Y 0 = Y₀ := by
    simp [Y, Y₀, weakModalState, initialModalState, hW.ic_φ, hW.ic_φt, hW.ic_ψ, hW.ic_ψt,
      hW.ic_w, hW.ic_wt]
  have hd_YE : ∀ s ≥ 0, HasDerivWithinAt YE (modeRHS P g n YE s) (Ici 0) s := fun s hs ↦ by
    have hd_mk := hasDerivWithinAt_mkModeVec
      (hasDerivWithinAt_weakModalState_coord hg hW n hYE_cont hYE_eq 0 hs)
      (hasDerivWithinAt_weakModalState_coord hg hW n hYE_cont hYE_eq 1 hs)
      (hasDerivWithinAt_weakModalState_coord hg hW n hYE_cont hYE_eq 2 hs)
      (hasDerivWithinAt_weakModalState_coord hg hW n hYE_cont hYE_eq 3 hs)
      (hasDerivWithinAt_weakModalState_coord hg hW n hYE_cont hYE_eq 4 hs)
      (hasDerivWithinAt_weakModalState_coord hg hW n hYE_cont hYE_eq 5 hs)
    rw [eq_mkModeVec _] at hd_mk
    exact hd_mk.congr (fun τ hτ ↦ (hYE_eq τ hτ).trans (eq_mkModeVec (Y τ)).symm)
      ((hYE_eq s hs).trans (eq_mkModeVec (Y s)).symm)
  have hsol : MeasureTheory.IsVolterraSecondKindSolutionOn (modeVolterraKernel P g n) 0 t
      (fun _ ↦ Y₀) YE := by
    refine ⟨hYE_cont.continuousOn, fun s hs ↦ ?_⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1
      hYE_cont.continuousOn (fun x hx ↦ (hd_YE x hx.1.le).mono fun z (hz : x < z) ↦
        le_of_lt (lt_of_le_of_lt hx.1.le hz))
      ((continuous_modeRHS P hg n hYE_cont).intervalIntegrable 0 s)
    rw [hYE_eq 0 le_rfl, hY0] at hftc
    rw [volterraOp_modeVolterraKernel_eq_integral_modeRHS P hg n hYE_cont hs.1, hftc,
      sub_sub_cancel]
  have heq := hsol.eq_volterraNeumannSolution ht
    (continuous_modeVolterraKernel P hg n).continuousOn continuousOn_const
    (⟨ht, le_rfl⟩ : t ∈ Icc 0 t)
  have hYEt : YE t = weakModalState P φ ψ w n t := hYE_eq t ht
  rw [← hYEt, heq]
  dsimp only [Y₀]
  rw [← modeState_of_nonneg P g n (initialModalState P φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ n) ht]

/-- Uniqueness of weak solutions on `[0, ∞)` when `g` is continuous on `[0, ∞)`. -/
theorem unique_weakSolution {P : BresseParams} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0))
    {φ₀ : SpaceH1 P.L} {φ₁ : SpaceL2 P.L}
    {ψ₀ : SpaceH1 P.L} {ψ₁ : SpaceL2 P.L}
    {w₀ : SpaceH1 P.L} {w₁ : SpaceL2 P.L}
    {φ ψ w φ' ψ' w' : ℝ → SpaceH1 P.L}
    (hW : IsWeakSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w)
    (hW' : IsWeakSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ' ψ' w')
    {t : ℝ} (ht : 0 ≤ t) :
    φ t = φ' t ∧ ψ t = ψ' t ∧ w t = w' t := by
  have hmod : ∀ n : ℕ, weakModalState P φ ψ w n t = weakModalState P φ' ψ' w' n t := fun n ↦
    (weakModalState_eq_modeState hg hW n ht).trans (weakModalState_eq_modeState hg hW' n ht).symm
  refine ⟨?_, ?_, ?_⟩
  · apply TauCeti.W1p.ext_value; rw [← h1ValL_apply, ← h1ValL_apply]
    apply (sinHilbertBasis P.hL).repr.injective; ext n
    simp only [HilbertBasis.repr_apply_apply, sinHilbertBasis_apply]
    rw [real_inner_comm (h1ValL P.L (φ t)), real_inner_comm (h1ValL P.L (φ' t))]
    have h0 := congrArg (fun V : ModeVec ↦ V 0) (hmod n)
    simp only [weakModalState, mkModeVec_zero] at h0; linarith
  · apply TauCeti.W1p.ext_value; rw [← h1ValL_apply, ← h1ValL_apply, ← sub_eq_zero, ← map_sub]
    refine eq_zero_of_mem_meanZeroL2_of_forall_inner_cosModeL2_eq_zero P.hL
      ((map_sub (h1ValL P.L) (ψ t) (ψ' t)).symm ▸ Submodule.sub_mem _
        (mem_meanZeroH1_iff.mp (hW.mem_ψ t ht)) (mem_meanZeroH1_iff.mp (hW'.mem_ψ t ht))) fun n ↦ ?_
    rw [map_sub, inner_sub_left]
    have h2 := congrArg (fun V : ModeVec ↦ V 2) (hmod n)
    simp only [weakModalState, mkModeVec_two] at h2; linarith
  · apply TauCeti.W1p.ext_value; rw [← h1ValL_apply, ← h1ValL_apply, ← sub_eq_zero, ← map_sub]
    refine eq_zero_of_mem_meanZeroL2_of_forall_inner_cosModeL2_eq_zero P.hL
      ((map_sub (h1ValL P.L) (w t) (w' t)).symm ▸ Submodule.sub_mem _
        (mem_meanZeroH1_iff.mp (hW.mem_w t ht)) (mem_meanZeroH1_iff.mp (hW'.mem_w t ht))) fun n ↦ ?_
    rw [map_sub, inner_sub_left]
    have h4 := congrArg (fun V : ModeVec ↦ V 4) (hmod n)
    simp only [weakModalState, mkModeVec_four] at h4; linarith

/-! ### 2. Galerkin `N`-Mode Strong Solutions and Orthogonal Fourier Series -/

/-- Single-mode `H²` displacement trajectory for mode `n : ℕ`. -/
noncomputable def modeStrongPhi (P : BresseParams) (g : ℝ → ℝ)
    (Y₀ : ℕ → ModeVec) (n : ℕ) (t : ℝ) : SpaceH2 P.L :=
  modeState P g n (Y₀ n) t 0 • sinModeH2 P.hL n

/-- Single-mode `H²` shear-angle trajectory for mode `n : ℕ`. -/
noncomputable def modeStrongPsi (P : BresseParams) (g : ℝ → ℝ)
    (Y₀ : ℕ → ModeVec) (n : ℕ) (t : ℝ) : SpaceH2 P.L :=
  modeState P g n (Y₀ n) t 2 • cosModeH2 P.hL n

/-- Single-mode `H²` longitudinal trajectory for mode `n : ℕ`. -/
noncomputable def modeStrongW (P : BresseParams) (g : ℝ → ℝ)
    (Y₀ : ℕ → ModeVec) (n : ℕ) (t : ℝ) : SpaceH2 P.L :=
  modeState P g n (Y₀ n) t 4 • cosModeH2 P.hL n

/-- `N`-mode Galerkin `H²` displacement partial sum. -/
noncomputable def galerkinPhi (P : BresseParams) (g : ℝ → ℝ)
    (Y₀ : ℕ → ModeVec) (N : ℕ) (t : ℝ) : SpaceH2 P.L :=
  ∑ n ∈ Finset.range N, modeStrongPhi P g Y₀ n t

/-- `N`-mode Galerkin `H²` shear-angle partial sum. -/
noncomputable def galerkinPsi (P : BresseParams) (g : ℝ → ℝ)
    (Y₀ : ℕ → ModeVec) (N : ℕ) (t : ℝ) : SpaceH2 P.L :=
  ∑ n ∈ Finset.range N, modeStrongPsi P g Y₀ n t

/-- `N`-mode Galerkin `H²` longitudinal partial sum. -/
noncomputable def galerkinW (P : BresseParams) (g : ℝ → ℝ)
    (Y₀ : ℕ → ModeVec) (N : ℕ) (t : ℝ) : SpaceH2 P.L :=
  ∑ n ∈ Finset.range N, modeStrongW P g Y₀ n t

lemma initialModalState_def (P : BresseParams)
    (φ₀ : SpaceH1 P.L) (φ₁ : SpaceL2 P.L)
    (ψ₀ : SpaceH1 P.L) (ψ₁ : SpaceL2 P.L)
    (w₀ : SpaceH1 P.L) (w₁ : SpaceL2 P.L) (n : ℕ) :
    initialModalState P φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ n =
      mkModeVec
        ⟪h1ValL P.L φ₀, sinModeL2 P.hL n⟫_ℝ
        ⟪φ₁, sinModeL2 P.hL n⟫_ℝ
        ⟪h1ValL P.L ψ₀, cosModeL2 P.hL n⟫_ℝ
        ⟪ψ₁, cosModeL2 P.hL n⟫_ℝ
        ⟪h1ValL P.L w₀, cosModeL2 P.hL n⟫_ℝ
        ⟪w₁, cosModeL2 P.hL n⟫_ℝ := by rfl

lemma modeStrongPhi_def (P : BresseParams) (g : ℝ → ℝ)
    (Y₀ : ℕ → ModeVec) (n : ℕ) (t : ℝ) :
    modeStrongPhi P g Y₀ n t = modeState P g n (Y₀ n) t 0 • sinModeH2 P.hL n := by rfl

lemma modeStrongPsi_def (P : BresseParams) (g : ℝ → ℝ)
    (Y₀ : ℕ → ModeVec) (n : ℕ) (t : ℝ) :
    modeStrongPsi P g Y₀ n t = modeState P g n (Y₀ n) t 2 • cosModeH2 P.hL n := by rfl

lemma modeStrongW_def (P : BresseParams) (g : ℝ → ℝ)
    (Y₀ : ℕ → ModeVec) (n : ℕ) (t : ℝ) :
    modeStrongW P g Y₀ n t = modeState P g n (Y₀ n) t 4 • cosModeH2 P.hL n := by rfl

lemma galerkinPhi_def (P : BresseParams) (g : ℝ → ℝ)
    (Y₀ : ℕ → ModeVec) (N : ℕ) (t : ℝ) :
    galerkinPhi P g Y₀ N t = ∑ n ∈ Finset.range N, modeStrongPhi P g Y₀ n t := by rfl

lemma galerkinPsi_def (P : BresseParams) (g : ℝ → ℝ)
    (Y₀ : ℕ → ModeVec) (N : ℕ) (t : ℝ) :
    galerkinPsi P g Y₀ N t = ∑ n ∈ Finset.range N, modeStrongPsi P g Y₀ n t := by rfl

lemma galerkinW_def (P : BresseParams) (g : ℝ → ℝ)
    (Y₀ : ℕ → ModeVec) (N : ℕ) (t : ℝ) :
    galerkinW P g Y₀ N t = ∑ n ∈ Finset.range N, modeStrongW P g Y₀ n t := by rfl

private lemma dtH1_zero {L : ℝ} (t : ℝ) : dtH1 (fun _ : ℝ ↦ (0 : SpaceH2 L)) t = 0 := by
  rw [dtH1_def]; simp only [map_zero]
  exact congrFun (derivWithin_zero (𝕜 := ℝ) (F := SpaceH1 L) (s := Ici 0)) t

private lemma dtH1_add {L : ℝ} {u v : ℝ → SpaceH2 L}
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

private lemma dttL2_zero {L : ℝ} (t : ℝ) : dttL2 (fun _ : ℝ ↦ (0 : SpaceH2 L)) t = 0 := by
  rw [dttL2_def, dtL2_def]; simp only [dtH1_zero, map_zero]
  exact congrFun (derivWithin_zero (𝕜 := ℝ) (F := SpaceL2 L) (s := Ici 0)) t

private lemma dttL2_add {L : ℝ} {u v : ℝ → SpaceH2 L}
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
      (fun τ hτ ↦ by simp only [Pi.add_apply]; rw [dtH1_add hu hv hτ, map_add])
      (by simp only [Pi.add_apply]; rw [dtH1_add hu hv ht, map_add])
  exact hd.derivWithin (uniqueDiffOn_Ici 0 t ht)

private lemma isStrongSolution_zero (P : BresseParams) (g : ℝ → ℝ) :
    IsStrongSolution P g 0 0 0 0 0 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) where
  mem_φ _ _ := Submodule.zero_mem _; mem_ψ _ _ := Submodule.zero_mem _
  mem_w _ _ := Submodule.zero_mem _
  cont_φ := continuousOn_const; cont_ψ := continuousOn_const; cont_w := continuousOn_const
  diff_φ := by simpa only [map_zero] using differentiableOn_const (0 : SpaceH1 P.L)
  diff_ψ := by simpa only [map_zero] using differentiableOn_const (0 : SpaceH1 P.L)
  diff_w := by simpa only [map_zero] using differentiableOn_const (0 : SpaceH1 P.L)
  cont_dt_φ := continuousOn_const.congr fun t _ ↦ dtH1_zero t
  cont_dt_ψ := continuousOn_const.congr fun t _ ↦ dtH1_zero t
  cont_dt_w := continuousOn_const.congr fun t _ ↦ dtH1_zero t
  mem_dt_φ t _ := (dtH1_zero t).symm ▸ Submodule.zero_mem _
  mem_dt_ψ t _ := (dtH1_zero t).symm ▸ Submodule.zero_mem _
  mem_dt_w t _ := (dtH1_zero t).symm ▸ Submodule.zero_mem _
  diff2_φ := (differentiableOn_const (0 : SpaceL2 P.L)).congr fun t _ ↦ by simp [dtH1_zero]
  diff2_ψ := (differentiableOn_const (0 : SpaceL2 P.L)).congr fun t _ ↦ by simp [dtH1_zero]
  diff2_w := (differentiableOn_const (0 : SpaceL2 P.L)).congr fun t _ ↦ by simp [dtH1_zero]
  cont_dtt_φ := continuousOn_const.congr fun t _ ↦ dttL2_zero t
  cont_dtt_ψ := continuousOn_const.congr fun t _ ↦ dttL2_zero t
  cont_dtt_w := continuousOn_const.congr fun t _ ↦ dttL2_zero t
  pde1 t _ := by simp [dttL2_zero]
  pde2 t _ := by simp [dttL2_zero]
  pde3 t _ := by simp [dttL2_zero]
  ic_φ := rfl; ic_φt := dtH1_zero 0; ic_ψ := rfl; ic_ψt := dtH1_zero 0
  ic_w := rfl; ic_wt := dtH1_zero 0

private lemma isStrongSolution_add {P : BresseParams} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0))
    {φ₀ ψ₀ w₀ φ₀' ψ₀' w₀' : SpaceH2 P.L} {φ₁ ψ₁ w₁ φ₁' ψ₁' w₁' : SpaceH1 P.L}
    {φ ψ w φ' ψ' w' : ℝ → SpaceH2 P.L}
    (h1 : IsStrongSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w)
    (h2 : IsStrongSolution P g φ₀' φ₁' ψ₀' ψ₁' w₀' w₁' φ' ψ' w') :
    IsStrongSolution P g (φ₀ + φ₀') (φ₁ + φ₁') (ψ₀ + ψ₀') (ψ₁ + ψ₁') (w₀ + w₀') (w₁ + w₁')
      (fun t ↦ φ t + φ' t) (fun t ↦ ψ t + ψ' t) (fun t ↦ w t + w' t) where
  mem_φ t ht := Submodule.add_mem _ (h1.mem_φ t ht) (h2.mem_φ t ht)
  mem_ψ t ht := Submodule.add_mem _ (h1.mem_ψ t ht) (h2.mem_ψ t ht)
  mem_w t ht := Submodule.add_mem _ (h1.mem_w t ht) (h2.mem_w t ht)
  cont_φ := h1.cont_φ.add h2.cont_φ; cont_ψ := h1.cont_ψ.add h2.cont_ψ
  cont_w := h1.cont_w.add h2.cont_w
  diff_φ := (h1.diff_φ.add h2.diff_φ).congr fun _ _ ↦ map_add _ _ _
  diff_ψ := (h1.diff_ψ.add h2.diff_ψ).congr fun _ _ ↦ map_add _ _ _
  diff_w := (h1.diff_w.add h2.diff_w).congr fun _ _ ↦ map_add _ _ _
  cont_dt_φ := (h1.cont_dt_φ.add h2.cont_dt_φ).congr fun _ ht ↦ dtH1_add h1.diff_φ h2.diff_φ ht
  cont_dt_ψ := (h1.cont_dt_ψ.add h2.cont_dt_ψ).congr fun _ ht ↦ dtH1_add h1.diff_ψ h2.diff_ψ ht
  cont_dt_w := (h1.cont_dt_w.add h2.cont_dt_w).congr fun _ ht ↦ dtH1_add h1.diff_w h2.diff_w ht
  mem_dt_φ t ht := dtH1_add h1.diff_φ h2.diff_φ ht ▸
    Submodule.add_mem _ (h1.mem_dt_φ t ht) (h2.mem_dt_φ t ht)
  mem_dt_ψ t ht := dtH1_add h1.diff_ψ h2.diff_ψ ht ▸
    Submodule.add_mem _ (h1.mem_dt_ψ t ht) (h2.mem_dt_ψ t ht)
  mem_dt_w t ht := dtH1_add h1.diff_w h2.diff_w ht ▸
    Submodule.add_mem _ (h1.mem_dt_w t ht) (h2.mem_dt_w t ht)
  diff2_φ := (h1.diff2_φ.add h2.diff2_φ).congr fun _ ht ↦ by
    simp only [Pi.add_apply]; rw [dtH1_add h1.diff_φ h2.diff_φ ht, map_add]
  diff2_ψ := (h1.diff2_ψ.add h2.diff2_ψ).congr fun _ ht ↦ by
    simp only [Pi.add_apply]; rw [dtH1_add h1.diff_ψ h2.diff_ψ ht, map_add]
  diff2_w := (h1.diff2_w.add h2.diff2_w).congr fun _ ht ↦ by
    simp only [Pi.add_apply]; rw [dtH1_add h1.diff_w h2.diff_w ht, map_add]
  cont_dtt_φ := (h1.cont_dtt_φ.add h2.cont_dtt_φ).congr fun _ ht ↦
    dttL2_add h1.diff_φ h2.diff_φ h1.diff2_φ h2.diff2_φ ht
  cont_dtt_ψ := (h1.cont_dtt_ψ.add h2.cont_dtt_ψ).congr fun _ ht ↦
    dttL2_add h1.diff_ψ h2.diff_ψ h1.diff2_ψ h2.diff2_ψ ht
  cont_dtt_w := (h1.cont_dtt_w.add h2.cont_dtt_w).congr fun _ ht ↦
    dttL2_add h1.diff_w h2.diff_w h1.diff2_w h2.diff2_w ht
  pde1 t ht := by
    have h0 := congrArg₂ (· + ·) (h1.pde1 t ht) (h2.pde1 t ht)
    rw [← add_zero (0 : SpaceL2 P.L), ← h0, dttL2_add h1.diff_φ h2.diff_φ h1.diff2_φ h2.diff2_φ ht]
    simp only [map_add, smul_add, smul_sub]; abel
  pde2 t ht := by
    have hg_sub : ContinuousOn (fun s ↦ g (t - s)) (Icc 0 t) :=
      hg.comp ((continuous_const (y := t)).sub continuous_id).continuousOn fun _ hs ↦
        sub_nonneg.mpr hs.2
    have hi1 : IntervalIntegrable (fun s ↦ g (t - s) • h2Deriv2L P.L (ψ s)) volume 0 t :=
      (hg_sub.smul ((h2Deriv2L P.L).continuous.comp_continuousOn
        (h1.cont_ψ.mono Icc_subset_Ici_self))).intervalIntegrable_of_Icc (μ := volume) ht
    have hi2 : IntervalIntegrable (fun s ↦ g (t - s) • h2Deriv2L P.L (ψ' s)) volume 0 t :=
      (hg_sub.smul ((h2Deriv2L P.L).continuous.comp_continuousOn
        (h2.cont_ψ.mono Icc_subset_Ici_self))).intervalIntegrable_of_Icc (μ := volume) ht
    have hint : (∫ s in (0 : ℝ)..t, g (t - s) • h2Deriv2L P.L (ψ s + ψ' s)) =
        (∫ s in (0 : ℝ)..t, g (t - s) • h2Deriv2L P.L (ψ s)) +
          ∫ s in (0 : ℝ)..t, g (t - s) • h2Deriv2L P.L (ψ' s) := by
      rw [← intervalIntegral.integral_add hi1 hi2]
      exact intervalIntegral.integral_congr fun _ _ ↦ by rw [map_add, smul_add]
    have h0 := congrArg₂ (· + ·) (h1.pde2 t ht) (h2.pde2 t ht)
    rw [← add_zero (0 : SpaceL2 P.L), ← h0,
      dttL2_add h1.diff_ψ h2.diff_ψ h1.diff2_ψ h2.diff2_ψ ht, hint]
    simp only [map_add, smul_add]; abel
  pde3 t ht := by
    have h0 := congrArg₂ (· + ·) (h1.pde3 t ht) (h2.pde3 t ht)
    rw [← add_zero (0 : SpaceL2 P.L), ← h0, dttL2_add h1.diff_w h2.diff_w h1.diff2_w h2.diff2_w ht]
    simp only [map_add, smul_add, smul_sub]; abel
  ic_φ := congrArg₂ (· + ·) h1.ic_φ h2.ic_φ
  ic_φt := (dtH1_add h1.diff_φ h2.diff_φ le_rfl).trans (congrArg₂ (· + ·) h1.ic_φt h2.ic_φt)
  ic_ψ := congrArg₂ (· + ·) h1.ic_ψ h2.ic_ψ
  ic_ψt := (dtH1_add h1.diff_ψ h2.diff_ψ le_rfl).trans (congrArg₂ (· + ·) h1.ic_ψt h2.ic_ψt)
  ic_w := congrArg₂ (· + ·) h1.ic_w h2.ic_w
  ic_wt := (dtH1_add h1.diff_w h2.diff_w le_rfl).trans (congrArg₂ (· + ·) h1.ic_wt h2.ic_wt)

/-- Every `N`-mode Galerkin partial sum is a global strong solution on `[0, ∞)`. -/
theorem isStrongSolution_galerkin {P : BresseParams} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (Y₀ : ℕ → ModeVec) (N : ℕ) :
    IsStrongSolution P g
      (∑ n ∈ Finset.range N, Y₀ n 0 • sinModeH2 P.hL n)
      (∑ n ∈ Finset.range N, Y₀ n 1 • sinModeH1 P.hL n)
      (∑ n ∈ Finset.range N, Y₀ n 2 • cosModeH2 P.hL n)
      (∑ n ∈ Finset.range N, Y₀ n 3 • cosModeH1 P.hL n)
      (∑ n ∈ Finset.range N, Y₀ n 4 • cosModeH2 P.hL n)
      (∑ n ∈ Finset.range N, Y₀ n 5 • cosModeH1 P.hL n)
      (galerkinPhi P g Y₀ N) (galerkinPsi P g Y₀ N) (galerkinW P g Y₀ N) := by
  induction N with
  | zero =>
    have h0 : galerkinPhi P g Y₀ 0 = fun _ ↦ 0 := funext fun _ ↦ by simp [galerkinPhi]
    have h1 : galerkinPsi P g Y₀ 0 = fun _ ↦ 0 := funext fun _ ↦ by simp [galerkinPsi]
    have h2 : galerkinW P g Y₀ 0 = fun _ ↦ 0 := funext fun _ ↦ by simp [galerkinW]
    rw [h0, h1, h2]
    simpa only [Finset.range_zero, Finset.sum_empty] using isStrongSolution_zero P g
  | succ N ih =>
    have hmode := isStrongSolution_singleMode P hg N
      (Y₀ N 0) (Y₀ N 1) (Y₀ N 2) (Y₀ N 3) (Y₀ N 4) (Y₀ N 5)
    have hmode' : IsStrongSolution P g
        (Y₀ N 0 • sinModeH2 P.hL N) (Y₀ N 1 • sinModeH1 P.hL N)
        (Y₀ N 2 • cosModeH2 P.hL N) (Y₀ N 3 • cosModeH1 P.hL N)
        (Y₀ N 4 • cosModeH2 P.hL N) (Y₀ N 5 • cosModeH1 P.hL N)
        (fun t ↦ modeStrongPhi P g Y₀ N t) (fun t ↦ modeStrongPsi P g Y₀ N t)
        (fun t ↦ modeStrongW P g Y₀ N t) := by
      simpa only [modeStrongPhi, modeStrongPsi, modeStrongW, modePhi_def, modePsi_def, modeW_def,
        eq_mkModeVec (Y₀ N)] using hmode
    rw [show galerkinPhi P g Y₀ (N + 1) = fun t ↦ galerkinPhi P g Y₀ N t + modeStrongPhi P g Y₀ N t
          from funext fun _ ↦ Finset.sum_range_succ _ N,
        show galerkinPsi P g Y₀ (N + 1) = fun t ↦ galerkinPsi P g Y₀ N t + modeStrongPsi P g Y₀ N t
          from funext fun _ ↦ Finset.sum_range_succ _ N,
        show galerkinW P g Y₀ (N + 1) = fun t ↦ galerkinW P g Y₀ N t + modeStrongW P g Y₀ N t
          from funext fun _ ↦ Finset.sum_range_succ _ N]
    simpa only [Finset.sum_range_succ] using isStrongSolution_add hg ih hmode'

lemma norm_finset_sum_sq_of_pairwise_orthog {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : ℕ → E} (horth : Pairwise (fun m n ↦ ⟪f m, f n⟫_ℝ = 0))
    (s : Finset ℕ) :
    ‖∑ n ∈ s, f n‖ ^ 2 = ∑ n ∈ s, ‖f n‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, norm_add_sq_real, ih, Finset.sum_insert ha, inner_sum,
      Finset.sum_eq_zero fun n hn ↦ horth (by rintro rfl; exact ha hn)]
    ring

lemma summable_and_tendstoUniformlyOn_of_finset_norm_sq {E : Type*}
    [NormedAddCommGroup E] [CompleteSpace E] {f : ℝ → ℕ → E} {s : Set ℝ}
    {M : ℕ → ℝ} (hM : Summable M) (hM_nn : ∀ n, 0 ≤ M n)
    (hfin : ∀ t ∈ s, ∀ I : Finset ℕ, ‖∑ n ∈ I, f t n‖ ^ 2 ≤ ∑ n ∈ I, M n) :
    (∀ t ∈ s, Summable (f t)) ∧
      TendstoUniformlyOn (fun N t ↦ ∑ n ∈ Finset.range N, f t n)
        (fun t ↦ ∑' n, f t n) atTop s := by
  have hsum : ∀ t ∈ s, Summable (f t) := fun t ht ↦ by
    rw [summable_iff_cauchySeq_finset, Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨B, hB⟩ := Metric.cauchySeq_iff.mp hM.hasSum.cauchySeq (ε ^ 2 / 4) (by positivity)
    have hdisj : ∀ A : Finset ℕ, Disjoint B A → ‖∑ n ∈ A, f t n‖ < ε / 2 := fun A hA ↦ by
      have hdist := hB (B ∪ A) Finset.subset_union_left B Finset.Subset.rfl
      rw [Finset.sum_union hA, Real.dist_eq, add_sub_cancel_left,
        abs_of_nonneg (Finset.sum_nonneg fun n _ ↦ hM_nn n)] at hdist
      have hsq := (hfin t ht A).trans_lt hdist
      nlinarith [norm_nonneg (∑ n ∈ A, f t n), sq_nonneg ε]
    refine ⟨B, fun I hI J hJ ↦ ?_⟩
    rw [dist_eq_norm, ← Finset.sum_sdiff_sub_sum_sdiff]
    have h1 := hdisj (I \ J) (Finset.disjoint_left.mpr fun x hxB hxIJ ↦
      (Finset.mem_sdiff.mp hxIJ).2 (hJ hxB))
    have h2 := hdisj (J \ I) (Finset.disjoint_left.mpr fun x hxB hxJI ↦
      (Finset.mem_sdiff.mp hxJI).2 (hI hxB))
    exact (norm_sub_le _ _).trans_lt (by linarith)
  refine ⟨hsum, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hM.hasSum.tendsto_sum_nat (ε ^ 2 / 8) (by positivity)
  refine eventually_atTop.mpr ⟨N₀, fun N hN t ht ↦ ?_⟩
  have htail : ∀ K ≥ N,
      ‖(∑ n ∈ Finset.range N, f t n) - (∑ n ∈ Finset.range K, f t n)‖ ≤ ε / 2 := by
    intro K hNK
    have hsub : (∑ n ∈ Finset.range N, f t n) - (∑ n ∈ Finset.range K, f t n) =
        -(∑ n ∈ Finset.Ico N K, f t n) := by rw [← Finset.sum_range_add_sum_Ico _ hNK]; abel
    rw [hsub, norm_neg]
    have h1 := hN₀ N hN; have h2 := hN₀ K (hN.trans hNK)
    rw [Real.dist_eq, abs_sub_lt_iff] at h1 h2
    have hIco : ∑ n ∈ Finset.Ico N K, M n =
        (∑ n ∈ Finset.range K, M n) - (∑ n ∈ Finset.range N, M n) := by
      rw [← Finset.sum_range_add_sum_Ico _ hNK]; ring
    have hsq := hfin t ht (Finset.Ico N K)
    nlinarith [norm_nonneg (∑ n ∈ Finset.Ico N K, f t n)]
  have hlim := le_of_tendsto (((hsum t ht).hasSum.tendsto_sum_nat).const_sub
    (∑ n ∈ Finset.range N, f t n)).norm (eventually_atTop.mpr ⟨N, htail⟩)
  rw [dist_comm, dist_eq_norm]; linarith

lemma norm_finset_sum_sq_h1_sin {L : ℝ} (hL : 0 < L) (c : ℕ → ℝ) (I : Finset ℕ) :
    ‖∑ n ∈ I, c n • sinModeH1 hL n‖ ^ 2 = ∑ n ∈ I, (1 + modeFreq L n ^ 2) * c n ^ 2 := by
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, ← h1ValL_apply, ← h1DerivL_apply,
    map_sum, map_sum]
  simp only [map_smul, h1ValL_sinModeH1, h1DerivL_sinModeH1, smul_smul]
  rw [norm_finset_sum_sq_of_pairwise_orthog (fun m n hmn ↦ by
      dsimp only; rw [inner_smul_left, inner_smul_right, (orthonormal_sinModeL2 hL).2 hmn]; simp),
    norm_finset_sum_sq_of_pairwise_orthog (fun m n hmn ↦ by
      dsimp only; rw [inner_smul_left, inner_smul_right, (orthonormal_cosModeL2 hL).2 hmn]; simp),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [norm_smul, norm_smul, (orthonormal_sinModeL2 hL).1 n, (orthonormal_cosModeL2 hL).1 n,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]; ring

lemma norm_finset_sum_sq_h1_cos {L : ℝ} (hL : 0 < L) (c : ℕ → ℝ) (I : Finset ℕ) :
    ‖∑ n ∈ I, c n • cosModeH1 hL n‖ ^ 2 = ∑ n ∈ I, (1 + modeFreq L n ^ 2) * c n ^ 2 := by
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, ← h1ValL_apply, ← h1DerivL_apply,
    map_sum, map_sum]
  simp only [map_smul, h1ValL_cosModeH1, h1DerivL_cosModeH1, smul_smul]
  rw [norm_finset_sum_sq_of_pairwise_orthog (fun m n hmn ↦ by
      dsimp only; rw [inner_smul_left, inner_smul_right, (orthonormal_cosModeL2 hL).2 hmn]; simp),
    norm_finset_sum_sq_of_pairwise_orthog (fun m n hmn ↦ by
      dsimp only; rw [inner_smul_left, inner_smul_right, (orthonormal_sinModeL2 hL).2 hmn]; simp),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [norm_smul, norm_smul, (orthonormal_cosModeL2 hL).1 n, (orthonormal_sinModeL2 hL).1 n,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]; ring

private lemma norm_iteratedGradient_one_eq_norm_h2Deriv2L (L : ℝ) (u : SpaceH2 L) :
    ‖TauCeti.Wkp.iteratedGradient 1 u‖ = ‖h2Deriv2L L u‖ := by
  have hcomp : h2Deriv2L L u = ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL (2 : ℝ≥0∞)
      (volume.restrict (intervalOpens L : Set ℝ))) (TauCeti.Wkp.iteratedGradient 1 u) :=
    h2Deriv2L_def L u
  rw [hcomp, Lp.norm_def, Lp.norm_def]
  congr 1
  refine MeasureTheory.eLpNorm_congr_norm_ae
    (Lp.memLp (TauCeti.Wkp.iteratedGradient 1 u)).aestronglyMeasurable
    (Lp.memLp _).aestronglyMeasurable ?_
  filter_upwards [(ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).coeFn_compLpL
    (TauCeti.Wkp.iteratedGradient 1 u)] with x hx
  rw [hx, ContinuousLinearMap.apply_apply, Real.norm_eq_abs]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun r ↦ ?_) ?_
  · have hlin : TauCeti.Wkp.iteratedGradient 1 u x r =
        r * TauCeti.Wkp.iteratedGradient 1 u x 1 := by
      simpa using (TauCeti.Wkp.iteratedGradient 1 u x).map_smul r (1 : ℝ)
    rw [hlin, Real.norm_eq_abs, abs_mul, mul_comm, Real.norm_eq_abs]
  · simpa using (TauCeti.Wkp.iteratedGradient 1 u x).le_opNorm (1 : ℝ)

lemma norm_finset_sum_sq_h2_sin {L : ℝ} (hL : 0 < L) (c : ℕ → ℝ) (I : Finset ℕ) :
    ‖∑ n ∈ I, c n • sinModeH2 hL n‖ ^ 2 =
      ∑ n ∈ I, (1 + modeFreq L n ^ 2 + modeFreq L n ^ 4) * c n ^ 2 := by
  rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1,
    norm_iteratedGradient_one_eq_norm_h2Deriv2L]
  have hfo : ‖TauCeti.Wkp.lowerOrder 1 (∑ n ∈ I, c n • sinModeH2 hL n)‖ =
      ‖h2ToH1L L (∑ n ∈ I, c n • sinModeH2 hL n)‖ :=
    congrArg norm ((TauCeti.Wkp.firstOrder_one _).symm.trans (h2ToH1L_apply L _).symm)
  rw [hfo, map_sum, map_sum]
  simp_rw [map_smul, h2ToH1L_sinModeH2 hL, h2Deriv2L_sinModeH2 hL, smul_smul]
  rw [norm_finset_sum_sq_h1_sin hL, norm_finset_sum_sq_of_pairwise_orthog (fun m n hmn ↦ by
      dsimp only; rw [inner_smul_left, inner_smul_right, (orthonormal_sinModeL2 hL).2 hmn]; simp),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [norm_smul, (orthonormal_sinModeL2 hL).1 n, Real.norm_eq_abs, mul_one, sq_abs]; ring

lemma norm_finset_sum_sq_h2_cos {L : ℝ} (hL : 0 < L) (c : ℕ → ℝ) (I : Finset ℕ) :
    ‖∑ n ∈ I, c n • cosModeH2 hL n‖ ^ 2 =
      ∑ n ∈ I, (1 + modeFreq L n ^ 2 + modeFreq L n ^ 4) * c n ^ 2 := by
  rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1,
    norm_iteratedGradient_one_eq_norm_h2Deriv2L]
  have hfo : ‖TauCeti.Wkp.lowerOrder 1 (∑ n ∈ I, c n • cosModeH2 hL n)‖ =
      ‖h2ToH1L L (∑ n ∈ I, c n • cosModeH2 hL n)‖ :=
    congrArg norm ((TauCeti.Wkp.firstOrder_one _).symm.trans (h2ToH1L_apply L _).symm)
  rw [hfo, map_sum, map_sum]
  simp_rw [map_smul, h2ToH1L_cosModeH2 hL, h2Deriv2L_cosModeH2 hL, smul_smul]
  rw [norm_finset_sum_sq_h1_cos hL, norm_finset_sum_sq_of_pairwise_orthog (fun m n hmn ↦ by
      dsimp only; rw [inner_smul_left, inner_smul_right, (orthonormal_cosModeL2 hL).2 hmn]; simp),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [norm_smul, (orthonormal_cosModeL2 hL).1 n, Real.norm_eq_abs, mul_one, sq_abs]; ring

lemma hasSum_sinModeH1 {L : ℝ} (hL : 0 < L) {u : SpaceH1 L} (hu : u ∈ DirichletH1 L) :
    HasSum (fun n : ℕ ↦ ⟪h1ValL L u, sinModeL2 hL n⟫_ℝ • sinModeH1 hL n) u := by
  have hsum : Summable (fun n : ℕ ↦ ⟪h1ValL L u, sinModeL2 hL n⟫_ℝ • sinModeH1 hL n) :=
    (summable_and_tendstoUniformlyOn_of_finset_norm_sq (s := univ)
      (summable_one_add_modeFreq_sq_sin hL hu) (fun _ ↦ by positivity)
      (fun _ _ I ↦ (norm_finset_sum_sq_h1_sin hL _ I).le)).1 0 trivial
  have hval := hsum.hasSum.map (h1ValL L) (h1ValL L).continuous
  simp only [Function.comp_def, map_smul, h1ValL_sinModeH1] at hval
  have hrep := (sinHilbertBasis hL).hasSum_repr (h1ValL L u)
  simp only [HilbertBasis.repr_apply_apply, sinHilbertBasis_apply] at hrep
  have hrep' : HasSum (fun n : ℕ ↦ ⟪h1ValL L u, sinModeL2 hL n⟫_ℝ • sinModeL2 hL n) (h1ValL L u) :=
    hrep.congr_fun fun n ↦ by rw [real_inner_comm]
  have heq : h1ValL L (∑' n, ⟪h1ValL L u, sinModeL2 hL n⟫_ℝ • sinModeH1 hL n) = h1ValL L u :=
    hval.unique hrep'
  have hval_eq : TauCeti.W1p.value (∑' n, ⟪h1ValL L u, sinModeL2 hL n⟫_ℝ • sinModeH1 hL n) =
      TauCeti.W1p.value u := by
    rw [← h1ValL_apply, ← h1ValL_apply]; exact heq
  convert hsum.hasSum using 1
  exact TauCeti.W1p.ext_value hval_eq.symm

lemma hasSum_cosModeH1 {L : ℝ} (hL : 0 < L) {v : SpaceH1 L} (hv : v ∈ MeanZeroH1 L) :
    HasSum (fun n : ℕ ↦ ⟪h1ValL L v, cosModeL2 hL n⟫_ℝ • cosModeH1 hL n) v := by
  have hsum : Summable (fun n : ℕ ↦ ⟪h1ValL L v, cosModeL2 hL n⟫_ℝ • cosModeH1 hL n) :=
    (summable_and_tendstoUniformlyOn_of_finset_norm_sq (s := univ)
      (summable_one_add_modeFreq_sq_cos hL hv) (fun _ ↦ by positivity)
      (fun _ _ I ↦ (norm_finset_sum_sq_h1_cos hL _ I).le)).1 0 trivial
  have hval := hsum.hasSum.map (h1ValL L) (h1ValL L).continuous
  simp only [Function.comp_def, map_smul, h1ValL_cosModeH1] at hval
  have heq : h1ValL L (∑' n, ⟪h1ValL L v, cosModeL2 hL n⟫_ℝ • cosModeH1 hL n) = h1ValL L v :=
    hval.unique (hasSum_cosModeL2 hL (mem_meanZeroH1_iff.mp hv))
  have hval_eq : TauCeti.W1p.value (∑' n, ⟪h1ValL L v, cosModeL2 hL n⟫_ℝ • cosModeH1 hL n) =
      TauCeti.W1p.value v := by
    rw [← h1ValL_apply, ← h1ValL_apply]; exact heq
  convert hsum.hasSum using 1
  exact TauCeti.W1p.ext_value hval_eq.symm

private lemma one_add_sq_add_pow4_le (x : ℝ) :
    1 + x ^ 2 + x ^ 4 ≤ 2 * (1 + x ^ 4) := by
  nlinarith [sq_nonneg (x ^ 2 - 1)]

lemma hasSum_sinModeH2 {L : ℝ} (hL : 0 < L) {u : SpaceH2 L} (hu : u ∈ DirichletH2 L) :
    HasSum (fun n : ℕ ↦ ⟪h2ValL L u, sinModeL2 hL n⟫_ℝ • sinModeH2 hL n) u := by
  have hfin : ∀ I : Finset ℕ,
      ‖∑ n ∈ I, ⟪h2ValL L u, sinModeL2 hL n⟫_ℝ • sinModeH2 hL n‖ ^ 2 ≤
        ∑ n ∈ I, 2 * ((1 + modeFreq L n ^ 4) * ⟪h2ValL L u, sinModeL2 hL n⟫_ℝ ^ 2) := fun I ↦ by
    rw [norm_finset_sum_sq_h2_sin hL]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have hmul := mul_le_mul_of_nonneg_right (one_add_sq_add_pow4_le (modeFreq L n))
      (sq_nonneg ⟪h2ValL L u, sinModeL2 hL n⟫_ℝ)
    linarith only [hmul, show 2 * (1 + modeFreq L n ^ 4) * ⟪h2ValL L u, sinModeL2 hL n⟫_ℝ ^ 2 =
      2 * ((1 + modeFreq L n ^ 4) * ⟪h2ValL L u, sinModeL2 hL n⟫_ℝ ^ 2) by ring]
  have hsum : Summable (fun n : ℕ ↦ ⟪h2ValL L u, sinModeL2 hL n⟫_ℝ • sinModeH2 hL n) :=
    (summable_and_tendstoUniformlyOn_of_finset_norm_sq (s := univ)
      ((summable_one_add_modeFreq_pow4_sin hL hu).mul_left 2) (fun _ ↦ by positivity)
      (fun _ _ I ↦ hfin I)).1 0 trivial
  have hval := hsum.hasSum.map (h2ValL L) (h2ValL L).continuous
  simp only [Function.comp_def, map_smul, h2ValL_sinModeH2 hL] at hval
  have hrep := (sinHilbertBasis hL).hasSum_repr (h2ValL L u)
  simp only [HilbertBasis.repr_apply_apply, sinHilbertBasis_apply] at hrep
  have hrep' : HasSum (fun n : ℕ ↦ ⟪h2ValL L u, sinModeL2 hL n⟫_ℝ • sinModeL2 hL n) (h2ValL L u) :=
    hrep.congr_fun fun n ↦ by rw [real_inner_comm]
  have heq : h2ValL L (∑' n, ⟪h2ValL L u, sinModeL2 hL n⟫_ℝ • sinModeH2 hL n) = h2ValL L u :=
    hval.unique hrep'
  have hval_eq : TauCeti.Wkp.value 2 (∑' n, ⟪h2ValL L u, sinModeL2 hL n⟫_ℝ • sinModeH2 hL n) =
      TauCeti.Wkp.value 2 u := by
    rw [← TauCeti.Wkp.value_firstOrder, ← h2ToH1L_apply, ← h1ValL_apply, ← h2ValL_apply,
      ← TauCeti.Wkp.value_firstOrder, ← h2ToH1L_apply, ← h1ValL_apply, ← h2ValL_apply]
    exact heq
  convert hsum.hasSum using 1
  exact TauCeti.Wkp.ext 2 hval_eq.symm

lemma hasSum_cosModeH2 {L : ℝ} (hL : 0 < L) {v : SpaceH2 L}
    (hv : v ∈ MeanZeroNeumannH2 L) :
    HasSum (fun n : ℕ ↦ ⟪h2ValL L v, cosModeL2 hL n⟫_ℝ • cosModeH2 hL n) v := by
  have hfin : ∀ I : Finset ℕ,
      ‖∑ n ∈ I, ⟪h2ValL L v, cosModeL2 hL n⟫_ℝ • cosModeH2 hL n‖ ^ 2 ≤
        ∑ n ∈ I, 2 * ((1 + modeFreq L n ^ 4) * ⟪h2ValL L v, cosModeL2 hL n⟫_ℝ ^ 2) := fun I ↦ by
    rw [norm_finset_sum_sq_h2_cos hL]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have hmul := mul_le_mul_of_nonneg_right (one_add_sq_add_pow4_le (modeFreq L n))
      (sq_nonneg ⟪h2ValL L v, cosModeL2 hL n⟫_ℝ)
    linarith only [hmul, show 2 * (1 + modeFreq L n ^ 4) * ⟪h2ValL L v, cosModeL2 hL n⟫_ℝ ^ 2 =
      2 * ((1 + modeFreq L n ^ 4) * ⟪h2ValL L v, cosModeL2 hL n⟫_ℝ ^ 2) by ring]
  have hsum : Summable (fun n : ℕ ↦ ⟪h2ValL L v, cosModeL2 hL n⟫_ℝ • cosModeH2 hL n) :=
    (summable_and_tendstoUniformlyOn_of_finset_norm_sq (s := univ)
      ((summable_one_add_modeFreq_pow4_cos hL hv).mul_left 2) (fun _ ↦ by positivity)
      (fun _ _ I ↦ hfin I)).1 0 trivial
  have hval := hsum.hasSum.map (h2ValL L) (h2ValL L).continuous
  simp only [Function.comp_def, map_smul, h2ValL_cosModeH2 hL] at hval
  have hv_mean : h2ValL L v ∈ MeanZeroL2 L := by
    rw [h2ValL_apply]; exact mem_meanZeroH1_iff.mp (mem_meanZeroNeumannH2_iff.mp hv).2
  have heq : h2ValL L (∑' n, ⟪h2ValL L v, cosModeL2 hL n⟫_ℝ • cosModeH2 hL n) = h2ValL L v :=
    hval.unique (hasSum_cosModeL2 hL hv_mean)
  have hval_eq : TauCeti.Wkp.value 2 (∑' n, ⟪h2ValL L v, cosModeL2 hL n⟫_ℝ • cosModeH2 hL n) =
      TauCeti.Wkp.value 2 v := by
    rw [← TauCeti.Wkp.value_firstOrder, ← h2ToH1L_apply, ← h1ValL_apply, ← h2ValL_apply,
      ← TauCeti.Wkp.value_firstOrder, ← h2ToH1L_apply, ← h1ValL_apply, ← h2ValL_apply]
    exact heq
  convert hsum.hasSum using 1
  exact TauCeti.Wkp.ext 2 hval_eq.symm

lemma hasDerivWithinAt_of_tendstoUniformlyOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F G : ℕ → ℝ → E} {f g : ℝ → E}
    (hF_lim : ∀ t ≥ 0, Tendsto (fun N ↦ F N t) atTop (nhds (f t)))
    (hG_unif : ∀ T ≥ 0, TendstoUniformlyOn G g atTop (Icc 0 T))
    (hG_cont : ∀ N, ContinuousOn (G N) (Ici 0))
    (hFG : ∀ N, ∀ t ≥ 0, HasDerivWithinAt (F N) (G N t) (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt f (g t) (Ici 0) t := by
  set T := t + 1
  have hT : 0 ≤ T := by linarith
  have hgc : ContinuousOn g (Icc 0 T) :=
    (hG_unif T hT).continuousOn (Frequently.of_forall fun N ↦ (hG_cont N).mono Icc_subset_Ici_self)
  let gE : ℝ → E := fun x ↦ g (max (min x T) 0)
  have hgE : Continuous gE :=
    hgc.comp_continuous ((continuous_id.min continuous_const).max continuous_const)
      fun x ↦ ⟨le_max_right _ 0, max_le (min_le_right _ _) hT⟩
  have hgE_eq : ∀ x ∈ Icc 0 T, gE x = g x :=
    fun x hx ↦ by simp [gE, min_eq_left hx.2, max_eq_left hx.1]
  have hftc : ∀ τ ∈ Icc 0 T, f τ = f 0 + ∫ s in (0 : ℝ)..τ, gE s := fun τ hτ ↦ by
    have hftcN : ∀ N, F N τ - F N 0 = ∫ s in (0 : ℝ)..τ, G N s := fun N ↦
      (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hτ.1
        (fun x hx ↦ (hFG N x hx.1).continuousWithinAt.mono Icc_subset_Ici_self)
        (fun x hx ↦ (hFG N x hx.1.le).mono fun z (hz : x < z) ↦
          le_of_lt (lt_of_le_of_lt hx.1.le hz))
        (((hG_cont N).mono fun _ (hx : _ ∈ Icc 0 τ) ↦ hx.1).intervalIntegrable_of_Icc
          (μ := volume) hτ.1)).symm
    have hint_lim : Tendsto (fun N ↦ ∫ s in (0 : ℝ)..τ, G N s) atTop
        (nhds (∫ s in (0 : ℝ)..τ, gE s)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp (hG_unif T hT) (ε / (τ + 1))
          (div_pos hε (by linarith [hτ.1])))
      refine ⟨N₀, fun N hN ↦ ?_⟩
      rw [dist_eq_norm, ← intervalIntegral.integral_sub
        (((hG_cont N).mono fun _ (hx : _ ∈ Icc 0 τ) ↦ hx.1).intervalIntegrable_of_Icc
          (μ := volume) hτ.1)
        (hgE.intervalIntegrable 0 τ)]
      have hdiff_int : IntervalIntegrable (fun s ↦ ‖G N s - gE s‖) volume 0 τ :=
        (((hG_cont N).mono fun _ (hx : _ ∈ Icc 0 τ) ↦ hx.1).sub
          hgE.continuousOn).norm.intervalIntegrable_of_Icc hτ.1
      have hmono := (intervalIntegral.norm_integral_le_integral_norm hτ.1).trans
        (intervalIntegral.integral_mono_on hτ.1 hdiff_int
          (intervalIntegrable_const (c := ε / (τ + 1))) fun s hs ↦ ?_)
      · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
        have hlt : τ * (ε / (τ + 1)) < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith [hτ.1])]; nlinarith [hτ.1]
        exact hmono.trans_lt hlt
      · rw [hgE_eq s ⟨hs.1, hs.2.trans hτ.2⟩, ← dist_eq_norm, dist_comm]
        exact (hN₀ N hN s ⟨hs.1, hs.2.trans hτ.2⟩).le
    have hsub : Tendsto (fun N ↦ F N τ - F N 0) atTop (nhds (f τ - f 0)) :=
      (hF_lim τ hτ.1).sub (hF_lim 0 le_rfl)
    have hlim : Tendsto (fun N ↦ F N τ - F N 0) atTop (nhds (∫ s in (0 : ℝ)..τ, gE s)) :=
      hint_lim.congr fun N ↦ (hftcN N).symm
    have hdiff_eq : f τ - f 0 = ∫ s in (0 : ℝ)..τ, gE s :=
      tendsto_nhds_unique hsub hlim
    exact eq_add_of_sub_eq' hdiff_eq
  have hd : HasDerivWithinAt (fun τ ↦ f 0 + ∫ s in (0 : ℝ)..τ, gE s) (g t) (Ici 0) t := by
    have h0 := ((hgE.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt (s := Ici 0)
      ).const_add (f 0)
    simp only [hgE_eq t ⟨ht, by linarith⟩] at h0; exact h0
  have hmem : Icc 0 T ∈ 𝓝[Ici 0] t :=
    mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, show t < T by linarith, fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
  exact hd.congr_of_eventuallyEq (eventually_of_mem hmem hftc)
    (hftc t ⟨ht, by linarith⟩)

/-! ### 3. Global Well-Posedness (Theorem 2.1) and Galerkin Approximation -/

private lemma exists_highMode_index (P : BresseParams) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, 2 * P.l ≤ modeFreq P.L n := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 * P.l * P.L / Real.pi)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [modeFreq_def, le_div_iff₀ P.hL]
  have h1 : (N₀ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn.trans (Nat.le_succ n)
  calc 2 * P.l * P.L = (2 * P.l * P.L / Real.pi) * Real.pi := by
        field_simp [Real.pi_ne_zero]
    _ ≤ ((n + 1 : ℕ) : ℝ) * Real.pi :=
        mul_le_mul_of_nonneg_right (hN₀.trans h1) Real.pi_pos.le

private lemma modeEnergy_zero_le_const_mul (P : BresseParams) (g : ℝ → ℝ) (n : ℕ) (Y₀ : ModeVec) :
    modeEnergy P g n (modeState P g n Y₀) 0 ≤
      (1 / 2 : ℝ) * (P.ρ₁ + P.ρ₂ + P.k₂ + 2 * P.k₃ * (1 + P.l ^ 2) +
        3 * P.k₁ * (1 + P.l ^ 2)) *
        ((1 + modeFreq P.L n ^ 2) * (Y₀ 0 ^ 2 + Y₀ 2 ^ 2 + Y₀ 4 ^ 2) +
          Y₀ 1 ^ 2 + Y₀ 3 ^ 2 + Y₀ 5 ^ 2) := by
  rw [modeEnergy_zero, modeState_zero]
  set lam := modeFreq P.L n
  have h1 : (-lam * Y₀ 4 - P.l * Y₀ 0) ^ 2 ≤ 2 * (1 + P.l ^ 2) *
      ((1 + lam ^ 2) * (Y₀ 0 ^ 2 + Y₀ 4 ^ 2)) := by
    have hsq : (-lam * Y₀ 4 - P.l * Y₀ 0) ^ 2 ≤ 2 * (lam ^ 2 * Y₀ 4 ^ 2 + P.l ^ 2 * Y₀ 0 ^ 2) := by
      nlinarith [sq_nonneg (-lam * Y₀ 4 + P.l * Y₀ 0)]
    have hlam_le : lam ^ 2 ≤ (1 + P.l ^ 2) * (1 + lam ^ 2) := by
      nlinarith [sq_nonneg P.l, sq_nonneg lam]
    have hl_le : P.l ^ 2 ≤ (1 + P.l ^ 2) * (1 + lam ^ 2) := by
      nlinarith [sq_nonneg P.l, sq_nonneg lam]
    have hsum : lam ^ 2 * Y₀ 4 ^ 2 + P.l ^ 2 * Y₀ 0 ^ 2 ≤
        ((1 + P.l ^ 2) * (1 + lam ^ 2)) * (Y₀ 0 ^ 2 + Y₀ 4 ^ 2) := by
      nlinarith [sq_nonneg (Y₀ 0), sq_nonneg (Y₀ 4)]
    linarith
  have h2 : (lam * Y₀ 0 + Y₀ 2 + P.l * Y₀ 4) ^ 2 ≤ 3 * (1 + P.l ^ 2) *
      ((1 + lam ^ 2) * (Y₀ 0 ^ 2 + Y₀ 2 ^ 2 + Y₀ 4 ^ 2)) := by
    have hsq : (lam * Y₀ 0 + Y₀ 2 + P.l * Y₀ 4) ^ 2 ≤
        3 * (lam ^ 2 * Y₀ 0 ^ 2 + Y₀ 2 ^ 2 + P.l ^ 2 * Y₀ 4 ^ 2) := by
      nlinarith [sq_nonneg (lam * Y₀ 0 - Y₀ 2), sq_nonneg (lam * Y₀ 0 - P.l * Y₀ 4),
        sq_nonneg (Y₀ 2 - P.l * Y₀ 4)]
    have h1_le : (1 : ℝ) ≤ (1 + P.l ^ 2) * (1 + lam ^ 2) := by
      nlinarith [sq_nonneg P.l, sq_nonneg lam]
    have hlam_le : lam ^ 2 ≤ (1 + P.l ^ 2) * (1 + lam ^ 2) := by
      nlinarith [sq_nonneg P.l, sq_nonneg lam]
    have hl_le : P.l ^ 2 ≤ (1 + P.l ^ 2) * (1 + lam ^ 2) := by
      nlinarith [sq_nonneg P.l, sq_nonneg lam]
    have hsum : lam ^ 2 * Y₀ 0 ^ 2 + Y₀ 2 ^ 2 + P.l ^ 2 * Y₀ 4 ^ 2 ≤
        ((1 + P.l ^ 2) * (1 + lam ^ 2)) * (Y₀ 0 ^ 2 + Y₀ 2 ^ 2 + Y₀ 4 ^ 2) := by
      nlinarith [sq_nonneg (Y₀ 0), sq_nonneg (Y₀ 2), sq_nonneg (Y₀ 4)]
    linarith
  have hp1 : 0 ≤ P.ρ₁ := P.hρ₁.le; have hp2 : 0 ≤ P.ρ₂ := P.hρ₂.le
  have hk1 : 0 ≤ P.k₁ := P.hk₁.le; have hk2 : 0 ≤ P.k₂ := P.hk₂.le
  have hk3 : 0 ≤ P.k₃ := P.hk₃.le; have hl2 : 0 ≤ P.l ^ 2 := sq_nonneg P.l
  have hlam2 : 0 ≤ lam ^ 2 := sq_nonneg lam
  have hy0 : 0 ≤ Y₀ 0 ^ 2 := sq_nonneg _; have hy1 : 0 ≤ Y₀ 1 ^ 2 := sq_nonneg _
  have hy2 : 0 ≤ Y₀ 2 ^ 2 := sq_nonneg _; have hy3 : 0 ≤ Y₀ 3 ^ 2 := sq_nonneg _
  have hy4 : 0 ≤ Y₀ 4 ^ 2 := sq_nonneg _; have hy5 : 0 ≤ Y₀ 5 ^ 2 := sq_nonneg _
  have ht3 := mul_le_mul_of_nonneg_left h1 hk3
  have ht1 := mul_le_mul_of_nonneg_left h2 hk1
  have ht2 : P.k₂ * (lam * Y₀ 2) ^ 2 ≤
      P.k₂ * ((1 + lam ^ 2) * (Y₀ 0 ^ 2 + Y₀ 2 ^ 2 + Y₀ 4 ^ 2)) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hk2
  have hkin : P.ρ₁ * Y₀ 1 ^ 2 + P.ρ₂ * Y₀ 3 ^ 2 + P.ρ₁ * Y₀ 5 ^ 2 ≤
      (P.ρ₁ + P.ρ₂) * (Y₀ 1 ^ 2 + Y₀ 3 ^ 2 + Y₀ 5 ^ 2) := by nlinarith
  have htot : P.ρ₁ * Y₀ 1 ^ 2 + P.ρ₂ * Y₀ 3 ^ 2 + P.ρ₁ * Y₀ 5 ^ 2 +
      P.k₂ * (lam * Y₀ 2) ^ 2 + P.k₃ * (-lam * Y₀ 4 - P.l * Y₀ 0) ^ 2 +
      P.k₁ * (lam * Y₀ 0 + Y₀ 2 + P.l * Y₀ 4) ^ 2 ≤
      (P.ρ₁ + P.ρ₂ + P.k₂ + 2 * P.k₃ * (1 + P.l ^ 2) + 3 * P.k₁ * (1 + P.l ^ 2)) *
        ((1 + lam ^ 2) * (Y₀ 0 ^ 2 + Y₀ 2 ^ 2 + Y₀ 4 ^ 2) +
          Y₀ 1 ^ 2 + Y₀ 3 ^ 2 + Y₀ 5 ^ 2) := by
    have hd : (P.ρ₁ + P.ρ₂ + P.k₂ + 2 * P.k₃ * (1 + P.l ^ 2) + 3 * P.k₁ * (1 + P.l ^ 2)) *
        ((1 + lam ^ 2) * (Y₀ 0 ^ 2 + Y₀ 2 ^ 2 + Y₀ 4 ^ 2) +
          Y₀ 1 ^ 2 + Y₀ 3 ^ 2 + Y₀ 5 ^ 2) =
        (P.ρ₁ + P.ρ₂) * (Y₀ 1 ^ 2 + Y₀ 3 ^ 2 + Y₀ 5 ^ 2) +
        P.k₂ * ((1 + lam ^ 2) * (Y₀ 0 ^ 2 + Y₀ 2 ^ 2 + Y₀ 4 ^ 2)) +
        P.k₃ * (2 * (1 + P.l ^ 2) * ((1 + lam ^ 2) * (Y₀ 0 ^ 2 + Y₀ 4 ^ 2))) +
        P.k₁ * (3 * (1 + P.l ^ 2) * ((1 + lam ^ 2) * (Y₀ 0 ^ 2 + Y₀ 2 ^ 2 + Y₀ 4 ^ 2))) +
        ((P.ρ₁ + P.ρ₂) * ((1 + lam ^ 2) * (Y₀ 0 ^ 2 + Y₀ 2 ^ 2 + Y₀ 4 ^ 2)) +
          (P.k₂ + 2 * P.k₃ * (1 + P.l ^ 2) + 3 * P.k₁ * (1 + P.l ^ 2)) *
            (Y₀ 1 ^ 2 + Y₀ 3 ^ 2 + Y₀ 5 ^ 2) +
          P.k₃ * (2 * (1 + P.l ^ 2) * ((1 + lam ^ 2) * Y₀ 2 ^ 2))) := by ring
    have hrem : 0 ≤ (P.ρ₁ + P.ρ₂) * ((1 + lam ^ 2) * (Y₀ 0 ^ 2 + Y₀ 2 ^ 2 + Y₀ 4 ^ 2)) +
        (P.k₂ + 2 * P.k₃ * (1 + P.l ^ 2) + 3 * P.k₁ * (1 + P.l ^ 2)) *
          (Y₀ 1 ^ 2 + Y₀ 3 ^ 2 + Y₀ 5 ^ 2) +
        P.k₃ * (2 * (1 + P.l ^ 2) * ((1 + lam ^ 2) * Y₀ 2 ^ 2)) := by positivity
    linarith
  linarith

lemma exists_weak_mode_domination {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {Y₀ : ℕ → ModeVec}
    (hY₀ : Summable fun n ↦ (1 + modeFreq P.L n ^ 2) * (Y₀ n 0 ^ 2 + Y₀ n 2 ^ 2 + Y₀ n 4 ^ 2) +
      Y₀ n 1 ^ 2 + Y₀ n 3 ^ 2 + Y₀ n 5 ^ 2) (T : ℝ) :
    ∃ M : ℕ → ℝ, Summable M ∧ (∀ n, 0 ≤ M n) ∧
      ∀ t ∈ Icc 0 T, ∀ n,
        (1 + modeFreq P.L n ^ 2) *
            (modeState P g n (Y₀ n) t 0 ^ 2 + modeState P g n (Y₀ n) t 2 ^ 2 +
              modeState P g n (Y₀ n) t 4 ^ 2) +
          modeState P g n (Y₀ n) t 1 ^ 2 + modeState P g n (Y₀ n) t 3 ^ 2 +
          modeState P g n (Y₀ n) t 5 ^ 2 ≤ M n := by
  obtain ⟨c, hc, hcoerc⟩ := exists_highMode_coercivity hA1
  obtain ⟨N₀, hN₀⟩ := exists_highMode_index P
  set C₀ := (1 / 2 : ℝ) * (P.ρ₁ + P.ρ₂ + P.k₂ + 2 * P.k₃ * (1 + P.l ^ 2) +
    3 * P.k₁ * (1 + P.l ^ 2))
  have hC₀ : 0 ≤ C₀ := by
    have := P.hρ₁; have := P.hρ₂; have := P.hk₁; have := P.hk₂; have := P.hk₃
    dsimp only [C₀]; positivity
  let F : ℕ → ℝ → ℝ := fun n t ↦
    (1 + modeFreq P.L n ^ 2) *
      (modeState P g n (Y₀ n) t 0 ^ 2 + modeState P g n (Y₀ n) t 2 ^ 2 +
        modeState P g n (Y₀ n) t 4 ^ 2) +
    modeState P g n (Y₀ n) t 1 ^ 2 + modeState P g n (Y₀ n) t 3 ^ 2 + modeState P g n (Y₀ n) t 5 ^ 2
  have hF_nn : ∀ n t, 0 ≤ F n t := fun n t ↦ by dsimp [F]; positivity
  have hF_cont : ∀ n, Continuous (F n) := fun n ↦ by
    have hY := continuous_modeState P hA1.continuousOn n (Y₀ n)
    have hc : ∀ i : Fin 6, Continuous (fun t ↦ modeState P g n (Y₀ n) t i) :=
      fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hY
    dsimp [F]; fun_prop
  have hB_ex : ∀ n, ∃ B ≥ 0, ∀ t ∈ Icc 0 T, F n t ≤ B := fun n ↦ by
    obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hF_cont n).continuousOn
    exact ⟨max B₀ 0, le_max_right _ _, fun t ht ↦
      ((Real.norm_of_nonneg (hF_nn n t)) ▸ hB₀ t ht).trans (le_max_left _ _)⟩
  let lowB : ℕ → ℝ := fun n ↦ if n < N₀ then (hB_ex n).choose else 0
  let highB : ℕ → ℝ := fun n ↦ (C₀ / c) *
    ((1 + modeFreq P.L n ^ 2) * (Y₀ n 0 ^ 2 + Y₀ n 2 ^ 2 + Y₀ n 4 ^ 2) +
      Y₀ n 1 ^ 2 + Y₀ n 3 ^ 2 + Y₀ n 5 ^ 2)
  have hhigh_nn : ∀ n, 0 ≤ highB n := fun n ↦
    mul_nonneg (div_nonneg hC₀ hc.le) (by positivity)
  refine ⟨fun n ↦ lowB n + highB n, ?_, fun n ↦ ?_, fun t ht n ↦ ?_⟩
  · have hlow_sum : Summable lowB := summable_of_ne_finset_zero (s := Finset.range N₀)
      fun n hn ↦ by simp [lowB, Finset.mem_range.not.mp hn]
    exact hlow_sum.add (hY₀.mul_left (C₀ / c))
  · have h1 : 0 ≤ lowB n := by
      dsimp [lowB]; split_ifs
      · exact (hB_ex n).choose_spec.1
      · exact le_rfl
    linarith [hhigh_nn n]
  · by_cases hn : n < N₀
    · have hle : F n t ≤ lowB n := by
        simpa [lowB, hn] using (hB_ex n).choose_spec.2 t ht
      linarith [hhigh_nn n]
    · have hge : N₀ ≤ n := Nat.not_lt.mp hn
      have hlow_nn : 0 ≤ lowB n := by simp [lowB, hn]
      have h1 := hcoerc n (hN₀ n hge) (modeState P g n (Y₀ n)) ht.1
      have h2 := modeEnergy_le_modeEnergy_zero hA1 n (Y₀ n) ht.1
      have h3 := modeEnergy_zero_le_const_mul P g n (Y₀ n)
      have h4 : F n t ≤ highB n := by
        dsimp [highB, C₀] at *; rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
      linarith

private lemma quad_freq_sq_le (lam a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * lam ^ 2 + b) ^ 2 * c ^ 2 ≤ 2 * (a + b) ^ 2 * ((1 + lam ^ 4) * c ^ 2) := by
  have hlin : a * lam ^ 2 + b ≤ (a + b) * (lam ^ 2 + 1) := by nlinarith [sq_nonneg lam]
  have hsq1 : (a * lam ^ 2 + b) ^ 2 ≤ (a + b) ^ 2 * (lam ^ 2 + 1) ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hlin 2).trans_eq (by ring)
  have hsq2 : (lam ^ 2 + 1) ^ 2 ≤ 2 * (1 + lam ^ 4) := by
    nlinarith [sq_nonneg (lam ^ 2 - 1)]
  calc (a * lam ^ 2 + b) ^ 2 * c ^ 2
      ≤ ((a + b) ^ 2 * (lam ^ 2 + 1) ^ 2) * c ^ 2 :=
        mul_le_mul_of_nonneg_right hsq1 (sq_nonneg c)
    _ ≤ ((a + b) ^ 2 * (2 * (1 + lam ^ 4))) * c ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq2 (sq_nonneg (a + b))) (sq_nonneg c)
    _ = 2 * (a + b) ^ 2 * ((1 + lam ^ 4) * c ^ 2) := by ring

private lemma sq_sum3_le_four (x y z : ℝ) :
    (x + y + z) ^ 2 ≤ 4 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x),
    sq_nonneg x, sq_nonneg y, sq_nonneg z]

private lemma sq_sum4_le_four (w x y z : ℝ) :
    (w + x + y + z) ^ 2 ≤ 4 * (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (w - x), sq_nonneg (w - y), sq_nonneg (w - z),
    sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]

private lemma modeRHS_one_sq_le {P : BresseParams} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (n : ℕ) {Y : ℝ → ModeVec} (hY : Continuous Y)
    {t M : ℝ} (hM : 0 ≤ M)
    (hlam4_0 : (1 + modeFreq P.L n ^ 4) * Y t 0 ^ 2 ≤ 2 * M)
    (hlam2_2 : modeFreq P.L n ^ 2 * Y t 2 ^ 2 ≤ M)
    (hlam2_4 : modeFreq P.L n ^ 2 * Y t 4 ^ 2 ≤ M) :
    modeRHS P g n Y t 1 ^ 2 ≤
      (16 * ((P.k₁ + P.l ^ 2 * P.k₃) ^ 2 + P.k₁ ^ 2 + (P.l * (P.k₁ + P.k₃)) ^ 2) /
        P.ρ₁ ^ 2) * M := by
  rw [modeRHS_one_eq P hg n hY t, div_pow, div_le_iff₀ (sq_pos_of_pos P.hρ₁)]
  set lam := modeFreq P.L n
  have b0 : (-(P.k₁ * lam ^ 2 + P.l ^ 2 * P.k₃) * Y t 0) ^ 2 ≤
      4 * (P.k₁ + P.l ^ 2 * P.k₃) ^ 2 * M := by
    have hp := (quad_freq_sq_le lam P.k₁ (P.l ^ 2 * P.k₃) (Y t 0) P.hk₁.le
      (mul_nonneg (sq_nonneg P.l) P.hk₃.le)).trans
      (mul_le_mul_of_nonneg_left hlam4_0 (mul_nonneg zero_le_two (sq_nonneg _)))
    linarith only [hp, show (P.k₁ * lam ^ 2 + P.l ^ 2 * P.k₃) ^ 2 * Y t 0 ^ 2 =
      (-(P.k₁ * lam ^ 2 + P.l ^ 2 * P.k₃) * Y t 0) ^ 2 by ring,
      show 2 * (P.k₁ + P.l ^ 2 * P.k₃) ^ 2 * (2 * M) =
      4 * (P.k₁ + P.l ^ 2 * P.k₃) ^ 2 * M by ring]
  have b2 : (-(P.k₁ * lam * Y t 2)) ^ 2 ≤ P.k₁ ^ 2 * M := by
    have hp := mul_le_mul_of_nonneg_left hlam2_2 (sq_nonneg P.k₁)
    linarith only [hp, show (-(P.k₁ * lam * Y t 2)) ^ 2 =
      P.k₁ ^ 2 * (lam ^ 2 * Y t 2 ^ 2) by ring]
  have b4 : (-(P.l * (P.k₁ + P.k₃) * lam * Y t 4)) ^ 2 ≤
      (P.l * (P.k₁ + P.k₃)) ^ 2 * M := by
    have hp := mul_le_mul_of_nonneg_left hlam2_4 (sq_nonneg (P.l * (P.k₁ + P.k₃)))
    linarith only [hp, show (-(P.l * (P.k₁ + P.k₃) * lam * Y t 4)) ^ 2 =
      (P.l * (P.k₁ + P.k₃)) ^ 2 * (lam ^ 2 * Y t 4 ^ 2) by ring]
  have hs := sq_sum3_le_four (-(P.k₁ * lam ^ 2 + P.l ^ 2 * P.k₃) * Y t 0)
    (-(P.k₁ * lam * Y t 2)) (-(P.l * (P.k₁ + P.k₃) * lam * Y t 4))
  have hp0 : 0 ≤ P.k₁ ^ 2 * M := mul_nonneg (sq_nonneg _) hM
  have hp1 : 0 ≤ (P.l * (P.k₁ + P.k₃)) ^ 2 * M := mul_nonneg (sq_nonneg _) hM
  have hrhs : (16 * ((P.k₁ + P.l ^ 2 * P.k₃) ^ 2 + P.k₁ ^ 2 +
      (P.l * (P.k₁ + P.k₃)) ^ 2) / P.ρ₁ ^ 2) * M * P.ρ₁ ^ 2 =
      16 * ((P.k₁ + P.l ^ 2 * P.k₃) ^ 2 + P.k₁ ^ 2 +
        (P.l * (P.k₁ + P.k₃)) ^ 2) * M := by
    field_simp [P.hρ₁.ne']
  rw [hrhs]
  have hrew : (-(P.k₁ * lam ^ 2 + P.l ^ 2 * P.k₃) * Y t 0 - P.k₁ * lam * Y t 2 -
      P.l * (P.k₁ + P.k₃) * lam * Y t 4) ^ 2 =
      (-(P.k₁ * lam ^ 2 + P.l ^ 2 * P.k₃) * Y t 0 + (-(P.k₁ * lam * Y t 2)) +
        (-(P.l * (P.k₁ + P.k₃) * lam * Y t 4))) ^ 2 := by ring
  rw [hrew]
  linarith [hs, add_le_add (add_le_add b0 b2) b4, hp0, hp1]

private lemma modeMem_sq_le {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) (n : ℕ) {Y : ℝ → ModeVec} (hY : Continuous Y)
    {t M : ℝ} (ht : 0 ≤ t) (hM : 0 ≤ M)
    (hlam4_s2 : ∀ s ∈ Icc 0 t, modeFreq P.L n ^ 4 * Y s 2 ^ 2 ≤ M) :
    (modeFreq P.L n ^ 2 * ∫ s in (0 : ℝ)..t, g (t - s) * Y s 2) ^ 2 ≤
      (kernelMass g) ^ 2 * M := by
  set lam := modeFreq P.L n
  have hA_le : ∫ s in (0 : ℝ)..t, g (t - s) ≤ kernelMass g := by
    have hsub := intervalIntegral.integral_comp_sub_left g t (a := 0) (b := t)
    simp only [sub_self, sub_zero] at hsub
    rw [hsub]; exact integral_kernel_le_kernelMass hA1 ht
  have hg_sub : ContinuousOn (fun s ↦ g (t - s)) (Icc 0 t) :=
    hA1.continuousOn.comp (continuousOn_const.sub continuousOn_id) fun _ hs ↦ sub_nonneg.mpr hs.2
  have hsup_y : ∀ s ∈ Icc 0 t, lam ^ 2 * |Y s 2| ≤ Real.sqrt M := fun s hs ↦ by
    have hsq : (lam ^ 2 * |Y s 2|) ^ 2 ≤ M := by
      have hid : (lam ^ 2 * |Y s 2|) ^ 2 = lam ^ 4 * Y s 2 ^ 2 := by rw [mul_pow, sq_abs]; ring
      linarith only [hlam4_s2 s hs, hid]
    rw [← Real.sqrt_sq (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
    exact Real.sqrt_le_sqrt hsq
  have habs : |lam ^ 2 * ∫ s in (0 : ℝ)..t, g (t - s) * Y s 2| ≤
      kernelMass g * Real.sqrt M := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hint_abs : |∫ s in (0 : ℝ)..t, g (t - s) * Y s 2| ≤
        ∫ s in (0 : ℝ)..t, |g (t - s) * Y s 2| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := fun s ↦ g (t - s) * Y s 2) ht
    have hcont_l : ContinuousOn (fun s ↦ lam ^ 2 * ‖g (t - s) * Y s 2‖) (Icc 0 t) :=
      ((hg_sub.mul (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 6)).continuous.comp hY
        ).continuousOn)).norm).const_mul (lam ^ 2)
    have hcont_r : ContinuousOn (fun s ↦ g (t - s) * Real.sqrt M) (Icc 0 t) :=
      hg_sub.mul_const (Real.sqrt M)
    have hmono := intervalIntegral.integral_mono_on ht
      (hcont_l.intervalIntegrable_of_Icc (μ := volume) ht)
      (hcont_r.intervalIntegrable_of_Icc (μ := volume) ht) fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hA1.nonneg _ (sub_nonneg.mpr hs.2))]
        have : lam ^ 2 * (g (t - s) * |Y s 2|) = g (t - s) * (lam ^ 2 * |Y s 2|) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (hsup_y s hs) (hA1.nonneg _ (sub_nonneg.mpr hs.2))
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const] at hmono
    calc lam ^ 2 * |∫ s in (0 : ℝ)..t, g (t - s) * Y s 2|
        ≤ lam ^ 2 * ∫ s in (0 : ℝ)..t, |g (t - s) * Y s 2| :=
          mul_le_mul_of_nonneg_left hint_abs (sq_nonneg _)
      _ ≤ (∫ s in (0 : ℝ)..t, g (t - s)) * Real.sqrt M := hmono
      _ ≤ kernelMass g * Real.sqrt M :=
          mul_le_mul_of_nonneg_right hA_le (Real.sqrt_nonneg _)
  have hpow := pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hM] at hpow
  linarith only [hpow, show (lam ^ 2 * ∫ s in (0 : ℝ)..t, g (t - s) * Y s 2) ^ 2 =
    (lam ^ 2) ^ 2 * (∫ s in (0 : ℝ)..t, g (t - s) * Y s 2) ^ 2 by ring]

private lemma modeRHS_three_sq_le {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) (n : ℕ) {Y : ℝ → ModeVec} (hY : Continuous Y)
    {t M : ℝ} (ht : 0 ≤ t) (hM : 0 ≤ M)
    (hlam2_0 : modeFreq P.L n ^ 2 * Y t 0 ^ 2 ≤ M)
    (hlam4_2 : (1 + modeFreq P.L n ^ 4) * Y t 2 ^ 2 ≤ 2 * M)
    (h0_4 : Y t 4 ^ 2 ≤ M)
    (hlam4_s2 : ∀ s ∈ Icc 0 t, modeFreq P.L n ^ 4 * Y s 2 ^ 2 ≤ M) :
    modeRHS P g n Y t 3 ^ 2 ≤
      (16 * (P.k₁ ^ 2 + (P.k₂ + P.k₁) ^ 2 + (P.l * P.k₁) ^ 2 + (kernelMass g) ^ 2) /
        P.ρ₂ ^ 2) * M := by
  rw [modeRHS_three_eq P hA1.continuousOn n hY ht, div_mul_eq_mul_div, ← add_div, div_pow,
    div_le_iff₀ (sq_pos_of_pos P.hρ₂)]
  set lam := modeFreq P.L n
  have b0 : (-P.k₁ * lam * Y t 0) ^ 2 ≤ P.k₁ ^ 2 * M := by
    have hp := mul_le_mul_of_nonneg_left hlam2_0 (sq_nonneg P.k₁)
    linarith only [hp, show (-P.k₁ * lam * Y t 0) ^ 2 = P.k₁ ^ 2 * (lam ^ 2 * Y t 0 ^ 2) by ring]
  have b2 : (-(P.k₂ * lam ^ 2 + P.k₁) * Y t 2) ^ 2 ≤ 4 * (P.k₂ + P.k₁) ^ 2 * M := by
    have hp := (quad_freq_sq_le lam P.k₂ P.k₁ (Y t 2) P.hk₂.le P.hk₁.le).trans
      (mul_le_mul_of_nonneg_left hlam4_2 (mul_nonneg zero_le_two (sq_nonneg _)))
    linarith only [hp, show (P.k₂ * lam ^ 2 + P.k₁) ^ 2 * Y t 2 ^ 2 =
      (-(P.k₂ * lam ^ 2 + P.k₁) * Y t 2) ^ 2 by ring,
      show 2 * (P.k₂ + P.k₁) ^ 2 * (2 * M) = 4 * (P.k₂ + P.k₁) ^ 2 * M by ring]
  have b4 : (-(P.l * P.k₁ * Y t 4)) ^ 2 ≤ (P.l * P.k₁) ^ 2 * M := by
    have hp := mul_le_mul_of_nonneg_left h0_4 (sq_nonneg (P.l * P.k₁))
    linarith only [hp, show (-(P.l * P.k₁ * Y t 4)) ^ 2 = (P.l * P.k₁) ^ 2 * Y t 4 ^ 2 by ring]
  have hmem := modeMem_sq_le hA1 n hY ht hM hlam4_s2
  have hs := sq_sum4_le_four (-P.k₁ * lam * Y t 0) (-(P.k₂ * lam ^ 2 + P.k₁) * Y t 2)
    (-(P.l * P.k₁ * Y t 4)) (lam ^ 2 * ∫ s in (0 : ℝ)..t, g (t - s) * Y s 2)
  have hp0 : 0 ≤ P.k₁ ^ 2 * M := mul_nonneg (sq_nonneg _) hM
  have hp1 : 0 ≤ (P.l * P.k₁) ^ 2 * M := mul_nonneg (sq_nonneg _) hM
  have hp2 : 0 ≤ (kernelMass g) ^ 2 * M := mul_nonneg (sq_nonneg _) hM
  have hrhs : (16 * (P.k₁ ^ 2 + (P.k₂ + P.k₁) ^ 2 + (P.l * P.k₁) ^ 2 + (kernelMass g) ^ 2) /
      P.ρ₂ ^ 2) * M * P.ρ₂ ^ 2 =
      16 * (P.k₁ ^ 2 + (P.k₂ + P.k₁) ^ 2 + (P.l * P.k₁) ^ 2 + (kernelMass g) ^ 2) * M := by
    field_simp [P.hρ₂.ne']
  rw [hrhs]
  have hrew : (-P.k₁ * lam * Y t 0 - (P.k₂ * lam ^ 2 + P.k₁) * Y t 2 -
      P.l * P.k₁ * Y t 4 + lam ^ 2 * ∫ s in (0 : ℝ)..t, g (t - s) * Y s 2) ^ 2 =
      (-P.k₁ * lam * Y t 0 + (-(P.k₂ * lam ^ 2 + P.k₁) * Y t 2) +
        (-(P.l * P.k₁ * Y t 4)) + lam ^ 2 * ∫ s in (0 : ℝ)..t, g (t - s) * Y s 2) ^ 2 := by ring
  rw [hrew]
  linarith [hs, add_le_add (add_le_add (add_le_add b0 b2) b4) hmem, hp0, hp1, hp2]

private lemma modeRHS_five_sq_le {P : BresseParams} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (n : ℕ) {Y : ℝ → ModeVec} (hY : Continuous Y)
    {t M : ℝ} (hM : 0 ≤ M)
    (hlam2_0 : modeFreq P.L n ^ 2 * Y t 0 ^ 2 ≤ M)
    (h0_2 : Y t 2 ^ 2 ≤ M)
    (hlam4_4 : (1 + modeFreq P.L n ^ 4) * Y t 4 ^ 2 ≤ 2 * M) :
    modeRHS P g n Y t 5 ^ 2 ≤
      (16 * ((P.l * (P.k₁ + P.k₃)) ^ 2 + (P.l * P.k₁) ^ 2 + (P.k₃ + P.l ^ 2 * P.k₁) ^ 2) /
        P.ρ₁ ^ 2) * M := by
  rw [modeRHS_five_eq P hg n hY t, div_pow, div_le_iff₀ (sq_pos_of_pos P.hρ₁)]
  set lam := modeFreq P.L n
  have b0 : (-P.l * (P.k₁ + P.k₃) * lam * Y t 0) ^ 2 ≤ (P.l * (P.k₁ + P.k₃)) ^ 2 * M := by
    have hp := mul_le_mul_of_nonneg_left hlam2_0 (sq_nonneg (P.l * (P.k₁ + P.k₃)))
    linarith only [hp, show (-P.l * (P.k₁ + P.k₃) * lam * Y t 0) ^ 2 =
      (P.l * (P.k₁ + P.k₃)) ^ 2 * (lam ^ 2 * Y t 0 ^ 2) by ring]
  have b2 : (-(P.l * P.k₁ * Y t 2)) ^ 2 ≤ (P.l * P.k₁) ^ 2 * M := by
    have hp := mul_le_mul_of_nonneg_left h0_2 (sq_nonneg (P.l * P.k₁))
    linarith only [hp, show (-(P.l * P.k₁ * Y t 2)) ^ 2 = (P.l * P.k₁) ^ 2 * Y t 2 ^ 2 by ring]
  have b4 : (-(P.k₃ * lam ^ 2 + P.l ^ 2 * P.k₁) * Y t 4) ^ 2 ≤
      4 * (P.k₃ + P.l ^ 2 * P.k₁) ^ 2 * M := by
    have hp := (quad_freq_sq_le lam P.k₃ (P.l ^ 2 * P.k₁) (Y t 4) P.hk₃.le
      (mul_nonneg (sq_nonneg P.l) P.hk₁.le)).trans
      (mul_le_mul_of_nonneg_left hlam4_4 (mul_nonneg zero_le_two (sq_nonneg _)))
    linarith only [hp, show (P.k₃ * lam ^ 2 + P.l ^ 2 * P.k₁) ^ 2 * Y t 4 ^ 2 =
      (-(P.k₃ * lam ^ 2 + P.l ^ 2 * P.k₁) * Y t 4) ^ 2 by ring,
      show 2 * (P.k₃ + P.l ^ 2 * P.k₁) ^ 2 * (2 * M) =
      4 * (P.k₃ + P.l ^ 2 * P.k₁) ^ 2 * M by ring]
  have hs := sq_sum3_le_four (-P.l * (P.k₁ + P.k₃) * lam * Y t 0)
    (-(P.l * P.k₁ * Y t 2)) (-(P.k₃ * lam ^ 2 + P.l ^ 2 * P.k₁) * Y t 4)
  have hp0 : 0 ≤ (P.l * (P.k₁ + P.k₃)) ^ 2 * M := mul_nonneg (sq_nonneg _) hM
  have hp1 : 0 ≤ (P.l * P.k₁) ^ 2 * M := mul_nonneg (sq_nonneg _) hM
  have hrhs : (16 * ((P.l * (P.k₁ + P.k₃)) ^ 2 + (P.l * P.k₁) ^ 2 +
      (P.k₃ + P.l ^ 2 * P.k₁) ^ 2) / P.ρ₁ ^ 2) * M * P.ρ₁ ^ 2 =
      16 * ((P.l * (P.k₁ + P.k₃)) ^ 2 + (P.l * P.k₁) ^ 2 +
        (P.k₃ + P.l ^ 2 * P.k₁) ^ 2) * M := by
    field_simp [P.hρ₁.ne']
  rw [hrhs]
  have hrew : (-P.l * (P.k₁ + P.k₃) * lam * Y t 0 - P.l * P.k₁ * Y t 2 -
      (P.k₃ * lam ^ 2 + P.l ^ 2 * P.k₁) * Y t 4) ^ 2 =
      (-P.l * (P.k₁ + P.k₃) * lam * Y t 0 + (-(P.l * P.k₁ * Y t 2)) +
        (-(P.k₃ * lam ^ 2 + P.l ^ 2 * P.k₁) * Y t 4)) ^ 2 := by ring
  rw [hrew]
  linarith [hs, add_le_add (add_le_add b0 b2) b4, hp0, hp1]

private lemma modeVec_smul_apply (c : ℝ) (v : ModeVec) (i : Fin 6) :
    (c • v).ofLp i = c * v.ofLp i := rfl

private lemma one_add_sq_le_two_mul (x : ℝ) : 1 + x ^ 2 ≤ 2 * (1 + x ^ 4) := by
  nlinarith [sq_nonneg (x ^ 2 - 1)]

private lemma sq_add_pow4_le (x : ℝ) : x ^ 2 + x ^ 4 ≤ 2 * (1 + x ^ 4) := by
  nlinarith [sq_nonneg (x ^ 2 - 1)]

lemma exists_strong_mode_domination {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {Y₀ : ℕ → ModeVec}
    (hY₀ : Summable fun n ↦
      (1 + modeFreq P.L n ^ 4) * (Y₀ n 0 ^ 2 + Y₀ n 2 ^ 2 + Y₀ n 4 ^ 2) +
        (1 + modeFreq P.L n ^ 2) * (Y₀ n 1 ^ 2 + Y₀ n 3 ^ 2 + Y₀ n 5 ^ 2)) (T : ℝ) :
    ∃ M : ℕ → ℝ, Summable M ∧ (∀ n, 0 ≤ M n) ∧
      ∀ t ∈ Icc 0 T, ∀ n,
        (1 + modeFreq P.L n ^ 4) *
            (modeState P g n (Y₀ n) t 0 ^ 2 + modeState P g n (Y₀ n) t 2 ^ 2 +
              modeState P g n (Y₀ n) t 4 ^ 2) +
          (1 + modeFreq P.L n ^ 2) *
            (modeState P g n (Y₀ n) t 1 ^ 2 + modeState P g n (Y₀ n) t 3 ^ 2 +
              modeState P g n (Y₀ n) t 5 ^ 2) +
          (modeRHS P g n (modeState P g n (Y₀ n)) t 1 ^ 2 +
            modeRHS P g n (modeState P g n (Y₀ n)) t 3 ^ 2 +
            modeRHS P g n (modeState P g n (Y₀ n)) t 5 ^ 2) ≤ M n := by
  have hY₀_weak : Summable fun n ↦
      (1 + modeFreq P.L n ^ 2) * (Y₀ n 0 ^ 2 + Y₀ n 2 ^ 2 + Y₀ n 4 ^ 2) +
        Y₀ n 1 ^ 2 + Y₀ n 3 ^ 2 + Y₀ n 5 ^ 2 :=
    (hY₀.mul_left 2).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
      have h1 := mul_le_mul_of_nonneg_right (one_add_sq_le_two_mul (modeFreq P.L n))
        (by positivity : 0 ≤ Y₀ n 0 ^ 2 + Y₀ n 2 ^ 2 + Y₀ n 4 ^ 2)
      have h2 := mul_le_mul_of_nonneg_right
        (by linarith [sq_nonneg (modeFreq P.L n)] : (1 : ℝ) ≤ 2 * (1 + modeFreq P.L n ^ 2))
        (by positivity : 0 ≤ Y₀ n 1 ^ 2 + Y₀ n 3 ^ 2 + Y₀ n 5 ^ 2)
      linarith
  have hY₀_scaled : Summable fun n ↦
      (1 + modeFreq P.L n ^ 2) *
          ((modeFreq P.L n • Y₀ n) 0 ^ 2 + (modeFreq P.L n • Y₀ n) 2 ^ 2 +
            (modeFreq P.L n • Y₀ n) 4 ^ 2) +
        (modeFreq P.L n • Y₀ n) 1 ^ 2 + (modeFreq P.L n • Y₀ n) 3 ^ 2 +
        (modeFreq P.L n • Y₀ n) 5 ^ 2 :=
    (hY₀.mul_left 2).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
      simp only [modeVec_smul_apply]
      have hid : (1 + modeFreq P.L n ^ 2) *
          ((modeFreq P.L n * Y₀ n 0) ^ 2 + (modeFreq P.L n * Y₀ n 2) ^ 2 +
            (modeFreq P.L n * Y₀ n 4) ^ 2) +
          (modeFreq P.L n * Y₀ n 1) ^ 2 + (modeFreq P.L n * Y₀ n 3) ^ 2 +
          (modeFreq P.L n * Y₀ n 5) ^ 2 =
          (modeFreq P.L n ^ 2 + modeFreq P.L n ^ 4) * (Y₀ n 0 ^ 2 + Y₀ n 2 ^ 2 + Y₀ n 4 ^ 2) +
            modeFreq P.L n ^ 2 * (Y₀ n 1 ^ 2 + Y₀ n 3 ^ 2 + Y₀ n 5 ^ 2) := by ring
      rw [hid]
      have h1 := mul_le_mul_of_nonneg_right (sq_add_pow4_le (modeFreq P.L n))
        (by positivity : 0 ≤ Y₀ n 0 ^ 2 + Y₀ n 2 ^ 2 + Y₀ n 4 ^ 2)
      have h2 := mul_le_mul_of_nonneg_right
        (by linarith [sq_nonneg (modeFreq P.L n)] :
          modeFreq P.L n ^ 2 ≤ 2 * (1 + modeFreq P.L n ^ 2))
        (by positivity : 0 ≤ Y₀ n 1 ^ 2 + Y₀ n 3 ^ 2 + Y₀ n 5 ^ 2)
      linarith
  obtain ⟨M₁, hM₁_s, hM₁_nn, hM₁⟩ := exists_weak_mode_domination hA1 hY₀_weak T
  obtain ⟨M₂, hM₂_s, hM₂_nn, hM₂⟩ := exists_weak_mode_domination hA1 hY₀_scaled T
  set K_rhs := 16 * ((P.k₁ + P.l ^ 2 * P.k₃) ^ 2 + P.k₁ ^ 2 +
    (P.l * (P.k₁ + P.k₃)) ^ 2) / P.ρ₁ ^ 2 +
    16 * (P.k₁ ^ 2 + (P.k₂ + P.k₁) ^ 2 + (P.l * P.k₁) ^ 2 +
      (kernelMass g) ^ 2) / P.ρ₂ ^ 2 +
    16 * ((P.l * (P.k₁ + P.k₃)) ^ 2 + (P.l * P.k₁) ^ 2 +
      (P.k₃ + P.l ^ 2 * P.k₁) ^ 2) / P.ρ₁ ^ 2 + 2
  refine ⟨fun n ↦ K_rhs * (M₁ n + M₂ n), (hM₁_s.add hM₂_s).mul_left K_rhs,
    fun n ↦ mul_nonneg (by positivity) (add_nonneg (hM₁_nn n) (hM₂_nn n)), fun t ht n ↦ ?_⟩
  set Y := modeState P g n (Y₀ n)
  set lam := modeFreq P.L n
  have hY_cont := continuous_modeState P hA1.continuousOn n (Y₀ n)
  have hB_s : ∀ s ∈ Icc 0 t,
      (1 + lam ^ 2) * ((Y s).ofLp 0 ^ 2 + (Y s).ofLp 2 ^ 2 + (Y s).ofLp 4 ^ 2) +
        (Y s).ofLp 1 ^ 2 + (Y s).ofLp 3 ^ 2 + (Y s).ofLp 5 ^ 2 ≤ M₁ n ∧
      (1 + lam ^ 2) *
        ((lam * (Y s).ofLp 0) ^ 2 + (lam * (Y s).ofLp 2) ^ 2 + (lam * (Y s).ofLp 4) ^ 2) +
        (lam * (Y s).ofLp 1) ^ 2 + (lam * (Y s).ofLp 3) ^ 2 +
        (lam * (Y s).ofLp 5) ^ 2 ≤ M₂ n := fun s hs ↦ by
    refine ⟨hM₁ s ⟨hs.1, hs.2.trans ht.2⟩ n, ?_⟩
    have bs2 : (1 + lam ^ 2) *
        ((modeState P g n (lam • Y₀ n) s).ofLp 0 ^ 2 +
          (modeState P g n (lam • Y₀ n) s).ofLp 2 ^ 2 +
          (modeState P g n (lam • Y₀ n) s).ofLp 4 ^ 2) +
        (modeState P g n (lam • Y₀ n) s).ofLp 1 ^ 2 +
        (modeState P g n (lam • Y₀ n) s).ofLp 3 ^ 2 +
        (modeState P g n (lam • Y₀ n) s).ofLp 5 ^ 2 ≤ M₂ n :=
      hM₂ s ⟨hs.1, hs.2.trans ht.2⟩ n
    have hsc_s := modeState_smul P hA1.continuousOn n lam (Y₀ n) hs.1
    have bs2_eq : ∀ i : Fin 6, (modeState P g n (lam • Y₀ n) s).ofLp i = lam * (Y s).ofLp i :=
      fun i ↦ congrArg (fun V : ModeVec ↦ V.ofLp i) hsc_s
    simp only [bs2_eq] at bs2
    exact bs2
  obtain ⟨hb1, hb2⟩ := hB_s t ⟨ht.1, le_rfl⟩
  have hM_nn : 0 ≤ M₁ n + M₂ n := add_nonneg (hM₁_nn n) (hM₂_nn n)
  have hbase : (1 + lam ^ 4) * ((Y t).ofLp 0 ^ 2 + (Y t).ofLp 2 ^ 2 + (Y t).ofLp 4 ^ 2) +
      (1 + lam ^ 2) * ((Y t).ofLp 1 ^ 2 + (Y t).ofLp 3 ^ 2 + (Y t).ofLp 5 ^ 2) ≤
      2 * (M₁ n + M₂ n) := by
    have hid2 : (1 + lam ^ 2) *
        ((lam * (Y t).ofLp 0) ^ 2 + (lam * (Y t).ofLp 2) ^ 2 + (lam * (Y t).ofLp 4) ^ 2) +
        (lam * (Y t).ofLp 1) ^ 2 + (lam * (Y t).ofLp 3) ^ 2 + (lam * (Y t).ofLp 5) ^ 2 =
        (lam ^ 2 + lam ^ 4) * ((Y t).ofLp 0 ^ 2 + (Y t).ofLp 2 ^ 2 + (Y t).ofLp 4 ^ 2) +
          lam ^ 2 * ((Y t).ofLp 1 ^ 2 + (Y t).ofLp 3 ^ 2 + (Y t).ofLp 5 ^ 2) := by ring
    rw [hid2] at hb2
    have hlam_pos : 0 ≤ lam ^ 2 * ((Y t).ofLp 0 ^ 2 + (Y t).ofLp 2 ^ 2 + (Y t).ofLp 4 ^ 2) :=
      mul_nonneg (sq_nonneg lam) (by positivity)
    linarith only [hb1, hb2, hM_nn, hlam_pos]
  have h1lam_nn : 0 ≤ 1 + lam ^ 2 := by linarith [sq_nonneg lam]
  have hsum_024 : (1 + lam ^ 2) * ((Y t).ofLp 0 ^ 2 + (Y t).ofLp 2 ^ 2 + (Y t).ofLp 4 ^ 2) ≤
      M₁ n + M₂ n := by
    linarith [hb1, hM₂_nn n, sq_nonneg ((Y t).ofLp 1), sq_nonneg ((Y t).ofLp 3),
      sq_nonneg ((Y t).ofLp 5)]
  have hlam2_0 : lam ^ 2 * (Y t).ofLp 0 ^ 2 ≤ M₁ n + M₂ n := by
    have h1 : lam ^ 2 * (Y t).ofLp 0 ^ 2 ≤
        (1 + lam ^ 2) * ((Y t).ofLp 0 ^ 2 + (Y t).ofLp 2 ^ 2 + (Y t).ofLp 4 ^ 2) :=
      mul_le_mul (by linarith) (by linarith [sq_nonneg ((Y t).ofLp 2), sq_nonneg ((Y t).ofLp 4)])
        (sq_nonneg _) h1lam_nn
    exact h1.trans hsum_024
  have hlam2_2 : lam ^ 2 * (Y t).ofLp 2 ^ 2 ≤ M₁ n + M₂ n := by
    have h1 : lam ^ 2 * (Y t).ofLp 2 ^ 2 ≤
        (1 + lam ^ 2) * ((Y t).ofLp 0 ^ 2 + (Y t).ofLp 2 ^ 2 + (Y t).ofLp 4 ^ 2) :=
      mul_le_mul (by linarith) (by linarith [sq_nonneg ((Y t).ofLp 0), sq_nonneg ((Y t).ofLp 4)])
        (sq_nonneg _) h1lam_nn
    exact h1.trans hsum_024
  have hlam2_4 : lam ^ 2 * (Y t).ofLp 4 ^ 2 ≤ M₁ n + M₂ n := by
    have h1 : lam ^ 2 * (Y t).ofLp 4 ^ 2 ≤
        (1 + lam ^ 2) * ((Y t).ofLp 0 ^ 2 + (Y t).ofLp 2 ^ 2 + (Y t).ofLp 4 ^ 2) :=
      mul_le_mul (by linarith) (by linarith [sq_nonneg ((Y t).ofLp 0), sq_nonneg ((Y t).ofLp 2)])
        (sq_nonneg _) h1lam_nn
    exact h1.trans hsum_024
  have h0_2 : (Y t).ofLp 2 ^ 2 ≤ M₁ n + M₂ n := by
    have h1 : (Y t).ofLp 2 ^ 2 ≤
        (1 + lam ^ 2) * ((Y t).ofLp 0 ^ 2 + (Y t).ofLp 2 ^ 2 + (Y t).ofLp 4 ^ 2) := by
      nlinarith [sq_nonneg lam, sq_nonneg ((Y t).ofLp 0), sq_nonneg ((Y t).ofLp 2),
        sq_nonneg ((Y t).ofLp 4)]
    exact h1.trans hsum_024
  have h0_4 : (Y t).ofLp 4 ^ 2 ≤ M₁ n + M₂ n := by
    have h1 : (Y t).ofLp 4 ^ 2 ≤
        (1 + lam ^ 2) * ((Y t).ofLp 0 ^ 2 + (Y t).ofLp 2 ^ 2 + (Y t).ofLp 4 ^ 2) := by
      nlinarith [sq_nonneg lam, sq_nonneg ((Y t).ofLp 0), sq_nonneg ((Y t).ofLp 2),
        sq_nonneg ((Y t).ofLp 4)]
    exact h1.trans hsum_024
  have h1lam4_nn : 0 ≤ 1 + lam ^ 4 := by positivity
  have hsum4_024 : (1 + lam ^ 4) * ((Y t).ofLp 0 ^ 2 + (Y t).ofLp 2 ^ 2 + (Y t).ofLp 4 ^ 2) ≤
      2 * (M₁ n + M₂ n) := by
    have h2 : 0 ≤ (1 + lam ^ 2) * ((Y t).ofLp 1 ^ 2 + (Y t).ofLp 3 ^ 2 + (Y t).ofLp 5 ^ 2) :=
      mul_nonneg h1lam_nn (by positivity)
    linarith only [h2, hbase]
  have hlam4_0 : (1 + lam ^ 4) * (Y t).ofLp 0 ^ 2 ≤ 2 * (M₁ n + M₂ n) :=
    (mul_le_mul_of_nonneg_left
      (by linarith [sq_nonneg ((Y t).ofLp 2), sq_nonneg ((Y t).ofLp 4)]) h1lam4_nn).trans hsum4_024
  have hlam4_2 : (1 + lam ^ 4) * (Y t).ofLp 2 ^ 2 ≤ 2 * (M₁ n + M₂ n) :=
    (mul_le_mul_of_nonneg_left
      (by linarith [sq_nonneg ((Y t).ofLp 0), sq_nonneg ((Y t).ofLp 4)]) h1lam4_nn).trans hsum4_024
  have hlam4_4 : (1 + lam ^ 4) * (Y t).ofLp 4 ^ 2 ≤ 2 * (M₁ n + M₂ n) :=
    (mul_le_mul_of_nonneg_left
      (by linarith [sq_nonneg ((Y t).ofLp 0), sq_nonneg ((Y t).ofLp 2)]) h1lam4_nn).trans hsum4_024
  have hlam4_s2 : ∀ s ∈ Icc 0 t, lam ^ 4 * (Y s).ofLp 2 ^ 2 ≤ M₁ n + M₂ n := fun s hs ↦ by
    obtain ⟨_, bs2⟩ := hB_s s hs
    have h1 : lam ^ 4 * (Y s).ofLp 2 ^ 2 ≤ (1 + lam ^ 2) * (lam * (Y s).ofLp 2) ^ 2 := by
      have hp : 0 ≤ lam ^ 2 * (Y s).ofLp 2 ^ 2 := by positivity
      linarith only [hp, show (1 + lam ^ 2) * (lam * (Y s).ofLp 2) ^ 2 =
        lam ^ 2 * (Y s).ofLp 2 ^ 2 + lam ^ 4 * (Y s).ofLp 2 ^ 2 by ring]
    have h2 : (1 + lam ^ 2) * (lam * (Y s).ofLp 2) ^ 2 ≤
        (1 + lam ^ 2) *
          ((lam * (Y s).ofLp 0) ^ 2 + (lam * (Y s).ofLp 2) ^ 2 + (lam * (Y s).ofLp 4) ^ 2) +
          (lam * (Y s).ofLp 1) ^ 2 + (lam * (Y s).ofLp 3) ^ 2 + (lam * (Y s).ofLp 5) ^ 2 := by
      have h2a : (1 + lam ^ 2) * (lam * (Y s).ofLp 2) ^ 2 ≤
          (1 + lam ^ 2) *
            ((lam * (Y s).ofLp 0) ^ 2 + (lam * (Y s).ofLp 2) ^ 2 + (lam * (Y s).ofLp 4) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (by linarith only [sq_nonneg (lam * (Y s).ofLp 0), sq_nonneg (lam * (Y s).ofLp 4)])
          h1lam_nn
      have h2b : 0 ≤ (lam * (Y s).ofLp 1) ^ 2 + (lam * (Y s).ofLp 3) ^ 2 +
          (lam * (Y s).ofLp 5) ^ 2 := by positivity
      linarith only [h2a, h2b]
    have h3 : (1 + lam ^ 2) *
        ((lam * (Y s).ofLp 0) ^ 2 + (lam * (Y s).ofLp 2) ^ 2 + (lam * (Y s).ofLp 4) ^ 2) +
        (lam * (Y s).ofLp 1) ^ 2 + (lam * (Y s).ofLp 3) ^ 2 + (lam * (Y s).ofLp 5) ^ 2 ≤
        M₁ n + M₂ n := by linarith only [bs2, hM₁_nn n]
    exact (h1.trans h2).trans h3
  have hr1 := modeRHS_one_sq_le hA1.continuousOn n hY_cont hM_nn hlam4_0 hlam2_2 hlam2_4
  have hr3 := modeRHS_three_sq_le hA1 n hY_cont ht.1 hM_nn hlam2_0 hlam4_2 h0_4 hlam4_s2
  have hr5 := modeRHS_five_sq_le hA1.continuousOn n hY_cont hM_nn hlam2_0 h0_2 hlam4_4
  have hK_eq : K_rhs * (M₁ n + M₂ n) =
      (16 * ((P.k₁ + P.l ^ 2 * P.k₃) ^ 2 + P.k₁ ^ 2 + (P.l * (P.k₁ + P.k₃)) ^ 2) /
        P.ρ₁ ^ 2) * (M₁ n + M₂ n) +
      (16 * (P.k₁ ^ 2 + (P.k₂ + P.k₁) ^ 2 + (P.l * P.k₁) ^ 2 + (kernelMass g) ^ 2) /
        P.ρ₂ ^ 2) * (M₁ n + M₂ n) +
      (16 * ((P.l * (P.k₁ + P.k₃)) ^ 2 + (P.l * P.k₁) ^ 2 + (P.k₃ + P.l ^ 2 * P.k₁) ^ 2) /
        P.ρ₁ ^ 2) * (M₁ n + M₂ n) + 2 * (M₁ n + M₂ n) := by dsimp [K_rhs]; ring
  dsimp only
  rw [hK_eq]
  exact (add_le_add hbase (add_le_add (add_le_add hr1 hr3) hr5)).trans_eq (by ring)

lemma summable_initialModalState_weak {P : BresseParams}
    {φ₀ : SpaceH1 P.L} (hφ₀ : φ₀ ∈ DirichletH1 P.L) (φ₁ : SpaceL2 P.L)
    {ψ₀ : SpaceH1 P.L} (hψ₀ : ψ₀ ∈ MeanZeroH1 P.L) {ψ₁ : SpaceL2 P.L} (hψ₁ : ψ₁ ∈ MeanZeroL2 P.L)
    {w₀ : SpaceH1 P.L} (hw₀ : w₀ ∈ MeanZeroH1 P.L) {w₁ : SpaceL2 P.L} (hw₁ : w₁ ∈ MeanZeroL2 P.L) :
    let Y₀ := initialModalState P φ₀ φ₁ ψ₀ ψ₁ w₀ w₁
    Summable fun n ↦ (1 + modeFreq P.L n ^ 2) * (Y₀ n 0 ^ 2 + Y₀ n 2 ^ 2 + Y₀ n 4 ^ 2) +
      Y₀ n 1 ^ 2 + Y₀ n 3 ^ 2 + Y₀ n 5 ^ 2 := by
  have s0 := summable_one_add_modeFreq_sq_sin P.hL hφ₀
  have s2 := summable_one_add_modeFreq_sq_cos P.hL hψ₀
  have s4 := summable_one_add_modeFreq_sq_cos P.hL hw₀
  have s1 : Summable fun n : ℕ ↦ ⟪φ₁, sinModeL2 P.hL n⟫_ℝ ^ 2 := by
    refine ((sinHilbertBasis P.hL).summable_inner_mul_inner φ₁ φ₁).congr fun n ↦ ?_
    rw [sinHilbertBasis_apply, real_inner_comm (sinModeL2 P.hL n) φ₁]; ring
  have s3 := (hasSum_sq_inner_cosModeL2 P.hL hψ₁).summable
  have s5 := (hasSum_sq_inner_cosModeL2 P.hL hw₁).summable
  exact (((((s0.add s2).add s4).add s1).add s3).add s5).congr fun n ↦ by
    simp only [initialModalState, mkModeVec_zero, mkModeVec_one, mkModeVec_two,
      mkModeVec_three, mkModeVec_four, mkModeVec_five]
    ring

lemma summable_initialModalState_strong {P : BresseParams}
    {φ₀ : SpaceH2 P.L} (hφ₀ : φ₀ ∈ DirichletH2 P.L)
    {φ₁ : SpaceH1 P.L} (hφ₁ : φ₁ ∈ DirichletH1 P.L)
    {ψ₀ : SpaceH2 P.L} (hψ₀ : ψ₀ ∈ MeanZeroNeumannH2 P.L)
    {ψ₁ : SpaceH1 P.L} (hψ₁ : ψ₁ ∈ MeanZeroH1 P.L)
    {w₀ : SpaceH2 P.L} (hw₀ : w₀ ∈ MeanZeroNeumannH2 P.L)
    {w₁ : SpaceH1 P.L} (hw₁ : w₁ ∈ MeanZeroH1 P.L) :
    let Y₀ := initialModalState P (h2ToH1L P.L φ₀) (h1ValL P.L φ₁)
      (h2ToH1L P.L ψ₀) (h1ValL P.L ψ₁) (h2ToH1L P.L w₀) (h1ValL P.L w₁)
    Summable fun n ↦
      (1 + modeFreq P.L n ^ 4) * (Y₀ n 0 ^ 2 + Y₀ n 2 ^ 2 + Y₀ n 4 ^ 2) +
        (1 + modeFreq P.L n ^ 2) * (Y₀ n 1 ^ 2 + Y₀ n 3 ^ 2 + Y₀ n 5 ^ 2) := by
  have s0 := summable_one_add_modeFreq_pow4_sin P.hL hφ₀
  have s2 := summable_one_add_modeFreq_pow4_cos P.hL hψ₀
  have s4 := summable_one_add_modeFreq_pow4_cos P.hL hw₀
  have s1 := summable_one_add_modeFreq_sq_sin P.hL hφ₁
  have s3 := summable_one_add_modeFreq_sq_cos P.hL hψ₁
  have s5 := summable_one_add_modeFreq_sq_cos P.hL hw₁
  exact (((((s0.add s2).add s4).add s1).add s3).add s5).congr fun n ↦ by
    rw [h2ValL_apply, h2ValL_apply, h2ValL_apply]
    simp only [initialModalState, mkModeVec_zero, mkModeVec_one, mkModeVec_two,
      mkModeVec_three, mkModeVec_four, mkModeVec_five]
    ring


end Papers.arxiv_2102_12590
end
