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

public import Papers.arxiv_2102_12590.GalerkinModal

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Strong Regularity (`exists_strongSolution`, Theorem 2.1)

This module proves global strong regularity (`exists_strongSolution`, Theorem 2.1 `\label{t1s2}`,
`main.tex:429`) for the viscoelastic Bresse system on `[0, ∞)` by Fourier–Galerkin series
convergence in `(H² ∩ H¹₀) × (H²_* ∩ H¹_*) × (H²_* ∩ H¹_*)`.
-/

public section

namespace Papers.arxiv_2102_12590

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped InnerProductSpace ENNReal Topology

private lemma continuousOn_sum {α E : Type*} [NormedAddCommGroup E]
    {s : Set ℝ} {I : Finset α} {f : α → ℝ → E}
    (hf : ∀ i ∈ I, ContinuousOn (f i) s) :
    ContinuousOn (fun t ↦ ∑ i ∈ I, f i t) s := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a I ha ih =>
    have h1 : ContinuousOn (fun t ↦ f a t + ∑ i ∈ I, f i t) s :=
      (hf a (Finset.mem_insert_self a I)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using h1

private lemma continuousOn_of_tendstoUniformlyOn {E : Type*} [NormedAddCommGroup E]
    {F : ℕ → ℝ → E} {f : ℝ → E}
    (hFc : ∀ N, ContinuousOn (F N) (Ici 0))
    (hFu : ∀ T ≥ 0, TendstoUniformlyOn F f atTop (Icc 0 T)) :
    ContinuousOn f (Ici 0) := fun t (ht : 0 ≤ t) ↦ by
  have hu := (hFu (t + 1) (by linarith)).continuousOn
    (Frequently.of_forall fun N ↦ (hFc N).mono Icc_subset_Ici_self)
  have hmem : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t :=
    mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, show t < t + 1 by linarith,
      fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
  exact (hu t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hmem

private noncomputable def strongPhi (P : BresseParams) (g : ℝ → ℝ) (Y₀ : ℕ → ModeVec)
    (t : ℝ) : SpaceH2 P.L :=
  ∑' n, modeStrongPhi P g Y₀ n t

private noncomputable def strongPsi (P : BresseParams) (g : ℝ → ℝ) (Y₀ : ℕ → ModeVec)
    (t : ℝ) : SpaceH2 P.L :=
  ∑' n, modeStrongPsi P g Y₀ n t

private noncomputable def strongW (P : BresseParams) (g : ℝ → ℝ) (Y₀ : ℕ → ModeVec)
    (t : ℝ) : SpaceH2 P.L :=
  ∑' n, modeStrongW P g Y₀ n t

private noncomputable def strongPhit (P : BresseParams) (g : ℝ → ℝ) (Y₀ : ℕ → ModeVec)
    (t : ℝ) : SpaceH1 P.L :=
  ∑' n, modeState P g n (Y₀ n) t 1 • sinModeH1 P.hL n

private noncomputable def strongPsit (P : BresseParams) (g : ℝ → ℝ) (Y₀ : ℕ → ModeVec)
    (t : ℝ) : SpaceH1 P.L :=
  ∑' n, modeState P g n (Y₀ n) t 3 • cosModeH1 P.hL n

private noncomputable def strongWt (P : BresseParams) (g : ℝ → ℝ) (Y₀ : ℕ → ModeVec)
    (t : ℝ) : SpaceH1 P.L :=
  ∑' n, modeState P g n (Y₀ n) t 5 • cosModeH1 P.hL n

private noncomputable def strongPhitt (P : BresseParams) (g : ℝ → ℝ) (Y₀ : ℕ → ModeVec)
    (t : ℝ) : SpaceL2 P.L :=
  ∑' n, modeRHS P g n (modeState P g n (Y₀ n)) t 1 • sinModeL2 P.hL n

private noncomputable def strongPsitt (P : BresseParams) (g : ℝ → ℝ) (Y₀ : ℕ → ModeVec)
    (t : ℝ) : SpaceL2 P.L :=
  ∑' n, modeRHS P g n (modeState P g n (Y₀ n)) t 3 • cosModeL2 P.hL n

private noncomputable def strongWtt (P : BresseParams) (g : ℝ → ℝ) (Y₀ : ℕ → ModeVec)
    (t : ℝ) : SpaceL2 P.L :=
  ∑' n, modeRHS P g n (modeState P g n (Y₀ n)) t 5 • cosModeL2 P.hL n

private lemma strongModal_single {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) (Y₀ : ℕ → ModeVec) (n : ℕ) :
    IsStrongSolution P g
      (Y₀ n 0 • sinModeH2 P.hL n) (Y₀ n 1 • sinModeH1 P.hL n)
      (Y₀ n 2 • cosModeH2 P.hL n) (Y₀ n 3 • cosModeH1 P.hL n)
      (Y₀ n 4 • cosModeH2 P.hL n) (Y₀ n 5 • cosModeH1 P.hL n)
      (modeStrongPhi P g Y₀ n) (modeStrongPsi P g Y₀ n) (modeStrongW P g Y₀ n) := by
  have hs := isStrongSolution_singleMode P hA1.continuousOn n
    (Y₀ n 0) (Y₀ n 1) (Y₀ n 2) (Y₀ n 3) (Y₀ n 4) (Y₀ n 5)
  have h1 : (fun t ↦ modePhi P g n (Y₀ n 0) (Y₀ n 1) (Y₀ n 2) (Y₀ n 3) (Y₀ n 4) (Y₀ n 5) t •
      sinModeH2 P.hL n) = modeStrongPhi P g Y₀ n :=
    funext fun t ↦ by rw [modeStrongPhi_def, modePhi_def, eq_mkModeVec (Y₀ n)]
  have h2 : (fun t ↦ modePsi P g n (Y₀ n 0) (Y₀ n 1) (Y₀ n 2) (Y₀ n 3) (Y₀ n 4) (Y₀ n 5) t •
      cosModeH2 P.hL n) = modeStrongPsi P g Y₀ n :=
    funext fun t ↦ by rw [modeStrongPsi_def, modePsi_def, eq_mkModeVec (Y₀ n)]
  have h3 : (fun t ↦ modeW P g n (Y₀ n 0) (Y₀ n 1) (Y₀ n 2) (Y₀ n 3) (Y₀ n 4) (Y₀ n 5) t •
      cosModeH2 P.hL n) = modeStrongW P g Y₀ n :=
    funext fun t ↦ by rw [modeStrongW_def, modeW_def, eq_mkModeVec (Y₀ n)]
  rwa [h1, h2, h3] at hs

private lemma strongModal_conv {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {Y₀ : ℕ → ModeVec}
    (hY₀ : Summable fun n ↦
      (1 + modeFreq P.L n ^ 4) * (Y₀ n 0 ^ 2 + Y₀ n 2 ^ 2 + Y₀ n 4 ^ 2) +
        (1 + modeFreq P.L n ^ 2) * (Y₀ n 1 ^ 2 + Y₀ n 3 ^ 2 + Y₀ n 5 ^ 2))
    {T : ℝ} (_hT : 0 ≤ T) :
    TendstoUniformlyOn (galerkinPhi P g Y₀) (strongPhi P g Y₀) atTop (Icc 0 T) ∧
    TendstoUniformlyOn (galerkinPsi P g Y₀) (strongPsi P g Y₀) atTop (Icc 0 T) ∧
    TendstoUniformlyOn (galerkinW P g Y₀) (strongW P g Y₀) atTop (Icc 0 T) ∧
    TendstoUniformlyOn (fun N t ↦ ∑ n ∈ Finset.range N,
      modeState P g n (Y₀ n) t 1 • sinModeH1 P.hL n) (strongPhit P g Y₀) atTop (Icc 0 T) ∧
    TendstoUniformlyOn (fun N t ↦ ∑ n ∈ Finset.range N,
      modeState P g n (Y₀ n) t 3 • cosModeH1 P.hL n) (strongPsit P g Y₀) atTop (Icc 0 T) ∧
    TendstoUniformlyOn (fun N t ↦ ∑ n ∈ Finset.range N,
      modeState P g n (Y₀ n) t 5 • cosModeH1 P.hL n) (strongWt P g Y₀) atTop (Icc 0 T) ∧
    TendstoUniformlyOn (fun N t ↦ ∑ n ∈ Finset.range N,
      modeRHS P g n (modeState P g n (Y₀ n)) t 1 • sinModeL2 P.hL n)
      (strongPhitt P g Y₀) atTop (Icc 0 T) ∧
    TendstoUniformlyOn (fun N t ↦ ∑ n ∈ Finset.range N,
      modeRHS P g n (modeState P g n (Y₀ n)) t 3 • cosModeL2 P.hL n)
      (strongPsitt P g Y₀) atTop (Icc 0 T) ∧
    TendstoUniformlyOn (fun N t ↦ ∑ n ∈ Finset.range N,
      modeRHS P g n (modeState P g n (Y₀ n)) t 5 • cosModeL2 P.hL n)
      (strongWtt P g Y₀) atTop (Icc 0 T) := by
  obtain ⟨M, hMs, hMnn, hMb⟩ := exists_strong_mode_domination hA1 hY₀ T
  have hM2 := hMs.mul_left 2
  have hpoly4 : ∀ (lam y : ℝ), (1 + lam ^ 2 + lam ^ 4) * y ^ 2 ≤ 2 * (1 + lam ^ 4) * y ^ 2 :=
    fun lam y ↦ mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (lam ^ 2 - 1)]) (sq_nonneg y)
  have hterm_even : ∀ (t) (ht : t ∈ Icc 0 T) (n : ℕ),
      (1 + modeFreq P.L n ^ 4) * (modeState P g n (Y₀ n) t 0 ^ 2 +
        modeState P g n (Y₀ n) t 2 ^ 2 + modeState P g n (Y₀ n) t 4 ^ 2) ≤ M n := fun t ht n ↦ by
    have hb := hMb t ht n
    have hpos2 : 0 ≤ (1 + modeFreq P.L n ^ 2) * (modeState P g n (Y₀ n) t 1 ^ 2 +
        modeState P g n (Y₀ n) t 3 ^ 2 + modeState P g n (Y₀ n) t 5 ^ 2) := by positivity
    have hpos3 : 0 ≤ modeRHS P g n (modeState P g n (Y₀ n)) t 1 ^ 2 +
        modeRHS P g n (modeState P g n (Y₀ n)) t 3 ^ 2 +
        modeRHS P g n (modeState P g n (Y₀ n)) t 5 ^ 2 := by positivity
    linarith
  have hterm_odd : ∀ (t) (ht : t ∈ Icc 0 T) (n : ℕ),
      (1 + modeFreq P.L n ^ 2) * (modeState P g n (Y₀ n) t 1 ^ 2 +
        modeState P g n (Y₀ n) t 3 ^ 2 + modeState P g n (Y₀ n) t 5 ^ 2) ≤ M n := fun t ht n ↦ by
    have hb := hMb t ht n
    have hpos1 : 0 ≤ (1 + modeFreq P.L n ^ 4) * (modeState P g n (Y₀ n) t 0 ^ 2 +
        modeState P g n (Y₀ n) t 2 ^ 2 + modeState P g n (Y₀ n) t 4 ^ 2) := by positivity
    have hpos3 : 0 ≤ modeRHS P g n (modeState P g n (Y₀ n)) t 1 ^ 2 +
        modeRHS P g n (modeState P g n (Y₀ n)) t 3 ^ 2 +
        modeRHS P g n (modeState P g n (Y₀ n)) t 5 ^ 2 := by positivity
    linarith
  have hrhs_odd : ∀ (t) (ht : t ∈ Icc 0 T) (n : ℕ),
      modeRHS P g n (modeState P g n (Y₀ n)) t 1 ^ 2 +
        modeRHS P g n (modeState P g n (Y₀ n)) t 3 ^ 2 +
        modeRHS P g n (modeState P g n (Y₀ n)) t 5 ^ 2 ≤ M n := fun t ht n ↦ by
    have hb := hMb t ht n
    have hpos1 : 0 ≤ (1 + modeFreq P.L n ^ 4) * (modeState P g n (Y₀ n) t 0 ^ 2 +
        modeState P g n (Y₀ n) t 2 ^ 2 + modeState P g n (Y₀ n) t 4 ^ 2) := by positivity
    have hpos2 : 0 ≤ (1 + modeFreq P.L n ^ 2) * (modeState P g n (Y₀ n) t 1 ^ 2 +
        modeState P g n (Y₀ n) t 3 ^ 2 + modeState P g n (Y₀ n) t 5 ^ 2) := by positivity
    linarith
  have cφ := (summable_and_tendstoUniformlyOn_of_finset_norm_sq
    (f := fun t n ↦ modeStrongPhi P g Y₀ n t) (s := Icc 0 T) hM2
    (fun _ ↦ mul_nonneg zero_le_two (hMnn _)) fun t ht I ↦ by
      rw [Finset.sum_congr rfl fun n _ ↦ modeStrongPhi_def P g Y₀ n t]
      refine (norm_finset_sum_sq_h2_sin P.hL (fun n ↦ modeState P g n (Y₀ n) t 0) I).le.trans
        (Finset.sum_le_sum fun n _ ↦ (hpoly4 _ _).trans ?_)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (hterm_even t ht n)) zero_le_two
      linarith [sq_nonneg (modeState P g n (Y₀ n) t 2), sq_nonneg (modeState P g n (Y₀ n) t 4)]).2
  have cψ := (summable_and_tendstoUniformlyOn_of_finset_norm_sq
    (f := fun t n ↦ modeStrongPsi P g Y₀ n t) (s := Icc 0 T) hM2
    (fun _ ↦ mul_nonneg zero_le_two (hMnn _)) fun t ht I ↦ by
      rw [Finset.sum_congr rfl fun n _ ↦ modeStrongPsi_def P g Y₀ n t]
      refine (norm_finset_sum_sq_h2_cos P.hL (fun n ↦ modeState P g n (Y₀ n) t 2) I).le.trans
        (Finset.sum_le_sum fun n _ ↦ (hpoly4 _ _).trans ?_)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (hterm_even t ht n)) zero_le_two
      linarith [sq_nonneg (modeState P g n (Y₀ n) t 0), sq_nonneg (modeState P g n (Y₀ n) t 4)]).2
  have cw := (summable_and_tendstoUniformlyOn_of_finset_norm_sq
    (f := fun t n ↦ modeStrongW P g Y₀ n t) (s := Icc 0 T) hM2
    (fun _ ↦ mul_nonneg zero_le_two (hMnn _)) fun t ht I ↦ by
      rw [Finset.sum_congr rfl fun n _ ↦ modeStrongW_def P g Y₀ n t]
      refine (norm_finset_sum_sq_h2_cos P.hL (fun n ↦ modeState P g n (Y₀ n) t 4) I).le.trans
        (Finset.sum_le_sum fun n _ ↦ (hpoly4 _ _).trans ?_)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (hterm_even t ht n)) zero_le_two
      linarith [sq_nonneg (modeState P g n (Y₀ n) t 0), sq_nonneg (modeState P g n (Y₀ n) t 2)]).2
  have cφt := (summable_and_tendstoUniformlyOn_of_finset_norm_sq
    (f := fun t n ↦ modeState P g n (Y₀ n) t 1 • sinModeH1 P.hL n) (s := Icc 0 T) hMs hMnn
    fun t ht I ↦ by
      refine (norm_finset_sum_sq_h1_sin P.hL
        (fun n ↦ modeState P g n (Y₀ n) t 1) I).le.trans (Finset.sum_le_sum fun n _ ↦ ?_)
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hterm_odd t ht n)
      linarith [sq_nonneg (modeState P g n (Y₀ n) t 3), sq_nonneg (modeState P g n (Y₀ n) t 5)]).2
  have cψt := (summable_and_tendstoUniformlyOn_of_finset_norm_sq
    (f := fun t n ↦ modeState P g n (Y₀ n) t 3 • cosModeH1 P.hL n) (s := Icc 0 T) hMs hMnn
    fun t ht I ↦ by
      refine (norm_finset_sum_sq_h1_cos P.hL
        (fun n ↦ modeState P g n (Y₀ n) t 3) I).le.trans (Finset.sum_le_sum fun n _ ↦ ?_)
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hterm_odd t ht n)
      linarith [sq_nonneg (modeState P g n (Y₀ n) t 1), sq_nonneg (modeState P g n (Y₀ n) t 5)]).2
  have cwt := (summable_and_tendstoUniformlyOn_of_finset_norm_sq
    (f := fun t n ↦ modeState P g n (Y₀ n) t 5 • cosModeH1 P.hL n) (s := Icc 0 T) hMs hMnn
    fun t ht I ↦ by
      refine (norm_finset_sum_sq_h1_cos P.hL
        (fun n ↦ modeState P g n (Y₀ n) t 5) I).le.trans (Finset.sum_le_sum fun n _ ↦ ?_)
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hterm_odd t ht n)
      linarith [sq_nonneg (modeState P g n (Y₀ n) t 1), sq_nonneg (modeState P g n (Y₀ n) t 3)]).2
  have cφtt := (summable_and_tendstoUniformlyOn_of_finset_norm_sq
    (f := fun t n ↦ modeRHS P g n (modeState P g n (Y₀ n)) t 1 • sinModeL2 P.hL n)
    (s := Icc 0 T) hMs hMnn fun t ht I ↦ by
      rw [norm_finset_sum_sq_of_pairwise_orthog (fun m n hmn ↦ by
        dsimp only; rw [inner_smul_left, inner_smul_right, (orthonormal_sinModeL2 P.hL).2 hmn]
        simp)]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [norm_smul, (orthonormal_sinModeL2 P.hL).1 n, mul_one, Real.norm_eq_abs, sq_abs]
      have := hrhs_odd t ht n
      linarith [sq_nonneg (modeRHS P g n (modeState P g n (Y₀ n)) t 3),
        sq_nonneg (modeRHS P g n (modeState P g n (Y₀ n)) t 5)]).2
  have cψtt := (summable_and_tendstoUniformlyOn_of_finset_norm_sq
    (f := fun t n ↦ modeRHS P g n (modeState P g n (Y₀ n)) t 3 • cosModeL2 P.hL n)
    (s := Icc 0 T) hMs hMnn fun t ht I ↦ by
      rw [norm_finset_sum_sq_of_pairwise_orthog (fun m n hmn ↦ by
        dsimp only; rw [inner_smul_left, inner_smul_right, (orthonormal_cosModeL2 P.hL).2 hmn]
        simp)]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [norm_smul, (orthonormal_cosModeL2 P.hL).1 n, mul_one, Real.norm_eq_abs, sq_abs]
      have := hrhs_odd t ht n
      linarith [sq_nonneg (modeRHS P g n (modeState P g n (Y₀ n)) t 1),
        sq_nonneg (modeRHS P g n (modeState P g n (Y₀ n)) t 5)]).2
  have cwtt := (summable_and_tendstoUniformlyOn_of_finset_norm_sq
    (f := fun t n ↦ modeRHS P g n (modeState P g n (Y₀ n)) t 5 • cosModeL2 P.hL n)
    (s := Icc 0 T) hMs hMnn fun t ht I ↦ by
      rw [norm_finset_sum_sq_of_pairwise_orthog (fun m n hmn ↦ by
        dsimp only; rw [inner_smul_left, inner_smul_right, (orthonormal_cosModeL2 P.hL).2 hmn]
        simp)]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [norm_smul, (orthonormal_cosModeL2 P.hL).1 n, mul_one, Real.norm_eq_abs, sq_abs]
      have := hrhs_odd t ht n
      linarith [sq_nonneg (modeRHS P g n (modeState P g n (Y₀ n)) t 1),
        sq_nonneg (modeRHS P g n (modeState P g n (Y₀ n)) t 3)]).2
  have hgal_φ : (fun N t ↦ ∑ n ∈ Finset.range N, modeStrongPhi P g Y₀ n t) =
      galerkinPhi P g Y₀ := funext fun N ↦ funext fun t ↦ (galerkinPhi_def P g Y₀ N t).symm
  have hgal_ψ : (fun N t ↦ ∑ n ∈ Finset.range N, modeStrongPsi P g Y₀ n t) =
      galerkinPsi P g Y₀ := funext fun N ↦ funext fun t ↦ (galerkinPsi_def P g Y₀ N t).symm
  have hgal_w : (fun N t ↦ ∑ n ∈ Finset.range N, modeStrongW P g Y₀ n t) =
      galerkinW P g Y₀ := funext fun N ↦ funext fun t ↦ (galerkinW_def P g Y₀ N t).symm
  rw [hgal_φ] at cφ; rw [hgal_ψ] at cψ; rw [hgal_w] at cw
  exact ⟨cφ, cψ, cw, cφt, cψt, cwt, cφtt, cψtt, cwtt⟩

private lemma strongModal_hd_phi {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {Y₀ : ℕ → ModeVec}
    (hY₀ : Summable fun n ↦
      (1 + modeFreq P.L n ^ 4) * (Y₀ n 0 ^ 2 + Y₀ n 2 ^ 2 + Y₀ n 4 ^ 2) +
        (1 + modeFreq P.L n ^ 2) * (Y₀ n 1 ^ 2 + Y₀ n 3 ^ 2 + Y₀ n 5 ^ 2)) :
    ∀ t ≥ 0, HasDerivWithinAt (fun τ ↦ h2ToH1L P.L (strongPhi P g Y₀ τ))
      (strongPhit P g Y₀ t) (Ici 0) t := fun t ht ↦
  hasDerivWithinAt_of_tendstoUniformlyOn
    (F := fun N τ ↦ h2ToH1L P.L (galerkinPhi P g Y₀ N τ))
    (fun τ hτ ↦ ((h2ToH1L P.L).continuous.tendsto _).comp
      (((strongModal_conv hA1 hY₀ hτ).1).tendsto_at ⟨hτ, le_rfl⟩))
    (fun _ hT ↦ (strongModal_conv hA1 hY₀ hT).2.2.2.1)
    (fun N ↦ continuousOn_sum (I := Finset.range N) fun n _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 6)).continuous.comp
        (continuous_modeState P hA1.continuousOn n (Y₀ n))).continuousOn.smul continuousOn_const)
    (fun N τ hτ ↦ by
      have hsum : (fun r ↦ h2ToH1L P.L (galerkinPhi P g Y₀ N r)) =
          fun r ↦ ∑ n ∈ Finset.range N, modeState P g n (Y₀ n) r 0 • sinModeH1 P.hL n :=
        funext fun r ↦ by
          rw [galerkinPhi_def, map_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [modeStrongPhi_def, map_smul, h2ToH1L_sinModeH2]
      rw [hsum]
      refine HasDerivWithinAt.fun_sum fun n _ ↦ ?_
      exact ((hasDerivWithinAt_modeState_coord P hA1.continuousOn n (Y₀ n) 0 hτ).congr_deriv
        (modeRHS_zero_eq P hA1.continuousOn n
          (continuous_modeState P hA1.continuousOn n (Y₀ n)) τ)).smul_const (sinModeH1 P.hL n))
    ht

private lemma strongModal_hd_psi {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {Y₀ : ℕ → ModeVec}
    (hY₀ : Summable fun n ↦
      (1 + modeFreq P.L n ^ 4) * (Y₀ n 0 ^ 2 + Y₀ n 2 ^ 2 + Y₀ n 4 ^ 2) +
        (1 + modeFreq P.L n ^ 2) * (Y₀ n 1 ^ 2 + Y₀ n 3 ^ 2 + Y₀ n 5 ^ 2)) :
    ∀ t ≥ 0, HasDerivWithinAt (fun τ ↦ h2ToH1L P.L (strongPsi P g Y₀ τ))
      (strongPsit P g Y₀ t) (Ici 0) t := fun t ht ↦
  hasDerivWithinAt_of_tendstoUniformlyOn
    (F := fun N τ ↦ h2ToH1L P.L (galerkinPsi P g Y₀ N τ))
    (fun τ hτ ↦ ((h2ToH1L P.L).continuous.tendsto _).comp
      (((strongModal_conv hA1 hY₀ hτ).2.1).tendsto_at ⟨hτ, le_rfl⟩))
    (fun _ hT ↦ (strongModal_conv hA1 hY₀ hT).2.2.2.2.1)
    (fun N ↦ continuousOn_sum (I := Finset.range N) fun n _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 6)).continuous.comp
        (continuous_modeState P hA1.continuousOn n (Y₀ n))).continuousOn.smul continuousOn_const)
    (fun N τ hτ ↦ by
      have hsum : (fun r ↦ h2ToH1L P.L (galerkinPsi P g Y₀ N r)) =
          fun r ↦ ∑ n ∈ Finset.range N, modeState P g n (Y₀ n) r 2 • cosModeH1 P.hL n :=
        funext fun r ↦ by
          rw [galerkinPsi_def, map_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [modeStrongPsi_def, map_smul, h2ToH1L_cosModeH2]
      rw [hsum]
      refine HasDerivWithinAt.fun_sum fun n _ ↦ ?_
      exact ((hasDerivWithinAt_modeState_coord P hA1.continuousOn n (Y₀ n) 2 hτ).congr_deriv
        (modeRHS_two_eq P hA1.continuousOn n
          (continuous_modeState P hA1.continuousOn n (Y₀ n)) τ)).smul_const (cosModeH1 P.hL n))
    ht

private lemma strongModal_hd_w {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {Y₀ : ℕ → ModeVec}
    (hY₀ : Summable fun n ↦
      (1 + modeFreq P.L n ^ 4) * (Y₀ n 0 ^ 2 + Y₀ n 2 ^ 2 + Y₀ n 4 ^ 2) +
        (1 + modeFreq P.L n ^ 2) * (Y₀ n 1 ^ 2 + Y₀ n 3 ^ 2 + Y₀ n 5 ^ 2)) :
    ∀ t ≥ 0, HasDerivWithinAt (fun τ ↦ h2ToH1L P.L (strongW P g Y₀ τ))
      (strongWt P g Y₀ t) (Ici 0) t := fun t ht ↦
  hasDerivWithinAt_of_tendstoUniformlyOn
    (F := fun N τ ↦ h2ToH1L P.L (galerkinW P g Y₀ N τ))
    (fun τ hτ ↦ ((h2ToH1L P.L).continuous.tendsto _).comp
      (((strongModal_conv hA1 hY₀ hτ).2.2.1).tendsto_at ⟨hτ, le_rfl⟩))
    (fun _ hT ↦ (strongModal_conv hA1 hY₀ hT).2.2.2.2.2.1)
    (fun N ↦ continuousOn_sum (I := Finset.range N) fun n _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 6)).continuous.comp
        (continuous_modeState P hA1.continuousOn n (Y₀ n))).continuousOn.smul continuousOn_const)
    (fun N τ hτ ↦ by
      have hsum : (fun r ↦ h2ToH1L P.L (galerkinW P g Y₀ N r)) =
          fun r ↦ ∑ n ∈ Finset.range N, modeState P g n (Y₀ n) r 4 • cosModeH1 P.hL n :=
        funext fun r ↦ by
          rw [galerkinW_def, map_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [modeStrongW_def, map_smul, h2ToH1L_cosModeH2]
      rw [hsum]
      refine HasDerivWithinAt.fun_sum fun n _ ↦ ?_
      exact ((hasDerivWithinAt_modeState_coord P hA1.continuousOn n (Y₀ n) 4 hτ).congr_deriv
        (modeRHS_four_eq P hA1.continuousOn n
          (continuous_modeState P hA1.continuousOn n (Y₀ n)) τ)).smul_const (cosModeH1 P.hL n))
    ht

private lemma strongModal_dt_phi {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {Y₀ : ℕ → ModeVec}
    (hY₀ : Summable fun n ↦
      (1 + modeFreq P.L n ^ 4) * (Y₀ n 0 ^ 2 + Y₀ n 2 ^ 2 + Y₀ n 4 ^ 2) +
        (1 + modeFreq P.L n ^ 2) * (Y₀ n 1 ^ 2 + Y₀ n 3 ^ 2 + Y₀ n 5 ^ 2))
    {t : ℝ} (ht : 0 ≤ t) :
    dtH1 (strongPhi P g Y₀) t = strongPhit P g Y₀ t := by
  rw [dtH1_def]; exact (strongModal_hd_phi hA1 hY₀ t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

private lemma strongModal_dt_psi {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {Y₀ : ℕ → ModeVec}
    (hY₀ : Summable fun n ↦
      (1 + modeFreq P.L n ^ 4) * (Y₀ n 0 ^ 2 + Y₀ n 2 ^ 2 + Y₀ n 4 ^ 2) +
        (1 + modeFreq P.L n ^ 2) * (Y₀ n 1 ^ 2 + Y₀ n 3 ^ 2 + Y₀ n 5 ^ 2))
    {t : ℝ} (ht : 0 ≤ t) :
    dtH1 (strongPsi P g Y₀) t = strongPsit P g Y₀ t := by
  rw [dtH1_def]; exact (strongModal_hd_psi hA1 hY₀ t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

private lemma strongModal_dt_w {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {Y₀ : ℕ → ModeVec}
    (hY₀ : Summable fun n ↦
      (1 + modeFreq P.L n ^ 4) * (Y₀ n 0 ^ 2 + Y₀ n 2 ^ 2 + Y₀ n 4 ^ 2) +
        (1 + modeFreq P.L n ^ 2) * (Y₀ n 1 ^ 2 + Y₀ n 3 ^ 2 + Y₀ n 5 ^ 2))
    {t : ℝ} (ht : 0 ≤ t) :
    dtH1 (strongW P g Y₀) t = strongWt P g Y₀ t := by
  rw [dtH1_def]; exact (strongModal_hd_w hA1 hY₀ t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

private lemma strongModal_hd2_aux {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) (Y₀ : ℕ → ModeVec) (j : Fin 6)
    (e1 : ℕ → SpaceH1 P.L) (e2 : ℕ → SpaceL2 P.L)
    (he : ∀ n, h1ValL P.L (e1 n) = e2 n)
    (f : ℝ → SpaceH2 P.L) (ft : ℝ → SpaceH1 P.L) (ftt : ℝ → SpaceL2 P.L)
    (hdt : ∀ {τ}, 0 ≤ τ → dtH1 f τ = ft τ)
    (hpt : ∀ {τ}, 0 ≤ τ → Tendsto (fun N ↦
      ∑ n ∈ Finset.range N, modeState P g n (Y₀ n) τ j • e1 n) atTop (𝓝 (ft τ)))
    (hunif : ∀ {T}, 0 ≤ T → TendstoUniformlyOn (fun N τ ↦
      ∑ n ∈ Finset.range N, modeRHS P g n (modeState P g n (Y₀ n)) τ j • e2 n)
      ftt atTop (Icc 0 T)) :
    ∀ t ≥ 0, HasDerivWithinAt (fun τ ↦ h1ValL P.L (dtH1 f τ)) (ftt t) (Ici 0) t := fun t ht ↦ by
  have hd := hasDerivWithinAt_of_tendstoUniformlyOn
    (F := fun N τ ↦ h1ValL P.L (∑ n ∈ Finset.range N, modeState P g n (Y₀ n) τ j • e1 n))
    (fun τ hτ ↦ ((h1ValL P.L).continuous.tendsto _).comp (hpt hτ))
    (fun _ hT ↦ hunif hT)
    (fun N ↦ continuousOn_sum (I := Finset.range N) fun n _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
        (continuous_modeRHS P hA1.continuousOn n
          (continuous_modeState P hA1.continuousOn n (Y₀ n)))).continuousOn.smul
        continuousOn_const)
    (fun N τ hτ ↦ by
      have hsum : (fun r ↦ h1ValL P.L (∑ n ∈ Finset.range N,
          modeState P g n (Y₀ n) r j • e1 n)) =
          fun r ↦ ∑ n ∈ Finset.range N, modeState P g n (Y₀ n) r j • e2 n :=
        funext fun r ↦ by
          rw [map_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [map_smul, he n]
      rw [hsum]
      refine HasDerivWithinAt.fun_sum fun n _ ↦ ?_
      exact (hasDerivWithinAt_modeState_coord P hA1.continuousOn n (Y₀ n) j hτ).smul_const
        (e2 n))
    ht
  exact hd.congr (fun τ (hτ : 0 ≤ τ) ↦ by rw [hdt hτ]) (by rw [hdt ht])

private lemma strongModal_hd2_phi {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {Y₀ : ℕ → ModeVec}
    (hY₀ : Summable fun n ↦
      (1 + modeFreq P.L n ^ 4) * (Y₀ n 0 ^ 2 + Y₀ n 2 ^ 2 + Y₀ n 4 ^ 2) +
        (1 + modeFreq P.L n ^ 2) * (Y₀ n 1 ^ 2 + Y₀ n 3 ^ 2 + Y₀ n 5 ^ 2)) :
    ∀ t ≥ 0, HasDerivWithinAt (fun τ ↦ h1ValL P.L (dtH1 (strongPhi P g Y₀) τ))
      (strongPhitt P g Y₀ t) (Ici 0) t :=
  strongModal_hd2_aux hA1 Y₀ 1 (sinModeH1 P.hL) (sinModeL2 P.hL) (h1ValL_sinModeH1 P.hL)
    (strongPhi P g Y₀) (strongPhit P g Y₀) (strongPhitt P g Y₀)
    (strongModal_dt_phi hA1 hY₀)
    (fun hτ ↦ ((strongModal_conv hA1 hY₀ hτ).2.2.2.1).tendsto_at ⟨hτ, le_rfl⟩)
    (fun hT ↦ (strongModal_conv hA1 hY₀ hT).2.2.2.2.2.2.1)

private lemma strongModal_hd2_psi {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {Y₀ : ℕ → ModeVec}
    (hY₀ : Summable fun n ↦
      (1 + modeFreq P.L n ^ 4) * (Y₀ n 0 ^ 2 + Y₀ n 2 ^ 2 + Y₀ n 4 ^ 2) +
        (1 + modeFreq P.L n ^ 2) * (Y₀ n 1 ^ 2 + Y₀ n 3 ^ 2 + Y₀ n 5 ^ 2)) :
    ∀ t ≥ 0, HasDerivWithinAt (fun τ ↦ h1ValL P.L (dtH1 (strongPsi P g Y₀) τ))
      (strongPsitt P g Y₀ t) (Ici 0) t :=
  strongModal_hd2_aux hA1 Y₀ 3 (cosModeH1 P.hL) (cosModeL2 P.hL) (h1ValL_cosModeH1 P.hL)
    (strongPsi P g Y₀) (strongPsit P g Y₀) (strongPsitt P g Y₀)
    (strongModal_dt_psi hA1 hY₀)
    (fun hτ ↦ ((strongModal_conv hA1 hY₀ hτ).2.2.2.2.1).tendsto_at ⟨hτ, le_rfl⟩)
    (fun hT ↦ (strongModal_conv hA1 hY₀ hT).2.2.2.2.2.2.2.1)

private lemma strongModal_hd2_w {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {Y₀ : ℕ → ModeVec}
    (hY₀ : Summable fun n ↦
      (1 + modeFreq P.L n ^ 4) * (Y₀ n 0 ^ 2 + Y₀ n 2 ^ 2 + Y₀ n 4 ^ 2) +
        (1 + modeFreq P.L n ^ 2) * (Y₀ n 1 ^ 2 + Y₀ n 3 ^ 2 + Y₀ n 5 ^ 2)) :
    ∀ t ≥ 0, HasDerivWithinAt (fun τ ↦ h1ValL P.L (dtH1 (strongW P g Y₀) τ))
      (strongWtt P g Y₀ t) (Ici 0) t :=
  strongModal_hd2_aux hA1 Y₀ 5 (cosModeH1 P.hL) (cosModeL2 P.hL) (h1ValL_cosModeH1 P.hL)
    (strongW P g Y₀) (strongWt P g Y₀) (strongWtt P g Y₀)
    (strongModal_dt_w hA1 hY₀)
    (fun hτ ↦ ((strongModal_conv hA1 hY₀ hτ).2.2.2.2.2.1).tendsto_at ⟨hτ, le_rfl⟩)
    (fun hT ↦ (strongModal_conv hA1 hY₀ hT).2.2.2.2.2.2.2.2)

private lemma strongModal_dtt_phi {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {Y₀ : ℕ → ModeVec}
    (hY₀ : Summable fun n ↦
      (1 + modeFreq P.L n ^ 4) * (Y₀ n 0 ^ 2 + Y₀ n 2 ^ 2 + Y₀ n 4 ^ 2) +
        (1 + modeFreq P.L n ^ 2) * (Y₀ n 1 ^ 2 + Y₀ n 3 ^ 2 + Y₀ n 5 ^ 2))
    {t : ℝ} (ht : 0 ≤ t) :
    dttL2 (strongPhi P g Y₀) t = strongPhitt P g Y₀ t := by
  rw [dttL2_def, dtL2_def]
  exact (strongModal_hd2_phi hA1 hY₀ t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

private lemma strongModal_dtt_psi {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {Y₀ : ℕ → ModeVec}
    (hY₀ : Summable fun n ↦
      (1 + modeFreq P.L n ^ 4) * (Y₀ n 0 ^ 2 + Y₀ n 2 ^ 2 + Y₀ n 4 ^ 2) +
        (1 + modeFreq P.L n ^ 2) * (Y₀ n 1 ^ 2 + Y₀ n 3 ^ 2 + Y₀ n 5 ^ 2))
    {t : ℝ} (ht : 0 ≤ t) :
    dttL2 (strongPsi P g Y₀) t = strongPsitt P g Y₀ t := by
  rw [dttL2_def, dtL2_def]
  exact (strongModal_hd2_psi hA1 hY₀ t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

private lemma strongModal_dtt_w {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {Y₀ : ℕ → ModeVec}
    (hY₀ : Summable fun n ↦
      (1 + modeFreq P.L n ^ 4) * (Y₀ n 0 ^ 2 + Y₀ n 2 ^ 2 + Y₀ n 4 ^ 2) +
        (1 + modeFreq P.L n ^ 2) * (Y₀ n 1 ^ 2 + Y₀ n 3 ^ 2 + Y₀ n 5 ^ 2))
    {t : ℝ} (ht : 0 ≤ t) :
    dttL2 (strongW P g Y₀) t = strongWtt P g Y₀ t := by
  rw [dttL2_def, dtL2_def]
  exact (strongModal_hd2_w hA1 hY₀ t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

private lemma strongModal_pde1 {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {Y₀ : ℕ → ModeVec}
    (hY₀ : Summable fun n ↦
      (1 + modeFreq P.L n ^ 4) * (Y₀ n 0 ^ 2 + Y₀ n 2 ^ 2 + Y₀ n 4 ^ 2) +
        (1 + modeFreq P.L n ^ 2) * (Y₀ n 1 ^ 2 + Y₀ n 3 ^ 2 + Y₀ n 5 ^ 2))
    {t : ℝ} (ht : 0 ≤ t) :
    P.ρ₁ • dttL2 (strongPhi P g Y₀) t -
      P.k₁ • (h2Deriv2L P.L (strongPhi P g Y₀ t) +
        h1DerivL P.L (h2ToH1L P.L (strongPsi P g Y₀ t)) +
        P.l • h1DerivL P.L (h2ToH1L P.L (strongW P g Y₀ t))) -
      (P.l * P.k₃) • (h1DerivL P.L (h2ToH1L P.L (strongW P g Y₀ t)) -
        P.l • h2ValL P.L (strongPhi P g Y₀ t)) = 0 := by
  have hgalN := isStrongSolution_galerkin (P := P) hA1.continuousOn Y₀
  have hsingle := strongModal_single hA1 Y₀
  have hc := strongModal_conv hA1 hY₀ ht
  have hdttN : ∀ N, dttL2 (galerkinPhi P g Y₀ N) t =
      ∑ n ∈ Finset.range N, modeRHS P g n (modeState P g n (Y₀ n)) t 1 • sinModeL2 P.hL n :=
    fun N ↦ by
      have hlin : P.ρ₁ • dttL2 (galerkinPhi P g Y₀ N) t =
          P.ρ₁ • ∑ n ∈ Finset.range N,
            modeRHS P g n (modeState P g n (Y₀ n)) t 1 • sinModeL2 P.hL n := by
        have h1 : P.ρ₁ • dttL2 (galerkinPhi P g Y₀ N) t =
            P.k₁ • (h2Deriv2L P.L (galerkinPhi P g Y₀ N t) +
              h1DerivL P.L (h2ToH1L P.L (galerkinPsi P g Y₀ N t)) +
              P.l • h1DerivL P.L (h2ToH1L P.L (galerkinW P g Y₀ N t))) +
            (P.l * P.k₃) • (h1DerivL P.L (h2ToH1L P.L (galerkinW P g Y₀ N t)) -
              P.l • h2ValL P.L (galerkinPhi P g Y₀ N t)) := by
          have hp1 := (hgalN N).pde1 t ht
          rw [← sub_eq_zero, ← hp1]; abel
        rw [h1]; simp_rw [galerkinPhi_def, galerkinPsi_def, galerkinW_def]
        simp only [map_sum, smul_add, smul_sub, Finset.smul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hs1 : P.ρ₁ • dttL2 (modeStrongPhi P g Y₀ n) t =
            P.k₁ • h2Deriv2L P.L (modeStrongPhi P g Y₀ n t) +
              P.k₁ • h1DerivL P.L (h2ToH1L P.L (modeStrongPsi P g Y₀ n t)) +
              P.k₁ • P.l • h1DerivL P.L (h2ToH1L P.L (modeStrongW P g Y₀ n t)) +
            ((P.l * P.k₃) • h1DerivL P.L (h2ToH1L P.L (modeStrongW P g Y₀ n t)) -
              (P.l * P.k₃) • P.l • h2ValL P.L (modeStrongPhi P g Y₀ n t)) := by
          have hp1s := (hsingle n).pde1 t ht
          simp only [smul_add, smul_sub] at hp1s
          rw [← sub_eq_zero, ← hp1s]; abel
        have hdtt1 : dttL2 (modeStrongPhi P g Y₀ n) t =
            modeRHS P g n (modeState P g n (Y₀ n)) t 1 • sinModeL2 P.hL n := by
          have hd_1 : HasDerivWithinAt (fun τ ↦ h1ValL P.L (dtH1 (modeStrongPhi P g Y₀ n) τ))
              (modeRHS P g n (modeState P g n (Y₀ n)) t 1 • sinModeL2 P.hL n) (Ici 0) t := by
            have hdt1 : ∀ r ≥ 0, dtH1 (modeStrongPhi P g Y₀ n) r =
                modeState P g n (Y₀ n) r 1 • sinModeH1 P.hL n := fun r hr ↦ by
              rw [dtH1_def]
              have hd0 := ((hasDerivWithinAt_modeState_coord P hA1.continuousOn n (Y₀ n) 0 hr
                ).congr_deriv (modeRHS_zero_eq P hA1.continuousOn n
                  (continuous_modeState P hA1.continuousOn n (Y₀ n)) r)).smul_const
                (sinModeH1 P.hL n)
              have hcomp : (fun s ↦ h2ToH1L P.L (modeStrongPhi P g Y₀ n s)) =
                  fun s ↦ modeState P g n (Y₀ n) s 0 • sinModeH1 P.hL n :=
                funext fun s ↦ by rw [modeStrongPhi_def, map_smul, h2ToH1L_sinModeH2]
              rw [hcomp]; exact hd0.derivWithin (uniqueDiffOn_Ici 0 r hr)
            refine ((hasDerivWithinAt_modeState_coord P hA1.continuousOn n (Y₀ n) 1 ht
              ).smul_const (sinModeL2 P.hL n)).congr
              (fun r (hr : 0 ≤ r) ↦ by dsimp only; rw [hdt1 r hr, map_smul, h1ValL_sinModeH1])
              (by dsimp only; rw [hdt1 t ht, map_smul, h1ValL_sinModeH1])
          rw [dttL2_def, dtL2_def]; exact hd_1.derivWithin (uniqueDiffOn_Ici 0 t ht)
        rw [← hs1, hdtt1]
      exact smul_right_injective _ P.hρ₁.ne' hlin
  have hlim : Tendsto (fun N ↦
      P.ρ₁ • dttL2 (galerkinPhi P g Y₀ N) t -
        P.k₁ • (h2Deriv2L P.L (galerkinPhi P g Y₀ N t) +
          h1DerivL P.L (h2ToH1L P.L (galerkinPsi P g Y₀ N t)) +
          P.l • h1DerivL P.L (h2ToH1L P.L (galerkinW P g Y₀ N t))) -
        (P.l * P.k₃) • (h1DerivL P.L (h2ToH1L P.L (galerkinW P g Y₀ N t)) -
          P.l • h2ValL P.L (galerkinPhi P g Y₀ N t))) atTop
      (nhds (P.ρ₁ • dttL2 (strongPhi P g Y₀) t -
        P.k₁ • (h2Deriv2L P.L (strongPhi P g Y₀ t) +
          h1DerivL P.L (h2ToH1L P.L (strongPsi P g Y₀ t)) +
          P.l • h1DerivL P.L (h2ToH1L P.L (strongW P g Y₀ t))) -
        (P.l * P.k₃) • (h1DerivL P.L (h2ToH1L P.L (strongW P g Y₀ t)) -
          P.l • h2ValL P.L (strongPhi P g Y₀ t)))) := by
    have l1 : Tendsto (fun N ↦ dttL2 (galerkinPhi P g Y₀ N) t) atTop
        (nhds (dttL2 (strongPhi P g Y₀) t)) := by
      rw [strongModal_dtt_phi hA1 hY₀ ht]; simp_rw [hdttN]
      exact hc.2.2.2.2.2.2.1.tendsto_at ⟨ht, le_rfl⟩
    have lφ := hc.1.tendsto_at ⟨ht, le_rfl⟩
    have lψ := hc.2.1.tendsto_at ⟨ht, le_rfl⟩
    have lw := hc.2.2.1.tendsto_at ⟨ht, le_rfl⟩
    exact (((l1.const_smul P.ρ₁).sub
      ((((((h2Deriv2L P.L).continuous.tendsto _).comp lφ).add
        (((h1DerivL P.L).continuous.tendsto _).comp
          (((h2ToH1L P.L).continuous.tendsto _).comp lψ))).add
        ((((h1DerivL P.L).continuous.tendsto _).comp
          (((h2ToH1L P.L).continuous.tendsto _).comp lw)).const_smul P.l)).const_smul P.k₁)).sub
      (((((h1DerivL P.L).continuous.tendsto _).comp
        (((h2ToH1L P.L).continuous.tendsto _).comp lw)).sub
        ((((h2ValL P.L).continuous.tendsto _).comp lφ).const_smul P.l)).const_smul
        (P.l * P.k₃)))
  have hzero : Tendsto (fun N ↦
      P.ρ₁ • dttL2 (galerkinPhi P g Y₀ N) t -
        P.k₁ • (h2Deriv2L P.L (galerkinPhi P g Y₀ N t) +
          h1DerivL P.L (h2ToH1L P.L (galerkinPsi P g Y₀ N t)) +
          P.l • h1DerivL P.L (h2ToH1L P.L (galerkinW P g Y₀ N t))) -
        (P.l * P.k₃) • (h1DerivL P.L (h2ToH1L P.L (galerkinW P g Y₀ N t)) -
          P.l • h2ValL P.L (galerkinPhi P g Y₀ N t))) atTop (nhds 0) :=
    tendsto_const_nhds.congr fun N ↦ ((hgalN N).pde1 t ht).symm
  exact tendsto_nhds_unique hlim hzero

private lemma strongModal_pde2 {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {Y₀ : ℕ → ModeVec}
    (hY₀ : Summable fun n ↦
      (1 + modeFreq P.L n ^ 4) * (Y₀ n 0 ^ 2 + Y₀ n 2 ^ 2 + Y₀ n 4 ^ 2) +
        (1 + modeFreq P.L n ^ 2) * (Y₀ n 1 ^ 2 + Y₀ n 3 ^ 2 + Y₀ n 5 ^ 2))
    (hcont_ψ : ContinuousOn (strongPsi P g Y₀) (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    P.ρ₂ • dttL2 (strongPsi P g Y₀) t - P.k₂ • h2Deriv2L P.L (strongPsi P g Y₀ t) +
      P.k₁ • (h1DerivL P.L (h2ToH1L P.L (strongPhi P g Y₀ t)) +
        h2ValL P.L (strongPsi P g Y₀ t) + P.l • h2ValL P.L (strongW P g Y₀ t)) +
      (∫ s in (0 : ℝ)..t, g (t - s) • h2Deriv2L P.L (strongPsi P g Y₀ s)) = 0 := by
  have hgalN := isStrongSolution_galerkin (P := P) hA1.continuousOn Y₀
  have hsingle := strongModal_single hA1 Y₀
  have hc := strongModal_conv hA1 hY₀ ht
  have hdttN : ∀ N, dttL2 (galerkinPsi P g Y₀ N) t =
      ∑ n ∈ Finset.range N, modeRHS P g n (modeState P g n (Y₀ n)) t 3 • cosModeL2 P.hL n :=
    fun N ↦ by
      have hlin : P.ρ₂ • dttL2 (galerkinPsi P g Y₀ N) t =
          P.ρ₂ • ∑ n ∈ Finset.range N,
            modeRHS P g n (modeState P g n (Y₀ n)) t 3 • cosModeL2 P.hL n := by
        have h1' : P.ρ₂ • dttL2 (galerkinPsi P g Y₀ N) t =
            P.k₂ • h2Deriv2L P.L (galerkinPsi P g Y₀ N t) -
              P.k₁ • (h1DerivL P.L (h2ToH1L P.L (galerkinPhi P g Y₀ N t)) +
                h2ValL P.L (galerkinPsi P g Y₀ N t) +
                P.l • h2ValL P.L (galerkinW P g Y₀ N t)) -
              (∫ s in (0 : ℝ)..t, g (t - s) • h2Deriv2L P.L (galerkinPsi P g Y₀ N s)) := by
          have hp2 := (hgalN N).pde2 t ht
          rw [← sub_eq_zero, ← hp2]; abel
        rw [h1']; simp_rw [galerkinPhi_def, galerkinPsi_def, galerkinW_def]
        have hint_sum : (∫ s in (0 : ℝ)..t, g (t - s) •
            h2Deriv2L P.L (∑ n ∈ Finset.range N, modeStrongPsi P g Y₀ n s)) =
            ∑ n ∈ Finset.range N, ∫ s in (0 : ℝ)..t,
              g (t - s) • h2Deriv2L P.L (modeStrongPsi P g Y₀ n s) := by
          simp_rw [map_sum, Finset.smul_sum]
          have hint_term : ∀ n, IntervalIntegrable
              (fun s ↦ g (t - s) • h2Deriv2L P.L (modeStrongPsi P g Y₀ n s)) volume 0 t :=
            fun n ↦ ((hA1.continuousOn.comp (continuousOn_const.sub continuousOn_id)
              fun _ (hs : _ ∈ Icc 0 t) ↦ sub_nonneg.mpr hs.2).smul
              (((h2Deriv2L P.L).continuous.comp_continuousOn ((hsingle n).cont_ψ.mono
                Icc_subset_Ici_self)))).intervalIntegrable_of_Icc ht
          suffices h : ∀ M,
              (∫ s in (0 : ℝ)..t,
                ∑ n ∈ Finset.range M, g (t - s) • h2Deriv2L P.L (modeStrongPsi P g Y₀ n s)) =
                (∑ n ∈ Finset.range M, ∫ s in (0 : ℝ)..t,
                  g (t - s) • h2Deriv2L P.L (modeStrongPsi P g Y₀ n s)) ∧
              IntervalIntegrable
                (fun s ↦ ∑ n ∈ Finset.range M,
                  g (t - s) • h2Deriv2L P.L (modeStrongPsi P g Y₀ n s)) volume 0 t from (h N).1
          intro M; induction M with
          | zero => simp
          | succ M ih =>
            simp_rw [Finset.sum_range_succ]
            exact ⟨(intervalIntegral.integral_add ih.2 (hint_term M)).trans
              (congrArg (· + _) ih.1), ih.2.add (hint_term M)⟩
        rw [hint_sum]
        simp only [map_sum, smul_add, Finset.smul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hs2 : P.ρ₂ • dttL2 (modeStrongPsi P g Y₀ n) t =
            P.k₂ • h2Deriv2L P.L (modeStrongPsi P g Y₀ n t) -
              (P.k₁ • h1DerivL P.L (h2ToH1L P.L (modeStrongPhi P g Y₀ n t)) +
                P.k₁ • h2ValL P.L (modeStrongPsi P g Y₀ n t) +
                P.k₁ • P.l • h2ValL P.L (modeStrongW P g Y₀ n t)) -
              (∫ s in (0 : ℝ)..t, g (t - s) • h2Deriv2L P.L (modeStrongPsi P g Y₀ n s)) := by
          have hp2s := (hsingle n).pde2 t ht
          simp only [smul_add] at hp2s
          rw [← sub_eq_zero, ← hp2s]; abel
        have hdtt2 : dttL2 (modeStrongPsi P g Y₀ n) t =
            modeRHS P g n (modeState P g n (Y₀ n)) t 3 • cosModeL2 P.hL n := by
          have hd_3 : HasDerivWithinAt (fun τ ↦ h1ValL P.L (dtH1 (modeStrongPsi P g Y₀ n) τ))
              (modeRHS P g n (modeState P g n (Y₀ n)) t 3 • cosModeL2 P.hL n) (Ici 0) t := by
            have hdt3 : ∀ r ≥ 0, dtH1 (modeStrongPsi P g Y₀ n) r =
                modeState P g n (Y₀ n) r 3 • cosModeH1 P.hL n := fun r hr ↦ by
              rw [dtH1_def]
              have hd0 := ((hasDerivWithinAt_modeState_coord P hA1.continuousOn n (Y₀ n) 2 hr
                ).congr_deriv (modeRHS_two_eq P hA1.continuousOn n
                  (continuous_modeState P hA1.continuousOn n (Y₀ n)) r)).smul_const
                (cosModeH1 P.hL n)
              have hcomp : (fun s ↦ h2ToH1L P.L (modeStrongPsi P g Y₀ n s)) =
                  fun s ↦ modeState P g n (Y₀ n) s 2 • cosModeH1 P.hL n :=
                funext fun s ↦ by rw [modeStrongPsi_def, map_smul, h2ToH1L_cosModeH2]
              rw [hcomp]; exact hd0.derivWithin (uniqueDiffOn_Ici 0 r hr)
            refine ((hasDerivWithinAt_modeState_coord P hA1.continuousOn n (Y₀ n) 3 ht
              ).smul_const (cosModeL2 P.hL n)).congr
              (fun r (hr : 0 ≤ r) ↦ by dsimp only; rw [hdt3 r hr, map_smul, h1ValL_cosModeH1])
              (by dsimp only; rw [hdt3 t ht, map_smul, h1ValL_cosModeH1])
          rw [dttL2_def, dtL2_def]; exact hd_3.derivWithin (uniqueDiffOn_Ici 0 t ht)
        rw [← hs2, hdtt2]
      exact smul_right_injective _ P.hρ₂.ne' hlin
  have hint_lim : Tendsto (fun N ↦ ∫ s in (0 : ℝ)..t,
      g (t - s) • h2Deriv2L P.L (galerkinPsi P g Y₀ N s)) atTop
      (nhds (∫ s in (0 : ℝ)..t, g (t - s) • h2Deriv2L P.L (strongPsi P g Y₀ s))) := by
    have hunif := ((h2Deriv2L P.L).uniformContinuous.comp_tendstoUniformlyOn hc.2.1)
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hg0 := hA1.zero_pos
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hunif (ε / (g 0 * t + 1)) (by positivity))
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hint_N : IntervalIntegrable
        (fun s ↦ g (t - s) • h2Deriv2L P.L (galerkinPsi P g Y₀ N s)) volume 0 t :=
      ((hA1.continuousOn.comp (continuousOn_const.sub continuousOn_id)
        fun _ (hs : _ ∈ Icc 0 t) ↦ sub_nonneg.mpr hs.2).smul
        (((h2Deriv2L P.L).continuous.comp_continuousOn
          ((hgalN N).cont_ψ.mono Icc_subset_Ici_self)))).intervalIntegrable_of_Icc ht
    have hint_ψ : IntervalIntegrable
        (fun s ↦ g (t - s) • h2Deriv2L P.L (strongPsi P g Y₀ s)) volume 0 t :=
      ((hA1.continuousOn.comp (continuousOn_const.sub continuousOn_id)
        fun _ (hs : _ ∈ Icc 0 t) ↦ sub_nonneg.mpr hs.2).smul
        (((h2Deriv2L P.L).continuous.comp_continuousOn
          (hcont_ψ.mono Icc_subset_Ici_self)))).intervalIntegrable_of_Icc ht
    rw [dist_eq_norm, ← intervalIntegral.integral_sub hint_N hint_ψ]
    have hmono_int : (∫ s in (0 : ℝ)..t, ‖g (t - s) • h2Deriv2L P.L (galerkinPsi P g Y₀ N s) -
          g (t - s) • h2Deriv2L P.L (strongPsi P g Y₀ s)‖) ≤
        ∫ _ in (0 : ℝ)..t, g 0 * (ε / (g 0 * t + 1)) :=
      intervalIntegral.integral_mono_on ht (hint_N.sub hint_ψ).norm
        intervalIntegrable_const fun s hs ↦ by
          rw [← smul_sub, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (hA1.nonneg _ (sub_nonneg.mpr hs.2)), ← dist_eq_norm, dist_comm]
          exact mul_le_mul (hA1.antitone le_rfl (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hs.2))
            (hN₀ N hN s hs).le dist_nonneg (hA1.nonneg 0 le_rfl)
    have hmono := (intervalIntegral.norm_integral_le_integral_norm ht).trans hmono_int
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    have hlt : t * (g 0 * (ε / (g 0 * t + 1))) < ε := by
      rw [show t * (g 0 * (ε / (g 0 * t + 1))) = (ε * (g 0 * t)) / (g 0 * t + 1) by ring,
        div_lt_iff₀ (by positivity)]
      nlinarith [hA1.nonneg 0 le_rfl]
    exact hmono.trans_lt hlt
  have hlim : Tendsto (fun N ↦
      P.ρ₂ • dttL2 (galerkinPsi P g Y₀ N) t - P.k₂ • h2Deriv2L P.L (galerkinPsi P g Y₀ N t) +
        P.k₁ • (h1DerivL P.L (h2ToH1L P.L (galerkinPhi P g Y₀ N t)) +
          h2ValL P.L (galerkinPsi P g Y₀ N t) + P.l • h2ValL P.L (galerkinW P g Y₀ N t)) +
        (∫ s in (0 : ℝ)..t, g (t - s) • h2Deriv2L P.L (galerkinPsi P g Y₀ N s))) atTop
      (nhds (P.ρ₂ • dttL2 (strongPsi P g Y₀) t - P.k₂ • h2Deriv2L P.L (strongPsi P g Y₀ t) +
        P.k₁ • (h1DerivL P.L (h2ToH1L P.L (strongPhi P g Y₀ t)) +
          h2ValL P.L (strongPsi P g Y₀ t) + P.l • h2ValL P.L (strongW P g Y₀ t)) +
        (∫ s in (0 : ℝ)..t, g (t - s) • h2Deriv2L P.L (strongPsi P g Y₀ s)))) := by
    have l3 : Tendsto (fun N ↦ dttL2 (galerkinPsi P g Y₀ N) t) atTop
        (nhds (dttL2 (strongPsi P g Y₀) t)) := by
      rw [strongModal_dtt_psi hA1 hY₀ ht]; simp_rw [hdttN]
      exact hc.2.2.2.2.2.2.2.1.tendsto_at ⟨ht, le_rfl⟩
    have lφ := hc.1.tendsto_at ⟨ht, le_rfl⟩
    have lψ := hc.2.1.tendsto_at ⟨ht, le_rfl⟩
    have lw := hc.2.2.1.tendsto_at ⟨ht, le_rfl⟩
    exact ((((l3.const_smul P.ρ₂).sub
      ((((h2Deriv2L P.L).continuous.tendsto _).comp lψ).const_smul P.k₂)).add
      ((((((h1DerivL P.L).continuous.tendsto _).comp
        (((h2ToH1L P.L).continuous.tendsto _).comp lφ)).add
        (((h2ValL P.L).continuous.tendsto _).comp lψ)).add
        ((((h2ValL P.L).continuous.tendsto _).comp lw).const_smul P.l)).const_smul P.k₁)).add
      hint_lim)
  have hzero : Tendsto (fun N ↦
      P.ρ₂ • dttL2 (galerkinPsi P g Y₀ N) t - P.k₂ • h2Deriv2L P.L (galerkinPsi P g Y₀ N t) +
        P.k₁ • (h1DerivL P.L (h2ToH1L P.L (galerkinPhi P g Y₀ N t)) +
          h2ValL P.L (galerkinPsi P g Y₀ N t) + P.l • h2ValL P.L (galerkinW P g Y₀ N t)) +
        (∫ s in (0 : ℝ)..t, g (t - s) • h2Deriv2L P.L (galerkinPsi P g Y₀ N s))) atTop
      (nhds 0) :=
    tendsto_const_nhds.congr fun N ↦ ((hgalN N).pde2 t ht).symm
  exact tendsto_nhds_unique hlim hzero

private lemma strongModal_pde3 {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {Y₀ : ℕ → ModeVec}
    (hY₀ : Summable fun n ↦
      (1 + modeFreq P.L n ^ 4) * (Y₀ n 0 ^ 2 + Y₀ n 2 ^ 2 + Y₀ n 4 ^ 2) +
        (1 + modeFreq P.L n ^ 2) * (Y₀ n 1 ^ 2 + Y₀ n 3 ^ 2 + Y₀ n 5 ^ 2))
    {t : ℝ} (ht : 0 ≤ t) :
    P.ρ₁ • dttL2 (strongW P g Y₀) t -
      P.k₃ • (h2Deriv2L P.L (strongW P g Y₀ t) -
        P.l • h1DerivL P.L (h2ToH1L P.L (strongPhi P g Y₀ t))) +
      (P.l * P.k₁) • (h1DerivL P.L (h2ToH1L P.L (strongPhi P g Y₀ t)) +
        h2ValL P.L (strongPsi P g Y₀ t) + P.l • h2ValL P.L (strongW P g Y₀ t)) = 0 := by
  have hgalN := isStrongSolution_galerkin (P := P) hA1.continuousOn Y₀
  have hsingle := strongModal_single hA1 Y₀
  have hc := strongModal_conv hA1 hY₀ ht
  have hdttN : ∀ N, dttL2 (galerkinW P g Y₀ N) t =
      ∑ n ∈ Finset.range N, modeRHS P g n (modeState P g n (Y₀ n)) t 5 • cosModeL2 P.hL n :=
    fun N ↦ by
      have hlin : P.ρ₁ • dttL2 (galerkinW P g Y₀ N) t =
          P.ρ₁ • ∑ n ∈ Finset.range N,
            modeRHS P g n (modeState P g n (Y₀ n)) t 5 • cosModeL2 P.hL n := by
        have h1 : P.ρ₁ • dttL2 (galerkinW P g Y₀ N) t =
            P.k₃ • (h2Deriv2L P.L (galerkinW P g Y₀ N t) -
              P.l • h1DerivL P.L (h2ToH1L P.L (galerkinPhi P g Y₀ N t))) -
            (P.l * P.k₁) • (h1DerivL P.L (h2ToH1L P.L (galerkinPhi P g Y₀ N t)) +
              h2ValL P.L (galerkinPsi P g Y₀ N t) +
              P.l • h2ValL P.L (galerkinW P g Y₀ N t)) := by
          have hp3 := (hgalN N).pde3 t ht
          rw [← sub_eq_zero, ← hp3]; abel
        rw [h1]; simp_rw [galerkinPhi_def, galerkinPsi_def, galerkinW_def]
        simp only [map_sum, smul_add, smul_sub, Finset.smul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hs3 : P.ρ₁ • dttL2 (modeStrongW P g Y₀ n) t =
            (P.k₃ • h2Deriv2L P.L (modeStrongW P g Y₀ n t) -
              P.k₃ • P.l • h1DerivL P.L (h2ToH1L P.L (modeStrongPhi P g Y₀ n t))) -
            ((P.l * P.k₁) • h1DerivL P.L (h2ToH1L P.L (modeStrongPhi P g Y₀ n t)) +
              (P.l * P.k₁) • h2ValL P.L (modeStrongPsi P g Y₀ n t) +
              (P.l * P.k₁) • P.l • h2ValL P.L (modeStrongW P g Y₀ n t)) := by
          have hp3s := (hsingle n).pde3 t ht
          simp only [smul_add, smul_sub] at hp3s
          rw [← sub_eq_zero, ← hp3s]; abel
        have hdtt3 : dttL2 (modeStrongW P g Y₀ n) t =
            modeRHS P g n (modeState P g n (Y₀ n)) t 5 • cosModeL2 P.hL n := by
          have hd_5 : HasDerivWithinAt (fun τ ↦ h1ValL P.L (dtH1 (modeStrongW P g Y₀ n) τ))
              (modeRHS P g n (modeState P g n (Y₀ n)) t 5 • cosModeL2 P.hL n) (Ici 0) t := by
            have hdt5 : ∀ r ≥ 0, dtH1 (modeStrongW P g Y₀ n) r =
                modeState P g n (Y₀ n) r 5 • cosModeH1 P.hL n := fun r hr ↦ by
              rw [dtH1_def]
              have hd0 := ((hasDerivWithinAt_modeState_coord P hA1.continuousOn n (Y₀ n) 4 hr
                ).congr_deriv (modeRHS_four_eq P hA1.continuousOn n
                  (continuous_modeState P hA1.continuousOn n (Y₀ n)) r)).smul_const
                (cosModeH1 P.hL n)
              have hcomp : (fun s ↦ h2ToH1L P.L (modeStrongW P g Y₀ n s)) =
                  fun s ↦ modeState P g n (Y₀ n) s 4 • cosModeH1 P.hL n :=
                funext fun s ↦ by rw [modeStrongW_def, map_smul, h2ToH1L_cosModeH2]
              rw [hcomp]; exact hd0.derivWithin (uniqueDiffOn_Ici 0 r hr)
            refine ((hasDerivWithinAt_modeState_coord P hA1.continuousOn n (Y₀ n) 5 ht
              ).smul_const (cosModeL2 P.hL n)).congr
              (fun r (hr : 0 ≤ r) ↦ by dsimp only; rw [hdt5 r hr, map_smul, h1ValL_cosModeH1])
              (by dsimp only; rw [hdt5 t ht, map_smul, h1ValL_cosModeH1])
          rw [dttL2_def, dtL2_def]; exact hd_5.derivWithin (uniqueDiffOn_Ici 0 t ht)
        rw [← hs3, hdtt3]
      exact smul_right_injective _ P.hρ₁.ne' hlin
  have hlim : Tendsto (fun N ↦
      P.ρ₁ • dttL2 (galerkinW P g Y₀ N) t -
        P.k₃ • (h2Deriv2L P.L (galerkinW P g Y₀ N t) -
          P.l • h1DerivL P.L (h2ToH1L P.L (galerkinPhi P g Y₀ N t))) +
        (P.l * P.k₁) • (h1DerivL P.L (h2ToH1L P.L (galerkinPhi P g Y₀ N t)) +
          h2ValL P.L (galerkinPsi P g Y₀ N t) + P.l • h2ValL P.L (galerkinW P g Y₀ N t))) atTop
      (nhds (P.ρ₁ • dttL2 (strongW P g Y₀) t -
        P.k₃ • (h2Deriv2L P.L (strongW P g Y₀ t) -
          P.l • h1DerivL P.L (h2ToH1L P.L (strongPhi P g Y₀ t))) +
        (P.l * P.k₁) • (h1DerivL P.L (h2ToH1L P.L (strongPhi P g Y₀ t)) +
          h2ValL P.L (strongPsi P g Y₀ t) + P.l • h2ValL P.L (strongW P g Y₀ t)))) := by
    have l5 : Tendsto (fun N ↦ dttL2 (galerkinW P g Y₀ N) t) atTop
        (nhds (dttL2 (strongW P g Y₀) t)) := by
      rw [strongModal_dtt_w hA1 hY₀ ht]; simp_rw [hdttN]
      exact hc.2.2.2.2.2.2.2.2.tendsto_at ⟨ht, le_rfl⟩
    have lφ := hc.1.tendsto_at ⟨ht, le_rfl⟩
    have lψ := hc.2.1.tendsto_at ⟨ht, le_rfl⟩
    have lw := hc.2.2.1.tendsto_at ⟨ht, le_rfl⟩
    exact (((l5.const_smul P.ρ₁).sub
      (((((h2Deriv2L P.L).continuous.tendsto _).comp lw).sub
        ((((h1DerivL P.L).continuous.tendsto _).comp
          (((h2ToH1L P.L).continuous.tendsto _).comp lφ)).const_smul P.l)).const_smul
        P.k₃)).add
      ((((((h1DerivL P.L).continuous.tendsto _).comp
        (((h2ToH1L P.L).continuous.tendsto _).comp lφ)).add
        (((h2ValL P.L).continuous.tendsto _).comp lψ)).add
        ((((h2ValL P.L).continuous.tendsto _).comp lw).const_smul P.l)).const_smul
        (P.l * P.k₁)))
  have hzero : Tendsto (fun N ↦
      P.ρ₁ • dttL2 (galerkinW P g Y₀ N) t -
        P.k₃ • (h2Deriv2L P.L (galerkinW P g Y₀ N t) -
          P.l • h1DerivL P.L (h2ToH1L P.L (galerkinPhi P g Y₀ N t))) +
        (P.l * P.k₁) • (h1DerivL P.L (h2ToH1L P.L (galerkinPhi P g Y₀ N t)) +
          h2ValL P.L (galerkinPsi P g Y₀ N t) + P.l • h2ValL P.L (galerkinW P g Y₀ N t))) atTop
      (nhds 0) :=
    tendsto_const_nhds.congr fun N ↦ ((hgalN N).pde3 t ht).symm
  exact tendsto_nhds_unique hlim hzero

private theorem exists_strongSolution_of_modal {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g)
    {φ₀ : SpaceH2 P.L} (hφ₀ : φ₀ ∈ DirichletH2 P.L)
    {φ₁ : SpaceH1 P.L} (hφ₁ : φ₁ ∈ DirichletH1 P.L)
    {ψ₀ : SpaceH2 P.L} (hψ₀ : ψ₀ ∈ MeanZeroNeumannH2 P.L)
    {ψ₁ : SpaceH1 P.L} (hψ₁ : ψ₁ ∈ MeanZeroH1 P.L)
    {w₀ : SpaceH2 P.L} (hw₀ : w₀ ∈ MeanZeroNeumannH2 P.L)
    {w₁ : SpaceH1 P.L} (hw₁ : w₁ ∈ MeanZeroH1 P.L)
    (Y₀ : ℕ → ModeVec)
    (hY₀_eq : Y₀ = initialModalState P (h2ToH1L P.L φ₀) (h1ValL P.L φ₁)
      (h2ToH1L P.L ψ₀) (h1ValL P.L ψ₁) (h2ToH1L P.L w₀) (h1ValL P.L w₁))
    (hY₀ : Summable fun n ↦
      (1 + modeFreq P.L n ^ 4) * (Y₀ n 0 ^ 2 + Y₀ n 2 ^ 2 + Y₀ n 4 ^ 2) +
        (1 + modeFreq P.L n ^ 2) * (Y₀ n 1 ^ 2 + Y₀ n 3 ^ 2 + Y₀ n 5 ^ 2)) :
    ∃ φ ψ w : ℝ → SpaceH2 P.L,
      IsStrongSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w := by
  have hsingle := strongModal_single hA1 Y₀
  have hconv := fun (T : ℝ) (hT : 0 ≤ T) ↦ strongModal_conv hA1 hY₀ hT
  have hcont_φ : ContinuousOn (strongPhi P g Y₀) (Ici 0) :=
    continuousOn_of_tendstoUniformlyOn
      (fun N ↦ (continuousOn_sum (I := Finset.range N) fun n _ ↦ (hsingle n).cont_φ).congr
        fun t _ ↦ galerkinPhi_def P g Y₀ N t)
      (fun T hT ↦ (hconv T hT).1)
  have hcont_ψ : ContinuousOn (strongPsi P g Y₀) (Ici 0) :=
    continuousOn_of_tendstoUniformlyOn
      (fun N ↦ (continuousOn_sum (I := Finset.range N) fun n _ ↦ (hsingle n).cont_ψ).congr
        fun t _ ↦ galerkinPsi_def P g Y₀ N t)
      (fun T hT ↦ (hconv T hT).2.1)
  have hcont_w : ContinuousOn (strongW P g Y₀) (Ici 0) :=
    continuousOn_of_tendstoUniformlyOn
      (fun N ↦ (continuousOn_sum (I := Finset.range N) fun n _ ↦ (hsingle n).cont_w).congr
        fun t _ ↦ galerkinW_def P g Y₀ N t)
      (fun T hT ↦ (hconv T hT).2.2.1)
  have hcont_φt : ContinuousOn (strongPhit P g Y₀) (Ici 0) :=
    continuousOn_of_tendstoUniformlyOn
      (fun N ↦ continuousOn_sum (I := Finset.range N) fun n _ ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 6)).continuous.comp
          (continuous_modeState P hA1.continuousOn n (Y₀ n))).continuousOn.smul continuousOn_const)
      (fun T hT ↦ (hconv T hT).2.2.2.1)
  have hcont_ψt : ContinuousOn (strongPsit P g Y₀) (Ici 0) :=
    continuousOn_of_tendstoUniformlyOn
      (fun N ↦ continuousOn_sum (I := Finset.range N) fun n _ ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 6)).continuous.comp
          (continuous_modeState P hA1.continuousOn n (Y₀ n))).continuousOn.smul continuousOn_const)
      (fun T hT ↦ (hconv T hT).2.2.2.2.1)
  have hcont_wt : ContinuousOn (strongWt P g Y₀) (Ici 0) :=
    continuousOn_of_tendstoUniformlyOn
      (fun N ↦ continuousOn_sum (I := Finset.range N) fun n _ ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 6)).continuous.comp
          (continuous_modeState P hA1.continuousOn n (Y₀ n))).continuousOn.smul continuousOn_const)
      (fun T hT ↦ (hconv T hT).2.2.2.2.2.1)
  have hcont_φtt : ContinuousOn (strongPhitt P g Y₀) (Ici 0) :=
    continuousOn_of_tendstoUniformlyOn
      (fun N ↦ continuousOn_sum (I := Finset.range N) fun n _ ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 6)).continuous.comp
          (continuous_modeRHS P hA1.continuousOn n
            (continuous_modeState P hA1.continuousOn n (Y₀ n)))).continuousOn.smul
          continuousOn_const)
      (fun T hT ↦ (hconv T hT).2.2.2.2.2.2.1)
  have hcont_ψtt : ContinuousOn (strongPsitt P g Y₀) (Ici 0) :=
    continuousOn_of_tendstoUniformlyOn
      (fun N ↦ continuousOn_sum (I := Finset.range N) fun n _ ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 6)).continuous.comp
          (continuous_modeRHS P hA1.continuousOn n
            (continuous_modeState P hA1.continuousOn n (Y₀ n)))).continuousOn.smul
          continuousOn_const)
      (fun T hT ↦ (hconv T hT).2.2.2.2.2.2.2.1)
  have hcont_wtt : ContinuousOn (strongWtt P g Y₀) (Ici 0) :=
    continuousOn_of_tendstoUniformlyOn
      (fun N ↦ continuousOn_sum (I := Finset.range N) fun n _ ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 6)).continuous.comp
          (continuous_modeRHS P hA1.continuousOn n
            (continuous_modeState P hA1.continuousOn n (Y₀ n)))).continuousOn.smul
          continuousOn_const)
      (fun T hT ↦ (hconv T hT).2.2.2.2.2.2.2.2)
  refine ⟨strongPhi P g Y₀, strongPsi P g Y₀, strongW P g Y₀,
    { mem_φ := fun t ht ↦ (isClosed_dirichletH2 P.L).mem_of_tendsto
        ((hconv t ht).1.tendsto_at ⟨ht, le_rfl⟩)
        (Eventually.of_forall fun N ↦ by
          rw [galerkinPhi_def]; exact Submodule.sum_mem _ fun n _ ↦ (hsingle n).mem_φ t ht)
      mem_ψ := fun t ht ↦ (isClosed_meanZeroNeumannH2 P.L).mem_of_tendsto
        ((hconv t ht).2.1.tendsto_at ⟨ht, le_rfl⟩)
        (Eventually.of_forall fun N ↦ by
          rw [galerkinPsi_def]; exact Submodule.sum_mem _ fun n _ ↦ (hsingle n).mem_ψ t ht)
      mem_w := fun t ht ↦ (isClosed_meanZeroNeumannH2 P.L).mem_of_tendsto
        ((hconv t ht).2.2.1.tendsto_at ⟨ht, le_rfl⟩)
        (Eventually.of_forall fun N ↦ by
          rw [galerkinW_def]; exact Submodule.sum_mem _ fun n _ ↦ (hsingle n).mem_w t ht)
      cont_φ := hcont_φ
      cont_ψ := hcont_ψ
      cont_w := hcont_w
      diff_φ := fun t ht ↦ (strongModal_hd_phi hA1 hY₀ t ht).differentiableWithinAt
      diff_ψ := fun t ht ↦ (strongModal_hd_psi hA1 hY₀ t ht).differentiableWithinAt
      diff_w := fun t ht ↦ (strongModal_hd_w hA1 hY₀ t ht).differentiableWithinAt
      cont_dt_φ := hcont_φt.congr fun t ht ↦ strongModal_dt_phi hA1 hY₀ ht
      cont_dt_ψ := hcont_ψt.congr fun t ht ↦ strongModal_dt_psi hA1 hY₀ ht
      cont_dt_w := hcont_wt.congr fun t ht ↦ strongModal_dt_w hA1 hY₀ ht
      mem_dt_φ := fun t ht ↦ by
        rw [strongModal_dt_phi hA1 hY₀ ht]
        exact (isClosed_dirichletH1 P.L).mem_of_tendsto
          ((hconv t ht).2.2.2.1.tendsto_at ⟨ht, le_rfl⟩)
          (Eventually.of_forall fun N ↦ Submodule.sum_mem _ fun n _ ↦
            Submodule.smul_mem _ _ (sinModeH1_mem_dirichletH1 P.hL n))
      mem_dt_ψ := fun t ht ↦ by
        rw [strongModal_dt_psi hA1 hY₀ ht]
        exact (isClosed_meanZeroH1 P.L).mem_of_tendsto
          ((hconv t ht).2.2.2.2.1.tendsto_at ⟨ht, le_rfl⟩)
          (Eventually.of_forall fun N ↦ Submodule.sum_mem _ fun n _ ↦
            Submodule.smul_mem _ _ (cosModeH1_mem_meanZeroH1 P.hL n))
      mem_dt_w := fun t ht ↦ by
        rw [strongModal_dt_w hA1 hY₀ ht]
        exact (isClosed_meanZeroH1 P.L).mem_of_tendsto
          ((hconv t ht).2.2.2.2.2.1.tendsto_at ⟨ht, le_rfl⟩)
          (Eventually.of_forall fun N ↦ Submodule.sum_mem _ fun n _ ↦
            Submodule.smul_mem _ _ (cosModeH1_mem_meanZeroH1 P.hL n))
      diff2_φ := fun t ht ↦ (strongModal_hd2_phi hA1 hY₀ t ht).differentiableWithinAt
      diff2_ψ := fun t ht ↦ (strongModal_hd2_psi hA1 hY₀ t ht).differentiableWithinAt
      diff2_w := fun t ht ↦ (strongModal_hd2_w hA1 hY₀ t ht).differentiableWithinAt
      cont_dtt_φ := hcont_φtt.congr fun t ht ↦ strongModal_dtt_phi hA1 hY₀ ht
      cont_dtt_ψ := hcont_ψtt.congr fun t ht ↦ strongModal_dtt_psi hA1 hY₀ ht
      cont_dtt_w := hcont_wtt.congr fun t ht ↦ strongModal_dtt_w hA1 hY₀ ht
      pde1 := fun _ ht ↦ strongModal_pde1 hA1 hY₀ ht
      pde2 := fun _ ht ↦ strongModal_pde2 hA1 hY₀ hcont_ψ ht
      pde3 := fun _ ht ↦ strongModal_pde3 hA1 hY₀ ht
      ic_φ := by
        have h0 : strongPhi P g Y₀ 0 = ∑' n, Y₀ n 0 • sinModeH2 P.hL n := by
          dsimp only [strongPhi]
          refine tsum_congr fun n ↦ ?_
          rw [modeStrongPhi_def, modeState_zero]
        rw [h0]
        have h1 : (∑' n, Y₀ n 0 • sinModeH2 P.hL n) =
            ∑' n, ⟪h2ValL P.L φ₀, sinModeL2 P.hL n⟫_ℝ • sinModeH2 P.hL n := by
          refine tsum_congr fun n ↦ ?_
          rw [hY₀_eq, initialModalState_def, mkModeVec_zero, h2ValL_apply]
        rw [h1]; exact (hasSum_sinModeH2 P.hL hφ₀).tsum_eq
      ic_φt := by
        rw [strongModal_dt_phi hA1 hY₀ le_rfl]
        have h0 : strongPhit P g Y₀ 0 = ∑' n, Y₀ n 1 • sinModeH1 P.hL n := by
          dsimp only [strongPhit]; refine tsum_congr fun n ↦ ?_; rw [modeState_zero]
        rw [h0]
        have h1 : (∑' n, Y₀ n 1 • sinModeH1 P.hL n) =
            ∑' n, ⟪h1ValL P.L φ₁, sinModeL2 P.hL n⟫_ℝ • sinModeH1 P.hL n := by
          refine tsum_congr fun n ↦ ?_; rw [hY₀_eq, initialModalState_def, mkModeVec_one]
        rw [h1]; exact (hasSum_sinModeH1 P.hL hφ₁).tsum_eq
      ic_ψ := by
        have h0 : strongPsi P g Y₀ 0 = ∑' n, Y₀ n 2 • cosModeH2 P.hL n := by
          dsimp only [strongPsi]
          refine tsum_congr fun n ↦ ?_
          rw [modeStrongPsi_def, modeState_zero]
        rw [h0]
        have h1 : (∑' n, Y₀ n 2 • cosModeH2 P.hL n) =
            ∑' n, ⟪h2ValL P.L ψ₀, cosModeL2 P.hL n⟫_ℝ • cosModeH2 P.hL n := by
          refine tsum_congr fun n ↦ ?_
          rw [hY₀_eq, initialModalState_def, mkModeVec_two, h2ValL_apply]
        rw [h1]; exact (hasSum_cosModeH2 P.hL hψ₀).tsum_eq
      ic_ψt := by
        rw [strongModal_dt_psi hA1 hY₀ le_rfl]
        have h0 : strongPsit P g Y₀ 0 = ∑' n, Y₀ n 3 • cosModeH1 P.hL n := by
          dsimp only [strongPsit]; refine tsum_congr fun n ↦ ?_; rw [modeState_zero]
        rw [h0]
        have h1 : (∑' n, Y₀ n 3 • cosModeH1 P.hL n) =
            ∑' n, ⟪h1ValL P.L ψ₁, cosModeL2 P.hL n⟫_ℝ • cosModeH1 P.hL n := by
          refine tsum_congr fun n ↦ ?_; rw [hY₀_eq, initialModalState_def, mkModeVec_three]
        rw [h1]; exact (hasSum_cosModeH1 P.hL hψ₁).tsum_eq
      ic_w := by
        have h0 : strongW P g Y₀ 0 = ∑' n, Y₀ n 4 • cosModeH2 P.hL n := by
          dsimp only [strongW]; refine tsum_congr fun n ↦ ?_; rw [modeStrongW_def, modeState_zero]
        rw [h0]
        have h1 : (∑' n, Y₀ n 4 • cosModeH2 P.hL n) =
            ∑' n, ⟪h2ValL P.L w₀, cosModeL2 P.hL n⟫_ℝ • cosModeH2 P.hL n := by
          refine tsum_congr fun n ↦ ?_
          rw [hY₀_eq, initialModalState_def, mkModeVec_four, h2ValL_apply]
        rw [h1]; exact (hasSum_cosModeH2 P.hL hw₀).tsum_eq
      ic_wt := by
        rw [strongModal_dt_w hA1 hY₀ le_rfl]
        have h0 : strongWt P g Y₀ 0 = ∑' n, Y₀ n 5 • cosModeH1 P.hL n := by
          dsimp only [strongWt]; refine tsum_congr fun n ↦ ?_; rw [modeState_zero]
        rw [h0]
        have h1 : (∑' n, Y₀ n 5 • cosModeH1 P.hL n) =
            ∑' n, ⟪h1ValL P.L w₁, cosModeL2 P.hL n⟫_ℝ • cosModeH1 P.hL n := by
          refine tsum_congr fun n ↦ ?_; rw [hY₀_eq, initialModalState_def, mkModeVec_five]
        rw [h1]; exact (hasSum_cosModeH1 P.hL hw₁).tsum_eq }⟩

/-- **Theorem 2.1 (Strong Regularity)** (`\label{t1s2}`, `main.tex:429`): for initial data
`(φ₀, φ₁) ∈ (H² ∩ H¹_0) × H¹_0` and `(ψ₀, ψ₁), (w₀, w₁) ∈ (H²_* ∩ H¹_*) × H¹_*` under `(A1)`,
there exists a global strong solution `(φ, ψ, w)` on `[0, ∞)`. -/
theorem exists_strongSolution {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g)
    {φ₀ : SpaceH2 P.L} (hφ₀ : φ₀ ∈ DirichletH2 P.L)
    {φ₁ : SpaceH1 P.L} (hφ₁ : φ₁ ∈ DirichletH1 P.L)
    {ψ₀ : SpaceH2 P.L} (hψ₀ : ψ₀ ∈ MeanZeroNeumannH2 P.L)
    {ψ₁ : SpaceH1 P.L} (hψ₁ : ψ₁ ∈ MeanZeroH1 P.L)
    {w₀ : SpaceH2 P.L} (hw₀ : w₀ ∈ MeanZeroNeumannH2 P.L)
    {w₁ : SpaceH1 P.L} (hw₁ : w₁ ∈ MeanZeroH1 P.L) :
    ∃ φ ψ w : ℝ → SpaceH2 P.L,
      IsStrongSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w := by
  let Y₀ := initialModalState P (h2ToH1L P.L φ₀) (h1ValL P.L φ₁)
    (h2ToH1L P.L ψ₀) (h1ValL P.L ψ₁) (h2ToH1L P.L w₀) (h1ValL P.L w₁)
  exact exists_strongSolution_of_modal hA1 hφ₀ hφ₁ hψ₀ hψ₁ hw₀ hw₁ Y₀ rfl
    (summable_initialModalState_strong hφ₀ hφ₁ hψ₀ hψ₁ hw₀ hw₁)

end Papers.arxiv_2102_12590
end
