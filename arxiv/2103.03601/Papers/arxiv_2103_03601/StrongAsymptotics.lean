module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Huili Han, Hua Liu, Yufeng Wang, "The Strong Asymptotic Analysis of the first kind Orthogonal
Trigonometric Polynomial", arXiv:2103.03601 (2021-03-05), https://arxiv.org/abs/2103.03601.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated, repaired where noted, and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.Complex.PeriodicCauchy.Basic
public import PaperLib.Analysis.Complex.PeriodicCauchy.RHP
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2103_03601.Defs
public import Papers.arxiv_2103_03601.CharacterizeRHP
public import Papers.arxiv_2103_03601.SzegoFunction
public import Papers.arxiv_2103_03601.ModelRHP
public import Papers.arxiv_2103_03601.SteepestDescentF
public import Papers.arxiv_2103_03601.SteepestDescentS
public import Papers.arxiv_2103_03601.SteepestDescentR
public import Papers.arxiv_2103_03601.AptekarevEstimate

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Exponential Jump Decay and Strong Szegő Asymptotics of First-Kind OTPs

End-to-end steepest-descent payoff for *The Strong Asymptotic Analysis of the first kind
Orthogonal Trigonometric Polynomial* (`main.tex`,
`arXiv:2103.03601`):

1. **Exponential jump decay and nondegeneracy on `Ω_ε`**: `otpModelJumpG w ρ r n - 1` satisfies
   `0 < stripSupNorm (omegaStrip r ε) (fun z ↦ otpModelJumpG w ρ r n z - 1)` and decays
   exponentially as `O(exp (-(2n - 1)(r - ε)))`.
2. **Aptekarev estimate specialization**: specializing Theorem 4.2 (`aptekarev_modelRHP_bound_lt`)
   to `otpCanonModelSol w ρ r n` and `otpModelJumpG w ρ r n` gives uniform strict
   exponential decay of the residual `otpCanonModelSol w ρ r n z - exp (-I * z) • M_+⁻¹ - 1`
   throughout `{z : ℂ | |z.im| ≠ r}` for `n ≥ N`.
3. **Exact algebraic recovery and strong Szegő asymptotics of `ϖ_{2n}`**: inverting
   `Y ↦ F ↦ S ↦ R` recovers exact representations of `firstKindMonicOTP wR n z` in the upper
   outer region `{r < Im z}`, the lower outer region `{Im z < -r}`, and the interior strip
   `{|Im z| < r}` (including the real axis `ℝ`), yielding uniform strong Szegő asymptotics.
4. **Joint non-vacuity witness**: verified for the non-constant analytic periodic weight
   `w(z) = 2 + cos z` with `ρ = 1/2`, `r = 1/4`, `ε = 1/8`.
-/

public section

namespace Papers.arxiv_2103_03601

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.Operator Topology

/-! ### 1. Matrix Norm, Periodicity, and Compactness Helpers -/

private lemma matrix_norm_eq_max (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖A‖ = max (‖A 0 0‖ + ‖A 0 1‖) (‖A 1 0‖ + ‖A 1 1‖) := by
  rw [Matrix.linfty_opNorm_def]; refine le_antisymm ?_ (max_le ?_ ?_)
  · let m : NNReal := ⟨max (‖A 0 0‖ + ‖A 0 1‖) (‖A 1 0‖ + ‖A 1 1‖), by positivity⟩
    change ((Finset.univ.sup fun i : Fin 2 ↦ ∑ j : Fin 2, ‖A i j‖₊ : NNReal) : ℝ) ≤ m
    rw [NNReal.coe_le_coe]; refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe]; dsimp [m]
    simp only [Fin.sum_univ_two, NNReal.coe_add, coe_nnNorm]
    fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
  · simpa [Fin.sum_univ_two] using NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun i : Fin 2 ↦ ∑ j : Fin 2, ‖A i j‖₊) (Finset.mem_univ (0 : Fin 2)))
  · simpa [Fin.sum_univ_two] using NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun i : Fin 2 ↦ ∑ j : Fin 2, ‖A i j‖₊) (Finset.mem_univ (1 : Fin 2)))

private lemma exists_periodic_shift_Ico {E : Type*} {f : ℂ → E}
    (hper : Function.Periodic f (2 * Real.pi)) (z : ℂ) :
    ∃ w : ℂ, w.re ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ w.im = z.im ∧ f w = f z := by
  let k : ℤ := ⌊z.re / (2 * Real.pi)⌋
  have hlo := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (z.re / (2 * Real.pi)))
  have hhi := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (z.re / (2 * Real.pi)))
  refine ⟨z - (k : ℂ) * (2 * (Real.pi : ℂ)), ⟨?_, ?_⟩, by simp, ?_⟩
  · simp [Complex.sub_re, Complex.mul_re]; linarith
  · simp [Complex.sub_re, Complex.mul_re]; linarith
  · rw [show z - (k : ℂ) * (2 * (Real.pi : ℂ)) =
        z + ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ)) by push_cast; ring]
    simpa [zsmul_eq_mul] using hper.int_mul (-k) z

private lemma exists_bound_of_periodic_continuousOn_annular {f : ℂ → ℂ} {r ε : ℝ}
    (hre : 0 ≤ r - ε) (hper : Function.Periodic f (2 * Real.pi))
    (hcont : ContinuousOn f {z : ℂ | r - ε ≤ |z.im| ∧ |z.im| ≤ r + ε}) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, r - ε ≤ |z.im| → |z.im| ≤ r + ε → ‖f z‖ ≤ C := by
  let K : Set ℂ :=
    Set.Icc (0 : ℝ) (2 * Real.pi) ×ℂ (Set.Icc (r - ε) (r + ε) ∪ Set.Icc (-r - ε) (-r + ε))
  have hK_sub : K ⊆ {z : ℂ | r - ε ≤ |z.im| ∧ |z.im| ≤ r + ε} := by
    rintro z hz; change r - ε ≤ |z.im| ∧ |z.im| ≤ r + ε
    rcases Complex.mem_reProdIm.mp hz with ⟨_, hy | hy⟩
    · have hz0 : 0 ≤ z.im := hre.trans hy.1
      rw [abs_of_nonneg hz0]; exact ⟨hy.1, hy.2⟩
    · have hz0 : z.im ≤ 0 := hy.2.trans (by linarith)
      rw [abs_of_nonpos hz0]; exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hK_cpct : IsCompact K := isCompact_Icc.reProdIm (isCompact_Icc.union isCompact_Icc)
  obtain ⟨C₀, hC₀⟩ := (hK_cpct.image_of_continuousOn (hcont.mono hK_sub).norm).bddAbove
  refine ⟨max C₀ 1, by positivity, fun z hz1 hz2 ↦ ?_⟩
  obtain ⟨w, hwre, hwim, hfw⟩ := exists_periodic_shift_Ico hper z
  rw [← hfw]
  refine (hC₀ ⟨w, Complex.mem_reProdIm.mpr ⟨Set.Ico_subset_Icc_self hwre, ?_⟩, rfl⟩).trans
    (le_max_left _ _)
  rw [← hwim] at hz1 hz2
  rcases le_total 0 w.im with hw0 | hw0
  · rw [abs_of_nonneg hw0] at hz1 hz2; exact Or.inl ⟨hz1, hz2⟩
  · rw [abs_of_nonpos hw0] at hz1 hz2; exact Or.inr ⟨by linarith, by linarith⟩

private lemma exists_bound_of_periodic_continuousOn_strip {f : ℂ → ℂ} {s : ℝ} (hs : 0 ≤ s)
    (hper : Function.Periodic f (2 * Real.pi))
    (hcont : ContinuousOn f {z : ℂ | |z.im| ≤ s}) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.im| ≤ s → ‖f z‖ ≤ C := by
  let K : Set ℂ := Set.Icc (0 : ℝ) (2 * Real.pi) ×ℂ Set.Icc (-s) s
  have hK_sub : K ⊆ {z : ℂ | |z.im| ≤ s} := fun z hz ↦
    abs_le.mpr (Complex.mem_reProdIm.mp hz).2
  have hK_cpct : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK_ne : K.Nonempty := ⟨0, Complex.mem_reProdIm.mpr
    ⟨⟨le_rfl, Real.two_pi_pos.le⟩, ⟨neg_nonpos.mpr hs, hs⟩⟩⟩
  obtain ⟨z₀, _, hmax⟩ := hK_cpct.exists_isMaxOn hK_ne (hcont.mono hK_sub).norm
  refine ⟨max ‖f z₀‖ 1, by positivity, fun z hz ↦ ?_⟩
  obtain ⟨w, hwre, hwim, hfw⟩ := exists_periodic_shift_Ico hper z
  rw [← hfw]
  exact (hmax (Complex.mem_reProdIm.mpr
    ⟨Set.Ico_subset_Icc_self hwre, abs_le.mp (hwim ▸ hz)⟩)).trans (le_max_left _ _)

private lemma norm_matrix_entry_le {A : Matrix (Fin 2) (Fin 2) ℂ} (i j : Fin 2) :
    ‖A i j‖ ≤ ‖A‖ :=
  Matrix.norm_apply_le_linfty_opNorm A i j

/-! ### 2. Exponential Decay and Positivity of `‖G - I‖_{Ω_ε}` -/

/-- Boundedness of `‖otpModelJumpG w ρ r n z - 1‖` on `omegaStrip r ε`. -/
theorem bddAbove_omegaStrip_otpModelJumpG_sub_one {w : ℂ → ℂ} {ρ r ε : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) (hε : 0 < ε) (hεr : ε < r) (hrερ : r + ε < ρ)
    (n : ℕ) :
    BddAbove ((fun z ↦ ‖otpModelJumpG w ρ r n z - 1‖) '' omegaStrip r ε) := by
  have hr : 0 ≤ r := (hε.trans hεr).le
  have hper : Function.Periodic (fun z ↦ otpModelJumpG w ρ r n z - 1) (2 * Real.pi) :=
    fun z ↦ by simp [periodic_otpModelJumpG hw r n z]
  have hcont : ContinuousOn (fun z ↦ otpModelJumpG w ρ r n z - 1)
      {z : ℂ | r - ε ≤ |z.im| ∧ |z.im| ≤ r + ε} :=
    (continuousOn_otpModelJumpG_closure hw hε hεr hrερ n).sub continuousOn_const
  exact bddAbove_omegaStrip_of_continuousOn_closure hr hper hcont

/-- Non-degeneracy: `0 < stripSupNorm (omegaStrip r ε) (fun z ↦ otpModelJumpG w ρ r n z - 1)`
for every analytic periodic weight `w`, `0 < ε < r`, `r + ε < ρ`, and `n : ℕ`. -/
theorem stripSupNorm_otpModelJumpG_sub_one_pos {w : ℂ → ℂ} {ρ r ε : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) (hε : 0 < ε) (hεr : ε < r) (hrερ : r + ε < ρ)
    (n : ℕ) :
    0 < stripSupNorm (omegaStrip r ε) (fun z ↦ otpModelJumpG w ρ r n z - 1) := by
  have hr : 0 < r := hε.trans hεr
  let z₀ : ℂ := (Real.pi : ℂ) + (r : ℂ) * Complex.I
  have hz₀_re_eq : z₀.re = Real.pi := by simp [z₀]
  have hz₀_re : z₀.re ∈ Set.Ioo 0 (2 * Real.pi) := by
    rw [hz₀_re_eq]; exact ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hz₀_im_eq : z₀.im = r := by simp [z₀]
  have hz₀_im : z₀.im ∈ Set.Ioo (r - ε) (r + ε) := by
    rw [hz₀_im_eq]; exact ⟨by linarith, by linarith⟩
  have hz₀_mem : z₀ ∈ omegaStrip r ε :=
    Or.inl (mem_rectStrip.mpr ⟨hz₀_re, hz₀_im⟩)
  have hz₀_strip : |z₀.im| < ρ := by rw [hz₀_im_eq, abs_of_pos hr]; linarith
  have h01_ne : (otpModelJumpG w ρ r n z₀ - 1) 0 1 ≠ 0 := by
    rw [Matrix.sub_apply, otpModelJumpG_def, ite_eq_left (by rw [hz₀_im_eq]; exact hr.le)]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.one_apply_ne, ne_eq, zero_ne_one, not_false_eq_true,
      sub_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _))
      (pow_ne_zero 2 (szegoDExtPlus_ne_zero w ρ z₀))) (inv_ne_zero (hw.ne_zero hz₀_strip))
  have hpos : 0 < ‖otpModelJumpG w ρ r n z₀ - 1‖ :=
    (norm_pos_iff.mpr h01_ne).trans_le (norm_matrix_entry_le 0 1)
  exact hpos.trans_le (le_csSup (bddAbove_omegaStrip_otpModelJumpG_sub_one hw hε hεr hrερ n)
    ⟨z₀, hz₀_mem, rfl⟩)

/-- Exponential decay of `‖otpModelJumpG w ρ r n - 1‖_{Ω_ε}`: there exists `K > 0` independent of
`n` such that `stripSupNorm (omegaStrip r ε) (fun z ↦ otpModelJumpG w ρ r n z - 1) ≤
K * Real.exp (-(2 * (n : ℝ) - 1) * (r - ε))` for all `n ≥ 1`. -/
theorem exists_const_stripSupNorm_otpModelJumpG_sub_one_le {w : ℂ → ℂ} {ρ r ε : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) (hε : 0 < ε) (hεr : ε < r) (hrερ : r + ε < ρ) :
    ∃ K > 0, ∀ n ≥ 1,
      stripSupNorm (omegaStrip r ε) (fun z ↦ otpModelJumpG w ρ r n z - 1) ≤
        K * Real.exp (-(2 * (n : ℝ) - 1) * (r - ε)) := by
  let wR : ℝ → ℝ := fun x ↦ (w x).re
  let C : ℂ := (szegoConst wR : ℂ)
  let fPlus : ℂ → ℂ := fun z ↦
    (1 / 2 : ℂ) * Complex.exp (4 * C) * (szegoDExtPlus w ρ z) ^ 2 * (w z)⁻¹
  let fMinus : ℂ → ℂ := fun z ↦ 2 * (szegoDExtMinus w ρ z) ^ 2 * (w z)⁻¹
  have hfPlus_per : Function.Periodic fPlus (2 * Real.pi) := fun z ↦ by
    dsimp [fPlus]; rw [szegoDExtPlus_add_two_pi, hw.periodic z]
  have hfMinus_per : Function.Periodic fMinus (2 * Real.pi) := fun z ↦ by
    dsimp [fMinus]; rw [szegoDExtMinus_add_two_pi, hw.periodic z]
  have hsub_p : {z : ℂ | |z.im| < ρ} ⊆ {z : ℂ | -ρ < z.im} :=
    fun _ hz ↦ (abs_lt.mp (Set.mem_ofPred_eq.mp hz)).1
  have hsub_m : {z : ℂ | |z.im| < ρ} ⊆ {z : ℂ | z.im < ρ} :=
    fun _ hz ↦ (abs_lt.mp (Set.mem_ofPred_eq.mp hz)).2
  have hfPlus_diff : DifferentiableOn ℂ fPlus {z : ℂ | |z.im| < ρ} :=
    (((differentiable_const ((1 / 2 : ℂ) * Complex.exp (4 * C))).differentiableOn.mul
      (((differentiableOn_szegoDExtPlus hw).mono hsub_p).pow 2)).mul
      (hw.differentiableOn.inv fun _ hz ↦ hw.ne_zero hz))
  have hfMinus_diff : DifferentiableOn ℂ fMinus {z : ℂ | |z.im| < ρ} :=
    (((differentiable_const (2 : ℂ)).differentiableOn.mul
      (((differentiableOn_szegoDExtMinus hw).mono hsub_m).pow 2)).mul
      (hw.differentiableOn.inv fun _ hz ↦ hw.ne_zero hz))
  have hsub_strip : {z : ℂ | r - ε ≤ |z.im| ∧ |z.im| ≤ r + ε} ⊆ {z : ℂ | |z.im| < ρ} :=
    fun _ hz ↦ hz.2.trans_lt hrερ
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := exists_bound_of_periodic_continuousOn_annular
    (sub_nonneg.mpr hεr.le) hfPlus_per (hfPlus_diff.continuousOn.mono hsub_strip)
  obtain ⟨K₂, hK₂_pos, hK₂⟩ := exists_bound_of_periodic_continuousOn_annular
    (sub_nonneg.mpr hεr.le) hfMinus_per (hfMinus_diff.continuousOn.mono hsub_strip)
  let K : ℝ := max K₁ K₂
  have hK_pos : 0 < K := lt_of_lt_of_le hK₁_pos (le_max_left _ _)
  refine ⟨K, hK_pos, fun n hn ↦ ?_⟩
  have hpow_pos : (0 : ℝ) < (2 * (n : ℝ) - 1) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hne : ((fun z ↦ ‖otpModelJumpG w ρ r n z - 1‖) '' omegaStrip r ε).Nonempty := by
    let z₀ : ℂ := (Real.pi : ℂ) + (r : ℂ) * Complex.I
    have hz₀_re_eq : z₀.re = Real.pi := by simp [z₀]
    have hz₀_im_eq : z₀.im = r := by simp [z₀]
    refine ⟨‖otpModelJumpG w ρ r n z₀ - 1‖, z₀, Or.inl (mem_rectStrip.mpr ⟨?_, ?_⟩), rfl⟩
    · rw [hz₀_re_eq]; exact ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
    · rw [hz₀_im_eq]; exact ⟨by linarith, by linarith⟩
  refine csSup_le hne ?_
  rintro _ ⟨z, hz, rfl⟩
  dsimp only
  have h2n : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; ring
  rcases hz with hz_up | hz_lo
  · have hz_im := (mem_rectStrip.mp hz_up).2
    have hz_nn : 0 ≤ z.im := (sub_pos.mpr hεr).le.trans hz_im.1.le
    have hz_ann1 : r - ε ≤ |z.im| := by rw [abs_of_nonneg hz_nn]; exact hz_im.1.le
    have hz_ann2 : |z.im| ≤ r + ε := by rw [abs_of_nonneg hz_nn]; exact hz_im.2.le
    have hnorm_G : ‖otpModelJumpG w ρ r n z - 1‖ =
        ‖fPlus z‖ * Real.exp (-(2 * (n : ℝ) - 1) * z.im) := by
      rw [matrix_norm_eq_max]
      simp only [Matrix.sub_apply, otpModelJumpG_def, ite_eq_left hz_nn, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq,
        Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, sub_self,
        sub_zero, norm_zero, zero_add, add_zero, max_eq_left (norm_nonneg _)]
      have hfac : (1 / 2 : ℂ) * Complex.exp (4 * C) *
            Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) *
            (szegoDExtPlus w ρ z) ^ 2 * (w z)⁻¹ =
          fPlus z * Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) := by
        dsimp [fPlus, C, wR]; ring
      rw [hfac, norm_mul, Complex.norm_exp, show (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z).re =
        -((2 * n - 1 : ℕ) : ℝ) * z.im by simp [Complex.mul_re], h2n]
    rw [hnorm_G]
    refine mul_le_mul ((hK₁ z hz_ann1 hz_ann2).trans (le_max_left _ _))
      (Real.exp_le_exp.mpr (by nlinarith [hz_im.1, hpow_pos])) (Real.exp_pos _).le hK_pos.le
  · have hz_im := (mem_rectStrip.mp hz_lo).2
    have hz_neg : z.im < 0 := hz_im.2.trans (by linarith)
    have hz_ann1 : r - ε ≤ |z.im| := by rw [abs_of_neg hz_neg]; linarith [hz_im.2]
    have hz_ann2 : |z.im| ≤ r + ε := by rw [abs_of_neg hz_neg]; linarith [hz_im.1]
    have hnorm_G : ‖otpModelJumpG w ρ r n z - 1‖ =
        ‖fMinus z‖ * Real.exp ((2 * (n : ℝ) - 1) * z.im) := by
      rw [matrix_norm_eq_max]
      simp only [Matrix.sub_apply, otpModelJumpG_def,
        ite_eq_right_iff.mpr (fun (h : 0 ≤ z.im) ↦ absurd hz_neg h.not_gt), Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq,
        Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, sub_self,
        sub_zero, norm_zero, add_zero, max_eq_right (norm_nonneg _)]
      have hfac : 2 * Complex.exp (-Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) *
            (szegoDExtMinus w ρ z) ^ 2 * (w z)⁻¹ =
          fMinus z * Complex.exp (-Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) := by
        dsimp [fMinus]; ring
      rw [hfac, norm_mul, Complex.norm_exp, show (-Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z).re =
        ((2 * n - 1 : ℕ) : ℝ) * z.im by simp [Complex.mul_re], h2n]
    rw [hnorm_G]
    refine mul_le_mul ((hK₂ z hz_ann1 hz_ann2).trans (le_max_right _ _))
      (Real.exp_le_exp.mpr (by nlinarith [hz_im.2, hpow_pos])) (Real.exp_pos _).le hK_pos.le

/-- Convergence `‖otpModelJumpG w ρ r n - 1‖_{Ω_ε} → 0` as `n → ∞`. -/
theorem tendsto_stripSupNorm_otpModelJumpG_sub_one {w : ℂ → ℂ} {ρ r ε : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) (hε : 0 < ε) (hεr : ε < r) (hrερ : r + ε < ρ) :
    Tendsto (fun n : ℕ ↦ stripSupNorm (omegaStrip r ε) (fun z ↦ otpModelJumpG w ρ r n z - 1))
      atTop (𝓝 0) := by
  obtain ⟨K, hK_pos, hK⟩ := exists_const_stripSupNorm_otpModelJumpG_sub_one_le hw hε hεr hrερ
  have hlin : Tendsto (fun n : ℕ ↦ -(2 * (n : ℝ) - 1) * (r - ε)) atTop atBot := by
    have h1 : Tendsto (fun n : ℕ ↦ (-2 * (r - ε)) * (n : ℝ) + (r - ε)) atTop atBot :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg
        (by linarith)).atBot_add tendsto_const_nhds
    exact h1.congr fun n ↦ by ring
  have hexp : Tendsto (fun n : ℕ ↦ K * Real.exp (-(2 * (n : ℝ) - 1) * (r - ε)))
      atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul K
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (Eventually.of_forall fun n ↦ stripSupNorm_nonneg _ _)
    (Eventually.mono (Ici_mem_atTop 1) fun n hn ↦ hK n hn)

/-! ### 3. Specialization of Aptekarev Theorem 4.2 to `otpCanonModelSol` -/

/-- Specialization of Theorem 4.2 (`aptekarev_modelRHP_bound_lt`) to `otpCanonModelSol w ρ r n`
and `otpModelJumpG w ρ r n`: for all sufficiently large `n ≥ N`, the residual
`otpCanonModelSol w ρ r n z - exp (-I * z) • M_+⁻¹ - 1` decays uniformly as
`O(exp (-(2n - 1)(r - ε)))` off `{|Im z| = r}`. -/
theorem strong_asymptotics_otpCanonModelSol {w : ℂ → ℂ} {ρ r ε : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) (hε : 0 < ε) (hεr : ε < r) (hrερ : r + ε < ρ) :
    ∃ η > 0, ∃ δ > 0, δ < 1 ∧ ∃ K > 0, ∃ N : ℕ, 2 ≤ N ∧
      ∀ n ≥ N,
        stripSupNorm (omegaStrip r ε) (fun z ↦ otpModelJumpG w ρ r n z - 1) < δ ∧
        (∀ z : ℂ, |z.im| ≠ r →
          ‖otpCanonModelSol w ρ r n z -
              Complex.exp (-Complex.I * z) • otpModelConstMInv w - 1‖ <
            η * stripSupNorm (omegaStrip r ε) (fun z ↦ otpModelJumpG w ρ r n z - 1)) ∧
        η * stripSupNorm (omegaStrip r ε) (fun z ↦ otpModelJumpG w ρ r n z - 1) ≤
          η * K * Real.exp (-(2 * (n : ℝ) - 1) * (r - ε)) := by
  have hr : 0 < r := hε.trans hεr
  have hrρ : r < ρ := by linarith
  obtain ⟨η, hη, δ, hδ0, hδ1, hapt⟩ :=
    aptekarev_modelRHP_bound_lt hε hεr (otpModelConstMInv w)
  obtain ⟨K, hK_pos, hK⟩ := exists_const_stripSupNorm_otpModelJumpG_sub_one_le hw hε hεr hrερ
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendsto_stripSupNorm_otpModelJumpG_sub_one hw hε hεr hrερ).eventually (Iio_mem_nhds hδ0))
  refine ⟨η, hη, δ, hδ0, hδ1, K, hK_pos, max 2 N₀, le_max_left _ _, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_left 2 N₀).trans hn
  have hn1 : 1 ≤ n := by omega
  have hlt : stripSupNorm (omegaStrip r ε) (fun z ↦ otpModelJumpG w ρ r n z - 1) < δ :=
    hN₀ n ((le_max_right 2 N₀).trans hn)
  refine ⟨hlt, fun z hz ↦ ?_, ?_⟩
  · exact hapt (periodic_otpModelJumpG hw r n) (differentiableOn_otpModelJumpG hw hε hεr hrερ n)
      (bddAbove_omegaStrip_otpModelJumpG_sub_one hw hε hεr hrερ n)
      (stripSupNorm_otpModelJumpG_sub_one_pos hw hε hεr hrερ n) hlt
      (isModelPeriodicRHP_otpCanonModelSol hw hr hrρ hn2) z hz
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK n hn1) hη.le

/-! ### 4. Exact Algebraic Recovery of `ϖ_{2n}` from `otpCanonModelSol` -/

/-- Exact upper-region recovery (`r < Im z`) expressing
`2 exp (i n z) 𝔇^+(z) ϖ_{2n}(z) - 1` via the model residual `E(z) * M_+`. -/
theorem firstKindMonicOTP_eq_of_im_gt {w : ℂ → ℂ} {ρ r : ℝ} (hr : 0 < r)
    {n : ℕ} (z : ℂ) (hz : r < z.im) :
    let E : Matrix (Fin 2) (Fin 2) ℂ :=
      otpCanonModelSol w ρ r n z - Complex.exp (-Complex.I * z) • otpModelConstMInv w - 1
    2 * Complex.exp (Complex.I * (n : ℂ) * z) * szegoDExtPlus w ρ z *
        firstKindMonicOTP (fun x : ℝ ↦ (w x).re) n z - 1 =
      Complex.exp (Complex.I * z) * (E * otpModelConstM w) 0 0 := by
  intro E
  have hz0 : 0 < z.im := hr.trans hz
  have hR_eq : otpCanonModelSol w ρ r n z =
      1 + Complex.exp (-Complex.I * z) • otpModelConstMInv w + E := by
    dsimp [E]; abel
  have hF00 : otpTransformF w ρ n (otpRHPSolution w n) z 0 0 =
      2 * Complex.exp (Complex.I * (n : ℂ) * z) * szegoDExtPlus w ρ z *
        firstKindMonicOTP (fun x : ℝ ↦ (w x).re) n z := by
    rw [otpTransformF_def, otpTransformU_def, ite_eq_left hz0, otpRHPSolution_def]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero]
    ring
  have hS_eq : otpTransformS w ρ r n (otpTransformF w ρ n (otpRHPSolution w n)) z =
      Complex.exp (-Complex.I * z) • otpTransformF w ρ n (otpRHPSolution w n) z := by
    rw [otpTransformS_def, otpTransformV_def, ite_eq_left hz.le, mul_smul_comm, mul_one]
  have hR_S : otpCanonModelSol w ρ r n z =
      otpTransformS w ρ r n (otpTransformF w ρ n (otpRHPSolution w n)) z *
        otpModelConstMInv w := by
    rw [otpCanonModelSol_def, otpTransformR_def, ite_eq_left hz0]
  have hF_eq : otpTransformF w ρ n (otpRHPSolution w n) z =
      Complex.exp (Complex.I * z) • (otpCanonModelSol w ρ r n z * otpModelConstM w) := by
    rw [hR_S, mul_assoc, otpModelConstMInv_mul, mul_one, hS_eq, smul_smul, ← Complex.exp_add,
      show Complex.I * z + -Complex.I * z = 0 by ring, Complex.exp_zero, one_smul]
  rw [← hF00, hF_eq, hR_eq, add_mul, add_mul, one_mul, smul_mul_assoc, otpModelConstMInv_mul,
    smul_add, smul_add, smul_smul, ← Complex.exp_add,
    show Complex.I * z + -Complex.I * z = 0 by ring, Complex.exp_zero, one_smul]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
  have hM00 : otpModelConstM w 0 0 = 0 := by simp [otpModelConstM_def]
  rw [hM00, mul_zero, zero_add]; ring

/-- Exact lower-region recovery (`Im z < -r`) expressing
`2 exp (-i n z) 𝔇^-(z) ϖ_{2n}(z) - 1` directly as `E(z) 0 0`. -/
theorem firstKindMonicOTP_eq_of_im_lt_neg {w : ℂ → ℂ} {ρ r : ℝ} (hr : 0 < r)
    {n : ℕ} (z : ℂ) (hz : z.im < -r) :
    let E : Matrix (Fin 2) (Fin 2) ℂ :=
      otpCanonModelSol w ρ r n z - Complex.exp (-Complex.I * z) • otpModelConstMInv w - 1
    2 * Complex.exp (-Complex.I * (n : ℂ) * z) * szegoDExtMinus w ρ z *
        firstKindMonicOTP (fun x : ℝ ↦ (w x).re) n z - 1 = E 0 0 := by
  intro E
  have hz0 : z.im < 0 := hz.trans (neg_lt_zero.mpr hr)
  have hR_eq : otpCanonModelSol w ρ r n z =
      1 + Complex.exp (-Complex.I * z) • otpModelConstMInv w + E := by
    dsimp [E]; abel
  have hF00 : otpTransformF w ρ n (otpRHPSolution w n) z 0 0 =
      2 * Complex.exp (-Complex.I * (n : ℂ) * z) * szegoDExtMinus w ρ z *
        firstKindMonicOTP (fun x : ℝ ↦ (w x).re) n z := by
    rw [otpTransformF_def, otpTransformU_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hz0.not_gt), otpRHPSolution_def]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero]
    ring
  have hV1 : otpTransformV w ρ r n z = 1 := by
    rw [otpTransformV_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hz0.not_gt),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hz0.ne),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hz.not_ge)]
  have hR_F : otpCanonModelSol w ρ r n z = otpTransformF w ρ n (otpRHPSolution w n) z := by
    rw [otpCanonModelSol_def, otpTransformR_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hz0.not_gt),
      ite_eq_left hz0, otpTransformS_def, hV1, mul_one]
  rw [← hF00, ← hR_F, hR_eq]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
  have hMInv00 : otpModelConstMInv w 0 0 = 0 := by simp [otpModelConstMInv_def]
  rw [hMInv00, mul_zero, add_zero]; ring

private abbrev stripRecoveryEq (w : ℂ → ℂ) (ρ r : ℝ) (n : ℕ) (z : ℂ) : Prop :=
  let E : Matrix (Fin 2) (Fin 2) ℂ :=
    otpCanonModelSol w ρ r n z - Complex.exp (-Complex.I * z) • otpModelConstMInv w - 1
  firstKindMonicOTP (fun x : ℝ ↦ (w x).re) n z -
      (1 / 2 : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * z) * (szegoDExtPlus w ρ z)⁻¹ -
      (1 / 2 : ℂ) * Complex.exp (Complex.I * (n : ℂ) * z) * (szegoDExtMinus w ρ z)⁻¹ =
    (1 / 2 : ℂ) * Complex.exp (Complex.I * (n : ℂ) * z) * (szegoDExtMinus w ρ z)⁻¹ * E 0 0 -
      Complex.exp (-2 * (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ)) * Complex.exp (Complex.I * z) *
        Complex.exp (-Complex.I * (n : ℂ) * z) * (szegoDExtPlus w ρ z)⁻¹ * E 0 1

private lemma firstKindMonicOTP_eq_of_pos_im_lt {w : ℂ → ℂ} {ρ r : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) (hrρ : r < ρ) {n : ℕ} (hn : 1 ≤ n)
    {z : ℂ} (hz0 : 0 < z.im) (hzr : z.im < r) :
    stripRecoveryEq w ρ r n z := by
  dsimp only [stripRecoveryEq]
  let E : Matrix (Fin 2) (Fin 2) ℂ :=
    otpCanonModelSol w ρ r n z - Complex.exp (-Complex.I * z) • otpModelConstMInv w - 1
  let wR : ℝ → ℝ := fun x ↦ (w x).re
  let C : ℂ := (szegoConst wR : ℂ)
  have hzρ : |z.im| < ρ := by rw [abs_of_pos hz0]; exact hzr.trans hrρ
  have hDp_ne : szegoDExtPlus w ρ z ≠ 0 := szegoDExtPlus_ne_zero w ρ z
  have hDm_ne : szegoDExtMinus w ρ z ≠ 0 := szegoDExtMinus_ne_zero w ρ z
  have hw_ne : w z ≠ 0 := hw.ne_zero hzρ
  have hfac := szegoDExtPlus_mul_szegoDExtMinus hw hzρ
  let p : ℂ := 2 * Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) *
    (szegoDExtPlus w ρ z) ^ 2 * (w z)⁻¹
  let L : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; p, 1]
  have hR_eq : otpCanonModelSol w ρ r n z =
      1 + Complex.exp (-Complex.I * z) • otpModelConstMInv w + E := by
    dsimp [E]; abel
  have hF00 : otpTransformF w ρ n (otpRHPSolution w n) z 0 0 =
      2 * Complex.exp (Complex.I * (n : ℂ) * z) * szegoDExtPlus w ρ z *
        firstKindMonicOTP wR n z := by
    rw [otpTransformF_def, otpTransformU_def, ite_eq_left hz0, otpRHPSolution_def]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero]
    dsimp [wR]; ring
  have hV_eq : otpTransformV w ρ r n z =
      Complex.exp (-Complex.I * z) • !![(1 : ℂ), 0; -p, 1] := by
    rw [otpTransformV_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hzr.not_ge), ite_eq_left hz0]
    dsimp [p]; ring_nf
  have hV_mul : otpTransformV w ρ r n z * (Complex.exp (Complex.I * z) • L) = 1 := by
    rw [hV_eq, smul_mul_smul_comm, ← Complex.exp_add,
      show -Complex.I * z + Complex.I * z = 0 by ring, Complex.exp_zero, one_smul]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, Matrix.mul_apply, Fin.sum_univ_two]
  have hF_eq : otpTransformF w ρ n (otpRHPSolution w n) z =
      Complex.exp (Complex.I * z) • (otpCanonModelSol w ρ r n z * (otpModelConstM w * L)) := by
    have hR_S : otpCanonModelSol w ρ r n z =
        otpTransformS w ρ r n (otpTransformF w ρ n (otpRHPSolution w n)) z *
          otpModelConstMInv w := by
      rw [otpCanonModelSol_def, otpTransformR_def, ite_eq_left hz0]
    have hS_eq : otpTransformS w ρ r n (otpTransformF w ρ n (otpRHPSolution w n)) z =
        otpCanonModelSol w ρ r n z * otpModelConstM w := by
      rw [hR_S, mul_assoc, otpModelConstMInv_mul, mul_one]
    calc otpTransformF w ρ n (otpRHPSolution w n) z
        = otpTransformF w ρ n (otpRHPSolution w n) z *
            (otpTransformV w ρ r n z * (Complex.exp (Complex.I * z) • L)) := by
          rw [hV_mul, mul_one]
      _ = otpTransformS w ρ r n (otpTransformF w ρ n (otpRHPSolution w n)) z *
            (Complex.exp (Complex.I * z) • L) := by
          rw [← mul_assoc, otpTransformS_def]
      _ = (otpCanonModelSol w ρ r n z * otpModelConstM w) *
            (Complex.exp (Complex.I * z) • L) := by rw [hS_eq]
      _ = Complex.exp (Complex.I * z) •
            (otpCanonModelSol w ρ r n z * (otpModelConstM w * L)) := by
          rw [mul_smul_comm, mul_assoc]
  have hML00 : Complex.exp (Complex.I * z) * (otpModelConstM w * L) 0 0 =
      Complex.exp (2 * Complex.I * (n : ℂ) * z) * szegoDExtPlus w ρ z *
        (szegoDExtMinus w ρ z)⁻¹ := by
    have hexp : Complex.exp (Complex.I * z) *
        Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) =
        Complex.exp (2 * Complex.I * (n : ℂ) * z) := by
      rw [← Complex.exp_add]; congr 1
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; ring
    have hw_inv : (w z)⁻¹ = Complex.exp (-2 * C) *
        (szegoDExtPlus w ρ z)⁻¹ * (szegoDExtMinus w ρ z)⁻¹ := by
      have he : w z = Complex.exp (2 * C) * szegoDExtPlus w ρ z * szegoDExtMinus w ρ z := by
        have h1 : Complex.exp (2 * C) * Complex.exp (-2 * C) = 1 := by
          rw [← Complex.exp_add]; simp
        calc w z = 1 * w z := (one_mul _).symm
          _ = (Complex.exp (2 * C) * Complex.exp (-2 * C)) * w z := by rw [h1]
          _ = Complex.exp (2 * C) * (Complex.exp (-2 * C) * w z) := by ring
          _ = _ := by rw [← hfac]; ring
      rw [he]
      simp only [show (-2 : ℂ) * C = -(2 * C) by ring, Complex.exp_neg]
      field_simp [Complex.exp_ne_zero _, hDp_ne, hDm_ne]
    simp only [otpModelConstM_def, L, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add]
    dsimp [p, C, wR]
    rw [hw_inv]
    have he2 : Complex.exp (2 * C) * Complex.exp (-2 * C) = 1 := by
      rw [← Complex.exp_add]; simp
    calc Complex.exp (Complex.I * z) * ((1 / 2 : ℂ) * Complex.exp (2 * C) *
          (2 * Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) *
            szegoDExtPlus w ρ z ^ 2 *
            (Complex.exp (-2 * C) * (szegoDExtPlus w ρ z)⁻¹ * (szegoDExtMinus w ρ z)⁻¹)))
        = (Complex.exp (2 * C) * Complex.exp (-2 * C)) *
            (Complex.exp (Complex.I * z) *
              Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z)) *
            (szegoDExtPlus w ρ z * (szegoDExtPlus w ρ z)⁻¹) *
            szegoDExtPlus w ρ z * (szegoDExtMinus w ρ z)⁻¹ := by
          dsimp [C, wR]; ring
      _ = _ := by rw [he2, hexp, mul_inv_cancel₀ hDp_ne]; ring
  have hML10 : (otpModelConstM w * L) 1 0 = -2 * Complex.exp (-2 * C) := by
    simp [otpModelConstM_def, L, Matrix.mul_apply, Fin.sum_univ_two, C, wR]
  have hF00_val : otpTransformF w ρ n (otpRHPSolution w n) z 0 0 =
      1 + Complex.exp (2 * Complex.I * (n : ℂ) * z) * szegoDExtPlus w ρ z *
          (szegoDExtMinus w ρ z)⁻¹ +
        (Complex.exp (2 * Complex.I * (n : ℂ) * z) * szegoDExtPlus w ρ z *
            (szegoDExtMinus w ρ z)⁻¹ * E 0 0 -
          2 * Complex.exp (-2 * C) * Complex.exp (Complex.I * z) * E 0 1) := by
    rw [hF_eq, hR_eq, add_mul, add_mul, one_mul, smul_mul_assoc, ← mul_assoc (otpModelConstMInv w),
      otpModelConstMInv_mul, one_mul, smul_add, smul_add, smul_smul, ← Complex.exp_add,
      show Complex.I * z + -Complex.I * z = 0 by ring, Complex.exp_zero, one_smul]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hL00 : L 0 0 = 1 := rfl
    have hEL00 : (E * (otpModelConstM w * L)) 0 0 =
        E 0 0 * (otpModelConstM w * L) 0 0 + E 0 1 * (otpModelConstM w * L) 1 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hL00, hEL00, mul_add, mul_left_comm (Complex.exp (Complex.I * z)) (E 0 0),
      hML00, hML10]
    ring
  have hdiv : firstKindMonicOTP wR n z =
      (2 * Complex.exp (Complex.I * (n : ℂ) * z) * szegoDExtPlus w ρ z)⁻¹ *
        otpTransformF w ρ n (otpRHPSolution w n) z 0 0 := by
    rw [hF00]; field_simp [Complex.exp_ne_zero _, hDp_ne]
  rw [hdiv, hF00_val]
  have hexp_split : Complex.exp (2 * Complex.I * (n : ℂ) * z) *
      Complex.exp (-Complex.I * (n : ℂ) * z) = Complex.exp (Complex.I * (n : ℂ) * z) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h1 : (2 * Complex.exp (Complex.I * (n : ℂ) * z) * szegoDExtPlus w ρ z)⁻¹ =
      (1 / 2 : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * z) * (szegoDExtPlus w ρ z)⁻¹ := by
    rw [show -Complex.I * (n : ℂ) * z = -(Complex.I * (n : ℂ) * z) by ring, Complex.exp_neg]
    ring
  rw [h1]
  have h2 : (1 / 2 : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * z) * (szegoDExtPlus w ρ z)⁻¹ *
      (Complex.exp (2 * Complex.I * (n : ℂ) * z) * szegoDExtPlus w ρ z *
        (szegoDExtMinus w ρ z)⁻¹) =
      (1 / 2 : ℂ) * Complex.exp (Complex.I * (n : ℂ) * z) * (szegoDExtMinus w ρ z)⁻¹ := by
    calc (1 / 2 : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * z) * (szegoDExtPlus w ρ z)⁻¹ *
          (Complex.exp (2 * Complex.I * (n : ℂ) * z) * szegoDExtPlus w ρ z *
            (szegoDExtMinus w ρ z)⁻¹)
        = (1 / 2 : ℂ) * (Complex.exp (2 * Complex.I * (n : ℂ) * z) *
            Complex.exp (-Complex.I * (n : ℂ) * z)) *
            ((szegoDExtPlus w ρ z)⁻¹ * szegoDExtPlus w ρ z) * (szegoDExtMinus w ρ z)⁻¹ := by ring
      _ = _ := by rw [hexp_split, inv_mul_cancel₀ hDp_ne, mul_one]
  linear_combination (norm := ring) h2 + E 0 0 * h2

private lemma firstKindMonicOTP_eq_of_neg_im_gt {w : ℂ → ℂ} {ρ r : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) (hrρ : r < ρ) {n : ℕ} (hn : 1 ≤ n)
    {z : ℂ} (hzr : -r < z.im) (hz0 : z.im < 0) :
    stripRecoveryEq w ρ r n z := by
  dsimp only [stripRecoveryEq]
  let E : Matrix (Fin 2) (Fin 2) ℂ :=
    otpCanonModelSol w ρ r n z - Complex.exp (-Complex.I * z) • otpModelConstMInv w - 1
  let wR : ℝ → ℝ := fun x ↦ (w x).re
  let C : ℂ := (szegoConst wR : ℂ)
  have hzρ : |z.im| < ρ := by rw [abs_of_neg hz0]; linarith
  have hDp_ne : szegoDExtPlus w ρ z ≠ 0 := szegoDExtPlus_ne_zero w ρ z
  have hDm_ne : szegoDExtMinus w ρ z ≠ 0 := szegoDExtMinus_ne_zero w ρ z
  have hw_ne : w z ≠ 0 := hw.ne_zero hzρ
  have hfac := szegoDExtPlus_mul_szegoDExtMinus hw hzρ
  let q : ℂ := 2 * Complex.exp (-Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) *
    (szegoDExtMinus w ρ z) ^ 2 * (w z)⁻¹
  let LInv : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; -q, 1]
  have hR_eq : otpCanonModelSol w ρ r n z =
      1 + Complex.exp (-Complex.I * z) • otpModelConstMInv w + E := by
    dsimp [E]; abel
  have hF00 : otpTransformF w ρ n (otpRHPSolution w n) z 0 0 =
      2 * Complex.exp (-Complex.I * (n : ℂ) * z) * szegoDExtMinus w ρ z *
        firstKindMonicOTP wR n z := by
    rw [otpTransformF_def, otpTransformU_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hz0.not_gt), otpRHPSolution_def]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero]
    dsimp [wR]; ring
  have hV_eq : otpTransformV w ρ r n z = !![(1 : ℂ), 0; q, 1] := by
    rw [otpTransformV_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hz0.not_gt),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hz0.ne), ite_eq_left hzr.le]
  have hV_mul : otpTransformV w ρ r n z * LInv = 1 := by
    rw [hV_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [LInv, Matrix.mul_apply, Fin.sum_univ_two]
  have hF_eq : otpTransformF w ρ n (otpRHPSolution w n) z =
      otpCanonModelSol w ρ r n z * LInv := by
    have hR_S : otpCanonModelSol w ρ r n z =
        otpTransformS w ρ r n (otpTransformF w ρ n (otpRHPSolution w n)) z := by
      rw [otpCanonModelSol_def, otpTransformR_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hz0.not_gt), ite_eq_left hz0]
    rw [hR_S, otpTransformS_def, mul_assoc, hV_mul, mul_one]
  have hw_inv : (w z)⁻¹ = Complex.exp (-2 * C) *
      (szegoDExtPlus w ρ z)⁻¹ * (szegoDExtMinus w ρ z)⁻¹ := by
    have he : w z = Complex.exp (2 * C) * szegoDExtPlus w ρ z * szegoDExtMinus w ρ z := by
      have h1 : Complex.exp (2 * C) * Complex.exp (-2 * C) = 1 := by
        rw [← Complex.exp_add]; simp
      calc w z = 1 * w z := (one_mul _).symm
        _ = (Complex.exp (2 * C) * Complex.exp (-2 * C)) * w z := by rw [h1]
        _ = Complex.exp (2 * C) * (Complex.exp (-2 * C) * w z) := by ring
        _ = _ := by rw [← hfac]; ring
    rw [he]
    simp only [show (-2 : ℂ) * C = -(2 * C) by ring, Complex.exp_neg]
    field_simp [Complex.exp_ne_zero _, hDp_ne, hDm_ne]
  have hq_eq : q = 2 * Complex.exp (-2 * C) *
      Complex.exp (-Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) *
      szegoDExtMinus w ρ z * (szegoDExtPlus w ρ z)⁻¹ := by
    dsimp [q]; rw [hw_inv]
    calc 2 * Complex.exp (-Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) * szegoDExtMinus w ρ z ^ 2 *
          (Complex.exp (-2 * C) * (szegoDExtPlus w ρ z)⁻¹ * (szegoDExtMinus w ρ z)⁻¹)
        = 2 * Complex.exp (-2 * C) *
            Complex.exp (-Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) *
            (szegoDExtMinus w ρ z * (szegoDExtMinus w ρ z)⁻¹) *
            szegoDExtMinus w ρ z * (szegoDExtPlus w ρ z)⁻¹ := by ring
      _ = _ := by rw [mul_inv_cancel₀ hDm_ne]; ring
  have hMInv_L00 : Complex.exp (-Complex.I * z) * (otpModelConstMInv w * LInv) 0 0 =
      Complex.exp (-2 * Complex.I * (n : ℂ) * z) * szegoDExtMinus w ρ z *
        (szegoDExtPlus w ρ z)⁻¹ := by
    have hexp : Complex.exp (-Complex.I * z) *
        Complex.exp (-Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) =
        Complex.exp (-2 * Complex.I * (n : ℂ) * z) := by
      rw [← Complex.exp_add]; congr 1
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; ring
    have he2 : Complex.exp (2 * C) * Complex.exp (-2 * C) = 1 := by
      rw [← Complex.exp_add]; simp
    simp only [otpModelConstMInv_def, LInv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add]
    rw [hq_eq]
    calc Complex.exp (-Complex.I * z) * (-(1 / 2 : ℂ) * Complex.exp (2 * C) *
          -(2 * Complex.exp (-2 * C) *
            Complex.exp (-Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) *
            szegoDExtMinus w ρ z * (szegoDExtPlus w ρ z)⁻¹))
        = (Complex.exp (2 * C) * Complex.exp (-2 * C)) *
            (Complex.exp (-Complex.I * z) *
              Complex.exp (-Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z)) *
            szegoDExtMinus w ρ z * (szegoDExtPlus w ρ z)⁻¹ := by
          dsimp [C, wR]; ring
      _ = _ := by rw [he2, hexp]; ring
  have hF00_val : otpTransformF w ρ n (otpRHPSolution w n) z 0 0 =
      1 + Complex.exp (-2 * Complex.I * (n : ℂ) * z) * szegoDExtMinus w ρ z *
          (szegoDExtPlus w ρ z)⁻¹ +
        (E 0 0 - E 0 1 * q) := by
    rw [hF_eq, hR_eq, add_mul, add_mul, one_mul, smul_mul_assoc]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hMInv_L00]
    have hL00 : LInv 0 0 = 1 := rfl
    have hEL00 : (E * LInv) 0 0 = E 0 0 - E 0 1 * q := by
      simp [LInv, Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [hL00, hEL00]
  have hdiv : firstKindMonicOTP wR n z =
      (2 * Complex.exp (-Complex.I * (n : ℂ) * z) * szegoDExtMinus w ρ z)⁻¹ *
        otpTransformF w ρ n (otpRHPSolution w n) z 0 0 := by
    rw [hF00]; field_simp [Complex.exp_ne_zero _, hDm_ne]
  rw [hdiv, hF00_val]
  have h1 : (2 * Complex.exp (-Complex.I * (n : ℂ) * z) * szegoDExtMinus w ρ z)⁻¹ =
      (1 / 2 : ℂ) * Complex.exp (Complex.I * (n : ℂ) * z) * (szegoDExtMinus w ρ z)⁻¹ := by
    rw [show -Complex.I * (n : ℂ) * z = -(Complex.I * (n : ℂ) * z) by ring, Complex.exp_neg]
    simp only [mul_inv, inv_inv]
    ring
  rw [h1]
  have hexp_split : Complex.exp (-2 * Complex.I * (n : ℂ) * z) *
      Complex.exp (Complex.I * (n : ℂ) * z) = Complex.exp (-Complex.I * (n : ℂ) * z) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hexp_split2 : Complex.exp (-Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) *
      Complex.exp (Complex.I * (n : ℂ) * z) =
      Complex.exp (Complex.I * z) * Complex.exp (-Complex.I * (n : ℂ) * z) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; ring
  have h2 : (1 / 2 : ℂ) * Complex.exp (Complex.I * (n : ℂ) * z) * (szegoDExtMinus w ρ z)⁻¹ *
      (Complex.exp (-2 * Complex.I * (n : ℂ) * z) * szegoDExtMinus w ρ z *
        (szegoDExtPlus w ρ z)⁻¹) =
      (1 / 2 : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * z) * (szegoDExtPlus w ρ z)⁻¹ := by
    calc (1 / 2 : ℂ) * Complex.exp (Complex.I * (n : ℂ) * z) * (szegoDExtMinus w ρ z)⁻¹ *
          (Complex.exp (-2 * Complex.I * (n : ℂ) * z) * szegoDExtMinus w ρ z *
            (szegoDExtPlus w ρ z)⁻¹)
        = (1 / 2 : ℂ) * (Complex.exp (-2 * Complex.I * (n : ℂ) * z) *
            Complex.exp (Complex.I * (n : ℂ) * z)) *
            ((szegoDExtMinus w ρ z)⁻¹ * szegoDExtMinus w ρ z) * (szegoDExtPlus w ρ z)⁻¹ := by
          ring
      _ = _ := by rw [hexp_split, inv_mul_cancel₀ hDm_ne, mul_one]
  have h3 : (1 / 2 : ℂ) * Complex.exp (Complex.I * (n : ℂ) * z) * (szegoDExtMinus w ρ z)⁻¹ *
      (E 0 1 * q) =
      Complex.exp (-2 * C) * Complex.exp (Complex.I * z) *
        Complex.exp (-Complex.I * (n : ℂ) * z) * (szegoDExtPlus w ρ z)⁻¹ * E 0 1 := by
    rw [hq_eq]
    calc (1 / 2 : ℂ) * Complex.exp (Complex.I * (n : ℂ) * z) * (szegoDExtMinus w ρ z)⁻¹ *
          (E 0 1 * (2 * Complex.exp (-2 * C) *
            Complex.exp (-Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) *
            szegoDExtMinus w ρ z * (szegoDExtPlus w ρ z)⁻¹))
        = Complex.exp (-2 * C) *
            (Complex.exp (-Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) *
              Complex.exp (Complex.I * (n : ℂ) * z)) *
            ((szegoDExtMinus w ρ z)⁻¹ * szegoDExtMinus w ρ z) *
            (szegoDExtPlus w ρ z)⁻¹ * E 0 1 := by ring
      _ = _ := by rw [hexp_split2, inv_mul_cancel₀ hDm_ne, mul_one]; ring
  linear_combination (norm := ring) h2 - h3

/-- Exact interior-strip recovery (`|Im z| < r`, including `z ∈ ℝ`) expressing
`ϖ_{2n}(z) - (1/2) e^{-i n z} 𝔇^+(z)⁻¹ - (1/2) e^{i n z} 𝔇^-(z)⁻¹` in terms of `E(z)`. -/
theorem firstKindMonicOTP_eq_of_abs_im_lt {w : ℂ → ℂ} {ρ r : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) (hr : 0 < r) (hrρ : r < ρ)
    {n : ℕ} (hn : 2 ≤ n) {z : ℂ} (hz : |z.im| < r) :
    let E : Matrix (Fin 2) (Fin 2) ℂ :=
      otpCanonModelSol w ρ r n z - Complex.exp (-Complex.I * z) • otpModelConstMInv w - 1
    firstKindMonicOTP (fun x : ℝ ↦ (w x).re) n z -
        (1 / 2 : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * z) * (szegoDExtPlus w ρ z)⁻¹ -
        (1 / 2 : ℂ) * Complex.exp (Complex.I * (n : ℂ) * z) * (szegoDExtMinus w ρ z)⁻¹ =
      (1 / 2 : ℂ) * Complex.exp (Complex.I * (n : ℂ) * z) * (szegoDExtMinus w ρ z)⁻¹ * E 0 0 -
        Complex.exp (-2 * (szegoConst (fun x : ℝ ↦ (w x).re) : ℂ)) * Complex.exp (Complex.I * z) *
          Complex.exp (-Complex.I * (n : ℂ) * z) * (szegoDExtPlus w ρ z)⁻¹ * E 0 1 := by
  have hz_abs := abs_lt.mp hz
  rcases lt_trichotomy z.im 0 with hlt | heq | hgt
  · exact firstKindMonicOTP_eq_of_neg_im_gt hw hrρ (by omega) hz_abs.1 hlt
  · let wR : ℝ → ℝ := fun x ↦ (w x).re
    let lhs : ℂ → ℂ := fun u ↦ firstKindMonicOTP wR n u -
      (1 / 2 : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * u) * (szegoDExtPlus w ρ u)⁻¹ -
      (1 / 2 : ℂ) * Complex.exp (Complex.I * (n : ℂ) * u) * (szegoDExtMinus w ρ u)⁻¹
    let rhs : ℂ → ℂ := fun u ↦
      let Eu := otpCanonModelSol w ρ r n u - Complex.exp (-Complex.I * u) • otpModelConstMInv w - 1
      (1 / 2 : ℂ) * Complex.exp (Complex.I * (n : ℂ) * u) * (szegoDExtMinus w ρ u)⁻¹ * Eu 0 0 -
        Complex.exp (-2 * (szegoConst wR : ℂ)) * Complex.exp (Complex.I * u) *
          Complex.exp (-Complex.I * (n : ℂ) * u) * (szegoDExtPlus w ρ u)⁻¹ * Eu 0 1
    have hRHP := isModelPeriodicRHP_otpCanonModelSol hw hr hrρ hn
    have hopen_offr : IsOpen {u : ℂ | |u.im| ≠ r} := isOpen_ne.preimage Complex.continuous_im.abs
    have hR_cont : ContinuousAt (otpCanonModelSol w ρ r n) z :=
      continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
        ((hRHP.2.1 i j).continuousOn.continuousAt
          (hopen_offr.mem_nhds (by change |z.im| ≠ r; rw [heq, abs_zero]; exact hr.ne)))
    have hE_cont (i j : Fin 2) : ContinuousAt (fun u : ℂ ↦
        (otpCanonModelSol w ρ r n u - Complex.exp (-Complex.I * u) • otpModelConstMInv w - 1) i j)
        z :=
      (((continuousAt_pi.mp (continuousAt_pi.mp hR_cont i) j).sub
        ((Complex.continuous_exp.comp (by fun_prop)).continuousAt.mul continuousAt_const)).sub
        continuousAt_const)
    have hP1_cont : ContinuousAt (firstKindMonicOTP wR n) z :=
      (differentiable_of_mem_trigPolySpaceComplex
        (firstKindMonicOTP_mem_trigPolySpaceComplex wR (by omega))).continuous.continuousAt
    have hDp_cont : ContinuousAt (szegoDExtPlus w ρ) z :=
      ((differentiableOn_szegoDExtPlus hw).continuousOn.continuousAt
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
          (by change -ρ < z.im; linarith [hw.rho_pos])))
    have hDm_cont : ContinuousAt (szegoDExtMinus w ρ) z :=
      ((differentiableOn_szegoDExtMinus hw).continuousOn.continuousAt
        ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds
          (by change z.im < ρ; linarith [hw.rho_pos])))
    have hDpInv_cont : ContinuousAt (fun u ↦ (szegoDExtPlus w ρ u)⁻¹) z :=
      hDp_cont.inv₀ (szegoDExtPlus_ne_zero w ρ z)
    have hDmInv_cont : ContinuousAt (fun u ↦ (szegoDExtMinus w ρ u)⁻¹) z :=
      hDm_cont.inv₀ (szegoDExtMinus_ne_zero w ρ z)
    have hlhs_cont : ContinuousAt lhs z :=
      (hP1_cont.sub (((continuousAt_const.mul
        ((Complex.continuous_exp.comp (by fun_prop)).continuousAt)).mul hDpInv_cont))).sub
        (((continuousAt_const.mul
          ((Complex.continuous_exp.comp (by fun_prop)).continuousAt)).mul hDmInv_cont))
    have hrhs_cont : ContinuousAt rhs z :=
      (((continuousAt_const.mul ((Complex.continuous_exp.comp (by fun_prop)).continuousAt)).mul
        hDmInv_cont).mul (hE_cont 0 0)).sub
        (((((continuousAt_const.mul ((Complex.continuous_exp.comp (by fun_prop)).continuousAt)).mul
          ((Complex.continuous_exp.comp (by fun_prop)).continuousAt)).mul hDpInv_cont)).mul
          (hE_cont 0 1))
    have hseq : Tendsto (fun t : ℝ ↦ z + (t : ℂ) * Complex.I) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
      simpa using ((by fun_prop : ContinuousAt (fun t : ℝ ↦ z + (t : ℂ) * Complex.I)
        0).tendsto.mono_left nhdsWithin_le_nhds)
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        lhs (z + (t : ℂ) * Complex.I) = rhs (z + (t : ℂ) * Complex.I) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr)] with t ht1 ht2
      exact firstKindMonicOTP_eq_of_pos_im_lt hw hrρ (by omega)
        (by simpa [heq] using Set.mem_Ioi.mp ht1) (by simpa [heq] using Set.mem_Iio.mp ht2)
    exact tendsto_nhds_unique (hlhs_cont.tendsto.comp hseq)
      ((hrhs_cont.tendsto.comp hseq).congr' (hev.mono fun _ h ↦ h.symm))
  · exact firstKindMonicOTP_eq_of_pos_im_lt hw hrρ (by omega) hgt hz_abs.2

/-! ### 5. Strong Szegő Asymptotics of First-Kind Monic OTPs `ϖ_{2n}` -/

/-- Strong asymptotics of `ϖ_{2n}(z)` in the upper outer domain `{z : ℂ | r < Im z}`:
uniformly on `{z : ℂ | r < Im z}`, `‖2 e^{inz} 𝔇^+(z) ϖ_{2n}(z) - 1‖` decays as
`O(e^{-Im z} e^{-(2n - 1)(r - ε)})`. -/
theorem strong_asymptotics_firstKindMonicOTP_outer_upper {w : ℂ → ℂ} {ρ r ε : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) (hε : 0 < ε) (hεr : ε < r) (hrερ : r + ε < ρ) :
    ∃ M > 0, ∃ N : ℕ, 2 ≤ N ∧
      ∀ n ≥ N, ∀ z : ℂ, r < z.im →
        ‖2 * Complex.exp (Complex.I * (n : ℂ) * z) * szegoDExtPlus w ρ z *
            firstKindMonicOTP (fun x : ℝ ↦ (w x).re) n z - 1‖ ≤
          M * Real.exp (-z.im) * Real.exp (-(2 * (n : ℝ) - 1) * (r - ε)) := by
  have hr : 0 < r := hε.trans hεr
  obtain ⟨η, hη, _, _, _, K, hK_pos, N, hN2, hsol⟩ :=
    strong_asymptotics_otpCanonModelSol hw hε hεr hrερ
  let M : ℝ := η * K * (‖otpModelConstM w‖ + 1)
  refine ⟨M, by positivity, N, hN2, fun n hn z hz ↦ ?_⟩
  have hrec := firstKindMonicOTP_eq_of_im_gt hr (w := w) (ρ := ρ) (n := n) z hz
  dsimp only at hrec
  rw [hrec, norm_mul, Complex.norm_exp, show (Complex.I * z).re = -z.im by simp [Complex.mul_re]]
  have hapt := (hsol n hn).2.1 z (by rw [abs_of_pos (hr.trans hz)]; exact hz.ne')
  have hΔ := (hsol n hn).2.2
  have hE_bd : ‖otpCanonModelSol w ρ r n z -
      Complex.exp (-Complex.I * z) • otpModelConstMInv w - 1‖ ≤
      η * K * Real.exp (-(2 * (n : ℝ) - 1) * (r - ε)) := hapt.le.trans hΔ
  have hM_le : ‖(otpCanonModelSol w ρ r n z -
        Complex.exp (-Complex.I * z) • otpModelConstMInv w - 1) * otpModelConstM w‖ ≤
      η * K * (‖otpModelConstM w‖ + 1) * Real.exp (-(2 * (n : ℝ) - 1) * (r - ε)) := by
    calc ‖_ * otpModelConstM w‖
        ≤ ‖otpCanonModelSol w ρ r n z -
            Complex.exp (-Complex.I * z) • otpModelConstMInv w - 1‖ *
            ‖otpModelConstM w‖ := norm_mul_le _ _
      _ ≤ (η * K * Real.exp (-(2 * (n : ℝ) - 1) * (r - ε))) * (‖otpModelConstM w‖ + 1) :=
          mul_le_mul hE_bd (by linarith) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  calc Real.exp (-z.im) * ‖((_ * otpModelConstM w) : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖
      ≤ Real.exp (-z.im) * ‖_ * otpModelConstM w‖ :=
        mul_le_mul_of_nonneg_left (norm_matrix_entry_le 0 0) (Real.exp_pos _).le
    _ ≤ Real.exp (-z.im) * (M * Real.exp (-(2 * (n : ℝ) - 1) * (r - ε))) :=
        mul_le_mul_of_nonneg_left hM_le (Real.exp_pos _).le
    _ = M * Real.exp (-z.im) * Real.exp (-(2 * (n : ℝ) - 1) * (r - ε)) := by ring

/-- Strong asymptotics of `ϖ_{2n}(z)` in the lower outer domain `{z : ℂ | Im z < -r}`:
uniformly on `{z : ℂ | Im z < -r}`, `‖2 e^{-inz} 𝔇^-(z) ϖ_{2n}(z) - 1‖` decays strictly as
`O(e^{-(2n - 1)(r - ε)})`. -/
theorem strong_asymptotics_firstKindMonicOTP_outer_lower {w : ℂ → ℂ} {ρ r ε : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) (hε : 0 < ε) (hεr : ε < r) (hrερ : r + ε < ρ) :
    ∃ M > 0, ∃ N : ℕ, 2 ≤ N ∧
      ∀ n ≥ N, ∀ z : ℂ, z.im < -r →
        ‖2 * Complex.exp (-Complex.I * (n : ℂ) * z) * szegoDExtMinus w ρ z *
            firstKindMonicOTP (fun x : ℝ ↦ (w x).re) n z - 1‖ <
          M * Real.exp (-(2 * (n : ℝ) - 1) * (r - ε)) := by
  have hr : 0 < r := hε.trans hεr
  obtain ⟨η, hη, _, _, _, K, hK_pos, N, hN2, hsol⟩ :=
    strong_asymptotics_otpCanonModelSol hw hε hεr hrερ
  refine ⟨η * K, by positivity, N, hN2, fun n hn z hz ↦ ?_⟩
  have hrec := firstKindMonicOTP_eq_of_im_lt_neg hr (w := w) (ρ := ρ) (n := n) z hz
  dsimp only at hrec
  rw [hrec]
  have hapt := (hsol n hn).2.1 z (by rw [abs_of_neg (hz.trans (neg_lt_zero.mpr hr))]; linarith)
  exact ((norm_matrix_entry_le 0 0).trans_lt hapt).trans_le (hsol n hn).2.2

/-- Strong asymptotics of `ϖ_{2n}(z)` on any horizontal sub-strip `{z : ℂ | |Im z| ≤ s}` with
`0 ≤ s < r`: uniformly on `{|Im z| ≤ s}`,
`‖ϖ_{2n}(z) - (1/2) e^{-inz} 𝔇^+(z)⁻¹ - (1/2) e^{inz} 𝔇^-(z)⁻¹‖ ≤
M * exp (n * s - (2n - 1)(r - ε))`. -/
theorem strong_asymptotics_firstKindMonicOTP_strip {w : ℂ → ℂ} {ρ r ε s : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) (hε : 0 < ε) (hεr : ε < r) (hrερ : r + ε < ρ)
    (hs0 : 0 ≤ s) (hsr : s < r) :
    ∃ M > 0, ∃ N : ℕ, 2 ≤ N ∧
      ∀ n ≥ N, ∀ z : ℂ, |z.im| ≤ s →
        ‖firstKindMonicOTP (fun x : ℝ ↦ (w x).re) n z -
            (1 / 2 : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * z) * (szegoDExtPlus w ρ z)⁻¹ -
            (1 / 2 : ℂ) * Complex.exp (Complex.I * (n : ℂ) * z) * (szegoDExtMinus w ρ z)⁻¹‖ ≤
          M * Real.exp ((n : ℝ) * s - (2 * (n : ℝ) - 1) * (r - ε)) := by
  have hr : 0 < r := hε.trans hεr
  have hrρ : r < ρ := by linarith
  let fDpInv : ℂ → ℂ := fun z ↦ (szegoDExtPlus w ρ z)⁻¹
  let fDmInv : ℂ → ℂ := fun z ↦ (szegoDExtMinus w ρ z)⁻¹
  have hsubp : {z : ℂ | |z.im| ≤ s} ⊆ {z : ℂ | -ρ < z.im} := fun z hz ↦ by
    change -ρ < z.im; linarith [(abs_le.mp (Set.mem_ofPred_eq.mp hz)).1]
  have hsubm : {z : ℂ | |z.im| ≤ s} ⊆ {z : ℂ | z.im < ρ} := fun z hz ↦ by
    change z.im < ρ; linarith [(abs_le.mp (Set.mem_ofPred_eq.mp hz)).2]
  have hDpInv_cont : ContinuousOn fDpInv {z : ℂ | |z.im| ≤ s} :=
    ((differentiableOn_szegoDExtPlus hw).continuousOn.mono hsubp).inv₀
      fun z _ ↦ szegoDExtPlus_ne_zero w ρ z
  have hDmInv_cont : ContinuousOn fDmInv {z : ℂ | |z.im| ≤ s} :=
    ((differentiableOn_szegoDExtMinus hw).continuousOn.mono hsubm).inv₀
      fun z _ ↦ szegoDExtMinus_ne_zero w ρ z
  obtain ⟨Bp, hBp_pos, hBp⟩ := exists_bound_of_periodic_continuousOn_strip hs0
    (fun z ↦ by dsimp [fDpInv]; rw [szegoDExtPlus_add_two_pi]) hDpInv_cont
  obtain ⟨Bm, hBm_pos, hBm⟩ := exists_bound_of_periodic_continuousOn_strip hs0
    (fun z ↦ by dsimp [fDmInv]; rw [szegoDExtMinus_add_two_pi]) hDmInv_cont
  obtain ⟨η, hη, _, _, _, K, hK_pos, N, hN2, hsol⟩ :=
    strong_asymptotics_otpCanonModelSol hw hε hεr hrερ
  let C : ℝ := szegoConst (fun x : ℝ ↦ (w x).re)
  let M : ℝ := ((1 / 2 : ℝ) * Bm + Real.exp (-2 * C + s) * Bp) * (η * K)
  refine ⟨M, by positivity, N, hN2, fun n hn z hz ↦ ?_⟩
  have hrec := firstKindMonicOTP_eq_of_abs_im_lt hw hr hrρ (hn.trans' hN2) (hz.trans_lt hsr)
  dsimp only at hrec
  rw [hrec]
  have hapt := (hsol n hn).2.1 z (hz.trans_lt hsr).ne
  have hE_bd : ‖otpCanonModelSol w ρ r n z -
      Complex.exp (-Complex.I * z) • otpModelConstMInv w - 1‖ ≤
      η * K * Real.exp (-(2 * (n : ℝ) - 1) * (r - ε)) :=
    hapt.le.trans (hsol n hn).2.2
  have hE00 : ‖(otpCanonModelSol w ρ r n z -
      Complex.exp (-Complex.I * z) • otpModelConstMInv w - 1) 0 0‖ ≤
      η * K * Real.exp (-(2 * (n : ℝ) - 1) * (r - ε)) :=
    (norm_matrix_entry_le 0 0).trans hE_bd
  have hE01 : ‖(otpCanonModelSol w ρ r n z -
      Complex.exp (-Complex.I * z) • otpModelConstMInv w - 1) 0 1‖ ≤
      η * K * Real.exp (-(2 * (n : ℝ) - 1) * (r - ε)) :=
    (norm_matrix_entry_le 0 1).trans hE_bd
  have hBp_z : ‖(szegoDExtPlus w ρ z)⁻¹‖ ≤ Bp := hBp z hz
  have hBm_z : ‖(szegoDExtMinus w ρ z)⁻¹‖ ≤ Bm := hBm z hz
  have hz_abs := abs_le.mp hz
  have hexp_pos : ‖Complex.exp (Complex.I * (n : ℂ) * z)‖ ≤ Real.exp ((n : ℝ) * s) := by
    rw [Complex.norm_exp, show (Complex.I * (n : ℂ) * z).re = -(n : ℝ) * z.im by
      simp [Complex.mul_re]]
    exact Real.exp_le_exp.mpr (by nlinarith [hz_abs.1])
  have hexp_neg : ‖Complex.exp (-Complex.I * (n : ℂ) * z)‖ ≤ Real.exp ((n : ℝ) * s) := by
    rw [Complex.norm_exp, show (-Complex.I * (n : ℂ) * z).re = (n : ℝ) * z.im by
      simp [Complex.mul_re]]
    exact Real.exp_le_exp.mpr (by nlinarith [hz_abs.2])
  have hexp_z : ‖Complex.exp (Complex.I * z)‖ ≤ Real.exp s := by
    rw [Complex.norm_exp, show (Complex.I * z).re = -z.im by simp [Complex.mul_re]]
    exact Real.exp_le_exp.mpr (by linarith [hz_abs.1])
  have hexp_2C : ‖Complex.exp (-2 * (C : ℂ))‖ = Real.exp (-2 * C) := by
    rw [show -2 * (C : ℂ) = ((-2 * C : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp,
      Complex.ofReal_re]
  have ht1 : ‖(1 / 2 : ℂ) * Complex.exp (Complex.I * (n : ℂ) * z) * (szegoDExtMinus w ρ z)⁻¹ *
      (otpCanonModelSol w ρ r n z - Complex.exp (-Complex.I * z) • otpModelConstMInv w - 1) 0 0‖ ≤
      (1 / 2 : ℝ) * Bm * (η * K) *
        Real.exp ((n : ℝ) * s - (2 * (n : ℝ) - 1) * (r - ε)) := by
    rw [norm_mul, norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    calc (1 / 2 : ℝ) * ‖Complex.exp (Complex.I * (n : ℂ) * z)‖ *
          ‖(szegoDExtMinus w ρ z)⁻¹‖ * ‖_‖
        ≤ (1 / 2 : ℝ) * Real.exp ((n : ℝ) * s) * Bm *
            (η * K * Real.exp (-(2 * (n : ℝ) - 1) * (r - ε))) := by
          gcongr
      _ = (1 / 2 : ℝ) * Bm * (η * K) *
            (Real.exp ((n : ℝ) * s) * Real.exp (-(2 * (n : ℝ) - 1) * (r - ε))) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have ht2 : ‖Complex.exp (-2 * (C : ℂ)) * Complex.exp (Complex.I * z) *
      Complex.exp (-Complex.I * (n : ℂ) * z) * (szegoDExtPlus w ρ z)⁻¹ *
      (otpCanonModelSol w ρ r n z - Complex.exp (-Complex.I * z) • otpModelConstMInv w - 1) 0 1‖ ≤
      Real.exp (-2 * C + s) * Bp * (η * K) *
        Real.exp ((n : ℝ) * s - (2 * (n : ℝ) - 1) * (r - ε)) := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hexp_2C]
    calc Real.exp (-2 * C) * ‖Complex.exp (Complex.I * z)‖ *
          ‖Complex.exp (-Complex.I * (n : ℂ) * z)‖ * ‖(szegoDExtPlus w ρ z)⁻¹‖ * ‖_‖
        ≤ Real.exp (-2 * C) * Real.exp s * Real.exp ((n : ℝ) * s) * Bp *
            (η * K * Real.exp (-(2 * (n : ℝ) - 1) * (r - ε))) := by
          gcongr
      _ = (Real.exp (-2 * C) * Real.exp s) * Bp * (η * K) *
            (Real.exp ((n : ℝ) * s) * Real.exp (-(2 * (n : ℝ) - 1) * (r - ε))) := by ring
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
  calc ‖_ - _‖
      ≤ ‖(1 / 2 : ℂ) * Complex.exp (Complex.I * (n : ℂ) * z) * (szegoDExtMinus w ρ z)⁻¹ *
            (otpCanonModelSol w ρ r n z -
              Complex.exp (-Complex.I * z) • otpModelConstMInv w - 1) 0 0‖ +
          ‖Complex.exp (-2 * (C : ℂ)) * Complex.exp (Complex.I * z) *
            Complex.exp (-Complex.I * (n : ℂ) * z) * (szegoDExtPlus w ρ z)⁻¹ *
            (otpCanonModelSol w ρ r n z -
              Complex.exp (-Complex.I * z) • otpModelConstMInv w - 1) 0 1‖ := norm_sub_le _ _
    _ ≤ (1 / 2 : ℝ) * Bm * (η * K) * Real.exp ((n : ℝ) * s - (2 * (n : ℝ) - 1) * (r - ε)) +
          Real.exp (-2 * C + s) * Bp * (η * K) *
            Real.exp ((n : ℝ) * s - (2 * (n : ℝ) - 1) * (r - ε)) := add_le_add ht1 ht2
    _ = M * Real.exp ((n : ℝ) * s - (2 * (n : ℝ) - 1) * (r - ε)) := by dsimp [M]; ring

/-- Uniform strong Szegő asymptotics on the real axis `ℝ`: there exist `M > 0` and `N ≥ 2` such
that for all `n ≥ N` and all `x : ℝ`,
`‖ϖ_{2n}(x) - (1/2) e^{-inx} 𝔇^+(x)⁻¹ - (1/2) e^{inx} 𝔇^-(x)⁻¹‖ ≤ M e^{-(2n - 1)(r - ε)}`. -/
theorem strong_asymptotics_firstKindMonicOTP_real {w : ℂ → ℂ} {ρ r ε : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) (hε : 0 < ε) (hεr : ε < r) (hrερ : r + ε < ρ) :
    ∃ M > 0, ∃ N : ℕ, 2 ≤ N ∧
      ∀ n ≥ N, ∀ x : ℝ,
        ‖firstKindMonicOTP (fun t : ℝ ↦ (w t).re) n (x : ℂ) -
            (1 / 2 : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) *
              (szegoDExtPlus w ρ (x : ℂ))⁻¹ -
            (1 / 2 : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) *
              (szegoDExtMinus w ρ (x : ℂ))⁻¹‖ ≤
          M * Real.exp (-(2 * (n : ℝ) - 1) * (r - ε)) := by
  have hr : 0 < r := hε.trans hεr
  obtain ⟨M, hM, N, hN2, hbd⟩ :=
    strong_asymptotics_firstKindMonicOTP_strip hw hε hεr hrερ le_rfl hr
  refine ⟨M, hM, N, hN2, fun n hn x ↦ ?_⟩
  rw [show -(2 * (n : ℝ) - 1) * (r - ε) = (n : ℝ) * 0 - (2 * (n : ℝ) - 1) * (r - ε) by ring]
  exact hbd n hn (x : ℂ) (by simp)

/-! ### 6. Concrete Non-Constant Joint Non-Vacuity Witness (`w(z) = 2 + cos z`) -/

/-- Joint non-vacuity witness for the non-constant analytic periodic weight `w(z) = 2 + cos z`
(`ρ = 1/2`, `r = 1/4`, `ε = 1/8`): `w(0) ≠ w(π)` and for all sufficiently large `n ≥ N`,
`0 < ‖G_n - I‖_{Ω_ε} < δ`, `otpCanonModelSol` solves `IsModelPeriodicRHP`, the strict Aptekarev
estimate holds off `{|Im z| = 1/4}`, and `ϖ_{2n}` obeys uniform strong Szegő asymptotics on `ℝ`.
-/
theorem nonvacuity_strong_asymptotics_two_add_cos :
    let w : ℂ → ℂ := fun z ↦ 2 + Complex.cos z
    let ρ : ℝ := 1 / 2
    let r : ℝ := 1 / 4
    let ε : ℝ := 1 / 8
    w 0 ≠ w Real.pi ∧
      IsAnalyticPeriodicWeight w ρ ∧
      ∃ η > 0, ∃ δ > 0, δ < 1 ∧ ∃ M > 0, ∃ N : ℕ, 2 ≤ N ∧
        ∀ n ≥ N,
          0 < stripSupNorm (omegaStrip r ε) (fun z ↦ otpModelJumpG w ρ r n z - 1) ∧
          stripSupNorm (omegaStrip r ε) (fun z ↦ otpModelJumpG w ρ r n z - 1) < δ ∧
          IsModelPeriodicRHP r (otpModelConstMInv w) (otpModelJumpG w ρ r n)
            (otpCanonModelSol w ρ r n) ∧
          (∀ z : ℂ, |z.im| ≠ r →
            ‖otpCanonModelSol w ρ r n z -
                Complex.exp (-Complex.I * z) • otpModelConstMInv w - 1‖ <
              η * stripSupNorm (omegaStrip r ε) (fun z ↦ otpModelJumpG w ρ r n z - 1)) ∧
          (∀ x : ℝ,
            ‖firstKindMonicOTP (fun t : ℝ ↦ (w t).re) n (x : ℂ) -
                (1 / 2 : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) *
                  (szegoDExtPlus w ρ (x : ℂ))⁻¹ -
                (1 / 2 : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) *
                  (szegoDExtMinus w ρ (x : ℂ))⁻¹‖ ≤
              M * Real.exp (-(2 * (n : ℝ) - 1) * (r - ε))) := by
  intro w ρ r ε
  have hne : w 0 ≠ w Real.pi := by
    simp only [w, Complex.cos_zero, Complex.cos_pi]; norm_num
  have hw := isAnalyticPeriodicWeight_two_add_cos
  have hε : 0 < ε := by norm_num
  have hεr : ε < r := by norm_num
  have hrερ : r + ε < ρ := by norm_num
  have hr : 0 < r := hε.trans hεr
  have hrρ : r < ρ := by linarith
  obtain ⟨η, hη, δ, hδ0, hδ1, _, _, N₁, hN₁, hsol⟩ :=
    strong_asymptotics_otpCanonModelSol hw hε hεr hrερ
  obtain ⟨M, hM, N₂, hN₂, hreal⟩ :=
    strong_asymptotics_firstKindMonicOTP_real hw hε hεr hrερ
  refine ⟨hne, hw, η, hη, δ, hδ0, hδ1, M, hM, max N₁ N₂, le_trans hN₁ (le_max_left _ _),
    fun n hn ↦ ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
  have hn2 : 2 ≤ n := hN₁.trans hn₁
  exact ⟨stripSupNorm_otpModelJumpG_sub_one_pos hw hε hεr hrερ n,
    (hsol n hn₁).1, isModelPeriodicRHP_otpCanonModelSol hw hr hrρ hn2,
    (hsol n hn₁).2.1, hreal n hn₂⟩

end Papers.arxiv_2103_03601

end
