module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizhum Rahman, Robert Marangell, Dietmar
   Oelz, "Classification and stability analysis of polarising and depolarising travelling wave
   solutions for a model of collective cell migration", arXiv:2103.00756v1,
   https://arxiv.org/abs/2103.00756, DOI: https://doi.org/10.1016/j.amc.2022.126954. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Asymptotic Matrices, Dispersion Relations, and Absolute Spectra for Cell Migration Waves

This module formalizes the asymptotic spectral theory of travelling wave solutions for the
one-dimensional continuum model of collective epithelial cell migration in Nizhum Rahman,
Robert Marangell, and Dietmar Oelz, *Classification and stability analysis of polarising and
depolarising travelling wave solutions for a model of collective cell migration*
(`arXiv:2103.00756v1`), Sections 5.1, 5.2, and Appendix B under standard Lean axioms.

## Main declarations

- **Principal complex square root and discriminant**: `principalSqrt`,
  `sq_principalSqrt`, `principalSqrt_re_nonneg`,
  `sq_principalSqrt_re`, `principalSqrt_re_eq_sqrt`,
  `principalSqrt_re_eq_zero_iff`, `principalSqrt_ofReal`,
  `differentiableAt_principalSqrt`, `spectralDisc`.
- **Asymptotic `3 × 3` matrices and scaling conjugacy**: `asymptoticMatrixPlus`,
  `asymptoticMatrixMinus`, `asymptoticMatrixS2Minus`,
  `asymptoticMatrixS2Plus`, `asymptoticScaleDiag`,
  `asymptoticMatrixPlus_eq_scale_conj`.
- **Spatial eigenvalues and characteristic polynomials**: `spatialEigMinus1`–`3`,
  `spatialEigPlus1`–`3`, `charpoly_asymptoticMatrixMinus`,
  `charpoly_asymptoticMatrixPlus`, and open right half-plane sign laws.
- **Dispersion relations, Morse indices, and essential spectrum**:
  `dispersionCurve1`, `dispersionCurve2`,
  `dispersionSet`, `morseIndexMinus`,
  `morseIndexPlus`, `essentialSpectrumSet_eq_dispersionSet`.
- **Absolute spectrum, Evans domain, and S1/S2 coincidence**:
  `orderedTriple1`–`3`, `absBoundaryFun`,
  `omega1Set`, `absoluteSpectrumMinusS1_eq_formula`,
  `re_neg_of_mem_absoluteSpectrumS1`, `evansDomain`,
  `absoluteSpectrumS2_eq_absoluteSpectrumS1`.
- **Exponentially weighted dispersion and ideal weights**:
  `weightedDispersionMinus`, `weightedDispersionPlus`,
  `idealWeightMinus`, `idealWeightPlus`,
  `weightedDispersionMinus_in_openLeftHalfPlane_iff`,
  `weightedDispersionPlus_in_openLeftHalfPlane_iff`,
  `decayWeightPlus_counterexample`,
  `endpointWeightMinus_zero_mem`, `endpointWeightPlus_zero_mem`.

## Source correspondence

- ``, ``: `asymptoticMatrixPlus`,
  `asymptoticMatrixMinus`, `asymptoticMatrixS2Minus`,
  `asymptoticMatrixS2Plus`.
- ``, ``, ``, ``:
  `spatialEigMinus1`–`3`, `spatialEigPlus1`–`3`, scaling by
  `s / (s - 1) > 0`, characteristic determinants, and right half-plane sign laws.
- `` and Section 5.1 essential spectrum: `dispersionSet`,
  `morseIndexMinus`, `essentialSpectrumSet_eq_dispersionSet`.
- `` and Appendix B spectral coincidence: `omega1Set`,
  `absoluteSpectrumMinusS1_eq_formula`, `evansDomain`,
  `absoluteSpectrumS2_eq_absoluteSpectrumS1`.

## Formalization Notes

- **Section 5.2, exponential weight sign at $+\infty$ and endpoint strictness (`main.tex` line
  471, `arXiv:2103.00756v1`)**: For $s < 0$ and $\kappa > 0$, requiring decay $\exp(-\eta z)$ as
  $z \to +\infty$ shifts the spatial spectral parameter in $A^+(\zeta)$ to $-\eta + i \nu$
  (`weightedDispersionPlus s κ (-η)`), moving the parabolic branch into the open right half-plane
  (at $s = -2$, $\kappa = 1$, $\eta = 2/3 \in (0, 4/3]$, $\zeta = 3$ lies in
  `weightedDispersionPlus (-2) 1 (-2/3)`). At the closed upper endpoints $\eta_- = -s / \kappa$ and
  $\eta_+ = s^2 / (\kappa (1 - s))$, $\zeta = 0$ remains in the weighted dispersion set. Allowing
  growth $\exp(\eta_+ z)$ at $+\infty$ with $\eta_+ \in (0, s^2 / (\kappa (1 - s)))$ and decay
  $\exp(\eta_- z)$ at $-\infty$ with $\eta_- \in (0, -s / \kappa)$ shifts both branches strictly
  into $\{\zeta \in \mathbb{C} \mid \mathrm{Re}(\zeta) < 0\}$.
-/

public section

namespace Papers.arxiv_2103_00756

/-! ### 1. Principal complex square root and spectral discriminant -/

/-- Principal complex square root $w \mapsto w^{1/2}$ via `Complex.cpow`. -/
noncomputable def principalSqrt (w : ℂ) : ℂ := w ^ ((1 / 2 : ℝ) : ℂ)

theorem principalSqrt_def (w : ℂ) : principalSqrt w = w ^ ((1 / 2 : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem principalSqrt_zero : principalSqrt 0 = 0 := by
  rw [principalSqrt]; exact Complex.zero_cpow (by norm_num)

@[simp, grind =]
theorem principalSqrt_one : principalSqrt 1 = 1 := by rw [principalSqrt, Complex.one_cpow]

@[simp] theorem principalSqrt_eq_zero_iff {w : ℂ} : principalSqrt w = 0 ↔ w = 0 := by
  rw [principalSqrt, Complex.cpow_eq_zero_iff]; exact ⟨fun h ↦ h.1, fun hw ↦ ⟨hw, by norm_num⟩⟩

/-- Squaring `principalSqrt w` recovers `w` for every `w : ℂ`. -/
@[simp, grind =] theorem sq_principalSqrt (w : ℂ) : (principalSqrt w) ^ 2 = w := by
  rw [principalSqrt, ← Complex.cpow_mul_nat]
  rw [show (((1 / 2 : ℝ) : ℂ) * (2 : ℕ)) = 1 by norm_num, Complex.cpow_one]

/-- Product form of `sq_principalSqrt`. -/
theorem principalSqrt_mul_self (w : ℂ) : principalSqrt w * principalSqrt w = w := by
  rw [← sq, sq_principalSqrt]

/-- The real part of `principalSqrt w` is always nonnegative. -/
theorem principalSqrt_re_nonneg (w : ℂ) : 0 ≤ (principalSqrt w).re := by
  by_cases hw : w = 0
  · simp [hw]
  · rw [principalSqrt, Complex.cpow_def_of_ne_zero hw, Complex.exp_re]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
    rw [show (Complex.log w * ((1 / 2 : ℝ) : ℂ)).im = w.arg / 2 by simp [Complex.log_im]; ring]
    exact ⟨by linarith [Complex.neg_pi_lt_arg w], by linarith [Complex.arg_le_pi w]⟩

private lemma norm_principalSqrt_sq (w : ℂ) :
    (principalSqrt w).re ^ 2 + (principalSqrt w).im ^ 2 = ‖w‖ := by
  have hnorm : ‖(principalSqrt w) ^ 2‖ = ‖w‖ := by rw [sq_principalSqrt]
  rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hnorm; nlinarith

private lemma re_sub_im_principalSqrt_sq (w : ℂ) :
    (principalSqrt w).re ^ 2 - (principalSqrt w).im ^ 2 = w.re := by
  have hre := congrArg Complex.re (principalSqrt_mul_self w)
  simp only [Complex.mul_re] at hre; nlinarith

/-- Exact algebraic formula `(principalSqrt w).re ^ 2 = (‖w‖ + w.re) / 2`. -/
theorem sq_principalSqrt_re (w : ℂ) : (principalSqrt w).re ^ 2 = (‖w‖ + w.re) / 2 := by
  linarith [norm_principalSqrt_sq w, re_sub_im_principalSqrt_sq w]

/-- Exact algebraic formula `(principalSqrt w).im ^ 2 = (‖w‖ - w.re) / 2`. -/
theorem sq_principalSqrt_im (w : ℂ) : (principalSqrt w).im ^ 2 = (‖w‖ - w.re) / 2 := by
  linarith [norm_principalSqrt_sq w, re_sub_im_principalSqrt_sq w]

/-- Exact real-radical formula `(principalSqrt w).re = √((‖w‖ + w.re) / 2)`. -/
theorem principalSqrt_re_eq_sqrt (w : ℂ) :
    (principalSqrt w).re = Real.sqrt ((‖w‖ + w.re) / 2) := by
  rw [← sq_principalSqrt_re w, Real.sqrt_sq (principalSqrt_re_nonneg w)]

/-- `(principalSqrt w).re = 0` holds if and only if `w` lies on the nonpositive real axis. -/
theorem principalSqrt_re_eq_zero_iff {w : ℂ} :
    (principalSqrt w).re = 0 ↔ w.re ≤ 0 ∧ w.im = 0 := by
  constructor
  · intro hu
    have hre := re_sub_im_principalSqrt_sq w
    have him := congrArg Complex.im (principalSqrt_mul_self w)
    simp only [Complex.mul_im] at him; rw [hu] at hre him
    exact ⟨by nlinarith, by linarith⟩
  · rintro ⟨hre, him⟩
    have hw : w = (w.re : ℂ) := by apply Complex.ext <;> simp [him]
    have hnorm : ‖w‖ = -w.re := by
      nth_rw 1 [hw]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hre]
    have hsq := sq_principalSqrt_re w; rw [hnorm] at hsq; nlinarith

/-- `0 < (principalSqrt w).re` holds if and only if `w ∈ Complex.slitPlane`. -/
theorem principalSqrt_re_pos_iff {w : ℂ} :
    0 < (principalSqrt w).re ↔ w ∈ Complex.slitPlane := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, principalSqrt_re_eq_zero_iff, Complex.mem_slitPlane_iff]
  refine ⟨fun ⟨_, hnot⟩ ↦ ?_, fun hslit ↦ ⟨principalSqrt_re_nonneg w, ?_⟩⟩
  · by_contra h; push Not at h; exact hnot h
  · rintro ⟨hre, him⟩; rcases hslit with hpos | hne <;> [linarith; exact hne him]

/-- Real-polynomial characterization of upper bounds `(principalSqrt w).re ≤ c`. -/
theorem principalSqrt_re_le_iff {w : ℂ} {c : ℝ} :
    (principalSqrt w).re ≤ c ↔
      0 ≤ c ∧ w.re ≤ c ^ 2 ∧ w.im ^ 2 ≤ 4 * c ^ 2 * (c ^ 2 - w.re) := by
  have hnorm_sq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  constructor
  · intro hle
    have hu0 := principalSqrt_re_nonneg w
    have husq : (principalSqrt w).re ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hu0 hle 2
    rw [sq_principalSqrt_re] at husq
    have hnorm_re := Complex.re_le_norm w
    have hsq_le : ‖w‖ ^ 2 ≤ (2 * c ^ 2 - w.re) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg w) (by linarith) 2
    exact ⟨hu0.trans hle, by linarith, by nlinarith⟩
  · rintro ⟨hc0, hre_le, him_le⟩
    have hnorm_le : ‖w‖ ≤ 2 * c ^ 2 - w.re := by nlinarith [norm_nonneg w]
    have husq : (principalSqrt w).re ^ 2 ≤ c ^ 2 := by rw [sq_principalSqrt_re]; linarith
    nlinarith [principalSqrt_re_nonneg w]

/-- Real-polynomial characterization of exact values `(principalSqrt w).re = c`. -/
theorem principalSqrt_re_eq_iff {w : ℂ} {c : ℝ} :
    (principalSqrt w).re = c ↔
      0 ≤ c ∧ w.re ≤ c ^ 2 ∧ w.im ^ 2 = 4 * c ^ 2 * (c ^ 2 - w.re) := by
  constructor
  · rintro rfl
    refine ⟨principalSqrt_re_nonneg w,
      by nlinarith [re_sub_im_principalSqrt_sq w, sq_nonneg (principalSqrt w).im], ?_⟩
    have him := congrArg Complex.im (principalSqrt_mul_self w)
    simp only [Complex.mul_im] at him
    have him_sq : w.im ^ 2 = 4 * (principalSqrt w).re ^ 2 * (principalSqrt w).im ^ 2 := by
      rw [← him]; ring
    linear_combination him_sq - 4 * (principalSqrt w).re ^ 2 * re_sub_im_principalSqrt_sq w
  · rintro ⟨hc0, hre_le, him_eq⟩
    rcases eq_or_lt_of_le hc0 with rfl | hc_pos
    · exact principalSqrt_re_eq_zero_iff.mpr ⟨by simpa using hre_le, by nlinarith⟩
    · have hnorm_sq : ‖w‖ ^ 2 = (2 * c ^ 2 - w.re) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith
      have hnorm_eq : ‖w‖ = 2 * c ^ 2 - w.re := by nlinarith [norm_nonneg w]
      have husq : (principalSqrt w).re ^ 2 = c ^ 2 := by rw [sq_principalSqrt_re, hnorm_eq]; ring
      nlinarith [principalSqrt_re_nonneg w]

/-- On the nonnegative real axis, `principalSqrt` agrees with `Real.sqrt`. -/
theorem principalSqrt_ofReal {x : ℝ} (hx : 0 ≤ x) :
    principalSqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  rw [principalSqrt, ← Complex.ofReal_cpow hx, Real.sqrt_eq_rpow]

/-- The real part `(principalSqrt w).re` is continuous on all of `ℂ`. -/
theorem continuous_principalSqrt_re : Continuous (fun w : ℂ ↦ (principalSqrt w).re) := by
  have hfun : (fun w : ℂ ↦ (principalSqrt w).re) =
      fun w : ℂ ↦ Real.sqrt ((‖w‖ + w.re) / 2) := funext principalSqrt_re_eq_sqrt
  rw [hfun]; fun_prop

/-- `principalSqrt` is complex-differentiable on `Complex.slitPlane`. -/
theorem differentiableAt_principalSqrt {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    DifferentiableAt ℂ principalSqrt w :=
  differentiableAt_id.cpow_const hw

/-- Spectral discriminant $\Delta(s, \kappa, \zeta) = s^2 + 4 \kappa \zeta$. -/
noncomputable def spectralDisc (s κ : ℝ) (ζ : ℂ) : ℂ := (s : ℂ) ^ 2 + 4 * (κ : ℂ) * ζ

theorem spectralDisc_def (s κ : ℝ) (ζ : ℂ) :
    spectralDisc s κ ζ = (s : ℂ) ^ 2 + 4 * (κ : ℂ) * ζ := by rfl

@[simp, grind =] theorem spectralDisc_re (s κ : ℝ) (ζ : ℂ) :
    (spectralDisc s κ ζ).re = s ^ 2 + 4 * κ * ζ.re := by simp [spectralDisc, sq]

@[simp, grind =] theorem spectralDisc_im (s κ : ℝ) (ζ : ℂ) :
    (spectralDisc s κ ζ).im = 4 * κ * ζ.im := by simp [spectralDisc, sq]

@[simp, grind =] theorem spectralDisc_neg_speed (s κ : ℝ) (ζ : ℂ) :
    spectralDisc (-s) κ ζ = spectralDisc s κ ζ := by simp [spectralDisc]

@[simp, grind =]
theorem spectralDisc_zero (s κ : ℝ) : spectralDisc s κ 0 = (s : ℂ) ^ 2 := by simp [spectralDisc]

/-- At `ζ = 0`, `principalSqrt (spectralDisc s κ 0)` equals `|s|`. -/
theorem principalSqrt_spectralDisc_zero (s κ : ℝ) :
    principalSqrt (spectralDisc s κ 0) = ((|s| : ℝ) : ℂ) := by
  rw [spectralDisc_zero, show ((s : ℂ) ^ 2) = (((s ^ 2 : ℝ) : ℂ)) by push_cast; ring,
    principalSqrt_ofReal (sq_nonneg s), Real.sqrt_sq_eq_abs]

/-- `spectralDisc s κ` is complex-differentiable everywhere on `ℂ`. -/
theorem differentiableAt_spectralDisc (s κ : ℝ) (ζ : ℂ) :
    DifferentiableAt ℂ (spectralDisc s κ) ζ := by unfold spectralDisc; fun_prop

/-- When `0 < κ` and `0 < ζ.re`, `|s| < (principalSqrt (spectralDisc s κ ζ)).re`. -/
theorem lt_re_principalSqrt_spectralDisc {s κ : ℝ} {ζ : ℂ} (hκ : 0 < κ) (hζ : 0 < ζ.re) :
    |s| < (principalSqrt (spectralDisc s κ ζ)).re := by
  have hre : s ^ 2 < (spectralDisc s κ ζ).re := by rw [spectralDisc_re]; nlinarith
  have husq : |s| ^ 2 < (principalSqrt (spectralDisc s κ ζ)).re ^ 2 := by
    rw [sq_abs, sq_principalSqrt_re]; linarith [Complex.re_le_norm (spectralDisc s κ ζ)]
  nlinarith [abs_nonneg s, principalSqrt_re_nonneg (spectralDisc s κ ζ)]

/-! ### 2. Asymptotic `3 × 3` matrices and similarity-scaling identity -/

/-- Asymptotic `3 × 3` matrix $A^+(\zeta)$ at $z \to +\infty$ for the linearised S1 wave system. -/
noncomputable def asymptoticMatrixPlus (s κ : ℝ) (ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![
    ![0, -(s : ℂ) ^ 3 / ((κ : ℂ) * ((s : ℂ) - 1) ^ 3), 0],
    ![(1 / (s : ℂ) - 1) * ζ, (s : ℂ) ^ 2 / ((κ : ℂ) * (1 - (s : ℂ))), 0],
    ![0, 1 / (1 - (s : ℂ)), (ζ + 1) / ((s : ℂ) - 1)]]

theorem asymptoticMatrixPlus_def (s κ : ℝ) (ζ : ℂ) :
    asymptoticMatrixPlus s κ ζ = Matrix.of ![
      ![0, -(s : ℂ) ^ 3 / ((κ : ℂ) * ((s : ℂ) - 1) ^ 3), 0],
      ![(1 / (s : ℂ) - 1) * ζ, (s : ℂ) ^ 2 / ((κ : ℂ) * (1 - (s : ℂ))), 0],
      ![0, 1 / (1 - (s : ℂ)), (ζ + 1) / ((s : ℂ) - 1)]] := by rfl

/-- Asymptotic `3 × 3` matrix $A^-(\zeta)$ at $z \to -\infty$ for the linearised S1 wave system. -/
noncomputable def asymptoticMatrixMinus (s κ : ℝ) (ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![
    ![0, -1 / (κ : ℂ), 0],
    ![-ζ, -(s : ℂ) / (κ : ℂ), 0],
    ![0, -1 / (s : ℂ), (ζ + 1) / (s : ℂ)]]

theorem asymptoticMatrixMinus_def (s κ : ℝ) (ζ : ℂ) :
    asymptoticMatrixMinus s κ ζ = Matrix.of ![
      ![0, -1 / (κ : ℂ), 0],
      ![-ζ, -(s : ℂ) / (κ : ℂ), 0],
      ![0, -1 / (s : ℂ), (ζ + 1) / (s : ℂ)]] := by rfl

/-- Asymptotic matrix $B^-(\zeta) = A^+(\zeta)$ at $z \to -\infty$ for the S2 wave. -/
noncomputable def asymptoticMatrixS2Minus (s κ : ℝ) (ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  asymptoticMatrixPlus s κ ζ

/-- Asymptotic matrix $B^+(\zeta) = A^-(\zeta)$ at $z \to +\infty$ for the S2 wave. -/
noncomputable def asymptoticMatrixS2Plus (s κ : ℝ) (ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  asymptoticMatrixMinus s κ ζ

@[simp, grind =] theorem asymptoticMatrixS2Minus_eq (s κ : ℝ) (ζ : ℂ) :
    asymptoticMatrixS2Minus s κ ζ = asymptoticMatrixPlus s κ ζ := by rfl

@[simp, grind =] theorem asymptoticMatrixS2Plus_eq (s κ : ℝ) (ζ : ℂ) :
    asymptoticMatrixS2Plus s κ ζ = asymptoticMatrixMinus s κ ζ := by rfl

/-- Diagonal similarity matrix $\mathrm{diag}((s / (s - 1))^2, 1, 1)$ relating $A^-$ and $A^+$. -/
noncomputable def asymptoticScaleDiag (s : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![((s / (s - 1) : ℝ) : ℂ) ^ 2, 1, 1]

theorem asymptoticScaleDiag_def (s : ℝ) :
    asymptoticScaleDiag s = Matrix.diagonal ![((s / (s - 1) : ℝ) : ℂ) ^ 2, 1, 1] := by rfl

/-- Inverse product identity for `asymptoticScaleDiag s` when `s ≠ 0` and `s ≠ 1`. -/
theorem asymptoticScaleDiag_mul_inv {s : ℝ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    asymptoticScaleDiag s * Matrix.diagonal ![(((s - 1) / s : ℝ) : ℂ) ^ 2, 1, 1] = 1 := by
  have hs0c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
  have hs1c : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs1)
  rw [asymptoticScaleDiag, Matrix.diagonal_mul_diagonal]
  suffices hvec : (fun i : Fin 3 ↦ ![((s / (s - 1) : ℝ) : ℂ) ^ 2, 1, 1] i *
      ![(((s - 1) / s : ℝ) : ℂ) ^ 2, 1, 1] i) = fun _ ↦ 1 by rw [hvec, Matrix.diagonal_one]
  ext i; fin_cases i <;> [skip; simp; simp]
  simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Complex.ofReal_div,
    Complex.ofReal_sub, Complex.ofReal_one]
  field_simp [hs0c, hs1c]

/-- Exact similarity-scaling identity relating $A^+(s, \kappa, \zeta)$ and $A^-(s, \kappa, \zeta)$
for $s \neq 0$ and $s \neq 1$. -/
theorem asymptoticMatrixPlus_eq_scale_conj {s : ℝ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (κ : ℝ) (ζ : ℂ) :
    asymptoticMatrixPlus s κ ζ = ((s / (s - 1) : ℝ) : ℂ) •
      (asymptoticScaleDiag s * asymptoticMatrixMinus s κ ζ *
        Matrix.diagonal ![(((s - 1) / s : ℝ) : ℂ) ^ 2, 1, 1]) := by
  have hs0c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
  have hs1c : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs1)
  have h1sc : 1 - (s : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs1.symm)
  ext i j; rw [asymptoticMatrixPlus, asymptoticMatrixMinus, asymptoticScaleDiag, Matrix.smul_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
      mul_zero, zero_mul]
  · field_simp [hs1c]
  · field_simp [hs0c, hs1c]; ring
  · field_simp [hs1c, h1sc]; ring
  · field_simp [hs0c, hs1c, h1sc]; ring
  · field_simp [hs0c, hs1c]

/-- Shifted determinant scaling identity between `asymptoticMatrixPlus` and
`asymptoticMatrixMinus`. -/
theorem det_asymptoticMatrixPlus_sub_smul {s : ℝ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (κ : ℝ) (ζ μ : ℂ) :
    Matrix.det (asymptoticMatrixPlus s κ ζ - μ • 1) = ((s / (s - 1) : ℝ) : ℂ) ^ 3 *
      Matrix.det (asymptoticMatrixMinus s κ ζ - (μ / ((s / (s - 1) : ℝ) : ℂ)) • 1) := by
  set r : ℂ := ((s / (s - 1) : ℝ) : ℂ)
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hs0 (sub_ne_zero.mpr hs1))
  let D : Matrix (Fin 3) (Fin 3) ℂ := asymptoticScaleDiag s
  let Dinv : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![(((s - 1) / s : ℝ) : ℂ) ^ 2, 1, 1]
  have hDDinv : D * Dinv = 1 := asymptoticScaleDiag_mul_inv hs0 hs1
  have hdet_prod : Matrix.det D * Matrix.det Dinv = 1 := by
    rw [← Matrix.det_mul, hDDinv, Matrix.det_one]
  have hplus : asymptoticMatrixPlus s κ ζ = r • (D * asymptoticMatrixMinus s κ ζ * Dinv) :=
    asymptoticMatrixPlus_eq_scale_conj hs0 hs1 κ ζ
  rw [show asymptoticMatrixPlus s κ ζ - μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
      r • (D * (asymptoticMatrixMinus s κ ζ - (μ / r) • 1) * Dinv) by
    rw [hplus]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_one, hDDinv, smul_sub, smul_smul, mul_div_cancel₀ _ hr],
    Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul]
  linear_combination r ^ 3 * Matrix.det (asymptoticMatrixMinus s κ ζ - (μ / r) • 1) * hdet_prod

/-! ### 3. Spatial eigenvalues, characteristic polynomials, and half-plane sign laws -/

/-- First spatial eigenvalue $\mu_1^-(\zeta) = (\zeta + 1) / s$ of $A^-(\zeta)$. -/
noncomputable def spatialEigMinus1 (s : ℝ) (ζ : ℂ) : ℂ := (ζ + 1) / (s : ℂ)

/-- Second spatial eigenvalue $\mu_2^-(\zeta) = (-s + \sqrt{s^2 + 4 \kappa \zeta}) / (2 \kappa)$
of $A^-(\zeta)$. -/
noncomputable def spatialEigMinus2 (s κ : ℝ) (ζ : ℂ) : ℂ :=
  (-(s : ℂ) + principalSqrt (spectralDisc s κ ζ)) / (2 * (κ : ℂ))

/-- Third spatial eigenvalue $\mu_3^-(\zeta) = (-s - \sqrt{s^2 + 4 \kappa \zeta}) / (2 \kappa)$
of $A^-(\zeta)$. -/
noncomputable def spatialEigMinus3 (s κ : ℝ) (ζ : ℂ) : ℂ :=
  (-(s : ℂ) - principalSqrt (spectralDisc s κ ζ)) / (2 * (κ : ℂ))

/-- First spatial eigenvalue $\mu_1^+(\zeta) = (\zeta + 1) / (s - 1)$ of $A^+(\zeta)$. -/
noncomputable def spatialEigPlus1 (s : ℝ) (ζ : ℂ) : ℂ := (ζ + 1) / ((s : ℂ) - 1)

/-- Second spatial eigenvalue
$\mu_2^+(\zeta) = (s^2 - s \sqrt{s^2 + 4 \kappa \zeta}) / (2 \kappa (1 - s))$ of $A^+(\zeta)$. -/
noncomputable def spatialEigPlus2 (s κ : ℝ) (ζ : ℂ) : ℂ :=
  ((s : ℂ) ^ 2 - (s : ℂ) * principalSqrt (spectralDisc s κ ζ)) / (2 * (κ : ℂ) * (1 - (s : ℂ)))

/-- Third spatial eigenvalue
$\mu_3^+(\zeta) = (s^2 + s \sqrt{s^2 + 4 \kappa \zeta}) / (2 \kappa (1 - s))$ of $A^+(\zeta)$. -/
noncomputable def spatialEigPlus3 (s κ : ℝ) (ζ : ℂ) : ℂ :=
  ((s : ℂ) ^ 2 + (s : ℂ) * principalSqrt (spectralDisc s κ ζ)) / (2 * (κ : ℂ) * (1 - (s : ℂ)))

theorem spatialEigMinus1_def (s : ℝ) (ζ : ℂ) : spatialEigMinus1 s ζ = (ζ + 1) / (s : ℂ) := by rfl

theorem spatialEigMinus2_def (s κ : ℝ) (ζ : ℂ) :
    spatialEigMinus2 s κ ζ = (-(s : ℂ) + principalSqrt (spectralDisc s κ ζ)) / (2 * (κ : ℂ)) := by
  rfl

theorem spatialEigMinus3_def (s κ : ℝ) (ζ : ℂ) :
    spatialEigMinus3 s κ ζ = (-(s : ℂ) - principalSqrt (spectralDisc s κ ζ)) / (2 * (κ : ℂ)) := by
  rfl

theorem spatialEigPlus1_def (s : ℝ) (ζ : ℂ) :
    spatialEigPlus1 s ζ = (ζ + 1) / ((s : ℂ) - 1) := by rfl

theorem spatialEigPlus2_def (s κ : ℝ) (ζ : ℂ) :
    spatialEigPlus2 s κ ζ = ((s : ℂ) ^ 2 - (s : ℂ) * principalSqrt (spectralDisc s κ ζ)) /
      (2 * (κ : ℂ) * (1 - (s : ℂ))) := by rfl

theorem spatialEigPlus3_def (s κ : ℝ) (ζ : ℂ) :
    spatialEigPlus3 s κ ζ = ((s : ℂ) ^ 2 + (s : ℂ) * principalSqrt (spectralDisc s κ ζ)) /
      (2 * (κ : ℂ) * (1 - (s : ℂ))) := by rfl

@[simp, grind =]
theorem re_spatialEigMinus1 (s : ℝ) (ζ : ℂ) : (spatialEigMinus1 s ζ).re = (ζ.re + 1) / s := by
  rw [spatialEigMinus1, Complex.div_ofReal_re]; simp

@[simp, grind =] theorem re_spatialEigMinus2 (s κ : ℝ) (ζ : ℂ) :
    (spatialEigMinus2 s κ ζ).re = (-s + (principalSqrt (spectralDisc s κ ζ)).re) / (2 * κ) := by
  rw [spatialEigMinus2, show (2 * (κ : ℂ)) = (((2 * κ : ℝ) : ℂ)) by push_cast; rfl,
    Complex.div_ofReal_re]; simp

@[simp, grind =] theorem re_spatialEigMinus3 (s κ : ℝ) (ζ : ℂ) :
    (spatialEigMinus3 s κ ζ).re = (-s - (principalSqrt (spectralDisc s κ ζ)).re) / (2 * κ) := by
  rw [spatialEigMinus3, show (2 * (κ : ℂ)) = (((2 * κ : ℝ) : ℂ)) by push_cast; rfl,
    Complex.div_ofReal_re]; simp

@[simp, grind =] theorem re_spatialEigPlus1 (s : ℝ) (ζ : ℂ) :
    (spatialEigPlus1 s ζ).re = (ζ.re + 1) / (s - 1) := by
  rw [spatialEigPlus1, show ((s : ℂ) - 1) = (((s - 1 : ℝ) : ℂ)) by push_cast; rfl,
    Complex.div_ofReal_re]; simp

@[simp, grind =] theorem spatialEigMinus1_neg (s : ℝ) (ζ : ℂ) :
    spatialEigMinus1 (-s) ζ = -spatialEigMinus1 s ζ := by
  rw [spatialEigMinus1, spatialEigMinus1, Complex.ofReal_neg, div_neg]

@[simp, grind =] theorem spatialEigMinus2_neg (s κ : ℝ) (ζ : ℂ) :
    spatialEigMinus2 (-s) κ ζ = -spatialEigMinus3 s κ ζ := by
  rw [spatialEigMinus2, spatialEigMinus3, spectralDisc_neg_speed, Complex.ofReal_neg, neg_neg,
    ← neg_div]; ring

@[simp, grind =] theorem spatialEigMinus3_neg (s κ : ℝ) (ζ : ℂ) :
    spatialEigMinus3 (-s) κ ζ = -spatialEigMinus2 s κ ζ := by
  rw [spatialEigMinus3, spatialEigMinus2, spectralDisc_neg_speed, Complex.ofReal_neg, neg_neg,
    ← neg_div]; ring

/-- The eigenvalue scaling factor `s / (s - 1)` is strictly positive when `s < 0` or `1 < s`. -/
theorem div_sub_one_pos {s : ℝ} (hs : s < 0 ∨ 1 < s) : 0 < s / (s - 1) := by
  rcases hs with hs | hs
  · exact div_pos_of_neg_of_neg hs (by linarith)
  · exact div_pos (by linarith) (by linarith)

/-- Scaling identity $\mu_1^+(\zeta) = \frac{s}{s - 1} \mu_1^-(\zeta)$ for $s \neq 0$. -/
theorem spatialEigPlus1_eq_scale_minus1 {s : ℝ} (hs0 : s ≠ 0) (ζ : ℂ) :
    spatialEigPlus1 s ζ = ((s / (s - 1) : ℝ) : ℂ) * spatialEigMinus1 s ζ := by
  have hs0c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
  rw [spatialEigPlus1, spatialEigMinus1, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_one]
  by_cases hs1 : (s : ℂ) - 1 = 0 <;> [simp [hs1]; field_simp [hs0c, hs1]]

private lemma scale_quad_eig (s κ : ℝ) (w : ℂ) :
    ((s : ℂ) ^ 2 - (s : ℂ) * w) / (2 * (κ : ℂ) * (1 - (s : ℂ))) =
      ((s / (s - 1) : ℝ) : ℂ) * ((-(s : ℂ) + w) / (2 * (κ : ℂ))) := by
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
  by_cases hs1 : s = 1
  · subst hs1; simp
  · have hs1c : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs1)
    have h1sc : 1 - (s : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Ne.symm hs1))
    by_cases hκ : (κ : ℂ) = 0 <;> [simp [hκ]; (field_simp [hs1c, h1sc, hκ]; ring)]

/-- Scaling identity $\mu_2^+(\zeta) = \frac{s}{s - 1} \mu_2^-(\zeta)$. -/
theorem spatialEigPlus2_eq_scale_minus2 (s κ : ℝ) (ζ : ℂ) :
    spatialEigPlus2 s κ ζ = ((s / (s - 1) : ℝ) : ℂ) * spatialEigMinus2 s κ ζ :=
  scale_quad_eig s κ (principalSqrt (spectralDisc s κ ζ))

/-- Scaling identity $\mu_3^+(\zeta) = \frac{s}{s - 1} \mu_3^-(\zeta)$. -/
theorem spatialEigPlus3_eq_scale_minus3 (s κ : ℝ) (ζ : ℂ) :
    spatialEigPlus3 s κ ζ = ((s / (s - 1) : ℝ) : ℂ) * spatialEigMinus3 s κ ζ := by
  simpa [spatialEigPlus3, spatialEigMinus3, sub_eq_add_neg, mul_neg] using
    scale_quad_eig s κ (-principalSqrt (spectralDisc s κ ζ))

/-- Real part scaling law for `spatialEigPlus1`. -/
theorem re_spatialEigPlus1_eq_scale {s : ℝ} (hs0 : s ≠ 0) (ζ : ℂ) :
    (spatialEigPlus1 s ζ).re = (s / (s - 1)) * (spatialEigMinus1 s ζ).re := by
  rw [spatialEigPlus1_eq_scale_minus1 hs0, Complex.re_ofReal_mul]

/-- Real part scaling law for `spatialEigPlus2`. -/
theorem re_spatialEigPlus2_eq_scale (s κ : ℝ) (ζ : ℂ) :
    (spatialEigPlus2 s κ ζ).re = (s / (s - 1)) * (spatialEigMinus2 s κ ζ).re := by
  rw [spatialEigPlus2_eq_scale_minus2, Complex.re_ofReal_mul]

/-- Real part scaling law for `spatialEigPlus3`. -/
theorem re_spatialEigPlus3_eq_scale (s κ : ℝ) (ζ : ℂ) :
    (spatialEigPlus3 s κ ζ).re = (s / (s - 1)) * (spatialEigMinus3 s κ ζ).re := by
  rw [spatialEigPlus3_eq_scale_minus3, Complex.re_ofReal_mul]

/-- Radical-free block expansion of $\det(A^-(s, \kappa, \zeta) - z I)$ when $\kappa \neq 0$. -/
theorem det_asymptoticMatrixMinus_sub_smul {κ : ℝ} (hκ : κ ≠ 0) (s : ℝ) (ζ z : ℂ) :
    Matrix.det (asymptoticMatrixMinus s κ ζ - z • 1) =
      ((ζ + 1) / (s : ℂ) - z) * ((z * ((s : ℂ) + (κ : ℂ) * z) - ζ) / (κ : ℂ)) := by
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  rw [Matrix.det_fin_three, asymptoticMatrixMinus]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, smul_eq_mul, ↓reduceIte, Fin.isValue, Fin.reduceEq]
  field_simp [hκc]; ring

/-- Characteristic polynomial factorization for $A^-(s, \kappa, \zeta)$ when $\kappa \neq 0$. -/
theorem charpoly_asymptoticMatrixMinus {κ : ℝ} (hκ : κ ≠ 0) (s : ℝ) (ζ μ : ℂ) :
    Matrix.det (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - asymptoticMatrixMinus s κ ζ) =
      (μ - spatialEigMinus1 s ζ) * (μ - spatialEigMinus2 s κ ζ) *
        (μ - spatialEigMinus3 s κ ζ) := by
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  have hneg : μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - asymptoticMatrixMinus s κ ζ =
      -(asymptoticMatrixMinus s κ ζ - μ • 1) := by abel
  rw [hneg, Matrix.det_neg, Fintype.card_fin, det_asymptoticMatrixMinus_sub_smul hκ]
  have hquad : (μ - spatialEigMinus2 s κ ζ) * (μ - spatialEigMinus3 s κ ζ) =
      (μ * ((s : ℂ) + (κ : ℂ) * μ) - ζ) / (κ : ℂ) := by
    rw [spatialEigMinus2, spatialEigMinus3]
    have hsq : (principalSqrt (spectralDisc s κ ζ)) ^ 2 = (s : ℂ) ^ 2 + 4 * (κ : ℂ) * ζ := by
      rw [sq_principalSqrt, spectralDisc]
    field_simp [hκc]; linear_combination -hsq
  rw [spatialEigMinus1, mul_assoc, hquad]; ring

/-- Characteristic polynomial factorization for $A^+(s, \kappa, \zeta)$. -/
theorem charpoly_asymptoticMatrixPlus {s κ : ℝ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hκ : κ ≠ 0)
    (ζ μ : ℂ) : Matrix.det (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - asymptoticMatrixPlus s κ ζ) =
      (μ - spatialEigPlus1 s ζ) * (μ - spatialEigPlus2 s κ ζ) * (μ - spatialEigPlus3 s κ ζ) := by
  set r : ℂ := ((s / (s - 1) : ℝ) : ℂ)
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hs0 (sub_ne_zero.mpr hs1))
  have hneg1 : μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - asymptoticMatrixPlus s κ ζ =
      -(asymptoticMatrixPlus s κ ζ - μ • 1) := by abel
  have hneg2 : (μ / r) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - asymptoticMatrixMinus s κ ζ =
      -(asymptoticMatrixMinus s κ ζ - (μ / r) • 1) := by abel
  rw [hneg1, Matrix.det_neg, Fintype.card_fin, det_asymptoticMatrixPlus_sub_smul hs0 hs1]
  have hchar := charpoly_asymptoticMatrixMinus hκ s ζ (μ / r)
  rw [hneg2, Matrix.det_neg, Fintype.card_fin] at hchar
  rw [show Matrix.det (asymptoticMatrixMinus s κ ζ - (μ / r) • 1) =
      -((μ / r - spatialEigMinus1 s ζ) * (μ / r - spatialEigMinus2 s κ ζ) *
        (μ / r - spatialEigMinus3 s κ ζ)) by linear_combination -hchar,
    spatialEigPlus1_eq_scale_minus1 hs0, spatialEigPlus2_eq_scale_minus2,
    spatialEigPlus3_eq_scale_minus3]
  change (-1 : ℂ) ^ 3 * (r ^ 3 *
      -((μ / r - spatialEigMinus1 s ζ) * (μ / r - spatialEigMinus2 s κ ζ) *
        (μ / r - spatialEigMinus3 s κ ζ))) =
    (μ - r * spatialEigMinus1 s ζ) * (μ - r * spatialEigMinus2 s κ ζ) *
      (μ - r * spatialEigMinus3 s κ ζ)
  field_simp [hr]

/-- For every $\zeta \in \mathbb{C}$ and $\kappa > 0$,
$\mathrm{Re}(\mu_3^-(\zeta)) \le \mathrm{Re}(\mu_2^-(\zeta))$. -/
theorem re_spatialEigMinus3_le_re_spatialEigMinus2 {κ : ℝ} (hκ : 0 < κ) (s : ℝ) (ζ : ℂ) :
    (spatialEigMinus3 s κ ζ).re ≤ (spatialEigMinus2 s κ ζ).re := by
  rw [re_spatialEigMinus3, re_spatialEigMinus2]
  exact div_le_div_of_nonneg_right
    (by linarith [principalSqrt_re_nonneg (spectralDisc s κ ζ)]) (by positivity)

/-- For $s < 0$ and $\mathrm{Re}(\zeta) > 0$, $\mathrm{Re}(\mu_1^-(\zeta)) < 0$. -/
theorem re_spatialEigMinus1_neg_of_s1 {s : ℝ} (hs : s < 0) {ζ : ℂ} (hζ : 0 < ζ.re) :
    (spatialEigMinus1 s ζ).re < 0 := by
  rw [re_spatialEigMinus1]; exact div_neg_of_pos_of_neg (by linarith) hs

/-- For $s < 0$ and $\kappa > 0$, $\mathrm{Re}(\mu_2^-(\zeta)) > 0$ for all `ζ : ℂ`. -/
theorem re_spatialEigMinus2_pos_of_s1 {s κ : ℝ} (hs : s < 0) (hκ : 0 < κ) (ζ : ℂ) :
    0 < (spatialEigMinus2 s κ ζ).re := by
  rw [re_spatialEigMinus2]
  exact div_pos (by linarith [principalSqrt_re_nonneg (spectralDisc s κ ζ)]) (by positivity)

/-- For $s < 0$, $\kappa > 0$, and $\mathrm{Re}(\zeta) > 0$, $\mathrm{Re}(\mu_3^-(\zeta)) < 0$. -/
theorem re_spatialEigMinus3_neg_of_s1 {s κ : ℝ} (hs : s < 0) (hκ : 0 < κ) {ζ : ℂ}
    (hζ : 0 < ζ.re) : (spatialEigMinus3 s κ ζ).re < 0 := by
  have hlt := lt_re_principalSqrt_spectralDisc (s := s) hκ hζ
  rw [re_spatialEigMinus3]; rw [abs_of_neg hs] at hlt
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- For $s < 0$ and $\mathrm{Re}(\zeta) > 0$, $\mathrm{Re}(\mu_1^+(\zeta)) < 0$. -/
theorem re_spatialEigPlus1_neg_of_s1 {s : ℝ} (hs : s < 0) {ζ : ℂ} (hζ : 0 < ζ.re) :
    (spatialEigPlus1 s ζ).re < 0 := by
  rw [re_spatialEigPlus1]; exact div_neg_of_pos_of_neg (by linarith) (by linarith)

/-- For $s < 0$ and $\kappa > 0$, $\mathrm{Re}(\mu_2^+(\zeta)) > 0$ for all `ζ : ℂ`. -/
theorem re_spatialEigPlus2_pos_of_s1 {s κ : ℝ} (hs : s < 0) (hκ : 0 < κ) (ζ : ℂ) :
    0 < (spatialEigPlus2 s κ ζ).re := by
  rw [re_spatialEigPlus2_eq_scale]
  exact mul_pos (div_sub_one_pos (.inl hs)) (re_spatialEigMinus2_pos_of_s1 hs hκ ζ)

/-- For $s < 0$, $\kappa > 0$, and $\mathrm{Re}(\zeta) > 0$, $\mathrm{Re}(\mu_3^+(\zeta)) < 0$. -/
theorem re_spatialEigPlus3_neg_of_s1 {s κ : ℝ} (hs : s < 0) (hκ : 0 < κ) {ζ : ℂ}
    (hζ : 0 < ζ.re) : (spatialEigPlus3 s κ ζ).re < 0 := by
  rw [re_spatialEigPlus3_eq_scale]
  exact mul_neg_of_pos_of_neg (div_sub_one_pos (.inl hs)) (re_spatialEigMinus3_neg_of_s1 hs hκ hζ)

/-- For $1 < s$ and $\mathrm{Re}(\zeta) > 0$, $\mathrm{Re}(\mu_1^-(\zeta)) > 0$. -/
theorem re_spatialEigMinus1_pos_of_s2 {s : ℝ} (hs : 1 < s) {ζ : ℂ} (hζ : 0 < ζ.re) :
    0 < (spatialEigMinus1 s ζ).re := by
  rw [re_spatialEigMinus1]; exact div_pos (by linarith) (by linarith)

/-- For $1 < s$, $\kappa > 0$, and $\mathrm{Re}(\zeta) > 0$, $\mathrm{Re}(\mu_2^-(\zeta)) > 0$. -/
theorem re_spatialEigMinus2_pos_of_s2 {s κ : ℝ} (hs : 1 < s) (hκ : 0 < κ) {ζ : ℂ}
    (hζ : 0 < ζ.re) : 0 < (spatialEigMinus2 s κ ζ).re := by
  have hlt := lt_re_principalSqrt_spectralDisc (s := s) hκ hζ
  rw [re_spatialEigMinus2]; rw [abs_of_pos (by linarith)] at hlt
  exact div_pos (by linarith) (by positivity)

/-- For $1 < s$, $\kappa > 0$, and $\mathrm{Re}(\zeta) > 0$, $\mathrm{Re}(\mu_3^-(\zeta)) < 0$. -/
theorem re_spatialEigMinus3_neg_of_s2 {s κ : ℝ} (hs : 1 < s) (hκ : 0 < κ) {ζ : ℂ}
    (hζ : 0 < ζ.re) : (spatialEigMinus3 s κ ζ).re < 0 := by
  have hlt := lt_re_principalSqrt_spectralDisc (s := s) hκ hζ
  rw [re_spatialEigMinus3]; rw [abs_of_pos (by linarith)] at hlt
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- For $1 < s$ and $\mathrm{Re}(\zeta) > 0$, $\mathrm{Re}(\mu_1^+(\zeta)) > 0$. -/
theorem re_spatialEigPlus1_pos_of_s2 {s : ℝ} (hs : 1 < s) {ζ : ℂ} (hζ : 0 < ζ.re) :
    0 < (spatialEigPlus1 s ζ).re := by
  rw [re_spatialEigPlus1]; exact div_pos (by linarith) (by linarith)

/-- For $1 < s$, $\kappa > 0$, and $\mathrm{Re}(\zeta) > 0$, $\mathrm{Re}(\mu_2^+(\zeta)) > 0$. -/
theorem re_spatialEigPlus2_pos_of_s2 {s κ : ℝ} (hs : 1 < s) (hκ : 0 < κ) {ζ : ℂ}
    (hζ : 0 < ζ.re) : 0 < (spatialEigPlus2 s κ ζ).re := by
  rw [re_spatialEigPlus2_eq_scale]
  exact mul_pos (div_sub_one_pos (.inr hs)) (re_spatialEigMinus2_pos_of_s2 hs hκ hζ)

/-- For $1 < s$, $\kappa > 0$, and $\mathrm{Re}(\zeta) > 0$, $\mathrm{Re}(\mu_3^+(\zeta)) < 0$. -/
theorem re_spatialEigPlus3_neg_of_s2 {s κ : ℝ} (hs : 1 < s) (hκ : 0 < κ) {ζ : ℂ}
    (hζ : 0 < ζ.re) : (spatialEigPlus3 s κ ζ).re < 0 := by
  rw [re_spatialEigPlus3_eq_scale]
  exact mul_neg_of_pos_of_neg (div_sub_one_pos (.inr hs)) (re_spatialEigMinus3_neg_of_s2 hs hκ hζ)

/-! ### 4. Dispersion relations, Morse indices, and essential spectrum -/

/-- First Fredholm dispersion branch $\lambda^1(\mu) = -1 + i \mu s$. -/
noncomputable def dispersionCurve1 (s μ : ℝ) : ℂ := -1 + Complex.I * (μ : ℂ) * (s : ℂ)

/-- Second Fredholm dispersion branch $\lambda^2(\mu) = -\mu^2 \kappa + i \mu s$. -/
noncomputable def dispersionCurve2 (s κ μ : ℝ) : ℂ :=
  -((μ : ℂ) ^ 2) * (κ : ℂ) + Complex.I * (μ : ℂ) * (s : ℂ)

/-- Asymptotic dispersion set given by the union of `dispersionCurve1` and `dispersionCurve2`. -/
def dispersionSet (s κ : ℝ) : Set ℂ :=
  {ζ | (∃ μ : ℝ, ζ = dispersionCurve1 s μ) ∨ (∃ μ : ℝ, ζ = dispersionCurve2 s κ μ)}

theorem dispersionCurve1_def (s μ : ℝ) :
    dispersionCurve1 s μ = -1 + Complex.I * (μ : ℂ) * (s : ℂ) := by rfl

theorem dispersionCurve2_def (s κ μ : ℝ) :
    dispersionCurve2 s κ μ = -((μ : ℂ) ^ 2) * (κ : ℂ) + Complex.I * (μ : ℂ) * (s : ℂ) := by rfl

@[simp, grind =] theorem mem_dispersionSet_iff {s κ : ℝ} {ζ : ℂ} :
    ζ ∈ dispersionSet s κ ↔
      (∃ μ : ℝ, ζ = dispersionCurve1 s μ) ∨ (∃ μ : ℝ, ζ = dispersionCurve2 s κ μ) := by rfl

@[simp, grind =]
theorem re_dispersionCurve1 (s μ : ℝ) : (dispersionCurve1 s μ).re = -1 := by simp [dispersionCurve1]

@[simp, grind =]
theorem re_dispersionCurve2 (s κ μ : ℝ) : (dispersionCurve2 s κ μ).re = -(μ ^ 2) * κ := by
  simp [dispersionCurve2, sq]

/-- Purely imaginary spatial eigenvalues of $A^-(s, \kappa, \zeta)$ occur if and only if
$\zeta \in \mathrm{dispersionSet}\ s\ \kappa$. -/
theorem exists_det_asymptoticMatrixMinus_sub_I_eq_zero_iff {s κ : ℝ} (hs0 : s ≠ 0) (hκ : κ ≠ 0)
    (ζ : ℂ) :
    (∃ μ : ℝ, Matrix.det (asymptoticMatrixMinus s κ ζ - (Complex.I * (μ : ℂ)) • 1) = 0) ↔
      ζ ∈ dispersionSet s κ := by
  have hs0c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  rw [mem_dispersionSet_iff, ← exists_or]
  refine exists_congr fun μ ↦ ?_
  rw [det_asymptoticMatrixMinus_sub_smul hκ, mul_eq_zero, dispersionCurve1, dispersionCurve2]
  refine or_congr ?_ ?_
  · rw [sub_eq_zero, div_eq_iff hs0c]; constructor <;> intro h <;> linear_combination h
  · rw [div_eq_zero_iff, or_iff_left hκc, sub_eq_zero]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    constructor <;> intro h <;> linear_combination -h + (κ : ℂ) * (μ : ℂ) ^ 2 * hI

/-- Purely imaginary spatial eigenvalues of $A^+(s, \kappa, \zeta)$ occur if and only if
$\zeta \in \mathrm{dispersionSet}\ s\ \kappa$. -/
theorem exists_det_asymptoticMatrixPlus_sub_I_eq_zero_iff {s κ : ℝ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hκ : κ ≠ 0) (ζ : ℂ) :
    (∃ μ : ℝ, Matrix.det (asymptoticMatrixPlus s κ ζ - (Complex.I * (μ : ℂ)) • 1) = 0) ↔
      ζ ∈ dispersionSet s κ := by
  set r : ℝ := s / (s - 1)
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hs0 (sub_ne_zero.mpr hs1))
  rw [← exists_det_asymptoticMatrixMinus_sub_I_eq_zero_iff hs0 hκ ζ]
  constructor
  · rintro ⟨μ, hdet⟩
    rw [det_asymptoticMatrixPlus_sub_smul hs0 hs1, mul_eq_zero,
      or_iff_right (pow_ne_zero 3 hrc)] at hdet
    refine ⟨μ / r, ?_⟩
    have hdiv : Complex.I * (μ : ℂ) / ((s / (s - 1) : ℝ) : ℂ) =
        Complex.I * (((μ / r : ℝ) : ℂ)) := by simp only [r]; push_cast; ring
    rwa [hdiv] at hdet
  · rintro ⟨μ, hdet⟩
    refine ⟨r * μ, ?_⟩
    rw [det_asymptoticMatrixPlus_sub_smul hs0 hs1]
    have hdiv : Complex.I * (((r * μ : ℝ) : ℂ)) / ((s / (s - 1) : ℝ) : ℂ) =
        Complex.I * (μ : ℂ) := by
      change Complex.I * (((r * μ : ℝ) : ℂ)) / (r : ℂ) = Complex.I * (μ : ℂ)
      push_cast; field_simp [hrc]
    rw [hdiv, hdet, mul_zero]

/-- S1/S2 dispersion symmetry: negating the wave speed preserves `dispersionSet`. -/
@[simp] theorem dispersionSet_neg_speed (s κ : ℝ) : dispersionSet (-s) κ = dispersionSet s κ := by
  ext ζ
  simp only [mem_dispersionSet_iff, dispersionCurve1, dispersionCurve2, Complex.ofReal_neg]
  constructor <;> · rintro (⟨μ, rfl⟩ | ⟨μ, rfl⟩)
                    · exact .inl ⟨-μ, by push_cast; ring⟩
                    · exact .inr ⟨-μ, by push_cast; ring⟩

/-- For $\kappa > 0$, every $\zeta \in \mathrm{dispersionSet}\ s\ \kappa$ satisfies
$\mathrm{Re}(\zeta) \le 0$. -/
theorem re_le_zero_of_mem_dispersionSet {s κ : ℝ} (hκ : 0 < κ) {ζ : ℂ}
    (hζ : ζ ∈ dispersionSet s κ) : ζ.re ≤ 0 := by
  rcases hζ with ⟨μ, rfl⟩ | ⟨μ, rfl⟩ <;> [simp; (rw [re_dispersionCurve2]; nlinarith [sq_nonneg μ])]

/-- For $\kappa > 0$, `dispersionSet s κ` meets $\mathrm{Re}(\zeta) \ge 0$ only at $\zeta = 0$. -/
theorem mem_dispersionSet_and_re_nonneg_iff {s κ : ℝ} (hκ : 0 < κ) {ζ : ℂ} :
    ζ ∈ dispersionSet s κ ∧ 0 ≤ ζ.re ↔ ζ = 0 := by
  constructor
  · rintro ⟨⟨μ, rfl⟩ | ⟨μ, rfl⟩, hre⟩
    · rw [re_dispersionCurve1] at hre; linarith
    · rw [re_dispersionCurve2] at hre
      have hμ : μ = 0 := sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg μ))
      simp [dispersionCurve2, hμ]
  · rintro rfl; exact ⟨.inr ⟨0, by simp [dispersionCurve2]⟩, by simp⟩

/-- Algebraic-multiplicity unstable eigenvalue count (Morse index $i_-(\zeta)$) of $A^-(\zeta)$. -/
noncomputable def morseIndexMinus (s κ : ℝ) (ζ : ℂ) : ℕ :=
  ([spatialEigMinus1 s ζ, spatialEigMinus2 s κ ζ, spatialEigMinus3 s κ ζ].filter
    (fun z ↦ @decide (0 < z.re) (Classical.propDecidable _))).length

/-- Algebraic-multiplicity unstable eigenvalue count (Morse index $i_+(\zeta)$) of $A^+(\zeta)$. -/
noncomputable def morseIndexPlus (s κ : ℝ) (ζ : ℂ) : ℕ :=
  ([spatialEigPlus1 s ζ, spatialEigPlus2 s κ ζ, spatialEigPlus3 s κ ζ].filter
    (fun z ↦ @decide (0 < z.re) (Classical.propDecidable _))).length

/-- Algebraic-multiplicity centre-subspace count ($\mathrm{Re}(\mu) = 0$) of $A^-(\zeta)$. -/
noncomputable def centerDimMinus (s κ : ℝ) (ζ : ℂ) : ℕ :=
  ([spatialEigMinus1 s ζ, spatialEigMinus2 s κ ζ, spatialEigMinus3 s κ ζ].filter
    (fun z ↦ @decide (z.re = 0) (Classical.propDecidable _))).length

/-- Algebraic-multiplicity centre-subspace count ($\mathrm{Re}(\mu) = 0$) of $A^+(\zeta)$. -/
noncomputable def centerDimPlus (s κ : ℝ) (ζ : ℂ) : ℕ :=
  ([spatialEigPlus1 s ζ, spatialEigPlus2 s κ ζ, spatialEigPlus3 s κ ζ].filter
    (fun z ↦ @decide (z.re = 0) (Classical.propDecidable _))).length

/-- Asymptotic essential spectrum defined by Morse-index jump or nontrivial centre subspace. -/
def essentialSpectrumSet (s κ : ℝ) : Set ℂ :=
  {ζ | morseIndexMinus s κ ζ ≠ morseIndexPlus s κ ζ} ∪
    {ζ | centerDimMinus s κ ζ ≠ 0 ∨ centerDimPlus s κ ζ ≠ 0}

theorem morseIndexMinus_def (s κ : ℝ) (ζ : ℂ) : morseIndexMinus s κ ζ =
    ([spatialEigMinus1 s ζ, spatialEigMinus2 s κ ζ, spatialEigMinus3 s κ ζ].filter
      (fun z ↦ @decide (0 < z.re) (Classical.propDecidable _))).length := by rfl

theorem morseIndexPlus_def (s κ : ℝ) (ζ : ℂ) : morseIndexPlus s κ ζ =
    ([spatialEigPlus1 s ζ, spatialEigPlus2 s κ ζ, spatialEigPlus3 s κ ζ].filter
      (fun z ↦ @decide (0 < z.re) (Classical.propDecidable _))).length := by rfl

private lemma decide_pos_mul {r x : ℝ} (hr : 0 < r) :
    @decide (0 < r * x) (Classical.propDecidable _) =
      @decide (0 < x) (Classical.propDecidable _) :=
  decide_eq_decide.mpr (mul_pos_iff_of_pos_left hr)
private lemma decide_eq_zero_mul {r x : ℝ} (hr : r ≠ 0) :
    @decide (r * x = 0) (Classical.propDecidable _) =
      @decide (x = 0) (Classical.propDecidable _) :=
  decide_eq_decide.mpr (mul_eq_zero_iff_left hr)
private lemma re_eq_zero_iff_exists_I_mul (z : ℂ) :
    z.re = 0 ↔ ∃ μ : ℝ, Complex.I * (μ : ℂ) = z :=
  ⟨fun hz ↦ ⟨z.im, by apply Complex.ext <;> simp [hz]⟩, fun ⟨μ, h⟩ ↦ by rw [← h]; simp⟩

/-- Whenever $s < 0$ or $1 < s$, `morseIndexMinus s κ ζ = morseIndexPlus s κ ζ` for all `ζ : ℂ`. -/
theorem morseIndexMinus_eq_morseIndexPlus {s : ℝ} (hs : s < 0 ∨ 1 < s) (κ : ℝ) (ζ : ℂ) :
    morseIndexMinus s κ ζ = morseIndexPlus s κ ζ := by
  have hs0 : s ≠ 0 := by rcases hs with h | h <;> linarith
  simp only [morseIndexMinus, morseIndexPlus, List.filter_cons, List.filter_nil,
    re_spatialEigPlus1_eq_scale hs0, re_spatialEigPlus2_eq_scale, re_spatialEigPlus3_eq_scale,
    decide_pos_mul (div_sub_one_pos hs)]; split_ifs <;> rfl

/-- Whenever $s < 0$ or $1 < s$, `centerDimMinus s κ ζ = centerDimPlus s κ ζ` for all `ζ : ℂ`. -/
theorem centerDimMinus_eq_centerDimPlus {s : ℝ} (hs : s < 0 ∨ 1 < s) (κ : ℝ) (ζ : ℂ) :
    centerDimMinus s κ ζ = centerDimPlus s κ ζ := by
  have hs0 : s ≠ 0 := by rcases hs with h | h <;> linarith
  simp only [centerDimMinus, centerDimPlus, List.filter_cons, List.filter_nil,
    re_spatialEigPlus1_eq_scale hs0, re_spatialEigPlus2_eq_scale, re_spatialEigPlus3_eq_scale,
    decide_eq_zero_mul (div_sub_one_pos hs).ne']; split_ifs <;> rfl

/-- For $s \neq 0$ and $\kappa \neq 0$, `centerDimMinus s κ ζ ≠ 0 ↔ ζ ∈ dispersionSet s κ`. -/
theorem centerDimMinus_ne_zero_iff {s κ : ℝ} (hs0 : s ≠ 0) (hκ : κ ≠ 0) (ζ : ℂ) :
    centerDimMinus s κ ζ ≠ 0 ↔ ζ ∈ dispersionSet s κ := by
  have hfilter : centerDimMinus s κ ζ ≠ 0 ↔ (spatialEigMinus1 s ζ).re = 0 ∨
      (spatialEigMinus2 s κ ζ).re = 0 ∨ (spatialEigMinus3 s κ ζ).re = 0 := by
    rw [centerDimMinus, Ne, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      decide_eq_true_eq]; tauto
  rw [hfilter, re_eq_zero_iff_exists_I_mul, re_eq_zero_iff_exists_I_mul,
    re_eq_zero_iff_exists_I_mul, ← exists_or, ← exists_or,
    ← exists_det_asymptoticMatrixMinus_sub_I_eq_zero_iff hs0 hκ ζ]
  refine exists_congr fun μ ↦ ?_
  rw [show asymptoticMatrixMinus s κ ζ - (Complex.I * (μ : ℂ)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
      -((Complex.I * (μ : ℂ)) • 1 - asymptoticMatrixMinus s κ ζ) by abel,
    Matrix.det_neg, Fintype.card_fin, charpoly_asymptoticMatrixMinus hκ, mul_eq_zero,
    or_iff_right (by norm_num : (-1 : ℂ) ^ 3 ≠ 0), mul_eq_zero, mul_eq_zero, sub_eq_zero,
    sub_eq_zero, sub_eq_zero, or_assoc]

/-- Whenever $s < 0$ or $1 < s$ and $\kappa \neq 0$, `essentialSpectrumSet` equals `dispersionSet`.
-/
theorem essentialSpectrumSet_eq_dispersionSet {s κ : ℝ} (hs : s < 0 ∨ 1 < s) (hκ : κ ≠ 0) :
    essentialSpectrumSet s κ = dispersionSet s κ := by
  have hs0 : s ≠ 0 := by rcases hs with h | h <;> linarith
  ext ζ; simp only [essentialSpectrumSet, Set.mem_union, Set.mem_ofPred_eq,
    morseIndexMinus_eq_morseIndexPlus hs κ ζ, ne_eq, not_true_eq_false, false_or,
    ← centerDimMinus_eq_centerDimPlus hs κ ζ, or_self]
  exact centerDimMinus_ne_zero_iff hs0 hκ ζ

/-- For $s < 0$, $\kappa > 0$, and $\mathrm{Re}(\zeta) > 0$, `morseIndexMinus s κ ζ = 1`. -/
theorem morseIndexMinus_eq_one_of_s1 {s κ : ℝ} (hs : s < 0) (hκ : 0 < κ) {ζ : ℂ}
    (hζ : 0 < ζ.re) : morseIndexMinus s κ ζ = 1 := by
  simp only [morseIndexMinus, List.filter_cons, List.filter_nil, decide_eq_true_eq,
    not_lt.mpr (re_spatialEigMinus1_neg_of_s1 hs hζ).le, re_spatialEigMinus2_pos_of_s1 hs hκ ζ,
    not_lt.mpr (re_spatialEigMinus3_neg_of_s1 hs hκ hζ).le, ↓reduceIte, List.length_cons,
    List.length_nil]

/-- For $s < 0$, $\kappa > 0$, and $\mathrm{Re}(\zeta) > 0$, `morseIndexPlus s κ ζ = 1`. -/
theorem morseIndexPlus_eq_one_of_s1 {s κ : ℝ} (hs : s < 0) (hκ : 0 < κ) {ζ : ℂ}
    (hζ : 0 < ζ.re) : morseIndexPlus s κ ζ = 1 := by
  rw [← morseIndexMinus_eq_morseIndexPlus (.inl hs)]; exact morseIndexMinus_eq_one_of_s1 hs hκ hζ

/-- For $1 < s$, $\kappa > 0$, and $\mathrm{Re}(\zeta) > 0$, `morseIndexPlus s κ ζ = 2`. -/
theorem morseIndexPlus_eq_two_of_s2 {s κ : ℝ} (hs : 1 < s) (hκ : 0 < κ) {ζ : ℂ}
    (hζ : 0 < ζ.re) : morseIndexPlus s κ ζ = 2 := by
  simp only [morseIndexPlus, List.filter_cons, List.filter_nil, decide_eq_true_eq,
    re_spatialEigPlus1_pos_of_s2 hs hζ, re_spatialEigPlus2_pos_of_s2 hs hκ hζ,
    not_lt.mpr (re_spatialEigPlus3_neg_of_s2 hs hκ hζ).le, ↓reduceIte, List.length_cons,
    List.length_nil]

/-- For $1 < s$, $\kappa > 0$, and $\mathrm{Re}(\zeta) > 0$, `morseIndexMinus s κ ζ = 2`. -/
theorem morseIndexMinus_eq_two_of_s2 {s κ : ℝ} (hs : 1 < s) (hκ : 0 < κ) {ζ : ℂ}
    (hζ : 0 < ζ.re) : morseIndexMinus s κ ζ = 2 :=
  (morseIndexMinus_eq_morseIndexPlus (.inr hs) κ ζ).trans (morseIndexPlus_eq_two_of_s2 hs hκ hζ)

/-! ### 5. Exact absolute spectrum, Evans domain, and S1/S2 coincidence -/

/-- Largest element of a real triple `(r₁, r₂, r₃)`. -/
def orderedTriple1 (r₁ r₂ r₃ : ℝ) : ℝ := max r₁ (max r₂ r₃)

/-- Smallest element of a real triple `(r₁, r₂, r₃)`. -/
def orderedTriple3 (r₁ r₂ r₃ : ℝ) : ℝ := min r₁ (min r₂ r₃)

/-- Middle (median) element of a real triple `(r₁, r₂, r₃)`. -/
def orderedTriple2 (r₁ r₂ r₃ : ℝ) : ℝ :=
  r₁ + r₂ + r₃ - orderedTriple1 r₁ r₂ r₃ - orderedTriple3 r₁ r₂ r₃

/-- `orderedTriple3 r₁ r₂ r₃ ≤ orderedTriple2 r₁ r₂ r₃`. -/
theorem orderedTriple3_le_orderedTriple2 (r₁ r₂ r₃ : ℝ) :
    orderedTriple3 r₁ r₂ r₃ ≤ orderedTriple2 r₁ r₂ r₃ := by
  simp only [orderedTriple2, orderedTriple1, orderedTriple3, max_def, min_def]; split_ifs <;>
    linarith

/-- `orderedTriple2 r₁ r₂ r₃ ≤ orderedTriple1 r₁ r₂ r₃`. -/
theorem orderedTriple2_le_orderedTriple1 (r₁ r₂ r₃ : ℝ) :
    orderedTriple2 r₁ r₂ r₃ ≤ orderedTriple1 r₁ r₂ r₃ := by
  simp only [orderedTriple2, orderedTriple1, orderedTriple3, max_def, min_def]; split_ifs <;>
    linarith

private lemma perm_132 {α : Type*} (a b c : α) : [a, c, b].Perm [a, b, c] :=
  List.Perm.cons a (List.Perm.swap b c [])
private lemma perm_312 {α : Type*} (a b c : α) : [c, a, b].Perm [a, b, c] :=
  (List.Perm.swap a c [b]).trans (List.Perm.cons a (List.Perm.swap b c []))
private lemma perm_231 {α : Type*} (a b c : α) : [b, c, a].Perm [a, b, c] :=
  (List.Perm.cons b (List.Perm.swap a c [])).trans (List.Perm.swap a b [c])
private lemma perm_321 {α : Type*} (a b c : α) : [c, b, a].Perm [a, b, c] :=
  (List.Perm.cons c (List.Perm.swap a b [])).trans (perm_312 a b c)

/-- `[orderedTriple1 r₁ r₂ r₃, orderedTriple2 r₁ r₂ r₃, orderedTriple3 r₁ r₂ r₃]` is a permutation
of `[r₁, r₂, r₃]`. -/
theorem orderedTriple_perm (r₁ r₂ r₃ : ℝ) :
    [orderedTriple1 r₁ r₂ r₃, orderedTriple2 r₁ r₂ r₃, orderedTriple3 r₁ r₂ r₃].Perm
      [r₁, r₂, r₃] := by
  simp only [orderedTriple2, orderedTriple1, orderedTriple3, max_def, min_def]
  split_ifs
  all_goals
    ring_nf
    first
    | linarith
    | exact List.Perm.refl _
    | exact List.Perm.swap r₁ r₂ [r₃]
    | exact perm_132 r₁ r₂ r₃
    | exact perm_231 r₁ r₂ r₃
    | exact perm_312 r₁ r₂ r₃
    | exact perm_321 r₁ r₂ r₃

/-- Coincidence of the two largest elements (`i_∞ = 1` absolute spectrum condition). -/
theorem orderedTriple1_eq_orderedTriple2_iff (r₁ r₂ r₃ : ℝ) :
    orderedTriple1 r₁ r₂ r₃ = orderedTriple2 r₁ r₂ r₃ ↔
      (r₁ = r₂ ∧ r₃ ≤ r₁) ∨ (r₁ = r₃ ∧ r₂ ≤ r₁) ∨ (r₂ = r₃ ∧ r₁ ≤ r₂) := by
  simp only [orderedTriple2, orderedTriple1, orderedTriple3, max_def, min_def]
  split_ifs <;> constructor
  all_goals
    first
    | (rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith)
    | (intro h; first
        | exact .inl ⟨by linarith, by linarith⟩
        | exact .inr (.inl ⟨by linarith, by linarith⟩)
        | exact .inr (.inr ⟨by linarith, by linarith⟩))

/-- Coincidence of the two smallest elements (`i_∞ = 2` absolute spectrum condition). -/
theorem orderedTriple2_eq_orderedTriple3_iff (r₁ r₂ r₃ : ℝ) :
    orderedTriple2 r₁ r₂ r₃ = orderedTriple3 r₁ r₂ r₃ ↔
      (r₁ = r₂ ∧ r₁ ≤ r₃) ∨ (r₁ = r₃ ∧ r₁ ≤ r₂) ∨ (r₂ = r₃ ∧ r₂ ≤ r₁) := by
  simp only [orderedTriple2, orderedTriple1, orderedTriple3, max_def, min_def]
  split_ifs <;> constructor
  all_goals
    first
    | (rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith)
    | (intro h; first
        | exact .inl ⟨by linarith, by linarith⟩
        | exact .inr (.inl ⟨by linarith, by linarith⟩)
        | exact .inr (.inr ⟨by linarith, by linarith⟩))

private lemma orderedTriple1_eq_orderedTriple2_mul_pos {c : ℝ} (hc : 0 < c) (r₁ r₂ r₃ : ℝ) :
    orderedTriple1 (c * r₁) (c * r₂) (c * r₃) = orderedTriple2 (c * r₁) (c * r₂) (c * r₃) ↔
      orderedTriple1 r₁ r₂ r₃ = orderedTriple2 r₁ r₂ r₃ := by
  simp only [orderedTriple1_eq_orderedTriple2_iff, mul_eq_mul_left_iff, hc.ne', or_false,
    mul_le_mul_iff_right₀ hc]

private lemma orderedTriple2_eq_orderedTriple3_mul_pos {c : ℝ} (hc : 0 < c) (r₁ r₂ r₃ : ℝ) :
    orderedTriple2 (c * r₁) (c * r₂) (c * r₃) = orderedTriple3 (c * r₁) (c * r₂) (c * r₃) ↔
      orderedTriple2 r₁ r₂ r₃ = orderedTriple3 r₁ r₂ r₃ := by
  simp only [orderedTriple2_eq_orderedTriple3_iff, mul_eq_mul_left_iff, hc.ne', or_false,
    mul_le_mul_iff_right₀ hc]

/-- Left absolute spectrum $\Sigma_{\mathrm{abs}}^-$ of the S1 wave ($i_\infty = 1$). -/
def absoluteSpectrumMinusS1 (s κ : ℝ) : Set ℂ :=
  {ζ | orderedTriple1 (spatialEigMinus1 s ζ).re (spatialEigMinus2 s κ ζ).re
      (spatialEigMinus3 s κ ζ).re =
    orderedTriple2 (spatialEigMinus1 s ζ).re (spatialEigMinus2 s κ ζ).re
      (spatialEigMinus3 s κ ζ).re}

/-- Right absolute spectrum $\Sigma_{\mathrm{abs}}^+$ of the S1 wave ($i_\infty = 1$). -/
def absoluteSpectrumPlusS1 (s κ : ℝ) : Set ℂ :=
  {ζ | orderedTriple1 (spatialEigPlus1 s ζ).re (spatialEigPlus2 s κ ζ).re
      (spatialEigPlus3 s κ ζ).re =
    orderedTriple2 (spatialEigPlus1 s ζ).re (spatialEigPlus2 s κ ζ).re
      (spatialEigPlus3 s κ ζ).re}

/-- Full absolute spectrum $\Sigma_{\mathrm{abs}} = \Sigma_{\mathrm{abs}}^+ \cup
\Sigma_{\mathrm{abs}}^-$ of the S1 wave. -/
def absoluteSpectrumS1 (s κ : ℝ) : Set ℂ :=
  absoluteSpectrumPlusS1 s κ ∪ absoluteSpectrumMinusS1 s κ

/-- Left absolute spectrum $\Sigma_{\mathrm{abs}}^-$ of the S2 wave ($i_\infty = 2$). -/
def absoluteSpectrumMinusS2 (s κ : ℝ) : Set ℂ :=
  {ζ | orderedTriple2 (spatialEigPlus1 s ζ).re (spatialEigPlus2 s κ ζ).re
      (spatialEigPlus3 s κ ζ).re =
    orderedTriple3 (spatialEigPlus1 s ζ).re (spatialEigPlus2 s κ ζ).re
      (spatialEigPlus3 s κ ζ).re}

/-- Right absolute spectrum $\Sigma_{\mathrm{abs}}^+$ of the S2 wave ($i_\infty = 2$). -/
def absoluteSpectrumPlusS2 (s κ : ℝ) : Set ℂ :=
  {ζ | orderedTriple2 (spatialEigMinus1 s ζ).re (spatialEigMinus2 s κ ζ).re
      (spatialEigMinus3 s κ ζ).re =
    orderedTriple3 (spatialEigMinus1 s ζ).re (spatialEigMinus2 s κ ζ).re
      (spatialEigMinus3 s κ ζ).re}

/-- Full absolute spectrum $\Sigma_{\mathrm{abs}}$ of the S2 wave. -/
def absoluteSpectrumS2 (s κ : ℝ) : Set ℂ :=
  absoluteSpectrumPlusS2 s κ ∪ absoluteSpectrumMinusS2 s κ

/-- Boundary function $S(x) = \frac{(s^2 + 2 \kappa (1 + x))
\sqrt{s^2 + \kappa (1 + x)^2}}{s^2 \sqrt{\kappa}}$. -/
noncomputable def absBoundaryFun (s κ x : ℝ) : ℝ :=
  (s ^ 2 + 2 * κ * (1 + x)) * Real.sqrt (s ^ 2 + κ * (1 + x) ^ 2) / (s ^ 2 * Real.sqrt κ)

theorem absBoundaryFun_def (s κ x : ℝ) :
    absBoundaryFun s κ x = (s ^ 2 + 2 * κ * (1 + x)) * Real.sqrt (s ^ 2 + κ * (1 + x) ^ 2) /
      (s ^ 2 * Real.sqrt κ) := by rfl

/-- Region $\Omega_1 \subseteq \mathbb{C}$ where $\mathrm{Re}(\mu_1^-) \le \mathrm{Re}(\mu_3^-)$. -/
def omega1Set (s κ : ℝ) : Set ℂ :=
  {ζ | -(s ^ 2 + 2 * κ) / (2 * κ) ≤ ζ.re ∧
    ζ.im ∈ Set.Icc (-absBoundaryFun s κ ζ.re) (absBoundaryFun s κ ζ.re)}

@[simp, grind =] theorem mem_omega1Set_iff {s κ : ℝ} {ζ : ℂ} :
    ζ ∈ omega1Set s κ ↔ -(s ^ 2 + 2 * κ) / (2 * κ) ≤ ζ.re ∧
      ζ.im ∈ Set.Icc (-absBoundaryFun s κ ζ.re) (absBoundaryFun s κ ζ.re) := by rfl

private lemma omegaBound_lt_branchPoint {s κ : ℝ} (hκ : 0 < κ) :
    -(s ^ 2 + 2 * κ) / (2 * κ) < -s ^ 2 / (4 * κ) := by
  rw [div_lt_div_iff₀ (by positivity : 0 < 2 * κ) (by positivity : 0 < 4 * κ)]; nlinarith
private lemma sq_absBoundaryFun {s κ : ℝ} (hs : s ≠ 0) (hκ : 0 < κ) (x : ℝ) :
    absBoundaryFun s κ x ^ 2 =
      (s ^ 2 + 2 * κ * (1 + x)) ^ 2 * (s ^ 2 + κ * (1 + x) ^ 2) / (s ^ 4 * κ) := by
  rw [absBoundaryFun, div_pow, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity : 0 ≤ s ^ 2 + κ * (1 + x) ^ 2), Real.sq_sqrt hκ.le]
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs; have hκ0 : κ ≠ 0 := hκ.ne'; field_simp [hs2, hκ0]
private lemma absBoundaryFun_nonneg {s κ x : ℝ} (hκ : 0 < κ)
    (hx : -(s ^ 2 + 2 * κ) / (2 * κ) ≤ x) : 0 ≤ absBoundaryFun s κ x := by
  rw [absBoundaryFun]; rw [div_le_iff₀ (by positivity : 0 < 2 * κ)] at hx
  exact div_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (by positivity)
private lemma disc_im_sq_bound_eq {s κ : ℝ} (hs : s ≠ 0) (hκ : 0 < κ) (x : ℝ) :
    4 * ((s ^ 2 + 2 * κ * (1 + x)) / s) ^ 2 *
        (((s ^ 2 + 2 * κ * (1 + x)) / s) ^ 2 - (s ^ 2 + 4 * κ * x)) =
      16 * κ ^ 2 * absBoundaryFun s κ x ^ 2 := by
  rw [sq_absBoundaryFun hs hκ]; have hκ0 : κ ≠ 0 := hκ.ne'; field_simp [hs, hκ0]; ring
private lemma disc_re_le_threshold_sq {s κ : ℝ} (hs : s ≠ 0) (hκ : 0 < κ) (x : ℝ) :
    s ^ 2 + 4 * κ * x ≤ ((s ^ 2 + 2 * κ * (1 + x)) / s) ^ 2 := by
  have hdiff : ((s ^ 2 + 2 * κ * (1 + x)) / s) ^ 2 - (s ^ 2 + 4 * κ * x) =
      4 * κ * (s ^ 2 + κ * (1 + x) ^ 2) / s ^ 2 := by field_simp [hs]; ring
  linarith [show 0 ≤ 4 * κ * (s ^ 2 + κ * (1 + x) ^ 2) / s ^ 2 by positivity]

/-- For $s < 0$ and $\kappa > 0$, $\mathrm{Re}(\mu_1^-(\zeta)) \le \mathrm{Re}(\mu_3^-(\zeta))$
holds if and only if $\zeta \in \Omega_1$. -/
theorem re_spatialEigMinus1_le_re_spatialEigMinus3_iff {s κ : ℝ} (hs : s < 0) (hκ : 0 < κ)
    (ζ : ℂ) : (spatialEigMinus1 s ζ).re ≤ (spatialEigMinus3 s κ ζ).re ↔ ζ ∈ omega1Set s κ := by
  rw [re_spatialEigMinus1, re_spatialEigMinus3, mem_omega1Set_iff]
  set c : ℝ := -(s ^ 2 + 2 * κ * (1 + ζ.re)) / s
  have hle_c : (ζ.re + 1) / s ≤ (-s - (principalSqrt (spectralDisc s κ ζ)).re) / (2 * κ) ↔
      (principalSqrt (spectralDisc s κ ζ)).re ≤ c := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * κ),
      show (ζ.re + 1) / s * (2 * κ) = -s - c by simp only [c]; field_simp [hs.ne]; ring]
    constructor <;> intro h <;> linarith
  have hc_sq : c ^ 2 = ((s ^ 2 + 2 * κ * (1 + ζ.re)) / s) ^ 2 := by simp only [c]; ring
  have hc0_iff : 0 ≤ c ↔ -(s ^ 2 + 2 * κ) / (2 * κ) ≤ ζ.re := by
    rw [show c = (s ^ 2 + 2 * κ * (1 + ζ.re)) / (-s) by simp only [c]; ring,
      div_nonneg_iff, div_le_iff₀ (by positivity : 0 < 2 * κ)]
    exact ⟨fun h ↦ by rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith,
      fun h ↦ .inl ⟨by linarith, by linarith⟩⟩
  rw [hle_c, principalSqrt_re_le_iff, spectralDisc_re, spectralDisc_im, hc0_iff, hc_sq,
    and_iff_right_of_imp (fun _ ↦ disc_re_le_threshold_sq hs.ne hκ ζ.re),
    disc_im_sq_bound_eq hs.ne hκ ζ.re]
  refine and_congr_right fun hx ↦ ?_
  rw [show (4 * κ * ζ.im) ^ 2 = 16 * κ ^ 2 * ζ.im ^ 2 by ring,
    mul_le_mul_iff_right₀ (by positivity : 0 < 16 * κ ^ 2), Set.mem_Icc, ← abs_le, sq_le_sq,
    abs_of_nonneg (absBoundaryFun_nonneg hκ hx)]

private lemma re_spatialEigMinus1_eq_re_spatialEigMinus2_iff {s κ : ℝ} (hs : s < 0) (hκ : 0 < κ)
    (ζ : ℂ) : (spatialEigMinus1 s ζ).re = (spatialEigMinus2 s κ ζ).re ↔
      ζ.re ≤ -(s ^ 2 + 2 * κ) / (2 * κ) ∧
        (ζ.im = absBoundaryFun s κ ζ.re ∨ ζ.im = -absBoundaryFun s κ ζ.re) := by
  rw [re_spatialEigMinus1, re_spatialEigMinus2]
  set c' : ℝ := (s ^ 2 + 2 * κ * (1 + ζ.re)) / s
  have heq_c : (ζ.re + 1) / s = (-s + (principalSqrt (spectralDisc s κ ζ)).re) / (2 * κ) ↔
      (principalSqrt (spectralDisc s κ ζ)).re = c' := by
    rw [eq_div_iff (by positivity : (2 * κ : ℝ) ≠ 0),
      show (ζ.re + 1) / s * (2 * κ) = -s + c' by simp only [c']; field_simp [hs.ne]; ring]
    constructor <;> intro h <;> linarith
  have hc0_iff : 0 ≤ c' ↔ ζ.re ≤ -(s ^ 2 + 2 * κ) / (2 * κ) := by
    simp only [c']; rw [div_nonneg_iff, le_div_iff₀ (by positivity : 0 < 2 * κ)]
    exact ⟨fun h ↦ by rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith,
      fun h ↦ .inr ⟨by linarith, hs.le⟩⟩
  rw [heq_c, principalSqrt_re_eq_iff, spectralDisc_re, spectralDisc_im, hc0_iff,
    and_iff_right_of_imp (fun _ ↦ disc_re_le_threshold_sq hs.ne hκ ζ.re),
    disc_im_sq_bound_eq hs.ne hκ ζ.re]
  refine and_congr_right fun _ ↦ ?_
  rw [show (4 * κ * ζ.im) ^ 2 = 16 * κ ^ 2 * ζ.im ^ 2 by ring, mul_eq_mul_left_iff,
    or_iff_left (by positivity : (16 * κ ^ 2 : ℝ) ≠ 0), sq_eq_sq_iff_eq_or_eq_neg]
private lemma re_spatialEigMinus2_eq_re_spatialEigMinus3_iff {s κ : ℝ} (hκ : 0 < κ) (ζ : ℂ) :
    (spatialEigMinus2 s κ ζ).re = (spatialEigMinus3 s κ ζ).re ↔
      ζ.re ≤ -s ^ 2 / (4 * κ) ∧ ζ.im = 0 := by
  have h2κ : (2 * κ : ℝ) ≠ 0 := by positivity
  have hu_iff : (-s + (principalSqrt (spectralDisc s κ ζ)).re) / (2 * κ) =
      (-s - (principalSqrt (spectralDisc s κ ζ)).re) / (2 * κ) ↔
      (principalSqrt (spectralDisc s κ ζ)).re = 0 := by
    rw [div_eq_div_iff h2κ h2κ]; constructor <;> intro h <;> nlinarith
  rw [re_spatialEigMinus2, re_spatialEigMinus3, hu_iff, principalSqrt_re_eq_zero_iff,
    spectralDisc_re, spectralDisc_im, le_div_iff₀ (by positivity : 0 < 4 * κ)]
  exact ⟨fun ⟨hre, him⟩ ↦ ⟨by linarith, by nlinarith⟩,
    fun ⟨hre, him⟩ ↦ ⟨by linarith, by simp [him]⟩⟩

/-- Exact closed-form description of the S1 absolute spectrum $\Sigma_{\mathrm{abs}}^-$. -/
theorem absoluteSpectrumMinusS1_eq_formula {s κ : ℝ} (hs : s < 0) (hκ : 0 < κ) :
    absoluteSpectrumMinusS1 s κ =
      {ζ : ℂ | ζ.im = 0 ∧ ζ.re ∈ Set.Icc (-(s ^ 2 + 2 * κ) / (2 * κ)) (-s ^ 2 / (4 * κ))} ∪
        {ζ : ℂ | ζ.re < -(s ^ 2 + 2 * κ) / (2 * κ) ∧
          (ζ.im = absBoundaryFun s κ ζ.re ∨ ζ.im = -absBoundaryFun s κ ζ.re)} := by
  ext ζ
  have hr32 := re_spatialEigMinus3_le_re_spatialEigMinus2 hκ s ζ
  have hord : ζ ∈ absoluteSpectrumMinusS1 s κ ↔
      (spatialEigMinus1 s ζ).re = (spatialEigMinus2 s κ ζ).re ∨
        ((spatialEigMinus2 s κ ζ).re = (spatialEigMinus3 s κ ζ).re ∧
          (spatialEigMinus1 s ζ).re ≤ (spatialEigMinus3 s κ ζ).re) := by
    rw [absoluteSpectrumMinusS1, Set.mem_ofPred_eq, orderedTriple1_eq_orderedTriple2_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with ⟨h1, _⟩ | ⟨_, _⟩ | ⟨h1, _⟩
      · exact .inl h1
      · exact .inl (by linarith)
      · exact .inr ⟨h1, by linarith⟩
    · rcases h with h1 | ⟨h1, _⟩ <;> [exact .inl ⟨h1, by linarith⟩;
        exact .inr (.inr ⟨h1, by linarith⟩)]
  rw [hord, re_spatialEigMinus1_eq_re_spatialEigMinus2_iff hs hκ ζ,
    re_spatialEigMinus2_eq_re_spatialEigMinus3_iff hκ ζ,
    re_spatialEigMinus1_le_re_spatialEigMinus3_iff hs hκ ζ, mem_omega1Set_iff]
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Icc]
  have hgap := omegaBound_lt_branchPoint (s := s) hκ
  constructor
  · rintro (⟨hle, him⟩ | ⟨⟨hub, him0⟩, hlb, _⟩)
    · rcases eq_or_lt_of_le hle with heq | hlt
      · left
        have hS0 : absBoundaryFun s κ ζ.re = 0 := by
          rw [absBoundaryFun, heq, show s ^ 2 + 2 * κ * (1 + -(s ^ 2 + 2 * κ) / (2 * κ)) = 0 by
            field_simp [hκ.ne']; ring, zero_mul, zero_div]
        rw [hS0, neg_zero, or_self] at him; exact ⟨him, heq.ge, by linarith⟩
      · exact .inr ⟨hlt, him⟩
    · exact .inl ⟨him0, hlb, hub⟩
  · rintro (⟨him0, hlb, hub⟩ | ⟨hlt, him⟩)
    · have hS_nonneg := absBoundaryFun_nonneg hκ hlb
      exact .inr ⟨⟨hub, him0⟩, hlb, by linarith, by linarith⟩
    · exact .inl ⟨hlt.le, him⟩

/-- For $s < 0$, $\Sigma_{\mathrm{abs}}^+ = \Sigma_{\mathrm{abs}}^-$ for the S1 wave. -/
theorem absoluteSpectrumPlusS1_eq_minus {s : ℝ} (hs : s < 0) (κ : ℝ) :
    absoluteSpectrumPlusS1 s κ = absoluteSpectrumMinusS1 s κ := by
  have hr : 0 < s / (s - 1) := div_sub_one_pos (.inl hs)
  ext ζ
  simp only [absoluteSpectrumPlusS1, absoluteSpectrumMinusS1, Set.mem_ofPred_eq,
    re_spatialEigPlus1_eq_scale hs.ne, re_spatialEigPlus2_eq_scale, re_spatialEigPlus3_eq_scale,
    orderedTriple1_eq_orderedTriple2_mul_pos hr]

/-- For $s < 0$, the full S1 absolute spectrum equals $\Sigma_{\mathrm{abs}}^-$. -/
theorem absoluteSpectrumS1_eq_minus {s : ℝ} (hs : s < 0) (κ : ℝ) :
    absoluteSpectrumS1 s κ = absoluteSpectrumMinusS1 s κ := by
  rw [absoluteSpectrumS1, absoluteSpectrumPlusS1_eq_minus hs, Set.union_self]

/-- Every point of `absoluteSpectrumS1 s κ` ($s < 0, \kappa > 0$) satisfies
$\mathrm{Re}(\zeta) \le -s^2 / (4 \kappa)$. -/
theorem re_le_branchPoint_of_mem_absoluteSpectrumS1 {s κ : ℝ} (hs : s < 0) (hκ : 0 < κ) {ζ : ℂ}
    (hζ : ζ ∈ absoluteSpectrumS1 s κ) : ζ.re ≤ -s ^ 2 / (4 * κ) := by
  rw [absoluteSpectrumS1_eq_minus hs, absoluteSpectrumMinusS1_eq_formula hs hκ] at hζ
  rcases hζ with ⟨_, _, hub⟩ | ⟨hlt, _⟩
  · exact hub
  · linarith [omegaBound_lt_branchPoint (s := s) hκ]

/-- The spectral branch point $-s^2 / (4 \kappa)$ is strictly negative for $s \neq 0, \kappa > 0$.
-/
theorem branchPoint_neg {s κ : ℝ} (hs : s ≠ 0) (hκ : 0 < κ) : -s ^ 2 / (4 * κ) < 0 :=
  div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_ne_zero hs]) (by positivity)

/-- Absolute stability of S1: for $s < 0, \kappa > 0$, every $\zeta \in \Sigma_{\mathrm{abs}}$
satisfies $\mathrm{Re}(\zeta) < 0$. -/
theorem re_neg_of_mem_absoluteSpectrumS1 {s κ : ℝ} (hs : s < 0) (hκ : 0 < κ) {ζ : ℂ}
    (hζ : ζ ∈ absoluteSpectrumS1 s κ) : ζ.re < 0 :=
  (re_le_branchPoint_of_mem_absoluteSpectrumS1 hs hκ hζ).trans_lt (branchPoint_neg hs.ne hκ)

/-- Analytic continuation domain of the S1 Evans function strictly right of $\Sigma_{\mathrm{abs}}$.
-/
def evansDomain (s κ : ℝ) : Set ℂ :=
  {ζ | max (spatialEigMinus1 s ζ).re (spatialEigMinus3 s κ ζ).re < (spatialEigMinus2 s κ ζ).re}

@[simp, grind =] theorem mem_evansDomain_iff {s κ : ℝ} {ζ : ℂ} :
    ζ ∈ evansDomain s κ ↔
      max (spatialEigMinus1 s ζ).re (spatialEigMinus3 s κ ζ).re <
        (spatialEigMinus2 s κ ζ).re := by rfl

/-- For $s < 0$ and $\kappa > 0$, $\zeta = 0$ lies inside `evansDomain s κ`. -/
theorem zero_mem_evansDomain {s κ : ℝ} (hs : s < 0) (hκ : 0 < κ) :
    (0 : ℂ) ∈ evansDomain s κ := by
  rw [mem_evansDomain_iff, max_lt_iff]
  have hsqrt : (principalSqrt (spectralDisc s κ 0)).re = -s := by
    rw [principalSqrt_spectralDisc_zero, Complex.ofReal_re, abs_of_neg hs]
  have h2 : 0 < (-s + -s) / (2 * κ) := div_pos (by linarith) (by positivity)
  refine ⟨?_, by rw [re_spatialEigMinus3, re_spatialEigMinus2, hsqrt]; simpa using h2⟩
  rw [re_spatialEigMinus1, re_spatialEigMinus2, hsqrt]
  simp only [Complex.zero_re, zero_add]; linarith [div_neg_of_pos_of_neg zero_lt_one hs]

/-- The open half-plane $\mathrm{Re}(\zeta) > -s^2 / (4 \kappa)$ is contained in `evansDomain s κ`
($s < 0, \kappa > 0$). -/
theorem halfPlane_subset_evansDomain {s κ : ℝ} (hs : s < 0) (hκ : 0 < κ) :
    {ζ : ℂ | -s ^ 2 / (4 * κ) < ζ.re} ⊆ evansDomain s κ := by
  intro ζ hζ
  rw [Set.mem_ofPred_eq] at hζ
  rw [mem_evansDomain_iff, max_lt_iff]
  have hslit : spectralDisc s κ ζ ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left; rw [spectralDisc_re]
    rw [div_lt_iff₀ (by positivity : 0 < 4 * κ)] at hζ; linarith
  have hu_pos := principalSqrt_re_pos_iff.mpr hslit
  refine ⟨?_, ?_⟩
  · rw [re_spatialEigMinus1, re_spatialEigMinus2]
    have hgap : -(s ^ 2 + 2 * κ) / (2 * κ) < ζ.re :=
      (omegaBound_lt_branchPoint (s := s) hκ).trans hζ
    rw [div_lt_iff₀ (by positivity : 0 < 2 * κ)] at hgap
    have hmid : (ζ.re + 1) / s < -s / (2 * κ) := by
      rw [div_lt_iff_of_neg hs, show -s / (2 * κ) * s = -s ^ 2 / (2 * κ) by ring,
        div_lt_iff₀ (by positivity : 0 < 2 * κ)]
      linarith
    exact hmid.trans (div_lt_div_of_pos_right (by linarith) (by positivity))
  · rw [re_spatialEigMinus3, re_spatialEigMinus2]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- `evansDomain s κ` is an open subset of `ℂ`. -/
theorem isOpen_evansDomain (s κ : ℝ) : IsOpen (evansDomain s κ) := by
  have h1 : Continuous (fun ζ : ℂ ↦ (spatialEigMinus1 s ζ).re) := by
    simp only [re_spatialEigMinus1]; fun_prop
  have hsqrt : Continuous (fun ζ : ℂ ↦ (principalSqrt (spectralDisc s κ ζ)).re) :=
    continuous_principalSqrt_re.comp (by unfold spectralDisc; fun_prop)
  have h2 : Continuous (fun ζ : ℂ ↦ (spatialEigMinus2 s κ ζ).re) := by
    simp only [re_spatialEigMinus2]; fun_prop
  have h3 : Continuous (fun ζ : ℂ ↦ (spatialEigMinus3 s κ ζ).re) := by
    simp only [re_spatialEigMinus3]; fun_prop
  exact isOpen_lt (h1.max h3) h2

/-- For $\kappa > 0$, every $\zeta \in \mathrm{evansDomain}\ s\ \kappa$ satisfies
`spectralDisc s κ ζ ∈ Complex.slitPlane`. -/
theorem spectralDisc_mem_slitPlane_of_mem_evansDomain {s κ : ℝ} (hκ : 0 < κ) {ζ : ℂ}
    (hζ : ζ ∈ evansDomain s κ) : spectralDisc s κ ζ ∈ Complex.slitPlane := by
  rw [mem_evansDomain_iff, max_lt_iff, re_spatialEigMinus3, re_spatialEigMinus2] at hζ
  have hlt := (div_lt_div_iff_of_pos_right (by positivity : 0 < 2 * κ)).mp hζ.2
  exact principalSqrt_re_pos_iff.mp (by linarith)

/-- `evansDomain s κ` and `absoluteSpectrumS1 s κ` are disjoint ($s < 0$). -/
theorem disjoint_evansDomain_absoluteSpectrumS1 {s : ℝ} (hs : s < 0) (κ : ℝ) :
    Disjoint (evansDomain s κ) (absoluteSpectrumS1 s κ) := by
  rw [absoluteSpectrumS1_eq_minus hs, Set.disjoint_left]; intro ζ hdom habs
  rw [mem_evansDomain_iff, max_lt_iff] at hdom
  rw [absoluteSpectrumMinusS1, Set.mem_ofPred_eq, orderedTriple1_eq_orderedTriple2_iff] at habs
  rcases habs with ⟨h12, _⟩ | ⟨h13, h21⟩ | ⟨h23, _⟩ <;> linarith [hdom.1, hdom.2]

/-- `spatialEigMinus2 s κ` is holomorphic on `evansDomain s κ` when $\kappa > 0$. -/
theorem differentiableOn_spatialEigMinus2_evansDomain {s κ : ℝ} (hκ : 0 < κ) :
    DifferentiableOn ℂ (spatialEigMinus2 s κ) (evansDomain s κ) := by
  intro ζ hζ; apply DifferentiableAt.differentiableWithinAt; unfold spatialEigMinus2
  exact ((differentiableAt_const _).add ((differentiableAt_principalSqrt
    (spectralDisc_mem_slitPlane_of_mem_evansDomain hκ hζ)).comp ζ
    (differentiableAt_spectralDisc s κ ζ))).div_const _

/-- `spatialEigPlus3 s κ` is holomorphic on `evansDomain s κ` when $\kappa > 0$. -/
theorem differentiableOn_spatialEigPlus3_evansDomain {s κ : ℝ} (hκ : 0 < κ) :
    DifferentiableOn ℂ (spatialEigPlus3 s κ) (evansDomain s κ) := by
  intro ζ hζ; apply DifferentiableAt.differentiableWithinAt; unfold spatialEigPlus3
  exact ((differentiableAt_const _).add ((differentiableAt_const _).mul
    ((differentiableAt_principalSqrt (spectralDisc_mem_slitPlane_of_mem_evansDomain hκ hζ)).comp ζ
      (differentiableAt_spectralDisc s κ ζ)))).div_const _

/-- Negating the wave speed maps `absoluteSpectrumPlusS2 (-s) κ` onto `absoluteSpectrumMinusS1 s κ`.
-/
theorem absoluteSpectrumPlusS2_neg_eq_minusS1 (s κ : ℝ) :
    absoluteSpectrumPlusS2 (-s) κ = absoluteSpectrumMinusS1 s κ := by
  ext ζ
  simp only [absoluteSpectrumPlusS2, absoluteSpectrumMinusS1, Set.mem_ofPred_eq,
    spatialEigMinus1_neg, spatialEigMinus2_neg, spatialEigMinus3_neg, Complex.neg_re,
    orderedTriple2_eq_orderedTriple3_iff, orderedTriple1_eq_orderedTriple2_iff, neg_inj,
    neg_le_neg_iff]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    first
    | exact .inl ⟨by linarith, by linarith⟩
    | exact .inr (.inl ⟨by linarith, by linarith⟩)
    | exact .inr (.inr ⟨by linarith, by linarith⟩)

/-- For $1 < s$, `absoluteSpectrumMinusS2 s κ = absoluteSpectrumPlusS2 s κ`. -/
theorem absoluteSpectrumMinusS2_eq_plusS2 {s : ℝ} (hs : 1 < s) (κ : ℝ) :
    absoluteSpectrumMinusS2 s κ = absoluteSpectrumPlusS2 s κ := by
  have hr : 0 < s / (s - 1) := div_sub_one_pos (.inr hs)
  ext ζ
  simp only [absoluteSpectrumMinusS2, absoluteSpectrumPlusS2, Set.mem_ofPred_eq,
    re_spatialEigPlus1_eq_scale (by linarith : s ≠ 0), re_spatialEigPlus2_eq_scale,
    re_spatialEigPlus3_eq_scale, orderedTriple2_eq_orderedTriple3_mul_pos hr]

/-- Exact S1/S2 absolute spectrum coincidence in the physical S2 regime ($s_1 < -1$,
$s_2 = -s_1 > 1$). -/
theorem absoluteSpectrumS2_eq_absoluteSpectrumS1 {s₁ s₂ : ℝ} (hs₁ : s₁ < -1) (hs₂ : s₂ = -s₁)
    (κ : ℝ) :
    absoluteSpectrumS2 s₂ κ = absoluteSpectrumS1 s₁ κ := by
  rw [absoluteSpectrumS2, absoluteSpectrumMinusS2_eq_plusS2 (by linarith : 1 < s₂),
    Set.union_self, hs₂, absoluteSpectrumPlusS2_neg_eq_minusS1,
    absoluteSpectrumS1_eq_minus (by linarith : s₁ < 0)]

/-! ### 6. Exponentially weighted dispersion, ideal weights, and boundary sharpness -/

/-- Weighted dispersion set of $A^-(s, \kappa, \zeta)$ at spatial exponential rate $\eta$. -/
def weightedDispersionMinus (s κ η : ℝ) : Set ℂ :=
  {ζ | ∃ ν : ℝ, Matrix.det (asymptoticMatrixMinus s κ ζ -
    ((η : ℂ) + Complex.I * (ν : ℂ)) • 1) = 0}

/-- Weighted dispersion set of $A^+(s, \kappa, \zeta)$ at spatial exponential rate $\eta$. -/
def weightedDispersionPlus (s κ η : ℝ) : Set ℂ :=
  {ζ | ∃ ν : ℝ, Matrix.det (asymptoticMatrixPlus s κ ζ -
    ((η : ℂ) + Complex.I * (ν : ℂ)) • 1) = 0}

@[simp, grind =] theorem mem_weightedDispersionMinus_iff {s κ η : ℝ} {ζ : ℂ} :
    ζ ∈ weightedDispersionMinus s κ η ↔
      ∃ ν : ℝ, Matrix.det (asymptoticMatrixMinus s κ ζ -
        ((η : ℂ) + Complex.I * (ν : ℂ)) • 1) = 0 := by rfl

@[simp, grind =] theorem mem_weightedDispersionPlus_iff {s κ η : ℝ} {ζ : ℂ} :
    ζ ∈ weightedDispersionPlus s κ η ↔
      ∃ ν : ℝ, Matrix.det (asymptoticMatrixPlus s κ ζ -
        ((η : ℂ) + Complex.I * (ν : ℂ)) • 1) = 0 := by rfl

/-- Ideal spatial weight $\eta^*_- = -s / (2 \kappa)$ for $A^-(\zeta)$ ($s < 0, \kappa > 0$). -/
noncomputable def idealWeightMinus (s κ : ℝ) : ℝ := -s / (2 * κ)

/-- Ideal spatial weight $\eta^*_+ = s^2 / (2 \kappa (1 - s))$ for $A^+(\zeta)$
($s < 0, \kappa > 0$). -/
noncomputable def idealWeightPlus (s κ : ℝ) : ℝ := s ^ 2 / (2 * κ * (1 - s))

theorem idealWeightMinus_def (s κ : ℝ) : idealWeightMinus s κ = -s / (2 * κ) := by rfl

theorem idealWeightPlus_def (s κ : ℝ) : idealWeightPlus s κ = s ^ 2 / (2 * κ * (1 - s)) := by rfl

/-- Two-branch parameterization of `weightedDispersionMinus s κ η` for $s \neq 0, \kappa \neq 0$. -/
theorem mem_weightedDispersionMinus_iff_curves {s κ : ℝ} (hs0 : s ≠ 0) (hκ : κ ≠ 0) (η : ℝ)
    (ζ : ℂ) :
    ζ ∈ weightedDispersionMinus s κ η ↔
      (∃ ν : ℝ, ζ = -1 + (s : ℂ) * ((η : ℂ) + Complex.I * (ν : ℂ))) ∨
        (∃ ν : ℝ, ζ = ((η : ℂ) + Complex.I * (ν : ℂ)) *
          ((s : ℂ) + (κ : ℂ) * ((η : ℂ) + Complex.I * (ν : ℂ)))) := by
  have hs0c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  rw [mem_weightedDispersionMinus_iff, ← exists_or]
  refine exists_congr fun ν ↦ ?_
  rw [det_asymptoticMatrixMinus_sub_smul hκ, mul_eq_zero]
  refine or_congr ?_ ?_
  · rw [sub_eq_zero, div_eq_iff hs0c]; constructor <;> intro h <;> linear_combination h
  · rw [div_eq_zero_iff, or_iff_left hκc, sub_eq_zero, eq_comm]

/-- Rescaling law relating `weightedDispersionPlus` and `weightedDispersionMinus`. -/
theorem weightedDispersionPlus_eq_minus {s : ℝ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (κ η : ℝ) :
    weightedDispersionPlus s κ η = weightedDispersionMinus s κ (((s - 1) / s) * η) := by
  have hs0c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
  have hs1c : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs1)
  have hrc : ((s / (s - 1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_ne_zero hs0 (sub_ne_zero.mpr hs1))
  ext ζ; simp only [mem_weightedDispersionPlus_iff, mem_weightedDispersionMinus_iff]; constructor
  · rintro ⟨ν, hdet⟩
    rw [det_asymptoticMatrixPlus_sub_smul hs0 hs1, mul_eq_zero,
      or_iff_right (pow_ne_zero 3 hrc)] at hdet
    refine ⟨((s - 1) / s) * ν, ?_⟩
    rwa [show ((η : ℂ) + Complex.I * (ν : ℂ)) / ((s / (s - 1) : ℝ) : ℂ) =
        ((((s - 1) / s * η : ℝ) : ℂ) + Complex.I * (((s - 1) / s * ν : ℝ) : ℂ)) by
      push_cast; field_simp [hs0c, hs1c]] at hdet
  · rintro ⟨ν, hdet⟩; refine ⟨(s / (s - 1)) * ν, ?_⟩
    rw [det_asymptoticMatrixPlus_sub_smul hs0 hs1, show ((η : ℂ) +
        Complex.I * (((s / (s - 1) * ν : ℝ) : ℂ))) / ((s / (s - 1) : ℝ) : ℂ) =
        ((((s - 1) / s * η : ℝ) : ℂ) + Complex.I * (ν : ℂ)) by push_cast; field_simp [hs0c, hs1c],
      hdet, mul_zero]

/-- Sharp open-interval weight criterion at $-\infty$ ($s < 0, \kappa > 0$). -/
theorem weightedDispersionMinus_in_openLeftHalfPlane_iff {s κ : ℝ} (hs : s < 0) (hκ : 0 < κ)
    (η : ℝ) : (∀ ζ ∈ weightedDispersionMinus s κ η, ζ.re < 0) ↔ η ∈ Set.Ioo 0 (-s / κ) := by
  constructor
  · intro hall
    have hmem : (((η * (s + κ * η) : ℝ) : ℂ)) ∈ weightedDispersionMinus s κ η := by
      rw [mem_weightedDispersionMinus_iff_curves hs.ne hκ.ne']; exact .inr ⟨0, by push_cast; ring⟩
    have hre := hall _ hmem; simp only [Complex.ofReal_re] at hre; rw [Set.mem_Ioo]; refine ⟨?_, ?_⟩
    · by_contra hle; push Not at hle
      linarith [mul_nonneg_of_nonpos_of_nonpos hle (by nlinarith : s + κ * η ≤ 0)]
    · rw [lt_div_iff₀ hκ]; by_contra hle; push Not at hle
      have hη_pos : 0 < η := (mul_pos_iff_of_pos_right hκ).mp ((neg_pos.mpr hs).trans_le hle)
      linarith [mul_nonneg hη_pos.le (by linarith : 0 ≤ s + κ * η)]
  · rintro ⟨hη0, hη_top⟩ ζ hζ
    rw [mem_weightedDispersionMinus_iff_curves hs.ne hκ.ne'] at hζ
    rcases hζ with ⟨ν, rfl⟩ | ⟨ν, rfl⟩
    · rw [show (-1 + (s : ℂ) * ((η : ℂ) + Complex.I * (ν : ℂ))).re = -1 + s * η by simp]; nlinarith
    · rw [show (((η : ℂ) + Complex.I * (ν : ℂ)) *
          ((s : ℂ) + (κ : ℂ) * ((η : ℂ) + Complex.I * (ν : ℂ)))).re =
          η * (s + κ * η) - κ * ν ^ 2 by simp [sq]; ring]; rw [lt_div_iff₀ hκ] at hη_top
      nlinarith [mul_neg_of_pos_of_neg hη0 (by linarith : s + κ * η < 0), sq_nonneg ν]

/-- Sharp open-interval weight criterion at $+\infty$ ($s < 0, \kappa > 0$). -/
theorem weightedDispersionPlus_in_openLeftHalfPlane_iff {s κ : ℝ} (hs : s < 0) (hκ : 0 < κ)
    (η : ℝ) :
    (∀ ζ ∈ weightedDispersionPlus s κ η, ζ.re < 0) ↔ η ∈ Set.Ioo 0 (s ^ 2 / (κ * (1 - s))) := by
  rw [weightedDispersionPlus_eq_minus hs.ne (by linarith : s ≠ 1),
    weightedDispersionMinus_in_openLeftHalfPlane_iff hs hκ, Set.mem_Ioo, Set.mem_Ioo]
  have hfac_pos : 0 < (s - 1) / s := div_pos_of_neg_of_neg (by linarith) hs
  have hprod : (s - 1) / s * η * κ * (-s) = η * (κ * (1 - s)) := by field_simp [hs.ne]; ring
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · rw [lt_div_iff₀ hκ] at h2
    exact ⟨(mul_pos_iff_of_pos_left hfac_pos).mp h1,
      (lt_div_iff₀ (mul_pos hκ (by linarith : 0 < 1 - s))).mpr (by nlinarith)⟩
  · rw [lt_div_iff₀ (mul_pos hκ (by linarith : 0 < 1 - s))] at h2
    have hneg_s : 0 < -s := neg_pos.mpr hs
    exact ⟨mul_pos hfac_pos h1, (lt_div_iff₀ hκ).mpr (by nlinarith)⟩

/-- The ideal weights satisfy $\eta^*_+ = \frac{s}{s - 1} \eta^*_-$. -/
theorem idealWeightPlus_eq_scale_minus (s κ : ℝ) :
    idealWeightPlus s κ = (s / (s - 1)) * idealWeightMinus s κ := by
  rw [idealWeightPlus, idealWeightMinus]
  by_cases hs1 : s = 1
  · subst hs1; simp
  · have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    by_cases hκ : κ = 0 <;> [simp [hκ]; (field_simp [h1s, hs1', hκ]; ring)]

/-- `idealWeightMinus s κ` lies strictly inside `(0, -s / κ)`. -/
theorem idealWeightMinus_mem_Ioo {s κ : ℝ} (hs : s < 0) (hκ : 0 < κ) :
    idealWeightMinus s κ ∈ Set.Ioo 0 (-s / κ) := by
  rw [idealWeightMinus, Set.mem_Ioo]; exact ⟨div_pos (by linarith) (by positivity), by
    rw [div_lt_div_iff₀ (by positivity : 0 < 2 * κ) hκ]; nlinarith⟩

/-- `idealWeightPlus s κ` lies strictly inside `(0, s ^ 2 / (κ * (1 - s)))`. -/
theorem idealWeightPlus_mem_Ioo {s κ : ℝ} (hs : s < 0) (hκ : 0 < κ) :
    idealWeightPlus s κ ∈ Set.Ioo 0 (s ^ 2 / (κ * (1 - s))) := by
  rw [idealWeightPlus, Set.mem_Ioo]; have hd : 0 < κ * (1 - s) := mul_pos hκ (by linarith)
  have h2d : 0 < 2 * κ * (1 - s) := by linarith
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs.ne
  exact ⟨div_pos hs2 h2d, by rw [div_lt_div_iff₀ h2d hd]; nlinarith⟩

/-- At $\eta = \eta^*_-$, every $\zeta \in \mathrm{weightedDispersionMinus}\ s\ \kappa\ \eta^*_-$
has real part at most $-s^2 / (4 \kappa)$. -/
theorem re_le_branchPoint_of_mem_weightedDispersionMinus_ideal {s κ : ℝ} (hs : s < 0) (hκ : 0 < κ)
    {ζ : ℂ} (hζ : ζ ∈ weightedDispersionMinus s κ (idealWeightMinus s κ)) :
    ζ.re ≤ -s ^ 2 / (4 * κ) := by
  rw [mem_weightedDispersionMinus_iff_curves hs.ne hκ.ne', idealWeightMinus] at hζ
  rcases hζ with ⟨ν, rfl⟩ | ⟨ν, rfl⟩
  · rw [show (-1 + (s : ℂ) * (((-s / (2 * κ) : ℝ) : ℂ) + Complex.I * (ν : ℂ))).re =
        -1 - s ^ 2 / (2 * κ) by
      simp only [Complex.add_re, Complex.neg_re, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im]; ring,
      neg_div]
    have hpos : 0 ≤ s ^ 2 / (4 * κ) := by positivity
    linarith [show s ^ 2 / (2 * κ) = 2 * (s ^ 2 / (4 * κ)) by ring]
  · rw [show ((((-s / (2 * κ) : ℝ) : ℂ) + Complex.I * (ν : ℂ)) *
        ((s : ℂ) + (κ : ℂ) * (((-s / (2 * κ) : ℝ) : ℂ) + Complex.I * (ν : ℂ)))).re =
        -s ^ 2 / (4 * κ) - κ * ν ^ 2 by
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, zero_mul,
        Complex.I_im, one_mul, sub_zero, add_zero, Complex.mul_im, Complex.ofReal_im, mul_zero,
        Complex.add_im]; field_simp [hκ.ne']; ring]
    nlinarith [sq_nonneg ν]

/-- At $\eta = \eta^*_+$, every $\zeta \in \mathrm{weightedDispersionPlus}\ s\ \kappa\ \eta^*_+$
has real part at most $-s^2 / (4 \kappa)$. -/
theorem re_le_branchPoint_of_mem_weightedDispersionPlus_ideal {s κ : ℝ} (hs : s < 0) (hκ : 0 < κ)
    {ζ : ℂ} (hζ : ζ ∈ weightedDispersionPlus s κ (idealWeightPlus s κ)) :
    ζ.re ≤ -s ^ 2 / (4 * κ) := by
  rw [weightedDispersionPlus_eq_minus hs.ne (by linarith : s ≠ 1), idealWeightPlus_eq_scale_minus,
    ← mul_assoc, show (s - 1) / s * (s / (s - 1)) = 1 by
      field_simp [hs.ne, sub_ne_zero.mpr (by linarith : s ≠ 1)], one_mul] at hζ
  exact re_le_branchPoint_of_mem_weightedDispersionMinus_ideal hs hκ hζ

/-- Minimax optimality of $\eta^*_-$: for every $\eta \in \mathbb{R}$, the parabolic branch of
`weightedDispersionMinus s κ η` contains a point with real part $\ge -s^2 / (4 \kappa)$, with
equality attained at $\eta = \eta^*_-$. -/
theorem exists_mem_weightedDispersionMinus_branchPoint_le_re {s κ : ℝ} (hs : s < 0) (hκ : 0 < κ)
    (η : ℝ) :
    ∃ ζ ∈ weightedDispersionMinus s κ η, -s ^ 2 / (4 * κ) ≤ ζ.re ∧
      (ζ.re = -s ^ 2 / (4 * κ) ↔ η = idealWeightMinus s κ) := by
  have hdiff : η * (s + κ * η) - (-s ^ 2 / (4 * κ)) = κ * (η - (-s / (2 * κ))) ^ 2 := by
    field_simp [hκ.ne']; ring
  refine ⟨((η * (s + κ * η) : ℝ) : ℂ), ?_, ?_, ?_⟩
  · rw [mem_weightedDispersionMinus_iff_curves hs.ne hκ.ne']; exact .inr ⟨0, by push_cast; ring⟩
  · simp only [Complex.ofReal_re]; nlinarith [sq_nonneg (η - (-s / (2 * κ)))]
  · simp only [Complex.ofReal_re, idealWeightMinus]
    refine ⟨fun heq ↦ ?_, by rintro rfl; linarith⟩
    linarith [sq_eq_zero_iff.mp (show (η - (-s / (2 * κ))) ^ 2 = 0 by nlinarith)]

/-- Counterexample to decay weight $\exp(-\eta z)$ at $+\infty$: at $(s, \kappa) = (-2, 1)$
(arising from $\alpha = 1 / 5 \in (0, 1)$) and $\eta = 2 / 3 \in (0, 4 / 3]$,
$\zeta = 3 \in \mathrm{weightedDispersionPlus}\ (-2)\ 1\ (-2/3)$. -/
theorem decayWeightPlus_counterexample_mem :
    (3 : ℂ) ∈ weightedDispersionPlus (-2) 1 (-(2 / 3)) := by
  rw [weightedDispersionPlus_eq_minus (by norm_num) (by norm_num),
    mem_weightedDispersionMinus_iff_curves (by norm_num) (by norm_num)]
  exact .inr ⟨0, by norm_num⟩

/-- Bundled $+\infty$ decay-sign discrepancy at $\alpha = 1 / 5 \in (0, 1)$, $\kappa = 1 > 0$
($s_1 = -2$): $\eta = 2 / 3 \in (0, s^2 / (\kappa (1 - s))]$, yet
`weightedDispersionPlus (-2) 1 (-η)` contains $\zeta = 3$ with $\mathrm{Re}(\zeta) > 0$. -/
theorem decayWeightPlus_counterexample :
    -Real.sqrt ((1 : ℝ) * (1 / (1 / 5 : ℝ) - 1)) = -2 ∧
      (2 / 3 : ℝ) ∈ Set.Ioc 0 ((-2 : ℝ) ^ 2 / (1 * (1 - (-2)))) ∧
      ∃ ζ ∈ weightedDispersionPlus (-2) 1 (-(2 / 3)), 0 < ζ.re := by
  refine ⟨?_, by norm_num, 3, decayWeightPlus_counterexample_mem, by norm_num⟩
  rw [show (1 : ℝ) * (1 / (1 / 5 : ℝ) - 1) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Closed-endpoint counterexample at $-\infty$: at $(s, \kappa) = (-2, 1)$ and $\eta_- = 2$,
$\zeta = 0 \in \mathrm{weightedDispersionMinus}\ (-2)\ 1\ 2$. -/
theorem endpointWeightMinus_zero_mem : (0 : ℂ) ∈ weightedDispersionMinus (-2) 1 2 := by
  rw [mem_weightedDispersionMinus_iff_curves (by norm_num) (by norm_num)]
  exact .inr ⟨0, by norm_num⟩

/-- Closed-endpoint counterexample at $+\infty$: at $(s, \kappa) = (-2, 1)$ and $\eta_+ = 4 / 3$,
$\zeta = 0 \in \mathrm{weightedDispersionPlus}\ (-2)\ 1\ (4 / 3)$. -/
theorem endpointWeightPlus_zero_mem : (0 : ℂ) ∈ weightedDispersionPlus (-2) 1 (4 / 3) := by
  rw [weightedDispersionPlus_eq_minus (by norm_num) (by norm_num),
    mem_weightedDispersionMinus_iff_curves (by norm_num) (by norm_num)]
  exact .inr ⟨0, by norm_num⟩

end Papers.arxiv_2103_00756
