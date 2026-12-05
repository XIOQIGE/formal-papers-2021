module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Deng, Zhenyun Qin, "Soliton resolution
   for the Harry Dym equation with weighted Sobolev initial data", arXiv:2103.10053 (v1),
   https://arxiv.org/abs/2103.10053. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_10053.PhaseTheta
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Steepest-Descent Contours $\Sigma_1, \dots, \Sigma_8$ and Jump Matrix $J^{(2)}$

This module defines the Section 5 steepest-descent contour rays and segments
$\Sigma_1, \dots, \Sigma_8$ (5.1) (`HDE.tex:730–736`) and the literal and repaired jump matrices
$J^{(2)}$ (`HDE.tex:871, 895–921`) from Lin Deng and Zhenyun Qin, *"Soliton resolution for the
Harry Dym equation with weighted Sobolev initial data"* (`arXiv:2103.10053v1`), together with exact
Cartesian contour characterizations (`mem_sigmaContour_iff`) and phase real-part identities along
$\Sigma_7$.

## Main declarations

- `Papers.«arxiv-2103.10053».sigmaContour`, `sigma7Point`, `mem_sigmaContour_iff`,
  `sigma7Point_mem_sigmaContour`: steepest-descent rays and segments $\Sigma_1, \dots, \Sigma_8$.
- `Papers.«arxiv-2103.10053».jumpJ2Sigma7`, `jumpJ2Sigma7Repaired`, `jumpJ2Repaired`:
  literal and repaired Section 5–6 jump matrices $J^{(2)}$ on $\Sigma^{(2)}$.
- `Papers.«arxiv-2103.10053».re_two_I_mul_t_phaseTheta_sigma7`,
  `re_neg_two_I_mul_t_phaseTheta_sigma7`: exact phase real-part identities along $\Sigma_7$.
-/

public section

namespace Papers.arxiv_2103_10053

open Complex Matrix Set

/-! ### Section 5 steepest-descent contours and jump matrices (`HDE.tex:730–736, 871, 895–921`) -/

/-- The eight steepest-descent rays and segments $\Sigma_1, \dots, \Sigma_8$ (indexed by
`k : Fin 8` corresponding to $\Sigma_{k+1}$) from (5.1) (`HDE.tex:730–736`). -/
@[expose] noncomputable def sigmaContour (k : Fin 8) (lam0 : ℝ) : Set ℂ :=
  let dir : ℂ := Complex.exp (((2 * (k.val + 1 : ℝ) - 1) * Real.pi / 4 : ℝ) * I)
  match k.val with
  | 0 | 3 => {z | ∃ h > (0 : ℝ), z = (lam0 : ℂ) + (h * lam0 : ℝ) * dir}
  | 1 | 2 => {z | ∃ h ∈ Ioo (0 : ℝ) (Real.sqrt 2), z = (lam0 : ℂ) + (h * lam0 : ℝ) * dir}
  | 5 | 6 => {z | ∃ h > (0 : ℝ), z = -(lam0 : ℂ) + (h * lam0 : ℝ) * dir}
  | _ => {z | ∃ h ∈ Ioo (0 : ℝ) (Real.sqrt 2), z = -(lam0 : ℂ) + (h * lam0 : ℝ) * dir}

/-- Parametrization $\lambda_7(s) = -\lambda_0 - s - i s$ ($s > 0$) of the unbounded ray
$\Sigma_7 = \{-\lambda_0 + h_7 \lambda_0 e^{13 \pi i / 4} : h_7 \in (0, +\infty)\}$ in (5.1)
(`HDE.tex:733`, with $s = h_7 \lambda_0 / \sqrt{2} > 0$). -/
@[expose] noncomputable def sigma7Point (lam0 s : ℝ) : ℂ :=
  (-(lam0 + s) : ℝ) + (-(s : ℝ)) * I

@[simp]
theorem sigma7Point_re (lam0 s : ℝ) : (sigma7Point lam0 s).re = -(lam0 + s) := by
  simp [sigma7Point]

@[simp]
theorem sigma7Point_im (lam0 s : ℝ) : (sigma7Point lam0 s).im = -s := by
  simp [sigma7Point]

/-- Literal Eq. (5.16) $\Sigma_7$ jump matrix
$J^{(2)}(y, t, \lambda) = \begin{pmatrix} 1 & -R_4(\lambda) e^{+2 i t \theta(\lambda)} \\
0 & 1 \end{pmatrix}$ (`HDE.tex:917–920`), retaining the printed $+2 i t \theta$ sign
discrepancy relative to $\mathcal{R}^{(2)}$ on $\Omega_4$ (`HDE.tex:871`). -/
@[expose] noncomputable def jumpJ2Sigma7 (R4 : ℂ → ℂ) (lam0 t : ℝ) (lam : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(1 : ℂ), -R4 lam * Complex.exp (2 * I * (t : ℂ) * phaseTheta lam0 lam)],
    ![0, 1]]

@[simp]
theorem jumpJ2Sigma7_zero_one (R4 : ℂ → ℂ) (lam0 t : ℝ) (lam : ℂ) :
    jumpJ2Sigma7 R4 lam0 t lam 0 1 =
      -R4 lam * Complex.exp (2 * I * (t : ℂ) * phaseTheta lam0 lam) := by
  simp [jumpJ2Sigma7]

/-- Repaired $\Sigma_7$ jump matrix
$J^{(2)}_{\mathrm{rep}}(y, t, \lambda) = \begin{pmatrix} 1 & -R_4(\lambda) e^{-2 i t
\theta(\lambda)}
\\ 0 & 1 \end{pmatrix}$, matching the $\Omega_4$ extension $\mathcal{R}^{(2)}$ (`HDE.tex:871`),
$\bar{\partial}\mathcal{R}^{(2)}$ (`HDE.tex:936`), and Figure 1 (`HDE.tex:511`). -/
@[expose] noncomputable def jumpJ2Sigma7Repaired (R4 : ℂ → ℂ) (lam0 t : ℝ) (lam : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(1 : ℂ), -R4 lam * Complex.exp (-2 * I * (t : ℂ) * phaseTheta lam0 lam)],
    ![0, 1]]

/-- Repaired jump matrix $J^{(2)}$ across all eight contours $\Sigma_1, \dots, \Sigma_8$ from
Eq. (5.16) (`HDE.tex:895–921`), using `jumpJ2Sigma7Repaired` on $\Sigma_7$ (`k = 6`). -/
@[expose] noncomputable def jumpJ2Repaired (R1 R3 R4 R6 R7 R8 : ℂ → ℂ)
    (k : Fin 8) (lam0 t : ℝ) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  match k.val with
  | 0 => Matrix.of ![![(1 : ℂ), 0],
      ![R1 lam * Complex.exp (2 * I * (t : ℂ) * phaseTheta lam0 lam), 1]]
  | 1 | 4 => Matrix.of ![![(1 : ℂ),
      -R7 lam * Complex.exp (-2 * I * (t : ℂ) * phaseTheta lam0 lam)], ![0, 1]]
  | 2 | 7 => Matrix.of ![![(1 : ℂ), 0],
      ![R8 lam * Complex.exp (2 * I * (t : ℂ) * phaseTheta lam0 lam), 1]]
  | 3 => Matrix.of ![![(1 : ℂ),
      -R6 lam * Complex.exp (-2 * I * (t : ℂ) * phaseTheta lam0 lam)], ![0, 1]]
  | 5 => Matrix.of ![![(1 : ℂ), 0],
      ![R3 lam * Complex.exp (2 * I * (t : ℂ) * phaseTheta lam0 lam), 1]]
  | _ => jumpJ2Sigma7Repaired R4 lam0 t lam

@[simp]
theorem jumpJ2Repaired_six (R1 R3 R4 R6 R7 R8 : ℂ → ℂ) (lam0 t : ℝ) (lam : ℂ) :
    jumpJ2Repaired R1 R3 R4 R6 R7 R8 6 lam0 t lam = jumpJ2Sigma7Repaired R4 lam0 t lam := by
  rfl

/-- Exact positive real part
$\mathrm{Re}(2 i t \theta(\lambda_7(s))) = +16 t s^2(s + 3\lambda_0)$ along $\Sigma_7$
(`HDE.tex:498, 918`). -/
theorem re_two_I_mul_t_phaseTheta_sigma7 (lam0 t s : ℝ) :
    (2 * I * (t : ℂ) * phaseTheta lam0 (sigma7Point lam0 s)).re =
      16 * t * s ^ 2 * (s + 3 * lam0) := by
  have hmul : 2 * I * (t : ℂ) * phaseTheta lam0 (sigma7Point lam0 s) =
      (t : ℂ) * (2 * I * phaseTheta lam0 (sigma7Point lam0 s)) := by ring
  rw [hmul, Complex.re_ofReal_mul, re_two_I_mul_phaseTheta]
  simp only [sigma7Point_re, sigma7Point_im]
  ring

/-- Exact negative real part
$\mathrm{Re}(-2 i t \theta(\lambda_7(s))) = -16 t s^2(s + 3\lambda_0)$ along $\Sigma_7$ for the
repaired $\Sigma_7$ jump factor (`HDE.tex:498, 871`). -/
theorem re_neg_two_I_mul_t_phaseTheta_sigma7 (lam0 t s : ℝ) :
    (-2 * I * (t : ℂ) * phaseTheta lam0 (sigma7Point lam0 s)).re =
      -16 * t * s ^ 2 * (s + 3 * lam0) := by
  have hneg : -2 * I * (t : ℂ) * phaseTheta lam0 (sigma7Point lam0 s) =
      -(2 * I * (t : ℂ) * phaseTheta lam0 (sigma7Point lam0 s)) := by ring
  rw [hneg, Complex.neg_re, re_two_I_mul_t_phaseTheta_sigma7]
  ring

/-! ### Cartesian contour characterization across $\Sigma_1, \dots, \Sigma_8$ -/

private lemma exp_pi_div_two_mul_I_eq :
    Complex.exp ((Real.pi / 2 : ℝ) * I) = I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma exp_pi_div_four_mul_I_eq :
    Complex.exp ((Real.pi / 4 : ℝ) * I) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

private lemma sigmaDir_eq (k : Fin 8) :
    Complex.exp (((2 * (k.val + 1 : ℝ) - 1) * Real.pi / 4 : ℝ) * I) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((1 + I) * I ^ k.val) := by
  have harg : (((2 * (k.val + 1 : ℝ) - 1) * Real.pi / 4 : ℝ) : ℂ) * I =
      (Real.pi / 4 : ℝ) * I + (k.val : ℕ) * ((Real.pi / 2 : ℝ) * I) := by
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_nat_mul, exp_pi_div_two_mul_I_eq,
    exp_pi_div_four_mul_I_eq]
  ring

private lemma ray_param_iff {lam0 x0 sx sy : ℝ} (hlam0 : 0 < lam0) (lam : ℂ)
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) :
    (∃ h > (0 : ℝ), lam = (x0 : ℂ) + (h * lam0 : ℝ) *
        (((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((sx : ℂ) + (sy : ℂ) * I))) ↔
      ∃ s > (0 : ℝ), lam.re = x0 + sx * s ∧ lam.im = sy * s := by
  have hsq2_pos : 0 < Real.sqrt 2 := by positivity
  have hsq2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  constructor
  · rintro ⟨h, hh, rfl⟩
    refine ⟨h * lam0 * (Real.sqrt 2 / 2), by positivity, ?_, ?_⟩
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
      rcases hsx with rfl | rfl <;> ring
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_add, add_zero]
      rcases hsy with rfl | rfl <;> ring
  · rintro ⟨s, hs, hre, him⟩
    refine ⟨s * Real.sqrt 2 / lam0, by positivity, ?_⟩
    apply Complex.ext
    · rw [hre]
      simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      field_simp [hlam0.ne']
      rw [Real.sq_sqrt (by norm_num)]
    · rw [him]
      simp [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      field_simp [hlam0.ne']
      rw [Real.sq_sqrt (by norm_num)]

private lemma seg_param_iff {lam0 x0 sx sy : ℝ} (hlam0 : 0 < lam0) (lam : ℂ)
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) :
    (∃ h ∈ Ioo (0 : ℝ) (Real.sqrt 2), lam = (x0 : ℂ) + (h * lam0 : ℝ) *
        (((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((sx : ℂ) + (sy : ℂ) * I))) ↔
      ∃ s ∈ Ioo (0 : ℝ) lam0, lam.re = x0 + sx * s ∧ lam.im = sy * s := by
  have hsq2_pos : 0 < Real.sqrt 2 := by positivity
  have hsq2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  constructor
  · rintro ⟨h, hh, rfl⟩
    have hh_pos : 0 < h := hh.1
    refine ⟨h * lam0 * (Real.sqrt 2 / 2), ⟨by positivity, ?_⟩, ?_, ?_⟩
    · have hlt : h * (Real.sqrt 2 / 2) < 1 := by
        calc
          h * (Real.sqrt 2 / 2) < Real.sqrt 2 * (Real.sqrt 2 / 2) :=
            mul_lt_mul_of_pos_right hh.2 (by positivity)
          _ = (Real.sqrt 2 * Real.sqrt 2) / 2 := by ring
          _ = 1 := by rw [hsq2_sq]; norm_num
      nlinarith
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
      rcases hsx with rfl | rfl <;> ring
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_add, add_zero]
      rcases hsy with rfl | rfl <;> ring
  · rintro ⟨s, hs, hre, him⟩
    have hs_pos : 0 < s := hs.1
    refine ⟨s * Real.sqrt 2 / lam0, ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_lt_iff₀ hlam0, mul_comm (Real.sqrt 2) lam0]
      exact mul_lt_mul_of_pos_right hs.2 hsq2_pos
    · apply Complex.ext
      · rw [hre]
        simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        field_simp [hlam0.ne']
        rw [Real.sq_sqrt (by norm_num)]
      · rw [him]
        simp [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        field_simp [hlam0.ne']
        rw [Real.sq_sqrt (by norm_num)]

private lemma one_add_I_mul_I_pow (k : Fin 8) :
    (1 + I) * I ^ k.val = match k.val with
      | 0 => ((1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I
      | 1 => ((-1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I
      | 2 => ((-1 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * I
      | 3 => ((1 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * I
      | 4 => ((1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I
      | 5 => ((-1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I
      | 6 => ((-1 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * I
      | _ => ((1 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * I := by
  fin_cases k
  · push_cast; ring
  · dsimp only
    calc (1 + I) * I ^ 1 = I + I ^ 2 := by ring
      _ = ((-1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I := by rw [I_sq]; push_cast; ring
  · dsimp only; rw [I_sq]; push_cast; ring
  · dsimp only
    have hi3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
    rw [hi3]
    calc (1 + I) * -I = -I - I ^ 2 := by ring
      _ = ((1 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * I := by rw [I_sq]; push_cast; ring
  · dsimp only
    have hi4 : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, I_sq]; norm_num
    rw [hi4]; push_cast; ring
  · dsimp only
    have hi5 : I ^ 5 = I := by
      rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, pow_add, pow_mul, I_sq]; norm_num
    rw [hi5]
    calc (1 + I) * I = I + I ^ 2 := by ring
      _ = ((-1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I := by rw [I_sq]; push_cast; ring
  · dsimp only
    have hi6 : I ^ 6 = -1 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, I_sq]; norm_num
    rw [hi6]; push_cast; ring
  · dsimp only
    have hi7 : I ^ 7 = -I := by
      rw [show (7 : ℕ) = 2 * 3 + 1 by rfl, pow_add, pow_mul, I_sq]; norm_num
    rw [hi7]
    calc (1 + I) * -I = -I - I ^ 2 := by ring
      _ = ((1 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * I := by rw [I_sq]; push_cast; ring

/-- Exact Cartesian characterization of membership in each of the eight steepest-descent contours
$\Sigma_1, \dots, \Sigma_8$ (`k : Fin 8`) in (5.1) (`HDE.tex:730–736`) for $\lambda_0 > 0$. -/
theorem mem_sigmaContour_iff {lam0 : ℝ} (hlam0 : 0 < lam0) (k : Fin 8) (lam : ℂ) :
    lam ∈ sigmaContour k lam0 ↔
      match k.val with
      | 0 => ∃ s > 0, lam.re = lam0 + s ∧ lam.im = s
      | 1 => ∃ s ∈ Ioo 0 lam0, lam.re = lam0 - s ∧ lam.im = s
      | 2 => ∃ s ∈ Ioo 0 lam0, lam.re = lam0 - s ∧ lam.im = -s
      | 3 => ∃ s > 0, lam.re = lam0 + s ∧ lam.im = -s
      | 4 => ∃ s ∈ Ioo 0 lam0, lam.re = -lam0 + s ∧ lam.im = s
      | 5 => ∃ s > 0, lam.re = -lam0 - s ∧ lam.im = s
      | 6 => ∃ s > 0, lam.re = -lam0 - s ∧ lam.im = -s
      | _ => ∃ s ∈ Ioo 0 lam0, lam.re = -lam0 + s ∧ lam.im = -s := by
  unfold sigmaContour
  dsimp only
  rw [sigmaDir_eq, one_add_I_mul_I_pow k]
  fin_cases k
  · simpa using ray_param_iff hlam0 lam (x0 := lam0) (Or.inl rfl) (Or.inl rfl)
  · simpa [sub_eq_add_neg, neg_mul] using
      seg_param_iff hlam0 lam (x0 := lam0) (Or.inr rfl) (Or.inl rfl)
  · simpa [sub_eq_add_neg, neg_mul] using
      seg_param_iff hlam0 lam (x0 := lam0) (Or.inr rfl) (Or.inr rfl)
  · simpa [neg_mul] using
      ray_param_iff hlam0 lam (x0 := lam0) (Or.inl rfl) (Or.inr rfl)
  · simpa using seg_param_iff hlam0 lam (x0 := -lam0) (Or.inl rfl) (Or.inl rfl)
  · simpa [sub_eq_add_neg, neg_mul] using
      ray_param_iff hlam0 lam (x0 := -lam0) (Or.inr rfl) (Or.inl rfl)
  · simpa [sub_eq_add_neg, neg_mul] using
      ray_param_iff hlam0 lam (x0 := -lam0) (Or.inr rfl) (Or.inr rfl)
  · simpa [neg_mul] using
      seg_param_iff hlam0 lam (x0 := -lam0) (Or.inl rfl) (Or.inr rfl)

/-- Every point `sigma7Point lam0 s` with `s > 0` lies on the unbounded ray $\Sigma_7$
(`k = 6`) for $\lambda_0 > 0$. -/
theorem sigma7Point_mem_sigmaContour {lam0 s : ℝ} (hlam0 : 0 < lam0) (hs : 0 < s) :
    sigma7Point lam0 s ∈ sigmaContour 6 lam0 := by
  rw [mem_sigmaContour_iff hlam0]
  exact ⟨s, hs, by simp only [sigma7Point_re]; ring, by simp only [sigma7Point_im]⟩

end Papers.arxiv_2103_10053
