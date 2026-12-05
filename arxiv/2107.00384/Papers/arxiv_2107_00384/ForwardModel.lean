module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A Buccini, P Díaz de Alba, "A variational
   non-linear constrained model for the inversion of FDEM data", arXiv:2107.00384,
   https://arxiv.org/abs/2107.00384, DOI: https://doi.org/10.1088/1361-6420/ac3c54. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_00384.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Analytical Properties of the Layered-Earth FDEM Forward Operator

Analytical foundations for the layered-earth Frequency-Domain Electromagnetic (FDEM) forward
operator defined in `Papers.«arxiv-2107.00384».Defs`: propagation-constant bounds, passivity of
the recursive surface admittance (`Re(i ω Y_k) > 0`), uniform boundedness `‖R_{ω,0}(λ)‖ ≤ 1`,
weighted Hankel integrability, global continuity of `fdemVec` and `fdemDataMat`, and `n = 1`
base-layer closed forms with a nonzero witness.

## Main declarations

* **Propagation constant**: `propConst_sq`, `propConst_re_nonneg`,
  `abs_le_propConst_re`, `propConst_re_pos_and_abs_im_le`,
  `propConst_sub_lam_norm_le`, `propConst_mem_slitPlane`.
* **Passivity and reflection bound**: `re_I_mul_omega_mul_surfAdmStep_pos`,
  `re_I_mul_omega_mul_surfAdmLayer_pos`,
  `denom_reflFactorGen_ne_zero`, `norm_reflFactorGen_le_one`.
* **Integrability and global continuity**: `continuousOn_reflFactorGen`,
  `integrableOn_pow_mul_exp_neg_Ioi`,
  `integrableOn_fdemIntegrand`, `continuous_fdemVec`,
  `continuous_fdemDataMat`.
* **Half-space (`n = 1`) and homogeneous `n = 2` identities and non-vacuity**:
  `reflFactorGen_n_one`, `reflFactorGen_two_const`, `fdemSingleGen_two_const`,
  `fdemVec_zero`, `fdemSingleGen_im_pos_of_small_rho_n_one`,
  `exists_fdemVec_ne_zero`.

## Source correspondence

* `paper.tex`:
  - Section 2 (`\label{sect:model}`, `\label{surfadm}`, `\label{nonlinmodel}`):
    passivity, `‖R_{ω,0}(λ)‖ ≤ 1`, Hankel integrability, continuity of `M`, and `n = 1` reduction.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2107_00384

/-! ### Section 1: Propagation constant bounds -/

section PropConst

/-- Squaring identity `propConst σ μ ω lam ^ 2 = λ² + i σ μ ω`. -/
theorem propConst_sq (σ μ ω lam : ℝ) :
    propConst σ μ ω lam ^ 2 =
      (((lam ^ 2 : ℝ) : ℂ) + Complex.I * ((σ * μ * ω : ℝ) : ℂ)) := by
  rw [propConst_def]
  set z : ℂ := ((lam ^ 2 : ℝ) : ℂ) + Complex.I * ((σ * μ * ω : ℝ) : ℂ)
  by_cases hz : z = 0
  · simp [hz]
  · rw [Complex.cpow_def_of_ne_zero hz, ← Complex.exp_nat_mul]
    rw [show ((2 : ℕ) : ℂ) * (Complex.log z * (1 / 2 : ℂ)) = Complex.log z by push_cast; ring,
      Complex.exp_log hz]

/-- Real part of `propConst^2`: `(Re u)² - (Im u)² = λ²`. -/
theorem propConst_sq_re (σ μ ω lam : ℝ) :
    (propConst σ μ ω lam).re ^ 2 - (propConst σ μ ω lam).im ^ 2 = lam ^ 2 := by
  have h := congrArg Complex.re (propConst_sq σ μ ω lam)
  simpa [sq, Complex.mul_re] using h

/-- Imaginary part of `propConst^2`: `2 (Re u)(Im u) = σ μ ω`. -/
theorem propConst_sq_im (σ μ ω lam : ℝ) :
    2 * (propConst σ μ ω lam).re * (propConst σ μ ω lam).im = σ * μ * ω := by
  have h := congrArg Complex.im (propConst_sq σ μ ω lam)
  simp only [sq, Complex.mul_im, Complex.add_im, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add] at h
  linarith

/-- Principal square-root branch condition: `0 ≤ Re (propConst σ μ ω lam)`. -/
theorem propConst_re_nonneg (σ μ ω lam : ℝ) : 0 ≤ (propConst σ μ ω lam).re := by
  rw [propConst_def]
  set z : ℂ := ((lam ^ 2 : ℝ) : ℂ) + Complex.I * ((σ * μ * ω : ℝ) : ℂ)
  by_cases hz : z = 0
  · simp [hz]
  · rw [Complex.cpow_def_of_ne_zero hz, Complex.exp_re]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
    have harg : (Complex.log z * (1 / 2 : ℂ)).im = Complex.arg z / 2 := by
      simp [Complex.log_im, div_eq_mul_inv]
    rw [harg]
    have hneg : -Real.pi ≤ Complex.arg z := (Complex.neg_pi_lt_arg z).le
    have hpos : Complex.arg z ≤ Real.pi := Complex.arg_le_pi z
    constructor <;> linarith

/-- Lower bound `|λ| ≤ Re (propConst σ μ ω lam)`. -/
theorem abs_le_propConst_re (σ μ ω lam : ℝ) : |lam| ≤ (propConst σ μ ω lam).re := by
  have hre := propConst_re_nonneg σ μ ω lam
  have hsq : lam ^ 2 ≤ (propConst σ μ ω lam).re ^ 2 := by
    linarith [propConst_sq_re σ μ ω lam, sq_nonneg (propConst σ μ ω lam).im]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hre)

/-- Lower bound `|λ| ≤ ‖propConst σ μ ω lam‖`. -/
theorem abs_le_norm_propConst (σ μ ω lam : ℝ) : |lam| ≤ ‖propConst σ μ ω lam‖ :=
  (abs_le_propConst_re σ μ ω lam).trans (Complex.re_le_norm _)

/-- Strict positivity of `Re (propConst)` and sub-diagonal imaginary bound `|Im u| ≤ Re u`
whenever `0 < λ` or `σ μ ω ≠ 0`. -/
theorem propConst_re_pos_and_abs_im_le {σ μ ω lam : ℝ}
    (h : 0 < lam ∨ σ * μ * ω ≠ 0) :
    0 < (propConst σ μ ω lam).re ∧ |(propConst σ μ ω lam).im| ≤ (propConst σ μ ω lam).re := by
  have hre_nn := propConst_re_nonneg σ μ ω lam
  have hre_sq := propConst_sq_re σ μ ω lam
  have him_sq : (propConst σ μ ω lam).im ^ 2 ≤ (propConst σ μ ω lam).re ^ 2 := by
    linarith [sq_nonneg lam]
  have habs : |(propConst σ μ ω lam).im| ≤ (propConst σ μ ω lam).re :=
    abs_le.mpr (abs_le_of_sq_le_sq' him_sq hre_nn)
  have hre_pos : 0 < (propConst σ μ ω lam).re := by
    refine lt_of_le_of_ne hre_nn ?_
    intro h0
    have hre0 : (propConst σ μ ω lam).re = 0 := h0.symm
    rw [hre0, zero_pow two_ne_zero, zero_sub] at hre_sq
    have him0 : (propConst σ μ ω lam).im = 0 := by nlinarith [sq_nonneg lam]
    have him_eq := propConst_sq_im σ μ ω lam
    simp only [hre0, him0, mul_zero] at him_eq
    rcases h with hlam | hmul
    · have hlam0 : lam = 0 := by nlinarith [sq_nonneg (propConst σ μ ω lam).im]
      linarith
    · exact hmul him_eq.symm
  exact ⟨hre_pos, habs⟩

/-- Nonvanishing of `propConst` whenever `0 < λ` or `σ μ ω ≠ 0`. -/
theorem propConst_ne_zero {σ μ ω lam : ℝ} (h : 0 < lam ∨ σ * μ * ω ≠ 0) :
    propConst σ μ ω lam ≠ 0 := by
  intro h0
  have hpos := (propConst_re_pos_and_abs_im_le h).1
  simp [h0] at hpos

/-- Asymptotic proximity bound `‖propConst σ μ ω lam - λ‖ ≤ |σ μ ω| / (2 λ)` for `0 < λ`. -/
theorem propConst_sub_lam_norm_le {σ μ ω lam : ℝ} (hlam : 0 < lam) :
    ‖propConst σ μ ω lam - (lam : ℂ)‖ ≤ |σ * μ * ω| / (2 * lam) := by
  have hadd_re : 2 * lam ≤ (propConst σ μ ω lam + (lam : ℂ)).re := by
    have := abs_le_propConst_re σ μ ω lam
    rw [abs_of_pos hlam] at this
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hadd_norm : 2 * lam ≤ ‖propConst σ μ ω lam + (lam : ℂ)‖ :=
    hadd_re.trans (Complex.re_le_norm _)
  have hadd_ne : propConst σ μ ω lam + (lam : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hadd_norm
    linarith
  have hmul : (propConst σ μ ω lam - (lam : ℂ)) * (propConst σ μ ω lam + (lam : ℂ)) =
      Complex.I * ((σ * μ * ω : ℝ) : ℂ) := by
    rw [show (propConst σ μ ω lam - (lam : ℂ)) * (propConst σ μ ω lam + (lam : ℂ)) =
        propConst σ μ ω lam ^ 2 - (lam : ℂ) ^ 2 by ring, propConst_sq]
    push_cast
    ring
  have hdiv : propConst σ μ ω lam - (lam : ℂ) =
      (Complex.I * ((σ * μ * ω : ℝ) : ℂ)) / (propConst σ μ ω lam + (lam : ℂ)) :=
    eq_div_of_mul_eq hadd_ne hmul
  rw [hdiv, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hadd_norm

end PropConst

/-! ### Section 2: Passivity of surface admittance and reflection factor bound -/

section Passivity

private lemma cosh_add_mul_I (α β : ℝ) :
    Complex.cosh ((α : ℂ) + (β : ℂ) * Complex.I) =
      ((Real.cosh α * Real.cos β : ℝ) : ℂ) +
        Complex.I * ((Real.sinh α * Real.sin β : ℝ) : ℂ) := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  push_cast
  ring

private lemma sinh_add_mul_I (α β : ℝ) :
    Complex.sinh ((α : ℂ) + (β : ℂ) * Complex.I) =
      ((Real.sinh α * Real.cos β : ℝ) : ℂ) +
        Complex.I * ((Real.cosh α * Real.sin β : ℝ) : ℂ) := by
  rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  push_cast
  ring

private lemma norm_sq_cosh_eq (z : ℂ) :
    ‖Complex.cosh z‖ ^ 2 = Real.sinh z.re ^ 2 + Real.cos z.im ^ 2 := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hz, cosh_add_mul_I]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, sub_zero, zero_add, Complex.add_im, Complex.mul_im,
    one_mul, add_zero]
  have h1 := Real.cosh_sq z.re
  have h2 := Real.sin_sq_add_cos_sq z.im
  nlinarith

private lemma sinh_re_le_norm_cosh (z : ℂ) :
    Real.sinh z.re ≤ ‖Complex.cosh z‖ := by
  have hsq : Real.sinh z.re ^ 2 ≤ ‖Complex.cosh z‖ ^ 2 := by
    rw [norm_sq_cosh_eq]; linarith [sq_nonneg (Real.cos z.im)]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

private lemma cosh_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : Complex.cosh z ≠ 0 := by
  have hle := sinh_re_le_norm_cosh z
  have hsinh : 0 < Real.sinh z.re := Real.sinh_pos_iff.mpr hz
  intro h0
  rw [h0, norm_zero] at hle
  linarith

private lemma passivity_step_core {a b d x y : ℝ}
    (ha : 0 < a) (hba : |b| ≤ a) (hd : 0 < d) (hx : 0 < x) :
    let u : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
    let w : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    let c : ℂ := Complex.cosh ((d : ℂ) * u)
    let s : ℂ := Complex.sinh ((d : ℂ) * u)
    0 < (u * (w * c + u * s) * starRingEnd ℂ (u * c + w * s)).re := by
  intro u w c s
  set α : ℝ := d * a
  set β : ℝ := d * b
  have hdu : (d : ℂ) * u = (α : ℂ) + (β : ℂ) * Complex.I := by
    dsimp [u, α, β]; push_cast; ring
  have hc : c = ((Real.cosh α * Real.cos β : ℝ) : ℂ) +
      Complex.I * ((Real.sinh α * Real.sin β : ℝ) : ℂ) := by
    dsimp [c]; rw [hdu, cosh_add_mul_I]
  have hs : s = ((Real.sinh α * Real.cos β : ℝ) : ℂ) +
      Complex.I * ((Real.cosh α * Real.sin β : ℝ) : ℂ) := by
    dsimp [s]; rw [hdu, sinh_add_mul_I]
  set A : ℝ := Real.sinh (2 * α) / 2
  set B : ℝ := Real.sin (2 * β) / 2
  set C : ℝ := Real.cosh (2 * α)
  set K : ℝ := Real.cos (2 * β)
  have h2α_pos : 0 < 2 * α := by dsimp [α]; positivity
  have hβα : |β| ≤ α := by
    dsimp [α, β]
    rw [abs_mul, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left hba hd.le
  have hAB : |B| < A := by
    dsimp [A, B]
    have h1 : |Real.sin (2 * β)| ≤ 2 * α := by
      calc |Real.sin (2 * β)| ≤ |2 * β| := Real.abs_sin_le_abs
        _ = 2 * |β| := by rw [abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * α := by linarith
    have h2 : 2 * α < Real.sinh (2 * α) := Real.self_lt_sinh_iff.mpr h2α_pos
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hc2_pos : 0 < a * A + b * B := by
    have h1 : |b * B| < a * A := by
      rw [abs_mul]
      calc |b| * |B| ≤ a * |B| := mul_le_mul_of_nonneg_right hba (abs_nonneg B)
        _ < a * A := mul_lt_mul_of_pos_left hAB ha
    linarith [neg_abs_le (b * B)]
  have hC_gt_one : 1 < C := Real.one_lt_cosh.mpr h2α_pos.ne'
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hcx_gt : a ^ 2 + b ^ 2 < a ^ 2 * C + b ^ 2 * K := by
    have hC_id : C = 1 + 2 * Real.sinh α ^ 2 := by
      dsimp [C]; rw [Real.cosh_two_mul, Real.cosh_sq α]; ring
    have hK_id : K = 1 - 2 * Real.sin β ^ 2 := by
      dsimp [K]; rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq β]; ring
    have hsin_lt : |b * Real.sin β| < a * Real.sinh α := by
      rw [abs_mul]
      calc |b| * |Real.sin β| ≤ a * |β| :=
            mul_le_mul hba Real.abs_sin_le_abs (abs_nonneg _) ha.le
        _ ≤ a * α := mul_le_mul_of_nonneg_left hβα ha.le
        _ < a * Real.sinh α := mul_lt_mul_of_pos_left (Real.self_lt_sinh_iff.mpr hα_pos) ha
    have hsq_lt : (b * Real.sin β) ^ 2 < (a * Real.sinh α) ^ 2 := by
      rw [← sq_abs (b * Real.sin β)]
      exact pow_lt_pow_left₀ hsin_lt (abs_nonneg _) two_ne_zero
    rw [hC_id, hK_id]
    nlinarith
  have hre_id : (u * (w * c + u * s) * starRingEnd ℂ (u * c + w * s)).re =
      (a ^ 2 * C + b ^ 2 * K) * x + (a * A + b * B) * x ^ 2 +
        ((a * A + b * B) * y ^ 2 + a * b * (C - K) * y + (a ^ 2 + b ^ 2) * (a * A - b * B)) := by
    have hsh : Real.sinh α * Real.cosh α = A := by dsimp [A]; rw [Real.sinh_two_mul]; ring
    have hsn : Real.sin β * Real.cos β = B := by dsimp [B]; rw [Real.sin_two_mul]; ring
    have hch2 : Real.cosh α ^ 2 = (C + 1) / 2 := by
      dsimp [C]; linarith [Real.cosh_two_mul α, Real.cosh_sq_sub_sinh_sq α]
    have hsh2 : Real.sinh α ^ 2 = (C - 1) / 2 := by
      dsimp [C]; linarith [Real.cosh_two_mul α, Real.cosh_sq_sub_sinh_sq α]
    have hcs2 : Real.cos β ^ 2 = (1 + K) / 2 := by dsimp [K]; rw [Real.cos_two_mul]; ring
    have hsn2 : Real.sin β ^ 2 = (1 - K) / 2 := by
      dsimp [K]; rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq β]; ring
    have h_raw : (u * (w * c + u * s) * starRingEnd ℂ (u * c + w * s)).re =
        (a ^ 2 * (Real.cosh α ^ 2 * Real.cos β ^ 2 + Real.sinh α ^ 2 * Real.sin β ^ 2 +
            Real.sinh α ^ 2 * Real.cos β ^ 2 + Real.cosh α ^ 2 * Real.sin β ^ 2) +
          b ^ 2 * (Real.cosh α ^ 2 * Real.cos β ^ 2 + Real.sinh α ^ 2 * Real.sin β ^ 2 -
            Real.sinh α ^ 2 * Real.cos β ^ 2 - Real.cosh α ^ 2 * Real.sin β ^ 2)) * x +
        (a * (Real.sinh α * Real.cosh α * (Real.cos β ^ 2 + Real.sin β ^ 2)) +
          b * (Real.sin β * Real.cos β * (Real.cosh α ^ 2 - Real.sinh α ^ 2))) * x ^ 2 +
        ((a * (Real.sinh α * Real.cosh α * (Real.cos β ^ 2 + Real.sin β ^ 2)) +
          b * (Real.sin β * Real.cos β * (Real.cosh α ^ 2 - Real.sinh α ^ 2))) * y ^ 2 +
          2 * a * b * (Real.sinh α ^ 2 * Real.cos β ^ 2 + Real.cosh α ^ 2 * Real.sin β ^ 2) * y +
          (a ^ 2 + b ^ 2) * (a * (Real.sinh α * Real.cosh α * (Real.cos β ^ 2 + Real.sin β ^ 2)) -
            b * (Real.sin β * Real.cos β * (Real.cosh α ^ 2 - Real.sinh α ^ 2)))) := by
      dsimp [u, w]
      rw [hc, hs]
      simp only [Complex.conj_I, map_add, map_mul, Complex.conj_ofReal,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.neg_re, Complex.neg_im]
      ring
    have hsc : Real.sinh α * Real.cosh α * (Real.cos β ^ 2 + Real.sin β ^ 2) = A := by
      rw [Real.cos_sq_add_sin_sq, mul_one, hsh]
    have hss : Real.sin β * Real.cos β * (Real.cosh α ^ 2 - Real.sinh α ^ 2) = B := by
      rw [Real.cosh_sq_sub_sinh_sq, mul_one, hsn]
    rw [h_raw, hsc, hss, hch2, hsh2, hcs2, hsn2]
    ring
  have hquad_pos : 0 < (a * A + b * B) * y ^ 2 + a * b * (C - K) * y +
      (a ^ 2 + b ^ 2) * (a * A - b * B) := by
    have h4 : 4 * (a * A + b * B) * ((a * A + b * B) * y ^ 2 + a * b * (C - K) * y +
        (a ^ 2 + b ^ 2) * (a * A - b * B)) =
        (2 * (a * A + b * B) * y + a * b * (C - K)) ^ 2 +
          ((a ^ 2 * C + b ^ 2 * K) ^ 2 - (a ^ 2 + b ^ 2) ^ 2) := by
      have hA2 : 4 * A ^ 2 = C ^ 2 - 1 := by
        dsimp [A, C]; rw [← Real.cosh_sq_sub_sinh_sq (2 * α)]; ring
      have hB2 : 4 * B ^ 2 = 1 - K ^ 2 := by
        dsimp [B, K]; rw [← Real.sin_sq_add_cos_sq (2 * β)]; ring
      linear_combination a ^ 2 * (a ^ 2 + b ^ 2) * hA2 - b ^ 2 * (a ^ 2 + b ^ 2) * hB2
    have hdisc : 0 < (a ^ 2 * C + b ^ 2 * K) ^ 2 - (a ^ 2 + b ^ 2) ^ 2 := by
      nlinarith [sq_nonneg a, sq_nonneg b]
    have hprod_pos : 0 < 4 * (a * A + b * B) * ((a * A + b * B) * y ^ 2 + a * b * (C - K) * y +
        (a ^ 2 + b ^ 2) * (a * A - b * B)) := by
      rw [h4]; linarith [sq_nonneg (2 * (a * A + b * B) * y + a * b * (C - K))]
    exact (mul_pos_iff_of_pos_left (by positivity)).mp hprod_pos
  have h1 : 0 < (a ^ 2 * C + b ^ 2 * K) * x := mul_pos (by nlinarith [sq_nonneg a, sq_nonneg b]) hx
  have h2 : 0 ≤ (a * A + b * B) * x ^ 2 := mul_nonneg hc2_pos.le (sq_nonneg x)
  rw [hre_id]
  linarith

/-- Passivity preservation across a single soil layer: if `Re(i ω yNext) > 0` and
`0 < λ` (or `0 ≤ λ` and `σ μ ω ≠ 0`), then the denominator of `surfAdmStep` does not vanish and
`Re(i ω surfAdmStep d σ μ ω lam yNext) > 0`. -/
theorem re_I_mul_omega_mul_surfAdmStep_pos {d σ μ ω lam : ℝ} {yNext : ℂ}
    (hd : 0 < d) (hμ : 0 < μ) (hω : 0 < ω) (hlam : 0 < lam ∨ (0 ≤ lam ∧ σ * μ * ω ≠ 0))
    (hy : 0 < (Complex.I * (ω : ℂ) * yNext).re) :
    charAdmLayer σ μ ω lam + yNext * Complex.tanh ((d : ℂ) * propConst σ μ ω lam) ≠ 0 ∧
      0 < (Complex.I * (ω : ℂ) * surfAdmStep d σ μ ω lam yNext).re := by
  have hu_cond : 0 < lam ∨ σ * μ * ω ≠ 0 := hlam.imp id And.right
  obtain ⟨ha, hba⟩ := propConst_re_pos_and_abs_im_le hu_cond
  set u : ℂ := propConst σ μ ω lam
  set w : ℂ := Complex.I * ((μ * ω : ℝ) : ℂ) * yNext
  have hu_eq : u = (u.re : ℂ) + (u.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
  have hw_eq : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
  have hx : 0 < w.re := by
    have hre : w.re = μ * (Complex.I * (ω : ℂ) * yNext).re := by
      dsimp [w]
      rw [show Complex.I * ((μ * ω : ℝ) : ℂ) * yNext = (μ : ℂ) * (Complex.I * (ω : ℂ) * yNext) by
        push_cast; ring, Complex.re_ofReal_mul]
    rw [hre]
    exact mul_pos hμ hy
  have hcore := passivity_step_core (y := w.im) ha hba hd hx
  dsimp only at hcore
  rw [← hu_eq, ← hw_eq] at hcore
  set c : ℂ := Complex.cosh ((d : ℂ) * u)
  set s : ℂ := Complex.sinh ((d : ℂ) * u)
  have hc_ne : c ≠ 0 := cosh_ne_zero_of_re_pos (by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos hd ha)
  have hD_ne : u * c + w * s ≠ 0 := by
    intro h0
    rw [h0, map_zero, mul_zero, Complex.zero_re] at hcore
    exact lt_irrefl 0 hcore
  have hμ_ne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  have hω_ne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  have hμω_ne : ((μ * ω : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hμ hω).ne'
  have hden_eq : (Complex.I * ((μ * ω : ℝ) : ℂ)) *
      (charAdmLayer σ μ ω lam + yNext * Complex.tanh ((d : ℂ) * u)) =
      (u * c + w * s) / c := by
    rw [charAdmLayer_def, Complex.tanh_eq_sinh_div_cosh]
    change (Complex.I * ((μ * ω : ℝ) : ℂ)) * (u / (Complex.I * ((μ * ω : ℝ) : ℂ)) +
      yNext * (s / c)) = (u * c + w * s) / c
    dsimp [w]
    field_simp [hμω_ne, Complex.I_ne_zero, hc_ne]
  have hden_ne : charAdmLayer σ μ ω lam + yNext * Complex.tanh ((d : ℂ) * u) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hden_eq
    exact hD_ne (div_eq_zero_iff.mp hden_eq.symm |>.resolve_right hc_ne)
  refine ⟨hden_ne, ?_⟩
  have hstep_eq : Complex.I * (ω : ℂ) * surfAdmStep d σ μ ω lam yNext =
      (u * (w * c + u * s) * starRingEnd ℂ (u * c + w * s)) /
        (((μ * Complex.normSq (u * c + w * s) : ℝ) : ℂ)) := by
    rw [surfAdmStep_def, charAdmLayer_def]
    change Complex.I * (ω : ℂ) * (u / (Complex.I * ((μ * ω : ℝ) : ℂ)) *
      ((yNext + u / (Complex.I * ((μ * ω : ℝ) : ℂ)) * (Complex.tanh ((d : ℂ) * u))) /
       (u / (Complex.I * ((μ * ω : ℝ) : ℂ)) + yNext * (Complex.tanh ((d : ℂ) * u))))) = _
    rw [Complex.tanh_eq_sinh_div_cosh]
    change Complex.I * (ω : ℂ) * (u / (Complex.I * ((μ * ω : ℝ) : ℂ)) *
      ((yNext + u / (Complex.I * ((μ * ω : ℝ) : ℂ)) * (s / c)) /
       (u / (Complex.I * ((μ * ω : ℝ) : ℂ)) + yNext * (s / c)))) = _
    have hquot : (yNext + u / (Complex.I * ((μ * ω : ℝ) : ℂ)) * (s / c)) /
        (u / (Complex.I * ((μ * ω : ℝ) : ℂ)) + yNext * (s / c)) =
        (w * c + u * s) / (u * c + w * s) := by
      dsimp [w]
      field_simp [hμω_ne, Complex.I_ne_zero, hc_ne, hD_ne]
    rw [hquot]
    have hconj : (u * c + w * s) * starRingEnd ℂ (u * c + w * s) =
        (Complex.normSq (u * c + w * s) : ℂ) := Complex.mul_conj _
    have hconj_ne : starRingEnd ℂ (u * c + w * s) ≠ 0 := by
      simpa only [ne_eq, map_eq_zero] using hD_ne
    rw [show ((μ * Complex.normSq (u * c + w * s) : ℝ) : ℂ) =
        (μ : ℂ) * (Complex.normSq (u * c + w * s) : ℂ) by push_cast; rfl, ← hconj]
    push_cast
    field_simp [hμ_ne, hω_ne, hD_ne, hconj_ne, Complex.I_ne_zero]
  rw [hstep_eq, Complex.div_ofReal_re]
  exact div_pos hcore (mul_pos hμ (Complex.normSq_pos.mpr hD_ne))

/-- Layer-by-layer passivity: for every layer `k : Fin n`, `0 < Re (i ω Y_k(λ))` whenever
all thicknesses and permeabilities are positive, `0 < ω`, and `0 < λ` (or `0 ≤ λ` and every
layer has nonzero `σ`). -/
theorem re_I_mul_omega_mul_surfAdmLayer_pos {n : ℕ} (d : Fin (n - 1) → ℝ)
    (hd : ∀ i, 0 < d i) (σ μ : Fin n → ℝ) (hμ : ∀ i, 0 < μ i) {ω lam : ℝ} (hω : 0 < ω)
    (hlam : 0 < lam ∨ (0 ≤ lam ∧ ∀ i, σ i ≠ 0)) (k : Fin n) :
    0 < (Complex.I * (ω : ℂ) * surfAdmLayer n d σ μ ω lam k).re := by
  have hind : ∀ r : ℕ, ∀ j : Fin n, n - 1 - j.1 = r →
      0 < (Complex.I * (ω : ℂ) * surfAdmLayer n d σ μ ω lam j).re := by
    intro r
    induction r with
    | zero =>
      intro j hj
      have hj_last : ¬ j.1 + 1 < n := by omega
      rw [surfAdmLayer_last d σ μ ω lam hj_last, charAdmLayer_def]
      have hcond : 0 < lam ∨ σ j * μ j * ω ≠ 0 :=
        hlam.imp id fun ⟨_, hσ⟩ ↦ mul_ne_zero (mul_ne_zero (hσ j) (hμ j).ne') hω.ne'
      have hu_re := (propConst_re_pos_and_abs_im_le hcond).1
      have hμ_ne : (μ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hμ j).ne'
      have hω_ne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
      have heq : Complex.I * (ω : ℂ) * (propConst (σ j) (μ j) ω lam /
          (Complex.I * ((μ j * ω : ℝ) : ℂ))) = propConst (σ j) (μ j) ω lam / (μ j : ℂ) := by
        push_cast; field_simp [hμ_ne, hω_ne, Complex.I_ne_zero]
      rw [heq, Complex.div_ofReal_re]
      exact div_pos hu_re (hμ j)
    | succ r ih =>
      intro j hj
      have hj1 : j.1 + 1 < n := by omega
      rw [surfAdmLayer_step d σ μ ω lam hj1]
      have hnext := ih ⟨j.1 + 1, hj1⟩ (by dsimp; omega)
      have hcond : 0 < lam ∨ (0 ≤ lam ∧ σ j * μ j * ω ≠ 0) :=
        hlam.imp id fun ⟨hl, hσ⟩ ↦
          ⟨hl, mul_ne_zero (mul_ne_zero (hσ j) (hμ j).ne') hω.ne'⟩
      exact (re_I_mul_omega_mul_surfAdmStep_pos (hd ⟨j.1, by omega⟩) (hμ j) hω hcond hnext).2
  exact hind (n - 1 - k.1) k rfl

/-- Nonvanishing of the reflection-factor denominator `N₀(λ) + Y₀(λ) ≠ 0`. -/
theorem denom_reflFactorGen_ne_zero {n : ℕ} (hn : 0 < n) (d : Fin (n - 1) → ℝ)
    (hd : ∀ i, 0 < d i) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (σ μ : Fin n → ℝ) (hμ : ∀ i, 0 < μ i)
    {ω lam : ℝ} (hω : 0 < ω) (hlam : 0 < lam ∨ (0 ≤ lam ∧ ∀ i, σ i ≠ 0)) :
    charAdmAir μ₀ ω lam + surfAdmLayer n d σ μ ω lam ⟨0, hn⟩ ≠ 0 := by
  have hy := re_I_mul_omega_mul_surfAdmLayer_pos d hd σ μ hμ hω hlam ⟨0, hn⟩
  have hlam_nn : 0 ≤ lam := hlam.elim le_of_lt And.left
  have hair : Complex.I * (ω : ℂ) * charAdmAir μ₀ ω lam = ((lam / μ₀ : ℝ) : ℂ) := by
    rw [charAdmAir_def]
    have hμ₀_ne : (μ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ₀.ne'
    have hω_ne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
    push_cast; field_simp [hμ₀_ne, hω_ne, Complex.I_ne_zero]
  have hsum_re : 0 < (Complex.I * (ω : ℂ) *
      (charAdmAir μ₀ ω lam + surfAdmLayer n d σ μ ω lam ⟨0, hn⟩)).re := by
    rw [mul_add, Complex.add_re, hair, Complex.ofReal_re]
    exact add_pos_of_nonneg_of_pos (div_nonneg hlam_nn hμ₀.le) hy
  intro h0
  rw [h0, mul_zero, Complex.zero_re] at hsum_re
  exact lt_irrefl 0 hsum_re

/-- Uniform reflection-factor bound `‖reflFactorGen ... lam‖ ≤ 1` for `0 ≤ lam` (under `0 < lam`
or nonzero `σ`). -/
theorem norm_reflFactorGen_le_one_of_nonneg {n : ℕ} (hn : 0 < n) (d : Fin (n - 1) → ℝ)
    (hd : ∀ i, 0 < d i) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (σ μ : Fin n → ℝ) (hμ : ∀ i, 0 < μ i)
    {ω lam : ℝ} (hω : 0 < ω) (hlam : 0 < lam ∨ (0 ≤ lam ∧ ∀ i, σ i ≠ 0)) :
    ‖reflFactorGen n hn d μ₀ σ μ ω lam‖ ≤ 1 := by
  rw [reflFactorGen_def]
  set A : ℂ := Complex.I * (ω : ℂ) * charAdmAir μ₀ ω lam
  set B : ℂ := Complex.I * (ω : ℂ) * surfAdmLayer n d σ μ ω lam ⟨0, hn⟩
  have hIω_ne : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω.ne')
  have hrew : (charAdmAir μ₀ ω lam - surfAdmLayer n d σ μ ω lam ⟨0, hn⟩) /
      (charAdmAir μ₀ ω lam + surfAdmLayer n d σ μ ω lam ⟨0, hn⟩) =
      (A - B) / (A + B) := by
    dsimp [A, B]
    rw [← mul_sub, ← mul_add, mul_div_mul_left _ _ hIω_ne]
  have hA_eq : A = ((lam / μ₀ : ℝ) : ℂ) := by
    dsimp [A]; rw [charAdmAir_def]
    have hμ₀_ne : (μ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ₀.ne'
    have hω_ne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
    push_cast; field_simp [hμ₀_ne, hω_ne, Complex.I_ne_zero]
  have hA_nn : 0 ≤ A.re := by
    rw [hA_eq, Complex.ofReal_re]
    exact div_nonneg (hlam.elim le_of_lt And.left) hμ₀.le
  have hA_im : A.im = 0 := by rw [hA_eq, Complex.ofReal_im]
  have hB_pos : 0 < B.re :=
    re_I_mul_omega_mul_surfAdmLayer_pos d hd σ μ hμ hω hlam ⟨0, hn⟩
  have hns_le : Complex.normSq (A - B) ≤ Complex.normSq (A + B) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, hA_im]
    nlinarith [mul_nonneg hA_nn hB_pos.le]
  have hnorm_le : ‖A - B‖ ≤ ‖A + B‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    exact hns_le
  rw [hrew, norm_div]
  exact div_le_one_of_le₀ hnorm_le (norm_nonneg _)

/-- Uniform reflection-factor bound `‖reflFactorGen ... lam‖ ≤ 1` for every `0 < λ` and arbitrary
conductivity profile `σ : Fin n → ℝ`. -/
theorem norm_reflFactorGen_le_one {n : ℕ} (hn : 0 < n) (d : Fin (n - 1) → ℝ)
    (hd : ∀ i, 0 < d i) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (σ μ : Fin n → ℝ) (hμ : ∀ i, 0 < μ i)
    {ω lam : ℝ} (hω : 0 < ω) (hlam : 0 < lam) :
    ‖reflFactorGen n hn d μ₀ σ μ ω lam‖ ≤ 1 :=
  norm_reflFactorGen_le_one_of_nonneg hn d hd hμ₀ σ μ hμ hω (Or.inl hlam)

end Passivity

/-! ### Section 3: Integrability and global continuity -/

section IntegrabilityAndContinuity

/-- Membership of `λ² + i σ μ ω` in `Complex.slitPlane` whenever `0 < λ` or `σ μ ω ≠ 0`. -/
theorem propConst_mem_slitPlane {σ μ ω lam : ℝ} (h : 0 < lam ∨ σ * μ * ω ≠ 0) :
    (((lam ^ 2 : ℝ) : ℂ) + Complex.I * ((σ * μ * ω : ℝ) : ℂ)) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases h with hlam | hmul
  · left
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]
    exact sq_pos_of_pos hlam
  · right
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, one_mul, zero_mul, zero_add]
    exact hmul

/-- Joint continuity of `(σ, λ) ↦ propConst σ μ ω lam` on `{p | 0 < p.2 ∨ p.1 * μ * ω ≠ 0}`. -/
theorem continuousOn_propConst (μ ω : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ propConst p.1 μ ω p.2)
      {p : ℝ × ℝ | 0 < p.2 ∨ p.1 * μ * ω ≠ 0} := by
  intro p hp
  have hmap : ContinuousAt (fun q : ℝ × ℝ ↦
      ((q.2 ^ 2 : ℝ) : ℂ) + Complex.I * ((q.1 * μ * ω : ℝ) : ℂ)) p := by
    fun_prop
  have hcomp : ContinuousAt (fun q : ℝ × ℝ ↦
      (((q.2 ^ 2 : ℝ) : ℂ) + Complex.I * ((q.1 * μ * ω : ℝ) : ℂ)) ^ (1 / 2 : ℂ)) p :=
    ContinuousAt.comp (g := fun z : ℂ ↦ z ^ (1 / 2 : ℂ))
      (_root_.continuousAt_cpow_const (propConst_mem_slitPlane hp)) hmap
  refine hcomp.continuousWithinAt.congr (fun q _ ↦ ?_) ?_
  · rw [propConst_def]
  · rw [propConst_def]

/-- Joint continuity of `(σ, λ) ↦ surfAdmLayer n d σ μ ω lam k` on the locus where
`0 < λ` or `0 ≤ λ ∧ ∀ i, σ i ≠ 0`. -/
theorem continuousOn_surfAdmLayer {n : ℕ} (d : Fin (n - 1) → ℝ) (hd : ∀ i, 0 < d i)
    (μ : Fin n → ℝ) (hμ : ∀ i, 0 < μ i) {ω : ℝ} (hω : 0 < ω) (k : Fin n) :
    ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦ surfAdmLayer n d p.1 μ ω p.2 k)
      {p : (Fin n → ℝ) × ℝ | 0 < p.2 ∨ (0 ≤ p.2 ∧ ∀ i, p.1 i ≠ 0)} := by
  let S : Set ((Fin n → ℝ) × ℝ) := {p | 0 < p.2 ∨ (0 ≤ p.2 ∧ ∀ i, p.1 i ≠ 0)}
  have hsub : ∀ i : Fin n, ∀ p ∈ S, 0 < p.2 ∨ p.1 i * μ i * ω ≠ 0 := fun i p hp ↦
    hp.imp id fun ⟨_, hσ⟩ ↦ mul_ne_zero (mul_ne_zero (hσ i) (hμ i).ne') hω.ne'
  have hu_cont : ∀ i : Fin n,
      ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦ propConst (p.1 i) (μ i) ω p.2) S := by
    intro i
    have hp_cont : Continuous (fun p : (Fin n → ℝ) × ℝ ↦ (p.1 i, p.2)) :=
      ((continuous_apply i).comp continuous_fst).prodMk continuous_snd
    exact (continuousOn_propConst (μ i) ω).comp hp_cont.continuousOn fun p hp ↦ hsub i p hp
  have hn_cont : ∀ i : Fin n,
      ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦ charAdmLayer (p.1 i) (μ i) ω p.2) S := by
    intro i
    refine (hu_cont i).div continuousOn_const fun p _ ↦ ?_
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos (hμ i) hω).ne')
  have hind : ∀ r : ℕ, ∀ j : Fin n, n - 1 - j.1 = r →
      ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦ surfAdmLayer n d p.1 μ ω p.2 j) S := by
    intro r
    induction r with
    | zero =>
      intro j hj
      have hj_last : ¬ j.1 + 1 < n := by omega
      refine (hn_cont j).congr (fun p _ ↦ ?_)
      rw [surfAdmLayer_last d p.1 μ ω p.2 hj_last]
    | succ r ih =>
      intro j hj
      have hj1 : j.1 + 1 < n := by omega
      have hnext : ContinuousOn
          (fun p : (Fin n → ℝ) × ℝ ↦ surfAdmLayer n d p.1 μ ω p.2 ⟨j.1 + 1, hj1⟩) S :=
        ih ⟨j.1 + 1, hj1⟩ (by dsimp; omega)
      have harg_cont : ContinuousOn
          (fun p : (Fin n → ℝ) × ℝ ↦
            (d ⟨j.1, by omega⟩ : ℂ) * propConst (p.1 j) (μ j) ω p.2) S :=
        continuousOn_const.mul (hu_cont j)
      have htanh_cont : ContinuousOn
          (fun p : (Fin n → ℝ) × ℝ ↦
            Complex.tanh ((d ⟨j.1, by omega⟩ : ℂ) * propConst (p.1 j) (μ j) ω p.2)) S := by
        have hrew : (fun p : (Fin n → ℝ) × ℝ ↦
              Complex.tanh ((d ⟨j.1, by omega⟩ : ℂ) * propConst (p.1 j) (μ j) ω p.2)) =
            fun p ↦ Complex.sinh ((d ⟨j.1, by omega⟩ : ℂ) * propConst (p.1 j) (μ j) ω p.2) /
              Complex.cosh ((d ⟨j.1, by omega⟩ : ℂ) * propConst (p.1 j) (μ j) ω p.2) := by
          ext p; rw [Complex.tanh_eq_sinh_div_cosh]
        rw [hrew]
        refine (Complex.continuous_sinh.comp_continuousOn harg_cont).div
          (Complex.continuous_cosh.comp_continuousOn harg_cont) fun p hp ↦ ?_
        refine cosh_ne_zero_of_re_pos ?_
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_pos (hd ⟨j.1, by omega⟩) (propConst_re_pos_and_abs_im_le (hsub j p hp)).1
      have hnum : ContinuousOn
          (fun p : (Fin n → ℝ) × ℝ ↦
            surfAdmLayer n d p.1 μ ω p.2 ⟨j.1 + 1, hj1⟩ +
              charAdmLayer (p.1 j) (μ j) ω p.2 *
                Complex.tanh ((d ⟨j.1, by omega⟩ : ℂ) * propConst (p.1 j) (μ j) ω p.2)) S :=
        hnext.add ((hn_cont j).mul htanh_cont)
      have hden : ContinuousOn
          (fun p : (Fin n → ℝ) × ℝ ↦
            charAdmLayer (p.1 j) (μ j) ω p.2 +
              surfAdmLayer n d p.1 μ ω p.2 ⟨j.1 + 1, hj1⟩ *
                Complex.tanh ((d ⟨j.1, by omega⟩ : ℂ) * propConst (p.1 j) (μ j) ω p.2)) S :=
        (hn_cont j).add (hnext.mul htanh_cont)
      have hden_ne : ∀ p ∈ S,
          charAdmLayer (p.1 j) (μ j) ω p.2 +
            surfAdmLayer n d p.1 μ ω p.2 ⟨j.1 + 1, hj1⟩ *
              Complex.tanh ((d ⟨j.1, by omega⟩ : ℂ) * propConst (p.1 j) (μ j) ω p.2) ≠ 0 := by
        intro p hp
        have hy := re_I_mul_omega_mul_surfAdmLayer_pos d hd p.1 μ hμ hω hp ⟨j.1 + 1, hj1⟩
        have hcond : 0 < p.2 ∨ (0 ≤ p.2 ∧ p.1 j * μ j * ω ≠ 0) :=
          hp.imp id fun ⟨hl, hσ⟩ ↦
            ⟨hl, mul_ne_zero (mul_ne_zero (hσ j) (hμ j).ne') hω.ne'⟩
        exact (re_I_mul_omega_mul_surfAdmStep_pos (hd ⟨j.1, by omega⟩) (hμ j) hω hcond hy).1
      refine ((hn_cont j).mul (hnum.div hden hden_ne)).congr fun p _ ↦ ?_
      rw [surfAdmLayer_step d p.1 μ ω p.2 hj1, surfAdmStep_def]
      rfl
  exact hind (n - 1 - k.1) k rfl

/-- Joint continuity of `(σ, λ) ↦ reflFactorGen n hn d μ₀ σ μ ω lam` on the locus where
`0 < λ` or `0 ≤ λ ∧ ∀ i, σ i ≠ 0`. -/
theorem continuousOn_reflFactorGen {n : ℕ} (hn : 0 < n) (d : Fin (n - 1) → ℝ)
    (hd : ∀ i, 0 < d i) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (μ : Fin n → ℝ) (hμ : ∀ i, 0 < μ i)
    {ω : ℝ} (hω : 0 < ω) :
    ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦ reflFactorGen n hn d μ₀ p.1 μ ω p.2)
      {p : (Fin n → ℝ) × ℝ | 0 < p.2 ∨ (0 ≤ p.2 ∧ ∀ i, p.1 i ≠ 0)} := by
  have hair : ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦ charAdmAir μ₀ ω p.2)
      {p : (Fin n → ℝ) × ℝ | 0 < p.2 ∨ (0 ≤ p.2 ∧ ∀ i, p.1 i ≠ 0)} := by
    have hrew : (fun p : (Fin n → ℝ) × ℝ ↦ charAdmAir μ₀ ω p.2) =
        fun p ↦ (p.2 : ℂ) / (Complex.I * ((μ₀ * ω : ℝ) : ℂ)) := by
      ext p; rw [charAdmAir_def]
    rw [hrew]
    exact (Complex.continuous_ofReal.comp continuous_snd).continuousOn.div continuousOn_const
      fun _ _ ↦ mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hμ₀ hω).ne')
  have hsurf := continuousOn_surfAdmLayer d hd μ hμ hω ⟨0, hn⟩
  have hrew : (fun p : (Fin n → ℝ) × ℝ ↦ reflFactorGen n hn d μ₀ p.1 μ ω p.2) =
      fun p ↦ (charAdmAir μ₀ ω p.2 - surfAdmLayer n d p.1 μ ω p.2 ⟨0, hn⟩) /
        (charAdmAir μ₀ ω p.2 + surfAdmLayer n d p.1 μ ω p.2 ⟨0, hn⟩) := by
    ext p; rw [reflFactorGen_def]
  rw [hrew]
  exact (hair.sub hsurf).div (hair.add hsurf) fun p hp ↦
    denom_reflFactorGen_ne_zero hn d hd hμ₀ p.1 μ hμ hω hp

/-- Integrability of `x ^ k * exp (-c * x)` on `(0, ∞)` for any `k : ℕ` and `0 < c`. -/
theorem integrableOn_pow_mul_exp_neg_Ioi (k : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-c * x)) (Ioi (0 : ℝ)) volume := by
  have hbig : (fun x : ℝ ↦ x ^ k) =O[atTop] fun x : ℝ ↦ Real.exp ((c / 2) * x) := by
    have ho : (fun x : ℝ ↦ (c / 2 * x) ^ k) =o[atTop] fun x : ℝ ↦ Real.exp (c / 2 * x) :=
      Real.isLittleO_pow_exp_atTop.comp_tendsto (tendsto_id.const_mul_atTop (by positivity))
    have hpow : (fun x : ℝ ↦ x ^ k) =
        fun x : ℝ ↦ ((c / 2)⁻¹ ^ k) * (c / 2 * x) ^ k := by
      ext x; rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow, one_mul]
    rw [hpow]
    exact ho.isBigO.const_mul_left _
  have hloc : LocallyIntegrableOn (fun x : ℝ ↦ x ^ k) (Ici (0 : ℝ)) volume :=
    (continuous_pow k).continuousOn.locallyIntegrableOn measurableSet_Ici
  have hici : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * x) * x ^ k) (Ici (0 : ℝ)) volume :=
    integrableOn_exp_neg_mul_of_isBigO_exp hloc hbig (by linarith)
  exact (hici.congr_fun (fun x _ ↦ mul_comm _ _) measurableSet_Ici).mono_set Ioi_subset_Ici_self

/-- Integrability of the weighted FDEM Hankel integrand on `(0, ∞)`. -/
theorem integrableOn_fdemIntegrand {n : ℕ} (hn : 0 < n) (d : Fin (n - 1) → ℝ)
    (hd : ∀ i, 0 < d i) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (σ μ : Fin n → ℝ) (hμ : ∀ i, 0 < μ i)
    (ν : Fin 2) {h ω : ℝ} (hh : 0 < h) (hω : 0 < ω) (ρ : ℝ) :
    IntegrableOn (fun lam : ℝ ↦
      ((lam : ℂ) ^ (1 - ν.1)) * ((Real.exp (-2 * h * lam) : ℝ) : ℂ) *
        reflFactorGen n hn d μ₀ σ μ ω lam * (Real.besselJ (ν.1 : ℤ) (lam * ρ) : ℂ) *
        (lam : ℂ)) (Ioi (0 : ℝ)) volume := by
  refine integrableOn_hankelIntegrand ?_ ρ
  have hR_cont : ContinuousOn (fun lam : ℝ ↦ reflFactorGen n hn d μ₀ σ μ ω lam) (Ioi (0 : ℝ)) := by
    have hp : Continuous (fun lam : ℝ ↦ (σ, lam)) := continuous_const.prodMk continuous_id
    exact (continuousOn_reflFactorGen hn d hd hμ₀ μ hμ hω).comp hp.continuousOn
      fun lam hlam ↦ Or.inl hlam
  have hg_cont : ContinuousOn (fun lam : ℝ ↦
      (((lam : ℂ) ^ (1 - ν.1)) * ((Real.exp (-2 * h * lam) : ℝ) : ℂ) *
        reflFactorGen n hn d μ₀ σ μ ω lam) * (lam : ℂ)) (Ioi (0 : ℝ)) := by
    refine ((ContinuousOn.mul (ContinuousOn.mul ?_ ?_) hR_cont).mul ?_)
    · exact ((Complex.continuous_ofReal.pow (1 - ν.1))).continuousOn
    · exact (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    · exact Complex.continuous_ofReal.continuousOn
  have hmeas : AEStronglyMeasurable (fun lam : ℝ ↦
      (((lam : ℂ) ^ (1 - ν.1)) * ((Real.exp (-2 * h * lam) : ℝ) : ℂ) *
        reflFactorGen n hn d μ₀ σ μ ω lam) * (lam : ℂ)) (volume.restrict (Ioi (0 : ℝ))) :=
    hg_cont.aestronglyMeasurable measurableSet_Ioi
  have hdom : IntegrableOn (fun lam : ℝ ↦ lam ^ (2 - ν.1) * Real.exp (-2 * h * lam))
      (Ioi (0 : ℝ)) volume := by
    simpa [neg_mul] using integrableOn_pow_mul_exp_neg_Ioi (2 - ν.1) (by positivity : 0 < 2 * h)
  refine Integrable.mono' hdom hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam (hlam : 0 < lam)
  have hR_le : ‖reflFactorGen n hn d μ₀ σ μ ω lam‖ ≤ 1 :=
    norm_reflFactorGen_le_one hn d hd hμ₀ σ μ hμ hω hlam
  have hpow : lam ^ (1 - ν.1) * lam = lam ^ (2 - ν.1) := by
    have hν : ν.1 ≤ 1 := Nat.lt_succ_iff.mp ν.2
    rw [← pow_succ, show (1 - ν.1) + 1 = 2 - ν.1 by omega]
  have hnorm_eq : ‖(((lam : ℂ) ^ (1 - ν.1)) * ((Real.exp (-2 * h * lam) : ℝ) : ℂ) *
      reflFactorGen n hn d μ₀ σ μ ω lam) * (lam : ℂ)‖ =
      lam ^ (2 - ν.1) * Real.exp (-2 * h * lam) * ‖reflFactorGen n hn d μ₀ σ μ ω lam‖ := by
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam,
      abs_of_pos (Real.exp_pos _)]
    rw [← hpow]
    ring
  rw [hnorm_eq]
  exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg hlam.le _) (Real.exp_pos _).le) hR_le

/-- Global continuity of the 1D FDEM forward map `fdemVec cfg : (Fin cfg.n → ℝ) → MeasIdx cfg → ℂ`
on the entire parameter space `Fin cfg.n → ℝ`. -/
theorem continuous_fdemVec (cfg : FDEMDevice) : Continuous (fdemVec cfg) := by
  refine continuous_pi fun ⟨ν, t, l, s⟩ ↦ ?_
  have hcomp : (fun σ : Fin cfg.n → ℝ ↦ fdemVec cfg σ ⟨ν, t, l, s⟩) =
      fun σ : Fin cfg.n → ℝ ↦ -((cfg.ρ t : ℂ) ^ (3 - ν.1)) *
        ∫ lam in Ioi (0 : ℝ),
          ((lam : ℂ) ^ (1 - ν.1)) * ((Real.exp (-2 * cfg.h l * lam) : ℝ) : ℂ) *
            reflFactorGen cfg.n cfg.hn cfg.d cfg.μ₀ σ (fun _ ↦ cfg.μ₀) (cfg.ω s) lam *
            (Real.besselJ (ν.1 : ℤ) (lam * cfg.ρ t) : ℂ) * (lam : ℂ) := by
    ext σ
    rw [fdemVec_apply, fdemSingleGen_def, MeasureTheory.hankelTransform_def]
  rw [hcomp]
  refine Continuous.mul continuous_const ?_
  refine MeasureTheory.continuous_of_dominated
    (bound := fun lam : ℝ ↦ lam ^ (2 - ν.1) * Real.exp (-2 * cfg.h l * lam)) ?_ ?_ ?_ ?_
  · intro σ
    exact (integrableOn_fdemIntegrand cfg.hn cfg.d cfg.hd cfg.hμ₀ σ (fun _ ↦ cfg.μ₀)
      (fun _ ↦ cfg.hμ₀) ν (cfg.hh l) (cfg.hω s) (cfg.ρ t)).aestronglyMeasurable
  · intro σ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam (hlam : 0 < lam)
    have hR_le := norm_reflFactorGen_le_one cfg.hn cfg.d cfg.hd cfg.hμ₀ σ (fun _ ↦ cfg.μ₀)
      (fun _ ↦ cfg.hμ₀) (cfg.hω s) hlam
    have hJ_le := Real.abs_besselJ_int_le_one (ν.1 : ℤ) (lam * cfg.ρ t)
    have hpow : lam ^ (1 - ν.1) * lam = lam ^ (2 - ν.1) := by
      have hν : ν.1 ≤ 1 := Nat.lt_succ_iff.mp ν.2
      rw [← pow_succ, show (1 - ν.1) + 1 = 2 - ν.1 by omega]
    calc ‖((lam : ℂ) ^ (1 - ν.1)) * ((Real.exp (-2 * cfg.h l * lam) : ℝ) : ℂ) *
            reflFactorGen cfg.n cfg.hn cfg.d cfg.μ₀ σ (fun _ ↦ cfg.μ₀) (cfg.ω s) lam *
            (Real.besselJ (ν.1 : ℤ) (lam * cfg.ρ t) : ℂ) * (lam : ℂ)‖
        = (lam ^ (2 - ν.1) * Real.exp (-2 * cfg.h l * lam)) *
            (‖reflFactorGen cfg.n cfg.hn cfg.d cfg.μ₀ σ (fun _ ↦ cfg.μ₀) (cfg.ω s) lam‖ *
              |Real.besselJ (ν.1 : ℤ) (lam * cfg.ρ t)|) := by
          simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam,
            abs_of_pos (Real.exp_pos _)]
          rw [← hpow]
          ring
      _ ≤ (lam ^ (2 - ν.1) * Real.exp (-2 * cfg.h l * lam)) * (1 * 1) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hR_le hJ_le (abs_nonneg _) zero_le_one)
            (mul_nonneg (pow_nonneg hlam.le _) (Real.exp_pos _).le)
      _ = lam ^ (2 - ν.1) * Real.exp (-2 * cfg.h l * lam) := by ring
  · exact (integrableOn_pow_mul_exp_neg_Ioi (2 - ν.1)
      (mul_pos zero_lt_two (cfg.hh l))).congr_fun (fun lam _ ↦ by ring_nf) measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam (hlam : 0 < lam)
    have hR_cont : Continuous (fun σ : Fin cfg.n → ℝ ↦
        reflFactorGen cfg.n cfg.hn cfg.d cfg.μ₀ σ (fun _ ↦ cfg.μ₀) (cfg.ω s) lam) :=
      (continuousOn_reflFactorGen cfg.hn cfg.d cfg.hd cfg.hμ₀
        (fun _ ↦ cfg.μ₀) (fun _ ↦ cfg.hμ₀) (cfg.hω s)).comp_continuous
        (continuous_id.prodMk continuous_const) fun _ ↦ Or.inl hlam
    exact (Continuous.mul (Continuous.mul continuous_const hR_cont) continuous_const).mul
      continuous_const

/-- Global continuity of the 2D columnwise FDEM forward map `fdemDataMat cfg`. -/
theorem continuous_fdemDataMat (cfg : FDEMDevice) (N : ℕ) :
    Continuous (fdemDataMat cfg (N := N)) := by
  refine continuous_pi fun p ↦ continuous_pi fun j ↦ ?_
  have hcomp : (fun S : Matrix (Fin cfg.n) (Fin N) ℝ ↦ fdemDataMat cfg S p j) =
      fun S ↦ fdemVec cfg (realMatCol S j) p := by
    ext S; rw [fdemDataMat_apply]
  rw [hcomp]
  exact ((continuous_apply p).comp (continuous_fdemVec cfg)).comp (continuous_realMatCol j)

end IntegrabilityAndContinuity

/-! ### Section 4: Base-layer (`n = 1`) formulas, `fdemVec 0 = 0`, and non-vacuity witness -/

section BaseLayerAndWitness

/-- Homogeneous half-space (`n = 1`, `μ ≡ μ₀`) reflection factor identity
`R_{ω,0}(λ) = (λ - u₀(λ)) / (λ + u₀(λ))`. -/
theorem reflFactorGen_n_one (hn : 0 < 1) (d : Fin 0 → ℝ) {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (σ : Fin 1 → ℝ) {ω lam : ℝ} (hω : 0 < ω) :
    reflFactorGen 1 hn d μ₀ σ (fun _ ↦ μ₀) ω lam =
      ((lam : ℂ) - propConst (σ 0) μ₀ ω lam) / ((lam : ℂ) + propConst (σ 0) μ₀ ω lam) := by
  rw [reflFactorGen_def, surfAdmLayer_top_sub_one hn, charAdmAir_def, charAdmLayer_def]
  have hIμω_ne : Complex.I * ((μ₀ * ω : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hμ₀ hω).ne')
  have hfin : (⟨1 - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ : Fin 1) = 0 := Subsingleton.elim _ _
  rw [hfin, ← sub_div, ← add_div, div_div_div_cancel_right₀ hIμω_ne]

/-- Alternate algebraic form of the `n = 1` reflection factor:
`R_{ω,0}(λ) = -i σ₀ μ₀ ω / (λ + u₀(λ))²` whenever `0 < λ` or `σ₀ ≠ 0`. -/
theorem reflFactorGen_n_one_eq_div_sq (hn : 0 < 1) (d : Fin 0 → ℝ) {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (σ : Fin 1 → ℝ) {ω lam : ℝ} (hω : 0 < ω) (hlam : 0 < lam ∨ (0 ≤ lam ∧ σ 0 ≠ 0)) :
    reflFactorGen 1 hn d μ₀ σ (fun _ ↦ μ₀) ω lam =
      -Complex.I * ((σ 0 * μ₀ * ω : ℝ) : ℂ) / ((lam : ℂ) + propConst (σ 0) μ₀ ω lam) ^ 2 := by
  rw [reflFactorGen_n_one hn d hμ₀ σ hω]
  have hu_cond : 0 < lam ∨ σ 0 * μ₀ * ω ≠ 0 :=
    hlam.imp id fun ⟨_, hσ⟩ ↦ mul_ne_zero (mul_ne_zero hσ hμ₀.ne') hω.ne'
  have hu_re := (propConst_re_pos_and_abs_im_le hu_cond).1
  have hlam_nn : 0 ≤ lam := hlam.elim le_of_lt And.left
  have hadd_re : 0 < ((lam : ℂ) + propConst (σ 0) μ₀ ω lam).re := by
    simp only [Complex.add_re, Complex.ofReal_re]; linarith
  have hadd_ne : (lam : ℂ) + propConst (σ 0) μ₀ ω lam ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hadd_re; exact lt_irrefl 0 hadd_re
  have hnum : ((lam : ℂ) - propConst (σ 0) μ₀ ω lam) *
      ((lam : ℂ) + propConst (σ 0) μ₀ ω lam) = -Complex.I * ((σ 0 * μ₀ * ω : ℝ) : ℂ) := by
    rw [show ((lam : ℂ) - propConst (σ 0) μ₀ ω lam) *
        ((lam : ℂ) + propConst (σ 0) μ₀ ω lam) =
        (lam : ℂ) ^ 2 - propConst (σ 0) μ₀ ω lam ^ 2 by ring, propConst_sq]
    push_cast; ring
  calc ((lam : ℂ) - propConst (σ 0) μ₀ ω lam) / ((lam : ℂ) + propConst (σ 0) μ₀ ω lam)
      = (((lam : ℂ) - propConst (σ 0) μ₀ ω lam) * ((lam : ℂ) + propConst (σ 0) μ₀ ω lam)) /
          ((lam : ℂ) + propConst (σ 0) μ₀ ω lam) ^ 2 := by
        field_simp [hadd_ne]
    _ = -Complex.I * ((σ 0 * μ₀ * ω : ℝ) : ℂ) /
          ((lam : ℂ) + propConst (σ 0) μ₀ ω lam) ^ 2 := by rw [hnum]

private lemma propConst_zero_eq_ofReal {μ₀ ω lam : ℝ} (hlam : 0 < lam) :
    propConst 0 μ₀ ω lam = (lam : ℂ) := by
  have hmul : (propConst 0 μ₀ ω lam - (lam : ℂ)) * (propConst 0 μ₀ ω lam + (lam : ℂ)) = 0 := by
    rw [show (propConst 0 μ₀ ω lam - (lam : ℂ)) * (propConst 0 μ₀ ω lam + (lam : ℂ)) =
        propConst 0 μ₀ ω lam ^ 2 - (lam : ℂ) ^ 2 by ring, propConst_sq]
    simp
  have hadd_re : 0 < (propConst 0 μ₀ ω lam + (lam : ℂ)).re := by
    have := propConst_re_nonneg 0 μ₀ ω lam
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hadd_ne : propConst 0 μ₀ ω lam + (lam : ℂ) ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hadd_re; exact lt_irrefl 0 hadd_re
  exact sub_eq_zero.mp (mul_eq_zero.mp hmul |>.resolve_right hadd_ne)

/-- At zero conductivity `σ = 0`, the reflection factor vanishes identically for `λ > 0`. -/
theorem reflFactor_zero (cfg : FDEMDevice) {ω lam : ℝ} (hω : 0 < ω) (hlam : 0 < lam) :
    reflFactor cfg 0 ω lam = 0 := by
  rw [reflFactor_def, reflFactorGen_def]
  have hlayer : ∀ k : Fin cfg.n,
      surfAdmLayer cfg.n cfg.d 0 (fun _ ↦ cfg.μ₀) ω lam k = charAdmAir cfg.μ₀ ω lam := by
    have hind : ∀ r : ℕ, ∀ j : Fin cfg.n, cfg.n - 1 - j.1 = r →
        surfAdmLayer cfg.n cfg.d 0 (fun _ ↦ cfg.μ₀) ω lam j = charAdmAir cfg.μ₀ ω lam := by
      intro r
      induction r with
      | zero =>
        intro j hj
        have hj_last : ¬ j.1 + 1 < cfg.n := by omega
        rw [surfAdmLayer_last cfg.d 0 (fun _ ↦ cfg.μ₀) ω lam hj_last, charAdmLayer_def,
          charAdmAir_def, Pi.zero_apply, propConst_zero_eq_ofReal hlam]
      | succ r ih =>
        intro j hj
        have hj1 : j.1 + 1 < cfg.n := by omega
        rw [surfAdmLayer_step cfg.d 0 (fun _ ↦ cfg.μ₀) ω lam hj1]
        have hnext := ih ⟨j.1 + 1, hj1⟩ (by dsimp; omega)
        rw [hnext, surfAdmStep_def, Pi.zero_apply, charAdmLayer_def, charAdmAir_def,
          propConst_zero_eq_ofReal hlam]
        set N0 : ℂ := (lam : ℂ) / (Complex.I * ((cfg.μ₀ * ω : ℝ) : ℂ))
        set t : ℂ := Complex.tanh ((cfg.d ⟨j.1, by omega⟩ : ℂ) * (lam : ℂ))
        have hN0_ne : N0 ≠ 0 := by
          dsimp [N0]
          exact div_ne_zero (Complex.ofReal_ne_zero.mpr hlam.ne')
            (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos cfg.hμ₀ hω).ne'))
        have hden : 1 + t ≠ 0 := by
          have ht_real : t = (Real.tanh (cfg.d ⟨j.1, by omega⟩ * lam) : ℂ) := by
            dsimp [t]; rw [← Complex.ofReal_mul, ← Complex.ofReal_tanh]
          rw [ht_real]
          intro h0
          have hre := congrArg Complex.re h0
          simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
          linarith [Real.neg_one_lt_tanh (cfg.d ⟨j.1, by omega⟩ * lam)]
        have hquot : (N0 + N0 * t) / (N0 + N0 * t) = 1 :=
          div_self (by rw [← mul_one_add]; exact mul_ne_zero hN0_ne hden)
        dsimp only
        rw [hquot, mul_one]
    exact fun k ↦ hind (cfg.n - 1 - k.1) k rfl
  rw [hlayer ⟨0, cfg.hn⟩, sub_self, zero_div]

/-- At zero conductivity `σ = 0`, the 1D FDEM forward response vanishes identically:
`fdemVec cfg 0 = 0`. -/
@[simp]
theorem fdemVec_zero (cfg : FDEMDevice) : fdemVec cfg 0 = 0 := by
  ext ⟨ν, t, l, s⟩
  rw [fdemVec_apply, fdemSingleGen_def, Pi.zero_apply]
  have hzero : (fun lam : ℝ ↦ ((lam : ℂ) ^ (1 - ν.1)) * ((Real.exp (-2 * cfg.h l * lam) : ℝ) : ℂ) *
      reflFactorGen cfg.n cfg.hn cfg.d cfg.μ₀ 0 (fun _ ↦ cfg.μ₀) (cfg.ω s) lam) =ᵐ[
      volume.restrict (Ioi (0 : ℝ))] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
    have hR : reflFactorGen cfg.n cfg.hn cfg.d cfg.μ₀ 0 (fun _ ↦ cfg.μ₀) (cfg.ω s) lam = 0 :=
      reflFactor_zero cfg (cfg.hω s) hlam
    simp [hR]
  rw [MeasureTheory.hankelTransform_congr_ae hzero, MeasureTheory.hankelTransform_zero, mul_zero]

/-- At the zero conductivity matrix `S = 0`, `fdemDataMat cfg 0 = 0`. -/
@[simp]
theorem fdemDataMat_zero (cfg : FDEMDevice) (N : ℕ) :
    fdemDataMat cfg (0 : Matrix (Fin cfg.n) (Fin N) ℝ) = 0 := by
  ext p j
  rw [fdemDataMat_apply, realMatCol_zero, fdemVec_zero, Pi.zero_apply, Matrix.zero_apply]

private lemma reflFactorGen_n_one_neg_im_bounds (hn : 0 < 1) (d : Fin 0 → ℝ) {μ₀ : ℝ}
    (hμ₀ : 0 < μ₀) (σ : Fin 1 → ℝ) (hσ : 0 < σ 0) {ω lam : ℝ} (hω : 0 < ω) (hlam : 0 < lam) :
    0 < (-reflFactorGen 1 hn d μ₀ σ (fun _ ↦ μ₀) ω lam).im ∧
      (-reflFactorGen 1 hn d μ₀ σ (fun _ ↦ μ₀) ω lam).im ≤ 1 := by
  set c : ℝ := σ 0 * μ₀ * ω
  have hc_pos : 0 < c := mul_pos (mul_pos hσ hμ₀) hω
  set u := propConst (σ 0) μ₀ ω lam
  have hu_re := (propConst_re_pos_and_abs_im_le (σ := σ 0) (μ := μ₀) (ω := ω) (Or.inl hlam)).1
  have hu_im_pos : 0 < u.im := by
    have hsq := propConst_sq_im (σ 0) μ₀ ω lam
    nlinarith
  have hu_im_lt : u.im < u.re := by
    have hre_sq := propConst_sq_re (σ 0) μ₀ ω lam
    have : u.im ^ 2 < u.re ^ 2 := by nlinarith [sq_pos_of_pos hlam]
    nlinarith [hu_re, hu_im_pos]
  set z : ℂ := (lam : ℂ) + u
  have hz_re : z.im < z.re := by
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add]
    linarith
  have hz_im : 0 < z.im := by simpa [z] using hu_im_pos
  have hz_ne : z ≠ 0 := by intro h0; rw [h0, Complex.zero_im] at hz_im; exact lt_irrefl 0 hz_im
  have hR := reflFactorGen_n_one_eq_div_sq hn d hμ₀ σ hω (Or.inl hlam)
  have hz2_inv : (z ^ 2)⁻¹ = (starRingEnd ℂ z) ^ 2 / ((Complex.normSq z : ℝ) ^ 2 : ℂ) := by
    have hconj := Complex.mul_conj z
    have hns_ne : (Complex.normSq z : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hz_ne).ne'
    rw [eq_div_iff (pow_ne_zero 2 hns_ne), ← hconj]
    field_simp [hz_ne]
  have hw_eq : (-reflFactorGen 1 hn d μ₀ σ (fun _ ↦ μ₀) ω lam).im =
      c * (z.re ^ 2 - z.im ^ 2) / (Complex.normSq z) ^ 2 := by
    rw [hR]
    change (-(-Complex.I * ((σ 0 * μ₀ * ω : ℝ) : ℂ) / z ^ 2)).im = _
    rw [show -(-Complex.I * ((σ 0 * μ₀ * ω : ℝ) : ℂ) / z ^ 2) =
        Complex.I * ((σ 0 * μ₀ * ω : ℝ) : ℂ) / z ^ 2 by ring,
      div_eq_mul_inv, hz2_inv, ← mul_div_assoc]
    have hnorm_sq_real : ((Complex.normSq z : ℝ) ^ 2 : ℂ) =
        (((Complex.normSq z) ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hnorm_sq_real, Complex.div_ofReal_im]
    congr 1
    have hre_sq : ((starRingEnd ℂ z) ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
      simp [sq, Complex.mul_re]
    simp [Complex.mul_im, hre_sq, c]
  have hw_pos : 0 < (-reflFactorGen 1 hn d μ₀ σ (fun _ ↦ μ₀) ω lam).im := by
    rw [hw_eq]
    exact div_pos (mul_pos hc_pos (by nlinarith)) (pow_pos (Complex.normSq_pos.mpr hz_ne) 2)
  have hw_le : (-reflFactorGen 1 hn d μ₀ σ (fun _ ↦ μ₀) ω lam).im ≤ 1 := by
    have hnorm : ‖reflFactorGen 1 hn d μ₀ σ (fun _ ↦ μ₀) ω lam‖ ≤ 1 :=
      norm_reflFactorGen_le_one hn d (fun i ↦ Fin.elim0 i) hμ₀ σ (fun _ ↦ μ₀) (fun _ ↦ hμ₀)
        hω hlam
    have him := Complex.abs_im_le_norm (-reflFactorGen 1 hn d μ₀ σ (fun _ ↦ μ₀) ω lam)
    rw [norm_neg] at him
    exact (le_abs_self _).trans (him.trans hnorm)
  exact ⟨hw_pos, hw_le⟩

private lemma fdemSingleGen_n_one_im_eq (hn : 0 < 1) (d : Fin 0 → ℝ) {μ₀ : ℝ}
    (hμ₀ : 0 < μ₀) (σ : Fin 1 → ℝ) {h ω ρ : ℝ} (hh : 0 < h) (hω : 0 < ω) :
    (fdemSingleGen 1 hn d μ₀ 0 σ (fun _ ↦ μ₀) h ω ρ).im =
      ρ ^ 3 * ∫ lam in Ioi (0 : ℝ),
        (lam ^ 2 * Real.exp (-2 * h * lam) *
          (-reflFactorGen 1 hn d μ₀ σ (fun _ ↦ μ₀) ω lam).im) *
          Real.besselJ ((0 : ℤ) : ℝ) (ρ * lam) := by
  rw [fdemSingleGen_def, MeasureTheory.hankelTransform_def]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.sub_zero, Nat.cast_zero, pow_one,
    show (3 - 0 : ℕ) = 3 by rfl]
  have hpull : -((ρ : ℂ) ^ 3) * ∫ lam in Ioi (0 : ℝ),
      (lam : ℂ) * ((Real.exp (-2 * h * lam) : ℝ) : ℂ) *
        reflFactorGen 1 hn d μ₀ σ (fun _ ↦ μ₀) ω lam *
        (Real.besselJ ((0 : ℤ) : ℝ) (lam * ρ) : ℂ) * (lam : ℂ) =
      ((ρ ^ 3 : ℝ) : ℂ) * ∫ lam in Ioi (0 : ℝ),
        ((lam ^ 2 * Real.exp (-2 * h * lam) * Real.besselJ ((0 : ℤ) : ℝ) (ρ * lam) : ℝ) : ℂ) *
          (-reflFactorGen 1 hn d μ₀ σ (fun _ ↦ μ₀) ω lam) := by
    rw [← integral_const_mul, ← integral_const_mul]
    congr 1 with lam; rw [mul_comm lam ρ]; push_cast; ring
  have hint_neg : IntegrableOn (fun lam : ℝ ↦
      ((lam ^ 2 * Real.exp (-2 * h * lam) * Real.besselJ ((0 : ℤ) : ℝ) (ρ * lam) : ℝ) : ℂ) *
        (-reflFactorGen 1 hn d μ₀ σ (fun _ ↦ μ₀) ω lam)) (Ioi 0) volume := by
    refine ((integrableOn_fdemIntegrand hn d (fun i ↦ Fin.elim0 i) hμ₀ σ (fun _ ↦ μ₀)
      (fun _ ↦ hμ₀) 0 hh hω ρ).neg).congr_fun (fun lam _ ↦ ?_) measurableSet_Ioi
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.sub_zero, Nat.cast_zero, pow_one,
      Pi.neg_apply, mul_comm lam ρ]
    push_cast; ring
  have him_comm : (∫ lam in Ioi (0 : ℝ),
      ((lam ^ 2 * Real.exp (-2 * h * lam) * Real.besselJ ((0 : ℤ) : ℝ) (ρ * lam) : ℝ) : ℂ) *
        (-reflFactorGen 1 hn d μ₀ σ (fun _ ↦ μ₀) ω lam)).im =
      ∫ lam in Ioi (0 : ℝ), (lam ^ 2 * Real.exp (-2 * h * lam) *
        (-reflFactorGen 1 hn d μ₀ σ (fun _ ↦ μ₀) ω lam).im) *
        Real.besselJ ((0 : ℤ) : ℝ) (ρ * lam) := by
    rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint_neg]
    refine integral_congr_ae (ae_of_all _ fun lam ↦ ?_)
    simp only [Complex.imCLM_apply, Complex.im_ofReal_mul]; ring
  rw [hpull, Complex.im_ofReal_mul, him_comm]

/-- For a conductive half-space (`n = 1`, `0 < σ₀`), the imaginary part of the vertical-dipole
(`ν = 0`) FDEM response is strictly positive for small coil spacings `0 < ρ ≤ ρ₀`. -/
theorem fdemSingleGen_im_pos_of_small_rho_n_one (hn : 0 < 1) (d : Fin 0 → ℝ) {μ₀ : ℝ}
    (hμ₀ : 0 < μ₀) (σ : Fin 1 → ℝ) (hσ : 0 < σ 0) {h ω : ℝ} (hh : 0 < h) (hω : 0 < ω) :
    ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioc 0 ρ₀,
      0 < (fdemSingleGen 1 hn d μ₀ 0 σ (fun _ ↦ μ₀) h ω ρ).im := by
  let wIm : ℝ → ℝ := fun lam ↦ (-reflFactorGen 1 hn d μ₀ σ (fun _ ↦ μ₀) ω lam).im
  have hwIm : ∀ lam : ℝ, 0 < lam → 0 < wIm lam ∧ wIm lam ≤ 1 :=
    fun lam hlam ↦ reflFactorGen_n_one_neg_im_bounds hn d hμ₀ σ hσ hω hlam
  let W : ℝ → ℝ := fun lam ↦ lam ^ 2 * Real.exp (-2 * h * lam) * wIm lam
  have hW_cont : ContinuousOn W (Ioi (0 : ℝ)) := by
    have hR : ContinuousOn
        (fun lam : ℝ ↦ reflFactorGen 1 hn d μ₀ σ (fun _ ↦ μ₀) ω lam) (Ioi (0 : ℝ)) :=
      (continuousOn_reflFactorGen hn d (fun i ↦ Fin.elim0 i) hμ₀ (fun _ ↦ μ₀)
        (fun _ ↦ hμ₀) hω).comp ((continuous_const (y := σ)).prodMk continuous_id).continuousOn
        fun lam hlam ↦ Or.inl hlam
    exact ((continuous_pow 2).continuousOn.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (Complex.continuous_im.comp_continuousOn hR.neg)
  have hdom_all :
      IntegrableOn (fun lam : ℝ ↦ lam ^ 2 * Real.exp (-2 * h * lam)) (Ioi 0) volume := by
    simpa [neg_mul] using integrableOn_pow_mul_exp_neg_Ioi 2 (by positivity : 0 < 2 * h)
  have hW_int : IntegrableOn W (Ioi (0 : ℝ)) volume := by
    refine Integrable.mono' hdom_all (hW_cont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam (hlam : 0 < lam)
    have hnn : 0 ≤ W lam :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (hwIm lam hlam).1.le
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (hwIm lam hlam).2
  have hI₀_pos : 0 < ∫ lam in Ioi (0 : ℝ), W lam := by
    obtain ⟨lam₀, hlam₀, hmin⟩ := isCompact_Icc.exists_isMinOn
      (⟨(1 : ℝ), by norm_num, by norm_num⟩ : (Icc (1 : ℝ) 2).Nonempty)
      (hW_cont.mono fun x hx ↦ show (0 : ℝ) < x from lt_of_lt_of_le zero_lt_one hx.1)
    have hl0 : 0 < lam₀ := lt_of_lt_of_le zero_lt_one hlam₀.1
    have hm_pos : 0 < W lam₀ :=
      mul_pos (mul_pos (sq_pos_of_pos hl0) (Real.exp_pos _)) (hwIm lam₀ hl0).1
    have hle1 : ∫ _ in Ioc (1 : ℝ) 2, W lam₀ ≤ ∫ lam in Ioc (1 : ℝ) 2, W lam :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hW_int.mono_set fun x hx ↦ show (0 : ℝ) < x from lt_trans zero_lt_one hx.1)
        measurableSet_Ioc fun x hx ↦ hmin ⟨hx.1.le, hx.2⟩
    have hle2 : ∫ lam in Ioc (1 : ℝ) 2, W lam ≤ ∫ lam in Ioi (0 : ℝ), W lam :=
      setIntegral_mono_set hW_int (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (hwIm x hx).1.le)
        (Eventually.of_forall fun x hx ↦ show (0 : ℝ) < x from lt_trans zero_lt_one hx.1)
    have hval : ∫ _ in Ioc (1 : ℝ) 2, W lam₀ = W lam₀ := by
      simp [Real.volume_real_Ioc_of_le (by norm_num : (1 : ℝ) ≤ 2)]; norm_num
    linarith
  set I₀ : ℝ := ∫ lam in Ioi (0 : ℝ), W lam
  have hI₀_pos' : 0 < I₀ := hI₀_pos
  have htend_tail : Tendsto
      (fun L : ℝ ↦ ∫ lam in Ioi (0 : ℝ),
        (Ioi L).indicator (fun lam : ℝ ↦ lam ^ 2 * Real.exp (-2 * h * lam)) lam) atTop (𝓝 0) := by
    conv_rhs => rw [show (0 : ℝ) = ∫ _ in Ioi (0 : ℝ), (0 : ℝ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun L lam ↦ (Ioi L).indicator (fun lam : ℝ ↦ lam ^ 2 * Real.exp (-2 * h * lam)) lam)
      (f := fun _ : ℝ ↦ (0 : ℝ)) (l := atTop)
      (fun lam ↦ lam ^ 2 * Real.exp (-2 * h * lam))
      (Eventually.of_forall fun L ↦ hdom_all.aestronglyMeasurable.indicator measurableSet_Ioi)
      (Eventually.of_forall fun L ↦ Eventually.of_forall fun lam ↦ ?_) hdom_all ?_
    · rw [Real.norm_eq_abs]
      by_cases hL : lam ∈ Ioi L
      · rw [indicator_of_mem hL]
        exact le_of_eq (abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))
      · rw [indicator_of_notMem hL, abs_zero]
        exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam _
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioi_mem_atTop lam] with L hL
      rw [indicator_of_notMem (Set.notMem_Ioi.mpr hL.le)]
  obtain ⟨L, hL_tail, hL_pos⟩ :=
    ((htend_tail.eventually (Iic_mem_nhds (by linarith : 0 < I₀ / 4))).and
      (Ioi_mem_atTop (0 : ℝ))).exists
  have hJ0_at0 : Real.besselJ ((0 : ℤ) : ℝ) 0 = 1 := by
    rw [Real.besselJ_int_eq_integral]; simp [Real.pi_ne_zero]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp <| by
    have hcont : ContinuousAt (Real.besselJ ((0 : ℤ) : ℝ)) 0 :=
      (Real.continuous_besselJ_int 0).continuousAt
    rw [ContinuousAt, hJ0_at0] at hcont
    exact hcont.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  refine ⟨δ / (2 * L), div_pos hδ_pos (mul_pos two_pos hL_pos), fun ρ ⟨hρ_pos, hρ_le⟩ ↦ ?_⟩
  have hWJ_int : IntegrableOn
      (fun lam : ℝ ↦ W lam * Real.besselJ ((0 : ℤ) : ℝ) (ρ * lam)) (Ioi 0) volume := by
    refine Integrable.mono' hW_int (hW_int.aestronglyMeasurable.mul
      ((Real.continuous_besselJ_int 0).comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam (hlam : 0 < lam)
    have hnn : 0 ≤ W lam :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (hwIm lam hlam).1.le
    rw [norm_mul, Real.norm_of_nonneg hnn, Real.norm_eq_abs]
    exact mul_le_of_le_one_right hnn (Real.abs_besselJ_int_le_one 0 (ρ * lam))
  have hsplit : Ioi (0 : ℝ) = Ioc 0 L ∪ Ioi L := (Ioc_union_Ioi_eq_Ioi hL_pos.le).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) L) (Ioi L) := Ioc_disjoint_Ioi_same
  have hW_tail_le : ∫ lam in Ioi L, W lam ≤ I₀ / 4 := by
    have h1 : ∫ lam in Ioi L, W lam ≤ ∫ lam in Ioi L, lam ^ 2 * Real.exp (-2 * h * lam) := by
      refine setIntegral_mono_on (hW_int.mono_set fun x hx ↦ show (0 : ℝ) < x from hL_pos.trans hx)
        (hdom_all.mono_set fun x hx ↦ show (0 : ℝ) < x from hL_pos.trans hx) measurableSet_Ioi
        fun lam hlam ↦ mul_le_of_le_one_right
          (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (hwIm lam (hL_pos.trans hlam)).2
    have h2 : ∫ lam in Ioi L, lam ^ 2 * Real.exp (-2 * h * lam) = ∫ lam in Ioi (0 : ℝ),
        (Ioi L).indicator (fun lam ↦ lam ^ 2 * Real.exp (-2 * h * lam)) lam := by
      rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi hL_pos.le)]
    linarith
  have hW_head_ge : 3 / 4 * I₀ ≤ ∫ lam in Ioc 0 L, W lam := by
    have hsum : I₀ = (∫ lam in Ioc 0 L, W lam) + ∫ lam in Ioi L, W lam := by
      dsimp [I₀]; rw [hsplit]
      exact setIntegral_union hdisj measurableSet_Ioi (hW_int.mono_set Ioc_subset_Ioi_self)
        (hW_int.mono_set fun x hx ↦ show (0 : ℝ) < x from hL_pos.trans hx)
    linarith only [hsum, hW_tail_le]
  have hhead_ge : 3 / 8 * I₀ ≤ ∫ lam in Ioc 0 L, W lam * Real.besselJ ((0 : ℤ) : ℝ) (ρ * lam) := by
    have h1 : (1 / 2 : ℝ) * ∫ lam in Ioc 0 L, W lam ≤
        ∫ lam in Ioc 0 L, W lam * Real.besselJ ((0 : ℤ) : ℝ) (ρ * lam) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on ((hW_int.mono_set Ioc_subset_Ioi_self).const_mul _)
        (hWJ_int.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun lam hlam ↦ ?_
      have hJ : 1 / 2 ≤ Real.besselJ ((0 : ℤ) : ℝ) (ρ * lam) := by
        refine hδ ?_
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (mul_pos hρ_pos hlam.1)]
        calc ρ * lam ≤ (δ / (2 * L)) * L :=
              mul_le_mul hρ_le hlam.2 hlam.1.le (div_pos hδ_pos (mul_pos two_pos hL_pos)).le
          _ = δ / 2 := by field_simp [hL_pos.ne']
          _ < δ := half_lt_self hδ_pos
      have hW_nn : 0 ≤ W lam := mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
        (hwIm lam hlam.1).1.le
      nlinarith
    linarith only [h1, hW_head_ge]
  have htail_ge : -(I₀ / 4) ≤ ∫ lam in Ioi L, W lam * Real.besselJ ((0 : ℤ) : ℝ) (ρ * lam) := by
    refine (neg_le_neg hW_tail_le).trans ?_
    rw [← integral_neg]
    refine setIntegral_mono_on
      (hW_int.mono_set fun x hx ↦ show (0 : ℝ) < x from hL_pos.trans hx).neg
      (hWJ_int.mono_set fun x hx ↦ show (0 : ℝ) < x from hL_pos.trans hx)
      measurableSet_Ioi fun lam hlam ↦ ?_
    have hW_nn : 0 ≤ W lam := mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      (hwIm lam (hL_pos.trans hlam)).1.le
    have hJ_ge : -1 ≤ Real.besselJ ((0 : ℤ) : ℝ) (ρ * lam) :=
      (abs_le.mp (Real.abs_besselJ_int_le_one 0 _)).1
    nlinarith
  have htot : I₀ / 8 ≤ ∫ lam in Ioi (0 : ℝ), W lam * Real.besselJ ((0 : ℤ) : ℝ) (ρ * lam) := by
    have hsum : ∫ lam in Ioi (0 : ℝ), W lam * Real.besselJ ((0 : ℤ) : ℝ) (ρ * lam) =
        (∫ lam in Ioc 0 L, W lam * Real.besselJ ((0 : ℤ) : ℝ) (ρ * lam)) +
          ∫ lam in Ioi L, W lam * Real.besselJ ((0 : ℤ) : ℝ) (ρ * lam) := by
      rw [hsplit]
      exact setIntegral_union hdisj measurableSet_Ioi (hWJ_int.mono_set Ioc_subset_Ioi_self)
        (hWJ_int.mono_set fun x hx ↦ show (0 : ℝ) < x from hL_pos.trans hx)
    rw [hsum, show I₀ / 8 = 3 / 8 * I₀ + -(I₀ / 4) by ring]
    exact add_le_add hhead_ge htail_ge
  rw [fdemSingleGen_n_one_im_eq hn d hμ₀ σ hh hω]
  exact mul_pos (pow_pos hρ_pos 3) (lt_of_lt_of_le (div_pos hI₀_pos' (by norm_num)) htot)

/-- For a 2-layer configuration with equal conductivities `(c, c)` and arbitrary positive upper
layer thickness `d 0 > 0`, Wait's surface-admittance recursion collapses identically to the
1-layer half-space reflection factor. -/
theorem reflFactorGen_two_const (hn2 : 0 < 2) (hn1 : 0 < 1) (d : Fin 1 → ℝ)
    (hd : ∀ i, 0 < d i) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (c : ℝ) {ω lam : ℝ}
    (hω : 0 < ω) (hlam : 0 < lam) :
    reflFactorGen 2 hn2 d μ₀ (fun _ ↦ c) (fun _ ↦ μ₀) ω lam =
      reflFactorGen 1 hn1 Fin.elim0 μ₀ (fun _ ↦ c) (fun _ ↦ μ₀) ω lam := by
  rw [reflFactorGen_def, reflFactorGen_def]
  have h1 : surfAdmLayer 2 d (fun _ ↦ c) (fun _ ↦ μ₀) ω lam ⟨1, by norm_num⟩ =
      charAdmLayer c μ₀ ω lam :=
    surfAdmLayer_last (n := 2) (k := ⟨1, by norm_num⟩) d _ _ _ _ (by dsimp; omega)
  have h0 : surfAdmLayer 2 d (fun _ ↦ c) (fun _ ↦ μ₀) ω lam ⟨0, hn2⟩ =
      charAdmLayer c μ₀ ω lam := by
    rw [surfAdmLayer_step (n := 2) d _ _ _ _ (k := ⟨0, hn2⟩) (by norm_num)]
    change surfAdmStep (d 0) c μ₀ ω lam
      (surfAdmLayer 2 d (fun _ ↦ c) (fun _ ↦ μ₀) ω lam ⟨1, by norm_num⟩) = _
    rw [h1]
    have hpas : 0 < (Complex.I * (ω : ℂ) * charAdmLayer c μ₀ ω lam).re := by
      have hl1 := re_I_mul_omega_mul_surfAdmLayer_pos Fin.elim0 (fun i ↦ Fin.elim0 i)
        (fun _ : Fin 1 ↦ c) (fun _ : Fin 1 ↦ μ₀) (fun _ ↦ hμ₀) hω (Or.inl hlam) ⟨0, hn1⟩
      rwa [surfAdmLayer_last (n := 1) (k := ⟨0, hn1⟩) Fin.elim0 _ _ _ _ (by dsimp; omega)] at hl1
    rw [surfAdmStep_def]; dsimp only
    rw [div_self (re_I_mul_omega_mul_surfAdmStep_pos (σ := c) (hd 0) hμ₀ hω
      (Or.inl hlam) hpas).1, mul_one]
  rw [show (⟨0, hn2⟩ : Fin 2) = ⟨0, hn2⟩ from rfl, h0,
    surfAdmLayer_last (n := 1) (k := ⟨0, hn1⟩) Fin.elim0 _ _ _ _ (by dsimp; omega)]

/-- For a 2-layer configuration with homogeneous conductivity `(c, c)` and positive upper layer
thickness `d 0 > 0`, `fdemSingleGen` coincides with the 1-layer half-space response. -/
theorem fdemSingleGen_two_const (hn2 : 0 < 2) (hn1 : 0 < 1) (d : Fin 1 → ℝ)
    (hd : ∀ i, 0 < d i) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (ν : Fin 2) (c h ω ρ : ℝ)
    (hω : 0 < ω) :
    fdemSingleGen 2 hn2 d μ₀ ν (fun _ ↦ c) (fun _ ↦ μ₀) h ω ρ =
      fdemSingleGen 1 hn1 Fin.elim0 μ₀ ν (fun _ ↦ c) (fun _ ↦ μ₀) h ω ρ := by
  rw [fdemSingleGen_def, fdemSingleGen_def]
  refine congrArg (-((ρ : ℂ) ^ (3 - ν.1)) * ·) (MeasureTheory.hankelTransform_congr_ae ?_ ρ)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
  rw [reflFactorGen_two_const hn2 hn1 d hd hμ₀ c hω hlam]

/-- Joint non-vacuity and non-constancy witness on a multi-layer (`cfg.n = 2`) physical
`FDEMDevice` (using `vacuumPermeability`): there exists a strictly positive conductivity profile
`σ ∈ colConePos cfg.n` such that `fdemVec cfg 0 = 0` while `fdemVec cfg σ ≠ 0`. -/
theorem exists_fdemVec_ne_zero :
    ∃ (cfg : FDEMDevice) (σ : Fin cfg.n → ℝ),
      cfg.n = 2 ∧ cfg.μ₀ = vacuumPermeability ∧
      σ ∈ colConePos cfg.n ∧ fdemVec cfg 0 = 0 ∧ fdemVec cfg σ ≠ 0 := by
  obtain ⟨ρ₀, hρ₀_pos, hpos⟩ := fdemSingleGen_im_pos_of_small_rho_n_one Nat.zero_lt_one Fin.elim0
    vacuumPermeability_pos (fun _ ↦ 1) zero_lt_one zero_lt_one zero_lt_one
  let cfg : FDEMDevice :=
    { n := 2
      hn := Nat.zero_lt_two
      mρ := 1
      mh := 1
      mω := 1
      d := fun _ ↦ 1
      hd := fun _ ↦ zero_lt_one
      μ₀ := vacuumPermeability
      hμ₀ := vacuumPermeability_pos
      ρ := fun _ ↦ ρ₀
      hρ := fun _ ↦ hρ₀_pos
      h := fun _ ↦ 1
      hh := fun _ ↦ zero_lt_one
      ω := fun _ ↦ 1
      hω := fun _ ↦ zero_lt_one }
  refine ⟨cfg, fun _ ↦ 1, rfl, rfl, fun _ ↦ zero_lt_one, fdemVec_zero cfg, ?_⟩
  intro h0
  have him := hpos ρ₀ ⟨hρ₀_pos, le_rfl⟩
  have hval := congrArg (fun f : MeasIdx cfg → ℂ ↦ (f (0, 0, 0, 0)).im) h0
  simp only [fdemVec_apply, Pi.zero_apply, Complex.zero_im] at hval
  change (fdemSingleGen 2 Nat.zero_lt_two (fun _ ↦ 1) vacuumPermeability 0 (fun _ ↦ 1)
    (fun _ ↦ vacuumPermeability) 1 1 ρ₀).im = 0 at hval
  rw [fdemSingleGen_two_const Nat.zero_lt_two Nat.zero_lt_one (fun _ ↦ 1)
    (fun _ ↦ zero_lt_one) vacuumPermeability_pos 0 1 1 1 ρ₀ zero_lt_one] at hval
  linarith

end BaseLayerAndWitness

end Papers.arxiv_2107_00384

end

end
