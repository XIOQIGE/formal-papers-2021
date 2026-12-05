module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Pirjol, "Growth rate of a stochastic
   growth process driven by an exponential Ornstein-Uhlenbeck process", arXiv:2106.11874 (v1),
   https://arxiv.org/abs/2106.11874, DOI: https://doi.org/10.1063/5.0065342. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11874.StochasticGrowth
public import Papers.arxiv_2106_11874.VariationalFunctional
public import Papers.arxiv_2106_11874.KacIntegralEquations
public import Papers.arxiv_2106_11874.MeanFieldPhaseTransition

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Formalization Counterexamples for Source Statement Discrepancies

Provides self-contained Lean 4 counterexamples on the canonical carriers of `arXiv:2106.11874v1`
(`paper.tex`) for five minor statement discrepancies identified
during formalization (see `README.md#formalization-notes`).

## Main declarations

* `Papers.arxiv_2106_11874.erratum_sumrho_degree`: counterexample at `n = 2, ρ = 1` to the
  degree `n - 1` upper summation limit in `` (`paper.tex:199-203`).
* `Papers.arxiv_2106_11874.erratum_UBweak`: counterexample at `(a, ρ, β) = (1, 1, 10000)` to
  `k(a) * β + log(ρ + 1) > \bar{λ}(ρ, β)` in `` (`paper.tex:576-586`).
* `Papers.arxiv_2106_11874.erratum_propKac_odd_branch`: counterexample at `a = 1` exhibiting an
  odd eigenfunction `sin(a * y * (x - 1/2))` of Proposition 6 (``,
  `paper.tex:621-633`) whose parameter `y ∈ (π, 2π)` does not satisfy `y * tan(a * y / 2) = 1`.
* `Papers.arxiv_2106_11874.erratum_LEV2_missing_square`: counterexample at `a = 1` to the
  unsquared denominator `a^2 (1 + y_0^{(2)}(a))` in `` (`paper.tex:713`).
* `Papers.arxiv_2106_11874.erratum_propCW_strict_ineq`: counterexample at `k = 1, β = 3, ρ = 1`
  to strict inequality `x_1 < x_2` for all `β > 2 / k` in Proposition 8(i) (``,
  `paper.tex:798-811`).

## Source correspondence

* `paper.tex` (`arXiv:2106.11874v1`):
  - Section 2 (``, lines 199–203)
  - Section 4 (``, lines 576–586)
  - Section 4.1 (Proposition 6 ``, lines 621–633; ``, line 713)
  - Section 4.3 (Proposition 8 ``, lines 798–811)

## Formalization Notes

All five theorems in this module are compiling counterexamples for the discrepancies documented
in `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Papers.arxiv_2106_11874

/-- For `n = 2, ρ = 1` and the stationary Ornstein–Uhlenbeck process (`γ = 1, σ = 1, τ = 1`),
the truncated degree-`n - 1` polynomial sum `∑_{k=0}^{n-1} ρ^k Z_k(n)` omits the positive
`k = n` term and differs from `M_n = E[x_n]`. -/
theorem erratum_sumrho_degree :
    ∃ (n : ℕ) (ρ : ℝ), 2 ≤ n ∧ 0 < ρ ∧
      (∫ ω, ouGrowthProcess ρ (stationaryOU1D 1 1) (stationaryOU1DMeasure 1 1) 1 n ω
        ∂(stationaryOU1DMeasure 1 1)) ≠
      ∑ k ∈ Finset.range n, ρ ^ k * ∑ u ∈ (Finset.range n).powersetCard k,
        Real.exp (∑ i ∈ u, ∑ j ∈ u with i < j,
          cov[stationaryOU1D 1 1 ((i : ℝ≥0) * 1), stationaryOU1D 1 1 ((j : ℝ≥0) * 1);
            stationaryOU1DMeasure 1 1]) := by
  refine ⟨2, 1, le_rfl, zero_lt_one, ?_⟩
  rw [integral_ouGrowthProcess_eq_powersetCard (isGaussianProcess_stationaryOU1D 1 1)
    (fun s ↦ integral_stationaryOU1D zero_lt_one 1 s) 1 1 2, Finset.sum_range_succ]
  have hpos : 0 < (1 : ℝ) ^ 2 * ∑ u ∈ (Finset.range 2).powersetCard 2,
      Real.exp (∑ i ∈ u, ∑ j ∈ u with i < j,
        cov[stationaryOU1D 1 1 ((i : ℝ≥0) * 1), stationaryOU1D 1 1 ((j : ℝ≥0) * 1);
          stationaryOU1DMeasure 1 1]) := by
    refine mul_pos (by norm_num) (Finset.sum_pos (fun u _ ↦ Real.exp_pos _) ?_)
    exact ⟨Finset.range 2, Finset.mem_powersetCard.mpr ⟨Finset.Subset.rfl, Finset.card_range 2⟩⟩
  linarith

private lemma sin_ge_sub_cube_div_six {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have hd3 : ∀ t : ℝ, HasDerivAt (fun u ↦ Real.sin u - (u - u ^ 3 / 6))
      (Real.cos t - (1 - t ^ 2 / 2)) t := fun t ↦
    ((Real.hasDerivAt_sin t).fun_sub
      ((hasDerivAt_id t).fun_sub ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by simp; ring)
  have hd2 : ∀ t : ℝ, HasDerivAt (fun u ↦ Real.cos u - (1 - u ^ 2 / 2)) (t - Real.sin t) t :=
    fun t ↦ ((Real.hasDerivAt_cos t).fun_sub
      ((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv
      (by simp; ring)
  have hd1 : ∀ t : ℝ, HasDerivAt (fun u ↦ u - Real.sin u) (1 - Real.cos t) t :=
    fun t ↦ (hasDerivAt_id t).fun_sub (Real.hasDerivAt_sin t)
  have h1 : ∀ t ∈ Ici (0 : ℝ), 0 ≤ t - Real.sin t := fun t ht ↦ by
    have hm : MonotoneOn (fun u ↦ u - Real.sin u) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
        (fun u _ ↦ (hd1 u).differentiableAt.differentiableWithinAt)
        fun u _ ↦ by rw [(hd1 u).deriv]; linarith [Real.cos_le_one u]
    simpa using hm (mem_Ici.mpr le_rfl) ht ht
  have h2 : ∀ t ∈ Ici (0 : ℝ), 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := fun t ht ↦ by
    have hm : MonotoneOn (fun u ↦ Real.cos u - (1 - u ^ 2 / 2)) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
        (fun u _ ↦ (hd2 u).differentiableAt.differentiableWithinAt)
        fun u hu ↦ by
          rw [interior_Ici] at hu; rw [(hd2 u).deriv]; exact h1 u (Ioi_subset_Ici_self hu)
    simpa using hm (mem_Ici.mpr le_rfl) ht ht
  have hm3 : MonotoneOn (fun u ↦ Real.sin u - (u - u ^ 3 / 6)) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun u _ ↦ (hd3 u).differentiableAt.differentiableWithinAt)
      fun u hu ↦ by
        rw [interior_Ici] at hu; rw [(hd3 u).deriv]; exact h2 u (Ioi_subset_Ici_self hu)
  have h0 := hm3 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  simp only [Real.sin_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div] at h0
  linarith

private lemma cos_le_quartic {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun u ↦ 1 - u ^ 2 / 2 + u ^ 4 / 24 - Real.cos u)
      (Real.sin t - (t - t ^ 3 / 6)) t := fun t ↦
    ((((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).fun_add
      ((hasDerivAt_pow 4 t).div_const 24)).fun_sub (Real.hasDerivAt_cos t)).congr_deriv
      (by simp; ring)
  have hm : MonotoneOn (fun u ↦ 1 - u ^ 2 / 2 + u ^ 4 / 24 - Real.cos u) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt)
      fun u hu ↦ by
        rw [interior_Ici] at hu; rw [(hd u).deriv]; linarith [sin_ge_sub_cube_div_six hu.le]
  have h0 := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero, add_zero,
    Real.cos_zero, sub_self] at h0
  linarith

private lemma kacRoot1_one_lt : kacRoot1 1 < 131 / 100 := by
  have hy_spec := kacRoot1_spec zero_lt_one
  rw [one_mul, div_one] at hy_spec
  by_contra hle; rw [not_lt] at hle
  let g : ℝ → ℝ := fun y ↦ y * Real.sin (y / 2) - Real.cos (y / 2)
  have hg_deriv : ∀ y : ℝ, HasDerivAt g
      ((3 / 2 : ℝ) * Real.sin (y / 2) + (1 / 2 : ℝ) * y * Real.cos (y / 2)) y := fun y ↦
    let harg := (hasDerivAt_id y).div_const 2
    (((hasDerivAt_id y).fun_mul harg.sin).fun_sub harg.cos).congr_deriv (by dsimp only [id]; ring)
  have hg_mono : StrictMonoOn g (Icc (131 / 100) (kacRoot1 1)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop : Continuous g).continuousOn ?_
    intro y hy; rw [interior_Icc] at hy; rw [(hg_deriv y).deriv]
    have hy_gt : 0 < y / 2 := by linarith [hy.1]
    have hy_lt : y / 2 < Real.pi / 2 := by linarith [hy.2, hy_spec.1.2]
    have hcos_y : 0 < Real.cos (y / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hy_lt⟩
    have hsin_y : 0 < Real.sin (y / 2) :=
      Real.sin_pos_of_pos_of_lt_pi hy_gt (hy_lt.trans (by linarith [Real.pi_pos]))
    have hy0 : 0 < y := by linarith [hy.1]
    positivity
  have hgt_zero : 0 < g (131 / 100) := by
    dsimp only [g]
    have hs := sin_ge_sub_cube_div_six (show (0 : ℝ) ≤ (131 / 100) / 2 by norm_num)
    have hc := cos_le_quartic (show (0 : ℝ) ≤ (131 / 100) / 2 by norm_num)
    nlinarith
  have hmono_le := hg_mono.monotoneOn (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
  have hg_root : g (kacRoot1 1) = 0 := sub_eq_zero.mpr hy_spec.2
  linarith

/-- For `a = 1, ρ = 1, β = 10000`, `k(a) * β + log(ρ + 1) < \bar{λ}(ρ, β)` because
`λ_0(1) > k(1)`. -/
theorem erratum_UBweak :
    ∃ a ρ β : ℝ, 0 < a ∧ 0 < ρ ∧ 0 < β ∧
      ouMeanKernel1 a * β + Real.log (ρ + 1) < lyapunovVdW (kacEigenvalue1 a) ρ β := by
  refine ⟨1, 1, 10000, zero_lt_one, zero_lt_one, by norm_num, ?_⟩
  have hk1 : ouMeanKernel1 1 = Real.exp (-1) := by
    rw [ouMeanKernel1_eq one_ne_zero]; norm_num
  have hk1_lt : ouMeanKernel1 1 < 10000000000 / 27182818283 := by
    have hinv : (Real.exp 1)⁻¹ < (2.7182818283 : ℝ)⁻¹ :=
      (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num)).mpr Real.exp_one_gt_d9
    rw [hk1, Real.exp_neg]
    linarith
  have hy_pos : 0 < kacRoot1 1 := (kacRoot1_spec zero_lt_one).1.1
  have hy_lt : kacRoot1 1 < 131 / 100 := kacRoot1_one_lt
  have hlam_gt : 10000 / 27161 < kacEigenvalue1 1 := by
    rw [kacEigenvalue1_def]
    have h1 : 1 / (1 * (1 + (131 / 100 : ℝ) ^ 2)) < 1 / (1 ^ 2 * (1 + kacRoot1 1 ^ 2)) :=
      div_lt_div_of_pos_left zero_lt_one (by positivity) (by nlinarith)
    linarith
  have hvdw_ge : kacEigenvalue1 1 * 10000 ≤ lyapunovVdW (kacEigenvalue1 1) 1 10000 := by
    have h1 := vdwObjective_le_lyapunovVdW (k := kacEigenvalue1 1) (ρ := 1) (β := 10000)
      (x := 1) ⟨zero_le_one, le_rfl⟩
    simpa [vdwObjective_one] using h1
  have hlog2_lt : Real.log (1 + 1 : ℝ) < 1 := by
    rw [show (1 + 1 : ℝ) = 2 by norm_num, Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have h1 : ouMeanKernel1 1 * 10000 < 3679 := by linarith
  have h2 : (3681 : ℝ) < kacEigenvalue1 1 * 10000 := by
    have hmul := mul_lt_mul_of_pos_right hlam_gt (by norm_num : (0 : ℝ) < 10000)
    have hmul2 := mul_lt_mul_of_pos_left hmul (by norm_num : (0 : ℝ) < 27161)
    ring_nf at hmul2
    linarith
  linarith

/-- For `a = 1`, there exists an odd eigenfunction `sin(a * y * (x - 1/2))` of
`∫_0^1 exp(-a * |y - x|) f(y) dy = η f(x)` with eigenvalue `η = 2 / (a * (1 + y^2))`
whose wavenumber `y ∈ (π, 2π)` satisfies `tan(y / 2) = -y` (`y * tan(y / 2) = -y^2 ≠ 1`). -/
theorem erratum_propKac_odd_branch :
    ∃ (y : ℝ), 0 < y ∧
      (∃ f, IsKernelEigenpair (fun u v ↦ Real.exp (-1 * |u - v|)) f (2 / (1 * (1 + y ^ 2)))) ∧
      y * Real.tan (1 * y / 2) ≠ 1 := by
  let g : ℝ → ℝ := fun y ↦ Real.sin (y / 2) + y * Real.cos (y / 2)
  have hg_cont : Continuous g := by fun_prop
  have hgl : g Real.pi = 1 := by
    simp [g, Real.sin_pi_div_two, Real.cos_pi_div_two]
  have hgr : g (2 * Real.pi) = -(2 * Real.pi) := by
    simp [g, show 2 * Real.pi / 2 = Real.pi by ring, Real.sin_pi, Real.cos_pi]
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc' (by linarith [Real.pi_pos])
    hg_cont.continuousOn (⟨by linarith [Real.pi_pos], by linarith⟩ :
      (0 : ℝ) ∈ Icc (g (2 * Real.pi)) (g Real.pi))
  have hy_pos : 0 < y := lt_of_lt_of_le Real.pi_pos hy_mem.1
  have heig : ∃ f, IsKernelEigenpair (fun u v ↦ Real.exp (-1 * |u - v|)) f
      (2 / (1 * (1 + y ^ 2))) :=
    (propKac1_eigenpair_iff zero_lt_one).mpr
      ⟨y, hy_pos, rfl, Or.inr (by simpa [one_mul] using hy_eq)⟩
  refine ⟨y, hy_pos, heig, ?_⟩
  have hcos_ne : Real.cos (y / 2) ≠ 0 := fun hcos0 ↦ by
    have hsin0 : Real.sin (y / 2) = 0 := by
      dsimp only [g] at hy_eq; rw [hcos0, mul_zero, add_zero] at hy_eq; exact hy_eq
    have hid := Real.sin_sq_add_cos_sq (y / 2)
    rw [hsin0, hcos0] at hid; norm_num at hid
  rw [one_mul, Real.tan_eq_sin_div_cos]
  intro h1
  have hmul : y * Real.sin (y / 2) = Real.cos (y / 2) := by
    have hdiv := (div_eq_iff hcos_ne).mp (by simpa [mul_div_assoc'] using h1)
    linarith
  dsimp only [g] at hy_eq
  have hzero : (y ^ 2 + 1) * Real.cos (y / 2) = 0 := by linear_combination y * hy_eq - hmul
  exact hcos_ne ((mul_eq_zero.mp hzero).resolve_left (by positivity))

/-- For `a = 1`, `λ_0^{(2)}(1)` equals `1 / (1 + (y_0^{(2)}(1))^2)`, which differs from the
unsquared expression `1 / (1 + y_0^{(2)}(1))` because `y_0^{(2)}(1) > π / 2 > 1`. -/
theorem erratum_LEV2_missing_square :
    ∃ a : ℝ, 0 < a ∧ kacEigenvalue2 a ≠ 1 / (a ^ 2 * (1 + kacRoot2 a)) := by
  refine ⟨1, zero_lt_one, ?_⟩
  have hy_gt : 1 < kacRoot2 1 := by
    have h1 := (kacRoot2_spec zero_lt_one).1.1
    rw [mul_one] at h1
    linarith [Real.pi_gt_three]
  rw [kacEigenvalue2_def]
  intro heq
  have hden := inv_inj.mp (by simpa [one_div] using heq)
  nlinarith

/-- For `k = 1, β = 3, ρ = 1`, we have `β = 3 > 2 / k = 2`, yet
`|log ρ + k * β| = 3 > vdwStripHalfWidth 3`, so the stationary equation
`log ρ = -2 * k * β * x + log(x / (1 - x))` has a unique solution in `(0, 1)` and
`x_1 = x_2` (`¬ (vdwLowerRoot 1 1 3 < vdwUpperRoot 1 1 3)`). -/
theorem erratum_propCW_strict_ineq :
    ∃ k ρ β : ℝ, 0 < k ∧ 0 < ρ ∧ 2 / k < β ∧
      ¬ (vdwLowerRoot k ρ β < vdwUpperRoot k ρ β) := by
  refine ⟨1, 1, 3, zero_lt_one, zero_lt_one, by norm_num, ?_⟩
  rw [vdwLowerRoot_lt_vdwUpperRoot_iff zero_lt_one zero_lt_one (by norm_num), not_le]
  rw [vdwStripHalfWidth_def, vdwSpinodalLower_def, Real.log_one, zero_add, one_mul]
  set s := Real.sqrt (1 - 2 / (3 : ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_lt : s < 2 / 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set x := (1 - s) / 2
  have hx_pos : 0 < x := by dsimp [x]; linarith
  have hx_lt : x < 1 / 2 := by dsimp [x]; linarith
  have hx_gt : 1 / 6 < x := by dsimp [x]; linarith
  have hratio_lt : x / (1 - x) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hlog_neg : Real.log (x / (1 - x)) < 0 :=
    Real.log_neg (div_pos hx_pos (by linarith)) hratio_lt
  have hstrip_lt : |3| > -2 * 3 * x + Real.log (x / (1 - x)) + 3 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
  exact hstrip_lt

end Papers.arxiv_2106_11874
