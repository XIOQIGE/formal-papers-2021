module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, "Asymptotic formula for balanced
words", arXiv:2103.13619, https://arxiv.org/abs/2103.13619 (Journal of Number Theory, 2022,
https://doi.org/10.1016/j.jnt.2021.07.014). Original paper copyright (c) 2021-2022 Shigeki Akiyama,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author or licensor is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaMellinKernel
import PaperLib.NumberTheory.LFunctions.DirichletBlaschke
import PaperLib.NumberTheory.LFunctions.DirichletZeroFree
import PaperLib.NumberTheory.LFunctions.RichertStripBound
import PaperLib.NumberTheory.RiemannHypothesis.Generalized
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.NumberTheory.LSeries.DirichletEulerLog

/-!
# Cesàro Totient Sum, Korobov–Vinogradov Reciprocal Zeta Bound, and Mellin Inversion

This module establishes the analytic number theory foundations for the Cesàro-weighted Euler
totient sum `Papers.arxiv_2103_13619.totientCesaroSum x = ∑_{1 ≤ m ≤ ⌊x⌋₊} (x - m) φ(m)` and its
discrete counterpart `Papers.arxiv_2103_13619.totientTriangleSum n = 1 + ∑_{1 ≤ j ≤ n} (n + 1 -
j) φ(j)`:

1. **Definitions and discrete–continuous relation**:
   `Papers.arxiv_2103_13619.totientCesaroSum`, `Papers.arxiv_2103_13619.totientTriangleSum`,
   and `Papers.arxiv_2103_13619.cast_totientTriangleSum_eq`.
2. **Korobov–Vinogradov zero-free region and reciprocal bound for `riemannZeta`**:
   combining the unconditional dyadic Postnikov–Korobov character-sum bound (`Nat.prime_two`),
   the Richert vertical-strip estimate, the 3-4-1 Blaschke logarithmic-derivative inequality,
   and Borel–Carathéodory on concentric disks around `1 + 2 η + i t`.
3. **Dirichlet series and Cesàro Mellin inversion for `Nat.totient`**:
   `LSeries (fun m ↦ (Nat.totient m : ℂ)) s = riemannZeta (s - 1) / riemannZeta s` on `2 < s.re`
   and the vertical-line Mellin representation of `totientCesaroSum x`.

The contour-shift asymptotics for `totientCesaroSum` and `totientTriangleSum`, together with the
`RiemannHypothesis` equivalence, live in the companion module.

## Main declarations

* `Papers.arxiv_2103_13619.totientCesaroSum`,
  `Papers.arxiv_2103_13619.totientCesaroSum_def`,
  `Papers.arxiv_2103_13619.totientCesaroSum_apply`: continuous Cesàro Euler totient sum.
* `Papers.arxiv_2103_13619.totientTriangleSum`,
  `Papers.arxiv_2103_13619.totientTriangleSum_def`,
  `Papers.arxiv_2103_13619.totientTriangleSum_apply`,
  `Papers.arxiv_2103_13619.cast_totientTriangleSum_eq`: discrete triangular Euler totient sum
  and its relation to `totientCesaroSum`.
* `Papers.arxiv_2103_13619.exists_korobov_vinogradov_riemannZeta_inv_bound`: unconditional
  Korobov–Vinogradov zero-free region and polynomial logarithmic reciprocal bound for
  `riemannZeta`.
* `Papers.arxiv_2103_13619.LSeries_totient_eq_div_riemannZeta`: Dirichlet series identity
  `LSeries (fun m ↦ (Nat.totient m : ℂ)) s = riemannZeta (s - 1) / riemannZeta s` for `2 < s.re`.
* `Papers.arxiv_2103_13619.totientCesaroSum_eq_vertical_integral`: exact Cesàro Mellin inversion
  formula on `Re s = a > 2`.

## Source correspondence

* `BalancedWords4.tex`, Section 1 (Introduction, Eq. (1) at `BalancedWords4.tex:68-71`)
  and Section 3 (Eq. (6) at `BalancedWords4.tex:371-375`):
  `Papers.arxiv_2103_13619.totientTriangleSum`,
  `Papers.arxiv_2103_13619.cast_totientTriangleSum_eq`.
* `BalancedWords4.tex`, Section 3 (proof of Lemma 6, `BalancedWords4.tex:309-363`):
  `Papers.arxiv_2103_13619.LSeries_totient_eq_div_riemannZeta`,
  `Papers.arxiv_2103_13619.totientCesaroSum_eq_vertical_integral`, and
  `Papers.arxiv_2103_13619.exists_korobov_vinogradov_riemannZeta_inv_bound` (the
  Korobov–Vinogradov zero-free region and reciprocal `riemannZeta` bound used in the contour
  shift; the contour-shift asymptotics and `RiemannHypothesis` equivalence live in the companion
  module).

## Formalization Notes

None.
-/

public section

open Complex Real Filter Finset Set MeasureTheory Metric Asymptotics
open scoped Topology FourierTransform

namespace Papers.arxiv_2103_13619

/-! ### Section 1: Definitions and Algebraic Identities -/

/-- Continuous Cesàro-weighted Euler totient sum `∑_{1 ≤ m ≤ ⌊x⌋₊} (x - m) φ(m)` for `x : ℝ`
(equal to `0` when `x < 1`). -/
@[expose, nolint defsWithUnderscore] noncomputable def totientCesaroSum (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (x - (m : ℝ)) * (Nat.totient m : ℝ)

theorem totientCesaroSum_def (x : ℝ) :
    totientCesaroSum x = ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (x - (m : ℝ)) * (Nat.totient m : ℝ) :=
  rfl

@[simp, grind =]
theorem totientCesaroSum_apply (x : ℝ) :
    totientCesaroSum x = ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (x - (m : ℝ)) * (Nat.totient m : ℝ) :=
  rfl

/-- Discrete triangular Euler totient sum `1 + ∑_{1 ≤ j ≤ n} (n + 1 - j) φ(j)`, which counts
balanced binary words of length `n` (`B(n, 1, 1)`). -/
@[expose, nolint defsWithUnderscore] def totientTriangleSum (n : ℕ) : ℕ :=
  1 + ∑ j ∈ Finset.Icc 1 n, (n + 1 - j) * Nat.totient j

theorem totientTriangleSum_def (n : ℕ) :
    totientTriangleSum n = 1 + ∑ j ∈ Finset.Icc 1 n, (n + 1 - j) * Nat.totient j :=
  rfl

@[simp, grind =]
theorem totientTriangleSum_apply (n : ℕ) :
    totientTriangleSum n = 1 + ∑ j ∈ Finset.Icc 1 n, (n + 1 - j) * Nat.totient j :=
  rfl

/-- `totientTriangleSum n` cast to `ℝ` equals `1 + totientCesaroSum (n + 1)`. -/
theorem cast_totientTriangleSum_eq (n : ℕ) :
    (totientTriangleSum n : ℝ) = 1 + totientCesaroSum ((n : ℝ) + 1) := by
  rw [totientTriangleSum_def, totientCesaroSum_def, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  have hfl : ⌊(n : ℝ) + 1⌋₊ = n + 1 := by
    rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  rw [hfl]
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  have hlast : ((n : ℝ) + 1 - ((n + 1 : ℕ) : ℝ)) * (Nat.totient (n + 1) : ℝ) = 0 := by
    push_cast; ring
  rw [hlast, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ n + 1 := by have := (Finset.mem_Icc.mp hj).2; omega
  rw [Nat.cast_mul, Nat.cast_sub hjle]
  push_cast; ring

/-! ### Section 2: Korobov–Vinogradov Zero-Free Region and Reciprocal Bound for `riemannZeta` -/

private lemma richert_ball_bound_zeta_simple
    {B₂ C₂ H₁' B C_R H₁_max H R η t₀ : ℝ}
    (hB₂_pos : 0 < B₂) (hB_ge2 : B₂ ≤ B) (hCR_ge2 : C₂ ≤ C_R)
    (hH₁'_le : H₁' ≤ H₁_max) (hH₁_nn : 0 ≤ H₁_max)
    (hCR_small : 2 * (H₁_max + 2) ^ 2 + 8 * H₁_max + 20 ≤ C_R)
    (hH16 : 16 ≤ H) (ht₀_lo : 2 ≤ |t₀|) (ht₀_hi : |t₀| + 4 ≤ 4 * H)
    (hR_pos : 0 < R) (hR_16 : R ≤ 1 / 16) (hη_pos : 0 < η) (hη_half : η ≤ 1 / 2)
    (hrich_ζ : ∀ z : ℂ, (7 / 8 : ℝ) ≤ z.re → z.re ≤ 2 → 1 ≤ |z.im| →
      let Hz : ℝ := |z.im| + 3
      H₁' ≤ Hz →
      ‖riemannZeta z‖ ≤ C₂ * Hz ^ (B₂ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ)) * Real.log Hz) :
    ∀ z ∈ closedBall (((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I) R,
      ‖riemannZeta z‖ ≤ C_R * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H) := by
  intro z hz
  set s₀ : ℂ := ((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I
  have hdist : ‖z - s₀‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hz
  have hre_d : |z.re - (1 + η)| ≤ R :=
    le_trans (by simpa [s₀] using Complex.abs_re_le_norm (z - s₀)) hdist
  have him_d : |z.im - t₀| ≤ R :=
    le_trans (by simpa [s₀] using Complex.abs_im_le_norm (z - s₀)) hdist
  have hz_lo : (7 / 8 : ℝ) ≤ z.re := by linarith [(abs_le.mp hre_d).1]
  have hz_hi : z.re ≤ 2 := by linarith [(abs_le.mp hre_d).2]
  have hz_im1 : 1 ≤ |z.im| := by
    have h1 := abs_sub_abs_le_abs_sub t₀ z.im; rw [abs_sub_comm] at h1
    linarith [(abs_le.mp him_d).2]
  set Hz : ℝ := |z.im| + 3
  have hHz_le : Hz ≤ 4 * H := by
    have h1 := abs_sub_abs_le_abs_sub z.im t₀; dsimp only [Hz]; linarith [(abs_le.mp him_d).2]
  by_cases hHz_big : H₁' ≤ Hz
  · have hbd := hrich_ζ z hz_lo hz_hi hz_im1 hHz_big
    have h1m_le : max 0 (1 - z.re) ≤ R := max_le hR_pos.le (by linarith [(abs_le.mp hre_d).1])
    have hexp_le : B₂ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ) ≤ B * R ^ (3 / 2 : ℝ) :=
      mul_le_mul hB_ge2 (Real.rpow_le_rpow (le_max_left _ _) h1m_le (by norm_num))
        (by positivity) (by linarith)
    have hpow_le : Hz ^ (B₂ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ)) ≤
        (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) :=
      (Real.rpow_le_rpow (by dsimp only [Hz]; linarith [abs_nonneg z.im]) hHz_le
        (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le)
    have hlog_le : Real.log Hz ≤ Real.log (4 * H) :=
      Real.log_le_log (by dsimp only [Hz]; linarith [abs_nonneg z.im]) hHz_le
    have h4H_nn : 0 ≤ (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
    have hlogHz_nn : 0 ≤ Real.log Hz :=
      Real.log_nonneg (by dsimp only [Hz]; linarith [abs_nonneg z.im])
    have hCR_nn : 0 ≤ C_R := by nlinarith
    exact hbd.trans (by gcongr)
  · push Not at hHz_big
    have hem := RiemannZeta.norm_riemannZeta_sub_sum_le (N := 1) le_rfl (by linarith)
      (by intro h0; rw [h0, abs_zero] at hz_im1; linarith)
    simp only [Finset.Icc_self, sum_singleton, Nat.cast_one, Complex.one_cpow, Real.one_rpow] at hem
    have hznorm : ‖z‖ ≤ H₁_max + 2 := by
      have hre : |z.re| ≤ 2 := abs_le.mpr ⟨by linarith, hz_hi⟩
      have him : |z.im| ≤ H₁_max := by linarith
      linarith [Complex.norm_le_abs_re_add_abs_im z]
    have htri := norm_add_le (riemannZeta z - 1) 1
    rw [sub_add_cancel, norm_one] at htri
    have h1div : (1 : ℝ) / |z.im| ≤ 1 := div_le_one_of_le₀ hz_im1 (by linarith)
    have h2div : ‖z‖ / z.re ≤ 2 * (H₁_max + 2) :=
      (div_le_div₀ (by linarith) hznorm (by norm_num) hz_lo).trans (by linarith)
    have hsmall : ‖riemannZeta z‖ ≤ C_R := by nlinarith
    have hB_nn : 0 ≤ B := by linarith
    have hpow1 : (1 : ℝ) ≤ (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) :=
      Real.one_le_rpow (by linarith) (mul_nonneg hB_nn (Real.rpow_nonneg hR_pos.le _))
    have hlog1 : (1 : ℝ) ≤ Real.log (4 * H) :=
      (Real.log_exp 1).symm.trans_le
        (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
    have hCR_nn : 0 ≤ C_R := by nlinarith
    exact hsmall.trans ((le_mul_of_one_le_right hCR_nn hpow1).trans
      (le_mul_of_one_le_right (mul_nonneg hCR_nn (by linarith)) hlog1))

/-- Parameterized 3-4-1 + Blaschke contradiction for `riemannZeta`. -/
private lemma zero_free_zeta_of_params
    {C₀ K₀ C_R B H R η M : ℝ} {s : ℂ}
    (hCR1 : 1 ≤ C_R) (hH16 : 16 ≤ H) (ht16 : 16 ≤ |s.im|)
    (hR_pos : 0 < R) (hR_16 : R ≤ 1 / 16)
    (hη_pos : 0 < η) (hη_le_R8 : η ≤ R / 8) (hM_ge2 : 2 ≤ M)
    (hM_eq : M = (2 * C_R / η) * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H))
    (hK₀_ge : 3 * C₀ ≤ K₀) (hkey : K₀ + 40 * Real.log M / R ≤ 1 / (4 * η))
    (hpole : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → -(logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + C₀)
    (hball1 : ∀ z ∈ closedBall (((1 + η : ℝ) : ℂ) + (s.im : ℂ) * I) R,
      ‖riemannZeta z‖ ≤ C_R * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H))
    (hball2 : ∀ z ∈ closedBall (((1 + η : ℝ) : ℂ) + ((2 * s.im : ℝ) : ℂ) * I) R,
      ‖riemannZeta z‖ ≤ C_R * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H))
    (h1mβ_le : 1 - s.re ≤ (1 / 13 : ℝ) * η) :
    riemannZeta s ≠ 0 := by
  intro hζ0
  by_cases hs_ge1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re hs_ge1 hζ0
  push Not at hs_ge1
  have hη_half : η ≤ 1 / 2 := by linarith
  set β : ℝ := s.re; set t : ℝ := s.im
  set s₁ : ℂ := ((1 + η : ℝ) : ℂ) + (t : ℂ) * I
  set s₂ : ℂ := ((1 + η : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I
  have hs₁_re : s₁.re = 1 + η := by simp [s₁]
  have hs₂_re : s₂.re = 1 + η := by simp [s₂]
  have h2t_abs : |2 * t| = 2 * |t| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hbd1 := DirichletCharacter.neg_re_logDeriv_riemannZeta_le_of_ball_bound (s₀ := s₁)
    (by linarith) (by simp [s₁]; linarith) hR_pos (by linarith) hM_ge2 (hM_eq ▸
      DirichletCharacter.richert_ball_ratio_bound hCR1 hH16 hη_pos hη_half hs₁_re
        (DirichletCharacter.inv_norm_riemannZeta_le (by linarith)) hball1)
  have hbd2 := DirichletCharacter.neg_re_logDeriv_riemannZeta_le_of_ball_bound (s₀ := s₂)
    (by linarith) (by simp [s₂, h2t_abs]; linarith) hR_pos (by linarith) hM_ge2 (hM_eq ▸
      DirichletCharacter.richert_ball_ratio_bound hCR1 hH16 hη_pos hη_half hs₂_re
        (DirichletCharacter.inv_norm_riemannZeta_le (by linarith)) hball2)
  rw [hs₁_re] at hbd1; rw [hs₂_re] at hbd2
  have hs_ne1 : s ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h; simp only [one_re] at hre; linarith
  have hdist_s : ‖s₁ - s‖ = 1 + η - β := by
    have hs₁_sub : s₁ - s = ((1 + η - β : ℝ) : ℂ) := by apply Complex.ext <;> simp [s₁, β, t]
    rw [hs₁_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith only [hη_pos, hs_ge1])]
  have hs_mem : s ∈ RiemannZeta.zetaZerosInClosedBall s₁ (R / 2) :=
    RiemannZeta.mem_zetaZerosInClosedBall.mpr ⟨by
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev, hdist_s]
      linarith only [h1mβ_le, hη_le_R8, hη_pos],
      (RiemannZeta.riemannZeta₁_eq_zero_iff hs_ne1).mpr hζ0⟩
  have hterm_s : 15 / (16 * (1 + η - β)) ≤
      (RiemannZeta.zetaZeroOrder s : ℝ) *
        ((1 + η - s.re) / ‖s₁ - s‖ ^ 2 - (1 + η - s.re) / R ^ 2) := by
    have hord : (1 : ℝ) ≤ RiemannZeta.zetaZeroOrder s := by
      exact_mod_cast RiemannZeta.zetaZeroOrder_pos_of_eq_zero hζ0 hs_ne1
    change 15 / (16 * (1 + η - β)) ≤
      (RiemannZeta.zetaZeroOrder s : ℝ) * ((1 + η - β) / ‖s₁ - s‖ ^ 2 - (1 + η - β) / R ^ 2)
    rw [hdist_s]; set x : ℝ := 1 + η - β
    have hx_pos : 0 < x := by dsimp only [x]; linarith only [hη_pos, hs_ge1]
    have hx_le : x ≤ R / 4 := by dsimp only [x]; linarith only [h1mβ_le, hη_le_R8, hη_pos]
    have h1 : 15 / (16 * x) ≤ x / x ^ 2 - x / R ^ 2 := by
      have hdiv : x / R ^ 2 ≤ 1 / (16 * x) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hR_pos) (by linarith only [hx_pos])]
        nlinarith only [hx_pos, hx_le]
      have hsimp : x / x ^ 2 = 1 / x := by rw [sq]; field_simp [hx_pos.ne']
      have hdiff : 1 / x - 1 / (16 * x) = 15 / (16 * x) := by field_simp [hx_pos.ne']; ring
      linarith only [hdiv, hsimp, hdiff]
    exact h1.trans (le_mul_of_one_le_left
      ((div_nonneg (by norm_num) (by linarith only [hx_pos])).trans h1) hord)
  have hsingle := hterm_s.trans (single_le_sum
    (fun r hr ↦ DirichletCharacter.zeta_blaschke_term_nonneg hη_pos hR_pos hr) hs_mem)
  have hnn2 := sum_nonneg fun r hr ↦
    DirichletCharacter.zeta_blaschke_term_nonneg (t₀ := 2 * t) hη_pos hR_pos hr
  have h1_bd : -(logDeriv riemannZeta s₁).re ≤ 8 * Real.log M / R - 15 / (16 * (1 + η - β)) := by
    linarith only [hbd1, hsingle]
  have h2_bd : -(logDeriv riemannZeta s₂).re ≤ 8 * Real.log M / R := by linarith only [hbd2, hnn2]
  have h0_bd : -(logDeriv riemannZeta ((1 + η : ℝ) : ℂ)).re ≤ 1 / η + C₀ := by
    simpa only [add_sub_cancel_left] using
      hpole (1 + η) (by linarith only [hη_pos]) (by linarith only [hη_half])
  have h341 := DirichletCharacter.three_four_one_logDeriv_LFunction_nonneg
    (1 : DirichletCharacter ℂ 1) (σ := 1 + η) (by linarith only [hη_pos]) t
  have hL1 : (1 : DirichletCharacter ℂ 1).LFunction = riemannZeta :=
    DirichletCharacter.LFunction_modOne_eq (χ := (1 : DirichletCharacter ℂ 1))
  have hL2 : ((1 : DirichletCharacter ℂ 1) ^ 2).LFunction = riemannZeta := by
    rw [one_pow]; exact hL1
  rw [hL1, hL2] at h341
  have hcomb : 15 / (4 * (1 + η - β)) ≤ 13 / (4 * η) := by
    have h4 : 4 * (15 / (16 * (1 + η - β))) = 15 / (4 * (1 + η - β)) := by
      have hx : 1 + η - β ≠ 0 := by linarith only [hη_pos, hs_ge1]
      field_simp [hx]; ring
    have h3 : 3 * (1 / η) + 1 / (4 * η) = 13 / (4 * η) := by field_simp [hη_pos.ne']; ring
    have h5 : 40 * Real.log M / R = 4 * (8 * Real.log M / R) + 8 * Real.log M / R := by ring
    linarith only [h0_bd, h1_bd, h2_bd, h341, hkey, hK₀_ge, h4, h3, h5]
  rw [div_le_div_iff₀ (by linarith only [hη_pos, hs_ge1]) (by linarith only [hη_pos])] at hcomb
  linarith only [hcomb, h1mβ_le, hη_pos]

private theorem exists_korobov_vinogradov_riemannZeta_zero_free :
    ∃ A₁ > (0 : ℝ), ∃ T₁ : ℝ, 16 ≤ T₁ ∧
      ∀ s : ℂ, T₁ ≤ |s.im| →
        1 - A₁ / ((Real.log (|s.im| + 3)) ^ (2 / 3 : ℝ) *
          (Real.log (Real.log (|s.im| + 3))) ^ (1 / 3 : ℝ)) < s.re →
        riemannZeta s ≠ 0 := by
  obtain ⟨B₂, hB₂, C₂, _, H₁', _, hrich_ζ⟩ :=
    DirichletCharacter.exists_norm_riemannZeta_le_richert_of_hasPrimePowCharSumBound 2
      (DirichletCharacter.hasPrimePowCharSumBound_of_prime Nat.prime_two)
  obtain ⟨C₀, _, hpole⟩ := DirichletCharacter.exists_neg_re_logDeriv_zeta_real_le
  set B : ℝ := max 1 B₂; set H₁_max : ℝ := max H₁' 16
  set C_R : ℝ := max (max 1 C₂) (2 * (H₁_max + 2) ^ 2 + 8 * H₁_max + 20)
  have hB1 : 1 ≤ B := le_max_left _ _; have hB_ge2 : B₂ ≤ B := le_max_right _ _
  have hCR1 : 1 ≤ C_R := (le_max_left _ _).trans (le_max_left _ _)
  have hCR_ge2 : C₂ ≤ C_R := (le_max_right _ _).trans (le_max_left _ _)
  have hCR_small : 2 * (H₁_max + 2) ^ 2 + 8 * H₁_max + 20 ≤ C_R := le_max_right _ _
  have hH₁_nn : 0 ≤ H₁_max := by linarith [le_max_right H₁' 16]
  set K₀ : ℝ := 3 * C₀ + 1; set c_r : ℝ := B ^ (-(2 / 3 : ℝ))
  have hcr_pos : 0 < c_r := by positivity
  have hBcr : B * c_r ^ (3 / 2 : ℝ) = 1 := by
    dsimp only [c_r]
    rw [← Real.rpow_mul (by linarith), show -(2 / 3 : ℝ) * (3 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, mul_inv_cancel₀ (by linarith)]
  set c_η : ℝ := c_r / 2000; set A₁ : ℝ := c_η / 13
  have hcη_pos : 0 < c_η := by positivity
  have hA₁_pos : 0 < A₁ := by positivity
  have hL_top : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hLL_top : Tendsto (fun H : ℝ ↦ Real.log (Real.log H)) atTop atTop := hL_top.comp hL_top
  have hratio0 : Tendsto (fun L : ℝ ↦ Real.log L / L) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with L _ using by rw [Real.rpow_one])
  have hR_small : ∀ᶠ H : ℝ in atTop,
      c_r * (Real.log (Real.log H) / Real.log H) ^ (2 / 3 : ℝ) ≤ 1 / 16 := by
    have hpow0 : Tendsto (fun L : ℝ ↦ (Real.log L / L) ^ (2 / 3 : ℝ)) atTop (𝓝 0) := by
      have hc := Real.continuousAt_rpow_const 0 (2 / 3 : ℝ) (Or.inr (by norm_num))
      simpa [Function.comp_def, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)] using
        hc.tendsto.comp hratio0
    filter_upwards
      [(hpow0.comp hL_top).eventually (ge_mem_nhds (by positivity :
        (0 : ℝ) < 1 / (16 * c_r)))] with H hH
    calc c_r * (Real.log (Real.log H) / Real.log H) ^ (2 / 3 : ℝ)
        ≤ c_r * (1 / (16 * c_r)) := mul_le_mul_of_nonneg_left hH hcr_pos.le
      _ = 1 / 16 := by field_simp [hcr_pos.ne']
  have hK_ev : ∀ᶠ H : ℝ in atTop,
      K₀ ≤ 20 * ((Real.log H) ^ (2 / 3 : ℝ) * (Real.log (Real.log H)) ^ (1 / 3 : ℝ) / c_r) := by
    filter_upwards
      [((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hL_top).eventually_ge_atTop
        (K₀ * c_r / 20), hL_top.eventually_ge_atTop (0 : ℝ),
      hLL_top.eventually_ge_atTop (1 : ℝ)] with H hLpow hL_nn hLL1
    have hLpow' : K₀ * c_r / 20 ≤ (Real.log H) ^ (2 / 3 : ℝ) := hLpow
    have h1 : K₀ ≤ 20 * ((Real.log H) ^ (2 / 3 : ℝ) / c_r) := by
      rw [← mul_div_assoc, le_div_iff₀ hcr_pos]; linarith
    have h2 : (Real.log H) ^ (2 / 3 : ℝ) / c_r ≤
        (Real.log H) ^ (2 / 3 : ℝ) * (Real.log (Real.log H)) ^ (1 / 3 : ℝ) / c_r := by
      rw [mul_div_right_comm]
      exact le_mul_of_one_le_right (div_nonneg (Real.rpow_nonneg hL_nn _) hcr_pos.le)
        (Real.one_le_rpow hLL1 (by norm_num))
    linarith
  have hev := (eventually_ge_atTop H₁_max).and <| (hL_top.eventually_ge_atTop (16 : ℝ)).and <|
    (hLL_top.eventually_ge_atTop (2 : ℝ)).and <| hR_small.and <|
    (hLL_top.eventually_ge_atTop (Real.log (2 * C_R / c_η) + Real.log 2 + Real.log 4)).and hK_ev
  rcases eventually_atTop.mp hev with ⟨H₂_raw, hH₂_raw⟩
  set T₁ : ℝ := max H₂_raw 16
  refine ⟨A₁, hA₁_pos, T₁, le_max_right _ _, fun s hT₁ hre_lo ↦ ?_⟩
  set t : ℝ := s.im; set H : ℝ := |t| + 3
  rcases hH₂_raw H (by have : H₂_raw ≤ T₁ := le_max_left _ _; dsimp only [H, t]; linarith) with
    ⟨hH_max, hL16, hLL2, hR_16, hlog_dom, hK_bd⟩
  have hH16 : 16 ≤ H := (le_max_right H₁' 16).trans hH_max
  have hHpos : 0 < H := by linarith
  set L : ℝ := Real.log H; set LL : ℝ := Real.log L
  have hL_pos : 0 < L := by linarith
  have hLL_pos : 0 < LL := by linarith
  set R : ℝ := c_r * (LL / L) ^ (2 / 3 : ℝ)
  set η : ℝ := c_η / (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ))
  have hR_pos : 0 < R := by positivity
  have hη_pos : 0 < η := by positivity
  have hη_le_R8 : η ≤ R / 8 := by
    have hL23_pos : 0 < L ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hL_pos _
    have hLL_ge1 : (1 : ℝ) ≤ LL ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hLL_pos]; norm_num; linarith
    have h1 : 1 / (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ)) ≤ (LL / L) ^ (2 / 3 : ℝ) := by
      rw [Real.div_rpow hLL_pos.le hL_pos.le, div_le_div_iff₀ (by positivity) hL23_pos]
      linarith [le_mul_of_one_le_right hL23_pos.le hLL_ge1]
    calc η = (c_r / 2000) * (1 / (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ))) := by
          dsimp only [η, c_η]; ring
      _ ≤ (c_r / 2000) * (LL / L) ^ (2 / 3 : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ R / 8 := by
          dsimp only [R]
          nlinarith [Real.rpow_nonneg (div_nonneg hLL_pos.le hL_pos.le) (2 / 3 : ℝ)]
  set M : ℝ := (2 * C_R / η) * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H)
  have hM_ge2 : 2 ≤ M := by
    have h1 : 2 ≤ 2 * C_R / η := by rw [le_div_iff₀ hη_pos]; nlinarith
    have hpow1 : (1 : ℝ) ≤ (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have hlog1 : (1 : ℝ) ≤ Real.log (4 * H) :=
      (Real.log_exp 1).symm.trans_le
        (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
    exact h1.trans ((le_mul_of_one_le_right (by linarith) hpow1).trans
      (le_mul_of_one_le_right (mul_nonneg (by linarith) (by linarith)) hlog1))
  have hBR32 : B * R ^ (3 / 2 : ℝ) = LL / L := by
    have h1 : ((LL / L) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = LL / L := by
      rw [← Real.rpow_mul (by positivity), show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num,
        Real.rpow_one]
    calc B * R ^ (3 / 2 : ℝ)
        = (B * c_r ^ (3 / 2 : ℝ)) * ((LL / L) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
          dsimp only [R]; rw [Real.mul_rpow hcr_pos.le (by positivity)]; ring
      _ = LL / L := by rw [hBcr, one_mul, h1]
  have hlogM_le : Real.log M ≤ 5 * LL := by
    have h4H_pos : 0 < 4 * H := by positivity
    have hlog4H_pos : 0 < Real.log (4 * H) := Real.log_pos (by linarith)
    have hlog4H_le : Real.log (4 * H) ≤ 2 * L := by
      rw [Real.log_mul (by norm_num) hHpos.ne']
      linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by linarith : (4 : ℝ) ≤ H)]
    have hlog_log4H : Real.log (Real.log (4 * H)) ≤ Real.log 2 + LL :=
      (Real.log_le_log hlog4H_pos hlog4H_le).trans_eq (Real.log_mul (by norm_num) hL_pos.ne')
    have hlog_invη : Real.log (2 * C_R / η) ≤ Real.log (2 * C_R / c_η) + LL := by
      rw [show 2 * C_R / η = (2 * C_R / c_η) * (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ)) by
          dsimp only [η]; field_simp [hcη_pos.ne'], Real.log_mul (by positivity) (by positivity)]
      have hLL_le_L : LL ≤ L := by linarith [Real.log_le_sub_one_of_pos hL_pos]
      have hpow_le : L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ) ≤ L :=
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hLL_pos.le hLL_le_L (by norm_num))
          (by positivity)).trans_eq (by rw [← Real.rpow_add hL_pos]; norm_num)
      linarith [Real.log_le_log (by positivity) hpow_le]
    have hterm2 : (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H) ≤ 2 * LL := by
      rw [hBR32]
      exact (mul_le_mul_of_nonneg_left hlog4H_le (by positivity)).trans_eq
        (by field_simp [hL_pos.ne'])
    dsimp only [M]
    rw [Real.log_mul (by positivity) hlog4H_pos.ne',
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos h4H_pos _).ne', Real.log_rpow h4H_pos]
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  set T_term : ℝ := L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ) / c_r
  have hlogM_div : 40 * Real.log M / R ≤ 200 * T_term := by
    have hR_rew : R = c_r * LL ^ (2 / 3 : ℝ) / L ^ (2 / 3 : ℝ) := by
      dsimp only [R]; rw [Real.div_rpow hLL_pos.le hL_pos.le]; ring
    have hLL_div : LL / LL ^ (2 / 3 : ℝ) = LL ^ (1 / 3 : ℝ) := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hLL_pos _).ne', ← Real.rpow_add hLL_pos]; norm_num
    calc 40 * Real.log M / R ≤ 40 * (5 * LL) / R :=
          div_le_div_of_nonneg_right (by linarith) hR_pos.le
      _ = 200 * (L ^ (2 / 3 : ℝ) * (LL / LL ^ (2 / 3 : ℝ)) / c_r) := by
          rw [hR_rew]
          have hL23 : L ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
          have hLL23 : LL ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hLL_pos _).ne'
          field_simp [hcr_pos.ne', hL23, hLL23]; ring
      _ = 200 * T_term := by rw [hLL_div]
  have h1_4η : 1 / (4 * η) = 500 * T_term := by
    dsimp only [η, c_η, T_term]
    have hL23 : L ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
    have hLL13 : LL ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hLL_pos _).ne'
    field_simp [hcr_pos.ne', hL23, hLL13]; ring
  have hT_nn : 0 ≤ T_term := by positivity
  have hkey : K₀ + 40 * Real.log M / R ≤ 1 / (4 * η) := by linarith
  have ht_ge16 : 16 ≤ |t| := (le_max_right H₂_raw 16).trans hT₁
  have h2t_abs : |2 * t| = 2 * |t| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact zero_free_zeta_of_params hCR1 hH16 ht_ge16 hR_pos hR_16 hη_pos hη_le_R8 hM_ge2 rfl
    (by dsimp only [K₀]; linarith) hkey hpole
    (richert_ball_bound_zeta_simple (t₀ := t) hB₂ hB_ge2 hCR_ge2 (le_max_left _ _) hH₁_nn
      hCR_small hH16 (by linarith) (by dsimp only [H]; linarith) hR_pos hR_16 hη_pos (by linarith)
      hrich_ζ)
    (richert_ball_bound_zeta_simple (t₀ := 2 * t) hB₂ hB_ge2 hCR_ge2 (le_max_left _ _) hH₁_nn
      hCR_small hH16 (by rw [h2t_abs]; linarith) (by rw [h2t_abs]; dsimp only [H]; linarith)
      hR_pos hR_16 hη_pos (by linarith) hrich_ζ)
    (by have : A₁ / (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ)) = (1 / 13 : ℝ) * η := by
          dsimp only [A₁, η]; ring
        linarith)

/-- Sharp logarithmic bound on the Euler-product logarithm Dirichlet series of `riemannZeta`
on `1 < s.re`:
`‖LSeries (1 : DirichletCharacter ℂ 1).eulerLogCoeff s‖ ≤ Real.log (1 + 1 / (s.re - 1))`. -/
private lemma norm_LSeries_eulerLogCoeff_one_le_log {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries (1 : DirichletCharacter ℂ 1).eulerLogCoeff s‖ ≤
      Real.log (1 + 1 / (s.re - 1)) := by
  set χ := (1 : DirichletCharacter ℂ 1)
  have hsumm := χ.LSeriesSummable_eulerLogCoeff hs
  have hsumm_re := χ.LSeriesSummable_eulerLogCoeff (s := (s.re : ℂ)) (by simpa using hs)
  have hterm_eq : ∀ n : ℕ, ‖LSeries.term χ.eulerLogCoeff s n‖ =
      (LSeries.term χ.eulerLogCoeff (s.re : ℂ) n).re := by
    intro n
    rcases le_or_gt n 1 with hn | hn
    · interval_cases n <;> simp [LSeries.term]
    · have hn0 : n ≠ 0 := by omega
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hcoeff : χ.eulerLogCoeff n =
          ((ArithmeticFunction.vonMangoldt n / Real.log n : ℝ) : ℂ) := by
        rw [χ.eulerLogCoeff_apply, MulChar.one_apply (isUnit_of_subsingleton _), one_mul,
          Complex.ofReal_div]
      have hr_nn : 0 ≤ ArithmeticFunction.vonMangoldt n / Real.log n :=
        div_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
      rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0, hcoeff, norm_div,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr_nn, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, ← Complex.ofReal_cpow hn_pos.le,
        ← Complex.ofReal_div, Complex.ofReal_re]
  have hexp_re : Real.exp (LSeries χ.eulerLogCoeff (s.re : ℂ)).re = ‖riemannZeta (s.re : ℂ)‖ := by
    have h1 := χ.exp_LSeries_eulerLogCoeff (s := (s.re : ℂ)) (by simpa using hs)
    rw [DirichletCharacter.LFunction_modOne_eq] at h1
    rw [← h1, Complex.norm_exp]
  calc ‖LSeries χ.eulerLogCoeff s‖
      ≤ ∑' n : ℕ, ‖LSeries.term χ.eulerLogCoeff s n‖ := norm_tsum_le_tsum_norm hsumm.norm
    _ = (LSeries χ.eulerLogCoeff (s.re : ℂ)).re := by
        rw [LSeries, Complex.re_tsum hsumm_re]; exact tsum_congr hterm_eq
    _ = Real.log ‖riemannZeta (s.re : ℂ)‖ := by rw [← hexp_re, Real.log_exp]
    _ ≤ Real.log (1 + 1 / (s.re - 1)) := Real.log_le_log
        (norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_le_re (by simpa using hs.le)))
        (by
          simpa using
            RiemannZeta.norm_riemannZeta_le_one_add_inv (s := (s.re : ℂ)) (by simpa using hs))

/-- **Korobov–Vinogradov zero-free region and reciprocal bound for `riemannZeta`**:
there exist constants `c₀ > 0`, `C₀ > 0`, `A₀ > 0`, and `T₀ ≥ 16` such that for every `s : ℂ`
with `T₀ ≤ |s.im|`, `s.re ≤ 2`, and
`1 - c₀ / ((Real.log (|s.im| + 3)) ^ (2 / 3) *`
`(Real.log (Real.log (|s.im| + 3))) ^ (1 / 3)) ≤ s.re`,
we have `riemannZeta s ≠ 0` and `‖(riemannZeta s)⁻¹‖ ≤ C₀ * (Real.log (|s.im| + 3)) ^ A₀`. -/
theorem exists_korobov_vinogradov_riemannZeta_inv_bound :
    ∃ c₀ > (0 : ℝ), ∃ C₀ > (0 : ℝ), ∃ A₀ > (0 : ℝ), ∃ T₀ : ℝ, 16 ≤ T₀ ∧
      ∀ s : ℂ, T₀ ≤ |s.im| →
        1 - c₀ / ((Real.log (|s.im| + 3)) ^ (2 / 3 : ℝ) *
          (Real.log (Real.log (|s.im| + 3))) ^ (1 / 3 : ℝ)) ≤ s.re →
        s.re ≤ 2 →
        riemannZeta s ≠ 0 ∧ ‖(riemannZeta s)⁻¹‖ ≤ C₀ * (Real.log (|s.im| + 3)) ^ A₀ := by
  obtain ⟨A₁, hA₁, T₁, _, hzf⟩ := exists_korobov_vinogradov_riemannZeta_zero_free
  obtain ⟨B₂, hB₂, C₂, hC₂, H₁', _, hrich_ζ⟩ :=
    DirichletCharacter.exists_norm_riemannZeta_le_richert_of_hasPrimePowCharSumBound 2
      (DirichletCharacter.hasPrimePowCharSumBound_of_prime Nat.prime_two)
  set c₀ : ℝ := A₁ / 4; have hc₀ : 0 < c₀ := by positivity
  have hL_top : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hLL_top : Tendsto (fun H : ℝ ↦ Real.log (Real.log H)) atTop atTop := hL_top.comp hL_top
  have hη_tend : Tendsto (fun H : ℝ ↦ c₀ / ((Real.log H) ^ (2 / 3 : ℝ) *
      (Real.log (Real.log H)) ^ (1 / 3 : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop <| Filter.Tendsto.atTop_mul_atTop₀
      ((tendsto_rpow_atTop (by norm_num)).comp hL_top)
      ((tendsto_rpow_atTop (by norm_num)).comp hLL_top)
  have hcenter_ev : ∀ᶠ H : ℝ in atTop,
      1 + 1 / (2 * (c₀ / ((Real.log H) ^ (2 / 3 : ℝ) *
        (Real.log (Real.log H)) ^ (1 / 3 : ℝ)))) ≤ Real.log H := by
    have hrat : Tendsto (fun L : ℝ ↦ (Real.log L / L) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
      have hratio0 : Tendsto (fun L : ℝ ↦ Real.log L / L) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.congr'
          (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with L _ using by rw [Real.rpow_one])
      have hc := Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))
      simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] using
        hc.tendsto.comp hratio0
    filter_upwards [(hrat.comp hL_top).eventually (ge_mem_nhds (by positivity : (0 : ℝ) < c₀)),
      hL_top.eventually_ge_atTop (4 : ℝ), hLL_top.eventually_ge_atTop (1 : ℝ)] with H hratH hL4 hLL1
    have hLpos : 0 < Real.log H := by linarith
    have hLLpos : 0 < Real.log (Real.log H) := by linarith
    have hratH' : (Real.log (Real.log H) / Real.log H) ^ (1 / 3 : ℝ) ≤ c₀ := hratH
    have h1 : (Real.log (Real.log H)) ^ (1 / 3 : ℝ) ≤ c₀ * (Real.log H) ^ (1 / 3 : ℝ) :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hLpos _)).mp
        (by simpa only [Real.div_rpow hLLpos.le hLpos.le] using hratH')
    have hprod : (Real.log H) ^ (2 / 3 : ℝ) * (Real.log (Real.log H)) ^ (1 / 3 : ℝ) ≤
        c₀ * Real.log H :=
      (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by
        rw [mul_left_comm, ← Real.rpow_add hLpos]; norm_num)
    have hrew : 1 / (2 * (c₀ / ((Real.log H) ^ (2 / 3 : ℝ) *
        (Real.log (Real.log H)) ^ (1 / 3 : ℝ)))) =
        (Real.log H) ^ (2 / 3 : ℝ) * (Real.log (Real.log H)) ^ (1 / 3 : ℝ) / (2 * c₀) := by
      have hL23 : (Real.log H) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
      have hLL13 : (Real.log (Real.log H)) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hLLpos _).ne'
      field_simp [hc₀.ne', hL23, hLL13]
    rw [hrew]
    have : (Real.log H) ^ (2 / 3 : ℝ) * (Real.log (Real.log H)) ^ (1 / 3 : ℝ) / (2 * c₀) ≤
      Real.log H / 2 := by rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
    linarith
  have hrich_ev : ∀ᶠ H : ℝ in atTop,
      B₂ * (2 * (c₀ / ((Real.log H) ^ (2 / 3 : ℝ) *
        (Real.log (Real.log H)) ^ (1 / 3 : ℝ)))) ^ (3 / 2 : ℝ) * Real.log (2 * H) ≤
          Real.log (Real.log H) := by
    filter_upwards [eventually_ge_atTop (4 : ℝ), hL_top.eventually_ge_atTop (4 : ℝ),
      hLL_top.eventually_ge_atTop (max 1 (2 * B₂ * (2 * c₀) ^ (3 / 2 : ℝ)))]
      with H hH4 hL4 hLL_big
    have hLpos : 0 < Real.log H := by linarith
    have hLL1 : 1 ≤ Real.log (Real.log H) := (le_max_left _ _).trans hLL_big
    have hLLpos : 0 < Real.log (Real.log H) := by linarith
    have hlog2H : Real.log (2 * H) ≤ 2 * Real.log H := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ H)]
    have hpow_eq : (2 * (c₀ / ((Real.log H) ^ (2 / 3 : ℝ) *
        (Real.log (Real.log H)) ^ (1 / 3 : ℝ)))) ^ (3 / 2 : ℝ) =
        (2 * c₀) ^ (3 / 2 : ℝ) / (Real.log H * (Real.log (Real.log H)) ^ (1 / 2 : ℝ)) := by
      rw [show 2 * (c₀ / ((Real.log H) ^ (2 / 3 : ℝ) * (Real.log (Real.log H)) ^ (1 / 3 : ℝ))) =
          (2 * c₀) / ((Real.log H) ^ (2 / 3 : ℝ) * (Real.log (Real.log H)) ^ (1 / 3 : ℝ)) by ring,
        Real.div_rpow (by positivity) (by positivity)]
      congr 1
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hLpos.le,
        ← Real.rpow_mul hLLpos.le, show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
        show (1 / 3 : ℝ) * (3 / 2 : ℝ) = 1 / 2 by norm_num]
    rw [hpow_eq]
    have hLL12 : (1 : ℝ) ≤ (Real.log (Real.log H)) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow hLL1 (by norm_num)
    have hlog2H_nn : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
    calc B₂ * ((2 * c₀) ^ (3 / 2 : ℝ) / (Real.log H * (Real.log (Real.log H)) ^ (1 / 2 : ℝ))) *
            Real.log (2 * H)
        ≤ B₂ * ((2 * c₀) ^ (3 / 2 : ℝ) / (Real.log H * 1)) * (2 * Real.log H) := by gcongr
      _ = 2 * B₂ * (2 * c₀) ^ (3 / 2 : ℝ) := by field_simp [hLpos.ne']
      _ ≤ Real.log (Real.log H) := (le_max_right _ _).trans hLL_big
  have hev := (eventually_ge_atTop (max (T₁ + 6) (max (H₁' + 4) 16))).and <|
    (hL_top.eventually_ge_atTop (16 : ℝ)).and <| (hLL_top.eventually_ge_atTop (2 : ℝ)).and <|
    (hη_tend.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 64))).and <|
    hcenter_ev.and <| hrich_ev.and (hLL_top.eventually_ge_atTop (Real.log C₂ + Real.log 2))
  rcases eventually_atTop.mp hev with ⟨H₀_raw, hH₀_raw⟩
  set T₀ : ℝ := max H₀_raw 16
  refine ⟨c₀, hc₀, 1, zero_lt_one, 50, by norm_num, T₀, le_max_right _ _, ?_⟩
  intro s hT₀ hs_lo hs_hi
  set t : ℝ := s.im; set H : ℝ := |t| + 3; set L : ℝ := Real.log H; set LL : ℝ := Real.log L
  rcases hH₀_raw H (by have : H₀_raw ≤ T₀ := le_max_left _ _; dsimp only [H, t]; linarith) with
    ⟨hH_big, hL16, hLL2, hη_small, hcenter_le, hrich_exp, hlogC2⟩
  have hT₁_t : T₁ ≤ |t| := by
    have h1 : T₁ + 6 ≤ H := (le_max_left _ _).trans hH_big
    dsimp only [H] at h1; linarith
  have hLpos : 0 < L := by linarith
  have hLLpos : 0 < LL := by linarith
  set η : ℝ := c₀ / (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ))
  have hη_pos : 0 < η := by positivity
  have hs_ne0 : riemannZeta s ≠ 0 := hzf s hT₁_t (by
    have hdiv := div_lt_div_of_pos_right (show c₀ < A₁ by dsimp only [c₀]; linarith)
      (by positivity : 0 < L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ))
    linarith)
  refine ⟨hs_ne0, ?_⟩
  by_cases hre_right : 1 + 2 * η ≤ s.re
  · exact (DirichletCharacter.inv_norm_riemannZeta_le (s := s) (by linarith)).trans <|
      (by gcongr; linarith : 1 + 1 / (s.re - 1) ≤ 1 + 1 / (2 * η)).trans <|
      hcenter_le.trans (by
        rw [one_mul]; exact (Real.rpow_one L).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)))
  push Not at hre_right
  set s₁ : ℂ := ((1 + 2 * η : ℝ) : ℂ) + (t : ℂ) * I
  set R_out : ℝ := (7 / 2 : ℝ) * η
  have hRout_pos : 0 < R_out := by positivity
  have hball_props : ∀ z ∈ ball s₁ R_out,
      (7 / 8 : ℝ) ≤ z.re ∧ z.re ≤ 2 ∧ 1 ≤ |z.im| ∧ z ≠ 1 ∧
      H₁' ≤ |z.im| + 3 ∧ |z.im| + 3 ≤ 2 * H ∧ max 0 (1 - z.re) ≤ 2 * η ∧ riemannZeta z ≠ 0 := by
    intro z hz
    have hdist : ‖z - s₁‖ < R_out := by simpa only [mem_ball, dist_eq_norm] using hz
    have hre_d : |z.re - (1 + 2 * η)| < R_out :=
      lt_of_le_of_lt (by simpa [s₁] using Complex.abs_re_le_norm (z - s₁)) hdist
    have him_d : |z.im - t| < R_out :=
      lt_of_le_of_lt (by simpa [s₁] using Complex.abs_im_le_norm (z - s₁)) hdist
    have hz_lo : 1 - (3 / 2 : ℝ) * η < z.re := by
      dsimp only [R_out] at hre_d; linarith [(abs_lt.mp hre_d).1]
    have hz_hi : z.re ≤ 2 := by dsimp only [R_out] at hre_d; linarith [(abs_lt.mp hre_d).2]
    have ht_16 : 16 ≤ |t| := (le_max_right H₀_raw 16).trans hT₀
    have hz_im_lo : |t| - 1 ≤ |z.im| := by
      have h1 := abs_sub_abs_le_abs_sub t z.im; rw [abs_sub_comm] at h1
      dsimp only [R_out] at him_d; linarith [(abs_lt.mp him_d).2]
    have hz_im_hi : |z.im| ≤ |t| + 1 := by
      have h1 := abs_sub_abs_le_abs_sub z.im t
      dsimp only [R_out] at him_d; linarith [(abs_lt.mp him_d).2]
    have hz_im1 : 1 ≤ |z.im| := by linarith
    have hz_ne1 : z ≠ 1 := fun h ↦ by rw [h, one_im, abs_zero] at hz_im1; linarith
    have hH₁'_z : H₁' ≤ |z.im| + 3 := by
      have h1 : H₁' + 4 ≤ H := ((le_max_left (H₁' + 4) 16).trans (le_max_right _ _)).trans hH_big
      dsimp only [H] at h1; linarith
    have hHz_le : |z.im| + 3 ≤ 2 * H := by dsimp only [H]; linarith
    refine ⟨by linarith, hz_hi, hz_im1, hz_ne1, hH₁'_z, hHz_le,
      max_le (by positivity) (by linarith), ?_⟩
    refine hzf z (by
      have h1 : T₁ + 6 ≤ H := (le_max_left _ _).trans hH_big
      dsimp only [H] at h1; linarith) ?_
    set Lz : ℝ := Real.log (|z.im| + 3)
    set LLz : ℝ := Real.log Lz
    have hLz_le : Lz ≤ 2 * L := by
      have h1 := Real.log_le_log (by linarith [abs_nonneg z.im]) hHz_le
      rw [Real.log_mul (by norm_num) (by dsimp only [H]; linarith [abs_nonneg t])] at h1
      linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2)
        (by dsimp only [H]; linarith [abs_nonneg t] : (2 : ℝ) ≤ H)]
    have hLz_gt1 : 1 < Lz := (Real.log_exp 1).symm.trans_lt
      (Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
    have hLLz_pos : 0 < LLz := Real.log_pos hLz_gt1
    have hLLz_le : LLz ≤ 2 * LL := by
      have h1 := Real.log_le_log (by linarith) hLz_le
      rw [Real.log_mul (by norm_num) hLpos.ne'] at h1; linarith [Real.log_two_lt_d9]
    have hdenom_le :
        Lz ^ (2 / 3 : ℝ) * LLz ^ (1 / 3 : ℝ) ≤ 2 * (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ)) := by
      calc Lz ^ (2 / 3 : ℝ) * LLz ^ (1 / 3 : ℝ)
          ≤ (2 * L) ^ (2 / 3 : ℝ) * (2 * LL) ^ (1 / 3 : ℝ) := by gcongr
        _ = ((2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ)) *
              (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ)) := by
            rw [Real.mul_rpow zero_le_two hLpos.le, Real.mul_rpow zero_le_two hLLpos.le]; ring
        _ = 2 * (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ)) := by
            rw [← Real.rpow_add zero_lt_two]; norm_num
    have h2η_le : 2 * η ≤ A₁ / (Lz ^ (2 / 3 : ℝ) * LLz ^ (1 / 3 : ℝ)) := by
      rw [show 2 * η = A₁ / (2 * (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ))) by dsimp only [η, c₀]; ring]
      exact div_le_div_of_nonneg_left hA₁.le (by positivity) hdenom_le
    linarith
  have hsc : IsSimplyConnected (ball s₁ R_out) := by
    have : ContractibleSpace (ball s₁ R_out) := Metric.contractibleSpace_ball hRout_pos
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨g₀, hg₀_diff, hg₀_exp⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball
    (fun z hz ↦ (differentiableAt_riemannZeta (hball_props z hz).2.2.2.1).differentiableWithinAt)
    (by rintro ⟨z, hz, h0⟩; exact (hball_props z hz).2.2.2.2.2.2.2 h0)
  set χ₁ := (1 : DirichletCharacter ℂ 1)
  set w₁ : ℂ := LSeries χ₁.eulerLogCoeff s₁
  have hs₁_re1 : 1 < s₁.re := by simp [s₁]; linarith
  have hexp_w₁ : Complex.exp w₁ = riemannZeta s₁ := by
    simpa only [w₁, DirichletCharacter.LFunction_modOne_eq] using
      χ₁.exp_LSeries_eulerLogCoeff hs₁_re1
  set g : ℂ → ℂ := fun z ↦ g₀ z + (w₁ - g₀ s₁)
  have hg_exp : ∀ z ∈ ball s₁ R_out, Complex.exp (g z) = riemannZeta z := fun z hz ↦ by
    have h1 : Complex.exp (g₀ s₁) = riemannZeta s₁ := hg₀_exp (mem_ball_self hRout_pos)
    dsimp only [g]
    rw [Complex.exp_add, Complex.exp_sub, hexp_w₁, h1,
      div_self (riemannZeta_ne_zero_of_one_le_re hs₁_re1.le), mul_one]
    exact hg₀_exp hz
  set f : ℂ → ℂ := fun w ↦ g (s₁ + w)
  have hf_diff : DifferentiableOn ℂ f (ball 0 R_out) :=
    (hg₀_diff.add_const _).comp (differentiable_const s₁ |>.add differentiable_id).differentiableOn
      fun w hw ↦ by simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
  have hf_re : Set.MapsTo f (ball 0 R_out) {u : ℂ | u.re ≤ 3 * LL} := by
    intro w hw
    have hz : s₁ + w ∈ ball s₁ R_out := by
      simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
    obtain ⟨hz78, hz2, hzim1, _, hH₁'_z, hHz_le, h1m_le, hzne0⟩ := hball_props (s₁ + w) hz
    have hlog_eq : (f w).re = Real.log ‖riemannZeta (s₁ + w)‖ := by
      rw [← hg_exp (s₁ + w) hz, Complex.norm_exp, Real.log_exp]
    rw [Set.mem_ofPred_eq, hlog_eq]
    have hHz_pos : 0 < |(s₁ + w).im| + 3 := by linarith [abs_nonneg (s₁ + w).im]
    have hlogHz_pos : 0 < Real.log (|(s₁ + w).im| + 3) :=
      Real.log_pos (by linarith [abs_nonneg (s₁ + w).im])
    have hlog_le :=
      Real.log_le_log (norm_pos_iff.mpr hzne0) (hrich_ζ (s₁ + w) hz78 hz2 hzim1 hH₁'_z)
    rw [Real.log_mul (by positivity) hlogHz_pos.ne',
      Real.log_mul hC₂.ne' (Real.rpow_pos_of_pos hHz_pos _).ne', Real.log_rpow hHz_pos] at hlog_le
    have hlogHz_le2 : Real.log (|(s₁ + w).im| + 3) ≤ Real.log (2 * H) :=
      Real.log_le_log hHz_pos hHz_le
    have h2H_le : Real.log (2 * H) ≤ 2 * L := by
      rw [Real.log_mul (by norm_num) (by dsimp only [H]; linarith [abs_nonneg t])]
      linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2)
        (by dsimp only [H]; linarith [abs_nonneg t] : (2 : ℝ) ≤ H)]
    have hlog_logHz : Real.log (Real.log (|(s₁ + w).im| + 3)) ≤ Real.log 2 + LL :=
      (Real.log_le_log hlogHz_pos (hlogHz_le2.trans h2H_le)).trans_eq
        (Real.log_mul (by norm_num) hLpos.ne')
    have hterm2 :
        B₂ * (max 0 (1 - (s₁ + w).re)) ^ (3 / 2 : ℝ) * Real.log (|(s₁ + w).im| + 3) ≤ LL :=
      (by gcongr : _ ≤ B₂ * (2 * η) ^ (3 / 2 : ℝ) * Real.log (2 * H)).trans hrich_exp
    linarith
  have hf0_norm : ‖f 0‖ ≤ LL := by
    rw [show f 0 = w₁ by simp [f, g]]
    have h2 := norm_LSeries_eulerLogCoeff_one_le_log hs₁_re1
    rw [show s₁.re - 1 = 2 * η by simp [s₁]] at h2
    exact h2.trans (Real.log_le_log (by positivity) hcenter_le)
  set w₀ : ℂ := s - s₁
  have hw₀_norm : ‖w₀‖ ≤ 3 * η := by
    have hsub : w₀ = ((s.re - (1 + 2 * η) : ℝ) : ℂ) := by apply Complex.ext <;> simp [w₀, s₁, t]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hw₀_mem : w₀ ∈ ball 0 R_out := by rw [mem_ball_zero_iff]; dsimp only [R_out]; linarith
  have hbc := Complex.borelCaratheodory (by linarith : 0 < 3 * LL) hf_diff hf_re hRout_pos hw₀_mem
  have hden_ge : (1 / 2 : ℝ) * η ≤ R_out - ‖w₀‖ := by dsimp only [R_out]; linarith
  have hbc1 : 2 * (3 * LL) * ‖w₀‖ / (R_out - ‖w₀‖) ≤ 36 * LL := by
    calc 2 * (3 * LL) * ‖w₀‖ / (R_out - ‖w₀‖)
        ≤ 2 * (3 * LL) * (3 * η) / ((1 / 2 : ℝ) * η) :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) hden_ge
      _ = 36 * LL := by field_simp [hη_pos.ne']; ring
  have hbc2 : ‖f 0‖ * (R_out + ‖w₀‖) / (R_out - ‖w₀‖) ≤ 14 * LL := by
    calc ‖f 0‖ * (R_out + ‖w₀‖) / (R_out - ‖w₀‖)
        ≤ LL * (R_out + 3 * η) / ((1 / 2 : ℝ) * η) :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) hden_ge
      _ = 13 * LL := by dsimp only [R_out]; field_simp [hη_pos.ne']; ring
      _ ≤ 14 * LL := by linarith
  have hnorm_gs : ‖g s‖ ≤ 50 * LL := by rw [← show f w₀ = g s by simp [f, w₀]]; linarith
  have hs_ball : s ∈ ball s₁ R_out := by
    simpa only [mem_ball, dist_eq_norm] using mem_ball_zero_iff.mp hw₀_mem
  rw [norm_inv, ← hg_exp s hs_ball, Complex.norm_exp, ← Real.exp_neg, one_mul,
    Real.rpow_def_of_pos hLpos, mul_comm (Real.log L) (50 : ℝ)]
  exact Real.exp_le_exp.mpr (by
    simpa only [LL] using ((neg_le_abs _).trans (Complex.abs_re_le_norm (g s))).trans hnorm_gs)

/-! ### Section 3: Dirichlet Series and Cesàro Mellin Inversion for `Nat.totient` -/

private lemma LSeriesSummable_totient {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable (fun m : ℕ ↦ (Nat.totient m : ℂ)) s := by
  have h1 : Summable (fun m : ℕ ↦ (m : ℝ) ^ (1 - s.re)) :=
    (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < s.re - 1)).congr fun m ↦ by
      rcases eq_or_ne m 0 with rfl | hm
      · simp [Real.zero_rpow (by linarith : s.re - 1 ≠ 0),
          Real.zero_rpow (by linarith : 1 - s.re ≠ 0)]
      · rw [← Real.rpow_neg (Nat.cast_nonneg m), show -(s.re - 1) = 1 - s.re by ring]
  refine Summable.of_norm_bounded h1 fun m ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm
  · simp [LSeries.term, Real.zero_rpow (by linarith : 1 - s.re ≠ 0)]
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hphi : (Nat.totient m : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.totient_le m
    rw [LSeries.term_of_ne_zero hm, norm_div, Complex.norm_natCast,
      ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos]
    exact (div_le_div_of_nonneg_right hphi (by positivity)).trans_eq
      (by rw [Real.rpow_sub hm_pos, Real.rpow_one])

/-- **Dirichlet series of Euler's totient function**: for every `s : ℂ` with `2 < s.re`,
`LSeries (fun m ↦ (Nat.totient m : ℂ)) s = riemannZeta (s - 1) / riemannZeta s`. -/
theorem LSeries_totient_eq_div_riemannZeta {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun m : ℕ ↦ (Nat.totient m : ℂ)) s = riemannZeta (s - 1) / riemannZeta s := by
  have hs1 : 1 < s.re := by linarith
  have hs_sub : 1 < (s - 1).re := by simp; linarith
  have hconv : LSeries.convolution (fun m : ℕ ↦ (Nat.totient m : ℂ)) (1 : ℕ → ℂ) =
      fun n : ℕ ↦ (n : ℂ) := by
    rw [LSeries.convolution_def]; ext n; simp only [Pi.one_apply, mul_one]
    have hsum : ∑ p ∈ n.divisorsAntidiagonal, (Nat.totient p.1 : ℂ) =
        ∑ d ∈ n.divisors, (Nat.totient d : ℂ) := by
      refine Finset.sum_nbij (fun p ↦ p.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro p hp
        exact Nat.mem_divisors.mpr ⟨⟨p.2, (Nat.mem_divisorsAntidiagonal.mp hp).1.symm⟩,
          (Nat.mem_divisorsAntidiagonal.mp hp).2⟩
      · intro p hp q hq heq; dsimp only at heq
        exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left
          (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisorsAntidiagonal hp).1)
          (by rw [(Nat.mem_divisorsAntidiagonal.mp hp).1,
            ← (Nat.mem_divisorsAntidiagonal.mp hq).1, heq]))
      · intro d hd
        obtain ⟨⟨k, hk⟩, hn0⟩ := Nat.mem_divisors.mp hd
        exact ⟨(d, k), Nat.mem_divisorsAntidiagonal.mpr ⟨hk.symm, hn0⟩, rfl⟩
    rw [hsum, ← Nat.cast_sum, Nat.sum_totient]
  have hmul := LSeries_convolution' (LSeriesSummable_totient hs) (LSeriesSummable_one_iff.mpr hs1)
  rw [hconv, LSeries_one_eq_riemannZeta hs1] at hmul
  have hid : LSeries (fun n : ℕ ↦ (n : ℂ)) s = riemannZeta (s - 1) := by
    rw [← LSeries_one_eq_riemannZeta hs_sub]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Pi.one_apply,
        Complex.cpow_sub _ _ hn_ne, Complex.cpow_one, div_div_eq_mul_div, one_mul]
  rw [hid] at hmul
  exact eq_div_of_mul_eq (riemannZeta_ne_zero_of_one_le_re hs1.le) hmul.symm

/-- Elementary Cesàro Mellin kernel via Fourier inversion on `ℝ`:
for `y > 0` and `a > 0`,
`(1 / (2 * π)) * ∫ t : ℝ, y^(a + it + 1) / ((a + it)(a + it + 1)) = max 0 (y - 1)`. -/
private lemma cesaro_mellin_kernel_eq {y a : ℝ} (hy : 0 < y) (ha : 0 < a) :
    (1 / (2 * (π : ℂ))) *
        ∫ t : ℝ, (y : ℂ) ^ ((a : ℂ) + (t : ℂ) * I + 1) /
          (((a : ℂ) + (t : ℂ) * I) * ((a : ℂ) + (t : ℂ) * I + 1)) =
      ((max 0 (y - 1) : ℝ) : ℂ) := by
  -- Define `f u = e^{-a u} * max 0 (1 - e^{-u}) = (e^{-a u} - e^{-(a + 1) u})` on `u ≥ 0`,
  -- `0` on `u < 0`. Then `𝓕 f ξ = 1 / ((a + 2πi ξ)(a + 1 + 2πi ξ))`, and Fourier inversion
  -- at `u = log y` gives the result.
  let f : ℝ → ℂ := fun u ↦ if 0 ≤ u then
    Complex.exp ((-(a : ℂ)) * (u : ℂ)) - Complex.exp ((-(a + 1 : ℂ)) * (u : ℂ)) else 0
  have hf_cont : Continuous f := by
    refine Continuous.if_le (by fun_prop) continuous_const continuous_const continuous_id
      fun u hu ↦ ?_
    simp [← hu]
  have hf_int : Integrable f volume := by
    have h1 : IntegrableOn (fun u : ℝ ↦ Complex.exp ((-(a : ℂ)) * (u : ℂ)) -
        Complex.exp ((-(a + 1 : ℂ)) * (u : ℂ))) (Set.Ici 0) volume :=
      ((integrableOn_exp_mul_complex_Ioi (by simp [ha]) 0).sub
        (integrableOn_exp_mul_complex_Ioi (by simp; linarith) 0)).congr_set_ae
          MeasureTheory.Ioi_ae_eq_Ici.symm
    exact (integrable_indicator_iff measurableSet_Ici).mpr h1 |>.congr
      (Eventually.of_forall fun u ↦ by by_cases hu : 0 ≤ u <;> simp [f, Set.indicator, hu])
  have hf_fourier : ∀ ξ : ℝ, 𝓕 f ξ =
      1 / (((a : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) * ((a : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I + 1)) := by
    intro ξ
    rw [Real.fourier_real_eq_integral_exp_smul]
    set z : ℂ := (a : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I
    have hz1_re : (-z).re < 0 := by simp [z, ha]
    have hz2_re : (-(z + 1)).re < 0 := by simp [z]; linarith
    have heq_int : (∫ u : ℝ, Complex.exp (((-2 * π * u * ξ : ℝ) : ℂ) * I) • f u) =
        ∫ u in Set.Ioi (0 : ℝ),
          (Complex.exp ((-z) * (u : ℂ)) - Complex.exp ((-(z + 1)) * (u : ℂ))) := by
      have h1 : (∫ u : ℝ, Complex.exp (((-2 * π * u * ξ : ℝ) : ℂ) * I) • f u) =
          ∫ u in Set.Ici (0 : ℝ),
            (Complex.exp ((-z) * (u : ℂ)) - Complex.exp ((-(z + 1)) * (u : ℂ))) := by
        rw [← MeasureTheory.integral_indicator measurableSet_Ici]
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
        by_cases hu : 0 ≤ u
        · simp only [f, hu, ↓reduceIte, Set.indicator_of_mem (Set.mem_Ici.mpr hu), smul_eq_mul,
            mul_sub, ← Complex.exp_add]
          congr 1 <;> (congr 1; simp only [z]; push_cast; ring)
        · simp only [f, hu, ↓reduceIte, smul_zero,
            Set.indicator_of_notMem (show u ∉ Set.Ici (0 : ℝ) from hu)]
      rw [h1, MeasureTheory.integral_Ici_eq_integral_Ioi]
    rw [heq_int, MeasureTheory.integral_sub (integrableOn_exp_mul_complex_Ioi hz1_re 0)
        (integrableOn_exp_mul_complex_Ioi hz2_re 0),
      integral_exp_mul_complex_Ioi hz1_re 0, integral_exp_mul_complex_Ioi hz2_re 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hz0 : z ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [z] at this; linarith
    have hz1 : z + 1 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [z] at this; linarith
    field_simp [hz0, hz1]; ring
  have hFf_int : Integrable (𝓕 f) volume := by
    have hdom :
        Integrable (fun ξ : ℝ ↦ (1 / min (a * (a + 1)) (4 * π ^ 2)) * (1 + ξ ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.const_mul _
    refine hdom.mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
    · rw [show 𝓕 f = fun ξ : ℝ ↦ 1 / (((a : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) *
        ((a : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I + 1)) from funext hf_fourier]
      refine Continuous.aestronglyMeasurable (continuous_const.div (by fun_prop) fun ξ ↦ ?_)
      refine mul_ne_zero ?_ ?_
      · intro h; have := congrArg Complex.re h; simp at this; linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
    · rw [hf_fourier, norm_div, norm_one, norm_mul]
      set t : ℝ := 2 * π * ξ
      have hcs : (a * (a + 1) + t ^ 2) ^ 2 ≤
          (‖(a : ℂ) + (t : ℂ) * I‖ * ‖(a : ℂ) + (t : ℂ) * I + 1‖) ^ 2 := by
        rw [mul_pow ‖(a : ℂ) + (t : ℂ) * I‖, Complex.sq_norm, Complex.sq_norm,
          Complex.normSq_apply, Complex.normSq_apply]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero, one_re, add_im, mul_im, zero_add, one_im]
        nlinarith [sq_nonneg (a * t - (a + 1) * t)]
      have hden1 : a * (a + 1) + t ^ 2 ≤ ‖(a : ℂ) + (t : ℂ) * I‖ * ‖(a : ℂ) + (t : ℂ) * I + 1‖ :=
        le_of_sq_le_sq hcs (by positivity)
      have hc_pos : 0 < min (a * (a + 1)) (4 * π ^ 2) := lt_min (by positivity) (by positivity)
      have hden2 : min (a * (a + 1)) (4 * π ^ 2) * (1 + ξ ^ 2) ≤ a * (a + 1) + t ^ 2 := by
        have ht2 : t ^ 2 = 4 * π ^ 2 * ξ ^ 2 := by dsimp only [t]; ring
        rw [ht2]
        nlinarith [min_le_left (a * (a + 1)) (4 * π ^ 2), min_le_right (a * (a + 1)) (4 * π ^ 2),
          sq_nonneg ξ]
      rw [one_div, one_div, ← mul_inv]
      exact inv_anti₀ (by positivity) (hden2.trans hden1)
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) (Real.log y)
  have hinv_exp : (∫ ξ : ℝ, Complex.exp (((2 * π * ξ * Real.log y : ℝ) : ℂ) * I) * 𝓕 f ξ) =
      f (Real.log y) := by
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
    refine (MeasureTheory.integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)).trans hinv
    simp only [smul_eq_mul]; congr 2; push_cast; ring
  -- Substitute `t = 2 * π * ξ` using `Measure.integral_comp_mul_left`
  have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
  have hsub : (∫ t : ℝ, (y : ℂ) ^ ((a : ℂ) + (t : ℂ) * I + 1) /
        (((a : ℂ) + (t : ℂ) * I) * ((a : ℂ) + (t : ℂ) * I + 1))) =
      ((2 * π : ℝ) : ℂ) * (y : ℂ) ^ ((a + 1 : ℝ) : ℂ) * f (Real.log y) := by
    have hpull : (fun t : ℝ ↦ (y : ℂ) ^ ((a : ℂ) + (t : ℂ) * I + 1) /
        (((a : ℂ) + (t : ℂ) * I) * ((a : ℂ) + (t : ℂ) * I + 1))) =
        fun t : ℝ ↦ (y : ℂ) ^ ((a + 1 : ℝ) : ℂ) *
          (Complex.exp ((t : ℂ) * (Real.log y : ℂ) * I) /
            (((a : ℂ) + (t : ℂ) * I) * ((a : ℂ) + (t : ℂ) * I + 1))) := by
      ext t
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
        ← Complex.ofReal_log hy.le, ← mul_div_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hpull, MeasureTheory.integral_const_mul]
    have hch := Measure.integral_comp_mul_left (g := fun t : ℝ ↦
      Complex.exp ((t : ℂ) * (Real.log y : ℂ) * I) /
        (((a : ℂ) + (t : ℂ) * I) * ((a : ℂ) + (t : ℂ) * I + 1))) (2 * π)
    rw [abs_inv, abs_of_pos h2pi_pos] at hch
    have hch' : (∫ ξ : ℝ, Complex.exp (((2 * π * ξ * Real.log y : ℝ) : ℂ) * I) * 𝓕 f ξ) =
        ((2 * π : ℝ)⁻¹ : ℝ) • ∫ t : ℝ, Complex.exp ((t : ℂ) * (Real.log y : ℂ) * I) /
          (((a : ℂ) + (t : ℂ) * I) * ((a : ℂ) + (t : ℂ) * I + 1)) := by
      rw [← hch]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [hf_fourier ξ, mul_one_div]; congr 2; push_cast; ring
    rw [hinv_exp, Complex.real_smul] at hch'
    have h2pi_c : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2pi_pos.ne'
    have hint_val : (∫ t : ℝ, Complex.exp ((t : ℂ) * (Real.log y : ℂ) * I) /
        (((a : ℂ) + (t : ℂ) * I) * ((a : ℂ) + (t : ℂ) * I + 1))) =
        ((2 * π : ℝ) : ℂ) * f (Real.log y) := by
      have hm := congrArg (fun z : ℂ ↦ ((2 * π : ℝ) : ℂ) * z) hch'.symm
      rw [← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ h2pi_c, one_mul] at hm
      exact hm
    rw [hint_val]; ring
  rw [hsub]
  have h2pi_c : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hcancel :
      (1 / (2 * (π : ℂ))) *
          (((2 * π : ℝ) : ℂ) * (y : ℂ) ^ ((a + 1 : ℝ) : ℂ) * f (Real.log y)) =
      (y : ℂ) ^ ((a + 1 : ℝ) : ℂ) * f (Real.log y) := by
    push_cast; field_simp [h2pi_c]
  rw [hcancel]
  by_cases hy1 : 1 ≤ y
  · have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
    simp only [f, hlog_nn, ↓reduceIte, max_eq_right (sub_nonneg.mpr hy1)]
    rw [mul_sub, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
      ← Complex.ofReal_log hy.le, ← Complex.exp_add, ← Complex.exp_add]
    have h1 :
        (Real.log y : ℂ) * ((a + 1 : ℝ) : ℂ) + (-(a : ℂ)) * (Real.log y : ℂ) =
          (Real.log y : ℂ) := by
      push_cast; ring
    have h2 : (Real.log y : ℂ) * ((a + 1 : ℝ) : ℂ) + (-(a + 1 : ℂ)) * (Real.log y : ℂ) = 0 := by
      push_cast; ring
    rw [h1, h2, Complex.exp_zero, ← Complex.ofReal_exp, Real.exp_log hy, Complex.ofReal_sub,
      Complex.ofReal_one]
  · push Not at hy1
    have hlog_neg : ¬ 0 ≤ Real.log y := not_le.mpr (Real.log_neg hy hy1)
    simp [f, hlog_neg, max_eq_left (by linarith : y - 1 ≤ 0)]

/-- **Cesàro Mellin inversion formula for `totientCesaroSum`**:
for all `x > 0` and `a > 2`,
`(totientCesaroSum x : ℂ) =`
`(1 / (2 * π)) * ∫ t : ℝ, ζ(a + i t - 1) * x^(a + i t + 1) / (ζ(a + i t) * (a + i t) *`
`(a + i t + 1))`. -/
theorem totientCesaroSum_eq_vertical_integral {x a : ℝ} (hx : 0 < x) (ha : 2 < a) :
    (totientCesaroSum x : ℂ) =
      (1 / (2 * (π : ℂ))) *
        ∫ t : ℝ,
          riemannZeta ((a : ℂ) + (t : ℂ) * I - 1) * (x : ℂ) ^ ((a : ℂ) + (t : ℂ) * I + 1) /
            (riemannZeta ((a : ℂ) + (t : ℂ) * I) * ((a : ℂ) + (t : ℂ) * I) *
              ((a : ℂ) + (t : ℂ) * I + 1)) := by
  let G : ℕ → ℝ → ℂ := fun m t ↦
    if m = 0 then 0 else
      (Nat.totient m : ℂ) * (m : ℂ) *
        (((x / (m : ℝ) : ℝ) : ℂ) ^ ((a : ℂ) + (t : ℂ) * I + 1) /
          (((a : ℂ) + (t : ℂ) * I) * ((a : ℂ) + (t : ℂ) * I + 1)))
  have hterm_norm : ∀ (m : ℕ) (t : ℝ),
      ‖G m t‖ ≤ (if m = 0 then 0 else (Nat.totient m : ℝ) * x ^ (a + 1) / (m : ℝ) ^ a) *
        (1 + t ^ 2)⁻¹ := by
    intro m t
    rcases eq_or_ne m 0 with rfl | hm
    · simp [G]
    · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      have hxm_pos : 0 < x / (m : ℝ) := div_pos hx hm_pos
      simp only [G, hm, ↓reduceIte, norm_mul, norm_div, Complex.norm_natCast]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hxm_pos,
        show ((a : ℂ) + (t : ℂ) * I + 1).re = a + 1 by simp]
      have hden : 1 + t ^ 2 ≤ ‖(a : ℂ) + (t : ℂ) * I‖ * ‖(a : ℂ) + (t : ℂ) * I + 1‖ := by
        have hcs : (a * (a + 1) + t ^ 2) ^ 2 ≤
            (‖(a : ℂ) + (t : ℂ) * I‖ * ‖(a : ℂ) + (t : ℂ) * I + 1‖) ^ 2 := by
          rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
            add_zero, one_re, add_im, mul_im, zero_add, one_im]
          nlinarith [sq_nonneg (a * t - (a + 1) * t)]
        linarith [le_of_sq_le_sq hcs (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
          show 1 ≤ a * (a + 1) by nlinarith]
      have hpow_eq : (m : ℝ) * (x / (m : ℝ)) ^ (a + 1) = x ^ (a + 1) / (m : ℝ) ^ a := by
        rw [Real.div_rpow hx.le hm_pos.le, Real.rpow_add hm_pos, Real.rpow_one]
        field_simp [hm_pos.ne', (Real.rpow_pos_of_pos hm_pos a).ne']
      calc (Nat.totient m : ℝ) * (m : ℝ) *
              ((x / (m : ℝ)) ^ (a + 1) / (‖(a : ℂ) + (t : ℂ) * I‖ * ‖(a : ℂ) + (t : ℂ) * I + 1‖))
          = ((Nat.totient m : ℝ) * ((m : ℝ) * (x / (m : ℝ)) ^ (a + 1))) /
              (‖(a : ℂ) + (t : ℂ) * I‖ * ‖(a : ℂ) + (t : ℂ) * I + 1‖) := by ring
        _ = ((Nat.totient m : ℝ) * x ^ (a + 1) / (m : ℝ) ^ a) /
              (‖(a : ℂ) + (t : ℂ) * I‖ * ‖(a : ℂ) + (t : ℂ) * I + 1‖) := by rw [hpow_eq]; ring
        _ ≤ ((Nat.totient m : ℝ) * x ^ (a + 1) / (m : ℝ) ^ a) / (1 + t ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = (Nat.totient m : ℝ) * x ^ (a + 1) / (m : ℝ) ^ a * (1 + t ^ 2)⁻¹ := div_eq_mul_inv _ _
  have hG_int : ∀ m : ℕ, Integrable (G m) volume := fun m ↦ by
    refine (integrable_inv_one_add_sq.const_mul
      (if m = 0 then 0 else (Nat.totient m : ℝ) * x ^ (a + 1) / (m : ℝ) ^ a)).mono' ?_
      (Eventually.of_forall (hterm_norm m))
    rcases eq_or_ne m 0 with rfl | hm
    · exact aestronglyMeasurable_const
    · simp only [G, hm, ↓reduceIte]
      have hxm_ne : ((x / (m : ℝ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (div_pos hx (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))).ne'
      refine (continuous_const.mul ((Continuous.const_cpow (by fun_prop) (Or.inl hxm_ne)).div
        (by fun_prop) fun t ↦ mul_ne_zero ?_ ?_)).aestronglyMeasurable
      · intro h; have := congrArg Complex.re h; simp at this; linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
  have hG_sum_norm : Summable (fun m : ℕ ↦ ∫ t : ℝ, ‖G m t‖) := by
    have hbase : Summable (fun m : ℕ ↦ (x ^ (a + 1) * π) * (m : ℝ) ^ (1 - a)) :=
      Summable.mul_left _ <|
        (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < a - 1)).congr fun m ↦ by
        rcases eq_or_ne m 0 with rfl | hm
        · simp [Real.zero_rpow (by linarith : a - 1 ≠ 0),
            Real.zero_rpow (by linarith : 1 - a ≠ 0)]
        · rw [← Real.rpow_neg (Nat.cast_nonneg m), show -(a - 1) = 1 - a by ring]
    refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) hbase
    have hdom := integrable_inv_one_add_sq.const_mul
      (if m = 0 then (0 : ℝ) else (Nat.totient m : ℝ) * x ^ (a + 1) / (m : ℝ) ^ a)
    refine (integral_mono (hG_int m).norm hdom (hterm_norm m)).trans ?_
    rw [integral_const_mul, integral_univ_inv_one_add_sq]
    rcases eq_or_ne m 0 with rfl | hm
    · simp [Real.zero_rpow (by linarith : 1 - a ≠ 0)]
    · simp only [hm, ↓reduceIte]
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      have hphi : (Nat.totient m : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.totient_le m
      have h1 : (Nat.totient m : ℝ) / (m : ℝ) ^ a ≤ (m : ℝ) ^ (1 - a) :=
        (div_le_div_of_nonneg_right hphi (by positivity)).trans_eq
          (by rw [Real.rpow_sub hm_pos, Real.rpow_one])
      calc (Nat.totient m : ℝ) * x ^ (a + 1) / (m : ℝ) ^ a * π
          = (x ^ (a + 1) * π) * ((Nat.totient m : ℝ) / (m : ℝ) ^ a) := by ring
        _ ≤ (x ^ (a + 1) * π) * (m : ℝ) ^ (1 - a) := by gcongr
  have hsum_pt : ∀ t : ℝ, ∑' m : ℕ, G m t =
      riemannZeta ((a : ℂ) + (t : ℂ) * I - 1) * (x : ℂ) ^ ((a : ℂ) + (t : ℂ) * I + 1) /
        (riemannZeta ((a : ℂ) + (t : ℂ) * I) * ((a : ℂ) + (t : ℂ) * I) *
          ((a : ℂ) + (t : ℂ) * I + 1)) := by
    intro t; set s : ℂ := (a : ℂ) + (t : ℂ) * I; have hs : 2 < s.re := by simpa [s] using ha
    have hrew : ∀ m : ℕ, G m t =
        LSeries.term (fun k : ℕ ↦ (Nat.totient k : ℂ)) s m *
          ((x : ℂ) ^ (s + 1) / (s * (s + 1))) := by
      intro m
      rcases eq_or_ne m 0 with rfl | hm
      · simp [G, LSeries.term]
      · simp only [G, hm, ↓reduceIte, LSeries.term_of_ne_zero hm]
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
        have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
        have hdiv :
            (((x / (m : ℝ) : ℝ) : ℂ)) ^ (s + 1) = (x : ℂ) ^ (s + 1) / (m : ℂ) ^ (s + 1) := by
          rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hx.le hm_pos.le,
            Complex.ofReal_natCast]
        change
          (Nat.totient m : ℂ) * (m : ℂ) * ((((x / (m : ℝ) : ℝ) : ℂ)) ^ (s + 1) / (s * (s + 1))) =
            _
        rw [hdiv, Complex.cpow_add _ _ hm_ne, Complex.cpow_one]
        have hms_ne : (m : ℂ) ^ s ≠ 0 := by
          rw [Complex.cpow_def_of_ne_zero hm_ne]; exact Complex.exp_ne_zero _
        field_simp [hm_ne, hms_ne]
    simp_rw [hrew]; rw [tsum_mul_right]
    change LSeries (fun k : ℕ ↦ (Nat.totient k : ℂ)) s * ((x : ℂ) ^ (s + 1) / (s * (s + 1))) = _
    rw [LSeries_totient_eq_div_riemannZeta hs]
    have hζne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by linarith)
    have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs; linarith
    have hs1 : s + 1 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
    field_simp [hζne, hs0, hs1]
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_sum_norm
  simp_rw [hsum_pt] at hswap
  rw [← hswap, ← tsum_mul_left]
  have hterm_val : ∀ m : ℕ, (1 / (2 * (π : ℂ))) * (∫ t : ℝ, G m t) =
      if m ∈ Finset.Icc 1 ⌊x⌋₊ then (((x - (m : ℝ)) * (Nat.totient m : ℝ) : ℝ) : ℂ) else 0 := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · simp [G]
    · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      have hxm_pos : 0 < x / (m : ℝ) := div_pos hx hm_pos
      have hpull : (∫ t : ℝ, G m t) = ((Nat.totient m : ℂ) * (m : ℂ)) *
          ∫ t : ℝ, (((x / (m : ℝ) : ℝ) : ℂ) ^ ((a : ℂ) + (t : ℂ) * I + 1) /
            (((a : ℂ) + (t : ℂ) * I) * ((a : ℂ) + (t : ℂ) * I + 1))) := by
        simp only [G, hm, ↓reduceIte]; exact MeasureTheory.integral_const_mul _ _
      rw [hpull, mul_left_comm, cesaro_mellin_kernel_eq hxm_pos (by linarith)]
      by_cases hmem : m ∈ Finset.Icc 1 ⌊x⌋₊
      · simp only [hmem, ↓reduceIte]
        have hmx : (m : ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp (Finset.mem_Icc.mp hmem).2
        rw [max_eq_right (sub_nonneg.mpr ((one_le_div hm_pos).mpr hmx))]
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hm_pos.ne']
      · simp only [hmem, ↓reduceIte]
        have hgt : x < (m : ℝ) := not_le.mp fun h ↦
          hmem (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm, (Nat.le_floor_iff hx.le).mpr h⟩)
        rw [max_eq_left (sub_nonpos.mpr ((div_le_one hm_pos).mpr hgt.le)), Complex.ofReal_zero,
          mul_zero]
  simp_rw [hterm_val]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊) (fun m hm ↦ by simp [hm]), totientCesaroSum_def,
    Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun m hm ↦ by simp [hm]

end Papers.arxiv_2103_13619
