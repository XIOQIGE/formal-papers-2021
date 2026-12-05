/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Farmer, "Strong multiplicity one
   for the Selberg class", arXiv:2101.02771, https://arxiv.org/abs/2101.02771, DOI:
   https://doi.org/10.1112/mtk.12093. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Papers.arxiv_2101_02771.Kernel

import PaperLib.NumberTheory.SelbergClass.HurwitzChebyshev
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Vertical-Line Digamma, Trigamma, and Shifted Kernel Integral Bounds

Vertical-line digamma and trigamma estimates together with auxiliary shifted kernel integral
bounds in Michael Farmer, *"Strong multiplicity one for the Selberg class"* (`arXiv:2101.02771`,
Sections 2–4):

1. **Vertical-line digamma and trigamma bounds** (`exists_norm_digamma_sub_log_le`,
   `exists_norm_polygamma_one_le`): uniform bounds
   $\|\psi(z(r)) - \log z(r)\| \ll \|z(r)\|^{-1}$ and
   $\|\psi_1(z(r))\| \ll \|z(r)\|^{-1}$ along vertical lines
   $z(r) = \lambda(1/2 + ir) + \mu$ with $\lambda > 0$ and $\mathrm{Re}(\mu) \ge 0$.
2. **Auxiliary shifted kernel integral bounds** (`integral_fourier_shift_scale`,
   `integral_abs_farmerFourier_div_one_add_le`, `exists_log_gammaArg_bounds`,
   `integrable_abs_farmerFourier_mul_one_add`, `integrable_archimedeanLogDerivSum_mul`):
   integrability and growth estimates for $h_\mu(L(r - t))$ weighted against
   $(1 + |r|)^{-1}$ and logarithmic Gamma derivatives.

## Main declarations

- `Papers.«arxiv-2101.02771».gammaArg`, `gammaDigammaTerm`
- `Papers.«arxiv-2101.02771».exists_norm_digamma_sub_log_le`
- `Papers.«arxiv-2101.02771».exists_norm_polygamma_one_le`
- `Papers.«arxiv-2101.02771».integral_fourier_shift_scale`
- `Papers.«arxiv-2101.02771».integral_abs_farmerFourier_div_one_add_le`
- `Papers.«arxiv-2101.02771».exists_log_gammaArg_bounds`
- `Papers.«arxiv-2101.02771».integrable_abs_farmerFourier_mul_one_add`
- `Papers.«arxiv-2101.02771».integrable_archimedeanLogDerivSum_mul`

## Source correspondence

- `main.tex` (`arXiv:2101.02771`):
  - Section 4 (Proof of Lemma 2.1, eq. (18)–(22), and Proof of Lemma 3.1):
    `exists_norm_digamma_sub_log_le`, `exists_norm_polygamma_one_le`,
    `integral_abs_farmerFourier_div_one_add_le`, `exists_log_gammaArg_bounds`.
-/

public section

namespace Papers.arxiv_2101_02771

open Complex Filter MeasureTheory Set Topology SelbergClass

noncomputable section

/-! ### 1. Vertical-Line Digamma and Trigamma Bounds -/

/-- Shifted vertical-line Gamma argument $\lambda(1/2 + ir) + \mu$. -/
@[expose] def gammaArg (lam : ℝ) (mu : ℂ) (r : ℝ) : ℂ :=
  (lam : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + mu

theorem gammaArg_def (lam : ℝ) (mu : ℂ) (r : ℝ) :
    gammaArg lam mu r = (lam : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + mu := rfl

theorem gammaArg_re (lam : ℝ) (mu : ℂ) (r : ℝ) :
    (gammaArg lam mu r).re = lam / 2 + mu.re := by
  simp [gammaArg, Complex.add_re, Complex.mul_re]; ring

theorem gammaArg_im (lam : ℝ) (mu : ℂ) (r : ℝ) :
    (gammaArg lam mu r).im = lam * r + mu.im := by
  simp [gammaArg, Complex.add_im, Complex.mul_im]

theorem gammaArg_re_pos {lam : ℝ} (hlam : 0 < lam) {mu : ℂ} (hmu : 0 ≤ mu.re) (r : ℝ) :
    0 < (gammaArg lam mu r).re := by
  rw [gammaArg_re]; linarith

theorem norm_gammaArg_ge_half {lam : ℝ} {mu : ℂ} (hmu : 0 ≤ mu.re) (r : ℝ) :
    lam / 2 ≤ ‖gammaArg lam mu r‖ :=
  (by rw [gammaArg_re]; linarith : lam / 2 ≤ (gammaArg lam mu r).re).trans
    ((le_abs_self _).trans (Complex.abs_re_le_norm _))

theorem gammaArg_add_natCast_ne_zero {lam : ℝ} (hlam : 0 < lam) {mu : ℂ} (hmu : 0 ≤ mu.re)
    (r : ℝ) (k : ℕ) : gammaArg lam mu r + k ≠ 0 := by
  intro hk; have hre := congrArg Complex.re hk
  simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
  linarith [gammaArg_re_pos hlam hmu r, Nat.cast_nonneg (α := ℝ) k]

theorem norm_add_conj_le (z : ℂ) : ‖z + starRingEnd ℂ z‖ ≤ 2 * ‖z‖ :=
  (norm_add_le z (starRingEnd ℂ z)).trans (by rw [Complex.norm_conj]; linarith)

theorem two_le_sqrt {T : ℝ} (hT : 4 ≤ T) : 2 ≤ Real.sqrt T := by
  rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]]
  exact Real.sqrt_le_sqrt hT

theorem sq_le_rpow_sub_one {x μ : ℝ} (hx : 1 ≤ x) (hμ : 3 ≤ μ) : x ^ 2 ≤ x ^ (μ - 1) := by
  have h := Real.rpow_le_rpow_of_exponent_le hx (by linarith : (2 : ℝ) ≤ μ - 1)
  rwa [Real.rpow_two] at h

theorem continuous_sum_fin {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = (f a + fun x ↦ ∑ i ∈ s, f i x) := by
      ext x; simp [Finset.sum_insert ha]
    rw [heq]; exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem hasDerivAt_sum_fin {ι : Type*} (s : Finset ι) (f f' : ι → ℝ → ℂ) (x : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i x) x) :
    HasDerivAt (fun t ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, f' i x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℂ)
  | @insert a s ha ih =>
    have heq1 : (fun t ↦ ∑ i ∈ insert a s, f i t) = (f a + fun t ↦ ∑ i ∈ s, f i t) := by
      ext t; simp [Finset.sum_insert ha]
    have heq2 : (∑ i ∈ insert a s, f' i x) = f' a x + ∑ i ∈ s, f' i x := Finset.sum_insert ha
    rw [heq1, heq2]; exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem continuous_digamma_gammaArg {lam : ℝ} (hlam : 0 < lam) {mu : ℂ} (hmu : 0 ≤ mu.re)
    (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous fun x ↦ Complex.digamma (gammaArg lam mu (f x)) := by
  have hz : Continuous (gammaArg lam mu) := by unfold gammaArg; fun_prop
  rw [continuous_iff_continuousAt]; intro x
  have hd := (Complex.differentiableAt_polygamma 0
    (gammaArg_add_natCast_ne_zero hlam hmu (f x))).continuousAt
  rw [show Complex.polygamma 0 = Complex.digamma from funext Complex.polygamma_zero] at hd
  exact (hd.comp (hz.continuousAt (x := f x))).comp (hf.continuousAt (x := x))

theorem continuous_polygamma_one_gammaArg {lam : ℝ} (hlam : 0 < lam) {mu : ℂ} (hmu : 0 ≤ mu.re)
    (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous fun x ↦ Complex.polygamma 1 (gammaArg lam mu (f x)) := by
  have hz : Continuous (gammaArg lam mu) := by unfold gammaArg; fun_prop
  rw [continuous_iff_continuousAt]; intro x
  exact ((Complex.differentiableAt_polygamma 1
    (gammaArg_add_natCast_ne_zero hlam hmu (f x))).continuousAt.comp
    (hz.continuousAt (x := f x))).comp (hf.continuousAt (x := x))

theorem exists_norm_gammaArg_ge_one_add {lam : ℝ} (hlam : 0 < lam)
    {mu : ℂ} (hmu : 0 ≤ mu.re) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, c * (1 + |r|) ≤ ‖gammaArg lam mu r‖ := by
  let K : ℝ := 2 / lam + (1 + 2 * |mu.im| / lam) / lam
  have hK : 0 < K := by positivity
  refine ⟨K⁻¹, inv_pos.mpr hK, fun r ↦ ?_⟩; rw [inv_mul_le_iff₀ hK]
  have hnorm_half : lam / 2 ≤ ‖gammaArg lam mu r‖ := norm_gammaArg_ge_half hmu r
  have h1 : 1 ≤ (2 / lam) * ‖gammaArg lam mu r‖ :=
    (by field_simp [hlam.ne'] : (1 : ℝ) = (2 / lam) * (lam / 2)).le.trans
      (mul_le_mul_of_nonneg_left hnorm_half (by positivity))
  have him : |lam * r + mu.im| ≤ ‖gammaArg lam mu r‖ := by
    rw [← gammaArg_im]; exact Complex.abs_im_le_norm _
  have hr_abs : lam * |r| ≤ |lam * r + mu.im| + |mu.im| := by
    have htri : |lam * r| = |(lam * r + mu.im) + (-mu.im)| := by ring_nf
    rw [abs_mul, abs_of_pos hlam] at htri
    exact htri ▸ (abs_add_le _ _).trans (by rw [abs_neg])
  have hmu_im : |mu.im| ≤ (2 * |mu.im| / lam) * ‖gammaArg lam mu r‖ :=
    (by field_simp [hlam.ne'] : |mu.im| = (2 * |mu.im| / lam) * (lam / 2)).le.trans
      (mul_le_mul_of_nonneg_left hnorm_half (by positivity))
  have h2 : |r| ≤ ((1 + 2 * |mu.im| / lam) / lam) * ‖gammaArg lam mu r‖ := by
    have hmul : lam * |r| ≤ (1 + 2 * |mu.im| / lam) * ‖gammaArg lam mu r‖ := by linarith
    calc |r| = (lam * |r|) / lam := by field_simp [hlam.ne']
      _ ≤ ((1 + 2 * |mu.im| / lam) * ‖gammaArg lam mu r‖) / lam := by gcongr
      _ = ((1 + 2 * |mu.im| / lam) / lam) * ‖gammaArg lam mu r‖ := by ring
  calc 1 + |r| ≤ (2 / lam) * ‖gammaArg lam mu r‖ +
        ((1 + 2 * |mu.im| / lam) / lam) * ‖gammaArg lam mu r‖ := add_le_add h1 h2
    _ = K * ‖gammaArg lam mu r‖ := by dsimp [K]; ring

private lemma exists_norm_gammaArg_le_one_add {lam : ℝ} (hlam : 0 < lam) (mu : ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, ‖gammaArg lam mu r‖ ≤ C * (1 + |r|) := by
  refine ⟨lam + ‖mu‖, by positivity, fun r ↦ ?_⟩
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hz : ‖gammaArg lam mu r‖ ≤ lam * (1 / 2 + |r|) + ‖mu‖ := by
    dsimp [gammaArg]
    calc ‖(lam : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + mu‖
        ≤ ‖(lam : ℂ) * (1 / 2 + Complex.I * (r : ℂ))‖ + ‖mu‖ := norm_add_le _ _
      _ = lam * ‖(1 / 2 : ℂ) + Complex.I * (r : ℂ)‖ + ‖mu‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam]
      _ ≤ lam * (‖(1 / 2 : ℂ)‖ + ‖Complex.I * (r : ℂ)‖) + ‖mu‖ := by gcongr; exact norm_add_le _ _
      _ = lam * (1 / 2 + |r|) + ‖mu‖ := by
          rw [hhalf, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  nlinarith [norm_nonneg mu, abs_nonneg r]

/-- Vertical-line digamma asymptotic bound: for $\lambda > 0$ and $\mathrm{Re}(\mu) \ge 0$,
$\|\psi(\lambda(1/2 + ir) + \mu) - \log(\lambda(1/2 + ir) + \mu)\| \ll_{\lambda,\mu}
\|\lambda(1/2 + ir) + \mu\|^{-1}$ for all $r \in \mathbb{R}$. -/
theorem exists_norm_digamma_sub_log_le {lam : ℝ} (hlam : 0 < lam) {mu : ℂ} (hmu : 0 ≤ mu.re) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ,
      ‖Complex.digamma ((lam : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + mu) -
          Complex.log ((lam : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + mu)‖ ≤
        C / ‖(lam : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + mu‖ := by
  refine ⟨5, by norm_num, fun r ↦ ?_⟩
  set s : ℂ := (lam : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + mu
  have harg : |s.arg| ≤ Real.pi - Real.pi / 2 := by
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
    exact Complex.abs_arg_le_pi_div_two_iff.mpr (gammaArg_re_pos hlam hmu r).le
  have hbound := Complex.norm_digamma_sub_log_le_of_abs_arg_le
    (half_pos Real.pi_pos) (half_lt_self Real.pi_pos) harg
  have h5 : (1 : ℝ) + 4 = 5 := by norm_num
  simpa [Real.cos_pi_div_two, h5] using hbound

/-- Vertical-line trigamma asymptotic bound: for $\lambda > 0$ and $\mathrm{Re}(\mu) \ge 0$,
$\|\psi_1(\lambda(1/2 + ir) + \mu)\| \ll_{\lambda,\mu} \|\lambda(1/2 + ir) + \mu\|^{-1}$
for all $r \in \mathbb{R}$. -/
theorem exists_norm_polygamma_one_le {lam : ℝ} (hlam : 0 < lam) {mu : ℂ} (hmu : 0 ≤ mu.re) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ,
      ‖Complex.polygamma 1 ((lam : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + mu)‖ ≤
        C / ‖(lam : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + mu‖ := by
  refine ⟨2 * (2 / lam + 1), by positivity, fun r ↦ ?_⟩
  set s : ℂ := (lam : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + mu
  have hs_re : 0 < s.re := gammaArg_re_pos hlam hmu r
  have hs_pos : 0 < ‖s‖ := lt_of_lt_of_le (half_pos hlam) (norm_gammaArg_ge_half hmu r)
  have hs_ne : ∀ k : ℕ, s + k ≠ 0 := gammaArg_add_natCast_ne_zero hlam hmu r
  rw [SelbergClass.polygamma_eq_hurwitzZetaNat (by norm_num) hs_ne,
    SelbergClass.hurwitzZetaNat_def]
  simp only [Nat.factorial_one, Nat.cast_one]
  have hsum_s : Summable fun m : ℕ ↦ ‖(1 : ℂ) / ((m : ℂ) + s) ^ 2‖ :=
    SelbergClass.summable_norm_hurwitzZetaNat_term (by norm_num) s
  have hsum_real : Summable fun m : ℕ ↦ 2 * ‖(1 : ℂ) / ((m : ℂ) + (‖s‖ : ℂ)) ^ 2‖ :=
    (SelbergClass.summable_norm_hurwitzZetaNat_term (by norm_num) (‖s‖ : ℂ)).mul_left 2
  have hterm :
      ∀ m : ℕ, ‖(1 : ℂ) / ((m : ℂ) + s) ^ 2‖ ≤ 2 * ‖(1 : ℂ) / ((m : ℂ) + (‖s‖ : ℂ)) ^ 2‖ := by
    intro m; simp only [norm_div, norm_one, norm_pow]
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hnorm_real : ‖(m : ℂ) + (‖s‖ : ℂ)‖ = (m : ℝ) + ‖s‖ := by
      have hsq : ‖(m : ℂ) + (‖s‖ : ℂ)‖ ^ 2 = ((m : ℝ) + ‖s‖) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      nlinarith [norm_nonneg ((m : ℂ) + (‖s‖ : ℂ))]
    rw [hnorm_real]
    have hsq_le : ((m : ℝ) + ‖s‖) ^ 2 ≤ 2 * ‖(m : ℂ) + s‖ ^ 2 := by
      have hnsq : ‖(m : ℂ) + s‖ ^ 2 = ((m : ℝ) + s.re) ^ 2 + s.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.natCast_re, Complex.natCast_im, zero_add]; ring
      have hssq : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hnsq]; nlinarith [sq_nonneg ((m : ℝ) - ‖s‖), sq_nonneg (m : ℝ)]
    have hpos1 : 0 < ‖(m : ℂ) + s‖ ^ 2 := by
      have hre : 0 < ((m : ℂ) + s).re := by simp; linarith
      exact sq_pos_of_pos (lt_of_lt_of_le hre ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
    rw [div_le_iff₀ hpos1, mul_div_assoc', mul_one]
    have hdiv : ((m : ℝ) + ‖s‖) ^ 2 / ((m : ℝ) + ‖s‖) ^ 2 ≤
        (2 * ‖(m : ℂ) + s‖ ^ 2) / ((m : ℝ) + ‖s‖) ^ 2 :=
      div_le_div_of_nonneg_right hsq_le (by positivity)
    rw [div_self (by positivity)] at hdiv; rwa [mul_div_right_comm] at hdiv
  have htsum_bound :
      ‖∑' m : ℕ, (1 : ℂ) / ((m : ℂ) + s) ^ 2‖ ≤ 2 * (1 / ‖s‖ ^ 2 + 1 / ‖s‖) := by
    calc ‖∑' m : ℕ, (1 : ℂ) / ((m : ℂ) + s) ^ 2‖
        ≤ ∑' m : ℕ, ‖(1 : ℂ) / ((m : ℂ) + s) ^ 2‖ := norm_tsum_le_tsum_norm hsum_s
      _ ≤ ∑' m : ℕ, 2 * ‖(1 : ℂ) / ((m : ℂ) + (‖s‖ : ℂ)) ^ 2‖ :=
          hsum_s.tsum_le_tsum hterm hsum_real
      _ = 2 * ∑' m : ℕ, ‖(1 : ℂ) / ((m : ℂ) + (‖s‖ : ℂ)) ^ 2‖ := tsum_mul_left
      _ = 2 * ‖SelbergClass.hurwitzZetaNat 2 (‖s‖ : ℂ)‖ := by
          congr 1
          have hcast : ∀ m : ℕ,
              (1 : ℂ) / ((m : ℂ) + (‖s‖ : ℂ)) ^ 2 = ((1 / ((m : ℝ) + ‖s‖) ^ 2 : ℝ) : ℂ) :=
            fun m ↦ by push_cast; ring
          have hnorm_m : ∀ m : ℕ,
              ‖(1 : ℂ) / ((m : ℂ) + (‖s‖ : ℂ)) ^ 2‖ = 1 / ((m : ℝ) + ‖s‖) ^ 2 := fun m ↦ by
            rw [hcast m, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          simp_rw [hnorm_m]; rw [SelbergClass.hurwitzZetaNat_def]; simp_rw [hcast]
          rw [← Complex.ofReal_tsum, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)]
      _ ≤ 2 * (1 / ‖s‖ ^ 2 + 1 / ‖s‖) := by
          have hhz := SelbergClass.norm_hurwitzZetaNat_le (by norm_num : 2 ≤ 2) (z := (‖s‖ : ℂ))
            (by rw [Complex.ofReal_re]; exact hs_pos)
          simp only [Complex.ofReal_re, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hhz
          rw [show (2 : ℝ) - 1 = 1 by norm_num, one_mul] at hhz; linarith
  have hinv_sq : 1 / ‖s‖ ^ 2 ≤ (2 / lam) / ‖s‖ := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hs_pos) hs_pos]
    have h1 : 1 ≤ (2 / lam) * ‖s‖ :=
      (by field_simp [hlam.ne'] : (1 : ℝ) = (2 / lam) * (lam / 2)).le.trans
        (mul_le_mul_of_nonneg_left (norm_gammaArg_ge_half hmu r) (by positivity))
    nlinarith
  have hneg_one : (-1 : ℂ) ^ (1 + 1) * (1 : ℂ) = 1 := by norm_num
  rw [hneg_one, one_mul]
  calc ‖∑' m : ℕ, (1 : ℂ) / ((m : ℂ) + s) ^ 2‖ ≤ 2 * (1 / ‖s‖ ^ 2 + 1 / ‖s‖) := htsum_bound
    _ ≤ 2 * ((2 / lam) / ‖s‖ + 1 / ‖s‖) := by gcongr
    _ = 2 * (2 / lam + 1) / ‖s‖ := by ring

/-! ### 2. Auxiliary Bounds for Shifted Kernel Integrals -/

theorem integrable_farmerFourier_comp_mul_sub {μ : ℝ} (hμ : 3 ≤ μ) {L : ℝ} (hL : L ≠ 0)
    (t : ℝ) : Integrable fun r : ℝ ↦ (farmerFourier μ (L * (r - t)) : ℂ) :=
  (((integrable_farmerFourier hμ).comp_mul_left' hL).comp_sub_right t).ofReal

theorem integrable_farmerFourier_div_one_add {μ : ℝ} (hμ : 3 ≤ μ) (L t : ℝ) :
    Integrable fun u : ℝ ↦ |farmerFourier μ u| / (1 + |u / L + t|) := by
  refine (integrable_farmerFourier hμ).norm.mono'
    (((continuous_farmerFourier hμ).abs.div
      (continuous_const.add ((continuous_id.div_const L).add continuous_const).abs)
      fun u ↦ by
        simp only [Pi.add_apply, id_eq]; linarith [abs_nonneg (u / L + t)]).aestronglyMeasurable) ?_
  filter_upwards with u
  have hden : 1 ≤ 1 + |u / L + t| := by linarith [abs_nonneg (u / L + t)]
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) (by linarith))]
  exact div_le_self (abs_nonneg _) hden

theorem integral_fourier_shift_scale {μ L t : ℝ} (hL : 0 < L) (g : ℝ → ℂ) :
    (∫ r : ℝ, (farmerFourier μ (L * (r - t)) : ℂ) * g r) =
      ((1 / L : ℝ) : ℂ) * ∫ u : ℝ, (farmerFourier μ u : ℂ) * g (u / L + t) := by
  have hshift : (∫ r : ℝ, (farmerFourier μ (L * (r - t)) : ℂ) * g r) =
      ∫ v : ℝ, (farmerFourier μ (L * v) : ℂ) * g (v + t) := by
    simpa [sub_add_cancel] using integral_sub_right_eq_self (μ := volume)
      (fun v : ℝ ↦ (farmerFourier μ (L * v) : ℂ) * g (v + t)) t
  rw [hshift]
  have hscale := Measure.integral_comp_mul_left
    (g := fun u : ℝ ↦ (farmerFourier μ u : ℂ) * g (u / L + t)) L
  rw [abs_inv, abs_of_pos hL, Complex.real_smul] at hscale
  have heq2 : (∫ v : ℝ, (farmerFourier μ (L * v) : ℂ) * g (L * v / L + t)) =
      ∫ v : ℝ, (farmerFourier μ (L * v) : ℂ) * g (v + t) :=
    integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by simp [mul_div_cancel_left₀ _ hL.ne'])
  rw [← heq2, hscale, inv_eq_one_div]

private lemma setIntegral_abs_farmerFourier_div_le {μ : ℕ} (hμ : 3 ≤ μ) {L t R D : ℝ}
    (hR : 0 < R) (hD : 0 < D) {S : Set ℝ} (hSm : MeasurableSet S)
    (hS_sub : S ⊆ {u : ℝ | R ≤ |u|}) (hS_den : ∀ u ∈ S, D ≤ u / L + t) :
    ∫ u in S, |farmerFourier (μ : ℝ) u| / (1 + |u / L + t|) ≤
      (2 * farmerConstC (μ : ℝ) / (((μ : ℝ) - 1) * R ^ ((μ : ℝ) - 1))) / D := by
  have hμ_real : (3 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  calc ∫ u in S, |farmerFourier (μ : ℝ) u| / (1 + |u / L + t|)
      ≤ ∫ u in S, |farmerFourier (μ : ℝ) u| / D :=
        setIntegral_mono_on (integrable_farmerFourier_div_one_add hμ_real L t).integrableOn
          ((integrable_farmerFourier hμ_real).abs.div_const _).integrableOn hSm fun u hu ↦
          div_le_div_of_nonneg_left (abs_nonneg _) hD
            (by linarith [hS_den u hu, le_abs_self (u / L + t)])
    _ = (∫ u in S, |farmerFourier (μ : ℝ) u|) / D := integral_div _ _
    _ ≤ (∫ u in {u : ℝ | R ≤ |u|}, |farmerFourier (μ : ℝ) u|) / D :=
        div_le_div_of_nonneg_right (setIntegral_mono_set
          (integrable_farmerFourier hμ_real).abs.integrableOn
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hS_sub.eventuallySubset) hD.le
    _ ≤ (2 * farmerConstC (μ : ℝ) / (((μ : ℝ) - 1) * R ^ ((μ : ℝ) - 1))) / D :=
        div_le_div_of_nonneg_right (setIntegral_abs_farmerFourier_le hμ hR) hD.le

theorem integral_abs_farmerFourier_div_one_add_le {T t L : ℝ} {μ : ℕ}
    (hT : 4 ≤ T) (ht : t ∈ Set.Icc T (2 * T)) (hμ : 3 ≤ μ) (hL : 4 ≤ L)
    (hA : (μ : ℝ) ^ (1 / 4 : ℝ) ≤ L * T / 2) :
    ∫ u : ℝ, |farmerFourier (μ : ℝ) u| / (1 + |u / L + t|) ≤
      9 * ((μ : ℝ) ^ (-(1 / 4 : ℝ)) + farmerConstC (μ : ℝ) / T) := by
  have hμ_real : (3 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := by linarith
  have hL_pos : 0 < L := by linarith
  have hT_pos : 0 < T := by linarith
  have hC_pos : 0 < farmerConstC (μ : ℝ) := farmerConstC_pos hμ_pos
  set A : ℝ := (μ : ℝ) ^ (1 / 4 : ℝ)
  set B : ℝ := L * T / 2
  have hA_ge_one : 1 ≤ A := Real.one_le_rpow (by linarith) (by norm_num)
  have hA_pos : 0 < A := by linarith
  have hB_ge : 2 * T ≤ B := by dsimp [B]; nlinarith
  have hB_pos : 0 < B := by linarith
  have hLt_ge : L * T ≤ L * t := mul_le_mul_of_nonneg_left ht.1 hL_pos.le
  have hleft_pt : -(L * t) + B ≤ -B := by dsimp [B]; linarith
  have hleft_lt : -(L * t) + B ≤ -A := by linarith
  have hint_total := integrable_farmerFourier_div_one_add hμ_real L t
  have hdecomp : (Set.univ : Set ℝ) = (Set.Iic (-(L * t) + B) ∪ Set.Ioc (-(L * t) + B) (-A)) ∪
      (Set.Ioo (-A) A ∪ Set.Ici A) := by
    ext u; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ioc, Set.mem_Ioo,
      Set.mem_Ici, true_iff]
    by_cases h1 : u ≤ -(L * t) + B
    · exact Or.inl (Or.inl h1)
    · push Not at h1; by_cases h2 : u ≤ -A
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · push Not at h2; by_cases h3 : u < A
        · exact Or.inr (Or.inl ⟨h2, h3⟩)
        · exact Or.inr (Or.inr (not_lt.mp h3))
  have hdisj12 : Disjoint (Set.Iic (-(L * t) + B)) (Set.Ioc (-(L * t) + B) (-A)) :=
    Set.Iic_disjoint_Ioc le_rfl
  have hdisj34 : Disjoint (Set.Ioo (-A) A) (Set.Ici A) :=
    Set.disjoint_left.mpr fun u hu1 hu2 ↦ by
      simp only [Set.mem_Ioo, Set.mem_Ici] at hu1 hu2; linarith
  have hdisj_all : Disjoint (Set.Iic (-(L * t) + B) ∪ Set.Ioc (-(L * t) + B) (-A))
      (Set.Ioo (-A) A ∪ Set.Ici A) :=
    Set.disjoint_left.mpr fun u hu1 hu2 ↦ by
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioc, Set.mem_Ioo, Set.mem_Ici] at hu1 hu2
      rcases hu1 with h1 | h1 <;> rcases hu2 with h2 | h2 <;> linarith
  rw [← setIntegral_univ, hdecomp,
    setIntegral_union hdisj_all (measurableSet_Ioo.union measurableSet_Ici)
      hint_total.integrableOn hint_total.integrableOn,
    setIntegral_union hdisj12 measurableSet_Ioc hint_total.integrableOn hint_total.integrableOn,
    setIntegral_union hdisj34 measurableSet_Ici hint_total.integrableOn hint_total.integrableOn]
  have hp1 : ∫ u in Set.Iic (-(L * t) + B), |farmerFourier (μ : ℝ) u| / (1 + |u / L + t|) ≤
      2 * (farmerConstC (μ : ℝ) / T) := by
    have hsub : Set.Iic (-(L * t) + B) ⊆ {u : ℝ | B ≤ |u|} := fun u hu ↦ by
      simp only [Set.mem_Iic, Set.mem_ofPred_eq] at hu ⊢
      exact (by linarith : B ≤ -u).trans (neg_le_abs u)
    calc ∫ u in Set.Iic (-(L * t) + B), |farmerFourier (μ : ℝ) u| / (1 + |u / L + t|)
        ≤ ∫ u in Set.Iic (-(L * t) + B), |farmerFourier (μ : ℝ) u| :=
          setIntegral_mono_on hint_total.integrableOn
            (integrable_farmerFourier hμ_real).abs.integrableOn measurableSet_Iic fun u _ ↦
            div_le_self (abs_nonneg _) (by linarith [abs_nonneg (u / L + t)])
      _ ≤ ∫ u in {u : ℝ | B ≤ |u|}, |farmerFourier (μ : ℝ) u| :=
          setIntegral_mono_set (integrable_farmerFourier hμ_real).abs.integrableOn
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hsub.eventuallySubset
      _ ≤ 2 * farmerConstC (μ : ℝ) / (((μ : ℝ) - 1) * B ^ ((μ : ℝ) - 1)) :=
          setIntegral_abs_farmerFourier_le hμ hB_pos
      _ ≤ 2 * (farmerConstC (μ : ℝ) / T) := by
          rw [← mul_div_assoc]; have hpow := sq_le_rpow_sub_one (x := B) (by linarith) hμ_real
          have hden : T ≤ ((μ : ℝ) - 1) * B ^ ((μ : ℝ) - 1) := by nlinarith
          exact div_le_div_of_nonneg_left (by positivity) hT_pos hden
  have hp2 : ∫ u in Set.Ioc (-(L * t) + B) (-A), |farmerFourier (μ : ℝ) u| / (1 + |u / L + t|) ≤
      4 * (farmerConstC (μ : ℝ) / T) := by
    refine (setIntegral_abs_farmerFourier_div_le hμ hA_pos (half_pos hT_pos)
      measurableSet_Ioc (fun u hu ↦ by
        simp only [Set.mem_Ioc, Set.mem_ofPred_eq] at hu ⊢
        exact (by linarith [hu.2] : A ≤ -u).trans (neg_le_abs u))
      (fun u hu ↦ by
        have hu1 : -(L * t) + B < u := hu.1
        rw [show u / L + t = (u + t * L) / L by field_simp [hL_pos.ne'], le_div_iff₀ hL_pos]
        dsimp [B] at hu1; linarith)).trans ?_
    have hden : 1 ≤ ((μ : ℝ) - 1) * A ^ ((μ : ℝ) - 1) := by
      have := Real.one_le_rpow hA_ge_one (by linarith : (0 : ℝ) ≤ (μ : ℝ) - 1); nlinarith
    have hnum : 2 * farmerConstC (μ : ℝ) / (((μ : ℝ) - 1) * A ^ ((μ : ℝ) - 1)) ≤
        2 * farmerConstC (μ : ℝ) := div_le_self (mul_nonneg two_pos.le hC_pos.le) hden
    exact (div_le_div_of_nonneg_right hnum (half_pos hT_pos).le).trans_eq (by ring)
  have hp3 : ∫ u in Set.Ioo (-A) A, |farmerFourier (μ : ℝ) u| / (1 + |u / L + t|) ≤
      (μ : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hconst : ∫ u in Set.Ioo (-A) A, |farmerFourier (μ : ℝ) u| / (1 + |u / L + t|) ≤
        ∫ _ in Set.Ioo (-A) A, (1 / Real.sqrt (μ : ℝ)) / (T / 2) := by
      refine setIntegral_mono_on hint_total.integrableOn
        (integrableOn_const (by simp)) measurableSet_Ioo fun u hu ↦ ?_
      have hu1 : -A < u := hu.1
      have hpos : T / 2 ≤ u / L + t := by
        rw [show u / L + t = (u + t * L) / L by field_simp [hL_pos.ne'], le_div_iff₀ hL_pos]
        dsimp [B] at hA; linarith
      exact div_le_div₀ (by positivity) (abs_farmerFourier_le hμ_real u) (half_pos hT_pos)
        (by linarith [le_abs_self (u / L + t)])
    rw [setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at hconst
    calc ∫ u in Set.Ioo (-A) A, |farmerFourier (μ : ℝ) u| / (1 + |u / L + t|)
        ≤ (A - -A) * ((1 / Real.sqrt (μ : ℝ)) / (T / 2)) := hconst
      _ = (4 / T) * (A * (μ : ℝ) ^ (-(1 / 2 : ℝ))) := by
          rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hμ_pos.le]; ring
      _ ≤ 1 * (μ : ℝ) ^ (-(1 / 4 : ℝ)) := by
          have h4T : 4 / T ≤ 1 := (div_le_one hT_pos).mpr hT
          have hpow : A * (μ : ℝ) ^ (-(1 / 2 : ℝ)) = (μ : ℝ) ^ (-(1 / 4 : ℝ)) := by
            dsimp [A]; rw [← Real.rpow_add hμ_pos]; norm_num
          rw [hpow]; gcongr
      _ = (μ : ℝ) ^ (-(1 / 4 : ℝ)) := one_mul _
  have hp4 : ∫ u in Set.Ici A, |farmerFourier (μ : ℝ) u| / (1 + |u / L + t|) ≤
      farmerConstC (μ : ℝ) / T := by
    refine (setIntegral_abs_farmerFourier_div_le hμ hA_pos hT_pos measurableSet_Ici
      (fun u hu ↦ by
        simp only [Set.mem_Ici, Set.mem_ofPred_eq] at hu ⊢; exact hu.trans (le_abs_self u))
      (fun u hu ↦ by
        have : 0 ≤ u / L := div_nonneg (hA_pos.trans_le hu).le hL_pos.le; linarith [ht.1])).trans ?_
    have hden : 2 ≤ ((μ : ℝ) - 1) * A ^ ((μ : ℝ) - 1) := by
      have := Real.one_le_rpow hA_ge_one (by linarith : (0 : ℝ) ≤ (μ : ℝ) - 1); nlinarith
    have hnum : 2 * farmerConstC (μ : ℝ) / (((μ : ℝ) - 1) * A ^ ((μ : ℝ) - 1)) ≤
        farmerConstC (μ : ℝ) := by rw [div_le_iff₀ (by positivity)]; nlinarith
    exact div_le_div_of_nonneg_right hnum hT_pos.le
  have h1 := Real.rpow_nonneg hμ_pos.le (-(1 / 4 : ℝ))
  have h2 := div_nonneg hC_pos.le hT_pos.le
  linarith

private lemma abs_log_sub_log_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |Real.log x - Real.log y| ≤ |x - y| / min x y := by
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hx hxy)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, min_eq_left hxy, ← Real.log_div hy.ne' hx.ne']
    exact (Real.log_le_sub_one_of_pos (div_pos hy hx)).trans_eq (by field_simp [hx.ne'])
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx), min_eq_right hyx, ← Real.log_div hx.ne' hy.ne']
    exact (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans_eq (by field_simp [hy.ne'])

theorem exists_log_gammaArg_bounds {lam : ℝ} (hlam : 0 < lam) {mu : ℂ} (hmu : 0 ≤ mu.re) :
    ∃ M₁ M₂ : ℝ, 0 < M₁ ∧ 0 < M₂ ∧
      (∀ {T t : ℝ}, 4 ≤ T → t ∈ Set.Icc T (2 * T) → |Real.log (lam * t) - Real.log T| ≤ M₁) ∧
      (∀ {T t u L : ℝ}, 4 ≤ T → t ∈ Set.Icc T (2 * T) → 4 ≤ L → |u| ≤ L * Real.sqrt T →
        |Real.log ‖gammaArg lam mu (u / L + t)‖ - Real.log (lam * t)| ≤ M₂ / Real.sqrt T) ∧
      (∀ {T t u L : ℝ}, 4 ≤ T → t ∈ Set.Icc T (2 * T) → 4 ≤ L → L * Real.sqrt T ≤ |u| →
        |Real.log ‖gammaArg lam mu (u / L + t)‖ - Real.log T| ≤ M₂ * (1 + |u|)) := by
  obtain ⟨c, hc, hc_bound⟩ := exists_norm_gammaArg_ge_one_add hlam hmu
  obtain ⟨C, hC, hC_bound⟩ := exists_norm_gammaArg_le_one_add hlam mu
  let K : ℝ := 3 * lam / 2 + ‖mu‖
  have hK : 0 < K := by positivity
  let M₁ : ℝ := |Real.log lam| + Real.log 2 + 1
  let M₂ : ℝ := max (K / (min (c / 2) lam)) (|Real.log (2 * C)| + |Real.log c| + 2)
  refine ⟨M₁, M₂, by positivity, lt_max_of_lt_left (div_pos hK (lt_min (half_pos hc) hlam)),
    ?_, ?_, ?_⟩
  · intro T t hT ht
    have hT_pos : 0 < T := by linarith
    rw [Real.log_mul hlam.ne' (by linarith [ht.1] : t ≠ 0),
      show Real.log lam + Real.log t - Real.log T = Real.log lam + Real.log (t / T) by
        rw [Real.log_div (by linarith [ht.1]) hT_pos.ne']; ring]
    have hratio_ge : 1 ≤ t / T := (one_le_div hT_pos).mpr ht.1
    have hratio_le : t / T ≤ 2 := (div_le_iff₀ hT_pos).mpr (by linarith [ht.2])
    calc |Real.log lam + Real.log (t / T)| ≤ |Real.log lam| + |Real.log (t / T)| := abs_add_le _ _
      _ = |Real.log lam| + Real.log (t / T) := by rw [abs_of_nonneg (Real.log_nonneg hratio_ge)]
      _ ≤ |Real.log lam| + Real.log 2 := by gcongr
      _ ≤ M₁ := by dsimp [M₁]; linarith
  · intro T t u L hT ht hL hu
    have hT_pos : 0 < T := by linarith
    have hL_pos : 0 < L := by linarith
    have hsqT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
    have hsqT_ge : 2 ≤ Real.sqrt T := two_le_sqrt hT
    have hsqT_le : Real.sqrt T ≤ T / 2 := by nlinarith [Real.mul_self_sqrt hT_pos.le]
    have huL : |u / L| ≤ Real.sqrt T := by
      rw [abs_div, abs_of_pos hL_pos, div_le_iff₀ hL_pos]; linarith
    have huL_abs := abs_le.mp huL
    have hr_pos : 0 < u / L + t := by linarith [ht.1]
    have hz_pos : 0 < ‖gammaArg lam mu (u / L + t)‖ :=
      lt_of_lt_of_le (half_pos hlam) (norm_gammaArg_ge_half hmu _)
    have hz_ge : min (c / 2) lam * T ≤ ‖gammaArg lam mu (u / L + t)‖ := by
      calc min (c / 2) lam * T
          ≤ (c / 2) * T := mul_le_mul_of_nonneg_right (min_le_left _ _) hT_pos.le
        _ ≤ c * (1 + |u / L + t|) := by rw [abs_of_pos hr_pos]; nlinarith [ht.1, huL_abs.1, hc]
        _ ≤ ‖gammaArg lam mu (u / L + t)‖ := hc_bound _
    have hlt_ge : min (c / 2) lam * T ≤ lam * t :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hT_pos.le).trans
        (mul_le_mul_of_nonneg_left ht.1 hlam.le)
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have hdiff_norm : |‖gammaArg lam mu (u / L + t)‖ - lam * t| ≤ K * Real.sqrt T := by
      have hlamt : lam * t = ‖(lam : ℂ) * Complex.I * (t : ℂ)‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam,
          Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith [ht.1])]
      rw [hlamt]
      calc |‖gammaArg lam mu (u / L + t)‖ - ‖(lam : ℂ) * Complex.I * (t : ℂ)‖|
          ≤ ‖gammaArg lam mu (u / L + t) - (lam : ℂ) * Complex.I * (t : ℂ)‖ :=
            abs_norm_sub_norm_le _ _
        _ = ‖(lam : ℂ) * (1 / 2 + Complex.I * ((u / L : ℝ) : ℂ)) + mu‖ := by
            congr 1; dsimp [gammaArg]; rw [Complex.ofReal_add]; ring
        _ ≤ ‖(lam : ℂ) * (1 / 2 + Complex.I * ((u / L : ℝ) : ℂ))‖ + ‖mu‖ := norm_add_le _ _
        _ = lam * ‖(1 / 2 : ℂ) + Complex.I * ((u / L : ℝ) : ℂ)‖ + ‖mu‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam]
        _ ≤ lam * (‖(1 / 2 : ℂ)‖ + ‖Complex.I * ((u / L : ℝ) : ℂ)‖) + ‖mu‖ := by
            gcongr; exact norm_add_le _ _
        _ = lam * (1 / 2 + |u / L|) + ‖mu‖ := by
            rw [hhalf, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ K * Real.sqrt T := by dsimp [K]; nlinarith [huL, norm_nonneg mu, hsqT_ge]
    have hmin_pos : 0 < min (c / 2) lam * T := mul_pos (lt_min (half_pos hc) hlam) hT_pos
    calc |Real.log ‖gammaArg lam mu (u / L + t)‖ - Real.log (lam * t)|
        ≤ |‖gammaArg lam mu (u / L + t)‖ - lam * t| /
            min ‖gammaArg lam mu (u / L + t)‖ (lam * t) :=
          abs_log_sub_log_le hz_pos (mul_pos hlam (by linarith [ht.1]))
      _ ≤ (K * Real.sqrt T) / (min (c / 2) lam * T) :=
          div_le_div₀ (by positivity) hdiff_norm hmin_pos (le_min hz_ge hlt_ge)
      _ = (K / min (c / 2) lam) / Real.sqrt T := by
          rw [div_eq_div_iff (mul_ne_zero (lt_min (half_pos hc) hlam).ne' hT_pos.ne')
            hsqT_pos.ne']
          calc K * Real.sqrt T * Real.sqrt T = K * (Real.sqrt T * Real.sqrt T) := by ring
            _ = K * T := by rw [Real.mul_self_sqrt hT_pos.le]
            _ = K / min (c / 2) lam * (min (c / 2) lam * T) := by
                field_simp [(lt_min (half_pos hc) hlam).ne']
      _ ≤ M₂ / Real.sqrt T := by gcongr; exact le_max_left _ _
  · intro T t u L hT ht hL hu
    have hT_pos : 0 < T := by linarith
    have hL_pos : 0 < L := by linarith
    have hsqT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
    have hsqT_ge : 2 ≤ Real.sqrt T := two_le_sqrt hT
    have hz_pos : 0 < ‖gammaArg lam mu (u / L + t)‖ :=
      lt_of_lt_of_le (half_pos hlam) (norm_gammaArg_ge_half hmu _)
    have hz_ge : c ≤ ‖gammaArg lam mu (u / L + t)‖ :=
      (by ring : c = c * (1 + 0)).le.trans
        ((mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (u / L + t)]) hc.le).trans
          (hc_bound _))
    have hz_le : ‖gammaArg lam mu (u / L + t)‖ ≤ 2 * C * T * (1 + |u|) := by
      have hr : 1 + |u / L + t| ≤ 2 * T * (1 + |u|) := by
        have ht_abs : |t| = t := abs_of_pos (by linarith [ht.1])
        have htri : |u / L + t| ≤ |u| / L + t :=
          (abs_add_le _ _).trans_eq (by rw [abs_div, abs_of_pos hL_pos, ht_abs])
        have huL : |u| / L ≤ |u| := div_le_self (abs_nonneg u) (by linarith)
        nlinarith [ht.2, abs_nonneg u]
      exact (hC_bound _).trans ((mul_le_mul_of_nonneg_left hr hC.le).trans_eq (by ring))
    have hupper : Real.log ‖gammaArg lam mu (u / L + t)‖ - Real.log T ≤ M₂ * (1 + |u|) := by
      calc Real.log ‖gammaArg lam mu (u / L + t)‖ - Real.log T
          ≤ Real.log (2 * C * T * (1 + |u|)) - Real.log T := by gcongr
        _ = Real.log (2 * C) + Real.log (1 + |u|) := by
              rw [show 2 * C * T * (1 + |u|) = (2 * C * (1 + |u|)) * T by ring,
                Real.log_mul (by positivity) hT_pos.ne',
                Real.log_mul (by positivity) (by positivity)]; ring
        _ ≤ |Real.log (2 * C)| + |u| := by
              gcongr
              · exact le_abs_self _
              · linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + |u|)]
        _ ≤ M₂ * (1 + |u|) := by
              have hM2_ge : |Real.log (2 * C)| + 1 ≤ M₂ :=
                le_trans (by linarith [abs_nonneg (Real.log c)]) (le_max_right _ _)
              nlinarith [abs_nonneg u, abs_nonneg (Real.log (2 * C))]
    have hlogT_le : Real.log T ≤ |u| := by
      have h1 : Real.log (Real.sqrt T) ≤ Real.sqrt T - 1 := Real.log_le_sub_one_of_pos hsqT_pos
      have hlogT : Real.log T = 2 * Real.log (Real.sqrt T) := by
        rw [show T = (Real.sqrt T) ^ (2 : ℕ) from (Real.sq_sqrt hT_pos.le).symm, Real.log_pow]
        norm_num
      nlinarith
    have hlower : Real.log T - Real.log ‖gammaArg lam mu (u / L + t)‖ ≤ M₂ * (1 + |u|) := by
      calc Real.log T - Real.log ‖gammaArg lam mu (u / L + t)‖
          ≤ |u| - Real.log c := by have := Real.log_le_log hc hz_ge; linarith
        _ ≤ |u| + |Real.log c| := by linarith [neg_le_abs (Real.log c)]
        _ ≤ M₂ * (1 + |u|) := by
              have hM2_ge : |Real.log c| + 1 ≤ M₂ :=
                le_trans (by linarith [abs_nonneg (Real.log (2 * C))]) (le_max_right _ _)
              nlinarith [abs_nonneg u, abs_nonneg (Real.log c)]
    exact abs_sub_le_iff.mpr ⟨hupper, hlower⟩

theorem integrable_abs_farmerFourier_mul_one_add {μ : ℕ} (hμ : 3 ≤ μ)
    {L : ℝ} (hL : 0 < L) :
    Integrable fun u : ℝ ↦ |farmerFourier (μ : ℝ) (L * u)| * (1 + |u|) := by
  have hμ_real : (3 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have h1 : Integrable fun u : ℝ ↦ |farmerFourier (μ : ℝ) (L * u)| :=
    ((integrable_farmerFourier hμ_real).comp_mul_left' hL.ne').norm
  have h2 : Integrable fun u : ℝ ↦ |farmerFourier (μ : ℝ) (L * u)| * |u| := by
    have hsc : (fun u : ℝ ↦ |farmerFourier (μ : ℝ) (L * u)| * |u|) =
        fun u : ℝ ↦ (1 / L) * (|farmerFourier (μ : ℝ) (L * u)| * |L * u|) := by
      ext u; rw [abs_mul, abs_of_pos hL]; field_simp [hL.ne']
    rw [hsc]
    have hint_base : Integrable fun y : ℝ ↦ |farmerFourier (μ : ℝ) y| * |y| := by
      have h1' : IntegrableOn (fun y : ℝ ↦ |farmerFourier (μ : ℝ) y| * |y|) (Set.Ioo (-1) 1) :=
        (((continuous_farmerFourier hμ_real).abs.mul
          continuous_abs).continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
      have h2' : IntegrableOn (fun y : ℝ ↦ |farmerFourier (μ : ℝ) y| * |y|) {y : ℝ | 1 ≤ |y|} := by
        have hioi : IntegrableOn
            (fun y : ℝ ↦ farmerConstC (μ : ℝ) * y ^ (-((μ : ℝ) - 1))) (Set.Ioi 1) :=
          (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
        have hint_ioi : IntegrableOn (fun y : ℝ ↦ |farmerFourier (μ : ℝ) y| * |y|) (Set.Ioi 1) := by
          refine hioi.mono'
            (((continuous_farmerFourier hμ_real).abs.mul continuous_abs).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
          have hy_pos : 0 < y := zero_lt_one.trans hy
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos hy_pos]
          calc |farmerFourier (μ : ℝ) y| * y
              ≤ (farmerConstC (μ : ℝ) * y ^ (-(μ : ℝ))) * y := by
                gcongr
                simpa [abs_of_pos hy_pos] using abs_farmerFourier_le_const_mul_rpow hμ hy_pos.ne'
            _ = farmerConstC (μ : ℝ) * y ^ (-((μ : ℝ) - 1)) := by
                conv_lhs => rhs; rw [← Real.rpow_one y]
                rw [mul_assoc, ← Real.rpow_add hy_pos,
                  show -(μ : ℝ) + 1 = -((μ : ℝ) - 1) by ring]
        have hint_ici := hint_ioi.congr_set_ae Ioi_ae_eq_Ici.symm
        have hint_iic :
            IntegrableOn (fun y : ℝ ↦ |farmerFourier (μ : ℝ) y| * |y|) (Set.Iic (-1)) := by
          have hpre : Neg.neg ⁻¹' Set.Iic (-1 : ℝ) = Set.Ici 1 := by ext y; simp
          have hcomp2 : IntegrableOn ((fun y : ℝ ↦ |farmerFourier (μ : ℝ) y| * |y|) ∘ Neg.neg)
              (Neg.neg ⁻¹' Set.Iic (-1 : ℝ)) := by
            rw [hpre]; exact hint_ici.congr_fun (fun y _ ↦ by simp) measurableSet_Ici
          exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
            (MeasurableEquiv.neg ℝ).measurableEmbedding).mp hcomp2
        have hset : {y : ℝ | 1 ≤ |y|} = Set.Iic (-1) ∪ Set.Ici 1 := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs, le_neg]
          tauto
        rw [hset]; exact hint_iic.union hint_ici
      refine integrableOn_univ.mp ?_
      have huniv : (Set.univ : Set ℝ) = Set.Ioo (-1) 1 ∪ {y : ℝ | 1 ≤ |y|} := by
        ext y; simp only [Set.mem_univ, Set.mem_union, Set.mem_Ioo, Set.mem_ofPred_eq, true_iff]
        by_cases h : |y| < 1
        · exact Or.inl (abs_lt.mp h)
        · exact Or.inr (not_lt.mp h)
      rw [huniv]; exact h1'.union h2'
    exact (hint_base.comp_mul_left' hL.ne').const_mul (1 / L)
  have hsum : (fun u : ℝ ↦ |farmerFourier (μ : ℝ) (L * u)| * (1 + |u|)) =
      fun u : ℝ ↦ |farmerFourier (μ : ℝ) (L * u)| + |farmerFourier (μ : ℝ) (L * u)| * |u| := by
    ext u; ring
  rw [hsum]; exact h1.add h2

/-- Individual Gamma-factor logarithmic derivative term
$\lambda_j(\psi(\lambda_j(1/2 + ir) + \mu_j) + \overline{\psi(\lambda_j(1/2 + ir) + \mu_j)})$. -/
@[expose] def gammaDigammaTerm (F : SelbergLFunction) (j : Fin F.numGamma) (r : ℝ) : ℂ :=
  (F.gammaScale j : ℂ) *
    (Complex.digamma (gammaArg (F.gammaScale j) (F.gammaShift j) r) +
      starRingEnd ℂ (Complex.digamma (gammaArg (F.gammaScale j) (F.gammaShift j) r)))

theorem gammaDigammaTerm_def (F : SelbergLFunction) (j : Fin F.numGamma) (r : ℝ) :
    gammaDigammaTerm F j r =
      (F.gammaScale j : ℂ) *
        (Complex.digamma (gammaArg (F.gammaScale j) (F.gammaShift j) r) +
          starRingEnd ℂ (Complex.digamma (gammaArg (F.gammaScale j) (F.gammaShift j) r))) := rfl

theorem continuous_archimedeanLogDerivSum {F : SelbergLFunction} (hF : F.IsSelbergClass) :
    Continuous (archimedeanLogDerivSum F) := by
  rw [funext (archimedeanLogDerivSum_def F)]
  refine continuous_const.add (continuous_sum_fin _ _ fun j _ ↦ continuous_const.mul ?_)
  have hd := continuous_digamma_gammaArg (hF.gammaScale_pos j) (hF.gammaShift_re_nonneg j)
    id continuous_id
  exact hd.add (Complex.continuous_conj.comp hd)

theorem integrable_archimedeanLogDerivSum_mul {F : SelbergLFunction} (hF : F.IsSelbergClass)
    {L : ℝ} (hL : 0 < L) {μ : ℕ} (hμ : 3 ≤ μ) (t : ℝ) :
    Integrable fun u : ℝ ↦
      (farmerFourier (μ : ℝ) (L * u) : ℂ) * archimedeanLogDerivSum F (u + t) := by
  have hμ_real : (3 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hcont : Continuous fun u : ℝ ↦
      (farmerFourier (μ : ℝ) (L * u) : ℂ) * archimedeanLogDerivSum F (u + t) :=
    (Complex.continuous_ofReal.comp
      ((continuous_farmerFourier hμ_real).comp (continuous_const.mul continuous_id))).mul
      ((continuous_archimedeanLogDerivSum hF).comp (continuous_id.add continuous_const))
  choose C_dig hC_dig_pos hC_dig using fun j : Fin F.numGamma ↦
    exists_norm_digamma_sub_log_le (hF.gammaScale_pos j) (hF.gammaShift_re_nonneg j)
  choose c_g hc_g_pos hc_g using fun j : Fin F.numGamma ↦
    exists_norm_gammaArg_ge_one_add (hF.gammaScale_pos j) (hF.gammaShift_re_nonneg j)
  choose C_g hC_g_pos hC_g using fun j : Fin F.numGamma ↦
    exists_norm_gammaArg_le_one_add (hF.gammaScale_pos j) (F.gammaShift j)
  let B : ℝ := 2 * |Real.log F.conductor| + 1 +
    ∑ j : Fin F.numGamma, F.gammaScale j *
      (2 * (C_dig j / c_g j) + 2 * (|Real.log (C_g j * (1 + |t|))| + |Real.log (c_g j)| + 4))
  have hB_pos : 0 < B := by
    have hsum_nn : 0 ≤ ∑ j : Fin F.numGamma, F.gammaScale j *
        (2 * (C_dig j / c_g j) + 2 * (|Real.log (C_g j * (1 + |t|))| + |Real.log (c_g j)| + 4)) :=
      Finset.sum_nonneg fun j _ ↦ by
        have := (hF.gammaScale_pos j).le; have := (hC_dig_pos j).le; have := (hc_g_pos j).le
        positivity
    dsimp [B]; linarith [abs_nonneg (Real.log F.conductor)]
  refine ((integrable_abs_farmerFourier_mul_one_add hμ hL).const_mul B).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hbound_u : ‖archimedeanLogDerivSum F (u + t)‖ ≤ B * (1 + |u|) := by
    rw [archimedeanLogDerivSum_def]
    have htri : ‖2 * (Real.log F.conductor : ℂ) +
        ∑ j : Fin F.numGamma, gammaDigammaTerm F j (u + t)‖ ≤
        ‖2 * (Real.log F.conductor : ℂ)‖ + ∑ j : Fin F.numGamma, ‖gammaDigammaTerm F j (u + t)‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    have hcond : ‖2 * (Real.log F.conductor : ℂ)‖ ≤
        (2 * |Real.log F.conductor| + 1) * (1 + |u|) := by
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [abs_nonneg (Real.log F.conductor), abs_nonneg u]
    have hsum_le : ∑ j : Fin F.numGamma, ‖gammaDigammaTerm F j (u + t)‖ ≤
        (∑ j : Fin F.numGamma, F.gammaScale j *
          (2 * (C_dig j / c_g j) +
            2 * (|Real.log (C_g j * (1 + |t|))| + |Real.log (c_g j)| + 4))) * (1 + |u|) := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
      set z := gammaArg (F.gammaScale j) (F.gammaShift j) (u + t)
      have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (half_pos (hF.gammaScale_pos j))
        (norm_gammaArg_ge_half (hF.gammaShift_re_nonneg j) _)
      have hdig_sub : ‖Complex.digamma z - Complex.log z‖ ≤ C_dig j / c_g j := by
        calc ‖Complex.digamma z - Complex.log z‖ ≤ C_dig j / ‖z‖ := hC_dig j (u + t)
          _ ≤ C_dig j / (c_g j * (1 + |u + t|)) := div_le_div_of_nonneg_left (hC_dig_pos j).le
                (mul_pos (hc_g_pos j) (by linarith [abs_nonneg (u + t)])) (hc_g j (u + t))
          _ ≤ C_dig j / c_g j :=
              div_le_div_of_nonneg_left (hC_dig_pos j).le (hc_g_pos j)
                (by nlinarith [(hc_g_pos j).le, abs_nonneg (u + t)])
      have hlog_z : ‖Complex.log z‖ ≤
          (|Real.log (C_g j * (1 + |t|))| + |Real.log (c_g j)| + 4) * (1 + |u|) := by
        have him_log : |(Complex.log z).im| ≤ Real.pi := by
          rw [Complex.log_im, abs_le]; exact ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
        have hz_le : ‖z‖ ≤ C_g j * (1 + |t|) * (1 + |u|) := by
          have h1 : 1 + |u + t| ≤ (1 + |t|) * (1 + |u|) := by
            nlinarith [abs_add_le u t, abs_nonneg u, abs_nonneg t]
          exact (hC_g j (u + t)).trans
            ((mul_le_mul_of_nonneg_left h1 (hC_g_pos j).le).trans_eq (by ring))
        have hz_ge : c_g j ≤ ‖z‖ := (by ring : c_g j = c_g j * (1 + 0)).le.trans
          ((mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (u + t)]) (hc_g_pos j).le).trans
            (hc_g j (u + t)))
        have habs_log : |Real.log ‖z‖| ≤
            |Real.log (C_g j * (1 + |t|))| + |Real.log (c_g j)| + |u| := by
          rw [abs_le]; refine ⟨?_, ?_⟩
          · have hlow := Real.log_le_log (hc_g_pos j) hz_ge
            have hneg : -|Real.log (c_g j)| ≤ Real.log (c_g j) := neg_abs_le _
            have hnn1 := abs_nonneg (Real.log (C_g j * (1 + |t|)))
            have hnn2 := abs_nonneg u
            linarith
          · have h1 := Real.log_le_log hz_pos hz_le
            rw [Real.log_mul (mul_ne_zero (hC_g_pos j).ne' (by positivity)) (by positivity)] at h1
            have h2 : Real.log (1 + |u|) ≤ |u| :=
              (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
            have h3 : Real.log (C_g j * (1 + |t|)) ≤ |Real.log (C_g j * (1 + |t|))| := le_abs_self _
            have hnn := abs_nonneg (Real.log (c_g j))
            linarith
        have hnorm_log : ‖Complex.log z‖ ≤ |Real.log ‖z‖| + Real.pi :=
          (Complex.norm_le_abs_re_add_abs_im _).trans (by rw [Complex.log_re]; linarith)
        have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
        nlinarith [abs_nonneg (Real.log (C_g j * (1 + |t|))),
          abs_nonneg (Real.log (c_g j)), abs_nonneg u]
      dsimp [gammaDigammaTerm]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hF.gammaScale_pos j)]
      have h1 : ‖Complex.digamma z‖ ≤ ‖Complex.digamma z - Complex.log z‖ + ‖Complex.log z‖ := by
        simpa using norm_add_le (Complex.digamma z - Complex.log z) (Complex.log z)
      have hconj : ‖Complex.digamma z + starRingEnd ℂ (Complex.digamma z)‖ ≤
          2 * (C_dig j / c_g j +
            (|Real.log (C_g j * (1 + |t|))| + |Real.log (c_g j)| + 4) * (1 + |u|)) :=
        (norm_add_conj_le _).trans (mul_le_mul_of_nonneg_left (by linarith) two_pos.le)
      calc F.gammaScale j * ‖Complex.digamma z + starRingEnd ℂ (Complex.digamma z)‖
          ≤ F.gammaScale j * (2 * (C_dig j / c_g j +
              (|Real.log (C_g j * (1 + |t|))| + |Real.log (c_g j)| + 4) * (1 + |u|))) :=
            mul_le_mul_of_nonneg_left hconj (hF.gammaScale_pos j).le
        _ = F.gammaScale j * (2 * (C_dig j / c_g j) +
              2 * (|Real.log (C_g j * (1 + |t|))| + |Real.log (c_g j)| + 4) * (1 + |u|)) := by
            ring
        _ ≤ F.gammaScale j * (2 * (C_dig j / c_g j) * (1 + |u|) +
              2 * (|Real.log (C_g j * (1 + |t|))| + |Real.log (c_g j)| + 4) * (1 + |u|)) := by
            have hA_nn : 0 ≤ C_dig j / c_g j := div_nonneg (hC_dig_pos j).le (hc_g_pos j).le
            have h1u : 2 * (C_dig j / c_g j) ≤ 2 * (C_dig j / c_g j) * (1 + |u|) := by
              nlinarith [abs_nonneg u]
            have hsc_nn := (hF.gammaScale_pos j).le
            gcongr
        _ = F.gammaScale j * (2 * (C_dig j / c_g j) +
              2 * (|Real.log (C_g j * (1 + |t|))| + |Real.log (c_g j)| + 4)) * (1 + |u|) := by
            ring
    have hsum_eq : (∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
        (Complex.digamma ((F.gammaScale j : ℂ) * (1 / 2 + Complex.I * ((u + t : ℝ) : ℂ)) +
            F.gammaShift j) +
          starRingEnd ℂ
            (Complex.digamma ((F.gammaScale j : ℂ) * (1 / 2 + Complex.I * ((u + t : ℝ) : ℂ)) +
              F.gammaShift j)))) = ∑ j : Fin F.numGamma, gammaDigammaTerm F j (u + t) := rfl
    rw [hsum_eq]; exact (htri.trans (add_le_add hcond hsum_le)).trans_eq (by dsimp [B]; ring)
  exact (mul_le_mul_of_nonneg_left hbound_u (abs_nonneg _)).trans_eq (by ring)

end

end Papers.arxiv_2101_02771
