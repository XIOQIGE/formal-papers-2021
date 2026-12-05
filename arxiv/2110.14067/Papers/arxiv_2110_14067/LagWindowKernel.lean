/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyi Zhang, Efstathios Paparoditis,
   Dimitris N. Politis, "Simultaneous statistical inference for second order parameters of time
   series under weak conditions", arXiv:2110.14067, https://arxiv.org/abs/2110.14067, DOI:
   https://doi.org/10.1214/24-aos2439. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Lag-Window Kernels, Positive Semidefinite Kernel Matrices, and Kernel Bias Rates

Lag-window / covariance-taper kernel functions (`IsLagWindowKernel`), positive semidefiniteness of
bandwidth-rescaled kernel Toeplitz matrices via Fourier inversion, Gaussian kernel verification,
finite-sum and series integral-comparison bounds, and the three-regime kernel bias rate
`kernelBiasRate` for `arXiv:2110.14067`.

## Main declarations

* `Papers.«arxiv-2110.14067».IsLagWindowKernel`,
  `Papers.«arxiv-2110.14067».IsLagWindowKernel.le_one`: univariate lag-window kernels with
  nonnegative integrable Fourier transform and universal upper bound $K(x) \le 1$.
* `Papers.«arxiv-2110.14067».kernelMatrix`,
  `Papers.«arxiv-2110.14067».IsLagWindowKernel.isHermitian_kernelMatrix`,
  `Papers.«arxiv-2110.14067».IsLagWindowKernel.posSemidef_kernelMatrix`: symmetry and positive
  semidefiniteness of $\{K((s - j)/k)\}_{s, j = 0, \dots, n - 1}$.
* `Papers.«arxiv-2110.14067».isLagWindowKernel_gaussian`,
  `Papers.«arxiv-2110.14067».not_isLagWindowKernel_const_one`: positive Gaussian witness
  $K(x) = \exp(-x^2/2)$ and negative constant-$1$ witness.
* `Papers.«arxiv-2110.14067».kernelBiasRate`, `Papers.«arxiv-2110.14067».kernelBiasRate_pos`:
  three-regime kernel bias rate $v_T(\alpha, k)$.
* `Papers.«arxiv-2110.14067».IsLagWindowKernel.tsum_div_le`,
  `Papers.«arxiv-2110.14067».IsLagWindowKernel.sum_div_le_two_mul_tsum`,
  `Papers.«arxiv-2110.14067».IsLagWindowKernel.sum_nat_div_le_two_mul_tsum`,
  `Papers.«arxiv-2110.14067».IsLagWindowKernel.summable_sub_div_rpow`,
  `Papers.«arxiv-2110.14067».IsLagWindowKernel.sum_sub_div_rpow_le`: kernel series bounds, finite
  row-sum bounds, and kernel-bias series rate bounds.

## Source correspondence

Corresponds to `Arxiv.tex` (`arXiv:2110.14067`):
* Definition 2 (`\label{def.kernel}`, lines 395–398): `IsLagWindowKernel`.
* Remark 4 (`Arxiv.tex`, lines 405–416): `kernelMatrix`,
  `IsLagWindowKernel.isHermitian_kernelMatrix`, `IsLagWindowKernel.posSemidef_kernelMatrix`,
  `isLagWindowKernel_gaussian`.
* Lemma 3 (`\label{lemma.covariance}`, lines 418–438, and proof at lines 1507–1610):
  `kernelBiasRate`, `IsLagWindowKernel.tsum_div_le`, `IsLagWindowKernel.sum_div_le_two_mul_tsum`,
  `IsLagWindowKernel.sum_sub_div_rpow_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_14067

open Complex Filter Finset MeasureTheory Real
open scoped ENNReal FourierTransform Matrix NNReal Topology

section LagWindowKernel

/-- A univariate lag-window / covariance-taper kernel $K : \mathbb{R} \to [0, \infty)$:
nonnegative, even, $C^1$, normalized by $K(0) = 1$, integrable, antitone on $[0, \infty)$, with
real-valued nonnegative integrable Fourier transform $\mathcal{F}K$. -/
structure IsLagWindowKernel (K : ℝ → ℝ) : Prop where
  /-- Nonnegativity on $\mathbb{R}$. -/
  nonneg : ∀ x : ℝ, 0 ≤ K x
  /-- Even symmetry $K(-x) = K(x)$. -/
  symm : ∀ x : ℝ, K (-x) = K x
  /-- Continuous differentiability $K \in C^1(\mathbb{R})$. -/
  contDiff : ContDiff ℝ 1 K
  /-- Normalization $K(0) = 1$. -/
  at_zero : K 0 = 1
  /-- Integrability over $\mathbb{R}$. -/
  integrable : Integrable K volume
  /-- Monotonicity on $[0, \infty)$. -/
  antitoneOn : AntitoneOn K (Set.Ici 0)
  /-- Nonnegative real Fourier transform $\mathcal{F}K$. -/
  fourier_nonneg : ∀ x : ℝ,
    0 ≤ (𝓕 (fun t : ℝ ↦ (K t : ℂ)) x).re ∧ (𝓕 (fun t : ℝ ↦ (K t : ℂ)) x).im = 0
  /-- Integrability of the Fourier transform $\mathcal{F}K$. -/
  fourier_integrable : Integrable (𝓕 (fun t : ℝ ↦ (K t : ℂ))) volume

@[grind =]
lemma isLagWindowKernel_iff {K : ℝ → ℝ} :
    IsLagWindowKernel K ↔
      (∀ x : ℝ, 0 ≤ K x) ∧
      (∀ x : ℝ, K (-x) = K x) ∧
      ContDiff ℝ 1 K ∧
      K 0 = 1 ∧
      Integrable K volume ∧
      AntitoneOn K (Set.Ici 0) ∧
      (∀ x : ℝ, 0 ≤ (𝓕 (fun t : ℝ ↦ (K t : ℂ)) x).re ∧ (𝓕 (fun t : ℝ ↦ (K t : ℂ)) x).im = 0) ∧
      Integrable (𝓕 (fun t : ℝ ↦ (K t : ℂ))) volume :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- Every lag-window kernel is bounded above by `1`. -/
theorem IsLagWindowKernel.le_one {K : ℝ → ℝ} (hK : IsLagWindowKernel K) (x : ℝ) : K x ≤ 1 := by
  rcases le_total 0 x with hx | hx
  · rw [← hK.at_zero]; exact hK.antitoneOn Set.self_mem_Ici hx hx
  · rw [← hK.symm x, ← hK.at_zero]
    exact hK.antitoneOn Set.self_mem_Ici (neg_nonneg.mpr hx) (neg_nonneg.mpr hx)

/-- The $n \times n$ kernel Toeplitz matrix $\{K((s - j) / k)\}_{s, j = 0, \dots, n - 1}$. -/
noncomputable def kernelMatrix (K : ℝ → ℝ) (k : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun s j ↦ K (((s.1 : ℝ) - (j.1 : ℝ)) / k)

lemma kernelMatrix_def (K : ℝ → ℝ) (k : ℝ) (n : ℕ) :
    kernelMatrix K k n = Matrix.of fun s j ↦ K (((s.1 : ℝ) - (j.1 : ℝ)) / k) := by rfl

@[simp, grind =]
lemma kernelMatrix_apply (K : ℝ → ℝ) (k : ℝ) (n : ℕ) (s j : Fin n) :
    kernelMatrix K k n s j = K (((s.1 : ℝ) - (j.1 : ℝ)) / k) := by rfl

/-- The kernel matrix `kernelMatrix K k n` is symmetric (`Matrix.IsHermitian`) for every lag-window
kernel `K` and bandwidth `k`. -/
theorem IsLagWindowKernel.isHermitian_kernelMatrix {K : ℝ → ℝ} (hK : IsLagWindowKernel K)
    (k : ℝ) (n : ℕ) : (kernelMatrix K k n).IsHermitian := by
  ext s j; simp only [Matrix.conjTranspose_apply, star_trivial, kernelMatrix_apply]
  rw [show ((j.1 : ℝ) - (s.1 : ℝ)) / k = -(((s.1 : ℝ) - (j.1 : ℝ)) / k) by ring, hK.symm]

/-- The kernel matrix `kernelMatrix K k n` is positive semidefinite for every lag-window kernel `K`
and bandwidth `k` (via Fourier inversion). -/
theorem IsLagWindowKernel.posSemidef_kernelMatrix {K : ℝ → ℝ} (hK : IsLagWindowKernel K)
    (k : ℝ) (n : ℕ) : (kernelMatrix K k n).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hK.isHermitian_kernelMatrix k n, fun x ↦ ?_⟩
  let f : ℝ → ℂ := fun t ↦ (K t : ℂ)
  have hf_inv : ∀ t : ℝ, f t = 𝓕⁻ (𝓕 f) t := fun t ↦
    (congrFun ((Complex.continuous_ofReal.comp hK.contDiff.continuous).fourierInv_fourier_eq
      hK.integrable.ofReal hK.fourier_integrable) t).symm
  let e : ℝ → Fin n → ℂ := fun z s ↦ Complex.exp (↑(2 * π * z * ((s.1 : ℝ) / k)) * Complex.I)
  let g : ℝ → ℂ := fun z ↦ ∑ s : Fin n, (x s : ℂ) * e z s
  have hexp_mul : ∀ (z : ℝ) (s j : Fin n),
      Complex.exp (↑(2 * π * ((((s.1 : ℝ) - (j.1 : ℝ)) / k) * z)) * Complex.I) =
        e z s * star (e z j) := fun z s j ↦ by
    dsimp only [e]; rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hint_term : ∀ s j : Fin n, Integrable
      (fun z : ℝ ↦ (x s : ℂ) * (x j : ℂ) * (e z s * star (e z j)) * 𝓕 f z) volume := fun s j ↦ by
    have hc : Continuous (fun z : ℝ ↦ (x s : ℂ) * (x j : ℂ) * (e z s * star (e z j))) := by
      dsimp only [e]; fun_prop
    refine (hK.fourier_integrable.norm.const_mul (|x s| * |x j|)).mono'
      (hc.aestronglyMeasurable.mul hK.fourier_integrable.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    have he1 : ‖e z s‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have he2 : ‖star (e z j)‖ = 1 := by rw [norm_star]; exact Complex.norm_exp_ofReal_mul_I _
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, he1, he2, mul_one]; exact le_rfl
  have hquad_c : ((star x ⬝ᵥ kernelMatrix K k n *ᵥ x : ℝ) : ℂ) =
      ∫ z : ℝ, (((𝓕 f z).re * Complex.normSq (g z) : ℝ) : ℂ) := by
    have hlhs : ((star x ⬝ᵥ kernelMatrix K k n *ᵥ x : ℝ) : ℂ) =
        ∑ s : Fin n, ∑ j : Fin n, (x s : ℂ) * (x j : ℂ) * f (((s.1 : ℝ) - (j.1 : ℝ)) / k) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, kernelMatrix_apply,
        Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, f]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlhs]
    have hterm_eq : ∀ s j : Fin n,
        (x s : ℂ) * (x j : ℂ) * f (((s.1 : ℝ) - (j.1 : ℝ)) / k) =
          ∫ z : ℝ, (x s : ℂ) * (x j : ℂ) * (e z s * star (e z j)) * 𝓕 f z := fun s j ↦ by
      rw [hf_inv, Real.fourierInv_eq', ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      change (x s : ℂ) * (x j : ℂ) *
          (Complex.exp (↑(2 * π * ((((s.1 : ℝ) - (j.1 : ℝ)) / k) * z)) * Complex.I) • 𝓕 f z) = _
      rw [smul_eq_mul, hexp_mul, ← mul_assoc]
    simp_rw [hterm_eq]
    rw [Finset.sum_congr rfl (fun s _ ↦ (integral_finsetSum _ fun j _ ↦ hint_term s j).symm),
      ← integral_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun j _ ↦ hint_term s j]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_); dsimp only
    have hsum_g : ∑ s : Fin n, ∑ j : Fin n,
        (x s : ℂ) * (x j : ℂ) * (e z s * star (e z j)) * 𝓕 f z =
        (g z * star (g z)) * 𝓕 f z := by
      simp only [g, map_sum, map_mul, Complex.star_def, Complex.conj_ofReal,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [← Complex.star_def]; ring
    have hFreal : 𝓕 f z = ((𝓕 f z).re : ℂ) := Complex.ext rfl (hK.fourier_nonneg z).2
    rw [hsum_g, Complex.star_def, Complex.mul_conj, hFreal, Complex.ofReal_mul,
      Complex.ofReal_re, mul_comm]
  have hre := congrArg Complex.re hquad_c
  rw [integral_complex_ofReal, Complex.ofReal_re, Complex.ofReal_re] at hre
  rw [hre]
  exact integral_nonneg fun z ↦ mul_nonneg (hK.fourier_nonneg z).1 (Complex.normSq_nonneg _)

/-- Positive witness: the Gaussian kernel $K(x) = \exp(-x^2 / 2)$ is a lag-window kernel. -/
theorem isLagWindowKernel_gaussian :
    IsLagWindowKernel (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) := by
  have hfourier : 𝓕 (fun t : ℝ ↦ ((Real.exp (-t ^ 2 / 2) : ℝ) : ℂ)) =
      fun x : ℝ ↦ ((Real.sqrt (2 * π) * Real.exp (-2 * π ^ 2 * x ^ 2) : ℝ) : ℂ) := by
    let b : ℂ := ((2 * π)⁻¹ : ℝ)
    have hb : 0 < b.re := by dsimp only [b]; rw [Complex.ofReal_re]; positivity
    have hfg := fourier_gaussian_pi hb
    rw [show (fun x : ℝ ↦ Complex.exp (-π * b * (x : ℂ) ^ 2)) =
        (fun t : ℝ ↦ ((Real.exp (-t ^ 2 / 2) : ℝ) : ℂ)) from funext fun t ↦ by
      rw [Complex.ofReal_exp]; congr 1; dsimp only [b]; push_cast; field_simp [Real.pi_ne_zero]]
      at hfg
    rw [hfg]; ext x
    have hsqrt : (1 : ℂ) / b ^ (1 / 2 : ℂ) = (Real.sqrt (2 * π) : ℂ) := by
      dsimp only [b]
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹),
        ← Complex.ofReal_one, ← Complex.ofReal_div]
      congr 1
      rw [one_div, Real.inv_rpow (by positivity : (0 : ℝ) ≤ 2 * π), inv_inv, Real.sqrt_eq_rpow]
    have hexp : Complex.exp (-π / b * (x : ℂ) ^ 2) = (Real.exp (-2 * π ^ 2 * x ^ 2) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; dsimp only [b]; push_cast; field_simp [Real.pi_ne_zero]
    rw [hsqrt, hexp, Complex.ofReal_mul]
  have hfint : Integrable (fun x : ℝ ↦ Real.sqrt (2 * π) * Real.exp (-2 * π ^ 2 * x ^ 2)) := by
    have h0 := integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 2 * π ^ 2)
    simpa [neg_mul] using h0.const_mul (Real.sqrt (2 * π))
  exact
    { nonneg := fun _ ↦ (Real.exp_pos _).le, symm := fun _ ↦ by ring_nf
      contDiff := (contDiff_id.pow 2).neg.div_const 2 |>.exp, at_zero := by norm_num
      integrable := by
        simpa [div_eq_inv_mul, neg_mul] using
          integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2⁻¹)
      antitoneOn := fun x hx y hy hxy ↦
        Real.exp_le_exp.mpr (by nlinarith [Set.mem_Ici.mp hx, Set.mem_Ici.mp hy])
      fourier_nonneg := fun x ↦ by
        rw [hfourier]; exact ⟨by rw [Complex.ofReal_re]; positivity, Complex.ofReal_im _⟩
      fourier_integrable := by rw [hfourier]; exact hfint.ofReal }

/-- Negative witness: the constant function `1` is not a lag-window kernel. -/
theorem not_isLagWindowKernel_const_one : ¬ IsLagWindowKernel (fun _ : ℝ ↦ (1 : ℝ)) := fun hK ↦ by
  rcases integrable_const_iff.mp hK.integrable with h1 | hvol
  · norm_num at h1
  · have hlt := hvol.measure_univ_lt_top; rw [Real.volume_univ] at hlt; exact lt_irrefl _ hlt

/-- The kernel bias rate $v_T(\alpha, k)$: $k^{2 - \alpha}$ for $\alpha < 3$, $\log(k) / k$ for
$\alpha = 3$, and $1 / k$ for $\alpha > 3$. -/
noncomputable def kernelBiasRate (α k : ℝ) : ℝ :=
  if α < 3 then k ^ (2 - α) else if α = 3 then Real.log k / k else 1 / k

lemma kernelBiasRate_def (α k : ℝ) :
    kernelBiasRate α k =
      if α < 3 then k ^ (2 - α) else if α = 3 then Real.log k / k else 1 / k := by rfl

@[simp, grind =]
lemma kernelBiasRate_of_lt_three {α k : ℝ} (h : α < 3) :
    kernelBiasRate α k = k ^ (2 - α) := by simp [kernelBiasRate_def, h]

@[simp, grind =]
lemma kernelBiasRate_three (k : ℝ) :
    kernelBiasRate 3 k = Real.log k / k := by simp [kernelBiasRate_def]

@[simp, grind =]
lemma kernelBiasRate_of_three_lt {α k : ℝ} (h : 3 < α) :
    kernelBiasRate α k = 1 / k := by simp [kernelBiasRate_def, not_lt.mpr h.le, ne_of_gt h]

/-- `kernelBiasRate α k` is strictly positive whenever `1 < k`. -/
theorem kernelBiasRate_pos {α k : ℝ} (hk : 1 < k) : 0 < kernelBiasRate α k := by
  rw [kernelBiasRate_def]; split_ifs
  · exact Real.rpow_pos_of_pos (zero_lt_one.trans hk) _
  · exact div_pos (Real.log_pos hk) (zero_lt_one.trans hk)
  · exact one_div_pos.mpr (zero_lt_one.trans hk)

/-- Integral comparison bound for a lag-window kernel: for `k > 0`, `s ↦ K (s / k)` is summable
with `∑' s : ℕ, K (s / k) ≤ 1 + k * ∫ x in Set.Ioi 0, K x`. -/
theorem IsLagWindowKernel.tsum_div_le {K : ℝ → ℝ} (hK : IsLagWindowKernel K) {k : ℝ}
    (hk : 0 < k) :
    Summable (fun s : ℕ ↦ K ((s : ℝ) / k)) ∧
      ∑' s : ℕ, K ((s : ℝ) / k) ≤ 1 + k * ∫ x in Set.Ioi (0 : ℝ), K x := by
  have hg_cont : Continuous (fun x : ℝ ↦ K (x / k)) :=
    hK.contDiff.continuous.comp (continuous_id.div_const k)
  have hg_int : IntegrableOn (fun x : ℝ ↦ K (x / k)) (Set.Ioi 0) volume :=
    (hK.integrable.comp_div hk.ne').integrableOn
  have hg_eq : ∫ x in Set.Ioi (0 : ℝ), K (x / k) = k * ∫ x in Set.Ioi (0 : ℝ), K x := by
    simpa [div_eq_inv_mul, smul_eq_mul, inv_inv] using
      integral_comp_mul_left_Ioi K 0 (inv_pos.mpr hk)
  have hpartial : ∀ N : ℕ,
      ∑ s ∈ Finset.range N, K ((s : ℝ) / k) ≤ 1 + k * ∫ x in Set.Ioi (0 : ℝ), K x := by
    intro N; cases N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      have hnn : 0 ≤ ∫ x in Set.Ioi (0 : ℝ), K x :=
        setIntegral_nonneg measurableSet_Ioi fun x _ ↦ hK.nonneg x
      nlinarith
    | succ M =>
      rw [Finset.sum_range_succ', Nat.cast_zero, zero_div, hK.at_zero, add_comm]; gcongr
      calc ∑ s ∈ Finset.range M, K (((s + 1 : ℕ) : ℝ) / k)
          ≤ ∑ s ∈ Finset.range M, ∫ x in (s : ℝ)..((s + 1 : ℕ) : ℝ), K (x / k) :=
            Finset.sum_le_sum fun s _ ↦ by
              have hle : (s : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ s
              rw [show K (((s + 1 : ℕ) : ℝ) / k) =
                  ∫ _x in (s : ℝ)..((s + 1 : ℕ) : ℝ), K (((s + 1 : ℕ) : ℝ) / k) by
                    simp [intervalIntegral.integral_const]]
              exact intervalIntegral.integral_mono_on hle intervalIntegrable_const
                (hg_cont.intervalIntegrable _ _) fun x hx ↦
                hK.antitoneOn (div_nonneg ((Nat.cast_nonneg s).trans hx.1) hk.le)
                  (div_nonneg (Nat.cast_nonneg _) hk.le) (div_le_div_of_nonneg_right hx.2 hk.le)
        _ = ∫ x in Set.Ioc (0 : ℝ) (M : ℝ), K (x / k) := by
            rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun i : ℕ ↦ (i : ℝ))
              fun s _ ↦ hg_cont.intervalIntegrable _ _, Nat.cast_zero,
              intervalIntegral.integral_of_le (Nat.cast_nonneg M)]
        _ ≤ ∫ x in Set.Ioi (0 : ℝ), K (x / k) :=
            setIntegral_mono_set hg_int (Eventually.of_forall fun _ ↦ hK.nonneg _)
              (Eventually.of_forall fun _ hx ↦ hx.1)
        _ = k * ∫ x in Set.Ioi (0 : ℝ), K x := hg_eq
  have hsum := summable_of_sum_range_le (fun _ ↦ hK.nonneg _) hpartial
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpartial⟩

/-- Finite-sum row bound for a lag-window kernel over any finite integer set `S`: for `k > 0` and
any `i₁ : ℤ`, `∑ i₂ ∈ S, K ((i₁ - i₂) / k) ≤ 2 * ∑' s : ℕ, K (s / k)`. -/
theorem IsLagWindowKernel.sum_div_le_two_mul_tsum {K : ℝ → ℝ} (hK : IsLagWindowKernel K)
    {k : ℝ} (hk : 0 < k) (S : Finset ℤ) (i₁ : ℤ) :
    ∑ i₂ ∈ S, K (((i₁ : ℝ) - (i₂ : ℝ)) / k) ≤ 2 * ∑' s : ℕ, K ((s : ℝ) / k) := by
  have hsum : Summable (fun s : ℕ ↦ K ((s : ℝ) / k)) := (hK.tsum_div_le hk).1
  rw [← Finset.sum_filter_add_sum_filter_not S (fun i₂ ↦ i₂ ≤ i₁)]
  have hle : ∑ i₂ ∈ S.filter (fun i₂ ↦ i₂ ≤ i₁), K (((i₁ : ℝ) - (i₂ : ℝ)) / k) ≤
      ∑' s : ℕ, K ((s : ℝ) / k) := by
    let f : ℤ → ℕ := fun i₂ ↦ (i₁ - i₂).toNat
    have heq : ∑ i₂ ∈ S.filter (fun i₂ ↦ i₂ ≤ i₁), K (((i₁ : ℝ) - (i₂ : ℝ)) / k) =
        ∑ s ∈ (S.filter (fun i₂ ↦ i₂ ≤ i₁)).image f, K ((s : ℝ) / k) := by
      rw [Finset.sum_image fun a ha b hb hab ↦ by
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        dsimp only [f] at hab; omega]
      refine Finset.sum_congr rfl fun i₂ hi₂ ↦ ?_
      have hi₂' := (Finset.mem_filter.mp hi₂).2
      have hcast : ((f i₂ : ℕ) : ℤ) = i₁ - i₂ := Int.toNat_of_nonneg (sub_nonneg.mpr hi₂')
      have hreal : ((f i₂ : ℕ) : ℝ) = (i₁ : ℝ) - (i₂ : ℝ) := by exact_mod_cast hcast
      rw [hreal]
    rw [heq]
    exact hsum.sum_le_tsum _ fun _ _ ↦ hK.nonneg _
  have hgt : ∑ i₂ ∈ S.filter (fun i₂ ↦ ¬ i₂ ≤ i₁), K (((i₁ : ℝ) - (i₂ : ℝ)) / k) ≤
      ∑' s : ℕ, K ((s : ℝ) / k) := by
    let g : ℤ → ℕ := fun i₂ ↦ (i₂ - i₁).toNat
    have heq : ∑ i₂ ∈ S.filter (fun i₂ ↦ ¬ i₂ ≤ i₁), K (((i₁ : ℝ) - (i₂ : ℝ)) / k) =
        ∑ s ∈ (S.filter (fun i₂ ↦ ¬ i₂ ≤ i₁)).image g, K ((s : ℝ) / k) := by
      rw [Finset.sum_image fun a ha b hb hab ↦ by
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        dsimp only [g] at hab; omega]
      refine Finset.sum_congr rfl fun i₂ hi₂ ↦ ?_
      have hi₂' : i₁ < i₂ := not_le.mp (Finset.mem_filter.mp hi₂).2
      have hcast : ((g i₂ : ℕ) : ℤ) = i₂ - i₁ := Int.toNat_of_nonneg (sub_nonneg.mpr hi₂'.le)
      have hreal : ((g i₂ : ℕ) : ℝ) = (i₂ : ℝ) - (i₁ : ℝ) := by exact_mod_cast hcast
      rw [show ((i₁ : ℝ) - (i₂ : ℝ)) / k = -(((i₂ : ℝ) - (i₁ : ℝ)) / k) by ring, hK.symm, hreal]
    rw [heq]
    exact hsum.sum_le_tsum _ fun _ _ ↦ hK.nonneg _
  linarith

/-- Finite-sum row bound for a lag-window kernel over any finite natural-number set `S`. -/
theorem IsLagWindowKernel.sum_nat_div_le_two_mul_tsum {K : ℝ → ℝ} (hK : IsLagWindowKernel K)
    {k : ℝ} (hk : 0 < k) (S : Finset ℕ) (i₁ : ℕ) :
    ∑ i₂ ∈ S, K (((i₁ : ℝ) - (i₂ : ℝ)) / k) ≤ 2 * ∑' s : ℕ, K ((s : ℝ) / k) := by
  have heq : ∑ i₂ ∈ S, K (((i₁ : ℝ) - (i₂ : ℝ)) / k) =
      ∑ j ∈ S.image (Nat.cast : ℕ → ℤ), K ((((i₁ : ℤ) : ℝ) - (j : ℝ)) / k) := by
    rw [Finset.sum_image fun _ _ _ _ h ↦ Nat.cast_injective h]
    simp
  rw [heq]
  exact hK.sum_div_le_two_mul_tsum hk _ (i₁ : ℤ)

private lemma rpow_partial_sum_le_integral {r : ℝ} (hr : r < 0) (a N : ℕ) (ha : 1 ≤ a) :
    ∑ l ∈ Finset.range N, ((a + l + 1 : ℕ) : ℝ) ^ r ≤
      ∫ x in (a : ℝ)..((a + N : ℕ) : ℝ), x ^ r := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ r) (Set.Ioi 0) :=
    continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx)
  have hint : ∀ s : ℕ, IntervalIntegrable (fun x : ℝ ↦ x ^ r) volume
      ((a + s : ℕ) : ℝ) ((a + (s + 1) : ℕ) : ℝ) := fun s ↦
    ContinuousOn.intervalIntegrable (hcont.mono fun x hx ↦ by
      rw [Set.uIcc_of_le (by exact_mod_cast Nat.add_le_add_left (Nat.le_succ s) a)] at hx
      exact lt_of_lt_of_le
        (by exact_mod_cast Nat.lt_of_lt_of_le ha (Nat.le_add_right a s) : (0 : ℝ) < (a + s : ℕ))
        hx.1)
  have hsum : ∑ l ∈ Finset.range N, ((a + l + 1 : ℕ) : ℝ) ^ r ≤
      ∑ l ∈ Finset.range N, ∫ x in ((a + l : ℕ) : ℝ)..((a + (l + 1) : ℕ) : ℝ), x ^ r :=
    Finset.sum_le_sum fun l _ ↦ by
      have hle : ((a + l : ℕ) : ℝ) ≤ ((a + (l + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_left (Nat.le_succ l) a
      rw [show ((a + l + 1 : ℕ) : ℝ) ^ r =
          ∫ _x in ((a + l : ℕ) : ℝ)..((a + (l + 1) : ℕ) : ℝ), ((a + l + 1 : ℕ) : ℝ) ^ r by
            rw [intervalIntegral.integral_const, smul_eq_mul,
              show ((a + (l + 1) : ℕ) : ℝ) - ((a + l : ℕ) : ℝ) = 1 by push_cast; ring, one_mul]]
      exact intervalIntegral.integral_mono_on hle intervalIntegrable_const (hint l) fun x hx ↦
        Real.rpow_le_rpow_of_nonpos
          (lt_of_lt_of_le (by exact_mod_cast Nat.lt_of_lt_of_le ha (Nat.le_add_right a l)) hx.1)
          (by simpa [Nat.add_assoc] using hx.2) hr.le
  refine hsum.trans_eq ?_
  simpa using intervalIntegral.sum_integral_adjacent_intervals
    (a := fun i : ℕ ↦ ((a + i : ℕ) : ℝ)) fun l _ ↦ hint l

private lemma one_add_integral_rpow_div_le {α k : ℝ} (hα : 2 < α) (hk : 2 ≤ k) {L : ℕ}
    (hLk : ((L + 1 : ℕ) : ℝ) ≤ k) :
    (1 + ∫ x in (1 : ℝ)..((L + 1 : ℕ) : ℝ), x ^ (2 - α)) / k ≤
      (if α < 3 then 1 + 1 / (3 - α) else if α = 3 then 1 / Real.log 2 + 1
        else 1 + 1 / (α - 3)) * kernelBiasRate α k := by
  have hk_pos : 0 < k := by linarith
  have h0nmem : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) ((L + 1 : ℕ) : ℝ) := by
    rw [Set.uIcc_of_le (by exact_mod_cast Nat.succ_pos L)]; intro h0; linarith [h0.1]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases lt_trichotomy α 3 with hlt | rfl | hgt
  · have h3a : 0 < 3 - α := by linarith
    have hint : ∫ x in (1 : ℝ)..((L + 1 : ℕ) : ℝ), x ^ (2 - α) =
        (((L + 1 : ℕ) : ℝ) ^ (3 - α) - 1) / (3 - α) := by
      rw [integral_rpow (Or.inr ⟨by linarith, h0nmem⟩), Real.one_rpow,
        show (2 - α) + 1 = 3 - α by ring]
    have hnum : 1 + ∫ x in (1 : ℝ)..((L + 1 : ℕ) : ℝ), x ^ (2 - α) ≤
        (1 + 1 / (3 - α)) * k ^ (3 - α) := by
      rw [hint]
      have hu := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ ((L + 1 : ℕ) : ℝ)) hLk h3a.le
      have h1k : 1 ≤ k ^ (3 - α) := Real.one_le_rpow (by linarith) h3a.le
      have hd := div_le_div_of_nonneg_right (by linarith : ((L + 1 : ℕ) : ℝ) ^ (3 - α) - 1 ≤
        k ^ (3 - α)) h3a.le
      have : k ^ (3 - α) + k ^ (3 - α) / (3 - α) = (1 + 1 / (3 - α)) * k ^ (3 - α) := by ring
      linarith
    refine (div_le_div_of_nonneg_right hnum hk_pos.le).trans_eq ?_
    simp only [hlt, ↓reduceIte, kernelBiasRate_of_lt_three hlt]
    rw [mul_div_assoc, ← Real.rpow_sub_one hk_pos.ne']; congr 2; ring
  · have hint : ∫ x in (1 : ℝ)..((L + 1 : ℕ) : ℝ), x ^ (2 - (3 : ℝ)) =
        Real.log ((L + 1 : ℕ) : ℝ) := by
      rw [show (fun x : ℝ ↦ x ^ (2 - (3 : ℝ))) = (fun x : ℝ ↦ x⁻¹) from funext fun x ↦ by
            rw [show (2 - (3 : ℝ)) = -1 by norm_num, Real.rpow_neg_one],
        integral_inv h0nmem, div_one]
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < ((L + 1 : ℕ) : ℝ)) hLk
    have h1 : 1 ≤ (1 / Real.log 2) * Real.log k := by
      rw [one_div, inv_mul_eq_div, one_le_div hlog2]; exact Real.log_le_log (by norm_num) hk
    rw [hint]
    refine (div_le_div_of_nonneg_right (by linarith : 1 + Real.log ((L + 1 : ℕ) : ℝ) ≤
      (1 / Real.log 2) * Real.log k + Real.log k) hk_pos.le).trans_eq ?_
    simp only [lt_irrefl, ↓reduceIte, kernelBiasRate_three]; ring
  · have hint : ∫ x in (1 : ℝ)..((L + 1 : ℕ) : ℝ), x ^ (2 - α) =
        (1 - ((L + 1 : ℕ) : ℝ) ^ (3 - α)) / (α - 3) := by
      rw [integral_rpow (Or.inr ⟨by linarith, h0nmem⟩), Real.one_rpow,
        show (2 - α) + 1 = 3 - α by ring]
      field_simp [show α - 3 ≠ 0 by linarith, show 3 - α ≠ 0 by linarith]; ring
    have hnn : 0 ≤ ((L + 1 : ℕ) : ℝ) ^ (3 - α) := by positivity
    have hbd : ∫ x in (1 : ℝ)..((L + 1 : ℕ) : ℝ), x ^ (2 - α) ≤ 1 / (α - 3) := by
      rw [hint]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    refine (div_le_div_of_nonneg_right (by linarith : 1 + ∫ x in (1 : ℝ)..((L + 1 : ℕ) : ℝ),
      x ^ (2 - α) ≤ 1 + 1 / (α - 3)) hk_pos.le).trans_eq ?_
    simp only [not_lt.mpr hgt.le, ne_of_gt hgt, ↓reduceIte, kernelBiasRate_of_three_lt hgt]; ring

/-- Summability of the kernel-bias series `(1 - K (l / k)) / (1 + l)^(α - 1)` for `α > 2`. -/
theorem IsLagWindowKernel.summable_sub_div_rpow {K : ℝ → ℝ} (hK : IsLagWindowKernel K)
    {α : ℝ} (hα : 2 < α) (k : ℝ) :
    Summable (fun l : ℕ ↦ (1 - K ((l : ℝ) / k)) / (1 + (l : ℝ)) ^ (α - 1)) := by
  have hp : Summable (fun l : ℕ ↦ (1 : ℝ) / ((l + 1 : ℕ) : ℝ) ^ (α - 1)) := by
    simpa [one_div] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < α - 1))
  refine Summable.of_nonneg_of_le
    (fun _ ↦ div_nonneg (sub_nonneg.mpr (hK.le_one _)) (by positivity)) (fun l ↦ ?_) hp
  rw [show (1 + (l : ℝ)) = ((l + 1 : ℕ) : ℝ) by push_cast; ring]
  exact div_le_div_of_nonneg_right (by linarith [hK.nonneg ((l : ℝ) / k)]) (by positivity)

/-- Kernel bias series bound: for any lag-window kernel `K` and `α > 2`, there exists `C > 0`
(depending only on `K` and `α`) such that for all `k ≥ 2`,
`∑' l : ℕ, (1 - K (l / k)) / (1 + l)^(α - 1) ≤ C * kernelBiasRate α k`. -/
theorem IsLagWindowKernel.sum_sub_div_rpow_le {K : ℝ → ℝ} (hK : IsLagWindowKernel K)
    {α : ℝ} (hα : 2 < α) :
    ∃ C > 0, ∀ k : ℝ, 2 ≤ k →
      ∑' l : ℕ, (1 - K ((l : ℝ) / k)) / (1 + (l : ℝ)) ^ (α - 1) ≤
        C * kernelBiasRate α k := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hK.contDiff.continuous_deriv le_rfl).continuousOn (s := Set.Icc (0 : ℝ) 1))
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, 1 - K x ≤ M * x := fun x hx ↦ by
    have hmvt : ‖K x - K 0‖ ≤ M * ‖x - 0‖ := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun y _ ↦ (hK.contDiff.differentiable one_ne_zero).differentiableAt)
      (fun y hy ↦ (hM₀ y hy).trans (le_max_left _ _)) (convex_Icc 0 1)
      (Set.left_mem_Icc.mpr zero_le_one) hx
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1, hK.at_zero,
      abs_of_nonpos (sub_nonpos.mpr (hK.le_one x)), neg_sub] at hmvt
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c₁ : ℝ := if α < 3 then 1 + 1 / (3 - α) else if α = 3 then 1 / Real.log 2 + 1
    else 1 + 1 / (α - 3)
  let C₁ : ℝ := M * c₁; let C₂ : ℝ := (2 ^ (α - 2) / (α - 2)) * max 1 (1 / Real.log 2)
  have hc₁_pos : 0 < c₁ := by
    dsimp only [c₁]; split_ifs with h1 h2
    · have : 0 < 3 - α := by linarith
      positivity
    · positivity
    · have : 0 < α - 3 := by
        have := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2); linarith
      positivity
  have hC₂_pos : 0 < C₂ := by
    have : 0 < α - 2 := by linarith
    positivity
  refine ⟨C₁ + C₂, add_pos (mul_pos hM_pos hc₁_pos) hC₂_pos, fun k hk ↦ ?_⟩
  have hk_pos : 0 < k := by linarith
  let L : ℕ := ⌊k / 2⌋₊
  have hL_le : (L : ℝ) ≤ k / 2 := Nat.floor_le (by positivity)
  have hL_gt : k / 2 < (L : ℝ) + 1 := Nat.lt_floor_add_one (k / 2)
  have hLk : ((L + 1 : ℕ) : ℝ) ≤ k := by simpa using (show (L : ℝ) + 1 ≤ k by linarith)
  have hsum_all := hK.summable_sub_div_rpow hα k
  rw [← hsum_all.sum_add_tsum_nat_add (L + 1)]
  have hpart1 : ∑ l ∈ Finset.range (L + 1),
      (1 - K ((l : ℝ) / k)) / (1 + (l : ℝ)) ^ (α - 1) ≤ C₁ * kernelBiasRate α k := by
    have hstep1 : ∑ l ∈ Finset.range (L + 1),
        (1 - K ((l : ℝ) / k)) / (1 + (l : ℝ)) ^ (α - 1) ≤
        (M / k) * ∑ l ∈ Finset.range (L + 1), (1 + (l : ℝ)) ^ (2 - α) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l hl ↦ ?_
      have hlL : (l : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hnum : 1 - K ((l : ℝ) / k) ≤ M * ((1 + (l : ℝ)) / k) :=
        (hlip _ ⟨div_nonneg (Nat.cast_nonneg l) hk_pos.le,
          (div_le_one hk_pos).mpr (by linarith)⟩).trans
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hk_pos.le) hM_pos.le)
      refine (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq ?_
      rw [show (M * ((1 + (l : ℝ)) / k)) / (1 + (l : ℝ)) ^ (α - 1) =
        (M / k) * ((1 + (l : ℝ)) ^ (1 : ℝ) / (1 + (l : ℝ)) ^ (α - 1)) by rw [Real.rpow_one]; ring,
        ← Real.rpow_sub (by positivity : (0 : ℝ) < 1 + (l : ℝ))]
      congr 2; ring
    have hstep2 : ∑ l ∈ Finset.range (L + 1), (1 + (l : ℝ)) ^ (2 - α) ≤
        1 + ∫ x in (1 : ℝ)..((L + 1 : ℕ) : ℝ), x ^ (2 - α) := by
      rw [Finset.sum_range_succ', Nat.cast_zero, add_zero, Real.one_rpow, add_comm]; gcongr
      rw [show ∑ l ∈ Finset.range L, (1 + ((l + 1 : ℕ) : ℝ)) ^ (2 - α) =
          ∑ l ∈ Finset.range L, ((1 + l + 1 : ℕ) : ℝ) ^ (2 - α) from
        Finset.sum_congr rfl fun _ _ ↦ by congr 1; push_cast; ring]
      simpa [Nat.add_comm] using rpow_partial_sum_le_integral (by linarith : 2 - α < 0) 1 L le_rfl
    calc ∑ l ∈ Finset.range (L + 1), (1 - K ((l : ℝ) / k)) / (1 + (l : ℝ)) ^ (α - 1)
        ≤ M * ((1 + ∫ x in (1 : ℝ)..((L + 1 : ℕ) : ℝ), x ^ (2 - α)) / k) :=
          (hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))).trans_eq (by ring)
      _ ≤ M * (c₁ * kernelBiasRate α k) :=
          mul_le_mul_of_nonneg_left (one_add_integral_rpow_div_le hα hk hLk) hM_pos.le
      _ = C₁ * kernelBiasRate α k := by dsimp only [C₁]; ring
  have hpart2 : ∑' l : ℕ, (1 - K (((l + (L + 1) : ℕ) : ℝ) / k)) /
      (1 + ((l + (L + 1) : ℕ) : ℝ)) ^ (α - 1) ≤ C₂ * kernelBiasRate α k := by
    have htail_partial : ∀ N : ℕ,
        ∑ l ∈ Finset.range N, (1 - K (((l + (L + 1) : ℕ) : ℝ) / k)) /
          (1 + ((l + (L + 1) : ℕ) : ℝ)) ^ (α - 1) ≤ ((L + 1 : ℕ) : ℝ) ^ (2 - α) / (α - 2) := by
      intro N
      have h1 : ∑ l ∈ Finset.range N, (1 - K (((l + (L + 1) : ℕ) : ℝ) / k)) /
          (1 + ((l + (L + 1) : ℕ) : ℝ)) ^ (α - 1) ≤
          ∑ l ∈ Finset.range N, ((L + 1 + l + 1 : ℕ) : ℝ) ^ (1 - α) :=
        Finset.sum_le_sum fun l _ ↦ by
          rw [show 1 + ((l + (L + 1) : ℕ) : ℝ) = ((L + 1 + l + 1 : ℕ) : ℝ) by push_cast; ring]
          have hnum : 1 - K (((l + (L + 1) : ℕ) : ℝ) / k) ≤ 1 := by
            linarith [hK.nonneg (((l + (L + 1) : ℕ) : ℝ) / k)]
          refine (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq ?_
          rw [one_div, ← Real.rpow_neg (by positivity)]; congr 1; ring
      have h0nmem : (0 : ℝ) ∉ Set.uIcc (((L + 1 : ℕ) : ℝ)) (((L + 1 + N : ℕ) : ℝ)) := by
        rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_add_right (L + 1) N)]
        intro h0; linarith [h0.1, (by positivity : (0 : ℝ) < ((L + 1 : ℕ) : ℝ))]
      have hint : ∫ x in ((L + 1 : ℕ) : ℝ)..((L + 1 + N : ℕ) : ℝ), x ^ (1 - α) =
          (((L + 1 : ℕ) : ℝ) ^ (2 - α) - ((L + 1 + N : ℕ) : ℝ) ^ (2 - α)) / (α - 2) := by
        rw [integral_rpow (Or.inr ⟨by linarith, h0nmem⟩), show (1 - α) + 1 = 2 - α by ring]
        field_simp [show α - 2 ≠ 0 by linarith, show 2 - α ≠ 0 by linarith]; ring
      refine h1.trans
        ((rpow_partial_sum_le_integral (by linarith) (L + 1) N (Nat.succ_pos L)).trans ?_)
      rw [hint]; have : 0 ≤ ((L + 1 + N : ℕ) : ℝ) ^ (2 - α) := by positivity
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have htsum_le :=
      ((summable_nat_add_iff (L + 1)).mpr hsum_all).tsum_le_of_sum_range_le htail_partial
    have hL1_rpow : ((L + 1 : ℕ) : ℝ) ^ (2 - α) ≤ 2 ^ (α - 2) * k ^ (2 - α) := by
      have hk2 : k / 2 ≤ ((L + 1 : ℕ) : ℝ) := by
        have : (L : ℝ) + 1 = ((L + 1 : ℕ) : ℝ) := by push_cast; ring
        linarith
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hk2 (by linarith)).trans_eq ?_
      rw [Real.div_rpow hk_pos.le (by norm_num), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show -(2 - α) = α - 2 by ring, mul_comm]
    have hrpow_rate : k ^ (2 - α) ≤ max 1 (1 / Real.log 2) * kernelBiasRate α k := by
      rcases lt_trichotomy α 3 with hlt | rfl | hgt
      · rw [kernelBiasRate_of_lt_three hlt]
        exact le_mul_of_one_le_left (Real.rpow_nonneg hk_pos.le _) (le_max_left _ _)
      · rw [kernelBiasRate_three, show (2 - (3 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
        have h1 : 1 ≤ (1 / Real.log 2) * Real.log k := by
          rw [one_div, inv_mul_eq_div, one_le_div hlog2]; exact Real.log_le_log (by norm_num) hk
        calc k⁻¹ = 1 / k := (one_div k).symm
          _ ≤ (1 / Real.log 2) * (Real.log k / k) := by
              rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h1 hk_pos.le
          _ ≤ max 1 (1 / Real.log 2) * (Real.log k / k) := mul_le_mul_of_nonneg_right
              (le_max_right _ _) (div_nonneg (Real.log_nonneg (by linarith)) hk_pos.le)
      · rw [kernelBiasRate_of_three_lt hgt]
        have hle1 : k ^ (2 - α) ≤ 1 / k := by
          rw [one_div, ← Real.rpow_neg_one k]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        exact hle1.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
    calc _ ≤ (2 ^ (α - 2) / (α - 2)) * k ^ (2 - α) :=
          (htsum_le.trans (div_le_div_of_nonneg_right hL1_rpow (by linarith))).trans_eq (by ring)
      _ ≤ C₂ * kernelBiasRate α k := by
          dsimp only [C₂]; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hrpow_rate (div_nonneg (by positivity) (by linarith))
  linarith

end LagWindowKernel

end Papers.arxiv_2110_14067
