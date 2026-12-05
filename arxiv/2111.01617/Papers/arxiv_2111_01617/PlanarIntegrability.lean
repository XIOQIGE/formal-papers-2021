module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Marquette, C. Quesne, "Algebraic
   construction of associated functions of nondiagonalizable models with anharmonic oscillator
   complex interaction", arXiv:2111.01617 (v3), https://arxiv.org/abs/2111.01617. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01617.PseudoHermiticity
public import TauCeti.MeasureTheory.Integral.PolarCoord

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Planar Integrability, Quartic Divergence, and Polar Pairing Definitions

This module establishes the analytic foundations of the scalar product in Section 3.1 of
I. Marquette and C. Quesne (`arXiv:2111.01617v3`):

1. Defines the iterated polar integral `polarIntegral`, the `ℂ`-bilinear product
   `polarBilinear`, and the antilinear `P₂T` pairing `polarPairing`.
2. Proves `polarIntegral_eq_integral`: `polarIntegral φ = ∫ z : ℂ, φ z` whenever `φ` is
   integrable on `ℂ`.
3. Proves planar `L¹(ℂ)` integrability for all polynomial-Gaussian states of the quadratic
   harmonic oscillator (`F(\bar z) = b \bar z²`) when `‖b‖ < a.re`.
4. Proves that for every polynomial `F` of degree `≥ 3` (including the quartic model
   `F(\bar z) = b \bar z² + (ω/2) \bar z⁴` with `ω ≠ 0`, as well as cubic and sextic models),
   `z ↦ Ψ₀(z)²` is not integrable on `ℂ`, justifying the iterated polar realization of
   `\int \Psi \Phi\, d\mathbf{x}`.

## Main declarations

- `Papers.arxiv_2111_01617.polarIntegral`, `Papers.arxiv_2111_01617.polarBilinear`,
  `Papers.arxiv_2111_01617.polarPairing`: iterated polar integral and bilinear/P₂T pairings.
- `Papers.arxiv_2111_01617.polarIntegral_eq_integral`: agreement with Lebesgue integration on
  `ℂ` for integrable functions.
- `Papers.arxiv_2111_01617.integrable_quad_monomial_psiZero_sq`: planar `L¹(ℂ)` integrability
  in the quadratic harmonic oscillator regime `‖b‖ < a.re`.
- `Papers.arxiv_2111_01617.not_integrable_psiZero_sq_of_three_le_natDegree`: failure of
  planar `L¹(ℂ)` integrability for `3 ≤ F.natDegree`.
- `Papers.arxiv_2111_01617.not_integrable_quartic_psiZero_sq`: specialization to the quartic
  potential `F(\bar z) = b \bar z² + (ω/2) \bar z⁴` with `ω ≠ 0`.

## Source correspondence

- `main.tex`, Section 3.1 (`\label{eq:sp}`, Eq. (19)) and Sections 4–6 (Eqs. (35), (47), (54)).

## Formalization Notes

- For anharmonic potentials `deg F ≥ 3` (`ω ≠ 0` in the quartic model), `Ψ₀²` grows
  super-exponentially along sectors where `Re(F(\bar z)) < 0`, so the formal `ℝ²` integral in
  `\label{eq:sp}` (Eq. (19)) and Eq. (23) diverges in `L¹(ℂ)` and is rigorously realized via the
  iterated polar integral `polarIntegral`.
-/

public section

namespace Papers.arxiv_2111_01617

open Complex Polynomial MeasureTheory
open scoped ComplexConjugate Topology Real ENNReal

/-! ### Iterated polar integral and pairings -/

/-- Iterated polar integral over `ℂ`:
`∫ r in (0, ∞), r * ∫ θ in (-π)..π, φ (r * exp (i * θ))`. -/
noncomputable def polarIntegral (φ : ℂ → ℂ) : ℂ :=
  ∫ r in Set.Ioi (0 : ℝ),
    (r : ℂ) * ∫ θ in (-Real.pi)..Real.pi, φ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))

lemma polarIntegral_def (φ : ℂ → ℂ) :
    polarIntegral φ = ∫ r in Set.Ioi (0 : ℝ),
      (r : ℂ) * ∫ θ in (-Real.pi)..Real.pi, φ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) :=
  by rfl

/-- `ℂ`-bilinear iterated polar pairing `∫ f(z) g(z) dz` in polar coordinates. -/
noncomputable def polarBilinear (f g : SmoothPlane) : ℂ :=
  polarIntegral (fun z ↦ f z * g z)

lemma polarBilinear_def (f g : SmoothPlane) :
    polarBilinear f g = polarIntegral (fun z ↦ f z * g z) := by rfl

/-- `P₂T` iterated polar inner product `⟪f | g⟫ = ∫ (P₂T f)(z) g(z) dz`. -/
noncomputable def polarPairing (f g : SmoothPlane) : ℂ :=
  polarIntegral (fun z ↦ p2TOp f z * g z)

lemma polarPairing_def (f g : SmoothPlane) :
    polarPairing f g = polarIntegral (fun z ↦ p2TOp f z * g z) := by rfl

/-- Symmetry of `polarBilinear`. -/
theorem polarBilinear_symm (f g : SmoothPlane) :
    polarBilinear f g = polarBilinear g f := by
  simp only [polarBilinear_def, mul_comm (f _) (g _)]

/-- When `p2TOp f = f`, `polarPairing f g` coincides with `polarBilinear f g`. -/
theorem polarPairing_eq_polarBilinear_of_p2TOp {f : SmoothPlane} (hf : p2TOp f = f)
    (g : SmoothPlane) :
    polarPairing f g = polarBilinear f g := by
  simp [polarPairing_def, polarBilinear_def, hf]

/-- On integrable functions, `polarIntegral φ` equals the planar Lebesgue integral `∫ z, φ z`. -/
theorem polarIntegral_eq_integral {φ : ℂ → ℂ} (hφ : Integrable φ volume) :
    polarIntegral φ = ∫ z : ℂ, φ z := by
  rw [hφ.integral_eq_integral_circleMap 0, polarIntegral_def]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  have hcircle : ∀ θ : ℝ,
      circleMap 0 r θ = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
    intro θ
    simp [circleMap, mul_comm Complex.I]
  simp_rw [Complex.real_smul, hcircle]

/-- When `f * g` is integrable on `ℂ`, `polarBilinear f g = ∫ z : ℂ, f z * g z`. -/
theorem polarBilinear_eq_integral {f g : SmoothPlane}
    (hfg : Integrable (fun z : ℂ ↦ f z * g z) volume) :
    polarBilinear f g = ∫ z : ℂ, f z * g z :=
  polarIntegral_eq_integral hfg

/-- When `p2TOp f * g` is integrable on `ℂ`, `polarPairing f g = ∫ z : ℂ, p2TOp f z * g z`. -/
theorem polarPairing_eq_integral {f g : SmoothPlane}
    (hfg : Integrable (fun z : ℂ ↦ p2TOp f z * g z) volume) :
    polarPairing f g = ∫ z : ℂ, p2TOp f z * g z :=
  polarIntegral_eq_integral hfg

/-! ### Planar `L¹(ℂ)` integrability in the quadratic harmonic oscillator regime -/

private lemma integrable_of_norm_le_rpow_cexp {φ : ℂ → ℂ} (hcont : Continuous φ) {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (n : ℕ)
    (hbound : ∀ z : ℂ, ‖φ z‖ ≤ C * ‖z‖ ^ n * Real.exp (-c * ‖z‖ ^ 2)) :
    Integrable φ volume := by
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hlint : ∫⁻ z : ℂ, ENNReal.ofReal ‖φ z‖ =
      ∫⁻ p in Complex.polarCoord.target,
        ENNReal.ofReal p.1 • ENNReal.ofReal ‖φ (Complex.polarCoord.symm p)‖ :=
    (Complex.lintegral_comp_polarCoord_symm (fun z ↦ ENNReal.ofReal ‖φ z‖)).symm
  rw [hlint]
  have hrad : IntegrableOn (fun r : ℝ ↦ C * r ^ (n : ℝ) * Real.exp (-c * r ^ 2) * r)
      (Set.Ioi 0) := by
    have hpow := integrableOn_rpow_mul_exp_neg_mul_sq hc (s := (n : ℝ) + 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hfun : (fun r : ℝ ↦ C * r ^ (n : ℝ) * Real.exp (-c * r ^ 2) * r) =ᵐ[
        volume.restrict (Set.Ioi 0)]
        fun r ↦ C * (r ^ ((n : ℝ) + 1) * Real.exp (-c * r ^ 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [Set.mem_Ioi] at hr
      rw [Real.rpow_add hr, Real.rpow_one]
      ring
    exact MeasureTheory.Integrable.congr (hpow.const_mul C) hfun.symm
  have hle : ∫⁻ p in Complex.polarCoord.target,
      ENNReal.ofReal p.1 • ENNReal.ofReal ‖φ (Complex.polarCoord.symm p)‖ ≤
      ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (C * p.1 ^ (n : ℝ) * Real.exp (-c * p.1 ^ 2) * p.1) := by
    rw [Complex.polarCoord_target]
    refine setLIntegral_mono_ae' (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    filter_upwards with p hp
    rcases hp with ⟨hr, _⟩
    rw [Set.mem_Ioi] at hr
    have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
    have h1 := hbound (Complex.polarCoord.symm p)
    rw [hnorm, ← Real.rpow_natCast p.1 n] at h1
    rw [smul_eq_mul, ← ENNReal.ofReal_mul hr.le]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith
  refine lt_of_le_of_lt hle ?_
  have hmeas : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (C * p.1 ^ (n : ℝ) * Real.exp (-c * p.1 ^ 2) * p.1)) := by
    fun_prop
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hmeas.aemeasurable]
  simp_rw [setLIntegral_const, Real.volume_Ioo]
  rw [MeasureTheory.lintegral_mul_const _ (by fun_prop)]
  refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt (setLIntegral_mono_ae' measurableSet_Ioi ?_) hrad.2
  filter_upwards with r hr
  rw [Set.mem_Ioi] at hr
  have hnn : 0 ≤ C * r ^ (n : ℝ) * Real.exp (-c * r ^ 2) * r := by positivity
  rw [Real.eNorm_of_nonneg hnn]

/-- For the quadratic harmonic oscillator `F(\bar z) = b \bar z²` with `‖b‖ < a.re`, every
monomial product `z^q \bar z^p Ψ₀(z)²` is planar Lebesgue integrable on `ℂ`. -/
theorem integrable_quad_monomial_psiZero_sq {a b : ℂ} (hab : ‖b‖ < a.re) (q p : ℕ) :
    Integrable (fun z : ℂ ↦
      z ^ q * conj z ^ p * (psiZero a (Polynomial.C b * Polynomial.X ^ 2) z) ^ 2) volume := by
  have hc : 0 < 2 * (a.re - ‖b‖) := by linarith
  have hcont : Continuous (fun z : ℂ ↦
      z ^ q * conj z ^ p * (psiZero a (Polynomial.C b * Polynomial.X ^ 2) z) ^ 2) := by
    have hψ := (psiZero a (Polynomial.C b * Polynomial.X ^ 2)).contDiff.continuous
    exact ((continuous_id.pow q).mul (conjCLE.continuous.pow p)).mul (hψ.pow 2)
  refine integrable_of_norm_le_rpow_cexp hcont (C := 1) (by norm_num) hc (q + p) fun z ↦ ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj, ← pow_add,
    norm_pow, psiZero_apply, Complex.norm_exp, ← Real.exp_nat_mul]
  simp only [Nat.cast_ofNat, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  have hzz : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hre : (2 : ℝ) * (-(a * (z * conj z)) - b * conj z ^ 2).re =
      -2 * a.re * ‖z‖ ^ 2 - 2 * (b * conj z ^ 2).re := by
    rw [hzz]
    simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hre_le : -2 * a.re * ‖z‖ ^ 2 - 2 * (b * conj z ^ 2).re ≤
      -(2 * (a.re - ‖b‖)) * ‖z‖ ^ 2 := by
    have hre_b : -(b * conj z ^ 2).re ≤ ‖b‖ * ‖z‖ ^ 2 := by
      calc -(b * conj z ^ 2).re ≤ ‖b * conj z ^ 2‖ :=
            (neg_le_abs _).trans (Complex.abs_re_le_norm _)
        _ = ‖b‖ * ‖z‖ ^ 2 := by rw [norm_mul, norm_pow, Complex.norm_conj]
    linarith
  calc ‖z‖ ^ (q + p) *
        Real.exp ((2 : ℝ) * (-(a * (z * conj z)) - b * conj z ^ 2).re)
      = ‖z‖ ^ (q + p) * Real.exp (-2 * a.re * ‖z‖ ^ 2 - 2 * (b * conj z ^ 2).re) := by
        rw [hre]
    _ ≤ ‖z‖ ^ (q + p) * Real.exp (-(2 * (a.re - ‖b‖)) * ‖z‖ ^ 2) := by
        gcongr
    _ = 1 * ‖z‖ ^ (q + p) * Real.exp (-(2 * (a.re - ‖b‖)) * ‖z‖ ^ 2) := by ring

/-! ### Non-integrability on `ℂ` for anharmonic potentials of degree `≥ 3` -/

private lemma poly_eval_upper_bound (G : Polynomial ℂ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, ‖G.eval z‖ ≤ M * (1 + ‖z‖ ^ G.natDegree) := by
  refine ⟨∑ k ∈ Finset.range (G.natDegree + 1), ‖G.coeff k‖,
    Finset.sum_nonneg fun k _ ↦ norm_nonneg _, fun z ↦ ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  calc ‖∑ k ∈ Finset.range (G.natDegree + 1), G.coeff k * z ^ k‖
      ≤ ∑ k ∈ Finset.range (G.natDegree + 1), ‖G.coeff k‖ * ‖z‖ ^ k := by
        refine (norm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_mul, norm_pow]
    _ ≤ ∑ k ∈ Finset.range (G.natDegree + 1), ‖G.coeff k‖ * (1 + ‖z‖ ^ G.natDegree) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_range, Nat.lt_succ_iff] at hk
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rcases le_total ‖z‖ 1 with hz | hz
        · have h1 : ‖z‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
          linarith [pow_nonneg (norm_nonneg z) G.natDegree]
        · have h2 : ‖z‖ ^ k ≤ ‖z‖ ^ G.natDegree := pow_le_pow_right₀ hz hk
          linarith
    _ = (∑ k ∈ Finset.range (G.natDegree + 1), ‖G.coeff k‖) * (1 + ‖z‖ ^ G.natDegree) := by
        rw [Finset.sum_mul]

/-- For every polynomial `F` with `3 ≤ F.natDegree`, the squared ground state `z ↦ Ψ₀(z)²`
is not planar Lebesgue integrable on `ℂ`. -/
theorem not_integrable_psiZero_sq_of_three_le_natDegree (a : ℂ) {F : Polynomial ℂ}
    (hdeg : 3 ≤ F.natDegree) :
    ¬ Integrable (fun z : ℂ ↦ (psiZero a F z) ^ 2) volume := by
  set d : ℕ := F.natDegree
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  set c : ℂ := F.coeff d
  have hc_ne : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
    intro hF0
    have : d = 0 := by simp [d, hF0]
    omega)
  have hc_norm : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  set u : ℂ := -(((‖c‖ : ℂ) / c))
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hc_norm, div_self hc_norm.ne']
  have hu_ne : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu_norm
    norm_num at hu_norm
  set θ₀ : ℝ := -Complex.arg u / (d : ℝ)
  have hθ₀_abs : |θ₀| ≤ Real.pi / 3 := by
    have harg : |Complex.arg u| ≤ Real.pi := Complex.abs_arg_le_pi u
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdeg
    calc |θ₀| = |Complex.arg u| / (d : ℝ) := by
          rw [abs_div, abs_neg, abs_of_pos hd_pos]
      _ ≤ Real.pi / 3 := div_le_div₀ Real.pi_pos.le harg (by norm_num) hd3
  have hexp_θ₀ : c * Complex.exp (-(d : ℂ) * Complex.I * (θ₀ : ℂ)) = -(‖c‖ : ℂ) := by
    have harg_exp : Complex.exp ((Complex.arg u : ℂ) * Complex.I) = u := by
      have h := Complex.norm_mul_exp_arg_mul_I u
      rw [hu_norm, Complex.ofReal_one, one_mul] at h
      exact h
    have hexp_eq : -(d : ℂ) * Complex.I * (θ₀ : ℂ) = (Complex.arg u : ℂ) * Complex.I := by
      simp only [θ₀, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_natCast]
      have hd_c : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hd_c]
    rw [hexp_eq, harg_exp]
    simp only [u]
    field_simp [hc_ne]
  let g : ℝ → ℝ := fun θ ↦ (c * Complex.exp (-(d : ℂ) * Complex.I * (θ : ℂ))).re
  have hg_cont : Continuous g :=
    Complex.continuous_re.comp
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)))
  have hg_θ₀ : g θ₀ = -‖c‖ := by
    dsimp only [g]
    rw [hexp_θ₀]
    simp
  have hnhds : ∀ᶠ θ in 𝓝 θ₀, g θ < -‖c‖ / 2 :=
    (hg_cont.continuousAt.tendsto).eventually (Iio_mem_nhds (by linarith))
  obtain ⟨δ₁, hδ₁, hsub⟩ := Metric.mem_nhds_iff.mp hnhds
  set δ : ℝ := min δ₁ (Real.pi / 6)
  have hδ_pos : 0 < δ := lt_min hδ₁ (by positivity)
  have hδ_le_δ₁ : δ ≤ δ₁ := min_le_left _ _
  have hδ_le_pi6 : δ ≤ Real.pi / 6 := min_le_right _ _
  have hIoo_sub : Set.Ioo (θ₀ - δ) (θ₀ + δ) ⊆ Set.Ioo (-Real.pi) Real.pi := by
    intro θ hθ
    have habs : |θ - θ₀| < δ := abs_sub_lt_iff.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    have hθ_abs : |θ| ≤ |θ - θ₀| + |θ₀| := by
      calc |θ| = |(θ - θ₀) + θ₀| := by ring_nf
        _ ≤ |θ - θ₀| + |θ₀| := abs_add_le _ _
    have hlt : |θ| < Real.pi := by linarith [Real.pi_pos]
    exact abs_lt.mp hlt
  have hθ_bound : ∀ θ ∈ Set.Ioo (θ₀ - δ) (θ₀ + δ), g θ ≤ -‖c‖ / 2 := by
    intro θ hθ
    have hmem : θ ∈ Metric.ball θ₀ δ₁ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    exact (hsub hmem).le
  let Ftail : Polynomial ℂ :=
    ∑ k ∈ Finset.range d, Polynomial.C (F.coeff k) * Polynomial.X ^ k
  have hF_split : F = Polynomial.C c * Polynomial.X ^ d + Ftail := by
    ext k
    have hsum : Ftail.coeff k =
        ∑ i ∈ Finset.range d, (Polynomial.C (F.coeff i) * Polynomial.X ^ i).coeff k := by
      simpa only [Polynomial.lcoeff_apply] using map_sum (Polynomial.lcoeff ℂ k)
        (fun i ↦ Polynomial.C (F.coeff i) * Polynomial.X ^ i) (Finset.range d)
    rw [Polynomial.coeff_add, hsum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rcases lt_trichotomy k d with hk | rfl | hk
    · have hk_mem : k ∈ Finset.range d := Finset.mem_range.mpr hk
      rw [Finset.sum_eq_single k (fun b _ hbk ↦ by simp [hbk.symm]) (fun h ↦ absurd hk_mem h)]
      simp [hk.ne]
    · have h0 : ∑ i ∈ Finset.range d, (if d = i then F.coeff i else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [Nat.ne_of_gt (Finset.mem_range.mp hi)]
      simp [h0, c]
    · have h0 : ∑ i ∈ Finset.range d, (if k = i then F.coeff i else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          simp [Nat.ne_of_gt (lt_trans (Finset.mem_range.mp hi) hk)]
      have hk0 : F.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hk
      have hkd : k ≠ d := hk.ne'
      simp [h0, hk0, hkd]
  have hFtail_deg : Ftail.natDegree ≤ d - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  obtain ⟨M, hM, hMbound⟩ := poly_eval_upper_bound Ftail
  set C : ℝ := 2 * (‖a‖ + M)
  have hC : 0 ≤ C := by positivity
  set R₀ : ℝ := max 1 ((4 * C + 2) / ‖c‖)
  have hR₀_ge1 : 1 ≤ R₀ := le_max_left _ _
  have hlower : ∀ r θ : ℝ, R₀ ≤ r → θ ∈ Set.Ioo (θ₀ - δ) (θ₀ + δ) →
      1 ≤ ‖psiZero a F ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2‖ := by
    intro r θ hr hθ
    have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (hR₀_ge1.trans hr)
    have hr1 : 1 ≤ r := hR₀_ge1.trans hr
    set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hconj_z : conj z = (r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) := by
      simp only [z, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, neg_mul]
    have hnorm_z : ‖z‖ = r := by
      simp [z, abs_of_pos hr_pos]
    have hnorm_conj : ‖conj z‖ = r := by rw [Complex.norm_conj, hnorm_z]
    have hzz : z * conj z = ((r ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_z]
    have hlead : (c * conj z ^ d).re = r ^ d * g θ := by
      have hpow : conj z ^ d = ((r ^ d : ℝ) : ℂ) *
          Complex.exp (-(d : ℂ) * Complex.I * (θ : ℂ)) := by
        rw [hconj_z, mul_pow, ← Complex.exp_nat_mul]
        push_cast
        ring_nf
      rw [hpow, show c * (((r ^ d : ℝ) : ℂ) * Complex.exp (-(d : ℂ) * Complex.I * (θ : ℂ))) =
          ((r ^ d : ℝ) : ℂ) * (c * Complex.exp (-(d : ℂ) * Complex.I * (θ : ℂ))) by ring,
        Complex.re_ofReal_mul]
    have hF_eval : F.eval (conj z) = c * conj z ^ d + Ftail.eval (conj z) := by
      rw [hF_split]
      simp
    have hre_nonneg : 0 ≤ (2 * (-(a * (z * conj z)) - F.eval (conj z))).re := by
      have hg_neg : -g θ ≥ ‖c‖ / 2 := by linarith [hθ_bound θ hθ]
      have h1 : (-2 * F.eval (conj z)).re = -2 * r ^ d * g θ - 2 * (Ftail.eval (conj z)).re := by
        rw [hF_eval, mul_add, Complex.add_re]
        have ha1 : (-2 * (c * conj z ^ d)).re = -2 * r ^ d * g θ := by
          rw [show (-2 : ℂ) * (c * conj z ^ d) = ((-2 : ℝ) : ℂ) * (c * conj z ^ d) by norm_num,
            Complex.re_ofReal_mul, hlead]
          ring
        have ha2 : (-2 * Ftail.eval (conj z)).re = -2 * (Ftail.eval (conj z)).re := by
          rw [show (-2 : ℂ) * Ftail.eval (conj z) = ((-2 : ℝ) : ℂ) * Ftail.eval (conj z) by
            norm_num, Complex.re_ofReal_mul]
        linarith
      have h2 : (-2 * (a * (z * conj z))).re = -2 * r ^ 2 * a.re := by
        rw [hzz, show (-2 : ℂ) * (a * ((r ^ 2 : ℝ) : ℂ)) = ((-2 * r ^ 2 : ℝ) : ℂ) * a by
          push_cast; ring, Complex.re_ofReal_mul]
      have ha_abs : a.re ≤ ‖a‖ := (le_abs_self _).trans (Complex.abs_re_le_norm a)
      have hFtail_re : (Ftail.eval (conj z)).re ≤ M * (1 + r ^ (d - 1)) := by
        have hM' := hMbound (conj z)
        rw [hnorm_conj] at hM'
        calc (Ftail.eval (conj z)).re ≤ ‖Ftail.eval (conj z)‖ :=
              (le_abs_self _).trans (Complex.abs_re_le_norm _)
          _ ≤ M * (1 + r ^ Ftail.natDegree) := hM'
          _ ≤ M * (1 + r ^ (d - 1)) := by
              gcongr
      have hr2_le : r ^ 2 ≤ r ^ (d - 1) := pow_le_pow_right₀ hr1 (by omega)
      have h1_le : 1 ≤ r ^ (d - 1) := one_le_pow₀ hr1
      have hrd_eq : r ^ d = r * r ^ (d - 1) := by
        conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
      have hC_step : ‖c‖ * r ^ d ≥ 2 * (2 * r ^ 2 * ‖a‖ + 2 * M * (1 + r ^ (d - 1))) := by
        have hsum : 2 * r ^ 2 * ‖a‖ + 2 * M * (1 + r ^ (d - 1)) ≤ 2 * C * r ^ (d - 1) := by
          have : 2 * r ^ 2 * ‖a‖ ≤ 2 * r ^ (d - 1) * ‖a‖ := by gcongr
          have : 2 * M * (1 + r ^ (d - 1)) ≤ 2 * M * (2 * r ^ (d - 1)) := by
            gcongr; linarith
          dsimp only [C]
          linarith [mul_nonneg (norm_nonneg a) (pow_nonneg hr_pos.le (d - 1))]
        have hcr : ‖c‖ * r ≥ 4 * C := by
          have : (4 * C + 2) / ‖c‖ ≤ r := (le_max_right _ _).trans hr
          have := (div_le_iff₀ hc_norm).mp this
          linarith
        have hpow_nonneg : 0 ≤ r ^ (d - 1) := pow_nonneg hr_pos.le _
        calc 2 * (2 * r ^ 2 * ‖a‖ + 2 * M * (1 + r ^ (d - 1)))
            ≤ 4 * C * r ^ (d - 1) := by linarith
          _ ≤ (‖c‖ * r) * r ^ (d - 1) := by gcongr
          _ = ‖c‖ * r ^ d := by (conv_rhs => rw [hrd_eq]); ring
      have hre_eq : (2 * (-(a * (z * conj z)) - F.eval (conj z))).re =
          (-2 * (a * (z * conj z))).re + (-2 * F.eval (conj z)).re := by
        rw [show 2 * (-(a * (z * conj z)) - F.eval (conj z)) =
          -2 * (a * (z * conj z)) + -2 * F.eval (conj z) by ring]
        simp
      have h_g_mul : ‖c‖ * r ^ d ≤ -2 * r ^ d * g θ := by
        have := mul_le_mul_of_nonneg_left hg_neg (by positivity : 0 ≤ 2 * r ^ d)
        linarith
      have hr2_a : 2 * r ^ 2 * a.re ≤ 2 * r ^ 2 * ‖a‖ :=
        mul_le_mul_of_nonneg_left ha_abs (by positivity)
      have hF2 : 2 * (Ftail.eval (conj z)).re ≤ 2 * M * (1 + r ^ (d - 1)) := by
        calc 2 * (Ftail.eval (conj z)).re ≤ 2 * (M * (1 + r ^ (d - 1))) := by linarith
          _ = 2 * M * (1 + r ^ (d - 1)) := by ring
      have hpos_rhs : 0 ≤ 2 * r ^ 2 * ‖a‖ + 2 * M * (1 + r ^ (d - 1)) := by positivity
      have hgoal_eq : -2 * r ^ 2 * a.re + (-2 * r ^ d * g θ - 2 * (Ftail.eval (conj z)).re) =
          (-2 * r ^ d * g θ) - (2 * r ^ 2 * a.re + 2 * (Ftail.eval (conj z)).re) := by ring
      rw [hre_eq, h2, h1, hgoal_eq]
      linarith
    rw [norm_pow, psiZero_apply, Complex.norm_exp, ← Real.exp_nat_mul]
    simp only [Nat.cast_ofNat]
    have hre2 : (2 : ℝ) * (-(a * (z * conj z)) - F.eval (conj z)).re =
        (2 * (-(a * (z * conj z)) - F.eval (conj z))).re := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
    rw [hre2]
    exact Real.one_le_exp hre_nonneg
  intro hint
  have hfin' : ∫⁻ z : ℂ, ENNReal.ofReal ‖(psiZero a F z) ^ 2‖ < ⊤ := by
    simpa [hasFiniteIntegral_iff_norm] using hint.2
  have hlint : ∫⁻ z : ℂ, ENNReal.ofReal ‖(psiZero a F z) ^ 2‖ =
      ∫⁻ p in Complex.polarCoord.target,
        ENNReal.ofReal p.1 • ENNReal.ofReal ‖(psiZero a F (Complex.polarCoord.symm p)) ^ 2‖ :=
    (Complex.lintegral_comp_polarCoord_symm
      (fun z ↦ ENNReal.ofReal ‖(psiZero a F z) ^ 2‖)).symm
  rw [hlint] at hfin'
  set S : Set (ℝ × ℝ) := Set.Ioi R₀ ×ˢ Set.Ioo (θ₀ - δ) (θ₀ + δ)
  have hS_sub : S ⊆ Complex.polarCoord.target := by
    rw [Complex.polarCoord_target]
    exact Set.prod_mono (fun r hr ↦ lt_of_lt_of_le (by positivity) hr.le) hIoo_sub
  have hS_ge : ∫⁻ _ in S, (1 : ℝ≥0∞) ≤
      ∫⁻ p in Complex.polarCoord.target,
        ENNReal.ofReal p.1 • ENNReal.ofReal ‖(psiZero a F (Complex.polarCoord.symm p)) ^ 2‖ := by
    refine le_trans ?_ (lintegral_mono_set hS_sub)
    refine setLIntegral_mono_ae' (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    filter_upwards with p hp
    rcases hp with ⟨hr, hθ⟩
    rw [Set.mem_Ioi] at hr
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p.1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hR₀_ge1.trans hr.le)
    have hsymm : Complex.polarCoord.symm p =
        (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)) := by
      rw [Complex.polarCoord_symm_apply]
      simp [Complex.exp_mul_I, mul_comm Complex.I]
    have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ‖(psiZero a F (Complex.polarCoord.symm p)) ^ 2‖ := by
      rw [← ENNReal.ofReal_one, hsymm]
      exact ENNReal.ofReal_le_ofReal (hlower p.1 p.2 hr.le hθ)
    simpa [smul_eq_mul] using mul_le_mul' h1 h2
  have hS_top : ∫⁻ _ in S, (1 : ℝ≥0∞) = ⊤ := by
    rw [setLIntegral_one, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioi,
      Real.volume_Ioo, ENNReal.top_mul]
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith
  rw [hS_top] at hS_ge
  exact not_lt_of_ge hS_ge hfin'

/-- For the quartic anharmonic oscillator `F(\bar z) = b \bar z² + (ω/2) \bar z⁴` with
`ω ≠ 0`, `z ↦ Ψ₀(z)²` is not planar Lebesgue integrable on `ℂ`. -/
theorem not_integrable_quartic_psiZero_sq (a b : ℂ) {ω : ℂ} (hω : ω ≠ 0) :
    ¬ Integrable (fun z : ℂ ↦
      (psiZero a (Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C (ω / 2) * Polynomial.X ^ 4)
        z) ^ 2) volume := by
  refine not_integrable_psiZero_sq_of_three_le_natDegree a ?_
  set F := Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C (ω / 2) * Polynomial.X ^ 4
  have hcoeff4 : F.coeff 4 = ω / 2 := by
    simp [F, Polynomial.coeff_C_mul]
  have hne4 : F.coeff 4 ≠ 0 := by
    rw [hcoeff4]
    exact div_ne_zero hω (by norm_num)
  exact (Polynomial.le_natDegree_of_ne_zero hne4).trans' (by omega)

end Papers.arxiv_2111_01617
