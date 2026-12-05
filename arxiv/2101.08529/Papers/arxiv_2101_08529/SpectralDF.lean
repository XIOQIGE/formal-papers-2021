module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Gatto, "Information theoretic
   results for stationary time series and the Gaussian-generalized von Mises time series",
   arXiv:2101.08529, https://arxiv.org/abs/2101.08529. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2101_08529.Defs

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2101_08529.Estimation

/-!
# `GvM_k` Spectral Distribution Function and Fourier Series

Formalization of Section 3.3 of Riccardo Gatto, *Information theoretic results for stationary time
series and the Gaussian-generalized von Mises time series* (`arXiv:2101.08529`,
`arxiv.tex:1299-1347`), using standard Lean axioms:

- Absolute summability of the `GvM_k` autocovariance sequence via two integrations by parts on
  `AddCircle (2 * π)`.
- Complex and real Fourier series of the `GvM_k` spectral density `f_σ^{(k)}`, including a
  counterexample and repair for the printed constant `1` vs `σ²` in the intermediate real-form
  display (`arxiv.tex:1311`).
- Uniform convergence of the term-by-term integrated Fourier series for `F_σ^{(k)}(θ) = ∫_{-π}^θ`
  (repaired with the lower-endpoint `-π` contribution) and for `∫_0^θ f_σ^{(k)}(α) dα`, together
  with a counterexample to the paper's printed `F_σ^{(k)}` series (`arxiv.tex:1325-1340`).
-/

public section

namespace Papers.arxiv_2101_08529

open MeasureTheory Real Set Filter Topology
open scoped BigOperators ComplexConjugate Matrix

private theorem hasSum_int_to_nat_even' {f : ℤ → ℝ} {s : ℝ}
    (hf : HasSum f s) (heven : ∀ n : ℤ, f (-n) = f n) :
    HasSum (fun j : ℕ => if j = 0 then f 0 else 2 * f j) s := by
  have h1 : Summable (fun n : ℕ => f ((n : ℤ) + 1)) :=
    hf.summable.comp_injective fun a b h => by omega
  have h2 : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) :=
    hf.summable.comp_injective fun a b h => by omega
  have htsum := tsum_of_add_one_of_neg_add_one h1 h2
  have hneg : (∑' n : ℕ, f (-((n : ℤ) + 1))) = ∑' n : ℕ, f ((n : ℤ) + 1) := by
    congr 1 with n
    exact heven ((n : ℤ) + 1)
  have hs : s = f 0 + 2 * ∑' n : ℕ, f ((n : ℤ) + 1) := by
    rw [← hf.tsum_eq, htsum, hneg]
    ring
  rw [hs, ← hasSum_nat_add_iff' 1]
  simpa using h1.hasSum.mul_left 2

private theorem hasDerivAt_gvmExponent_sum {k : ℕ} (μ κ : Fin k → ℝ) (θ : ℝ) :
    HasDerivAt
      (fun x : ℝ => ∑ j : Fin k, κ j * Real.cos (((j.1 : ℝ) + 1) * (x - μ j)))
      (∑ j : Fin k, -(κ j * ((j.1 : ℝ) + 1) * Real.sin (((j.1 : ℝ) + 1) * (θ - μ j)))) θ := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      HasDerivAt (fun x : ℝ => κ j * Real.cos (((j.1 : ℝ) + 1) * (x - μ j)))
        (-(κ j * ((j.1 : ℝ) + 1) * Real.sin (((j.1 : ℝ) + 1) * (θ - μ j)))) θ := by
    intro j _
    have h1 : HasDerivAt (fun x : ℝ => ((j.1 : ℝ) + 1) * (x - μ j)) ((j.1 : ℝ) + 1) θ := by
      simpa using ((hasDerivAt_id θ).sub_const (μ j)).const_mul ((j.1 : ℝ) + 1)
    have h2 : HasDerivAt (fun x : ℝ => Real.cos (((j.1 : ℝ) + 1) * (x - μ j)))
        (-Real.sin (((j.1 : ℝ) + 1) * (θ - μ j)) * ((j.1 : ℝ) + 1)) θ :=
      (Real.hasDerivAt_cos _).comp θ h1
    exact (h2.const_mul (κ j)).congr_deriv (by ring)
  exact HasDerivAt.fun_sum hterm

private theorem hasDerivAt_gvmExponent_sum_deriv {k : ℕ} (μ κ : Fin k → ℝ) (θ : ℝ) :
    HasDerivAt
      (fun x : ℝ => ∑ j : Fin k, -(κ j * ((j.1 : ℝ) + 1) *
        Real.sin (((j.1 : ℝ) + 1) * (x - μ j))))
      (∑ j : Fin k, -(κ j * ((j.1 : ℝ) + 1) ^ 2 *
        Real.cos (((j.1 : ℝ) + 1) * (θ - μ j)))) θ := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      HasDerivAt (fun x : ℝ => -(κ j * ((j.1 : ℝ) + 1) *
        Real.sin (((j.1 : ℝ) + 1) * (x - μ j))))
        (-(κ j * ((j.1 : ℝ) + 1) ^ 2 * Real.cos (((j.1 : ℝ) + 1) * (θ - μ j)))) θ := by
    intro j _
    have h1 : HasDerivAt (fun x : ℝ => ((j.1 : ℝ) + 1) * (x - μ j)) ((j.1 : ℝ) + 1) θ := by
      simpa using ((hasDerivAt_id θ).sub_const (μ j)).const_mul ((j.1 : ℝ) + 1)
    have h2 : HasDerivAt (fun x : ℝ => Real.sin (((j.1 : ℝ) + 1) * (x - μ j)))
        (Real.cos (((j.1 : ℝ) + 1) * (θ - μ j)) * ((j.1 : ℝ) + 1)) θ :=
      (Real.hasDerivAt_sin _).comp θ h1
    exact ((h2.const_mul (κ j * ((j.1 : ℝ) + 1))).neg).congr_deriv (by ring)
  exact HasDerivAt.fun_sum hterm

/-- Absolute summability of the a.c.v.f. sequence of a `GvM_k` spectral density
(`arxiv.tex:1307-1320`), proved via two integrations by parts on `AddCircle (2 * π)`. -/
theorem summable_norm_acvfOfSpectral_gvm (σ : ℝ) {k : ℕ} (μ κ : Fin k → ℝ) :
    Summable (fun r : ℤ => ‖acvfOfSpectral (gvmSpectralDensity σ μ κ) r‖) := by
  let g : ℝ → ℝ := fun θ => ∑ j : Fin k, κ j * Real.cos (((j.1 : ℝ) + 1) * (θ - μ j))
  let g' : ℝ → ℝ := fun θ =>
    ∑ j : Fin k, -(κ j * ((j.1 : ℝ) + 1) * Real.sin (((j.1 : ℝ) + 1) * (θ - μ j)))
  let g'' : ℝ → ℝ := fun θ =>
    ∑ j : Fin k, -(κ j * ((j.1 : ℝ) + 1) ^ 2 * Real.cos (((j.1 : ℝ) + 1) * (θ - μ j)))
  let C : ℝ := σ ^ 2 * (2 * π * gvmGUnif 0 (gvmDelta μ) κ)⁻¹
  let f : ℝ → ℂ := fun θ => (gvmSpectralDensity σ μ κ θ : ℂ)
  let f' : ℝ → ℂ := fun θ => (C * Real.exp (g θ) * g' θ : ℝ)
  let f'' : ℝ → ℂ := fun θ => (C * Real.exp (g θ) * (g'' θ + (g' θ) ^ 2) : ℝ)
  have hf_eq : ∀ θ, f θ = ((C * Real.exp (g θ) : ℝ) : ℂ) := fun θ => by
    simp only [f, C, g, gvmSpectralDensity_def, gvmCircularDensity_def, mul_assoc]
  have hf_deriv : ∀ θ, HasDerivAt f (f' θ) θ := fun θ => by
    have h1 : HasDerivAt (fun x => C * Real.exp (g x)) (C * Real.exp (g θ) * g' θ) θ := by
      have hg := hasDerivAt_gvmExponent_sum μ κ θ
      exact ((hg.exp).const_mul C).congr_deriv (by ring)
    have hc : HasDerivAt (fun x => ((C * Real.exp (g x) : ℝ) : ℂ)) (f' θ) θ :=
      h1.ofReal_comp
    have hf_fun : f = fun x => ((C * Real.exp (g x) : ℝ) : ℂ) := funext hf_eq
    rw [hf_fun]
    exact hc
  have hf'_deriv : ∀ θ, HasDerivAt f' (f'' θ) θ := fun θ => by
    have h1 : HasDerivAt (fun x => C * Real.exp (g x) * g' x)
        (C * Real.exp (g θ) * (g'' θ + (g' θ) ^ 2)) θ := by
      have hg := hasDerivAt_gvmExponent_sum μ κ θ
      have hg' := hasDerivAt_gvmExponent_sum_deriv μ κ θ
      have hexp := (hg.exp).const_mul C
      exact (hexp.mul hg').congr_deriv (by ring)
    exact h1.ofReal_comp
  have hf_per : f π = f (-π) := by
    have h := periodic_gvmCircularDensity μ κ (-π)
    have hπ : -π + 2 * π = π := by ring
    rw [hπ] at h
    simp [f, gvmSpectralDensity_def, h]
  have hf'_per : f' π = f' (-π) := by
    have hg_per : g π = g (-π) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      have harg : ((j.1 : ℝ) + 1) * (π - μ j) =
          ((j.1 : ℝ) + 1) * (-π - μ j) + ((j.1 + 1 : ℕ) : ℝ) * (2 * π) := by push_cast; ring
      rw [harg, Real.cos_add_nat_mul_two_pi]
    have hg'_per : g' π = g' (-π) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 2
      have harg : ((j.1 : ℝ) + 1) * (π - μ j) =
          ((j.1 : ℝ) + 1) * (-π - μ j) + ((j.1 + 1 : ℕ) : ℝ) * (2 * π) := by push_cast; ring
      rw [harg, Real.sin_add_nat_mul_two_pi]
    simp [f', hg_per, hg'_per]
  have hab : (-π : ℝ) < π := by linarith [pi_pos]
  have hf'_cont : Continuous f' := by
    have h1 : Continuous g := by dsimp only [g]; fun_prop
    have h2 : Continuous g' := by dsimp only [g']; fun_prop
    dsimp only [f']
    fun_prop
  have hf''_cont : Continuous f'' := by
    have h1 : Continuous g := by dsimp only [g]; fun_prop
    have h2 : Continuous g' := by dsimp only [g']; fun_prop
    have h3 : Continuous g'' := by dsimp only [g'']; fun_prop
    dsimp only [f'']
    fun_prop
  have hpi_sub : π - (-π) = 2 * π := by ring
  have hpi_subC : (π : ℂ) - (-π : ℂ) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
  have hbound_f'' : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℤ, ‖fourierCoeffOn hab f'' n‖ ≤ M := by
    refine ⟨(2 * π)⁻¹ * ∫ θ in -π..π, ‖f'' θ‖,
      mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (le_of_lt hab) fun _ _ =>
        norm_nonneg _), fun n => ?_⟩
    rw [fourierCoeffOn_eq_integral, hpi_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π)), one_div]
    gcongr
    calc
      ‖∫ x in -π..π, fourier (-n) (x : AddCircle (2 * π)) • f'' x‖
          ≤ ∫ x in -π..π, ‖fourier (-n) (x : AddCircle (2 * π)) • f'' x‖ :=
        intervalIntegral.norm_integral_le_integral_norm (le_of_lt hab)
      _ = ∫ x in -π..π, ‖f'' x‖ := by
        refine intervalIntegral.integral_congr fun x _ => ?_
        rw [norm_smul, fourier_coe_apply]
        have harg : 2 * ↑π * Complex.I * ↑(-n) * ↑x / ↑(2 * π) =
            (((-n : ℤ) * x : ℝ) : ℂ) * Complex.I := by
          have h2pi : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
          push_cast; field_simp [h2pi]
        rw [harg, Complex.norm_exp_ofReal_mul_I, one_mul]
  obtain ⟨M, hM_nonneg, hM⟩ := hbound_f''
  have hIBP : ∀ n : ℤ, n ≠ 0 →
      ‖acvfOfSpectral (gvmSpectralDensity σ μ κ) n‖ ≤ (2 * π * M) / ((n : ℝ) ^ 2) := by
    intro n hn
    have hcoeff : acvfOfSpectral (gvmSpectralDensity σ μ κ) n =
        (2 * π : ℂ) * fourierCoeffOn hab f (-n) := by
      rw [acvfOfSpectral_def, fourierCoeffOn_eq_integral, hpi_sub, one_div, Complex.real_smul]
      have h2pi : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
      push_cast
      rw [← mul_assoc, mul_inv_cancel₀ h2pi, one_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      change _ = fourier (- -n) (x : AddCircle (2 * π)) * f x
      rw [neg_neg, fourier_coe_apply]
      congr 2
      push_cast
      field_simp [h2pi]
    have h1 := fourierCoeffOn_of_hasDerivAt hab (neg_ne_zero.2 hn)
      (fun x _ => hf_deriv x) (hf'_cont.intervalIntegrable _ _)
    have h2 := fourierCoeffOn_of_hasDerivAt hab (neg_ne_zero.2 hn)
      (fun x _ => hf'_deriv x) (hf''_cont.intervalIntegrable _ _)
    rw [hf_per, sub_self, mul_zero, zero_sub, Complex.ofReal_neg, hpi_subC] at h1
    rw [hf'_per, sub_self, mul_zero, zero_sub, Complex.ofReal_neg, hpi_subC] at h2
    rw [hcoeff, h1, h2]
    have hnorm_fac : ‖(1 : ℂ) / (-2 * ↑π * Complex.I * ↑(-n)) * -↑(2 * π)‖ =
        (|(n : ℝ)|)⁻¹ := by
      have hsimp : (1 : ℂ) / (-2 * ↑π * Complex.I * ↑(-n)) * -↑(2 * π) =
          -(Complex.I * (n : ℂ))⁻¹ := by
        have h2pi : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
        have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        push_cast
        field_simp [h2pi, hnC, hI]
      rw [hsimp, norm_neg, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
    have hnorm_eq :
        ‖(2 * (π : ℂ)) * (1 / (-2 * ↑π * Complex.I * ↑(-n)) *
          -(↑(2 * π) * (1 / (-2 * ↑π * Complex.I * ↑(-n)) *
            -(↑(2 * π) * fourierCoeffOn hab f'' (-n)))))‖ =
          (2 * π) * (|(n : ℝ)|)⁻¹ * (|(n : ℝ)|)⁻¹ * ‖fourierCoeffOn hab f'' (-n)‖ := by
      have hrew : (2 * (π : ℂ)) * (1 / (-2 * ↑π * Complex.I * ↑(-n)) *
          -(↑(2 * π) * (1 / (-2 * ↑π * Complex.I * ↑(-n)) *
            -(↑(2 * π) * fourierCoeffOn hab f'' (-n))))) =
          (2 * (π : ℂ)) * (1 / (-2 * ↑π * Complex.I * ↑(-n)) * -↑(2 * π)) *
            (1 / (-2 * ↑π * Complex.I * ↑(-n)) * -↑(2 * π)) *
            fourierCoeffOn hab f'' (-n) := by ring
      rw [hrew, norm_mul, norm_mul, norm_mul, hnorm_fac]
      congr 3
      rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [hnorm_eq]
    calc
      2 * π * |(n : ℝ)|⁻¹ * |(n : ℝ)|⁻¹ * ‖fourierCoeffOn hab f'' (-n)‖
          ≤ 2 * π * |(n : ℝ)|⁻¹ * |(n : ℝ)|⁻¹ * M := by
        gcongr
        exact hM (-n)
      _ = (2 * π * M) / ((n : ℝ) ^ 2) := by
        rw [mul_assoc (2 * π), ← sq, inv_pow, sq_abs]
        ring
  have hsum_inv_sq : Summable (fun n : ℤ => (2 * π * M) / ((n : ℝ) ^ 2)) := by
    have hnat : Summable (fun n : ℕ => (2 * π * M) / ((n : ℝ) ^ 2)) := by
      have hp : Summable (fun n : ℕ => 1 / ((n : ℝ) ^ (2 : ℕ))) :=
        Real.summable_one_div_nat_pow.2 (by norm_num)
      simpa [div_eq_mul_inv] using hp.mul_left (2 * π * M)
    refine Summable.of_nat_of_neg hnat ?_
    simpa using hnat
  have hdom : Summable (fun n : ℤ => if n = 0 then
      ‖acvfOfSpectral (gvmSpectralDensity σ μ κ) 0‖ else (2 * π * M) / ((n : ℝ) ^ 2)) := by
    have hfin : (fun n : ℤ => if n = 0 then
        ‖acvfOfSpectral (gvmSpectralDensity σ μ κ) 0‖ else (2 * π * M) / ((n : ℝ) ^ 2)) =ᶠ[cofinite]
        fun n : ℤ => (2 * π * M) / ((n : ℝ) ^ 2) := by
      rw [Filter.EventuallyEq, Filter.eventually_cofinite]
      refine (Set.finite_singleton (0 : ℤ)).subset fun n hn => ?_
      by_contra hne
      simp only [Set.mem_singleton_iff] at hne
      exact hn (by simp [hne])
    exact (summable_congr_cofinite hfin).2 hsum_inv_sq
  refine hdom.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    exact hIBP n hn

/-- Summability of the a.c.v.f. sequence of a `GvM_k` spectral density. -/
theorem summable_acvfOfSpectral_gvm (σ : ℝ) {k : ℕ} (μ κ : Fin k → ℝ) :
    Summable (fun r : ℤ => acvfOfSpectral (gvmSpectralDensity σ μ κ) r) :=
  (summable_norm_acvfOfSpectral_gvm σ μ κ).of_norm

/-- Complex Fourier series of `f_σ^{(k)}` (`arxiv.tex:1310`): for every `θ : ℝ`,
`f_σ^{(k)}(θ) = (2π)⁻¹ ∑_{r=-∞}^∞ ψ^{(k)}(r) e^{-i r θ}`. -/
theorem hasSum_gvmSpectralDensity_fourier (σ : ℝ) {k : ℕ} (μ κ : Fin k → ℝ) (θ : ℝ) :
    HasSum
      (fun r : ℤ =>
        (2 * π : ℂ)⁻¹ * acvfOfSpectral (gvmSpectralDensity σ μ κ) r *
          Complex.exp (-((r : ℂ) * (θ : ℂ) * Complex.I)))
      (gvmSpectralDensity σ μ κ θ : ℂ) := by
  have hT : Fact (0 < 2 * π) := ⟨by positivity⟩
  have hper : Function.Periodic (fun x : ℝ => (gvmSpectralDensity σ μ κ x : ℂ)) (2 * π) :=
    fun x => by
      simp only [gvmSpectralDensity_def]
      rw [periodic_gvmCircularDensity μ κ x]
  have hcont_lift : Continuous (hper.lift : AddCircle (2 * π) → ℂ) := by
    rw [continuous_coinduced_dom]
    change Continuous (fun x : ℝ => hper.lift (x : AddCircle (2 * π)))
    have : (fun x : ℝ => hper.lift (x : AddCircle (2 * π))) =
        fun x : ℝ => (gvmSpectralDensity σ μ κ x : ℂ) := funext fun x => hper.lift_coe x
    rw [this]
    have hcont : Continuous (gvmSpectralDensity σ μ κ) := by
      have : gvmSpectralDensity σ μ κ = fun x => σ ^ 2 * gvmCircularDensity μ κ x :=
        funext fun x => gvmSpectralDensity_def σ μ κ x
      rw [this]
      exact continuous_const.mul (continuous_gvmCircularDensity μ κ)
    exact Complex.continuous_ofReal.comp hcont
  let F : C(AddCircle (2 * π), ℂ) := ⟨hper.lift, hcont_lift⟩
  have hcoeff : ∀ n : ℤ,
      fourierCoeff F n = (2 * π : ℂ)⁻¹ * acvfOfSpectral (gvmSpectralDensity σ μ κ) (-n) := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral F n (-π), acvfOfSpectral_def]
    have hπ : -π + 2 * π = π := by ring
    rw [hπ, one_div, Complex.real_smul]
    push_cast
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    change fourier (-n) (x : AddCircle (2 * π)) * hper.lift (x : AddCircle (2 * π)) = _
    rw [hper.lift_coe, fourier_coe_apply]
    congr 2
    have h2pi : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
    push_cast
    field_simp [h2pi]
  have hsum_coeff : Summable (fourierCoeff F) := by
    change Summable (fun n : ℤ => fourierCoeff F n)
    simp_rw [hcoeff]
    exact ((summable_acvfOfSpectral_gvm σ μ κ).comp_injective neg_injective).mul_left _
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum_coeff (θ : AddCircle (2 * π))
  have hval : F (θ : AddCircle (2 * π)) = (gvmSpectralDensity σ μ κ θ : ℂ) := hper.lift_coe θ
  rw [hval] at hpt
  have hneg := (Equiv.neg ℤ).hasSum_iff.2 hpt
  refine hneg.congr_fun fun r => ?_
  change (2 * π : ℂ)⁻¹ * acvfOfSpectral (gvmSpectralDensity σ μ κ) r *
      Complex.exp (-((r : ℂ) * (θ : ℂ) * Complex.I)) =
    fourierCoeff F (-r) * fourier (-r) (θ : AddCircle (2 * π))
  rw [hcoeff (-r), neg_neg, fourier_coe_apply]
  congr 1
  congr 1
  have h2pi : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  push_cast
  field_simp [h2pi]

/-- Algebraic link between the rotated vector form and shifted cosine/sine form
(`arxiv.tex:1314-1317`). -/
theorem dotProduct_rotMatrix_eq (r θ μ₀ A B : ℝ) :
    ![Real.cos (r * θ), Real.sin (r * θ)] ⬝ᵥ (rotMatrix (r * μ₀)).mulVec ![A, B] =
      A * Real.cos (r * (θ - μ₀)) + B * Real.sin (r * (θ - μ₀)) := by
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    rotMatrix_mulVec_0, rotMatrix_mulVec_1, mul_sub, Real.cos_sub, Real.sin_sub]
  ring

/-- Repaired real-part a.c.v.f. Fourier series of `f_σ^{(k)}` (`arxiv.tex:1311`, with leading
constant `σ²` rather than `1`):
`∑_{r=1}^∞ π⁻¹ (Re ψ^{(k)}(r) cos(r θ) + Im ψ^{(k)}(r) sin(r θ)) = f_σ^{(k)}(θ) - σ² / (2π)`. -/
theorem hasSum_gvmSpectralDensity_acvf (σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (μ κ : Fin k → ℝ) (θ : ℝ) :
    HasSum
      (fun r : ℕ =>
        π⁻¹ *
          ((acvfOfSpectral (gvmSpectralDensity σ μ κ) (r + 1 : ℕ)).re *
              Real.cos (((r + 1 : ℕ) : ℝ) * θ) +
            (acvfOfSpectral (gvmSpectralDensity σ μ κ) (r + 1 : ℕ)).im *
              Real.sin (((r + 1 : ℕ) : ℝ) * θ)))
      (gvmSpectralDensity σ μ κ θ - σ ^ 2 / (2 * π)) := by
  have h1 := hasSum_gvmSpectralDensity_fourier 1 μ κ θ
  have hre := Complex.reCLM.hasSum h1
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
  have hcirc : IsCircularDensity (gvmCircularDensity μ κ) :=
    isCircularDensity_gvmCircularDensity hk μ κ
  have hspec1 : gvmSpectralDensity 1 μ κ = gvmCircularDensity μ κ :=
    funext fun x => by simp [gvmSpectralDensity_def]
  have heven : ∀ r : ℤ,
      ((2 * (π : ℂ))⁻¹ * acvfOfSpectral (gvmSpectralDensity 1 μ κ) (-r) *
        Complex.exp (-(((-r : ℤ) : ℂ) * (θ : ℂ) * Complex.I))).re =
      ((2 * (π : ℂ))⁻¹ * acvfOfSpectral (gvmSpectralDensity 1 μ κ) r *
        Complex.exp (-((r : ℂ) * (θ : ℂ) * Complex.I))).re := by
    intro r
    rw [hspec1, acvfOfSpectral_neg hcirc]
    have hconj : (2 * (π : ℂ))⁻¹ * conj (acvfOfSpectral (gvmCircularDensity μ κ) r) *
        Complex.exp (-(((-r : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) =
        conj ((2 * (π : ℂ))⁻¹ * acvfOfSpectral (gvmCircularDensity μ κ) r *
          Complex.exp (-((r : ℂ) * (θ : ℂ) * Complex.I))) := by
      rw [map_mul, map_mul, ← Complex.exp_conj]
      have hc1 : conj ((2 * (π : ℂ))⁻¹) = (2 * (π : ℂ))⁻¹ := by
        simp [map_inv₀, map_mul, map_ofNat]
      have hc2 : conj (-((r : ℂ) * (θ : ℂ) * Complex.I)) =
          -(((-r : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
        simp [map_neg, map_mul]
      rw [hc1, hc2]
    rw [hconj, Complex.conj_re]
  have hnat := hasSum_int_to_nat_even' hre heven
  have h0 : ((2 * (π : ℂ))⁻¹ * acvfOfSpectral (gvmSpectralDensity 1 μ κ) 0 *
      Complex.exp (-(((0 : ℤ) : ℂ) * (θ : ℂ) * Complex.I))).re = (2 * π)⁻¹ := by
    rw [hspec1, acvfOfSpectral_zero hcirc]
    simp [Complex.inv_re]
  have hshift := (hasSum_nat_add_iff' 1).2 hnat
  simp only [Finset.sum_range_one, ↓reduceIte, h0] at hshift
  have hstep1 : HasSum
      (fun r : ℕ =>
        π⁻¹ *
          ((acvfOfSpectral (gvmCircularDensity μ κ) (r + 1 : ℕ)).re *
              Real.cos (((r + 1 : ℕ) : ℝ) * θ) +
            (acvfOfSpectral (gvmCircularDensity μ κ) (r + 1 : ℕ)).im *
              Real.sin (((r + 1 : ℕ) : ℝ) * θ)))
      (gvmCircularDensity μ κ θ - (2 * π)⁻¹) := by
    rw [hspec1] at hshift
    refine hshift.congr_fun fun r => ?_
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have harg : -((((r + 1 : ℕ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
        ((-(((r + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hexp_re : ((2 * (π : ℂ))⁻¹ * acvfOfSpectral (gvmCircularDensity μ κ) (r + 1 : ℕ) *
        Complex.exp (-((((r + 1 : ℕ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I))).re =
        (2 * π)⁻¹ * ((acvfOfSpectral (gvmCircularDensity μ κ) (r + 1 : ℕ)).re *
            Real.cos (((r + 1 : ℕ) : ℝ) * θ) +
          (acvfOfSpectral (gvmCircularDensity μ κ) (r + 1 : ℕ)).im *
            Real.sin (((r + 1 : ℕ) : ℝ) * θ)) := by
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      rw [show (2 * (π : ℂ))⁻¹ = (((2 * π)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hexp_re]
    have hpi : (π : ℝ) ≠ 0 := ne_of_gt pi_pos
    field_simp [hpi]
  have hscaled := hstep1.mul_left (σ ^ 2)
  have hval : σ ^ 2 * (gvmCircularDensity μ κ θ - (2 * π)⁻¹) =
      gvmSpectralDensity σ μ κ θ - σ ^ 2 / (2 * π) := by
    rw [gvmSpectralDensity_def]
    ring
  rw [hval] at hscaled
  refine hscaled.congr_fun fun r => ?_
  have hacvf_scale : acvfOfSpectral (gvmSpectralDensity σ μ κ) (r + 1 : ℕ) =
      ((σ ^ 2 : ℝ) : ℂ) * acvfOfSpectral (gvmCircularDensity μ κ) (r + 1 : ℕ) := by
    have heq : gvmSpectralDensity σ μ κ = fun x => σ ^ 2 * gvmCircularDensity μ κ x :=
      funext fun x => gvmSpectralDensity_def σ μ κ x
    rw [heq, acvfOfSpectral_scale]
  rw [hacvf_scale]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero]
  ring

/-- Repaired intermediate real Fourier display (`arxiv.tex:1311`), with leading `σ²` instead of
the printed `1`. -/
theorem gvmSpectralDensity_eq_tsum_acvf (σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (μ κ : Fin k → ℝ) (θ : ℝ) :
    gvmSpectralDensity σ μ κ θ =
      (2 * π)⁻¹ *
        (σ ^ 2 + 2 * ∑' r : ℕ,
          ((acvfOfSpectral (gvmSpectralDensity σ μ κ) (r + 1 : ℕ)).re *
              Real.cos (((r + 1 : ℕ) : ℝ) * θ) +
            (acvfOfSpectral (gvmSpectralDensity σ μ κ) (r + 1 : ℕ)).im *
              Real.sin (((r + 1 : ℕ) : ℝ) * θ))) := by
  have htsum := (hasSum_gvmSpectralDensity_acvf σ hk μ κ θ).tsum_eq
  rw [tsum_mul_left] at htsum
  set S : ℝ := ∑' r : ℕ,
    ((acvfOfSpectral (gvmSpectralDensity σ μ κ) (r + 1 : ℕ)).re *
        Real.cos (((r + 1 : ℕ) : ℝ) * θ) +
      (acvfOfSpectral (gvmSpectralDensity σ μ κ) (r + 1 : ℕ)).im *
        Real.sin (((r + 1 : ℕ) : ℝ) * θ))
  have hpi : (π : ℝ) ≠ 0 := ne_of_gt pi_pos
  field_simp [hpi] at htsum ⊢
  linarith

/-- Counterexample to the printed leading `1` instead of `σ²` in the intermediate real Fourier
display (`arxiv.tex:1311`): at `σ = 2`, `k = 1`, `μ = ![0]`, `κ = ![0]`, `θ = 0`, the LHS equals
`2 / π` whereas the printed RHS equals `(2 π)⁻¹`. -/
theorem gvmSpectralDensity_paper_middle_counterexample :
    let μ : Fin 1 → ℝ := ![0]
    let κ : Fin 1 → ℝ := ![0]
    gvmSpectralDensity 2 μ κ 0 ≠
      (2 * π)⁻¹ *
        (1 + 2 * ∑' r : ℕ,
          ((acvfOfSpectral (gvmSpectralDensity 2 μ κ) (r + 1 : ℕ)).re *
              Real.cos (((r + 1 : ℕ) : ℝ) * 0) +
            (acvfOfSpectral (gvmSpectralDensity 2 μ κ) (r + 1 : ℕ)).im *
              Real.sin (((r + 1 : ℕ) : ℝ) * 0))) := by
  intro μ κ heq
  have hrep := gvmSpectralDensity_eq_tsum_acvf 2 (le_refl 1) μ κ 0
  rw [hrep] at heq
  have hpi : (0 : ℝ) < (2 * π)⁻¹ := by positivity
  nlinarith

/-- Real Fourier series of `f_σ^{(k)}` (`arxiv.tex:1314-1317`): for all `σ, θ ∈ ℝ`,
`∑_{r=1}^∞ (σ² / π) (A_r cos(r(θ - μ_1)) + B_r sin(r(θ - μ_1))) = f_σ^{(k)}(θ) - σ² / (2π)`. -/
theorem hasSum_gvmSpectralDensity_real (σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (μ κ : Fin k → ℝ) (θ : ℝ) :
    HasSum
      (fun r : ℕ =>
        (σ ^ 2 / π) *
          (gvmAUnif (r + 1) (gvmDelta μ) κ *
              Real.cos (((r + 1 : ℕ) : ℝ) * (θ - μ ⟨0, by omega⟩)) +
            gvmBUnif (r + 1) (gvmDelta μ) κ *
              Real.sin (((r + 1 : ℕ) : ℝ) * (θ - μ ⟨0, by omega⟩))))
      (gvmSpectralDensity σ μ κ θ - σ ^ 2 / (2 * π)) := by
  refine (hasSum_gvmSpectralDensity_acvf σ hk μ κ θ).congr_fun fun r => ?_
  have hvec := acvfOfSpectral_gvmSpectralDensity_vec σ hk μ κ (r + 1)
  have hre_r : (acvfOfSpectral (gvmSpectralDensity σ μ κ) (r + 1 : ℕ)).re =
      σ ^ 2 * ((rotMatrix (((r + 1 : ℕ) : ℝ) * μ ⟨0, by omega⟩)).mulVec
        ![gvmAUnif (r + 1) (gvmDelta μ) κ, gvmBUnif (r + 1) (gvmDelta μ) κ]) 0 := by
    have := congrFun hvec 0
    simpa using this
  have him_r : (acvfOfSpectral (gvmSpectralDensity σ μ κ) (r + 1 : ℕ)).im =
      σ ^ 2 * ((rotMatrix (((r + 1 : ℕ) : ℝ) * μ ⟨0, by omega⟩)).mulVec
        ![gvmAUnif (r + 1) (gvmDelta μ) κ, gvmBUnif (r + 1) (gvmDelta μ) κ]) 1 := by
    have := congrFun hvec 1
    simpa using this
  have hdot := dotProduct_rotMatrix_eq ((r + 1 : ℕ) : ℝ) θ (μ ⟨0, by omega⟩)
    (gvmAUnif (r + 1) (gvmDelta μ) κ) (gvmBUnif (r + 1) (gvmDelta μ) κ)
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hdot
  rw [hre_r, him_r, ← hdot]
  ring

/-- Real Fourier cosine/sine series identity for `f_σ^{(k)}` (`arxiv.tex:1314-1317`). -/
theorem gvmSpectralDensity_eq_tsum (σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (μ κ : Fin k → ℝ) (θ : ℝ) :
    gvmSpectralDensity σ μ κ θ =
      σ ^ 2 / (2 * π) *
        (1 + 2 * ∑' r : ℕ,
          (gvmAUnif (r + 1) (gvmDelta μ) κ *
              Real.cos (((r + 1 : ℕ) : ℝ) * (θ - μ ⟨0, by omega⟩)) +
            gvmBUnif (r + 1) (gvmDelta μ) κ *
              Real.sin (((r + 1 : ℕ) : ℝ) * (θ - μ ⟨0, by omega⟩)))) := by
  have htsum := (hasSum_gvmSpectralDensity_real 1 hk μ κ θ).tsum_eq
  rw [tsum_mul_left, one_pow] at htsum
  rw [gvmSpectralDensity_def] at htsum ⊢
  rw [one_pow, one_mul] at htsum
  set S : ℝ := ∑' r : ℕ,
    (gvmAUnif (r + 1) (gvmDelta μ) κ *
        Real.cos (((r + 1 : ℕ) : ℝ) * (θ - μ ⟨0, by omega⟩)) +
      gvmBUnif (r + 1) (gvmDelta μ) κ *
        Real.sin (((r + 1 : ℕ) : ℝ) * (θ - μ ⟨0, by omega⟩)))
  have hpi : (π : ℝ) ≠ 0 := ne_of_gt pi_pos
  have hmul : gvmCircularDensity μ κ θ = (2 * π)⁻¹ * (1 + 2 * S) := by
    field_simp [hpi] at htsum ⊢
    linarith
  rw [hmul]
  ring

private theorem norm_gvmAB_le_norm_acvf {k : ℕ} (hk : 1 ≤ k) (μ κ : Fin k → ℝ) (r : ℕ) :
    |gvmAUnif r (gvmDelta μ) κ| + |gvmBUnif r (gvmDelta μ) κ| ≤
      2 * ‖acvfOfSpectral (gvmSpectralDensity 1 μ κ) r‖ := by
  have hvec := acvfOfSpectral_gvmSpectralDensity_vec 1 hk μ κ r
  have hre : (acvfOfSpectral (gvmSpectralDensity 1 μ κ) r).re =
      Real.cos ((r : ℝ) * μ ⟨0, by omega⟩) * gvmAUnif r (gvmDelta μ) κ -
        Real.sin ((r : ℝ) * μ ⟨0, by omega⟩) * gvmBUnif r (gvmDelta μ) κ := by
    have := congrFun hvec 0
    simpa using this
  have him : (acvfOfSpectral (gvmSpectralDensity 1 μ κ) r).im =
      Real.sin ((r : ℝ) * μ ⟨0, by omega⟩) * gvmAUnif r (gvmDelta μ) κ +
        Real.cos ((r : ℝ) * μ ⟨0, by omega⟩) * gvmBUnif r (gvmDelta μ) κ := by
    have := congrFun hvec 1
    simpa using this
  have hsq : gvmAUnif r (gvmDelta μ) κ ^ 2 + gvmBUnif r (gvmDelta μ) κ ^ 2 =
      ‖acvfOfSpectral (gvmSpectralDensity 1 μ κ) r‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have hcs := Real.cos_sq_add_sin_sq ((r : ℝ) * μ ⟨0, by omega⟩)
    nlinarith [sq_nonneg (gvmAUnif r (gvmDelta μ) κ), sq_nonneg (gvmBUnif r (gvmDelta μ) κ)]
  have hA : |gvmAUnif r (gvmDelta μ) κ| ≤ ‖acvfOfSpectral (gvmSpectralDensity 1 μ κ) r‖ := by
    nlinarith [sq_abs (gvmAUnif r (gvmDelta μ) κ), sq_nonneg (gvmBUnif r (gvmDelta μ) κ),
      norm_nonneg (acvfOfSpectral (gvmSpectralDensity 1 μ κ) r)]
  have hB : |gvmBUnif r (gvmDelta μ) κ| ≤ ‖acvfOfSpectral (gvmSpectralDensity 1 μ κ) r‖ := by
    nlinarith [sq_abs (gvmBUnif r (gvmDelta μ) κ), sq_nonneg (gvmAUnif r (gvmDelta μ) κ),
      norm_nonneg (acvfOfSpectral (gvmSpectralDensity 1 μ κ) r)]
  linarith

private theorem tendstoUniformly_integral_gvmSpectralDensity (σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (μ κ : Fin k → ℝ) (a : ℝ) :
    TendstoUniformly
      (fun N θ =>
        (σ ^ 2 / (2 * π)) *
          ((θ - a) + 2 * ∑ r ∈ Finset.range N,
            ((r + 1 : ℝ)⁻¹ *
              (gvmAUnif (r + 1) (gvmDelta μ) κ *
                  (Real.sin (((r + 1 : ℕ) : ℝ) * (θ - μ ⟨0, by omega⟩)) -
                    Real.sin (((r + 1 : ℕ) : ℝ) * (a - μ ⟨0, by omega⟩))) -
                gvmBUnif (r + 1) (gvmDelta μ) κ *
                  (Real.cos (((r + 1 : ℕ) : ℝ) * (θ - μ ⟨0, by omega⟩)) -
                    Real.cos (((r + 1 : ℕ) : ℝ) * (a - μ ⟨0, by omega⟩)))))))
      (fun θ => ∫ α in a..θ, gvmSpectralDensity σ μ κ α) atTop := by
  set μ₀ : ℝ := μ ⟨0, by omega⟩
  set δ : Fin (k - 1) → ℝ := gvmDelta μ
  let u : ℕ → ℝ := fun r => 2 * ‖acvfOfSpectral (gvmSpectralDensity 1 μ κ) (r + 1 : ℕ)‖
  have hu : Summable u := by
    have hnat : Summable (fun r : ℕ => ‖acvfOfSpectral (gvmSpectralDensity 1 μ κ) (r : ℤ)‖) :=
      (summable_norm_acvfOfSpectral_gvm 1 μ κ).comp_injective Nat.cast_injective
    exact ((summable_nat_add_iff 1).2 hnat).mul_left 2
  let fTerm : ℕ → ℝ → ℝ := fun r α =>
    gvmAUnif (r + 1) δ κ * Real.cos (((r + 1 : ℕ) : ℝ) * (α - μ₀)) +
      gvmBUnif (r + 1) δ κ * Real.sin (((r + 1 : ℕ) : ℝ) * (α - μ₀))
  have hfTerm_le : ∀ r α, ‖fTerm r α‖ ≤ u r := fun r α => by
    rw [Real.norm_eq_abs]
    dsimp only [fTerm, u]
    have h1 := norm_gvmAB_le_norm_acvf hk μ κ (r + 1)
    have hc : |Real.cos (((r + 1 : ℕ) : ℝ) * (α - μ₀))| ≤ 1 := Real.abs_cos_le_one _
    have hs : |Real.sin (((r + 1 : ℕ) : ℝ) * (α - μ₀))| ≤ 1 := Real.abs_sin_le_one _
    calc
      |gvmAUnif (r + 1) δ κ * Real.cos (((r + 1 : ℕ) : ℝ) * (α - μ₀)) +
          gvmBUnif (r + 1) δ κ * Real.sin (((r + 1 : ℕ) : ℝ) * (α - μ₀))|
          ≤ |gvmAUnif (r + 1) δ κ * Real.cos (((r + 1 : ℕ) : ℝ) * (α - μ₀))| +
            |gvmBUnif (r + 1) δ κ * Real.sin (((r + 1 : ℕ) : ℝ) * (α - μ₀))| := abs_add_le _ _
      _ = |gvmAUnif (r + 1) δ κ| * |Real.cos (((r + 1 : ℕ) : ℝ) * (α - μ₀))| +
          |gvmBUnif (r + 1) δ κ| * |Real.sin (((r + 1 : ℕ) : ℝ) * (α - μ₀))| := by
        rw [abs_mul, abs_mul]
      _ ≤ |gvmAUnif (r + 1) δ κ| + |gvmBUnif (r + 1) δ κ| := by
        nlinarith [abs_nonneg (gvmAUnif (r + 1) δ κ), abs_nonneg (gvmBUnif (r + 1) δ κ)]
      _ ≤ u r := h1
  let intTerm : ℕ → ℝ → ℝ := fun r θ =>
    (r + 1 : ℝ)⁻¹ *
      (gvmAUnif (r + 1) δ κ *
          (Real.sin (((r + 1 : ℕ) : ℝ) * (θ - μ₀)) -
            Real.sin (((r + 1 : ℕ) : ℝ) * (a - μ₀))) -
        gvmBUnif (r + 1) δ κ *
          (Real.cos (((r + 1 : ℕ) : ℝ) * (θ - μ₀)) -
            Real.cos (((r + 1 : ℕ) : ℝ) * (a - μ₀))))
  have hintTerm_eq : ∀ r θ, intTerm r θ = ∫ α in a..θ, fTerm r α := by
    intro r θ
    have hderiv : ∀ x ∈ uIcc a θ,
        HasDerivAt
          (fun y : ℝ => (r + 1 : ℝ)⁻¹ *
            (gvmAUnif (r + 1) δ κ * Real.sin (((r + 1 : ℕ) : ℝ) * (y - μ₀)) -
              gvmBUnif (r + 1) δ κ * Real.cos (((r + 1 : ℕ) : ℝ) * (y - μ₀))))
          (fTerm r x) x := by
      intro x _
      have hlin : HasDerivAt (fun y : ℝ => ((r + 1 : ℕ) : ℝ) * (y - μ₀))
          ((r + 1 : ℕ) : ℝ) x := by
        simpa using ((hasDerivAt_id x).sub_const μ₀).const_mul ((r + 1 : ℕ) : ℝ)
      have hsin : HasDerivAt (fun y : ℝ => gvmAUnif (r + 1) δ κ *
          Real.sin (((r + 1 : ℕ) : ℝ) * (y - μ₀)))
          (gvmAUnif (r + 1) δ κ *
            (Real.cos (((r + 1 : ℕ) : ℝ) * (x - μ₀)) * ((r + 1 : ℕ) : ℝ))) x :=
        ((Real.hasDerivAt_sin _).comp x hlin).const_mul (gvmAUnif (r + 1) δ κ)
      have hcos : HasDerivAt (fun y : ℝ => gvmBUnif (r + 1) δ κ *
          Real.cos (((r + 1 : ℕ) : ℝ) * (y - μ₀)))
          (gvmBUnif (r + 1) δ κ *
            (-Real.sin (((r + 1 : ℕ) : ℝ) * (x - μ₀)) * ((r + 1 : ℕ) : ℝ))) x :=
        ((Real.hasDerivAt_cos _).comp x hlin).const_mul (gvmBUnif (r + 1) δ κ)
      refine ((hsin.sub hcos).const_mul (r + 1 : ℝ)⁻¹).congr_deriv ?_
      dsimp only [fTerm]
      have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; rfl
      rw [hcast]
      have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hr1]
      ring
    have hfcont : Continuous (fTerm r) := by dsimp only [fTerm]; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hfcont.intervalIntegrable a θ)]
    dsimp only [intTerm]
    ring
  have hintTerm_le : ∀ r θ, ‖intTerm r θ‖ ≤ 2 * u r := fun r θ => by
    rw [Real.norm_eq_abs]
    dsimp only [intTerm, u]
    have hinv : |(r + 1 : ℝ)⁻¹| ≤ 1 := by
      rw [abs_of_pos (by positivity : (0 : ℝ) < (r + 1 : ℝ)⁻¹)]
      exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) r])
    have hs1 := Real.abs_sin_le_one (((r + 1 : ℕ) : ℝ) * (θ - μ₀))
    have hs2 := Real.abs_sin_le_one (((r + 1 : ℕ) : ℝ) * (a - μ₀))
    have hs : |Real.sin (((r + 1 : ℕ) : ℝ) * (θ - μ₀)) -
        Real.sin (((r + 1 : ℕ) : ℝ) * (a - μ₀))| ≤ 2 :=
      le_trans (abs_sub _ _) (by linarith)
    have hc1 := Real.abs_cos_le_one (((r + 1 : ℕ) : ℝ) * (θ - μ₀))
    have hc2 := Real.abs_cos_le_one (((r + 1 : ℕ) : ℝ) * (a - μ₀))
    have hc : |Real.cos (((r + 1 : ℕ) : ℝ) * (θ - μ₀)) -
        Real.cos (((r + 1 : ℕ) : ℝ) * (a - μ₀))| ≤ 2 :=
      le_trans (abs_sub _ _) (by linarith)
    have hinner :
        |gvmAUnif (r + 1) δ κ *
            (Real.sin (((r + 1 : ℕ) : ℝ) * (θ - μ₀)) -
              Real.sin (((r + 1 : ℕ) : ℝ) * (a - μ₀))) -
          gvmBUnif (r + 1) δ κ *
            (Real.cos (((r + 1 : ℕ) : ℝ) * (θ - μ₀)) -
              Real.cos (((r + 1 : ℕ) : ℝ) * (a - μ₀)))| ≤
          2 * (|gvmAUnif (r + 1) δ κ| + |gvmBUnif (r + 1) δ κ|) := by
      calc
        _ ≤ |gvmAUnif (r + 1) δ κ * (Real.sin (((r + 1 : ℕ) : ℝ) * (θ - μ₀)) -
              Real.sin (((r + 1 : ℕ) : ℝ) * (a - μ₀)))| +
            |gvmBUnif (r + 1) δ κ * (Real.cos (((r + 1 : ℕ) : ℝ) * (θ - μ₀)) -
              Real.cos (((r + 1 : ℕ) : ℝ) * (a - μ₀)))| := abs_sub _ _
        _ = |gvmAUnif (r + 1) δ κ| * |Real.sin (((r + 1 : ℕ) : ℝ) * (θ - μ₀)) -
              Real.sin (((r + 1 : ℕ) : ℝ) * (a - μ₀))| +
            |gvmBUnif (r + 1) δ κ| * |Real.cos (((r + 1 : ℕ) : ℝ) * (θ - μ₀)) -
              Real.cos (((r + 1 : ℕ) : ℝ) * (a - μ₀))| := by rw [abs_mul, abs_mul]
        _ ≤ 2 * (|gvmAUnif (r + 1) δ κ| + |gvmBUnif (r + 1) δ κ|) := by
          nlinarith [abs_nonneg (gvmAUnif (r + 1) δ κ), abs_nonneg (gvmBUnif (r + 1) δ κ)]
    rw [abs_mul]
    have h1 := norm_gvmAB_le_norm_acvf hk μ κ (r + 1)
    have hnonneg : 0 ≤ |gvmAUnif (r + 1) δ κ *
          (Real.sin (((r + 1 : ℕ) : ℝ) * (θ - μ₀)) -
            Real.sin (((r + 1 : ℕ) : ℝ) * (a - μ₀))) -
        gvmBUnif (r + 1) δ κ *
          (Real.cos (((r + 1 : ℕ) : ℝ) * (θ - μ₀)) -
            Real.cos (((r + 1 : ℕ) : ℝ) * (a - μ₀)))| := abs_nonneg _
    calc
      |(r + 1 : ℝ)⁻¹| * _ ≤ 1 * (2 * (|gvmAUnif (r + 1) δ κ| + |gvmBUnif (r + 1) δ κ|)) :=
        mul_le_mul hinv hinner hnonneg zero_le_one
      _ ≤ 2 * (2 * ‖acvfOfSpectral (gvmSpectralDensity 1 μ κ) (r + 1 : ℕ)‖) := by linarith
  have hunif_tsum : TendstoUniformly
      (fun N θ => ∑ r ∈ Finset.range N, intTerm r θ)
      (fun θ => ∑' r : ℕ, intTerm r θ) atTop :=
    tendstoUniformly_tsum_nat (hu.mul_left 2) hintTerm_le
  have hpt : ∀ θ : ℝ,
      (σ ^ 2 / (2 * π)) * ((θ - a) + 2 * ∑' r : ℕ, intTerm r θ) =
        ∫ α in a..θ, gvmSpectralDensity σ μ κ α := by
    intro θ
    have hf_unif : TendstoUniformly
        (fun N α => ∑ r ∈ Finset.range N, fTerm r α)
        (fun α => ∑' r : ℕ, fTerm r α) atTop :=
      tendstoUniformly_tsum_nat hu hfTerm_le
    have hlim_int : Tendsto
        (fun N => ∫ α in a..θ, (σ ^ 2 / (2 * π)) * (1 + 2 * ∑ r ∈ Finset.range N, fTerm r α))
        atTop
        (𝓝 (∫ α in a..θ, gvmSpectralDensity σ μ κ α)) := by
      have hf_eq : ∀ α, gvmSpectralDensity σ μ κ α =
          (σ ^ 2 / (2 * π)) * (1 + 2 * ∑' r : ℕ, fTerm r α) := fun α =>
        gvmSpectralDensity_eq_tsum σ hk μ κ α
      have hc_gvm : Continuous (gvmSpectralDensity σ μ κ) := by
        have : gvmSpectralDensity σ μ κ = fun x => σ ^ 2 * gvmCircularDensity μ κ x :=
          funext fun x => gvmSpectralDensity_def σ μ κ x
        rw [this]
        exact continuous_const.mul (continuous_gvmCircularDensity μ κ)
      rw [Metric.tendsto_atTop]
      intro ε hε
      let K : ℝ := (2 * |σ ^ 2 / (2 * π)| + 1) * (|θ - a| + 1)
      have hK_pos : 0 < K := by positivity
      rw [Metric.tendstoUniformly_iff] at hf_unif
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hf_unif (ε / K) (by positivity))
      refine ⟨N₀, fun N hN => ?_⟩
      have hcont_N : Continuous (fun α =>
          (σ ^ 2 / (2 * π)) * (1 + 2 * ∑ r ∈ Finset.range N, fTerm r α)) := by
        have : ∀ r, Continuous (fTerm r) := fun r => by dsimp only [fTerm]; fun_prop
        fun_prop
      rw [Real.dist_eq, ← intervalIntegral.integral_sub (hcont_N.intervalIntegrable a θ)
        (hc_gvm.intervalIntegrable a θ)]
      have hpt_bd : ∀ α ∈ uIoc a θ,
          ‖(σ ^ 2 / (2 * π)) * (1 + 2 * ∑ r ∈ Finset.range N, fTerm r α) -
            gvmSpectralDensity σ μ κ α‖ ≤ (2 * |σ ^ 2 / (2 * π)|) * (ε / K) := by
        intro α _
        rw [hf_eq α, Real.norm_eq_abs]
        have hdiff : (σ ^ 2 / (2 * π)) * (1 + 2 * ∑ r ∈ Finset.range N, fTerm r α) -
            (σ ^ 2 / (2 * π)) * (1 + 2 * ∑' r : ℕ, fTerm r α) =
            -(2 * (σ ^ 2 / (2 * π)) *
              ((∑' r : ℕ, fTerm r α) - ∑ r ∈ Finset.range N, fTerm r α)) := by ring
        rw [hdiff, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hdist : |(∑' r : ℕ, fTerm r α) - ∑ r ∈ Finset.range N, fTerm r α| < ε / K := by
          simpa [Real.dist_eq] using hN₀ N hN α
        exact mul_le_mul_of_nonneg_left (le_of_lt hdist) (by positivity)
      have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hpt_bd
      rw [Real.norm_eq_abs] at hint_bd
      have hlt : 2 * |σ ^ 2 / (2 * π)| * (ε / K) * |θ - a| < ε := by
        have hle1 : 2 * |σ ^ 2 / (2 * π)| * |θ - a| < K := by
          dsimp only [K]
          nlinarith [abs_nonneg (σ ^ 2 / (2 * π)), abs_nonneg (θ - a)]
        calc
          2 * |σ ^ 2 / (2 * π)| * (ε / K) * |θ - a|
              = (2 * |σ ^ 2 / (2 * π)| * |θ - a|) * (ε / K) := by ring
          _ < K * (ε / K) := mul_lt_mul_of_pos_right hle1 (by positivity)
          _ = ε := mul_div_cancel₀ ε (ne_of_gt hK_pos)
      exact lt_of_le_of_lt hint_bd hlt
    have hlim_sum : Tendsto
        (fun N => (σ ^ 2 / (2 * π)) * ((θ - a) + 2 * ∑ r ∈ Finset.range N, intTerm r θ))
        atTop
        (𝓝 ((σ ^ 2 / (2 * π)) * ((θ - a) + 2 * ∑' r : ℕ, intTerm r θ))) := by
      have ht := hunif_tsum.tendsto_at θ
      exact ((ht.const_mul 2).const_add (θ - a)).const_mul (σ ^ 2 / (2 * π))
    have heq_N : ∀ N,
        (∫ α in a..θ, (σ ^ 2 / (2 * π)) * (1 + 2 * ∑ r ∈ Finset.range N, fTerm r α)) =
          (σ ^ 2 / (2 * π)) * ((θ - a) + 2 * ∑ r ∈ Finset.range N, intTerm r θ) := by
      intro N
      have hcont_sum : Continuous (fun α => ∑ r ∈ Finset.range N, fTerm r α) := by
        have : ∀ r, Continuous (fTerm r) := fun r => by dsimp only [fTerm]; fun_prop
        fun_prop
      have hsum_int : ∀ M, (∫ α in a..θ, ∑ r ∈ Finset.range M, fTerm r α) =
          ∑ r ∈ Finset.range M, intTerm r θ := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
          simp_rw [Finset.sum_range_succ]
          have hcM : Continuous (fun α => ∑ r ∈ Finset.range M, fTerm r α) := by
            have : ∀ r, Continuous (fTerm r) := fun r => by dsimp only [fTerm]; fun_prop
            fun_prop
          have hcf : Continuous (fTerm M) := by dsimp only [fTerm]; fun_prop
          rw [intervalIntegral.integral_add (hcM.intervalIntegrable a θ)
            (hcf.intervalIntegrable a θ), ih, ← hintTerm_eq]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add intervalIntegrable_const
          ((hcont_sum.const_mul 2).intervalIntegrable a θ),
        intervalIntegral.integral_const, smul_eq_mul, mul_one,
        intervalIntegral.integral_const_mul, hsum_int]
    simp_rw [heq_N] at hlim_int
    exact tendsto_nhds_unique hlim_sum hlim_int
  have hfinal : TendstoUniformly
      (fun N θ => (σ ^ 2 / (2 * π)) * ((θ - a) + 2 * ∑ r ∈ Finset.range N, intTerm r θ))
      (fun θ => (σ ^ 2 / (2 * π)) * ((θ - a) + 2 * ∑' r : ℕ, intTerm r θ)) atTop := by
    rw [Metric.tendstoUniformly_iff] at hunif_tsum ⊢
    intro ε hε
    by_cases hC : σ ^ 2 / (2 * π) = 0
    · filter_upwards with N θ
      simp [hC, hε]
    · have hCpos : 0 < |σ ^ 2 / (2 * π)| := abs_pos.2 hC
      filter_upwards [hunif_tsum (ε / (2 * |σ ^ 2 / (2 * π)|)) (by positivity)] with N hN θ
      have hdist := hN θ
      rw [Real.dist_eq] at hdist ⊢
      have hsub : (σ ^ 2 / (2 * π)) * ((θ - a) + 2 * ∑' r : ℕ, intTerm r θ) -
          (σ ^ 2 / (2 * π)) * ((θ - a) + 2 * ∑ r ∈ Finset.range N, intTerm r θ) =
          (σ ^ 2 / (2 * π)) * 2 * ((∑' r : ℕ, intTerm r θ) - ∑ r ∈ Finset.range N, intTerm r θ) :=
        by ring
      rw [hsub, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hmul : |σ ^ 2 / (2 * π)| * 2 *
          |(∑' r : ℕ, intTerm r θ) - ∑ r ∈ Finset.range N, intTerm r θ| <
          |σ ^ 2 / (2 * π)| * 2 * (ε / (2 * |σ ^ 2 / (2 * π)|)) :=
        mul_lt_mul_of_pos_left hdist (by positivity)
      have hsimp : |σ ^ 2 / (2 * π)| * 2 * (ε / (2 * |σ ^ 2 / (2 * π)|)) = ε := by
        field_simp [ne_of_gt hCpos]
      linarith
  have hfun_eq : (fun θ => (σ ^ 2 / (2 * π)) * ((θ - a) + 2 * ∑' r : ℕ, intTerm r θ)) =
      fun θ => ∫ α in a..θ, gvmSpectralDensity σ μ κ α := funext hpt
  rw [hfun_eq] at hfinal
  exact hfinal

/-- Counterexample to the paper's printed spectral d.f. series (`arxiv.tex:1325-1340`):
at `k = 1`, `σ = 1`, `μ = ![0]`, `κ = ![0]`, `θ = 0`, `F_1^{(1)}(0) = 1 / 2` whereas the paper's
printed RHS equals `0`. -/
theorem gvmSpectralDF_paper_series_counterexample :
    let μ : Fin 1 → ℝ := ![0]
    let κ : Fin 1 → ℝ := ![0]
    gvmSpectralDF 1 μ κ 0 ≠
      (1 ^ 2 / (2 * π)) *
        ((0 : ℝ) + 2 * ∑' r : ℕ,
          ((r + 1 : ℝ)⁻¹ *
            (gvmAUnif (r + 1) (gvmDelta μ) κ *
                (Real.sin (((r + 1 : ℕ) : ℝ) * (0 - μ 0)) +
                  Real.sin (((r + 1 : ℕ) : ℝ) * μ 0)) -
              gvmBUnif (r + 1) (gvmDelta μ) κ *
                (Real.cos (((r + 1 : ℕ) : ℝ) * (0 - μ 0)) -
                  Real.cos (((r + 1 : ℕ) : ℝ) * μ 0))))) := by
  intro μ κ
  have hlhs : gvmSpectralDF 1 μ κ 0 = 1 / 2 := by
    rw [gvmSpectralDF_def]
    have hdens : ∀ α : ℝ, gvmSpectralDensity 1 μ κ α = (2 * π)⁻¹ := fun α => by
      rw [gvmSpectralDensity_def, gvmCircularDensity_def, gvmGUnif_one_eq_besselI]
      simp [μ, κ, Real.besselI_zero]
    simp_rw [hdens]
    rw [intervalIntegral.integral_const, sub_neg_eq_add, zero_add, smul_eq_mul]
    have hpi : (π : ℝ) ≠ 0 := ne_of_gt pi_pos
    field_simp [hpi]
  have hrhs :
      (1 ^ 2 / (2 * π)) *
        ((0 : ℝ) + 2 * ∑' r : ℕ,
          ((r + 1 : ℝ)⁻¹ *
            (gvmAUnif (r + 1) (gvmDelta μ) κ *
                (Real.sin (((r + 1 : ℕ) : ℝ) * (0 - μ 0)) +
                  Real.sin (((r + 1 : ℕ) : ℝ) * μ 0)) -
              gvmBUnif (r + 1) (gvmDelta μ) κ *
                (Real.cos (((r + 1 : ℕ) : ℝ) * (0 - μ 0)) -
                  Real.cos (((r + 1 : ℕ) : ℝ) * μ 0))))) = 0 := by
    simp [μ]
  rw [hlhs, hrhs]
  norm_num

/-- Repaired uniformly convergent series for the `GvM_k` spectral distribution function
`F_σ^{(k)}(θ) = ∫_{-π}^θ f_σ^{(k)}(α) dα` (`arxiv.tex:1325-1340`), accounting for the lower
endpoint `-π`. -/
theorem tendstoUniformly_gvmSpectralDF_series (σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (μ κ : Fin k → ℝ) :
    TendstoUniformly
      (fun N θ =>
        (σ ^ 2 / (2 * π)) *
          (θ + π + 2 * ∑ r ∈ Finset.range N,
            ((r + 1 : ℝ)⁻¹ *
              (gvmAUnif (r + 1) (gvmDelta μ) κ *
                  (Real.sin (((r + 1 : ℕ) : ℝ) * (θ - μ ⟨0, by omega⟩)) +
                    (-1 : ℝ) ^ (r + 1) * Real.sin (((r + 1 : ℕ) : ℝ) * μ ⟨0, by omega⟩)) -
                gvmBUnif (r + 1) (gvmDelta μ) κ *
                  (Real.cos (((r + 1 : ℕ) : ℝ) * (θ - μ ⟨0, by omega⟩)) -
                    (-1 : ℝ) ^ (r + 1) * Real.cos (((r + 1 : ℕ) : ℝ) * μ ⟨0, by omega⟩))))))
      (gvmSpectralDF σ μ κ) atTop := by
  have h := tendstoUniformly_integral_gvmSpectralDensity σ hk μ κ (-π)
  have heq_target : (fun θ => ∫ α in -π..θ, gvmSpectralDensity σ μ κ α) =
      gvmSpectralDF σ μ κ := funext fun θ => (gvmSpectralDF_def σ μ κ θ).symm
  rw [heq_target] at h
  have heq_seq :
      (fun N θ =>
        (σ ^ 2 / (2 * π)) *
          ((θ - -π) + 2 * ∑ r ∈ Finset.range N,
            ((r + 1 : ℝ)⁻¹ *
              (gvmAUnif (r + 1) (gvmDelta μ) κ *
                  (Real.sin (((r + 1 : ℕ) : ℝ) * (θ - μ ⟨0, by omega⟩)) -
                    Real.sin (((r + 1 : ℕ) : ℝ) * (-π - μ ⟨0, by omega⟩))) -
                gvmBUnif (r + 1) (gvmDelta μ) κ *
                  (Real.cos (((r + 1 : ℕ) : ℝ) * (θ - μ ⟨0, by omega⟩)) -
                    Real.cos (((r + 1 : ℕ) : ℝ) * (-π - μ ⟨0, by omega⟩))))))) =
      fun N θ =>
        (σ ^ 2 / (2 * π)) *
          (θ + π + 2 * ∑ r ∈ Finset.range N,
            ((r + 1 : ℝ)⁻¹ *
              (gvmAUnif (r + 1) (gvmDelta μ) κ *
                  (Real.sin (((r + 1 : ℕ) : ℝ) * (θ - μ ⟨0, by omega⟩)) +
                    (-1 : ℝ) ^ (r + 1) * Real.sin (((r + 1 : ℕ) : ℝ) * μ ⟨0, by omega⟩)) -
                gvmBUnif (r + 1) (gvmDelta μ) κ *
                  (Real.cos (((r + 1 : ℕ) : ℝ) * (θ - μ ⟨0, by omega⟩)) -
                    (-1 : ℝ) ^ (r + 1) * Real.cos (((r + 1 : ℕ) : ℝ) * μ ⟨0, by omega⟩))))) := by
    funext N θ
    congr 1
    rw [sub_neg_eq_add]
    congr 2
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsin : Real.sin (((r + 1 : ℕ) : ℝ) * (-π - μ ⟨0, by omega⟩)) =
        -((-1 : ℝ) ^ (r + 1) * Real.sin (((r + 1 : ℕ) : ℝ) * μ ⟨0, by omega⟩)) := by
      have harg : ((r + 1 : ℕ) : ℝ) * (-π - μ ⟨0, by omega⟩) =
          -(((r + 1 : ℕ) : ℝ) * μ ⟨0, by omega⟩ + ((r + 1 : ℕ) : ℝ) * π) := by ring
      rw [harg, Real.sin_neg, Real.sin_add_nat_mul_pi]
    have hcos : Real.cos (((r + 1 : ℕ) : ℝ) * (-π - μ ⟨0, by omega⟩)) =
        (-1 : ℝ) ^ (r + 1) * Real.cos (((r + 1 : ℕ) : ℝ) * μ ⟨0, by omega⟩) := by
      have harg : ((r + 1 : ℕ) : ℝ) * (-π - μ ⟨0, by omega⟩) =
          -(((r + 1 : ℕ) : ℝ) * μ ⟨0, by omega⟩ + ((r + 1 : ℕ) : ℝ) * π) := by ring
      rw [harg, Real.cos_neg, Real.cos_add_nat_mul_pi]
    rw [hsin, hcos, sub_neg_eq_add]
  rw [heq_seq] at h
  exact h

/-- Uniform convergence on `[-π, π]` of the repaired spectral d.f. series. -/
theorem tendstoUniformlyOn_gvmSpectralDF_series (σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (μ κ : Fin k → ℝ) :
    TendstoUniformlyOn
      (fun N θ =>
        (σ ^ 2 / (2 * π)) *
          (θ + π + 2 * ∑ r ∈ Finset.range N,
            ((r + 1 : ℝ)⁻¹ *
              (gvmAUnif (r + 1) (gvmDelta μ) κ *
                  (Real.sin (((r + 1 : ℕ) : ℝ) * (θ - μ ⟨0, by omega⟩)) +
                    (-1 : ℝ) ^ (r + 1) * Real.sin (((r + 1 : ℕ) : ℝ) * μ ⟨0, by omega⟩)) -
                gvmBUnif (r + 1) (gvmDelta μ) κ *
                  (Real.cos (((r + 1 : ℕ) : ℝ) * (θ - μ ⟨0, by omega⟩)) -
                    (-1 : ℝ) ^ (r + 1) * Real.cos (((r + 1 : ℕ) : ℝ) * μ ⟨0, by omega⟩))))))
      (gvmSpectralDF σ μ κ) atTop (Icc (-π) π) :=
  (tendstoUniformly_gvmSpectralDF_series σ hk μ κ).tendstoUniformlyOn

/-- The paper's exact printed series (`arxiv.tex:1333-1337`) converges uniformly to
`∫ α in 0..θ, f_σ^{(k)}(α) dα = F_σ^{(k)}(θ) - F_σ^{(k)}(0)`. -/
theorem tendstoUniformly_gvmSpectralDF_from_zero (σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (μ κ : Fin k → ℝ) :
    TendstoUniformly
      (fun N θ =>
        (σ ^ 2 / (2 * π)) *
          (θ + 2 * ∑ r ∈ Finset.range N,
            ((r + 1 : ℝ)⁻¹ *
              (gvmAUnif (r + 1) (gvmDelta μ) κ *
                  (Real.sin (((r + 1 : ℕ) : ℝ) * (θ - μ ⟨0, by omega⟩)) +
                    Real.sin (((r + 1 : ℕ) : ℝ) * μ ⟨0, by omega⟩)) -
                gvmBUnif (r + 1) (gvmDelta μ) κ *
                  (Real.cos (((r + 1 : ℕ) : ℝ) * (θ - μ ⟨0, by omega⟩)) -
                    Real.cos (((r + 1 : ℕ) : ℝ) * μ ⟨0, by omega⟩))))))
      (fun θ => gvmSpectralDF σ μ κ θ - gvmSpectralDF σ μ κ 0) atTop := by
  have h := tendstoUniformly_integral_gvmSpectralDensity σ hk μ κ 0
  have heq_target : (fun θ => ∫ α in (0 : ℝ)..θ, gvmSpectralDensity σ μ κ α) =
      fun θ => gvmSpectralDF σ μ κ θ - gvmSpectralDF σ μ κ 0 := by
    funext θ
    rw [gvmSpectralDF_def, gvmSpectralDF_def]
    have hc : Continuous (gvmSpectralDensity σ μ κ) := by
      have : gvmSpectralDensity σ μ κ = fun x => σ ^ 2 * gvmCircularDensity μ κ x :=
        funext fun x => gvmSpectralDensity_def σ μ κ x
      rw [this]
      exact continuous_const.mul (continuous_gvmCircularDensity μ κ)
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable (-π) 0) (hc.intervalIntegrable 0 θ)
    linarith
  rw [heq_target] at h
  have heq_seq :
      (fun N θ =>
        (σ ^ 2 / (2 * π)) *
          ((θ - 0) + 2 * ∑ r ∈ Finset.range N,
            ((r + 1 : ℝ)⁻¹ *
              (gvmAUnif (r + 1) (gvmDelta μ) κ *
                  (Real.sin (((r + 1 : ℕ) : ℝ) * (θ - μ ⟨0, by omega⟩)) -
                    Real.sin (((r + 1 : ℕ) : ℝ) * (0 - μ ⟨0, by omega⟩))) -
                gvmBUnif (r + 1) (gvmDelta μ) κ *
                  (Real.cos (((r + 1 : ℕ) : ℝ) * (θ - μ ⟨0, by omega⟩)) -
                    Real.cos (((r + 1 : ℕ) : ℝ) * (0 - μ ⟨0, by omega⟩))))))) =
      fun N θ =>
        (σ ^ 2 / (2 * π)) *
          (θ + 2 * ∑ r ∈ Finset.range N,
            ((r + 1 : ℝ)⁻¹ *
              (gvmAUnif (r + 1) (gvmDelta μ) κ *
                  (Real.sin (((r + 1 : ℕ) : ℝ) * (θ - μ ⟨0, by omega⟩)) +
                    Real.sin (((r + 1 : ℕ) : ℝ) * μ ⟨0, by omega⟩)) -
                gvmBUnif (r + 1) (gvmDelta μ) κ *
                  (Real.cos (((r + 1 : ℕ) : ℝ) * (θ - μ ⟨0, by omega⟩)) -
                    Real.cos (((r + 1 : ℕ) : ℝ) * μ ⟨0, by omega⟩))))) := by
    funext N θ
    simp only [sub_zero, zero_sub, mul_neg, Real.sin_neg, Real.cos_neg, sub_neg_eq_add]
  rw [heq_seq] at h
  exact h

end Papers.arxiv_2101_08529
