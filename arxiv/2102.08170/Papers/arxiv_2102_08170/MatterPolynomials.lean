module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkan Andréasson, "Existence of steady
   states of the massless Einstein-Vlasov system surrounding a Schwarzschild black hole",
   arXiv:2102.08170 (v1), https://arxiv.org/abs/2102.08170, DOI:
   https://doi.org/10.1007/s00023-021-01104-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08170.MatterIntegrals

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Massless Iterated Matter Integrals and General Polytropic Polynomial Factorizations

Establishes the iterated `(s, L)` integral representations for the macroscopic energy density
`\rho(r)` and radial pressure `p(r)` of a massless Vlasov gas under the polytropic ansatz
`\Phi(E, L) = (E_0 - E)_+^k (L - L_0)_+^l`, together with the closed-form polynomial
factorizations for all `k \in \mathbb{N}` and half-integer angular-momentum exponents
`l = j + 1/2` (`j \in \mathbb{N}`), under standard Lean axioms.

## Main declarations

- `energyDensity_eq_massless_iterated_integral`, `radialPressure_eq_massless_iterated_integral`:
  iterated `(s, L)` integral representations of `\rho(r)` and `p(r)` in the matter support region
  `\sqrt{L_0} < r E_0 e^{-\mu(r)}`.
- `energyDensity_polytropic_general`, `radialPressure_polytropic_general`: general `(k, j + 1/2)`
  polynomial factorizations of `\rho(r)` and `p(r)` in terms of
  `t = r E_0 e^{-\mu(r)} / \sqrt{L_0}` with strictly positive polynomials on `[1, \infty)` of
  exact degrees `j + 3` and `j + 2`.

## Source correspondence

`massless-bh-7.tex` (`arXiv:2102.08170v1`, Section 3):
iterated integral formulas (14) and (15), and the general polytropic factorization
lemma (Lemma 3.3, Eqs. (16)–(17)).

## Formalization notes

- Equations (14)–(15) in Section 3 of `massless-bh-7.tex` carry over the massive
  dispersion radicand `√(s² - 1 - L / r²)` and upper `L`-limit `r² (s² - 1)` rather than
  the massless dispersion radicand `√(s² - L / r²)` and upper `L`-limit `r² s²` implied by
  `ε(r, w, L) = √(w² + L / r²)`.
- In the general `(k, l)` lemma (Eqs. (16)–(17)), the factor
  `e^{-k γ} = 1 / t^k` is omitted and the polynomial degrees are written as `l + 5/2 - k` and
  `l + 3/2 - k`; for `k = 0` those formulas hold verbatim, whereas for general `k ∈ ℕ`
  and `l = j + 1/2` the exact evaluation carries `1 / t^k` and fixed polynomial degrees
  `j + 3 = l + 5/2` and `j + 2 = l + 3/2`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2102_08170

section IteratedIntegrals

private theorem integral_sin_mul_comp_cos_even (g : ℝ → ℝ) (hg : Continuous g)
    (heven : ∀ u, g (-u) = g u) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * g (Real.cos θ) = 2 * ∫ u in (0 : ℝ)..1, g u := by
  have hcos : (∫ θ in (0 : ℝ)..Real.pi, (g ∘ Real.cos) θ * (-Real.sin θ)) =
      ∫ u in Real.cos 0..Real.cos Real.pi, g u :=
    intervalIntegral.integral_comp_mul_deriv (fun θ _ ↦ Real.hasDerivAt_cos θ) (by fun_prop) hg
  have hneg : -(∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * g (Real.cos θ)) =
      ∫ θ in (0 : ℝ)..Real.pi, (g ∘ Real.cos) θ * (-Real.sin θ) := by
    rw [← intervalIntegral.integral_neg]
    congr 1
    ext θ
    simp only [Function.comp_def]
    ring
  rw [← hneg, Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1) 1] at hcos
  have hsplit : ∫ u in (-1 : ℝ)..1, g u = (∫ u in (-1 : ℝ)..0, g u) + ∫ u in (0 : ℝ)..1, g u :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (-1) 0) (hg.intervalIntegrable 0 1)).symm
  have hneg_eq : ∫ u in (-1 : ℝ)..0, g u = ∫ u in (0 : ℝ)..1, g u := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) g
    simp only [neg_zero] at h
    rw [← h]
    congr 1
    ext u
    exact heven u
  linarith

private theorem integral_L_interval_subst {r s L₀ : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hL₀ : 0 < L₀) (hA_ge : L₀ ≤ r ^ 2 * s ^ 2) (K_L : ℝ → ℝ)
    (hK_zero : ∀ L ≤ L₀, K_L L = 0) :
    ∫ L in L₀..(r ^ 2 * s ^ 2), K_L L =
      ∫ u in (0 : ℝ)..1, (2 * r ^ 2 * s ^ 2 * u) * K_L (r ^ 2 * s ^ 2 * (1 - u ^ 2)) := by
  let ψ : ℝ → ℝ := fun u ↦ r ^ 2 * s ^ 2 * (1 - u ^ 2)
  have hrs_pos : 0 < r ^ 2 * s ^ 2 := mul_pos (sq_pos_of_pos hr) (sq_pos_of_pos hs)
  have himg : ψ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) (r ^ 2 * s ^ 2) := by
    ext L
    simp only [ψ, Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu2 : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
      exact ⟨mul_pos hrs_pos (by linarith), by nlinarith [hrs_pos, sq_pos_of_pos hu.1]⟩
    · rintro ⟨hL_pos, hL_lt⟩
      have hrad_pos : 0 < 1 - L / (r ^ 2 * s ^ 2) := by rwa [sub_pos, div_lt_one hrs_pos]
      have hrad_lt : 1 - L / (r ^ 2 * s ^ 2) < 1 := by linarith [div_pos hL_pos hrs_pos]
      have hsqrt_lt : Real.sqrt (1 - L / (r ^ 2 * s ^ 2)) < 1 :=
        (Real.sqrt_lt' one_pos).mpr (by simpa using hrad_lt)
      refine ⟨Real.sqrt (1 - L / (r ^ 2 * s ^ 2)), ⟨Real.sqrt_pos.mpr hrad_pos, hsqrt_lt⟩, ?_⟩
      rw [Real.sq_sqrt hrad_pos.le]
      field_simp [hrs_pos.ne']
      ring
  have hinj : Set.InjOn ψ (Set.Ioo (0 : ℝ) 1) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 : 1 - u₁ ^ 2 = 1 - u₂ ^ 2 := mul_left_cancel₀ hrs_pos.ne' heq
    nlinarith [hu₁.1, hu₂.1]
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt ψ (-2 * r ^ 2 * s ^ 2 * u) (Set.Ioo (0 : ℝ) 1) u := by
    intro u _
    have hd : HasDerivAt ψ (-2 * r ^ 2 * s ^ 2 * u) u := by
      convert ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow 2 u)).const_mul
        (r ^ 2 * s ^ 2) using 1
      ring
    exact hd.hasDerivWithinAt
  have hch :=
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj K_L
  rw [himg] at hch
  have hL_split : ∫ L in L₀..(r ^ 2 * s ^ 2), K_L L =
      ∫ L in Set.Ioo (0 : ℝ) (r ^ 2 * s ^ 2), K_L L := by
    rw [intervalIntegral.integral_of_le hA_ge, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    symm
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      measurableSet_Ioo.nullMeasurableSet (Ioo_subset_Ioo_left hL₀.le) ?_
    exact Filter.Eventually.of_forall fun L ⟨hL_mem, hL_not⟩ ↦
      hK_zero L (le_of_not_gt fun hgtL ↦ hL_not ⟨hgtL, hL_mem.2⟩)
  rw [hL_split, hch, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hneg_eq : -2 * r ^ 2 * s ^ 2 * u = -(2 * r ^ 2 * s ^ 2 * u) := by ring
  have hpos : 0 < 2 * r ^ 2 * s ^ 2 * u := by
    have hu_pos : 0 < u := hu.1
    positivity
  rw [hneg_eq, abs_neg, abs_of_pos hpos, smul_eq_mul]

private theorem phaseSpaceIntegral_eq_iterated_s_L {E₀ L₀ k l : ℝ} (hk : 0 ≤ k) (hl : 0 < l)
    (μ : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (hL₀ : 0 < L₀)
    (hgt : Real.sqrt L₀ < r * E₀ * Real.exp (-μ r))
    (M : ℝ → ℝ → ℝ) (W₀ : ℝ → ℝ) (K₀ : ℝ → ℝ → ℝ)
    (hM_meas : Measurable (Function.uncurry M))
    (hMW : ∀ s θ : ℝ, 0 < s → θ ∈ Ioo 0 Real.pi →
      M (s * Real.cos θ) (r ^ 2 * (s * Real.sin θ) ^ 2) = s * W₀ (Real.cos θ))
    (hW₀_cont : Continuous W₀) (hW₀_even : ∀ u, W₀ (-u) = W₀ u)
    (hK₀_subst : ∀ s u : ℝ, 0 < s → 0 < u →
      u * K₀ s (r ^ 2 * s ^ 2 * (1 - u ^ 2)) = s * W₀ u) :
    (Real.pi / r ^ 2) * (∫ w : ℝ, ∫ L in Set.Ioi (0 : ℝ),
      M w L * polytropicAnsatz E₀ L₀ k l (conservedEnergy μ r w L) L) =
      (2 * Real.pi / r ^ 2) * ∫ s in (Real.sqrt L₀ / r)..(E₀ * Real.exp (-μ r)),
        ∫ L in L₀..(r ^ 2 * s ^ 2),
          polytropicAnsatz E₀ L₀ k l (Real.exp (μ r) * s) L * K₀ s L := by
  have hW_cont : Continuous (Function.uncurry fun s u ↦ s * W₀ u) :=
    continuous_fst.mul (hW₀_cont.comp continuous_snd)
  rw [phaseSpaceIntegral_eq_polar hk hl μ hr hL₀ hgt M (fun s u ↦ s * W₀ u)
    hM_meas hMW hW_cont]
  set s₀ := Real.sqrt L₀ / r
  set B := E₀ * Real.exp (-μ r)
  have hs₀_pos : 0 < s₀ := div_pos (Real.sqrt_pos.mpr hL₀) hr
  have hs₀_lt_B : s₀ < B := (div_lt_iff₀ hr).mpr (by linarith)
  have hpre : (Real.pi / r ^ 2) * (2 * r ^ 2) = 2 * Real.pi / r ^ 2 * r ^ 2 := by
    field_simp [hr.ne']
  rw [← mul_assoc, hpre, mul_assoc (2 * Real.pi / r ^ 2) (r ^ 2),
    ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hs₀_lt_B.le] at hs
  have hs_pos : 0 < s := lt_of_lt_of_le hs₀_pos hs.1
  have hA_ge : L₀ ≤ r ^ 2 * s ^ 2 := le_sq_mul_sq_of_div_le hL₀.le hr hs.1
  have hE_le : Real.exp (μ r) * s ≤ E₀ := exp_mul_le_of_le_mul_exp_neg (μ r) hs.2
  let g : ℝ → ℝ := fun u ↦ W₀ u * (max (r ^ 2 * s ^ 2 * (1 - u ^ 2) - L₀) 0) ^ l
  have hg_cont : Continuous g :=
    hW₀_cont.mul ((continuous_max.comp ((continuous_const.mul
      (continuous_const.sub (continuous_pow 2))).sub continuous_const |>.prodMk
      continuous_const)).rpow_const fun _ ↦ Or.inr hl.le)
  have hθ_to_u : ∫ θ in (0 : ℝ)..Real.pi,
      Real.sin θ * (s * W₀ (Real.cos θ)) *
        (max (r ^ 2 * s ^ 2 * (1 - Real.cos θ ^ 2) - L₀) 0) ^ l =
      2 * s * ∫ u in (0 : ℝ)..1, g u := by
    have h1 : ∫ θ in (0 : ℝ)..Real.pi,
        Real.sin θ * (s * W₀ (Real.cos θ)) *
          (max (r ^ 2 * s ^ 2 * (1 - Real.cos θ ^ 2) - L₀) 0) ^ l =
        s * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * g (Real.cos θ) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      ext θ
      simp only [g]
      ring
    rw [h1, integral_sin_mul_comp_cos_even g hg_cont
      (fun u ↦ by simp [g, hW₀_even u])]
    ring
  rw [hθ_to_u]
  set K_L : ℝ → ℝ := fun L ↦
    polytropicAnsatz E₀ L₀ k l (Real.exp (μ r) * s) L * K₀ s L
  have hL_sub := integral_L_interval_subst hr hs_pos hL₀ hA_ge K_L
    (fun L hL ↦ by simp [K_L, polytropicAnsatz_eq_zero_of_le hl.ne' hL])
  rw [hL_sub]
  have hcongr_u : ∫ u in (0 : ℝ)..1,
      (2 * r ^ 2 * s ^ 2 * u) * K_L (r ^ 2 * s ^ 2 * (1 - u ^ 2)) =
      2 * r ^ 2 * s ^ 3 * (E₀ - Real.exp (μ r) * s) ^ k * ∫ u in (0 : ℝ)..1, g u := by
    rw [← intervalIntegral.integral_const_mul]
    simp only [intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu_sub := hK₀_subst s u hs_pos hu.1
    calc (2 * r ^ 2 * s ^ 2 * u) * K_L (r ^ 2 * s ^ 2 * (1 - u ^ 2))
        = (2 * r ^ 2 * s ^ 2) *
            polytropicAnsatz E₀ L₀ k l (Real.exp (μ r) * s) (r ^ 2 * s ^ 2 * (1 - u ^ 2)) *
            (u * K₀ s (r ^ 2 * s ^ 2 * (1 - u ^ 2))) := by
          simp only [K_L]
          ring
      _ = 2 * r ^ 2 * s ^ 3 * (E₀ - Real.exp (μ r) * s) ^ k * g u := by
          rw [hu_sub, polytropicAnsatz_def, ite_eq_left_iff.mpr (fun h ↦ absurd hE_le h)]
          simp only [g]
          ring
  rw [hcongr_u]
  ring

private theorem sqrt_radial_subst {r s u : ℝ} (hr : 0 < r) (hs : 0 < s) (hu : 0 < u) :
    Real.sqrt (s ^ 2 - r ^ 2 * s ^ 2 * (1 - u ^ 2) / r ^ 2) = s * u := by
  have hsub : s ^ 2 - r ^ 2 * s ^ 2 * (1 - u ^ 2) / r ^ 2 = (s * u) ^ 2 := by
    field_simp [hr.ne']
    ring
  rw [hsub, Real.sqrt_sq (mul_pos hs hu).le]

/-- Massless iterated `(s, L)` integral formula for `energyDensity` on the support region
`√L₀ < r E₀ e^{-μ(r)}`: for massless particles `ε(r, w, L) = √(w² + L / r²)`, the upper
`L`-limit is `r² s²` and the radial momentum Jacobian factor is `s² / √(s² - L / r²)`. -/
theorem energyDensity_eq_massless_iterated_integral {E₀ L₀ k l : ℝ} (hk : 0 ≤ k) (hl : 0 < l)
    (μ : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (hL₀ : 0 < L₀)
    (hgt : Real.sqrt L₀ < r * E₀ * Real.exp (-μ r)) :
    energyDensity (fun x w L ↦
      polytropicAnsatz E₀ L₀ k l (conservedEnergy μ x w L) L) r =
      (2 * Real.pi / r ^ 2) * ∫ s in (Real.sqrt L₀ / r)..(E₀ * Real.exp (-μ r)),
        ∫ L in L₀..(r ^ 2 * s ^ 2),
          polytropicAnsatz E₀ L₀ k l (Real.exp (μ r) * s) L *
            (s ^ 2 / Real.sqrt (s ^ 2 - L / r ^ 2)) := by
  rw [energyDensity_def]
  refine phaseSpaceIntegral_eq_iterated_s_L hk hl μ hr hL₀ hgt
    (fun w L ↦ particleEnergy r w L) (fun _ ↦ 1)
    (fun s L ↦ s ^ 2 / Real.sqrt (s ^ 2 - L / r ^ 2))
    (measurable_particleEnergy r)
    (fun s θ hs _ ↦ by rw [particleEnergy_polar hr.ne' hs.le θ, mul_one])
    continuous_const (fun _ ↦ rfl) fun s u hs hu ↦ ?_
  rw [sqrt_radial_subst hr hs hu]
  field_simp [hs.ne', hu.ne']

/-- Massless iterated `(s, L)` integral formula for `radialPressure` on the support region
`√L₀ < r E₀ e^{-μ(r)}`: for massless particles `ε(r, w, L) = √(w² + L / r²)`, the upper
`L`-limit is `r² s²` and the radial momentum factor is `√(s² - L / r²)`. -/
theorem radialPressure_eq_massless_iterated_integral {E₀ L₀ k l : ℝ} (hk : 0 ≤ k) (hl : 0 < l)
    (μ : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (hL₀ : 0 < L₀)
    (hgt : Real.sqrt L₀ < r * E₀ * Real.exp (-μ r)) :
    radialPressure (fun x w L ↦
      polytropicAnsatz E₀ L₀ k l (conservedEnergy μ x w L) L) r =
      (2 * Real.pi / r ^ 2) * ∫ s in (Real.sqrt L₀ / r)..(E₀ * Real.exp (-μ r)),
        ∫ L in L₀..(r ^ 2 * s ^ 2),
          polytropicAnsatz E₀ L₀ k l (Real.exp (μ r) * s) L *
            Real.sqrt (s ^ 2 - L / r ^ 2) := by
  rw [radialPressure_def]
  refine phaseSpaceIntegral_eq_iterated_s_L hk hl μ hr hL₀ hgt
    (fun w L ↦ w ^ 2 / particleEnergy r w L) (fun u ↦ u ^ 2)
    (fun s L ↦ Real.sqrt (s ^ 2 - L / r ^ 2))
    (measurable_w_sq_div_particleEnergy r)
    (fun s θ hs _ ↦ by
      rw [particleEnergy_polar hr.ne' hs.le θ]
      field_simp [hs.ne'])
    (continuous_pow 2) (fun u ↦ neg_sq u) fun s u hs hu ↦ ?_
  rw [sqrt_radial_subst hr hs hu]
  ring

end IteratedIntegrals

section PolynomialFactorizations

private theorem exists_poly_beta_shift (m k d : ℕ) (P : Polynomial ℝ)
    (hP_deg : P.natDegree = d) (hP_pos : ∀ y ≥ 0, 0 < P.eval y) :
    ∃ Q : Polynomial ℝ, Q.natDegree = d ∧ (∀ y ≥ 0, 0 < Q.eval y) ∧
      ∀ τ ≥ 0, ∫ y in (0 : ℝ)..τ, (τ - y) ^ m * y ^ k * P.eval y =
        τ ^ (m + k + 1) * Q.eval τ := by
  let w : ℕ → ℝ := fun i ↦ ∫ u in (0 : ℝ)..1, (1 - u) ^ m * u ^ (k + i)
  have hw_pos : ∀ i : ℕ, 0 < w i := by
    intro i
    refine intervalIntegral.integral_pos zero_lt_one ?_ ?_
      ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, by norm_num⟩
    · exact (by fun_prop : Continuous fun u : ℝ ↦ (1 - u) ^ m * u ^ (k + i)).continuousOn
    · intro u hu
      exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hu.2) m) (pow_nonneg hu.1.le (k + i))
  let Q : Polynomial ℝ :=
    ∑ i ∈ Finset.range (d + 1), Polynomial.C (P.coeff i * w i) * Polynomial.X ^ i
  have hQ_coeff : ∀ i : ℕ, Q.coeff i = if i < d + 1 then P.coeff i * w i else 0 := by
    intro i
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
  have hP_ne : P ≠ 0 := by
    intro h0
    have h0' := hP_pos 0 le_rfl
    simp [h0] at h0'
  have hQ_deg : Q.natDegree = d := by
    have hdeg_le : Q.natDegree ≤ d := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have hdeg_ge : d ≤ Q.natDegree := by
      refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hQ_coeff, ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.lt_succ_self d) h)]
      have hlc : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
      rw [hP_deg] at hlc
      exact mul_ne_zero hlc (hw_pos d).ne'
    exact le_antisymm hdeg_le hdeg_ge
  have hQ_eval : ∀ τ : ℝ,
      Q.eval τ = ∫ u in (0 : ℝ)..1, (1 - u) ^ m * u ^ k * P.eval (τ * u) := by
    intro τ
    have hP_expand : ∀ u : ℝ,
        P.eval (τ * u) = ∑ i ∈ Finset.range (d + 1), P.coeff i * τ ^ i * u ^ i := by
      intro u
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg.le)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow]
      ring
    have hint_sum : ∀ s : Finset ℕ,
        IntervalIntegrable
          (fun u : ℝ ↦ ∑ i ∈ s, P.coeff i * τ ^ i * ((1 - u) ^ m * u ^ (k + i))) volume 0 1 ∧
        (∫ u in (0 : ℝ)..1, ∑ i ∈ s, P.coeff i * τ ^ i * ((1 - u) ^ m * u ^ (k + i))) =
          ∑ i ∈ s, ∫ u in (0 : ℝ)..1, P.coeff i * τ ^ i * ((1 - u) ^ m * u ^ (k + i)) := by
      intro s
      refine Finset.induction_on s ⟨by simp, by simp⟩ fun a s ha ih ↦ ?_
      have ha_int : IntervalIntegrable
          (fun u : ℝ ↦ P.coeff a * τ ^ a * ((1 - u) ^ m * u ^ (k + a))) volume 0 1 :=
        (by fun_prop : Continuous fun u : ℝ ↦
          P.coeff a * τ ^ a * ((1 - u) ^ m * u ^ (k + a))).intervalIntegrable 0 1
      have hfun_eq : (fun u : ℝ ↦
          ∑ i ∈ insert a s, P.coeff i * τ ^ i * ((1 - u) ^ m * u ^ (k + i))) =
          (fun u : ℝ ↦ P.coeff a * τ ^ a * ((1 - u) ^ m * u ^ (k + a)) +
            ∑ i ∈ s, P.coeff i * τ ^ i * ((1 - u) ^ m * u ^ (k + i))) := by
        ext u
        simp [Finset.sum_insert ha]
      rw [hfun_eq]
      exact ⟨ha_int.add ih.1, by rw [intervalIntegral.integral_add ha_int ih.1, ih.2,
        Finset.sum_insert ha]⟩
    have hcongr : ∫ u in (0 : ℝ)..1, (1 - u) ^ m * u ^ k * P.eval (τ * u) =
        ∫ u in (0 : ℝ)..1,
          ∑ i ∈ Finset.range (d + 1), P.coeff i * τ ^ i * ((1 - u) ^ m * u ^ (k + i)) := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [hP_expand u, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_add]
      ring
    have hQ_sum : ∀ s : Finset ℕ,
        (∑ i ∈ s, Polynomial.C (P.coeff i * w i) * Polynomial.X ^ i).eval τ =
          ∑ i ∈ s, P.coeff i * w i * τ ^ i := by
      intro s
      refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ih]
    rw [hcongr, (hint_sum (Finset.range (d + 1))).2, hQ_sum (Finset.range (d + 1))]
    simp only [intervalIntegral.integral_const_mul, w]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  refine ⟨Q, hQ_deg, ?_, ?_⟩
  · intro τ hτ
    rw [hQ_eval τ]
    refine intervalIntegral.integral_pos zero_lt_one ?_ ?_
      ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, ?_⟩
    · exact ((by fun_prop : Continuous fun u : ℝ ↦ (1 - u) ^ m * u ^ k).mul
        ((Polynomial.continuous (p := P)).comp (continuous_const.mul continuous_id))).continuousOn
    · intro u (hu : u ∈ Ioc (0 : ℝ) 1)
      exact mul_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hu.2) m) (pow_nonneg hu.1.le k))
        (hP_pos (τ * u) (mul_nonneg hτ hu.1.le)).le
    · exact mul_pos (mul_pos (by norm_num) (by norm_num)) (hP_pos (τ * (1 / 2)) (by positivity))
  · intro τ hτ
    rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · simp
    · have hsub := intervalIntegral.integral_comp_mul_left
        (f := fun y : ℝ ↦ (τ - y) ^ m * y ^ k * P.eval y) (a := (0 : ℝ)) (b := 1) hτ_pos.ne'
      simp only [mul_zero, mul_one, smul_eq_mul] at hsub
      have hcongr : ∫ u in (0 : ℝ)..1, (τ - τ * u) ^ m * (τ * u) ^ k * P.eval (τ * u) =
          τ ^ (m + k) * ∫ u in (0 : ℝ)..1, (1 - u) ^ m * u ^ k * P.eval (τ * u) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        have hsub1 : τ - τ * u = τ * (1 - u) := by ring
        rw [hsub1, mul_pow, mul_pow, pow_add]
        ring
      calc ∫ y in (0 : ℝ)..τ, (τ - y) ^ m * y ^ k * P.eval y
          = τ * ∫ u in (0 : ℝ)..1, (τ - τ * u) ^ m * (τ * u) ^ k * P.eval (τ * u) := by
            rw [hsub, mul_inv_cancel_left₀ hτ_pos.ne']
        _ = τ * (τ ^ (m + k) * Q.eval τ) := by rw [hcongr, ← hQ_eval τ]
        _ = τ ^ (m + k + 1) * Q.eval τ := by
            rw [pow_succ']
            ring

private theorem exists_shifted_poly_beta (k m d : ℕ) (P : Polynomial ℝ)
    (hP_deg : P.natDegree = d) (hP_pos : ∀ y ≥ 0, 0 < P.eval y) :
    ∃ Q : Polynomial ℝ, Q.natDegree = d ∧ (∀ t ≥ 1, 0 < Q.eval t) ∧
      ∀ t ≥ 1, ∫ y in (0 : ℝ)..(t - 1), ((t - 1) - y) ^ k * y ^ m * P.eval y =
        (t - 1) ^ (k + m + 1) * Q.eval t := by
  obtain ⟨Q₁, hQ₁_deg, hQ₁_pos, hQ₁_int⟩ := exists_poly_beta_shift k m d P hP_deg hP_pos
  have hQ₁_ne : Q₁ ≠ 0 := by
    intro h0
    have h0' := hQ₁_pos 0 le_rfl
    simp [h0] at h0'
  let Q : Polynomial ℝ := Q₁.comp (Polynomial.X - Polynomial.C 1)
  have hQ_deg : Q.natDegree = d := by
    have hmul_lc : Q₁.leadingCoeff *
        (Polynomial.X - Polynomial.C (1 : ℝ)).leadingCoeff ^ Q₁.natDegree ≠ 0 := by
      rw [Polynomial.leadingCoeff_X_sub_C, one_pow, mul_one]
      exact Polynomial.leadingCoeff_ne_zero.mpr hQ₁_ne
    rw [Polynomial.natDegree_comp_eq_of_mul_ne_zero hmul_lc, Polynomial.natDegree_X_sub_C,
      mul_one, hQ₁_deg]
  refine ⟨Q, hQ_deg, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simp only [Q, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact hQ₁_pos (t - 1) (sub_nonneg.mpr ht)
  · rw [hQ₁_int (t - 1) (sub_nonneg.mpr ht)]
    simp [Q, Polynomial.eval_comp]

private theorem rpow_nat_add_five_div_two_eq {L₀ r : ℝ} (hL₀ : 0 < L₀) (hr : 0 < r) (j : ℕ) :
    (L₀ / r ^ 2) ^ ((j : ℝ) + 5 / 2) = (Real.sqrt L₀ / r) ^ (2 * j + 5) := by
  have h1 : L₀ ^ ((j : ℝ) + 5 / 2) = (Real.sqrt L₀) ^ (2 * j + 5) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (L₀ ^ ((1 : ℝ) / 2)) (2 * j + 5),
      ← Real.rpow_mul hL₀.le]
    congr 1
    push_cast
    ring
  have h2 : (r ^ 2) ^ ((j : ℝ) + 5 / 2) = r ^ (2 * j + 5) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, ← Real.rpow_natCast r (2 * j + 5)]
    congr 1
    push_cast
    ring
  rw [Real.div_rpow hL₀.le (sq_nonneg r), h1, h2, div_pow]

private theorem integral_affine_shift {s₀ t : ℝ} (hs₀ : s₀ ≠ 0) (g : ℝ → ℝ) :
    ∫ s in s₀..(s₀ * t), g s = s₀ * ∫ y in (0 : ℝ)..(t - 1), g (s₀ * (1 + y)) := by
  have h1 := intervalIntegral.integral_comp_mul_left
    (f := fun u ↦ g (s₀ + u)) (a := (0 : ℝ)) (b := t - 1) hs₀
  have h2 := intervalIntegral.integral_comp_add_right
    (f := g) (a := (0 : ℝ)) (b := s₀ * (t - 1)) s₀
  simp only [mul_zero, zero_add, smul_eq_mul] at h1 h2
  have hB : s₀ * (t - 1) + s₀ = s₀ * t := by ring
  rw [hB] at h2
  calc ∫ s in s₀..(s₀ * t), g s
      = ∫ u in (0 : ℝ)..(s₀ * (t - 1)), g (u + s₀) := h2.symm
    _ = ∫ u in (0 : ℝ)..(s₀ * (t - 1)), g (s₀ + u) :=
        intervalIntegral.integral_congr fun u _ ↦ by rw [add_comm]
    _ = s₀ * ∫ y in (0 : ℝ)..(t - 1), g (s₀ + s₀ * y) := by
        rw [h1, mul_inv_cancel_left₀ hs₀]
    _ = s₀ * ∫ y in (0 : ℝ)..(t - 1), g (s₀ * (1 + y)) := by
        congr 1
        exact intervalIntegral.integral_congr fun y _ ↦ by ring_nf

private noncomputable def radialKernelPoly (m d_rem : ℕ) : Polynomial ℝ :=
  (Polynomial.X + Polynomial.C 2) ^ m * (Polynomial.X + Polynomial.C 1) ^ d_rem

private theorem natDegree_radialKernelPoly (m d_rem : ℕ) :
    (radialKernelPoly m d_rem).natDegree = m + d_rem := by
  dsimp only [radialKernelPoly]
  have hm1 : ((Polynomial.X + Polynomial.C (2 : ℝ)) ^ m).Monic :=
    (Polynomial.monic_X_add_C 2).pow m
  have hm2 : ((Polynomial.X + Polynomial.C (1 : ℝ)) ^ d_rem).Monic :=
    (Polynomial.monic_X_add_C 1).pow d_rem
  have hlc_ne : ((Polynomial.X + Polynomial.C (2 : ℝ)) ^ m).leadingCoeff *
      ((Polynomial.X + Polynomial.C (1 : ℝ)) ^ d_rem).leadingCoeff ≠ 0 := by
    rw [hm1.leadingCoeff, hm2.leadingCoeff]
    norm_num
  rw [Polynomial.natDegree_mul' hlc_ne]
  simp

private theorem eval_pos_radialKernelPoly (m d_rem : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    0 < (radialKernelPoly m d_rem).eval y := by
  simp only [radialKernelPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C]
  positivity

private theorem radial_moment_poly_integral {E₀ L₀ : ℝ} (hL₀ : 0 < L₀)
    (k j m d_rem : ℕ) (hdeg_bal : 2 * m + d_rem = 2 * j + 4)
    (μ : ℝ → ℝ) {r : ℝ} (hr : 0 < r)
    (hgt : Real.sqrt L₀ < r * E₀ * Real.exp (-μ r)) :
    let t := r * E₀ * Real.exp (-μ r) / Real.sqrt L₀
    ∫ s in (Real.sqrt L₀ / r)..(E₀ * Real.exp (-μ r)),
        s ^ 3 * (E₀ - Real.exp (μ r) * s) ^ k *
          (r * s) ^ (2 * j + 1) * (1 - L₀ / (r ^ 2 * s ^ 2)) ^ m =
      E₀ ^ k * r ^ (2 * j + 1) * (L₀ / r ^ 2) ^ ((j : ℝ) + 5 / 2) * (1 / t ^ k) *
        ∫ y in (0 : ℝ)..(t - 1),
          ((t - 1) - y) ^ k * y ^ m * (radialKernelPoly m d_rem).eval y := by
  set s₀ := Real.sqrt L₀ / r
  set B := E₀ * Real.exp (-μ r)
  set t := r * E₀ * Real.exp (-μ r) / Real.sqrt L₀
  have hsqrtL_pos : 0 < Real.sqrt L₀ := Real.sqrt_pos.mpr hL₀
  have hs₀_pos : 0 < s₀ := div_pos hsqrtL_pos hr
  have ht_gt : 1 < t := (one_lt_div hsqrtL_pos).mpr hgt
  have hB_eq : B = s₀ * t := by
    simp only [s₀, B, t]
    field_simp [hr.ne', hsqrtL_pos.ne']
  have hs02 : L₀ = r ^ 2 * s₀ ^ 2 := by
    simp only [s₀, div_pow, Real.sq_sqrt hL₀.le]
    field_simp [hr.ne']
  have hE₀_eq : E₀ = Real.exp (μ r) * s₀ * t := by
    rw [mul_assoc (Real.exp (μ r)), ← hB_eq, ← exp_mul_exp_neg_mul]
  rw [hB_eq, integral_affine_shift hs₀_pos.ne']
  have hcongr : ∫ y in (0 : ℝ)..(t - 1),
      (s₀ * (1 + y)) ^ 3 * (E₀ - Real.exp (μ r) * (s₀ * (1 + y))) ^ k *
        (r * (s₀ * (1 + y))) ^ (2 * j + 1) *
        (1 - L₀ / (r ^ 2 * (s₀ * (1 + y)) ^ 2)) ^ m =
      E₀ ^ k * (1 / t ^ k) * r ^ (2 * j + 1) * s₀ ^ (2 * j + 4) *
        ∫ y in (0 : ℝ)..(t - 1),
          ((t - 1) - y) ^ k * y ^ m * (radialKernelPoly m d_rem).eval y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le (sub_nonneg.mpr ht_gt.le)] at hy
    have h1y_ne : 1 + y ≠ 0 := by linarith [hy.1]
    have hE_diff : E₀ - Real.exp (μ r) * (s₀ * (1 + y)) = (E₀ / t) * ((t - 1) - y) := by
      have hEt : E₀ / t = Real.exp (μ r) * s₀ := by
        rw [div_eq_iff (by positivity : t ≠ 0), hE₀_eq]
      rw [hEt, hE₀_eq]
      ring
    have hE_pow : (E₀ - Real.exp (μ r) * (s₀ * (1 + y))) ^ k =
        E₀ ^ k * (1 / t ^ k) * ((t - 1) - y) ^ k := by
      rw [hE_diff, mul_pow, div_pow]
      ring
    have hL_diff : 1 - L₀ / (r ^ 2 * (s₀ * (1 + y)) ^ 2) = (y * (y + 2)) / (1 + y) ^ 2 := by
      rw [hs02]
      field_simp [hr.ne', hs₀_pos.ne', h1y_ne]
      ring
    have hL_pow : (1 - L₀ / (r ^ 2 * (s₀ * (1 + y)) ^ 2)) ^ m =
        y ^ m * (y + 2) ^ m / (1 + y) ^ (2 * m) := by
      rw [hL_diff, div_pow, mul_pow, ← pow_mul]
    have hrs_pow : (r * (s₀ * (1 + y))) ^ (2 * j + 1) =
        r ^ (2 * j + 1) * s₀ ^ (2 * j + 1) * (1 + y) ^ (2 * j + 1) := by
      rw [mul_pow, mul_pow, ← mul_assoc]
    have hs3_pow : (s₀ * (1 + y)) ^ 3 = s₀ ^ 3 * (1 + y) ^ 3 := by rw [mul_pow]
    have hP_y : (radialKernelPoly m d_rem).eval y = (y + 2) ^ m * (1 + y) ^ d_rem := by
      simp only [radialKernelPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C]
      ring
    have h1y_pow : (1 + y) ^ 3 * (1 + y) ^ (2 * j + 1) / (1 + y) ^ (2 * m) =
        (1 + y) ^ d_rem := by
      have h1 : (1 + y) ^ 3 * (1 + y) ^ (2 * j + 1) =
          (1 + y) ^ (2 * m) * (1 + y) ^ d_rem := by
        rw [← pow_add, ← pow_add, show 3 + (2 * j + 1) = 2 * j + 4 by ring, ← hdeg_bal]
      rw [h1, mul_div_cancel_left₀ _ (pow_ne_zero (2 * m) h1y_ne)]
    rw [hs3_pow, hE_pow, hrs_pow, hL_pow, hP_y]
    calc s₀ ^ 3 * (1 + y) ^ 3 * (E₀ ^ k * (1 / t ^ k) * ((t - 1) - y) ^ k) *
          (r ^ (2 * j + 1) * s₀ ^ (2 * j + 1) * (1 + y) ^ (2 * j + 1)) *
          (y ^ m * (y + 2) ^ m / (1 + y) ^ (2 * m))
        = (E₀ ^ k * (1 / t ^ k) * r ^ (2 * j + 1) * (s₀ ^ 3 * s₀ ^ (2 * j + 1))) *
            (((t - 1) - y) ^ k * y ^ m * (y + 2) ^ m) *
            ((1 + y) ^ 3 * (1 + y) ^ (2 * j + 1) / (1 + y) ^ (2 * m)) := by ring
      _ = (E₀ ^ k * (1 / t ^ k) * r ^ (2 * j + 1) * s₀ ^ (2 * j + 4)) *
            (((t - 1) - y) ^ k * y ^ m * (y + 2) ^ m) * (1 + y) ^ d_rem := by
          rw [← pow_add, show 3 + (2 * j + 1) = 2 * j + 4 by ring, h1y_pow]
      _ = (E₀ ^ k * (1 / t ^ k) * r ^ (2 * j + 1) * s₀ ^ (2 * j + 4)) *
            (((t - 1) - y) ^ k * y ^ m * ((y + 2) ^ m * (1 + y) ^ d_rem)) := by ring
  rw [hcongr, rpow_nat_add_five_div_two_eq hL₀ hr j]
  change s₀ * (E₀ ^ k * (1 / t ^ k) * r ^ (2 * j + 1) * s₀ ^ (2 * j + 4) * _) =
    E₀ ^ k * r ^ (2 * j + 1) * s₀ ^ (2 * j + 5) * (1 / t ^ k) * _
  rw [show 2 * j + 5 = (2 * j + 4) + 1 by ring, pow_succ]
  ring

/-- General polytropic energy density factorization for `k, j ∈ ℕ` (`l = j + 1 / 2`): there exist
a positive constant `c > 0` and a polynomial `Q : Polynomial ℝ` of exact degree `j + 3` strictly
positive on `[1, ∞)` such that for all `E₀ > 0`, `L₀ > 0`, `μ : ℝ → ℝ`, and `r > 0`, `ρ(r) = 0`
when `r E₀ e^{-μ(r)} ≤ √L₀`, while for `√L₀ < r E₀ e^{-μ(r)}` with
`t = r E₀ e^{-μ(r)} / √L₀`,
`ρ(r) = c * E₀ ^ k * r ^ (2 * j + 1) * (L₀ / r ^ 2) ^ ((j : ℝ) + 5 / 2) * (1 / t ^ k) *`
`(t - 1) ^ (k + j + 2) * Q.eval t`. -/
theorem energyDensity_polytropic_general (k j : ℕ) :
    ∃ (c : ℝ) (Q : Polynomial ℝ), 0 < c ∧ Q.natDegree = j + 3 ∧ (∀ t ≥ 1, 0 < Q.eval t) ∧
      ∀ {E₀ L₀ : ℝ}, 0 < E₀ → 0 < L₀ → ∀ (μ : ℝ → ℝ) {r : ℝ}, 0 < r →
        energyDensity (fun s w L ↦
          polytropicAnsatz E₀ L₀ k ((j : ℝ) + 1 / 2) (conservedEnergy μ s w L) L) r =
          if r * E₀ * Real.exp (-μ r) ≤ Real.sqrt L₀ then 0
          else
            let t := r * E₀ * Real.exp (-μ r) / Real.sqrt L₀
            c * E₀ ^ k * r ^ (2 * j + 1) * (L₀ / r ^ 2) ^ ((j : ℝ) + 5 / 2) *
              (1 / t ^ k) * (t - 1) ^ (k + j + 2) * Q.eval t := by
  have hP_deg : (radialKernelPoly (j + 1) 2).natDegree = j + 3 :=
    natDegree_radialKernelPoly (j + 1) 2
  obtain ⟨Q, hQ_deg, hQ_pos, hQ_int⟩ := exists_shifted_poly_beta k (j + 1) (j + 3)
    (radialKernelPoly (j + 1) 2) hP_deg fun _ hy ↦ eval_pos_radialKernelPoly (j + 1) 2 hy
  refine ⟨2 * Real.pi * halfIntBeta j, Q, mul_pos Real.two_pi_pos (halfIntBeta_pos j).1,
    hQ_deg, hQ_pos, ?_⟩
  intro E₀ L₀ _ hL₀ μ r hr
  split_ifs with hle
  · exact energyDensity_polytropic_eq_zero (by positivity) μ hr hle
  · have hgt : Real.sqrt L₀ < r * E₀ * Real.exp (-μ r) := lt_of_not_ge hle
    rw [energyDensity_def, phaseSpaceIntegral_general_eval hL₀ k j μ hr hgt
      (fun w L ↦ particleEnergy r w L) (fun s _ ↦ s) (measurable_particleEnergy r)
      (fun s θ hs _ ↦ particleEnergy_polar hr.ne' hs.le θ) continuous_fst]
    have hpull : ∫ s in (Real.sqrt L₀ / r)..(E₀ * Real.exp (-μ r)),
        s ^ 2 * (E₀ - Real.exp (μ r) * s) ^ k *
          ((r * s) ^ (2 * j + 1) * (1 - L₀ / (r ^ 2 * s ^ 2)) ^ (j + 1) *
            ∫ v in (-1 : ℝ)..1, s * (1 - v ^ 2) ^ j * Real.sqrt (1 - v ^ 2)) =
        halfIntBeta j * ∫ s in (Real.sqrt L₀ / r)..(E₀ * Real.exp (-μ r)),
          s ^ 3 * (E₀ - Real.exp (μ r) * s) ^ k *
            (r * s) ^ (2 * j + 1) * (1 - L₀ / (r ^ 2 * s ^ 2)) ^ (j + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hv_eq : ∫ v in (-1 : ℝ)..1, s * (1 - v ^ 2) ^ j * Real.sqrt (1 - v ^ 2) =
          s * halfIntBeta j := by
        rw [halfIntBeta_def, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hv_eq]
      ring
    set t := r * E₀ * Real.exp (-μ r) / Real.sqrt L₀
    have ht_ge : 1 ≤ t := ((one_lt_div (Real.sqrt_pos.mpr hL₀)).mpr hgt).le
    rw [hpull, radial_moment_poly_integral hL₀ k j (j + 1) 2 (by omega) μ hr hgt,
      hQ_int t ht_ge]
    have hexp_eq : k + (j + 1) + 1 = k + j + 2 := by omega
    rw [hexp_eq]
    have hpre : (Real.pi / r ^ 2) * (2 * r ^ 2) = 2 * Real.pi := by field_simp [hr.ne']
    calc (Real.pi / r ^ 2) * (2 * r ^ 2 * (halfIntBeta j *
          (E₀ ^ k * r ^ (2 * j + 1) * (L₀ / r ^ 2) ^ ((j : ℝ) + 5 / 2) * (1 / t ^ k) *
            ((t - 1) ^ (k + j + 2) * Q.eval t))))
        = ((Real.pi / r ^ 2) * (2 * r ^ 2)) * (halfIntBeta j *
            (E₀ ^ k * r ^ (2 * j + 1) * (L₀ / r ^ 2) ^ ((j : ℝ) + 5 / 2) * (1 / t ^ k) *
              ((t - 1) ^ (k + j + 2) * Q.eval t))) := by ring
      _ = 2 * Real.pi * halfIntBeta j * E₀ ^ k * r ^ (2 * j + 1) *
            (L₀ / r ^ 2) ^ ((j : ℝ) + 5 / 2) * (1 / t ^ k) *
            (t - 1) ^ (k + j + 2) * Q.eval t := by
          rw [hpre]
          ring

/-- General polytropic radial pressure factorization for `k, j ∈ ℕ` (`l = j + 1 / 2`): there exist
a positive constant `c > 0` and a polynomial `Q : Polynomial ℝ` of exact degree `j + 2` strictly
positive on `[1, ∞)` such that for all `E₀ > 0`, `L₀ > 0`, `μ : ℝ → ℝ`, and `r > 0`, `p(r) = 0`
when `r E₀ e^{-μ(r)} ≤ √L₀`, while for `√L₀ < r E₀ e^{-μ(r)}` with
`t = r E₀ e^{-μ(r)} / √L₀`,
`p(r) = c * E₀ ^ k * r ^ (2 * j + 1) * (L₀ / r ^ 2) ^ ((j : ℝ) + 5 / 2) * (1 / t ^ k) *`
`(t - 1) ^ (k + j + 3) * Q.eval t`. -/
theorem radialPressure_polytropic_general (k j : ℕ) :
    ∃ (c : ℝ) (Q : Polynomial ℝ), 0 < c ∧ Q.natDegree = j + 2 ∧ (∀ t ≥ 1, 0 < Q.eval t) ∧
      ∀ {E₀ L₀ : ℝ}, 0 < E₀ → 0 < L₀ → ∀ (μ : ℝ → ℝ) {r : ℝ}, 0 < r →
        radialPressure (fun s w L ↦
          polytropicAnsatz E₀ L₀ k ((j : ℝ) + 1 / 2) (conservedEnergy μ s w L) L) r =
          if r * E₀ * Real.exp (-μ r) ≤ Real.sqrt L₀ then 0
          else
            let t := r * E₀ * Real.exp (-μ r) / Real.sqrt L₀
            c * E₀ ^ k * r ^ (2 * j + 1) * (L₀ / r ^ 2) ^ ((j : ℝ) + 5 / 2) *
              (1 / t ^ k) * (t - 1) ^ (k + j + 3) * Q.eval t := by
  have hP_deg : (radialKernelPoly (j + 2) 0).natDegree = j + 2 :=
    natDegree_radialKernelPoly (j + 2) 0
  obtain ⟨Q, hQ_deg, hQ_pos, hQ_int⟩ := exists_shifted_poly_beta k (j + 2) (j + 2)
    (radialKernelPoly (j + 2) 0) hP_deg fun _ hy ↦ eval_pos_radialKernelPoly (j + 2) 0 hy
  refine ⟨2 * Real.pi * halfIntBetaWeighted j, Q,
    mul_pos Real.two_pi_pos (halfIntBeta_pos j).2, hQ_deg, hQ_pos, ?_⟩
  intro E₀ L₀ _ hL₀ μ r hr
  split_ifs with hle
  · exact radialPressure_polytropic_eq_zero (by positivity) μ hr hle
  · have hgt : Real.sqrt L₀ < r * E₀ * Real.exp (-μ r) := lt_of_not_ge hle
    rw [radialPressure_def, phaseSpaceIntegral_general_eval hL₀ k j μ hr hgt
      (fun w L ↦ w ^ 2 / particleEnergy r w L) (fun s u ↦ s * u ^ 2)
      (measurable_w_sq_div_particleEnergy r)
      (fun s θ hs _ ↦ by
        rw [particleEnergy_polar hr.ne' hs.le θ]
        field_simp [hs.ne'])
      (by fun_prop)]
    have hs₀_pos : 0 < Real.sqrt L₀ / r := div_pos (Real.sqrt_pos.mpr hL₀) hr
    have hs₀_lt_B : Real.sqrt L₀ / r < E₀ * Real.exp (-μ r) :=
      (div_lt_iff₀ hr).mpr (by linarith)
    have hpull : ∫ s in (Real.sqrt L₀ / r)..(E₀ * Real.exp (-μ r)),
        s ^ 2 * (E₀ - Real.exp (μ r) * s) ^ k *
          ((r * s) ^ (2 * j + 1) * (1 - L₀ / (r ^ 2 * s ^ 2)) ^ (j + 1) *
            ∫ v in (-1 : ℝ)..1,
              (s * (Real.sqrt (1 - L₀ / (r ^ 2 * s ^ 2)) * v) ^ 2) *
                (1 - v ^ 2) ^ j * Real.sqrt (1 - v ^ 2)) =
        halfIntBetaWeighted j * ∫ s in (Real.sqrt L₀ / r)..(E₀ * Real.exp (-μ r)),
          s ^ 3 * (E₀ - Real.exp (μ r) * s) ^ k *
            (r * s) ^ (2 * j + 1) * (1 - L₀ / (r ^ 2 * s ^ 2)) ^ (j + 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hs₀_lt_B.le] at hs
      have ha_nn : 0 ≤ 1 - L₀ / (r ^ 2 * s ^ 2) := by
        have hA_ge : L₀ ≤ r ^ 2 * s ^ 2 := le_sq_mul_sq_of_div_le hL₀.le hr hs.1
        have hs_pos : 0 < s := lt_of_lt_of_le hs₀_pos hs.1
        have hrs_pos : 0 < r ^ 2 * s ^ 2 := mul_pos (sq_pos_of_pos hr) (sq_pos_of_pos hs_pos)
        rwa [sub_nonneg, div_le_one hrs_pos]
      have hv_eq : ∫ v in (-1 : ℝ)..1,
          (s * (Real.sqrt (1 - L₀ / (r ^ 2 * s ^ 2)) * v) ^ 2) *
            (1 - v ^ 2) ^ j * Real.sqrt (1 - v ^ 2) =
          s * (1 - L₀ / (r ^ 2 * s ^ 2)) * halfIntBetaWeighted j := by
        rw [halfIntBetaWeighted_def, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun v _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt ha_nn]
        ring
      rw [hv_eq, pow_succ]
      ring
    set t := r * E₀ * Real.exp (-μ r) / Real.sqrt L₀
    have ht_ge : 1 ≤ t := ((one_lt_div (Real.sqrt_pos.mpr hL₀)).mpr hgt).le
    rw [hpull, radial_moment_poly_integral hL₀ k j (j + 2) 0 (by omega) μ hr hgt,
      hQ_int t ht_ge]
    have hexp_eq : k + (j + 2) + 1 = k + j + 3 := by omega
    rw [hexp_eq]
    have hpre : (Real.pi / r ^ 2) * (2 * r ^ 2) = 2 * Real.pi := by field_simp [hr.ne']
    calc (Real.pi / r ^ 2) * (2 * r ^ 2 * (halfIntBetaWeighted j *
          (E₀ ^ k * r ^ (2 * j + 1) * (L₀ / r ^ 2) ^ ((j : ℝ) + 5 / 2) * (1 / t ^ k) *
            ((t - 1) ^ (k + j + 3) * Q.eval t))))
        = ((Real.pi / r ^ 2) * (2 * r ^ 2)) * (halfIntBetaWeighted j *
            (E₀ ^ k * r ^ (2 * j + 1) * (L₀ / r ^ 2) ^ ((j : ℝ) + 5 / 2) * (1 / t ^ k) *
              ((t - 1) ^ (k + j + 3) * Q.eval t))) := by ring
      _ = 2 * Real.pi * halfIntBetaWeighted j * E₀ ^ k * r ^ (2 * j + 1) *
            (L₀ / r ^ 2) ^ ((j : ℝ) + 5 / 2) * (1 / t ^ k) *
            (t - 1) ^ (k + j + 3) * Q.eval t := by
          rw [hpre]
          ring

end PolynomialFactorizations

end Papers.arxiv_2102_08170
