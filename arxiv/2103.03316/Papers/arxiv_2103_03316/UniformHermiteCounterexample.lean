module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramakrishna Tipireddy, Panos Stinis,
   Alexandre M. Tartakovsky, "Time-dependent stochastic basis adaptation for uncertainty
   quantification", arXiv:2103.03316 (v1, 2021-03-04), https://arxiv.org/abs/2103.03316.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Uniform Distribution vs. Hermite Polynomial Orthonormality (`arXiv:2103.03316`, §2.1)

Formal counterexamples and non-vacuity witnesses (under standard Lean axioms) documenting the
Section 2.1 exposition discrepancy (`main.tex`, `arXiv:2103.03316v1`, Eq. (3) and Eq. (8), lines
88, 95–98, 107, and 120–124) between uniform input random variables, Gaussianity of `g`, and
$L^2$-orthonormality of probabilists' Hermite polynomials:

- On `[-1, 1]`, the degree-1 Hermite polynomial `H_1(x) = x` has squared `L^2` norm `1 / 3 ≠ 1`
  (`integral_uniform_hermiteOne_sq_ne_one`).
- Even on the zero-mean unit-variance uniform interval `[-√3, √3]`, where `E[ξ] = 0` and
  `E[ξ^2] = 1` both hold (`exists_zeroMean_unitVar_uniform_law`), the normalized degree-2 Hermite
  polynomial `(x^2 - 1) / √2` has squared `L^2` norm `2 / 5 ≠ 1`
  (`integral_unitVarUniform_hermiteTwo_sq_ne_one`).
- No non-degenerate uniform interval `[a, b]` (`a < b`), uniform probability measure
  `P = (ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b)`, or `M`-dimensional i.i.d.
  uniform product measure `Measure.pi (fun _ : Fin M ↦ P)` (`M ≥ 1`) makes the normalized
  multivariate probabilists' Hermite polynomials orthonormal (`not_orthonormal_hermite_uniform`,
  `not_orthonormal_hermite_uniform_measure`, `not_orthonormal_mvHermite_uniform_pi`).
- Any bounded random variable—in particular any finite KL linear combination of bounded uniform
  variables `ξ_i ∈ [a, b]`—cannot follow a non-degenerate Gaussian law `gaussianReal m v` with
  `v ≠ 0` (`not_gaussian_bounded`, `not_gaussian_truncatedKL_uniform`).

## Main declarations

- `Papers.arxiv_2103_03316.integral_uniform_hermiteOne_sq_ne_one`
- `Papers.arxiv_2103_03316.integral_unitVarUniform_hermiteTwo_sq_ne_one`
- `Papers.arxiv_2103_03316.exists_zeroMean_unitVar_uniform_law`
- `Papers.arxiv_2103_03316.not_orthonormal_hermite_uniform`
- `Papers.arxiv_2103_03316.not_orthonormal_hermite_uniform_measure`
- `Papers.arxiv_2103_03316.not_orthonormal_mvHermite_uniform_pi`
- `Papers.arxiv_2103_03316.not_gaussian_bounded`
- `Papers.arxiv_2103_03316.not_gaussian_truncatedKL_uniform`
-/

public section

open MeasureTheory Polynomial ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2103_03316

private theorem aeval_hermite_one (x : ℝ) : aeval x (hermite 1) = x := by
  simp

private theorem norm_hermite_two_sq (x : ℝ) :
    (aeval x (hermite 2) / Real.sqrt (Nat.factorial 2 : ℝ)) ^ 2 =
      (1 / 2 : ℝ) * x ^ 4 - x ^ 2 + 1 / 2 := by
  have hpol : aeval x (hermite 2) = x ^ 2 - 1 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Polynomial.hermite_succ]
    simp [sq]
  have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num
  rw [hpol, hfac, div_pow, Real.sq_sqrt (by norm_num)]
  ring

private theorem intervalIntegral_symm_hermiteTwo_sq {b : ℝ} (hb : b ≠ 0) :
    (b - -b)⁻¹ *
        ∫ x in (-b)..b, (aeval x (hermite 2) / Real.sqrt (Nat.factorial 2 : ℝ)) ^ 2 =
      (b ^ 4 / 5 - 2 * b ^ 2 / 3 + 1) / 2 := by
  simp_rw [norm_hermite_two_sq]
  have hInt1 : IntervalIntegrable (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 4) volume (-b) b :=
    (continuous_const.mul (continuous_pow 4)).intervalIntegrable _ _
  have hInt2 : IntervalIntegrable (fun x : ℝ ↦ x ^ 2) volume (-b) b :=
    (continuous_pow 2).intervalIntegrable _ _
  have hInt3 : IntervalIntegrable (fun _ : ℝ ↦ (1 / 2 : ℝ)) volume (-b) b :=
    continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hInt1.sub hInt2) hInt3,
    intervalIntegral.integral_sub hInt1 hInt2,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow,
    intervalIntegral.integral_const, smul_eq_mul]
  push_cast
  have h2b : b - -b ≠ 0 := by
    intro h
    apply hb
    linarith
  field_simp [h2b, hb]
  ring

private theorem integral_uniformMeasure_eq (a b : ℝ) (hab : a < b) (f : ℝ → ℝ) :
    ∫ x, f x ∂((ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b)) =
      (b - a)⁻¹ * ∫ x in a..b, f x := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  rw [integral_smul_measure, ← ENNReal.ofReal_inv_of_pos hpos,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le), smul_eq_mul,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab.le]

/-- Under the uniform probability measure on `[-1, 1]` (density `1/2` with respect to Lebesgue
measure), the degree-1 Hermite polynomial `H_1(x) = x` has squared `L^2` norm `1/3 ≠ 1`,
documenting the Section 2.1 discrepancy between uniform input variables (line 107) and
orthonormal Hermite polynomials (lines 120–124). -/
theorem integral_uniform_hermiteOne_sq_ne_one :
    (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..(1 : ℝ), (aeval x (hermite 1)) ^ 2 ≠ 1 := by
  simp_rw [aeval_hermite_one]
  rw [integral_pow]
  norm_num

/-- Even when rescaled to the unit-variance zero-mean uniform distribution on `[-√3, √3]`
(density `1 / (2 √3)`, which satisfies `E[ξ] = 0` and `E[ξ^2] = 1`), the normalized degree-2
probabilists' Hermite polynomial `(x^2 - 1) / √2` has squared `L^2` norm `2 / 5 ≠ 1`, confirming
that multivariate Hermite polynomials cannot be orthonormal under any uniform input law. -/
theorem integral_unitVarUniform_hermiteTwo_sq_ne_one :
    (1 / (2 * Real.sqrt 3)) *
      ∫ x in (-Real.sqrt 3)..(Real.sqrt 3),
        ((aeval x (hermite 2)) / Real.sqrt (Nat.factorial 2 : ℝ)) ^ 2 ≠ 1 := by
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h2b : (1 / (2 * Real.sqrt 3) : ℝ) = (Real.sqrt 3 - -Real.sqrt 3)⁻¹ := by
    field_simp [hs3]
    ring
  rw [h2b, intervalIntegral_symm_hermiteTwo_sq hs3]
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs4 : Real.sqrt 3 ^ 4 = 9 := by
    calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hs2]; norm_num
  rw [hs4, hs2]
  norm_num

/-- Standing-hypothesis non-vacuity witness for `not_orthonormal_hermite_uniform`: for
`a = -√3` and `b = √3`, the interval is non-degenerate (`a < b`) and the uniform law on `[a, b]`
has zero mean `(b - a)⁻¹ * ∫ x in a..b, x = 0` and unit variance
`(b - a)⁻¹ * ∫ x in a..b, x ^ 2 = 1`, yet the normalized degree-2 Hermite polynomial fails unit
second moment. -/
theorem exists_zeroMean_unitVar_uniform_law :
    let a : ℝ := -Real.sqrt 3
    let b : ℝ := Real.sqrt 3
    a < b ∧
      (b - a)⁻¹ * ∫ x in a..b, x = 0 ∧
      (b - a)⁻¹ * ∫ x in a..b, x ^ 2 = 1 ∧
      (b - a)⁻¹ * ∫ x in a..b,
        (aeval x (hermite 2) / Real.sqrt (Nat.factorial 2 : ℝ)) ^ 2 ≠ 1 := by
  dsimp only
  have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs_ne : Real.sqrt 3 ≠ 0 := hs_pos.ne'
  have h2s_ne : Real.sqrt 3 - -Real.sqrt 3 ≠ 0 := by linarith
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · rw [integral_id]
    field_simp [h2s_ne]
    ring
  · rw [integral_pow]
    push_cast
    have hval :
        (Real.sqrt 3 - -Real.sqrt 3)⁻¹ *
            ((Real.sqrt 3 ^ (2 + 1) - (-Real.sqrt 3) ^ (2 + 1)) / (2 + 1)) =
          Real.sqrt 3 ^ 2 / 3 := by
      field_simp [h2s_ne, hs_ne]
      ring
    rw [hval, hs2]
    norm_num
  · have h2b : (Real.sqrt 3 - -Real.sqrt 3)⁻¹ = (1 / (2 * Real.sqrt 3) : ℝ) := by
      field_simp [hs_ne]
      ring
    rw [h2b]
    exact integral_unitVarUniform_hermiteTwo_sq_ne_one

/-- For any non-degenerate interval `[a, b]` with `a < b`, the uniform probability distribution on
`[a, b]` cannot simultaneously satisfy zero mean and unit `L^2` norm for `H_1` together with unit
`L^2` norm for the normalized degree-2 probabilists' Hermite polynomial `H_2 / √(2!)`. -/
theorem not_orthonormal_hermite_uniform (a b : ℝ) (hab : a < b) :
    ¬ ((b - a)⁻¹ * ∫ x in a..b, aeval x (hermite 1) = 0 ∧
      (b - a)⁻¹ * ∫ x in a..b, (aeval x (hermite 1)) ^ 2 = 1 ∧
      (b - a)⁻¹ * ∫ x in a..b,
        (aeval x (hermite 2) / Real.sqrt (Nat.factorial 2 : ℝ)) ^ 2 = 1) := by
  rintro ⟨h1mean, h1sq, h2sq⟩
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  simp_rw [aeval_hermite_one] at h1mean h1sq
  have ha_eq : a = -b := by
    have hmean_eval : (b - a)⁻¹ * ∫ x in a..b, x = (b + a) / 2 := by
      rw [integral_id]
      field_simp [hba]
      ring
    rw [hmean_eval] at h1mean
    linarith
  subst ha_eq
  have hb_pos : 0 < b := by linarith
  have hb_ne : b ≠ 0 := hb_pos.ne'
  have h2b_ne : b - -b ≠ 0 := by linarith
  have hb_sq : b ^ 2 = 3 := by
    have hsq_eval : (b - -b)⁻¹ * ∫ x in (-b)..b, x ^ 2 = b ^ 2 / 3 := by
      rw [integral_pow]
      push_cast
      field_simp [h2b_ne, hb_ne]
      ring
    rw [hsq_eval] at h1sq
    linarith
  rw [intervalIntegral_symm_hermiteTwo_sq hb_ne] at h2sq
  have hb4 : b ^ 4 = 9 := by
    calc b ^ 4 = (b ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hb_sq]; norm_num
  rw [hb4, hb_sq] at h2sq
  norm_num at h2sq

private theorem isProbabilityMeasure_uniformMeasure (a b : ℝ) (hab : a < b) :
    IsProbabilityMeasure ((ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b)) := by
  rw [isProbabilityMeasure_iff, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Icc]
  have hpos : 0 < b - a := sub_pos.mpr hab
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hpos) ENNReal.ofReal_ne_top

/-- Measure-theoretic formulation of `not_orthonormal_hermite_uniform`: for any `a < b`, the
rescaled restricted Lebesgue measure
`P = (ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b)` is a genuine probability measure
(`IsProbabilityMeasure P`), yet `H_1` and `H_2 / √(2!)` cannot simultaneously satisfy
`E_P[H_1] = 0`, `E_P[H_1^2] = 1`, and `E_P[(H_2 / √(2!))^2] = 1`. -/
theorem not_orthonormal_hermite_uniform_measure (a b : ℝ) (hab : a < b) :
    let P : Measure ℝ := (ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b)
    IsProbabilityMeasure P ∧
      ¬ ((∫ x, aeval x (hermite 1) ∂P = 0) ∧
        (∫ x, (aeval x (hermite 1)) ^ 2 ∂P = 1) ∧
        (∫ x, (aeval x (hermite 2) / Real.sqrt (Nat.factorial 2 : ℝ)) ^ 2 ∂P = 1)) := by
  dsimp only
  refine ⟨isProbabilityMeasure_uniformMeasure a b hab, ?_⟩
  simp_rw [integral_uniformMeasure_eq a b hab]
  exact not_orthonormal_hermite_uniform a b hab

/-- Multivariate product-uniform formulation (`M ≥ 1`): for independent uniform random variables
`ξ_0, ..., ξ_{M-1}` on any non-degenerate interval `[a, b]` (`a < b`), the product measure
`P = Measure.pi (fun _ : Fin M ↦ (ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b))` is a
probability measure, yet the normalized multivariate probabilists' Hermite family
`ψ_α(ξ) = ∏ i, H_{α_i}(ξ_i) / √(α_i!)` cannot be orthonormal in `L^2(P)`. -/
theorem not_orthonormal_mvHermite_uniform_pi {M : ℕ} (hM : 0 < M) (a b : ℝ) (hab : a < b) :
    let μ₀ : Measure ℝ := (ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b)
    let P : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M ↦ μ₀
    let ψ : (Fin M → ℕ) → (Fin M → ℝ) → ℝ :=
      fun α ξ ↦ ∏ i : Fin M, aeval (ξ i) (hermite (α i)) / Real.sqrt ((α i).factorial : ℝ)
    IsProbabilityMeasure P ∧
      ¬ (∀ α β : Fin M → ℕ, ∫ ξ, ψ α ξ * ψ β ξ ∂P = if α = β then 1 else 0) := by
  dsimp only
  let μ₀ : Measure ℝ := (ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b)
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_uniformMeasure a b hab
  let P : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M ↦ μ₀
  let ψ : (Fin M → ℕ) → (Fin M → ℝ) → ℝ :=
    fun α ξ ↦ ∏ i : Fin M, aeval (ξ i) (hermite (α i)) / Real.sqrt ((α i).factorial : ℝ)
  refine ⟨inferInstance, fun horth ↦ ?_⟩
  let i₀ : Fin M := ⟨0, hM⟩
  let e₁ : Fin M → ℕ := Pi.single i₀ 1
  let e₂ : Fin M → ℕ := Pi.single i₀ 2
  have hprod_single : ∀ (k : ℕ) (f : ℝ → ℝ),
      ∫ ξ : Fin M → ℝ, (∏ i : Fin M, if i = i₀ then f (ξ i) else 1) ∂P = ∫ x, f x ∂μ₀ := by
    intro k f
    rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) ↦ if i = i₀ then f x else 1)]
    rw [Finset.prod_eq_single i₀]
    · simp
    · intro j _ hj
      simp [hj]
    · intro h
      exact (h (Finset.mem_univ i₀)).elim
  have h01 := horth 0 e₁
  have h01_ne : (0 : Fin M → ℕ) ≠ e₁ := by
    intro h
    have hi := congrFun h i₀
    simp [e₁] at hi
  simp only [h01_ne, ↓reduceIte] at h01
  have h1mean : ∫ x, aeval x (hermite 1) ∂μ₀ = 0 := by
    have hfn : (fun ξ : Fin M → ℝ ↦ ψ 0 ξ * ψ e₁ ξ) =
        fun ξ ↦ ∏ i : Fin M, if i = i₀ then aeval (ξ i) (hermite 1) else 1 := by
      ext ξ
      simp only [ψ, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i = i₀
      · subst hi
        simp [e₁, Polynomial.hermite_zero]
      · simp [e₁, hi, Polynomial.hermite_zero]
    rw [hfn, hprod_single 1 (fun x ↦ aeval x (hermite 1))] at h01
    exact h01
  have h11 := horth e₁ e₁
  simp only [↓reduceIte] at h11
  have h1sq : ∫ x, (aeval x (hermite 1)) ^ 2 ∂μ₀ = 1 := by
    have hfn : (fun ξ : Fin M → ℝ ↦ ψ e₁ ξ * ψ e₁ ξ) =
        fun ξ ↦ ∏ i : Fin M, if i = i₀ then (aeval (ξ i) (hermite 1)) ^ 2 else 1 := by
      ext ξ
      simp only [ψ, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i = i₀
      · subst hi
        simp [e₁, sq]
      · simp [e₁, hi, Polynomial.hermite_zero]
    rw [hfn, hprod_single 1 (fun x ↦ (aeval x (hermite 1)) ^ 2)] at h11
    exact h11
  have h22 := horth e₂ e₂
  simp only [↓reduceIte] at h22
  have h2sq : ∫ x, (aeval x (hermite 2) / Real.sqrt (Nat.factorial 2 : ℝ)) ^ 2 ∂μ₀ = 1 := by
    have hfn : (fun ξ : Fin M → ℝ ↦ ψ e₂ ξ * ψ e₂ ξ) =
        fun ξ ↦ ∏ i : Fin M,
          if i = i₀ then (aeval (ξ i) (hermite 2) / Real.sqrt (Nat.factorial 2 : ℝ)) ^ 2
          else 1 := by
      ext ξ
      simp only [ψ, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i = i₀
      · subst hi
        simp [e₂, sq]
      · simp [e₂, hi, Polynomial.hermite_zero]
    rw [hfn, hprod_single 2 (fun x ↦ (aeval x (hermite 2) / Real.sqrt (Nat.factorial 2 : ℝ)) ^ 2)]
      at h22
    exact h22
  exact (not_orthonormal_hermite_uniform_measure a b hab).2 ⟨h1mean, h1sq, h2sq⟩

/-- Any a.e. bounded random variable `Y : Ω → ℝ` cannot have a non-degenerate Gaussian law
`gaussianReal m v` (`v ≠ 0`). -/
theorem not_gaussian_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {B : ℝ} (hB : ∀ᵐ ω ∂P, Y ω ≤ B) {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    ¬ HasLaw Y (gaussianReal m v) P := by
  intro hY
  have hzero : (P.map Y) (Set.Ioi B) = 0 := by
    rw [Measure.map_apply_of_aemeasurable hY.aemeasurable measurableSet_Ioi]
    exact measure_mono_null (fun ω (hω : B < Y ω) ↦ not_le.mpr hω)
      (ae_iff.mp hB)
  rw [hY.map_eq] at hzero
  have hvol_zero : volume (Set.Ioi B) = 0 :=
    (gaussianReal_absolutelyContinuous' m hv) hzero
  simp [Real.volume_Ioi] at hvol_zero

/-- A finite KL linear combination `g₀ x + ∑ i, √(λ_i) g_i(x) ξ_i` driven by uniform (or any
bounded) random variables `ξ_i ∈ [a, b]` is bounded on `Ω`, hence cannot follow any non-degenerate
Gaussian marginal law `gaussianReal m v` (`v ≠ 0`)—confirming that Section 2.1's Gaussianity of
`g` (`main.tex` lines 88, 95–98) requires Gaussian (not uniform) KL coordinates `ξ_i`. -/
theorem not_gaussian_truncatedKL_uniform {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} (g₀ : X → ℝ) (lam : Fin M → ℝ) (g : Fin M → X → ℝ) (x : X)
    {a b : ℝ} (_hab : a ≤ b) {ξ : Ω → Fin M → ℝ}
    (hUnif : ∀ᵐ ω ∂P, ∀ i : Fin M, ξ ω i ∈ Set.Icc a b)
    {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    ¬ HasLaw (fun ω ↦ g₀ x + ∑ i : Fin M, Real.sqrt (lam i) * g i x * ξ ω i)
      (gaussianReal m v) P := by
  let B : ℝ := |g₀ x| + ∑ i : Fin M, |Real.sqrt (lam i) * g i x| * max |a| |b|
  refine not_gaussian_bounded (B := B) ?_ hv
  filter_upwards [hUnif] with ω hω
  calc g₀ x + ∑ i : Fin M, Real.sqrt (lam i) * g i x * ξ ω i
      ≤ |g₀ x| + ∑ i : Fin M, |Real.sqrt (lam i) * g i x * ξ ω i| :=
        add_le_add (le_abs_self _) (Finset.sum_le_sum fun i _ ↦ le_abs_self _)
    _ = |g₀ x| + ∑ i : Fin M, |Real.sqrt (lam i) * g i x| * |ξ ω i| := by
        simp_rw [abs_mul]
    _ ≤ B := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hxi := hω i
        exact abs_le.mpr ⟨by linarith [hxi.1, neg_abs_le a, le_max_left |a| |b|],
          by linarith [hxi.2, le_abs_self b, le_max_right |a| |b|]⟩

end Papers.arxiv_2103_03316
