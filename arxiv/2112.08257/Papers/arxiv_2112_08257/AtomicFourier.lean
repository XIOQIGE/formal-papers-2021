module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavle Saksida, "Discrete nonlinear Fourier
   transforms and their inverses", arXiv:2112.08257, https://arxiv.org/abs/2112.08257, DOI:
   https://doi.org/10.1088/1361-6420/ac73ae. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Finite Atomic Linear Fourier Transform and Bohr-Mean Left Inverse

Linear Fourier transform
$\widehat{\mu}(z) = \sum_{x \in \mathrm{supp}(\mu)} \mu(x) e^{-2 \pi i x z}$
of finitely supported complex atomic distributions $\mu : \mathbb{R} \to_0 \mathbb{C}$, Dirac
integral bridge, Bohr ergodic mean inversion, injectivity, and left inverse `invFourierAtomic` used
in Sections 4 and 6 of Pavle Saksida, *Discrete nonlinear Fourier transforms and their inverses*,
`arXiv:2112.08257` (`main.tex`), proved under standard Lean axioms.

## Main declarations

- **Forward atomic Fourier transform**: `fourierAtomic`, `fourierAtomic_single_eq_integral_dirac`.
- **Bohr ergodic mean & injectivity**: `tendsto_bohrMean_exp`, `tendsto_bohrMean_fourierAtomic`,
  `fourierAtomic_injective`.
- **Exact left inverse**: `invFourierAtomic`, `invFourierAtomic_fourierAtomic`,
  `fourierAtomic_invFourierAtomic`, `invFourierAtomic_add_of_mem_range`,
  `invFourierAtomic_finset_sum_of_mem_range`, `tendsto_bohrMean_of_mem_range`.

## Source correspondence

- Section 4, linear Fourier transform of finite combinations of Dirac delta functions and its
  inverse (lines 637--639, 733--765), and Section 6 (lines 1227--1230).

## Formalization Notes

None.
-/

public section

open Complex Filter Finset MeasureTheory
open scoped Interval Real Topology

namespace Papers.arxiv_2112_08257

/-! ### 4. Finite Atomic Linear Fourier Transform and Bohr-Mean Left Inverse -/

/-- The linear Fourier transform
$\widehat{\mu}(z) = \sum_{x \in \mathrm{supp}(\mu)} \mu(x) e^{-2 \pi i x z}$ of a finitely
supported complex atomic distribution $\mu : \mathbb{R} \to_0 \mathbb{C}$. -/
noncomputable def fourierAtomic (μ : ℝ →₀ ℂ) (z : ℝ) : ℂ :=
  ∑ x ∈ μ.support, μ x * Complex.exp (-2 * Real.pi * Complex.I * x * z)

/-- Defining equation for `fourierAtomic`. -/
theorem fourierAtomic_def (μ : ℝ →₀ ℂ) (z : ℝ) :
    fourierAtomic μ z =
      ∑ x ∈ μ.support, μ x * Complex.exp (-2 * Real.pi * Complex.I * x * z) := by
  rfl

private lemma fourierAtomic_eq_finsupp_sum (μ : ℝ →₀ ℂ) (z : ℝ) :
    fourierAtomic μ z =
      μ.sum (fun x w ↦ w * Complex.exp (-2 * Real.pi * Complex.I * x * z)) :=
  rfl

@[simp, grind =]
theorem fourierAtomic_zero : fourierAtomic 0 = 0 := by
  ext z
  simp [fourierAtomic_def]

@[simp, grind =]
theorem fourierAtomic_add (μ ν : ℝ →₀ ℂ) (z : ℝ) :
    fourierAtomic (μ + ν) z = fourierAtomic μ z + fourierAtomic ν z := by
  simp only [fourierAtomic_eq_finsupp_sum]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

@[simp, grind =]
theorem fourierAtomic_neg (μ : ℝ →₀ ℂ) (z : ℝ) :
    fourierAtomic (-μ) z = -fourierAtomic μ z := by
  rw [fourierAtomic_eq_finsupp_sum, fourierAtomic_eq_finsupp_sum,
    Finsupp.sum_neg_index (fun _ ↦ zero_mul _)]
  simp only [neg_mul, Finsupp.sum, Finset.sum_neg_distrib]

@[simp, grind =]
theorem fourierAtomic_sub (μ ν : ℝ →₀ ℂ) (z : ℝ) :
    fourierAtomic (μ - ν) z = fourierAtomic μ z - fourierAtomic ν z := by
  rw [sub_eq_add_neg, fourierAtomic_add, fourierAtomic_neg, ← sub_eq_add_neg]

@[simp, grind =]
theorem fourierAtomic_smul (c : ℂ) (μ : ℝ →₀ ℂ) (z : ℝ) :
    fourierAtomic (c • μ) z = c * fourierAtomic μ z := by
  simp only [fourierAtomic_eq_finsupp_sum]
  rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _)]
  simp only [Finsupp.sum, smul_eq_mul, mul_assoc, Finset.mul_sum]

@[simp, grind =]
theorem fourierAtomic_single (x : ℝ) (c : ℂ) (z : ℝ) :
    fourierAtomic (Finsupp.single x c) z = c * Complex.exp (-2 * Real.pi * Complex.I * x * z) := by
  simp only [fourierAtomic_eq_finsupp_sum]
  exact Finsupp.sum_single_index (zero_mul _)

@[simp, grind =]
theorem fourierAtomic_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ →₀ ℂ) (z : ℝ) :
    fourierAtomic (∑ i ∈ s, g i) z = ∑ i ∈ s, fourierAtomic (g i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi, fourierAtomic_add, ih, Finset.sum_insert hi]

/-- Measure-theoretic bridge identifying `fourierAtomic (Finsupp.single x c) z` with the scaled
Bochner integral against `MeasureTheory.Measure.dirac x`. -/
theorem fourierAtomic_single_eq_integral_dirac (x : ℝ) (c : ℂ) (z : ℝ) :
    fourierAtomic (Finsupp.single x c) z =
      c * ∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * t * z)
        ∂MeasureTheory.Measure.dirac x := by
  rw [fourierAtomic_single, MeasureTheory.integral_dirac]

/-- Bohr ergodic mean orthogonality of continuous characters on $\mathbb{R}$: as $T \to \infty$,
$(2T)^{-1} \int_{-T}^T e^{2 \pi i (y - x) z}\,dz \to \delta_{x, y}$. -/
theorem tendsto_bohrMean_exp (x y : ℝ) :
    Filter.Tendsto
      (fun T : ℝ ↦
        ((2 * T : ℝ) : ℂ)⁻¹ *
          ∫ z in -T..T, Complex.exp (2 * Real.pi * Complex.I * (y - x) * z))
      Filter.atTop (𝓝 (if x = y then 1 else 0)) := by
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, sub_self, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, Complex.real_smul, mul_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    have h2T : ((2 * T : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    exact (inv_mul_cancel₀ h2T).symm
  · simp only [hxy, ↓reduceIte]
    set ω : ℝ := 2 * Real.pi * (y - x)
    have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      (sub_ne_zero.mpr (Ne.symm hxy))
    have hω_pos : 0 < |ω| := abs_pos.mpr hω
    set c : ℂ := (ω : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hω) Complex.I_ne_zero
    have hnorm_c : ‖c‖ = |ω| := by
      simp [c, Complex.norm_real]
    have hint :
        ∀ T : ℝ,
          (∫ z in -T..T, Complex.exp (2 * Real.pi * Complex.I * (y - x) * z)) =
            (Complex.exp (c * T) - Complex.exp (c * (-T : ℝ))) / c := by
      intro T
      have hfun :
          (fun z : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (y - x) * z)) =
            fun z : ℝ ↦ Complex.exp (c * z) := by
        ext z
        congr 1
        simp only [c, ω]
        push_cast
        ring
      rw [hfun, integral_exp_mul_complex hc]
    refine squeeze_zero_norm' (a := fun T : ℝ ↦ |ω|⁻¹ * T⁻¹) ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
      rw [hint T, norm_mul, norm_div, hnorm_c]
      have hnorm₁ : ‖Complex.exp (c * T)‖ = 1 := by
        have heq : c * (T : ℂ) = ((ω * T : ℝ) : ℂ) * Complex.I := by
          simp only [c]; push_cast; ring
        rw [heq]
        exact Complex.norm_exp_ofReal_mul_I (ω * T)
      have hnorm₂ : ‖Complex.exp (c * (-T : ℝ))‖ = 1 := by
        have heq : c * ((-T : ℝ) : ℂ) = ((ω * (-T) : ℝ) : ℂ) * Complex.I := by
          simp only [c]; push_cast; ring
        rw [heq]
        exact Complex.norm_exp_ofReal_mul_I (ω * (-T))
      have hsub : ‖Complex.exp (c * T) - Complex.exp (c * (-T : ℝ))‖ ≤ 2 := by
        calc ‖Complex.exp (c * T) - Complex.exp (c * (-T : ℝ))‖
            ≤ ‖Complex.exp (c * T)‖ + ‖Complex.exp (c * (-T : ℝ))‖ := norm_sub_le _ _
          _ = 2 := by rw [hnorm₁, hnorm₂]; norm_num
      have hinv : ‖((2 * T : ℝ) : ℂ)⁻¹‖ = (2 * T)⁻¹ := by
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hinv]
      calc (2 * T)⁻¹ * (‖Complex.exp (c * T) - Complex.exp (c * (-T : ℝ))‖ / |ω|)
          ≤ (2 * T)⁻¹ * (2 / |ω|) := by
            gcongr
        _ = |ω|⁻¹ * T⁻¹ := by
            field_simp [hT.ne', hω_pos.ne']
    · simpa using tendsto_inv_atTop_zero.const_mul |ω|⁻¹

/-- Bohr ergodic mean inversion formula for `fourierAtomic`: for every finitely
supported complex atomic measure `μ : ℝ →₀ ℂ` and every point `y : ℝ`,
$\lim_{T \to \infty} (2T)^{-1} \int_{-T}^T e^{2 \pi i y z} \widehat{\mu}(z)\,dz = \mu(y)$. -/
theorem tendsto_bohrMean_fourierAtomic (μ : ℝ →₀ ℂ) (y : ℝ) :
    Filter.Tendsto
      (fun T : ℝ ↦
        ((2 * T : ℝ) : ℂ)⁻¹ *
          ∫ z in -T..T, Complex.exp (2 * Real.pi * Complex.I * y * z) * fourierAtomic μ z)
      Filter.atTop (𝓝 (μ y)) := by
  have hrewrite :
      (fun T : ℝ ↦
        ((2 * T : ℝ) : ℂ)⁻¹ *
          ∫ z in -T..T, Complex.exp (2 * Real.pi * Complex.I * y * z) * fourierAtomic μ z) =
      fun T : ℝ ↦
        ∑ x ∈ μ.support,
          μ x * (((2 * T : ℝ) : ℂ)⁻¹ *
            ∫ z in -T..T, Complex.exp (2 * Real.pi * Complex.I * (y - x) * z)) := by
    ext T
    have hfun :
        (fun z : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * y * z) * fourierAtomic μ z) =
        fun z : ℝ ↦
          ∑ x ∈ μ.support, μ x * Complex.exp (2 * Real.pi * Complex.I * (y - x) * z) := by
      ext z
      rw [fourierAtomic_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← mul_left_comm, ← Complex.exp_add]
      congr 2
      ring
    rw [hfun, intervalIntegral.integral_finsetSum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, mul_left_comm]
    · intro x _
      exact (Continuous.intervalIntegrable (by fun_prop) (-T) T)
  rw [hrewrite]
  have hlim :
      μ y = ∑ x ∈ μ.support, μ x * (if x = y then (1 : ℂ) else 0) := by
    by_cases hy : y ∈ μ.support
    · rw [Finset.sum_eq_single y]
      · simp
      · intro x _ hxy
        simp [hxy]
      · intro hnot
        exact absurd hy hnot
    · rw [Finsupp.notMem_support_iff.mp hy, Finset.sum_eq_zero]
      intro x hx
      have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
      simp [hxy]
  rw [hlim]
  have htendsto_sum :
      ∀ s : Finset ℝ,
        Filter.Tendsto
          (fun T : ℝ ↦
            ∑ x ∈ s,
              μ x * (((2 * T : ℝ) : ℂ)⁻¹ *
                ∫ z in -T..T, Complex.exp (2 * Real.pi * Complex.I * (y - x) * z)))
          Filter.atTop
          (𝓝 (∑ x ∈ s, μ x * (if x = y then (1 : ℂ) else 0))) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((tendsto_bohrMean_exp a y).const_mul (μ a)).add ih
  exact htendsto_sum μ.support

/-- The finite atomic linear Fourier transform `fourierAtomic` is injective. -/
theorem fourierAtomic_injective : Function.Injective fourierAtomic := by
  intro μ ν h
  ext y
  have hEq :
      (fun T : ℝ ↦
        ((2 * T : ℝ) : ℂ)⁻¹ *
          ∫ z in -T..T, Complex.exp (2 * Real.pi * Complex.I * y * z) * fourierAtomic μ z) =
      fun T : ℝ ↦
        ((2 * T : ℝ) : ℂ)⁻¹ *
          ∫ z in -T..T, Complex.exp (2 * Real.pi * Complex.I * y * z) * fourierAtomic ν z := by
    rw [h]
  exact tendsto_nhds_unique (hEq ▸ tendsto_bohrMean_fourierAtomic μ y)
    (tendsto_bohrMean_fourierAtomic ν y)

/-- Inverse linear Fourier transform on finite combinations of complex exponential modes, returning
the unique `μ : ℝ →₀ ℂ` with `fourierAtomic μ = f` when `f ∈ Set.range fourierAtomic` and `0`
otherwise. -/
noncomputable def invFourierAtomic (f : ℝ → ℂ) : ℝ →₀ ℂ :=
  @dite _ (∃ μ : ℝ →₀ ℂ, fourierAtomic μ = f) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Defining equation for `invFourierAtomic`. -/
theorem invFourierAtomic_def (f : ℝ → ℂ) :
    invFourierAtomic f =
      @dite _ (∃ μ : ℝ →₀ ℂ, fourierAtomic μ = f) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := by
  rfl

@[simp, grind =]
theorem invFourierAtomic_fourierAtomic (μ : ℝ →₀ ℂ) :
    invFourierAtomic (fourierAtomic μ) = μ := by
  rw [invFourierAtomic_def]
  have hex : ∃ ν : ℝ →₀ ℂ, fourierAtomic ν = fourierAtomic μ := ⟨μ, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact fourierAtomic_injective hex.choose_spec

/-- On `Set.range fourierAtomic`, `fourierAtomic` is a right inverse to `invFourierAtomic`. -/
theorem fourierAtomic_invFourierAtomic {f : ℝ → ℂ} (hf : f ∈ Set.range fourierAtomic) :
    fourierAtomic (invFourierAtomic f) = f := by
  rcases hf with ⟨μ, rfl⟩
  rw [invFourierAtomic_fourierAtomic]

/-- Off `Set.range fourierAtomic`, `invFourierAtomic` returns `0`. -/
theorem invFourierAtomic_eq_zero_of_notMem_range {f : ℝ → ℂ}
    (hf : f ∉ Set.range fourierAtomic) :
    invFourierAtomic f = 0 := by
  rw [Set.mem_range] at hf
  rw [invFourierAtomic_def, dite_eq_right_of_eq_false (eq_false hf)]

@[simp, grind =]
theorem invFourierAtomic_zero : invFourierAtomic 0 = 0 := by
  rw [← fourierAtomic_zero, invFourierAtomic_fourierAtomic]

/-- The inverse linear Fourier transform of a constant function `fun _ ↦ c` is `c • δ_0`,
represented as `Finsupp.single 0 c`. -/
theorem invFourierAtomic_const (c : ℂ) :
    invFourierAtomic (fun _ ↦ c) = Finsupp.single 0 c := by
  have h : (fun _ : ℝ ↦ c) = fourierAtomic (Finsupp.single 0 c) := by
    ext z
    simp
  rw [h, invFourierAtomic_fourierAtomic]

/-- The inverse linear Fourier transform of a single complex exponential mode
`z ↦ c * exp (-2π i x z)` is `Finsupp.single x c`. -/
theorem invFourierAtomic_single_exp (x : ℝ) (c : ℂ) :
    invFourierAtomic (fun z ↦ c * Complex.exp (-2 * Real.pi * Complex.I * x * z)) =
      Finsupp.single x c := by
  have h :
      (fun z : ℝ ↦ c * Complex.exp (-2 * Real.pi * Complex.I * x * z)) =
        fourierAtomic (Finsupp.single x c) := by
    ext z
    rw [fourierAtomic_single]
  rw [h, invFourierAtomic_fourierAtomic]

/-- Closure of `Set.range fourierAtomic` under zero. -/
theorem zero_mem_range_fourierAtomic : (0 : ℝ → ℂ) ∈ Set.range fourierAtomic :=
  ⟨0, fourierAtomic_zero⟩

/-- Closure of `Set.range fourierAtomic` under constant functions. -/
theorem const_mem_range_fourierAtomic (c : ℂ) : (fun _ : ℝ ↦ c) ∈ Set.range fourierAtomic :=
  ⟨Finsupp.single 0 c, by ext z; simp⟩

/-- Closure of `Set.range fourierAtomic` under single complex exponential modes. -/
theorem single_exp_mem_range_fourierAtomic (x : ℝ) (c : ℂ) :
    (fun z : ℝ ↦ c * Complex.exp (-2 * Real.pi * Complex.I * x * z)) ∈
      Set.range fourierAtomic :=
  ⟨Finsupp.single x c, by ext z; rw [fourierAtomic_single]⟩

/-- Closure of `Set.range fourierAtomic` under addition. -/
theorem add_mem_range_fourierAtomic {f g : ℝ → ℂ} (hf : f ∈ Set.range fourierAtomic)
    (hg : g ∈ Set.range fourierAtomic) :
    f + g ∈ Set.range fourierAtomic := by
  rcases hf with ⟨μ, rfl⟩
  rcases hg with ⟨ν, rfl⟩
  exact ⟨μ + ν, by ext z; exact fourierAtomic_add μ ν z⟩

/-- Closure of `Set.range fourierAtomic` under negation. -/
theorem neg_mem_range_fourierAtomic {f : ℝ → ℂ} (hf : f ∈ Set.range fourierAtomic) :
    -f ∈ Set.range fourierAtomic := by
  rcases hf with ⟨μ, rfl⟩
  exact ⟨-μ, by ext z; exact fourierAtomic_neg μ z⟩

/-- Closure of `Set.range fourierAtomic` under subtraction. -/
theorem sub_mem_range_fourierAtomic {f g : ℝ → ℂ} (hf : f ∈ Set.range fourierAtomic)
    (hg : g ∈ Set.range fourierAtomic) :
    f - g ∈ Set.range fourierAtomic := by
  rcases hf with ⟨μ, rfl⟩
  rcases hg with ⟨ν, rfl⟩
  exact ⟨μ - ν, by ext z; exact fourierAtomic_sub μ ν z⟩

/-- Closure of `Set.range fourierAtomic` under scalar multiplication. -/
theorem smul_mem_range_fourierAtomic (c : ℂ) {f : ℝ → ℂ} (hf : f ∈ Set.range fourierAtomic) :
    c • f ∈ Set.range fourierAtomic := by
  rcases hf with ⟨μ, rfl⟩
  exact ⟨c • μ, by ext z; exact fourierAtomic_smul c μ z⟩

/-- Closure of `Set.range fourierAtomic` under finite sums. -/
theorem finset_sum_mem_range_fourierAtomic {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℂ)
    (hg : ∀ i ∈ s, g i ∈ Set.range fourierAtomic) :
    (∑ i ∈ s, g i) ∈ Set.range fourierAtomic := by
  refine ⟨∑ i ∈ s, invFourierAtomic (g i), ?_⟩
  ext z
  rw [fourierAtomic_finset_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i hi ↦ congr_fun (fourierAtomic_invFourierAtomic (hg i hi)) z

/-- Additivity of `invFourierAtomic` on `Set.range fourierAtomic`. -/
theorem invFourierAtomic_add_of_mem_range {f g : ℝ → ℂ} (hf : f ∈ Set.range fourierAtomic)
    (hg : g ∈ Set.range fourierAtomic) :
    invFourierAtomic (f + g) = invFourierAtomic f + invFourierAtomic g := by
  rcases hf with ⟨μ, rfl⟩
  rcases hg with ⟨ν, rfl⟩
  rw [show fourierAtomic μ + fourierAtomic ν = fourierAtomic (μ + ν) by
      ext z; exact (fourierAtomic_add μ ν z).symm,
    invFourierAtomic_fourierAtomic, invFourierAtomic_fourierAtomic, invFourierAtomic_fourierAtomic]

/-- Unconditional complex scalar equivariance of `invFourierAtomic`. -/
@[simp, grind =]
theorem invFourierAtomic_smul (c : ℂ) (f : ℝ → ℂ) :
    invFourierAtomic (c • f) = c • invFourierAtomic f := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hf : f ∈ Set.range fourierAtomic
    · rcases hf with ⟨μ, rfl⟩
      rw [show c • fourierAtomic μ = fourierAtomic (c • μ) by
          ext z; exact (fourierAtomic_smul c μ z).symm,
        invFourierAtomic_fourierAtomic, invFourierAtomic_fourierAtomic]
    · have hcf : c • f ∉ Set.range fourierAtomic := fun ⟨μ, hμ⟩ ↦
        hf ⟨c⁻¹ • μ, by
          ext z
          simpa [fourierAtomic_smul, inv_mul_cancel_left₀ hc] using
            congr_arg (c⁻¹ * ·) (congr_fun hμ z)⟩
      rw [invFourierAtomic_eq_zero_of_notMem_range hf,
        invFourierAtomic_eq_zero_of_notMem_range hcf, smul_zero]

/-- Unconditional negation equivariance of `invFourierAtomic`. -/
@[simp, grind =]
theorem invFourierAtomic_neg (f : ℝ → ℂ) :
    invFourierAtomic (-f) = -invFourierAtomic f := by
  simpa using invFourierAtomic_smul (-1 : ℂ) f

/-- Subtraction preservation of `invFourierAtomic` on `Set.range fourierAtomic`. -/
theorem invFourierAtomic_sub_of_mem_range {f g : ℝ → ℂ} (hf : f ∈ Set.range fourierAtomic)
    (hg : g ∈ Set.range fourierAtomic) :
    invFourierAtomic (f - g) = invFourierAtomic f - invFourierAtomic g := by
  rw [sub_eq_add_neg, invFourierAtomic_add_of_mem_range hf (neg_mem_range_fourierAtomic hg),
    invFourierAtomic_neg, ← sub_eq_add_neg]

/-- Finite-sum linearity of `invFourierAtomic` when all summands lie in
`Set.range fourierAtomic`. -/
theorem invFourierAtomic_finset_sum_of_mem_range {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℂ)
    (hg : ∀ i ∈ s, g i ∈ Set.range fourierAtomic) :
    invFourierAtomic (∑ i ∈ s, g i) = ∑ i ∈ s, invFourierAtomic (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    have hgt : ∀ j ∈ t, g j ∈ Set.range fourierAtomic :=
      fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,
      invFourierAtomic_add_of_mem_range (hg i (Finset.mem_insert_self i t))
        (finset_sum_mem_range_fourierAtomic t g hgt),
      ih hgt, Finset.sum_insert hi]

/-- Direct Bohr-mean evaluation of `invFourierAtomic f y` for any `f ∈ Set.range fourierAtomic`. -/
theorem tendsto_bohrMean_of_mem_range {f : ℝ → ℂ} (hf : f ∈ Set.range fourierAtomic) (y : ℝ) :
    Filter.Tendsto
      (fun T : ℝ ↦
        ((2 * T : ℝ) : ℂ)⁻¹ *
          ∫ z in -T..T, Complex.exp (2 * Real.pi * Complex.I * y * z) * f z)
      Filter.atTop (𝓝 (invFourierAtomic f y)) := by
  rcases hf with ⟨μ, rfl⟩
  rw [invFourierAtomic_fourierAtomic]
  exact tendsto_bohrMean_fourierAtomic μ y


end Papers.arxiv_2112_08257

end
