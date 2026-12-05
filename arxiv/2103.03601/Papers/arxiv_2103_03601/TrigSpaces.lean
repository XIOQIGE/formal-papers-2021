module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Huili Han, Hua Liu, Yufeng Wang, "The Strong Asymptotic Analysis of the first kind Orthogonal
Trigonometric Polynomial", arXiv:2103.03601 (2021-03-05), https://arxiv.org/abs/2103.03601.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated, repaired where noted, and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.DiscreteSubset

/-!
# Periodic Weights, Weighted `L²` Inner Product, and Trigonometric Spaces

Foundational real and complex trigonometric spaces and periodic weight infrastructure for Section 1
(`lines 204-275`) and equations `(2.9)`--`(2.10)` (`lines 360-367`) of *The Strong Asymptotic
Analysis of the first kind Orthogonal Trigonometric Polynomial*
(`main.tex`, `arXiv:2103.03601`).

## Main declarations

* Periodic weights and weighted `L²` inner product:
  `Papers.«arxiv-2103.03601».IsPeriodicWeight`, `Papers.«arxiv-2103.03601».otpInner`,
  `Papers.«arxiv-2103.03601».otpNormSq`, `Papers.«arxiv-2103.03601».otpNormSq_eq_otpInner`,
  `Papers.«arxiv-2103.03601».IsPeriodicWeight.otpNormSq_pos`.
* Ordered trigonometric basis and spaces `T_m(ℝ)`, `T_m(ℂ)`:
  `Papers.«arxiv-2103.03601».trigBasisFun`, `Papers.«arxiv-2103.03601».trigBasisFunComplex`,
  `Papers.«arxiv-2103.03601».trigPolySpaceReal`, `Papers.«arxiv-2103.03601».trigPolySpaceComplex`,
  `Papers.«arxiv-2103.03601».trigBasisFun_linearIndependent`,
  `Papers.«arxiv-2103.03601».trigBasisFunComplex_linearIndependent`,
  `Papers.«arxiv-2103.03601».mem_trigPolySpaceReal_two_mul_iff`,
  `Papers.«arxiv-2103.03601».mem_trigPolySpaceReal_two_mul_add_one_iff`,
  `Papers.«arxiv-2103.03601».mem_trigPolySpaceComplex_two_mul_iff`,
  `Papers.«arxiv-2103.03601».mem_trigPolySpaceComplex_two_mul_add_one_iff`.
* Coefficient extraction, complexification, and real root finiteness:
  `Papers.«arxiv-2103.03601».trigCoeff`, `Papers.«arxiv-2103.03601».complexifyTrigPoly`,
  `Papers.«arxiv-2103.03601».eq_zero_of_mem_trigPolySpaceComplex_of_ofReal`,
  `Papers.«arxiv-2103.03601».trigPolySpaceReal_finite_zeros`.

## Source correspondence

* Eq. `(1.1)` (`lines 206-209`): `Papers.«arxiv-2103.03601».IsPeriodicWeight`.
* Eq. `(1.2)`--`(1.3)` (`lines 211-217`): `Papers.«arxiv-2103.03601».otpInner`,
  `Papers.«arxiv-2103.03601».otpNormSq`.
* Eq. `(1.4)` (`lines 219-222`): `Papers.«arxiv-2103.03601».trigBasisFun`.
* Eq. `(1.7)`--`(1.8)` (`lines 234-240`) & `(2.9)`--`(2.10)` (`lines 360-367`):
  `Papers.«arxiv-2103.03601».trigPolySpaceReal`, `Papers.«arxiv-2103.03601».trigPolySpaceComplex`,
  `Papers.«arxiv-2103.03601».mem_trigPolySpaceReal_two_mul_iff`,
  `Papers.«arxiv-2103.03601».mem_trigPolySpaceReal_two_mul_add_one_iff`,
  `Papers.«arxiv-2103.03601».mem_trigPolySpaceComplex_two_mul_iff`,
  `Papers.«arxiv-2103.03601».mem_trigPolySpaceComplex_two_mul_add_one_iff`.

## Formalization notes

* Equations `(1.7)`--`(1.8)` start the index at `k = 0` alongside `+ a_0` and omit the lower
  bound `n ≥ 1` for `T_{2n}`. Here `trigPolySpaceReal (2 * n)` (`n ≥ 1`) and
  `trigPolySpaceReal (2 * n + 1)` (`n ≥ 0`) have exact dimensions `2 * n` and `2 * n + 1`.
-/

@[expose] public section

namespace Papers.arxiv_2103_03601

open Filter Finset MeasureTheory Set
open scoped Topology

private lemma continuous_sum_pi {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact continuous_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-! ### 1. Periodic Weights and Weighted `L²` Inner Product -/

/-- A `2π`-periodic weight is a nonnegative, `2π`-periodic, locally integrable real function
whose integral over `[0, 2π]` is strictly positive. -/
def IsPeriodicWeight (w : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ w x) ∧ Function.Periodic w (2 * Real.pi) ∧
    MeasureTheory.LocallyIntegrable w MeasureTheory.volume ∧
    0 < ∫ x in (0 : ℝ)..(2 * Real.pi), w x

theorem isPeriodicWeight_def (w : ℝ → ℝ) :
    IsPeriodicWeight w = ((∀ x, 0 ≤ w x) ∧ Function.Periodic w (2 * Real.pi) ∧
      MeasureTheory.LocallyIntegrable w MeasureTheory.volume ∧
      0 < ∫ x in (0 : ℝ)..(2 * Real.pi), w x) := rfl

@[simp, grind =] theorem isPeriodicWeight_iff {w : ℝ → ℝ} :
    IsPeriodicWeight w ↔ (∀ x, 0 ≤ w x) ∧ Function.Periodic w (2 * Real.pi) ∧
      MeasureTheory.LocallyIntegrable w MeasureTheory.volume ∧
      0 < ∫ x in (0 : ℝ)..(2 * Real.pi), w x := Iff.rfl

namespace IsPeriodicWeight
/-- Pointwise nonnegativity of a `2π`-periodic weight. -/
theorem nonneg {w : ℝ → ℝ} (hw : IsPeriodicWeight w) : ∀ x, 0 ≤ w x := hw.1
/-- `2π`-periodicity of a periodic weight. -/
theorem periodic {w : ℝ → ℝ} (hw : IsPeriodicWeight w) :
    Function.Periodic w (2 * Real.pi) := hw.2.1
/-- Local integrability of a `2π`-periodic weight. -/
theorem locallyIntegrable {w : ℝ → ℝ} (hw : IsPeriodicWeight w) :
    MeasureTheory.LocallyIntegrable w MeasureTheory.volume := hw.2.2.1
/-- Strict positivity of the integral of a `2π`-periodic weight over `[0, 2π]`. -/
theorem integral_pos {w : ℝ → ℝ} (hw : IsPeriodicWeight w) :
    0 < ∫ x in (0 : ℝ)..(2 * Real.pi), w x := hw.2.2.2
/-- Any `2π`-periodic weight is integrable on every compact interval `[a, b]`. -/
theorem integrableOn_Icc {w : ℝ → ℝ} (hw : IsPeriodicWeight w) (a b : ℝ) :
    MeasureTheory.IntegrableOn w (Set.Icc a b) MeasureTheory.volume :=
  hw.locallyIntegrable.integrableOn_isCompact isCompact_Icc
/-- Multiplying a `2π`-periodic weight by a continuous function is integrable on `[a, b]`. -/
theorem integrableOn_Icc_mul {w : ℝ → ℝ} (hw : IsPeriodicWeight w) {f : ℝ → ℝ}
    (hf : Continuous f) (a b : ℝ) :
    MeasureTheory.IntegrableOn (fun x ↦ f x * w x) (Set.Icc a b) MeasureTheory.volume :=
  (hw.integrableOn_Icc a b).continuousOn_mul hf.continuousOn isCompact_Icc
/-- Multiplying a `2π`-periodic weight by a continuous function is interval integrable on `a..b`. -/
theorem intervalIntegrable_mul {w : ℝ → ℝ} (hw : IsPeriodicWeight w) {f : ℝ → ℝ}
    (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable (fun x ↦ f x * w x) MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff]
  exact ((hw.locallyIntegrable.integrableOn_isCompact isCompact_uIcc).continuousOn_mul
    hf.continuousOn isCompact_uIcc).mono_set Ioc_subset_Icc_self
end IsPeriodicWeight

/-- The weighted real `L²` inner product `⟨f, g⟩_w = ∫₀^{2π} f(x) g(x) w(x) dx`. -/
noncomputable def otpInner (w f g : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi), f x * g x * w x

/-- The weighted squared `L²` norm `∫₀^{2π} |f(x)|² w(x) dx`. -/
noncomputable def otpNormSq (w f : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi), |f x| ^ 2 * w x

theorem otpInner_def (w f g : ℝ → ℝ) :
    otpInner w f g = ∫ x in (0 : ℝ)..(2 * Real.pi), f x * g x * w x := rfl
theorem otpNormSq_def (w f : ℝ → ℝ) :
    otpNormSq w f = ∫ x in (0 : ℝ)..(2 * Real.pi), |f x| ^ 2 * w x := rfl

/-- The squared norm `otpNormSq w f` equals the self-inner product `otpInner w f f`. -/
theorem otpNormSq_eq_otpInner (w f : ℝ → ℝ) : otpNormSq w f = otpInner w f f :=
  intervalIntegral.integral_congr fun x _ ↦ by rw [sq_abs, sq]

/-- Symmetry of `otpInner`. -/
theorem otpInner_comm (w f g : ℝ → ℝ) : otpInner w f g = otpInner w g f :=
  intervalIntegral.integral_congr fun x _ ↦ by ring

@[simp, grind =] theorem otpInner_zero_left (w g : ℝ → ℝ) : otpInner w 0 g = 0 := by
  simp [otpInner_def]
@[simp, grind =] theorem otpInner_zero_right (w f : ℝ → ℝ) : otpInner w f 0 = 0 := by
  simp [otpInner_def]
@[simp, grind =] theorem otpNormSq_zero (w : ℝ → ℝ) : otpNormSq w 0 = 0 := by
  simp [otpNormSq_def]

/-- Left scalar linearity of `otpInner`. -/
theorem otpInner_smul_left (w : ℝ → ℝ) (c : ℝ) (f g : ℝ → ℝ) :
    otpInner w (c • f) g = c * otpInner w f g := by
  simp only [otpInner_def, Pi.smul_apply, smul_eq_mul, mul_assoc,
    intervalIntegral.integral_const_mul]

/-- Right scalar linearity of `otpInner`. -/
theorem otpInner_smul_right (w : ℝ → ℝ) (c : ℝ) (f g : ℝ → ℝ) :
    otpInner w f (c • g) = c * otpInner w f g := by
  rw [otpInner_comm, otpInner_smul_left, otpInner_comm]

/-- Quadratic homogeneity of `otpNormSq` under scalar multiplication. -/
theorem otpNormSq_smul (w : ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ) :
    otpNormSq w (c • f) = c ^ 2 * otpNormSq w f := by
  rw [otpNormSq_eq_otpInner, otpInner_smul_left, otpInner_smul_right, otpNormSq_eq_otpInner, sq]
  ring

namespace IsPeriodicWeight
/-- Nonnegativity of `otpNormSq w` for a `2π`-periodic weight `w`. -/
theorem otpNormSq_nonneg {w : ℝ → ℝ} (hw : IsPeriodicWeight w) (f : ℝ → ℝ) :
    0 ≤ otpNormSq w f :=
  intervalIntegral.integral_nonneg (by positivity) fun x _ ↦ mul_nonneg (sq_nonneg _) (hw.nonneg x)

/-- Left additivity of `otpInner w` on continuous functions. -/
theorem otpInner_add_left {w : ℝ → ℝ} (hw : IsPeriodicWeight w) {f₁ f₂ g : ℝ → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hg : Continuous g) :
    otpInner w (f₁ + f₂) g = otpInner w f₁ g + otpInner w f₂ g := by
  simp only [otpInner_def, Pi.add_apply]
  rw [show (fun x ↦ (f₁ x + f₂ x) * g x * w x) =
      fun x ↦ f₁ x * g x * w x + f₂ x * g x * w x by ext x; ring]
  exact intervalIntegral.integral_add (hw.intervalIntegrable_mul (hf₁.mul hg) 0 (2 * Real.pi))
    (hw.intervalIntegrable_mul (hf₂.mul hg) 0 (2 * Real.pi))

/-- Right additivity of `otpInner w` on continuous functions. -/
theorem otpInner_add_right {w : ℝ → ℝ} (hw : IsPeriodicWeight w) {f g₁ g₂ : ℝ → ℝ}
    (hf : Continuous f) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    otpInner w f (g₁ + g₂) = otpInner w f g₁ + otpInner w f g₂ := by
  rw [otpInner_comm, hw.otpInner_add_left hg₁ hg₂ hf, otpInner_comm, otpInner_comm w g₂ f]

/-- Left subtractivity of `otpInner w` on continuous functions. -/
theorem otpInner_sub_left {w : ℝ → ℝ} (hw : IsPeriodicWeight w) {f₁ f₂ g : ℝ → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hg : Continuous g) :
    otpInner w (f₁ - f₂) g = otpInner w f₁ g - otpInner w f₂ g := by
  rw [sub_eq_add_neg, hw.otpInner_add_left hf₁ hf₂.neg hg,
    show -f₂ = (-1 : ℝ) • f₂ by ext x; simp, otpInner_smul_left]
  ring

/-- Right subtractivity of `otpInner w` on continuous functions. -/
theorem otpInner_sub_right {w : ℝ → ℝ} (hw : IsPeriodicWeight w) {f g₁ g₂ : ℝ → ℝ}
    (hf : Continuous f) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    otpInner w f (g₁ - g₂) = otpInner w f g₁ - otpInner w f g₂ := by
  rw [otpInner_comm, hw.otpInner_sub_left hg₁ hg₂ hf, otpInner_comm, otpInner_comm w g₂ f]

/-- Left finite-sum linearity of `otpInner w` on continuous functions. -/
theorem otpInner_sum_left {w : ℝ → ℝ} (hw : IsPeriodicWeight w) {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {g : ℝ → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) (hg : Continuous g) :
    otpInner w (∑ i ∈ s, f i) g = ∑ i ∈ s, otpInner w (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hw.otpInner_add_left (hf a (mem_insert_self a s))
        (continuous_sum_pi s fun i hi ↦ hf i (mem_insert_of_mem hi)) hg,
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

/-- Right finite-sum linearity of `otpInner w` on continuous functions. -/
theorem otpInner_sum_right {w : ℝ → ℝ} (hw : IsPeriodicWeight w) {ι : Type*} (s : Finset ι)
    {f : ℝ → ℝ} {g : ι → ℝ → ℝ} (hf : Continuous f) (hg : ∀ i ∈ s, Continuous (g i)) :
    otpInner w f (∑ i ∈ s, g i) = ∑ i ∈ s, otpInner w f (g i) := by
  rw [otpInner_comm, hw.otpInner_sum_left s hg hf]
  exact Finset.sum_congr rfl fun i _ ↦ otpInner_comm w (g i) f
end IsPeriodicWeight

/-! ### 2. Trigonometric Basis Functions and Polynomial Spaces -/

/-- Ordered real trigonometric monomials: `0 ↦ 1`, `2j + 1 ↦ cos((j + 1) x)`,
`2j + 2 ↦ sin((j + 1) x)`. -/
noncomputable def trigBasisFun (k : ℕ) (x : ℝ) : ℝ :=
  if k = 0 then 1 else if k % 2 = 1 then Real.cos (((k + 1) / 2 : ℕ) * x)
  else Real.sin ((k / 2 : ℕ) * x)

/-- Ordered complex trigonometric monomials: `0 ↦ 1`, `2j + 1 ↦ cos((j + 1) z)`,
`2j + 2 ↦ sin((j + 1) z)`. -/
noncomputable def trigBasisFunComplex (k : ℕ) (z : ℂ) : ℂ :=
  if k = 0 then 1 else if k % 2 = 1 then Complex.cos (((k + 1) / 2 : ℕ) * z)
  else Complex.sin ((k / 2 : ℕ) * z)

theorem trigBasisFun_def (k : ℕ) (x : ℝ) :
    trigBasisFun k x = if k = 0 then 1 else if k % 2 = 1 then Real.cos (((k + 1) / 2 : ℕ) * x)
      else Real.sin ((k / 2 : ℕ) * x) := rfl
theorem trigBasisFunComplex_def (k : ℕ) (z : ℂ) :
    trigBasisFunComplex k z = if k = 0 then 1
      else if k % 2 = 1 then Complex.cos (((k + 1) / 2 : ℕ) * z)
      else Complex.sin ((k / 2 : ℕ) * z) := rfl

@[simp, grind =] theorem trigBasisFun_zero (x : ℝ) : trigBasisFun 0 x = 1 := rfl
@[simp, grind =] theorem trigBasisFunComplex_zero (z : ℂ) : trigBasisFunComplex 0 z = 1 := rfl

@[simp, grind =] theorem trigBasisFun_two_mul_add_one (j : ℕ) (x : ℝ) :
    trigBasisFun (2 * j + 1) x = Real.cos ((j + 1 : ℕ) * x) := by
  rw [trigBasisFun_def, ite_eq_right (by omega), ite_eq_left (by omega),
    show (2 * j + 1 + 1) / 2 = j + 1 by omega]

@[simp, grind =] theorem trigBasisFun_two_mul_add_two (j : ℕ) (x : ℝ) :
    trigBasisFun (2 * j + 2) x = Real.sin ((j + 1 : ℕ) * x) := by
  rw [trigBasisFun_def, ite_eq_right (by omega), ite_eq_right (by omega),
    show (2 * j + 2) / 2 = j + 1 by omega]

/-- Evaluation of `trigBasisFun (2 * n - 1)` as `cos(nx)` for `n ≥ 1`. -/
theorem trigBasisFun_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    trigBasisFun (2 * n - 1) x = Real.cos (n * x) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, trigBasisFun_two_mul_add_one]

/-- Evaluation of `trigBasisFun (2 * n)` as `sin(nx)` for `n ≥ 1`. -/
theorem trigBasisFun_two_mul {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    trigBasisFun (2 * n) x = Real.sin (n * x) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [show 2 * (j + 1) = 2 * j + 2 by omega, trigBasisFun_two_mul_add_two]

@[simp, grind =] theorem trigBasisFunComplex_two_mul_add_one (j : ℕ) (z : ℂ) :
    trigBasisFunComplex (2 * j + 1) z = Complex.cos ((j + 1 : ℕ) * z) := by
  rw [trigBasisFunComplex_def, ite_eq_right (by omega), ite_eq_left (by omega),
    show (2 * j + 1 + 1) / 2 = j + 1 by omega]

@[simp, grind =] theorem trigBasisFunComplex_two_mul_add_two (j : ℕ) (z : ℂ) :
    trigBasisFunComplex (2 * j + 2) z = Complex.sin ((j + 1 : ℕ) * z) := by
  rw [trigBasisFunComplex_def, ite_eq_right (by omega), ite_eq_right (by omega),
    show (2 * j + 2) / 2 = j + 1 by omega]

/-- Evaluation of `trigBasisFunComplex (2 * n - 1)` as `cos(nz)` for `n ≥ 1`. -/
theorem trigBasisFunComplex_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    trigBasisFunComplex (2 * n - 1) z = Complex.cos (n * z) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, trigBasisFunComplex_two_mul_add_one]

/-- Evaluation of `trigBasisFunComplex (2 * n)` as `sin(nz)` for `n ≥ 1`. -/
theorem trigBasisFunComplex_two_mul {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    trigBasisFunComplex (2 * n) z = Complex.sin (n * z) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [show 2 * (j + 1) = 2 * j + 2 by omega, trigBasisFunComplex_two_mul_add_two]

@[simp, grind =] theorem trigBasisFunComplex_ofReal (k : ℕ) (x : ℝ) :
    trigBasisFunComplex k (x : ℂ) = (trigBasisFun k x : ℂ) := by
  rw [trigBasisFunComplex_def, trigBasisFun_def]; split_ifs <;> push_cast <;> rfl

/-- Continuity of `trigBasisFun k`. -/
@[fun_prop] theorem continuous_trigBasisFun (k : ℕ) : Continuous (trigBasisFun k) := by
  have heq : trigBasisFun k = if k = 0 then fun _ ↦ 1
      else if k % 2 = 1 then fun x ↦ Real.cos (((k + 1) / 2 : ℕ) * x)
      else fun x ↦ Real.sin ((k / 2 : ℕ) * x) := by ext x; rw [trigBasisFun_def]; split_ifs <;> rfl
  rw [heq]; split_ifs <;> fun_prop

/-- Complex differentiability of `trigBasisFunComplex k`. -/
@[fun_prop] theorem differentiable_trigBasisFunComplex (k : ℕ) :
    Differentiable ℂ (trigBasisFunComplex k) := by
  have heq : trigBasisFunComplex k = if k = 0 then fun _ ↦ 1
      else if k % 2 = 1 then fun z ↦ Complex.cos (((k + 1) / 2 : ℕ) * z)
      else fun z ↦ Complex.sin ((k / 2 : ℕ) * z) := by
    ext z; rw [trigBasisFunComplex_def]; split_ifs <;> rfl
  rw [heq]; split_ifs <;> fun_prop

/-- `2π`-periodicity of `trigBasisFun k`. -/
theorem periodic_trigBasisFun (k : ℕ) : Function.Periodic (trigBasisFun k) (2 * Real.pi) := by
  intro x; rw [trigBasisFun_def, trigBasisFun_def]; split_ifs
  · rfl
  · rw [mul_add]; exact Real.cos_add_nat_mul_two_pi _ _
  · rw [mul_add]; exact Real.sin_add_nat_mul_two_pi _ _

/-- `2π`-periodicity of `trigBasisFunComplex k`. -/
theorem periodic_trigBasisFunComplex (k : ℕ) :
    Function.Periodic (trigBasisFunComplex k) (2 * Real.pi) := by
  intro z; rw [trigBasisFunComplex_def, trigBasisFunComplex_def]; split_ifs
  · rfl
  · rw [mul_add]; exact Complex.cos_add_nat_mul_two_pi _ _
  · rw [mul_add]; exact Complex.sin_add_nat_mul_two_pi _ _

/-- The `m`-dimensional real trigonometric polynomial space `T_m(ℝ)`. -/
noncomputable def trigPolySpaceReal (m : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (Set.range fun k : Fin m ↦ trigBasisFun k)

/-- The `m`-dimensional complex trigonometric polynomial space `T_m(ℂ)`. -/
noncomputable def trigPolySpaceComplex (m : ℕ) : Submodule ℂ (ℂ → ℂ) :=
  Submodule.span ℂ (Set.range fun k : Fin m ↦ trigBasisFunComplex k)

theorem trigPolySpaceReal_def (m : ℕ) :
    trigPolySpaceReal m = Submodule.span ℝ (Set.range fun k : Fin m ↦ trigBasisFun k) := rfl
theorem trigPolySpaceComplex_def (m : ℕ) :
    trigPolySpaceComplex m =
      Submodule.span ℂ (Set.range fun k : Fin m ↦ trigBasisFunComplex k) := rfl

/-- Description of `trigPolySpaceReal m` as the span of `trigBasisFun '' Set.Iio m`. -/
theorem trigPolySpaceReal_eq_span_Iio (m : ℕ) :
    trigPolySpaceReal m = Submodule.span ℝ (trigBasisFun '' Set.Iio m) := by
  rw [trigPolySpaceReal_def]; congr 1; ext f; simp [Set.mem_range, Set.mem_image, Fin.exists_iff]

/-- Monotonicity of `trigPolySpaceReal`. -/
theorem trigPolySpaceReal_mono {m n : ℕ} (h : m ≤ n) :
    trigPolySpaceReal m ≤ trigPolySpaceReal n := by
  rw [trigPolySpaceReal_eq_span_Iio, trigPolySpaceReal_eq_span_Iio]
  exact Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio h))

/-- Monotonicity of `trigPolySpaceComplex`. -/
theorem trigPolySpaceComplex_mono {m n : ℕ} (h : m ≤ n) :
    trigPolySpaceComplex m ≤ trigPolySpaceComplex n := by
  rw [trigPolySpaceComplex_def, trigPolySpaceComplex_def, Submodule.span_le]
  rintro _ ⟨k, rfl⟩; exact Submodule.subset_span ⟨⟨k.1, lt_of_lt_of_le k.2 h⟩, rfl⟩

/-- Membership of `trigBasisFun k` in `trigPolySpaceReal m` for `k < m`. -/
theorem trigBasisFun_mem_trigPolySpaceReal {k m : ℕ} (hk : k < m) :
    trigBasisFun k ∈ trigPolySpaceReal m := Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
/-- Membership of `trigBasisFunComplex k` in `trigPolySpaceComplex m` for `k < m`. -/
theorem trigBasisFunComplex_mem_trigPolySpaceComplex {k m : ℕ} (hk : k < m) :
    trigBasisFunComplex k ∈ trigPolySpaceComplex m := Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩

/-- Every real trigonometric polynomial is continuous. -/
theorem continuous_of_mem_trigPolySpaceReal {m : ℕ} {f : ℝ → ℝ}
    (hf : f ∈ trigPolySpaceReal m) : Continuous f := by
  refine Submodule.span_induction ?_ continuous_zero (fun _ _ _ _ ↦ Continuous.add)
    (fun c _ _ h ↦ continuous_const.mul h) hf
  rintro _ ⟨k, rfl⟩; exact continuous_trigBasisFun k

/-- Every complex trigonometric polynomial is entire. -/
theorem differentiable_of_mem_trigPolySpaceComplex {m : ℕ} {F : ℂ → ℂ}
    (hF : F ∈ trigPolySpaceComplex m) : Differentiable ℂ F := by
  refine Submodule.span_induction ?_ (differentiable_const 0)
    (fun _ _ _ _ h₁ h₂ ↦ h₁.add h₂) (fun c _ _ h ↦ (differentiable_const c).mul h) hF
  rintro _ ⟨k, rfl⟩; exact differentiable_trigBasisFunComplex k

/-! #### Unweighted Orthogonality, Linear Independence, and Expansions -/

private lemma integral_cos_int_mul (m : ℤ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * x) =
      if m = 0 then 2 * Real.pi else 0 := by
  split_ifs with hm
  · subst hm; simp
  · have h := intervalIntegral.integral_comp_mul_left (f := Real.cos) (a := 0) (b := 2 * Real.pi)
      (Int.cast_ne_zero.mpr hm)
    have hsin : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
      simpa using Real.sin_add_int_mul_two_pi 0 m
    rw [integral_cos, mul_zero, Real.sin_zero, sub_zero, hsin, smul_zero] at h; exact h

private lemma integral_sin_int_mul (m : ℤ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin ((m : ℝ) * x) = 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · have h := intervalIntegral.integral_comp_mul_left (f := Real.sin) (a := 0) (b := 2 * Real.pi)
      (Int.cast_ne_zero.mpr hm)
    rw [integral_sin, mul_zero, Real.cos_zero, Real.cos_int_mul_two_pi, sub_self, smul_zero] at h
    exact h

private lemma integral_cos_sin_prod (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos (a * x) * Real.cos (b * x) =
      if a = b then Real.pi else 0) ∧
    (∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin (a * x) * Real.sin (b * x) =
      if a = b then Real.pi else 0) ∧
    (∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos (a * x) * Real.sin (b * x) = 0) := by
  have hadd : (a : ℤ) + b ≠ 0 := by omega
  have hsub : ((a : ℤ) - b = 0) ↔ a = b := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [show (fun x : ℝ ↦ Real.cos (a * x) * Real.cos (b * x)) = fun x ↦
        (Real.cos (((a : ℤ) - b : ℤ) * x) + Real.cos (((a : ℤ) + b : ℤ) * x)) / 2 by
        ext x; push_cast; rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring,
      intervalIntegral.integral_div, intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_cos_int_mul, integral_cos_int_mul]
    simp only [hadd, ↓reduceIte, add_zero, hsub]; split_ifs <;> ring
  · rw [show (fun x : ℝ ↦ Real.sin (a * x) * Real.sin (b * x)) = fun x ↦
        (Real.cos (((a : ℤ) - b : ℤ) * x) - Real.cos (((a : ℤ) + b : ℤ) * x)) / 2 by
        ext x; push_cast; rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring,
      intervalIntegral.integral_div, intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_cos_int_mul, integral_cos_int_mul]
    simp only [hadd, ↓reduceIte, sub_zero, hsub]; split_ifs <;> ring
  · rw [show (fun x : ℝ ↦ Real.cos (a * x) * Real.sin (b * x)) = fun x ↦
        (Real.sin (((b : ℤ) + a : ℤ) * x) + Real.sin (((b : ℤ) - a : ℤ) * x)) / 2 by
        ext x; push_cast; rw [add_mul, sub_mul, Real.sin_add, Real.sin_sub]; ring,
      intervalIntegral.integral_div, intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_sin_int_mul, integral_sin_int_mul]
    ring

private lemma nat_zero_or_odd_or_even (n : ℕ) :
    n = 0 ∨ (∃ j, n = 2 * j + 1) ∨ (∃ j, n = 2 * j + 2) := by
  rcases n with _ | m
  · exact Or.inl rfl
  · rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inr (Or.inl ⟨j, by omega⟩)
    · exact Or.inr (Or.inr ⟨j, by omega⟩)

/-- Unweighted `L²([0, 2π])` orthogonality of `trigBasisFun`. -/
theorem integral_trigBasisFun_mul (j k : ℕ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), trigBasisFun j x * trigBasisFun k x =
      if j = k then (if j = 0 then 2 * Real.pi else Real.pi) else 0 := by
  rcases nat_zero_or_odd_or_even j with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases nat_zero_or_odd_or_even k with rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩
  · simp
  · have h := integral_cos_int_mul (b + 1 : ℕ)
    rw [ite_eq_right (by omega : ((b + 1 : ℕ) : ℤ) ≠ 0), Int.cast_natCast] at h
    rw [ite_eq_right (by omega : 0 ≠ 2 * b + 1)]; simpa using h
  · rw [ite_eq_right (by omega : 0 ≠ 2 * b + 2)]; simpa using integral_sin_int_mul (b + 1 : ℕ)
  · have h := integral_cos_int_mul (a + 1 : ℕ)
    rw [ite_eq_right (by omega : ((a + 1 : ℕ) : ℤ) ≠ 0), Int.cast_natCast] at h
    rw [ite_eq_right (by omega : 2 * a + 1 ≠ 0)]; simpa using h
  · simp only [trigBasisFun_two_mul_add_one]
    rw [(integral_cos_sin_prod (a + 1) (b + 1) (by omega) (by omega)).1,
      ite_eq_right (by omega : 2 * a + 1 ≠ 0)]
    split_ifs <;> first | rfl | omega
  · simp only [trigBasisFun_two_mul_add_one, trigBasisFun_two_mul_add_two]
    rw [(integral_cos_sin_prod (a + 1) (b + 1) (by omega) (by omega)).2.2,
      ite_eq_right (by omega : 2 * a + 1 ≠ 2 * b + 2)]
  · rw [ite_eq_right (by omega : 2 * a + 2 ≠ 0)]; simpa using integral_sin_int_mul (a + 1 : ℕ)
  · simp only [trigBasisFun_two_mul_add_two, trigBasisFun_two_mul_add_one]
    rw [show (fun x ↦ Real.sin ((a + 1 : ℕ) * x) * Real.cos ((b + 1 : ℕ) * x)) =
        fun x ↦ Real.cos ((b + 1 : ℕ) * x) * Real.sin ((a + 1 : ℕ) * x) by ext x; ring,
      (integral_cos_sin_prod (b + 1) (a + 1) (by omega) (by omega)).2.2,
      ite_eq_right (by omega : 2 * a + 2 ≠ 2 * b + 1)]
  · simp only [trigBasisFun_two_mul_add_two]
    rw [(integral_cos_sin_prod (a + 1) (b + 1) (by omega) (by omega)).2.1,
      ite_eq_right (by omega : 2 * a + 2 ≠ 0)]
    split_ifs <;> first | rfl | omega

/-- Coefficient extraction for real trigonometric polynomials via `L²([0, 2π])` projection. -/
noncomputable def trigCoeff (k : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..(2 * Real.pi), f x * trigBasisFun k x) /
    (if k = 0 then 2 * Real.pi else Real.pi)

theorem trigCoeff_def (k : ℕ) (f : ℝ → ℝ) :
    trigCoeff k f = (∫ x in (0 : ℝ)..(2 * Real.pi), f x * trigBasisFun k x) /
      (if k = 0 then 2 * Real.pi else Real.pi) := rfl

@[simp, grind =] theorem trigCoeff_trigBasisFun (j k : ℕ) :
    trigCoeff k (trigBasisFun j) = if j = k then 1 else 0 := by
  rw [trigCoeff_def, integral_trigBasisFun_mul]
  split_ifs with hjk hk0 hk0'
  · exact div_self (by positivity)
  · omega
  · omega
  · exact div_self Real.pi_ne_zero
  · exact zero_div _
  · exact zero_div _

/-- Additivity of `trigCoeff k` on continuous functions. -/
theorem trigCoeff_add {k : ℕ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    trigCoeff k (f + g) = trigCoeff k f + trigCoeff k g := by
  simp only [trigCoeff_def, Pi.add_apply, add_mul]
  have h1 : IntervalIntegrable (fun x ↦ f x * trigBasisFun k x)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (hf.mul (continuous_trigBasisFun k)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x ↦ g x * trigBasisFun k x)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (hg.mul (continuous_trigBasisFun k)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 h2, add_div]

/-- Subtractivity of `trigCoeff k` on continuous functions. -/
theorem trigCoeff_sub {k : ℕ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    trigCoeff k (f - g) = trigCoeff k f - trigCoeff k g := by
  simp only [trigCoeff_def, Pi.sub_apply, sub_mul]
  have h1 : IntervalIntegrable (fun x ↦ f x * trigBasisFun k x)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (hf.mul (continuous_trigBasisFun k)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x ↦ g x * trigBasisFun k x)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (hg.mul (continuous_trigBasisFun k)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h1 h2, sub_div]

/-- Scalar homogeneity of `trigCoeff k`. -/
theorem trigCoeff_smul (k : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    trigCoeff k (c • f) = c * trigCoeff k f := by
  simp only [trigCoeff_def, Pi.smul_apply, smul_eq_mul, mul_assoc,
    intervalIntegral.integral_const_mul, mul_div_assoc]

/-- Finite-sum linearity of `trigCoeff k` on continuous functions. -/
theorem trigCoeff_sum {ι : Type*} (s : Finset ι) (k : ℕ) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    trigCoeff k (∑ i ∈ s, f i) = ∑ i ∈ s, trigCoeff k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [trigCoeff_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      trigCoeff_add (hf a (mem_insert_self a s))
        (continuous_sum_pi s fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

/-- Linear independence of `{trigBasisFun k | k : ℕ}` over `ℝ`. -/
theorem trigBasisFun_linearIndependent : LinearIndependent ℝ trigBasisFun := by
  rw [linearIndependent_iff']; intro s c hc i hi
  have hzero : trigCoeff i (∑ j ∈ s, c j • trigBasisFun j) = 0 := by rw [hc]; simp [trigCoeff_def]
  rw [trigCoeff_sum s i (f := fun j ↦ c j • trigBasisFun j)
    fun j _ ↦ continuous_const.mul (continuous_trigBasisFun j)] at hzero
  have hsingle : (∑ j ∈ s, trigCoeff i (c j • trigBasisFun j)) = c i := by
    rw [Finset.sum_eq_single i]
    · simp [trigCoeff_smul]
    · intro j _ hji; simp [trigCoeff_smul, hji]
    · intro hni; exact absurd hi hni
  linarith

/-- Linear independence of `{trigBasisFunComplex k | k : ℕ}` over `ℂ`. -/
theorem trigBasisFunComplex_linearIndependent : LinearIndependent ℂ trigBasisFunComplex := by
  rw [linearIndependent_iff']; intro s c hc i hi
  have hre : (∑ j ∈ s, (c j).re • trigBasisFun j) = 0 := by
    ext x; simpa [Finset.sum_apply, Complex.re_sum, smul_eq_mul, Complex.mul_re] using
      congr_arg Complex.re (congrFun hc (x : ℂ))
  have him : (∑ j ∈ s, (c j).im • trigBasisFun j) = 0 := by
    ext x; simpa [Finset.sum_apply, Complex.im_sum, smul_eq_mul, Complex.mul_im] using
      congr_arg Complex.im (congrFun hc (x : ℂ))
  exact Complex.ext
    ((linearIndependent_iff'.mp trigBasisFun_linearIndependent) s (fun j ↦ (c j).re) hre i hi)
    ((linearIndependent_iff'.mp trigBasisFun_linearIndependent) s (fun j ↦ (c j).im) him i hi)

private lemma trigBasisFun_fin_linearIndependent (m : ℕ) :
    LinearIndependent ℝ (fun k : Fin m ↦ trigBasisFun k) :=
  trigBasisFun_linearIndependent.comp Fin.val Fin.val_injective

private lemma trigBasisFunComplex_fin_linearIndependent (m : ℕ) :
    LinearIndependent ℂ (fun k : Fin m ↦ trigBasisFunComplex k) :=
  trigBasisFunComplex_linearIndependent.comp Fin.val Fin.val_injective

/-- Dimension of `trigPolySpaceReal m` over `ℝ`. -/
theorem finrank_trigPolySpaceReal (m : ℕ) : Module.finrank ℝ (trigPolySpaceReal m) = m := by
  rw [trigPolySpaceReal_def, finrank_span_eq_card (trigBasisFun_fin_linearIndependent m),
    Fintype.card_fin]

/-- Dimension of `trigPolySpaceComplex m` over `ℂ`. -/
theorem finrank_trigPolySpaceComplex (m : ℕ) : Module.finrank ℂ (trigPolySpaceComplex m) = m := by
  rw [trigPolySpaceComplex_def,
    finrank_span_eq_card (trigBasisFunComplex_fin_linearIndependent m), Fintype.card_fin]

/-- Canonical finite expansion of a real trigonometric polynomial in `trigPolySpaceReal m`. -/
theorem eq_sum_trigCoeff_of_mem {m : ℕ} {f : ℝ → ℝ} (hf : f ∈ trigPolySpaceReal m) (x : ℝ) :
    f x = ∑ k ∈ Finset.range m, trigCoeff k f * trigBasisFun k x := by
  rw [trigPolySpaceReal_def, Submodule.mem_span_range_iff_exists_fun] at hf; obtain ⟨c, rfl⟩ := hf
  have hsum : ∀ k : Fin m, trigCoeff k.1 (∑ i : Fin m, c i • trigBasisFun i) = c k := fun k ↦ by
    rw [show (∑ i : Fin m, c i • trigBasisFun i) = ∑ i ∈ Finset.univ, c i • trigBasisFun i from rfl,
      trigCoeff_sum Finset.univ k.1 (f := fun i : Fin m ↦ c i • trigBasisFun i)
        fun i _ ↦ continuous_const.mul (continuous_trigBasisFun i)]
    simp_rw [trigCoeff_smul, trigCoeff_trigBasisFun]; rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hne; simp [show (b : ℕ) ≠ k.1 from fun h ↦ hne (Fin.ext h)]
    · intro hni; exact absurd (Finset.mem_univ k) hni
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ trigCoeff k _ * trigBasisFun k x)]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hsum k]

/-- Vanishing of higher-order coefficients `trigCoeff k f` (`m ≤ k`) for `f ∈ T_m(ℝ)`. -/
theorem trigCoeff_eq_zero_of_ge {m k : ℕ} {f : ℝ → ℝ}
    (hf : f ∈ trigPolySpaceReal m) (hk : m ≤ k) : trigCoeff k f = 0 := by
  rw [trigPolySpaceReal_def, Submodule.mem_span_range_iff_exists_fun] at hf; obtain ⟨c, rfl⟩ := hf
  rw [show (∑ i : Fin m, c i • trigBasisFun i) = ∑ i ∈ Finset.univ, c i • trigBasisFun i from rfl,
    trigCoeff_sum Finset.univ k (f := fun i : Fin m ↦ c i • trigBasisFun i)
      fun i _ ↦ continuous_const.mul (continuous_trigBasisFun i)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [trigCoeff_smul, trigCoeff_trigBasisFun, ite_eq_right (by omega), mul_zero]

@[simp, grind =] theorem mem_trigPolySpaceReal_iff {m : ℕ} {f : ℝ → ℝ} :
    f ∈ trigPolySpaceReal m ↔ ∃ c : Fin m → ℝ, ∀ x, f x = ∑ k : Fin m, c k * trigBasisFun k x := by
  rw [trigPolySpaceReal_def, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun x ↦ by simp [← hc, Finset.sum_apply]⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, funext fun x ↦ by simp [hc x, Finset.sum_apply]⟩⟩

@[simp, grind =] theorem mem_trigPolySpaceComplex_iff {m : ℕ} {F : ℂ → ℂ} :
    F ∈ trigPolySpaceComplex m ↔
      ∃ c : Fin m → ℂ, ∀ z, F z = ∑ k : Fin m, c k * trigBasisFunComplex k z := by
  rw [trigPolySpaceComplex_def, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun z ↦ by simp [← hc, Finset.sum_apply]⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, funext fun z ↦ by simp [hc z, Finset.sum_apply]⟩⟩

private lemma sum_range_two_mul_add_one {M : Type*} [AddCommMonoid M] (n : ℕ) (u : ℕ → M) :
    ∑ m ∈ Finset.range (2 * n + 1), u m =
      u 0 + ∑ j ∈ Finset.range n, (u (2 * j + 1) + u (2 * j + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]; abel

private lemma mem_span_two_mul_add_one_iff {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (b cosF sinF : ℕ → M) (h0 : b 0 = cosF 0) (hs0 : sinF 0 = 0)
    (hodd : ∀ j, b (2 * j + 1) = cosF (j + 1)) (heven : ∀ j, b (2 * j + 2) = sinF (j + 1))
    (n : ℕ) {f : M} :
    f ∈ Submodule.span R (Set.range fun k : Fin (2 * n + 1) ↦ b k) ↔
      ∃ a d : ℕ → R, f = ∑ k ∈ Finset.range (n + 1), (a k • cosF k + d k • sinF k) := by
  constructor
  · intro hf; rw [Submodule.mem_span_range_iff_exists_fun] at hf; obtain ⟨c, rfl⟩ := hf
    let c' : ℕ → R := fun m ↦ if hm : m < 2 * n + 1 then c ⟨m, hm⟩ else 0
    have hc_sum : (∑ i : Fin (2 * n + 1), c i • b i) =
        ∑ m ∈ Finset.range (2 * n + 1), c' m • b m := by
      rw [← Fin.sum_univ_eq_sum_range (fun m ↦ c' m • b m)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc : c' i.1 = c i := dite_eq_left i.2; rw [hc]
    refine ⟨fun k ↦ if k = 0 then c' 0 else c' (2 * k - 1),
      fun k ↦ if k = 0 then 0 else c' (2 * k), ?_⟩
    rw [hc_sum, sum_range_two_mul_add_one, Finset.sum_range_succ', add_comm (c' 0 • b 0)]
    simp only [↓reduceIte, zero_smul, add_zero, h0]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ite_eq_right (Nat.succ_ne_zero j), ite_eq_right (Nat.succ_ne_zero j),
      show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show 2 * (j + 1) = 2 * j + 2 by omega,
      hodd, heven]
  · rintro ⟨a, d, rfl⟩
    have hmem_b : ∀ m < 2 * n + 1, b m ∈
        Submodule.span R (Set.range fun k : Fin (2 * n + 1) ↦ b k) := fun m hm ↦
      Submodule.subset_span ⟨(⟨m, hm⟩ : Fin (2 * n + 1)), rfl⟩
    rw [show ∑ k ∈ Finset.range (n + 1), (a k • cosF k + d k • sinF k) =
        a 0 • b 0 + ∑ j ∈ Finset.range n,
          (a (j + 1) • b (2 * j + 1) + d (j + 1) • b (2 * j + 2)) by
      rw [Finset.sum_range_succ', add_comm (a 0 • b 0)]
      simp only [hs0, smul_zero, add_zero, h0]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by rw [hodd, heven]]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem_b 0 (by omega)))
      (Submodule.sum_mem _ fun j hj ↦ ?_)
    have hj' : j < n := Finset.mem_range.mp hj
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem_b (2 * j + 1) (by omega)))
      (Submodule.smul_mem _ _ (hmem_b (2 * j + 2) (by omega)))

private lemma mem_span_two_mul_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (b cosF sinF : ℕ → M) (h0 : b 0 = cosF 0) (hs0 : sinF 0 = 0)
    (hodd : ∀ j, b (2 * j + 1) = cosF (j + 1)) (heven : ∀ j, b (2 * j + 2) = sinF (j + 1))
    {n : ℕ} (hn : 1 ≤ n) {f : M} :
    f ∈ Submodule.span R (Set.range fun k : Fin (2 * n) ↦ b k) ↔
      ∃ a d : ℕ → R, f = a n • cosF n + ∑ k ∈ Finset.range n, (a k • cosF k + d k • sinF k) := by
  have hb_top : b (2 * n - 1) = cosF n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, hodd]
  have hsplit : Submodule.span R (Set.range fun k : Fin (2 * n) ↦ b k) =
      Submodule.span R {b (2 * n - 1)} ⊔
        Submodule.span R (Set.range fun k : Fin (2 * (n - 1) + 1) ↦ b k) := by
    rw [← Submodule.span_union]; congr 1; ext v
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range, Fin.exists_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hk, rfl⟩
      rcases eq_or_lt_of_le (show k ≤ 2 * n - 1 by omega) with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨k, by omega, rfl⟩
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨2 * n - 1, by omega, rfl⟩
      · exact ⟨k, by omega, rfl⟩
  rw [hsplit, Submodule.mem_sup]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    rw [Submodule.mem_span_singleton] at hu; obtain ⟨c, rfl⟩ := hu
    rw [mem_span_two_mul_add_one_iff b cosF sinF h0 hs0 hodd heven (n - 1)] at hv
    obtain ⟨a, d, rfl⟩ := hv
    refine ⟨fun k ↦ if k = n then c else a k, d, ?_⟩; dsimp only
    rw [hb_top, show n - 1 + 1 = n by omega, ite_eq_left rfl]; congr 1
    exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_range.mp hk).ne]
  · rintro ⟨a, d, rfl⟩
    refine ⟨a n • b (2 * n - 1), Submodule.smul_mem _ _ (Submodule.subset_span rfl),
      ∑ k ∈ Finset.range n, (a k • cosF k + d k • sinF k), ?_, ?_⟩
    · rw [mem_span_two_mul_add_one_iff b cosF sinF h0 hs0 hodd heven (n - 1),
        show n - 1 + 1 = n by omega]
      exact ⟨a, d, rfl⟩
    · rw [hb_top]

/-- Explicit trigonometric expansion characterizing `T_{2n}(ℝ)` for `n ≥ 1`. -/
theorem mem_trigPolySpaceReal_two_mul_iff {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} :
    f ∈ trigPolySpaceReal (2 * n) ↔ ∃ a b : ℕ → ℝ, ∀ x, f x = a n * Real.cos (n * x) +
        ∑ k ∈ Finset.range n, (a k * Real.cos (k * x) + b k * Real.sin (k * x)) := by
  have h := mem_span_two_mul_iff (R := ℝ) trigBasisFun
    (fun k x ↦ Real.cos (k * x)) (fun k x ↦ Real.sin (k * x)) (by ext x; simp) (by ext x; simp)
    (fun j ↦ by ext x; simp [trigBasisFun_two_mul_add_one])
    (fun j ↦ by ext x; simp [trigBasisFun_two_mul_add_two]) hn (f := f)
  rw [trigPolySpaceReal_def, h]
  exact ⟨fun ⟨a, b, hf⟩ ↦ ⟨a, b, fun x ↦ by simp [hf, Finset.sum_apply]⟩,
    fun ⟨a, b, hf⟩ ↦ ⟨a, b, funext fun x ↦ by simp [hf x, Finset.sum_apply]⟩⟩

/-- Explicit trigonometric expansion characterizing `T_{2n+1}(ℝ)`. -/
theorem mem_trigPolySpaceReal_two_mul_add_one_iff (n : ℕ) {f : ℝ → ℝ} :
    f ∈ trigPolySpaceReal (2 * n + 1) ↔ ∃ a b : ℕ → ℝ, ∀ x,
      f x = ∑ k ∈ Finset.range (n + 1), (a k * Real.cos (k * x) + b k * Real.sin (k * x)) := by
  have h := mem_span_two_mul_add_one_iff (R := ℝ) trigBasisFun
    (fun k x ↦ Real.cos (k * x)) (fun k x ↦ Real.sin (k * x)) (by ext x; simp) (by ext x; simp)
    (fun j ↦ by ext x; simp [trigBasisFun_two_mul_add_one])
    (fun j ↦ by ext x; simp [trigBasisFun_two_mul_add_two]) n (f := f)
  rw [trigPolySpaceReal_def, h]
  exact ⟨fun ⟨a, b, hf⟩ ↦ ⟨a, b, fun x ↦ by simp [hf, Finset.sum_apply]⟩,
    fun ⟨a, b, hf⟩ ↦ ⟨a, b, funext fun x ↦ by simp [hf x, Finset.sum_apply]⟩⟩

/-- Explicit trigonometric expansion characterizing `T_{2n}(ℂ)` for `n ≥ 1`. -/
theorem mem_trigPolySpaceComplex_two_mul_iff {n : ℕ} (hn : 1 ≤ n) {F : ℂ → ℂ} :
    F ∈ trigPolySpaceComplex (2 * n) ↔ ∃ a b : ℕ → ℂ, ∀ z, F z = a n * Complex.cos (n * z) +
        ∑ k ∈ Finset.range n, (a k * Complex.cos (k * z) + b k * Complex.sin (k * z)) := by
  have h := mem_span_two_mul_iff (R := ℂ) trigBasisFunComplex
    (fun k z ↦ Complex.cos (k * z)) (fun k z ↦ Complex.sin (k * z)) (by ext z; simp)
    (by ext z; simp) (fun j ↦ by ext z; simp [trigBasisFunComplex_two_mul_add_one])
    (fun j ↦ by ext z; simp [trigBasisFunComplex_two_mul_add_two]) hn (f := F)
  rw [trigPolySpaceComplex_def, h]
  exact ⟨fun ⟨a, b, hF⟩ ↦ ⟨a, b, fun z ↦ by simp [hF, Finset.sum_apply]⟩,
    fun ⟨a, b, hF⟩ ↦ ⟨a, b, funext fun z ↦ by simp [hF z, Finset.sum_apply]⟩⟩

/-- Explicit trigonometric expansion characterizing `T_{2n+1}(ℂ)`. -/
theorem mem_trigPolySpaceComplex_two_mul_add_one_iff (n : ℕ) {F : ℂ → ℂ} :
    F ∈ trigPolySpaceComplex (2 * n + 1) ↔ ∃ a b : ℕ → ℂ, ∀ z, F z =
      ∑ k ∈ Finset.range (n + 1), (a k * Complex.cos (k * z) + b k * Complex.sin (k * z)) := by
  have h := mem_span_two_mul_add_one_iff (R := ℂ) trigBasisFunComplex
    (fun k z ↦ Complex.cos (k * z)) (fun k z ↦ Complex.sin (k * z)) (by ext z; simp)
    (by ext z; simp) (fun j ↦ by ext z; simp [trigBasisFunComplex_two_mul_add_one])
    (fun j ↦ by ext z; simp [trigBasisFunComplex_two_mul_add_two]) n (f := F)
  rw [trigPolySpaceComplex_def, h]
  exact ⟨fun ⟨a, b, hF⟩ ↦ ⟨a, b, fun z ↦ by simp [hF, Finset.sum_apply]⟩,
    fun ⟨a, b, hF⟩ ↦ ⟨a, b, funext fun z ↦ by simp [hF z, Finset.sum_apply]⟩⟩

/-- Canonical complexification of a real trigonometric polynomial in `trigPolySpaceReal m`. -/
noncomputable def complexifyTrigPoly (m : ℕ) (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range m, (trigCoeff k f : ℂ) * trigBasisFunComplex k z

theorem complexifyTrigPoly_def (m : ℕ) (f : ℝ → ℝ) (z : ℂ) :
    complexifyTrigPoly m f z =
      ∑ k ∈ Finset.range m, (trigCoeff k f : ℂ) * trigBasisFunComplex k z := rfl

theorem complexifyTrigPoly_succ (m : ℕ) (f : ℝ → ℝ) (z : ℂ) :
    complexifyTrigPoly (m + 1) f z =
      complexifyTrigPoly m f z + (trigCoeff m f : ℂ) * trigBasisFunComplex m z :=
  Finset.sum_range_succ _ m

theorem complexifyTrigPoly_sub (m : ℕ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (z : ℂ) :
    complexifyTrigPoly m (f - g) z = complexifyTrigPoly m f z - complexifyTrigPoly m g z := by
  simp only [complexifyTrigPoly_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [trigCoeff_sub hf hg]; push_cast; ring

/-- Membership of `complexifyTrigPoly m f` in `trigPolySpaceComplex m`. -/
theorem complexifyTrigPoly_mem {m : ℕ} (f : ℝ → ℝ) :
    complexifyTrigPoly m f ∈ trigPolySpaceComplex m := by
  have heq : complexifyTrigPoly m f =
      ∑ k : Fin m, (trigCoeff k f : ℂ) • trigBasisFunComplex k := by
    ext z; rw [complexifyTrigPoly_def, Finset.sum_apply, ← Fin.sum_univ_eq_sum_range]; simp
  rw [heq]
  exact Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (trigBasisFunComplex_mem_trigPolySpaceComplex k.2)

@[simp, grind =] theorem complexifyTrigPoly_ofReal {m : ℕ} {f : ℝ → ℝ}
    (hf : f ∈ trigPolySpaceReal m) (x : ℝ) : complexifyTrigPoly m f (x : ℂ) = (f x : ℂ) := by
  rw [complexifyTrigPoly_def, eq_sum_trigCoeff_of_mem hf x]
  push_cast; exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- If a complex trigonometric polynomial vanishes on `ℝ`, it is identically zero on `ℂ`. -/
theorem eq_zero_of_mem_trigPolySpaceComplex_of_ofReal {m : ℕ} {F : ℂ → ℂ}
    (hF : F ∈ trigPolySpaceComplex m) (hreal : ∀ x : ℝ, F x = 0) : F = 0 := by
  rw [mem_trigPolySpaceComplex_iff] at hF; obtain ⟨c, hc⟩ := hF
  have hli := linearIndependent_iff'.mp (trigBasisFun_fin_linearIndependent m)
  have hre : (∑ k : Fin m, (c k).re • trigBasisFun k) = 0 := by
    ext x; simpa [hc x, Finset.sum_apply, Complex.re_sum, Complex.mul_re] using
      congr_arg Complex.re (hreal x)
  have him : (∑ k : Fin m, (c k).im • trigBasisFun k) = 0 := by
    ext x; simpa [hc x, Finset.sum_apply, Complex.im_sum, Complex.mul_im] using
      congr_arg Complex.im (hreal x)
  have hc0 : ∀ k : Fin m, c k = 0 := fun k ↦ Complex.ext
    (hli Finset.univ (fun j ↦ (c j).re) hre k (Finset.mem_univ k))
    (hli Finset.univ (fun j ↦ (c j).im) him k (Finset.mem_univ k))
  ext z; rw [hc z]; exact Finset.sum_eq_zero fun k _ ↦ by rw [hc0 k, zero_mul]

/-- Real and imaginary parts of a complex trigonometric polynomial on `ℝ` lie in `T_m(ℝ)`. -/
theorem re_im_mem_trigPolySpaceReal_of_mem {m : ℕ} {F : ℂ → ℂ} (hF : F ∈ trigPolySpaceComplex m) :
    (fun x : ℝ ↦ (F x).re) ∈ trigPolySpaceReal m ∧
      (fun x : ℝ ↦ (F x).im) ∈ trigPolySpaceReal m := by
  rw [mem_trigPolySpaceComplex_iff] at hF; obtain ⟨c, hc⟩ := hF
  refine ⟨mem_trigPolySpaceReal_iff.mpr ⟨fun k ↦ (c k).re, fun x ↦ ?_⟩,
    mem_trigPolySpaceReal_iff.mpr ⟨fun k ↦ (c k).im, fun x ↦ ?_⟩⟩ <;>
    simp [hc (x : ℂ), Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im]

/-! #### Finitely Many Real Roots and Strict Positivity of `otpNormSq` -/

/-- A nonzero real trigonometric polynomial has finitely many roots in `[0, 2π]`. -/
theorem trigPolySpaceReal_finite_zeros {m : ℕ} {p : ℝ → ℝ}
    (hp : p ∈ trigPolySpaceReal m) (hp0 : p ≠ 0) :
    ({x ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | p x = 0}).Finite := by
  let P : ℂ → ℂ := complexifyTrigPoly m p
  have hP_an : AnalyticOnNhd ℂ P Set.univ :=
    (differentiable_of_mem_trigPolySpaceComplex
      (complexifyTrigPoly_mem p)).differentiableOn.analyticOnNhd isOpen_univ
  have hP0 : P ≠ 0 := by
    intro hzero; apply hp0; ext x
    have hx : complexifyTrigPoly m p (x : ℂ) = 0 := congrFun hzero x
    rw [complexifyTrigPoly_ofReal hp x] at hx; exact Complex.ofReal_eq_zero.mp hx
  rcases hP_an.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with heq | hne
  · exact absurd (funext fun z ↦ heq (Set.mem_univ z)) hP0
  · let K : Set ℂ := Complex.ofReal '' Set.Icc (0 : ℝ) (2 * Real.pi)
    have hcod : {z : ℂ | P z ≠ 0} ∈ codiscreteWithin K :=
      codiscreteWithin_mono (Set.subset_univ K) hne
    have hK_fin :=
      (isCompact_Icc.image Complex.continuous_ofReal).finite_sdiff_of_mem_codiscreteWithin hcod
    refine (hK_fin.subset ?_).of_finite_image Complex.ofReal_injective.injOn
    rintro z ⟨x, ⟨hx, hpx⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩; simp [P, complexifyTrigPoly_ofReal hp x, hpx]

/-- Strict positivity of `otpNormSq w p` on every nonzero trigonometric polynomial `p`. -/
theorem IsPeriodicWeight.otpNormSq_pos {w : ℝ → ℝ} (hw : IsPeriodicWeight w)
    {m : ℕ} {p : ℝ → ℝ} (hp : p ∈ trigPolySpaceReal m) (hp0 : p ≠ 0) :
    0 < otpNormSq w p := by
  by_contra hle; push Not at hle
  have hzero : otpNormSq w p = 0 := le_antisymm hle (hw.otpNormSq_nonneg p)
  have hint : IntervalIntegrable (fun x ↦ |p x| ^ 2 * w x) MeasureTheory.volume 0 (2 * Real.pi) :=
    hw.intervalIntegrable_mul ((continuous_of_mem_trigPolySpaceReal hp).abs.pow 2) 0 (2 * Real.pi)
  have hae : (fun x ↦ |p x| ^ 2 * w x) =ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))]
      0 := by
    rw [otpNormSq_def, intervalIntegral.integral_of_le (by positivity)] at hzero
    exact (MeasureTheory.integral_eq_zero_iff_of_nonneg
      (fun x ↦ mul_nonneg (sq_nonneg _) (hw.nonneg x)) hint.1).mp hzero
  have hne_ae : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))), p x ≠ 0 := by
    rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_)
      ((trigPolySpaceReal_finite_zeros hp hp0).countable.measure_zero _)
    simp only [Set.mem_ofPred_eq, not_imp, not_not] at hx
    exact ⟨Set.Ioc_subset_Icc_self hx.1, hx.2⟩
  have hw_ae : w =ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))] 0 := by
    filter_upwards [hae, hne_ae] with x hmul hpx
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 (abs_ne_zero.mpr hpx))
  exact hw.integral_pos.ne' (by
    rw [intervalIntegral.integral_of_le (by positivity), MeasureTheory.integral_congr_ae hw_ae]
    simp)

/-- A trigonometric polynomial with zero `otpNormSq` against a periodic weight vanishes. -/
theorem IsPeriodicWeight.eq_zero_of_mem_trigPolySpaceReal_of_otpNormSq_eq_zero
    {w : ℝ → ℝ} (hw : IsPeriodicWeight w) {m : ℕ} {p : ℝ → ℝ}
    (hp : p ∈ trigPolySpaceReal m) (h0 : otpNormSq w p = 0) : p = 0 := by
  by_contra hp0; exact (hw.otpNormSq_pos hp hp0).ne' h0

end Papers.arxiv_2103_03601

end
