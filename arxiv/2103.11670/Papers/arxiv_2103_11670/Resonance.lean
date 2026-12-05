module
/- Source paper attribution (adapted work):
   Authors: Serhiy Yanchuk, Matthias Wolfrum, Tiago Pereira, Dmitry Turaev.
   Title: "Absolute stability and absolute hyperbolicity in systems with discrete time-delays".
   Source: arXiv:2103.11670 (arXiv:2103.11670v1), https://arxiv.org/abs/2103.11670
   (published in Journal of Differential Equations, https://doi.org/10.1016/j.jde.2022.02.026).
   Copyright (c) 2021-2022 Serhiy Yanchuk, Matthias Wolfrum, Tiago Pereira, Dmitry Turaev.
   Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/
   Legal code (including Section 5 Disclaimer of Warranties, provided without warranties):
   https://creativecommons.org/licenses/by/4.0/legalcode
   Adaptation notice: This Lean 4 formalization is an AI-generated adaptation of the source
   paper; the original authors do not endorse this adaptation (no endorsement implied). -/

public import Papers.arxiv_2103_11670.Defs

import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Resonance Reappearance, Absolute Hyperbolicity, and Quasipolynomial Continuation

This module formalizes the resonance reappearance theory, the spectral criterion for absolute
hyperbolicity, right-half-plane root bounds, continuation from zero delays, and large-delay
unstable root persistence for linear systems with multiple discrete time-delays from
Serhiy Yanchuk, Matthias Wolfrum, Tiago Pereira, and Dmitry Turaev, *Absolute stability and
absolute hyperbolicity in systems with discrete time-delays* (`arXiv:2103.11670v1`):

1. **Resonant delays and reappearance of resonances**: explicit resonant delay branches
   `ODE.resonantDelay`, unit-circle phase recovery (`ODE.cexp_neg_I_mul_resonantDelay`),
   characteristic-root substitution (`ODE.delayCharQuasipoly_resonantDelay_eq_zero`,
   `ODE.delayCharQuasipoly_resonantDelay_coe_eq_zero`,
   `ODE.det_neg_I_smul_add_resonantDelay_eq_zero`), countably many nonnegative resonant delay
   tuples (`ODE.exists_nonneg_resonantDelay`, `ODE.exists_injective_nonneg_resonantDelays`), and
   hierarchically large resonant delays at arbitrarily small scale `ε > 0`
   (`ODE.exists_hierarchicalDelay_resonant_lt`).
2. **Criterion for absolute hyperbolicity**: exact equivalence between `ODE.IsAbsolutelyHyperbolic`
   and the nonsingularity of `ODE.feedbackMatrix A₀ A 0` together with absence of nonzero purely
   imaginary eigenvalues across the torus feedback family
   (`ODE.isAbsolutelyHyperbolic_iff_isUnit_and_no_resonance`).
3. **Quasipolynomial root bounds, continuation, and large-delay persistence**: uniform
   closed-right-half-plane norm bound (`ODE.exists_norm_bound_of_delayCharQuasipoly_eq_zero`),
   Hurwitz-theorem continuation of stability from zero delays to arbitrary nonnegative delays under
   absolute hyperbolicity (`ODE.isAbsolutelyStable_of_isHurwitz_zero_and_isAbsolutelyHyperbolic`),
   and Rouché-theorem persistence of strictly unstable eigenvalues of `A₀` for all sufficiently
   large delays (`ODE.exists_large_delay_unstable_root_of_re_pos`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2103_11670`:

* `ODE.resonantDelay`, `ODE.resonantDelay_def`, `ODE.resonantDelay_apply`,
  `ODE.neg_mul_resonantDelay_coe_angle`, `ODE.cexp_neg_I_mul_resonantDelay`.
* `ODE.delayCharQuasipoly_resonantDelay_coe_eq_zero`,
  `ODE.delayCharQuasipoly_resonantDelay_eq_zero`,
  `ODE.det_neg_I_smul_add_resonantDelay_eq_zero`.
* `ODE.strictMono_resonantDelay`, `ODE.exists_nonneg_resonantDelay`,
  `ODE.exists_injective_nonneg_resonantDelays`, `ODE.exists_hierarchicalDelay_resonant_lt`.
* `ODE.isAbsolutelyHyperbolic_iff_isUnit_and_no_resonance`.
* `ODE.exists_norm_bound_of_delayCharQuasipoly_eq_zero`,
  `ODE.isAbsolutelyStable_of_isHurwitz_zero_and_isAbsolutelyHyperbolic`,
  `ODE.exists_large_delay_unstable_root_of_re_pos`.

## Source correspondence

- Source file: `as-v15.tex` (`arXiv:2103.11670v1`).
- Reappearance of resonances ``, ``,
  ``, ``: `ODE.resonantDelay`, `ODE.cexp_neg_I_mul_resonantDelay`,
  `ODE.delayCharQuasipoly_resonantDelay_eq_zero`,
  `ODE.delayCharQuasipoly_resonantDelay_coe_eq_zero`,
  `ODE.det_neg_I_smul_add_resonantDelay_eq_zero`, `ODE.exists_nonneg_resonantDelay`,
  `ODE.exists_injective_nonneg_resonantDelays`, `ODE.exists_hierarchicalDelay_resonant_lt`.
- Criterion for absolute hyperbolicity in `` (`as-v15.tex`, lines 209–210 and
  1215–1226): `ODE.isAbsolutelyHyperbolic_iff_isUnit_and_no_resonance`.
- Zero-to-positive delay root continuation (`as-v15.tex`, lines 1135–1161):
  `ODE.exists_norm_bound_of_delayCharQuasipoly_eq_zero`,
  `ODE.isAbsolutelyStable_of_isHurwitz_zero_and_isAbsolutelyHyperbolic`.
- Large-delay persistence of strictly unstable instantaneous eigenvalues ``,
  `` (`as-v15.tex`, lines 907–922 and 1174–1188):
  `ODE.exists_large_delay_unstable_root_of_re_pos`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_11670

open Filter Metric Set Topology
open scoped _root_.Matrix

namespace ODE

/-! ### Resonant Delays and Reappearance of Resonances -/

section ResonantDelayScalar

/-- The **resonant delay** $\tau = \frac{2\pi}{\omega_0} n - \frac{\varphi}{\omega_0}$ associated
with frequency `ω₀ : ℝ`, real phase `φ : ℝ`, and integer branch index `n : ℤ`. -/
noncomputable def resonantDelay (ω₀ φ : ℝ) (n : ℤ) : ℝ :=
  2 * Real.pi / ω₀ * (n : ℝ) - φ / ω₀

/-- Definitional unfolding of `ODE.resonantDelay`. -/
theorem resonantDelay_def (ω₀ φ : ℝ) :
    resonantDelay ω₀ φ = fun n : ℤ ↦ 2 * Real.pi / ω₀ * (n : ℝ) - φ / ω₀ := by rfl

/-- Evaluation of `ODE.resonantDelay` at branch index `n : ℤ`. -/
@[simp, grind =]
theorem resonantDelay_apply (ω₀ φ : ℝ) (n : ℤ) :
    resonantDelay ω₀ φ n = 2 * Real.pi / ω₀ * (n : ℝ) - φ / ω₀ := by rfl

private lemma coe_nat_mul_two_pi (k : ℕ) : (((k : ℝ) * (2 * Real.pi) : ℝ) : Real.Angle) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [add_one_mul, Real.Angle.coe_add, ih, Real.Angle.coe_two_pi, zero_add]

private lemma coe_int_mul_two_pi (n : ℤ) : (((n : ℝ) * (2 * Real.pi) : ℝ) : Real.Angle) = 0 := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · exact coe_nat_mul_two_pi k
  · push_cast
    rw [neg_mul, Real.Angle.coe_neg, coe_nat_mul_two_pi k, neg_zero]

/-- For `ω₀ ≠ 0`, multiplying `ODE.resonantDelay ω₀ φ n` by `-ω₀` recovers `(φ : Real.Angle)`
modulo `2π`. -/
theorem neg_mul_resonantDelay_coe_angle {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (φ : ℝ) (n : ℤ) :
    ((-ω₀ * resonantDelay ω₀ φ n : ℝ) : Real.Angle) = (φ : Real.Angle) := by
  have hval : -ω₀ * resonantDelay ω₀ φ n = φ - (n : ℝ) * (2 * Real.pi) := by
    rw [resonantDelay_apply]
    field_simp [hω₀]
    ring
  rw [hval, Real.Angle.coe_sub, coe_int_mul_two_pi, sub_zero]

/-- For `ω₀ ≠ 0`, evaluating $e^{-(i\omega_0)\tau}$ at $\tau = \mathrm{resonantDelay}(\omega_0,
\varphi, n)$ yields the unit-circle phase $((φ : \mathrm{Real.Angle}).\mathrm{toCircle} : ℂ)$. -/
theorem cexp_neg_I_mul_resonantDelay {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (φ : ℝ) (n : ℤ) :
    Complex.exp (-(Complex.I * (ω₀ : ℂ)) * (resonantDelay ω₀ φ n : ℂ)) =
      ((φ : Real.Angle).toCircle : ℂ) := by
  rw [← neg_mul_resonantDelay_coe_angle hω₀ φ n, Real.Angle.toCircle_coe, Circle.coe_exp]
  congr 1
  push_cast
  ring

private lemma resonantDelay_step {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (φ : ℝ) (n₀ : ℤ) (j : ℕ) :
    resonantDelay ω₀ φ (if 0 < ω₀ then n₀ + (j : ℤ) else n₀ - (j : ℤ)) =
      resonantDelay ω₀ φ n₀ + 2 * Real.pi / |ω₀| * (j : ℝ) := by
  by_cases hpos : 0 < ω₀
  · simp only [hpos, ↓reduceIte, resonantDelay_apply, Int.cast_add, Int.cast_natCast,
      abs_of_pos hpos]
    ring
  · have hneg : ω₀ < 0 := lt_of_le_of_ne (not_lt.1 hpos) hω₀
    simp only [hpos, ↓reduceIte, resonantDelay_apply, Int.cast_sub, Int.cast_natCast,
      abs_of_neg hneg, div_neg]
    ring

/-- For `ω₀ ≠ 0`, stepping the integer branch index upward when `0 < ω₀` and downward when
`ω₀ < 0` yields a strictly increasing sequence of resonant delays. -/
theorem strictMono_resonantDelay {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (φ : ℝ) (n₀ : ℤ) :
    StrictMono (fun j : ℕ ↦
      resonantDelay ω₀ φ (if 0 < ω₀ then n₀ + (j : ℤ) else n₀ - (j : ℤ))) := by
  intro j₁ j₂ hj
  dsimp only
  rw [resonantDelay_step hω₀ φ n₀ j₁, resonantDelay_step hω₀ φ n₀ j₂]
  have hstep : 0 < 2 * Real.pi / |ω₀| := div_pos Real.two_pi_pos (abs_pos.2 hω₀)
  have hj' : (j₁ : ℝ) < (j₂ : ℝ) := Nat.cast_lt.2 hj
  linarith [mul_lt_mul_of_pos_left hj' hstep]

/-- For every nonzero frequency `ω₀` and real phase `φ`, there exists a base integer `n₀ : ℤ` such
that all subsequent resonant delays in the sign-adapted progression are nonnegative. -/
theorem exists_nonneg_resonantDelay {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (φ : ℝ) :
    ∃ n₀ : ℤ, ∀ j : ℕ,
      0 ≤ resonantDelay ω₀ φ (if 0 < ω₀ then n₀ + (j : ℤ) else n₀ - (j : ℤ)) := by
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hstep : 0 ≤ 2 * Real.pi / |ω₀| := (div_pos hpi (abs_pos.2 hω₀)).le
  by_cases hpos : 0 < ω₀
  · refine ⟨⌈φ / (2 * Real.pi)⌉, fun j ↦ ?_⟩
    rw [resonantDelay_step hω₀ φ _ j]
    have hceil : φ ≤ 2 * Real.pi * (⌈φ / (2 * Real.pi)⌉ : ℝ) := by
      have hle := Int.le_ceil (φ / (2 * Real.pi))
      rwa [div_le_iff₀ hpi, mul_comm] at hle
    have hbase : 0 ≤ resonantDelay ω₀ φ ⌈φ / (2 * Real.pi)⌉ := by
      rw [resonantDelay_apply, div_mul_eq_mul_div, ← sub_div]
      exact div_nonneg (sub_nonneg.2 hceil) hpos.le
    exact add_nonneg hbase (mul_nonneg hstep (Nat.cast_nonneg j))
  · have hneg : ω₀ < 0 := lt_of_le_of_ne (not_lt.1 hpos) hω₀
    refine ⟨⌊φ / (2 * Real.pi)⌋, fun j ↦ ?_⟩
    rw [resonantDelay_step hω₀ φ _ j]
    have hfloor : 2 * Real.pi * (⌊φ / (2 * Real.pi)⌋ : ℝ) ≤ φ := by
      have hle := Int.floor_le (φ / (2 * Real.pi))
      rwa [le_div_iff₀ hpi, mul_comm] at hle
    have hbase : 0 ≤ resonantDelay ω₀ φ ⌊φ / (2 * Real.pi)⌋ := by
      rw [resonantDelay_apply, div_mul_eq_mul_div, ← sub_div]
      exact div_nonneg_of_nonpos (sub_nonpos.2 hfloor) hneg.le
    exact add_nonneg hbase (mul_nonneg hstep (Nat.cast_nonneg j))

end ResonantDelayScalar

section ResonanceAndStability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- **Resonant characteristic-root substitution (real phase lifts).** If `Complex.I * ω₀` with
`ω₀ ≠ 0` lies in the spectrum of `feedbackMatrix A₀ A (fun k ↦ (φ k : Real.Angle))`, then
`Complex.I * ω₀` is a root of `delayCharQuasipoly` at every integer branch tuple `n : Fin m → ℤ` of
resonant delays `resonantDelay ω₀ (φ k) (n k)`. -/
theorem delayCharQuasipoly_resonantDelay_coe_eq_zero
    {A₀ : Matrix ι ι ℂ} {A : Fin m → Matrix ι ι ℂ} {φ : Fin m → ℝ} {ω₀ : ℝ}
    (hω₀ : ω₀ ≠ 0)
    (hres : Complex.I * (ω₀ : ℂ) ∈
      spectrum ℂ (feedbackMatrix A₀ A (fun k ↦ (φ k : Real.Angle))))
    (n : Fin m → ℤ) :
    delayCharQuasipoly A₀ A (fun k ↦ resonantDelay ω₀ (φ k) (n k)) (Complex.I * (ω₀ : ℂ)) = 0 := by
  rw [delayCharQuasipoly_imag_eq_zero_iff]
  have hΦ : (fun k : Fin m ↦ ((-ω₀ * resonantDelay ω₀ (φ k) (n k) : ℝ) : Real.Angle)) =
      fun k : Fin m ↦ (φ k : Real.Angle) := by
    ext k
    exact neg_mul_resonantDelay_coe_angle hω₀ (φ k) (n k)
  rwa [hΦ]

/-- **Resonant characteristic-root substitution (`Real.Angle` phases).** If `Complex.I * ω₀` with
`ω₀ ≠ 0` lies in `spectrum ℂ (feedbackMatrix A₀ A Φ)`, then `Complex.I * ω₀` solves the
characteristic equation `delayCharQuasipoly A₀ A τ (Complex.I * ω₀) = 0` at
`τ k = resonantDelay ω₀ (Φ k).toReal (n k)` for every `n : Fin m → ℤ`. -/
theorem delayCharQuasipoly_resonantDelay_eq_zero
    {A₀ : Matrix ι ι ℂ} {A : Fin m → Matrix ι ι ℂ} {Φ : Fin m → Real.Angle} {ω₀ : ℝ}
    (hω₀ : ω₀ ≠ 0)
    (hres : Complex.I * (ω₀ : ℂ) ∈ spectrum ℂ (feedbackMatrix A₀ A Φ))
    (n : Fin m → ℤ) :
    delayCharQuasipoly A₀ A (fun k ↦ resonantDelay ω₀ (Φ k).toReal (n k))
      (Complex.I * (ω₀ : ℂ)) = 0 := by
  apply delayCharQuasipoly_resonantDelay_coe_eq_zero hω₀ _ n
  simpa only [Real.Angle.coe_toReal] using hres

/-- **Determinant form of resonant characteristic-root substitution.** If `Complex.I * ω₀` with
`ω₀ ≠ 0` lies in `spectrum ℂ (feedbackMatrix A₀ A (fun k ↦ (φ k : Real.Angle)))`, then
$\det\bigl(-i\omega_0 I + A_0 + \sum_{k=1}^m e^{-i\omega_0 \tau_k} A_k\bigr) = 0$ holds for every
resonant delay tuple $\tau_k = \mathrm{resonantDelay}(\omega_0, \varphi_k, n_k)$. -/
theorem det_neg_I_smul_add_resonantDelay_eq_zero
    {A₀ : Matrix ι ι ℂ} {A : Fin m → Matrix ι ι ℂ} {φ : Fin m → ℝ} {ω₀ : ℝ}
    (hω₀ : ω₀ ≠ 0)
    (hres : Complex.I * (ω₀ : ℂ) ∈
      spectrum ℂ (feedbackMatrix A₀ A (fun k ↦ (φ k : Real.Angle))))
    (n : Fin m → ℤ) :
    ((-(Complex.I * (ω₀ : ℂ))) • (1 : Matrix ι ι ℂ) + A₀ +
      ∑ k : Fin m,
        Complex.exp (-(Complex.I * (ω₀ : ℂ)) * (resonantDelay ω₀ (φ k) (n k) : ℂ)) •
          A k).det = 0 := by
  have hzero := delayCharQuasipoly_resonantDelay_coe_eq_zero hω₀ hres n
  rw [delayCharQuasipoly_def, delayCharMatrix_def] at hzero
  have hneg :
      (-(Complex.I * (ω₀ : ℂ))) • (1 : Matrix ι ι ℂ) + A₀ +
        ∑ k : Fin m,
          Complex.exp (-(Complex.I * (ω₀ : ℂ)) * (resonantDelay ω₀ (φ k) (n k) : ℂ)) • A k =
      -((Complex.I * (ω₀ : ℂ)) • (1 : Matrix ι ι ℂ) - A₀ -
        ∑ k : Fin m,
          Complex.exp (-(Complex.I * (ω₀ : ℂ)) * (resonantDelay ω₀ (φ k) (n k) : ℂ)) • A k) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply]
    ring
  rw [hneg, Matrix.det_neg, hzero, mul_zero]

/-- **Countably infinite family of nonnegative resonant delay tuples.** When `0 < m` and a nonzero
purely imaginary eigenvalue `Complex.I * ω₀` lies in `spectrum ℂ (feedbackMatrix A₀ A Φ)`, there
exists an injective sequence `τ : ℕ → Fin m → ℝ` of componentwise nonnegative resonant delay tuples
at each of which `Complex.I * ω₀` is a root of `delayCharQuasipoly A₀ A (τ j)`. -/
theorem exists_injective_nonneg_resonantDelays
    {A₀ : Matrix ι ι ℂ} {A : Fin m → Matrix ι ι ℂ} {Φ : Fin m → Real.Angle} {ω₀ : ℝ}
    (hm : 0 < m) (hω₀ : ω₀ ≠ 0)
    (hres : Complex.I * (ω₀ : ℂ) ∈ spectrum ℂ (feedbackMatrix A₀ A Φ)) :
    ∃ (τ : ℕ → Fin m → ℝ) (n : ℕ → Fin m → ℤ),
      Function.Injective τ ∧
      (∀ (j : ℕ) (k : Fin m), 0 ≤ τ j k) ∧
      (∀ (j : ℕ) (k : Fin m), τ j k = resonantDelay ω₀ (Φ k).toReal (n j k)) ∧
      (∀ j : ℕ, delayCharQuasipoly A₀ A (τ j) (Complex.I * (ω₀ : ℂ)) = 0) := by
  choose n₀ hn₀ using fun k : Fin m ↦ exists_nonneg_resonantDelay hω₀ (Φ k).toReal
  let n : ℕ → Fin m → ℤ := fun j k ↦ if 0 < ω₀ then n₀ k + (j : ℤ) else n₀ k - (j : ℤ)
  let τ : ℕ → Fin m → ℝ := fun j k ↦ resonantDelay ω₀ (Φ k).toReal (n j k)
  refine ⟨τ, n, ?_, fun j k ↦ hn₀ k j, fun _ _ ↦ rfl, fun j ↦
    delayCharQuasipoly_resonantDelay_eq_zero hω₀ hres (n j)⟩
  intro j₁ j₂ hτ
  let k₀ : Fin m := ⟨0, hm⟩
  have hk₀ : τ j₁ k₀ = τ j₂ k₀ := congr_fun hτ k₀
  exact (strictMono_resonantDelay hω₀ (Φ k₀).toReal (n₀ k₀)).injective hk₀

/-- **Reappearance of resonances at hierarchically large delays.** If `ω₀ ≠ 0` and
`Complex.I * ω₀ ∈ spectrum ℂ (feedbackMatrix A₀ A Φ)`, then for every `ε₀ > 0` there exist
`ε ∈ Set.Ioo 0 ε₀`, a hierarchical delay scale `ν : Fin m → ℝ` satisfying `IsHierarchicalScale ε ν`,
and integer indices `n : Fin m → ℤ` such that `hierarchicalDelay ε ν` coincides componentwise with
the resonant delays `resonantDelay ω₀ (Φ k).toReal (n k)` and `Complex.I * ω₀` solves
`delayCharQuasipoly A₀ A (hierarchicalDelay ε ν) (Complex.I * ω₀) = 0`. -/
theorem exists_hierarchicalDelay_resonant_lt
    {A₀ : Matrix ι ι ℂ} {A : Fin m → Matrix ι ι ℂ} {Φ : Fin m → Real.Angle} {ω₀ : ℝ}
    (hω₀ : ω₀ ≠ 0)
    (hres : Complex.I * (ω₀ : ℂ) ∈ spectrum ℂ (feedbackMatrix A₀ A Φ))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (ε : ℝ) (ν : Fin m → ℝ) (n : Fin m → ℤ),
      ε ∈ Set.Ioo 0 ε₀ ∧
      IsHierarchicalScale ε ν ∧
      (∀ k : Fin m, hierarchicalDelay ε ν k = resonantDelay ω₀ (Φ k).toReal (n k)) ∧
      delayCharQuasipoly A₀ A (hierarchicalDelay ε ν) (Complex.I * (ω₀ : ℂ)) = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨ε₀ / 2, Fin.elim0, Fin.elim0, ⟨half_pos hε₀, half_lt_self hε₀⟩,
      isHierarchicalScale_iff.2 ⟨fun k ↦ k.elim0, fun k ↦ k.elim0⟩, fun k ↦ k.elim0, ?_⟩
    have hfun : hierarchicalDelay (ε₀ / 2) Fin.elim0 =
        fun k : Fin 0 ↦ resonantDelay ω₀ (Φ k).toReal (Fin.elim0 k) :=
      funext fun k ↦ k.elim0
    rw [hfun]
    exact delayCharQuasipoly_resonantDelay_eq_zero hω₀ hres Fin.elim0
  · let k₀ : Fin m := ⟨0, hm⟩
    have habs : 0 < |ω₀| := abs_pos.2 hω₀
    have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
    have hstep : 0 < 2 * Real.pi / |ω₀| := div_pos hpi habs
    obtain ⟨n_base, hn_base⟩ := exists_nonneg_resonantDelay hω₀ (Φ k₀).toReal
    let M : ℝ := max (1 / ε₀) (2 * Real.pi / |ω₀|)
    obtain ⟨j, hj⟩ := exists_nat_gt (M / (2 * Real.pi / |ω₀|))
    let n₀ : ℤ := if 0 < ω₀ then n_base + (j : ℤ) else n_base - (j : ℤ)
    let τ₁ : ℝ := resonantDelay ω₀ (Φ k₀).toReal n₀
    have hbase0 : 0 ≤ resonantDelay ω₀ (Φ k₀).toReal n_base := by
      have h0 := hn_base 0
      simpa only [Nat.cast_zero, add_zero, sub_zero, ite_self] using h0
    have hM_lt : M < τ₁ := by
      have hmul : M < 2 * Real.pi / |ω₀| * (j : ℝ) := by
        rwa [div_lt_iff₀ hstep, mul_comm] at hj
      have hstep_eq := resonantDelay_step hω₀ (Φ k₀).toReal n_base j
      dsimp only [τ₁, n₀]
      linarith
    have hinv_lt : 1 / ε₀ < τ₁ := (le_max_left _ _).trans_lt hM_lt
    have hratio_lt : 2 * Real.pi / |ω₀| < τ₁ := (le_max_right _ _).trans_lt hM_lt
    have hτ₁_pos : 0 < τ₁ := (one_div_pos.2 hε₀).trans hinv_lt
    let ε : ℝ := τ₁⁻¹
    have hε_pos : 0 < ε := inv_pos.2 hτ₁_pos
    have hε_lt : ε < ε₀ := by
      rw [one_div] at hinv_lt
      exact (inv_lt_comm₀ hε₀ hτ₁_pos).1 hinv_lt
    have hε_small : 2 * Real.pi * ε / |ω₀| < 1 := by
      have hmul := mul_lt_mul_of_pos_right hratio_lt hε_pos
      simpa only [ε, mul_inv_cancel₀ hτ₁_pos.ne', div_mul_eq_mul_div] using hmul
    let α : Fin m → ℝ := fun k ↦
      (Φ k).toReal / (2 * Real.pi) + ω₀ / (2 * Real.pi * ε ^ (k.val + 1))
    let n : Fin m → ℤ := fun k ↦
      if k.val = 0 then n₀ else if 0 < ω₀ then ⌈α k⌉ else ⌊α k⌋
    let ν : Fin m → ℝ := fun k ↦ resonantDelay ω₀ (Φ k).toReal (n k) * ε ^ (k.val + 1)
    have hdelay : ∀ k : Fin m,
        hierarchicalDelay ε ν k = resonantDelay ω₀ (Φ k).toReal (n k) := by
      intro k
      rw [hierarchicalDelay_apply]
      dsimp only [ν]
      have hpow_ne : ε ^ (k.val + 1) ≠ 0 := pow_ne_zero (k.val + 1) hε_pos.ne'
      rw [mul_assoc, mul_inv_cancel₀ hpow_ne, mul_one]
    have hscale : IsHierarchicalScale ε ν := by
      rw [isHierarchicalScale_iff]
      refine ⟨fun k hk0 ↦ ?_, fun k hkpos ↦ ?_⟩
      · have hk_eq : k = k₀ := Fin.ext hk0
        subst hk_eq
        change resonantDelay ω₀ (Φ k₀).toReal (n k₀) * ε ^ (0 + 1) = 1
        have hnk₀ : n k₀ = n₀ := by simp [n, k₀]
        rw [hnk₀, zero_add, pow_one]
        exact mul_inv_cancel₀ hτ₁_pos.ne'
      · have hk_ne : k.val ≠ 0 := hkpos.ne'
        have hnk : n k = (if 0 < ω₀ then ⌈α k⌉ else ⌊α k⌋) := by simp [n, hk_ne]
        have hpow_pos : 0 < ε ^ (k.val + 1) := pow_pos hε_pos (k.val + 1)
        have hν_eq : ν k =
            1 + ((n k : ℝ) - α k) * (2 * Real.pi * ε ^ (k.val + 1) / ω₀) := by
          dsimp only [ν, α]
          rw [resonantDelay_apply]
          have hpi_ne : (2 : ℝ) * Real.pi ≠ 0 := hpi.ne'
          have hpow_ne : ε ^ (k.val + 1) ≠ 0 := hpow_pos.ne'
          field_simp [hω₀, hpi_ne, hpow_ne]
          ring
        have hfac_lt : 2 * Real.pi * ε ^ (k.val + 1) / |ω₀| < ε ^ k.val := by
          have hrewrite : 2 * Real.pi * ε ^ (k.val + 1) / |ω₀| =
              (2 * Real.pi * ε / |ω₀|) * ε ^ k.val := by
            rw [pow_succ']
            ring
          rw [hrewrite]
          simpa only [one_mul] using mul_lt_mul_of_pos_right hε_small (pow_pos hε_pos k.val)
        rw [Set.mem_Ico, hν_eq]
        by_cases hpos : 0 < ω₀
        · have hnk_pos : n k = ⌈α k⌉ := by simp [hnk, hpos]
          rw [hnk_pos, ← abs_of_pos hpos]
          have hdiff_nn : 0 ≤ (⌈α k⌉ : ℝ) - α k := sub_nonneg.2 (Int.le_ceil (α k))
          have hdiff_lt : (⌈α k⌉ : ℝ) - α k < 1 := sub_lt_iff_lt_add'.2 (Int.ceil_lt_add_one (α k))
          have hfac_pos : 0 < 2 * Real.pi * ε ^ (k.val + 1) / |ω₀| :=
            div_pos (mul_pos hpi hpow_pos) habs
          refine ⟨le_add_of_nonneg_right (mul_nonneg hdiff_nn hfac_pos.le), ?_⟩
          have hprod_lt : ((⌈α k⌉ : ℝ) - α k) * (2 * Real.pi * ε ^ (k.val + 1) / |ω₀|) <
              1 * (2 * Real.pi * ε ^ (k.val + 1) / |ω₀|) :=
            mul_lt_mul_of_pos_right hdiff_lt hfac_pos
          linarith
        · have hneg : ω₀ < 0 := lt_of_le_of_ne (not_lt.1 hpos) hω₀
          have hnk_neg : n k = ⌊α k⌋ := by simp [hnk, hpos]
          rw [hnk_neg]
          have hflip : ((⌊α k⌋ : ℝ) - α k) * (2 * Real.pi * ε ^ (k.val + 1) / ω₀) =
              (α k - (⌊α k⌋ : ℝ)) * (2 * Real.pi * ε ^ (k.val + 1) / |ω₀|) := by
            rw [abs_of_neg hneg, div_neg]
            ring
          rw [hflip]
          have hdiff_nn : 0 ≤ α k - (⌊α k⌋ : ℝ) := sub_nonneg.2 (Int.floor_le (α k))
          have hdiff_lt : α k - (⌊α k⌋ : ℝ) < 1 := by
            linarith [Int.sub_one_lt_floor (α k)]
          have hfac_pos : 0 < 2 * Real.pi * ε ^ (k.val + 1) / |ω₀| :=
            div_pos (mul_pos hpi hpow_pos) habs
          refine ⟨le_add_of_nonneg_right (mul_nonneg hdiff_nn hfac_pos.le), ?_⟩
          have hprod_lt : (α k - (⌊α k⌋ : ℝ)) * (2 * Real.pi * ε ^ (k.val + 1) / |ω₀|) <
              1 * (2 * Real.pi * ε ^ (k.val + 1) / |ω₀|) :=
            mul_lt_mul_of_pos_right hdiff_lt hfac_pos
          linarith
    refine ⟨ε, ν, n, ⟨hε_pos, hε_lt⟩, hscale, hdelay, ?_⟩
    rw [funext hdelay]
    exact delayCharQuasipoly_resonantDelay_eq_zero hω₀ hres n

/-! ### Spectral Criterion for Absolute Hyperbolicity -/

/-- **Criterion for absolute hyperbolicity.** A linear discrete-delay system `(A₀, A)` is
absolutely hyperbolic if and only if the zero-phase feedback matrix `feedbackMatrix A₀ A 0` is
nonsingular (`IsUnit`) and no nonzero purely imaginary value `Complex.I * ω` (`ω ≠ 0`) lies in
`spectrum ℂ (feedbackMatrix A₀ A Φ)` for any phase vector `Φ : Fin m → Real.Angle`. -/
theorem isAbsolutelyHyperbolic_iff_isUnit_and_no_resonance
    (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ) :
    IsAbsolutelyHyperbolic A₀ A ↔
      IsUnit (feedbackMatrix A₀ A 0) ∧
        ∀ (Φ : Fin m → Real.Angle) (ω : ℝ), ω ≠ 0 →
          Complex.I * (ω : ℂ) ∉ spectrum ℂ (feedbackMatrix A₀ A Φ) := by
  constructor
  · intro hhyp
    refine ⟨hhyp.isUnit_feedbackMatrix_zero, fun Φ ω hω hres ↦ ?_⟩
    choose n₀ hn₀ using fun k : Fin m ↦ exists_nonneg_resonantDelay hω (Φ k).toReal
    have hτ : ∀ k : Fin m, 0 ≤ resonantDelay ω (Φ k).toReal (n₀ k) := by
      intro k
      have h0 := hn₀ k 0
      simpa only [Nat.cast_zero, add_zero, sub_zero, ite_self] using h0
    have hroot := delayCharQuasipoly_resonantDelay_eq_zero hω hres n₀
    have hre := isAbsolutelyHyperbolic_iff.1 hhyp _ hτ (Complex.I * (ω : ℂ)) hroot
    simp at hre
  · rintro ⟨hunit, hnores⟩
    rw [isAbsolutelyHyperbolic_iff]
    intro τ _ s hs hre
    have hs_eq : s = Complex.I * (s.im : ℂ) := by
      apply Complex.ext <;> simp [hre]
    rw [hs_eq] at hs
    by_cases hω : s.im = 0
    · rw [hω, Complex.ofReal_zero, mul_zero] at hs
      exact (delayCharQuasipoly_zero_eq_zero_iff A₀ A τ).1 hs hunit
    · exact hnores (fun k ↦ ((-s.im * τ k : ℝ) : Real.Angle)) s.im hω
        ((delayCharQuasipoly_imag_eq_zero_iff A₀ A τ s.im).1 hs)

/-! ### Right-Half-Plane Root Bounds, Zero-Delay Continuation, and Large-Delay Persistence -/

/-- **Uniform closed-right-half-plane root bound for `ODE.delayCharQuasipoly`.** For every linear
discrete-delay system `(A₀, A)`, there exists `R > 0` such that for all nonnegative delay vectors
`τ k ≥ 0` and all roots `s : ℂ` of `delayCharQuasipoly A₀ A τ` with `0 ≤ s.re`, one has
`‖s‖ ≤ R`. -/
theorem exists_norm_bound_of_delayCharQuasipoly_eq_zero
    (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ) :
    ∃ R : ℝ, 0 < R ∧ ∀ (τ : Fin m → ℝ), (∀ k, 0 ≤ τ k) →
      ∀ s : ℂ, 0 ≤ s.re → delayCharQuasipoly A₀ A τ s = 0 → ‖s‖ ≤ R := by
  open scoped Matrix.Norms.Operator in
  let R : ℝ := ‖A₀‖ + (∑ k : Fin m, ‖A k‖) + 1
  have hR_pos : 0 < R := by
    have hsum : 0 ≤ ∑ k : Fin m, ‖A k‖ := Finset.sum_nonneg fun k _ ↦ norm_nonneg (A k)
    have hA₀ : 0 ≤ ‖A₀‖ := norm_nonneg A₀
    dsimp only [R]
    linarith
  refine ⟨R, hR_pos, fun τ hτ s hs_re hs_zero ↦ ?_⟩
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · rw [delayCharQuasipoly_def] at hs_zero
    simp [Matrix.det_isEmpty] at hs_zero
  · rw [delayCharQuasipoly_def, delayCharMatrix_def, sub_sub,
      ← Matrix.mem_spectrum_complex_iff_det_eq_zero] at hs_zero
    have hle := spectrum.norm_le_norm_of_mem hs_zero
    have hmat : ‖A₀ + ∑ k : Fin m, Complex.exp (-s * (τ k : ℂ)) • A k‖ ≤
        ‖A₀‖ + ∑ k : Fin m, ‖A k‖ := by
      have hadd := norm_add_le A₀ (∑ k : Fin m, Complex.exp (-s * (τ k : ℂ)) • A k)
      have hsum : ‖∑ k : Fin m, Complex.exp (-s * (τ k : ℂ)) • A k‖ ≤ ∑ k : Fin m, ‖A k‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [norm_smul, Complex.norm_exp]
        have hre_le : (-s * (τ k : ℂ)).re ≤ 0 := by
          have hre_eq : (-s * (τ k : ℂ)).re = -s.re * τ k := by simp
          rw [hre_eq]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hs_re) (hτ k)
        have hexp_le : Real.exp ((-s * (τ k : ℂ)).re) ≤ 1 := Real.exp_le_one_iff.2 hre_le
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp_le (norm_nonneg (A k))
      linarith
    dsimp only [R]
    linarith

private lemma differentiable_finset_prod {α : Type*} (S : Finset α) {f : α → ℂ → ℂ}
    (hf : ∀ a ∈ S, Differentiable ℂ (f a)) :
    Differentiable ℂ (fun z ↦ ∏ a ∈ S, f a z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hmul : (fun z ↦ ∏ b ∈ insert a S, f b z) =
        fun z ↦ f a z * ∏ b ∈ S, f b z := by
      ext z
      exact Finset.prod_insert ha
    rw [hmul]
    exact (hf a (Finset.mem_insert_self a S)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma differentiable_finset_sum {α : Type*} (S : Finset α) {f : α → ℂ → ℂ}
    (hf : ∀ a ∈ S, Differentiable ℂ (f a)) :
    Differentiable ℂ (fun z ↦ ∑ a ∈ S, f a z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hadd : (fun z ↦ ∑ b ∈ insert a S, f b z) =
        fun z ↦ f a z + ∑ b ∈ S, f b z := by
      ext z
      exact Finset.sum_insert ha
    rw [hadd]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma differentiable_det_of_entries {M : ℂ → Matrix ι ι ℂ}
    (hM : ∀ i j : ι, Differentiable ℂ (fun z ↦ M z i j)) :
    Differentiable ℂ (fun z ↦ (M z).det) := by
  have heq : (fun z ↦ (M z).det) =
      fun z ↦ ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : ι, M z (σ i) i := by
    ext z
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine differentiable_finset_sum Finset.univ fun σ _ ↦ ?_
  exact (differentiable_finset_prod Finset.univ fun i _ ↦ hM (σ i) i).const_mul _

private lemma differentiable_delayCharQuasipoly
    (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ) (τ : Fin m → ℝ) :
    Differentiable ℂ (delayCharQuasipoly A₀ A τ) := by
  have heq : delayCharQuasipoly A₀ A τ = fun s ↦ (delayCharMatrix A₀ A τ s).det :=
    funext fun s ↦ delayCharQuasipoly_def A₀ A τ s
  rw [heq]
  refine differentiable_det_of_entries fun i j ↦ ?_
  have hentry : (fun s : ℂ ↦ delayCharMatrix A₀ A τ s i j) =
      fun s : ℂ ↦ s * (1 : Matrix ι ι ℂ) i j - A₀ i j -
        ∑ k : Fin m, Complex.exp (-s * (τ k : ℂ)) * A k i j := by
    ext s
    rw [delayCharMatrix_def]
    simp [Matrix.sum_apply]
  rw [hentry]
  refine ((differentiable_id.mul_const _).sub (differentiable_const _)).sub ?_
  refine differentiable_finset_sum Finset.univ fun k _ ↦ ?_
  exact ((differentiable_id.neg.mul_const (τ k : ℂ)).cexp).mul_const (A k i j)

private lemma continuous_finset_prod_aux {X α : Type*} [TopologicalSpace X] (S : Finset α)
    {f : α → X → ℂ} (hf : ∀ a ∈ S, Continuous (f a)) :
    Continuous (fun x ↦ ∏ a ∈ S, f a x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a S ha ih =>
    have hmul : (fun x ↦ ∏ b ∈ insert a S, f b x) =
        fun x ↦ f a x * ∏ b ∈ S, f b x := by
      ext x
      exact Finset.prod_insert ha
    rw [hmul]
    exact (hf a (Finset.mem_insert_self a S)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_finset_sum_aux {X α : Type*} [TopologicalSpace X] (S : Finset α)
    {f : α → X → ℂ} (hf : ∀ a ∈ S, Continuous (f a)) :
    Continuous (fun x ↦ ∑ a ∈ S, f a x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a S ha ih =>
    have hadd : (fun x ↦ ∑ b ∈ insert a S, f b x) =
        fun x ↦ f a x + ∑ b ∈ S, f b x := by
      ext x
      exact Finset.sum_insert ha
    rw [hadd]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_det_of_entries {X : Type*} [TopologicalSpace X] {M : X → Matrix ι ι ℂ}
    (hM : ∀ i j : ι, Continuous (fun x ↦ M x i j)) :
    Continuous (fun x ↦ (M x).det) := by
  have heq : (fun x ↦ (M x).det) =
      fun x ↦ ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : ι, M x (σ i) i := by
    ext x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine continuous_finset_sum_aux Finset.univ fun σ _ ↦ ?_
  exact continuous_const.mul (continuous_finset_prod_aux Finset.univ fun i _ ↦ hM (σ i) i)

private lemma continuous_uncurry_delayCharQuasipoly
    (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ) (τ : Fin m → ℝ) :
    Continuous (fun p : ℝ × ℂ ↦ delayCharQuasipoly A₀ A (p.1 • τ) p.2) := by
  have heq : (fun p : ℝ × ℂ ↦ delayCharQuasipoly A₀ A (p.1 • τ) p.2) =
      fun p : ℝ × ℂ ↦ (delayCharMatrix A₀ A (p.1 • τ) p.2).det :=
    funext fun p ↦ delayCharQuasipoly_def A₀ A (p.1 • τ) p.2
  rw [heq]
  refine continuous_det_of_entries fun i j ↦ ?_
  have hentry : (fun p : ℝ × ℂ ↦ delayCharMatrix A₀ A (p.1 • τ) p.2 i j) =
      fun p : ℝ × ℂ ↦ p.2 * (1 : Matrix ι ι ℂ) i j - A₀ i j -
        ∑ k : Fin m, Complex.exp (-p.2 * ((p.1 : ℂ) * (τ k : ℂ))) * A k i j := by
    ext p
    rw [delayCharMatrix_def]
    simp [Matrix.sum_apply]
  rw [hentry]
  refine ((continuous_snd.mul continuous_const).sub continuous_const).sub ?_
  refine continuous_finset_sum_aux Finset.univ fun k _ ↦ ?_
  have hexp_arg : Continuous (fun p : ℝ × ℂ ↦ -p.2 * ((p.1 : ℂ) * (τ k : ℂ))) :=
    continuous_snd.neg.mul ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
  exact (Complex.continuous_exp.comp hexp_arg).mul continuous_const

private lemma tendstoLocallyUniformlyOn_of_continuous_uncurry
    {F : ℝ → ℂ → ℂ} (hcont : Continuous (fun p : ℝ × ℂ ↦ F p.1 p.2))
    (r₀ : ℝ) {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    TendstoLocallyUniformlyOn F (F r₀) (𝓝 r₀) Ω := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ]
  intro K _ hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hcomp : IsCompact (closedBall r₀ 1 ×ˢ K) := (isCompact_closedBall r₀ 1).prod hK
  have hunif : UniformContinuousOn (fun p : ℝ × ℂ ↦ F p.1 p.2) (closedBall r₀ 1 ×ˢ K) :=
    hcomp.uniformContinuousOn_of_continuous hcont.continuousOn
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.1 hunif ε hε
  filter_upwards [Metric.ball_mem_nhds r₀ (lt_min one_pos hδ)] with r hr s hs
  rw [Metric.mem_ball] at hr
  have hr_cb : r ∈ closedBall r₀ 1 := Metric.mem_closedBall.2 (hr.trans_le (min_le_left _ _)).le
  have hr₀_cb : r₀ ∈ closedBall r₀ 1 := Metric.mem_closedBall_self zero_le_one
  have hp_dist : dist (r₀, s) (r, s) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
    exact hr.trans_le (min_le_right _ _)
  exact hdist (r₀, s) ⟨hr₀_cb, hs⟩ (r, s) ⟨hr_cb, hs⟩ hp_dist

private lemma isOpen_re_gt (c : ℝ) : IsOpen {s : ℂ | c < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma isPreconnected_re_gt (c : ℝ) : IsPreconnected {s : ℂ | c < s.re} := by
  refine Convex.isPreconnected ?_
  intro x hx y hy a b ha hb hab
  change c < x.re at hx
  change c < y.re at hy
  change c < (a • x + b • y).re
  have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp
  rw [hre]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab
    subst hab
    simpa using hy
  · have hb_le : b * c ≤ b * y.re := mul_le_mul_of_nonneg_left hy.le hb
    have ha_lt : a * c < a * x.re := mul_lt_mul_of_pos_left hx ha_pos
    have habc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith

/-- **Continuation from zero-delay Hurwitz stability to absolute stability.** If the zero-delay
feedback matrix `feedbackMatrix A₀ A 0` is Hurwitz and `(A₀, A)` is absolutely hyperbolic, then
`(A₀, A)` is absolutely stable across all nonnegative delay vectors. -/
theorem isAbsolutelyStable_of_isHurwitz_zero_and_isAbsolutelyHyperbolic
    {A₀ : Matrix ι ι ℂ} {A : Fin m → Matrix ι ι ℂ}
    (h0 : Matrix.IsHurwitz (feedbackMatrix A₀ A 0))
    (hhyp : IsAbsolutelyHyperbolic A₀ A) :
    IsAbsolutelyStable A₀ A := by
  rw [isAbsolutelyStable_iff]
  intro τ hτ s₁ hs₁
  by_contra! hs₁_re
  obtain ⟨R, hR_pos, hR_bound⟩ := exists_norm_bound_of_delayCharQuasipoly_eq_zero A₀ A
  let K : Set ℂ := {s : ℂ | 0 ≤ s.re} ∩ closedBall 0 R
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R).inter_left (isClosed_le continuous_const Complex.continuous_re)
  let H : ℝ × ℂ → ℂ := fun p ↦ delayCharQuasipoly A₀ A (p.1 • τ) p.2
  have hH_cont : Continuous H := continuous_uncurry_delayCharQuasipoly A₀ A τ
  let S : Set ℝ := {r : ℝ | ∃ s ∈ K, H (r, s) = 0}
  have hS_closed : IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]
    intro rseq r₀ hr_mem hr_lim
    choose sseq hsK hs_zero using hr_mem
    obtain ⟨s₀, hs₀K, φ, hφ_mono, hφ_lim⟩ := hK_compact.isSeqCompact hsK
    refine ⟨s₀, hs₀K, ?_⟩
    have hpair : Tendsto (fun n ↦ (rseq (φ n), sseq (φ n))) atTop (𝓝 (r₀, s₀)) :=
      (hr_lim.comp hφ_mono.tendsto_atTop).prodMk_nhds hφ_lim
    have hval : Tendsto (fun n ↦ H (rseq (φ n), sseq (φ n))) atTop (𝓝 (H (r₀, s₀))) :=
      (hH_cont.tendsto (r₀, s₀)).comp hpair
    have hconst : (fun n ↦ H (rseq (φ n), sseq (φ n))) = fun _ ↦ (0 : ℂ) :=
      funext fun n ↦ hs_zero (φ n)
    rw [hconst] at hval
    exact tendsto_nhds_unique hval tendsto_const_nhds
  have h0_notMem : (0 : ℝ) ∉ S := by
    rintro ⟨s, ⟨hs_re, _⟩, hs_zero⟩
    have hs_re' : 0 ≤ s.re := hs_re
    have hz : delayCharQuasipoly A₀ A 0 s = 0 := by simpa [H] using hs_zero
    have hmem := (delayCharQuasipoly_zero_delays_eq_zero_iff A₀ A s).1 hz
    linarith [Matrix.isHurwitz_iff.1 h0 s hmem]
  have h1_mem : (1 : ℝ) ∈ S := by
    refine ⟨s₁, ⟨hs₁_re, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff]
      exact hR_bound τ hτ s₁ hs₁_re hs₁
    · simpa [H] using hs₁
  have hS_interior : ∀ r₀ ∈ Set.Icc (0 : ℝ) 1, r₀ ∈ S → r₀ ∈ interior S := by
    intro r₀ hr₀ hr₀S
    have hr₀_pos : 0 < r₀ :=
      lt_of_le_of_ne hr₀.1 (by rintro rfl; exact h0_notMem hr₀S)
    obtain ⟨s₀, ⟨hs₀_re, _⟩, hs₀_zero⟩ := hr₀S
    have hr₀τ : ∀ k : Fin m, 0 ≤ (r₀ • τ) k := fun k ↦ mul_nonneg hr₀.1 (hτ k)
    have hs₀_ne : s₀.re ≠ 0 := isAbsolutelyHyperbolic_iff.1 hhyp (r₀ • τ) hr₀τ s₀ hs₀_zero
    have hs₀_pos : 0 < s₀.re := lt_of_le_of_ne hs₀_re hs₀_ne.symm
    let Ω : Set ℂ := {s : ℂ | 0 < s.re}
    have hΩ_open : IsOpen Ω := isOpen_re_gt 0
    have hΩ_conn : IsPreconnected Ω := isPreconnected_re_gt 0
    have hF_diff : ∀ᶠ r in 𝓝 r₀, DifferentiableOn ℂ (fun s ↦ H (r, s)) Ω :=
      Filter.Eventually.of_forall fun r ↦
        (differentiable_delayCharQuasipoly A₀ A (r • τ)).differentiableOn
    have hconv : TendstoLocallyUniformlyOn (fun r s ↦ H (r, s)) (fun s ↦ H (r₀, s)) (𝓝 r₀) Ω :=
      tendstoLocallyUniformlyOn_of_continuous_uncurry hH_cont r₀ hΩ_open
    have hnc : ¬ ∀ z ∈ Ω, H (r₀, z) = 0 := by
      intro hall
      let w : ℂ := ((R + 1 : ℝ) : ℂ)
      have hw_re : 0 < w.re := by simp [w]; linarith
      have hw_zero : delayCharQuasipoly A₀ A (r₀ • τ) w = 0 := hall w hw_re
      have hw_le : ‖w‖ ≤ R := hR_bound (r₀ • τ) hr₀τ w hw_re.le hw_zero
      have hw_norm : ‖w‖ = R + 1 := by
        simp only [w, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < R + 1)]
      linarith
    have hhurw := TauCeti.hurwitz_eventually_exists_eq_zero hΩ_open hΩ_conn hF_diff hconv
      hs₀_pos hs₀_zero hnc one_pos
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [Ioi_mem_nhds hr₀_pos, hhurw] with r hr_pos ⟨z, hz, hz_zero⟩
    have hrτ : ∀ k : Fin m, 0 ≤ (r • τ) k := fun k ↦ mul_nonneg (Set.mem_Ioi.1 hr_pos).le (hτ k)
    have hz_re : 0 ≤ z.re := (hz.1 : 0 < z.re).le
    have hz_norm : ‖z‖ ≤ R := hR_bound (r • τ) hrτ z hz_re hz_zero
    exact ⟨z, ⟨hz_re, mem_closedBall_zero_iff.2 hz_norm⟩, hz_zero⟩
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ Sᶜ ∪ interior S := by
    intro r hr
    by_cases hrS : r ∈ S
    · exact Or.inr (hS_interior r hr hrS)
    · exact Or.inl hrS
  have hne_u : (Set.Icc (0 : ℝ) 1 ∩ Sᶜ).Nonempty :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, h0_notMem⟩
  have hne_v : (Set.Icc (0 : ℝ) 1 ∩ interior S).Nonempty :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, hS_interior 1 ⟨zero_le_one, le_rfl⟩ h1_mem⟩
  obtain ⟨x, _, hxu, hxv⟩ :=
    isPreconnected_Icc Sᶜ (interior S) hS_closed.isOpen_compl isOpen_interior hsub hne_u hne_v
  exact hxu (interior_subset hxv)

open scoped Matrix.Norms.Operator in
private lemma norm_sum_exp_delay_le (A : Fin m → Matrix ι ι ℂ) {c η : ℝ}
    (hc_pos : 0 < c) (hη_pos : 0 < η) :
    let C : ℝ := (∑ k : Fin m, ‖A k‖) + 1
    let T : ℝ := max 1 (Real.log (C / η) / c)
    ∀ (τ : Fin m → ℝ), (∀ k, T ≤ τ k) → ∀ z : ℂ, c < z.re →
      ‖∑ k : Fin m, Complex.exp (-z * (τ k : ℂ)) • A k‖ ≤ η := by
  intro C T τ hτ z hz_re
  have hC_pos : 0 < C := by
    have hsum : 0 ≤ ∑ k : Fin m, ‖A k‖ := Finset.sum_nonneg fun k _ ↦ norm_nonneg (A k)
    dsimp only [C]
    linarith
  have hT_pos : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  have hexp_bound : ∀ k : Fin m, ‖Complex.exp (-z * (τ k : ℂ))‖ ≤ Real.exp (-c * T) := by
    intro k
    rw [Complex.norm_exp, Real.exp_le_exp]
    have hre_eq : (-z * (τ k : ℂ)).re = -z.re * τ k := by simp
    rw [hre_eq]
    have hτk_nn : 0 ≤ τ k := hT_pos.le.trans (hτ k)
    have h1 : -z.re * τ k ≤ -c * τ k :=
      mul_le_mul_of_nonneg_right (neg_le_neg hz_re.le) hτk_nn
    have h2 : -c * τ k ≤ -c * T :=
      mul_le_mul_of_nonpos_left (hτ k) (neg_nonpos.2 hc_pos.le)
    exact h1.trans h2
  have hsum_le :
      ‖∑ k : Fin m, Complex.exp (-z * (τ k : ℂ)) • A k‖ ≤
        (∑ k : Fin m, ‖A k‖) * Real.exp (-c * T) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hexp_bound k) (norm_nonneg (A k))
  have hC_le : (∑ k : Fin m, ‖A k‖) * Real.exp (-c * T) ≤ C * Real.exp (-c * T) := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    dsimp only [C]
    linarith
  have hexp_le : Real.exp (-c * T) ≤ η / C := by
    have hT_ge : Real.log (C / η) / c ≤ T := le_max_right _ _
    have hlog_le : Real.log (C / η) ≤ c * T := by
      rwa [div_le_iff₀ hc_pos, mul_comm] at hT_ge
    have hinv_eq : η / C = (C / η)⁻¹ := (inv_div C η).symm
    rw [hinv_eq, ← Real.exp_log (inv_pos.2 (div_pos hC_pos hη_pos)), Real.log_inv,
      Real.exp_le_exp]
    linarith
  have hprod_eq : C * (η / C) = η := mul_div_cancel₀ η hC_pos.ne'
  exact hsum_le.trans (hC_le.trans ((mul_le_mul_of_nonneg_left hexp_le hC_pos.le).trans_eq
    hprod_eq))

/-- **Large-delay persistence of strictly unstable instantaneous eigenvalues.** If `s₀` belongs to
`spectrum ℂ A₀` with `0 < s₀.re`, then for any tuple of delay matrices `A : Fin m → Matrix ι ι ℂ`
there exists a threshold `T > 0` such that whenever `∀ k, T ≤ τ k`, the characteristic
quasipolynomial `delayCharQuasipoly A₀ A τ` has a strictly unstable root `s` with `0 < s.re`. -/
theorem exists_large_delay_unstable_root_of_re_pos
    {A₀ : Matrix ι ι ℂ} (A : Fin m → Matrix ι ι ℂ)
    {s₀ : ℂ} (hs₀ : s₀ ∈ spectrum ℂ A₀) (hre : 0 < s₀.re) :
    ∃ T : ℝ, 0 < T ∧ ∀ τ : Fin m → ℝ, (∀ k, T ≤ τ k) →
      ∃ s : ℂ, 0 < s.re ∧ delayCharQuasipoly A₀ A τ s = 0 := by
  open scoped Matrix.Norms.Operator in
  let g : ℂ → ℂ := delayCharQuasipoly A₀ (Fin.elim0 : Fin 0 → Matrix ι ι ℂ) Fin.elim0
  have hg_eq : ∀ s : ℂ, g s = (s • (1 : Matrix ι ι ℂ) - A₀).det := by
    intro s
    dsimp only [g]
    rw [delayCharQuasipoly_def, delayCharMatrix_fin_zero]
  have hg_diff : Differentiable ℂ g :=
    differentiable_delayCharQuasipoly A₀ (Fin.elim0 : Fin 0 → Matrix ι ι ℂ) Fin.elim0
  have hg_anal : AnalyticOnNhd ℂ g Set.univ := hg_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hg_s₀ : g s₀ = 0 := by
    rw [hg_eq]
    exact Matrix.mem_spectrum_complex_iff_det_eq_zero.1 hs₀
  obtain ⟨R₀, hR₀_pos, hR₀_bound⟩ :=
    exists_norm_bound_of_delayCharQuasipoly_eq_zero A₀ (Fin.elim0 : Fin 0 → Matrix ι ι ℂ)
  have hg_not_zero : ¬ ∀ z : ℂ, g z = 0 := by
    intro hall
    let w : ℂ := ((R₀ + 1 : ℝ) : ℂ)
    have hw_re : 0 ≤ w.re := by simp [w]; linarith
    have hw_le : ‖w‖ ≤ R₀ := hR₀_bound Fin.elim0 (fun k ↦ k.elim0) w hw_re (hall w)
    have hw_norm : ‖w‖ = R₀ + 1 := by
      simp only [w, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < R₀ + 1)]
    linarith
  have hpunct : ∀ᶠ z in 𝓝[≠] s₀, g z ≠ 0 :=
    not_frequently.mp fun hfreq ↦ hg_not_zero fun z ↦
      hg_anal.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const isPreconnected_univ
        (Set.mem_univ s₀) hfreq (Set.mem_univ z)
  let c : ℝ := s₀.re / 2
  have hc_pos : 0 < c := half_pos hre
  let Ω : Set ℂ := {s : ℂ | c < s.re}
  have hΩ_open : IsOpen Ω := isOpen_re_gt c
  have hs₀_Ω : s₀ ∈ Ω := by
    change c < s₀.re
    dsimp only [c]
    linarith
  obtain ⟨r, hr_pos, hzf⟩ := nhds_basis_closedBall.eventually_iff.mp
    ((hΩ_open.eventually_mem hs₀_Ω).and (eventually_nhdsWithin_iff.mp hpunct))
  have hball_Ω : closedBall s₀ r ⊆ Ω := fun z hz ↦ (hzf hz).1
  have hsph_ne : ∀ z ∈ sphere s₀ r, g z ≠ 0 := fun z hz ↦
    (hzf (sphere_subset_closedBall hz)).2 (ne_of_mem_sphere hz hr_pos.ne')
  obtain ⟨δ, hδ_pos, hδ_le⟩ := TauCeti.exists_pos_le_norm_of_mem_sphere
    (hg_diff.continuous.continuousOn.mono (Set.subset_univ _)) hsph_ne
  let P : ℂ × Matrix ι ι ℂ → ℂ := fun p ↦ (p.1 • (1 : Matrix ι ι ℂ) - A₀ - p.2).det
  have hP_cont : Continuous P :=
    (((continuous_fst.smul continuous_const).sub continuous_const).sub continuous_snd).matrix_det
  have hK_prod : IsCompact (sphere s₀ r ×ˢ closedBall (0 : Matrix ι ι ℂ) 1) :=
    (isCompact_sphere s₀ r).prod (isCompact_closedBall (0 : Matrix ι ι ℂ) 1)
  have hunif : UniformContinuousOn P (sphere s₀ r ×ˢ closedBall (0 : Matrix ι ι ℂ) 1) :=
    hK_prod.uniformContinuousOn_of_continuous hP_cont.continuousOn
  obtain ⟨η₀, hη₀_pos, hP_dist⟩ := Metric.uniformContinuousOn_iff.1 hunif δ hδ_pos
  let η : ℝ := min 1 (η₀ / 2)
  have hη_pos : 0 < η := lt_min one_pos (half_pos hη₀_pos)
  let C : ℝ := (∑ k : Fin m, ‖A k‖) + 1
  let T : ℝ := max 1 (Real.log (C / η) / c)
  have hT_pos : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨T, hT_pos, fun τ hτ ↦ ?_⟩
  let fτ : ℂ → ℂ := delayCharQuasipoly A₀ A τ
  have hf_anal : AnalyticOnNhd ℂ g (closedBall s₀ r) := hg_anal.mono (Set.subset_univ _)
  have hgτ_anal : AnalyticOnNhd ℂ fτ (closedBall s₀ r) :=
    ((differentiable_delayCharQuasipoly A₀ A τ).differentiableOn.analyticOnNhd isOpen_univ).mono
      (Set.subset_univ _)
  have hrouche : ∀ z ∈ sphere s₀ r, ‖g z - fτ z‖ < ‖g z‖ := by
    intro z hz
    have hz_re : c < z.re := hball_Ω (sphere_subset_closedBall hz)
    let M : Matrix ι ι ℂ := ∑ k : Fin m, Complex.exp (-z * (τ k : ℂ)) • A k
    have hM_norm : ‖M‖ ≤ η := norm_sum_exp_delay_le A hc_pos hη_pos τ hτ z hz_re
    have hM_cb : M ∈ closedBall (0 : Matrix ι ι ℂ) 1 := by
      rw [mem_closedBall_zero_iff]
      exact hM_norm.trans (min_le_left _ _)
    have h0_cb : (0 : Matrix ι ι ℂ) ∈ closedBall (0 : Matrix ι ι ℂ) 1 :=
      mem_closedBall_self zero_le_one
    have hp_dist : dist (z, (0 : Matrix ι ι ℂ)) (z, M) < η₀ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_zero_left]
      exact hM_norm.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hη₀_pos))
    have hlt := hP_dist (z, 0) ⟨hz, h0_cb⟩ (z, M) ⟨hz, hM_cb⟩ hp_dist
    have hPz0 : P (z, 0) = g z := by
      rw [hg_eq]
      simp [P]
    have hPzM : P (z, M) = fτ z := by
      dsimp only [P, fτ, M]
      rw [delayCharQuasipoly_def, delayCharMatrix_def]
    rw [dist_eq_norm, hPz0, hPzM] at hlt
    exact hlt.trans_le (hδ_le z hz)
  obtain ⟨s, hs_ball, hs_zero⟩ :=
    (TauCeti.rouche_exists_eq_zero_iff hf_anal hgτ_anal hrouche).1
      ⟨s₀, mem_ball_self hr_pos, hg_s₀⟩
  have hs_Ω : c < s.re := hball_Ω (ball_subset_closedBall hs_ball)
  exact ⟨s, hc_pos.trans hs_Ω, hs_zero⟩

end ResonanceAndStability

end ODE

end Papers.arxiv_2103_11670
