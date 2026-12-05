module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Zouhair, Akram Ben Aissa,
   "Qualitative properties for the 1-D Impulsive Wave Equation: Controllability and
   Observability", arXiv:2106.02868, https://arxiv.org/abs/2106.02868. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Sobolev.W1p.Zero

import PaperLib.Analysis.ProductAnova.UnitIntervalBases
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Functional-Analytic State Spaces and Dirichlet Sine Basis on `(0, 1)`

Canonical Hilbert and Sobolev state spaces for the 1-D Dirichlet wave equation on `Ω = (0, 1)`
from Sections 2–4 of `arXiv:2106.02868`:

- The spatial domain `Ω = (0, 1)` (`omegaSet`, `omegaDomain`, `omegaMeasure`), Lebesgue spaces
  `RealL2Omega` and `ComplexL2Omega` (`MeasureTheory.Lp`), and the Sobolev space
  `RealH10Omega := TauCeti.W1p0 (volume : Measure ℝ) omegaDomain 2`.
- Normalized Dirichlet sine modes `√2 sin(n π x)` (`n : ℕ+`) forming an orthonormal `HilbertBasis`
  of `RealL2Omega` (`sineBasisR`) and `ComplexL2Omega` (`sineBasisC`).

## Main declarations

- `Papers.arxiv_2106_02868.omegaSet`, `Papers.arxiv_2106_02868.omegaDomain`,
  `Papers.arxiv_2106_02868.omegaMeasure`, `Papers.arxiv_2106_02868.RealL2Omega`,
  `Papers.arxiv_2106_02868.ComplexL2Omega`, `Papers.arxiv_2106_02868.RealH10Omega`.
- `Papers.arxiv_2106_02868.sineModeFun`, `Papers.arxiv_2106_02868.cosModeFun`,
  `Papers.arxiv_2106_02868.sineL2R`, `Papers.arxiv_2106_02868.cosL2R`,
  `Papers.arxiv_2106_02868.sineL2C`, `Papers.arxiv_2106_02868.sineBasisR`,
  `Papers.arxiv_2106_02868.sineBasisC`.

## Source correspondence

- `arXiv:2106.02868`:
  - Section 2, `\eqref{classicinnerproduct}`: Hilbert space `ℋ = H¹₀(Ω) × L²(Ω)` with inner
    product `((u, v)ᵀ, (ũ, ṽ)ᵀ)_ℋ = ∫_Ω u_x \overline{ũ_x} dx + ∫_Ω v \overline{ṽ} dx`.
  - Section 4, `\eqref{4.1}`: orthogonal sine modes `θ_n(x) = sin(n π x)` of `L²(Ω)`.

## Formalization Notes

None in this module (see `WellPosedness.lean` and `README.md#formalization-notes` for Lemma 3.1).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Real InnerProductSpace

namespace Papers.arxiv_2106_02868

/-! ### Spatial domain `Ω = (0, 1)` and Lebesgue / Sobolev carriers -/

/-- The open unit interval `Ω = (0, 1)` as a subset of `ℝ`. -/
abbrev omegaSet : Set ℝ := Set.Ioo 0 1

/-- The open unit interval `Ω = (0, 1)` as an open set in `ℝ`. -/
abbrev omegaDomain : Opens ℝ := ⟨omegaSet, isOpen_Ioo⟩

/-- Lebesgue measure restricted to `Ω = (0, 1)`. -/
abbrev omegaMeasure : Measure ℝ := volume.restrict omegaSet

/-- Real Hilbert space `L²(Ω; ℝ)` on `Ω = (0, 1)`. -/
abbrev RealL2Omega := Lp ℝ 2 omegaMeasure

/-- Complex Hilbert space `L²(Ω; ℂ)` on `Ω = (0, 1)`. -/
abbrev ComplexL2Omega := Lp ℂ 2 omegaMeasure

/-- Real Sobolev space `H¹₀(Ω; ℝ)` on `Ω = (0, 1)` via `TauCeti.W1p0`. -/
abbrev RealH10Omega := TauCeti.W1p0 (volume : Measure ℝ) omegaDomain 2

/-- Finite measure instance on `omegaMeasure`. -/
instance instIsFiniteMeasureOmegaMeasure : IsFiniteMeasure omegaMeasure :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

/-! ### Elementary trigonometric integrals on `[0, 1]` -/

/-- Integral of `cos(m π x)` over `[a, b]` equals `(sin(m π b) - sin(m π a)) / (m π)`. -/
lemma integral_cos_int_mul_pi_interval {m : ℤ} (hm : m ≠ 0) (a b : ℝ) :
    ∫ x in a..b, Real.cos ((m : ℝ) * Real.pi * x) =
      (Real.sin ((m : ℝ) * Real.pi * b) - Real.sin ((m : ℝ) * Real.pi * a)) /
        ((m : ℝ) * Real.pi) := by
  have hc : (m : ℝ) * Real.pi ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => Real.sin ((m : ℝ) * Real.pi * t) / ((m : ℝ) * Real.pi))
        (Real.cos ((m : ℝ) * Real.pi * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => (m : ℝ) * Real.pi * t) ((m : ℝ) * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul ((m : ℝ) * Real.pi)
    have h2 := (Real.hasDerivAt_sin ((m : ℝ) * Real.pi * x)).comp x h1
    refine (h2.div_const ((m : ℝ) * Real.pi)).congr_deriv ?_
    field_simp [hc]
  have hint : IntervalIntegrable (fun x : ℝ => Real.cos ((m : ℝ) * Real.pi * x)) volume a b :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]

/-- Integral of `cos(m π x)` over `[0, 1]` vanishes for every nonzero integer `m : ℤ`. -/
lemma integral_cos_int_mul_pi {m : ℤ} (hm : m ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * x) = 0 := by
  rw [integral_cos_int_mul_pi_interval hm 0 1]
  simp only [mul_zero, Real.sin_zero, sub_zero, mul_one]
  rw [Real.sin_int_mul_pi m, zero_div]

/-- Orthogonality and `L²(0, 1)` norm of `sin(m π x)` and `sin(n π x)` for `m, n : ℕ+`. -/
lemma integral_sin_mul_sin (m n : ℕ+) :
    ∫ x in (0 : ℝ)..1, Real.sin ((m : ℝ) * Real.pi * x) * Real.sin ((n : ℝ) * Real.pi * x) =
      if m = n then 1 / 2 else 0 := by
  have hid : ∀ x : ℝ,
      Real.sin ((m : ℝ) * Real.pi * x) * Real.sin ((n : ℝ) * Real.pi * x) =
        (Real.cos (((m : ℤ) - (n : ℤ) : ℝ) * Real.pi * x) -
          Real.cos (((m : ℤ) + (n : ℤ) : ℝ) * Real.pi * x)) / 2 := by
    intro x
    have h2 := Real.two_mul_sin_mul_sin ((m : ℝ) * Real.pi * x) ((n : ℝ) * Real.pi * x)
    have hsub : (m : ℝ) * Real.pi * x - (n : ℝ) * Real.pi * x =
        (((m : ℤ) - (n : ℤ) : ℝ) * Real.pi * x) := by push_cast; ring
    have hadd : (m : ℝ) * Real.pi * x + (n : ℝ) * Real.pi * x =
        (((m : ℤ) + (n : ℤ) : ℝ) * Real.pi * x) := by push_cast; ring
    rw [hsub, hadd] at h2
    linarith
  simp_rw [hid]
  have hint1 : IntervalIntegrable
      (fun x : ℝ => Real.cos (((m : ℤ) - (n : ℤ) : ℝ) * Real.pi * x)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun x : ℝ => Real.cos (((m : ℤ) + (n : ℤ) : ℝ) * Real.pi * x)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hint1 hint2]
  have hm_pos : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr m.pos
  have hn_pos : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr n.pos
  have hplus_ne : ((m : ℤ) + (n : ℤ)) ≠ 0 := by omega
  have h2_eq : ∫ x in (0 : ℝ)..1, Real.cos (((m : ℤ) + (n : ℤ) : ℝ) * Real.pi * x) = 0 := by
    simpa using integral_cos_int_mul_pi hplus_ne
  rw [h2_eq, sub_zero]
  split_ifs with hmn
  · subst hmn
    simp only [sub_self, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one]
  · have hminus_ne : ((m : ℤ) - (n : ℤ)) ≠ 0 := by
      intro h0
      exact hmn (PNat.eq (by omega))
    have h1_eq : ∫ x in (0 : ℝ)..1, Real.cos (((m : ℤ) - (n : ℤ) : ℝ) * Real.pi * x) = 0 := by
      simpa using integral_cos_int_mul_pi hminus_ne
    rw [h1_eq, zero_div]

/-- Orthogonality and `L²(0, 1)` norm of `cos(m π x)` and `cos(n π x)` for `m, n : ℕ+`. -/
lemma integral_cos_mul_cos (m n : ℕ+) :
    ∫ x in (0 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * x) * Real.cos ((n : ℝ) * Real.pi * x) =
      if m = n then 1 / 2 else 0 := by
  have hid : ∀ x : ℝ,
      Real.cos ((m : ℝ) * Real.pi * x) * Real.cos ((n : ℝ) * Real.pi * x) =
        (Real.cos (((m : ℤ) - (n : ℤ) : ℝ) * Real.pi * x) +
          Real.cos (((m : ℤ) + (n : ℤ) : ℝ) * Real.pi * x)) / 2 := by
    intro x
    have h2 := Real.two_mul_cos_mul_cos ((m : ℝ) * Real.pi * x) ((n : ℝ) * Real.pi * x)
    have hsub : (m : ℝ) * Real.pi * x - (n : ℝ) * Real.pi * x =
        (((m : ℤ) - (n : ℤ) : ℝ) * Real.pi * x) := by push_cast; ring
    have hadd : (m : ℝ) * Real.pi * x + (n : ℝ) * Real.pi * x =
        (((m : ℤ) + (n : ℤ) : ℝ) * Real.pi * x) := by push_cast; ring
    rw [hsub, hadd] at h2
    linarith
  simp_rw [hid]
  have hint1 : IntervalIntegrable
      (fun x : ℝ => Real.cos (((m : ℤ) - (n : ℤ) : ℝ) * Real.pi * x)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun x : ℝ => Real.cos (((m : ℤ) + (n : ℤ) : ℝ) * Real.pi * x)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add hint1 hint2]
  have hm_pos : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr m.pos
  have hn_pos : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr n.pos
  have hplus_ne : ((m : ℤ) + (n : ℤ)) ≠ 0 := by omega
  have h2_eq : ∫ x in (0 : ℝ)..1, Real.cos (((m : ℤ) + (n : ℤ) : ℝ) * Real.pi * x) = 0 := by
    simpa using integral_cos_int_mul_pi hplus_ne
  rw [h2_eq, add_zero]
  split_ifs with hmn
  · subst hmn
    simp only [sub_self, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one]
  · have hminus_ne : ((m : ℤ) - (n : ℤ)) ≠ 0 := by
      intro h0
      exact hmn (PNat.eq (by omega))
    have h1_eq : ∫ x in (0 : ℝ)..1, Real.cos (((m : ℤ) - (n : ℤ) : ℝ) * Real.pi * x) = 0 := by
      simpa using integral_cos_int_mul_pi hminus_ne
    rw [h1_eq, zero_div]

/-! ### Normalized sine and cosine modes on `Ω = (0, 1)` -/

/-- The `n`-th `L²(0, 1)`-normalized sine mode `x ↦ √2 sin(n π x)` for `n : ℕ+`. -/
def sineModeFun (n : ℕ+) (x : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sin ((n : ℝ) * Real.pi * x)

/-- Function-level unfolding of `sineModeFun`. -/
theorem sineModeFun_def (n : ℕ+) :
    sineModeFun n = fun x : ℝ => Real.sqrt 2 * Real.sin ((n : ℝ) * Real.pi * x) := by
  ext x; rw [sineModeFun]

/-- Pointwise evaluation of `sineModeFun`. -/
theorem sineModeFun_apply (n : ℕ+) (x : ℝ) :
    sineModeFun n x = Real.sqrt 2 * Real.sin ((n : ℝ) * Real.pi * x) := by
  rw [sineModeFun]

/-- The `n`-th `L²(0, 1)`-normalized cosine mode `x ↦ √2 cos(n π x)` for `n : ℕ+`. -/
def cosModeFun (n : ℕ+) (x : ℝ) : ℝ :=
  Real.sqrt 2 * Real.cos ((n : ℝ) * Real.pi * x)

/-- Function-level unfolding of `cosModeFun`. -/
theorem cosModeFun_def (n : ℕ+) :
    cosModeFun n = fun x : ℝ => Real.sqrt 2 * Real.cos ((n : ℝ) * Real.pi * x) := by
  ext x; rw [cosModeFun]

/-- Pointwise evaluation of `cosModeFun`. -/
theorem cosModeFun_apply (n : ℕ+) (x : ℝ) :
    cosModeFun n x = Real.sqrt 2 * Real.cos ((n : ℝ) * Real.pi * x) := by
  rw [cosModeFun]

/-- Continuity of `sineModeFun n`. -/
theorem continuous_sineModeFun (n : ℕ+) : Continuous (sineModeFun n) :=
  continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))

/-- Continuity of `cosModeFun n`. -/
theorem continuous_cosModeFun (n : ℕ+) : Continuous (cosModeFun n) :=
  continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))

/-- `sineModeFun n` belongs to `MemLp · 2 omegaMeasure`. -/
theorem memLp_sineModeFun (n : ℕ+) : MemLp (sineModeFun n) 2 omegaMeasure := by
  refine MemLp.of_bound (continuous_sineModeFun n).aestronglyMeasurable (Real.sqrt 2) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [sineModeFun, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _)

/-- `cosModeFun n` belongs to `MemLp · 2 omegaMeasure`. -/
theorem memLp_cosModeFun (n : ℕ+) : MemLp (cosModeFun n) 2 omegaMeasure := by
  refine MemLp.of_bound (continuous_cosModeFun n).aestronglyMeasurable (Real.sqrt 2) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [cosModeFun, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_cos_le_one _)

/-- `sineModeFun n` embedded in `RealL2Omega`. -/
def sineL2R (n : ℕ+) : RealL2Omega :=
  (memLp_sineModeFun n).toLp (sineModeFun n)

/-- `cosModeFun n` embedded in `RealL2Omega`. -/
def cosL2R (n : ℕ+) : RealL2Omega :=
  (memLp_cosModeFun n).toLp (cosModeFun n)

/-- Complex-valued `sineModeFun n` embedded in `ComplexL2Omega`. -/
def sineL2C (n : ℕ+) : ComplexL2Omega :=
  (MemLp.ofReal (memLp_sineModeFun n)).toLp (fun x => (sineModeFun n x : ℂ))

/-- Almost-everywhere evaluation of `sineL2R n`. -/
theorem coeFn_sineL2R (n : ℕ+) : (sineL2R n : ℝ → ℝ) =ᵐ[omegaMeasure] sineModeFun n :=
  MemLp.coeFn_toLp _

/-- Almost-everywhere evaluation of `cosL2R n`. -/
theorem coeFn_cosL2R (n : ℕ+) : (cosL2R n : ℝ → ℝ) =ᵐ[omegaMeasure] cosModeFun n :=
  MemLp.coeFn_toLp _

/-- Almost-everywhere evaluation of `sineL2C n`. -/
theorem coeFn_sineL2C (n : ℕ+) :
    (sineL2C n : ℝ → ℂ) =ᵐ[omegaMeasure] fun x => (sineModeFun n x : ℂ) :=
  MemLp.coeFn_toLp _

/-- Exact `L²(Ω; ℝ)` inner product of `sineL2R m` and `sineL2R n`. -/
theorem inner_sineL2R (m n : ℕ+) : ⟪sineL2R m, sineL2R n⟫_ℝ = if m = n then 1 else 0 := by
  rw [L2.inner_def]
  have hae : (fun x => ⟪sineL2R m x, sineL2R n x⟫_ℝ) =ᵐ[omegaMeasure]
      (fun x => 2 * (Real.sin ((m : ℝ) * Real.pi * x) * Real.sin ((n : ℝ) * Real.pi * x))) := by
    filter_upwards [coeFn_sineL2R m, coeFn_sineL2R n] with x hxm hxn
    rw [hxm, hxn, RCLike.inner_apply, conj_trivial, sineModeFun, sineModeFun]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc Real.sqrt 2 * Real.sin ((n : ℝ) * Real.pi * x) *
          (Real.sqrt 2 * Real.sin ((m : ℝ) * Real.pi * x))
        = (Real.sqrt 2 * Real.sqrt 2) *
            (Real.sin ((m : ℝ) * Real.pi * x) * Real.sin ((n : ℝ) * Real.pi * x)) := by ring
      _ = 2 * (Real.sin ((m : ℝ) * Real.pi * x) * Real.sin ((n : ℝ) * Real.pi * x)) := by rw [hsq]
  rw [integral_congr_ae hae]
  unfold omegaMeasure omegaSet
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, integral_sin_mul_sin m n]
  split_ifs <;> norm_num

/-- Exact `L²(Ω; ℝ)` inner product of `cosL2R m` and `cosL2R n`. -/
theorem inner_cosL2R (m n : ℕ+) : ⟪cosL2R m, cosL2R n⟫_ℝ = if m = n then 1 else 0 := by
  rw [L2.inner_def]
  have hae : (fun x => ⟪cosL2R m x, cosL2R n x⟫_ℝ) =ᵐ[omegaMeasure]
      (fun x => 2 * (Real.cos ((m : ℝ) * Real.pi * x) * Real.cos ((n : ℝ) * Real.pi * x))) := by
    filter_upwards [coeFn_cosL2R m, coeFn_cosL2R n] with x hxm hxn
    rw [hxm, hxn, RCLike.inner_apply, conj_trivial, cosModeFun, cosModeFun]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc Real.sqrt 2 * Real.cos ((n : ℝ) * Real.pi * x) *
          (Real.sqrt 2 * Real.cos ((m : ℝ) * Real.pi * x))
        = (Real.sqrt 2 * Real.sqrt 2) *
            (Real.cos ((m : ℝ) * Real.pi * x) * Real.cos ((n : ℝ) * Real.pi * x)) := by ring
      _ = 2 * (Real.cos ((m : ℝ) * Real.pi * x) * Real.cos ((n : ℝ) * Real.pi * x)) := by rw [hsq]
  rw [integral_congr_ae hae]
  unfold omegaMeasure omegaSet
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, integral_cos_mul_cos m n]
  split_ifs <;> norm_num

/-- Orthonormality of `(sineL2R n)_{n : ℕ+}` in `RealL2Omega`. -/
theorem orthonormal_sineL2R : Orthonormal ℝ sineL2R := by
  rw [orthonormal_iff_ite]
  intro m n
  exact inner_sineL2R m n

/-- Orthonormality of `(cosL2R n)_{n : ℕ+}` in `RealL2Omega`. -/
theorem orthonormal_cosL2R : Orthonormal ℝ cosL2R := by
  rw [orthonormal_iff_ite]
  intro m n
  exact inner_cosL2R m n

/-- Exact `L²(Ω; ℂ)` inner product of `sineL2C m` and `sineL2C n`. -/
theorem inner_sineL2C (m n : ℕ+) : ⟪sineL2C m, sineL2C n⟫_ℂ = if m = n then 1 else 0 := by
  rw [L2.inner_def]
  have hae : (fun x => ⟪sineL2C m x, sineL2C n x⟫_ℂ) =ᵐ[omegaMeasure]
      (fun x => ((sineModeFun m x * sineModeFun n x : ℝ) : ℂ)) := by
    filter_upwards [coeFn_sineL2C m, coeFn_sineL2C n] with x hxm hxn
    rw [hxm, hxn, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]
  rw [integral_congr_ae hae, integral_complex_ofReal]
  have hreal : ∫ x, sineModeFun m x * sineModeFun n x ∂omegaMeasure = ⟪sineL2R m, sineL2R n⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_sineL2R m, coeFn_sineL2R n] with x hxm hxn
    rw [hxm, hxn, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hreal, inner_sineL2R]
  split_ifs <;> simp

/-- Orthonormality of `(sineL2C n)_{n : ℕ+}` in `ComplexL2Omega`. -/
theorem orthonormal_sineL2C : Orthonormal ℂ sineL2C := by
  rw [orthonormal_iff_ite]
  intro m n
  exact inner_sineL2C m n

/-! ### Completeness of the Dirichlet sine basis on `L²(Ω)` via Fubini and cosine completeness -/

section SineCompleteness

private lemma fubini_integral_mul_primitive {h f : ℝ → ℝ} (hh : Continuous h)
    (hf : IntegrableOn f (Set.Ioc 0 1) volume) :
    (∫ x in (0 : ℝ)..1, h x * ∫ t in (0 : ℝ)..x, f t) =
      ∫ t in (0 : ℝ)..1, f t * ∫ x in t..1, h x := by
  let μ01 : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have hf_int : Integrable f μ01 := hf
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hh.norm.continuousOn
  have hM' : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ‖h x‖ ≤ max M 0 := fun x hx =>
    (hM ⟨x, Set.Ioc_subset_Icc_self hx, rfl⟩).trans (le_max_left M 0)
  let g : ℝ → ℝ → ℝ := fun x t => if t ≤ x then h x * f t else 0
  have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    measurableSet_le measurable_snd measurable_fst
  have hmeas_fn : AEStronglyMeasurable
      (Function.uncurry fun (x t : ℝ) => h x * f t) (μ01.prod μ01) :=
    (hh.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul
      (hf_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  have hprod_int : Integrable (Function.uncurry g) ((volume.restrict (Set.uIoc 0 1)).prod μ01) := by
    rw [Set.uIoc_of_le zero_le_one]
    change Integrable (Function.uncurry g) (μ01.prod μ01)
    have hbase : Integrable (Function.uncurry fun (_ : ℝ) (t : ℝ) => max M 0 * ‖f t‖)
        (μ01.prod μ01) :=
      (integrable_const (max M 0)).mul_prod hf_int.norm
    refine hbase.mono' (hmeas_fn.indicator hmeas_set) ?_
    have hae_fst : ∀ᵐ p : ℝ × ℝ ∂(μ01.prod μ01), p.1 ∈ Set.Ioc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae_fst] with p hp
    dsimp only [Function.uncurry, g]
    split_ifs with hle
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM' p.1 hp) (Real.norm_eq_abs (f p.2) ▸ norm_nonneg (f p.2))
    · simp only [norm_zero]
      exact mul_nonneg (le_max_right M 0) (Real.norm_eq_abs (f p.2) ▸ norm_nonneg (f p.2))
  have hswap := MeasureTheory.intervalIntegral_integral_swap (a := (0 : ℝ)) (b := 1) hprod_int
  have hlhs : (∫ x in (0 : ℝ)..1, ∫ t, g x t ∂μ01) =
      ∫ x in (0 : ℝ)..1, h x * ∫ t in (0 : ℝ)..x, f t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with x hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hx0 : 0 ≤ x := hx.1.le
    have hx1 : x ≤ 1 := hx.2
    have hsplit : (∫ t, g x t ∂μ01) = ∫ t in Set.Ioc (0 : ℝ) x, h x * f t := by
      have hsub : Set.Ioc (0 : ℝ) x ⊆ Set.Ioc (0 : ℝ) 1 := Set.Ioc_subset_Ioc_right hx1
      have hres : μ01.restrict (Set.Ioc (0 : ℝ) x) = volume.restrict (Set.Ioc (0 : ℝ) x) :=
        Measure.restrict_restrict_of_subset hsub
      rw [← hres, ← integral_indicator (μ := μ01) measurableSet_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp only [g, Set.indicator_apply, Set.mem_Ioc]
      by_cases htx : t ≤ x
      · simp [ht.1, htx]
      · simp [htx]
    rw [hsplit, integral_const_mul, intervalIntegral.integral_of_le hx0]
  have hrhs : (∫ t, (∫ x in (0 : ℝ)..1, g x t) ∂μ01) =
      ∫ t in (0 : ℝ)..1, f t * ∫ x in t..1, h x := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : t ≤ 1 := ht.2
    have hsplit : (∫ x in (0 : ℝ)..1, g x t) = ∫ x in t..1, h x * f t := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le ht1,
        ← integral_indicator (μ := volume) measurableSet_Ioc,
        ← integral_indicator (μ := volume) measurableSet_Ioc]
      refine integral_congr_ae ?_
      have hne_t : ∀ᵐ x : ℝ, x ≠ t := by
        rw [ae_iff]
        simp
      filter_upwards [hne_t] with x hxt
      simp only [g, Set.indicator_apply, Set.mem_Ioc]
      by_cases htx : t ≤ x
      · have hlt : t < x := lt_of_le_of_ne htx (Ne.symm hxt)
        by_cases hx1' : x ≤ 1
        · have hx0' : 0 < x := lt_trans ht.1 hlt
          simp [hx0', hx1', htx, hlt]
        · simp [hx1']
      · have hnot : ¬ (t < x ∧ x ≤ 1) := fun h => htx h.1.le
        simp [htx, hnot]
    rw [hsplit, intervalIntegral.integral_mul_const, mul_comm]
  rw [← hlhs, ← hrhs, hswap]

private lemma orthogonal_sineL2R_eq_zero {f : RealL2Omega}
    (hf : ∀ n : ℕ+, ⟪sineL2R n, f⟫_ℝ = 0) : f = 0 := by
  have hsq_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hf_int_sin : ∀ n : ℕ+, ∫ x in (0 : ℝ)..1, Real.sin ((n : ℝ) * Real.pi * x) * f x = 0 := by
    intro n
    have hinner := hf n
    rw [L2.inner_def] at hinner
    have hae : (fun x => ⟪sineL2R n x, f x⟫_ℝ) =ᵐ[omegaMeasure]
        (fun x => Real.sqrt 2 * (Real.sin ((n : ℝ) * Real.pi * x) * f x)) := by
      filter_upwards [coeFn_sineL2R n] with x hxn
      rw [hxn, RCLike.inner_apply, conj_trivial, sineModeFun]
      ring
    rw [integral_congr_ae hae] at hinner
    unfold omegaMeasure omegaSet at hinner
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul] at hinner
    exact (mul_eq_zero.mp hinner).resolve_left hsq_ne
  have hf_int : IntegrableOn (f : ℝ → ℝ) (Set.Ioc 0 1) volume := by
    have hmem1 : Integrable (f : ℝ → ℝ) omegaMeasure := (Lp.memLp f).integrable one_le_two
    unfold omegaMeasure omegaSet at hmem1
    rwa [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hf_int_Icc : IntegrableOn (f : ℝ → ℝ) (Set.uIcc 0 1) volume := by
    rw [Set.uIcc_of_le zero_le_one, IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact hf_int
  let F : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, f t
  have hF_cont : ContinuousOn F (Set.Icc 0 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval hf_int_Icc
    rwa [Set.uIcc_of_le zero_le_one] at h
  let c : ℝ := ∫ x in (0 : ℝ)..1, F x
  let Gfun : unitInterval → ℂ := fun x => ((F x - c : ℝ) : ℂ)
  have hG_cont : Continuous Gfun :=
    Complex.continuous_ofReal.comp ((hF_cont.comp_continuous continuous_subtype_val
      (fun x => x.property)).sub continuous_const)
  let G : Lp ℂ 2 unitInterval.unitUniformMeasure :=
    ContinuousMap.toLp 2 unitInterval.unitUniformMeasure ℂ ⟨Gfun, hG_cont⟩
  have hG_coeff : ∀ k : ℕ, unitInterval.unitCosineBasis.repr G k = 0 := by
    intro k
    rw [unitInterval.unitCosineBasis_repr_eq_integral]
    have hae_G : (G : unitInterval → ℂ) =ᵐ[unitInterval.unitUniformMeasure] Gfun :=
      ContinuousMap.coeFn_toLp _ _
    have hint_G :
        (∫ x : unitInterval,
            unitInterval.unitCosineFun k x * G x ∂unitInterval.unitUniformMeasure) =
          ∫ x in (0 : ℝ)..1,
            (if k = 0 then (1 : ℂ) else ((Real.sqrt 2 * Real.cos (Real.pi * k * x) : ℝ) : ℂ)) *
              ((F x - c : ℝ) : ℂ) := by
      have hae_eq :
          (fun x : unitInterval => unitInterval.unitCosineFun k x * G x) =ᵐ[
            unitInterval.unitUniformMeasure]
            (fun x : unitInterval => unitInterval.unitCosineFun k x * Gfun x) := by
        filter_upwards [hae_G] with x hx
        rw [hx]
      rw [integral_congr_ae hae_eq,
        unitInterval.integral_unitUniformMeasure
          (fun x : unitInterval => unitInterval.unitCosineFun k x * Gfun x),
        intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      exact setIntegral_congr_fun (E := ℂ) measurableSet_Ioc fun x hx => by
        have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hx
        rw [unitInterval.unitCosineFun_apply]
        dsimp only [Gfun]
        simp [Set.projIcc_of_mem zero_le_one hxIcc]
    rw [hint_G]
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceIte, one_mul]
      have hreal_c :
          (∫ x in (0 : ℝ)..1, ((F x - c : ℝ) : ℂ)) = ((∫ x in (0 : ℝ)..1, (F x - c) : ℝ) : ℂ) :=
        intervalIntegral.integral_ofReal
      rw [hreal_c, Complex.ofReal_eq_zero,
        intervalIntegral.integral_sub (hF_cont.intervalIntegrable_of_Icc zero_le_one)
          intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, sub_self]
    · simp only [hk0, ↓reduceIte]
      let n : ℕ+ := ⟨k, Nat.pos_of_ne_zero hk0⟩
      have hcast_eq : ∀ x : ℝ,
          ((Real.sqrt 2 * Real.cos (Real.pi * k * x) : ℝ) : ℂ) * ((F x - c : ℝ) : ℂ) =
            ((Real.sqrt 2 * (Real.cos ((n : ℝ) * Real.pi * x) * (F x - c)) : ℝ) : ℂ) := by
        intro x
        have hmul : Real.pi * (k : ℝ) * x = (n : ℝ) * Real.pi * x := by
          change Real.pi * (k : ℝ) * x = (k : ℝ) * Real.pi * x
          ring
        rw [hmul, ← Complex.ofReal_mul]
        congr 1
        ring
      simp_rw [hcast_eq]
      have hreal_n :
          (∫ x in (0 : ℝ)..1,
            ((Real.sqrt 2 * (Real.cos ((n : ℝ) * Real.pi * x) * (F x - c)) : ℝ) : ℂ)) =
            ((∫ x in (0 : ℝ)..1,
              Real.sqrt 2 * (Real.cos ((n : ℝ) * Real.pi * x) * (F x - c)) : ℝ) : ℂ) :=
        intervalIntegral.integral_ofReal
      rw [hreal_n, Complex.ofReal_eq_zero, intervalIntegral.integral_const_mul]
      refine mul_eq_zero_of_right _ ?_
      have hsub_int :
          (∫ x in (0 : ℝ)..1, Real.cos ((n : ℝ) * Real.pi * x) * (F x - c)) =
            (∫ x in (0 : ℝ)..1, Real.cos ((n : ℝ) * Real.pi * x) * F x) -
              c * (∫ x in (0 : ℝ)..1, Real.cos ((n : ℝ) * Real.pi * x)) := by
        have h1 : IntervalIntegrable (fun x => Real.cos ((n : ℝ) * Real.pi * x) * F x) volume 0 1 :=
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.mul
            hF_cont).intervalIntegrable_of_Icc zero_le_one
        have h2 : IntervalIntegrable (fun x => Real.cos ((n : ℝ) * Real.pi * x) * c) volume 0 1 :=
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
            continuous_const).intervalIntegrable 0 1
        have hrew : (fun x => Real.cos ((n : ℝ) * Real.pi * x) * (F x - c)) =
            (fun x => Real.cos ((n : ℝ) * Real.pi * x) * F x -
              Real.cos ((n : ℝ) * Real.pi * x) * c) := by
          ext x; ring
        rw [hrew, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_mul_const,
          mul_comm c]
      rw [hsub_int]
      have hcos_c : ∫ x in (0 : ℝ)..1, Real.cos ((n : ℝ) * Real.pi * x) = 0 :=
        integral_cos_int_mul_pi (m := (n : ℤ)) (by exact_mod_cast n.ne_zero)
      rw [hcos_c, mul_zero, sub_zero]
      have hfub := fubini_integral_mul_primitive (h := fun x => Real.cos ((n : ℝ) * Real.pi * x))
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)) hf_int
      rw [hfub]
      have hnpi : (n : ℝ) * Real.pi ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr n.ne_zero) Real.pi_ne_zero
      have hinner_t : ∀ t : ℝ,
          f t * (∫ x in t..1, Real.cos ((n : ℝ) * Real.pi * x)) =
            (-((n : ℝ) * Real.pi)⁻¹) * (Real.sin ((n : ℝ) * Real.pi * t) * f t) := by
        intro t
        have hcos_t := integral_cos_int_mul_pi_interval
          (m := (n : ℤ)) (by exact_mod_cast n.ne_zero) t 1
        change (∫ x in t..1, Real.cos ((n : ℝ) * Real.pi * x)) = _ at hcos_t
        have hsin_eq : Real.sin (((n : ℤ) : ℝ) * Real.pi * t) =
            Real.sin ((n : ℝ) * Real.pi * t) := by push_cast; rfl
        rw [hcos_t, mul_one, Real.sin_int_mul_pi, hsin_eq, zero_sub]
        field_simp [hnpi]
        norm_cast; ring
      simp_rw [hinner_t]
      rw [intervalIntegral.integral_const_mul, hf_int_sin n, mul_zero]
  have hG0 : G = 0 := unitInterval.unitCosineBasis.repr.injective (by ext k; simp [hG_coeff k])
  have hG_ae0 : Gfun =ᵐ[unitInterval.unitUniformMeasure] (0 : unitInterval → ℂ) :=
    (ContinuousMap.coeFn_toLp unitInterval.unitUniformMeasure ⟨Gfun, hG_cont⟩).symm.trans
      ((Lp.ext_iff.mp hG0).trans (Lp.coeFn_zero ℂ 2 unitInterval.unitUniformMeasure))
  have hG_all0 : ∀ x : unitInterval, Gfun x = 0 := by
    have := unitInterval.isOpenPosMeasure_unitUniformMeasure
    exact fun x => congrFun ((hG_cont.ae_eq_iff_eq (μ := unitInterval.unitUniformMeasure)
      continuous_const).mp hG_ae0) x
  have hF_const : ∀ x ∈ Set.Icc (0 : ℝ) 1, F x = c := fun x hx => by
    have h0 := hG_all0 ⟨x, hx⟩
    simp only [Gfun, Complex.ofReal_eq_zero, sub_eq_zero] at h0
    exact h0
  have hc0 : c = 0 := by
    have h0 := hF_const 0 (Set.left_mem_Icc.mpr zero_le_one)
    simpa [F] using h0.symm
  have hF_zero : ∀ x ∈ Set.Icc (0 : ℝ) 1, F x = 0 := fun x hx =>
    (hF_const x hx).trans hc0
  have hf_ioo : IntegrableOn (f : ℝ → ℝ) (Set.Ioo 0 1) volume :=
    (Lp.memLp f).integrable one_le_two
  have hf_ae0 : (f : ℝ → ℝ) =ᵐ[omegaMeasure] (0 : ℝ → ℝ) := by
    change ∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), (f : ℝ → ℝ) x = 0
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine (isOpen_Ioo (a := (0 : ℝ)) (b := 1)).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      hf_ioo.locallyIntegrableOn ?_
    intro φ hφ _ hsupp
    have hφ0 : φ 0 = 0 := by
      by_contra hne
      have hmem : (0 : ℝ) ∈ Set.Ioo 0 1 := hsupp (subset_tsupport φ hne)
      linarith [hmem.1]
    have hφ1 : φ 1 = 0 := by
      by_contra hne
      have hmem : (1 : ℝ) ∈ Set.Ioo 0 1 := hsupp (subset_tsupport φ hne)
      linarith [hmem.2]
    have hderiv_cont : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
    have h0 : (∫ x in (0 : ℝ)..1, deriv φ x * F x) = 0 := by
      rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
        rw [hF_zero x (Set.Ioc_subset_Icc_self hx), mul_zero]
    have hfub2 := fubini_integral_mul_primitive hderiv_cont hf_int
    rw [hfub2] at h0
    have hint_deriv : ∀ t : ℝ, (∫ x in t..1, deriv φ x) = φ 1 - φ t := fun t =>
      intervalIntegral.integral_deriv_eq_sub
        (fun _ _ => (hφ.differentiable (by simp)).differentiableAt)
        (hderiv_cont.intervalIntegrable t 1)
    simp_rw [hint_deriv, hφ1, zero_sub, mul_neg] at h0
    rw [intervalIntegral.integral_neg, neg_eq_zero,
      intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm] at h0
    have hsupp_eq : ∫ x, φ x • f x = ∫ x in Set.Ioo 0 1, φ x * f x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
      · refine setIntegral_congr_fun measurableSet_Ioo fun x _ => smul_eq_mul _ _
      · intro x hx
        have hx0 : φ x = 0 := by
          by_contra hne
          exact hx (hsupp (subset_tsupport φ hne))
        simp [hx0]
    rw [hsupp_eq]
    simp_rw [mul_comm (φ _)]
    exact h0
  exact Lp.ext (hf_ae0.trans (Lp.coeFn_zero ℝ 2 omegaMeasure).symm)

/-- Orthonormal `HilbertBasis` of `RealL2Omega` formed by `√2 sin(n π x)` (`n : ℕ+`). -/
def sineBasisR : HilbertBasis ℕ+ ℝ RealL2Omega :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_sineL2R <| by
    rw [Submodule.eq_bot_iff]
    intro f hf
    rw [Submodule.mem_orthogonal] at hf
    exact orthogonal_sineL2R_eq_zero fun n => hf (sineL2R n) (Submodule.subset_span ⟨n, rfl⟩)

/-- Orthonormal `HilbertBasis` of `ComplexL2Omega` formed by `√2 sin(n π x)` (`n : ℕ+`). -/
def sineBasisC : HilbertBasis ℕ+ ℂ ComplexL2Omega :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_sineL2C <| by
    rw [Submodule.eq_bot_iff]
    intro f hf
    rw [Submodule.mem_orthogonal] at hf
    let fre : RealL2Omega := (Lp.memLp f).re.toLp (fun x => RCLike.re (f x))
    let fim : RealL2Omega := (Lp.memLp f).im.toLp (fun x => RCLike.im (f x))
    have hfre_orth : ∀ n : ℕ+, ⟪sineL2R n, fre⟫_ℝ = 0 := by
      intro n
      have hc := hf (sineL2C n) (Submodule.subset_span ⟨n, rfl⟩)
      have hre_inner : (⟪sineL2C n, f⟫_ℂ).re = ⟪sineL2R n, fre⟫_ℝ := by
        rw [L2.inner_def, L2.inner_def]
        have hcomp := Complex.reCLM.integral_comp_comm (L2.integrable_inner (sineL2C n) f)
        rw [Complex.reCLM_apply] at hcomp
        rw [← hcomp]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_sineL2C n, coeFn_sineL2R n,
          (Lp.memLp f).re.coeFn_toLp] with x h1 h2 h3
        dsimp only [fre]
        rw [h1, h2, h3, Complex.reCLM_apply, RCLike.inner_apply, RCLike.inner_apply,
          Complex.conj_ofReal]
        simp [conj_trivial, RCLike.re_to_complex, Complex.mul_re, mul_comm]
      rw [← hre_inner, hc, Complex.zero_re]
    have hfim_orth : ∀ n : ℕ+, ⟪sineL2R n, fim⟫_ℝ = 0 := by
      intro n
      have hc := hf (sineL2C n) (Submodule.subset_span ⟨n, rfl⟩)
      have him_inner : (⟪sineL2C n, f⟫_ℂ).im = ⟪sineL2R n, fim⟫_ℝ := by
        rw [L2.inner_def, L2.inner_def]
        have hcomp := Complex.imCLM.integral_comp_comm (L2.integrable_inner (sineL2C n) f)
        rw [Complex.imCLM_apply] at hcomp
        rw [← hcomp]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_sineL2C n, coeFn_sineL2R n,
          (Lp.memLp f).im.coeFn_toLp] with x h1 h2 h3
        dsimp only [fim]
        rw [h1, h2, h3, Complex.imCLM_apply, RCLike.inner_apply, RCLike.inner_apply,
          Complex.conj_ofReal]
        simp [conj_trivial, RCLike.im_to_complex, Complex.mul_im, mul_comm]
      rw [← him_inner, hc, Complex.zero_im]
    have hfre0 : fre = 0 := orthogonal_sineL2R_eq_zero hfre_orth
    have hfim0 : fim = 0 := orthogonal_sineL2R_eq_zero hfim_orth
    refine Lp.ext ?_
    have hae_re : (fun x => (f x).re) =ᵐ[omegaMeasure] (0 : ℝ → ℝ) :=
      ((Lp.memLp f).re.coeFn_toLp).symm.trans
        ((Lp.ext_iff.mp hfre0).trans (Lp.coeFn_zero ℝ 2 omegaMeasure))
    have hae_im : (fun x => (f x).im) =ᵐ[omegaMeasure] (0 : ℝ → ℝ) :=
      ((Lp.memLp f).im.coeFn_toLp).symm.trans
        ((Lp.ext_iff.mp hfim0).trans (Lp.coeFn_zero ℝ 2 omegaMeasure))
    filter_upwards [hae_re, hae_im, Lp.coeFn_zero ℂ 2 omegaMeasure] with x hxr hxi hz0
    rw [hz0]
    exact Complex.ext hxr hxi

end SineCompleteness

/-- Evaluation of the complex sine `HilbertBasis` at mode `k : ℕ+`. -/
@[simp]
theorem sineBasisC_apply (k : ℕ+) : sineBasisC k = sineL2C k := by
  unfold sineBasisC
  simp

end Papers.arxiv_2106_02868

end
