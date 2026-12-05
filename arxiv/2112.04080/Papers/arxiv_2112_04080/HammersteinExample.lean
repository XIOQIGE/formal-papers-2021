module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Akanksha Saxena, J. P. Jaiswal, and K. R. Pardasani,
"Broadening the convergence domain of Seventh-order method satisfying Lipschitz and Hölder
conditions", arXiv:2112.04080v1, https://arxiv.org/abs/2112.04080v1. Original paper copyright (c)
2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2112_04080.LipschitzConvergence

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2112_04080.Examples

/-!
# Hammerstein Integral Equation on `C(unitInterval, ℝ)` (Section 3 & Example 4.3)

This module constructs the infinite-dimensional Banach space `C(unitInterval, ℝ)`, the Green's
function `greenKernel` and integral operator `greenLinearOp` with `‖greenLinearOp‖ ≤ 1 / 8`, and
the nonlinear Hammerstein operator `hammersteinOp` corresponding to `\label{eqn:42a}` and
`Example 4.3` (compiled Table 3 / `\label{tab:6}`) of `main.tex`:
`T(x)(s) = x(s) - ∫ t in 0..1, G(s, t) ((max (x t) 0)^(5/2) + (x t)^2 / 2)`.

We prove exact Fréchet differentiability on `C(unitInterval, ℝ)`, establish the Lipschitz
condition on `D = ball 0 (1 / 2)` with `κ₀ = κ = (1 / 8) * ((5 / 2) * √2 + 1)`, apply
`lip_local_convergence` directly as an infinite-dimensional joint non-vacuity witness, and verify
the convergence-radius intervals for `Example 4.3` (compiled Table 3 / `\label{tab:6}`).

## Main declarations

- `greenKernel`, `greenKernel_eq_min_sub_mul`, `greenKernel_nonneg`.
- `greenIntegral`, `greenLinearOp`, `norm_greenLinearOp_le`.
- `hammersteinNonlin`, `hammersteinNonlinDeriv`, `hammersteinOp`, `hammersteinDeriv`.
- `hasFDerivAt_hammersteinOp`, `fderiv_hammersteinOp_zero`.
- `hammersteinKappa`, `hammerstein_lip_local_convergence`, `hammerstein_table6_radii`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.04080v1`):
- Section 3, Eq. (3.3) and Section 4, Example 4.3 (Table 3): `greenKernel`, `greenLinearOp`,
  `hammersteinOp`, `hammerstein_lip_local_convergence`, `hammerstein_table6_radii`.

## Formalization notes

See `Counterexamples.lean` and `README.md#formalization-notes` for the `3 / 2` exponent note in
Eq. (3.3), the Lipschitz constant `κ` on `ball 0 1`, and the `ρ₃`/`ρ₄` entries in Table 3.
-/

@[expose] public section

open Set Metric Filter Topology Real
open scoped unitInterval Interval

namespace Papers.arxiv_2112_04080.SeventhOrderConvergence

/-! ### 1. Green's Kernel and Integral Operator on `C(unitInterval, ℝ)` -/

/-- Green's kernel `G(s, t) = (1 - s) t` (`t ≤ s`), `s (1 - t)` (`s < t`). -/
noncomputable def greenKernel (s t : ℝ) : ℝ :=
  if t ≤ s then (1 - s) * t else s * (1 - t)

theorem greenKernel_def (s t : ℝ) :
    greenKernel s t = if t ≤ s then (1 - s) * t else s * (1 - t) := rfl

/-- Closed-form identification `greenKernel s t = min s t - s * t`. -/
theorem greenKernel_eq_min_sub_mul (s t : ℝ) :
    greenKernel s t = min s t - s * t := by
  by_cases h : t ≤ s
  · simp [greenKernel, h]; ring
  · have h' : s ≤ t := le_of_not_ge h
    simp [greenKernel, h, min_eq_left h']; ring

/-- Nonnegativity of `greenKernel s t` on `[0, 1] × [0, 1]`. -/
theorem greenKernel_nonneg {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ greenKernel s t := by
  by_cases h : t ≤ s
  · simp only [greenKernel, h, ↓reduceIte]
    exact mul_nonneg (sub_nonneg.mpr hs.2) ht.1
  · simp only [greenKernel, h, ↓reduceIte]
    exact mul_nonneg hs.1 (sub_nonneg.mpr ht.2)

/-- Joint continuity of `greenKernel` on `ℝ × ℝ`. -/
@[continuity, fun_prop]
theorem continuous_greenKernel : Continuous (fun p : ℝ × ℝ ↦ greenKernel p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ greenKernel p.1 p.2) = fun p : ℝ × ℝ ↦ min p.1 p.2 - p.1 * p.2 := by
    ext p; exact greenKernel_eq_min_sub_mul p.1 p.2
  rw [h]
  exact (continuous_fst.min continuous_snd).sub (continuous_fst.mul continuous_snd)

/-- Integral operator action `s ↦ ∫ t in 0..1, G(s, t) * f(t) dt` for `f : C(unitInterval, ℝ)`. -/
noncomputable def greenIntegral (s : ℝ) (f : C(unitInterval, ℝ)) : ℝ :=
  ∫ t in (0 : ℝ)..1, greenKernel s t * f (Set.projIcc 0 1 zero_le_one t)

theorem greenIntegral_def (s : ℝ) (f : C(unitInterval, ℝ)) :
    greenIntegral s f = ∫ t in (0 : ℝ)..1, greenKernel s t * f (Set.projIcc 0 1 zero_le_one t) :=
  rfl

private lemma continuous_projIcc_mul (f : C(unitInterval, ℝ)) :
    Continuous (fun t : ℝ ↦ f (Set.projIcc 0 1 zero_le_one t)) :=
  f.continuous.comp continuous_projIcc

/-- Splitting identity for `greenIntegral s f` at `s ∈ [0, 1]` over `[0, s]` and `[s, 1]`. -/
theorem greenIntegral_split {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (f : C(unitInterval, ℝ)) :
    greenIntegral s f =
      (1 - s) * (∫ t in (0 : ℝ)..s, t * f (Set.projIcc 0 1 zero_le_one t)) +
        s * (∫ t in s..1, (1 - t) * f (Set.projIcc 0 1 zero_le_one t)) := by
  have hf : Continuous (fun t : ℝ ↦ f (Set.projIcc 0 1 zero_le_one t)) :=
    continuous_projIcc_mul f
  have hcont_full : Continuous (fun t : ℝ ↦ greenKernel s t * f (Set.projIcc 0 1 zero_le_one t)) :=
    (continuous_greenKernel.comp (continuous_const.prodMk continuous_id)).mul hf
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ greenKernel s t * f (Set.projIcc 0 1 zero_le_one t))
      MeasureTheory.volume 0 s :=
    hcont_full.intervalIntegrable 0 s
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ greenKernel s t * f (Set.projIcc 0 1 zero_le_one t))
      MeasureTheory.volume s 1 :=
    hcont_full.intervalIntegrable s 1
  rw [greenIntegral_def, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hL : (∫ t in (0 : ℝ)..s, greenKernel s t * f (Set.projIcc 0 1 zero_le_one t)) =
      (1 - s) * (∫ t in (0 : ℝ)..s, t * f (Set.projIcc 0 1 zero_le_one t)) := by
    have hcongr : ∀ t ∈ Set.uIcc 0 s,
        greenKernel s t * f (Set.projIcc 0 1 zero_le_one t) =
          (1 - s) * (t * f (Set.projIcc 0 1 zero_le_one t)) := by
      intro t ht
      rw [Set.uIcc_of_le hs.1] at ht
      rw [greenKernel_eq_min_sub_mul, min_eq_right ht.2]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  have hR : (∫ t in s..1, greenKernel s t * f (Set.projIcc 0 1 zero_le_one t)) =
      s * (∫ t in s..1, (1 - t) * f (Set.projIcc 0 1 zero_le_one t)) := by
    have hcongr : ∀ t ∈ Set.uIcc s 1,
        greenKernel s t * f (Set.projIcc 0 1 zero_le_one t) =
          s * ((1 - t) * f (Set.projIcc 0 1 zero_le_one t)) := by
      intro t ht
      rw [Set.uIcc_of_le hs.2] at ht
      rw [greenKernel_eq_min_sub_mul, min_eq_left ht.1]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  rw [hL, hR]

/-- Continuity of `s ↦ greenIntegral s f` on `unitInterval`. -/
theorem continuous_greenIntegral (f : C(unitInterval, ℝ)) :
    Continuous (fun s : unitInterval ↦ greenIntegral (s : ℝ) f) := by
  let g₁ : ℝ → ℝ := fun t ↦ t * f (Set.projIcc 0 1 zero_le_one t)
  let g₂ : ℝ → ℝ := fun t ↦ (1 - t) * f (Set.projIcc 0 1 zero_le_one t)
  have hf := continuous_projIcc_mul f
  have hg₁ : Continuous g₁ := continuous_id.mul hf
  have hg₂ : Continuous g₂ := (continuous_const.sub continuous_id).mul hf
  have hI₁ : Continuous (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, g₁ t) :=
    intervalIntegral.continuous_primitive (μ := MeasureTheory.volume)
      (fun a b ↦ hg₁.intervalIntegrable a b) 0
  have hI₂ : Continuous (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, g₂ t) :=
    intervalIntegral.continuous_primitive (μ := MeasureTheory.volume)
      (fun a b ↦ hg₂.intervalIntegrable a b) 0
  have heq : (fun s : unitInterval ↦ greenIntegral (s : ℝ) f) =
      fun s : unitInterval ↦
        (1 - (s : ℝ)) * (∫ t in (0 : ℝ)..(s : ℝ), g₁ t) +
          (s : ℝ) * ((∫ t in (0 : ℝ)..1, g₂ t) - (∫ t in (0 : ℝ)..(s : ℝ), g₂ t)) := by
    ext s
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hg₂.intervalIntegrable (μ := MeasureTheory.volume) 0 (s : ℝ))
      (hg₂.intervalIntegrable (μ := MeasureTheory.volume) (s : ℝ) 1)
    have hsub : (∫ t in (s : ℝ)..1, g₂ t) =
        (∫ t in (0 : ℝ)..1, g₂ t) - (∫ t in (0 : ℝ)..(s : ℝ), g₂ t) :=
      eq_sub_of_add_eq' hadj
    rw [greenIntegral_split s.2 f]
    change (1 - (s : ℝ)) * (∫ t in (0 : ℝ)..(s : ℝ), g₁ t) +
        (s : ℝ) * (∫ t in (s : ℝ)..1, g₂ t) = _
    rw [hsub]
  rw [heq]
  have hs_cont : Continuous (fun s : unitInterval ↦ (s : ℝ)) := continuous_subtype_val
  exact ((continuous_const.sub hs_cont).mul (hI₁.comp hs_cont)).add
    (hs_cont.mul (continuous_const.sub (hI₂.comp hs_cont)))

/-- Exact value `∫ t in 0..1, greenKernel s t = s * (1 - s) / 2` for `s ∈ [0, 1]`. -/
theorem integral_greenKernel_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..1, greenKernel s t = s * (1 - s) / 2 := by
  have hsplit := greenIntegral_split hs (ContinuousMap.const unitInterval 1)
  have hL : greenIntegral s (ContinuousMap.const unitInterval 1) =
      ∫ t in (0 : ℝ)..1, greenKernel s t := by
    rw [greenIntegral_def]
    simp only [ContinuousMap.const_apply, mul_one]
  rw [hL] at hsplit
  simp only [ContinuousMap.const_apply, mul_one] at hsplit
  have h_id : (∫ t in (0 : ℝ)..s, t) = s ^ 2 / 2 := by simp [integral_id]
  have h_sub : (∫ t in s..1, (1 - t)) = (1 - s) ^ 2 / 2 := by
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun t : ℝ ↦ t)
      intervalIntegrable_const (continuous_id.intervalIntegrable (μ := MeasureTheory.volume) s 1),
      intervalIntegral.integral_const, smul_eq_mul, integral_id]
    ring
  rw [h_id, h_sub] at hsplit
  linarith [show (1 - s) * (s ^ 2 / 2) + s * ((1 - s) ^ 2 / 2) = s * (1 - s) / 2 by ring]

/-- Pointwise operator bound `|greenIntegral s f| ≤ (1 / 8) * ‖f‖` for `s ∈ [0, 1]`. -/
theorem abs_greenIntegral_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (f : C(unitInterval, ℝ)) :
    |greenIntegral s f| ≤ (1 / 8 : ℝ) * ‖f‖ := by
  have hf := continuous_projIcc_mul f
  have hcont_full : Continuous (fun t : ℝ ↦ greenKernel s t * f (Set.projIcc 0 1 zero_le_one t)) :=
    (continuous_greenKernel.comp (continuous_const.prodMk continuous_id)).mul hf
  have hcont_ker : Continuous (fun t : ℝ ↦ greenKernel s t * ‖f‖) :=
    (continuous_greenKernel.comp (continuous_const.prodMk continuous_id)).mul continuous_const
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖greenKernel s t * f (Set.projIcc 0 1 zero_le_one t)‖ ≤ greenKernel s t * ‖f‖ := by
    intro t ht
    have hker : 0 ≤ greenKernel s t := greenKernel_nonneg hs ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hker]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _) hker
  have h1 : |greenIntegral s f| ≤ ∫ t in (0 : ℝ)..1, greenKernel s t * ‖f‖ := by
    rw [greenIntegral_def, ← Real.norm_eq_abs]
    calc ‖∫ t in (0 : ℝ)..1, greenKernel s t * f (Set.projIcc 0 1 zero_le_one t)‖
        ≤ ∫ t in (0 : ℝ)..1, ‖greenKernel s t * f (Set.projIcc 0 1 zero_le_one t)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, greenKernel s t * ‖f‖ :=
          intervalIntegral.integral_mono_on zero_le_one
            (hcont_full.norm.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
            (hcont_ker.intervalIntegrable (μ := MeasureTheory.volume) 0 1) hbound
  have h2 : (∫ t in (0 : ℝ)..1, greenKernel s t * ‖f‖) = (s * (1 - s) / 2) * ‖f‖ := by
    rw [intervalIntegral.integral_mul_const, integral_greenKernel_eq hs]
  have h3 : s * (1 - s) / 2 ≤ 1 / 8 := by
    nlinarith [sq_nonneg (2 * s - 1)]
  calc |greenIntegral s f| ≤ (s * (1 - s) / 2) * ‖f‖ := h1.trans_eq h2
    _ ≤ (1 / 8 : ℝ) * ‖f‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg f)

/-- Bounded linear Green's integral operator `G : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ)`. -/
noncomputable def greenLinearOp : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ) :=
  let L : C(unitInterval, ℝ) →ₗ[ℝ] C(unitInterval, ℝ) :=
    { toFun := fun f ↦ ⟨fun s ↦ greenIntegral (s : ℝ) f, continuous_greenIntegral f⟩
      map_add' := fun f g ↦ by
        ext s
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, greenIntegral_def]
        have hf : Continuous
            (fun t : ℝ ↦ greenKernel (s : ℝ) t * f (Set.projIcc 0 1 zero_le_one t)) :=
          (continuous_greenKernel.comp (continuous_const.prodMk continuous_id)).mul
            (continuous_projIcc_mul f)
        have hg : Continuous
            (fun t : ℝ ↦ greenKernel (s : ℝ) t * g (Set.projIcc 0 1 zero_le_one t)) :=
          (continuous_greenKernel.comp (continuous_const.prodMk continuous_id)).mul
            (continuous_projIcc_mul g)
        have hsum : ∀ t : ℝ,
            greenKernel (s : ℝ) t * (f (Set.projIcc 0 1 zero_le_one t) +
              g (Set.projIcc 0 1 zero_le_one t)) =
              greenKernel (s : ℝ) t * f (Set.projIcc 0 1 zero_le_one t) +
              greenKernel (s : ℝ) t * g (Set.projIcc 0 1 zero_le_one t) := fun t ↦ by ring
        simp_rw [hsum]
        exact intervalIntegral.integral_add
          (hf.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
          (hg.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
      map_smul' := fun c f ↦ by
        ext s
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply,
          greenIntegral_def]
        have hmul : ∀ t : ℝ,
            greenKernel (s : ℝ) t * (c * f (Set.projIcc 0 1 zero_le_one t)) =
              c • (greenKernel (s : ℝ) t * f (Set.projIcc 0 1 zero_le_one t)) := fun t ↦ by
          rw [smul_eq_mul]; ring
        simp_rw [hmul]
        exact intervalIntegral.integral_smul c _ }
  L.mkContinuous (1 / 8 : ℝ) fun f ↦
    (ContinuousMap.norm_le (L f) (by positivity)).2 fun s ↦ by
      simpa [Real.norm_eq_abs, L] using abs_greenIntegral_le s.2 f

theorem greenLinearOp_apply (f : C(unitInterval, ℝ)) (s : unitInterval) :
    greenLinearOp f s = greenIntegral (s : ℝ) f := rfl

/-- Operator norm bound `‖greenLinearOp‖ ≤ 1 / 8` on `C(unitInterval, ℝ)`. -/
theorem norm_greenLinearOp_le : ‖greenLinearOp‖ ≤ (1 / 8 : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  refine (ContinuousMap.norm_le (greenLinearOp f) (by positivity)).2 fun s ↦ ?_
  rw [greenLinearOp_apply, Real.norm_eq_abs]
  exact abs_greenIntegral_le s.2 f

/-! ### 2. Hammerstein Nonlinear Operator and Fréchet Derivative -/

/-- Scalar nonlinearity `(max u 0) ^ (5 / 2) + u ^ 2 / 2` agreeing with `u^(5/2) + u^2 / 2`
for `u ≥ 0`. -/
noncomputable def hammersteinNonlin (u : ℝ) : ℝ :=
  (max u 0) ^ (5 / 2 : ℝ) + u ^ 2 / 2

/-- Derivative `(5 / 2) * (max u 0) ^ (3 / 2) + u` of `hammersteinNonlin`. -/
noncomputable def hammersteinNonlinDeriv (u : ℝ) : ℝ :=
  (5 / 2 : ℝ) * (max u 0) ^ (3 / 2 : ℝ) + u

/-- Second derivative `(15 / 4) * (max u 0) ^ (1 / 2) + 1` of `hammersteinNonlin`. -/
noncomputable def hammersteinNonlinSecondDeriv (u : ℝ) : ℝ :=
  (15 / 4 : ℝ) * (max u 0) ^ (1 / 2 : ℝ) + 1

theorem hammersteinNonlin_def (u : ℝ) :
    hammersteinNonlin u = (max u 0) ^ (5 / 2 : ℝ) + u ^ 2 / 2 := rfl

theorem hammersteinNonlinDeriv_def (u : ℝ) :
    hammersteinNonlinDeriv u = (5 / 2 : ℝ) * (max u 0) ^ (3 / 2 : ℝ) + u := rfl

theorem hammersteinNonlinSecondDeriv_def (u : ℝ) :
    hammersteinNonlinSecondDeriv u = (15 / 4 : ℝ) * (max u 0) ^ (1 / 2 : ℝ) + 1 := rfl

/-- Agreement of `hammersteinNonlin` with `u ^ (5 / 2) + u ^ 2 / 2` for nonnegative `u`. -/
theorem hammersteinNonlin_eq_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    hammersteinNonlin u = u ^ (5 / 2 : ℝ) + u ^ 2 / 2 := by
  rw [hammersteinNonlin_def, max_eq_left hu]

/-- Continuity of `hammersteinNonlin` on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_hammersteinNonlin : Continuous hammersteinNonlin := by
  have h : hammersteinNonlin = fun u : ℝ ↦ (max u 0) ^ (5 / 2 : ℝ) + u ^ 2 / 2 := rfl
  rw [h]
  exact ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by norm_num)).add
    ((continuous_pow 2).div_const 2)

/-- Continuity of `hammersteinNonlinDeriv` on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_hammersteinNonlinDeriv : Continuous hammersteinNonlinDeriv := by
  have h : hammersteinNonlinDeriv = fun u : ℝ ↦ (5 / 2 : ℝ) * (max u 0) ^ (3 / 2 : ℝ) + u := rfl
  rw [h]
  exact (continuous_const.mul
    ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by norm_num))).add
    continuous_id

/-- Exact first derivative of `hammersteinNonlin` at every `u : ℝ`. -/
theorem hasDerivAt_hammersteinNonlin (u : ℝ) :
    HasDerivAt hammersteinNonlin (hammersteinNonlinDeriv u) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (max t 0) ^ (5 / 2 : ℝ))
      ((5 / 2 : ℝ) * (max u 0) ^ (3 / 2 : ℝ)) u := by
    have hp := hasDerivAt_posPart_rpow (p := (5 / 2 : ℝ)) (by norm_num) u
    rw [show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num] at hp
    exact hp
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) u u := by
    have hp := (hasDerivAt_pow 2 u).div_const 2
    exact hp.congr_deriv (by ring)
  exact h1.add h2

/-- Exact first derivative of `hammersteinNonlinDeriv` at every `u : ℝ`. -/
theorem hasDerivAt_hammersteinNonlinDeriv (u : ℝ) :
    HasDerivAt hammersteinNonlinDeriv (hammersteinNonlinSecondDeriv u) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (5 / 2 : ℝ) * (max t 0) ^ (3 / 2 : ℝ))
      ((15 / 4 : ℝ) * (max u 0) ^ (1 / 2 : ℝ)) u := by
    have hp := (hasDerivAt_posPart_rpow (p := (3 / 2 : ℝ)) (by norm_num) u).const_mul (5 / 2 : ℝ)
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at hp
    exact hp.congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ t) 1 u := hasDerivAt_id u
  exact h1.add h2

/-- Uniform bound `|hammersteinNonlinSecondDeriv u| ≤ (15 / 4) * √R + 1` for `|u| ≤ R`. -/
theorem abs_hammersteinNonlinSecondDeriv_le {u R : ℝ} (hR : 0 ≤ R) (hu : |u| ≤ R) :
    |hammersteinNonlinSecondDeriv u| ≤ (15 / 4 : ℝ) * Real.sqrt R + 1 := by
  have hmax_le : max u 0 ≤ R := max_le ((le_abs_self u).trans hu) hR
  have hrpow : (max u 0) ^ (1 / 2 : ℝ) ≤ Real.sqrt R := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hmax_le
  have hnn : 0 ≤ hammersteinNonlinSecondDeriv u := by
    rw [hammersteinNonlinSecondDeriv_def]
    have : 0 ≤ (max u 0) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (le_max_right _ _) _
    positivity
  rw [abs_of_nonneg hnn, hammersteinNonlinSecondDeriv_def]
  linarith

/-- Lipschitz bound on `hammersteinNonlinDeriv` over `[-R, R]`. -/
theorem abs_hammersteinNonlinDeriv_sub_le {u v R : ℝ} (hR : 0 ≤ R)
    (hu : |u| ≤ R) (hv : |v| ≤ R) :
    |hammersteinNonlinDeriv u - hammersteinNonlinDeriv v| ≤
      ((15 / 4 : ℝ) * Real.sqrt R + 1) * |u - v| := by
  have hderiv : ∀ z ∈ closedBall (0 : ℝ) R,
      HasDerivWithinAt hammersteinNonlinDeriv (hammersteinNonlinSecondDeriv z)
        (closedBall (0 : ℝ) R) z :=
    fun z _ ↦ (hasDerivAt_hammersteinNonlinDeriv z).hasDerivWithinAt
  have hbound : ∀ z ∈ closedBall (0 : ℝ) R,
      ‖hammersteinNonlinSecondDeriv z‖ ≤ (15 / 4 : ℝ) * Real.sqrt R + 1 := by
    intro z hz
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hz
    simpa [Real.norm_eq_abs] using abs_hammersteinNonlinSecondDeriv_le hR hz
  have hu_mem : u ∈ closedBall (0 : ℝ) R := by simpa [mem_closedBall, dist_zero_right] using hu
  have hv_mem : v ∈ closedBall (0 : ℝ) R := by simpa [mem_closedBall, dist_zero_right] using hv
  simpa [Real.dist_eq, Real.norm_eq_abs] using
    (convex_closedBall (0 : ℝ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hbound hv_mem hu_mem

/-- Nemytskii nonlinear composition map `x ↦ (t ↦ hammersteinNonlin (x t))` on
`C(unitInterval, ℝ)`. -/
noncomputable def nemytskiiHammerstein (x : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  ⟨fun t ↦ hammersteinNonlin (x t), continuous_hammersteinNonlin.comp x.continuous⟩

/-- Nemytskii derivative composition map `x ↦ (t ↦ hammersteinNonlinDeriv (x t))`. -/
noncomputable def nemytskiiHammersteinDeriv (x : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  ⟨fun t ↦ hammersteinNonlinDeriv (x t), continuous_hammersteinNonlinDeriv.comp x.continuous⟩

theorem nemytskiiHammerstein_apply (x : C(unitInterval, ℝ)) (t : unitInterval) :
    nemytskiiHammerstein x t = hammersteinNonlin (x t) := rfl

theorem nemytskiiHammersteinDeriv_apply (x : C(unitInterval, ℝ)) (t : unitInterval) :
    nemytskiiHammersteinDeriv x t = hammersteinNonlinDeriv (x t) := rfl

/-- Pointwise multiplication operator `h ↦ w * h` on `C(unitInterval, ℝ)`. -/
noncomputable def continuousMapMulOp (w : C(unitInterval, ℝ)) :
    C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ) :=
  let L : C(unitInterval, ℝ) →ₗ[ℝ] C(unitInterval, ℝ) :=
    { toFun := fun h ↦ w * h
      map_add' := fun h₁ h₂ ↦ by ext t; simp [mul_add]
      map_smul' := fun c h ↦ by ext t; simp [smul_eq_mul] }
  L.mkContinuous ‖w‖ fun h ↦ (ContinuousMap.norm_le (L h) (by positivity)).2 fun t ↦ by
    have hw : |w t| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using w.norm_coe_le_norm t
    have hh : |h t| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using h.norm_coe_le_norm t
    change |w t * h t| ≤ ‖w‖ * ‖h‖
    rw [abs_mul]
    exact mul_le_mul hw hh (abs_nonneg _) (norm_nonneg _)

theorem continuousMapMulOp_apply (w h : C(unitInterval, ℝ)) (t : unitInterval) :
    continuousMapMulOp w h t = w t * h t := rfl

/-- Operator norm bound `‖continuousMapMulOp w‖ ≤ ‖w‖` on `C(unitInterval, ℝ)`. -/
theorem norm_continuousMapMulOp_le (w : C(unitInterval, ℝ)) :
    ‖continuousMapMulOp w‖ ≤ ‖w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w) fun h ↦ ?_
  refine (ContinuousMap.norm_le (continuousMapMulOp w h) (by positivity)).2 fun t ↦ ?_
  have hw : |w t| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using w.norm_coe_le_norm t
  have hh : |h t| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using h.norm_coe_le_norm t
  rw [continuousMapMulOp_apply, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hw hh (abs_nonneg _) (norm_nonneg _)

/-- Hammerstein operator `T(x)(s) = x(s) - ∫ t in 0..1, G(s, t) ((max (x t) 0)^(5/2) + (x t)^2 / 2)`
on `C(unitInterval, ℝ)`. -/
noncomputable def hammersteinOp (x : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  x - greenLinearOp (nemytskiiHammerstein x)

theorem hammersteinOp_def (x : C(unitInterval, ℝ)) :
    hammersteinOp x = x - greenLinearOp (nemytskiiHammerstein x) := rfl

/-- Fréchet derivative operator `T'(x) = id - G ∘ M(ϕ'(x))` of `hammersteinOp`. -/
noncomputable def hammersteinDeriv (x : C(unitInterval, ℝ)) :
    C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ) :=
  ContinuousLinearMap.id ℝ C(unitInterval, ℝ) -
    greenLinearOp.comp (continuousMapMulOp (nemytskiiHammersteinDeriv x))

theorem hammersteinDeriv_def (x : C(unitInterval, ℝ)) :
    hammersteinDeriv x =
      ContinuousLinearMap.id ℝ C(unitInterval, ℝ) -
        greenLinearOp.comp (continuousMapMulOp (nemytskiiHammersteinDeriv x)) := rfl

/-- Zero root identity `hammersteinOp 0 = 0`. -/
theorem hammersteinOp_zero : hammersteinOp 0 = 0 := by
  ext s
  have hn0 : nemytskiiHammerstein 0 = 0 := by
    ext t
    simp [nemytskiiHammerstein_apply, hammersteinNonlin_def]
  rw [hammersteinOp_def, hn0, map_zero, sub_zero]

/-- Fréchet differentiability of the Nemytskii operator `nemytskiiHammerstein` at every
`x : C(unitInterval, ℝ)`. -/
theorem hasFDerivAt_nemytskiiHammerstein (x : C(unitInterval, ℝ)) :
    HasFDerivAt nemytskiiHammerstein (continuousMapMulOp (nemytskiiHammersteinDeriv x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set R : ℝ := ‖x‖ + 1
  have hR : 0 ≤ R := by positivity
  set C : ℝ := (15 / 4 : ℝ) * Real.sqrt R + 1
  have hC_pos : 0 < C := by positivity
  set δ : ℝ := min 1 (c / C)
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hc hC_pos)
  filter_upwards [Metric.ball_mem_nhds (0 : C(unitInterval, ℝ)) hδ_pos] with h hh
  rw [mem_ball, dist_zero_right] at hh
  have hh1 : ‖h‖ ≤ 1 := (hh.trans_le (min_le_left _ _)).le
  have hCh : C * ‖h‖ ≤ c := by
    have hh2 : ‖h‖ ≤ c / C := (hh.trans_le (min_le_right _ _)).le
    calc C * ‖h‖ ≤ C * (c / C) := mul_le_mul_of_nonneg_left hh2 hC_pos.le
      _ = c := mul_div_cancel₀ c hC_pos.ne'
  have hpt : ‖nemytskiiHammerstein (x + h) - nemytskiiHammerstein x -
      continuousMapMulOp (nemytskiiHammersteinDeriv x) h‖ ≤ C * ‖h‖ ^ 2 := by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ ?_
    change |hammersteinNonlin (x t + h t) - hammersteinNonlin (x t) -
        hammersteinNonlinDeriv (x t) * h t| ≤ C * ‖h‖ ^ 2
    let g : ℝ → ℝ := fun u ↦ hammersteinNonlin u - hammersteinNonlinDeriv (x t) * u
    have hg_deriv : ∀ u ∈ closedBall (x t) ‖h‖,
        HasDerivWithinAt g (hammersteinNonlinDeriv u - hammersteinNonlinDeriv (x t))
          (closedBall (x t) ‖h‖) u := by
      intro u _
      have hlin : HasDerivAt (fun v : ℝ ↦ hammersteinNonlinDeriv (x t) * v)
          (hammersteinNonlinDeriv (x t)) u := by
        simpa using (hasDerivAt_id u).const_mul (hammersteinNonlinDeriv (x t))
      exact ((hasDerivAt_hammersteinNonlin u).fun_sub hlin).hasDerivWithinAt
    have hg_bound : ∀ u ∈ closedBall (x t) ‖h‖,
        ‖hammersteinNonlinDeriv u - hammersteinNonlinDeriv (x t)‖ ≤ C * ‖h‖ := by
      intro u hu
      rw [mem_closedBall, dist_eq_norm, Real.norm_eq_abs] at hu
      have hx_le : |x t| ≤ R := by
        have hxt : |x t| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using x.norm_coe_le_norm t
        linarith
      have hu_le : |u| ≤ R := by
        have htri : |u| ≤ |u - x t| + |x t| := by
          calc |u| = |(u - x t) + x t| := by ring_nf
            _ ≤ |u - x t| + |x t| := abs_add_le _ _
        have hxt : |x t| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using x.norm_coe_le_norm t
        linarith
      have hlip := abs_hammersteinNonlinDeriv_sub_le hR hu_le hx_le
      calc ‖hammersteinNonlinDeriv u - hammersteinNonlinDeriv (x t)‖
          = |hammersteinNonlinDeriv u - hammersteinNonlinDeriv (x t)| := Real.norm_eq_abs _
        _ ≤ C * |u - x t| := hlip
        _ ≤ C * ‖h‖ := mul_le_mul_of_nonneg_left hu hC_pos.le
    have hxt_mem : x t ∈ closedBall (x t) ‖h‖ := by simp [mem_closedBall]
    have hxth_mem : x t + h t ∈ closedBall (x t) ‖h‖ := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Real.norm_eq_abs]
      simpa [Real.norm_eq_abs] using h.norm_coe_le_norm t
    have hmv := (convex_closedBall (x t) ‖h‖).norm_image_sub_le_of_norm_hasDerivWithin_le
      hg_deriv hg_bound hxt_mem hxth_mem
    have hht : |h t| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using h.norm_coe_le_norm t
    have hgeq : g (x t + h t) - g (x t) =
        hammersteinNonlin (x t + h t) - hammersteinNonlin (x t) -
          hammersteinNonlinDeriv (x t) * h t := by
      dsimp only [g]; ring
    rw [hgeq, Real.norm_eq_abs] at hmv
    calc |hammersteinNonlin (x t + h t) - hammersteinNonlin (x t) -
          hammersteinNonlinDeriv (x t) * h t|
        ≤ C * ‖h‖ * ‖x t + h t - x t‖ := hmv
      _ = C * ‖h‖ * |h t| := by rw [add_sub_cancel_left, Real.norm_eq_abs]
      _ ≤ C * ‖h‖ * ‖h‖ := mul_le_mul_of_nonneg_left hht (by positivity)
      _ = C * ‖h‖ ^ 2 := by ring
  calc ‖nemytskiiHammerstein (x + h) - nemytskiiHammerstein x -
        continuousMapMulOp (nemytskiiHammersteinDeriv x) h‖
      ≤ C * ‖h‖ ^ 2 := hpt
    _ = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hCh (norm_nonneg h)

/-- Exact Fréchet derivative of `hammersteinOp` at every `x : C(unitInterval, ℝ)`. -/
theorem hasFDerivAt_hammersteinOp (x : C(unitInterval, ℝ)) :
    HasFDerivAt hammersteinOp (hammersteinDeriv x) x := by
  have h1 : HasFDerivAt (fun z : C(unitInterval, ℝ) ↦ z)
      (ContinuousLinearMap.id ℝ C(unitInterval, ℝ)) x := hasFDerivAt_id x
  have h2 : HasFDerivAt (fun z : C(unitInterval, ℝ) ↦ greenLinearOp (nemytskiiHammerstein z))
      (greenLinearOp.comp (continuousMapMulOp (nemytskiiHammersteinDeriv x))) x :=
    greenLinearOp.hasFDerivAt.comp x (hasFDerivAt_nemytskiiHammerstein x)
  exact h1.sub h2

/-- Exact Fréchet derivative at zero: `fderiv ℝ hammersteinOp 0 = ContinuousLinearMap.id ℝ _`. -/
theorem fderiv_hammersteinOp_zero :
    fderiv ℝ hammersteinOp 0 = ContinuousLinearMap.id ℝ C(unitInterval, ℝ) := by
  rw [(hasFDerivAt_hammersteinOp 0).fderiv, hammersteinDeriv_def]
  have hn0 : nemytskiiHammersteinDeriv 0 = 0 := by
    ext t
    simp [nemytskiiHammersteinDeriv_apply, hammersteinNonlinDeriv_def]
  have hm0 : continuousMapMulOp (0 : C(unitInterval, ℝ)) = 0 := by
    ext h t
    simp [continuousMapMulOp_apply]
  rw [hn0, hm0, ContinuousLinearMap.comp_zero, sub_zero]

/-! ### 3. Lipschitz Bound on `ball 0 (1 / 2)`, Convergence, and Table 3 (`\label{tab:6}`) Radii -/

/-- Lipschitz constant `κ = (1 / 8) * ((5 / 2) * √2 + 1)` for the Hammerstein operator. -/
noncomputable def hammersteinKappa : ℝ :=
  (1 / 8 : ℝ) * ((5 / 2 : ℝ) * Real.sqrt 2 + 1)

theorem hammersteinKappa_def :
    hammersteinKappa = (1 / 8 : ℝ) * ((5 / 2 : ℝ) * Real.sqrt 2 + 1) := rfl

private lemma sqrt_half_eq_sqrt_two_div_two : Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp
  nlinarith [hsq, Real.sqrt_nonneg 2]

/-- Lipschitz bound `‖fderiv ℝ hammersteinOp x - fderiv ℝ hammersteinOp y‖ ≤ hammersteinKappa *
‖x - y‖` on `ball 0 (1 / 2) ⊂ C(unitInterval, ℝ)`. -/
theorem hammerstein_lip_on_half_ball :
    ∀ x ∈ ball (0 : C(unitInterval, ℝ)) (1 / 2),
      ∀ y ∈ ball (0 : C(unitInterval, ℝ)) (1 / 2),
        ‖fderiv ℝ hammersteinOp x - fderiv ℝ hammersteinOp y‖ ≤ hammersteinKappa * ‖x - y‖ := by
  intro x hx y hy
  rw [(hasFDerivAt_hammersteinOp x).fderiv, (hasFDerivAt_hammersteinOp y).fderiv]
  rw [hammersteinDeriv_def, hammersteinDeriv_def]
  have hdiff_op :
      (ContinuousLinearMap.id ℝ C(unitInterval, ℝ) -
          greenLinearOp.comp (continuousMapMulOp (nemytskiiHammersteinDeriv x))) -
        (ContinuousLinearMap.id ℝ C(unitInterval, ℝ) -
          greenLinearOp.comp (continuousMapMulOp (nemytskiiHammersteinDeriv y))) =
        greenLinearOp.comp
          (continuousMapMulOp (nemytskiiHammersteinDeriv y - nemytskiiHammersteinDeriv x)) := by
    ext h t
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousMap.sub_apply]
    have hmul_sub :
        continuousMapMulOp (nemytskiiHammersteinDeriv y - nemytskiiHammersteinDeriv x) h =
          continuousMapMulOp (nemytskiiHammersteinDeriv y) h -
            continuousMapMulOp (nemytskiiHammersteinDeriv x) h := by
      ext u; simp [continuousMapMulOp_apply, sub_mul]
    rw [hmul_sub, map_sub, ContinuousMap.sub_apply]
    ring
  rw [hdiff_op]
  have hxy_deriv : ‖nemytskiiHammersteinDeriv y - nemytskiiHammersteinDeriv x‖ ≤
      ((5 / 2 : ℝ) * Real.sqrt 2 + 1) * ‖x - y‖ := by
    have hx_norm : ‖x‖ < 1 / 2 := by simpa [mem_ball, dist_zero_right] using hx
    have hy_norm : ‖y‖ < 1 / 2 := by simpa [mem_ball, dist_zero_right] using hy
    have hC_le : (15 / 4 : ℝ) * Real.sqrt (1 / 2 : ℝ) + 1 ≤ (5 / 2 : ℝ) * Real.sqrt 2 + 1 := by
      rw [sqrt_half_eq_sqrt_two_div_two]
      linarith [Real.sqrt_nonneg 2]
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ ?_
    have hxt : |x t| ≤ 1 / 2 :=
      (by simpa [Real.norm_eq_abs] using x.norm_coe_le_norm t : |x t| ≤ ‖x‖).trans hx_norm.le
    have hyt : |y t| ≤ 1 / 2 :=
      (by simpa [Real.norm_eq_abs] using y.norm_coe_le_norm t : |y t| ≤ ‖y‖).trans hy_norm.le
    have hlip := abs_hammersteinNonlinDeriv_sub_le (by norm_num : (0 : ℝ) ≤ 1 / 2) hyt hxt
    have hxy_pt : |y t - x t| ≤ ‖x - y‖ := by
      rw [abs_sub_comm]
      simpa [Real.norm_eq_abs, ContinuousMap.sub_apply] using (x - y).norm_coe_le_norm t
    calc ‖(nemytskiiHammersteinDeriv y - nemytskiiHammersteinDeriv x) t‖
        = |hammersteinNonlinDeriv (y t) - hammersteinNonlinDeriv (x t)| := Real.norm_eq_abs _
      _ ≤ ((15 / 4 : ℝ) * Real.sqrt (1 / 2 : ℝ) + 1) * |y t - x t| := hlip
      _ ≤ ((5 / 2 : ℝ) * Real.sqrt 2 + 1) * ‖x - y‖ :=
          mul_le_mul hC_le hxy_pt (abs_nonneg _) (by positivity)
  calc ‖greenLinearOp.comp
          (continuousMapMulOp (nemytskiiHammersteinDeriv y - nemytskiiHammersteinDeriv x))‖
      ≤ ‖greenLinearOp‖ *
          ‖continuousMapMulOp (nemytskiiHammersteinDeriv y - nemytskiiHammersteinDeriv x)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1 / 8 : ℝ) * ‖nemytskiiHammersteinDeriv y - nemytskiiHammersteinDeriv x‖ :=
        mul_le_mul norm_greenLinearOp_le (norm_continuousMapMulOp_le _)
          (norm_nonneg _) (by positivity)
    _ ≤ (1 / 8 : ℝ) * (((5 / 2 : ℝ) * Real.sqrt 2 + 1) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hxy_deriv (by positivity)
    _ = hammersteinKappa * ‖x - y‖ := by rw [hammersteinKappa_def]; ring

/-- Monotonicity of `lipEta1` and `lipP` in the equal Lipschitz parameter `ψ`. -/
theorem lipEta1_mono_param {ψ₁ ψ₂ a : ℝ} (hψ₁ : 0 ≤ ψ₁) (hψ₁₂ : ψ₁ ≤ ψ₂) (ha : 0 ≤ a)
    (hden : ψ₂ * a < 1) :
    (0 ≤ lipEta1 ψ₁ ψ₁ a ∧ lipEta1 ψ₁ ψ₁ a ≤ lipEta1 ψ₂ ψ₂ a) ∧
      (0 ≤ lipP ψ₁ ψ₁ a ∧ lipP ψ₁ ψ₁ a ≤ lipP ψ₂ ψ₂ a) := by
  have h1 : 0 < 1 - ψ₂ * a := sub_pos.mpr hden
  have h2 : 1 - ψ₂ * a ≤ 1 - ψ₁ * a := by nlinarith
  have hinv_rev : 1 / (1 - ψ₁ * a) ≤ 1 / (1 - ψ₂ * a) := one_div_le_one_div_of_le h1 h2
  have heta1_nn : 0 ≤ lipEta1 ψ₁ ψ₁ a := by
    rw [lipEta1_def]
    have hda : 0 < 1 - ψ₁ * a := lt_of_lt_of_le h1 h2
    positivity
  have heta1_le : lipEta1 ψ₁ ψ₁ a ≤ lipEta1 ψ₂ ψ₂ a := by
    rw [lipEta1_def, lipEta1_def]
    have hnum : ψ₁ * a / 2 + (1 + ψ₁ / 2 * a) / 2 ≤ ψ₂ * a / 2 + (1 + ψ₂ / 2 * a) / 2 := by
      nlinarith
    have hnum_nn : 0 ≤ ψ₁ * a / 2 + (1 + ψ₁ / 2 * a) / 2 := by positivity
    exact mul_le_mul hinv_rev hnum hnum_nn (by positivity)
  have hp_nn : 0 ≤ lipP ψ₁ ψ₁ a := by rw [lipP_def]; positivity
  have hp_le : lipP ψ₁ ψ₁ a ≤ lipP ψ₂ ψ₂ a := by
    rw [lipP_def, lipP_def]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hψ₁₂ heta1_le heta1_nn (hψ₁.trans hψ₁₂)) ha
  exact ⟨⟨heta1_nn, heta1_le⟩, ⟨hp_nn, hp_le⟩⟩

/-- Monotonicity of `lipEta2` in the equal Lipschitz parameter `ψ`. -/
theorem lipEta2_mono_param {ψ₁ ψ₂ a : ℝ} (hψ₁ : 0 ≤ ψ₁) (hψ₁₂ : ψ₁ ≤ ψ₂) (ha : 0 ≤ a)
    (hden : ψ₂ * a < 1) (hp : lipP ψ₂ ψ₂ a < 1) :
    0 ≤ lipEta2 ψ₁ ψ₁ a ∧ lipEta2 ψ₁ ψ₁ a ≤ lipEta2 ψ₂ ψ₂ a := by
  have hm1 := lipEta1_mono_param hψ₁ hψ₁₂ ha hden
  have hψ₂ : 0 ≤ ψ₂ := hψ₁.trans hψ₁₂
  have hda2 : 0 < 1 - ψ₂ * a := sub_pos.mpr hden
  have hda1 : 0 < 1 - ψ₁ * a := by nlinarith
  have hdp2 : 0 < 1 - lipP ψ₂ ψ₂ a := sub_pos.mpr hp
  have hdp1 : 0 < 1 - lipP ψ₁ ψ₁ a := by linarith [hm1.2.2]
  have hm1_2_nn : 0 ≤ lipEta1 ψ₂ ψ₂ a := hm1.1.1.trans hm1.1.2
  have heta2_nn : 0 ≤ lipEta2 ψ₁ ψ₁ a := by
    rw [lipEta2_def]
    have := hm1.1.1
    have := hdp1.le
    positivity
  have hnum2_le :
      ψ₁ * (1 + lipEta1 ψ₁ ψ₁ a) * (ψ₁ / 2 * a + 1) * a ≤
        ψ₂ * (1 + lipEta1 ψ₂ ψ₂ a) * (ψ₂ / 2 * a + 1) * a := by
    have hA : ψ₁ * (1 + lipEta1 ψ₁ ψ₁ a) ≤ ψ₂ * (1 + lipEta1 ψ₂ ψ₂ a) :=
      mul_le_mul hψ₁₂ (add_le_add_right hm1.1.2 1) (by linarith [hm1.1.1]) hψ₂
    have hB : ψ₁ / 2 * a + 1 ≤ ψ₂ / 2 * a + 1 := by nlinarith
    have hC : ψ₁ * (1 + lipEta1 ψ₁ ψ₁ a) * (ψ₁ / 2 * a + 1) ≤
        ψ₂ * (1 + lipEta1 ψ₂ ψ₂ a) * (ψ₂ / 2 * a + 1) :=
      mul_le_mul hA hB (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right hC ha
  have hdiv_le :
      ψ₁ * (1 + lipEta1 ψ₁ ψ₁ a) * (ψ₁ / 2 * a + 1) * a / (1 - lipP ψ₁ ψ₁ a) ≤
        ψ₂ * (1 + lipEta1 ψ₂ ψ₂ a) * (ψ₂ / 2 * a + 1) * a / (1 - lipP ψ₂ ψ₂ a) :=
    div_le_div₀ (by positivity) hnum2_le hdp2 (by linarith [hm1.2.2])
  have hinv_le : 1 / (1 - ψ₁ * a) ≤ 1 / (1 - ψ₂ * a) :=
    one_div_le_one_div_of_le hda2 (by nlinarith)
  have heta2_le : lipEta2 ψ₁ ψ₁ a ≤ lipEta2 ψ₂ ψ₂ a := by
    rw [lipEta2_def, lipEta2_def]
    have hterm1 : ψ₁ * a / 2 ≤ ψ₂ * a / 2 := by nlinarith
    have hsum_nn : 0 ≤ ψ₁ * a / 2 +
        ψ₁ * (1 + lipEta1 ψ₁ ψ₁ a) * (ψ₁ / 2 * a + 1) * a / (1 - lipP ψ₁ ψ₁ a) := by
      have := hm1.1.1; have := hdp1.le; positivity
    exact mul_le_mul hinv_le (add_le_add hterm1 hdiv_le) hsum_nn (by positivity)
  exact ⟨heta2_nn, heta2_le⟩

private lemma lipStep_mono_aux {ψ₁ ψ₂ a m₁ m₂ : ℝ} (hψ₁ : 0 ≤ ψ₁) (hψ₁₂ : ψ₁ ≤ ψ₂)
    (ha : 0 ≤ a) (hden : ψ₂ * a < 1) (hp : lipP ψ₂ ψ₂ a < 1)
    (hm₁ : 0 ≤ m₁) (hm₁₂ : m₁ ≤ m₂) (hdm₂ : ψ₂ * m₂ * a < 1) :
    let F := fun ψ m ↦
      (ψ * m * a / (2 * (1 - ψ * m * a)) +
        (1 / (1 - ψ * m * a)) * ψ * (lipEta1 ψ ψ a + m) *
          ((1 / (1 - lipP ψ ψ a)) * (1 + ψ / 2 * m * a) * a) +
        (1 / (1 - ψ * a)) * (ψ * (a + lipEta1 ψ ψ a * a) / (1 - lipP ψ ψ a)) *
          (1 + ψ / 2 * m * a)) * m
    0 ≤ F ψ₁ m₁ ∧ F ψ₁ m₁ ≤ F ψ₂ m₂ := by
  intro F
  have hm := lipEta1_mono_param hψ₁ hψ₁₂ ha hden
  have hda2 : 0 < 1 - ψ₂ * a := sub_pos.mpr hden
  have hda1 : 0 < 1 - ψ₁ * a := by nlinarith
  have hdp2 : 0 < 1 - lipP ψ₂ ψ₂ a := sub_pos.mpr hp
  have hdp1 : 0 < 1 - lipP ψ₁ ψ₁ a := by linarith [hm.2.2]
  have hψ₂ : 0 ≤ ψ₂ := hψ₁.trans hψ₁₂
  have hm₂ : 0 ≤ m₂ := hm₁.trans hm₁₂
  have hm1_1_nn : 0 ≤ lipEta1 ψ₁ ψ₁ a := hm.1.1
  have hm1_2_nn : 0 ≤ lipEta1 ψ₂ ψ₂ a := hm.1.1.trans hm.1.2
  have hψma_le : ψ₁ * m₁ * a ≤ ψ₂ * m₂ * a :=
    mul_le_mul_of_nonneg_right (mul_le_mul hψ₁₂ hm₁₂ hm₁ hψ₂) ha
  have hdm2_pos : 0 < 1 - ψ₂ * m₂ * a := sub_pos.mpr hdm₂
  have hdm1_pos : 0 < 1 - ψ₁ * m₁ * a := by linarith
  have ht1 : ψ₁ * m₁ * a / (2 * (1 - ψ₁ * m₁ * a)) ≤
      ψ₂ * m₂ * a / (2 * (1 - ψ₂ * m₂ * a)) :=
    div_le_div₀ (by positivity) hψma_le (by positivity) (by linarith)
  have ht2 :
      (1 / (1 - ψ₁ * m₁ * a)) * ψ₁ * (lipEta1 ψ₁ ψ₁ a + m₁) *
          ((1 / (1 - lipP ψ₁ ψ₁ a)) * (1 + ψ₁ / 2 * m₁ * a) * a) ≤
        (1 / (1 - ψ₂ * m₂ * a)) * ψ₂ * (lipEta1 ψ₂ ψ₂ a + m₂) *
          ((1 / (1 - lipP ψ₂ ψ₂ a)) * (1 + ψ₂ / 2 * m₂ * a) * a) := by
    have hinv1 : 1 / (1 - ψ₁ * m₁ * a) ≤ 1 / (1 - ψ₂ * m₂ * a) :=
      one_div_le_one_div_of_le hdm2_pos (by linarith)
    have hinvp : 1 / (1 - lipP ψ₁ ψ₁ a) ≤ 1 / (1 - lipP ψ₂ ψ₂ a) :=
      one_div_le_one_div_of_le hdp2 (by linarith [hm.2.2])
    have hA : (1 / (1 - ψ₁ * m₁ * a)) * ψ₁ ≤ (1 / (1 - ψ₂ * m₂ * a)) * ψ₂ :=
      mul_le_mul hinv1 hψ₁₂ hψ₁ (by positivity)
    have hB : lipEta1 ψ₁ ψ₁ a + m₁ ≤ lipEta1 ψ₂ ψ₂ a + m₂ := add_le_add hm.1.2 hm₁₂
    have hAB : (1 / (1 - ψ₁ * m₁ * a)) * ψ₁ * (lipEta1 ψ₁ ψ₁ a + m₁) ≤
        (1 / (1 - ψ₂ * m₂ * a)) * ψ₂ * (lipEta1 ψ₂ ψ₂ a + m₂) :=
      mul_le_mul hA hB (by positivity) (by positivity)
    have hC : (1 / (1 - lipP ψ₁ ψ₁ a)) * (1 + ψ₁ / 2 * m₁ * a) * a ≤
        (1 / (1 - lipP ψ₂ ψ₂ a)) * (1 + ψ₂ / 2 * m₂ * a) * a := by
      have hC1 : 1 + ψ₁ / 2 * m₁ * a ≤ 1 + ψ₂ / 2 * m₂ * a := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul hinvp hC1 (by positivity) (by positivity)) ha
    exact mul_le_mul hAB hC (by positivity) (by positivity)
  have ht3 :
      (1 / (1 - ψ₁ * a)) * (ψ₁ * (a + lipEta1 ψ₁ ψ₁ a * a) / (1 - lipP ψ₁ ψ₁ a)) *
          (1 + ψ₁ / 2 * m₁ * a) ≤
        (1 / (1 - ψ₂ * a)) * (ψ₂ * (a + lipEta1 ψ₂ ψ₂ a * a) / (1 - lipP ψ₂ ψ₂ a)) *
          (1 + ψ₂ / 2 * m₂ * a) := by
    have hinv_a : 1 / (1 - ψ₁ * a) ≤ 1 / (1 - ψ₂ * a) :=
      one_div_le_one_div_of_le hda2 (by nlinarith)
    have hnum_a : ψ₁ * (a + lipEta1 ψ₁ ψ₁ a * a) ≤ ψ₂ * (a + lipEta1 ψ₂ ψ₂ a * a) := by
      have hsum : a + lipEta1 ψ₁ ψ₁ a * a ≤ a + lipEta1 ψ₂ ψ₂ a * a :=
        add_le_add_right (mul_le_mul_of_nonneg_right hm.1.2 ha) a
      exact mul_le_mul hψ₁₂ hsum (by positivity) hψ₂
    have hmid : ψ₁ * (a + lipEta1 ψ₁ ψ₁ a * a) / (1 - lipP ψ₁ ψ₁ a) ≤
        ψ₂ * (a + lipEta1 ψ₂ ψ₂ a * a) / (1 - lipP ψ₂ ψ₂ a) :=
      div_le_div₀ (by positivity) hnum_a hdp2 (by linarith [hm.2.2])
    have hL : (1 / (1 - ψ₁ * a)) * (ψ₁ * (a + lipEta1 ψ₁ ψ₁ a * a) / (1 - lipP ψ₁ ψ₁ a)) ≤
        (1 / (1 - ψ₂ * a)) * (ψ₂ * (a + lipEta1 ψ₂ ψ₂ a * a) / (1 - lipP ψ₂ ψ₂ a)) :=
      mul_le_mul hinv_a hmid (by positivity) (by positivity)
    have hR : 1 + ψ₁ / 2 * m₁ * a ≤ 1 + ψ₂ / 2 * m₂ * a := by linarith
    exact mul_le_mul hL hR (by positivity) (by positivity)
  have hbrack1_nn : 0 ≤
      ψ₁ * m₁ * a / (2 * (1 - ψ₁ * m₁ * a)) +
        (1 / (1 - ψ₁ * m₁ * a)) * ψ₁ * (lipEta1 ψ₁ ψ₁ a + m₁) *
          ((1 / (1 - lipP ψ₁ ψ₁ a)) * (1 + ψ₁ / 2 * m₁ * a) * a) +
        (1 / (1 - ψ₁ * a)) * (ψ₁ * (a + lipEta1 ψ₁ ψ₁ a * a) / (1 - lipP ψ₁ ψ₁ a)) *
          (1 + ψ₁ / 2 * m₁ * a) := by
    have h1 := hdm1_pos.le
    have h2 := hdp1.le
    have h3 := hda1.le
    positivity
  have hF1_nn : 0 ≤ F ψ₁ m₁ := mul_nonneg hbrack1_nn hm₁
  have hbrack_le := add_le_add (add_le_add ht1 ht2) ht3
  exact ⟨hF1_nn, mul_le_mul hbrack_le hm₁₂ hm₁ (hbrack1_nn.trans hbrack_le)⟩

/-- Monotonicity of `lipEta3` in the equal Lipschitz parameter `ψ`. -/
theorem lipEta3_mono_param {ψ₁ ψ₂ a : ℝ} (hψ₁ : 0 ≤ ψ₁) (hψ₁₂ : ψ₁ ≤ ψ₂) (ha : 0 ≤ a)
    (hden : ψ₂ * a < 1) (hp : lipP ψ₂ ψ₂ a < 1) (hdm2 : ψ₂ * lipEta2 ψ₂ ψ₂ a * a < 1) :
    0 ≤ lipEta3 ψ₁ ψ₁ a ∧ lipEta3 ψ₁ ψ₁ a ≤ lipEta3 ψ₂ ψ₂ a := by
  have hm2 := lipEta2_mono_param hψ₁ hψ₁₂ ha hden hp
  have hstep := lipStep_mono_aux hψ₁ hψ₁₂ ha hden hp hm2.1 hm2.2 hdm2
  simpa only [← lipEta3_def] using hstep

/-- Monotonicity of `lipEta4` in the equal Lipschitz parameter `ψ`. -/
theorem lipEta4_mono_param {ψ₁ ψ₂ a : ℝ} (hψ₁ : 0 ≤ ψ₁) (hψ₁₂ : ψ₁ ≤ ψ₂) (ha : 0 ≤ a)
    (hden : ψ₂ * a < 1) (hp : lipP ψ₂ ψ₂ a < 1) (hdm2 : ψ₂ * lipEta2 ψ₂ ψ₂ a * a < 1)
    (hdm3 : ψ₂ * lipEta3 ψ₂ ψ₂ a * a < 1) :
    0 ≤ lipEta4 ψ₁ ψ₁ a ∧ lipEta4 ψ₁ ψ₁ a ≤ lipEta4 ψ₂ ψ₂ a := by
  have hm3 := lipEta3_mono_param hψ₁ hψ₁₂ ha hden hp hdm2
  have hstep := lipStep_mono_aux hψ₁ hψ₁₂ ha hden hp hm3.1 hm3.2 hdm3
  simpa only [← lipEta4_def] using hstep

private lemma sqrt_two_bounds : (1.414213 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.414214 := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.414213)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.414214)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Numerical radius bounds for `κ₀ = κ = (1 / 8) * ((5 / 2) * √2 + 1)`:
`ρ₁ ∈ (0.503956, 0.503958)`, `ρ₂ ∈ (0.420950, 0.420952)`,
`ρ₃ ∈ (0.370582, 0.370585)`, and `ρ ∈ (0.354860, 0.354862)`. -/
theorem hammerstein_table6_radii :
    lipRho1 hammersteinKappa hammersteinKappa ∈ Ioo 0.503956 0.503958 ∧
      lipRho2 hammersteinKappa hammersteinKappa ∈ Ioo 0.420950 0.420952 ∧
      lipRho3 hammersteinKappa hammersteinKappa ∈ Ioo 0.370582 0.370585 ∧
      lipRho hammersteinKappa hammersteinKappa ∈ Ioo 0.354860 0.354862 := by
  set kLo : ℝ := (1 / 8 : ℝ) * ((5 / 2 : ℝ) * 1.414213 + 1)
  set kHi : ℝ := (1 / 8 : ℝ) * ((5 / 2 : ℝ) * 1.414214 + 1)
  have hsqrt := sqrt_two_bounds
  have hkLo_pos : 0 < kLo := by norm_num [kLo]
  have hk_lo : kLo ≤ hammersteinKappa := by
    rw [hammersteinKappa_def]; dsimp only [kLo]; linarith
  have hk_hi : hammersteinKappa ≤ kHi := by
    rw [hammersteinKappa_def]; dsimp only [kHi]; linarith
  have hk_pos : 0 < hammersteinKappa := hkLo_pos.trans_le hk_lo
  have hr1 : lipRho1 hammersteinKappa hammersteinKappa ∈ Ioo 0.503956 0.503958 := by
    rw [lipRho1_def]
    constructor
    · calc (0.503956 : ℝ) < 2 / (2 * kHi + 5 * kHi) := by dsimp only [kHi]; norm_num
        _ ≤ 2 / (2 * hammersteinKappa + 5 * hammersteinKappa) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    · calc 2 / (2 * hammersteinKappa + 5 * hammersteinKappa)
          ≤ 2 / (2 * kLo + 5 * kLo) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
        _ < 0.503958 := by dsimp only [kLo]; norm_num
  have hr2 : lipRho2 hammersteinKappa hammersteinKappa ∈ Ioo 0.420950 0.420952 := by
    constructor
    · refine lipRho2_gt_of_lt_one hk_pos le_rfl (by norm_num) (by linarith [hr1.1]) ?_
      have hmono := (lipEta2_mono_param (a := (0.420950 : ℝ)) hk_pos.le hk_hi (by norm_num)
        (by dsimp only [kHi]; norm_num)
        (by rw [lipP_def, lipEta1_def]; dsimp only [kHi]; norm_num)).2
      have hhi : lipEta2 kHi kHi 0.420950 < 1 := by
        rw [lipEta2_def, lipP_def, lipEta1_def]; dsimp only [kHi]; norm_num
      linarith
    · refine lipRho2_lt_of_one_lt hk_pos le_rfl (by norm_num) (by linarith [hr1.1]) ?_
      have hden_hi : kHi * (0.420952 : ℝ) < 1 := by dsimp only [kHi]; norm_num
      have hden_κ : hammersteinKappa * (0.420952 : ℝ) < 1 :=
        (mul_le_mul_of_nonneg_right hk_hi (by norm_num)).trans_lt hden_hi
      have hp_hi : lipP kHi kHi 0.420952 < 1 := by
        rw [lipP_def, lipEta1_def]; dsimp only [kHi]; norm_num
      have hp_κ : lipP hammersteinKappa hammersteinKappa 0.420952 < 1 :=
        (lipEta1_mono_param (a := (0.420952 : ℝ)) hk_pos.le hk_hi (by norm_num)
          hden_hi).2.2.trans_lt hp_hi
      have hmono := (lipEta2_mono_param (a := (0.420952 : ℝ)) hkLo_pos.le hk_lo (by norm_num)
        hden_κ hp_κ).2
      have hlo : 1 < lipEta2 kLo kLo 0.420952 := by
        rw [lipEta2_def, lipP_def, lipEta1_def]; dsimp only [kLo]; norm_num
      linarith
  have hr3 : lipRho3 hammersteinKappa hammersteinKappa ∈ Ioo 0.370582 0.370585 := by
    constructor
    · refine lipRho3_gt_of_lt_one hk_pos le_rfl (by norm_num) (by linarith [hr2.1]) ?_
      have hmono := (lipEta3_mono_param (a := (0.370582 : ℝ)) hk_pos.le hk_hi (by norm_num)
        (by dsimp only [kHi]; norm_num)
        (by rw [lipP_def, lipEta1_def]; dsimp only [kHi]; norm_num)
        (by rw [lipEta2_def, lipP_def, lipEta1_def]; dsimp only [kHi]; norm_num)).2
      have hhi : lipEta3 kHi kHi 0.370582 < 1 := by
        rw [lipEta3_def, lipEta2_def, lipP_def, lipEta1_def]; dsimp only [kHi]; norm_num
      linarith
    · refine lipRho3_lt_of_one_lt hk_pos le_rfl (by norm_num) (by linarith [hr2.1]) ?_
      have hden_hi : kHi * (0.370585 : ℝ) < 1 := by dsimp only [kHi]; norm_num
      have hden_κ : hammersteinKappa * (0.370585 : ℝ) < 1 :=
        (mul_le_mul_of_nonneg_right hk_hi (by norm_num)).trans_lt hden_hi
      have hp_hi : lipP kHi kHi 0.370585 < 1 := by
        rw [lipP_def, lipEta1_def]; dsimp only [kHi]; norm_num
      have hp_κ := (lipEta1_mono_param (a := (0.370585 : ℝ)) hk_pos.le hk_hi (by norm_num)
        hden_hi).2.2.trans_lt hp_hi
      have hm2_hi : kHi * lipEta2 kHi kHi 0.370585 * 0.370585 < 1 := by
        rw [lipEta2_def, lipP_def, lipEta1_def]; dsimp only [kHi]; norm_num
      have hm2_κ : hammersteinKappa * lipEta2 hammersteinKappa hammersteinKappa 0.370585 *
          0.370585 < 1 := by
        have hm := lipEta2_mono_param (a := (0.370585 : ℝ)) hk_pos.le hk_hi (by norm_num)
          hden_hi hp_hi
        have h1 : hammersteinKappa * lipEta2 hammersteinKappa hammersteinKappa 0.370585 ≤
            kHi * lipEta2 kHi kHi 0.370585 :=
          mul_le_mul hk_hi hm.2 hm.1 (by linarith)
        nlinarith
      have hmono := (lipEta3_mono_param (a := (0.370585 : ℝ)) hkLo_pos.le hk_lo (by norm_num)
        hden_κ hp_κ hm2_κ).2
      have hlo : 1 < lipEta3 kLo kLo 0.370585 := by
        rw [lipEta3_def, lipEta2_def, lipP_def, lipEta1_def]; dsimp only [kLo]; norm_num
      linarith
  have hr4 : lipRho hammersteinKappa hammersteinKappa ∈ Ioo 0.354860 0.354862 := by
    rw [lipRho_eq_rho4 hk_pos le_rfl]
    constructor
    · refine lipRho4_gt_of_lt_one hk_pos le_rfl (by norm_num) (by linarith [hr3.1]) ?_
      have hmono := (lipEta4_mono_param (a := (0.354860 : ℝ)) hk_pos.le hk_hi (by norm_num)
        (by dsimp only [kHi]; norm_num)
        (by rw [lipP_def, lipEta1_def]; dsimp only [kHi]; norm_num)
        (by rw [lipEta2_def, lipP_def, lipEta1_def]; dsimp only [kHi]; norm_num)
        (by rw [lipEta3_def, lipEta2_def, lipP_def, lipEta1_def]; dsimp only [kHi]; norm_num)).2
      have hhi : lipEta4 kHi kHi 0.354860 < 1 := by
        rw [lipEta4_def, lipEta3_def, lipEta2_def, lipP_def, lipEta1_def]
        dsimp only [kHi]; norm_num
      linarith
    · refine lipRho4_lt_of_one_lt hk_pos le_rfl (by norm_num) (by linarith [hr3.1]) ?_
      have hden_hi : kHi * (0.354862 : ℝ) < 1 := by dsimp only [kHi]; norm_num
      have hden_κ : hammersteinKappa * (0.354862 : ℝ) < 1 :=
        (mul_le_mul_of_nonneg_right hk_hi (by norm_num)).trans_lt hden_hi
      have hp_hi : lipP kHi kHi 0.354862 < 1 := by
        rw [lipP_def, lipEta1_def]; dsimp only [kHi]; norm_num
      have hp_κ := (lipEta1_mono_param (a := (0.354862 : ℝ)) hk_pos.le hk_hi (by norm_num)
        hden_hi).2.2.trans_lt hp_hi
      have hm2_hi : kHi * lipEta2 kHi kHi 0.354862 * 0.354862 < 1 := by
        rw [lipEta2_def, lipP_def, lipEta1_def]; dsimp only [kHi]; norm_num
      have hm2_κ : hammersteinKappa * lipEta2 hammersteinKappa hammersteinKappa 0.354862 *
          0.354862 < 1 := by
        have hm := lipEta2_mono_param (a := (0.354862 : ℝ)) hk_pos.le hk_hi (by norm_num)
          hden_hi hp_hi
        have h1 : hammersteinKappa * lipEta2 hammersteinKappa hammersteinKappa 0.354862 ≤
            kHi * lipEta2 kHi kHi 0.354862 :=
          mul_le_mul hk_hi hm.2 hm.1 (by linarith)
        nlinarith
      have hm3_hi : kHi * lipEta3 kHi kHi 0.354862 * 0.354862 < 1 := by
        rw [lipEta3_def, lipEta2_def, lipP_def, lipEta1_def]; dsimp only [kHi]; norm_num
      have hm3_κ : hammersteinKappa * lipEta3 hammersteinKappa hammersteinKappa 0.354862 *
          0.354862 < 1 := by
        have hm := lipEta3_mono_param (a := (0.354862 : ℝ)) hk_pos.le hk_hi (by norm_num)
          hden_hi hp_hi hm2_hi
        have h1 : hammersteinKappa * lipEta3 hammersteinKappa hammersteinKappa 0.354862 ≤
            kHi * lipEta3 kHi kHi 0.354862 :=
          mul_le_mul hk_hi hm.2 hm.1 (by linarith)
        nlinarith
      have hmono := (lipEta4_mono_param (a := (0.354862 : ℝ)) hkLo_pos.le hk_lo (by norm_num)
        hden_κ hp_κ hm2_κ hm3_κ).2
      have hlo : 1 < lipEta4 kLo kLo 0.354862 := by
        rw [lipEta4_def, lipEta3_def, lipEta2_def, lipP_def, lipEta1_def]
        dsimp only [kLo]; norm_num
      linarith
  exact ⟨hr1, hr2, hr3, hr4⟩

/-- Local convergence of the Xiao--Yin method for the Hammerstein integral operator
`hammersteinOp` on `D = ball 0 (1 / 2) ⊂ C(unitInterval, ℝ)` with `κ₀ = κ = hammersteinKappa`. -/
theorem hammerstein_lip_local_convergence {x₀ : C(unitInterval, ℝ)}
    (hx₀ : x₀ ∈ ball (0 : C(unitInterval, ℝ)) (lipRho hammersteinKappa hammersteinKappa) \
      {(0 : C(unitInterval, ℝ))}) :
    let x := seventhOrderSeq hammersteinOp x₀
    (∀ n : ℕ, IsSeventhOrderStepWellDefined hammersteinOp (x n) ∧
      x n ∈ ball (0 : C(unitInterval, ℝ)) (lipRho hammersteinKappa hammersteinKappa) ∧
      ‖x (n + 1) - 0‖ ≤
        lipEta4 hammersteinKappa hammersteinKappa ‖x n - 0‖ * ‖x n - 0‖) ∧
      Tendsto x atTop (𝓝 (0 : C(unitInterval, ℝ))) := by
  let D : Set (C(unitInterval, ℝ)) := ball (0 : C(unitInterval, ℝ)) (1 / 2)
  have hD_open : IsOpen D := isOpen_ball
  have hD_conv : Convex ℝ D := convex_ball _ _
  have hDiff : DifferentiableOn ℝ hammersteinOp D :=
    fun z _ ↦ (hasFDerivAt_hammersteinOp z).differentiableAt.differentiableWithinAt
  have hx_star : (0 : C(unitInterval, ℝ)) ∈ D := mem_ball_self (by norm_num)
  let A : C(unitInterval, ℝ) ≃L[ℝ] C(unitInterval, ℝ) :=
    ContinuousLinearEquiv.refl ℝ C(unitInterval, ℝ)
  have hA : fderiv ℝ hammersteinOp 0 = (A : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ)) :=
    fderiv_hammersteinOp_zero
  have hLip : ∀ x ∈ D, ∀ y ∈ D,
      ‖(A.symm : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ)).comp
          (fderiv ℝ hammersteinOp x - fderiv ℝ hammersteinOp y)‖ ≤
        hammersteinKappa * ‖x - y‖ := by
    intro x hx y hy
    simpa [A] using hammerstein_lip_on_half_ball x hx y hy
  have hLip0 : ∀ x ∈ D,
      ‖(A.symm : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ)).comp
          (fderiv ℝ hammersteinOp x - fderiv ℝ hammersteinOp 0)‖ ≤
        hammersteinKappa * ‖x - 0‖ :=
    fun x hx ↦ hLip x hx 0 hx_star
  have hκ_pos : 0 < hammersteinKappa := by
    rw [hammersteinKappa_def]
    have := Real.sqrt_nonneg 2
    positivity
  have hBall : ball (0 : C(unitInterval, ℝ)) (lipRho hammersteinKappa hammersteinKappa) ⊆ D := by
    have hrho_lt : lipRho hammersteinKappa hammersteinKappa < 1 / 2 :=
      hammerstein_table6_radii.2.2.2.2.trans (by norm_num)
    intro z hz
    rw [mem_ball] at hz ⊢
    exact hz.trans hrho_lt
  have hmain := lip_local_convergence hD_open hD_conv hDiff hx_star hammersteinOp_zero hA
    hκ_pos le_rfl hLip0 hLip hBall hx₀
  refine ⟨fun n ↦ ?_, hmain.2.1⟩
  rcases hmain.1 n with ⟨hw, hxn, _, _, _, _, _, _, _, _, _, hnext, _⟩
  exact ⟨hw, hxn, hnext⟩

end Papers.arxiv_2112_04080.SeventhOrderConvergence
