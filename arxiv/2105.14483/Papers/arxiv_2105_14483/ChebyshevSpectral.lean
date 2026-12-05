module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Lopez, Sabrina Francesca
   Pellegrino, "Computation of Eigenvalues for Nonlocal Models by Spectral Methods",
   arXiv:2105.14483v2, https://arxiv.org/abs/2105.14483. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevLobatto
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Polynomial

/-!
# Chebyshev Spectral Discretization and Time-Dependent Peridynamic Dynamics

Formalization of Subsection 3.3 and Section 4 (including Subsection 4.1) of Luciano Lopez and
Sabrina Francesca Pellegrino, *Computation of Eigenvalues for Nonlocal Models by Spectral Methods*
(`arXiv:2105.14483v2`), under standard Lean axioms.

## Main declarations & source correspondence
* **Subsection 3.3** (`\label{sec:Chebyshev}`, `\eqref{eq:variat-cheby}`, `\eqref{eq:FtransfCheb}`,
  `\eqref{gammahx}`): `shiftedChebyshevPoly`, `shiftedChebyshevTrig`, `shiftedChebyshevWeight`,
  `chebyshevNormFactor`, `chebyshevMassMatrix`, `chebyshevExactStiffnessMatrix`,
  `chebyshevPaperStiffnessMatrix`, `chebyshevPeriodicStiffnessMatrix`.
* **Section 4 & Subsection 4.1** (`\label{sec:numerics}`, `\eqref{eq:noperiod}`,
  `\eqref{eq:perid}`–`\eqref{eq:a-b-coeff}`): `benchmarkGaussianMicromodulus`, `uniformMesh`,
  `gaussChebyshevLobattoNode`, `relativeEigenvalueErrorSq`, `IsAntiperiodicBVPSolution`,
  `modalTimeFactor`, `peridynamicFiniteModalSol`, `peridynamicModalSeries`, `paperModalSeries`,
  `peridynamicEnergy`, and `intendedDomain_nonvacuity_witness`.

## Formalization notes
* Section 3.3 indexes `(a_{hk})` as `(k, h)` for `A *ᵥ ŵ = λ M *ᵥ ŵ` (`A` non-symmetric) and
  factors out `(π^2/2) β c_h δ_{h,k}` (`chebyshevExactStiffnessMatrix_ne_paper_at_zero_zero`).
* Subsection 4.1 sets `ρ = 1` and divides `b_k` by `√λ_k`; `modalTimeFactor` handles `ρ > 0` and
  secular `λ_k = 0` (`peridynamicModalSeries_eq_paperModalSeries`).
-/

@[expose] public section

namespace Papers.arxiv_2105_14483

open MeasureTheory Set
open scoped InnerProductSpace Matrix

/-! ### Section 1: Shifted Chebyshev Polynomials, Weight, and Orthogonality on `[0, 2π]` -/

/-- Canonical Chebyshev spatial domain `[0, 2π]`. -/
noncomputable def chebyshevDomain : Set ℝ := Set.Icc 0 (2 * Real.pi)
theorem chebyshevDomain_def : chebyshevDomain = Set.Icc (0 : ℝ) (2 * Real.pi) := rfl
/-- Shifted Chebyshev polynomial of degree `k` on `[0, 2π]`, `T_k((x - π) / π)`. -/
noncomputable def shiftedChebyshevPoly (k : ℕ) (x : ℝ) : ℝ :=
  (Polynomial.Chebyshev.T ℝ k).eval ((x - Real.pi) / Real.pi)
theorem shiftedChebyshevPoly_def (k : ℕ) (x : ℝ) :
    shiftedChebyshevPoly k x = (Polynomial.Chebyshev.T ℝ k).eval ((x - Real.pi) / Real.pi) := rfl
/-- Trigonometric form `cos(k arccos((x - π) / π))` on `[0, 2π]`. -/
noncomputable def shiftedChebyshevTrig (k : ℕ) (x : ℝ) : ℝ :=
  Real.cos ((k : ℝ) * Real.arccos ((x - Real.pi) / Real.pi))
theorem shiftedChebyshevTrig_def (k : ℕ) (x : ℝ) :
    shiftedChebyshevTrig k x = Real.cos ((k : ℝ) * Real.arccos ((x - Real.pi) / Real.pi)) := rfl
@[simp, grind =] theorem shiftedChebyshevPoly_zero (x : ℝ) : shiftedChebyshevPoly 0 x = 1 := by
  simp [shiftedChebyshevPoly_def]
@[simp, grind =] theorem shiftedChebyshevPoly_one (x : ℝ) :
    shiftedChebyshevPoly 1 x = (x - Real.pi) / Real.pi := by simp [shiftedChebyshevPoly_def]
theorem shiftedChebyshevPoly_two (x : ℝ) :
    shiftedChebyshevPoly 2 x = 2 * ((x - Real.pi) / Real.pi) ^ 2 - 1 := by
  simp [shiftedChebyshevPoly_def, Polynomial.Chebyshev.T_two]
@[fun_prop] theorem continuous_shiftedChebyshevPoly (k : ℕ) : Continuous (shiftedChebyshevPoly k) :=
  (Polynomial.Chebyshev.T ℝ k).continuous.comp ((continuous_id.sub continuous_const).div_const _)
theorem contDiff_shiftedChebyshevPoly (k : ℕ) : ContDiff ℝ ⊤ (shiftedChebyshevPoly k) := by
  unfold shiftedChebyshevPoly
  have hlin : ContDiff ℝ ⊤ (fun x : ℝ ↦ (x - Real.pi) / Real.pi) := by
    simp_rw [div_eq_mul_inv]; exact (contDiff_id.sub contDiff_const).mul contDiff_const
  convert ((Polynomial.Chebyshev.T ℝ k).contDiff_aeval ⊤).comp hlin using 1
  ext x; exact (congr_fun (Polynomial.coe_aeval_eq_eval ((x - Real.pi) / Real.pi)).symm _)
private lemma affine_mem_Icc_neg_one_one {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    (x - Real.pi) / Real.pi ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨(le_div_iff₀ Real.pi_pos).mpr (by linarith [hx.1]),
   (div_le_iff₀ Real.pi_pos).mpr (by linarith [hx.2])⟩
theorem shiftedChebyshevPoly_eq_shiftedChebyshevTrig (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    shiftedChebyshevPoly k x = shiftedChebyshevTrig k x := by
  have hy := affine_mem_Icc_neg_one_one hx; rw [shiftedChebyshevPoly_def, shiftedChebyshevTrig_def]
  nth_rw 1 [← Real.cos_arccos hy.1 hy.2]; rw [Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]
theorem abs_shiftedChebyshevPoly_le_one (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) : |shiftedChebyshevPoly k x| ≤ 1 := by
  rw [shiftedChebyshevPoly_eq_shiftedChebyshevTrig k hx, shiftedChebyshevTrig_def]
  exact Real.abs_cos_le_one _
@[simp, grind =] theorem shiftedChebyshevPoly_zero_point (k : ℕ) :
    shiftedChebyshevPoly k 0 = (-1 : ℝ) ^ k := by
  rw [shiftedChebyshevPoly_def, zero_sub, neg_div, div_self Real.pi_ne_zero,
    Polynomial.Chebyshev.T_eval_neg_one, Int.cast_negOnePow_natCast]
@[simp, grind =] theorem shiftedChebyshevPoly_two_pi (k : ℕ) :
    shiftedChebyshevPoly k (2 * Real.pi) = 1 := by
  rw [shiftedChebyshevPoly_def, show (2 * Real.pi - Real.pi) / Real.pi = 1 by
    field_simp [Real.pi_ne_zero]; ring, Polynomial.Chebyshev.T_eval_one]
theorem shiftedChebyshevPoly_periodic_iff_even (k : ℕ) :
    shiftedChebyshevPoly k 0 = shiftedChebyshevPoly k (2 * Real.pi) ↔ Even k := by
  rw [shiftedChebyshevPoly_zero_point, shiftedChebyshevPoly_two_pi]
  exact neg_one_pow_eq_one_iff_even (by norm_num)
/-- Shifted Chebyshev weight `ω(x) = (1 - ((x - π) / π)^2)^{-1/2}` on `(0, 2π)`. -/
noncomputable def shiftedChebyshevWeight (x : ℝ) : ℝ :=
  (Real.sqrt (1 - ((x - Real.pi) / Real.pi) ^ 2))⁻¹
theorem shiftedChebyshevWeight_def (x : ℝ) :
    shiftedChebyshevWeight x = (Real.sqrt (1 - ((x - Real.pi) / Real.pi) ^ 2))⁻¹ := rfl
theorem shiftedChebyshevWeight_nonneg (x : ℝ) : 0 ≤ shiftedChebyshevWeight x := by
  rw [shiftedChebyshevWeight_def]; positivity
theorem shiftedChebyshevWeight_pos {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)) :
    0 < shiftedChebyshevWeight x := by
  rw [shiftedChebyshevWeight_def]
  have hy1 : -1 < (x - Real.pi) / Real.pi := (lt_div_iff₀ Real.pi_pos).mpr (by linarith [hx.1])
  have hy2 : (x - Real.pi) / Real.pi < 1 := (div_lt_iff₀ Real.pi_pos).mpr (by linarith [hx.2])
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by nlinarith))
/-- Chebyshev normalization factor `c_0 = 2`, `c_h = 1` for `h ≥ 1`. -/
def chebyshevNormFactor (h : ℕ) : ℝ := if h = 0 then 2 else 1
theorem chebyshevNormFactor_def (h : ℕ) : chebyshevNormFactor h = if h = 0 then 2 else 1 := rfl
@[simp, grind =] theorem chebyshevNormFactor_zero : chebyshevNormFactor 0 = 2 := rfl
@[simp] theorem chebyshevNormFactor_of_ne_zero {h : ℕ} (hh : h ≠ 0) :
    chebyshevNormFactor h = 1 := ite_eq_right_iff.mpr fun heq ↦ absurd heq hh
theorem chebyshevNormFactor_pos (h : ℕ) : 0 < chebyshevNormFactor h := by
  by_cases hh : h = 0 <;> simp [chebyshevNormFactor_def, hh]
private lemma shiftedChebyshevWeight_comp_affine (y : ℝ) :
    shiftedChebyshevWeight (Real.pi * y + Real.pi) = (Real.sqrt (1 - y ^ 2))⁻¹ := by
  rw [shiftedChebyshevWeight_def]; congr 2; field_simp [Real.pi_ne_zero]; ring
private lemma intervalIntegral_comp_pi_affine (g : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), g x =
      Real.pi * ∫ u in (-1 : ℝ)..1, g (Real.pi * u + Real.pi) := by
  have hcov := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
    g Real.pi_ne_zero Real.pi
  rw [show Real.pi * (-1 : ℝ) + Real.pi = 0 by ring,
    show Real.pi * (1 : ℝ) + Real.pi = 2 * Real.pi by ring, smul_eq_mul] at hcov
  have hm := congr_arg (fun z : ℝ ↦ Real.pi * z) hcov
  rw [← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul] at hm; exact hm.symm
theorem intervalIntegrable_shiftedChebyshevWeight :
    IntervalIntegrable shiftedChebyshevWeight volume 0 (2 * Real.pi) := by
  have h2 : IntervalIntegrable (fun y : ℝ ↦ (Real.sqrt (1 - y ^ 2))⁻¹) volume (-1) 1 :=
    Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv.congr_ae
      (Filter.Eventually.of_forall fun y ↦ Real.sqrt_inv (1 - y ^ 2))
  have h5 := (h2.comp_mul_right (c := Real.pi⁻¹)).comp_sub_right Real.pi
  rw [show (-1 : ℝ) / Real.pi⁻¹ + Real.pi = 0 by field_simp [Real.pi_ne_zero]; ring,
    show (1 : ℝ) / Real.pi⁻¹ + Real.pi = 2 * Real.pi by field_simp [Real.pi_ne_zero]; ring] at h5
  exact h5.congr_ae (Filter.Eventually.of_forall fun x ↦ by
    rw [shiftedChebyshevWeight_def]; simp only [div_eq_mul_inv])
theorem integrableOn_shiftedChebyshevWeight :
    IntegrableOn shiftedChebyshevWeight (Set.Icc (0 : ℝ) (2 * Real.pi)) := by
  have hi := intervalIntegrable_shiftedChebyshevWeight
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hi
  rwa [integrableOn_Icc_iff_integrableOn_Ioc]
theorem intervalIntegrable_mul_shiftedChebyshevWeight_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) (2 * Real.pi))) :
    IntervalIntegrable (fun x ↦ f x * shiftedChebyshevWeight x) volume 0 (2 * Real.pi) := by
  have hf' : ContinuousOn f (Set.uIcc 0 (2 * Real.pi)) := by
    rwa [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  simpa only [mul_comm] using intervalIntegrable_shiftedChebyshevWeight.continuousOn_mul hf'
theorem intervalIntegrable_shiftedChebyshevPoly_mul_weight (h k : ℕ) :
    IntervalIntegrable (fun x ↦ shiftedChebyshevPoly h x * shiftedChebyshevPoly k x *
      shiftedChebyshevWeight x) volume 0 (2 * Real.pi) :=
  intervalIntegrable_mul_shiftedChebyshevWeight_of_continuousOn
    ((continuous_shiftedChebyshevPoly h).mul (continuous_shiftedChebyshevPoly k)).continuousOn
theorem integral_shiftedChebyshevPoly_mul_weight (h k : ℕ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), shiftedChebyshevPoly h x * shiftedChebyshevPoly k x *
      shiftedChebyshevWeight x =
        if h = k then (Real.pi ^ 2 / 2) * chebyshevNormFactor h else 0 := by
  rw [intervalIntegral_comp_pi_affine]
  have h_measT : ∫ y in (-1 : ℝ)..1, shiftedChebyshevPoly h (Real.pi * y + Real.pi) *
        shiftedChebyshevPoly k (Real.pi * y + Real.pi) *
        shiftedChebyshevWeight (Real.pi * y + Real.pi) =
      ∫ y, (Polynomial.Chebyshev.T ℝ h).eval y * (Polynomial.Chebyshev.T ℝ k).eval y
        ∂Polynomial.Chebyshev.measureT := by
    rw [Polynomial.Chebyshev.integral_measureT]; refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp only [shiftedChebyshevPoly_def, shiftedChebyshevWeight_comp_affine]
    rw [show (Real.pi * y + Real.pi - Real.pi) / Real.pi = y by
      field_simp [Real.pi_ne_zero]; ring, Real.sqrt_inv]
  rw [h_measT]; by_cases hhk : h = k
  · subst hhk; simp only [↓reduceIte]; by_cases hh0 : h = 0
    · subst hh0; rw [Nat.cast_zero,
        Polynomial.Chebyshev.integral_eval_T_real_mul_self_measureT_zero, chebyshevNormFactor_zero]
      ring
    · rw [Polynomial.Chebyshev.integral_T_real_mul_self_measureT_of_ne_zero hh0,
        chebyshevNormFactor_of_ne_zero hh0]; ring
  · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hhk),
      Polynomial.Chebyshev.integral_eval_T_real_mul_eval_T_real_measureT_of_ne hhk, mul_zero]
theorem integral_shiftedChebyshevTrig_mul_weight (h k : ℕ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), shiftedChebyshevTrig h x * shiftedChebyshevTrig k x *
      shiftedChebyshevWeight x = if h = k then (Real.pi ^ 2 / 2) * chebyshevNormFactor h else 0 :=
  (intervalIntegral.integral_congr fun x hx ↦ by
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hx
    rw [shiftedChebyshevPoly_eq_shiftedChebyshevTrig h hx,
      shiftedChebyshevPoly_eq_shiftedChebyshevTrig k hx]).trans
    (integral_shiftedChebyshevPoly_mul_weight h k)
theorem integral_even_shiftedChebyshevPoly_mul_weight (m n : ℕ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), shiftedChebyshevPoly (2 * m) x *
        shiftedChebyshevPoly (2 * n) x * shiftedChebyshevWeight x =
      if m = n then (Real.pi ^ 2 / 2) * chebyshevNormFactor (2 * m) else 0 := by
  rw [integral_shiftedChebyshevPoly_mul_weight]
  by_cases hmn : m = n <;> simp [hmn, show m ≠ n → 2 * m ≠ 2 * n from fun h ↦ by omega]
theorem linearIndependent_fin_shiftedChebyshevPoly_on_Icc (N : ℕ) :
    LinearIndependent ℝ (fun k : Fin (N + 1) ↦
      fun x : Set.Icc (0 : ℝ) (2 * Real.pi) ↦ shiftedChebyshevPoly k.1 x) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have hzero : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ∑ k : Fin (N + 1), c k * shiftedChebyshevPoly k.1 x = 0 := fun x hx ↦ by
    simpa [Finset.sum_apply, smul_eq_mul] using congr_fun hc ⟨x, hx⟩
  have hint_zero : ∫ x in (0 : ℝ)..(2 * Real.pi), (∑ k : Fin (N + 1), c k *
      shiftedChebyshevPoly k.1 x) * shiftedChebyshevPoly j.1 x * shiftedChebyshevWeight x = 0 :=
    (intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hx
      rw [hzero x hx, zero_mul, zero_mul]).trans intervalIntegral.integral_zero
  rw [show (fun x : ℝ ↦ (∑ k : Fin (N + 1), c k * shiftedChebyshevPoly k.1 x) *
      shiftedChebyshevPoly j.1 x * shiftedChebyshevWeight x) = fun x : ℝ ↦ ∑ k : Fin (N + 1),
      c k * (shiftedChebyshevPoly k.1 x * shiftedChebyshevPoly j.1 x * shiftedChebyshevWeight x)
      from funext fun x ↦ by
        rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    intervalIntegral.integral_finsetSum (fun k _ ↦
      (intervalIntegrable_shiftedChebyshevPoly_mul_weight k.1 j.1).const_mul (c k))] at hint_zero
  simp_rw [intervalIntegral.integral_const_mul,
    integral_shiftedChebyshevPoly_mul_weight] at hint_zero
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Fin.val_ne_of_ne hkj])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)] at hint_zero; simp only [↓reduceIte] at hint_zero
  exact (mul_eq_zero.mp hint_zero).resolve_right
    (mul_pos (div_pos (pow_pos Real.pi_pos 2) two_pos) (chebyshevNormFactor_pos j.1)).ne'
theorem linearIndependent_shiftedChebyshevPoly_on_Icc :
    LinearIndependent ℝ (fun k : ℕ ↦
      fun x : Set.Icc (0 : ℝ) (2 * Real.pi) ↦ shiftedChebyshevPoly k x) := by
  rw [linearIndependent_iff']; intro s c hc k hk
  rcases s.eq_empty_or_nonempty with rfl | hs; · simp at hk
  let N : ℕ := s.sup id; have h_le : ∀ i ∈ s, i ≤ N := fun i hi ↦ Finset.le_sup (f := id) hi
  let cFin : Fin (N + 1) → ℝ := fun j ↦ if j.1 ∈ s then c j.1 else 0
  have hsum : ∑ j : Fin (N + 1), cFin j •
      (fun x : Set.Icc (0 : ℝ) (2 * Real.pi) ↦ shiftedChebyshevPoly j.1 x) = 0 := by
    ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hbij : ∑ j : Fin (N + 1), cFin j * shiftedChebyshevPoly j.1 x.1 =
        ∑ i ∈ s, c i * shiftedChebyshevPoly i x.1 := by
      simp_rw [cFin, ite_mul, zero_mul]
      rw [← Finset.sum_filter (p := fun j : Fin (N + 1) ↦ j.1 ∈ s)]
      exact Finset.sum_bij (fun j _ ↦ j.1) (fun j hj ↦ (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun i hi ↦ ⟨⟨i, Nat.lt_succ_of_le (h_le i hi)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩) (fun _ _ ↦ rfl)
    rw [hbij]; simpa [Finset.sum_apply, smul_eq_mul] using congr_fun hc x
  simpa [cFin, hk] using Fintype.linearIndependent_iff.mp
    (linearIndependent_fin_shiftedChebyshevPoly_on_Icc N) cFin hsum
    ⟨k, Nat.lt_succ_of_le (h_le k hk)⟩
theorem linearIndependent_even_shiftedChebyshevPoly_on_Icc :
    LinearIndependent ℝ (fun m : ℕ ↦
      fun x : Set.Icc (0 : ℝ) (2 * Real.pi) ↦ shiftedChebyshevPoly (2 * m) x) :=
  linearIndependent_shiftedChebyshevPoly_on_Icc.comp (fun m ↦ 2 * m) fun _ _ h ↦ by
    dsimp only at h; omega

/-! ### Section 2: Peridynamic Operator & Chebyshev Weighted Petrov–Galerkin Matrices -/

/-- Nonlocal peridynamic operator `∫_{Ω ∩ B_δ(x)} C(x - x') (w(x') - w(x)) dx'`. -/
noncomputable def nonlocalPeridynamicOp (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ x' in Ω ∩ Metric.closedBall x δ, C (x - x') * (w x' - w x)
theorem nonlocalPeridynamicOp_def (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (w : ℝ → ℝ) (x : ℝ) :
    nonlocalPeridynamicOp Ω δ C w x =
      ∫ x' in Ω ∩ Metric.closedBall x δ, C (x - x') * (w x' - w x) := rfl
theorem nonlocalPeridynamicOp_eq_sub_left {Ω : Set ℝ} {δ : ℝ} {C : ℝ → ℝ}
    (hC : ∀ y : ℝ, C (-y) = C y) (w : ℝ → ℝ) (x : ℝ) :
    nonlocalPeridynamicOp Ω δ C w x =
      ∫ x' in Ω ∩ Metric.closedBall x δ, C (x' - x) * (w x' - w x) := by
  rw [nonlocalPeridynamicOp_def]; congr 1; ext x'; rw [show x - x' = -(x' - x) by ring, hC]
@[simp] theorem nonlocalPeridynamicOp_const (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (c x : ℝ) :
    nonlocalPeridynamicOp Ω δ C (fun _ ↦ c) x = 0 := by simp [nonlocalPeridynamicOp_def]
theorem nonlocalPeridynamicOp_smul (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (a : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    nonlocalPeridynamicOp Ω δ C (fun y ↦ a * w y) x = a * nonlocalPeridynamicOp Ω δ C w x := by
  rw [nonlocalPeridynamicOp_def, nonlocalPeridynamicOp_def, ← integral_const_mul]
  congr 1; ext x'; ring
theorem nonlocalPeridynamicOp_add {Ω : Set ℝ} {δ : ℝ} {C : ℝ → ℝ} {w₁ w₂ : ℝ → ℝ} {x : ℝ}
    (h₁ : IntegrableOn (fun x' ↦ C (x - x') * (w₁ x' - w₁ x)) (Ω ∩ Metric.closedBall x δ))
    (h₂ : IntegrableOn (fun x' ↦ C (x - x') * (w₂ x' - w₂ x)) (Ω ∩ Metric.closedBall x δ)) :
    nonlocalPeridynamicOp Ω δ C (fun y ↦ w₁ y + w₂ y) x =
      nonlocalPeridynamicOp Ω δ C w₁ x + nonlocalPeridynamicOp Ω δ C w₂ x := by
  rw [nonlocalPeridynamicOp_def, nonlocalPeridynamicOp_def, nonlocalPeridynamicOp_def,
    ← integral_add h₁ h₂]; congr 1; ext x'; ring
theorem nonlocalPeridynamicOp_finsetSum {ι : Type*} (s : Finset ι) {Ω : Set ℝ} {δ : ℝ}
    {C : ℝ → ℝ} {c : ι → ℝ} {w : ι → ℝ → ℝ} {x : ℝ} (hint : ∀ i ∈ s,
      IntegrableOn (fun x' ↦ C (x - x') * (w i x' - w i x)) (Ω ∩ Metric.closedBall x δ)) :
    nonlocalPeridynamicOp Ω δ C (fun y ↦ ∑ i ∈ s, c i * w i y) x =
      ∑ i ∈ s, c i * nonlocalPeridynamicOp Ω δ C (w i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha : IntegrableOn (fun x' ↦ C (x - x') * (c a * w a x' - c a * w a x))
        (Ω ∩ Metric.closedBall x δ) := by
      rw [show (fun x' : ℝ ↦ C (x - x') * (c a * w a x' - c a * w a x)) =
        fun x' : ℝ ↦ c a * (C (x - x') * (w a x' - w a x)) from funext fun _ ↦ by ring]
      exact (hint a (Finset.mem_insert_self a s)).const_mul (c a)
    have hs : IntegrableOn (fun x' ↦ C (x - x') * ((∑ i ∈ s, c i * w i x') -
        ∑ i ∈ s, c i * w i x)) (Ω ∩ Metric.closedBall x δ) := by
      rw [show (fun x' : ℝ ↦ C (x - x') * ((∑ i ∈ s, c i * w i x') - ∑ i ∈ s, c i * w i x)) =
        fun x' : ℝ ↦ ∑ i ∈ s, c i * (C (x - x') * (w i x' - w i x)) from funext fun _ ↦ by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact integrable_finsetSum s fun i hi ↦ (hint i (Finset.mem_insert_of_mem hi)).const_mul (c i)
    simp only [Finset.sum_insert has]; rw [nonlocalPeridynamicOp_add ha hs,
      nonlocalPeridynamicOp_smul, ih (fun i hi ↦ hint i (Finset.mem_insert_of_mem hi))]
/-- Finite Chebyshev expansion `w_N(x) = ∑_{h=0}^N wHat_h T_h((x - π)/π)`. -/
noncomputable def chebyshevApprox (N : ℕ) (wHat : Fin (N + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ h : Fin (N + 1), wHat h * shiftedChebyshevPoly h.1 x
theorem chebyshevApprox_def (N : ℕ) (wHat : Fin (N + 1) → ℝ) (x : ℝ) :
    chebyshevApprox N wHat x = ∑ h : Fin (N + 1), wHat h * shiftedChebyshevPoly h.1 x := rfl
@[fun_prop] theorem continuous_chebyshevApprox (N : ℕ) (wHat : Fin (N + 1) → ℝ) :
    Continuous (chebyshevApprox N wHat) := by unfold chebyshevApprox; fun_prop
theorem chebyshevApprox_even_periodic {N : ℕ} {wHat : Fin (N + 1) → ℝ}
    (heven : ∀ h : Fin (N + 1), Odd h.1 → wHat h = 0) :
    chebyshevApprox N wHat 0 = chebyshevApprox N wHat (2 * Real.pi) := by
  simp only [chebyshevApprox_def]; refine Finset.sum_congr rfl fun h _ ↦ ?_
  rcases Nat.even_or_odd h.1 with hk | hk
  · rw [(shiftedChebyshevPoly_periodic_iff_even h.1).mpr hk]
  · simp [heven h hk]
/-- Continuous weighted Chebyshev variational eigenproblem on `[0, 2π]`. -/
def SatisfiesChebyshevVariational (δ : ℝ) (C : ℝ → ℝ) (lam : ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, ∫ x in (0 : ℝ)..(2 * Real.pi), (-nonlocalPeridynamicOp (Set.Icc 0 (2 * Real.pi)) δ C
      w x) * shiftedChebyshevPoly k x * shiftedChebyshevWeight x =
    ∫ x in (0 : ℝ)..(2 * Real.pi), lam * w x * shiftedChebyshevPoly k x * shiftedChebyshevWeight x
/-- Discrete degree-`N` weighted Chebyshev variational eigenproblem on `[0, 2π]`. -/
def SatisfiesDiscreteChebyshevVariational (δ : ℝ) (C : ℝ → ℝ) (N : ℕ) (lam : ℝ)
    (w : ℝ → ℝ) : Prop :=
  ∀ k : Fin (N + 1), ∫ x in (0 : ℝ)..(2 * Real.pi), (-nonlocalPeridynamicOp
      (Set.Icc 0 (2 * Real.pi)) δ C w x) * shiftedChebyshevPoly k.1 x * shiftedChebyshevWeight x =
    ∫ x in (0 : ℝ)..(2 * Real.pi),
      lam * w x * shiftedChebyshevPoly k.1 x * shiftedChebyshevWeight x
/-- Nonlocal kernel moment `γ_h(x) = ∫_{[0, 2π] ∩ B_δ(x)} C(x - x') T_h(x') dx'`. -/
noncomputable def chebyshevGamma (δ : ℝ) (C : ℝ → ℝ) (h : ℕ) (x : ℝ) : ℝ :=
  ∫ x' in Set.Icc 0 (2 * Real.pi) ∩ Metric.closedBall x δ, C (x - x') * shiftedChebyshevPoly h x'
theorem chebyshevGamma_def (δ : ℝ) (C : ℝ → ℝ) (h : ℕ) (x : ℝ) :
    chebyshevGamma δ C h x = ∫ x' in Set.Icc 0 (2 * Real.pi) ∩ Metric.closedBall x δ,
      C (x - x') * shiftedChebyshevPoly h x' := rfl
/-- Chebyshev mass matrix `M_{k,h} = ∫_0^{2π} T_h(x) T_k(x) ω(x) dx`. -/
noncomputable def chebyshevMassMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun k h ↦ ∫ x in (0 : ℝ)..(2 * Real.pi),
    shiftedChebyshevPoly h.1 x * shiftedChebyshevPoly k.1 x * shiftedChebyshevWeight x
theorem chebyshevMassMatrix_apply (N : ℕ) (k h : Fin (N + 1)) :
    chebyshevMassMatrix N k h = ∫ x in (0 : ℝ)..(2 * Real.pi),
      shiftedChebyshevPoly h.1 x * shiftedChebyshevPoly k.1 x * shiftedChebyshevWeight x := rfl
theorem chebyshevMassMatrix_eq_diagonal (N : ℕ) : chebyshevMassMatrix N =
    Matrix.diagonal (fun h : Fin (N + 1) ↦ (Real.pi ^ 2 / 2) * chebyshevNormFactor h.1) := by
  ext k h
  rw [chebyshevMassMatrix_apply, integral_shiftedChebyshevPoly_mul_weight, Matrix.diagonal_apply]
  by_cases hkh : k = h <;>
    simp [hkh, show k ≠ h → h.1 ≠ k.1 from fun hne heq ↦ hne (Fin.ext heq.symm)]
theorem chebyshevMassMatrix_posDef (N : ℕ) : (chebyshevMassMatrix N).PosDef := by
  rw [chebyshevMassMatrix_eq_diagonal, Matrix.posDef_diagonal_iff]
  intro i; exact mul_pos (div_pos (pow_pos Real.pi_pos 2) two_pos) (chebyshevNormFactor_pos i.1)
theorem chebyshevMassMatrix_isUnit (N : ℕ) : IsUnit (chebyshevMassMatrix N) :=
  (chebyshevMassMatrix_posDef N).isUnit
/-- Exact Chebyshev stiffness matrix `A_{k,h} = ∫_0^{2π} (-ℒ T_h)(x) T_k(x) ω(x) dx`. -/
noncomputable def chebyshevExactStiffnessMatrix (δ : ℝ) (C : ℝ → ℝ) (N : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun k h ↦ ∫ x in (0 : ℝ)..(2 * Real.pi), (-nonlocalPeridynamicOp
    (Set.Icc 0 (2 * Real.pi)) δ C (shiftedChebyshevPoly h.1) x) * shiftedChebyshevPoly k.1 x *
    shiftedChebyshevWeight x
theorem chebyshevExactStiffnessMatrix_apply (δ : ℝ) (C : ℝ → ℝ) (N : ℕ) (k h : Fin (N + 1)) :
    chebyshevExactStiffnessMatrix δ C N k h = ∫ x in (0 : ℝ)..(2 * Real.pi),
      (-nonlocalPeridynamicOp (Set.Icc 0 (2 * Real.pi)) δ C (shiftedChebyshevPoly h.1) x) *
        shiftedChebyshevPoly k.1 x * shiftedChebyshevWeight x := rfl
@[simp] theorem chebyshevExactStiffnessMatrix_col_zero (δ : ℝ) (C : ℝ → ℝ) (N : ℕ)
    (k : Fin (N + 1)) : chebyshevExactStiffnessMatrix δ C N k 0 = 0 := by
  rw [chebyshevExactStiffnessMatrix_apply]
  simp [show shiftedChebyshevPoly 0 = fun _ ↦ 1 from funext shiftedChebyshevPoly_zero]
private lemma integrableOn_kernel_of_meas_bdd (δ : ℝ) {C : ℝ → ℝ}
    (hC_meas : AEStronglyMeasurable C volume)
    (hC_bdd : ∃ B : ℝ, ∀ y ∈ Set.Icc (-(2 * Real.pi)) (2 * Real.pi), |C y| ≤ B)
    {g : ℝ → ℝ} (hg_cont : Continuous g) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    IntegrableOn (fun x' ↦ C (x - x') * g x')
      (Set.Icc (0 : ℝ) (2 * Real.pi) ∩ Metric.closedBall x δ) := by
  rcases hC_bdd with ⟨B, hB⟩
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg (C 0))
    (hB 0 ⟨by linarith [Real.pi_pos], by positivity⟩)
  obtain ⟨G, hG⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hg_cont.continuousOn
  have hqmp : QuasiMeasurePreserving (fun x' : ℝ ↦ x - x')
      (volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi) ∩ Metric.closedBall x δ)) volume :=
    (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.mono_left
      Measure.restrict_le_self.absolutelyContinuous
  refine (integrableOn_const (lt_of_le_of_lt (measure_mono Set.inter_subset_left)
    measure_Icc_lt_top).ne (C := B * G)).mono'
    ((hC_meas.comp_quasiMeasurePreserving hqmp).mul hg_cont.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.inter measurableSet_closedBall)] with x' hx'
  simp only [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hB _ ⟨by linarith [hx.1, hx'.1.2], by linarith [hx.2, hx'.1.1]⟩)
    (by simpa [Real.norm_eq_abs] using hG _ hx'.1) (abs_nonneg _) hB_nn
private lemma intervalIntegrable_prod_kernel_mul_weight (δ : ℝ) {C : ℝ → ℝ}
    (hC_meas : AEStronglyMeasurable C volume)
    (hC_bdd : ∃ B : ℝ, ∀ y ∈ Set.Icc (-(2 * Real.pi)) (2 * Real.pi), |C y| ≤ B)
    {F : ℝ → ℝ → ℝ} (hF_cont : Continuous (fun p : ℝ × ℝ ↦ F p.1 p.2))
    (M : ℝ) (hM : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ∀ x' ∈ Set.Icc (0 : ℝ) (2 * Real.pi), |F x x'| ≤ M) (hM_nn : 0 ≤ M) (k : ℕ) :
    IntervalIntegrable (fun x ↦ (∫ x' in Set.Icc 0 (2 * Real.pi) ∩ Metric.closedBall x δ,
        C (x - x') * F x x') * shiftedChebyshevPoly k x * shiftedChebyshevWeight x)
      volume 0 (2 * Real.pi) := by
  rcases hC_bdd with ⟨B, hB⟩
  let Ω : Set ℝ := Set.Icc (0 : ℝ) (2 * Real.pi); let μΩ : Measure ℝ := volume.restrict Ω
  have hqmp : QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.1 - p.2) (μΩ.prod μΩ) volume :=
    (MeasureTheory.quasiMeasurePreserving_sub (μ := volume) (ν := volume)).mono_left
      (Measure.absolutelyContinuous_of_le (Measure.prod_mono Measure.restrict_le_self
        Measure.restrict_le_self))
  have hI_eq : ∀ x : ℝ, (∫ x' in Ω ∩ Metric.closedBall x δ, C (x - x') * F x x') =
      ∫ x', (if dist x' x ≤ δ then C (x - x') * F x x' else 0) ∂μΩ := fun x ↦ by
    rw [inter_comm, ← Measure.restrict_restrict measurableSet_closedBall,
      ← MeasureTheory.integral_indicator measurableSet_closedBall]; rfl
  have hK_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      if dist p.2 p.1 ≤ δ then C (p.1 - p.2) * F p.1 p.2 else 0) (μΩ.prod μΩ) :=
    (((hC_meas.comp_quasiMeasurePreserving hqmp).mul hF_cont.aestronglyMeasurable).indicator
      (isClosed_le (continuous_snd.dist continuous_fst)
        (continuous_const (y := δ))).measurableSet).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [Set.indicator])
  have hI_meas : AEStronglyMeasurable
      (fun x ↦ ∫ x' in Ω ∩ Metric.closedBall x δ, C (x - x') * F x x') μΩ :=
    hK_meas.integral_prod_right'.congr (Filter.Eventually.of_forall fun x ↦ (hI_eq x).symm)
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg (C 0))
    (hB 0 ⟨by linarith [Real.pi_pos], by positivity⟩)
  have hbound : ∀ x ∈ Ω, |∫ x' in Ω ∩ Metric.closedBall x δ, C (x - x') * F x x'| ≤
      (2 * Real.pi) * (B * M) := fun x hx ↦ by
    rw [hI_eq]; calc |∫ x', (if dist x' x ≤ δ then C (x - x') * F x x' else 0) ∂μΩ|
        ≤ ∫ x', |if dist x' x ≤ δ then C (x - x') * F x x' else 0| ∂μΩ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ : ℝ, B * M ∂μΩ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrableOn_const measure_Icc_lt_top.ne : IntegrableOn (fun _ : ℝ ↦ B * M) Ω volume)
            ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with x' hx'; split_ifs
          · rw [abs_mul]; exact mul_le_mul (hB _ ⟨by linarith [hx.1, hx'.2],
              by linarith [hx.2, hx'.1]⟩) (hM x hx x' hx') (abs_nonneg _) hB_nn
          · simp only [abs_zero]; positivity
      _ = (2 * Real.pi) * (B * M) := by
          rw [integral_const, smul_eq_mul, Measure.real_def,
            Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    ← integrableOn_Icc_iff_integrableOn_Ioc]
  refine (integrableOn_shiftedChebyshevWeight.const_mul ((2 * Real.pi) * (B * M))).mono'
    ((hI_meas.mul (continuous_shiftedChebyshevPoly k).aestronglyMeasurable).mul
      integrableOn_shiftedChebyshevWeight.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hw := shiftedChebyshevWeight_nonneg x
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
  have h1 := abs_shiftedChebyshevPoly_le_one k hx; have h2 := hbound x hx
  calc |∫ x' in Ω ∩ Metric.closedBall x δ, C (x - x') * F x x'| * |shiftedChebyshevPoly k x| *
        shiftedChebyshevWeight x ≤ ((2 * Real.pi) * (B * M) * 1) * shiftedChebyshevWeight x := by
          gcongr
    _ = (2 * Real.pi) * (B * M) * shiftedChebyshevWeight x := by ring
private lemma intervalIntegrable_nonlocalPeridynamicOp_T_mul_weight (δ : ℝ) {C : ℝ → ℝ}
    (hC_meas : AEStronglyMeasurable C volume)
    (hC_bdd : ∃ B : ℝ, ∀ y ∈ Set.Icc (-(2 * Real.pi)) (2 * Real.pi), |C y| ≤ B) (h k : ℕ) :
    IntervalIntegrable (fun x ↦ (-nonlocalPeridynamicOp (Set.Icc 0 (2 * Real.pi)) δ C
      (shiftedChebyshevPoly h) x) * shiftedChebyshevPoly k x * shiftedChebyshevWeight x)
      volume 0 (2 * Real.pi) :=
  (intervalIntegrable_prod_kernel_mul_weight δ hC_meas hC_bdd
    (F := fun x x' ↦ shiftedChebyshevPoly h x' - shiftedChebyshevPoly h x) (by fun_prop) 2
    (fun x hx x' hx' ↦ (abs_sub _ _).trans (by
      linarith [abs_shiftedChebyshevPoly_le_one h hx', abs_shiftedChebyshevPoly_le_one h hx]))
    (by norm_num) k).neg.congr_ae
    (Filter.Eventually.of_forall fun _ ↦ by simp [nonlocalPeridynamicOp_def])
private lemma intervalIntegrable_gamma_mul_weight (δ : ℝ) {C : ℝ → ℝ}
    (hC_meas : AEStronglyMeasurable C volume)
    (hC_bdd : ∃ B : ℝ, ∀ y ∈ Set.Icc (-(2 * Real.pi)) (2 * Real.pi), |C y| ≤ B) (h k : ℕ) :
    IntervalIntegrable
      (fun x ↦ shiftedChebyshevWeight x * shiftedChebyshevPoly k x * chebyshevGamma δ C h x)
      volume 0 (2 * Real.pi) :=
  (intervalIntegrable_prod_kernel_mul_weight δ hC_meas hC_bdd
    (F := fun _ x' ↦ shiftedChebyshevPoly h x') (by fun_prop) 1
    (fun _ _ x' hx' ↦ abs_shiftedChebyshevPoly_le_one h hx') zero_le_one k).congr_ae
    (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [chebyshevGamma_def]; ring)
theorem chebyshevExactStiffnessMatrix_mulVec_eq_iff (δ : ℝ) {C : ℝ → ℝ}
    (hC_meas : AEStronglyMeasurable C volume)
    (hC_bdd : ∃ B : ℝ, ∀ y ∈ Set.Icc (-(2 * Real.pi)) (2 * Real.pi), |C y| ≤ B)
    (N : ℕ) (lam : ℝ) (wHat : Fin (N + 1) → ℝ) :
    SatisfiesDiscreteChebyshevVariational δ C N lam (chebyshevApprox N wHat) ↔
      (chebyshevExactStiffnessMatrix δ C N).mulVec wHat =
        lam • (chebyshevMassMatrix N).mulVec wHat := by
  have hint_ker : ∀ (h : Fin (N + 1)) {x : ℝ}, x ∈ Set.Icc (0 : ℝ) (2 * Real.pi) → IntegrableOn
      (fun x' ↦ C (x - x') * (shiftedChebyshevPoly h.1 x' - shiftedChebyshevPoly h.1 x))
      (Set.Icc (0 : ℝ) (2 * Real.pi) ∩ Metric.closedBall x δ) := fun h _ hx ↦
    integrableOn_kernel_of_meas_bdd δ hC_meas hC_bdd ((continuous_shiftedChebyshevPoly h.1).sub
      continuous_const) hx
  have hlhs : ∀ k : Fin (N + 1), ∫ x in (0 : ℝ)..(2 * Real.pi), (-nonlocalPeridynamicOp
        (Set.Icc 0 (2 * Real.pi)) δ C (chebyshevApprox N wHat) x) * shiftedChebyshevPoly k.1 x *
        shiftedChebyshevWeight x = ((chebyshevExactStiffnessMatrix δ C N).mulVec wHat) k :=
    fun k ↦ by
      have hcongr : ∫ x in (0 : ℝ)..(2 * Real.pi), (-nonlocalPeridynamicOp
            (Set.Icc 0 (2 * Real.pi)) δ C (chebyshevApprox N wHat) x) * shiftedChebyshevPoly k.1
            x * shiftedChebyshevWeight x = ∫ x in (0 : ℝ)..(2 * Real.pi), ∑ h : Fin (N + 1),
            wHat h * ((-nonlocalPeridynamicOp (Set.Icc 0 (2 * Real.pi)) δ C
              (shiftedChebyshevPoly h.1) x) * shiftedChebyshevPoly k.1 x *
              shiftedChebyshevWeight x) :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hx
          rw [show chebyshevApprox N wHat = fun y ↦ ∑ h : Fin (N + 1),
              wHat h * shiftedChebyshevPoly h.1 y from rfl,
            nonlocalPeridynamicOp_finsetSum Finset.univ (fun h _ ↦ hint_ker h hx),
            ← Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hcongr, intervalIntegral.integral_finsetSum fun h _ ↦
        (intervalIntegrable_nonlocalPeridynamicOp_T_mul_weight δ hC_meas hC_bdd h.1 k.1).const_mul
          (wHat h)]
      simp only [Matrix.mulVec, dotProduct, chebyshevExactStiffnessMatrix_apply]
      exact Finset.sum_congr rfl fun h _ ↦ by rw [intervalIntegral.integral_const_mul, mul_comm]
  have hrhs : ∀ k : Fin (N + 1), ∫ x in (0 : ℝ)..(2 * Real.pi),
        lam * chebyshevApprox N wHat x * shiftedChebyshevPoly k.1 x * shiftedChebyshevWeight x =
      (lam • (chebyshevMassMatrix N).mulVec wHat) k := fun k ↦ by
    have hrew : (fun x : ℝ ↦ lam * chebyshevApprox N wHat x * shiftedChebyshevPoly k.1 x *
        shiftedChebyshevWeight x) = fun x : ℝ ↦ ∑ h : Fin (N + 1), (lam * wHat h) *
        (shiftedChebyshevPoly h.1 x * shiftedChebyshevPoly k.1 x * shiftedChebyshevWeight x) := by
      ext x; simp only [chebyshevApprox_def, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrew, intervalIntegral.integral_finsetSum fun h _ ↦
      (intervalIntegrable_shiftedChebyshevPoly_mul_weight h.1 k.1).const_mul (lam * wHat h)]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, chebyshevMassMatrix_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ ↦ by rw [intervalIntegral.integral_const_mul]; ring
  exact ⟨fun hvar ↦ by ext k; exact (hlhs k).symm.trans ((hvar k).trans (hrhs k)),
    fun hmat k ↦ (hlhs k).trans ((congr_fun hmat k).trans (hrhs k).symm)⟩
/-- Factored stiffness matrix `A^{(paper)}_{k,h}` with diagonal term `(π^2/2) β c_h δ_{h,k}`. -/
noncomputable def chebyshevPaperStiffnessMatrix (δ : ℝ) (C : ℝ → ℝ) (N : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun k h ↦ -(∫ x in (0 : ℝ)..(2 * Real.pi),
      shiftedChebyshevWeight x * shiftedChebyshevPoly k.1 x * chebyshevGamma δ C h.1 x) +
    if h = k then (Real.pi ^ 2 / 2) * (∫ y in (-δ)..δ, C y) * chebyshevNormFactor h.1 else 0
theorem chebyshevPaperStiffnessMatrix_apply (δ : ℝ) (C : ℝ → ℝ) (N : ℕ) (k h : Fin (N + 1)) :
    chebyshevPaperStiffnessMatrix δ C N k h = -(∫ x in (0 : ℝ)..(2 * Real.pi),
        shiftedChebyshevWeight x * shiftedChebyshevPoly k.1 x * chebyshevGamma δ C h.1 x) +
      if h = k then (Real.pi ^ 2 / 2) * (∫ y in (-δ)..δ, C y) * chebyshevNormFactor h.1
      else 0 := rfl
theorem chebyshevExactStiffnessMatrix_eq_paper_of_const_horizon (δ : ℝ) {C : ℝ → ℝ}
    (hC_meas : AEStronglyMeasurable C volume)
    (hC_bdd : ∃ B : ℝ, ∀ y ∈ Set.Icc (-(2 * Real.pi)) (2 * Real.pi), |C y| ≤ B)
    (hconst : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      (∫ x' in Set.Icc 0 (2 * Real.pi) ∩ Metric.closedBall x δ, C (x - x')) =
        ∫ y in (-δ)..δ, C y) (N : ℕ) :
    chebyshevExactStiffnessMatrix δ C N = chebyshevPaperStiffnessMatrix δ C N := by
  ext k h; rw [chebyshevExactStiffnessMatrix_apply, chebyshevPaperStiffnessMatrix_apply]
  let β : ℝ := ∫ y in (-δ)..δ, C y
  have hcongr : ∫ x in (0 : ℝ)..(2 * Real.pi),
        (-nonlocalPeridynamicOp (Set.Icc 0 (2 * Real.pi)) δ C (shiftedChebyshevPoly h.1) x) *
          shiftedChebyshevPoly k.1 x * shiftedChebyshevWeight x =
      ∫ x in (0 : ℝ)..(2 * Real.pi), (-(shiftedChebyshevWeight x * shiftedChebyshevPoly k.1 x *
        chebyshevGamma δ C h.1 x) + β * (shiftedChebyshevPoly h.1 x *
          shiftedChebyshevPoly k.1 x * shiftedChebyshevWeight x)) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hx
      have h1 := integrableOn_kernel_of_meas_bdd δ hC_meas hC_bdd
        (continuous_shiftedChebyshevPoly h.1) hx
      have h2 := integrableOn_kernel_of_meas_bdd δ hC_meas hC_bdd
        (continuous_const (y := shiftedChebyshevPoly h.1 x)) hx
      rw [nonlocalPeridynamicOp_def, show (fun x' : ℝ ↦ C (x - x') * (shiftedChebyshevPoly h.1 x' -
            shiftedChebyshevPoly h.1 x)) = fun x' : ℝ ↦ C (x - x') * shiftedChebyshevPoly h.1 x' -
          C (x - x') * shiftedChebyshevPoly h.1 x from funext fun _ ↦ by ring,
        integral_sub h1 h2, integral_mul_const, hconst x hx, ← chebyshevGamma_def]; ring
  have hi_neg : IntervalIntegrable (fun x ↦ -(shiftedChebyshevWeight x *
      shiftedChebyshevPoly k.1 x * chebyshevGamma δ C h.1 x)) volume 0 (2 * Real.pi) :=
    (intervalIntegrable_gamma_mul_weight δ hC_meas hC_bdd h.1 k.1).neg
  rw [hcongr, intervalIntegral.integral_add hi_neg
      ((intervalIntegrable_shiftedChebyshevPoly_mul_weight h.1 k.1).const_mul β),
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    integral_shiftedChebyshevPoly_mul_weight]
  by_cases hhk : h = k
  · subst hhk; simp [β]; ring
  · simp [hhk, Fin.val_ne_of_ne hhk]
/-- Compactly supported quartic bump kernel `(max 0 (δ^2 - y^2))^2`. -/
def compactQuarticMicromodulus (δ y : ℝ) : ℝ := (max (0 : ℝ) (δ ^ 2 - y ^ 2)) ^ 2
theorem compactQuarticMicromodulus_def (δ y : ℝ) :
    compactQuarticMicromodulus δ y = (max (0 : ℝ) (δ ^ 2 - y ^ 2)) ^ 2 := rfl
theorem compactQuarticMicromodulus_nonneg (δ y : ℝ) : 0 ≤ compactQuarticMicromodulus δ y := by
  rw [compactQuarticMicromodulus_def]; positivity
theorem compactQuarticMicromodulus_even (δ y : ℝ) :
    compactQuarticMicromodulus δ (-y) = compactQuarticMicromodulus δ y := by
  simp [compactQuarticMicromodulus_def]
theorem compactQuarticMicromodulus_pos_of_abs_lt {δ y : ℝ} (hy : |y| < δ) :
    0 < compactQuarticMicromodulus δ y := by
  rw [compactQuarticMicromodulus_def]
  have hsq : y ^ 2 < δ ^ 2 := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
  rw [max_eq_right (sub_pos.mpr hsq).le]; exact pow_pos (sub_pos.mpr hsq) 2
@[fun_prop] theorem continuous_compactQuarticMicromodulus (δ : ℝ) :
    Continuous (compactQuarticMicromodulus δ) := by
  unfold compactQuarticMicromodulus
  exact (continuous_const.max (continuous_const.sub (continuous_id.pow 2))).pow 2
private lemma compactQuarticMicromodulus_bdd_one {δ : ℝ} (_ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∃ B : ℝ, ∀ y ∈ Set.Icc (-(2 * Real.pi)) (2 * Real.pi),
      |compactQuarticMicromodulus δ y| ≤ B :=
  ⟨1, fun y _ ↦ by
    rw [abs_of_nonneg (compactQuarticMicromodulus_nonneg δ y), compactQuarticMicromodulus_def]
    by_cases h1 : 0 ≤ δ ^ 2 - y ^ 2
    · rw [max_eq_right h1]; have : δ ^ 2 - y ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
      nlinarith
    · rw [max_eq_left (le_of_not_ge h1)]; norm_num⟩
private lemma hasDerivAt_max_zero_sq_aux (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max (0 : ℝ) s) ^ 2) (2 * max (0 : ℝ) t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_left ht.le, mul_zero]; exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [isOpen_Iio.mem_nhds ht] with s hs; simp [max_eq_left hs.le])
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε; refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hε) fun s hs ↦ ?_
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
    simp only [sub_zero, Real.norm_eq_abs, smul_eq_mul, max_self, mul_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    by_cases h0 : 0 ≤ s
    · rw [max_eq_right h0, abs_pow, abs_of_nonneg h0, sq]
      exact mul_le_mul_of_nonneg_right ((abs_of_nonneg h0).symm ▸ hs.le) h0
    · rw [max_eq_left (le_of_not_ge h0)]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, abs_zero]; positivity
  · rw [max_eq_right ht.le]; simpa using (hasDerivAt_pow 2 t).congr_of_eventuallyEq
      (by filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs; rw [max_eq_right hs.le])
theorem contDiff_compactQuarticMicromodulus (δ : ℝ) :
    ContDiff ℝ 1 (compactQuarticMicromodulus δ) := by
  have hd : ∀ y : ℝ, HasDerivAt (compactQuarticMicromodulus δ)
      (-4 * y * max (0 : ℝ) (δ ^ 2 - y ^ 2)) y := fun y ↦ by
    have hcomp : compactQuarticMicromodulus δ =
        (fun s : ℝ ↦ (max (0 : ℝ) s) ^ 2) ∘ fun z : ℝ ↦ δ ^ 2 - z ^ 2 := rfl
    have hg : HasDerivAt (fun z : ℝ ↦ δ ^ 2 - z ^ 2) (-(2 * y)) y := by
      simpa using (hasDerivAt_const y (δ ^ 2)).fun_sub (hasDerivAt_pow 2 y)
    rw [hcomp]; convert (hasDerivAt_max_zero_sq_aux (δ ^ 2 - y ^ 2)).comp y hg using 1; ring
  rw [contDiff_one_iff_deriv]
  exact ⟨fun y ↦ (hd y).differentiableAt,
    (by fun_prop : Continuous fun y : ℝ ↦ -4 * y * max (0 : ℝ) (δ ^ 2 - y ^ 2)).congr
      fun y ↦ (hd y).deriv.symm⟩
private lemma quartic_chebyshevGamma_zero_props {δ : ℝ} (hδ : 0 < δ) (hδpi : δ ≤ Real.pi) :
    (∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), chebyshevGamma δ (compactQuarticMicromodulus δ) 0 x ≤
      ∫ y in (-δ)..δ, compactQuarticMicromodulus δ y) ∧
    (∀ x ∈ Set.Icc δ (2 * Real.pi - δ), chebyshevGamma δ (compactQuarticMicromodulus δ) 0 x =
      ∫ y in (-δ)..δ, compactQuarticMicromodulus δ y) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) δ, chebyshevGamma δ (compactQuarticMicromodulus δ) 0 x <
      ∫ y in (-δ)..δ, compactQuarticMicromodulus δ y) := by
  have hC_int : IntegrableOn (compactQuarticMicromodulus δ) (Set.Icc (-δ) δ) :=
    (continuous_compactQuarticMicromodulus δ).continuousOn.integrableOn_Icc
  have hgam_eq : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      chebyshevGamma δ (compactQuarticMicromodulus δ) 0 x =
        ∫ y in Set.Icc (x - 2 * Real.pi) x ∩ Set.Icc (-δ) δ, compactQuarticMicromodulus δ y := by
    intro x _; rw [chebyshevGamma_def]
    have hpre : (fun y : ℝ ↦ x - y) ⁻¹' (Set.Icc 0 (2 * Real.pi) ∩ Metric.closedBall x δ) =
        Set.Icc (x - 2 * Real.pi) x ∩ Set.Icc (-δ) δ := by
      ext y; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Icc, Metric.mem_closedBall,
        Real.dist_eq, show x - y - x = -y by ring, abs_neg, abs_le]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3, h4⟩
    rw [← hpre, ← (Measure.measurePreserving_sub_left volume x).setIntegral_preimage_emb
      (Homeomorph.subLeft x).measurableEmbedding
      (fun x' ↦ compactQuarticMicromodulus δ (x - x') * shiftedChebyshevPoly 0 x')
      (Set.Icc 0 (2 * Real.pi) ∩ Metric.closedBall x δ)]
    congr 1; ext y; simp
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hgam_eq x hx, intervalIntegral.integral_of_le (by linarith),
      integral_Icc_eq_integral_Ioc.symm]
    exact setIntegral_mono_set hC_int
      (Filter.Eventually.of_forall fun y ↦ compactQuarticMicromodulus_nonneg δ y)
      (Filter.Eventually.of_forall Set.inter_subset_right)
  · have hinter : Set.Icc (x - 2 * Real.pi) x ∩ Set.Icc (-δ) δ = Set.Icc (-δ) δ :=
      Set.inter_eq_right.mpr fun y hy ↦ ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
    rw [hgam_eq x ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc.symm, hinter]
  · rw [hgam_eq x ⟨hx.1.le, le_trans hx.2.le (by linarith [hδpi, Real.pi_pos])⟩,
      intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc.symm]
    have hpos_diff : 0 < ∫ y in Set.Ioo x δ, compactQuarticMicromodulus δ y := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.2.le]
      exact intervalIntegral.intervalIntegral_pos_of_pos_on
        ((continuous_compactQuarticMicromodulus δ).intervalIntegrable x δ)
        (fun y hy ↦ compactQuarticMicromodulus_pos_of_abs_lt
          (abs_lt.mpr ⟨by linarith [hx.1, hy.1], hy.2⟩)) hx.2
    have hun : (Set.Icc (x - 2 * Real.pi) x ∩ Set.Icc (-δ) δ) ∪
        (Set.Icc (-δ) δ \ (Set.Icc (x - 2 * Real.pi) x ∩ Set.Icc (-δ) δ)) = Set.Icc (-δ) δ := by
      ext y; by_cases hy : y ∈ Set.Icc (x - 2 * Real.pi) x <;> simp [hy]
    have hsplit : ∫ y in Set.Icc (-δ) δ, compactQuarticMicromodulus δ y =
        (∫ y in Set.Icc (x - 2 * Real.pi) x ∩ Set.Icc (-δ) δ, compactQuarticMicromodulus δ y) +
          ∫ y in Set.Icc (-δ) δ \ (Set.Icc (x - 2 * Real.pi) x ∩ Set.Icc (-δ) δ),
            compactQuarticMicromodulus δ y := by
      nth_rw 1 [← hun]; exact setIntegral_union disjoint_sdiff_self_right
        (measurableSet_Icc.diff (measurableSet_Icc.inter measurableSet_Icc))
        (hC_int.mono_set Set.inter_subset_right) (hC_int.mono_set Set.sdiff_subset)
    have hrest : 0 < ∫ y in Set.Icc (-δ) δ \ (Set.Icc (x - 2 * Real.pi) x ∩ Set.Icc (-δ) δ),
        compactQuarticMicromodulus δ y :=
      lt_of_lt_of_le hpos_diff (setIntegral_mono_set (hC_int.mono_set Set.sdiff_subset)
        (Filter.Eventually.of_forall fun y ↦ compactQuarticMicromodulus_nonneg δ y)
        (Filter.Eventually.of_forall fun y hy ↦
          ⟨⟨by linarith [hx.1, hy.1], hy.2.le⟩, fun hmem ↦ by linarith [hy.1, hmem.1.2]⟩))
    linarith
private lemma integral_weight_mul_pos_of_nonneg {g : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hδ2pi : δ ≤ 2 * Real.pi)
    (hi : IntervalIntegrable (fun x ↦ shiftedChebyshevWeight x * g x) volume 0 (2 * Real.pi))
    (hnn : ∀ x ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), 0 ≤ g x)
    (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) δ, 0 < g x) :
    0 < ∫ x in (0 : ℝ)..(2 * Real.pi), shiftedChebyshevWeight x * g x := by
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    integral_Ioc_eq_integral_Ioo]
  have hi_Ioo : IntegrableOn (fun x ↦ shiftedChebyshevWeight x * g x)
      (Set.Ioo (0 : ℝ) (2 * Real.pi)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hi
    exact hi.congr_set_ae Ioo_ae_eq_Ioc
  have hsub : Set.Ioo (0 : ℝ) δ ⊆ Set.Ioo (0 : ℝ) (2 * Real.pi) :=
    fun x hx ↦ ⟨hx.1, lt_of_lt_of_le hx.2 hδ2pi⟩
  have hpos_Ioo : 0 < ∫ x in Set.Ioo (0 : ℝ) δ, shiftedChebyshevWeight x * g x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · rw [Set.inter_eq_right.mpr fun x hx ↦ (mul_pos (shiftedChebyshevWeight_pos (hsub hx))
        (hpos x hx)).ne', show volume (Set.Ioo (0 : ℝ) δ) = ENNReal.ofReal δ by
          simp [Real.volume_Ioo]]
      exact ENNReal.ofReal_pos.mpr hδ
    · exact ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
        mul_nonneg (shiftedChebyshevWeight_nonneg x) (hnn x (hsub hx))
    · exact hi_Ioo.mono_set hsub
  exact lt_of_lt_of_le hpos_Ioo (setIntegral_mono_set hi_Ioo
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
      mul_nonneg (shiftedChebyshevWeight_nonneg x) (hnn x hx)) (Filter.Eventually.of_forall hsub))
theorem chebyshevExactStiffnessMatrix_ne_paper_at_zero_zero (N : ℕ) :
    let C := compactQuarticMicromodulus 1
    chebyshevExactStiffnessMatrix 1 C N 0 0 = 0 ∧ 0 < chebyshevPaperStiffnessMatrix 1 C N 0 0 := by
  intro C; refine ⟨chebyshevExactStiffnessMatrix_col_zero 1 C N 0, ?_⟩
  rw [chebyshevPaperStiffnessMatrix_apply]
  simp only [Fin.val_zero, ↓reduceIte, chebyshevNormFactor_zero, shiftedChebyshevPoly_zero, mul_one]
  obtain ⟨hgam_le, _, hgam_lt⟩ :=
    quartic_chebyshevGamma_zero_props one_pos (by linarith [Real.pi_gt_three])
  let β : ℝ := ∫ y in (-1 : ℝ)..1, C y
  have hpi_sq : ∫ x in (0 : ℝ)..(2 * Real.pi), shiftedChebyshevWeight x * β =
      (Real.pi ^ 2 / 2) * β * 2 := by
    have h00 := integral_shiftedChebyshevPoly_mul_weight 0 0
    simp only [shiftedChebyshevPoly_zero, mul_one, one_mul, ↓reduceIte,
      chebyshevNormFactor_zero] at h00
    rw [intervalIntegral.integral_mul_const, h00]; ring
  have hC_bdd := compactQuarticMicromodulus_bdd_one zero_le_one (le_refl 1)
  have hi_gam : IntervalIntegrable (fun x ↦ shiftedChebyshevWeight x * chebyshevGamma 1 C 0 x)
      volume 0 (2 * Real.pi) := by
    simpa only [shiftedChebyshevPoly_zero, mul_one] using intervalIntegrable_gamma_mul_weight 1
      (continuous_compactQuarticMicromodulus 1).aestronglyMeasurable hC_bdd 0 0
  have hi_beta := intervalIntegrable_shiftedChebyshevWeight.mul_const β
  have hdiff_eq : -(∫ x in (0 : ℝ)..(2 * Real.pi), shiftedChebyshevWeight x *
        chebyshevGamma 1 C 0 x) + (Real.pi ^ 2 / 2) * β * 2 =
      ∫ x in (0 : ℝ)..(2 * Real.pi), shiftedChebyshevWeight x * (β - chebyshevGamma 1 C 0 x) := by
    rw [← hpi_sq, add_comm, ← sub_eq_add_neg, ← intervalIntegral.integral_sub hi_beta hi_gam]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hdiff_eq]; exact integral_weight_mul_pos_of_nonneg one_pos (by linarith [Real.pi_gt_three])
    ((hi_beta.sub hi_gam).congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring))
    (fun x hx ↦ sub_nonneg.mpr (hgam_le x ⟨hx.1.le, hx.2.le⟩))
    (fun x hx ↦ sub_pos.mpr (hgam_lt x hx))
private lemma integral_shiftedChebyshevPoly_two :
    ∫ z in (0 : ℝ)..(2 * Real.pi), shiftedChebyshevPoly 2 z = -(2 / 3 : ℝ) * Real.pi := by
  rw [intervalIntegral_comp_pi_affine]
  have h2u : (fun u : ℝ ↦ shiftedChebyshevPoly 2 (Real.pi * u + Real.pi)) =
      fun u : ℝ ↦ 2 * u ^ 2 - 1 := funext fun u ↦ by
    rw [shiftedChebyshevPoly_two, show (Real.pi * u + Real.pi - Real.pi) / Real.pi = u by
      field_simp [Real.pi_ne_zero]; ring]
  have hi2 : IntervalIntegrable (fun u : ℝ ↦ 2 * u ^ 2) volume (-1) 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable (-1) 1
  rw [h2u, intervalIntegral.integral_sub hi2 intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring
private lemma integral_const_add_T2_mul_weight (a b : ℝ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi),
        (a + b * shiftedChebyshevPoly 2 x) * shiftedChebyshevWeight x = a * Real.pi ^ 2 := by
  have hcongr : ∫ x in (0 : ℝ)..(2 * Real.pi), (a + b * shiftedChebyshevPoly 2 x) *
        shiftedChebyshevWeight x = ∫ x in (0 : ℝ)..(2 * Real.pi),
        (a * (shiftedChebyshevPoly 0 x * shiftedChebyshevPoly 0 x * shiftedChebyshevWeight x) +
        b * (shiftedChebyshevPoly 2 x * shiftedChebyshevPoly 0 x * shiftedChebyshevWeight x)) :=
    intervalIntegral.integral_congr fun x _ ↦ by rw [shiftedChebyshevPoly_zero]; ring
  rw [hcongr, intervalIntegral.integral_add
      ((intervalIntegrable_shiftedChebyshevPoly_mul_weight 0 0).const_mul a)
      ((intervalIntegrable_shiftedChebyshevPoly_mul_weight 2 0).const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_shiftedChebyshevPoly_mul_weight, integral_shiftedChebyshevPoly_mul_weight]
  simp only [↓reduceIte, chebyshevNormFactor_zero, show ¬(2 = 0) by decide, mul_zero, add_zero]
  ring
theorem chebyshevExactStiffnessMatrix_const_entry_0_2 :
    chebyshevExactStiffnessMatrix (2 * Real.pi) (fun _ ↦ 1) 2 0 2 = (2 / 3 : ℝ) * Real.pi ^ 3 := by
  rw [chebyshevExactStiffnessMatrix_apply]
  have h2val : ((2 : Fin 3) : ℕ) = 2 := rfl
  simp only [Fin.val_zero, h2val, shiftedChebyshevPoly_zero, mul_one]
  have hop : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      -nonlocalPeridynamicOp (Set.Icc 0 (2 * Real.pi)) (2 * Real.pi) (fun _ ↦ 1)
          (shiftedChebyshevPoly 2) x =
        (2 / 3 : ℝ) * Real.pi + (2 * Real.pi) * shiftedChebyshevPoly 2 x := fun x hx ↦ by
    have hinter : Set.Icc (0 : ℝ) (2 * Real.pi) ∩ Metric.closedBall x (2 * Real.pi) =
        Set.Icc 0 (2 * Real.pi) := Set.inter_eq_left.mpr fun x' hx' ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      exact ⟨by linarith [hx.1, hx.2, hx'.1, hx'.2], by linarith [hx.1, hx.2, hx'.1, hx'.2]⟩
    rw [nonlocalPeridynamicOp_def, hinter, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    simp only [one_mul]; rw [intervalIntegral.integral_sub ((continuous_shiftedChebyshevPoly
      2).intervalIntegrable 0 (2 * Real.pi)) intervalIntegrable_const,
      integral_shiftedChebyshevPoly_two, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hcongr : ∫ x in (0 : ℝ)..(2 * Real.pi),
        (-nonlocalPeridynamicOp (Set.Icc 0 (2 * Real.pi)) (2 * Real.pi) (fun _ ↦ 1)
          (shiftedChebyshevPoly 2) x) * shiftedChebyshevWeight x =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        ((2 / 3 : ℝ) * Real.pi + (2 * Real.pi) * shiftedChebyshevPoly 2 x) *
          shiftedChebyshevWeight x :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hx; rw [hop x hx]
  rw [hcongr, integral_const_add_T2_mul_weight]; ring
theorem not_isDiag_chebyshevExactStiffnessMatrix :
    ∃ (δ : ℝ) (C : ℝ → ℝ) (N : ℕ), 0 < δ ∧ ContDiff ℝ 1 C ∧
      (∀ y, C (-y) = C y) ∧ (∀ y, 0 ≤ C y) ∧ ¬ (chebyshevExactStiffnessMatrix δ C N).IsDiag ∧
      chebyshevExactStiffnessMatrix δ C N ≠ (chebyshevExactStiffnessMatrix δ C N)ᵀ := by
  refine ⟨2 * Real.pi, fun _ ↦ 1, 2, by positivity, contDiff_const, fun _ ↦ rfl,
    fun _ ↦ zero_le_one, ?_, ?_⟩
  · intro hdiag; have h02 := hdiag (by decide : (0 : Fin 3) ≠ 2); dsimp only at h02
    rw [chebyshevExactStiffnessMatrix_const_entry_0_2] at h02
    linarith [mul_pos (by norm_num : (0 : ℝ) < 2 / 3) (pow_pos Real.pi_pos 3)]
  · intro hsym; have h02 := congr_fun (congr_fun hsym 0) 2
    simp only [Matrix.transpose_apply, chebyshevExactStiffnessMatrix_col_zero,
      chebyshevExactStiffnessMatrix_const_entry_0_2] at h02
    linarith [mul_pos (by norm_num : (0 : ℝ) < 2 / 3) (pow_pos Real.pi_pos 3)]
/-- Periodic wrapping of `x ∈ ℝ` into `[0, 2π)`. -/
noncomputable def periodicWrap2Pi (x : ℝ) : ℝ := toIcoMod Real.two_pi_pos 0 x
/-- Periodic peridynamic operator with `2π`-wrapped argument `x - y`. -/
noncomputable def wrappedPeriodicPeridynamicOp (δ : ℝ) (C : ℝ → ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (-δ)..δ, C y * (w (periodicWrap2Pi (x - y)) - w x)
/-- Periodic Gauss–Chebyshev weighted stiffness matrix `A_{k,h}`. -/
noncomputable def chebyshevPeriodicStiffnessMatrix (δ : ℝ) (C : ℝ → ℝ) (N : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun k h ↦ ∫ x in (0 : ℝ)..(2 * Real.pi),
    (-wrappedPeriodicPeridynamicOp δ C (shiftedChebyshevPoly h.1) x) *
      shiftedChebyshevPoly k.1 x * shiftedChebyshevWeight x
/-- Principal submatrix restricted to even-degree Chebyshev modes `2k, 2h`. -/
noncomputable def chebyshevEvenSubmatrix {M : ℕ}
    (A : Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℝ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of fun k h ↦ A ⟨2 * k.1, by omega⟩ ⟨2 * h.1, by omega⟩
theorem not_isDiag_chebyshevPeriodicStiffnessMatrix :
    let C : ℝ → ℝ := fun _ ↦ 1
    chebyshevPeriodicStiffnessMatrix Real.pi C 2 0 2 = (2 / 3 : ℝ) * Real.pi ^ 3 ∧
      ¬ Matrix.IsDiag (chebyshevPeriodicStiffnessMatrix Real.pi C 2) ∧
      ¬ Matrix.IsDiag
        (chebyshevEvenSubmatrix (M := 1) (chebyshevPeriodicStiffnessMatrix Real.pi C 2)) := by
  intro C
  have hwrap_per : Function.Periodic (fun z : ℝ ↦ shiftedChebyshevPoly 2 (periodicWrap2Pi z))
      (2 * Real.pi) := fun z ↦ by
    simp only [periodicWrap2Pi]
    rw [show z + 2 * Real.pi = z + (1 : ℤ) • (2 * Real.pi) by simp, toIcoMod_add_zsmul]
  have hper_int : ∀ x : ℝ, wrappedPeriodicPeridynamicOp Real.pi C (shiftedChebyshevPoly 2) x =
      -(2 / 3 : ℝ) * Real.pi - 2 * Real.pi * shiftedChebyshevPoly 2 x := fun x ↦ by
    rw [wrappedPeriodicPeridynamicOp]; simp only [C, one_mul]
    have hi1 : IntervalIntegrable (fun y : ℝ ↦ shiftedChebyshevPoly 2 (periodicWrap2Pi (x - y)))
        volume (-Real.pi) Real.pi := by
      have hm_wrap : Measurable (fun y : ℝ ↦ periodicWrap2Pi (x - y)) := by
        rw [show (fun y : ℝ ↦ periodicWrap2Pi (x - y)) =
          fun y ↦ Int.fract ((x - y) / (2 * Real.pi)) * (2 * Real.pi) from funext fun y ↦ by
            simpa [periodicWrap2Pi] using toIcoMod_eq_fract_mul Real.two_pi_pos (x - y)]
        exact (measurable_fract.comp ((measurable_const.sub measurable_id).div_const _)).mul_const _
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
      exact (integrableOn_const (C := (1 : ℝ)) (by simp [Real.volume_Ioc] :
          volume (Set.Ioc (-Real.pi) Real.pi) ≠ ⊤)).mono'
        ((continuous_shiftedChebyshevPoly 2).measurable.comp hm_wrap).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ by
          simp only [Real.norm_eq_abs]; exact abs_shiftedChebyshevPoly_le_one 2
            (Set.Ico_subset_Icc_self (toIcoMod_mem_Ico' (hp := Real.two_pi_pos) (x - y))))
    rw [intervalIntegral.integral_sub hi1 intervalIntegrable_const, intervalIntegral.integral_const]
    have hcov : ∫ y in (-Real.pi)..Real.pi, shiftedChebyshevPoly 2 (periodicWrap2Pi (x - y)) =
        ∫ z in (0 : ℝ)..(2 * Real.pi), shiftedChebyshevPoly 2 z := by
      rw [intervalIntegral.integral_comp_sub_left
          (fun z ↦ shiftedChebyshevPoly 2 (periodicWrap2Pi z)) x,
        show x - -Real.pi = (x - Real.pi) + 2 * Real.pi by ring,
        hwrap_per.intervalIntegral_add_eq (x - Real.pi) 0, zero_add]
      refine intervalIntegral.integral_congr_ae ?_; rw [ae_iff]
      exact measure_mono_null (t := ({2 * Real.pi} : Set ℝ)) (fun z hz ↦ by
        simp only [Set.mem_ofPred_eq, not_imp,
          Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hz
        by_contra hne; exact hz.2 (congr_arg (shiftedChebyshevPoly 2) (by
          rw [periodicWrap2Pi, (toIcoMod_eq_self Real.two_pi_pos).mpr
            ⟨hz.1.1.le, by linarith [lt_of_le_of_ne hz.1.2 hne]⟩]))) (by simp)
    rw [hcov, integral_shiftedChebyshevPoly_two, smul_eq_mul]; ring
  have hentry : chebyshevPeriodicStiffnessMatrix Real.pi C 2 0 2 = (2 / 3 : ℝ) * Real.pi ^ 3 := by
    rw [chebyshevPeriodicStiffnessMatrix, Matrix.of_apply]
    have h2val : ((2 : Fin 3) : ℕ) = 2 := rfl
    simp only [Fin.val_zero, h2val, shiftedChebyshevPoly_zero, mul_one]
    rw [intervalIntegral.integral_congr fun x _ ↦ show (-wrappedPeriodicPeridynamicOp Real.pi C
      (shiftedChebyshevPoly 2) x) * shiftedChebyshevWeight x =
        ((2 / 3 : ℝ) * Real.pi + (2 * Real.pi) * shiftedChebyshevPoly 2 x) *
          shiftedChebyshevWeight x from by rw [hper_int x]; ring,
      integral_const_add_T2_mul_weight]; ring
  refine ⟨hentry, fun hdiag ↦ ?_, fun hdiag ↦ ?_⟩
  · have h02 := hdiag (by decide : (0 : Fin 3) ≠ 2); dsimp only at h02; rw [hentry] at h02
    linarith [mul_pos (by norm_num : (0 : ℝ) < 2 / 3) (pow_pos Real.pi_pos 3)]
  · have h01 := hdiag (by decide : (0 : Fin 2) ≠ 1)
    simp only [chebyshevEvenSubmatrix, Matrix.of_apply, Fin.val_zero, Fin.val_one, mul_zero,
      mul_one] at h01
    change chebyshevPeriodicStiffnessMatrix Real.pi C 2 0 2 = 0 at h01; rw [hentry] at h01
    linarith [mul_pos (by norm_num : (0 : ℝ) < 2 / 3) (pow_pos Real.pi_pos 3)]
theorem not_isDiag_chebyshevPaperStiffnessMatrix :
    let δ : ℝ := 1 / 2; let C := compactQuarticMicromodulus δ
    0 < chebyshevPaperStiffnessMatrix δ C 2 2 0 ∧
      ¬ Matrix.IsDiag (chebyshevPaperStiffnessMatrix δ C 2) := by
  intro δ C; have hδ_pos : 0 < δ := by norm_num [δ]
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hδ2pi : δ ≤ 2 * Real.pi := by dsimp [δ]; linarith
  obtain ⟨hgam_le, hgam_eq_int, hgam_lt⟩ :=
    quartic_chebyshevGamma_zero_props hδ_pos (by dsimp [δ]; linarith)
  have hC_bdd := compactQuarticMicromodulus_bdd_one hδ_pos.le (by norm_num [δ])
  let β : ℝ := ∫ y in (-δ)..δ, C y
  have hT2_left : ∀ x ∈ Set.Icc (0 : ℝ) δ, 0 < shiftedChebyshevPoly 2 x := fun x hx ↦ by
    have hx_le : x ≤ 1 / 2 := hx.2
    rw [shiftedChebyshevPoly_two,
      show ((x - Real.pi) / Real.pi) ^ 2 = ((Real.pi - x) / Real.pi) ^ 2 by ring]
    have h1 : (Real.pi - x) / Real.pi > 5 / 6 := (lt_div_iff₀ Real.pi_pos).mpr (by linarith)
    nlinarith
  have hT2_right : ∀ x ∈ Set.Icc (2 * Real.pi - δ) (2 * Real.pi),
      0 < shiftedChebyshevPoly 2 x := fun x hx ↦ by
    have hx_ge : 2 * Real.pi - 1 / 2 ≤ x := hx.1; rw [shiftedChebyshevPoly_two]
    have h1 : (x - Real.pi) / Real.pi > 5 / 6 := (lt_div_iff₀ Real.pi_pos).mpr (by linarith)
    nlinarith
  have hint_T2_beta : ∫ x in (0 : ℝ)..(2 * Real.pi),
      shiftedChebyshevWeight x * shiftedChebyshevPoly 2 x * β = 0 := by
    have h02 := integral_shiftedChebyshevPoly_mul_weight 0 2
    simp only [shiftedChebyshevPoly_zero, one_mul, show ¬(0 = 2) by decide, ↓reduceIte] at h02
    rw [intervalIntegral.integral_mul_const, show (∫ x in (0 : ℝ)..(2 * Real.pi),
      shiftedChebyshevWeight x * shiftedChebyshevPoly 2 x) = ∫ x in (0 : ℝ)..(2 * Real.pi),
      shiftedChebyshevPoly 2 x * shiftedChebyshevWeight x from intervalIntegral.integral_congr
        fun _ _ ↦ mul_comm _ _, h02, zero_mul]
  have hi_gam := intervalIntegrable_gamma_mul_weight δ
    (continuous_compactQuarticMicromodulus δ).aestronglyMeasurable hC_bdd 0 2
  have hi_beta : IntervalIntegrable
      (fun x ↦ shiftedChebyshevWeight x * shiftedChebyshevPoly 2 x * β) volume 0 (2 * Real.pi) :=
    ((intervalIntegrable_shiftedChebyshevPoly_mul_weight 0 2).congr_ae
      (Filter.Eventually.of_forall fun _ ↦ by simp [mul_comm])).mul_const β
  have hpos_entry : 0 < chebyshevPaperStiffnessMatrix δ C 2 2 0 := by
    rw [chebyshevPaperStiffnessMatrix_apply]
    have h2val : ((2 : Fin 3) : ℕ) = 2 := rfl
    simp only [Fin.val_zero, h2val, show ¬((0 : Fin 3) = 2) by decide, ↓reduceIte, add_zero]
    have hrew : -(∫ x in (0 : ℝ)..(2 * Real.pi),
          shiftedChebyshevWeight x * shiftedChebyshevPoly 2 x * chebyshevGamma δ C 0 x) =
        ∫ x in (0 : ℝ)..(2 * Real.pi), shiftedChebyshevWeight x * (shiftedChebyshevPoly 2 x *
          (β - chebyshevGamma δ C 0 x)) := by
      have hsub := intervalIntegral.integral_sub hi_beta hi_gam
      have hc : ∫ x in (0 : ℝ)..(2 * Real.pi), (shiftedChebyshevWeight x *
            shiftedChebyshevPoly 2 x * β - shiftedChebyshevWeight x * shiftedChebyshevPoly 2 x *
            chebyshevGamma δ C 0 x) =
          ∫ x in (0 : ℝ)..(2 * Real.pi), shiftedChebyshevWeight x * (shiftedChebyshevPoly 2 x *
            (β - chebyshevGamma δ C 0 x)) := intervalIntegral.integral_congr fun _ _ ↦ by ring
      linarith [hint_T2_beta, hsub, hc]
    rw [hrew]; refine integral_weight_mul_pos_of_nonneg hδ_pos hδ2pi
      ((hi_beta.sub hi_gam).congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring))
      (fun x hx ↦ ?_) (fun x hx ↦ mul_pos (hT2_left x ⟨hx.1.le, hx.2.le⟩)
        (sub_pos.mpr (hgam_lt x hx)))
    rcases lt_or_ge x δ with hlt | hge
    · exact mul_nonneg (hT2_left x ⟨hx.1.le, hlt.le⟩).le
        (sub_nonneg.mpr (hgam_le x ⟨hx.1.le, hx.2.le⟩))
    · rcases le_or_gt x (2 * Real.pi - δ) with hle | hgt
      · rw [hgam_eq_int x ⟨hge, hle⟩, sub_self, mul_zero]
      · exact mul_nonneg (hT2_right x ⟨hgt.le, hx.2.le⟩).le
          (sub_nonneg.mpr (hgam_le x ⟨hx.1.le, hx.2.le⟩))
  exact ⟨hpos_entry, fun hdiag ↦ by linarith [hdiag (by decide : (2 : Fin 3) ≠ 0)]⟩

end Papers.arxiv_2105_14483
end
