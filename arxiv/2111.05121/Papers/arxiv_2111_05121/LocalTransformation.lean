module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Petr N. Vabishchevich (P.N. Vabishchevich), "Approximate solution of the Cauchy problem for a
first-order integrodifferential equation with solution derivative memory", arXiv:2111.05121
(2021-11-09), https://arxiv.org/abs/2111.05121. Original paper copyright (c) 2021 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2111_05121.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local Exponential-Sum Transformation and Energy Stability

Formalization of the transformation of the nonlocal Cauchy problem with solution-derivative memory
and an exponential-sum kernel into a weakly coupled system of local evolution equations, its
symmetric block-operator Cauchy formulation in $H \oplus H^m$, a priori energy stability estimates
in general real Hilbert spaces (without finite-dimensionality assumptions), and the reduction of
generalized kernels with constant and $\delta$-function terms.

## Main declarations

* `Papers.arxiv_2111_05121.expSumKernel_halanay`,
  `Papers.arxiv_2111_05121.isPositiveTypeKernel_expSumKernel_of_pos`:
  Halanay's criterion ($k \ge 0$, $k' \le 0$, $k'' \ge 0$) and positive-type property for the
  exponential-sum kernel $\tilde{k}(t) = \sum_i a_i e^{-b_i t}$ with $a_i > 0, b_i > 0$.
* `Papers.arxiv_2111_05121.hasDerivWithinAt_auxMemoryFunc_Icc`,
  `Papers.arxiv_2111_05121.eq_auxMemoryFunc_of_ode_Icc`,
  `Papers.arxiv_2111_05121.isDerivativeMemorySolOn_iff_exists_isLocalAuxSystemOn`,
  `Papers.arxiv_2111_05121.isDerivativeMemorySol_iff_exists_isLocalAuxSystem`:
  exact variation-of-constants calculus, linear ODE uniqueness, and equivalence between the
  nonlocal integrodifferential Cauchy problem and the local auxiliary system on `[0, T]` ($T > 0$)
  and `[0, ∞)`.
* `Papers.arxiv_2111_05121.isLocalAuxSystemOn_iff_isLocalTransformedSystemOn`,
  `Papers.arxiv_2111_05121.isLocalAuxSystem_iff_isLocalTransformedSystem`:
  symmetric local transformation equivalence under $b_i \ne 0$.
* `Papers.arxiv_2111_05121.isVectorCauchySolOn_blockVec_iff`,
  `Papers.arxiv_2111_05121.isVectorCauchySolOn_iff_isLocalTransformedSystemOn`,
  `Papers.arxiv_2111_05121.isVectorCauchySol_blockVec_iff`,
  `Papers.arxiv_2111_05121.isVectorCauchySol_iff_isLocalTransformedSystem`:
  block-vector calculus and equivalence between the transformed local system and the vector
  Cauchy problem $\mathbf{B}\mathbf{v}' + \mathbf{A}\mathbf{v} = \mathbf{f}$ in
  `DirectSumSpace H m`.
* `Papers.arxiv_2111_05121.vectorCauchySolOn_energy_le`,
  `Papers.arxiv_2111_05121.vectorCauchySol_energy_le`,
  `Papers.arxiv_2111_05121.localTransformedSystemOn_energy_le`,
  `Papers.arxiv_2111_05121.localTransformedSystem_energy_le`,
  `Papers.arxiv_2111_05121.localAuxSystemOn_energy_le`,
  `Papers.arxiv_2111_05121.derivativeMemorySolOn_expSumKernel_energy_le`:
  repaired vector Cauchy energy estimate and componentwise energy stability estimate for the local
  and nonlocal Cauchy problems, with automatic continuity of $f$ on $(0, T]$.
* `Papers.arxiv_2111_05121.generalizedExpSumSolOn_iff_shifted`,
  `Papers.arxiv_2111_05121.generalizedExpSumSolOn_iff_exists_localTransformed`,
  `Papers.arxiv_2111_05121.generalizedExpSumSolOn_iff_vectorCauchySolOn`,
  `Papers.arxiv_2111_05121.generalizedExpSumSolOn_energy_le`:
  repaired shift reduction ($B \mapsto B + \gamma_2 C$, $A \mapsto A + \gamma_1 C$,
  $f(t) \mapsto f(t) + \gamma_1 C u_0$) for generalized kernels
  $\gamma_1 + \gamma_2 \delta(t) + \tilde{k}(t)$ and its energy stability estimate.

## Source correspondence

Corresponds to Section 3 of `arXiv:2111.05121v1` (`atxiv.tex`, lines 185–345):
* Equations `(3.1)`–`(3.2)` & `(2.5)`: `expSumKernel_halanay`,
  `isPositiveTypeKernel_expSumKernel_of_pos`.
* Equations `(3.3)`–`(3.7)`: `isDerivativeMemorySolOn_iff_exists_isLocalAuxSystemOn`,
  `isDerivativeMemorySol_iff_exists_isLocalAuxSystem`.
* Equations `(3.5)`–`(3.8)`: `isLocalAuxSystemOn_iff_isLocalTransformedSystemOn`,
  `isLocalAuxSystem_iff_isLocalTransformedSystem`.
* Equations `(3.6)`–`(3.8)` $\leftrightarrow$ `(3.10)`–`(3.12)`:
  `isVectorCauchySolOn_blockVec_iff`, `isVectorCauchySolOn_iff_isLocalTransformedSystemOn`,
  `isVectorCauchySol_blockVec_iff`, `isVectorCauchySol_iff_isLocalTransformedSystem`.
* Theorem 2 (`(3.9)`) & `(3.13)`–`(3.14)`: `vectorCauchySolOn_energy_le`,
  `localTransformedSystemOn_energy_le`, `localAuxSystemOn_energy_le`,
  `derivativeMemorySolOn_expSumKernel_energy_le`.
* Generalized kernel `(3.15)` & `(2.7)`–`(2.8)`: `generalizedExpSumSolOn_iff_shifted`,
  `generalizedExpSumSolOn_iff_exists_localTransformed`,
  `generalizedExpSumSolOn_iff_vectorCauchySolOn`, `generalizedExpSumSolOn_energy_le`.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped InnerProductSpace Interval Topology

namespace Papers.arxiv_2111_05121

/-! ### 1. Exponential-Sum Kernel Positivity -/

section ExpSumKernelPositivity

private lemma hasDerivAt_exp_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (c * t)) (Real.exp (c * x) * c) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c x := by
    simpa using (hasDerivAt_id x).const_mul c
  exact hlin.exp

/-- First derivative of the exponential-sum kernel `expSumKernel m a b`:
`HasDerivAt (expSumKernel m a b) (∑ i, -(a i * b i) * exp (-b i * t)) t`. -/
theorem hasDerivAt_expSumKernel (m : ℕ) (a b : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (expSumKernel m a b) (∑ i : Fin m, -(a i * b i) * Real.exp (-b i * t)) t := by
  have hfun : expSumKernel m a b = fun x ↦ ∑ i : Fin m, a i * Real.exp (-b i * x) :=
    funext fun x ↦ expSumKernel_apply m a b x
  rw [hfun]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  convert (hasDerivAt_exp_mul (-b i) t).const_mul (a i) using 1; ring

/-- Explicit formula for `deriv (expSumKernel m a b) t`. -/
theorem deriv_expSumKernel (m : ℕ) (a b : Fin m → ℝ) (t : ℝ) :
    deriv (expSumKernel m a b) t = ∑ i : Fin m, -(a i * b i) * Real.exp (-b i * t) :=
  (hasDerivAt_expSumKernel m a b t).deriv

/-- Second derivative of `expSumKernel m a b`:
`HasDerivAt (deriv (expSumKernel m a b)) (∑ i, a i * b i ^ 2 * exp (-b i * t)) t`. -/
theorem hasDerivAt_deriv_expSumKernel (m : ℕ) (a b : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (deriv (expSumKernel m a b))
      (∑ i : Fin m, a i * b i ^ 2 * Real.exp (-b i * t)) t := by
  have hfun : deriv (expSumKernel m a b) =
      fun x ↦ ∑ i : Fin m, -(a i * b i) * Real.exp (-b i * x) :=
    funext fun x ↦ deriv_expSumKernel m a b x
  rw [hfun]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  convert (hasDerivAt_exp_mul (-b i) t).const_mul (-(a i * b i)) using 1; ring

/-- Explicit formula for `iteratedDeriv 2 (expSumKernel m a b) t`. -/
theorem iteratedDeriv_two_expSumKernel (m : ℕ) (a b : Fin m → ℝ) (t : ℝ) :
    iteratedDeriv 2 (expSumKernel m a b) t =
      ∑ i : Fin m, a i * b i ^ 2 * Real.exp (-b i * t) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_expSumKernel m a b t).deriv

/-- Smoothness (`ContDiff ℝ n`) of the exponential-sum kernel `expSumKernel m a b`. -/
theorem contDiff_expSumKernel (m : ℕ) (a b : Fin m → ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (expSumKernel m a b) := by
  have hfun : expSumKernel m a b = fun x ↦ ∑ i : Fin m, a i * Real.exp (-b i * x) :=
    funext fun x ↦ expSumKernel_apply m a b x
  rw [hfun]
  refine ContDiff.sum fun i _ ↦ ?_
  exact contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)

/-- Continuity of the exponential-sum kernel `expSumKernel m a b`. -/
theorem continuous_expSumKernel (m : ℕ) (a b : Fin m → ℝ) :
    Continuous (expSumKernel m a b) :=
  (contDiff_expSumKernel m a b 0).continuous

/-- Halanay's conditions for `expSumKernel m a b` under `∀ i, 0 < a i` and `∀ i, 0 < b i`:
local `L¹` integrability on `(0, T]`, `C²` smoothness on `(0, ∞)`, and `k ≥ 0`, `k' ≤ 0`, `k'' ≥ 0`
on `(0, ∞)`. -/
theorem expSumKernel_halanay {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    (∀ T > 0, MeasureTheory.IntegrableOn (expSumKernel m a b) (Set.Ioc 0 T)) ∧
      ContDiffOn ℝ 2 (expSumKernel m a b) (Set.Ioi 0) ∧
      ∀ t > 0, 0 ≤ expSumKernel m a b t ∧
        deriv (expSumKernel m a b) t ≤ 0 ∧
        0 ≤ iteratedDeriv 2 (expSumKernel m a b) t := by
  have hcd : ContDiff ℝ 2 (expSumKernel m a b) := contDiff_expSumKernel m a b 2
  refine ⟨fun T _ ↦ ?_, hcd.contDiffOn, fun t _ ↦ ⟨?_, ?_, ?_⟩⟩
  · exact hcd.continuous.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  · rw [expSumKernel_apply]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i).le (Real.exp_pos _).le
  · rw [deriv_expSumKernel]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_pos (ha i) (hb i)).le)
      (Real.exp_pos _).le
  · rw [iteratedDeriv_two_expSumKernel]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (ha i).le (sq_nonneg _)) (Real.exp_pos _).le

/-- Under `∀ i, 0 < a i` and `∀ i, 0 < b i`, `expSumKernel m a b` is a positive-type Volterra
convolution kernel on `(0, ∞)`. -/
theorem isPositiveTypeKernel_expSumKernel_of_pos {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    MeasureTheory.IsPositiveTypeKernel (expSumKernel m a b) :=
  isPositiveTypeKernel_expSumKernel (fun i ↦ (ha i).le) (fun i ↦ (hb i).le)

end ExpSumKernelPositivity

/-! ### 2. Exact Variation-of-Constants ODE Equivalence -/

section VariationOfConstants

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- At `t = 0`, the auxiliary memory integral vanishes: `auxMemoryFunc β v S 0 = 0`. -/
theorem auxMemoryFunc_zero (β : ℝ) (v : ℝ → H) (S : Set ℝ) :
    auxMemoryFunc β v S 0 = 0 := by
  rw [auxMemoryFunc_apply, intervalIntegral.integral_same]

/-- Factorization of `auxMemoryFunc`: `auxMemoryFunc β v S t` equals
`exp (-β * t) • ∫ s in 0..t, exp (β * s) • derivWithin v S s`. -/
theorem auxMemoryFunc_eq_exp_smul_integral (β : ℝ) (v : ℝ → H) (S : Set ℝ) (t : ℝ) :
    auxMemoryFunc β v S t =
      Real.exp (-β * t) • ∫ s in (0 : ℝ)..t, Real.exp (β * s) • derivWithin v S s := by
  rw [auxMemoryFunc_apply, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← mul_smul, ← Real.exp_add]
  congr 2
  ring

private lemma continuousOn_exp_smul_derivWithin {v : ℝ → H} {S : Set ℝ} {T : ℝ} (β : ℝ)
    (hv' : ContinuousOn (derivWithin v S) (Set.Icc 0 T)) :
    ContinuousOn (fun s ↦ Real.exp (β * s) • derivWithin v S s) (Set.Icc 0 T) :=
  (Continuous.continuousOn (by fun_prop)).smul hv'

section CompleteODEUniqueness

variable [CompleteSpace H]

private lemma integral_hasDerivWithinAt_Icc_exp {g : ℝ → H} {T t : ℝ}
    (hg_cont : ContinuousOn g (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun x ↦ ∫ s in (0 : ℝ)..x, g s) (g t) (Set.Icc 0 T) t := by
  have hfact : Fact (t ∈ Set.Icc 0 T) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hg_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    (hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
    (hg_cont t ht)

/-- On `[0, T]`, if `derivWithin v (Set.Icc 0 T)` is continuous on `[0, T]`, then
`auxMemoryFunc β v (Set.Icc 0 T)` has derivative within `[0, T]` at every `t ∈ [0, T]` equal to
`derivWithin v (Set.Icc 0 T) t - β • auxMemoryFunc β v (Set.Icc 0 T) t`. -/
theorem hasDerivWithinAt_auxMemoryFunc_Icc {v : ℝ → H} {T : ℝ}
    (hv' : ContinuousOn (derivWithin v (Set.Icc 0 T)) (Set.Icc 0 T))
    (β : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (auxMemoryFunc β v (Set.Icc 0 T))
      (derivWithin v (Set.Icc 0 T) t - β • auxMemoryFunc β v (Set.Icc 0 T) t)
      (Set.Icc 0 T) t := by
  let g : ℝ → H := fun s ↦ Real.exp (β * s) • derivWithin v (Set.Icc 0 T) s
  let G : ℝ → H := fun x ↦ ∫ s in (0 : ℝ)..x, g s
  have hg_cont : ContinuousOn g (Set.Icc 0 T) := continuousOn_exp_smul_derivWithin β hv'
  have hG_deriv : HasDerivWithinAt G (g t) (Set.Icc 0 T) t :=
    integral_hasDerivWithinAt_Icc_exp hg_cont ht
  have hexp_deriv : HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-β * x))
      (Real.exp (-β * t) * (-β)) (Set.Icc 0 T) t :=
    (hasDerivAt_exp_mul (-β) t).hasDerivWithinAt
  have hprod := hexp_deriv.smul hG_deriv
  have hval_eq : Real.exp (-β * t) • g t + (Real.exp (-β * t) * (-β)) • G t =
      derivWithin v (Set.Icc 0 T) t - β • auxMemoryFunc β v (Set.Icc 0 T) t := by
    have hG_eq : Real.exp (-β * t) • G t = auxMemoryFunc β v (Set.Icc 0 T) t :=
      (auxMemoryFunc_eq_exp_smul_integral β v (Set.Icc 0 T) t).symm
    have hexp_cancel : Real.exp (-β * t) * Real.exp (β * t) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    have hterm1 : Real.exp (-β * t) • g t = derivWithin v (Set.Icc 0 T) t := by
      dsimp only [g]; rw [smul_smul, hexp_cancel, one_smul]
    have hterm2 : (Real.exp (-β * t) * (-β)) • G t = -(β • auxMemoryFunc β v (Set.Icc 0 T) t) := by
      rw [mul_comm (Real.exp (-β * t)) (-β), neg_mul, neg_smul, mul_smul, hG_eq]
    rw [hterm1, hterm2, sub_eq_add_neg]
  have hfun_eq : (fun x ↦ Real.exp (-β * x) • G x) = auxMemoryFunc β v (Set.Icc 0 T) :=
    funext fun x ↦ (auxMemoryFunc_eq_exp_smul_integral β v (Set.Icc 0 T) x).symm
  rw [← hval_eq]; convert hprod using 1; exact hfun_eq.symm

/-- Differentiability of `auxMemoryFunc β v (Set.Icc 0 T)` on `Set.Icc 0 T`. -/
theorem differentiableOn_auxMemoryFunc_Icc {v : ℝ → H} {T : ℝ}
    (hv' : ContinuousOn (derivWithin v (Set.Icc 0 T)) (Set.Icc 0 T)) (β : ℝ) :
    DifferentiableOn ℝ (auxMemoryFunc β v (Set.Icc 0 T)) (Set.Icc 0 T) := fun _ ht ↦
  (hasDerivWithinAt_auxMemoryFunc_Icc hv' β ht).differentiableWithinAt

/-- Exact formula for `derivWithin (auxMemoryFunc β v (Set.Icc 0 T)) (Set.Icc 0 T) t` when
`0 < T` and `t ∈ Set.Icc 0 T`. -/
theorem derivWithin_auxMemoryFunc_Icc {v : ℝ → H} {T : ℝ} (hT : 0 < T)
    (hv' : ContinuousOn (derivWithin v (Set.Icc 0 T)) (Set.Icc 0 T))
    (β : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    derivWithin (auxMemoryFunc β v (Set.Icc 0 T)) (Set.Icc 0 T) t =
      derivWithin v (Set.Icc 0 T) t - β • auxMemoryFunc β v (Set.Icc 0 T) t :=
  (hasDerivWithinAt_auxMemoryFunc_Icc hv' β ht).derivWithin (uniqueDiffOn_Icc hT t ht)

/-- Continuity of `derivWithin (auxMemoryFunc β v (Set.Icc 0 T)) (Set.Icc 0 T)` on `[0, T]`
when `0 < T`. -/
theorem continuousOn_derivWithin_auxMemoryFunc_Icc {v : ℝ → H} {T : ℝ} (hT : 0 < T)
    (hv' : ContinuousOn (derivWithin v (Set.Icc 0 T)) (Set.Icc 0 T)) (β : ℝ) :
    ContinuousOn (derivWithin (auxMemoryFunc β v (Set.Icc 0 T)) (Set.Icc 0 T))
      (Set.Icc 0 T) := by
  have hcont_w : ContinuousOn (auxMemoryFunc β v (Set.Icc 0 T)) (Set.Icc 0 T) :=
    (differentiableOn_auxMemoryFunc_Icc hv' β).continuousOn
  refine (hv'.sub ((continuousOn_const (c := β)).smul hcont_w)).congr fun t ht ↦ ?_
  exact derivWithin_auxMemoryFunc_Icc hT hv' β ht

/-- Linear ODE satisfied by `auxMemoryFunc β v (Set.Icc 0 T)` on `[0, T]` when `0 < T`:
`w'(t) + β • w(t) - v'(t) = 0`. -/
theorem derivWithin_auxMemoryFunc_ode_Icc {v : ℝ → H} {T : ℝ} (hT : 0 < T)
    (hv' : ContinuousOn (derivWithin v (Set.Icc 0 T)) (Set.Icc 0 T))
    (β : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    derivWithin (auxMemoryFunc β v (Set.Icc 0 T)) (Set.Icc 0 T) t +
      β • auxMemoryFunc β v (Set.Icc 0 T) t - derivWithin v (Set.Icc 0 T) t = 0 := by
  rw [derivWithin_auxMemoryFunc_Icc hT hv' β ht]; abel

private lemma Icc_add_one_mem_nhdsWithin_Ici (t : ℝ) :
    Set.Icc (0 : ℝ) (t + 1) ∈ 𝓝[Set.Ici 0] t :=
  Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds (lt_add_one t)))
    fun _ hs ↦ ⟨hs.1, hs.2.le⟩

omit [CompleteSpace H] in
/-- Agreement of finite-horizon and half-line auxiliary memory integrals on `[0, T]` when `0 < T`
and `v` is differentiable on `[0, ∞)`. -/
theorem auxMemoryFunc_Icc_eq_Ici {v : ℝ → H} {T : ℝ} (hT : 0 < T)
    (hv : DifferentiableOn ℝ v (Set.Ici 0)) (β : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    auxMemoryFunc β v (Set.Icc 0 T) t = auxMemoryFunc β v (Set.Ici 0) t := by
  simp only [auxMemoryFunc_apply]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht.1] at hs; rw [derivWithin_Icc_eq_Ici hT hv ⟨hs.1, hs.2.trans ht.2⟩]

/-- Half-line derivative within `[0, ∞)` of `auxMemoryFunc β v (Set.Ici 0)`. -/
theorem hasDerivWithinAt_auxMemoryFunc_Ici {v : ℝ → H}
    (hv : DifferentiableOn ℝ v (Set.Ici 0))
    (hv' : ContinuousOn (derivWithin v (Set.Ici 0)) (Set.Ici 0))
    (β : ℝ) {t : ℝ} (ht : t ∈ Set.Ici 0) :
    HasDerivWithinAt (auxMemoryFunc β v (Set.Ici 0))
      (derivWithin v (Set.Ici 0) t - β • auxMemoryFunc β v (Set.Ici 0) t) (Set.Ici 0) t := by
  let T : ℝ := t + 1
  have hT : 0 < T := by dsimp only [T]; linarith [Set.mem_Ici.mp ht]
  have ht_Icc : t ∈ Set.Icc 0 T := ⟨Set.mem_Ici.mp ht, (lt_add_one t).le⟩
  have hv'_Icc : ContinuousOn (derivWithin v (Set.Icc 0 T)) (Set.Icc 0 T) :=
    (hv'.mono Set.Icc_subset_Ici_self).congr fun s hs ↦ derivWithin_Icc_eq_Ici hT hv hs
  have h_Icc := hasDerivWithinAt_auxMemoryFunc_Icc hv'_Icc β ht_Icc
  rw [derivWithin_Icc_eq_Ici hT hv ht_Icc, auxMemoryFunc_Icc_eq_Ici hT hv β ht_Icc] at h_Icc
  have h_eq : Set.EqOn (auxMemoryFunc β v (Set.Ici 0)) (auxMemoryFunc β v (Set.Icc 0 T))
      (Set.Icc 0 T) := fun s hs ↦ (auxMemoryFunc_Icc_eq_Ici hT hv β hs).symm
  exact (h_Icc.congr h_eq (h_eq ht_Icc)).mono_of_mem_nhdsWithin (Icc_add_one_mem_nhdsWithin_Ici t)

/-- Differentiability of `auxMemoryFunc β v (Set.Ici 0)` on `Set.Ici 0`. -/
theorem differentiableOn_auxMemoryFunc_Ici {v : ℝ → H}
    (hv : DifferentiableOn ℝ v (Set.Ici 0))
    (hv' : ContinuousOn (derivWithin v (Set.Ici 0)) (Set.Ici 0)) (β : ℝ) :
    DifferentiableOn ℝ (auxMemoryFunc β v (Set.Ici 0)) (Set.Ici 0) := fun _ ht ↦
  (hasDerivWithinAt_auxMemoryFunc_Ici hv hv' β ht).differentiableWithinAt

/-- Exact formula for `derivWithin (auxMemoryFunc β v (Set.Ici 0)) (Set.Ici 0) t` for
`t ∈ Set.Ici 0`. -/
theorem derivWithin_auxMemoryFunc_Ici {v : ℝ → H}
    (hv : DifferentiableOn ℝ v (Set.Ici 0))
    (hv' : ContinuousOn (derivWithin v (Set.Ici 0)) (Set.Ici 0))
    (β : ℝ) {t : ℝ} (ht : t ∈ Set.Ici 0) :
    derivWithin (auxMemoryFunc β v (Set.Ici 0)) (Set.Ici 0) t =
      derivWithin v (Set.Ici 0) t - β • auxMemoryFunc β v (Set.Ici 0) t :=
  (hasDerivWithinAt_auxMemoryFunc_Ici hv hv' β ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- Continuity of `derivWithin (auxMemoryFunc β v (Set.Ici 0)) (Set.Ici 0)` on `Set.Ici 0`. -/
theorem continuousOn_derivWithin_auxMemoryFunc_Ici {v : ℝ → H}
    (hv : DifferentiableOn ℝ v (Set.Ici 0))
    (hv' : ContinuousOn (derivWithin v (Set.Ici 0)) (Set.Ici 0)) (β : ℝ) :
    ContinuousOn (derivWithin (auxMemoryFunc β v (Set.Ici 0)) (Set.Ici 0)) (Set.Ici 0) := by
  have hcont_w : ContinuousOn (auxMemoryFunc β v (Set.Ici 0)) (Set.Ici 0) :=
    (differentiableOn_auxMemoryFunc_Ici hv hv' β).continuousOn
  exact (hv'.sub ((continuousOn_const (c := β)).smul hcont_w)).congr fun t ht ↦
    derivWithin_auxMemoryFunc_Ici hv hv' β ht

/-- Half-line linear ODE satisfied by `auxMemoryFunc β v (Set.Ici 0)` for `t ∈ Set.Ici 0`. -/
theorem derivWithin_auxMemoryFunc_ode_Ici {v : ℝ → H}
    (hv : DifferentiableOn ℝ v (Set.Ici 0))
    (hv' : ContinuousOn (derivWithin v (Set.Ici 0)) (Set.Ici 0))
    (β : ℝ) {t : ℝ} (ht : t ∈ Set.Ici 0) :
    derivWithin (auxMemoryFunc β v (Set.Ici 0)) (Set.Ici 0) t +
      β • auxMemoryFunc β v (Set.Ici 0) t - derivWithin v (Set.Ici 0) t = 0 := by
  rw [derivWithin_auxMemoryFunc_Ici hv hv' β ht]; abel

/-- **Converse uniqueness on `[0, T]`**: any function `w : ℝ → H` differentiable on `[0, T]` with
`w 0 = 0` solving `w'(t) + β • w(t) - v'(t) = 0` on `(0, T]` equals
`auxMemoryFunc β v (Set.Icc 0 T)` everywhere on `[0, T]`. -/
theorem eq_auxMemoryFunc_of_ode_Icc {v w : ℝ → H} {T β : ℝ}
    (hv' : ContinuousOn (derivWithin v (Set.Icc 0 T)) (Set.Icc 0 T))
    (hw_diff : DifferentiableOn ℝ w (Set.Icc 0 T)) (hw0 : w 0 = 0)
    (hw_ode : ∀ t ∈ Set.Ioc 0 T,
      derivWithin w (Set.Icc 0 T) t + β • w t - derivWithin v (Set.Icc 0 T) t = 0)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    w t = auxMemoryFunc β v (Set.Icc 0 T) t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hw0, auxMemoryFunc_zero]
  · let g : ℝ → H := fun s ↦ Real.exp (β * s) • derivWithin v (Set.Icc 0 T) s
    let φ : ℝ → H := fun s ↦ Real.exp (β * s) • w s
    have hφ_cont : ContinuousOn φ (Set.Icc 0 t) :=
      (Continuous.continuousOn (by fun_prop)).smul
        (hw_diff.continuousOn.mono (Set.Icc_subset_Icc_right ht.2))
    have hφ_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt φ (g s) s := by
      intro s hs
      have hs_Icc : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hs_Ioc : s ∈ Set.Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
      have hnhds : Set.Icc 0 T ∈ 𝓝 s := Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)
      have hw_at : HasDerivAt w (derivWithin w (Set.Icc 0 T) s) s :=
        (hw_diff s hs_Icc).hasDerivWithinAt.hasDerivAt hnhds
      have hprod := (hasDerivAt_exp_mul β s).smul hw_at
      have hode_s : derivWithin w (Set.Icc 0 T) s + β • w s = derivWithin v (Set.Icc 0 T) s :=
        sub_eq_zero.mp (hw_ode s hs_Ioc)
      have hrhs : Real.exp (β * s) • derivWithin w (Set.Icc 0 T) s +
          (Real.exp (β * s) * β) • w s = g s := by
        rw [mul_smul, ← smul_add, hode_s]
      rw [← hrhs]; exact hprod
    have hg_int : IntervalIntegrable g volume 0 t :=
      ((continuousOn_exp_smul_derivWithin β hv').mono
        (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hφ_cont hφ_deriv hg_int
    have hφ0 : φ 0 = 0 := by simp [φ, hw0]
    rw [hφ0, sub_zero] at hftc
    rw [auxMemoryFunc_eq_exp_smul_integral, hftc]
    dsimp only [φ]
    rw [← mul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_smul]

/-- **Converse uniqueness on `[0, ∞)`**: any function `w : ℝ → H` differentiable on `[0, ∞)` with
`w 0 = 0` solving `w'(t) + β • w(t) - v'(t) = 0` for `t > 0` equals `auxMemoryFunc β v (Set.Ici 0)`
everywhere on `[0, ∞)`. -/
theorem eq_auxMemoryFunc_of_ode_Ici {v w : ℝ → H} {β : ℝ}
    (hv : DifferentiableOn ℝ v (Set.Ici 0))
    (hv' : ContinuousOn (derivWithin v (Set.Ici 0)) (Set.Ici 0))
    (hw_diff : DifferentiableOn ℝ w (Set.Ici 0)) (hw0 : w 0 = 0)
    (hw_ode : ∀ t > 0, derivWithin w (Set.Ici 0) t + β • w t - derivWithin v (Set.Ici 0) t = 0)
    {t : ℝ} (ht : t ∈ Set.Ici 0) :
    w t = auxMemoryFunc β v (Set.Ici 0) t := by
  let T : ℝ := t + 1
  have hT : 0 < T := by dsimp only [T]; linarith [Set.mem_Ici.mp ht]
  have ht_Icc : t ∈ Set.Icc 0 T := ⟨Set.mem_Ici.mp ht, (lt_add_one t).le⟩
  have hv'_Icc : ContinuousOn (derivWithin v (Set.Icc 0 T)) (Set.Icc 0 T) :=
    (hv'.mono Set.Icc_subset_Ici_self).congr fun s hs ↦ derivWithin_Icc_eq_Ici hT hv hs
  have hw_ode_Icc : ∀ s ∈ Set.Ioc 0 T,
      derivWithin w (Set.Icc 0 T) s + β • w s - derivWithin v (Set.Icc 0 T) s = 0 := by
    intro s hs
    have hs_Icc : s ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self hs
    rw [derivWithin_Icc_eq_Ici hT hw_diff hs_Icc, derivWithin_Icc_eq_Ici hT hv hs_Icc]
    exact hw_ode s hs.1
  rw [← auxMemoryFunc_Icc_eq_Ici hT hv β ht_Icc]
  exact eq_auxMemoryFunc_of_ode_Icc hv'_Icc (hw_diff.mono Set.Icc_subset_Ici_self) hw0
    hw_ode_Icc ht_Icc

/-- Kernel convolution decomposition: when `0 ≤ t` and `derivWithin v S` is continuous on
`[0, t]`, `∫ s in 0..t, expSumKernel m a b (t - s) • C (derivWithin v S s)` equals
`∑ i, a i • C (auxMemoryFunc (b i) v S t)`. -/
theorem integral_expSumKernel_smul_C_eq (C : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ)
    (v : ℝ → H) (S : Set ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hv' : ContinuousOn (derivWithin v S) (Set.Icc 0 t)) :
    (∫ s in (0 : ℝ)..t, expSumKernel m a b (t - s) • C (derivWithin v S s)) =
      ∑ i : Fin m, a i • C (auxMemoryFunc (b i) v S t) := by
  have hint_i : ∀ i : Fin m,
      IntervalIntegrable (fun s ↦ Real.exp (-b i * (t - s)) • derivWithin v S s) volume 0 t :=
    fun i ↦ ((Continuous.continuousOn (by fun_prop)).smul hv').intervalIntegrable_of_Icc ht
  have hint_term : ∀ i : Fin m, IntervalIntegrable
      (fun s ↦ a i • C (Real.exp (-b i * (t - s)) • derivWithin v S s)) volume 0 t := by
    intro i
    have hcont_i : ContinuousOn
        (fun s ↦ C (Real.exp (-b i * (t - s)) • derivWithin v S s)) (Set.Icc 0 t) :=
      C.continuous.comp_continuousOn ((Continuous.continuousOn (by fun_prop)).smul hv')
    exact (hcont_i.const_smul (a i)).intervalIntegrable_of_Icc ht
  have hcongr :
      (∫ s in (0 : ℝ)..t, expSumKernel m a b (t - s) • C (derivWithin v S s)) =
        ∫ s in (0 : ℝ)..t,
          ∑ i : Fin m, a i • C (Real.exp (-b i * (t - s)) • derivWithin v S s) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [expSumKernel_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_smul, map_smul]
  rw [hcongr, intervalIntegral.integral_finsetSum fun i _ ↦ hint_term i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_smul, C.intervalIntegral_comp_comm (hint_i i), auxMemoryFunc_apply]

/-- **Forward transformation `(3.3)–(3.4) → (3.5)–(3.7)` on `[0, T]` (`T > 0`)**:
a solution `v` of the nonlocal Cauchy problem with `expSumKernel m a b` yields a solution
`(v, fun i ↦ auxMemoryFunc (b i) v (Set.Icc 0 T))` of `IsLocalAuxSystemOn`. -/
theorem IsDerivativeMemorySolOn.isLocalAuxSystemOn {B C A : H →L[ℝ] H} {m : ℕ}
    {a b : Fin m → ℝ} {f : ℝ → H} {u₀ : H} {T : ℝ} {v : ℝ → H} (hT : 0 < T)
    (hsol : IsDerivativeMemorySolOn B C A (expSumKernel m a b) f u₀ T v) :
    IsLocalAuxSystemOn B C A m a b f u₀ T v (fun i ↦ auxMemoryFunc (b i) v (Set.Icc 0 T)) := by
  rw [isDerivativeMemorySolOn_iff] at hsol; rcases hsol with ⟨hv_diff, hv'_cont, hv0, heq⟩
  rw [isLocalAuxSystemOn_iff]
  refine ⟨hv_diff, hv'_cont, fun i ↦ differentiableOn_auxMemoryFunc_Icc hv'_cont (b i),
    fun i ↦ continuousOn_derivWithin_auxMemoryFunc_Icc hT hv'_cont (b i), hv0,
    fun i ↦ auxMemoryFunc_zero (b i) v (Set.Icc 0 T), fun t ht ↦ ?_,
    fun i t ht ↦ derivWithin_auxMemoryFunc_ode_Icc hT hv'_cont (b i) (Set.Ioc_subset_Icc_self ht)⟩
  have hconv := integral_expSumKernel_smul_C_eq C m a b v (Set.Icc 0 T) ht.1.le
    (hv'_cont.mono (Set.Icc_subset_Icc_right ht.2))
  simpa only [← hconv] using heq t ht

/-- **Converse uniqueness on `[0, T]`**: any solution `(v, vAux)` of `IsLocalAuxSystemOn` satisfies
`vAux i t = auxMemoryFunc (b i) v (Set.Icc 0 T) t` on `[0, T]`. -/
theorem IsLocalAuxSystemOn.eq_auxMemoryFunc {B C A : H →L[ℝ] H} {m : ℕ}
    {a b : Fin m → ℝ} {f : ℝ → H} {u₀ : H} {T : ℝ} {v : ℝ → H} {vAux : Fin m → ℝ → H}
    (hsol : IsLocalAuxSystemOn B C A m a b f u₀ T v vAux)
    (i : Fin m) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    vAux i t = auxMemoryFunc (b i) v (Set.Icc 0 T) t := by
  rw [isLocalAuxSystemOn_iff] at hsol; rcases hsol with ⟨_, hv'_cont, hw_diff, _, _, hw0, _, hw_ode⟩
  exact eq_auxMemoryFunc_of_ode_Icc hv'_cont (hw_diff i) (hw0 i) (hw_ode i) ht

/-- **Converse transformation `(3.5)–(3.7) → (3.3)–(3.4)` on `[0, T]`**. -/
theorem IsLocalAuxSystemOn.isDerivativeMemorySolOn {B C A : H →L[ℝ] H} {m : ℕ}
    {a b : Fin m → ℝ} {f : ℝ → H} {u₀ : H} {T : ℝ} {v : ℝ → H} {vAux : Fin m → ℝ → H}
    (hsol : IsLocalAuxSystemOn B C A m a b f u₀ T v vAux) :
    IsDerivativeMemorySolOn B C A (expSumKernel m a b) f u₀ T v := by
  have hmem : ∀ i t, t ∈ Set.Icc 0 T → vAux i t = auxMemoryFunc (b i) v (Set.Icc 0 T) t :=
    fun i _ ht ↦ hsol.eq_auxMemoryFunc i ht
  rw [isLocalAuxSystemOn_iff] at hsol; rcases hsol with ⟨hv_diff, hv'_cont, _, _, hv0, _, heq, _⟩
  rw [isDerivativeMemorySolOn_iff]
  refine ⟨hv_diff, hv'_cont, hv0, fun t ht ↦ ?_⟩
  have hconv := integral_expSumKernel_smul_C_eq C m a b v (Set.Icc 0 T) ht.1.le
    (hv'_cont.mono (Set.Icc_subset_Icc_right ht.2))
  have hsum_eq : ∑ i : Fin m, a i • C (vAux i t) =
      ∑ i : Fin m, a i • C (auxMemoryFunc (b i) v (Set.Icc 0 T) t) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hmem i t (Set.Ioc_subset_Icc_self ht)]
  rw [hconv, ← hsum_eq]; exact heq t ht

/-- **Finite-horizon equivalence `(3.3)–(3.4) ↔ (3.5)–(3.7)`** on `[0, T]` (`T > 0`). -/
theorem isDerivativeMemorySolOn_iff_exists_isLocalAuxSystemOn {B C A : H →L[ℝ] H} {m : ℕ}
    {a b : Fin m → ℝ} {f : ℝ → H} {u₀ : H} {T : ℝ} {v : ℝ → H} (hT : 0 < T) :
    IsDerivativeMemorySolOn B C A (expSumKernel m a b) f u₀ T v ↔
      ∃ vAux : Fin m → ℝ → H, IsLocalAuxSystemOn B C A m a b f u₀ T v vAux :=
  ⟨fun h ↦ ⟨_, h.isLocalAuxSystemOn hT⟩, fun ⟨_, h⟩ ↦ h.isDerivativeMemorySolOn⟩

/-- **Forward transformation `(3.3)–(3.4) → (3.5)–(3.7)` on `[0, ∞)`**. -/
theorem IsDerivativeMemorySol.isLocalAuxSystem {B C A : H →L[ℝ] H} {m : ℕ}
    {a b : Fin m → ℝ} {f : ℝ → H} {u₀ : H} {v : ℝ → H}
    (hsol : IsDerivativeMemorySol B C A (expSumKernel m a b) f u₀ v) :
    IsLocalAuxSystem B C A m a b f u₀ v (fun i ↦ auxMemoryFunc (b i) v (Set.Ici 0)) := by
  rw [isDerivativeMemorySol_iff] at hsol; rcases hsol with ⟨hv_diff, hv'_cont, hv0, heq⟩
  rw [isLocalAuxSystem_iff]
  refine ⟨hv_diff, hv'_cont, fun i ↦ differentiableOn_auxMemoryFunc_Ici hv_diff hv'_cont (b i),
    fun i ↦ continuousOn_derivWithin_auxMemoryFunc_Ici hv_diff hv'_cont (b i), hv0,
    fun i ↦ auxMemoryFunc_zero (b i) v (Set.Ici 0), fun t ht ↦ ?_,
    fun i t ht ↦ derivWithin_auxMemoryFunc_ode_Ici hv_diff hv'_cont (b i) ht.le⟩
  have hconv := integral_expSumKernel_smul_C_eq C m a b v (Set.Ici 0) ht.le
    (hv'_cont.mono Set.Icc_subset_Ici_self)
  simpa only [← hconv] using heq t ht

/-- **Converse uniqueness on `[0, ∞)`**: any solution `(v, vAux)` of `IsLocalAuxSystem` satisfies
`vAux i t = auxMemoryFunc (b i) v (Set.Ici 0) t` for all `t ∈ [0, ∞)`. -/
theorem IsLocalAuxSystem.eq_auxMemoryFunc {B C A : H →L[ℝ] H} {m : ℕ}
    {a b : Fin m → ℝ} {f : ℝ → H} {u₀ : H} {v : ℝ → H} {vAux : Fin m → ℝ → H}
    (hsol : IsLocalAuxSystem B C A m a b f u₀ v vAux)
    (i : Fin m) {t : ℝ} (ht : t ∈ Set.Ici 0) :
    vAux i t = auxMemoryFunc (b i) v (Set.Ici 0) t := by
  rw [isLocalAuxSystem_iff] at hsol
  rcases hsol with ⟨hv_diff, hv'_cont, hw_diff, _, _, hw0, _, hw_ode⟩
  exact eq_auxMemoryFunc_of_ode_Ici hv_diff hv'_cont (hw_diff i) (hw0 i) (hw_ode i) ht

/-- **Converse transformation `(3.5)–(3.7) → (3.3)–(3.4)` on `[0, ∞)`**. -/
theorem IsLocalAuxSystem.isDerivativeMemorySol {B C A : H →L[ℝ] H} {m : ℕ}
    {a b : Fin m → ℝ} {f : ℝ → H} {u₀ : H} {v : ℝ → H} {vAux : Fin m → ℝ → H}
    (hsol : IsLocalAuxSystem B C A m a b f u₀ v vAux) :
    IsDerivativeMemorySol B C A (expSumKernel m a b) f u₀ v := by
  have hmem : ∀ i t, t ∈ Set.Ici 0 → vAux i t = auxMemoryFunc (b i) v (Set.Ici 0) t :=
    fun i _ ht ↦ hsol.eq_auxMemoryFunc i ht
  rw [isLocalAuxSystem_iff] at hsol; rcases hsol with ⟨hv_diff, hv'_cont, _, _, hv0, _, heq, _⟩
  rw [isDerivativeMemorySol_iff]
  refine ⟨hv_diff, hv'_cont, hv0, fun t ht ↦ ?_⟩
  have hconv := integral_expSumKernel_smul_C_eq C m a b v (Set.Ici 0) ht.le
    (hv'_cont.mono Set.Icc_subset_Ici_self)
  have hsum_eq : ∑ i : Fin m, a i • C (vAux i t) =
      ∑ i : Fin m, a i • C (auxMemoryFunc (b i) v (Set.Ici 0) t) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hmem i t ht.le]
  rw [hconv, ← hsum_eq]; exact heq t ht

/-- **Half-line equivalence `(3.3)–(3.4) ↔ (3.5)–(3.7)`** on `[0, ∞)`. -/
theorem isDerivativeMemorySol_iff_exists_isLocalAuxSystem {B C A : H →L[ℝ] H} {m : ℕ}
    {a b : Fin m → ℝ} {f : ℝ → H} {u₀ : H} {v : ℝ → H} :
    IsDerivativeMemorySol B C A (expSumKernel m a b) f u₀ v ↔
      ∃ vAux : Fin m → ℝ → H, IsLocalAuxSystem B C A m a b f u₀ v vAux :=
  ⟨fun h ↦ ⟨_, h.isLocalAuxSystem⟩, fun ⟨_, h⟩ ↦ h.isDerivativeMemorySol⟩

end CompleteODEUniqueness

end VariationOfConstants

/-! ### 3. Symmetric Local Transformation Equivalence -/

section SymmetricLocalTransformation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma localAux_mainEq_iff_transformed (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ)
    (hb : ∀ i, b i ≠ 0) (v' v : H) (w w' : Fin m → H) (ft : H)
    (hode : ∀ i, w' i + b i • w i - v' = 0) :
    (B v' + ∑ i : Fin m, a i • C (w i) + A v = ft) ↔
      ((B + ∑ i : Fin m, (a i / b i) • C) v' -
        (∑ i : Fin m, (a i / b i) • C (w' i)) + A v = ft) := by
  have hw_eq : ∀ i : Fin m, w i = (b i)⁻¹ • v' - (b i)⁻¹ • w' i := fun i ↦ by
    have hbi : b i • w i = v' - w' i := eq_sub_of_add_eq' (sub_eq_zero.mp (hode i))
    calc w i = (b i)⁻¹ • (b i • w i) := by rw [smul_smul, inv_mul_cancel₀ (hb i), one_smul]
      _ = (b i)⁻¹ • v' - (b i)⁻¹ • w' i := by rw [hbi, smul_sub]
  have hsum_eq : ∑ i : Fin m, a i • C (w i) =
      (∑ i : Fin m, (a i / b i) • C) v' - ∑ i : Fin m, (a i / b i) • C (w' i) := by
    rw [sum_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hw_eq i, map_sub, map_smul, map_smul, smul_sub, smul_smul, smul_smul, smul_apply]
    simp only [div_eq_mul_inv]
  have hmain_eq : B v' + ∑ i : Fin m, a i • C (w i) + A v =
      (B + ∑ i : Fin m, (a i / b i) • C) v' - (∑ i : Fin m, (a i / b i) • C (w' i)) + A v := by
    rw [hsum_eq, add_apply]; abel
  rw [hmain_eq]

private lemma localSystem_iff_transformed_core {B C A : H →L[ℝ] H} {m : ℕ} {a b : Fin m → ℝ}
    (hb : ∀ i, b i ≠ 0) {S : Set ℝ} {P : ℝ → Prop} {f : ℝ → H}
    {v : ℝ → H} {vAux : Fin m → ℝ → H} :
    ((∀ t, P t → B (derivWithin v S t) + ∑ i : Fin m, a i • C (vAux i t) + A (v t) = f t) ∧
        (∀ i t, P t → derivWithin (vAux i) S t + b i • vAux i t - derivWithin v S t = 0)) ↔
      ((∀ t, P t → (B + ∑ i : Fin m, (a i / b i) • C) (derivWithin v S t) -
          (∑ i : Fin m, (a i / b i) • C (derivWithin (vAux i) S t)) + A (v t) = f t) ∧
        (∀ i t, P t → derivWithin (vAux i) S t + b i • vAux i t - derivWithin v S t = 0)) :=
  ⟨fun ⟨hm, ho⟩ ↦ ⟨fun t ht ↦ (localAux_mainEq_iff_transformed B C A m a b hb _ _ _ _ _
      (fun i ↦ ho i t ht)).mp (hm t ht), ho⟩,
    fun ⟨hm, ho⟩ ↦ ⟨fun t ht ↦ (localAux_mainEq_iff_transformed B C A m a b hb _ _ _ _ _
      (fun i ↦ ho i t ht)).mpr (hm t ht), ho⟩⟩

/-- **Finite-horizon equivalence `(3.5)–(3.7) ↔ (3.6)–(3.8)`** on `[0, T]` under `∀ i, b i ≠ 0`.
-/
theorem isLocalAuxSystemOn_iff_isLocalTransformedSystemOn {B C A : H →L[ℝ] H} {m : ℕ}
    {a b : Fin m → ℝ} (hb : ∀ i, b i ≠ 0) {f : ℝ → H} {u₀ : H} {T : ℝ}
    {v : ℝ → H} {vAux : Fin m → ℝ → H} :
    IsLocalAuxSystemOn B C A m a b f u₀ T v vAux ↔
      IsLocalTransformedSystemOn B C A m a b f u₀ T v vAux := by
  rw [isLocalAuxSystemOn_iff, isLocalTransformedSystemOn_iff]
  simp only [and_congr_right_iff]; intro _ _ _ _ _ _; exact localSystem_iff_transformed_core hb

/-- **Half-line equivalence `(3.5)–(3.7) ↔ (3.6)–(3.8)`** on `[0, ∞)` under `∀ i, b i ≠ 0`. -/
theorem isLocalAuxSystem_iff_isLocalTransformedSystem {B C A : H →L[ℝ] H} {m : ℕ}
    {a b : Fin m → ℝ} (hb : ∀ i, b i ≠ 0) {f : ℝ → H} {u₀ : H}
    {v : ℝ → H} {vAux : Fin m → ℝ → H} :
    IsLocalAuxSystem B C A m a b f u₀ v vAux ↔
      IsLocalTransformedSystem B C A m a b f u₀ v vAux := by
  rw [isLocalAuxSystem_iff, isLocalTransformedSystem_iff]
  simp only [and_congr_right_iff]; intro _ _ _ _ _ _; exact localSystem_iff_transformed_core hb

end SymmetricLocalTransformation

/-! ### 4. Vector Cauchy Problem Equivalence -/

section BlockVecUnpack

variable {H : Type*}

/-- Every element `x : DirectSumSpace H m` unpacks identically as
`blockVec m x.fst (fun i ↦ x.snd i)`. -/
theorem blockVec_unpack (m : ℕ) (x : DirectSumSpace H m) :
    blockVec m x.fst (fun i ↦ x.snd i) = x := by
  rw [blockVec_def]; refine WithLp.ofLp_injective 2 <| Prod.ext rfl ?_; ext i; rfl

private lemma directSum_eq_iff (m : ℕ) (x y : DirectSumSpace H m) :
    x = y ↔ x.fst = y.fst ∧ ∀ i : Fin m, x.snd i = y.snd i :=
  ⟨fun h ↦ h ▸ ⟨rfl, fun _ ↦ rfl⟩, fun ⟨hfst, hsnd⟩ ↦ by
    rw [← blockVec_unpack m x, ← blockVec_unpack m y, hfst]; congr 1; exact funext hsnd⟩

end BlockVecUnpack

section VectorCauchyEquivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def directSumCoordEquiv (m : ℕ) : DirectSumSpace H m ≃L[ℝ] H × (Fin m → H) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H (PiLp 2 (fun _ : Fin m ↦ H))).trans
    ((ContinuousLinearEquiv.refl ℝ H).prodCongr
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ H)))

private lemma directSumCoordEquiv_apply (m : ℕ) (x : DirectSumSpace H m) :
    directSumCoordEquiv m x = (x.fst, fun i ↦ x.snd i) := rfl

private lemma directSumCoordEquiv_symm_apply (m : ℕ) (p : H × (Fin m → H)) :
    (directSumCoordEquiv m).symm p = blockVec m p.1 p.2 := by rw [blockVec_def]; rfl

/-- Differentiability of `t ↦ blockVec m (v t) (fun i ↦ vAux i t)` on any set `S : Set ℝ`
is equivalent to differentiability of `v` and every `vAux i` on `S`. -/
theorem differentiableOn_blockVec_iff {m : ℕ} {v : ℝ → H} {vAux : Fin m → ℝ → H} {S : Set ℝ} :
    DifferentiableOn ℝ (fun t ↦ blockVec m (v t) (fun i ↦ vAux i t)) S ↔
      DifferentiableOn ℝ v S ∧ ∀ i, DifferentiableOn ℝ (vAux i) S := by
  have heq : (⇑(directSumCoordEquiv m) ∘ fun t ↦ blockVec m (v t) (fun i ↦ vAux i t)) =
      fun t ↦ (v t, fun i ↦ vAux i t) := by
    ext t <;> simp [directSumCoordEquiv_apply, blockVec_fst]
  rw [← (directSumCoordEquiv m).comp_differentiableOn_iff, heq]
  exact ⟨fun h ↦ ⟨h.fst, differentiableOn_pi.mp h.snd⟩,
    fun ⟨hv, hvAux⟩ t ht ↦ (hv t ht).prodMk (differentiableOn_pi.mpr hvAux t ht)⟩

/-- Explicit `derivWithin` formula for `t ↦ blockVec m (v t) (fun i ↦ vAux i t)` on any
`UniqueDiffOn ℝ S` set `S` when `v` and each `vAux i` are differentiable on `S`. -/
theorem derivWithin_blockVec {m : ℕ} {v : ℝ → H} {vAux : Fin m → ℝ → H} {S : Set ℝ}
    (hS : UniqueDiffOn ℝ S) (hv : DifferentiableOn ℝ v S)
    (hvAux : ∀ i, DifferentiableOn ℝ (vAux i) S) {t : ℝ} (ht : t ∈ S) :
    derivWithin (fun s ↦ blockVec m (v s) (fun i ↦ vAux i s)) S t =
      blockVec m (derivWithin v S t) (fun i ↦ derivWithin (vAux i) S t) := by
  have h1 : HasDerivWithinAt v (derivWithin v S t) S t := (hv t ht).hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun s i ↦ vAux i s) (fun i ↦ derivWithin (vAux i) S t) S t :=
    hasDerivWithinAt_pi.mpr fun i ↦ (hvAux i t ht).hasDerivWithinAt
  have hprod := h1.prodMk h2
  have hcomp := (directSumCoordEquiv m).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt
    t hprod
  have hfun : (⇑((directSumCoordEquiv m).symm.toContinuousLinearMap) ∘
        fun s ↦ (v s, fun i ↦ vAux i s)) =
      fun s ↦ blockVec m (v s) (fun i ↦ vAux i s) := by
    ext s
    exact directSumCoordEquiv_symm_apply m (v s, fun i ↦ vAux i s)
  rw [hfun] at hcomp
  change HasDerivWithinAt (fun s ↦ blockVec m (v s) (fun i ↦ vAux i s))
    ((directSumCoordEquiv m).symm (derivWithin v S t, fun i ↦ derivWithin (vAux i) S t)) S t
    at hcomp
  rw [directSumCoordEquiv_symm_apply] at hcomp
  exact hcomp.derivWithin (hS t ht)

/-- Continuity of `derivWithin` for `t ↦ blockVec m (v t) (fun i ↦ vAux i t)` on a
`UniqueDiffOn ℝ S` set `S`. -/
theorem continuousOn_derivWithin_blockVec_iff {m : ℕ} {v : ℝ → H} {vAux : Fin m → ℝ → H}
    {S : Set ℝ} (hS : UniqueDiffOn ℝ S) (hv : DifferentiableOn ℝ v S)
    (hvAux : ∀ i, DifferentiableOn ℝ (vAux i) S) :
    ContinuousOn (derivWithin (fun s ↦ blockVec m (v s) (fun i ↦ vAux i s)) S) S ↔
      ContinuousOn (derivWithin v S) S ∧ ∀ i, ContinuousOn (derivWithin (vAux i) S) S := by
  have hcongr : Set.EqOn (derivWithin (fun s ↦ blockVec m (v s) (fun i ↦ vAux i s)) S)
      (fun t ↦ (directSumCoordEquiv m).symm
        (derivWithin v S t, fun i ↦ derivWithin (vAux i) S t)) S := fun t ht ↦ by
    rw [derivWithin_blockVec hS hv hvAux ht]
    exact (directSumCoordEquiv_symm_apply m
      (derivWithin v S t, fun i ↦ derivWithin (vAux i) S t)).symm
  rw [continuousOn_congr hcongr]
  have heq : (⇑(directSumCoordEquiv m) ∘ fun t ↦ (directSumCoordEquiv m).symm
      (derivWithin v S t, fun i ↦ derivWithin (vAux i) S t)) =
      fun t ↦ (derivWithin v S t, fun i ↦ derivWithin (vAux i) S t) := by
    ext t <;> simp
  rw [← (directSumCoordEquiv m).comp_continuousOn_iff, heq]
  exact ⟨fun h ↦ ⟨continuous_fst.comp_continuousOn h,
      continuousOn_pi.mp (continuous_snd.comp_continuousOn h)⟩,
    fun ⟨hc, hcAux⟩ ↦ hc.prodMk (continuousOn_pi.mpr hcAux)⟩

private lemma vectorCauchy_pointwise_iff (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ)
    (hb : ∀ i, b i ≠ 0) (v' v ft : H) (w w' : Fin m → H) :
    blockOpB B C m a b (blockVec m v' w') + blockOpA A C m a (blockVec m v w) =
        blockVec m ft 0 ↔
      ((B + ∑ i : Fin m, (a i / b i) • C) v' -
          (∑ i : Fin m, (a i / b i) • C (w' i)) + A v = ft) ∧
        ∀ i : Fin m, (a i / b i) • C (w' i + b i • w i - v') = 0 := by
  rw [directSum_eq_iff, WithLp.add_fst]
  simp only [WithLp.add_snd, PiLp.add_apply, blockOpB_fst_eq, blockOpB_snd_eq, blockOpA_fst,
    blockOpA_snd_apply, blockVec_fst, blockVec_snd_apply, Pi.zero_apply]
  refine and_congr Iff.rfl (forall_congr' fun i ↦ ?_)
  have heq : -(a i / b i) • C v' + (a i / b i) • C (w' i) + a i • C (w i) =
      (a i / b i) • C (w' i + b i • w i - v') := by
    rw [map_sub, map_add, map_smul, smul_sub, smul_add, smul_smul, div_mul_cancel₀ _ (hb i)]
    simp only [neg_smul]
    abel
  rw [heq]

section CompleteVectorCauchy

variable [CompleteSpace H]

private lemma vectorCauchy_pointwise_iff_of_coercive (B C A : H →L[ℝ] H) {νC : ℝ}
    (hC : IsCoerciveSelfAdjoint C νC) (m : ℕ) {a b : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (v' v ft : H) (w w' : Fin m → H) :
    blockOpB B C m a b (blockVec m v' w') + blockOpA A C m a (blockVec m v w) =
        blockVec m ft 0 ↔
      ((B + ∑ i : Fin m, (a i / b i) • C) v' -
          (∑ i : Fin m, (a i / b i) • C (w' i)) + A v = ft) ∧
        ∀ i : Fin m, w' i + b i • w i - v' = 0 := by
  rw [vectorCauchy_pointwise_iff B C A m a b (fun i ↦ (hb i).ne') v' v ft w w']
  refine and_congr Iff.rfl (forall_congr' fun i ↦ ?_)
  have hcoeff : a i / b i ≠ 0 := div_ne_zero (ha i).ne' (hb i).ne'
  have hC_inj : Function.Injective C := fun x y hxy ↦ by
    have hsub : C (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hle : νC * ‖x - y‖ ^ 2 ≤ 0 := by simpa [hsub] using hC.coercive (x - y)
    have hsq : ‖x - y‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle hC.pos) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  exact ⟨fun h ↦ hC_inj (by rw [map_zero]; exact (smul_eq_zero_iff_right hcoeff).mp h),
    fun h ↦ by rw [h, map_zero, smul_zero]⟩

end CompleteVectorCauchy

private lemma localTransformed_to_vectorCauchy_core {B C A : H →L[ℝ] H} {m : ℕ}
    {a b : Fin m → ℝ} (hb : ∀ i, b i ≠ 0) {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    {P : ℝ → Prop} (hP : ∀ t, P t → t ∈ S) {f : ℝ → H} {u₀ : H}
    {v : ℝ → H} {vAux : Fin m → ℝ → H}
    (hv_diff : DifferentiableOn ℝ v S) (hv'_cont : ContinuousOn (derivWithin v S) S)
    (hvAux_diff : ∀ i, DifferentiableOn ℝ (vAux i) S)
    (hvAux'_cont : ∀ i, ContinuousOn (derivWithin (vAux i) S) S)
    (hv0 : v 0 = u₀) (hvAux0 : ∀ i, vAux i 0 = 0)
    (hmain : ∀ t, P t → (B + ∑ i : Fin m, (a i / b i) • C) (derivWithin v S t) -
      (∑ i : Fin m, (a i / b i) • C (derivWithin (vAux i) S t)) + A (v t) = f t)
    (hode : ∀ i t, P t → derivWithin (vAux i) S t + b i • vAux i t - derivWithin v S t = 0) :
    DifferentiableOn ℝ (fun t ↦ blockVec m (v t) (fun i ↦ vAux i t)) S ∧
      ContinuousOn (derivWithin (fun t ↦ blockVec m (v t) (fun i ↦ vAux i t)) S) S ∧
      blockVec m (v 0) (fun i ↦ vAux i 0) = blockVec m u₀ 0 ∧
      ∀ t, P t → blockOpB B C m a b
          (derivWithin (fun s ↦ blockVec m (v s) (fun i ↦ vAux i s)) S t) +
        blockOpA A C m a (blockVec m (v t) (fun i ↦ vAux i t)) = blockVec m (f t) 0 := by
  refine ⟨differentiableOn_blockVec_iff.mpr ⟨hv_diff, hvAux_diff⟩,
    (continuousOn_derivWithin_blockVec_iff hS hv_diff hvAux_diff).mpr ⟨hv'_cont, hvAux'_cont⟩,
    by rw [hv0]; congr 1; exact funext hvAux0, fun t ht ↦ ?_⟩
  rw [derivWithin_blockVec hS hv_diff hvAux_diff (hP t ht)]
  refine (vectorCauchy_pointwise_iff B C A m a b hb _ _ _ _ _).mpr ⟨hmain t ht, fun i ↦ ?_⟩
  rw [hode i t ht, map_zero, smul_zero]

/-- **Forward vector transformation `(3.6)–(3.8) → (3.10)–(3.11)` on `[0, T]` (`T > 0`)**
under `∀ i, b i ≠ 0`. -/
theorem IsLocalTransformedSystemOn.isVectorCauchySolOn {B C A : H →L[ℝ] H} {m : ℕ}
    {a b : Fin m → ℝ} (hb : ∀ i, b i ≠ 0) {f : ℝ → H} {u₀ : H} {T : ℝ}
    {v : ℝ → H} {vAux : Fin m → ℝ → H} (hT : 0 < T)
    (hsol : IsLocalTransformedSystemOn B C A m a b f u₀ T v vAux) :
    IsVectorCauchySolOn B C A m a b f u₀ T (fun t ↦ blockVec m (v t) (fun i ↦ vAux i t)) := by
  rw [isLocalTransformedSystemOn_iff] at hsol
  rcases hsol with ⟨hv_diff, hv'_cont, hvAux_diff, hvAux'_cont, hv0, hvAux0, hmain, hode⟩
  rw [isVectorCauchySolOn_iff]
  exact localTransformed_to_vectorCauchy_core hb (uniqueDiffOn_Icc hT)
    (fun _ ht ↦ Set.Ioc_subset_Icc_self ht) hv_diff hv'_cont hvAux_diff hvAux'_cont hv0 hvAux0
    hmain hode

/-- **Forward vector transformation `(3.6)–(3.8) → (3.10)–(3.11)` on `[0, ∞)`** under
`∀ i, b i ≠ 0`. -/
theorem IsLocalTransformedSystem.isVectorCauchySol {B C A : H →L[ℝ] H} {m : ℕ}
    {a b : Fin m → ℝ} (hb : ∀ i, b i ≠ 0) {f : ℝ → H} {u₀ : H}
    {v : ℝ → H} {vAux : Fin m → ℝ → H}
    (hsol : IsLocalTransformedSystem B C A m a b f u₀ v vAux) :
    IsVectorCauchySol B C A m a b f u₀ (fun t ↦ blockVec m (v t) (fun i ↦ vAux i t)) := by
  rw [isLocalTransformedSystem_iff] at hsol
  rcases hsol with ⟨hv_diff, hv'_cont, hvAux_diff, hvAux'_cont, hv0, hvAux0, hmain, hode⟩
  rw [isVectorCauchySol_iff]
  exact localTransformed_to_vectorCauchy_core hb (uniqueDiffOn_Ici 0) (fun _ ht ↦ ht.le)
    hv_diff hv'_cont hvAux_diff hvAux'_cont hv0 hvAux0 hmain hode

section CompleteVectorEquiv

variable [CompleteSpace H]

private lemma vectorCauchy_to_localTransformed_core {B C A : H →L[ℝ] H} {νC : ℝ}
    (hC : IsCoerciveSelfAdjoint C νC) {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    {P : ℝ → Prop} (hP : ∀ t, P t → t ∈ S) {f : ℝ → H} {u₀ : H}
    {v : ℝ → H} {vAux : Fin m → ℝ → H}
    (hV_diff : DifferentiableOn ℝ (fun t ↦ blockVec m (v t) (fun i ↦ vAux i t)) S)
    (hV'_cont : ContinuousOn (derivWithin (fun t ↦ blockVec m (v t) (fun i ↦ vAux i t)) S) S)
    (hV0 : blockVec m (v 0) (fun i ↦ vAux i 0) = blockVec m u₀ 0)
    (heq : ∀ t, P t → blockOpB B C m a b
        (derivWithin (fun s ↦ blockVec m (v s) (fun i ↦ vAux i s)) S t) +
      blockOpA A C m a (blockVec m (v t) (fun i ↦ vAux i t)) = blockVec m (f t) 0) :
    DifferentiableOn ℝ v S ∧ ContinuousOn (derivWithin v S) S ∧
      (∀ i, DifferentiableOn ℝ (vAux i) S) ∧ (∀ i, ContinuousOn (derivWithin (vAux i) S) S) ∧
      v 0 = u₀ ∧ (∀ i, vAux i 0 = 0) ∧
      (∀ t, P t → (B + ∑ i : Fin m, (a i / b i) • C) (derivWithin v S t) -
        (∑ i : Fin m, (a i / b i) • C (derivWithin (vAux i) S t)) + A (v t) = f t) ∧
      ∀ i t, P t → derivWithin (vAux i) S t + b i • vAux i t - derivWithin v S t = 0 := by
  obtain ⟨hv_diff, hvAux_diff⟩ := differentiableOn_blockVec_iff.mp hV_diff
  obtain ⟨hv'_cont, hvAux'_cont⟩ :=
    (continuousOn_derivWithin_blockVec_iff hS hv_diff hvAux_diff).mp hV'_cont
  have h0_eq := (directSum_eq_iff m _ _).mp hV0
  simp only [blockVec_fst, blockVec_snd_apply, Pi.zero_apply] at h0_eq
  refine ⟨hv_diff, hv'_cont, hvAux_diff, hvAux'_cont, h0_eq.1, h0_eq.2, fun t ht ↦ ?_,
    fun i t ht ↦ ?_⟩
  · have ht_eq := heq t ht
    rw [derivWithin_blockVec hS hv_diff hvAux_diff (hP t ht)] at ht_eq
    exact ((vectorCauchy_pointwise_iff_of_coercive B C A hC m ha hb _ _ _ _ _).mp ht_eq).1
  · have ht_eq := heq t ht
    rw [derivWithin_blockVec hS hv_diff hvAux_diff (hP t ht)] at ht_eq
    exact ((vectorCauchy_pointwise_iff_of_coercive B C A hC m ha hb _ _ _ _ _).mp ht_eq).2 i

/-- **Finite-horizon equivalence `(3.6)–(3.8) ↔ (3.10)–(3.11)`** for `blockVec` trajectories on
`[0, T]` (`T > 0`) under coercivity of `C` and `a_i > 0, b_i > 0`. -/
theorem isVectorCauchySolOn_blockVec_iff {B C A : H →L[ℝ] H} {νC : ℝ}
    (hC : IsCoerciveSelfAdjoint C νC) {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {f : ℝ → H} {u₀ : H} {T : ℝ} (hT : 0 < T)
    {v : ℝ → H} {vAux : Fin m → ℝ → H} :
    IsVectorCauchySolOn B C A m a b f u₀ T (fun t ↦ blockVec m (v t) (fun i ↦ vAux i t)) ↔
      IsLocalTransformedSystemOn B C A m a b f u₀ T v vAux := by
  refine ⟨fun hsol ↦ ?_, fun hsol ↦ hsol.isVectorCauchySolOn (fun i ↦ (hb i).ne') hT⟩
  rw [isVectorCauchySolOn_iff] at hsol
  rcases hsol with ⟨hV_diff, hV'_cont, hV0, heq⟩
  rw [isLocalTransformedSystemOn_iff]
  exact vectorCauchy_to_localTransformed_core hC ha hb (uniqueDiffOn_Icc hT)
    (fun _ ht ↦ Set.Ioc_subset_Icc_self ht) hV_diff hV'_cont hV0 heq

/-- **General finite-horizon unpacking equivalence `(3.6)–(3.8) ↔ (3.10)–(3.11)`** for any
`V : ℝ → DirectSumSpace H m` on `[0, T]` (`T > 0`). -/
theorem isVectorCauchySolOn_iff_isLocalTransformedSystemOn {B C A : H →L[ℝ] H} {νC : ℝ}
    (hC : IsCoerciveSelfAdjoint C νC) {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {f : ℝ → H} {u₀ : H} {T : ℝ} (hT : 0 < T)
    {V : ℝ → DirectSumSpace H m} :
    IsVectorCauchySolOn B C A m a b f u₀ T V ↔
      IsLocalTransformedSystemOn B C A m a b f u₀ T
        (fun t ↦ (V t).fst) (fun i t ↦ (V t).snd i) := by
  have hV : (fun t ↦ blockVec m (V t).fst (fun i ↦ (V t).snd i)) = V :=
    funext fun t ↦ blockVec_unpack m (V t)
  conv_lhs => rw [← hV]
  exact isVectorCauchySolOn_blockVec_iff hC ha hb hT
    (v := fun t ↦ (V t).fst) (vAux := fun i t ↦ (V t).snd i)

/-- **Half-line equivalence `(3.6)–(3.8) ↔ (3.10)–(3.11)`** for `blockVec` trajectories on
`[0, ∞)`. -/
theorem isVectorCauchySol_blockVec_iff {B C A : H →L[ℝ] H} {νC : ℝ}
    (hC : IsCoerciveSelfAdjoint C νC) {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {f : ℝ → H} {u₀ : H}
    {v : ℝ → H} {vAux : Fin m → ℝ → H} :
    IsVectorCauchySol B C A m a b f u₀ (fun t ↦ blockVec m (v t) (fun i ↦ vAux i t)) ↔
      IsLocalTransformedSystem B C A m a b f u₀ v vAux := by
  refine ⟨fun hsol ↦ ?_, fun hsol ↦ hsol.isVectorCauchySol (fun i ↦ (hb i).ne')⟩
  rw [isVectorCauchySol_iff] at hsol
  rcases hsol with ⟨hV_diff, hV'_cont, hV0, heq⟩
  rw [isLocalTransformedSystem_iff]
  exact vectorCauchy_to_localTransformed_core hC ha hb (uniqueDiffOn_Ici 0) (fun _ ht ↦ ht.le)
    hV_diff hV'_cont hV0 heq

/-- **General half-line unpacking equivalence `(3.6)–(3.8) ↔ (3.10)–(3.11)`** for any
`V : ℝ → DirectSumSpace H m` on `[0, ∞)`. -/
theorem isVectorCauchySol_iff_isLocalTransformedSystem {B C A : H →L[ℝ] H} {νC : ℝ}
    (hC : IsCoerciveSelfAdjoint C νC) {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {f : ℝ → H} {u₀ : H}
    {V : ℝ → DirectSumSpace H m} :
    IsVectorCauchySol B C A m a b f u₀ V ↔
      IsLocalTransformedSystem B C A m a b f u₀
        (fun t ↦ (V t).fst) (fun i t ↦ (V t).snd i) := by
  have hV : (fun t ↦ blockVec m (V t).fst (fun i ↦ (V t).snd i)) = V :=
    funext fun t ↦ blockVec_unpack m (V t)
  conv_lhs => rw [← hV]
  exact isVectorCauchySol_blockVec_iff hC ha hb
    (v := fun t ↦ (V t).fst) (vAux := fun i t ↦ (V t).snd i)

end CompleteVectorEquiv

/-- Restriction of a half-line vector Cauchy solution `IsVectorCauchySol` to any positive finite
horizon `[0, T]` (`T > 0`). -/
theorem IsVectorCauchySol.isVectorCauchySolOn {B C A : H →L[ℝ] H} {m : ℕ}
    {a b : Fin m → ℝ} {f : ℝ → H} {u₀ : H} {V : ℝ → DirectSumSpace H m}
    (hsol : IsVectorCauchySol B C A m a b f u₀ V) {T : ℝ} (hT : 0 < T) :
    IsVectorCauchySolOn B C A m a b f u₀ T V := by
  rw [isVectorCauchySol_iff] at hsol
  rcases hsol with ⟨hV_diff, hV'_cont, hV0, heq⟩
  rw [isVectorCauchySolOn_iff]
  refine ⟨hV_diff.mono Set.Icc_subset_Ici_self, ?_, hV0, fun t ht ↦ ?_⟩
  · exact (hV'_cont.mono Set.Icc_subset_Ici_self).congr fun t ht ↦
      derivWithin_Icc_eq_Ici hT hV_diff ht
  · rw [derivWithin_Icc_eq_Ici hT hV_diff (Set.Ioc_subset_Icc_self ht)]
    exact heq t ht.1

end VectorCauchyEquivalence

/-! ### 5. Vector Energy Estimate and Componentwise Stability -/

section EnergyEstimates

section EnergyHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def recoveredForcing (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ) (T : ℝ)
    (V : ℝ → DirectSumSpace H m) (s : ℝ) : H :=
  (blockOpB B C m a b (derivWithin V (Set.Icc 0 T) s) + blockOpA A C m a (V s)).fst

private lemma continuousOn_recoveredForcing {B C A : H →L[ℝ] H} {m : ℕ} {a b : Fin m → ℝ}
    {f : ℝ → H} {u₀ : H} {T : ℝ} {V : ℝ → DirectSumSpace H m}
    (hsol : IsVectorCauchySolOn B C A m a b f u₀ T V) :
    ContinuousOn (recoveredForcing B C A m a b T V) (Set.Icc 0 T) := by
  rw [isVectorCauchySolOn_iff] at hsol; rcases hsol with ⟨hV_diff, hV'_cont, _, _⟩
  let fstCLM := WithLp.fstL (2 : ENNReal) ℝ H (PiLp 2 (fun _ : Fin m ↦ H))
  exact fstCLM.continuous.comp_continuousOn
    (((blockOpB B C m a b).continuous.comp_continuousOn hV'_cont).add
      ((blockOpA A C m a).continuous.comp_continuousOn hV_diff.continuousOn))

private lemma recoveredForcing_eq_of_mem_Ioc {B C A : H →L[ℝ] H} {m : ℕ} {a b : Fin m → ℝ}
    {f : ℝ → H} {u₀ : H} {T : ℝ} {V : ℝ → DirectSumSpace H m}
    (hsol : IsVectorCauchySolOn B C A m a b f u₀ T V) {s : ℝ} (hs : s ∈ Set.Ioc 0 T) :
    recoveredForcing B C A m a b T V s = f s := by
  rw [isVectorCauchySolOn_iff] at hsol; dsimp only [recoveredForcing]
  rw [hsol.2.2.2 s hs, blockVec_fst]

private lemma continuousOn_deformedNorm_sq {D : H →L[ℝ] H} (hD : 0 ≤ D)
    {g : ℝ → H} {S : Set ℝ} (hg : ContinuousOn g S) :
    ContinuousOn (fun s ↦ D.deformedNorm (g s) ^ 2) S :=
  ((D.continuous.comp_continuousOn hg).inner hg).congr fun s _ ↦ deformedNorm_sq_eq_inner hD (g s)

end EnergyHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Under `(2.3)` and `a_i / b_i ≥ 0`, `blockOpB B C m a b` is self-adjoint and nonnegative. -/
theorem blockOpB_isSelfAdjoint_nonneg {B C : H →L[ℝ] H} {νB νC : ℝ}
    (hB : IsCoerciveSelfAdjoint B νB) (hC : IsCoerciveSelfAdjoint C νC)
    {m : ℕ} {a b : Fin m → ℝ} (hab : ∀ i, 0 ≤ a i / b i) :
    IsSelfAdjoint (blockOpB B C m a b) ∧ 0 ≤ blockOpB B C m a b :=
  ⟨isSelfAdjoint_blockOpB hB.isSelfAdjoint hC.isSelfAdjoint m a b,
    nonneg_blockOpB hB.nonneg hC.nonneg hab⟩

/-- Automatic interval integrability of `s ↦ (Ring.inverse B).deformedNorm (f s) ^ 2` on `0..t`
for any `t ∈ (0, T]` along a solution of `IsVectorCauchySolOn`. -/
theorem intervalIntegrable_deformedNorm_ringInverse_of_solOn {B C A : H →L[ℝ] H} {νB : ℝ}
    (hB : IsCoerciveSelfAdjoint B νB) {m : ℕ} {a b : Fin m → ℝ}
    {f : ℝ → H} {u₀ : H} {T : ℝ} {V : ℝ → DirectSumSpace H m}
    (hsol : IsVectorCauchySolOn B C A m a b f u₀ T V) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    IntervalIntegrable (fun s ↦ (Ring.inverse B).deformedNorm (f s) ^ 2) volume 0 t := by
  have hBinv_nn : 0 ≤ Ring.inverse B := hB.ringInverse_isStrictlyPositive.nonneg
  have hg_cont : ContinuousOn (fun s ↦
      (Ring.inverse B).deformedNorm (recoveredForcing B C A m a b T V s) ^ 2) (Set.Icc 0 t) :=
    continuousOn_deformedNorm_sq hBinv_nn
      ((continuousOn_recoveredForcing hsol).mono (Set.Icc_subset_Icc_right ht.2))
  have hg_int : IntervalIntegrable (fun s ↦
      (Ring.inverse B).deformedNorm (recoveredForcing B C A m a b T V s) ^ 2) volume 0 t :=
    hg_cont.intervalIntegrable_of_Icc ht.1.le
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le]
  refine hg_int.1.congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
  dsimp only
  rw [recoveredForcing_eq_of_mem_Ioc hsol ⟨hs.1, hs.2.trans ht.2⟩]

private lemma vectorCauchy_energy_step {B C A : H →L[ℝ] H} {νB : ℝ}
    (hB : IsCoerciveSelfAdjoint B νB) (hC : 0 ≤ C) {m : ℕ} {a b : Fin m → ℝ}
    (hab : ∀ i, 0 ≤ a i / b i) (ft : H) (V V' : DirectSumSpace H m)
    (heq : blockOpB B C m a b V' + blockOpA A C m a V = blockVec m ft 0) :
    ⟪blockOpA A C m a V, V'⟫_ℝ ≤ (1 / 4 : ℝ) * (Ring.inverse B).deformedNorm ft ^ 2 := by
  have hinner_eq : ⟪blockOpB B C m a b V', V'⟫_ℝ + ⟪blockOpA A C m a V, V'⟫_ℝ =
      ⟪blockVec m ft 0, V'⟫_ℝ := by
    rw [← inner_add_left, heq]
  have hrhs_eq : ⟪blockVec m ft 0, V'⟫_ℝ = ⟪ft, V'.fst⟫_ℝ := by
    rw [← blockVec_unpack m V', inner_blockVec]
    simp only [blockVec_fst, Pi.zero_apply, inner_zero_left, Finset.sum_const_zero, add_zero]
  have hB_le : ⟪B V'.fst, V'.fst⟫_ℝ ≤ ⟪blockOpB B C m a b V', V'⟫_ℝ :=
    inner_blockOpB_ge_inner_B hC hab V'
  have hyoung := inner_le_inner_add_quarter_deformedNorm_inv hB ft V'.fst
  linarith

private lemma nonneg_blockOpA {A C : H →L[ℝ] H} {m : ℕ} {a : Fin m → ℝ}
    (hA_sa : IsSelfAdjoint A) (hA_nn : 0 ≤ A) (hC_sa : IsSelfAdjoint C) (hC_nn : 0 ≤ C)
    (ha : ∀ i, 0 ≤ a i) : 0 ≤ blockOpA A C m a := by
  have hAp := ContinuousLinearMap.nonneg_iff_isPositive.mp hA_nn
  have hCp := ContinuousLinearMap.nonneg_iff_isPositive.mp hC_nn
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨isSelfAdjoint_blockOpA hA_sa hC_sa m a, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, real_inner_comm]
  have hx_inner : ⟪x, blockOpA A C m a x⟫_ℝ =
      ⟪x.fst, A x.fst⟫_ℝ + ∑ i : Fin m, a i * ⟪x.snd i, C (x.snd i)⟫_ℝ := by
    calc ⟪x, blockOpA A C m a x⟫_ℝ
        = ⟪blockVec m x.fst (fun i ↦ x.snd i),
            blockVec m (A x.fst) (fun i ↦ a i • C (x.snd i))⟫_ℝ := by
          rw [blockVec_unpack m x, blockOpA_apply]
      _ = ⟪x.fst, A x.fst⟫_ℝ + ∑ i : Fin m, ⟪x.snd i, a i • C (x.snd i)⟫_ℝ :=
          inner_blockVec m _ _ _ _
      _ = ⟪x.fst, A x.fst⟫_ℝ + ∑ i : Fin m, a i * ⟪x.snd i, C (x.snd i)⟫_ℝ := by
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [real_inner_smul_right]
  rw [hx_inner]
  refine add_nonneg ?_ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) ?_)
  · simpa [ContinuousLinearMap.reApplyInnerSelf_apply] using hAp.re_inner_nonneg_right x.fst
  · simpa [ContinuousLinearMap.reApplyInnerSelf_apply] using hCp.re_inner_nonneg_right (x.snd i)

private lemma vectorCauchySolOn_energy_le_core {B C A : H →L[ℝ] H} {νB : ℝ}
    (hA_sa : IsSelfAdjoint A) (hA_nn : 0 ≤ A) (hB : IsCoerciveSelfAdjoint B νB)
    (hC_sa : IsSelfAdjoint C) (hC_nn : 0 ≤ C) {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, 0 ≤ a i / b i) {f : ℝ → H} {u₀ : H} {T : ℝ}
    {V : ℝ → DirectSumSpace H m} (hsol : IsVectorCauchySolOn B C A m a b f u₀ T V)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    (blockOpA A C m a).deformedNorm (V t) ^ 2 ≤
      A.deformedNorm u₀ ^ 2 +
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (Ring.inverse B).deformedNorm (f s) ^ 2 := by
  have hsol_orig := hsol
  rw [isVectorCauchySolOn_iff] at hsol
  rcases hsol with ⟨hV_diff, hV'_cont, hV0, heq⟩
  let Ablk := blockOpA A C m a
  have hAblk_sa : IsSelfAdjoint Ablk := isSelfAdjoint_blockOpA hA_sa hC_sa m a
  have hAblk_nn : 0 ≤ Ablk := nonneg_blockOpA hA_sa hA_nn hC_sa hC_nn ha
  let E : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ⟪Ablk (V s), V s⟫_ℝ
  let d : ℝ → ℝ := fun s ↦ ⟪Ablk (V s), derivWithin V (Set.Icc 0 T) s⟫_ℝ
  let g := recoveredForcing B C A m a b T V
  let ψ : ℝ → ℝ := fun s ↦ (1 / 4 : ℝ) * (Ring.inverse B).deformedNorm (g s) ^ 2
  have hE_cont : ContinuousOn E (Set.Icc 0 t) := by
    have hVc := hV_diff.continuousOn.mono (Set.Icc_subset_Icc_right ht.2)
    exact continuousOn_const.mul ((Ablk.continuous.comp_continuousOn hVc).inner hVc)
  have hd_cont : ContinuousOn d (Set.Icc 0 t) :=
    ((Ablk.continuous.comp_continuousOn hV_diff.continuousOn).inner hV'_cont).mono
      (Set.Icc_subset_Icc_right ht.2)
  have hBinv_nn : 0 ≤ Ring.inverse B := hB.ringInverse_isStrictlyPositive.nonneg
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 t) :=
    continuousOn_const.mul (continuousOn_deformedNorm_sq hBinv_nn
      ((continuousOn_recoveredForcing hsol_orig).mono (Set.Icc_subset_Icc_right ht.2)))
  have hE_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt E (d s) s := by
    intro s hs
    have hs_Icc : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hV_at : HasDerivAt V (derivWithin V (Set.Icc 0 T) s) s :=
      (hV_diff s hs_Icc).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
    have hinner_at := ((Ablk.hasFDerivAt.comp_hasDerivAt s hV_at).inner ℝ hV_at).const_mul
      (1 / 2 : ℝ)
    have hsymm : ⟪Ablk (derivWithin V (Set.Icc 0 T) s), V s⟫_ℝ = d s := by
      rw [real_inner_comm, ← hAblk_sa.isSymmetric.apply_clm]
    have hmul_eq : (1 / 2 : ℝ) * (⟪Ablk (V s), derivWithin V (Set.Icc 0 T) s⟫_ℝ +
        ⟪Ablk (derivWithin V (Set.Icc 0 T) s), V s⟫_ℝ) = d s := by
      rw [hsymm]; dsimp only [d]; ring
    change HasDerivAt E ((1 / 2 : ℝ) * (⟪Ablk (V s), derivWithin V (Set.Icc 0 T) s⟫_ℝ +
      ⟪Ablk (derivWithin V (Set.Icc 0 T) s), V s⟫_ℝ)) s at hinner_at
    rwa [hmul_eq] at hinner_at
  have hd_int : IntervalIntegrable d volume 0 t := hd_cont.intervalIntegrable_of_Icc ht.1.le
  have hψ_int : IntervalIntegrable ψ volume 0 t := hψ_cont.intervalIntegrable_of_Icc ht.1.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le hE_cont hE_deriv hd_int
  have hmono : (∫ s in (0 : ℝ)..t, d s) ≤ ∫ s in (0 : ℝ)..t, ψ s := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo ht.1.le hd_int hψ_int fun s hs ↦ ?_
    have hs_Ioc : s ∈ Set.Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
    have hstep := vectorCauchy_energy_step hB hC_nn hab (f s) (V s)
      (derivWithin V (Set.Icc 0 T) s) (heq s hs_Ioc)
    dsimp only [d, ψ, g]; rwa [recoveredForcing_eq_of_mem_Ioc hsol_orig hs_Ioc]
  have hψ_eq_f : (∫ s in (0 : ℝ)..t, ψ s) =
      (1 / 4 : ℝ) * ∫ s in (0 : ℝ)..t, (Ring.inverse B).deformedNorm (f s) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    dsimp only [ψ, g]; rw [recoveredForcing_eq_of_mem_Ioc hsol_orig ⟨hs.1, hs.2.trans ht.2⟩]
  rw [hftc, hψ_eq_f] at hmono
  have hEt : E t = (1 / 2 : ℝ) * Ablk.deformedNorm (V t) ^ 2 := by
    dsimp only [E]; rw [deformedNorm_sq_eq_inner hAblk_nn (V t)]
  have hE0 : E 0 = (1 / 2 : ℝ) * A.deformedNorm u₀ ^ 2 := by
    dsimp only [E, Ablk]
    rw [hV0, ← deformedNorm_sq_eq_inner hAblk_nn,
      blockOpA_deformedNorm_sq_eq hA_nn hC_nn ha u₀ 0]
    simp
  rw [hEt, hE0] at hmono; linarith

/-- **Sharp repaired vector Cauchy energy estimate `(3.13)–(3.14)`** on `[0, T]` (`t ∈ (0, T]`):
holds under `0 ≤ a_i` and `0 ≤ a_i / b_i`, with automatic continuity of `f` on `(0, T]`. -/
theorem vectorCauchySolOn_energy_le_of_nonneg {B C A : H →L[ℝ] H} {νA νB νC : ℝ}
    (hA : IsCoerciveSelfAdjoint A νA) (hB : IsCoerciveSelfAdjoint B νB)
    (hC : IsCoerciveSelfAdjoint C νC) {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, 0 ≤ a i / b i) {f : ℝ → H} {u₀ : H} {T : ℝ}
    {V : ℝ → DirectSumSpace H m} (hsol : IsVectorCauchySolOn B C A m a b f u₀ T V)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    (blockOpA A C m a).deformedNorm (V t) ^ 2 ≤ A.deformedNorm u₀ ^ 2 +
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (Ring.inverse B).deformedNorm (f s) ^ 2 :=
  vectorCauchySolOn_energy_le_core hA.isSelfAdjoint hA.nonneg hB hC.isSelfAdjoint hC.nonneg
    ha hab hsol ht

/-- **Repaired vector Cauchy energy estimate `(3.13)–(3.14)`** on `[0, T]` (`t ∈ (0, T]`):
`(blockOpA A C m a).deformedNorm (V t) ^ 2 ≤`
`A.deformedNorm u₀ ^ 2 + (1 / 2) * ∫_0^t ‖f s‖_{B⁻¹}² ds`.
Automatic continuity of `f` on `(0, T]` is deduced from the equation. -/
theorem vectorCauchySolOn_energy_le {B C A : H →L[ℝ] H} {νA νB νC : ℝ}
    (hA : IsCoerciveSelfAdjoint A νA) (hB : IsCoerciveSelfAdjoint B νB)
    (hC : IsCoerciveSelfAdjoint C νC) {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {f : ℝ → H} {u₀ : H} {T : ℝ}
    {V : ℝ → DirectSumSpace H m} (hsol : IsVectorCauchySolOn B C A m a b f u₀ T V)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    (blockOpA A C m a).deformedNorm (V t) ^ 2 ≤ A.deformedNorm u₀ ^ 2 +
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (Ring.inverse B).deformedNorm (f s) ^ 2 :=
  vectorCauchySolOn_energy_le_of_nonneg hA hB hC
    (fun i ↦ (ha i).le) (fun i ↦ div_nonneg (ha i).le (hb i).le) hsol ht

/-- **Half-line repaired vector Cauchy energy estimate `(3.13)–(3.14)`** for `t > 0`. -/
theorem vectorCauchySol_energy_le {B C A : H →L[ℝ] H} {νA νB νC : ℝ}
    (hA : IsCoerciveSelfAdjoint A νA) (hB : IsCoerciveSelfAdjoint B νB)
    (hC : IsCoerciveSelfAdjoint C νC) {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {f : ℝ → H} {u₀ : H}
    {V : ℝ → DirectSumSpace H m} (hsol : IsVectorCauchySol B C A m a b f u₀ V)
    {t : ℝ} (ht : 0 < t) :
    (blockOpA A C m a).deformedNorm (V t) ^ 2 ≤
      A.deformedNorm u₀ ^ 2 +
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (Ring.inverse B).deformedNorm (f s) ^ 2 :=
  vectorCauchySolOn_energy_le hA hB hC ha hb (hsol.isVectorCauchySolOn ht) ⟨ht, le_rfl⟩

/-- **Finite-horizon componentwise energy stability estimate** for the transformed local system
on `[0, T]` (`t ∈ (0, T]`). -/
theorem localTransformedSystemOn_energy_le {B C A : H →L[ℝ] H} {νA νB νC : ℝ}
    (hA : IsCoerciveSelfAdjoint A νA) (hB : IsCoerciveSelfAdjoint B νB)
    (hC : IsCoerciveSelfAdjoint C νC) {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {f : ℝ → H} {u₀ : H} {T : ℝ}
    {v : ℝ → H} {vAux : Fin m → ℝ → H}
    (hsol : IsLocalTransformedSystemOn B C A m a b f u₀ T v vAux)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    A.deformedNorm (v t) ^ 2 + ∑ i : Fin m, a i * C.deformedNorm (vAux i t) ^ 2 ≤
      A.deformedNorm u₀ ^ 2 +
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (Ring.inverse B).deformedNorm (f s) ^ 2 := by
  have hT : 0 < T := ht.1.trans_le ht.2
  have hV := hsol.isVectorCauchySolOn (fun i ↦ (hb i).ne') hT
  have he := vectorCauchySolOn_energy_le hA hB hC ha hb hV ht
  rwa [blockOpA_deformedNorm_sq_eq hA.nonneg hC.nonneg (fun i ↦ (ha i).le) (v t)
    (fun i ↦ vAux i t)] at he

/-- **Half-line componentwise energy stability estimate** for the transformed local system
(`t > 0`). -/
theorem localTransformedSystem_energy_le {B C A : H →L[ℝ] H} {νA νB νC : ℝ}
    (hA : IsCoerciveSelfAdjoint A νA) (hB : IsCoerciveSelfAdjoint B νB)
    (hC : IsCoerciveSelfAdjoint C νC) {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {f : ℝ → H} {u₀ : H}
    {v : ℝ → H} {vAux : Fin m → ℝ → H}
    (hsol : IsLocalTransformedSystem B C A m a b f u₀ v vAux)
    {t : ℝ} (ht : 0 < t) :
    A.deformedNorm (v t) ^ 2 + ∑ i : Fin m, a i * C.deformedNorm (vAux i t) ^ 2 ≤
      A.deformedNorm u₀ ^ 2 +
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (Ring.inverse B).deformedNorm (f s) ^ 2 := by
  have hV := hsol.isVectorCauchySol (fun i ↦ (hb i).ne')
  have he := vectorCauchySol_energy_le hA hB hC ha hb hV ht
  rwa [blockOpA_deformedNorm_sq_eq hA.nonneg hC.nonneg (fun i ↦ (ha i).le) (v t)
    (fun i ↦ vAux i t)] at he

/-- **Finite-horizon energy stability estimate** for `IsLocalAuxSystemOn` (`t ∈ (0, T]`). -/
theorem localAuxSystemOn_energy_le {B C A : H →L[ℝ] H} {νA νB νC : ℝ}
    (hA : IsCoerciveSelfAdjoint A νA) (hB : IsCoerciveSelfAdjoint B νB)
    (hC : IsCoerciveSelfAdjoint C νC) {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {f : ℝ → H} {u₀ : H} {T : ℝ}
    {v : ℝ → H} {vAux : Fin m → ℝ → H}
    (hsol : IsLocalAuxSystemOn B C A m a b f u₀ T v vAux)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    A.deformedNorm (v t) ^ 2 + ∑ i : Fin m, a i * C.deformedNorm (vAux i t) ^ 2 ≤
      A.deformedNorm u₀ ^ 2 +
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (Ring.inverse B).deformedNorm (f s) ^ 2 :=
  localTransformedSystemOn_energy_le hA hB hC ha hb
    ((isLocalAuxSystemOn_iff_isLocalTransformedSystemOn (fun i ↦ (hb i).ne')).mp hsol) ht

/-- **Half-line energy stability estimate** for `IsLocalAuxSystem` (`t > 0`). -/
theorem localAuxSystem_energy_le {B C A : H →L[ℝ] H} {νA νB νC : ℝ}
    (hA : IsCoerciveSelfAdjoint A νA) (hB : IsCoerciveSelfAdjoint B νB)
    (hC : IsCoerciveSelfAdjoint C νC) {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {f : ℝ → H} {u₀ : H}
    {v : ℝ → H} {vAux : Fin m → ℝ → H}
    (hsol : IsLocalAuxSystem B C A m a b f u₀ v vAux)
    {t : ℝ} (ht : 0 < t) :
    A.deformedNorm (v t) ^ 2 + ∑ i : Fin m, a i * C.deformedNorm (vAux i t) ^ 2 ≤
      A.deformedNorm u₀ ^ 2 +
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (Ring.inverse B).deformedNorm (f s) ^ 2 :=
  localTransformedSystem_energy_le hA hB hC ha hb
    ((isLocalAuxSystem_iff_isLocalTransformedSystem (fun i ↦ (hb i).ne')).mp hsol) ht

/-- **Finite-horizon energy stability estimate** for solutions of the nonlocal problem with
exponential-sum kernel `expSumKernel m a b`. -/
theorem derivativeMemorySolOn_expSumKernel_energy_le {B C A : H →L[ℝ] H} {νA νB νC : ℝ}
    (hA : IsCoerciveSelfAdjoint A νA) (hB : IsCoerciveSelfAdjoint B νB)
    (hC : IsCoerciveSelfAdjoint C νC) {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {f : ℝ → H} {u₀ : H} {T : ℝ} {v : ℝ → H}
    (hsol : IsDerivativeMemorySolOn B C A (expSumKernel m a b) f u₀ T v)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    A.deformedNorm (v t) ^ 2 +
        ∑ i : Fin m, a i * C.deformedNorm (auxMemoryFunc (b i) v (Set.Icc 0 T) t) ^ 2 ≤
      A.deformedNorm u₀ ^ 2 +
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (Ring.inverse B).deformedNorm (f s) ^ 2 :=
  localAuxSystemOn_energy_le hA hB hC ha hb (hsol.isLocalAuxSystemOn (ht.1.trans_le ht.2)) ht

/-- **Half-line energy stability estimate** for solutions of the nonlocal problem with
exponential-sum kernel `expSumKernel m a b` (`t > 0`). -/
theorem derivativeMemorySol_expSumKernel_energy_le {B C A : H →L[ℝ] H} {νA νB νC : ℝ}
    (hA : IsCoerciveSelfAdjoint A νA) (hB : IsCoerciveSelfAdjoint B νB)
    (hC : IsCoerciveSelfAdjoint C νC) {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {f : ℝ → H} {u₀ : H} {v : ℝ → H}
    (hsol : IsDerivativeMemorySol B C A (expSumKernel m a b) f u₀ v)
    {t : ℝ} (ht : 0 < t) :
    A.deformedNorm (v t) ^ 2 +
        ∑ i : Fin m, a i * C.deformedNorm (auxMemoryFunc (b i) v (Set.Ici 0) t) ^ 2 ≤
      A.deformedNorm u₀ ^ 2 +
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (Ring.inverse B).deformedNorm (f s) ^ 2 :=
  localAuxSystem_energy_le hA hB hC ha hb hsol.isLocalAuxSystem ht

end EnergyEstimates

/-! ### 6. Generalized Kernel with Constant and Dirac-Delta Terms -/

section GeneralizedKernel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma nonneg_smul_of_nonneg {C : H →L[ℝ] H} {γ : ℝ} (hC : 0 ≤ C) (hγ : 0 ≤ γ) :
    0 ≤ γ • C := by
  have hCp := ContinuousLinearMap.nonneg_iff_isPositive.mp hC
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨(IsSelfAdjoint.all γ).smul hCp.isSelfAdjoint, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, smul_apply,
    real_inner_smul_left]
  exact mul_nonneg hγ (by
    simpa [ContinuousLinearMap.reApplyInnerSelf_apply] using hCp.re_inner_nonneg_left x)

/-- Perturbing a coercive self-adjoint operator `D` by `γ • C` with `γ ≥ 0` and coercive
self-adjoint `C` preserves coercivity with constant `νD`. -/
theorem IsCoerciveSelfAdjoint.add_smul_nonneg {D C : H →L[ℝ] H} {νD νC γ : ℝ}
    (hD : IsCoerciveSelfAdjoint D νD) (hC : IsCoerciveSelfAdjoint C νC) (hγ : 0 ≤ γ) :
    IsCoerciveSelfAdjoint (D + γ • C) νD :=
  hD.add_nonneg (nonneg_smul_of_nonneg hC.nonneg hγ)

private lemma generalized_kernel_integral_eq (C : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ)
    (γ₁ : ℝ) {v : ℝ → H} {S : Set ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hIcc : Set.Icc 0 t ⊆ S) (hv : DifferentiableOn ℝ v S)
    (hv' : ContinuousOn (derivWithin v S) (Set.Icc 0 t)) :
    (∫ s in (0 : ℝ)..t, (γ₁ + expSumKernel m a b (t - s)) • C (derivWithin v S s)) =
      γ₁ • (C (v t) - C (v 0)) +
        ∫ s in (0 : ℝ)..t, expSumKernel m a b (t - s) • C (derivWithin v S s) := by
  have hCv'_cont : ContinuousOn (fun s ↦ C (derivWithin v S s)) (Set.Icc 0 t) :=
    C.continuous.comp_continuousOn hv'
  have hi1 : IntervalIntegrable (fun s ↦ γ₁ • C (derivWithin v S s)) volume 0 t :=
    (hCv'_cont.const_smul γ₁).intervalIntegrable_of_Icc ht
  have hk_cont : Continuous (fun s ↦ expSumKernel m a b (t - s)) :=
    (continuous_expSumKernel m a b).comp (continuous_const.sub continuous_id)
  have hi2 : IntervalIntegrable
      (fun s ↦ expSumKernel m a b (t - s) • C (derivWithin v S s)) volume 0 t :=
    (hk_cont.continuousOn.smul hCv'_cont).intervalIntegrable_of_Icc ht
  have hsplit : (∫ s in (0 : ℝ)..t,
        (γ₁ + expSumKernel m a b (t - s)) • C (derivWithin v S s)) =
      (∫ s in (0 : ℝ)..t, γ₁ • C (derivWithin v S s)) +
        ∫ s in (0 : ℝ)..t, expSumKernel m a b (t - s) • C (derivWithin v S s) := by
    have hcongr : (∫ s in (0 : ℝ)..t,
          (γ₁ + expSumKernel m a b (t - s)) • C (derivWithin v S s)) =
        ∫ s in (0 : ℝ)..t,
          γ₁ • C (derivWithin v S s) +
            expSumKernel m a b (t - s) • C (derivWithin v S s) :=
      intervalIntegral.integral_congr fun s _ ↦ add_smul _ _ _
    rw [hcongr, intervalIntegral.integral_add hi1 hi2]
  have hv_int : IntervalIntegrable (derivWithin v S) volume 0 t :=
    hv'.intervalIntegrable_of_Icc ht
  have hv_cont : ContinuousOn v (Set.Icc 0 t) := hv.continuousOn.mono hIcc
  have hderiv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt v (derivWithin v S s) s := by
    intro s hs
    have hs_S : s ∈ S := hIcc (Set.Ioo_subset_Icc_self hs)
    have hnhds : S ∈ 𝓝 s := Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2)
      (Set.Ioo_subset_Icc_self.trans hIcc)
    exact (hv s hs_S).hasDerivWithinAt.hasDerivAt hnhds
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hv_cont hderiv hv_int
  have hconst_int : ∫ s in (0 : ℝ)..t, γ₁ • C (derivWithin v S s) = γ₁ • (C (v t) - C (v 0)) := by
    rw [intervalIntegral.integral_smul, C.intervalIntegral_comp_comm hv_int, hftc, map_sub]
  rw [hsplit, hconst_int]

private lemma generalized_kernel_eqn_iff (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ)
    (γ₁ γ₂ : ℝ) {v : ℝ → H} {S : Set ℝ} {u₀ ft : H} {t : ℝ} (ht : 0 ≤ t)
    (hIcc : Set.Icc 0 t ⊆ S) (hv : DifferentiableOn ℝ v S)
    (hv' : ContinuousOn (derivWithin v S) (Set.Icc 0 t)) (hv0 : v 0 = u₀) :
    (B (derivWithin v S t) + γ₂ • C (derivWithin v S t) +
        (∫ s in (0 : ℝ)..t, (γ₁ + expSumKernel m a b (t - s)) • C (derivWithin v S s)) +
        A (v t) = ft) ↔
      ((B + γ₂ • C) (derivWithin v S t) +
        (∫ s in (0 : ℝ)..t, expSumKernel m a b (t - s) • C (derivWithin v S s)) +
        (A + γ₁ • C) (v t) = ft + γ₁ • C u₀) := by
  have h_int := generalized_kernel_integral_eq C m a b γ₁ ht hIcc hv hv'
  rw [h_int, hv0]
  simp only [add_apply, smul_apply, smul_sub]
  constructor <;> intro h <;> rw [← sub_eq_zero] at h ⊢ <;> (convert h using 1; abel)

/-- **Repaired `(2.8)` shift reduction on `[0, T]`** for the generalized kernel
`γ₁ + γ₂ δ(t) + expSumKernel m a b`: the explicit delta-shifted integrodifferential Cauchy problem
is equivalent to `IsDerivativeMemorySolOn (B + γ₂ • C) C (A + γ₁ • C) (expSumKernel m a b)
(fun t ↦ f t + γ₁ • C u₀) u₀ T v`. -/
theorem generalizedExpSumSolOn_iff_shifted (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ)
    (γ₁ γ₂ : ℝ) (f : ℝ → H) (u₀ : H) {T : ℝ} (v : ℝ → H) :
    (DifferentiableOn ℝ v (Set.Icc 0 T) ∧ ContinuousOn (derivWithin v (Set.Icc 0 T)) (Set.Icc 0 T) ∧
        v 0 = u₀ ∧ ∀ t ∈ Set.Ioc 0 T, B (derivWithin v (Set.Icc 0 T) t) +
          γ₂ • C (derivWithin v (Set.Icc 0 T) t) + (∫ s in (0 : ℝ)..t,
            (γ₁ + expSumKernel m a b (t - s)) • C (derivWithin v (Set.Icc 0 T) s)) +
          A (v t) = f t) ↔
      IsDerivativeMemorySolOn (B + γ₂ • C) C (A + γ₁ • C) (expSumKernel m a b)
        (fun t ↦ f t + γ₁ • C u₀) u₀ T v := by
  rw [isDerivativeMemorySolOn_iff]
  refine and_congr_right fun hv_diff ↦ and_congr_right fun hv'_cont ↦
    and_congr_right fun hv0 ↦ forall₂_congr fun t ht ↦ generalized_kernel_eqn_iff B C A m a b
      γ₁ γ₂ ht.1.le (Set.Icc_subset_Icc_right ht.2) hv_diff
      (hv'_cont.mono (Set.Icc_subset_Icc_right ht.2)) hv0

/-- **Equivalence to the shifted local transformed system `(3.6)–(3.8)` on `[0, T]` (`T > 0`)**
under `∀ i, b i ≠ 0`. -/
theorem generalizedExpSumSolOn_iff_exists_localTransformed (B C A : H →L[ℝ] H) (m : ℕ)
    (a b : Fin m → ℝ) (hb : ∀ i, b i ≠ 0) (γ₁ γ₂ : ℝ) (f : ℝ → H) (u₀ : H)
    {T : ℝ} (hT : 0 < T) (v : ℝ → H) :
    (DifferentiableOn ℝ v (Set.Icc 0 T) ∧ ContinuousOn (derivWithin v (Set.Icc 0 T)) (Set.Icc 0 T) ∧
        v 0 = u₀ ∧ ∀ t ∈ Set.Ioc 0 T, B (derivWithin v (Set.Icc 0 T) t) +
          γ₂ • C (derivWithin v (Set.Icc 0 T) t) + (∫ s in (0 : ℝ)..t,
            (γ₁ + expSumKernel m a b (t - s)) • C (derivWithin v (Set.Icc 0 T) s)) +
          A (v t) = f t) ↔
      ∃ vAux : Fin m → ℝ → H, IsLocalTransformedSystemOn (B + γ₂ • C) C (A + γ₁ • C) m a b
        (fun t ↦ f t + γ₁ • C u₀) u₀ T v vAux := by
  rw [generalizedExpSumSolOn_iff_shifted B C A m a b γ₁ γ₂ f u₀ v,
    isDerivativeMemorySolOn_iff_exists_isLocalAuxSystemOn hT]
  exact exists_congr fun vAux ↦ isLocalAuxSystemOn_iff_isLocalTransformedSystemOn hb

/-- **Equivalence to the shifted vector Cauchy problem `(3.10)–(3.11)` on `[0, T]` (`T > 0`)**
under coercivity of `C` and `a_i > 0, b_i > 0`. -/
theorem generalizedExpSumSolOn_iff_vectorCauchySolOn (B C A : H →L[ℝ] H) {νC : ℝ}
    (hC : IsCoerciveSelfAdjoint C νC) (m : ℕ) (a b : Fin m → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (γ₁ γ₂ : ℝ) (f : ℝ → H) (u₀ : H)
    {T : ℝ} (hT : 0 < T) (v : ℝ → H) :
    (DifferentiableOn ℝ v (Set.Icc 0 T) ∧ ContinuousOn (derivWithin v (Set.Icc 0 T)) (Set.Icc 0 T) ∧
        v 0 = u₀ ∧ ∀ t ∈ Set.Ioc 0 T, B (derivWithin v (Set.Icc 0 T) t) +
          γ₂ • C (derivWithin v (Set.Icc 0 T) t) + (∫ s in (0 : ℝ)..t,
            (γ₁ + expSumKernel m a b (t - s)) • C (derivWithin v (Set.Icc 0 T) s)) +
          A (v t) = f t) ↔
      IsVectorCauchySolOn (B + γ₂ • C) C (A + γ₁ • C) m a b (fun t ↦ f t + γ₁ • C u₀) u₀ T
        (fun t ↦ blockVec m (v t) (fun i ↦ auxMemoryFunc (b i) v (Set.Icc 0 T) t)) := by
  rw [isVectorCauchySolOn_blockVec_iff hC ha hb hT,
    generalizedExpSumSolOn_iff_shifted B C A m a b γ₁ γ₂ f u₀ v]
  exact ⟨fun h ↦ (isLocalAuxSystemOn_iff_isLocalTransformedSystemOn (fun i ↦ (hb i).ne')).mp
      (h.isLocalAuxSystemOn hT),
    fun h ↦ ((isLocalAuxSystemOn_iff_isLocalTransformedSystemOn (fun i ↦ (hb i).ne')).mpr
      h).isDerivativeMemorySolOn⟩

/-- **Half-line repaired `(2.8)` shift reduction** on `[0, ∞)` for the generalized kernel
`γ₁ + γ₂ δ(t) + expSumKernel m a b`. -/
theorem generalizedExpSumSol_iff_shifted (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ)
    (γ₁ γ₂ : ℝ) (f : ℝ → H) (u₀ : H) (v : ℝ → H) :
    (DifferentiableOn ℝ v (Set.Ici 0) ∧ ContinuousOn (derivWithin v (Set.Ici 0)) (Set.Ici 0) ∧
        v 0 = u₀ ∧ ∀ t > 0, B (derivWithin v (Set.Ici 0) t) +
          γ₂ • C (derivWithin v (Set.Ici 0) t) + (∫ s in (0 : ℝ)..t,
            (γ₁ + expSumKernel m a b (t - s)) • C (derivWithin v (Set.Ici 0) s)) +
          A (v t) = f t) ↔
      IsDerivativeMemorySol (B + γ₂ • C) C (A + γ₁ • C) (expSumKernel m a b)
        (fun t ↦ f t + γ₁ • C u₀) u₀ v := by
  rw [isDerivativeMemorySol_iff]
  refine and_congr_right fun hv_diff ↦ and_congr_right fun hv'_cont ↦
    and_congr_right fun hv0 ↦ forall₂_congr fun t ht ↦ generalized_kernel_eqn_iff B C A m a b
      γ₁ γ₂ ht.le Set.Icc_subset_Ici_self hv_diff (hv'_cont.mono Set.Icc_subset_Ici_self) hv0

/-- **Half-line equivalence to the shifted local transformed system `(3.6)–(3.8)`** under
`∀ i, b i ≠ 0`. -/
theorem generalizedExpSumSol_iff_exists_localTransformed (B C A : H →L[ℝ] H) (m : ℕ)
    (a b : Fin m → ℝ) (hb : ∀ i, b i ≠ 0) (γ₁ γ₂ : ℝ) (f : ℝ → H) (u₀ : H) (v : ℝ → H) :
    (DifferentiableOn ℝ v (Set.Ici 0) ∧ ContinuousOn (derivWithin v (Set.Ici 0)) (Set.Ici 0) ∧
        v 0 = u₀ ∧ ∀ t > 0, B (derivWithin v (Set.Ici 0) t) +
          γ₂ • C (derivWithin v (Set.Ici 0) t) + (∫ s in (0 : ℝ)..t,
            (γ₁ + expSumKernel m a b (t - s)) • C (derivWithin v (Set.Ici 0) s)) +
          A (v t) = f t) ↔
      ∃ vAux : Fin m → ℝ → H, IsLocalTransformedSystem (B + γ₂ • C) C (A + γ₁ • C) m a b
        (fun t ↦ f t + γ₁ • C u₀) u₀ v vAux := by
  rw [generalizedExpSumSol_iff_shifted B C A m a b γ₁ γ₂ f u₀ v,
    isDerivativeMemorySol_iff_exists_isLocalAuxSystem]
  exact exists_congr fun vAux ↦ isLocalAuxSystem_iff_isLocalTransformedSystem hb

/-- **Energy stability estimate for the shifted transformed system** on `[0, T]` (`t ∈ (0, T]`)
under `γ₁ ≥ 0, γ₂ ≥ 0`. -/
theorem shiftedLocalTransformedOn_energy_le {B C A : H →L[ℝ] H} {νA νB νC : ℝ}
    (hA : IsCoerciveSelfAdjoint A νA) (hB : IsCoerciveSelfAdjoint B νB)
    (hC : IsCoerciveSelfAdjoint C νC) {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    {f : ℝ → H} {u₀ : H} {T : ℝ} {v : ℝ → H} {vAux : Fin m → ℝ → H}
    (hsol : IsLocalTransformedSystemOn (B + γ₂ • C) C (A + γ₁ • C) m a b
      (fun t ↦ f t + γ₁ • C u₀) u₀ T v vAux)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    (A + γ₁ • C).deformedNorm (v t) ^ 2 + ∑ i : Fin m, a i * C.deformedNorm (vAux i t) ^ 2 ≤
      (A + γ₁ • C).deformedNorm u₀ ^ 2 + (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t,
        (Ring.inverse (B + γ₂ • C)).deformedNorm (f s + γ₁ • C u₀) ^ 2 :=
  localTransformedSystemOn_energy_le (hA.add_smul_nonneg hC hγ₁) (hB.add_smul_nonneg hC hγ₂)
    hC ha hb hsol ht

/-- **Finite-horizon energy stability estimate for the generalized kernel `(3.15)`**
(`t ∈ (0, T]`, `γ₁ ≥ 0`, `γ₂ ≥ 0`). -/
theorem generalizedExpSumSolOn_energy_le {B C A : H →L[ℝ] H} {νA νB νC : ℝ}
    (hA : IsCoerciveSelfAdjoint A νA) (hB : IsCoerciveSelfAdjoint B νB)
    (hC : IsCoerciveSelfAdjoint C νC) {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    {f : ℝ → H} {u₀ : H} {T : ℝ} {v : ℝ → H}
    (hsol : DifferentiableOn ℝ v (Set.Icc 0 T) ∧
      ContinuousOn (derivWithin v (Set.Icc 0 T)) (Set.Icc 0 T) ∧ v 0 = u₀ ∧
      ∀ t ∈ Set.Ioc 0 T, B (derivWithin v (Set.Icc 0 T) t) +
        γ₂ • C (derivWithin v (Set.Icc 0 T) t) + (∫ s in (0 : ℝ)..t,
          (γ₁ + expSumKernel m a b (t - s)) • C (derivWithin v (Set.Icc 0 T) s)) +
        A (v t) = f t)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    (A + γ₁ • C).deformedNorm (v t) ^ 2 +
        ∑ i : Fin m, a i * C.deformedNorm (auxMemoryFunc (b i) v (Set.Icc 0 T) t) ^ 2 ≤
      (A + γ₁ • C).deformedNorm u₀ ^ 2 + (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t,
        (Ring.inverse (B + γ₂ • C)).deformedNorm (f s + γ₁ • C u₀) ^ 2 :=
  derivativeMemorySolOn_expSumKernel_energy_le (hA.add_smul_nonneg hC hγ₁)
    (hB.add_smul_nonneg hC hγ₂) hC ha hb
    ((generalizedExpSumSolOn_iff_shifted B C A m a b γ₁ γ₂ f u₀ v).mp hsol) ht

/-- **Half-line energy stability estimate for the generalized kernel `(3.15)`**
(`t > 0`, `γ₁ ≥ 0`, `γ₂ ≥ 0`). -/
theorem generalizedExpSumSol_energy_le {B C A : H →L[ℝ] H} {νA νB νC : ℝ}
    (hA : IsCoerciveSelfAdjoint A νA) (hB : IsCoerciveSelfAdjoint B νB)
    (hC : IsCoerciveSelfAdjoint C νC) {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    {f : ℝ → H} {u₀ : H} {v : ℝ → H}
    (hsol : DifferentiableOn ℝ v (Set.Ici 0) ∧
      ContinuousOn (derivWithin v (Set.Ici 0)) (Set.Ici 0) ∧ v 0 = u₀ ∧
      ∀ t > 0, B (derivWithin v (Set.Ici 0) t) + γ₂ • C (derivWithin v (Set.Ici 0) t) +
        (∫ s in (0 : ℝ)..t,
          (γ₁ + expSumKernel m a b (t - s)) • C (derivWithin v (Set.Ici 0) s)) +
        A (v t) = f t)
    {t : ℝ} (ht : 0 < t) :
    (A + γ₁ • C).deformedNorm (v t) ^ 2 +
        ∑ i : Fin m, a i * C.deformedNorm (auxMemoryFunc (b i) v (Set.Ici 0) t) ^ 2 ≤
      (A + γ₁ • C).deformedNorm u₀ ^ 2 + (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t,
        (Ring.inverse (B + γ₂ • C)).deformedNorm (f s + γ₁ • C u₀) ^ 2 :=
  derivativeMemorySol_expSumKernel_energy_le (hA.add_smul_nonneg hC hγ₁)
    (hB.add_smul_nonneg hC hγ₂) hC ha hb
    ((generalizedExpSumSol_iff_shifted B C A m a b γ₁ γ₂ f u₀ v).mp hsol) ht

end GeneralizedKernel

end Papers.arxiv_2111_05121
