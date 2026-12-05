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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2105_14483.ChebyshevSpectral

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Benchmark Micromodulus, Antiperiodic BVP, and Time-Dependent Peridynamic Wave Equation

Formalization of Section 4 and Subsection 4.1 of Luciano Lopez and Sabrina Francesca Pellegrino,
*Computation of Eigenvalues for Nonlocal Models by Spectral Methods* (`arXiv:2105.14483v2`), in
standard Lean axioms.

## Main declarations & source correspondence
* **Section 4** (`\label{sec:numerics}`, `\eqref{eq:noperiod}`): `benchmarkGaussianMicromodulus`,
  `uniformMesh`, `gaussChebyshevLobattoNode`, `relativeEigenvalueErrorSq`,
  `IsAntiperiodicBVPSolution`.
* **Subsection 4.1** (`\eqref{eq:perid}`–`\eqref{eq:a-b-coeff}`): `modalTimeFactor`,
  `peridynamicFiniteModalSol`, `peridynamicModalSeries`, `paperModalSeries`,
  `peridynamicEnergy`, and `intendedDomain_nonvacuity_witness`.

## Formalization notes
* Subsection 4.1 sets `ρ = 1` and divides `b_k` by `√λ_k`; `modalTimeFactor` handles `ρ > 0` and
  secular `λ_k = 0` (`peridynamicModalSeries_eq_paperModalSeries`).
-/

@[expose] public section

namespace Papers.arxiv_2105_14483

open MeasureTheory Set
open scoped InnerProductSpace Matrix
/-! ### Section 3: Benchmark Micromodulus, Meshes, Error Metric, and Antiperiodic BVP -/

/-- Benchmark Gaussian micromodulus `C(x) = 4 exp(-x^2) / √π` with `∫_ℝ C = 4`. -/
noncomputable def benchmarkGaussianMicromodulus (x : ℝ) : ℝ :=
  4 * Real.exp (-(x ^ 2)) / Real.sqrt Real.pi
theorem benchmarkGaussianMicromodulus_def (x : ℝ) :
    benchmarkGaussianMicromodulus x = 4 * Real.exp (-(x ^ 2)) / Real.sqrt Real.pi := rfl
theorem benchmarkGaussianMicromodulus_pos (x : ℝ) : 0 < benchmarkGaussianMicromodulus x := by
  rw [benchmarkGaussianMicromodulus_def]; positivity
theorem benchmarkGaussianMicromodulus_even (x : ℝ) :
    benchmarkGaussianMicromodulus (-x) = benchmarkGaussianMicromodulus x := by
  simp [benchmarkGaussianMicromodulus_def]
@[fun_prop] theorem continuous_benchmarkGaussianMicromodulus :
    Continuous benchmarkGaussianMicromodulus := by unfold benchmarkGaussianMicromodulus; fun_prop
theorem contDiff_benchmarkGaussianMicromodulus : ContDiff ℝ ⊤ benchmarkGaussianMicromodulus := by
  unfold benchmarkGaussianMicromodulus
  exact (contDiff_const.mul (contDiff_id.pow 2).neg.exp).div_const (Real.sqrt Real.pi)
theorem integrable_benchmarkGaussianMicromodulus :
    Integrable benchmarkGaussianMicromodulus volume := by
  rw [show benchmarkGaussianMicromodulus = fun x : ℝ ↦ (4 / Real.sqrt Real.pi) *
    Real.exp (-1 * x ^ 2) from funext fun x ↦ by simp [benchmarkGaussianMicromodulus_def]; ring]
  exact (integrable_exp_neg_mul_sq one_pos).const_mul _
theorem integral_benchmarkGaussianMicromodulus : ∫ x : ℝ, benchmarkGaussianMicromodulus x = 4 := by
  rw [show benchmarkGaussianMicromodulus = fun x : ℝ ↦ (4 / Real.sqrt Real.pi) *
    Real.exp (-(1 : ℝ) * x ^ 2) from funext fun x ↦ by
      simp [benchmarkGaussianMicromodulus_def]; ring,
    integral_const_mul, integral_gaussian 1, div_one]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]
theorem integral_Icc_benchmarkGaussianMicromodulus_bounds {δ : ℝ} (hδ : 0 < δ) :
    0 < ∫ x in (-δ)..δ, benchmarkGaussianMicromodulus x ∧
      ∫ x in (-δ)..δ, benchmarkGaussianMicromodulus x < 4 := by
  refine ⟨intervalIntegral.intervalIntegral_pos_of_pos_on
    (continuous_benchmarkGaussianMicromodulus.intervalIntegrable (-δ) δ)
    (fun x _ ↦ benchmarkGaussianMicromodulus_pos x) (by linarith), ?_⟩
  have hsplit := integral_add_compl (s := Set.Ioc (-δ) δ) measurableSet_Ioc
    integrable_benchmarkGaussianMicromodulus
  rw [intervalIntegral.integral_of_le (by linarith)]
  have hsub : Set.Ioo δ (δ + 1) ⊆ (Set.Ioc (-δ) δ)ᶜ := fun x hx hmem ↦ by linarith [hx.1, hmem.2]
  have hpos_tail : 0 < ∫ x in Set.Ioo δ (δ + 1), benchmarkGaussianMicromodulus x := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : δ ≤ δ + 1)]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on
      (continuous_benchmarkGaussianMicromodulus.intervalIntegrable δ (δ + 1))
      (fun x _ ↦ benchmarkGaussianMicromodulus_pos x) (by linarith)
  have hcomp_pos := lt_of_lt_of_le hpos_tail (setIntegral_mono_set
    integrable_benchmarkGaussianMicromodulus.integrableOn
    (Filter.Eventually.of_forall fun x ↦ (benchmarkGaussianMicromodulus_pos x).le)
    (Filter.Eventually.of_forall hsub))
  linarith [integral_benchmarkGaussianMicromodulus, hsplit]
theorem benchmarkGaussianMicromodulus_tail_delta_three :
    4 - ∫ x in (-3 : ℝ)..3, benchmarkGaussianMicromodulus x ≤
      (4 / (3 * Real.sqrt Real.pi)) * Real.exp (-9) := by
  have hint := integrable_benchmarkGaussianMicromodulus.integrableOn (s := Set.Ioi (3 : ℝ))
  have hcomp_eq : (Set.Ioc (-3 : ℝ) 3)ᶜ = Set.Iic (-3 : ℝ) ∪ Set.Ioi (3 : ℝ) := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le,
      Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
  have hsplit : 4 - ∫ x in (-3 : ℝ)..3, benchmarkGaussianMicromodulus x =
      (∫ x in Set.Iic (-3 : ℝ), benchmarkGaussianMicromodulus x) +
        ∫ x in Set.Ioi (3 : ℝ), benchmarkGaussianMicromodulus x := by
    rw [← integral_benchmarkGaussianMicromodulus,
      intervalIntegral.integral_of_le (by norm_num : (-3 : ℝ) ≤ 3),
      ← integral_add_compl measurableSet_Ioc integrable_benchmarkGaussianMicromodulus, hcomp_eq,
      setIntegral_union (Set.Iic_disjoint_Ioi (by norm_num)) measurableSet_Ioi
        integrable_benchmarkGaussianMicromodulus.integrableOn hint]; ring
  have hsym_tail : ∫ x in Set.Iic (-3 : ℝ), benchmarkGaussianMicromodulus x =
      ∫ x in Set.Ioi (3 : ℝ), benchmarkGaussianMicromodulus x := by
    rw [setIntegral_congr_fun measurableSet_Iic
      fun x _ ↦ (benchmarkGaussianMicromodulus_even x).symm]
    simpa only [neg_neg] using integral_comp_neg_Iic (c := (-3 : ℝ)) benchmarkGaussianMicromodulus
  have htail_bound_int : IntegrableOn
      (fun x : ℝ ↦ (4 / (3 * Real.sqrt Real.pi)) * (x * Real.exp (-(x ^ 2)))) (Set.Ioi 3) :=
    (((integrable_mul_exp_neg_mul_sq one_pos).const_mul
      (4 / (3 * Real.sqrt Real.pi))).integrableOn).congr_fun
      (fun x _ ↦ by simp only [neg_one_mul]) measurableSet_Ioi
  have hIoi_eq : ∫ x in Set.Ioi (3 : ℝ), (4 / (3 * Real.sqrt Real.pi)) * (x * Real.exp (-(x ^ 2))) =
      (2 / (3 * Real.sqrt Real.pi)) * Real.exp (-9) := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ by
        convert ((hasDerivAt_pow 2 x).fun_neg).exp.const_mul (-(2 / (3 * Real.sqrt Real.pi)))
          using 1; ring)
      htail_bound_int (by
        simpa using (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
          (Filter.tendsto_pow_atTop two_ne_zero))).const_mul (-(2 / (3 * Real.sqrt Real.pi))))]
    norm_num
  have htail_le : ∫ x in Set.Ioi (3 : ℝ), benchmarkGaussianMicromodulus x ≤
      (2 / (3 * Real.sqrt Real.pi)) * Real.exp (-9) := by
    rw [← hIoi_eq]; refine setIntegral_mono_on hint htail_bound_int measurableSet_Ioi fun x hx ↦ ?_
    rw [benchmarkGaussianMicromodulus_def]; have h3 : (3 : ℝ) ≤ x := le_of_lt hx
    calc 4 * Real.exp (-(x ^ 2)) / Real.sqrt Real.pi
        = (4 / (3 * Real.sqrt Real.pi)) * (3 * Real.exp (-(x ^ 2))) := by ring
      _ ≤ (4 / (3 * Real.sqrt Real.pi)) * (x * Real.exp (-(x ^ 2))) := by gcongr
  linarith [hsplit, hsym_tail, htail_le, show 2 * ((2 / (3 * Real.sqrt Real.pi)) *
    Real.exp (-9)) = (4 / (3 * Real.sqrt Real.pi)) * Real.exp (-9) by ring]
/-- Uniform mesh nodes `x_j = 2π j / N` on `[0, 2π]`. -/
noncomputable def uniformMesh (N : ℕ) (j : Fin (N + 1)) : ℝ := 2 * Real.pi * (j : ℝ) / (N : ℝ)
theorem uniformMesh_def (N : ℕ) (j : Fin (N + 1)) :
    uniformMesh N j = 2 * Real.pi * (j : ℝ) / (N : ℝ) := rfl
@[simp] theorem uniformMesh_zero (N : ℕ) : uniformMesh N 0 = 0 := by simp [uniformMesh_def]
theorem uniformMesh_last {N : ℕ} (hN : 0 < N) :
    uniformMesh N ⟨N, Nat.lt_succ_self N⟩ = 2 * Real.pi := by
  rw [uniformMesh_def]; field_simp [Nat.cast_ne_zero.mpr hN.ne']
theorem uniformMesh_mem_Icc (N : ℕ) (j : Fin (N + 1)) :
    uniformMesh N j ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [uniformMesh_def, Real.pi_pos.le]
  · rw [uniformMesh_def]; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hj_le : (j : ℝ) ≤ N := Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)
    exact ⟨by positivity, (div_le_iff₀ hNpos).mpr (by nlinarith [Real.pi_pos])⟩
theorem strictMono_uniformMesh {N : ℕ} (hN : 0 < N) : StrictMono (uniformMesh N) := fun i j hij ↦ by
  rw [uniformMesh_def, uniformMesh_def]; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hijR : (i : ℝ) < j := Nat.cast_lt.mpr hij; gcongr
/-- Gauss–Chebyshev–Lobatto nodes on `[0, 2π]`, `x_j = π - π cos(π j / N)`. -/
noncomputable def gaussChebyshevLobattoNode (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  Real.pi + Real.pi * (-Real.cos (Real.pi * (j : ℝ) / (N : ℝ)))
theorem gaussChebyshevLobattoNode_def (N : ℕ) (j : Fin (N + 1)) :
    gaussChebyshevLobattoNode N j =
      Real.pi + Real.pi * (-Real.cos (Real.pi * (j : ℝ) / (N : ℝ))) := rfl
@[simp] theorem gaussChebyshevLobattoNode_zero (N : ℕ) : gaussChebyshevLobattoNode N 0 = 0 := by
  simp [gaussChebyshevLobattoNode_def]
theorem gaussChebyshevLobattoNode_last {N : ℕ} (hN : 0 < N) :
    gaussChebyshevLobattoNode N ⟨N, Nat.lt_succ_self N⟩ = 2 * Real.pi := by
  rw [gaussChebyshevLobattoNode_def, show Real.pi * (N : ℝ) / (N : ℝ) = Real.pi by
    field_simp [Nat.cast_ne_zero.mpr hN.ne'], Real.cos_pi]; ring
theorem gaussChebyshevLobattoNode_mem_Icc (N : ℕ) (j : Fin (N + 1)) :
    gaussChebyshevLobattoNode N j ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
  rw [gaussChebyshevLobattoNode_def]
  have h1 : -1 ≤ Real.cos (Real.pi * (j : ℝ) / (N : ℝ)) := Real.neg_one_le_cos _
  have h2 : Real.cos (Real.pi * (j : ℝ) / (N : ℝ)) ≤ 1 := Real.cos_le_one _
  exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
theorem gaussChebyshevLobattoNode_eq_cglNode {N : ℕ} (hN : 0 < N) (j : Fin (N + 1)) :
    gaussChebyshevLobattoNode N j =
      Real.pi + Real.pi * Polynomial.Chebyshev.cglNode (N + 1) j := by
  rw [gaussChebyshevLobattoNode_def, Polynomial.Chebyshev.cglNode_of_two_le (by omega)]
  congr 3; push_cast; ring_nf
theorem strictMono_gaussChebyshevLobattoNode {N : ℕ} (hN : 0 < N) :
    StrictMono (gaussChebyshevLobattoNode N) := fun i j hij ↦ by
  rw [gaussChebyshevLobattoNode_eq_cglNode hN i, gaussChebyshevLobattoNode_eq_cglNode hN j]
  have hlt := Polynomial.Chebyshev.strictMono_cglNode (N := N + 1) (by omega) hij
  nlinarith [Real.pi_pos]
theorem gaussChebyshevLobattoNode_rev {N : ℕ} (hN : 0 < N) (j : Fin (N + 1)) :
    gaussChebyshevLobattoNode N j.rev = 2 * Real.pi - gaussChebyshevLobattoNode N j := by
  rw [gaussChebyshevLobattoNode_eq_cglNode hN j.rev,
    Polynomial.Chebyshev.cglNode_rev (N + 1) j, gaussChebyshevLobattoNode_eq_cglNode hN j]; ring
/-- Squared discrete relative `ℓ²` eigenvalue error `‖λ^{(N)} - λ‖₂² / ‖λ^{(N)}‖₂²`. -/
noncomputable def relativeEigenvalueErrorSq {ι : Type*} [Fintype ι]
    (lamExact lamDisc : ι → ℝ) : ℝ :=
  (∑ k : ι, |lamDisc k - lamExact k| ^ 2) / (∑ k : ι, |lamDisc k| ^ 2)
theorem relativeEigenvalueErrorSq_def {ι : Type*} [Fintype ι] (lamExact lamDisc : ι → ℝ) :
    relativeEigenvalueErrorSq lamExact lamDisc =
      (∑ k : ι, |lamDisc k - lamExact k| ^ 2) / (∑ k : ι, |lamDisc k| ^ 2) := rfl
theorem relativeEigenvalueErrorSq_nonneg {ι : Type*} [Fintype ι] (lamExact lamDisc : ι → ℝ) :
    0 ≤ relativeEigenvalueErrorSq lamExact lamDisc :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
theorem relativeEigenvalueErrorSq_eq_zero_iff {ι : Type*} [Fintype ι]
    {lamExact lamDisc : ι → ℝ} (hne : ∃ k : ι, lamDisc k ≠ 0) :
    relativeEigenvalueErrorSq lamExact lamDisc = 0 ↔ lamDisc = lamExact := by
  rcases hne with ⟨k₀, hk₀⟩
  have hden_pos : 0 < ∑ k : ι, |lamDisc k| ^ 2 := lt_of_lt_of_le (sq_pos_of_pos (abs_pos.mpr hk₀))
    (Finset.single_le_sum (fun k _ ↦ sq_nonneg |lamDisc k|) (Finset.mem_univ k₀))
  rw [relativeEigenvalueErrorSq_def, div_eq_zero_iff, or_iff_left hden_pos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  exact ⟨fun h ↦ funext fun k ↦
      sub_eq_zero.mp (abs_eq_zero.mp (sq_eq_zero_iff.mp (h k (Finset.mem_univ k)))),
    fun h k _ ↦ by simp [h]⟩
/-- Antiperiodic nonlocal BVP on `[-1, 1]`: `-ℒ w = λ w` with `w(-1) = -1` and `w(1) = 1`. -/
def IsAntiperiodicBVPSolution (δ : ℝ) (C : ℝ → ℝ) (lam : ℝ) (w : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc (-1 : ℝ) 1, -nonlocalPeridynamicOp (Set.Icc (-1 : ℝ) 1) δ C w x = lam * w x) ∧
    w (-1) = -1 ∧ w 1 = 1
theorem isAntiperiodicBVPSolution_def (δ : ℝ) (C : ℝ → ℝ) (lam : ℝ) (w : ℝ → ℝ) :
    IsAntiperiodicBVPSolution δ C lam w ↔
      (∀ x ∈ Set.Icc (-1 : ℝ) 1,
        -nonlocalPeridynamicOp (Set.Icc (-1 : ℝ) 1) δ C w x = lam * w x) ∧
        w (-1) = -1 ∧ w 1 = 1 := Iff.rfl
theorem nonlocalPeridynamicOp_Icc_neg_one_one_odd {δ : ℝ} {C w : ℝ → ℝ}
    (hC : ∀ y : ℝ, C (-y) = C y) (hw : ∀ x ∈ Set.Icc (-1 : ℝ) 1, w (-x) = -w x)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    nonlocalPeridynamicOp (Set.Icc (-1 : ℝ) 1) δ C w (-x) =
      -nonlocalPeridynamicOp (Set.Icc (-1 : ℝ) 1) δ C w x := by
  rw [nonlocalPeridynamicOp_def, nonlocalPeridynamicOp_def]
  have hpre : (fun y : ℝ ↦ -y) ⁻¹' (Set.Icc (-1 : ℝ) 1 ∩ Metric.closedBall (-x) δ) =
      Set.Icc (-1 : ℝ) 1 ∩ Metric.closedBall x δ := by
    ext y; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Icc, Metric.mem_closedBall,
      Real.dist_eq, show -y - -x = -(y - x) by ring, abs_neg]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
  have hres := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding (fun y ↦ C (-x - y) * (w y - w (-x)))
    (Set.Icc (-1 : ℝ) 1 ∩ Metric.closedBall (-x) δ)
  rw [hpre] at hres; rw [← hres, ← integral_neg]
  refine setIntegral_congr_fun (measurableSet_Icc.inter measurableSet_closedBall) fun y hy ↦ ?_
  rw [show -x - -y = -(x - y) by ring, hC (x - y), hw y hy.1, hw x hx]; ring
theorem isAntiperiodicBVPSolution_linear_witness :
    IsAntiperiodicBVPSolution 2 (fun _ ↦ 1) 2 (fun x ↦ x) := by
  refine ⟨fun x hx ↦ ?_, by norm_num, by norm_num⟩
  have hinter : Set.Icc (-1 : ℝ) 1 ∩ Metric.closedBall x 2 = Set.Icc (-1 : ℝ) 1 :=
    Set.inter_eq_left.mpr fun x' hx' ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      exact ⟨by linarith [hx'.1, hx.2], by linarith [hx'.2, hx.1]⟩
  rw [nonlocalPeridynamicOp_def, hinter, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  simp only [one_mul]
  have hint1 : IntervalIntegrable (fun x_1 : ℝ ↦ x_1) volume (-1) 1 :=
    continuous_id.intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_sub hint1 intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul,
    show (∫ x_1 in (-1 : ℝ)..1, x_1) = 0 from by rw [integral_id]; norm_num]; ring

/-! ### Section 4: Time-Dependent Peridynamic Wave Equation & Modal Expansion -/

/-- Initial displacement modal projection coefficient `a_k = ∫_Ω u_0 w_k / ∫_Ω w_k^2`. -/
noncomputable def modalCosCoeff (Ω : Set ℝ) (u0 wk : ℝ → ℝ) : ℝ :=
  (∫ x in Ω, u0 x * wk x) / (∫ x in Ω, wk x ^ 2)
/-- Initial velocity modal projection coefficient `c_k = ∫_Ω v_0 w_k / ∫_Ω w_k^2`. -/
noncomputable def modalVelCoeff (Ω : Set ℝ) (v0 wk : ℝ → ℝ) : ℝ :=
  (∫ x in Ω, v0 x * wk x) / (∫ x in Ω, wk x ^ 2)
/-- Oscillatory sine coefficient `b_k = (λ_k / ρ)^{-1/2} c_k` (`\eqref{eq:a-b-coeff}`). -/
noncomputable def modalSinCoeff (Ω : Set ℝ) (ρ lamk : ℝ) (v0 wk : ℝ → ℝ) : ℝ :=
  (Real.sqrt (lamk / ρ))⁻¹ * modalVelCoeff Ω v0 wk
/-- Modal time factor handling both oscillatory `λ > 0` and secular zero-mode `λ = 0`. -/
noncomputable def modalTimeFactor (ρ lam a c t : ℝ) : ℝ :=
  if lam = 0 then a + c * t else a * Real.cos (Real.sqrt (lam / ρ) * t) +
    (c / Real.sqrt (lam / ρ)) * Real.sin (Real.sqrt (lam / ρ) * t)
/-- Time derivative of `modalTimeFactor ρ lam a c t`. -/
noncomputable def modalTimeDeriv (ρ lam a c t : ℝ) : ℝ :=
  if lam = 0 then c else -a * Real.sqrt (lam / ρ) * Real.sin (Real.sqrt (lam / ρ) * t) +
    c * Real.cos (Real.sqrt (lam / ρ) * t)
/-- Purely oscillatory modal factor `a cos(√(λ/ρ) t) + b sin(√(λ/ρ) t)`
(`\eqref{eq:formal-solution}`). -/
noncomputable def paperModalTerm (ρ lam a b t : ℝ) : ℝ :=
  a * Real.cos (Real.sqrt (lam / ρ) * t) + b * Real.sin (Real.sqrt (lam / ρ) * t)
@[simp, grind =] theorem modalTimeFactor_zero (ρ lam a c : ℝ) :
    modalTimeFactor ρ lam a c 0 = a := by by_cases h : lam = 0 <;> simp [modalTimeFactor, h]
@[simp, grind =] theorem modalTimeDeriv_zero (ρ lam a c : ℝ) :
    modalTimeDeriv ρ lam a c 0 = c := by by_cases h : lam = 0 <;> simp [modalTimeDeriv, h]
theorem modalTimeFactor_eq_paperModalTerm (ρ lam a c t : ℝ) (h : lam ≠ 0 ∨ c = 0) :
    modalTimeFactor ρ lam a c t = paperModalTerm ρ lam a (c / Real.sqrt (lam / ρ)) t := by
  rcases h with hne | rfl <;> [simp [modalTimeFactor, paperModalTerm, hne];
    (by_cases h0 : lam = 0 <;> simp [modalTimeFactor, paperModalTerm, h0])]
theorem hasDerivAt_modalTimeFactor (ρ lam a c t : ℝ) (hρ : 0 < ρ) (hlam : 0 ≤ lam) :
    HasDerivAt (modalTimeFactor ρ lam a c) (modalTimeDeriv ρ lam a c t) t := by
  by_cases h0 : lam = 0
  · subst h0; rw [show modalTimeFactor ρ 0 a c = fun s ↦ a + c * s from
        funext fun _ ↦ by simp [modalTimeFactor],
      show modalTimeDeriv ρ 0 a c t = c by simp [modalTimeDeriv]]
    simpa using (hasDerivAt_const t a).fun_add ((hasDerivAt_id t).const_mul c)
  · have hω_pos : 0 < Real.sqrt (lam / ρ) :=
      Real.sqrt_pos.mpr (div_pos (lt_of_le_of_ne hlam (Ne.symm h0)) hρ)
    rw [show modalTimeFactor ρ lam a c = fun s ↦ a * Real.cos (Real.sqrt (lam / ρ) * s) +
        (c / Real.sqrt (lam / ρ)) * Real.sin (Real.sqrt (lam / ρ) * s) from
          funext fun _ ↦ by simp [modalTimeFactor, h0],
      show modalTimeDeriv ρ lam a c t = -a * Real.sqrt (lam / ρ) *
        Real.sin (Real.sqrt (lam / ρ) * t) + c * Real.cos (Real.sqrt (lam / ρ) * t) by
          simp [modalTimeDeriv, h0]]
    have hlin : HasDerivAt (fun s : ℝ ↦ Real.sqrt (lam / ρ) * s) (Real.sqrt (lam / ρ)) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.sqrt (lam / ρ))
    convert (hlin.cos.const_mul a).fun_add (hlin.sin.const_mul (c / Real.sqrt (lam / ρ))) using 1
    field_simp [hω_pos.ne']
theorem hasDerivAt_modalTimeDeriv (ρ lam a c t : ℝ) (hρ : 0 < ρ) (hlam : 0 ≤ lam) :
    HasDerivAt (modalTimeDeriv ρ lam a c) (-(lam / ρ) * modalTimeFactor ρ lam a c t) t := by
  by_cases h0 : lam = 0
  · subst h0; rw [show modalTimeDeriv ρ 0 a c = fun _ ↦ c from
        funext fun _ ↦ by simp [modalTimeDeriv], zero_div, neg_zero, zero_mul]
    exact hasDerivAt_const t c
  · have hω_sq : Real.sqrt (lam / ρ) ^ 2 = lam / ρ := Real.sq_sqrt (div_nonneg hlam hρ.le)
    have hω_pos : 0 < Real.sqrt (lam / ρ) :=
      Real.sqrt_pos.mpr (div_pos (lt_of_le_of_ne hlam (Ne.symm h0)) hρ)
    rw [show modalTimeDeriv ρ lam a c = fun s ↦ -a * Real.sqrt (lam / ρ) *
        Real.sin (Real.sqrt (lam / ρ) * s) + c * Real.cos (Real.sqrt (lam / ρ) * s) from
          funext fun _ ↦ by simp [modalTimeDeriv, h0],
      show modalTimeFactor ρ lam a c t = a * Real.cos (Real.sqrt (lam / ρ) * t) +
        (c / Real.sqrt (lam / ρ)) * Real.sin (Real.sqrt (lam / ρ) * t) by
          simp [modalTimeFactor, h0]]
    have hlin : HasDerivAt (fun s : ℝ ↦ Real.sqrt (lam / ρ) * s) (Real.sqrt (lam / ρ)) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.sqrt (lam / ρ))
    convert (hlin.sin.const_mul (-a * Real.sqrt (lam / ρ))).fun_add (hlin.cos.const_mul c) using 1
    field_simp [hω_pos.ne']
    rw [show ρ * √(lam / ρ) ^ 2 * (-(a * √(lam / ρ) * Real.cos (√(lam / ρ) * t)) +
        -(c * Real.sin (√(lam / ρ) * t))) = -(ρ * √(lam / ρ) ^ 2) *
          (a * √(lam / ρ) * Real.cos (√(lam / ρ) * t) + c * Real.sin (√(lam / ρ) * t)) by ring,
      show ρ * √(lam / ρ) ^ 2 = lam by rw [hω_sq]; field_simp [hρ.ne']]; ring
theorem contDiff_modalTimeFactor (ρ lam a c : ℝ) : ContDiff ℝ ⊤ (modalTimeFactor ρ lam a c) := by
  by_cases h0 : lam = 0
  · rw [show modalTimeFactor ρ lam a c = fun t ↦ a + c * t from
      funext fun _ ↦ by simp [modalTimeFactor, h0]]
    exact contDiff_const.add (contDiff_const.mul contDiff_id)
  · rw [show modalTimeFactor ρ lam a c = fun t ↦ a * Real.cos (Real.sqrt (lam / ρ) * t) +
        (c / Real.sqrt (lam / ρ)) * Real.sin (Real.sqrt (lam / ρ) * t) from
          funext fun _ ↦ by simp [modalTimeFactor, h0]]
    have hlin : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.sqrt (lam / ρ) * t) := contDiff_const.mul contDiff_id
    exact (contDiff_const.mul hlin.cos).add (contDiff_const.mul hlin.sin)
private lemma abs_modalTimeFactor_le_max {ρ lam a c t R : ℝ} (hρ : 0 < ρ) (hlam : 0 ≤ lam)
    (ht : |t| ≤ R) : |modalTimeFactor ρ lam a c t| ≤ max 1 R * (|a| + |c|) := by
  have hle : |a| + |c| * R ≤ max 1 R * (|a| + |c|) := by
    have hm1 := le_max_left 1 R; have hmR := le_max_right 1 R
    calc |a| + |c| * R ≤ max 1 R * |a| + |c| * max 1 R :=
          add_le_add (le_mul_of_one_le_left (abs_nonneg _) hm1)
            (mul_le_mul_of_nonneg_left hmR (abs_nonneg _))
      _ = max 1 R * (|a| + |c|) := by ring
  refine le_trans ?_ hle; by_cases h0 : lam = 0
  · subst h0; simp only [modalTimeFactor, ↓reduceIte]
    calc |a + c * t| ≤ |a| + |c| * |t| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
      _ ≤ |a| + |c| * R := by gcongr
  · have hω_pos : 0 < Real.sqrt (lam / ρ) :=
      Real.sqrt_pos.mpr (div_pos (lt_of_le_of_ne hlam (Ne.symm h0)) hρ)
    simp only [modalTimeFactor, ite_eq_right_iff.mpr fun heq ↦ absurd heq h0]
    have hsin : |(c / Real.sqrt (lam / ρ)) * Real.sin (Real.sqrt (lam / ρ) * t)| ≤ |c| * R := by
      rw [abs_mul, abs_div, abs_of_pos hω_pos]
      have h1 : |Real.sin (Real.sqrt (lam / ρ) * t)| ≤ Real.sqrt (lam / ρ) * |t| := by
        simpa [abs_mul, abs_of_pos hω_pos] using Real.abs_sin_le_abs (x := Real.sqrt (lam / ρ) * t)
      calc (|c| / Real.sqrt (lam / ρ)) * |Real.sin (Real.sqrt (lam / ρ) * t)|
          ≤ (|c| / Real.sqrt (lam / ρ)) * (Real.sqrt (lam / ρ) * |t|) := by gcongr
        _ = |c| * |t| := by field_simp [hω_pos.ne']
        _ ≤ |c| * R := by gcongr
    exact (abs_add_le _ _).trans (add_le_add ((abs_mul _ _).trans_le
      (mul_le_of_le_one_right (abs_nonneg a) (Real.abs_cos_le_one _))) hsin)
private lemma abs_modalTimeDeriv_le {ρ lam a c t : ℝ} (hρ : 0 < ρ) (hlam : 0 ≤ lam) :
    |modalTimeDeriv ρ lam a c t| ≤ max 1 ρ⁻¹ * (1 + lam) * (|a| + |c|) := by
  have hsqrt : Real.sqrt (lam / ρ) ≤ max 1 ρ⁻¹ * (1 + lam) := by
    have hs : Real.sqrt (lam / ρ) ≤ 1 + lam / ρ := by
      nlinarith [Real.sq_sqrt (div_nonneg hlam hρ.le), Real.sqrt_nonneg (lam / ρ)]
    calc Real.sqrt (lam / ρ) ≤ 1 + lam * ρ⁻¹ := by simpa [div_eq_mul_inv] using hs
      _ ≤ max 1 ρ⁻¹ * 1 + lam * max 1 ρ⁻¹ := add_le_add (le_mul_of_one_le_left (by positivity)
          (le_max_left 1 ρ⁻¹)) (mul_le_mul_of_nonneg_left (le_max_right _ _) hlam)
      _ = max 1 ρ⁻¹ * (1 + lam) := by ring
  have h1 : 1 ≤ max 1 ρ⁻¹ * (1 + lam) := calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
    _ ≤ max 1 ρ⁻¹ * (1 + lam) :=
      mul_le_mul (le_max_left _ _) (by linarith) zero_le_one (by positivity)
  have hbd : |modalTimeDeriv ρ lam a c t| ≤ |a| * Real.sqrt (lam / ρ) + |c| := by
    by_cases h0 : lam = 0
    · subst h0; simp [modalTimeDeriv]
    · simp only [modalTimeDeriv, ite_eq_right_iff.mpr fun heq ↦ absurd heq h0]
      exact (abs_add_le _ _).trans (add_le_add (by
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _))
        ((abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg c) (Real.abs_cos_le_one _))))
  calc |modalTimeDeriv ρ lam a c t|
      ≤ |a| * (max 1 ρ⁻¹ * (1 + lam)) + |c| * (max 1 ρ⁻¹ * (1 + lam)) :=
        hbd.trans (add_le_add (mul_le_mul_of_nonneg_left hsqrt (abs_nonneg _))
          (calc |c| = |c| * 1 := (mul_one _).symm
            _ ≤ |c| * (max 1 ρ⁻¹ * (1 + lam)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)))
    _ = max 1 ρ⁻¹ * (1 + lam) * (|a| + |c|) := by ring
private lemma modal_energy_identity (ρ lam a c t : ℝ) (hρ : 0 < ρ) (hlam : 0 ≤ lam) :
    ρ * modalTimeDeriv ρ lam a c t ^ 2 + lam * modalTimeFactor ρ lam a c t ^ 2 =
      ρ * c ^ 2 + lam * a ^ 2 := by
  by_cases h0 : lam = 0
  · subst h0; simp [modalTimeDeriv, modalTimeFactor]
  · have hpos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm h0)
    have hω_pos : 0 < Real.sqrt (lam / ρ) := Real.sqrt_pos.mpr (div_pos hpos hρ)
    have hω_sq : Real.sqrt (lam / ρ) ^ 2 = lam / ρ := Real.sq_sqrt (div_nonneg hlam hρ.le)
    simp only [modalTimeDeriv, modalTimeFactor, ite_eq_right_iff.mpr fun heq ↦ absurd heq h0]
    set θ := Real.sqrt (lam / ρ) * t
    have hcalc : ρ * (-a * Real.sqrt (lam / ρ) * Real.sin θ + c * Real.cos θ) ^ 2 +
          lam * (a * Real.cos θ + (c / Real.sqrt (lam / ρ)) * Real.sin θ) ^ 2 =
        (ρ * Real.sqrt (lam / ρ) ^ 2 * Real.sin θ ^ 2 + lam * Real.cos θ ^ 2) * a ^ 2 +
          (ρ * Real.cos θ ^ 2 + lam / Real.sqrt (lam / ρ) ^ 2 * Real.sin θ ^ 2) * c ^ 2 +
          2 * a * c * Real.sin θ * Real.cos θ *
            (lam / Real.sqrt (lam / ρ) - ρ * Real.sqrt (lam / ρ)) := by
      field_simp [hω_pos.ne']; ring
    have hcross : lam / Real.sqrt (lam / ρ) - ρ * Real.sqrt (lam / ρ) = 0 := by
      rw [sub_eq_zero, div_eq_iff hω_pos.ne', mul_assoc, ← sq, hω_sq]; field_simp [hρ.ne']
    rw [hcalc, hω_sq, show ρ * (lam / ρ) = lam by field_simp [hρ.ne'],
      show lam / (lam / ρ) = ρ by field_simp [hpos.ne', hρ.ne'], hcross, mul_zero, add_zero,
      ← mul_add lam, ← mul_add ρ, Real.sin_sq_add_cos_sq, Real.cos_sq_add_sin_sq, mul_one, mul_one]
    ring
/-- Finite `M`-term modal Galerkin solution of the peridynamic wave equation. -/
noncomputable def peridynamicFiniteModalSol (ρ : ℝ) (M : ℕ) (lam a c : ℕ → ℝ)
    (w : ℕ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range M, w k x * modalTimeFactor ρ (lam k) (a k) (c k) t
/-- Infinite modal expansion `u(x, t) = ∑' k, w_k(x) · modalTimeFactor ρ λ_k a_k c_k t`. -/
noncomputable def peridynamicModalSeries (ρ : ℝ) (lam a c : ℕ → ℝ)
    (w : ℕ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∑' k : ℕ, w k x * modalTimeFactor ρ (lam k) (a k) (c k) t
/-- Infinite modal series using oscillatory factors (`\eqref{eq:formal-solution}`). -/
noncomputable def paperModalSeries (ρ : ℝ) (lam a b : ℕ → ℝ)
    (w : ℕ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∑' k : ℕ, w k x * paperModalTerm ρ (lam k) (a k) (b k) t
theorem peridynamicModalSeries_eq_paperModalSeries (ρ : ℝ) (lam a c : ℕ → ℝ)
    (w : ℕ → ℝ → ℝ) (hnonsec : ∀ k : ℕ, lam k ≠ 0 ∨ c k = 0) (x t : ℝ) :
    peridynamicModalSeries ρ lam a c w x t =
      paperModalSeries ρ lam a (fun k ↦ c k / Real.sqrt (lam k / ρ)) w x t := by
  simp only [peridynamicModalSeries, paperModalSeries]
  congr 1; ext k; rw [modalTimeFactor_eq_paperModalTerm ρ (lam k) (a k) (c k) t (hnonsec k)]
/-- Total kinetic plus nonlocal elastic strain energy `(ρ/2) ∫ u_t^2 + (1/2) ∫ (-𝓛 u) u`. -/
noncomputable def peridynamicEnergy (Ω : Set ℝ) (δ ρ : ℝ) (C : ℝ → ℝ) (u ut : ℝ → ℝ) : ℝ :=
  (ρ / 2) * (∫ x in Ω, ut x ^ 2) + (1 / 2) * ∫ x in Ω, (-nonlocalPeridynamicOp Ω δ C u x) * u x
theorem peridynamicFiniteModalSol_satisfies_pde {Ω : Set ℝ} {δ ρ : ℝ} (hρ : 0 < ρ)
    {C : ℝ → ℝ} {M : ℕ} {lam a c : ℕ → ℝ} {w : ℕ → ℝ → ℝ} (hlam_nn : ∀ k < M, 0 ≤ lam k)
    (heig : ∀ k < M, ∀ x ∈ Ω, -nonlocalPeridynamicOp Ω δ C (w k) x = lam k * w k x)
    (hint : ∀ k < M, ∀ x ∈ Ω,
      IntegrableOn (fun x' ↦ C (x - x') * (w k x' - w k x)) (Ω ∩ Metric.closedBall x δ)) :
    (∀ x : ℝ, ContDiff ℝ ⊤ (fun t ↦ peridynamicFiniteModalSol ρ M lam a c w x t)) ∧
    (∀ x ∈ Ω, ∀ t : ℝ,
      ρ * deriv (deriv (fun s ↦ peridynamicFiniteModalSol ρ M lam a c w x s)) t =
        nonlocalPeridynamicOp Ω δ C (fun y ↦ peridynamicFiniteModalSol ρ M lam a c w y t) x) ∧
    (∀ x : ℝ, peridynamicFiniteModalSol ρ M lam a c w x 0 = ∑ k ∈ Finset.range M, a k * w k x) ∧
    (∀ x : ℝ, deriv (fun s ↦ peridynamicFiniteModalSol ρ M lam a c w x s) 0 =
      ∑ k ∈ Finset.range M, c k * w k x) := by
  have hd1 : ∀ (x t : ℝ), HasDerivAt (fun s ↦ peridynamicFiniteModalSol ρ M lam a c w x s)
      (∑ k ∈ Finset.range M, w k x * modalTimeDeriv ρ (lam k) (a k) (c k) t) t := fun x t ↦
    HasDerivAt.fun_sum fun k hk ↦ (hasDerivAt_modalTimeFactor ρ (lam k) (a k) (c k) t hρ
      (hlam_nn k (Finset.mem_range.mp hk))).const_mul (w k x)
  have hd2 : ∀ (x t : ℝ), HasDerivAt (deriv (fun s ↦ peridynamicFiniteModalSol ρ M lam a c w x s))
      (∑ k ∈ Finset.range M, w k x * (-(lam k / ρ) * modalTimeFactor ρ (lam k) (a k) (c k) t)) t :=
    fun x t ↦ by
      rw [show deriv (fun s ↦ peridynamicFiniteModalSol ρ M lam a c w x s) = fun s ↦
        ∑ k ∈ Finset.range M, w k x * modalTimeDeriv ρ (lam k) (a k) (c k) s from
          funext fun s ↦ (hd1 x s).deriv]
      exact HasDerivAt.fun_sum fun k hk ↦ (hasDerivAt_modalTimeDeriv ρ (lam k) (a k) (c k) t hρ
        (hlam_nn k (Finset.mem_range.mp hk))).const_mul (w k x)
  refine ⟨fun x ↦ ContDiff.sum fun _ _ ↦ contDiff_const.mul (contDiff_modalTimeFactor _ _ _ _),
      fun x hx t ↦ ?_, fun x ↦ by simp [peridynamicFiniteModalSol, mul_comm],
      fun x ↦ by rw [(hd1 x 0).deriv]; simp [mul_comm]⟩
  rw [(hd2 x t).deriv, Finset.mul_sum, show (fun y ↦ peridynamicFiniteModalSol ρ M lam a c w y t) =
      fun y ↦ ∑ k ∈ Finset.range M, modalTimeFactor ρ (lam k) (a k) (c k) t * w k y from
        funext fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
    nonlocalPeridynamicOp_finsetSum (Finset.range M)
      (fun k hk ↦ hint k (Finset.mem_range.mp hk) x hx)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [show nonlocalPeridynamicOp Ω δ C (w k) x = -(lam k * w k x) by
    linarith [heig k (Finset.mem_range.mp hk) x hx]]; field_simp [hρ.ne']
theorem peridynamicFiniteModalSol_energy_conserved {Ω : Set ℝ} {δ ρ : ℝ} (hρ : 0 < ρ)
    {C : ℝ → ℝ} {M : ℕ} {lam a c : ℕ → ℝ} {w : ℕ → ℝ → ℝ}
    (hΩ_meas : MeasurableSet Ω) (hlam_nn : ∀ k < M, 0 ≤ lam k)
    (heig : ∀ k < M, ∀ x ∈ Ω, -nonlocalPeridynamicOp Ω δ C (w k) x = lam k * w k x)
    (hint_op : ∀ k < M, ∀ x ∈ Ω,
      IntegrableOn (fun x' ↦ C (x - x') * (w k x' - w k x)) (Ω ∩ Metric.closedBall x δ))
    (hint_sq : ∀ j < M, ∀ k < M, IntegrableOn (fun x ↦ w j x * w k x) Ω)
    (horth : ∀ j < M, ∀ k < M, j ≠ k → ∫ x in Ω, w j x * w k x = 0) (t : ℝ) :
    let u := fun s x ↦ peridynamicFiniteModalSol ρ M lam a c w x s
    let ut := fun s x ↦ deriv (fun r ↦ peridynamicFiniteModalSol ρ M lam a c w x r) s
    peridynamicEnergy Ω δ ρ C (u t) (ut t) = peridynamicEnergy Ω δ ρ C (u 0) (ut 0) := by
  intro u ut
  have hut : ∀ s x : ℝ, ut s x = ∑ k ∈ Finset.range M,
      w k x * modalTimeDeriv ρ (lam k) (a k) (c k) s := fun s x ↦
    (HasDerivAt.fun_sum fun k hk ↦ (hasDerivAt_modalTimeFactor ρ (lam k) (a k) (c k) s hρ
      (hlam_nn k (Finset.mem_range.mp hk))).const_mul (w k x)).deriv
  have hbilin : ∀ (α : ℕ → ℕ → ℝ),
      ∫ x in Ω, ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M, α j k * (w j x * w k x) =
        ∑ k ∈ Finset.range M, α k k * ∫ x in Ω, w k x ^ 2 := fun α ↦ by
    rw [MeasureTheory.integral_finsetSum _ (fun j hj ↦ MeasureTheory.integrable_finsetSum _
      fun k hk ↦ (hint_sq j (Finset.mem_range.mp hj) k (Finset.mem_range.mp hk)).const_mul _)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ (fun k hk ↦
      (hint_sq j (Finset.mem_range.mp hj) k (Finset.mem_range.mp hk)).const_mul _),
      Finset.sum_eq_single j (fun k hk hkj ↦ by
        rw [integral_const_mul, horth j (Finset.mem_range.mp hj) k
          (Finset.mem_range.mp hk) hkj.symm, mul_zero])
        (fun hj' ↦ absurd hj hj'), integral_const_mul]; simp only [← sq]
  have hE : ∀ s : ℝ, peridynamicEnergy Ω δ ρ C (u s) (ut s) = (1 / 2 : ℝ) * ∑ k ∈ Finset.range M,
      (ρ * modalTimeDeriv ρ (lam k) (a k) (c k) s ^ 2 +
        lam k * modalTimeFactor ρ (lam k) (a k) (c k) s ^ 2) * ∫ x in Ω, w k x ^ 2 := fun s ↦ by
    have hnorm : ∫ x in Ω, ut s x ^ 2 =
        ∑ k ∈ Finset.range M, modalTimeDeriv ρ (lam k) (a k) (c k) s ^ 2 * ∫ x in Ω, w k x ^ 2 := by
      rw [show (fun x : ℝ ↦ ut s x ^ 2) = fun x : ℝ ↦ ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
          (modalTimeDeriv ρ (lam j) (a j) (c j) s * modalTimeDeriv ρ (lam k) (a k) (c k) s) *
            (w j x * w k x) from funext fun x ↦ by
        rw [hut s x, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hbilin]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hpot : ∫ x in Ω, (-nonlocalPeridynamicOp Ω δ C (u s) x) * u s x = ∑ k ∈ Finset.range M,
        lam k * modalTimeFactor ρ (lam k) (a k) (c k) s ^ 2 * ∫ x in Ω, w k x ^ 2 := by
      rw [setIntegral_congr_fun hΩ_meas (fun x hx ↦ by
          rw [show u s = fun y ↦ ∑ k ∈ Finset.range M,
              modalTimeFactor ρ (lam k) (a k) (c k) s * w k y from
                funext fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
            nonlocalPeridynamicOp_finsetSum (Finset.range M)
              (fun k hk ↦ hint_op k (Finset.mem_range.mp hk) x hx),
            ← Finset.sum_neg_distrib, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [show -(modalTimeFactor ρ (lam j) (a j) (c j) s *
            nonlocalPeridynamicOp Ω δ C (w j) x) = modalTimeFactor ρ (lam j) (a j) (c j) s *
              (-nonlocalPeridynamicOp Ω δ C (w j) x) by ring,
            heig j (Finset.mem_range.mp hj) x hx]; ring :
          ∀ x ∈ Ω, (-nonlocalPeridynamicOp Ω δ C (u s) x) * u s x = ∑ j ∈ Finset.range M,
            ∑ k ∈ Finset.range M, (lam j * modalTimeFactor ρ (lam j) (a j) (c j) s *
              modalTimeFactor ρ (lam k) (a k) (c k) s) * (w j x * w k x)), hbilin]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [peridynamicEnergy, hnorm, hpot, Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hE t, hE 0]; congr 1; exact Finset.sum_congr rfl fun k hk ↦ by
    rw [modal_energy_identity ρ (lam k) (a k) (c k) t hρ (hlam_nn k (Finset.mem_range.mp hk)),
      modalTimeDeriv_zero, modalTimeFactor_zero]
private lemma summable_modal_zero {lam a c : ℕ → ℝ} (w : ℕ → ℝ → ℝ) (x : ℝ)
    (hlam_nn : ∀ k, 0 ≤ lam k)
    (hs : Summable (fun k ↦ (1 + lam k) * (|a k| + |c k|) * |w k x|)) (f : ℕ → ℝ)
    (hf : ∀ k, |f k| ≤ |a k| + |c k|) : Summable fun k ↦ w k x * f k :=
  Summable.of_norm_bounded hs fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul]; have h1 : 1 ≤ 1 + lam k := by linarith [hlam_nn k]
    have h2 : |f k| ≤ |a k| + |c k| := hf k
    calc |w k x| * |f k| = 1 * |f k| * |w k x| := by ring
      _ ≤ (1 + lam k) * (|a k| + |c k|) * |w k x| := by gcongr
private lemma mem_Ioo_abs_add_one (t : ℝ) : t ∈ Set.Ioo (-(|t| + 1)) (|t| + 1) :=
  ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
theorem peridynamicModalSeries_satisfies_pde {Ω : Set ℝ} {δ ρ : ℝ} (hρ : 0 < ρ)
    {C : ℝ → ℝ} {lam a c : ℕ → ℝ} {w : ℕ → ℝ → ℝ}
    (hΩ_meas : MeasurableSet Ω) (hlam_nn : ∀ k, 0 ≤ lam k)
    (heig : ∀ k, ∀ x ∈ Ω, -nonlocalPeridynamicOp Ω δ C (w k) x = lam k * w k x)
    (hint_op : ∀ k, ∀ x ∈ Ω,
      IntegrableOn (fun x' ↦ C (x - x') * (w k x' - w k x)) (Ω ∩ Metric.closedBall x δ))
    (hsum_x : ∀ x ∈ Ω, Summable (fun k ↦ (1 + lam k) * (|a k| + |c k|) * |w k x|))
    (hsum_op : ∀ x ∈ Ω, Summable (fun k ↦ (|a k| + |c k|) *
      ∫ x' in Ω ∩ Metric.closedBall x δ, |C (x - x') * (w k x' - w k x)|)) :
    (∀ x ∈ Ω, ContDiff ℝ 2 (fun t ↦ peridynamicModalSeries ρ lam a c w x t)) ∧
    (∀ x ∈ Ω, ∀ t : ℝ,
      ρ * deriv (deriv (fun s ↦ peridynamicModalSeries ρ lam a c w x s)) t =
        nonlocalPeridynamicOp Ω δ C (fun y ↦ peridynamicModalSeries ρ lam a c w y t) x) ∧
    (∀ x : ℝ, peridynamicModalSeries ρ lam a c w x 0 = ∑' k, a k * w k x) ∧
    (∀ x ∈ Ω, deriv (fun s ↦ peridynamicModalSeries ρ lam a c w x s) 0 = ∑' k, c k * w k x) := by
  have hhd1 : ∀ x ∈ Ω, ∀ t : ℝ, HasDerivAt (fun s ↦ peridynamicModalSeries ρ lam a c w x s)
      (∑' k, w k x * modalTimeDeriv ρ (lam k) (a k) (c k) t) t := fun x hx t ↦ by
    let R : ℝ := |t| + 1; have hR : 0 < R := by positivity
    have hg0 : Summable fun k ↦ w k x * modalTimeFactor ρ (lam k) (a k) (c k) 0 := by
      simpa only [modalTimeFactor_zero] using summable_modal_zero w x hlam_nn (hsum_x x hx) a
        (fun k ↦ le_add_of_nonneg_right (abs_nonneg _))
    refine hasDerivAt_tsum_of_isPreconnected ((hsum_x x hx).mul_left (max 1 ρ⁻¹))
      isOpen_Ioo isPreconnected_Ioo (fun k y _ ↦ (hasDerivAt_modalTimeFactor ρ (lam k) (a k)
        (c k) y hρ (hlam_nn k)).const_mul (w k x)) (fun k y _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        calc |w k x| * |modalTimeDeriv ρ (lam k) (a k) (c k) y|
            ≤ |w k x| * (max 1 ρ⁻¹ * (1 + lam k) * (|a k| + |c k|)) :=
              mul_le_mul_of_nonneg_left (abs_modalTimeDeriv_le hρ (hlam_nn k)) (abs_nonneg _)
          _ = max 1 ρ⁻¹ * ((1 + lam k) * (|a k| + |c k|) * |w k x|) := by ring)
      ⟨neg_lt_zero.mpr hR, hR⟩ hg0 (mem_Ioo_abs_add_one t)
  have hhd2_bound : ∀ (x R : ℝ) (k : ℕ) {y : ℝ}, |y| ≤ R →
      ‖w k x * (-(lam k / ρ) * modalTimeFactor ρ (lam k) (a k) (c k) y)‖ ≤
        (ρ⁻¹ * max 1 R) * ((1 + lam k) * (|a k| + |c k|) * |w k x|) := fun x R k y hy ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_div,
      abs_of_nonneg (hlam_nn k), abs_of_pos hρ]
    have hbd := abs_modalTimeFactor_le_max (a := a k) (c := c k) hρ (hlam_nn k) hy
    have hdiv : lam k / ρ ≤ (1 + lam k) * ρ⁻¹ := by rw [div_eq_mul_inv]; gcongr; linarith
    have hnn : 0 ≤ (1 + lam k) * ρ⁻¹ := mul_nonneg (by linarith [hlam_nn k]) (inv_nonneg.mpr hρ.le)
    calc |w k x| * ((lam k / ρ) * |modalTimeFactor ρ (lam k) (a k) (c k) y|)
        ≤ |w k x| * (((1 + lam k) * ρ⁻¹) * (max 1 R * (|a k| + |c k|))) := by gcongr
      _ = (ρ⁻¹ * max 1 R) * ((1 + lam k) * (|a k| + |c k|) * |w k x|) := by ring
  have hhd2 : ∀ x ∈ Ω, ∀ t : ℝ, HasDerivAt (deriv (fun s ↦ peridynamicModalSeries ρ lam a c w x s))
      (∑' k, w k x * (-(lam k / ρ) * modalTimeFactor ρ (lam k) (a k) (c k) t)) t :=
    fun x hx t ↦ by
      rw [show deriv (fun s ↦ peridynamicModalSeries ρ lam a c w x s) = fun s ↦ ∑' k,
        w k x * modalTimeDeriv ρ (lam k) (a k) (c k) s from funext fun s ↦ (hhd1 x hx s).deriv]
      let R : ℝ := |t| + 1; have hR : 0 < R := by positivity
      have hg0 : Summable fun k ↦ w k x * modalTimeDeriv ρ (lam k) (a k) (c k) 0 := by
        simpa only [modalTimeDeriv_zero] using summable_modal_zero w x hlam_nn (hsum_x x hx) c
          (fun k ↦ le_add_of_nonneg_left (abs_nonneg _))
      refine hasDerivAt_tsum_of_isPreconnected ((hsum_x x hx).mul_left (ρ⁻¹ * max 1 R))
        isOpen_Ioo isPreconnected_Ioo (fun k y _ ↦ (hasDerivAt_modalTimeDeriv ρ (lam k) (a k)
          (c k) y hρ (hlam_nn k)).const_mul (w k x))
        (fun k y hy ↦ hhd2_bound x R k (abs_le.mpr ⟨hy.1.le, hy.2.le⟩))
        ⟨neg_lt_zero.mpr hR, hR⟩ hg0 (mem_Ioo_abs_add_one t)
  have hcont2 : ∀ x ∈ Ω, ContDiff ℝ 2 (fun t ↦ peridynamicModalSeries ρ lam a c w x t) :=
    fun x hx ↦ by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
      refine ⟨fun t ↦ (hhd1 x hx t).differentiableAt, by simp, ?_⟩
      rw [contDiff_one_iff_deriv]; refine ⟨fun t ↦ (hhd2 x hx t).differentiableAt, ?_⟩
      rw [continuous_iff_continuousAt]; intro t₀; let R : ℝ := |t₀| + 1
      rw [show deriv (deriv (fun s ↦ peridynamicModalSeries ρ lam a c w x s)) = fun s ↦
        ∑' k, w k x * (-(lam k / ρ) * modalTimeFactor ρ (lam k) (a k) (c k) s) from
          funext fun s ↦ (hhd2 x hx s).deriv]
      exact (continuousOn_tsum (s := Set.Ioo (-R) R) (fun k ↦ (continuous_const.mul
          (continuous_const.mul (contDiff_modalTimeFactor ρ (lam k) (a k)
            (c k)).continuous)).continuousOn) ((hsum_x x hx).mul_left (ρ⁻¹ * max 1 R))
        (fun k t ht ↦ hhd2_bound x R k (abs_le.mpr ⟨ht.1.le, ht.2.le⟩))).continuousAt
        (isOpen_Ioo.mem_nhds (mem_Ioo_abs_add_one t₀))
  refine ⟨hcont2, fun x hx t ↦ ?_, fun x ↦ by simp [peridynamicModalSeries, mul_comm],
      fun x hx ↦ by rw [(hhd1 x hx 0).deriv]; simp [mul_comm]⟩
  have hsum_y : ∀ y ∈ Ω, Summable fun k ↦ w k y * modalTimeFactor ρ (lam k) (a k) (c k) t :=
    fun y hy ↦ Summable.of_norm_bounded ((hsum_x y hy).mul_left (max 1 |t|)) fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have hl1 : 1 ≤ 1 + lam k := by linarith [hlam_nn k]
      have hm1 : 1 ≤ max 1 |t| := le_max_left _ _
      calc |w k y| * |modalTimeFactor ρ (lam k) (a k) (c k) t|
          ≤ |w k y| * (max 1 |t| * (|a k| + |c k|)) :=
            mul_le_mul_of_nonneg_left (abs_modalTimeFactor_le_max hρ (hlam_nn k) (le_refl |t|))
              (abs_nonneg _)
        _ = max 1 |t| * (1 * (|a k| + |c k|) * |w k y|) := by ring
        _ ≤ max 1 |t| * ((1 + lam k) * (|a k| + |c k|) * |w k y|) := by gcongr
  have hF_int : ∀ k : ℕ, IntegrableOn (fun x' ↦
      C (x - x') * ((w k x' - w k x) * modalTimeFactor ρ (lam k) (a k) (c k) t))
      (Ω ∩ Metric.closedBall x δ) := fun k ↦ by
    rw [show (fun x' : ℝ ↦ C (x - x') * ((w k x' - w k x) *
          modalTimeFactor ρ (lam k) (a k) (c k) t)) =
      fun x' : ℝ ↦ modalTimeFactor ρ (lam k) (a k) (c k) t * (C (x - x') * (w k x' - w k x)) from
        funext fun _ ↦ by ring]; exact (hint_op k x hx).const_mul _
  have hF_sum : Summable (fun k ↦ ∫ x' in Ω ∩ Metric.closedBall x δ,
      ‖C (x - x') * ((w k x' - w k x) * modalTimeFactor ρ (lam k) (a k) (c k) t)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ by
      calc ∫ x' in Ω ∩ Metric.closedBall x δ,
              ‖C (x - x') * ((w k x' - w k x) * modalTimeFactor ρ (lam k) (a k) (c k) t)‖
          = |modalTimeFactor ρ (lam k) (a k) (c k) t| *
              ∫ x' in Ω ∩ Metric.closedBall x δ, |C (x - x') * (w k x' - w k x)| := by
            rw [← integral_const_mul]; congr 1; ext x'
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]; ring
        _ ≤ (max 1 |t| * (|a k| + |c k|)) *
              ∫ x' in Ω ∩ Metric.closedBall x δ, |C (x - x') * (w k x' - w k x)| :=
            mul_le_mul_of_nonneg_right (abs_modalTimeFactor_le_max hρ (hlam_nn k) (le_refl |t|))
              (integral_nonneg fun _ ↦ abs_nonneg _)
        _ = max 1 |t| * ((|a k| + |c k|) *
              ∫ x' in Ω ∩ Metric.closedBall x δ, |C (x - x') * (w k x' - w k x)|) := by ring)
      ((hsum_op x hx).mul_left (max 1 |t|))
  have hcongr_op : nonlocalPeridynamicOp Ω δ C
        (fun y ↦ peridynamicModalSeries ρ lam a c w y t) x =
      ∫ x' in Ω ∩ Metric.closedBall x δ, ∑' k : ℕ,
        C (x - x') * ((w k x' - w k x) * modalTimeFactor ρ (lam k) (a k) (c k) t) := by
    rw [nonlocalPeridynamicOp_def]
    refine setIntegral_congr_fun (hΩ_meas.inter measurableSet_closedBall) fun x' hx' ↦ ?_
    simp only [peridynamicModalSeries]
    rw [← (hsum_y x' hx'.1).tsum_sub (hsum_y x hx), ← tsum_mul_left]; congr 1; ext k; ring
  rw [hcongr_op, ← integral_tsum_of_summable_integral_norm hF_int hF_sum, (hhd2 x hx t).deriv,
    ← tsum_mul_left]; congr 1; ext k
  have heig_k : nonlocalPeridynamicOp Ω δ C (w k) x = -(lam k * w k x) := by linarith [heig k x hx]
  have hpull : ∫ x' in Ω ∩ Metric.closedBall x δ,
        C (x - x') * ((w k x' - w k x) * modalTimeFactor ρ (lam k) (a k) (c k) t) =
      modalTimeFactor ρ (lam k) (a k) (c k) t * nonlocalPeridynamicOp Ω δ C (w k) x := by
    rw [nonlocalPeridynamicOp_def, ← integral_const_mul]; congr 1; ext x'; ring
  rw [hpull, heig_k]; field_simp [hρ.ne']
theorem peridynamicModalSeries_initial_L2_eq {Ω : Set ℝ}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))) {w : ℕ → ℝ → ℝ}
    (hw_mem : ∀ k, MemLp (w k) 2 (volume.restrict Ω))
    (hw_eq : ∀ k, (hw_mem k).toLp (w k) = b k)
    {u0 v0 : ℝ → ℝ} (hu0 : MemLp u0 2 (volume.restrict Ω)) (hv0 : MemLp v0 2 (volume.restrict Ω)) :
    (∀ k, ∫ x in Ω, w k x ^ 2 = 1) ∧
    (∀ k, modalCosCoeff Ω u0 (w k) = ⟪b k, hu0.toLp u0⟫_ℝ) ∧
    (∀ k, modalVelCoeff Ω v0 (w k) = ⟪b k, hv0.toLp v0⟫_ℝ) ∧
    HasSum (fun k : ℕ ↦ modalCosCoeff Ω u0 (w k) • b k) (hu0.toLp u0) ∧
    HasSum (fun k : ℕ ↦ modalVelCoeff Ω v0 (w k) • b k) (hv0.toLp v0) := by
  have hnorm_one : ∀ k, ∫ x in Ω, w k x ^ 2 = 1 := fun k ↦ by
    have h1 : ⟪b k, b k⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow]
    have h2 : ⟪(hw_mem k).toLp (w k), (hw_mem k).toLp (w k)⟫_ℝ = ∫ x in Ω, w k x ^ 2 := by
      rw [MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [(hw_mem k).coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, sq]
    linarith [hw_eq k ▸ h2, h1]
  have hcoeff : ∀ (f : ℝ → ℝ) (hf : MemLp f 2 (volume.restrict Ω)) (k : ℕ),
      (∫ x in Ω, f x * w k x) / (∫ x in Ω, w k x ^ 2) = ⟪b k, hf.toLp f⟫_ℝ := fun f hf k ↦ by
    rw [hnorm_one k, div_one, ← hw_eq k, MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, (hw_mem k).coeFn_toLp] with x hfx hwx
    rw [hfx, hwx, RCLike.inner_apply, conj_trivial]
  refine ⟨hnorm_one, fun k ↦ hcoeff u0 hu0 k, fun k ↦ hcoeff v0 hv0 k,
    by simpa only [modalCosCoeff, hcoeff u0 hu0, ← b.repr_apply_apply (hu0.toLp u0)] using
      b.hasSum_repr (hu0.toLp u0),
    by simpa only [modalVelCoeff, hcoeff v0 hv0, ← b.repr_apply_apply (hv0.toLp v0)] using
      b.hasSum_repr (hv0.toLp v0)⟩
theorem peridynamicModalSeries_modal_energy_conserved {Ω : Set ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {lam a c : ℕ → ℝ} {w : ℕ → ℝ → ℝ} (hlam_nn : ∀ k, 0 ≤ lam k) (t : ℝ) :
    ∑' k : ℕ, (1 / 2 : ℝ) * (ρ * modalTimeDeriv ρ (lam k) (a k) (c k) t ^ 2 +
        lam k * modalTimeFactor ρ (lam k) (a k) (c k) t ^ 2) * ∫ x in Ω, w k x ^ 2 =
      ∑' k : ℕ, (1 / 2 : ℝ) * (ρ * c k ^ 2 + lam k * a k ^ 2) * ∫ x in Ω, w k x ^ 2 := by
  congr 1; ext k; rw [modal_energy_identity ρ (lam k) (a k) (c k) t hρ (hlam_nn k)]
/-- Joint intended-domain witness exercising benchmark Gaussian micromodulus, Lobatto nodes,
Chebyshev discrete system, antiperiodic BVP, and time-dependent wave energy conservation. -/
theorem intendedDomain_nonvacuity_witness :
    (∫ x : ℝ, benchmarkGaussianMicromodulus x = 4) ∧
    (0 < ∫ x in (-3 : ℝ)..3, benchmarkGaussianMicromodulus x ∧
      ∫ x in (-3 : ℝ)..3, benchmarkGaussianMicromodulus x < 4) ∧
    (chebyshevMassMatrix 4).PosDef ∧ StrictMono (gaussChebyshevLobattoNode 4) ∧
    (∀ lam wHat, SatisfiesDiscreteChebyshevVariational 3 benchmarkGaussianMicromodulus 4 lam
      (chebyshevApprox 4 wHat) ↔
      (chebyshevExactStiffnessMatrix 3 benchmarkGaussianMicromodulus 4).mulVec wHat =
        lam • (chebyshevMassMatrix 4).mulVec wHat) ∧
    IsAntiperiodicBVPSolution 2 (fun _ ↦ 1) 2 (fun x ↦ x) ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ t : ℝ, 1 * deriv (deriv (fun s ↦
      peridynamicFiniteModalSol 1 1 (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ y ↦ y) x s)) t =
        nonlocalPeridynamicOp (Set.Icc (-1) 1) 2 (fun _ ↦ 1) (fun y ↦
          peridynamicFiniteModalSol 1 1 (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ z ↦ z) y t) x) ∧
    (∀ t : ℝ, peridynamicEnergy (Set.Icc (-1) 1) 2 1 (fun _ ↦ 1)
      (fun x ↦ peridynamicFiniteModalSol 1 1 (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ y ↦ y) x t)
      (fun x ↦ deriv (fun s ↦ peridynamicFiniteModalSol 1 1 (fun _ ↦ 2) (fun _ ↦ 1)
        (fun _ ↦ 0) (fun _ y ↦ y) x s) t) =
      peridynamicEnergy (Set.Icc (-1) 1) 2 1 (fun _ ↦ 1)
        (fun x ↦ peridynamicFiniteModalSol 1 1 (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ 0)
          (fun _ y ↦ y) x 0)
        (fun x ↦ deriv (fun s ↦ peridynamicFiniteModalSol 1 1 (fun _ ↦ 2) (fun _ ↦ 1)
          (fun _ ↦ 0) (fun _ y ↦ y) x s) 0)) := by
  have hC_bdd : ∃ B : ℝ, ∀ y ∈ Set.Icc (-(2 * Real.pi)) (2 * Real.pi),
      |benchmarkGaussianMicromodulus y| ≤ B :=
    ⟨4 / Real.sqrt Real.pi, fun y _ ↦ by
      rw [abs_of_pos (benchmarkGaussianMicromodulus_pos y), benchmarkGaussianMicromodulus_def]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by norm_num)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg y)))) (Real.sqrt_nonneg _)⟩
  have heig : ∀ k < 1, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      -nonlocalPeridynamicOp (Set.Icc (-1) 1) 2 (fun _ ↦ 1) (fun y ↦ y) x = 2 * x :=
    fun _ _ x hx ↦ isAntiperiodicBVPSolution_linear_witness.1 x hx
  have hint_op : ∀ k < 1, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      IntegrableOn (fun x' : ℝ ↦ (1 : ℝ) * (x' - x)) (Set.Icc (-1 : ℝ) 1 ∩ Metric.closedBall x 2) :=
    fun _ _ x _ ↦ ((continuous_const.mul (continuous_id.sub
      continuous_const)).continuousOn.integrableOn_Icc).mono_set Set.inter_subset_left
  refine ⟨integral_benchmarkGaussianMicromodulus,
    integral_Icc_benchmarkGaussianMicromodulus_bounds (by norm_num),
    chebyshevMassMatrix_posDef 4, strictMono_gaussChebyshevLobattoNode (by norm_num),
    fun lam wHat ↦ chebyshevExactStiffnessMatrix_mulVec_eq_iff 3
      continuous_benchmarkGaussianMicromodulus.aestronglyMeasurable hC_bdd 4 lam wHat,
    isAntiperiodicBVPSolution_linear_witness,
    (peridynamicFiniteModalSol_satisfies_pde one_pos (fun _ _ ↦ by norm_num) heig hint_op).2.1,
    fun t ↦ peridynamicFiniteModalSol_energy_conserved one_pos measurableSet_Icc
      (fun _ _ ↦ by norm_num) heig hint_op
      (fun _ _ _ _ ↦ (continuous_id.mul continuous_id).continuousOn.integrableOn_Icc)
      (fun _ _ _ _ hne ↦ by omega) t⟩

end Papers.arxiv_2105_14483
end
