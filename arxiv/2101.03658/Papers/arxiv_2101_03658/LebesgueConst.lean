module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanting Lu, Heping Wang, "Approximation and
   quadrature by weighted least squares polynomials on the sphere", arXiv:2101.03658,
   https://arxiv.org/abs/2101.03658. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03658.DaiSampling
public import Papers.arxiv_2101_03658.MZExistence
public import Papers.arxiv_2101_03658.SphereProjLebesgue
public import Papers.arxiv_2101_03658.WLSFrameQuad

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Log
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Christoffel Functions, Lebesgue Constants, and Uniform Approximation Bounds

Formalizes Section 3 Christoffel functions and Section 1 Lebesgue-constant estimates of Wanting Lu
and Heping Wang, `arXiv:2101.03658`, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Christoffel functions and Dunkl–Xu Theorem 3.5.6** (`christoffelL2`, `christoffelDiscrete`,
   `christoffelL2_eq_inv_reproducingKernel`, `IsMZLayer.christoffelDiscrete_eq_inv_discreteKernel`,
   and two-sided comparisons `(3.10)` and `(3.11)`).
2. **Theorem 1.4** (`theorem_1_4`, `theorem_1_4_mzFamily`):
   `n^{(d-1)/2} ≪ ‖L_n‖ ≪ κ^{1/2} n^{d/2}` via the Marcinkiewicz–Berman projection lower bound
   and the Cauchy–Schwarz/Christoffel upper bound.
3. **Remark 1.5 (`κ = 1` hyperinterpolation sharp bound)** (`remark_1_5_hyperinterpolation`):
   unconditional proof of `‖L_n‖ ≍ n^{(d-1)/2}` when `A = B`, using the equivalence `L_n = H_n`,
   the local discrete measure bound, and a dyadic spherical-shell decomposition around `± u`.
4. **Uniform Lebesgue conjecture, Remark 1.6, and non-vacuity**:
   `WLSUniformLebesgueConjecture`, `theorem_1_4_of_conjecture`, `bestUniformApprox`,
   `lebesgue_ineq_wlsOp`, `remark_1_6`, and explicit non-vacuity witnesses (`theorem_1_4_nonempty`,
   `remark_1_6_nonempty`, and the cross-polytope degree-2 exact quadrature witness
   `remark_1_5_hyperinterpolation_nonempty`).

## Source correspondence

* `main.tex:466-471, 898-934`: Theorem 1.4, `(3.10)`, `(3.11)`,
  Christoffel functions `Φ_n`, `Ψ_n`, and Dunkl–Xu Theorem 3.5.6.
* `main.tex:474-480`: Remark 1.5 and the uniform Lebesgue
  constant conjecture `‖L_n‖ ≪ n^{(d-1)/2}`.
* `main.tex:483-490`: Remark 1.6 and best uniform polynomial
  approximation `E_n(f)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_03658

open MeasureTheory Metric MvPolynomial Set TauCeti TauCeti.Probability
open scoped ENNReal RealInnerProductSpace Topology

/-! ### 1. Christoffel Functions and Dunkl–Xu Theorem 3.5.6 -/

/-- Continuous `L²(σ)` Christoffel function on the sphere for polynomials of degree at most `n`. -/
def christoffelL2 (d n : ℕ) (x : Sphere d) : ℝ :=
  sInf {v : ℝ | ∃ p ∈ spherePolySubmodule d n, |p x| = 1 ∧ v = sphereL2NormSq d p}

/-- Definitional unfolding of `christoffelL2`. -/
theorem christoffelL2_def (d n : ℕ) (x : Sphere d) :
    christoffelL2 d n x =
      sInf {v : ℝ | ∃ p ∈ spherePolySubmodule d n, |p x| = 1 ∧ v = sphereL2NormSq d p} := (rfl)

/-- Discrete Christoffel function associated with nodes `x` and weights `τ` on `Π_n^d`. -/
def christoffelDiscrete (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ)
    (u : Sphere d) : ℝ :=
  sInf {v : ℝ | ∃ p ∈ spherePolySubmodule d n, |p u| = 1 ∧ v = discreteNormSq x τ p}

/-- Definitional unfolding of `christoffelDiscrete`. -/
theorem christoffelDiscrete_def (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ)
    (u : Sphere d) :
    christoffelDiscrete d n l x τ u =
      sInf {v : ℝ | ∃ p ∈ spherePolySubmodule d n, |p u| = 1 ∧ v = discreteNormSq x τ p} :=
  (rfl)

private lemma sq_sphereL2Inner_le (d : ℕ) (f g : C(Sphere d, ℝ)) :
    (sphereL2Inner d f g) ^ 2 ≤ sphereL2NormSq d f * sphereL2NormSq d g := by
  rw [sphereL2Inner_cont_eq_inner_toLp, sphereL2NormSq_cont_eq_norm_sq_toLp,
    sphereL2NormSq_cont_eq_norm_sq_toLp, ← sq_abs, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

private lemma sphereL2Inner_reproducingKernelCont (d n : ℕ) {p : C(Sphere d, ℝ)}
    (hp : p ∈ spherePolySubmodule d n) (u : Sphere d) :
    sphereL2Inner d p (reproducingKernelCont d n u) = p u := by
  rw [sphereL2Inner_def]
  have hfun : (fun y : Sphere d ↦ p y * reproducingKernelCont d n u y) =
      fun y ↦ p y * reproducingKernel d n u y :=
    funext fun y ↦ by rw [reproducingKernelCont_apply, reproducingKernel_symm]
  rw [hfun, reproducing_property hp u]

private lemma sphereL2NormSq_reproducingKernelCont (d n : ℕ) (u : Sphere d) :
    sphereL2NormSq d (reproducingKernelCont d n u) = reproducingKernel d n u u := by
  rw [sphereL2NormSq_eq_inner,
    sphereL2Inner_reproducingKernelCont d n (reproducingKernelCont_mem d n u) u,
    reproducingKernelCont_apply]

private lemma sphereL2NormSq_smul (d : ℕ) (c : ℝ) (f : Sphere d → ℝ) :
    sphereL2NormSq d (c • f) = c ^ 2 * sphereL2NormSq d f := by
  rw [sphereL2NormSq_def, sphereL2NormSq_def]
  have hfun : (fun x : Sphere d ↦ ((c • f) x) ^ 2) = fun x ↦ c ^ 2 * (f x) ^ 2 := by
    ext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hfun, integral_const_mul]

/-- The diagonal reproducing kernel `E_n(u, u)` is strictly positive. -/
theorem zero_lt_reproducingKernel_self (d n : ℕ) (u : Sphere d) :
    0 < reproducingKernel d n u u := by
  rw [reproducingKernel_self_eq_finrank]
  exact Nat.cast_pos.mpr (finrank_spherePolySubmodule_pos d n)

/-- Continuous Christoffel identity: `Φ_n(u) = E_n(u, u)⁻¹`. -/
theorem christoffelL2_eq_inv_reproducingKernel (d n : ℕ) (u : Sphere d) :
    christoffelL2 d n u = (reproducingKernel d n u u)⁻¹ := by
  let S : Set ℝ :=
    {v : ℝ | ∃ p ∈ spherePolySubmodule d n, |p u| = 1 ∧ v = sphereL2NormSq d p}
  have hS_bdd : BddBelow S := ⟨0, fun v ⟨p, _, _, hv⟩ ↦ hv ▸ sphereL2NormSq_nonneg d p⟩
  have hK_pos : 0 < reproducingKernel d n u u := zero_lt_reproducingKernel_self d n u
  let p₀ : C(Sphere d, ℝ) := (reproducingKernel d n u u)⁻¹ • reproducingKernelCont d n u
  have hp₀_mem : p₀ ∈ spherePolySubmodule d n :=
    Submodule.smul_mem _ _ (reproducingKernelCont_mem d n u)
  have hp₀_eval : p₀ u = 1 := by
    dsimp only [p₀]
    rw [ContinuousMap.smul_apply, smul_eq_mul, reproducingKernelCont_apply,
      inv_mul_cancel₀ hK_pos.ne']
  have hp₀_abs : |p₀ u| = 1 := by rw [hp₀_eval, abs_one]
  have hp₀_norm : sphereL2NormSq d p₀ = (reproducingKernel d n u u)⁻¹ := by
    dsimp only [p₀]
    rw [ContinuousMap.coe_smul, sphereL2NormSq_smul, sphereL2NormSq_reproducingKernelCont,
      sq, mul_assoc, inv_mul_cancel₀ hK_pos.ne', mul_one]
  have hmem : (reproducingKernel d n u u)⁻¹ ∈ S := ⟨p₀, hp₀_mem, hp₀_abs, hp₀_norm.symm⟩
  refine le_antisymm ?_ ?_
  · rw [christoffelL2_def]
    exact csInf_le hS_bdd hmem
  · rw [christoffelL2_def]
    refine le_csInf ⟨_, hmem⟩ fun v ⟨p, hp, hpu, hv⟩ ↦ ?_
    have hcs : (p u) ^ 2 ≤ sphereL2NormSq d p * reproducingKernel d n u u := by
      have h1 := sq_sphereL2Inner_le d p (reproducingKernelCont d n u)
      rwa [sphereL2Inner_reproducingKernelCont d n hp u,
        sphereL2NormSq_reproducingKernelCont] at h1
    have hpu_sq : (p u) ^ 2 = 1 := by rw [← sq_abs, hpu, one_pow]
    rw [hpu_sq, ← hv] at hcs
    exact (inv_le_iff_one_le_mul₀ hK_pos).mpr (by linarith)

private lemma sq_discreteInner_le {d l : ℕ} (x : Fin l → Sphere d) {τ : Fin l → ℝ}
    (hτ : ∀ k : Fin l, 0 ≤ τ k) (f g : Sphere d → ℝ) :
    (discreteInner x τ f g) ^ 2 ≤ discreteNormSq x τ f * discreteNormSq x τ g := by
  let a : Fin l → ℝ := fun k ↦ Real.sqrt (τ k) * f (x k)
  let b : Fin l → ℝ := fun k ↦ Real.sqrt (τ k) * g (x k)
  have hab : discreteInner x τ f g = ∑ k : Fin l, a k * b k := by
    rw [discreteInner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [a, b]
    calc τ k * f (x k) * g (x k)
        = (Real.sqrt (τ k) * Real.sqrt (τ k)) * f (x k) * g (x k) := by
          rw [Real.mul_self_sqrt (hτ k)]
      _ = (Real.sqrt (τ k) * f (x k)) * (Real.sqrt (τ k) * g (x k)) := by ring
  have haa : discreteNormSq x τ f = ∑ k : Fin l, a k ^ 2 := by
    rw [discreteNormSq_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [a]
    calc τ k * f (x k) * f (x k)
        = (Real.sqrt (τ k) * Real.sqrt (τ k)) * f (x k) * f (x k) := by
          rw [Real.mul_self_sqrt (hτ k)]
      _ = (Real.sqrt (τ k) * f (x k)) ^ 2 := by ring
  have hbb : discreteNormSq x τ g = ∑ k : Fin l, b k ^ 2 := by
    rw [discreteNormSq_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [b]
    calc τ k * g (x k) * g (x k)
        = (Real.sqrt (τ k) * Real.sqrt (τ k)) * g (x k) * g (x k) := by
          rw [Real.mul_self_sqrt (hτ k)]
      _ = (Real.sqrt (τ k) * g (x k)) ^ 2 := by ring
  rw [hab, haa, hbb]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b

private lemma discreteInner_discreteKernelCont {d n l : ℕ} {x : Fin l → Sphere d}
    {τ : Fin l → ℝ} {A B : ℝ} (h : IsMZLayer d n l x τ A B) {p : C(Sphere d, ℝ)}
    (hp : p ∈ spherePolySubmodule d n) (u : Sphere d) :
    discreteInner x τ p (discreteKernelCont d n l x τ u) = p u :=
  ((eq_discreteInner_kernel_of_mem h hp u).1.trans
    (eq_discreteInner_kernel_of_mem h hp u).2).symm

private lemma discreteNormSq_discreteKernelCont {d n l : ℕ} {x : Fin l → Sphere d}
    {τ : Fin l → ℝ} {A B : ℝ} (h : IsMZLayer d n l x τ A B) (u : Sphere d) :
    discreteNormSq x τ (discreteKernelCont d n l x τ u) = discreteKernel d n l x τ u u := by
  rw [discreteNormSq_def,
    discreteInner_discreteKernelCont h (discreteKernelCont_mem d n l x τ u) u,
    discreteKernelCont_apply]

private lemma discreteNormSq_smul {d l : ℕ} (x : Fin l → Sphere d) (τ : Fin l → ℝ) (c : ℝ)
    (f : Sphere d → ℝ) :
    discreteNormSq x τ (c • f) = c ^ 2 * discreteNormSq x τ f := by
  rw [discreteNormSq_eq_sum, discreteNormSq_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- The diagonal discrete reproducing kernel `D_n(u, u)` is strictly positive under an MZ
layer. -/
theorem IsMZLayer.zero_lt_discreteKernel_self {d n l : ℕ} {x : Fin l → Sphere d}
    {τ : Fin l → ℝ} {A B : ℝ} (h : IsMZLayer d n l x τ A B) (u : Sphere d) :
    0 < discreteKernel d n l x τ u u := by
  have hcs := sq_discreteInner_le x h.weights_nonneg (1 : C(Sphere d, ℝ))
    (discreteKernelCont d n l x τ u)
  rw [discreteInner_discreteKernelCont h (one_mem_spherePolySubmodule d n) u,
    discreteNormSq_discreteKernelCont h u, ContinuousMap.one_apply, one_pow] at hcs
  have h1_nn : 0 ≤ discreteNormSq x τ (1 : C(Sphere d, ℝ)) :=
    discreteNormSq_nonneg x h.weights_nonneg _
  by_contra hle
  push Not at hle
  have hprod : discreteNormSq x τ (1 : C(Sphere d, ℝ)) * discreteKernel d n l x τ u u ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h1_nn hle
  linarith

/-- Discrete Christoffel identity: `Ψ_n(u) = D_n(u, u)⁻¹` under an MZ layer. -/
theorem IsMZLayer.christoffelDiscrete_eq_inv_discreteKernel {d n l : ℕ} {x : Fin l → Sphere d}
    {τ : Fin l → ℝ} {A B : ℝ} (h : IsMZLayer d n l x τ A B) (u : Sphere d) :
    christoffelDiscrete d n l x τ u = (discreteKernel d n l x τ u u)⁻¹ := by
  let S : Set ℝ :=
    {v : ℝ | ∃ p ∈ spherePolySubmodule d n, |p u| = 1 ∧ v = discreteNormSq x τ p}
  have hS_bdd : BddBelow S :=
    ⟨0, fun v ⟨p, _, _, hv⟩ ↦ hv ▸ discreteNormSq_nonneg x h.weights_nonneg p⟩
  have hD_pos : 0 < discreteKernel d n l x τ u u := h.zero_lt_discreteKernel_self u
  let p₀ : C(Sphere d, ℝ) :=
    (discreteKernel d n l x τ u u)⁻¹ • discreteKernelCont d n l x τ u
  have hp₀_mem : p₀ ∈ spherePolySubmodule d n :=
    Submodule.smul_mem _ _ (discreteKernelCont_mem d n l x τ u)
  have hp₀_eval : p₀ u = 1 := by
    dsimp only [p₀]
    rw [ContinuousMap.smul_apply, smul_eq_mul, discreteKernelCont_apply,
      inv_mul_cancel₀ hD_pos.ne']
  have hp₀_abs : |p₀ u| = 1 := by rw [hp₀_eval, abs_one]
  have hp₀_norm : discreteNormSq x τ p₀ = (discreteKernel d n l x τ u u)⁻¹ := by
    dsimp only [p₀]
    rw [ContinuousMap.coe_smul, discreteNormSq_smul, discreteNormSq_discreteKernelCont h u,
      sq, mul_assoc, inv_mul_cancel₀ hD_pos.ne', mul_one]
  have hmem : (discreteKernel d n l x τ u u)⁻¹ ∈ S := ⟨p₀, hp₀_mem, hp₀_abs, hp₀_norm.symm⟩
  refine le_antisymm ?_ ?_
  · rw [christoffelDiscrete_def]
    exact csInf_le hS_bdd hmem
  · rw [christoffelDiscrete_def]
    refine le_csInf ⟨_, hmem⟩ fun v ⟨p, hp, hpu, hv⟩ ↦ ?_
    have hcs : (p u) ^ 2 ≤ discreteNormSq x τ p * discreteKernel d n l x τ u u := by
      have h1 := sq_discreteInner_le x h.weights_nonneg p (discreteKernelCont d n l x τ u)
      rwa [discreteInner_discreteKernelCont h hp u,
        discreteNormSq_discreteKernelCont h u] at h1
    have hpu_sq : (p u) ^ 2 = 1 := by rw [← sq_abs, hpu, one_pow]
    rw [hpu_sq, ← hv] at hcs
    exact (inv_le_iff_one_le_mul₀ hD_pos).mpr (by linarith)

/-- Two-sided Christoffel comparison: `A * Φ_n(u) ≤ Ψ_n(u) ≤ B * Φ_n(u)`. -/
theorem IsMZLayer.christoffel_bounds {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ}
    {A B : ℝ} (h : IsMZLayer d n l x τ A B) (u : Sphere d) :
    A * christoffelL2 d n u ≤ christoffelDiscrete d n l x τ u ∧
      christoffelDiscrete d n l x τ u ≤ B * christoffelL2 d n u := by
  let S_L2 : Set ℝ :=
    {v : ℝ | ∃ p ∈ spherePolySubmodule d n, |p u| = 1 ∧ v = sphereL2NormSq d p}
  let S_D : Set ℝ :=
    {v : ℝ | ∃ p ∈ spherePolySubmodule d n, |p u| = 1 ∧ v = discreteNormSq x τ p}
  have hS_L2_bdd : BddBelow S_L2 := ⟨0, fun v ⟨p, _, _, hv⟩ ↦ hv ▸ sphereL2NormSq_nonneg d p⟩
  have hS_D_bdd : BddBelow S_D :=
    ⟨0, fun v ⟨p, _, _, hv⟩ ↦ hv ▸ discreteNormSq_nonneg x h.weights_nonneg p⟩
  have h1_L2 : sphereL2NormSq d (1 : C(Sphere d, ℝ)) ∈ S_L2 :=
    ⟨1, one_mem_spherePolySubmodule d n, by simp, rfl⟩
  have h1_D : discreteNormSq x τ (1 : C(Sphere d, ℝ)) ∈ S_D :=
    ⟨1, one_mem_spherePolySubmodule d n, by simp, rfl⟩
  constructor
  · rw [christoffelDiscrete_def]
    refine le_csInf ⟨_, h1_D⟩ fun v ⟨p, hp, hpu, hv⟩ ↦ ?_
    have hL2_le : christoffelL2 d n u ≤ sphereL2NormSq d p := by
      rw [christoffelL2_def]
      exact csInf_le hS_L2_bdd ⟨p, hp, hpu, rfl⟩
    calc A * christoffelL2 d n u
        ≤ A * sphereL2NormSq d p := mul_le_mul_of_nonneg_left hL2_le h.lower_pos.le
      _ ≤ discreteNormSq x τ p := ((isMZLayer_iff.mp h).2.2 p hp).1
      _ = v := hv.symm
  · have hB_pos : 0 < B := h.upper_pos
    have hdiv : B⁻¹ * christoffelDiscrete d n l x τ u ≤ christoffelL2 d n u := by
      rw [christoffelL2_def]
      refine le_csInf ⟨_, h1_L2⟩ fun v ⟨p, hp, hpu, hv⟩ ↦ ?_
      have hD_le : christoffelDiscrete d n l x τ u ≤ discreteNormSq x τ p := by
        rw [christoffelDiscrete_def]
        exact csInf_le hS_D_bdd ⟨p, hp, hpu, rfl⟩
      have hB_le : christoffelDiscrete d n l x τ u ≤ B * v :=
        hD_le.trans (((isMZLayer_iff.mp h).2.2 p hp).2.trans_eq (by rw [hv]))
      calc B⁻¹ * christoffelDiscrete d n l x τ u
          ≤ B⁻¹ * (B * v) := mul_le_mul_of_nonneg_left hB_le (inv_nonneg.mpr hB_pos.le)
        _ = v := by rw [← mul_assoc, inv_mul_cancel₀ hB_pos.ne', one_mul]
    calc christoffelDiscrete d n l x τ u
        = B * (B⁻¹ * christoffelDiscrete d n l x τ u) := by
          rw [← mul_assoc, mul_inv_cancel₀ hB_pos.ne', one_mul]
      _ ≤ B * christoffelL2 d n u := mul_le_mul_of_nonneg_left hdiv hB_pos.le

/-- Diagonal discrete reproducing-kernel comparison:
`B⁻¹ * E_n(u, u) ≤ D_n(u, u) ≤ A⁻¹ * E_n(u, u)`. -/
theorem IsMZLayer.discreteKernel_diag_bounds {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ}
    {A B : ℝ} (h : IsMZLayer d n l x τ A B) (u : Sphere d) :
    B⁻¹ * reproducingKernel d n u u ≤ discreteKernel d n l x τ u u ∧
      discreteKernel d n l x τ u u ≤ A⁻¹ * reproducingKernel d n u u := by
  obtain ⟨hlo, hhi⟩ := h.christoffel_bounds u
  rw [christoffelL2_eq_inv_reproducingKernel, h.christoffelDiscrete_eq_inv_discreteKernel]
    at hlo hhi
  have hE_pos : 0 < reproducingKernel d n u u := zero_lt_reproducingKernel_self d n u
  have hD_pos : 0 < discreteKernel d n l x τ u u := h.zero_lt_discreteKernel_self u
  have hA_pos : 0 < A := h.lower_pos
  have hB_pos : 0 < B := h.upper_pos
  constructor
  · have hinv : (B * (reproducingKernel d n u u)⁻¹)⁻¹ ≤ (discreteKernel d n l x τ u u)⁻¹⁻¹ :=
      inv_anti₀ (inv_pos.mpr hD_pos) hhi
    rw [inv_inv, mul_inv, inv_inv] at hinv
    exact hinv
  · have hinv : (discreteKernel d n l x τ u u)⁻¹⁻¹ ≤ (A * (reproducingKernel d n u u)⁻¹)⁻¹ :=
      inv_anti₀ (mul_pos hA_pos (inv_pos.mpr hE_pos)) hlo
    rw [inv_inv, mul_inv, inv_inv] at hinv
    exact hinv

/-! ### 2. Projection Property and Theorem 1.4 -/

/-- `wlsOp d n l x τ h` is a continuous linear projection onto `Π_n^d`. -/
theorem wlsOp_isSpherePolyProj (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ)
    {A B : ℝ} (h : IsMZLayer d n l x τ A B) :
    IsSpherePolyProj d n (wlsOp d n l x τ h) :=
  isSpherePolyProj_iff.mpr ⟨wlsOp_mem d n l x τ h, fun _ hp ↦ wlsOp_eq_self_of_mem h hp⟩

/-- Lower bound `‖S_n‖ ≤ ‖L_n‖` via the Marcinkiewicz–Berman projection theorem. -/
theorem norm_sphereProjOp_le_norm_wlsOp (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ)
    {A B : ℝ} (h : IsMZLayer d n l x τ A B) :
    ‖sphereProjOp d n‖ ≤ ‖wlsOp d n l x τ h‖ :=
  norm_sphereProjOp_le_of_isSpherePolyProj (wlsOp_isSpherePolyProj d n l x τ h)

private lemma norm_wlsOp_upper_bound {d : ℕ} (hd : 2 ≤ d) :
    ∃ c₂ > 0, ∀ {n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ} {A B : ℝ}
      (h : IsMZLayer d n l x τ A B), 1 ≤ n →
      ‖wlsOp d n l x τ h‖ ≤ c₂ * Real.sqrt (B / A) * (n : ℝ) ^ ((d : ℝ) / 2) := by
  obtain ⟨_, _, C_diag, hCdiag_pos, hdiag⟩ := reproducingKernel_diag_bounds_pos hd
  refine ⟨Real.sqrt C_diag, Real.sqrt_pos.mpr hCdiag_pos, fun {n l x τ A B} h hn ↦ ?_⟩
  obtain ⟨u₀, hu₀⟩ := exists_norm_wlsOp_eq h
  have hsum_sq : (∑ k : Fin l, |discreteKernel d n l x τ (x k) u₀| * τ k) ^ 2 ≤
      (∑ k : Fin l, τ k * discreteKernel d n l x τ (x k) u₀ ^ 2) * ∑ k : Fin l, τ k := by
    let a : Fin l → ℝ := fun k ↦ Real.sqrt (τ k) * |discreteKernel d n l x τ (x k) u₀|
    let b : Fin l → ℝ := fun k ↦ Real.sqrt (τ k)
    have hab : ∑ k : Fin l, |discreteKernel d n l x τ (x k) u₀| * τ k = ∑ k : Fin l, a k * b k :=
      Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [a, b]
        calc |discreteKernel d n l x τ (x k) u₀| * τ k
            = |discreteKernel d n l x τ (x k) u₀| * (Real.sqrt (τ k) * Real.sqrt (τ k)) := by
              rw [Real.mul_self_sqrt (h.weights_nonneg k)]
          _ = (Real.sqrt (τ k) * |discreteKernel d n l x τ (x k) u₀|) * Real.sqrt (τ k) := by
              ring
    have haa : ∑ k : Fin l, a k ^ 2 = ∑ k : Fin l, τ k * discreteKernel d n l x τ (x k) u₀ ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [a]
        rw [mul_pow, Real.sq_sqrt (h.weights_nonneg k), sq_abs]
    have hbb : ∑ k : Fin l, b k ^ 2 = ∑ k : Fin l, τ k :=
      Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [b]; exact Real.sq_sqrt (h.weights_nonneg k)
    rw [hab, ← haa, ← hbb]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hker_eq : ∑ k : Fin l, τ k * discreteKernel d n l x τ (x k) u₀ ^ 2 =
      discreteKernel d n l x τ u₀ u₀ := by
    have hD : discreteNormSq x τ (discreteKernelCont d n l x τ u₀) =
        discreteKernel d n l x τ u₀ u₀ :=
      discreteNormSq_discreteKernelCont h u₀
    rw [discreteNormSq_eq_sum] at hD
    rw [← hD]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [discreteKernelCont_apply]; ring
  have hsum_τ : ∑ k : Fin l, τ k ≤ B := h.sum_weights_bounds.2
  have hD_le : discreteKernel d n l x τ u₀ u₀ ≤ A⁻¹ * (C_diag * (n : ℝ) ^ d) := by
    refine (h.discreteKernel_diag_bounds u₀).2.trans ?_
    exact mul_le_mul_of_nonneg_left (hdiag hn u₀).2 (inv_nonneg.mpr h.lower_pos.le)
  have hτ_nn : 0 ≤ ∑ k : Fin l, τ k := Finset.sum_nonneg fun k _ ↦ h.weights_nonneg k
  have hsq_le : ‖wlsOp d n l x τ h‖ ^ 2 ≤ C_diag * (B / A) * (n : ℝ) ^ d := by
    rw [hu₀]
    calc (∑ k : Fin l, |discreteKernel d n l x τ (x k) u₀| * τ k) ^ 2
        ≤ (∑ k : Fin l, τ k * discreteKernel d n l x τ (x k) u₀ ^ 2) *
            ∑ k : Fin l, τ k := hsum_sq
      _ = discreteKernel d n l x τ u₀ u₀ * ∑ k : Fin l, τ k := by rw [hker_eq]
      _ ≤ (A⁻¹ * (C_diag * (n : ℝ) ^ d)) * B :=
          mul_le_mul hD_le hsum_τ hτ_nn
            (mul_nonneg (inv_nonneg.mpr h.lower_pos.le)
              (mul_nonneg hCdiag_pos.le (pow_nonneg (Nat.cast_nonneg n) d)))
      _ = C_diag * (B / A) * (n : ℝ) ^ d := by ring
  have hsqrt_le : ‖wlsOp d n l x τ h‖ ≤ Real.sqrt (C_diag * (B / A) * (n : ℝ) ^ d) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq_le
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hBA_nn : 0 ≤ B / A := div_nonneg h.upper_pos.le h.lower_pos.le
  have hsqrt_n : Real.sqrt ((n : ℝ) ^ d) = (n : ℝ) ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (n : ℝ) d, ← Real.rpow_mul hn_nn]
    congr 1; ring
  refine hsqrt_le.trans_eq ?_
  rw [Real.sqrt_mul (mul_nonneg hCdiag_pos.le hBA_nn), Real.sqrt_mul hCdiag_pos.le, hsqrt_n]

/-- **Theorem 1.4**: For any `d ≥ 2` and any MZ layer at degree `n ≥ 1`,
`n^{(d-1)/2} ≪ ‖L_n‖ ≪ (B / A)^{1/2} n^{d/2}` with constants depending only on `d`. -/
theorem theorem_1_4 {d : ℕ} (hd : 2 ≤ d) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ} {A B : ℝ}
      (h : IsMZLayer d n l x τ A B), 1 ≤ n →
      c₁ * (n : ℝ) ^ (((d : ℝ) - 1) / 2) ≤ ‖wlsOp d n l x τ h‖ ∧
        ‖wlsOp d n l x τ h‖ ≤ c₂ * Real.sqrt (B / A) * (n : ℝ) ^ ((d : ℝ) / 2) := by
  obtain ⟨c₁, hc₁, _, _, hS⟩ := norm_sphereProjOp_bounds_pos hd
  obtain ⟨c₂, hc₂, hup⟩ := norm_wlsOp_upper_bound hd
  refine ⟨c₁, hc₁, c₂, hc₂, fun h hn ↦ ?_⟩
  exact ⟨(hS hn).1.trans (norm_sphereProjOp_le_norm_wlsOp _ _ _ _ _ h), hup h hn⟩

/-- **Theorem 1.4 (MZ-family form)**: `n^{(d-1)/2} ≪ ‖L_n‖ ≪ κ^{1/2} n^{d/2}` for every
`F : MZFamily d` (`d ≥ 2`) and `n ≥ 1`. -/
theorem theorem_1_4_mzFamily {d : ℕ} (hd : 2 ≤ d) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ (F : MZFamily d) {n : ℕ} (hn : 1 ≤ n),
      c₁ * (n : ℝ) ^ (((d : ℝ) - 1) / 2) ≤
          ‖wlsOp d n (F.l n) (F.pts n) (F.weights n) (F.isLayer hn)‖ ∧
        ‖wlsOp d n (F.l n) (F.pts n) (F.weights n) (F.isLayer hn)‖ ≤
          c₂ * Real.sqrt F.condNumber * (n : ℝ) ^ ((d : ℝ) / 2) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hthm⟩ := theorem_1_4 hd
  refine ⟨c₁, hc₁, c₂, hc₂, fun F {n} hn ↦ ?_⟩
  simpa [MZFamily.condNumber_def] using hthm (F.isLayer hn) hn

/-! ### 3. Remark 1.5 (`κ = 1` Hyperinterpolation Sharp Upper Bound) -/

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s t : Finset α)
    (f : α → ℝ) (hf : ∀ a ∈ s ∪ t, 0 ≤ f a) :
    ∑ a ∈ s ∪ t, f a ≤ (∑ a ∈ s, f a) + ∑ a ∈ t, f a := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hinter : 0 ≤ ∑ a ∈ s ∩ t, f a :=
    Finset.sum_nonneg fun a ha ↦ hf a (Finset.mem_union_left _ (Finset.mem_inter.mp ha).1)
  linarith

private lemma sum_biUnion_le_of_nonneg_local {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ s, ∀ a ∈ t i, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h1 : ∀ a ∈ t i ∪ s.biUnion t, 0 ≤ f a := fun a ha ↦ by
      rcases Finset.mem_union.mp ha with hti | hs
      · exact hf i (Finset.mem_insert_self i s) a hti
      · rcases Finset.mem_biUnion.mp hs with ⟨j, hj, htj⟩
        exact hf j (Finset.mem_insert_of_mem hj) a htj
    exact (sum_union_le_of_nonneg (t i) (s.biUnion t) f h1).trans
      (add_le_add le_rfl (ih fun j hj a ha ↦ hf j (Finset.mem_insert_of_mem hj) a ha))

private lemma sum_range_pow_succ_le {q : ℝ} (hq : 1 < q) (J : ℕ) :
    ∑ k ∈ Finset.range J, q ^ (k + 1) ≤ (q / (q - 1)) * q ^ J := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hq0 : 0 ≤ q := zero_le_one.trans hq.le
  have hid : (q - 1) * ∑ k ∈ Finset.range J, q ^ (k + 1) = q ^ (J + 1) - q := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ q (J + 1)]
      ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hq1, mul_comm _ (q - 1), hid, pow_succ']
  linarith

private lemma exists_dyadic_shell_index_local {r₀ a : ℝ} (ha : r₀ < a) :
    ∀ m : ℕ, a ≤ (2 : ℝ) ^ m * r₀ →
      ∃ k ∈ Finset.range m, (2 : ℝ) ^ k * r₀ < a ∧ a ≤ (2 : ℝ) ^ (k + 1) * r₀
  | 0, h0 => by simp only [pow_zero, one_mul] at h0; linarith
  | m + 1, hm1 => by
    by_cases hm : a ≤ (2 : ℝ) ^ m * r₀
    · obtain ⟨k, hk, h1, h2⟩ := exists_dyadic_shell_index_local ha m hm
      exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)), h1, h2⟩
    · exact ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), not_le.mp hm, hm1⟩

private lemma sin_ge_sin_of_mem_Icc {δ θ : ℝ} (hδ0 : 0 ≤ δ) (hδpi : δ ≤ Real.pi / 2)
    (hθ1 : δ ≤ θ) (hθ2 : θ ≤ Real.pi - δ) : Real.sin δ ≤ Real.sin θ := by
  by_cases hle : θ ≤ Real.pi / 2
  · exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], hδpi⟩ ⟨by linarith [Real.pi_pos], hle⟩ hθ1
  · rw [← Real.sin_pi_sub θ]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], hδpi⟩ ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)

private lemma near_pole_hyperinterp_bound {d : ℕ} (hd : 2 ≤ d)
    {δ₀ C_loc C_diag C_cos : ℝ}
    (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1) (hCloc_pos : 0 < C_loc)
    (hCdiag_pos : 0 < C_diag) (_hCcos_pos : 0 < C_cos)
    (hloc : ∀ (Γ : Finset (Sphere d)) (μ : Sphere d → ℝ), (∀ ω ∈ Γ, 0 < μ ω) →
      ∀ (N : ℕ), 1 ≤ N → ∀ (C₁ : ℝ),
        (∀ p ∈ spherePolySubmodule d N,
          ∑ ω ∈ Γ, μ ω * |p ω| ^ (2 : ℝ) ≤
            C₁ * ∫ x : Sphere d, |p x| ^ (2 : ℝ) ∂sphereMeasure d) →
        ∀ (x₀ : Sphere d) (S : Finset (Sphere d)), S ⊆ Γ →
          (∀ ω ∈ S, Metric.sphericalDist ω x₀ ≤ δ₀ / (N : ℝ)) →
          ∑ ω ∈ S, μ ω ≤ C_loc * C₁ * (N : ℝ) ^ (-(d : ℝ)))
    (hdiag : ∀ {n : ℕ}, 1 ≤ n → ∀ x y : Sphere d,
      |reproducingKernel d n x y| ≤ C_diag * (n : ℝ) ^ d)
    (hcos : ∀ {n : ℕ}, 1 ≤ n → ∀ {θ : ℝ}, θ ∈ Set.Ioo (0 : ℝ) Real.pi →
      ∀ x y : Sphere d,
        ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
          Real.cos θ →
        |reproducingKernel d n x y| ≤
          C_cos * (n : ℝ) ^ (((d : ℝ) - 1) / 2) * (Real.sin θ) ^ (-(((d : ℝ) + 1) / 2)))
    (Γ : Finset (Sphere d)) (μ : Sphere d → ℝ) (hμ : ∀ ω ∈ Γ, 0 < μ ω)
    {n : ℕ} (hn : 1 ≤ n)
    (hsamp : ∀ {N : ℕ}, 1 ≤ N → N ≤ n → ∀ p ∈ spherePolySubmodule d N,
      ∑ ω ∈ Γ, μ ω * |p ω| ^ (2 : ℝ) ≤
        1 * ∫ x : Sphere d, |p x| ^ (2 : ℝ) ∂sphereMeasure d)
    (u z : Sphere d) (hz : z = u ∨ z = -u) :
    let α : ℝ := ((d : ℝ) - 1) / 2
    let q : ℝ := (2 : ℝ) ^ α
    let C_near : ℝ := C_loc * C_diag +
      (C_loc * 2 ^ d * C_cos * (Real.pi / δ₀) ^ (((d : ℝ) + 1) / 2)) * (q / (q - 1))
    ∑ ω ∈ Γ.filter (fun ω ↦ Metric.sphericalDist ω z ≤ δ₀ / 2),
        μ ω * |reproducingKernel d n u ω| ≤
      C_near * (n : ℝ) ^ α := by
  classical
  dsimp only
  set α : ℝ := ((d : ℝ) - 1) / 2
  set q : ℝ := (2 : ℝ) ^ α
  have hα_pos : 0 < α := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [α]; linarith
  have hq_gt : 1 < q := Real.one_lt_rpow (by norm_num) hα_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnpow_ge : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow (by exact_mod_cast hn) hα_pos.le
  let Γz := Γ.filter fun ω ↦ Metric.sphericalDist ω z ≤ δ₀ / 2
  let S₀ := Γz.filter fun ω ↦ Metric.sphericalDist ω z ≤ δ₀ / (n : ℝ)
  let J := Nat.log 2 n
  let S : ℕ → Finset (Sphere d) := fun k ↦ Γz.filter fun ω ↦
    (2 : ℝ) ^ k * (δ₀ / (n : ℝ)) < Metric.sphericalDist ω z ∧
      Metric.sphericalDist ω z ≤ (2 : ℝ) ^ (k + 1) * (δ₀ / (n : ℝ))
  have h2J_le : 2 ^ J ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt_2J1 : n < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hhalf_lt : δ₀ / 2 < (2 : ℝ) ^ J * (δ₀ / (n : ℝ)) := by
    have hn_ltR : (n : ℝ) < 2 * (2 : ℝ) ^ J := by
      have hcast : (n : ℝ) < ((2 ^ (J + 1) : ℕ) : ℝ) := by exact_mod_cast hn_lt_2J1
      push_cast at hcast; linarith [pow_succ' (2 : ℝ) J]
    have hdiv : (1 / 2 : ℝ) < (2 : ℝ) ^ J / (n : ℝ) := by
      rw [div_lt_div_iff₀ two_pos hn_pos]; linarith
    calc δ₀ / 2 = δ₀ * (1 / 2) := by ring
      _ < δ₀ * ((2 : ℝ) ^ J / (n : ℝ)) := mul_lt_mul_of_pos_left hdiv hδ₀_pos
      _ = (2 : ℝ) ^ J * (δ₀ / (n : ℝ)) := by ring
  have hcov : Γz ⊆ S₀ ∪ (Finset.range J).biUnion S := fun ω hω ↦ by
    have hle2 : Metric.sphericalDist ω z ≤ δ₀ / 2 := (Finset.mem_filter.mp hω).2
    by_cases h0 : Metric.sphericalDist ω z ≤ δ₀ / (n : ℝ)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hω, h0⟩)
    · have hgt : δ₀ / (n : ℝ) < Metric.sphericalDist ω z := not_le.mp h0
      obtain ⟨k, hk, h1, h2⟩ := exists_dyadic_shell_index_local hgt J (hle2.trans hhalf_lt.le)
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨hω, h1, h2⟩⟩)
  let term : Sphere d → ℝ := fun ω ↦ μ ω * |reproducingKernel d n u ω|
  have hterm_nn : ∀ ω ∈ S₀ ∪ (Finset.range J).biUnion S, 0 ≤ term ω := fun ω hω ↦ by
    have hωΓ : ω ∈ Γ := by
      rcases Finset.mem_union.mp hω with h0 | hU
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h0).1).1
      · rcases Finset.mem_biUnion.mp hU with ⟨_, _, hk⟩
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1
    exact mul_nonneg (hμ ω hωΓ).le (abs_nonneg _)
  have hsplit : ∑ ω ∈ Γz, term ω ≤
      (∑ ω ∈ S₀, term ω) + ∑ k ∈ Finset.range J, ∑ ω ∈ S k, term ω := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hcov fun ω hω _ ↦ hterm_nn ω hω).trans ?_
    have huni := sum_union_le_of_nonneg S₀ ((Finset.range J).biUnion S) term hterm_nn
    have hbi : ∑ ω ∈ (Finset.range J).biUnion S, term ω ≤
        ∑ k ∈ Finset.range J, ∑ ω ∈ S k, term ω :=
      sum_biUnion_le_of_nonneg_local (Finset.range J) S term fun k _ ω hω ↦
        mul_nonneg (hμ ω (Finset.mem_filter.mp (Finset.mem_filter.mp hω).1).1).le
          (abs_nonneg _)
    linarith
  have hS₀_bd : ∑ ω ∈ S₀, term ω ≤ C_loc * C_diag * (n : ℝ) ^ α := by
    have hsub : S₀ ⊆ Γ := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hloc0 := hloc Γ μ hμ n hn 1 (hsamp hn le_rfl) z S₀ hsub
      fun ω hω ↦ (Finset.mem_filter.mp hω).2
    have hpt : ∀ ω ∈ S₀, term ω ≤ μ ω * (C_diag * (n : ℝ) ^ d) := fun ω hω ↦
      mul_le_mul_of_nonneg_left (hdiag hn u ω) (hμ ω (hsub hω)).le
    have hnd : (n : ℝ) ^ (-(d : ℝ)) * (n : ℝ) ^ d = 1 := by
      rw [← Real.rpow_natCast (n : ℝ) d, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
    calc ∑ ω ∈ S₀, term ω
        ≤ ∑ ω ∈ S₀, μ ω * (C_diag * (n : ℝ) ^ d) := Finset.sum_le_sum hpt
      _ = (∑ ω ∈ S₀, μ ω) * (C_diag * (n : ℝ) ^ d) := (Finset.sum_mul _ _ _).symm
      _ ≤ (C_loc * 1 * (n : ℝ) ^ (-(d : ℝ))) * (C_diag * (n : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_right hloc0 (by positivity)
      _ = C_loc * C_diag * ((n : ℝ) ^ (-(d : ℝ)) * (n : ℝ) ^ d) := by ring
      _ = C_loc * C_diag := by rw [hnd, mul_one]
      _ ≤ C_loc * C_diag * (n : ℝ) ^ α :=
          le_mul_of_one_le_right (mul_nonneg hCloc_pos.le hCdiag_pos.le) hnpow_ge
  have hSk_bd : ∀ k ∈ Finset.range J, ∑ ω ∈ S k, term ω ≤
      (C_loc * 2 ^ d * C_cos * (Real.pi / δ₀) ^ (((d : ℝ) + 1) / 2)) * q ^ (k + 1) := by
    intro k hk
    have hk_lt : k + 1 ≤ J := Finset.mem_range.mp hk
    have hpow_le_n : 2 ^ (k + 1) ≤ n := (Nat.pow_le_pow_right (by norm_num) hk_lt).trans h2J_le
    let N : ℕ := n / 2 ^ (k + 1)
    have h2k1_pos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
    have hN_pos : 1 ≤ N := Nat.div_pos hpow_le_n h2k1_pos
    have hN_le : N ≤ n := Nat.div_le_self n (2 ^ (k + 1))
    have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hsub : S k ⊆ Γ := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hrad : ∀ ω ∈ S k, Metric.sphericalDist ω z ≤ δ₀ / (N : ℝ) := fun ω hω ↦ by
      have hω_le := (Finset.mem_filter.mp hω).2.2
      have hmul_le : (N : ℝ) * (2 : ℝ) ^ (k + 1) ≤ (n : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self n (2 ^ (k + 1))
      have hdiv_le : (2 : ℝ) ^ (k + 1) / (n : ℝ) ≤ 1 / (N : ℝ) := by
        rw [div_le_div_iff₀ hn_pos hN_posR, one_mul, mul_comm]; exact hmul_le
      calc Metric.sphericalDist ω z
          ≤ (2 : ℝ) ^ (k + 1) * (δ₀ / (n : ℝ)) := hω_le
        _ = δ₀ * ((2 : ℝ) ^ (k + 1) / (n : ℝ)) := by ring
        _ ≤ δ₀ * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left hdiv_le hδ₀_pos.le
        _ = δ₀ / (N : ℝ) := by ring
    have hloc_k := hloc Γ μ hμ N hN_pos 1 (hsamp hN_pos hN_le) z (S k) hsub hrad
    have hn_le_N : (n : ℝ) ≤ (2 * (2 : ℝ) ^ (k + 1)) * (N : ℝ) := by
      have hlt : n < 2 ^ (k + 1) * (N + 1) := Nat.lt_mul_div_succ n h2k1_pos
      have hN2 : N + 1 ≤ 2 * N := by omega
      have hnat : n ≤ 2 * 2 ^ (k + 1) * N := by nlinarith
      exact_mod_cast hnat
    have hN_neg : (N : ℝ) ^ (-(d : ℝ)) ≤ (2 * (2 : ℝ) ^ (k + 1)) ^ d * (n : ℝ) ^ (-(d : ℝ)) := by
      rw [Real.rpow_neg hN_posR.le, Real.rpow_neg hn_pos.le, Real.rpow_natCast, Real.rpow_natCast,
        ← one_div, ← one_div, mul_div_assoc', mul_one,
        div_le_div_iff₀ (pow_pos hN_posR d) (pow_pos hn_pos d), one_mul, ← mul_pow]
      exact pow_le_pow_left₀ hn_pos.le hn_le_N d
    have hmu_k : ∑ ω ∈ S k, μ ω ≤
        C_loc * 2 ^ d * ((2 : ℝ) ^ (k + 1)) ^ d * (n : ℝ) ^ (-(d : ℝ)) := by
      refine hloc_k.trans ?_
      rw [mul_one]
      calc C_loc * (N : ℝ) ^ (-(d : ℝ))
          ≤ C_loc * ((2 * (2 : ℝ) ^ (k + 1)) ^ d * (n : ℝ) ^ (-(d : ℝ))) :=
            mul_le_mul_of_nonneg_left hN_neg hCloc_pos.le
        _ = C_loc * 2 ^ d * ((2 : ℝ) ^ (k + 1)) ^ d * (n : ℝ) ^ (-(d : ℝ)) := by
            rw [mul_pow]; ring
    have hpt_k : ∀ ω ∈ S k, |reproducingKernel d n u ω| ≤
        C_cos * (Real.pi / δ₀) ^ (((d : ℝ) + 1) / 2) * (n : ℝ) ^ d *
          ((2 : ℝ) ^ (k + 1)) ^ (-(((d : ℝ) + 1) / 2)) := fun ω hω ↦ by
      have hmem := Finset.mem_filter.mp hω
      have hω_gt : (2 : ℝ) ^ k * (δ₀ / (n : ℝ)) < Metric.sphericalDist ω z := hmem.2.1
      have hω_le2 : Metric.sphericalDist ω z ≤ δ₀ / 2 := (Finset.mem_filter.mp hmem.1).2
      have hφ_pos : 0 < Metric.sphericalDist ω z := lt_trans (by positivity) hω_gt
      have hφ_pi2 : Metric.sphericalDist ω z ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
      have hφ_lt_pi : Metric.sphericalDist ω z < Real.pi := by linarith [Real.two_le_pi]
      have hθ_Ioo : Metric.sphericalDist u ω ∈ Set.Ioo (0 : ℝ) Real.pi := by
        rcases hz with rfl | rfl
        · rw [Metric.sphericalDist_comm]; exact ⟨hφ_pos, hφ_lt_pi⟩
        · have hneg : Metric.sphericalDist ω (-u) = Real.pi - Metric.sphericalDist u ω := by
            rw [Metric.sphericalDist_comm, Metric.sphericalDist_neg_left]
          exact ⟨by linarith, by linarith⟩
      have hsin_eq : Real.sin (Metric.sphericalDist ω z) =
          Real.sin (Metric.sphericalDist u ω) := by
        rcases hz with rfl | rfl
        · rw [Metric.sphericalDist_comm]
        · rw [← Real.sin_pi_sub (Metric.sphericalDist u ω), ← Metric.sphericalDist_neg_left,
            Metric.sphericalDist_comm]
      have hsin_lb : (δ₀ / Real.pi) * ((2 : ℝ) ^ (k + 1) / (n : ℝ)) ≤
          Real.sin (Metric.sphericalDist u ω) := by
        have hj : (2 / Real.pi) * Metric.sphericalDist ω z ≤
            Real.sin (Metric.sphericalDist ω z) :=
          Real.mul_le_sin hφ_pos.le hφ_pi2
        rw [hsin_eq] at hj
        calc (δ₀ / Real.pi) * ((2 : ℝ) ^ (k + 1) / (n : ℝ))
            = (2 / Real.pi) * ((2 : ℝ) ^ k * (δ₀ / (n : ℝ))) := by rw [pow_succ']; ring
          _ ≤ (2 / Real.pi) * Metric.sphericalDist ω z :=
              mul_le_mul_of_nonneg_left hω_gt.le (by positivity)
          _ ≤ Real.sin (Metric.sphericalDist u ω) := hj
      have hcos_bd := hcos hn hθ_Ioo u ω (Metric.cos_sphericalDist u ω).symm
      have hexp_pos : (0 : ℝ) < ((d : ℝ) + 1) / 2 := by positivity
      have hsin_rpow : (Real.sin (Metric.sphericalDist u ω)) ^ (-(((d : ℝ) + 1) / 2)) ≤
          ((δ₀ / Real.pi) * ((2 : ℝ) ^ (k + 1) / (n : ℝ))) ^ (-(((d : ℝ) + 1) / 2)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hsin_lb (neg_nonpos.mpr hexp_pos.le)
      have hrpow_rw : ((δ₀ / Real.pi) * ((2 : ℝ) ^ (k + 1) / (n : ℝ))) ^ (-(((d : ℝ) + 1) / 2)) =
          (Real.pi / δ₀) ^ (((d : ℝ) + 1) / 2) * (n : ℝ) ^ (((d : ℝ) + 1) / 2) *
            ((2 : ℝ) ^ (k + 1)) ^ (-(((d : ℝ) + 1) / 2)) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
          Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
          Real.div_rpow hn_pos.le (by positivity)]
        rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1)), ← div_eq_mul_inv]
        ring
      have hnd_eq : (n : ℝ) ^ (((d : ℝ) - 1) / 2) * (n : ℝ) ^ (((d : ℝ) + 1) / 2) =
          (n : ℝ) ^ d := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_natCast (n : ℝ) d]
        congr 1; ring
      refine hcos_bd.trans ?_
      calc C_cos * (n : ℝ) ^ (((d : ℝ) - 1) / 2) *
            (Real.sin (Metric.sphericalDist u ω)) ^ (-(((d : ℝ) + 1) / 2))
          ≤ C_cos * (n : ℝ) ^ (((d : ℝ) - 1) / 2) *
              ((δ₀ / Real.pi) * ((2 : ℝ) ^ (k + 1) / (n : ℝ))) ^ (-(((d : ℝ) + 1) / 2)) :=
            mul_le_mul_of_nonneg_left hsin_rpow (by positivity)
        _ = C_cos * (Real.pi / δ₀) ^ (((d : ℝ) + 1) / 2) *
              ((n : ℝ) ^ (((d : ℝ) - 1) / 2) * (n : ℝ) ^ (((d : ℝ) + 1) / 2)) *
              ((2 : ℝ) ^ (k + 1)) ^ (-(((d : ℝ) + 1) / 2)) := by rw [hrpow_rw]; ring
        _ = C_cos * (Real.pi / δ₀) ^ (((d : ℝ) + 1) / 2) * (n : ℝ) ^ d *
              ((2 : ℝ) ^ (k + 1)) ^ (-(((d : ℝ) + 1) / 2)) := by rw [hnd_eq]
    have hprod_2 : ((2 : ℝ) ^ (k + 1)) ^ d * ((2 : ℝ) ^ (k + 1)) ^ (-(((d : ℝ) + 1) / 2)) =
        q ^ (k + 1) := by
      have hbase_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (k + 1)) d, ← Real.rpow_add hbase_pos,
        show (d : ℝ) + -(((d : ℝ) + 1) / 2) = α by dsimp [α]; ring,
        ← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul (by norm_num), mul_comm _ α,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have hnd_eq2 : (n : ℝ) ^ (-(d : ℝ)) * (n : ℝ) ^ d = 1 := by
      rw [← Real.rpow_natCast (n : ℝ) d, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
    calc ∑ ω ∈ S k, term ω
        ≤ ∑ ω ∈ S k, μ ω * (C_cos * (Real.pi / δ₀) ^ (((d : ℝ) + 1) / 2) * (n : ℝ) ^ d *
            ((2 : ℝ) ^ (k + 1)) ^ (-(((d : ℝ) + 1) / 2))) :=
          Finset.sum_le_sum fun ω hω ↦ mul_le_mul_of_nonneg_left (hpt_k ω hω)
            (hμ ω (hsub hω)).le
      _ = (∑ ω ∈ S k, μ ω) * (C_cos * (Real.pi / δ₀) ^ (((d : ℝ) + 1) / 2) * (n : ℝ) ^ d *
            ((2 : ℝ) ^ (k + 1)) ^ (-(((d : ℝ) + 1) / 2))) := (Finset.sum_mul _ _ _).symm
      _ ≤ (C_loc * 2 ^ d * ((2 : ℝ) ^ (k + 1)) ^ d * (n : ℝ) ^ (-(d : ℝ))) *
            (C_cos * (Real.pi / δ₀) ^ (((d : ℝ) + 1) / 2) * (n : ℝ) ^ d *
              ((2 : ℝ) ^ (k + 1)) ^ (-(((d : ℝ) + 1) / 2))) :=
          mul_le_mul_of_nonneg_right hmu_k (by positivity)
      _ = (C_loc * 2 ^ d * C_cos * (Real.pi / δ₀) ^ (((d : ℝ) + 1) / 2)) *
            ((n : ℝ) ^ (-(d : ℝ)) * (n : ℝ) ^ d) *
            (((2 : ℝ) ^ (k + 1)) ^ d * ((2 : ℝ) ^ (k + 1)) ^ (-(((d : ℝ) + 1) / 2))) := by ring
      _ = (C_loc * 2 ^ d * C_cos * (Real.pi / δ₀) ^ (((d : ℝ) + 1) / 2)) * q ^ (k + 1) := by
          rw [hnd_eq2, hprod_2, mul_one]
  have hgeom : ∑ k ∈ Finset.range J, q ^ (k + 1) ≤ (q / (q - 1)) * (n : ℝ) ^ α := by
    have hqJ : q ^ J ≤ (n : ℝ) ^ α := by
      have h2J_R : (2 : ℝ) ^ J ≤ (n : ℝ) := by exact_mod_cast h2J_le
      calc q ^ J = ((2 : ℝ) ^ α) ^ (J : ℝ) := by rw [← Real.rpow_natCast q J]
        _ = (2 : ℝ) ^ (α * (J : ℝ)) := by rw [← Real.rpow_mul (by norm_num)]
        _ = ((2 : ℝ) ^ (J : ℝ)) ^ α := by rw [mul_comm α (J : ℝ), Real.rpow_mul (by norm_num)]
        _ = ((2 : ℝ) ^ J) ^ α := by rw [Real.rpow_natCast]
        _ ≤ (n : ℝ) ^ α := Real.rpow_le_rpow (by positivity) h2J_R hα_pos.le
    exact (sum_range_pow_succ_le hq_gt J).trans
      (mul_le_mul_of_nonneg_left hqJ
        (div_nonneg (zero_le_one.trans hq_gt.le) (sub_pos.mpr hq_gt).le))
  have hsum_S : ∑ k ∈ Finset.range J, ∑ ω ∈ S k, term ω ≤
      (C_loc * 2 ^ d * C_cos * (Real.pi / δ₀) ^ (((d : ℝ) + 1) / 2)) *
        (q / (q - 1)) * (n : ℝ) ^ α := by
    calc ∑ k ∈ Finset.range J, ∑ ω ∈ S k, term ω
        ≤ ∑ k ∈ Finset.range J,
            (C_loc * 2 ^ d * C_cos * (Real.pi / δ₀) ^ (((d : ℝ) + 1) / 2)) * q ^ (k + 1) :=
          Finset.sum_le_sum hSk_bd
      _ = (C_loc * 2 ^ d * C_cos * (Real.pi / δ₀) ^ (((d : ℝ) + 1) / 2)) *
            ∑ k ∈ Finset.range J, q ^ (k + 1) := (Finset.mul_sum _ _ _).symm
      _ ≤ (C_loc * 2 ^ d * C_cos * (Real.pi / δ₀) ^ (((d : ℝ) + 1) / 2)) *
            ((q / (q - 1)) * (n : ℝ) ^ α) := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = (C_loc * 2 ^ d * C_cos * (Real.pi / δ₀) ^ (((d : ℝ) + 1) / 2)) *
            (q / (q - 1)) * (n : ℝ) ^ α := by ring
  calc ∑ ω ∈ Γz, term ω ≤ (∑ ω ∈ S₀, term ω) + ∑ k ∈ Finset.range J, ∑ ω ∈ S k, term ω := hsplit
    _ ≤ C_loc * C_diag * (n : ℝ) ^ α +
          (C_loc * 2 ^ d * C_cos * (Real.pi / δ₀) ^ (((d : ℝ) + 1) / 2)) *
            (q / (q - 1)) * (n : ℝ) ^ α := add_le_add hS₀_bd hsum_S
    _ = _ := by ring

/-- **Remark 1.5**: Unconditional sharp two-sided asymptotic `‖L_n‖ ≍ n^{(d-1)/2}` for
`κ = 1` (`A = B`) hyperinterpolation on `𝕊^d` (`d ≥ 2`, `n ≥ 1`). -/
theorem remark_1_5_hyperinterpolation {d : ℕ} (hd : 2 ≤ d) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ} {A : ℝ}
      (h : IsMZLayer d n l x τ A A), 1 ≤ n →
      c₁ * (n : ℝ) ^ (((d : ℝ) - 1) / 2) ≤ ‖wlsOp d n l x τ h‖ ∧
        ‖wlsOp d n l x τ h‖ ≤ c₂ * (n : ℝ) ^ (((d : ℝ) - 1) / 2) := by
  classical
  obtain ⟨c₁, hc₁, _, _, hthm14⟩ := theorem_1_4 hd
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le, C_loc, hCloc_pos, hloc⟩ :=
    local_discrete_measure_bound hd (p₀ := 2) zero_lt_two
  obtain ⟨C_diag, hCdiag_pos, hdiag⟩ := abs_reproducingKernel_le_rpow hd
  obtain ⟨C_cos, hCcos_pos, hcos⟩ := abs_reproducingKernel_cos_le hd
  let α : ℝ := ((d : ℝ) - 1) / 2
  let q : ℝ := (2 : ℝ) ^ α
  have hα_pos : 0 < α := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [α]; linarith
  have hq_gt : 1 < q := Real.one_lt_rpow (by norm_num) hα_pos
  have hsin_pos : 0 < Real.sin (δ₀ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.two_le_pi])
  let C_near : ℝ := C_loc * C_diag +
    (C_loc * 2 ^ d * C_cos * (Real.pi / δ₀) ^ (((d : ℝ) + 1) / 2)) * (q / (q - 1))
  let C_mid : ℝ := C_cos * (Real.sin (δ₀ / 2)) ^ (-(((d : ℝ) + 1) / 2))
  let c₂ : ℝ := 2 * C_near + C_mid
  have hc₂_pos : 0 < c₂ := by
    have hq_sub : 0 < q - 1 := sub_pos.mpr hq_gt
    dsimp [c₂, C_near, C_mid]; positivity
  refine ⟨c₁, hc₁, c₂, hc₂_pos, fun {n l x τ A} h hn ↦ ?_⟩
  refine ⟨(hthm14 h hn).1, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun u ↦ ?_
  have hw_eq : (wlsOp d n l x τ h f) u =
      ∑ k : Fin l, (τ k / A) * f (x k) * reproducingKernel d n u (x k) := by
    rw [wlsOp_apply, wlsPoly_eq_hyperinterpOp_of_condNumber_one h f, hyperinterpOp_apply]
  have hw_abs : |(wlsOp d n l x τ h f) u| ≤
      (∑ k : Fin l, (τ k / A) * |reproducingKernel d n u (x k)|) * ‖f‖ := by
    rw [hw_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k : Fin l, |(τ k / A) * f (x k) * reproducingKernel d n u (x k)|
        = ∑ k : Fin l, ((τ k / A) * |reproducingKernel d n u (x k)|) * |f (x k)| :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [abs_mul, abs_mul, abs_of_pos (div_pos (h.weights_pos k) h.lower_pos)]; ring
      _ ≤ ∑ k : Fin l, ((τ k / A) * |reproducingKernel d n u (x k)|) * ‖f‖ :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (x k))
            (mul_nonneg (div_pos (h.weights_pos k) h.lower_pos).le (abs_nonneg _))
      _ = (∑ k : Fin l, (τ k / A) * |reproducingKernel d n u (x k)|) * ‖f‖ :=
          (Finset.sum_mul _ _ _).symm
  let Γ : Finset (Sphere d) := Finset.univ.image x
  let μ : Sphere d → ℝ := fun ω ↦ ∑ k ∈ Finset.univ.filter (fun k ↦ x k = ω), τ k / A
  have hμ : ∀ ω ∈ Γ, 0 < μ ω := fun ω hω ↦ by
    obtain ⟨k₀, _, rfl⟩ := Finset.mem_image.mp hω
    exact Finset.sum_pos (fun k _ ↦ div_pos (h.weights_pos k) h.lower_pos)
      ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, rfl⟩⟩
  have hsum_eq : ∀ g : Sphere d → ℝ,
      ∑ k : Fin l, (τ k / A) * g (x k) = ∑ ω ∈ Γ, μ ω * g ω := fun g ↦ by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Γ)
      (fun k _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ k)) (fun k ↦ (τ k / A) * g (x k))]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
  have hsum_μ : ∑ ω ∈ Γ, μ ω = 1 := by
    have h1 := hsum_eq (fun _ ↦ 1)
    simp only [mul_one] at h1
    rw [← h1, ← Finset.sum_div]
    have hA : ∑ k : Fin l, τ k = A := le_antisymm h.sum_weights_bounds.2 h.sum_weights_bounds.1
    rw [hA, div_self h.lower_pos.ne']
  have hsamp : ∀ {N : ℕ}, 1 ≤ N → N ≤ n → ∀ p ∈ spherePolySubmodule d N,
      ∑ ω ∈ Γ, μ ω * |p ω| ^ (2 : ℝ) ≤
        1 * ∫ y : Sphere d, |p y| ^ (2 : ℝ) ∂sphereMeasure d := by
    intro N _ hNn p hp
    have hp_n : p ∈ spherePolySubmodule d n := spherePolySubmodule_mono hNn hp
    have hmz := ((isMZLayer_iff.mp h).2.2 p hp_n).2
    have hsq_sum : ∑ ω ∈ Γ, μ ω * |p ω| ^ (2 : ℝ) = discreteNormSq x τ p / A := by
      have h2 := hsum_eq (fun ω ↦ |p ω| ^ (2 : ℝ))
      rw [← h2, discreteNormSq_eq_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.rpow_two, sq_abs]; ring
    have hint_eq : ∫ y : Sphere d, |p y| ^ (2 : ℝ) ∂sphereMeasure d = sphereL2NormSq d p := by
      rw [sphereL2NormSq_def]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [Real.rpow_two, sq_abs]
    rw [hsq_sum, hint_eq, one_mul, div_le_iff₀ h.lower_pos]
    linarith
  let Γ_pos := Γ.filter fun ω ↦ Metric.sphericalDist ω u ≤ δ₀ / 2
  let Γ_neg := Γ.filter fun ω ↦ Metric.sphericalDist ω (-u) ≤ δ₀ / 2
  let Γ_mid := Γ.filter fun ω ↦
    δ₀ / 2 < Metric.sphericalDist ω u ∧ δ₀ / 2 < Metric.sphericalDist ω (-u)
  have hcov_all : Γ ⊆ Γ_pos ∪ Γ_neg ∪ Γ_mid := fun ω hω ↦ by
    by_cases h1 : Metric.sphericalDist ω u ≤ δ₀ / 2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hω, h1⟩))
    · by_cases h2 : Metric.sphericalDist ω (-u) ≤ δ₀ / 2
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hω, h2⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hω, not_le.mp h1, not_le.mp h2⟩)
  let term : Sphere d → ℝ := fun ω ↦ μ ω * |reproducingKernel d n u ω|
  have hterm_nn : ∀ ω ∈ Γ_pos ∪ Γ_neg ∪ Γ_mid, 0 ≤ term ω := fun ω hω ↦ by
    have hωΓ : ω ∈ Γ := by
      rcases Finset.mem_union.mp hω with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact (Finset.mem_filter.mp h1).1
        · exact (Finset.mem_filter.mp h2).1
      · exact (Finset.mem_filter.mp h3).1
    exact mul_nonneg (hμ ω hωΓ).le (abs_nonneg _)
  have hsplit_all : ∑ ω ∈ Γ, term ω ≤
      (∑ ω ∈ Γ_pos, term ω) + (∑ ω ∈ Γ_neg, term ω) + ∑ ω ∈ Γ_mid, term ω := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hcov_all fun ω hω _ ↦ hterm_nn ω hω).trans ?_
    have h1 := sum_union_le_of_nonneg (Γ_pos ∪ Γ_neg) Γ_mid term hterm_nn
    have h2 := sum_union_le_of_nonneg Γ_pos Γ_neg term fun ω hω ↦
      hterm_nn ω (Finset.mem_union_left _ hω)
    linarith
  have hpos_bd : ∑ ω ∈ Γ_pos, term ω ≤ C_near * (n : ℝ) ^ α :=
    near_pole_hyperinterp_bound hd hδ₀_pos hδ₀_le hCloc_pos hCdiag_pos hCcos_pos hloc hdiag hcos
      Γ μ hμ hn hsamp u u (Or.inl rfl)
  have hneg_bd : ∑ ω ∈ Γ_neg, term ω ≤ C_near * (n : ℝ) ^ α :=
    near_pole_hyperinterp_bound hd hδ₀_pos hδ₀_le hCloc_pos hCdiag_pos hCcos_pos hloc hdiag hcos
      Γ μ hμ hn hsamp u (-u) (Or.inr rfl)
  have hmid_bd : ∑ ω ∈ Γ_mid, term ω ≤ C_mid * (n : ℝ) ^ α := by
    have hpt_mid : ∀ ω ∈ Γ_mid, |reproducingKernel d n u ω| ≤ C_mid * (n : ℝ) ^ α := fun ω hω ↦ by
      have hmem := (Finset.mem_filter.mp hω).2
      have h1 : δ₀ / 2 < Metric.sphericalDist u ω := by
        rw [Metric.sphericalDist_comm]; exact hmem.1
      have h2 : Metric.sphericalDist u ω < Real.pi - δ₀ / 2 := by
        have hneg : Metric.sphericalDist ω (-u) = Real.pi - Metric.sphericalDist u ω := by
          rw [Metric.sphericalDist_comm, Metric.sphericalDist_neg_left]
        linarith [hmem.2]
      have hθ_Ioo : Metric.sphericalDist u ω ∈ Set.Ioo (0 : ℝ) Real.pi :=
        ⟨lt_trans (by positivity) h1, lt_trans h2 (by linarith)⟩
      have hsin_ge : Real.sin (δ₀ / 2) ≤ Real.sin (Metric.sphericalDist u ω) :=
        sin_ge_sin_of_mem_Icc (by positivity) (by linarith [Real.two_le_pi]) h1.le h2.le
      have hexp_pos : (0 : ℝ) < ((d : ℝ) + 1) / 2 := by positivity
      have hsin_rpow : (Real.sin (Metric.sphericalDist u ω)) ^ (-(((d : ℝ) + 1) / 2)) ≤
          (Real.sin (δ₀ / 2)) ^ (-(((d : ℝ) + 1) / 2)) :=
        Real.rpow_le_rpow_of_nonpos hsin_pos hsin_ge (neg_nonpos.mpr hexp_pos.le)
      have hcos_bd := hcos hn hθ_Ioo u ω (Metric.cos_sphericalDist u ω).symm
      calc |reproducingKernel d n u ω|
          ≤ C_cos * (n : ℝ) ^ α *
              (Real.sin (Metric.sphericalDist u ω)) ^ (-(((d : ℝ) + 1) / 2)) := hcos_bd
        _ ≤ C_cos * (n : ℝ) ^ α * (Real.sin (δ₀ / 2)) ^ (-(((d : ℝ) + 1) / 2)) :=
            mul_le_mul_of_nonneg_left hsin_rpow (by positivity)
        _ = C_mid * (n : ℝ) ^ α := by dsimp [C_mid]; ring
    have hmu_mid : ∑ ω ∈ Γ_mid, μ ω ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun ω hω _ ↦ (hμ ω hω).le).trans_eq hsum_μ
    calc ∑ ω ∈ Γ_mid, term ω
        ≤ ∑ ω ∈ Γ_mid, μ ω * (C_mid * (n : ℝ) ^ α) :=
          Finset.sum_le_sum fun ω hω ↦ mul_le_mul_of_nonneg_left (hpt_mid ω hω)
            (hμ ω (Finset.mem_filter.mp hω).1).le
      _ = (∑ ω ∈ Γ_mid, μ ω) * (C_mid * (n : ℝ) ^ α) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (C_mid * (n : ℝ) ^ α) := mul_le_mul_of_nonneg_right hmu_mid (by positivity)
      _ = C_mid * (n : ℝ) ^ α := one_mul _
  have hker_total : ∑ k : Fin l, (τ k / A) * |reproducingKernel d n u (x k)| ≤
      c₂ * (n : ℝ) ^ α := by
    rw [hsum_eq (fun ω ↦ |reproducingKernel d n u ω|)]
    calc ∑ ω ∈ Γ, term ω
        ≤ (∑ ω ∈ Γ_pos, term ω) + (∑ ω ∈ Γ_neg, term ω) + ∑ ω ∈ Γ_mid, term ω := hsplit_all
      _ ≤ C_near * (n : ℝ) ^ α + C_near * (n : ℝ) ^ α + C_mid * (n : ℝ) ^ α :=
          add_le_add (add_le_add hpos_bd hneg_bd) hmid_bd
      _ = c₂ * (n : ℝ) ^ α := by dsimp [c₂]; ring
  rw [Real.norm_eq_abs]
  exact hw_abs.trans (mul_le_mul_of_nonneg_right hker_total (norm_nonneg f))

/-! ### 4. Uniform Lebesgue Conjecture, Remark 1.6, and Non-Vacuity Witnesses -/

/-- Conjecture from Remark 1.5 (`main.tex:478-480`): for every Marcinkiewicz–Zygmund family on
`𝕊^d`, the weighted least squares operator norm satisfies `‖L_n‖ ≤ C * n^{(d-1)/2}` with `C > 0`
independent of `n`. -/
def WLSUniformLebesgueConjecture (d : ℕ) : Prop :=
  ∀ F : MZFamily d, ∃ C > 0, ∀ {n : ℕ} (hn : 1 ≤ n),
    ‖wlsOp d n (F.l n) (F.pts n) (F.weights n) (F.isLayer hn)‖ ≤
      C * (n : ℝ) ^ (((d : ℝ) - 1) / 2)

/-- Definitional unfolding of `WLSUniformLebesgueConjecture`. -/
theorem wlsUniformLebesgueConjecture_def (d : ℕ) :
    WLSUniformLebesgueConjecture d =
      (∀ F : MZFamily d, ∃ C > 0, ∀ {n : ℕ} (hn : 1 ≤ n),
        ‖wlsOp d n (F.l n) (F.pts n) (F.weights n) (F.isLayer hn)‖ ≤
          C * (n : ℝ) ^ (((d : ℝ) - 1) / 2)) := (rfl)

/-- Equivalence characterization of `WLSUniformLebesgueConjecture`. -/
@[simp]
theorem wlsUniformLebesgueConjecture_iff {d : ℕ} :
    WLSUniformLebesgueConjecture d ↔
      ∀ F : MZFamily d, ∃ C > 0, ∀ {n : ℕ} (hn : 1 ≤ n),
        ‖wlsOp d n (F.l n) (F.pts n) (F.weights n) (F.isLayer hn)‖ ≤
          C * (n : ℝ) ^ (((d : ℝ) - 1) / 2) := Iff.rfl

/-- Conditional two-sided sharp asymptotic `‖L_n‖ ≍ n^{(d-1)/2}` assuming
`WLSUniformLebesgueConjecture d`. -/
theorem theorem_1_4_of_conjecture {d : ℕ} (hd : 2 ≤ d)
    (hconj : WLSUniformLebesgueConjecture d) (F : MZFamily d) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {n : ℕ} (hn : 1 ≤ n),
      c₁ * (n : ℝ) ^ (((d : ℝ) - 1) / 2) ≤
          ‖wlsOp d n (F.l n) (F.pts n) (F.weights n) (F.isLayer hn)‖ ∧
        ‖wlsOp d n (F.l n) (F.pts n) (F.weights n) (F.isLayer hn)‖ ≤
          c₂ * (n : ℝ) ^ (((d : ℝ) - 1) / 2) := by
  obtain ⟨c₁, hc₁, _, _, hlo⟩ := theorem_1_4_mzFamily hd
  obtain ⟨c₂, hc₂, hhi⟩ := hconj F
  exact ⟨c₁, hc₁, c₂, hc₂, fun hn ↦ ⟨(hlo F hn).1, hhi hn⟩⟩

/-- Error of best uniform approximation `E_n(f) = inf_{p ∈ Π_n^d} ‖f - p‖` on `C(𝕊^d, ℝ)`. -/
def bestUniformApprox (d n : ℕ) (f : C(Sphere d, ℝ)) : ℝ :=
  sInf (Set.range fun p : spherePolySubmodule d n ↦ ‖f - p.1‖)

/-- Definitional unfolding of `bestUniformApprox`. -/
theorem bestUniformApprox_def (d n : ℕ) (f : C(Sphere d, ℝ)) :
    bestUniformApprox d n f =
      sInf (Set.range fun p : spherePolySubmodule d n ↦ ‖f - p.1‖) := (rfl)

theorem bestUniformApprox_nonneg (d n : ℕ) (f : C(Sphere d, ℝ)) :
    0 ≤ bestUniformApprox d n f := by
  rw [bestUniformApprox_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨p, rfl⟩
  exact norm_nonneg _

theorem bestUniformApprox_le {d n : ℕ} (f : C(Sphere d, ℝ)) {p : C(Sphere d, ℝ)}
    (hp : p ∈ spherePolySubmodule d n) : bestUniformApprox d n f ≤ ‖f - p‖ := by
  rw [bestUniformApprox_def]
  refine csInf_le ⟨0, ?_⟩ ⟨⟨p, hp⟩, rfl⟩
  rintro _ ⟨q, rfl⟩
  exact norm_nonneg _

/-- Lebesgue inequality for the weighted least squares projection `L_n` on `C(𝕊^d, ℝ)`. -/
theorem lebesgue_ineq_wlsOp {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ} {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) (f : C(Sphere d, ℝ)) :
    ‖f - wlsOp d n l x τ h f‖ ≤ (1 + ‖wlsOp d n l x τ h‖) * bestUniformApprox d n f := by
  have hM_pos : 0 < 1 + ‖wlsOp d n l x τ h‖ :=
    add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)
  have hpt : ∀ p : spherePolySubmodule d n,
      ‖f - wlsOp d n l x τ h f‖ ≤ (1 + ‖wlsOp d n l x τ h‖) * ‖f - p.1‖ := fun p ↦ by
    have hdiff : f - wlsOp d n l x τ h f = (f - p.1) - wlsOp d n l x τ h (f - p.1) := by
      rw [map_sub, wlsOp_eq_self_of_mem h p.2, sub_sub_sub_cancel_right]
    rw [hdiff]
    calc ‖(f - p.1) - wlsOp d n l x τ h (f - p.1)‖
        ≤ ‖f - p.1‖ + ‖wlsOp d n l x τ h (f - p.1)‖ := norm_sub_le _ _
      _ ≤ ‖f - p.1‖ + ‖wlsOp d n l x τ h‖ * ‖f - p.1‖ :=
          add_le_add le_rfl ((wlsOp d n l x τ h).le_opNorm (f - p.1))
      _ = (1 + ‖wlsOp d n l x τ h‖) * ‖f - p.1‖ := by rw [add_mul, one_mul]
  rw [bestUniformApprox_def, mul_comm]
  refine (div_le_iff₀ hM_pos).mp
    (le_csInf ⟨‖f - (0 : spherePolySubmodule d n).1‖, ⟨0, rfl⟩⟩ ?_)
  rintro _ ⟨p, rfl⟩
  exact (div_le_iff₀ hM_pos).mpr ((hpt p).trans_eq (mul_comm _ _))

/-- **Remark 1.6**: Uniform Lebesgue approximation estimate
`‖f - L_n f‖ ≤ (1 + ‖L_n‖) E_n(f) ≪ κ^{1/2} n^{d/2} E_n(f)` (`d ≥ 2`, `n ≥ 1`). -/
theorem remark_1_6 {d : ℕ} (hd : 2 ≤ d) :
    ∃ C > 0, ∀ {n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ} {A B : ℝ}
      (h : IsMZLayer d n l x τ A B), 1 ≤ n → ∀ f : C(Sphere d, ℝ),
      ‖f - wlsOp d n l x τ h f‖ ≤ (1 + ‖wlsOp d n l x τ h‖) * bestUniformApprox d n f ∧
        ‖f - wlsOp d n l x τ h f‖ ≤
          C * Real.sqrt (B / A) * (n : ℝ) ^ ((d : ℝ) / 2) * bestUniformApprox d n f := by
  obtain ⟨_, _, c₂, hc₂, hthm14⟩ := theorem_1_4 hd
  refine ⟨1 + c₂, by linarith, fun {n l x τ A B} h hn f ↦ ?_⟩
  have hleb := lebesgue_ineq_wlsOp h f
  refine ⟨hleb, hleb.trans ?_⟩
  have hBA_ge : 1 ≤ B / A := (one_le_div h.lower_pos).mpr h.lower_le_upper
  have hsqrt_ge : 1 ≤ Real.sqrt (B / A) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hBA_ge
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) ^ ((d : ℝ) / 2) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  have hone_le : 1 ≤ Real.sqrt (B / A) * (n : ℝ) ^ ((d : ℝ) / 2) :=
    one_le_mul_of_one_le_of_one_le hsqrt_ge hn_ge
  have hnorm_le : 1 + ‖wlsOp d n l x τ h‖ ≤
      (1 + c₂) * Real.sqrt (B / A) * (n : ℝ) ^ ((d : ℝ) / 2) := by
    have hup := (hthm14 h hn).2
    calc 1 + ‖wlsOp d n l x τ h‖
        ≤ Real.sqrt (B / A) * (n : ℝ) ^ ((d : ℝ) / 2) +
            c₂ * Real.sqrt (B / A) * (n : ℝ) ^ ((d : ℝ) / 2) := add_le_add hone_le hup
      _ = (1 + c₂) * Real.sqrt (B / A) * (n : ℝ) ^ ((d : ℝ) / 2) := by ring
  exact mul_le_mul_of_nonneg_right hnorm_le (bestUniformApprox_nonneg d n f)

/-- Cross-polytope vertices `± e_i` on `𝕊^d` (`2(d+1)` points). -/
def crossPolytopePt (d : ℕ) (k : Fin (2 * (d + 1))) : Sphere d :=
  if hk : (k : ℕ) < d + 1 then
    ⟨EuclideanSpace.single ⟨k, hk⟩ (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩
  else
    ⟨-EuclideanSpace.single ⟨k - (d + 1), by omega⟩ (1 : ℝ),
      mem_sphere_zero_iff_norm.mpr (by simp)⟩

/-- Definitional unfolding of `crossPolytopePt`. -/
theorem crossPolytopePt_def (d : ℕ) (k : Fin (2 * (d + 1))) :
    crossPolytopePt d k =
      if hk : (k : ℕ) < d + 1 then
        ⟨EuclideanSpace.single ⟨k, hk⟩ (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩
      else
        ⟨-EuclideanSpace.single ⟨k - (d + 1), by omega⟩ (1 : ℝ),
          mem_sphere_zero_iff_norm.mpr (by simp)⟩ := (rfl)

private lemma sum_crossPolytope {d : ℕ} (g : Sphere d → ℝ) :
    ∑ k : Fin (2 * (d + 1)), g (crossPolytopePt d k) =
      ∑ i : Fin (d + 1),
        (g ⟨EuclideanSpace.single i (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩ +
          g ⟨-EuclideanSpace.single i (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩) := by
  let e : Fin ((d + 1) + (d + 1)) ≃ Fin (2 * (d + 1)) := finCongr (two_mul (d + 1)).symm
  rw [← Fintype.sum_equiv e (fun j ↦ g (crossPolytopePt d (e j)))
    (fun k ↦ g (crossPolytopePt d k)) (fun _ ↦ rfl)]
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  · have h1 : (e (Fin.castAdd (d + 1) i) : ℕ) = (i : ℕ) := rfl
    have _hk : (e (Fin.castAdd (d + 1) i) : ℕ) < d + 1 := by rw [h1]; exact i.isLt
    rw [crossPolytopePt_def]
    split_ifs
    congr 1
  · have h2 : (e (Fin.natAdd (d + 1) i) : ℕ) = (d + 1) + (i : ℕ) := rfl
    have _hk : ¬ (e (Fin.natAdd (d + 1) i) : ℕ) < d + 1 := by rw [h2]; omega
    rw [crossPolytopePt_def]
    split_ifs
    have hidx :
        (⟨(e (Fin.natAdd (d + 1) i) : ℕ) - (d + 1), by omega⟩ : Fin (d + 1)) = i := by
      ext
      change (e (Fin.natAdd (d + 1) i) : ℕ) - (d + 1) = (i : ℕ)
      rw [h2]
      omega
    congr 1
    exact Subtype.ext (congrArg (fun j ↦ -EuclideanSpace.single j (1 : ℝ)) hidx)

private lemma finsupp_eq_zero_of_sum_eq_zero {ι : Type*} [Fintype ι] {α : ι →₀ ℕ}
    (h : ∑ i : ι, α i = 0) : α = 0 :=
  Finsupp.ext fun i ↦ Nat.eq_zero_of_le_zero
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq h)

private lemma exists_eq_single_of_sum_eq_one {ι : Type*} [Fintype ι]
    {α : ι →₀ ℕ} (h : ∑ i : ι, α i = 1) : ∃ i₀ : ι, α = Finsupp.single i₀ 1 := by
  classical
  have hne : ∃ i₀ : ι, α i₀ ≠ 0 := by
    by_contra! hall
    simp [hall] at h
  obtain ⟨i₀, hi₀⟩ := hne
  have hi₀_le : α i₀ ≤ 1 :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)).trans_eq h
  have hi₀_eq : α i₀ = 1 := by omega
  refine ⟨i₀, Finsupp.ext fun j ↦ ?_⟩
  by_cases hj : i₀ = j
  · subst hj; simp [hi₀_eq]
  · have hpair : α i₀ + α j ≤ ∑ i : ι, α i := by
      rw [← Finset.sum_pair hj]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hj0 : α j = 0 := by omega
    simp [hj0, hj]

private lemma exists_eq_single_add_single_of_sum_eq_two {ι : Type*} [Fintype ι]
    {α : ι →₀ ℕ} (h : ∑ i : ι, α i = 2) :
    ∃ i₀ j₀ : ι, α = Finsupp.single i₀ 1 + Finsupp.single j₀ 1 := by
  classical
  have hne : ∃ i₀ : ι, α i₀ ≠ 0 := by
    by_contra! hall
    simp [hall] at h
  obtain ⟨i₀, hi₀⟩ := hne
  let α' : ι →₀ ℕ := α - Finsupp.single i₀ 1
  have hadd : Finsupp.single i₀ 1 + α' = α := by
    ext j
    simp only [α', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_apply]
    split_ifs with hij
    · subst hij; omega
    · omega
  have hsum' : ∑ i : ι, α' i = 1 := by
    have hsplit : (∑ i : ι, Finsupp.single i₀ 1 i) + ∑ i : ι, α' i = ∑ i : ι, α i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        have := congrArg (fun f : ι →₀ ℕ ↦ f i) hadd; exact this
    have hsum1 : ∑ i : ι, Finsupp.single i₀ 1 i = 1 :=
      (Finset.sum_eq_single_of_mem (f := fun i : ι ↦ Finsupp.single i₀ 1 i)
        i₀ (Finset.mem_univ i₀)
        fun i _ hi ↦ Finsupp.single_eq_of_ne hi).trans Finsupp.single_eq_same
    rw [hsum1] at hsplit
    omega
  obtain ⟨j₀, hj₀⟩ := exists_eq_single_of_sum_eq_one hsum'
  exact ⟨i₀, j₀, by rw [← hadd, hj₀]⟩

private lemma crossPolytope_exact_monomial (d : ℕ) {α : Fin (d + 1) →₀ ℕ}
    (hα : α.sum (fun _ e ↦ e) ≤ 2) :
    ∫ y : Sphere d, MvPolynomial.sphereEval (MvPolynomial.monomial α (1 : ℝ)) y
        ∂sphereMeasure d =
      (2 * (d + 1) : ℝ)⁻¹ * ∑ k : Fin (2 * (d + 1)),
        MvPolynomial.sphereEval (MvPolynomial.monomial α (1 : ℝ)) (crossPolytopePt d k) := by
  have hsum_le : ∑ i : Fin (d + 1), α i ≤ 2 := by
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hα
  have hd_pos : (0 : ℝ) < 2 * (d + 1 : ℝ) := by positivity
  have hdeg : ∑ i : Fin (d + 1), α i = 0 ∨ ∑ i : Fin (d + 1), α i = 1 ∨
      ∑ i : Fin (d + 1), α i = 2 := by omega
  rcases hdeg with h0 | h1 | h2
  · obtain rfl := finsupp_eq_zero_of_sum_eq_zero h0
    simp only [MvPolynomial.monomial_zero', map_one, ContinuousMap.one_apply, integral_const,
      probReal_univ, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    exact (inv_mul_cancel₀ hd_pos.ne').symm
  · obtain ⟨i₀, rfl⟩ := exists_eq_single_of_sum_eq_one h1
    rw [← MvPolynomial.X_pow_eq_monomial, pow_one, sum_crossPolytope]
    have hsum0 : ∑ i : Fin (d + 1),
        (MvPolynomial.sphereEval (MvPolynomial.X i₀ : MvPolynomial (Fin (d + 1)) ℝ)
            ⟨EuclideanSpace.single i (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩ +
          MvPolynomial.sphereEval (MvPolynomial.X i₀ : MvPolynomial (Fin (d + 1)) ℝ)
            ⟨-EuclideanSpace.single i (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [MvPolynomial.sphereEval_apply]
    have hint_vec : Integrable (fun y : Sphere d ↦ (y : EuclideanSpace ℝ (Fin (d + 1))))
        (sphereMeasure d) :=
      (TauCeti.Probability.memLp_coe_uniformSphereMeasure 1).integrable le_rfl
    have hint0 : ∫ y : Sphere d,
        MvPolynomial.sphereEval (MvPolynomial.X i₀ : MvPolynomial (Fin (d + 1)) ℝ) y
          ∂sphereMeasure d = 0 := by
      have hev : (fun y : Sphere d ↦
          MvPolynomial.sphereEval (MvPolynomial.X i₀ : MvPolynomial (Fin (d + 1)) ℝ) y) =
          fun y : Sphere d ↦
            ⟪EuclideanSpace.single i₀ (1 : ℝ), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ :=
        funext fun y ↦ by simp [MvPolynomial.sphereEval_apply, EuclideanSpace.inner_single_left]
      rw [hev, integral_inner hint_vec, TauCeti.Probability.integral_coe_uniformSphereMeasure,
        inner_zero_right]
    rw [hint0, hsum0, mul_zero]
  · obtain ⟨i₀, j₀, rfl⟩ := exists_eq_single_add_single_of_sum_eq_two h2
    have hmon : MvPolynomial.monomial (Finsupp.single i₀ 1 + Finsupp.single j₀ 1) (1 : ℝ) =
        MvPolynomial.X i₀ * MvPolynomial.X j₀ := by
      symm
      calc MvPolynomial.X i₀ * MvPolynomial.X j₀
          = MvPolynomial.X i₀ ^ 1 * MvPolynomial.X j₀ ^ 1 := by rw [pow_one, pow_one]
        _ = MvPolynomial.monomial (Finsupp.single i₀ 1) (1 : ℝ) *
              MvPolynomial.monomial (Finsupp.single j₀ 1) (1 : ℝ) := by
            rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial]
        _ = MvPolynomial.monomial (Finsupp.single i₀ 1 + Finsupp.single j₀ 1) 1 := by
            rw [MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmon, sum_crossPolytope]
    have hev : (fun y : Sphere d ↦ MvPolynomial.sphereEval
        (MvPolynomial.X i₀ * MvPolynomial.X j₀ : MvPolynomial (Fin (d + 1)) ℝ) y) =
        fun y : Sphere d ↦
          ⟪EuclideanSpace.single i₀ (1 : ℝ), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ *
            ⟪EuclideanSpace.single j₀ (1 : ℝ), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ :=
      funext fun y ↦ by simp [MvPolynomial.sphereEval_apply, EuclideanSpace.inner_single_left]
    rw [hev, TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
      finrank_euclideanSpace_fin, EuclideanSpace.inner_single_left, map_one, one_mul,
      PiLp.single_apply]
    have hsum_val : ∑ i : Fin (d + 1),
        (MvPolynomial.sphereEval (MvPolynomial.X i₀ * MvPolynomial.X j₀ :
              MvPolynomial (Fin (d + 1)) ℝ)
            ⟨EuclideanSpace.single i (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩ +
          MvPolynomial.sphereEval (MvPolynomial.X i₀ * MvPolynomial.X j₀ :
              MvPolynomial (Fin (d + 1)) ℝ)
            ⟨-EuclideanSpace.single i (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩) =
        if j₀ = i₀ then 2 else 0 := by
      have hterm : ∀ i : Fin (d + 1),
          MvPolynomial.sphereEval (MvPolynomial.X i₀ * MvPolynomial.X j₀ :
              MvPolynomial (Fin (d + 1)) ℝ)
            ⟨EuclideanSpace.single i (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩ +
          MvPolynomial.sphereEval (MvPolynomial.X i₀ * MvPolynomial.X j₀ :
              MvPolynomial (Fin (d + 1)) ℝ)
            ⟨-EuclideanSpace.single i (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩ =
          if i = i₀ ∧ i = j₀ then 2 else 0 := fun i ↦ by
        simp only [map_mul, ContinuousMap.mul_apply, MvPolynomial.sphereEval_apply,
          MvPolynomial.eval_X, PiLp.neg_apply, PiLp.single_apply]
        by_cases hi1 : i = i₀ <;> by_cases hi2 : i = j₀
        · subst hi1; subst hi2; simp; norm_num
        · have _ := Ne.symm hi2; simp_all
        · have _ := Ne.symm hi1; simp_all
        · have _ := Ne.symm hi1; have _ := Ne.symm hi2; simp_all
      simp_rw [hterm]
      by_cases hij : j₀ = i₀
      · subst hij
        simp only [↓reduceIte, and_self, Finset.sum_ite_eq', Finset.mem_univ]
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        split_ifs with hcond
        · exact absurd (hcond.2.symm.trans hcond.1) hij
        · rfl
    rw [hsum_val]
    push_cast
    by_cases hij : i₀ = j₀
    · subst hij
      simp only [↓reduceIte]
      have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hd1]
    · simp [hij, Ne.symm hij]

/-- Exact degree-`2` spherical quadrature rule supported on the `2(d+1)` cross-polytope vertices
`± e_i` with uniform weights `(2(d+1))⁻¹`. -/
theorem crossPolytope_quadratureExact (d : ℕ) :
    (∀ _k : Fin (2 * (d + 1)), 0 < (2 * (d + 1) : ℝ)⁻¹) ∧
      ∀ q ∈ spherePolySubmodule d (2 * 1),
        ∫ u : Sphere d, q u ∂sphereMeasure d =
          ∑ k : Fin (2 * (d + 1)), (2 * (d + 1) : ℝ)⁻¹ * q (crossPolytopePt d k) := by
  refine ⟨fun _ ↦ by positivity, fun q hq ↦ ?_⟩
  rw [mul_one] at hq
  rcases mem_spherePolySubmodule_iff.mp hq with ⟨P, hP, rfl⟩
  have hPsum : P = ∑ α ∈ P.support, P.coeff α • MvPolynomial.monomial α (1 : ℝ) := by
    conv_lhs => rw [P.as_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  conv_lhs => rw [hPsum, map_sum]
  conv_rhs => rw [hPsum, map_sum]
  simp only [map_smul, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  have hint : ∀ α ∈ P.support, Integrable (fun u : Sphere d ↦
      P.coeff α * MvPolynomial.sphereEval (MvPolynomial.monomial α (1 : ℝ)) u)
      (sphereMeasure d) := fun α _ ↦
    (continuous_const.mul (MvPolynomial.sphereEval
      (MvPolynomial.monomial α (1 : ℝ))).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum P.support hint]
  simp_rw [integral_const_mul]
  have hswap : ∑ k : Fin (2 * (d + 1)), (2 * (d + 1) : ℝ)⁻¹ * ∑ α ∈ P.support,
        P.coeff α * MvPolynomial.sphereEval (MvPolynomial.monomial α (1 : ℝ))
          (crossPolytopePt d k) =
      ∑ α ∈ P.support, P.coeff α * ((2 * (d + 1) : ℝ)⁻¹ * ∑ k : Fin (2 * (d + 1)),
        MvPolynomial.sphereEval (MvPolynomial.monomial α (1 : ℝ)) (crossPolytopePt d k)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hswap]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [crossPolytope_exact_monomial d ((MvPolynomial.le_totalDegree hα).trans hP)]

/-- The cross-polytope quadrature rule forms an exact degree-`1` MZ layer with `A = B = 1`. -/
theorem crossPolytope_isMZLayer (d : ℕ) :
    IsMZLayer d 1 (2 * (d + 1)) (crossPolytopePt d) (fun _ ↦ (2 * (d + 1) : ℝ)⁻¹) 1 1 :=
  isMZLayer_one_of_quadratureExact
    (crossPolytope_quadratureExact d).1 (crossPolytope_quadratureExact d).2

/-- Non-vacuity of `theorem_1_4`: concrete MZ layers from `exists_mzLayer_card_asymptotic`
satisfy the Theorem 1.4 two-sided Lebesgue-constant bounds at every degree `n ≥ 1`. -/
theorem theorem_1_4_nonempty {d : ℕ} (hd : 2 ≤ d) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {n : ℕ}, 1 ≤ n →
      ∃ l : ℕ, 1 ≤ l ∧ ∃ x : Fin l → Sphere d, ∃ τ : Fin l → ℝ,
        ∃ h : IsMZLayer d n l x τ (9 / 16) (25 / 16),
          c₁ * (n : ℝ) ^ (((d : ℝ) - 1) / 2) ≤ ‖wlsOp d n l x τ h‖ ∧
            ‖wlsOp d n l x τ h‖ ≤ c₂ * Real.sqrt ((25 / 16 : ℝ) / (9 / 16)) *
              (n : ℝ) ^ ((d : ℝ) / 2) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hthm⟩ := theorem_1_4 hd
  obtain ⟨_, _, _, _, _, _, _, _, _, hlayer⟩ := exists_mzLayer_card_asymptotic hd
  refine ⟨c₁, hc₁, c₂, hc₂, fun {n} hn ↦ ?_⟩
  obtain ⟨l, hl, x, τ, hmz, _⟩ := hlayer hn
  exact ⟨l, hl, x, τ, hmz, hthm hmz hn⟩

/-- Non-vacuity of `remark_1_6`: concrete MZ layers from `exists_mzLayer_card_asymptotic`
satisfy the Remark 1.6 uniform approximation estimates for every `n ≥ 1` and `f : C(𝕊^d, ℝ)`. -/
theorem remark_1_6_nonempty {d : ℕ} (hd : 2 ≤ d) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
      ∃ l : ℕ, 1 ≤ l ∧ ∃ x : Fin l → Sphere d, ∃ τ : Fin l → ℝ,
        ∃ h : IsMZLayer d n l x τ (9 / 16) (25 / 16), ∀ f : C(Sphere d, ℝ),
          ‖f - wlsOp d n l x τ h f‖ ≤ (1 + ‖wlsOp d n l x τ h‖) * bestUniformApprox d n f ∧
            ‖f - wlsOp d n l x τ h f‖ ≤
              C * Real.sqrt ((25 / 16 : ℝ) / (9 / 16)) * (n : ℝ) ^ ((d : ℝ) / 2) *
                bestUniformApprox d n f := by
  obtain ⟨C, hC, hrem⟩ := remark_1_6 hd
  obtain ⟨_, _, _, _, _, _, _, _, _, hlayer⟩ := exists_mzLayer_card_asymptotic hd
  refine ⟨C, hC, fun {n} hn ↦ ?_⟩
  obtain ⟨l, hl, x, τ, hmz, _⟩ := hlayer hn
  exact ⟨l, hl, x, τ, hmz, fun f ↦ hrem hmz hn f⟩

/-- Non-vacuity of `remark_1_5_hyperinterpolation`: the `2(d+1)`-point cross-polytope
quadrature rule gives an explicit `κ = 1` MZ layer at degree `n = 1` satisfying the sharp
two-sided Remark 1.5 operator-norm bounds. -/
theorem remark_1_5_hyperinterpolation_nonempty {d : ℕ} (hd : 2 ≤ d) :
    ∃ c₁ > 0, ∃ c₂ > 0,
      let h : IsMZLayer d 1 (2 * (d + 1)) (crossPolytopePt d)
          (fun _ ↦ (2 * (d + 1) : ℝ)⁻¹) 1 1 := crossPolytope_isMZLayer d
      c₁ * ((1 : ℕ) : ℝ) ^ (((d : ℝ) - 1) / 2) ≤
          ‖wlsOp d 1 (2 * (d + 1)) (crossPolytopePt d) (fun _ ↦ (2 * (d + 1) : ℝ)⁻¹) h‖ ∧
        ‖wlsOp d 1 (2 * (d + 1)) (crossPolytopePt d) (fun _ ↦ (2 * (d + 1) : ℝ)⁻¹) h‖ ≤
          c₂ * ((1 : ℕ) : ℝ) ^ (((d : ℝ) - 1) / 2) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hrem⟩ := remark_1_5_hyperinterpolation hd
  exact ⟨c₁, hc₁, c₂, hc₂, hrem (crossPolytope_isMZLayer d) le_rfl⟩

end Papers.arxiv_2101_03658
