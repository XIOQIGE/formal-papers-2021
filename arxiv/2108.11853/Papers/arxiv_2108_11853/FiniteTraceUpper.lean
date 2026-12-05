module

/-
Source paper attribution (adapted work):
  Title: Lower bounds for integration and recovery in L_2
  Authors: Aicke Hinrichs, David Krieg, Erich Novak, and Jan Vybíral
  Source: arXiv:2108.11853v2, https://arxiv.org/abs/2108.11853v2
    (Journal of Complexity 72 (2022), 101662, DOI: 10.1016/j.jco.2022.101662)
  Copyright © 2022 Aicke Hinrichs, David Krieg, Erich Novak, and Jan Vybíral.
  Source license: Creative Commons Attribution 4.0 International (CC BY 4.0)
    https://creativecommons.org/licenses/by/4.0/
    Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
  Disclaimer of warranties: Provided without warranties of any kind; see Section 5 of CC BY 4.0.
  Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source.
  Non-endorsement: Nothing herein constitutes or implies endorsement by the original authors.
-/

public import Papers.arxiv_2108_11853.PeriodicSobolev

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Finite-Trace Upper Bounds via Dirichlet Approximation and Borderline Sobolev Asymptotics

This module formalizes the deterministic upper-bound machinery on univariate periodic Sobolev
spaces $H_\gamma$ based on equidistant Dirichlet kernel recovery $S_n$ and equal-weight quadrature
$Q_n$, the Parseval error decomposition for $1$-periodic Fourier series, worst-case error upper
bounds for symmetric non-increasing $\gamma \in \ell_2(\mathbb{Z})$, and the logarithmic-smoothness
sequence and tail asymptotics in the borderline square-summable regime.

## Main declarations

* `Papers.arxiv_2108_11853.dirichletNode`, `Papers.arxiv_2108_11853.periodicDirichletKernel`,
  `Papers.arxiv_2108_11853.dirichletBasisLp`, `Papers.arxiv_2108_11853.coeFn_dirichletBasisLp`,
  `Papers.arxiv_2108_11853.dirichletApproxLp`, `Papers.arxiv_2108_11853.coeFn_dirichletApproxLp`,
  `Papers.arxiv_2108_11853.dirichletSamplingAlg`, `Papers.arxiv_2108_11853.midpointQuadRule`,
  `Papers.arxiv_2108_11853.midpointQuadRule_eq_comp_dirichletSamplingAlg`
* `Papers.arxiv_2108_11853.inv_mul_sum_periodicExp_dirichletNode`,
  `Papers.arxiv_2108_11853.memLp_of_hasSum_periodicExp`,
  `Papers.arxiv_2108_11853.norm_sq_sub_dirichletApproxLp`,
  `Papers.arxiv_2108_11853.norm_sq_toLpCLM_sub_dirichletSamplingAlg`,
  `Papers.arxiv_2108_11853.exists_counterexample_unmodulused_dirichlet_error`
* `Papers.arxiv_2108_11853.worstCaseQuadError_midpointQuadRule_le`,
  `Papers.arxiv_2108_11853.worstCaseError_dirichlet_le`,
  `Papers.arxiv_2108_11853.sq_periodicSamplingNumber_le_of_symm_antitone`
* `Papers.arxiv_2108_11853.logSobolevSeq`, `Papers.arxiv_2108_11853.logSobolevSeq_neg`,
  `antitone_logSobolevSeq`, `logSobolevSeq_of_two_le`,
  `Papers.arxiv_2108_11853.exists_doubling_of_log_tail`,
  `Papers.arxiv_2108_11853.asympEq_periodicApproxNumber_of_log_tail`,
  `Papers.arxiv_2108_11853.asympEq_tail_sum_of_log_tail`

## Source correspondence

* `main.tex` (arXiv:2108.11853v2):
  - Lines 853–863 ($D_n$, $x^n_j$, $S_n$, $Q_n$, and $Q_n(f) = \mathrm{INT}(S_n(f))$):
    `Papers.arxiv_2108_11853.dirichletNode`, `Papers.arxiv_2108_11853.periodicDirichletKernel`,
    `Papers.arxiv_2108_11853.dirichletBasisLp`, `Papers.arxiv_2108_11853.coeFn_dirichletBasisLp`,
    `Papers.arxiv_2108_11853.dirichletApproxLp`, `Papers.arxiv_2108_11853.coeFn_dirichletApproxLp`,
    `Papers.arxiv_2108_11853.dirichletSamplingAlg`, `Papers.arxiv_2108_11853.midpointQuadRule`,
    `Papers.arxiv_2108_11853.midpointQuadRule_eq_comp_dirichletSamplingAlg`.
  - Lines 865–895 (Lemma 3, `\label{lem:error_dirichlet_approx}`):
    `Papers.arxiv_2108_11853.inv_mul_sum_periodicExp_dirichletNode`,
    `Papers.arxiv_2108_11853.memLp_of_hasSum_periodicExp`,
    `Papers.arxiv_2108_11853.norm_sq_sub_dirichletApproxLp`,
    `Papers.arxiv_2108_11853.norm_sq_toLpCLM_sub_dirichletSamplingAlg`.
  - Lines 899–928 (Proposition 1, `\label{prop:error_dirichlet_approx}`):
    `Papers.arxiv_2108_11853.worstCaseQuadError_midpointQuadRule_le`,
    `Papers.arxiv_2108_11853.worstCaseError_dirichlet_le`.
  - Lines 979–983 (sampling-number upper bound with $m = \lfloor (n - 1) / 2 \rfloor$):
    `Papers.arxiv_2108_11853.sq_periodicSamplingNumber_le_of_symm_antitone`.
  - Lines 327–341 and 945–970 (Theorem 4, `\label{thm:border-case}`, logarithmic weight sequence,
    dyadic regularity, approximation-number rate, and tail-sum rate):
    `Papers.arxiv_2108_11853.logSobolevSeq`,
    `Papers.arxiv_2108_11853.exists_doubling_of_log_tail`,
    `Papers.arxiv_2108_11853.asympEq_periodicApproxNumber_of_log_tail`,
    `Papers.arxiv_2108_11853.asympEq_tail_sum_of_log_tail`.

## Formalization notes

* In `main.tex` line 870 (Lemma 3, `\label{lem:error_dirichlet_approx}`) and lines 919–921, the
  high-frequency tail sum is written $\sum_{|j| > n} \alpha_j^2$ without modulus bars around
  $\alpha_j$, whereas the aliasing sum on the same line writes
  $|\sum_{\theta \in \mathbb{Z} \setminus \{0\}} \alpha_{k + \theta(2n+1)}|^2$. Even for a
  real-valued $1$-periodic trigonometric polynomial such as $f(x) = \sin(6\pi x) =
  -\frac{i}{2} e_3(x) + \frac{i}{2} e_{-3}(x)$ at $n = 1$, the complex exponential coefficients
  satisfy $\alpha_3^2 + \alpha_{-3}^2 = -1/2 \ne 1/2 = \|f - S_1(f)\|_2^2$; see
  `Papers.arxiv_2108_11853.exists_counterexample_unmodulused_dirichlet_error` and
  `Papers.arxiv_2108_11853.norm_sq_sub_dirichletApproxLp`.
-/

public section

namespace Papers.arxiv_2108_11853

open Filter MeasureTheory ContinuousLinearMap InnerProductSpace _root_.RKHS
open scoped ComplexConjugate InnerProductSpace ENNReal NNReal Topology lp unitInterval

/-! ### 1. Equidistant nodes, Dirichlet kernel, $S_n$, and $Q_n$ -/

/-- Equidistant sample node `x^n_j = j / (2n + 1)` in `[0, 1]` for `j : Fin (2 * n + 1)`. -/
noncomputable def dirichletNode (n : ℕ) (j : Fin (2 * n + 1)) : Set.Icc (0 : ℝ) 1 :=
  ⟨(j.1 : ℝ) / (2 * (n : ℝ) + 1), ⟨by positivity, div_le_one_of_le₀
    (by have : (j.1 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp j.2
        linarith) (by positivity)⟩⟩
/-- Unfolding equation for `RKHS.dirichletNode`. -/
theorem dirichletNode_def (n : ℕ) (j : Fin (2 * n + 1)) :
    dirichletNode n j = ⟨(j.1 : ℝ) / (2 * (n : ℝ) + 1), ⟨by positivity, div_le_one_of_le₀
      (by have : (j.1 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp j.2
          linarith) (by positivity)⟩⟩ := by rfl
@[simp, grind =] theorem coe_dirichletNode (n : ℕ) (j : Fin (2 * n + 1)) :
    (dirichletNode n j : ℝ) = (j.1 : ℝ) / (2 * (n : ℝ) + 1) := by rfl

/-- Univariate `1`-periodic Dirichlet kernel `D_n(x) = ∑_{l = -n}^n e_l(x)` of degree `n`. -/
noncomputable def periodicDirichletKernel (n : ℕ) (x : ℝ) : ℂ :=
  ∑ l ∈ Finset.Icc (-(n : ℤ)) n, periodicExp l x
/-- Unfolding equation for `RKHS.periodicDirichletKernel`. -/
theorem periodicDirichletKernel_def (n : ℕ) (x : ℝ) :
    periodicDirichletKernel n x = ∑ l ∈ Finset.Icc (-(n : ℤ)) n, periodicExp l x := by rfl

/-- Shifted normalized Dirichlet basis element `(2n + 1)⁻¹ D_n(· - x^n_j)` in `L_2([0, 1]; ℂ)`,
constructed as a finite linear combination of the orthonormal Fourier modes `iccFourierBasis`. -/
noncomputable def dirichletBasisLp (n : ℕ) (j : Fin (2 * n + 1)) :
    Lp ℂ 2 (volume : Measure (Set.Icc (0 : ℝ) 1)) :=
  ((2 * (n : ℝ) + 1 : ℂ)⁻¹) •
    ∑ l ∈ Finset.Icc (-(n : ℤ)) n, star (periodicExp l (dirichletNode n j).1) • iccFourierBasis l
/-- Unfolding equation for `RKHS.dirichletBasisLp`. -/
theorem dirichletBasisLp_def (n : ℕ) (j : Fin (2 * n + 1)) :
    dirichletBasisLp n j = ((2 * (n : ℝ) + 1 : ℂ)⁻¹) •
      ∑ l ∈ Finset.Icc (-(n : ℤ)) n,
        star (periodicExp l (dirichletNode n j).1) • iccFourierBasis l := by rfl

private lemma coeFn_finset_sum_lp {ι : Type*} (s : Finset ι)
    (g : ι → Lp ℂ 2 (volume : Measure (Set.Icc (0 : ℝ) 1))) :
    ((∑ i ∈ s, g i : Lp ℂ 2 (volume : Measure (Set.Icc (0 : ℝ) 1))) :
        Set.Icc (0 : ℝ) 1 → ℂ) =ᶠ[ae volume] fun x ↦ ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Set.Icc (0 : ℝ) 1))] with x hx
    simp only [Finset.sum_empty, hx, Pi.zero_apply]
  | @insert a s has ih =>
    have hadd : ((g a + ∑ i ∈ s, g i : Lp ℂ 2 (volume : Measure (Set.Icc (0 : ℝ) 1))) :
        Set.Icc (0 : ℝ) 1 → ℂ) =ᶠ[ae volume]
        fun x ↦ g a x + (∑ i ∈ s, g i : Lp ℂ 2 (volume : Measure (Set.Icc (0 : ℝ) 1))) x :=
      Lp.coeFn_add (g a) (∑ i ∈ s, g i)
    filter_upwards [hadd, ih] with x hx1 hx2
    rw [Finset.sum_insert has, hx1, hx2, Finset.sum_insert has]

/-- Almost-everywhere representation of `dirichletBasisLp n j` on `[0, 1]` as the shifted
normalized Dirichlet kernel `x ↦ (2n + 1)⁻¹ * D_n(x - x^n_j)`. -/
theorem coeFn_dirichletBasisLp (n : ℕ) (j : Fin (2 * n + 1)) :
    (dirichletBasisLp n j : Set.Icc (0 : ℝ) 1 → ℂ) =ᶠ[ae volume]
      fun x ↦ ((2 * (n : ℝ) + 1 : ℂ)⁻¹) *
        periodicDirichletKernel n (x.1 - (dirichletNode n j).1) := by
  let s := Finset.Icc (-(n : ℤ)) n
  have hmodes : ∀ᵐ x : Set.Icc (0 : ℝ) 1 ∂volume, ∀ l ∈ (s : Set ℤ),
      ((star (periodicExp l (dirichletNode n j).1) • iccFourierBasis l :
          Lp ℂ 2 (volume : Measure (Set.Icc (0 : ℝ) 1))) : Set.Icc (0 : ℝ) 1 → ℂ) x =
        periodicExp l (x.1 - (dirichletNode n j).1) := by
    rw [ae_ball_iff s.countable_toSet]; intro l _
    filter_upwards [Lp.coeFn_smul (star (periodicExp l (dirichletNode n j).1))
      (iccFourierBasis l), coeFn_iccFourierBasis l] with x hx1 hx2
    rw [hx1, Pi.smul_apply, hx2, smul_eq_mul, periodicExp_sub, mul_comm]
  rw [dirichletBasisLp_def]
  filter_upwards [Lp.coeFn_smul ((2 * (n : ℝ) + 1 : ℂ)⁻¹)
    (∑ l ∈ s, star (periodicExp l (dirichletNode n j).1) • iccFourierBasis l),
    coeFn_finset_sum_lp s (fun l ↦ star (periodicExp l (dirichletNode n j).1) • iccFourierBasis l),
    hmodes] with x hx_smul hx_sum hx_modes
  rw [hx_smul, Pi.smul_apply, hx_sum, smul_eq_mul, periodicDirichletKernel_def]
  exact congrArg (((2 * (n : ℝ) + 1 : ℂ)⁻¹) * ·)
    (Finset.sum_congr rfl fun l hl ↦ hx_modes l (Finset.mem_coe.mpr hl))

/-- Function-level Dirichlet approximation operator
`S_n(f) = ∑_{j = 0}^{2n} f(x^n_j) • dirichletBasisLp n j` into `L_2([0, 1]; ℂ)`. -/
noncomputable def dirichletApproxLp (n : ℕ) (f : Set.Icc (0 : ℝ) 1 → ℂ) :
    Lp ℂ 2 (volume : Measure (Set.Icc (0 : ℝ) 1)) :=
  ∑ j : Fin (2 * n + 1), f (dirichletNode n j) • dirichletBasisLp n j
/-- Unfolding equation for `RKHS.dirichletApproxLp`. -/
theorem dirichletApproxLp_def (n : ℕ) (f : Set.Icc (0 : ℝ) 1 → ℂ) :
    dirichletApproxLp n f =
      ∑ j : Fin (2 * n + 1), f (dirichletNode n j) • dirichletBasisLp n j := by rfl

/-- Almost-everywhere formula `(2n + 1)⁻¹ ∑_{j = 0}^{2n} f(x^n_j) D_n(x - x^n_j)` for
`dirichletApproxLp n f`. -/
theorem coeFn_dirichletApproxLp (n : ℕ) (f : Set.Icc (0 : ℝ) 1 → ℂ) :
    (dirichletApproxLp n f : Set.Icc (0 : ℝ) 1 → ℂ) =ᶠ[ae volume]
      fun x ↦ ((2 * (n : ℝ) + 1 : ℂ)⁻¹) *
        ∑ j : Fin (2 * n + 1),
          f (dirichletNode n j) * periodicDirichletKernel n (x.1 - (dirichletNode n j).1) := by
  have hterms : ∀ᵐ x : Set.Icc (0 : ℝ) 1 ∂volume, ∀ j : Fin (2 * n + 1),
      ((f (dirichletNode n j) • dirichletBasisLp n j :
          Lp ℂ 2 (volume : Measure (Set.Icc (0 : ℝ) 1))) : Set.Icc (0 : ℝ) 1 → ℂ) x =
        ((2 * (n : ℝ) + 1 : ℂ)⁻¹) *
          (f (dirichletNode n j) * periodicDirichletKernel n (x.1 - (dirichletNode n j).1)) := by
    rw [ae_all_iff]; intro j
    filter_upwards [Lp.coeFn_smul (f (dirichletNode n j)) (dirichletBasisLp n j),
      coeFn_dirichletBasisLp n j] with x hx1 hx2
    rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]; ring
  rw [dirichletApproxLp_def]
  filter_upwards [coeFn_finset_sum_lp Finset.univ
    (fun j : Fin (2 * n + 1) ↦ f (dirichletNode n j) • dirichletBasisLp n j), hterms]
    with x hx_sum hx_terms
  rw [hx_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hx_terms j

/-- Continuous linear `(2n + 1)`-point Dirichlet sampling recovery operator `S_n` on
`PeriodicSobolev γ`. -/
noncomputable def dirichletSamplingAlg (γ : lp (fun _ : ℤ ↦ ℝ) 2) (n : ℕ) :
    PeriodicSobolev γ →L[ℂ] Lp ℂ 2 (volume : Measure (Set.Icc (0 : ℝ) 1)) :=
  samplingAlgCLM (dirichletNode n) (dirichletBasisLp n)
/-- Unfolding equation for `RKHS.dirichletSamplingAlg`. -/
theorem dirichletSamplingAlg_def (γ : lp (fun _ : ℤ ↦ ℝ) 2) (n : ℕ) :
    dirichletSamplingAlg γ n = samplingAlgCLM (dirichletNode n) (dirichletBasisLp n) := by rfl
@[simp, grind =] theorem dirichletSamplingAlg_apply (γ : lp (fun _ : ℤ ↦ ℝ) 2) (n : ℕ)
    (f : PeriodicSobolev γ) : dirichletSamplingAlg γ n f = dirichletApproxLp n f := by
  rw [dirichletSamplingAlg_def, samplingAlgCLM_apply, dirichletApproxLp_def]

/-- Equal-weight `(2n + 1)`-point quadrature rule `Q_n(f) = (2n + 1)⁻¹ ∑_{j = 0}^{2n} f(x^n_j)`
on `PeriodicSobolev γ`. -/
noncomputable def midpointQuadRule (γ : lp (fun _ : ℤ ↦ ℝ) 2) (n : ℕ) : PeriodicSobolev γ →L[ℂ] ℂ :=
  quadRuleCLM ℂ (PeriodicSobolev γ) (dirichletNode n) (fun _ ↦ ((2 * (n : ℝ) + 1 : ℂ)⁻¹))
/-- Unfolding equation for `RKHS.midpointQuadRule`. -/
theorem midpointQuadRule_def (γ : lp (fun _ : ℤ ↦ ℝ) 2) (n : ℕ) :
    midpointQuadRule γ n = quadRuleCLM ℂ (PeriodicSobolev γ) (dirichletNode n)
      (fun _ ↦ ((2 * (n : ℝ) + 1 : ℂ)⁻¹)) := by rfl
@[simp, grind =] theorem midpointQuadRule_apply (γ : lp (fun _ : ℤ ↦ ℝ) 2) (n : ℕ)
    (f : PeriodicSobolev γ) :
    midpointQuadRule γ n f =
      ((2 * (n : ℝ) + 1 : ℂ)⁻¹) * ∑ j : Fin (2 * n + 1), f (dirichletNode n j) := by
  rw [midpointQuadRule_def, quadRuleCLM_apply, Finset.mul_sum]

private lemma inner_iccFourierBasis_dirichletBasisLp (n : ℕ) (j : Fin (2 * n + 1)) (k : ℤ) :
    ⟪iccFourierBasis k, dirichletBasisLp n j⟫_ℂ =
      if k ∈ Finset.Icc (-(n : ℤ)) n then
        ((2 * (n : ℝ) + 1 : ℂ)⁻¹) * star (periodicExp k (dirichletNode n j).1) else 0 := by
  rw [dirichletBasisLp_def, inner_smul_right, inner_sum]
  have hterm (l : ℤ) :
      ⟪iccFourierBasis k, star (periodicExp l (dirichletNode n j).1) • iccFourierBasis l⟫_ℂ =
        if k = l then star (periodicExp l (dirichletNode n j).1) else 0 := by
    rw [inner_smul_right, orthonormal_iff_ite.mp iccFourierBasis.orthonormal k l]
    split_ifs <;> simp
  simp_rw [hterm]
  by_cases hk : k ∈ Finset.Icc (-(n : ℤ)) n
  · simp only [hk, ↓reduceIte]; congr 1
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hlk.symm]) (fun h ↦ (h hk).elim)]; simp
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_zero fun l hl ↦ by simp [show k ≠ l from fun h ↦ hk (h ▸ hl)], mul_zero]

/-- The equal-weight quadrature rule `midpointQuadRule γ n` coincides with uniform integration
composed with `dirichletSamplingAlg γ n`. -/
theorem midpointQuadRule_eq_comp_dirichletSamplingAlg (γ : lp (fun _ : ℤ ↦ ℝ) 2) (n : ℕ) :
    midpointQuadRule γ n = (innerSL ℂ periodicOneLp).comp (dirichletSamplingAlg γ n) := by
  ext1 f
  rw [midpointQuadRule_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    dirichletSamplingAlg_apply, dirichletApproxLp_def, periodicOneLp_def, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_right, inner_iccFourierBasis_dirichletBasisLp]
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(n : ℤ)) n := by
    rw [Finset.mem_Icc]
    exact ⟨by linarith [Int.natCast_nonneg n], Int.natCast_nonneg n⟩
  simp [h0, mul_comm]

/-! ### 2. Exact Dirichlet $L_2$-error decomposition and erratum counterexample -/

private lemma periodicExp_add_left (a b : ℤ) (x : ℝ) :
    periodicExp (a + b) x = periodicExp a x * periodicExp b x := by
  rw [periodicExp_eq_exp, periodicExp_eq_exp, periodicExp_eq_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma tsum_subtype_eq_tsum_ite {α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (p : α → Prop) [DecidablePred p] (f : α → M) :
    (∑' x : {x : α // p x}, f x.1) = ∑' x : α, if p x then f x else 0 := by
  let e : {x : α // p x} ≃ ↑{x : α | p x} :=
    Equiv.subtypeEquivRight fun x ↦ by simp only [Set.mem_ofPred_eq]
  change (∑' x : {x : α // p x}, f (e x).1) = _
  rw [e.tsum_eq (fun y : ↑{x : α | p x} ↦ f y.1), tsum_subtype {x : α | p x} f]
  exact tsum_congr fun x ↦ by simp only [Set.indicator_apply, Set.mem_ofPred_eq]

/-- Discrete root-of-unity orthogonality on the `(2n + 1)`-point equidistant grid: the normalized
sum of `periodicExp m` over `dirichletNode n` equals `1` when `2n + 1 ∣ m` and `0` otherwise. -/
theorem inv_mul_sum_periodicExp_dirichletNode (n : ℕ) (m : ℤ) :
    ((2 * (n : ℝ) + 1 : ℂ)⁻¹) *
      (∑ j : Fin (2 * n + 1), periodicExp m (dirichletNode n j).1) =
      if (2 * (n : ℤ) + 1) ∣ m then 1 else 0 := by
  set N : ℕ := 2 * n + 1
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ))
  have hterm (j : Fin N) : periodicExp m (dirichletNode n j).1 = ζ ^ j.1 := by
    rw [coe_dirichletNode, show (2 * (n : ℝ) + 1) = (N : ℝ) by dsimp [N]; push_cast; ring,
      periodicExp_eq_exp]
    dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [show (2 * (n : ℝ) + 1 : ℂ) = (N : ℂ) by dsimp [N]; push_cast; ring,
    show (∑ j : Fin N, periodicExp m (dirichletNode n j).1) = ∑ k ∈ Finset.range N, ζ ^ k by
      simp_rw [hterm]; exact Fin.sum_univ_eq_sum_range _ N]
  by_cases hdvd : (2 * (n : ℤ) + 1) ∣ m
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨q, hq⟩ := hdvd
    have hm_cast : (m : ℂ) = (N : ℂ) * (q : ℂ) := by
      rw [hq, show (2 * (n : ℤ) + 1) = (N : ℤ) by omega]; push_cast; ring
    have hζ1 : ζ = 1 := by
      dsimp [ζ]; rw [hm_cast, show 2 * Real.pi * Complex.I * ((N : ℂ) * (q : ℂ)) / (N : ℂ) =
        (q : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hN_ne]]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hζ1, hN_ne]
  · simp only [hdvd, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp h1
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hcancel : (m : ℂ) = (N : ℂ) * (q : ℂ) :=
        mul_left_cancel₀ h2pi (by linear_combination (div_eq_iff hN_ne).mp hq)
      exact hdvd ⟨q, Int.cast_injective (by rw [hcancel]; dsimp [N]; push_cast; ring)⟩
    have hζN : ζ ^ N = 1 := by
      dsimp [ζ]; rw [← Complex.exp_nat_mul, show (N : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) /
        (N : ℂ)) = (m : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hN_ne]]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [geom_sum_eq hζ_ne, hζN, sub_self, zero_div, mul_zero]

private lemma summable_norm_of_hasSum_periodicExp {f : Set.Icc (0 : ℝ) 1 → ℂ} {α : ℤ → ℂ}
    (hf : ∀ x : Set.Icc (0 : ℝ) 1, HasSum (fun m : ℤ ↦ α m * periodicExp m x.1) (f x)) :
    Summable fun m : ℤ ↦ ‖α m‖ := by
  have hsum : Summable α := (show HasSum α (f ⟨0, by norm_num⟩) by simpa using hf ⟨0, by norm_num⟩)
    |>.summable
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun m ↦ Complex.norm_le_abs_re_add_abs_im (α m))
    ((Complex.reCLM.summable hsum).abs.add (Complex.imCLM.summable hsum).abs)

/-- Every function on `[0, 1]` pointwise represented by an unconditionally convergent `1`-periodic
Fourier series belongs to `ℒ²([0, 1]; ℂ)`. -/
theorem memLp_of_hasSum_periodicExp {f : Set.Icc (0 : ℝ) 1 → ℂ} {α : ℤ → ℂ}
    (hf : ∀ x : Set.Icc (0 : ℝ) 1, HasSum (fun m : ℤ ↦ α m * periodicExp m x.1) (f x)) :
    MemLp f 2 (volume : Measure (Set.Icc (0 : ℝ) 1)) := by
  have hcont : Continuous f := by
    rw [show f = fun x : Set.Icc (0 : ℝ) 1 ↦ ∑' m : ℤ, α m * periodicExp m x.1 from
      funext fun x ↦ (hf x).tsum_eq.symm]
    exact continuous_tsum (fun m ↦ continuous_const.mul
      ((continuous_periodicExp m).comp continuous_subtype_val))
      (summable_norm_of_hasSum_periodicExp hf) (fun _ _ ↦ by simp)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  exact MemLp.of_bound hcont.aestronglyMeasurable C (ae_of_all _ fun x ↦ hC x (Set.mem_univ x))

private lemma inner_iccFourierBasis_toLp_of_hasSum {f : Set.Icc (0 : ℝ) 1 → ℂ} {α : ℤ → ℂ}
    (hf : ∀ x : Set.Icc (0 : ℝ) 1, HasSum (fun m : ℤ ↦ α m * periodicExp m x.1) (f x)) (k : ℤ) :
    ⟪iccFourierBasis k, (memLp_of_hasSum_periodicExp hf).toLp f⟫_ℂ = α k := by
  rw [inner_iccFourierBasis]
  have hcongr : (∫ x : Set.Icc (0 : ℝ) 1,
        star (periodicExp k x.1) * (memLp_of_hasSum_periodicExp hf).toLp f x) =
      ∫ x : Set.Icc (0 : ℝ) 1, ∑' m : ℤ, α m * (star (periodicExp k x.1) * periodicExp m x.1) := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_of_hasSum_periodicExp hf).coeFn_toLp] with x hx
    rw [hx, ← (hf x).tsum_eq, ← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
  have hint (m : ℤ) : Integrable
      (fun x : Set.Icc (0 : ℝ) 1 ↦ α m * (star (periodicExp k x.1) * periodicExp m x.1)) volume :=
    (continuous_const.mul ((continuous_star.comp
      ((continuous_periodicExp k).comp continuous_subtype_val)).mul
      ((continuous_periodicExp m).comp continuous_subtype_val)))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hnorm : Summable fun m : ℤ ↦ ∫ x : Set.Icc (0 : ℝ) 1,
      ‖α m * (star (periodicExp k x.1) * periodicExp m x.1)‖ := by
    simpa [norm_mul] using summable_norm_of_hasSum_periodicExp hf
  have horth (m : ℤ) :
      (∫ x : Set.Icc (0 : ℝ) 1, star (periodicExp k x.1) * periodicExp m x.1) =
        if k = m then 1 else 0 := by
    rw [← orthonormal_iff_ite.mp iccFourierBasis.orthonormal k m, inner_iccFourierBasis]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_iccFourierBasis m] with x hx using by rw [hx]
  rw [hcongr, ← integral_tsum_of_summable_integral_norm hint hnorm]
  simp_rw [integral_const_mul, horth]
  have hite (m : ℤ) : α m * (if k = m then (1 : ℂ) else 0) = if m = k then α k else 0 := by
    by_cases hkm : k = m <;> simp [hkm, eq_comm]
  simp_rw [hite, tsum_ite_eq]

private def residueClassEquiv (n : ℕ) (k : ℤ) :
    ℤ ≃ {m : ℤ // (2 * (n : ℤ) + 1) ∣ (m - k)} where
  toFun θ := ⟨k + θ * (2 * (n : ℤ) + 1), ⟨θ, by ring⟩⟩
  invFun m := (m.1 - k) / (2 * (n : ℤ) + 1)
  left_inv θ := by
    dsimp only
    rw [show k + θ * (2 * (n : ℤ) + 1) - k = θ * (2 * (n : ℤ) + 1) by ring]
    exact Int.mul_ediv_cancel θ (by omega)
  right_inv m := by ext1; dsimp only; rw [Int.ediv_mul_cancel m.2]; ring

private lemma inner_iccFourierBasis_dirichletApproxLp_of_hasSum
    {f : Set.Icc (0 : ℝ) 1 → ℂ} {α : ℤ → ℂ}
    (hf : ∀ x : Set.Icc (0 : ℝ) 1, HasSum (fun m : ℤ ↦ α m * periodicExp m x.1) (f x))
    (n : ℕ) (k : ℤ) :
    ⟪iccFourierBasis k, dirichletApproxLp n f⟫_ℂ =
      if k ∈ Finset.Icc (-(n : ℤ)) n then
        α k + ∑' θ : {θ : ℤ // θ ≠ 0}, α (k + θ.1 * (2 * (n : ℤ) + 1)) else 0 := by
  have hα_norm := summable_norm_of_hasSum_periodicExp hf
  have hα : Summable α := .of_norm hα_norm
  rw [dirichletApproxLp_def, inner_sum]
  by_cases hk : k ∈ Finset.Icc (-(n : ℤ)) n
  · simp only [hk, ↓reduceIte]
    have hsum_j : (∑ j : Fin (2 * n + 1),
          ⟪iccFourierBasis k, f (dirichletNode n j) • dirichletBasisLp n j⟫_ℂ) =
        ((2 * (n : ℝ) + 1 : ℂ)⁻¹) * ∑ j : Fin (2 * n + 1),
          f (dirichletNode n j) * star (periodicExp k (dirichletNode n j).1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_right, inner_iccFourierBasis_dirichletBasisLp]; simp [hk]; ring
    have hsum_m_j (j : Fin (2 * n + 1)) :
        Summable fun m : ℤ ↦ α m * periodicExp (m - k) (dirichletNode n j).1 :=
      .of_norm <| by simpa [norm_mul] using hα_norm
    have hexpand (j : Fin (2 * n + 1)) :
        f (dirichletNode n j) * star (periodicExp k (dirichletNode n j).1) =
          ∑' m : ℤ, α m * periodicExp (m - k) (dirichletNode n j).1 := by
      rw [← (hf (dirichletNode n j)).tsum_eq, ← tsum_mul_right]
      exact tsum_congr fun m ↦ by
        rw [mul_assoc, ← periodicExp_neg_left, ← periodicExp_add_left, sub_eq_add_neg]
    rw [hsum_j]; simp_rw [hexpand]
    rw [← Summable.tsum_finsetSum (fun j _ ↦ hsum_m_j j), ← tsum_mul_left]
    have hgrid : (∑' m : ℤ, ((2 * (n : ℝ) + 1 : ℂ)⁻¹) *
          ∑ j : Fin (2 * n + 1), α m * periodicExp (m - k) (dirichletNode n j).1) =
        ∑' m : ℤ, if (2 * (n : ℤ) + 1) ∣ (m - k) then α m else 0 :=
      tsum_congr fun m ↦ by
        rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((2 * (n : ℝ) + 1 : ℂ)⁻¹) (α m), mul_assoc,
          inv_mul_sum_periodicExp_dirichletNode]
        split_ifs <;> simp
    rw [hgrid, ← tsum_subtype_eq_tsum_ite (fun m : ℤ ↦ (2 * (n : ℤ) + 1) ∣ (m - k)) α,
      ← (residueClassEquiv n k).tsum_eq]
    dsimp [residueClassEquiv]
    let u : ℤ → ℂ := fun θ ↦ α (k + θ * (2 * (n : ℤ) + 1))
    have hu_sum : Summable u := hα.comp_injective fun θ₁ θ₂ h12 ↦
      mul_right_cancel₀ (show (2 * (n : ℤ) + 1) ≠ 0 by omega) (by linarith)
    have hsplit := hu_sum.tsum_eq_add_tsum_ite 0
    have hite_eq : (∑' θ : ℤ, if θ = 0 then (0 : ℂ) else u θ) =
        ∑' θ : ℤ, if θ ≠ 0 then u θ else 0 :=
      tsum_congr fun θ ↦ by by_cases h0 : θ = 0 <;> simp [h0]
    change (∑' θ : ℤ, u θ) = α k + ∑' θ : {θ : ℤ // θ ≠ 0}, u θ.1
    rw [hsplit, hite_eq, tsum_subtype_eq_tsum_ite (fun θ : ℤ ↦ θ ≠ 0) u]
    simp [u]
  · simp only [hk, ↓reduceIte]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [inner_smul_right, inner_iccFourierBasis_dirichletBasisLp]; simp [hk]

/-- **Dirichlet $L_2$-approximation error identity**: for any `1`-periodic Fourier series
`f(x) = ∑_{m ∈ ℤ} α_m e_m(x)` on `[0, 1]` and every `n : ℕ`, the squared `L_2` error of
`dirichletApproxLp n f` splits into `∑_{|j| > n} ‖α_j‖² + ∑_{|k| ≤ n} ‖∑_{θ ≠ 0} α_{k+θ(2n+1)}‖²`.
-/
theorem norm_sq_sub_dirichletApproxLp {f : Set.Icc (0 : ℝ) 1 → ℂ} {α : ℤ → ℂ}
    (hf : ∀ x : Set.Icc (0 : ℝ) 1, HasSum (fun m : ℤ ↦ α m * periodicExp m x.1) (f x)) (n : ℕ) :
    ‖(memLp_of_hasSum_periodicExp hf).toLp f - dirichletApproxLp n f‖ ^ 2 =
      (∑' j : {j : ℤ // n < j.natAbs}, ‖α j.1‖ ^ 2) +
        ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          ‖∑' θ : {θ : ℤ // θ ≠ 0}, α (k + θ.1 * (2 * (n : ℤ) + 1))‖ ^ 2 := by
  set g : Lp ℂ 2 (volume : Measure (Set.Icc (0 : ℝ) 1)) :=
    (memLp_of_hasSum_periodicExp hf).toLp f - dirichletApproxLp n f
  have hparseval : HasSum (fun k : ℤ ↦ ‖⟪iccFourierBasis k, g⟫_ℂ‖ ^ 2) (‖g‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
      HilbertBasis.repr_apply_apply] using lp.hasSum_norm (p := 2) (by norm_num)
        (iccFourierBasis.repr g)
  let K : Finset ℤ := Finset.Icc (-(n : ℤ)) n
  let v : ℤ → ℝ := fun k ↦ ‖⟪iccFourierBasis k, g⟫_ℂ‖ ^ 2
  let v₁ : ℤ → ℝ := fun k ↦ if n < k.natAbs then ‖α k‖ ^ 2 else 0
  let v₂ : ℤ → ℝ := fun k ↦
    if k ∈ K then ‖∑' θ : {θ : ℤ // θ ≠ 0}, α (k + θ.1 * (2 * (n : ℤ) + 1))‖ ^ 2 else 0
  have hv_split (k : ℤ) : v k = v₁ k + v₂ k := by
    dsimp [v, v₁, v₂, K]
    rw [inner_sub_right, inner_iccFourierBasis_toLp_of_hasSum hf k,
      inner_iccFourierBasis_dirichletApproxLp_of_hasSum hf n k]
    have hiff : n < k.natAbs ↔ k ∉ Finset.Icc (-(n : ℤ)) n := by rw [Finset.mem_Icc]; omega
    by_cases hk : k ∈ Finset.Icc (-(n : ℤ)) n <;> simp [hk, hiff]
  have hv₁_sum : Summable v₁ := hparseval.summable.of_nonneg_of_le
    (fun _ ↦ by dsimp [v₁]; split_ifs <;> positivity)
    fun k ↦ by
      change v₁ k ≤ v k
      rw [hv_split k]; exact le_add_of_nonneg_right (by dsimp [v₂]; split_ifs <;> positivity)
  have hv₂_sum : Summable v₂ :=
    (hasSum_sum_of_ne_finset_zero (s := K) fun k hk ↦ by simp only [v₂, hk, ↓reduceIte]).summable
  rw [← hparseval.tsum_eq,
    tsum_subtype_eq_tsum_ite (fun j : ℤ ↦ n < j.natAbs) (fun j ↦ ‖α j‖ ^ 2)]
  change (∑' k : ℤ, v k) = (∑' k : ℤ, v₁ k) + _
  rw [tsum_congr hv_split, hv₁_sum.tsum_add hv₂_sum]
  congr 1
  rw [tsum_eq_sum (s := K) fun k hk ↦ by simp only [v₂, hk, ↓reduceIte]]
  exact Finset.sum_congr rfl fun k hk ↦ by simp only [v₂, K, hk, ↓reduceIte]

/-- Specialization of `norm_sq_sub_dirichletApproxLp` to elements `f : PeriodicSobolev γ`. -/
theorem norm_sq_toLpCLM_sub_dirichletSamplingAlg {γ : lp (fun _ : ℤ ↦ ℝ) 2}
    (f : PeriodicSobolev γ) (n : ℕ) :
    ‖toLpCLM ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume f -
        dirichletSamplingAlg γ n f‖ ^ 2 =
      (∑' j : {j : ℤ // n < j.natAbs}, ‖fourierCoeffSeq f j.1‖ ^ 2) +
        ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          ‖∑' θ : {θ : ℤ // θ ≠ 0}, fourierCoeffSeq f (k + θ.1 * (2 * (n : ℤ) + 1))‖ ^ 2 := by
  have htoLp : toLpCLM ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume f =
      (memLp_of_hasSum_periodicExp (hasSum_fourierCoeffSeq f)).toLp (fun x ↦ f x) := by
    rw [Lp.ext_iff]
    filter_upwards [coeFn_toLpCLM ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume f,
      (memLp_of_hasSum_periodicExp (hasSum_fourierCoeffSeq f)).coeFn_toLp] with _ hx1 hx2
      using hx1.trans hx2.symm
  rw [htoLp, dirichletSamplingAlg_apply]
  exact norm_sq_sub_dirichletApproxLp (hasSum_fourierCoeffSeq f) n

/-- **Counterexample to the un-modulused Dirichlet error tail sum**: for `n = 1` and the
real-valued `1`-periodic trigonometric polynomial `f(x) = sin(6πx)`, one has
`dirichletApproxLp 1 f = 0` and `‖f - dirichletApproxLp 1 f‖_2^2 = 1 / 2`, whereas replacing
`‖α_j‖²` by `α_j²` in the high-frequency tail produces `-1 / 2 ≠ 1 / 2`. -/
theorem exists_counterexample_unmodulused_dirichlet_error :
    ∃ (f : Set.Icc (0 : ℝ) 1 → ℝ) (α : ℤ → ℂ)
      (hf : ∀ x : Set.Icc (0 : ℝ) 1, HasSum (fun m : ℤ ↦ α m * periodicExp m x.1) (f x : ℂ)),
      f ⟨0, by norm_num⟩ = f ⟨1, by norm_num⟩ ∧
        dirichletApproxLp 1 (fun x ↦ (f x : ℂ)) = 0 ∧
        ‖(memLp_of_hasSum_periodicExp hf).toLp (fun x ↦ (f x : ℂ)) -
            dirichletApproxLp 1 (fun x ↦ (f x : ℂ))‖ ^ 2 = 1 / 2 ∧
        (∑' j : {j : ℤ // 1 < j.natAbs}, (α j.1) ^ 2) +
            ∑ k ∈ Finset.Icc (-1 : ℤ) 1,
              (‖∑' θ : {θ : ℤ // θ ≠ 0}, α (k + θ.1 * 3)‖ ^ 2 : ℂ) = (-1 / 2 : ℂ) ∧
        (∑' j : {j : ℤ // 1 < j.natAbs}, (α j.1) ^ 2) +
            ∑ k ∈ Finset.Icc (-1 : ℤ) 1,
              (‖∑' θ : {θ : ℤ // θ ≠ 0}, α (k + θ.1 * 3)‖ ^ 2 : ℂ) ≠
          ((‖(memLp_of_hasSum_periodicExp hf).toLp (fun x ↦ (f x : ℂ)) -
              dirichletApproxLp 1 (fun x ↦ (f x : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
  let f : Set.Icc (0 : ℝ) 1 → ℝ := fun x ↦ Real.sin (6 * Real.pi * x.1)
  let α : ℤ → ℂ := fun m ↦
    if m = 3 then -Complex.I / 2 else if m = -3 then Complex.I / 2 else 0
  have hf : ∀ x : Set.Icc (0 : ℝ) 1, HasSum (fun m : ℤ ↦ α m * periodicExp m x.1) (f x : ℂ) := by
    intro x
    have hsupp : ∀ m ∉ ({3, -3} : Finset ℤ), α m * periodicExp m x.1 = 0 := fun m hm ↦ by
      simp [α, show m ≠ 3 from fun h ↦ hm (by simp [h]),
        show m ≠ -3 from fun h ↦ hm (by simp [h])]
    have hsum_eq : (∑ m ∈ ({3, -3} : Finset ℤ), α m * periodicExp m x.1) = (f x : ℂ) := by
      rw [Finset.sum_pair (by decide : (3 : ℤ) ≠ -3)]
      have hexp3 : periodicExp 3 x.1 = Complex.exp ((6 * Real.pi * x.1 : ℝ) * Complex.I) := by
        rw [periodicExp_eq_exp]; congr 1; push_cast; ring
      have hexpn3 : periodicExp (-3) x.1 =
          Complex.exp (((-(6 * Real.pi * x.1) : ℝ) : ℂ) * Complex.I) := by
        rw [periodicExp_eq_exp]; congr 1; push_cast; ring
      dsimp [α, f]
      rw [hexp3, hexpn3, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
        Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
      linear_combination (-(Complex.sin ↑(6 * Real.pi * x.1))) * Complex.I_sq
    rw [← hsum_eq]; exact hasSum_sum_of_ne_finset_zero hsupp
  have hper : f ⟨0, by norm_num⟩ = f ⟨1, by norm_num⟩ := by
    dsimp [f]
    have h6 : (6 * Real.pi * (1 : ℝ)) = (6 : ℕ) * Real.pi := by push_cast; ring
    rw [mul_zero, Real.sin_zero, h6, Real.sin_nat_mul_pi]
  have hS1 : dirichletApproxLp 1 (fun x ↦ (f x : ℂ)) = 0 := by
    rw [dirichletApproxLp_def]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have harg : 6 * Real.pi * ((j.1 : ℝ) / (2 * ((1 : ℕ) : ℝ) + 1)) =
        ((2 * j.1 : ℕ) : ℝ) * Real.pi := by push_cast; ring
    have hj0 : f (dirichletNode 1 j) = 0 := by
      dsimp [f]; rw [coe_dirichletNode, harg, Real.sin_nat_mul_pi]
    simp [hj0]
  have halias_zero (k : ℤ) (hk : k ∈ Finset.Icc (-1 : ℤ) 1) :
      (∑' θ : {θ : ℤ // θ ≠ 0}, α (k + θ.1 * 3)) = 0 := by
    rw [Finset.mem_Icc] at hk
    by_cases hk0 : k = 0
    · subst hk0
      let tPos : {θ : ℤ // θ ≠ 0} := ⟨1, by decide⟩
      let tNeg : {θ : ℤ // θ ≠ 0} := ⟨-1, by decide⟩
      have hzero : ∀ θ ∉ ({tPos, tNeg} : Finset {θ : ℤ // θ ≠ 0}), α (0 + θ.1 * 3) = 0 := by
        rintro ⟨θ, _⟩ hθ
        have h1 : θ ≠ 1 := fun h ↦ hθ (by subst h; simp [tPos])
        have hn1 : θ ≠ -1 := fun h ↦ hθ (by subst h; simp [tNeg])
        dsimp [α]; split_ifs <;> first | omega | rfl
      rw [tsum_eq_sum hzero, Finset.sum_pair (by decide : tPos ≠ tNeg)]
      dsimp [tPos, tNeg, α]; ring
    · have hzero (θ : {θ : ℤ // θ ≠ 0}) : α (k + θ.1 * 3) = 0 := by
        dsimp [α]; split_ifs <;> first | omega | rfl
      simp_rw [hzero]; exact tsum_zero
  let jPos : {j : ℤ // 1 < j.natAbs} := ⟨3, by decide⟩
  let jNeg : {j : ℤ // 1 < j.natAbs} := ⟨-3, by decide⟩
  let u : Finset {j : ℤ // 1 < j.natAbs} := {jPos, jNeg}
  have hu_ne : jPos ≠ jNeg := by decide
  have hu_out : ∀ j ∉ u, j.1 ≠ 3 ∧ j.1 ≠ -3 := by
    rintro ⟨j, _⟩ hj
    exact ⟨fun h ↦ hj (by subst h; simp [u, jPos]), fun h ↦ hj (by subst h; simp [u, jNeg])⟩
  have htail_norm : (∑' j : {j : ℤ // 1 < j.natAbs}, ‖α j.1‖ ^ 2) = 1 / 2 := by
    rw [tsum_eq_sum (s := u) fun j hj ↦ by obtain ⟨h1, h2⟩ := hu_out j hj; simp [α, h1, h2],
      Finset.sum_pair hu_ne]
    dsimp [jPos, jNeg, α]; norm_num
  have hnorm_sq :
      ‖(memLp_of_hasSum_periodicExp hf).toLp (fun x ↦ (f x : ℂ)) -
          dirichletApproxLp 1 (fun x ↦ (f x : ℂ))‖ ^ 2 = 1 / 2 := by
    rw [norm_sq_sub_dirichletApproxLp hf 1, htail_norm]
    have hsum0 : (∑ k ∈ Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ),
        ‖∑' θ : {θ : ℤ // θ ≠ 0}, α (k + θ.1 * (2 * ((1 : ℕ) : ℤ) + 1))‖ ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [show (2 * ((1 : ℕ) : ℤ) + 1) = 3 by norm_num, halias_zero k (by simpa using hk)]; simp
    rw [hsum0, add_zero]
  have hunmod :
      (∑' j : {j : ℤ // 1 < j.natAbs}, (α j.1) ^ 2) +
          ∑ k ∈ Finset.Icc (-1 : ℤ) 1,
            (‖∑' θ : {θ : ℤ // θ ≠ 0}, α (k + θ.1 * 3)‖ ^ 2 : ℂ) = (-1 / 2 : ℂ) := by
    have hsum0 : (∑ k ∈ Finset.Icc (-1 : ℤ) 1,
        (‖∑' θ : {θ : ℤ // θ ≠ 0}, α (k + θ.1 * 3)‖ ^ 2 : ℂ)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [halias_zero k hk]; simp
    rw [tsum_eq_sum (s := u) fun j hj ↦ by obtain ⟨h1, h2⟩ := hu_out j hj; simp [α, h1, h2],
      Finset.sum_pair hu_ne, hsum0, add_zero]
    dsimp [jPos, jNeg, α]
    rw [div_pow, neg_sq, div_pow, Complex.I_sq]; norm_num
  refine ⟨f, α, hf, hper, hS1, hnorm_sq, hunmod, ?_⟩
  rw [hunmod, hnorm_sq]; norm_num

/-! ### 3. Worst-case error upper bounds for $Q_n$, $S_n$, and $g_n(H_\gamma, L_2)$ -/

/-- Worst-case uniform integration error of `midpointQuadRule γ n` is bounded above by the
worst-case `L_2`-approximation error of `dirichletSamplingAlg γ n`. -/
theorem worstCaseQuadError_midpointQuadRule_le (γ : lp (fun _ : ℤ ↦ ℝ) 2) (n : ℕ) :
    worstCaseQuadError (periodicIntFunctional γ) (midpointQuadRule γ n) ≤
      worstCaseApproxError ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume
        (dirichletSamplingAlg γ n) := by
  rw [worstCaseQuadError_def, periodicIntFunctional_def, intFunctional_def,
    midpointQuadRule_eq_comp_dirichletSamplingAlg, ← ContinuousLinearMap.comp_sub]
  calc ‖(innerSL ℂ periodicOneLp).comp
        (toLpCLM ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume - dirichletSamplingAlg γ n)‖
      ≤ ‖innerSL ℂ periodicOneLp‖ *
          ‖toLpCLM ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume - dirichletSamplingAlg γ n‖ :=
        opNorm_comp_le _ _
    _ = worstCaseApproxError ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume
          (dirichletSamplingAlg γ n) := by
        rw [innerSL_apply_norm, norm_periodicOneLp, one_mul, worstCaseApproxError_def]

private lemma summable_gamma_sq_int (γ : lp (fun _ : ℤ ↦ ℝ) 2) :
    Summable fun j : ℤ ↦ (γ j) ^ 2 :=
  ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp γ)).congr
    fun _ ↦ by simp [ENNReal.toReal_ofNat]

private lemma tsum_mul_sq_le_tsum_sq_mul_tsum_sq {ι : Type*} {u v : ι → ℝ}
    (hu_nn : ∀ i, 0 ≤ u i) (hv_nn : ∀ i, 0 ≤ v i)
    (hu : Summable fun i ↦ (u i) ^ 2) (hv : Summable fun i ↦ (v i) ^ 2) :
    Summable (fun i ↦ u i * v i) ∧
      (∑' i, u i * v i) ^ 2 ≤ (∑' i, (u i) ^ 2) * (∑' i, (v i) ^ 2) := by
  have huv : Summable fun i ↦ u i * v i :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hu_nn i) (hv_nn i))
      (fun i ↦ by nlinarith [sq_nonneg (u i - v i)]) ((hu.add hv).mul_right (1 / 2))
  refine ⟨huv, le_of_tendsto (huv.hasSum.pow 2) (Eventually.of_forall fun s ↦ ?_)⟩
  exact (Finset.sum_mul_sq_le_sq_mul_sq s u v).trans
    (mul_le_mul (hu.sum_le_tsum s fun i _ ↦ sq_nonneg (u i))
      (hv.sum_le_tsum s fun i _ ↦ sq_nonneg (v i))
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)) (tsum_nonneg fun i ↦ sq_nonneg (u i)))

private lemma sum_range_blocks {g : ℕ → ℝ} (M R : ℕ) :
    (∑ r ∈ Finset.range R, ∑ j ∈ Finset.range M, g (r * M + j)) =
      ∑ k ∈ Finset.range (R * M), g k := by
  induction R with
  | zero => simp
  | succ R ih => rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]

private lemma sq_two_mul_max_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (2 * max a (Real.sqrt b)) ^ 2 = 4 * max (a ^ 2) b := by
  rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]; congr 1
  rcases le_total a (Real.sqrt b) with hle | hle
  · have hsq : a ^ 2 ≤ b := (pow_le_pow_left₀ ha hle 2).trans_eq (Real.sq_sqrt hb)
    rw [max_eq_right hle, max_eq_right hsq, Real.sq_sqrt hb]
  · have hsq : b ≤ a ^ 2 :=
      (Real.sq_sqrt hb).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg b) hle 2)
    rw [max_eq_left hle, max_eq_left hsq]

private lemma aliasing_gamma_sq_le {γ : lp (fun _ : ℤ ↦ ℝ) 2}
    (h_symm : ∀ k : ℤ, γ (-k) = γ k) (h_anti : Antitone (fun k : ℕ ↦ γ k))
    {n : ℕ} (hn : 1 ≤ n) {k : ℤ} (hk : k ∈ Finset.Icc (-(n : ℤ)) n) :
    (∑' φ : {φ : ℤ // φ ≠ 0}, (γ (k + φ.1 * (2 * (n : ℤ) + 1))) ^ 2) ≤
      (γ (n + 1 : ℤ)) ^ 2 + (1 / (n : ℝ)) * ∑' j : ℕ, (γ (n + 1 + j : ℤ)) ^ 2 := by
  have hnn : ∀ z : ℤ, 0 ≤ γ z := nonneg_of_symm_antitone h_symm h_anti
  have hsq_anti {a b : ℕ} (hab : a ≤ b) : (γ (b : ℤ)) ^ 2 ≤ (γ (a : ℤ)) ^ 2 :=
    pow_le_pow_left₀ (hnn _) (h_anti hab) 2
  have hγ_sq := summable_gamma_sq_int γ
  have htail_sum : Summable fun j : ℕ ↦ (γ (n + 1 + j : ℤ)) ^ 2 :=
    hγ_sq.comp_injective fun _ _ hij ↦ by omega
  have hnonneg_case {m : ℤ} (hm0 : 0 ≤ m) (hmn : m ≤ n) :
      (∑' φ : {φ : ℤ // φ ≠ 0}, (γ (m + φ.1 * (2 * (n : ℤ) + 1))) ^ 2) ≤
        (γ (n + 1 : ℤ)) ^ 2 + (1 / (n : ℝ)) * ∑' j : ℕ, (γ (n + 1 + j : ℤ)) ^ 2 := by
    let F : ℤ → ℝ := fun φ ↦ if φ ≠ 0 then (γ (m + φ * (2 * (n : ℤ) + 1))) ^ 2 else 0
    have hF_sum : Summable F := by
      have hcomp : Summable fun φ : ℤ ↦ (γ (m + φ * (2 * (n : ℤ) + 1))) ^ 2 :=
        hγ_sq.comp_injective fun φ₁ φ₂ h12 ↦
          mul_right_cancel₀ (show (2 * (n : ℤ) + 1) ≠ 0 by omega) (by linarith)
      exact (hcomp.indicator {φ : ℤ | φ ≠ 0}).congr fun φ ↦ by
        simp only [F, Set.indicator_apply, Set.mem_ofPred_eq]
    have hpos_sum : Summable fun r : ℕ ↦ F (r + 1) := hF_sum.comp_injective fun _ _ h ↦ by omega
    have hneg_sum : Summable fun r : ℕ ↦ F (-(r + 1)) := hF_sum.comp_injective fun _ _ h ↦ by omega
    rw [tsum_subtype_eq_tsum_ite (fun φ : ℤ ↦ φ ≠ 0)
      (fun φ ↦ (γ (m + φ * (2 * (n : ℤ) + 1))) ^ 2)]
    change (∑' φ : ℤ, F φ) ≤ _
    rw [tsum_of_add_one_of_neg_add_one hpos_sum hneg_sum, show F 0 = 0 by simp [F], add_zero,
      hneg_sum.tsum_eq_zero_add]
    have hm_cast : ((m.toNat : ℤ)) = m := Int.toNat_of_nonneg hm0
    have hneg0 : F (-(0 + 1)) ≤ (γ (n + 1 : ℤ)) ^ 2 := by
      simp only [F, ne_eq, show -(0 + 1 : ℤ) ≠ 0 by omega, not_false_eq_true, ↓reduceIte]
      have heq : m + -(0 + 1 : ℤ) * (2 * (n : ℤ) + 1) = -(((2 * n + 1 - m.toNat : ℕ) : ℤ)) := by
        omega
      rw [heq, h_symm, show (n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl]
      exact hsq_anti (by omega)
    have hpos_le (r : ℕ) : F (r + 1) ≤ (γ (((r + 1) * (2 * n + 1) : ℕ) : ℤ)) ^ 2 := by
      simp only [F, ne_eq, show (r + 1 : ℤ) ≠ 0 by omega, not_false_eq_true, ↓reduceIte]
      have heq : m + (r + 1 : ℤ) * (2 * (n : ℤ) + 1) =
          ((m.toNat + (r + 1) * (2 * n + 1) : ℕ) : ℤ) := by
        push_cast; linarith
      rw [heq]; exact hsq_anti (Nat.le_add_left _ _)
    have hneg_succ_le (r : ℕ) :
        F (-((r + 1 : ℕ) + 1)) ≤ (γ (((r + 1) * (2 * n + 1) + n + 1 : ℕ) : ℤ)) ^ 2 := by
      simp only [F, ne_eq, show -((r + 1 : ℕ) + 1 : ℤ) ≠ 0 by omega, not_false_eq_true, ↓reduceIte]
      have hm_le : m.toNat ≤ 2 * n + 1 := by omega
      have h_sub_ge : n + 1 ≤ 2 * n + 1 - m.toNat := by omega
      have heq : m + (-((r + 1 : ℕ) + 1 : ℤ)) * (2 * (n : ℤ) + 1) =
          -((((r + 1) * (2 * n + 1) + (2 * n + 1 - m.toNat) : ℕ) : ℤ)) := by
        push_cast [Nat.cast_sub hm_le]; linarith
      rw [heq, h_symm]
      exact hsq_anti (Nat.add_le_add_left h_sub_ge _)
    let w : ℕ → ℝ := fun r ↦ (γ (((r + 1) * (2 * n + 1) : ℕ) : ℤ)) ^ 2 +
      (γ (((r + 1) * (2 * n + 1) + n + 1 : ℕ) : ℤ)) ^ 2
    have hsub_block (a₀ M : ℕ) (hM : n + 1 + a₀ + n ≤ M + 1) :
        (n : ℝ) * (γ (M : ℤ)) ^ 2 ≤
          ∑ i ∈ Finset.range n, (γ (n + 1 + (a₀ + i) : ℤ)) ^ 2 := by
      calc (n : ℝ) * (γ (M : ℤ)) ^ 2 = ∑ _i ∈ Finset.range n, (γ (M : ℤ)) ^ 2 := by simp
        _ ≤ ∑ i ∈ Finset.range n, (γ (n + 1 + (a₀ + i) : ℤ)) ^ 2 := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [Finset.mem_range] at hi
            rw [show (n + 1 + (a₀ + i) : ℤ) = ((n + 1 + (a₀ + i) : ℕ) : ℤ) by push_cast; ring]
            exact hsq_anti (by omega)
    have hw_block (r : ℕ) : (n : ℝ) * w r ≤
        ∑ j ∈ Finset.range (2 * n + 1), (γ (n + 1 + (r * (2 * n + 1) + j) : ℤ)) ^ 2 := by
      have hb1 : (n : ℝ) * (γ (((r + 1) * (2 * n + 1) : ℕ) : ℤ)) ^ 2 ≤
          ∑ i ∈ Finset.range n, (γ (n + 1 + (r * (2 * n + 1) + i) : ℤ)) ^ 2 := by
        refine (hsub_block (r * (2 * n + 1)) ((r + 1) * (2 * n + 1)) (by nlinarith)).trans_eq ?_
        exact Finset.sum_congr rfl fun i _ ↦ by push_cast; rfl
      have hb2 : (n : ℝ) * (γ (((r + 1) * (2 * n + 1) + n + 1 : ℕ) : ℤ)) ^ 2 ≤
          ∑ i ∈ Finset.range n, (γ (n + 1 + (r * (2 * n + 1) + (n + i)) : ℤ)) ^ 2 := by
        refine (hsub_block (r * (2 * n + 1) + n) ((r + 1) * (2 * n + 1) + n + 1)
          (by nlinarith)).trans_eq ?_
        exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring_nf
      have h2n := Finset.sum_range_add
        (fun j : ℕ ↦ (γ (n + 1 + (r * (2 * n + 1) + j) : ℤ)) ^ 2) n n
      have h2n_le := Finset.sum_le_sum_of_subset_of_nonneg
        (s := Finset.range (n + n)) (t := Finset.range (2 * n + 1))
        (f := fun j : ℕ ↦ (γ (n + 1 + (r * (2 * n + 1) + j) : ℤ)) ^ 2)
        (Finset.range_mono (by omega)) (fun _ _ _ ↦ sq_nonneg _)
      dsimp [w]; push_cast at hb1 hb2 h2n h2n_le ⊢; linarith
    have hw_sum_range (R : ℕ) :
        ∑ r ∈ Finset.range R, w r ≤ (1 / (n : ℝ)) * ∑' j : ℕ, (γ (n + 1 + j : ℤ)) ^ 2 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hmul : (n : ℝ) * (∑ r ∈ Finset.range R, w r) ≤ ∑' j : ℕ, (γ (n + 1 + j : ℤ)) ^ 2 := by
        rw [Finset.mul_sum]
        exact (Finset.sum_le_sum fun r _ ↦ hw_block r).trans
          ((sum_range_blocks (2 * n + 1) R).trans_le
            (htail_sum.sum_le_tsum _ fun _ _ ↦ sq_nonneg _))
      calc ∑ r ∈ Finset.range R, w r
          = (1 / (n : ℝ)) * ((n : ℝ) * ∑ r ∈ Finset.range R, w r) := by field_simp [hn_pos.ne']
        _ ≤ (1 / (n : ℝ)) * ∑' j : ℕ, (γ (n + 1 + j : ℤ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
    have hw_summable : Summable w :=
      summable_of_sum_range_le (fun _ ↦ by dsimp [w]; positivity) hw_sum_range
    have hw_tsum : ∑' r : ℕ, w r ≤ (1 / (n : ℝ)) * ∑' j : ℕ, (γ (n + 1 + j : ℤ)) ^ 2 :=
      le_of_tendsto hw_summable.hasSum.tendsto_sum_nat (Eventually.of_forall hw_sum_range)
    have hw1_sum : Summable fun r : ℕ ↦ (γ (((r + 1) * (2 * n + 1) : ℕ) : ℤ)) ^ 2 :=
      hw_summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun _ ↦ le_add_of_nonneg_right (sq_nonneg _)
    have hw2_sum : Summable fun r : ℕ ↦ (γ (((r + 1) * (2 * n + 1) + n + 1 : ℕ) : ℤ)) ^ 2 :=
      hw_summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun _ ↦ le_add_of_nonneg_left (sq_nonneg _)
    have hsplit_w : ∑' r : ℕ, w r =
        (∑' r : ℕ, (γ (((r + 1) * (2 * n + 1) : ℕ) : ℤ)) ^ 2) +
          ∑' r : ℕ, (γ (((r + 1) * (2 * n + 1) + n + 1 : ℕ) : ℤ)) ^ 2 :=
      hw1_sum.tsum_add hw2_sum
    have hle1 : (∑' r : ℕ, F (r + 1)) ≤ ∑' r : ℕ, (γ (((r + 1) * (2 * n + 1) : ℕ) : ℤ)) ^ 2 :=
      hpos_sum.tsum_le_tsum hpos_le hw1_sum
    have hle2 : (∑' r : ℕ, F (-((r + 1 : ℕ) + 1 : ℤ))) ≤
        ∑' r : ℕ, (γ (((r + 1) * (2 * n + 1) + n + 1 : ℕ) : ℤ)) ^ 2 :=
      ((summable_nat_add_iff 1).mpr hneg_sum).tsum_le_tsum hneg_succ_le hw2_sum
    have hle2' : (∑' b : ℕ, F (-(↑(b + 1) + 1))) ≤
        ∑' r : ℕ, (γ (((r + 1) * (2 * n + 1) + n + 1 : ℕ) : ℤ)) ^ 2 := by
      simpa only [Nat.cast_add, Nat.cast_one] using hle2
    have hneg0' : F (-(↑(0 : ℕ) + 1)) ≤ (γ (n + 1 : ℤ)) ^ 2 := by
      simpa only [Nat.cast_zero] using hneg0
    have hpos_le_nat : (∑' r : ℕ, (γ (((r + 1) * (2 * n + 1) : ℕ) : ℤ)) ^ 2) +
        ∑' r : ℕ, (γ (((r + 1) * (2 * n + 1) + n + 1 : ℕ) : ℤ)) ^ 2 ≤
          (1 / (n : ℝ)) * ∑' j : ℕ, (γ (n + 1 + j : ℤ)) ^ 2 :=
      hsplit_w.symm.trans_le hw_tsum
    change (∑' r : ℕ, F (↑r + 1)) + (F (-(↑(0 : ℕ) + 1)) +
        ∑' b : ℕ, F (-(↑(b + 1) + 1))) ≤ _
    calc (∑' r : ℕ, F (↑r + 1)) + (F (-(↑(0 : ℕ) + 1)) + ∑' b : ℕ, F (-(↑(b + 1) + 1)))
        ≤ (∑' r : ℕ, (γ (((r + 1) * (2 * n + 1) : ℕ) : ℤ)) ^ 2) +
            ((γ (n + 1 : ℤ)) ^ 2 +
              ∑' r : ℕ, (γ (((r + 1) * (2 * n + 1) + n + 1 : ℕ) : ℤ)) ^ 2) :=
          add_le_add hle1 (add_le_add hneg0' hle2')
      _ = (γ (n + 1 : ℤ)) ^ 2 +
            ((∑' r : ℕ, (γ (((r + 1) * (2 * n + 1) : ℕ) : ℤ)) ^ 2) +
              ∑' r : ℕ, (γ (((r + 1) * (2 * n + 1) + n + 1 : ℕ) : ℤ)) ^ 2) := by ring
      _ ≤ (γ (n + 1 : ℤ)) ^ 2 + (1 / (n : ℝ)) * ∑' j : ℕ, (γ (n + 1 + j : ℤ)) ^ 2 :=
          add_le_add_right hpos_le_nat _
  rw [Finset.mem_Icc] at hk
  rcases le_or_gt 0 k with hk0 | hk0
  · exact hnonneg_case hk0 hk.2
  · let negEquiv : {φ : ℤ // φ ≠ 0} ≃ {φ : ℤ // φ ≠ 0} :=
      { toFun := fun φ ↦ ⟨-φ.1, neg_ne_zero.mpr φ.2⟩
        invFun := fun φ ↦ ⟨-φ.1, neg_ne_zero.mpr φ.2⟩
        left_inv := fun φ ↦ Subtype.ext (neg_neg φ.1)
        right_inv := fun φ ↦ Subtype.ext (neg_neg φ.1) }
    rw [← negEquiv.tsum_eq, show (∑' φ : {φ : ℤ // φ ≠ 0},
        (γ (k + (negEquiv φ).1 * (2 * (n : ℤ) + 1))) ^ 2) =
      ∑' φ : {φ : ℤ // φ ≠ 0}, (γ (-k + φ.1 * (2 * (n : ℤ) + 1))) ^ 2 from tsum_congr fun φ ↦ by
        dsimp [negEquiv]
        rw [show k + (-φ.1) * (2 * (n : ℤ) + 1) = -(-k + φ.1 * (2 * (n : ℤ) + 1)) by ring, h_symm]]
    exact hnonneg_case (by omega) (by omega)

/-- **Worst-case error upper bounds for midpoint quadrature and Dirichlet sampling**: for any
symmetric `γ ∈ ℓ_2(ℤ)` that is antitone on `ℕ` and any `n ≥ 1`,
`e(Q_n, H_γ, INT) ≤ e(S_n, H_γ, L_2) ≤ 2 max(γ_{n+1}, ((1 / n) ∑_{k > n} γ_k^2)^{1/2})`. -/
theorem worstCaseError_dirichlet_le {γ : lp (fun _ : ℤ ↦ ℝ) 2}
    (h_symm : ∀ k : ℤ, γ (-k) = γ k) (h_anti : Antitone (fun k : ℕ ↦ γ k)) {n : ℕ} (hn : 1 ≤ n) :
    worstCaseQuadError (periodicIntFunctional γ) (midpointQuadRule γ n) ≤
        worstCaseApproxError ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume
          (dirichletSamplingAlg γ n) ∧
      worstCaseApproxError ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume
          (dirichletSamplingAlg γ n) ≤
        2 * max (γ (n + 1 : ℤ))
          (Real.sqrt ((1 / (n : ℝ)) * ∑' k : ℕ, (γ (n + 1 + k : ℤ)) ^ 2)) := by
  refine ⟨worstCaseQuadError_midpointQuadRule_le γ n, ?_⟩
  have hnn : ∀ z : ℤ, 0 ≤ γ z := nonneg_of_symm_antitone h_symm h_anti
  have hnatAbs (z : ℤ) : γ z = γ (z.natAbs : ℤ) := by
    rcases Int.natAbs_eq z with hz | hz
    · conv_lhs => rw [hz]
    · conv_lhs => rw [hz, h_symm]
  set T : ℝ := (1 / (n : ℝ)) * ∑' k : ℕ, (γ (n + 1 + k : ℤ)) ^ 2
  have hT_nn : 0 ≤ T := mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ sq_nonneg _)
  set R : ℝ := 2 * max (γ (n + 1 : ℤ)) (Real.sqrt T)
  have hR_nn : 0 ≤ R := mul_nonneg zero_le_two (le_max_of_le_left (hnn _))
  rw [worstCaseApproxError_eq_sSup]
  refine csSup_le ⟨0, ⟨0, by simp, by simp [dirichletApproxLp_def]⟩⟩ ?_
  rintro _ ⟨f, hf_norm, rfl⟩
  rw [← sq_le_sq₀ (norm_nonneg _) hR_nn, norm_sq_toLpCLM_sub_dirichletSamplingAlg]
  let c : ℤ → ℂ := fun j ↦ if hj : γ j ≠ 0 then f.coord ⟨j, hj⟩ else 0
  have hcoeff (j : ℤ) : fourierCoeffSeq f j = c j * (γ j : ℂ) := by
    by_cases hj : γ j ≠ 0 <;> simp [c, fourierCoeffSeq_def, hj]
  have hc_eq_div (j : ℤ) : ‖c j‖ ^ 2 = ‖fourierCoeffSeq f j‖ ^ 2 / (γ j) ^ 2 := by
    by_cases hj : γ j = 0
    · simp [c, hj, fourierCoeffSeq_eq_zero_of_eq_zero f hj]
    · rw [hcoeff j, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact (mul_div_cancel_right₀ _ (pow_ne_zero 2 hj)).symm
  have hc_sum : Summable fun j : ℤ ↦ ‖c j‖ ^ 2 := by
    have hsupp : Function.support (fun j : ℤ ↦ ‖fourierCoeffSeq f j‖ ^ 2 / (γ j) ^ 2) ⊆
        {j : ℤ | γ j ≠ 0} := fun j hj h0 ↦
      hj (by simp [fourierCoeffSeq_eq_zero_of_eq_zero f h0])
    exact (((hasSum_subtype_iff_of_support_subset hsupp).mp
      (summable_norm_sq_div_gamma_sq f).hasSum).summable).congr fun j ↦ (hc_eq_div j).symm
  have hc_tsum_le : (∑' j : ℤ, ‖c j‖ ^ 2) ≤ 1 := by
    simp_rw [hc_eq_div, ← norm_sq_periodicSobolev_eq_tsum_int]
    exact pow_le_one₀ (norm_nonneg f) hf_norm
  have htail_le :
      (∑' j : {j : ℤ // n < j.natAbs}, ‖fourierCoeffSeq f j.1‖ ^ 2) ≤ (γ (n + 1 : ℤ)) ^ 2 := by
    have hsub_sum : Summable fun j : {j : ℤ // n < j.natAbs} ↦ ‖c j.1‖ ^ 2 := hc_sum.subtype _
    have hterm (j : {j : ℤ // n < j.natAbs}) :
        ‖fourierCoeffSeq f j.1‖ ^ 2 ≤ ‖c j.1‖ ^ 2 * (γ (n + 1 : ℤ)) ^ 2 := by
      rw [hcoeff j.1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [hnatAbs j.1]
      exact pow_le_pow_left₀ (hnn _) (by simpa using h_anti j.2) 2
    have htail_summable :=
      (hsub_sum.mul_right ((γ (n + 1 : ℤ)) ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm
    have hsub_le_one : (∑' j : {j : ℤ // n < j.natAbs}, ‖c j.1‖ ^ 2) ≤ 1 := by
      rw [tsum_subtype_eq_tsum_ite (fun j : ℤ ↦ n < j.natAbs) (fun j ↦ ‖c j‖ ^ 2)]
      have hite_sum : Summable fun j : ℤ ↦ if n < j.natAbs then ‖c j‖ ^ 2 else 0 :=
        hc_sum.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          fun j ↦ by split_ifs <;> first | exact le_rfl | exact sq_nonneg _
      exact (hite_sum.tsum_le_tsum
        (fun j ↦ by split_ifs <;> first | exact le_rfl | exact sq_nonneg _) hc_sum).trans hc_tsum_le
    exact (htail_summable.tsum_le_tsum hterm (hsub_sum.mul_right _)).trans
      (tsum_mul_right.trans_le ((mul_le_mul_of_nonneg_right hsub_le_one (sq_nonneg _)).trans_eq
        (one_mul _)))
  set B : ℝ := (γ (n + 1 : ℤ)) ^ 2 + T
  have hB_nn : 0 ≤ B := add_nonneg (sq_nonneg _) hT_nn
  have hc_k_sum (k : ℤ) :
      Summable fun θ : {θ : ℤ // θ ≠ 0} ↦ ‖c (k + θ.1 * (2 * (n : ℤ) + 1))‖ ^ 2 :=
    hc_sum.comp_injective fun ⟨_, _⟩ ⟨_, _⟩ h12 ↦ Subtype.ext <|
      mul_right_cancel₀ (show (2 * (n : ℤ) + 1) ≠ 0 by omega) (by linarith)
  have halias_k_le (k : ℤ) (hk : k ∈ Finset.Icc (-(n : ℤ)) n) :
      ‖∑' θ : {θ : ℤ // θ ≠ 0}, fourierCoeffSeq f (k + θ.1 * (2 * (n : ℤ) + 1))‖ ^ 2 ≤
        (∑' θ : {θ : ℤ // θ ≠ 0}, ‖c (k + θ.1 * (2 * (n : ℤ) + 1))‖ ^ 2) * B := by
    have hγ_k_sum :
        Summable fun φ : {φ : ℤ // φ ≠ 0} ↦ (γ (k + φ.1 * (2 * (n : ℤ) + 1))) ^ 2 :=
      (summable_gamma_sq_int γ).comp_injective fun ⟨_, _⟩ ⟨_, _⟩ h12 ↦ Subtype.ext <|
        mul_right_cancel₀ (show (2 * (n : ℤ) + 1) ≠ 0 by omega) (by linarith)
    obtain ⟨hcs_sum, hcs_le⟩ := tsum_mul_sq_le_tsum_sq_mul_tsum_sq
      (u := fun θ : {θ : ℤ // θ ≠ 0} ↦ ‖c (k + θ.1 * (2 * (n : ℤ) + 1))‖)
      (v := fun θ : {θ : ℤ // θ ≠ 0} ↦ γ (k + θ.1 * (2 * (n : ℤ) + 1)))
      (fun _ ↦ norm_nonneg _) (fun _ ↦ hnn _) (hc_k_sum k) hγ_k_sum
    have hnorm_term (θ : {θ : ℤ // θ ≠ 0}) :
        ‖fourierCoeffSeq f (k + θ.1 * (2 * (n : ℤ) + 1))‖ =
          ‖c (k + θ.1 * (2 * (n : ℤ) + 1))‖ * γ (k + θ.1 * (2 * (n : ℤ) + 1)) := by
      rw [hcoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnn _)]
    have hnorm_tsum := (norm_tsum_le_tsum_norm (hcs_sum.congr fun θ ↦ (hnorm_term θ).symm)).trans_eq
      (tsum_congr hnorm_term)
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_tsum 2).trans
      (hcs_le.trans (mul_le_mul_of_nonneg_left
        (aliasing_gamma_sq_le h_symm h_anti hn hk) (tsum_nonneg fun _ ↦ sq_nonneg _)))
  have hc_grid_sum_le :
      (∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        ∑' θ : {θ : ℤ // θ ≠ 0}, ‖c (k + θ.1 * (2 * (n : ℤ) + 1))‖ ^ 2) ≤ 1 := by
    let K := Finset.Icc (-(n : ℤ)) n
    rw [← Summable.tsum_finsetSum (fun k _ ↦ hc_k_sum k)]
    refine (tsum_le_of_sum_le' (by positivity) fun s ↦ ?_).trans hc_tsum_le
    rw [← Finset.sum_product']
    let idx : {θ : ℤ // θ ≠ 0} × ℤ → ℤ := fun p ↦ p.2 + p.1.1 * (2 * (n : ℤ) + 1)
    have hinj : Set.InjOn idx (s ×ˢ K : Finset ({θ : ℤ // θ ≠ 0} × ℤ)) := by
      rintro ⟨⟨θ₁, _⟩, k₁⟩ hp₁ ⟨⟨θ₂, _⟩, k₂⟩ hp₂ h12
      simp only [Finset.mem_coe, Finset.mem_product, K, Finset.mem_Icc] at hp₁ hp₂
      dsimp [idx] at h12
      have hθ : θ₁ = θ₂ := by
        by_contra hne
        have hdiff : (2 * (n : ℤ) + 1) ≤ |(θ₁ - θ₂) * (2 * (n : ℤ) + 1)| := by
          rw [abs_mul, abs_of_pos (show (0 : ℤ) < 2 * n + 1 by omega)]
          nlinarith [Int.one_le_abs (sub_ne_zero.mpr hne)]
        have hkdiff : |(θ₁ - θ₂) * (2 * (n : ℤ) + 1)| ≤ 2 * (n : ℤ) := by
          rw [show (θ₁ - θ₂) * (2 * (n : ℤ) + 1) = k₂ - k₁ by linarith, abs_le]; omega
        omega
      subst hθ; ext <;> linarith
    exact ((Finset.sum_image (f := fun j ↦ ‖c j‖ ^ 2) hinj).symm).trans_le
      (hc_sum.sum_le_tsum _ fun _ _ ↦ sq_nonneg _)
  have halias_le :
      (∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        ‖∑' θ : {θ : ℤ // θ ≠ 0}, fourierCoeffSeq f (k + θ.1 * (2 * (n : ℤ) + 1))‖ ^ 2) ≤ B :=
    (Finset.sum_le_sum halias_k_le).trans ((Finset.sum_mul _ _ B).symm.trans_le
      ((mul_le_mul_of_nonneg_right hc_grid_sum_le hB_nn).trans_eq (one_mul B)))
  rw [show R ^ 2 = 4 * max ((γ (n + 1 : ℤ)) ^ 2) T from sq_two_mul_max_sqrt (hnn _) hT_nn]
  have hmax1 : (γ (n + 1 : ℤ)) ^ 2 ≤ max ((γ (n + 1 : ℤ)) ^ 2) T := le_max_left _ _
  have hmax2 : T ≤ max ((γ (n + 1 : ℤ)) ^ 2) T := le_max_right _ _
  dsimp [B] at halias_le; linarith

/-- Squared sampling-number upper bound on `PeriodicSobolev γ`: for symmetric `γ ∈ ℓ_2(ℤ)`
antitone on `ℕ`, `n ≥ 3`, and `m = (n - 1) / 2`,
`(periodicSamplingNumber γ n)^2 ≤ 4 max(γ_{m+1}^2, (1 / m) ∑_{k > m} γ_k^2)`. -/
theorem sq_periodicSamplingNumber_le_of_symm_antitone {γ : lp (fun _ : ℤ ↦ ℝ) 2}
    (h_symm : ∀ k : ℤ, γ (-k) = γ k) (h_anti : Antitone (fun k : ℕ ↦ γ k)) {n : ℕ} (hn : 3 ≤ n) :
    (periodicSamplingNumber γ n) ^ 2 ≤
      4 * max ((γ (((n - 1) / 2 : ℕ) + 1 : ℤ)) ^ 2)
        ((1 / (((n - 1) / 2 : ℕ) : ℝ)) *
          ∑' k : ℕ, (γ (((n - 1) / 2 : ℕ) + 1 + k : ℤ)) ^ 2) := by
  set m : ℕ := (n - 1) / 2
  have hnn : ∀ z : ℤ, 0 ≤ γ z := nonneg_of_symm_antitone h_symm h_anti
  set T : ℝ := (1 / (m : ℝ)) * ∑' k : ℕ, (γ ((m : ℤ) + 1 + k)) ^ 2
  have hT_nn : 0 ≤ T := mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ sq_nonneg _)
  have hg_le : periodicSamplingNumber γ n ≤ 2 * max (γ ((m : ℤ) + 1)) (Real.sqrt T) := by
    calc periodicSamplingNumber γ n
        ≤ periodicSamplingNumber γ (2 * m + 1) := antitone_periodicSamplingNumber γ (by omega)
      _ ≤ worstCaseApproxError ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume
            (dirichletSamplingAlg γ m) := by
          rw [periodicSamplingNumber_def, dirichletSamplingAlg_def]
          exact samplingNumber_le_worstCaseApproxError (dirichletNode m) (dirichletBasisLp m)
      _ ≤ 2 * max (γ ((m : ℤ) + 1)) (Real.sqrt T) :=
          (worstCaseError_dirichlet_le h_symm h_anti (show 1 ≤ m by omega)).2
  exact (pow_le_pow_left₀ (periodicSamplingNumber_nonneg γ n) hg_le 2).trans_eq
    (sq_two_mul_max_sqrt (hnn _) hT_nn)

/-! ### 4. Logarithmic Sobolev weights and tail asymptotics -/

private lemma rpow_le_rpow_of_nonpos {x y p : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hp : p ≤ 0) :
    y ^ p ≤ x ^ p := by
  rw [← neg_neg p, Real.rpow_neg (hx.trans_le hxy).le, Real.rpow_neg hx.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx (-p))
    (Real.rpow_le_rpow hx.le hxy (neg_nonneg.mpr hp))

private lemma antitoneOn_inv_mul_log_rpow {β : ℝ} (hβ : 1 / 2 < β) :
    AntitoneOn (fun x : ℝ ↦ x⁻¹ * (Real.log x) ^ (-2 * β)) (Set.Ici 2) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  have hx_pos : 0 < x := by linarith
  exact mul_le_mul (inv_anti₀ hx_pos hxy)
    (rpow_le_rpow_of_nonpos (Real.log_pos (by linarith))
      (Real.log_le_log hx_pos hxy) (by linarith))
    (Real.rpow_nonneg (Real.log_pos (by linarith)).le _) (by positivity)

private lemma integrableOn_and_integral_inv_mul_log_rpow {β : ℝ} (hβ : 1 / 2 < β)
    {a : ℝ} (ha : 1 < a) :
    IntegrableOn (fun x : ℝ ↦ x⁻¹ * (Real.log x) ^ (-2 * β)) (Set.Ioi a) ∧
      (∫ x in Set.Ioi a, x⁻¹ * (Real.log x) ^ (-2 * β)) =
        (1 / (2 * β - 1)) * (Real.log a) ^ (1 - 2 * β) := by
  let F : ℝ → ℝ := fun x ↦ -(1 / (2 * β - 1)) * (Real.log x) ^ (1 - 2 * β)
  let f' : ℝ → ℝ := fun x ↦ x⁻¹ * (Real.log x) ^ (-2 * β)
  have h2β : 0 < 2 * β - 1 := by linarith
  have hderiv : ∀ x ∈ Set.Ici a, HasDerivAt F (f' x) x := fun x hx ↦ by
    have hx1 : 1 < x := ha.trans_le (Set.mem_Ici.mp hx)
    have hd := ((Real.hasDerivAt_rpow_const (p := 1 - 2 * β)
      (Or.inl (Real.log_pos hx1).ne')).comp x
      (Real.hasDerivAt_log (by linarith))).const_mul (-(1 / (2 * β - 1)))
    refine hd.congr_deriv ?_
    rw [show (1 - 2 * β) - 1 = -2 * β by ring]; dsimp [f']; field_simp [h2β.ne']; ring
  have hf'_nn : ∀ x ∈ Set.Ioi a, 0 ≤ f' x := fun x hx ↦ by
    have hx1 : 1 < x := ha.trans (Set.mem_Ioi.mp hx)
    exact mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.rpow_nonneg (Real.log_pos hx1).le _)
  have htend : Tendsto F atTop (𝓝 0) := by
    have hrpow : Tendsto (fun u : ℝ ↦ u ^ (1 - 2 * β)) atTop (𝓝 0) := by
      rw [show (1 - 2 * β) = -(2 * β - 1) by ring]; exact tendsto_rpow_neg_atTop h2β
    simpa [F, mul_zero] using (hrpow.comp Real.tendsto_log_atTop).const_mul (-(1 / (2 * β - 1)))
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hf'_nn htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hf'_nn htend]; dsimp [F]; ring

private lemma summable_inv_mul_log_rpow_nat {β : ℝ} (hβ : 1 / 2 < β) :
    Summable fun k : ℕ ↦ (k : ℝ)⁻¹ * (Real.log k) ^ (-2 * β) := by
  let g : ℝ → ℝ := fun x ↦ x⁻¹ * (Real.log x) ^ (-2 * β)
  have hg_int : IntegrableOn g (Set.Ioi ((2 : ℕ) : ℝ)) := by
    rw [Nat.cast_ofNat]; exact (integrableOn_and_integral_inv_mul_log_rpow hβ one_lt_two).1
  have hg_anti : AntitoneOn g (Set.Ici ((2 : ℕ) : ℝ)) := by
    rw [Nat.cast_ofNat]; exact antitoneOn_inv_mul_log_rpow hβ
  have hg_nn : ∀ t ∈ Set.Ioi ((2 : ℕ) : ℝ), 0 ≤ g t := fun t ht ↦ by
    rw [Set.mem_Ioi, Nat.cast_ofNat] at ht
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (Real.log_pos (by linarith)).le _)
  exact hg_anti.summable_of_integrableOn_Ioi hg_int hg_nn

private lemma sq_rpow_neg_half_mul_log_rpow {x β : ℝ} (hx : 1 < x) :
    (x ^ (-(1 / 2 : ℝ)) * (Real.log x) ^ (-β)) ^ 2 = x⁻¹ * (Real.log x) ^ (-2 * β) := by
  rw [mul_pow, ← Real.rpow_natCast (x ^ (-(1 / 2 : ℝ))) 2,
    ← Real.rpow_natCast ((Real.log x) ^ (-β)) 2,
    ← Real.rpow_mul (by linarith : 0 ≤ x), ← Real.rpow_mul (Real.log_pos hx).le,
    show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by push_cast; ring,
    show -β * (2 : ℕ) = -2 * β by push_cast; ring, Real.rpow_neg_one]

private lemma memℓp_logSobolevFun {β : ℝ} (hβ : 1 / 2 < β) :
    Memℓp (fun j : ℤ ↦
      (max (j.natAbs : ℝ) 2) ^ (-(1 / 2 : ℝ)) *
        (Real.log (max (j.natAbs : ℝ) 2)) ^ (-β)) 2 := by
  let u : ℤ → ℝ := fun j ↦
    ((max (j.natAbs : ℝ) 2) ^ (-(1 / 2 : ℝ)) * (Real.log (max (j.natAbs : ℝ) 2)) ^ (-β)) ^ 2
  have hu_nat : Summable fun k : ℕ ↦ u k := by
    rw [← summable_nat_add_iff 2]
    refine ((summable_nat_add_iff 2).mpr (summable_inv_mul_log_rpow_nat hβ)).congr fun k ↦ ?_
    have hnat : (((k + 2 : ℕ) : ℤ)).natAbs = k + 2 := Int.natAbs_natCast (k + 2)
    change ((k + 2 : ℕ) : ℝ)⁻¹ * (Real.log ((k + 2 : ℕ) : ℝ)) ^ (-2 * β) = u ((k + 2 : ℕ) : ℤ)
    dsimp only [u]; rw [hnat, max_eq_left (by exact_mod_cast Nat.le_add_left 2 k),
      sq_rpow_neg_half_mul_log_rpow (by exact_mod_cast (by omega : 1 < k + 2))]
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  exact Summable.of_nat_of_neg hu_nat (hu_nat.congr fun k ↦ by simp [u])

/-- Borderline logarithmic-smoothness sequence `γ ∈ ℓ_2(ℤ)` (`β > 1 / 2`) with entries
`γ_j = (max |j| 2)^{-1/2} (log (max |j| 2))^{-β}`. -/
noncomputable def logSobolevSeq (β : ℝ) (hβ : 1 / 2 < β) : lp (fun _ : ℤ ↦ ℝ) 2 :=
  ⟨fun j ↦ (max (j.natAbs : ℝ) 2) ^ (-(1 / 2 : ℝ)) * (Real.log (max (j.natAbs : ℝ) 2)) ^ (-β),
    memℓp_logSobolevFun hβ⟩
/-- Unfolding equation for `RKHS.logSobolevSeq`. -/
theorem logSobolevSeq_def (β : ℝ) (hβ : 1 / 2 < β) (j : ℤ) :
    logSobolevSeq β hβ j =
      (max (j.natAbs : ℝ) 2) ^ (-(1 / 2 : ℝ)) * (Real.log (max (j.natAbs : ℝ) 2)) ^ (-β) := by rfl
@[simp, grind =] theorem logSobolevSeq_apply (β : ℝ) (hβ : 1 / 2 < β) (j : ℤ) :
    logSobolevSeq β hβ j =
      (max (j.natAbs : ℝ) 2) ^ (-(1 / 2 : ℝ)) * (Real.log (max (j.natAbs : ℝ) 2)) ^ (-β) := by rfl
/-- `logSobolevSeq β hβ` is an even sequence on `ℤ`. -/
theorem logSobolevSeq_neg (β : ℝ) (hβ : 1 / 2 < β) (j : ℤ) :
    logSobolevSeq β hβ (-j) = logSobolevSeq β hβ j := by simp [logSobolevSeq_apply]

/-- `k ↦ logSobolevSeq β hβ k` is antitone on `ℕ`. -/
theorem antitone_logSobolevSeq (β : ℝ) (hβ : 1 / 2 < β) :
    Antitone (fun k : ℕ ↦ logSobolevSeq β hβ k) := by
  intro a b hab
  simp only [logSobolevSeq_apply, Int.natAbs_natCast]
  set xa : ℝ := max (a : ℝ) 2; set xb : ℝ := max (b : ℝ) 2
  have hxa : 2 ≤ xa := le_max_right _ _
  have hle : xa ≤ xb := max_le_max_right 2 (Nat.cast_le.mpr hab)
  have hxa_pos : 0 < xa := by linarith
  exact mul_le_mul (rpow_le_rpow_of_nonpos hxa_pos hle (by norm_num))
    (rpow_le_rpow_of_nonpos (Real.log_pos (by linarith)) (Real.log_le_log hxa_pos hle)
      (by linarith))
    (Real.rpow_nonneg (Real.log_pos (by linarith)).le _) (Real.rpow_nonneg hxa_pos.le _)

/-- For every `k ≥ 2`, `logSobolevSeq β hβ k = k^{-1/2} (log k)^{-β}`. -/
theorem logSobolevSeq_of_two_le (β : ℝ) (hβ : 1 / 2 < β) {k : ℕ} (hk : 2 ≤ k) :
    logSobolevSeq β hβ k = (k : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log k) ^ (-β) := by
  rw [logSobolevSeq_apply, Int.natAbs_natCast, max_eq_left (by exact_mod_cast hk)]

private lemma dyadic_rpow_log_lower_bound {β : ℝ} (hβ : 1 / 2 < β) {n : ℕ} (hn : 2 ≤ n) :
    ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-β)) *
      ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ (-β)) ≤
      ((2 * n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log ((2 * n : ℕ) : ℝ)) ^ (-β) := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  rw [show ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) by push_cast; ring, Real.mul_rpow zero_le_two hn_pos.le]
  have hlog_le : Real.log (2 * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) :=
    (Real.log_le_log (by positivity) (by nlinarith : 2 * (n : ℝ) ≤ (n : ℝ) ^ 2)).trans_eq
      (by rw [Real.log_pow]; push_cast; rfl)
  have hrpow_ge := rpow_le_rpow_of_nonpos (Real.log_pos (by linarith)) hlog_le
    (show -β ≤ 0 by linarith)
  rw [Real.mul_rpow zero_le_two hlog_n_pos.le] at hrpow_ge
  rw [show ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-β)) *
      ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (-β)) =
    ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) *
      ((2 : ℝ) ^ (-β) * (Real.log (n : ℝ)) ^ (-β)) by ring]
  exact mul_le_mul_of_nonneg_left hrpow_ge (by positivity)

/-- **Dyadic regularity of logarithmic-tail Sobolev weights**: if `γ ∈ ℓ_2(ℤ)` is antitone on `ℕ`
and satisfies `γ_k = k^{-1/2} (log k)^{-β}` for all `k ≥ k₀` (`k₀ ≥ 2`, `β > 1 / 2`), then there
exists `b > 0` such that `b * γ_n ≤ γ_{2n}` for every `n : ℕ`. -/
theorem exists_doubling_of_log_tail {γ : lp (fun _ : ℤ ↦ ℝ) 2}
    (h_anti : Antitone (fun k : ℕ ↦ γ k)) {β : ℝ} (hβ : 1 / 2 < β) {k₀ : ℕ} (hk₀ : 2 ≤ k₀)
    (hγ_eq : ∀ k : ℕ, k₀ ≤ k → γ k = (k : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log k) ^ (-β)) :
    ∃ b > 0, ∀ n : ℕ, b * γ n ≤ γ (2 * n : ℤ) := by
  have hγ_pos_ge {k : ℕ} (hk : k₀ ≤ k) : 0 < γ k := by
    rw [hγ_eq k hk]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (hk₀.trans hk)
    exact mul_pos (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _)
  have hγ0_pos : 0 < γ 0 := (hγ_pos_ge le_rfl).trans_le (h_anti (Nat.zero_le k₀))
  let b₁ : ℝ := γ ((2 * k₀ : ℕ) : ℤ) / γ 0
  let b₂ : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-β)
  have hb₁_pos : 0 < b₁ := div_pos (hγ_pos_ge (by omega)) hγ0_pos
  refine ⟨min b₁ b₂, lt_min hb₁_pos (by positivity), fun n ↦ ?_⟩
  have hγn_nn : 0 ≤ γ n := by
    rcases le_or_gt k₀ n with hkn | hkn
    · exact (hγ_pos_ge hkn).le
    · exact (hγ_pos_ge le_rfl).le.trans (h_anti hkn.le)
  rw [show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; rfl]
  rcases lt_or_ge n k₀ with hnk | hnk
  · calc min b₁ b₂ * γ n ≤ b₁ * γ n := mul_le_mul_of_nonneg_right (min_le_left _ _) hγn_nn
      _ ≤ b₁ * γ 0 := mul_le_mul_of_nonneg_left (h_anti (Nat.zero_le n)) hb₁_pos.le
      _ = γ ((2 * k₀ : ℕ) : ℤ) := div_mul_cancel₀ _ hγ0_pos.ne'
      _ ≤ γ ((2 * n : ℕ) : ℤ) := h_anti (by omega)
  · calc min b₁ b₂ * γ n ≤ b₂ * γ n := mul_le_mul_of_nonneg_right (min_le_right _ _) hγn_nn
      _ = b₂ * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ (-β)) := by rw [hγ_eq n hnk]
      _ ≤ ((2 * n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log ((2 * n : ℕ) : ℝ)) ^ (-β) :=
          dyadic_rpow_log_lower_bound hβ (hk₀.trans hnk)
      _ = γ ((2 * n : ℕ) : ℤ) := (hγ_eq (2 * n) (by omega)).symm

/-- **Approximation-number asymptotics for logarithmic-tail Sobolev weights**: for symmetric
`γ ∈ ℓ_2(ℤ)` antitone on `ℕ` with `γ_k = k^{-1/2} (log k)^{-β}` (`k ≥ k₀ ≥ 2`, `β > 1 / 2`),
`periodicApproxNumber γ ≍ fun n ↦ n^{-1/2} (log n)^{-β}`. -/
theorem asympEq_periodicApproxNumber_of_log_tail {γ : lp (fun _ : ℤ ↦ ℝ) 2}
    (h_symm : ∀ k : ℤ, γ (-k) = γ k) (h_anti : Antitone (fun k : ℕ ↦ γ k))
    {β : ℝ} (hβ : 1 / 2 < β) {k₀ : ℕ} (hk₀ : 2 ≤ k₀)
    (hγ_eq : ∀ k : ℕ, k₀ ≤ k → γ k = (k : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log k) ^ (-β)) :
    asympEq (periodicApproxNumber γ)
      (fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ (-β)) := by
  let c : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-β)
  have hc_pos : 0 < c := by positivity
  rw [asympEq_def, asympLe_def, asympLe_def]
  constructor
  · refine ⟨c⁻¹, inv_pos.mpr hc_pos, ?_⟩
    filter_upwards [eventually_ge_atTop (2 * k₀)] with n hn
    rw [periodicApproxNumber_of_symm_antitone h_symm h_anti n]
    set m : ℕ := (n + 1) / 2
    have hm_k₀ : k₀ ≤ m := by omega
    have hdyad : c * γ m ≤ γ ((2 * m : ℕ) : ℤ) := by
      rw [hγ_eq m hm_k₀, hγ_eq (2 * m) (by omega)]
      exact dyadic_rpow_log_lower_bound hβ (hk₀.trans hm_k₀)
    calc γ m = c⁻¹ * (c * γ m) := (inv_mul_cancel_left₀ hc_pos.ne' _).symm
      _ ≤ c⁻¹ * γ ((2 * m : ℕ) : ℤ) := mul_le_mul_of_nonneg_left hdyad (inv_nonneg.mpr hc_pos.le)
      _ ≤ c⁻¹ * γ n := mul_le_mul_of_nonneg_left (h_anti (by omega)) (inv_nonneg.mpr hc_pos.le)
      _ = c⁻¹ * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ (-β)) := by rw [hγ_eq n (by omega)]
  · refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [eventually_ge_atTop k₀] with n hn
    rw [periodicApproxNumber_of_symm_antitone h_symm h_anti n, one_mul, ← hγ_eq n hn]
    exact h_anti (by omega)

/-- **Tail-sum asymptotics for logarithmic-tail Sobolev weights**: if `γ ∈ ℓ_2(ℤ)` satisfies
`γ_k = k^{-1/2} (log k)^{-β}` for all `k ≥ k₀` (`k₀ ≥ 2`, `β > 1 / 2`), then
`(1 / n) ∑_{j ≥ 0} γ_{n + 1 + j}^2 ≍ n^{-1} (log n)^{-2β + 1}`. -/
theorem asympEq_tail_sum_of_log_tail {γ : lp (fun _ : ℤ ↦ ℝ) 2}
    {β : ℝ} (hβ : 1 / 2 < β) {k₀ : ℕ} (hk₀ : 2 ≤ k₀)
    (hγ_eq : ∀ k : ℕ, k₀ ≤ k → γ k = (k : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log k) ^ (-β)) :
    asympEq (fun n ↦ (1 / (n : ℝ)) * ∑' j : ℕ, (γ (n + 1 + j : ℤ)) ^ 2)
      (fun n ↦ (n : ℝ) ^ (-1 : ℝ) * (Real.log n) ^ (-2 * β + 1)) := by
  let g : ℝ → ℝ := fun x ↦ x⁻¹ * (Real.log x) ^ (-2 * β)
  have h2β : 0 < 2 * β - 1 := by linarith
  have hg_anti := antitoneOn_inv_mul_log_rpow hβ
  have hg_nn_two : ∀ t ∈ Set.Ioi (2 : ℝ), 0 ≤ g t := fun t ht ↦ by
    rw [Set.mem_Ioi] at ht
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (Real.log_pos (by linarith)).le _)
  have hg_sum_nat : Summable fun k : ℕ ↦ g k := summable_inv_mul_log_rpow_nat hβ
  have htsum_eq_g {n : ℕ} (hn : k₀ ≤ n) :
      (∑' j : ℕ, (γ (n + 1 + j : ℤ)) ^ 2) = ∑' j : ℕ, g ((j + n + 1 : ℕ) : ℝ) :=
    tsum_congr fun j ↦ by
      rw [show (n + 1 + j : ℤ) = ((j + n + 1 : ℕ) : ℤ) by push_cast; ring,
        hγ_eq (j + n + 1) (by omega),
        sq_rpow_neg_half_mul_log_rpow (by exact_mod_cast (by omega : 1 < j + n + 1))]
  rw [asympEq_def, asympLe_def, asympLe_def]
  constructor
  · refine ⟨1 / (2 * β - 1), by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop k₀] with n hn
    have hn2 : 2 ≤ n := hk₀.trans hn
    obtain ⟨hg_int_n, hg_val_n⟩ := integrableOn_and_integral_inv_mul_log_rpow hβ
      (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < (n : ℝ))
    have hsum_le : (∑' j : ℕ, g ((j + n + 1 : ℕ) : ℝ)) ≤
        (1 / (2 * β - 1)) * (Real.log (n : ℝ)) ^ (-2 * β + 1) := by
      have h1 := (hg_anti.mono (Set.Ici_subset_Ici.mpr (by exact_mod_cast hn2)))
        |>.tsum_comp_add_le_integral n hg_int_n
          (fun t ht ↦ hg_nn_two t (Set.Ioi_subset_Ioi (by exact_mod_cast hn2) ht))
      rwa [hg_val_n, show (1 - 2 * β) = -2 * β + 1 by ring] at h1
    rw [htsum_eq_g hn]
    calc (1 / (n : ℝ)) * ∑' j : ℕ, g ((j + n + 1 : ℕ) : ℝ)
        ≤ (1 / (n : ℝ)) * ((1 / (2 * β - 1)) * (Real.log (n : ℝ)) ^ (-2 * β + 1)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (1 / (2 * β - 1)) * ((n : ℝ) ^ (-1 : ℝ) * (Real.log (n : ℝ)) ^ (-2 * β + 1)) := by
          rw [one_div (n : ℝ), Real.rpow_neg_one]; ring
  · let C_low : ℝ := (2 * β - 1) * (2 : ℝ) ^ (2 * β - 1)
    have hC_pos : 0 < C_low := mul_pos h2β (Real.rpow_pos_of_pos zero_lt_two _)
    refine ⟨C_low, hC_pos, ?_⟩
    filter_upwards [eventually_ge_atTop k₀] with n hn
    have hn2 : 2 ≤ n := hk₀.trans hn
    have hn1_gt1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 1)
    obtain ⟨_, hg_val_n1⟩ := integrableOn_and_integral_inv_mul_log_rpow hβ hn1_gt1
    have hn1_ge2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 1)
    have hint_le : (1 / (2 * β - 1)) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ (-(2 * β - 1)) ≤
        ∑' j : ℕ, g ((j + n + 1 : ℕ) : ℝ) := by
      have h1 := (hg_anti.mono (Set.Ici_subset_Ici.mpr hn1_ge2)).integral_le_tsum_comp_add (n + 1)
        hg_sum_nat (fun t ht ↦ hg_nn_two t (Set.Ioi_subset_Ioi hn1_ge2 ht))
      rw [hg_val_n1, show (1 - 2 * β) = -(2 * β - 1) by ring] at h1
      exact h1.trans_eq (tsum_congr fun j ↦ congrArg (fun m : ℕ ↦ g (m : ℝ))
        (Nat.add_assoc j n 1).symm)
    have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlog_n1_le : Real.log ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      calc Real.log ((n + 1 : ℕ) : ℝ)
          ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) (by push_cast; nlinarith)
        _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; push_cast; rfl
    have hrpow_ge := rpow_le_rpow_of_nonpos (Real.log_pos hn1_gt1) hlog_n1_le
      (show 1 - 2 * β ≤ 0 by linarith)
    rw [Real.mul_rpow zero_le_two hlog_n_pos.le,
      show (1 - 2 * β) = -(2 * β - 1) by ring, Real.rpow_neg zero_le_two] at hrpow_ge
    have hC_mul : C_low * ((1 / (2 * β - 1)) *
        (((2 : ℝ) ^ (2 * β - 1))⁻¹ * (Real.log (n : ℝ)) ^ (-(2 * β - 1)))) =
        (Real.log (n : ℝ)) ^ (-2 * β + 1) := by
      dsimp [C_low]
      have h2rpow_ne : ((2 : ℝ) ^ (2 * β - 1)) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
      rw [show -(2 * β - 1) = -2 * β + 1 by ring]; field_simp [h2β.ne', h2rpow_ne]
    have hlog_bound : (Real.log (n : ℝ)) ^ (-2 * β + 1) ≤
        C_low * ∑' j : ℕ, (γ (n + 1 + j : ℤ)) ^ 2 := by
      rw [htsum_eq_g hn, ← hC_mul]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hrpow_ge (by positivity)).trans hint_le) hC_pos.le
    calc (n : ℝ) ^ (-1 : ℝ) * (Real.log (n : ℝ)) ^ (-2 * β + 1)
        = (1 / (n : ℝ)) * (Real.log (n : ℝ)) ^ (-2 * β + 1) := by rw [one_div, Real.rpow_neg_one]
      _ ≤ (1 / (n : ℝ)) * (C_low * ∑' j : ℕ, (γ (n + 1 + j : ℤ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hlog_bound (by positivity)
      _ = C_low * ((1 / (n : ℝ)) * ∑' j : ℕ, (γ (n + 1 + j : ℤ)) ^ 2) := by ring

end Papers.arxiv_2108_11853
