module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yadong Zheng, "Liouville theorems to system
   of elliptic differential inequalities on the Heisenberg group", arXiv:2106.01724,
   https://arxiv.org/abs/2106.01724. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01724.APrioriEstimates
public import Papers.arxiv_2106_01724.CesaroDyadicCutoff
public import Papers.arxiv_2106_01724.ExhaustionTools
public import Papers.arxiv_2106_01724.WholeSpaceRadialLiouville

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Whole-Space Liouville Theorems (Section 3, Theorem 1.1)

This module proves Theorem 1.1 (`\label{thm1}`, Section 3 of `arXiv:2106.01724`) on
$\Omega_1 = \mathbf{H}_N$ (`wholeDomain N`) across all three test-function constructions from the
paper:

1. **First proof (`liouville_wholeDomain_of_quarticCutoff`)**: using the quartic radial cutoff
   $\varphi_R(\eta) = \phi((\|x\|^4 + \|y\|^4 + \tau^2)/R^4)$ (`\eqref{1-2}`–`\eqref{1-5}`),
   monotone convergence to establish $L^1(\mathbf{H}_N)$ integrability of
   $|\eta|_{\mathrm{H}}^{\gamma_1}|v|^p$ (or $|\eta|_{\mathrm{H}}^{\gamma_2}|u|^q$), the coupled
   annulus refinement (`\eqref{es-4}`–`\eqref{es-5}`) on $\Sigma_R$, and dominated convergence.
2. **Second proof (`liouville_wholeDomain_of_radialDecayCutoff`)**: imported from
   `WholeSpaceRadialLiouville`, using $\varphi_{R,k}(\eta) = \omega(\eta)\xi_k(\eta)$
   (`\eqref{1-6}`–`\eqref{1-15}`).
3. **Third proof (`liouville_wholeDomain_of_cesaroDyadicCutoff`)**: using the Cesàro dyadic sum
   cutoff $\varphi^{(3)}_n(\eta) = \frac{1}{n} \sum_{k=n+1}^{2n} \varphi_{2^{k-1}}(\eta)$
   (`\eqref{1-16}`–`\eqref{1-17}`).

## Main declarations

- **Theorem 1.1 (`\label{thm1}`)**: `liouville_wholeDomain_of_quarticCutoff`,
  `liouville_wholeDomain_of_cesaroDyadicCutoff`, `liouville_wholeDomain`,
  `liouville_wholeDomain_with_gamma_hyp`, `liouville_wholeDomain_of_continuous`.

## Source correspondence

* `main.tex` (`arXiv:2106.01724`):
  * Section 1 (`\label{thm1}`, `\eqref{Q-1}`) and Section 3 (`\eqref{1-1}`–`\eqref{1-17}`):
    `liouville_wholeDomain_of_quarticCutoff`, `liouville_wholeDomain_of_cesaroDyadicCutoff`,
    `liouville_wholeDomain`, `liouville_wholeDomain_with_gamma_hyp`,
    `liouville_wholeDomain_of_continuous`.

## Formalization notes

* **Theorem 1.1 (`\label{thm1}`) holds for sign-changing solutions**: Although Lemma 2.2's
  intermediate calculation drops $b(b - 1)\varphi^{b - 2}|\nabla_{\mathrm{H}}\varphi|^2 \ge 0$
  assuming $u, v \ge 0$, on $\Omega_1 = \mathbf{H}_N$ (`f_1 = 1`) retaining both terms of
  $\Delta_{\mathrm{H}}(\varphi^b) = b(b - 1)\varphi^{b - 2}|\nabla_{\mathrm{H}}\varphi|^2 +
  b\varphi^{b - 1}\Delta_{\mathrm{H}}\varphi$ with $b \ge 2\max(\lambda_1, \lambda_2) + 3$ and
  $|\mathrm{signedRpow}(u, m_1)| = |u|^{m_1}$ establishes Theorem 1.1 in full sign-changing
  generality (`hu_nonneg` and `hv_nonneg` are NOT assumed here).
* **Section 3 third proof (`\eqref{1-16}`, `main.tex:656–658`)**: Evaluating the Cesàro dyadic sum
  $\sum_{k=n+1}^{2n} 2^{k\beta_j} \lesssim n \cdot 2^{n\beta_j}$ requires both individual dyadic
  exponents $\beta_1 = (1 - \lambda_1)\gamma_1 - 2\lambda_1 + Q \le 0$ and
  $\beta_2 = (1 - \lambda_2)\gamma_2 - 2\lambda_2 + Q \le 0$ (`hβ₁`, `hβ₂` in
  `liouville_wholeDomain_of_cesaroDyadicCutoff`), which is strictly stronger than $Q \le \Lambda$
  for asymmetric parameters (`cesaroDyadic_sum_bound_counterexample` in `Examples.lean`). See
  `README.md#formalization-notes` for details.
-/

@[expose] public section

namespace Papers.arxiv_2106_01724

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

section WholeSpaceProofs

variable {N : ℕ}

private theorem sigmaI1_case_implies_wholeDomain_vanishing
    {u v : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ b : ℝ}
    (hsol : IsWeakSolution (wholeDomain N) p q m₁ m₂ γ₁ γ₂ u v)
    (hm₁ : 0 < m₁) (hq : m₁ < q) (hm₂ : 0 < m₂) (hp : m₂ < p)
    (hb3 : 3 ≤ b)
    (φ_seq : ℕ → HeisenbergGroupN N → ℝ)
    (hφ_cd : ∀ n, ContDiff ℝ 2 (φ_seq n ∘ HeisenbergGroupN.equivProd.symm))
    (hφ_nn : ∀ n η, 0 ≤ φ_seq n η)
    (hφ_supp : ∀ n, HasCompactSupport (φ_seq n))
    (hφ_one : ∀ n, ∀ η ∈ wholeBallExhaustion N n, φ_seq n η = 1)
    (hI_tendsto : Tendsto
      (fun n ↦ weightedSolutionIntegral (wholeDomain N) p γ₁ v (fun _ ↦ 1) (φ_seq n) b)
      atTop (𝓝 0)) :
    u =ᵐ[volume.restrict (wholeDomain N)] 0 ∧ v =ᵐ[volume.restrict (wholeDomain N)] 0 := by
  have hψ_adm : ∀ n, IsAdmissibleTest (wholeDomain N) (fun η ↦ (1 : ℝ) * φ_seq n η ^ b) := by
    intro n
    simpa only [one_mul] using
      isAdmissibleTest_rpow_wholeDomain (hφ_cd n) (hφ_nn n) (hφ_supp n) hb3
  let W_v : HeisenbergGroupN N → ℝ := fun η ↦
    HeisenbergGroupN.koranyiNorm η ^ γ₁ * |v η| ^ p * 1
  have hWv_nn : ∀ η ∈ wholeDomain N, 0 ≤ W_v η := fun η _ ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) _)
      (Real.rpow_nonneg (abs_nonneg _) _)) zero_le_one
  have hWv_meas : AEStronglyMeasurable W_v (volume.restrict (wholeDomain N)) := by
    have hkn_cont : Continuous (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN N → ℝ) := by
      rw [show (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN N → ℝ) = fun η ↦ dist η 1 from
        funext fun η ↦ (HeisenbergGroupN.dist_one_right η).symm]
      exact Continuous.dist continuous_id continuous_const
    have h1 : AEStronglyMeasurable (fun η : HeisenbergGroupN N ↦
        HeisenbergGroupN.koranyiNorm η ^ γ₁) (volume.restrict (wholeDomain N)) :=
      (hkn_cont.measurable.pow_const γ₁).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun η : HeisenbergGroupN N ↦ |v η| ^ p)
        (volume.restrict (wholeDomain N)) :=
      (hsol.v_mem.1.norm.aemeasurable.pow_const p).aestronglyMeasurable
    exact (h1.mul h2).mul aestronglyMeasurable_const
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hI_tendsto 1 zero_lt_one
  have hEn_le_I : ∀ n, ∫ η in wholeBallExhaustion N n, W_v η ≤
      weightedSolutionIntegral (wholeDomain N) p γ₁ v (fun _ ↦ 1) (φ_seq n) b := by
    intro n
    rw [weightedSolutionIntegral_def]
    have h_int_all : IntegrableOn
        (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ₁ * |v η| ^ p * 1 * φ_seq n η ^ b)
        (wholeDomain N) volume := by
      simpa only [mul_assoc] using hsol.integrableOn_v _ (hψ_adm n)
    have h_eq_En : ∫ η in wholeBallExhaustion N n, W_v η =
        ∫ η in wholeBallExhaustion N n,
          HeisenbergGroupN.koranyiNorm η ^ γ₁ * |v η| ^ p * 1 * φ_seq n η ^ b := by
      refine setIntegral_congr_fun (measurableSet_wholeBallExhaustion N n) fun η hη ↦ ?_
      simp [W_v, hφ_one n η hη, Real.one_rpow]
    rw [h_eq_En]
    exact setIntegral_mono_set h_int_all
      (ae_of_all _ fun η ↦ mul_nonneg (hWv_nn η trivial) (Real.rpow_nonneg (hφ_nn n η) _))
      (Eventually.of_forall (Set.subset_univ _))
  have hWv_bnd : ∀ n, 1 * ∫ η in wholeBallExhaustion N n, W_v η ≤
      max (Finset.sup' (Finset.Icc 0 M) ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le M)⟩
        (fun k ↦ weightedSolutionIntegral (wholeDomain N) p γ₁ v (fun _ ↦ 1) (φ_seq k) b)) 1 := by
    intro n
    rw [one_mul]
    refine (hEn_le_I n).trans ?_
    by_cases hnM : n ≤ M
    · exact (Finset.le_sup' (fun k ↦ weightedSolutionIntegral (wholeDomain N) p γ₁ v
        (fun _ ↦ 1) (φ_seq k) b) (Finset.mem_Icc.mpr ⟨Nat.zero_le n, hnM⟩)).trans (le_max_left _ _)
    · push Not at hnM
      have hdist := hM n hnM.le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (weightedSolutionIntegral_nonneg
        (isOpen_wholeDomain N).measurableSet p γ₁ v (fun _ _ ↦ zero_le_one)
        (fun η _ ↦ hφ_nn n η) b)] at hdist
      exact hdist.le.trans (le_max_right _ _)
  have hWv_int : IntegrableOn W_v (wholeDomain N) volume :=
    integrableOn_of_monotone_exhaustion MeasurableSet.univ hWv_nn hWv_meas
      (measurableSet_wholeBallExhaustion N) (fun _ ↦ Set.subset_univ _)
      (monotone_wholeBallExhaustion N) (fun η _ ↦ cov_wholeBallExhaustion η)
      (fun n ↦ integrableOn_weighted_v_of_cutoff_eq_one (measurableSet_wholeBallExhaustion N n)
        (Set.subset_univ _) hsol (hψ_adm n) (hφ_one n))
      zero_lt_one hWv_bnd
  have hWv_lim := tendsto_setIntegral_exhaustion MeasurableSet.univ hWv_nn hWv_int
    (measurableSet_wholeBallExhaustion N) (fun _ ↦ Set.subset_univ _)
    (monotone_wholeBallExhaustion N) (fun η _ ↦ cov_wholeBallExhaustion η)
  have hWv_zero : ∫ η in wholeDomain N, W_v η = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto hWv_lim hI_tendsto (Eventually.of_forall hEn_le_I))
      (setIntegral_nonneg MeasurableSet.univ hWv_nn)
  have hv_ae : v =ᵐ[volume.restrict (wholeDomain N)] 0 :=
    ae_eq_zero_of_weighted_integral_eq_zero MeasurableSet.univ (hm₂.trans hp)
      (fun _ _ ↦ zero_lt_one) hWv_int hWv_zero
  -- Deduce u =ᵐ 0 directly from the second weak differential inequality since v =ᵐ 0
  have hJ_zero : ∀ n,
      weightedSolutionIntegral (wholeDomain N) q γ₂ u (fun _ ↦ 1) (φ_seq n) b = 0 := by
    intro n
    have hrhs_zero :
        ∫ η in wholeDomain N,
          signedRpow (v η) m₂ * HeisenbergGroupN.subLaplacian (fun ξ ↦ (1 : ℝ) * φ_seq n ξ ^ b) η =
          0 := by
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      refine ((ae_restrict_iff' MeasurableSet.univ).mp hv_ae).mono fun η hη hmem ↦ ?_
      simp [hη hmem]
    have hineq : weightedSolutionIntegral (wholeDomain N) q γ₂ u (fun _ ↦ 1) (φ_seq n) b ≤ 0 := by
      rw [weightedSolutionIntegral_def]
      have h2 := hsol.ineq₂ _ (hψ_adm n)
      rw [hrhs_zero, neg_zero] at h2
      simpa only [mul_assoc] using h2
    exact le_antisymm hineq
      (weightedSolutionIntegral_nonneg MeasurableSet.univ q γ₂ u (fun _ _ ↦ zero_le_one)
        (fun η _ ↦ hφ_nn n η) b)
  let W_u : HeisenbergGroupN N → ℝ := fun η ↦
    HeisenbergGroupN.koranyiNorm η ^ γ₂ * |u η| ^ q * 1
  have hWu_nn : ∀ η ∈ wholeDomain N, 0 ≤ W_u η := fun η _ ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) _)
      (Real.rpow_nonneg (abs_nonneg _) _)) zero_le_one
  have hWu_meas : AEStronglyMeasurable W_u (volume.restrict (wholeDomain N)) := by
    have hkn_cont : Continuous (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN N → ℝ) := by
      rw [show (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN N → ℝ) = fun η ↦ dist η 1 from
        funext fun η ↦ (HeisenbergGroupN.dist_one_right η).symm]
      exact Continuous.dist continuous_id continuous_const
    have h1 : AEStronglyMeasurable (fun η : HeisenbergGroupN N ↦
        HeisenbergGroupN.koranyiNorm η ^ γ₂) (volume.restrict (wholeDomain N)) :=
      (hkn_cont.measurable.pow_const γ₂).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun η : HeisenbergGroupN N ↦ |u η| ^ q)
        (volume.restrict (wholeDomain N)) :=
      (hsol.u_mem.1.norm.aemeasurable.pow_const q).aestronglyMeasurable
    exact (h1.mul h2).mul aestronglyMeasurable_const
  have hEn_u_zero : ∀ n, ∫ η in wholeBallExhaustion N n, W_u η = 0 := by
    intro n
    have h_int_all : IntegrableOn
        (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ₂ * |u η| ^ q * 1 * φ_seq n η ^ b)
        (wholeDomain N) volume := by
      simpa only [mul_assoc] using hsol.integrableOn_u _ (hψ_adm n)
    have h_eq_En : ∫ η in wholeBallExhaustion N n, W_u η =
        ∫ η in wholeBallExhaustion N n,
          HeisenbergGroupN.koranyiNorm η ^ γ₂ * |u η| ^ q * 1 * φ_seq n η ^ b := by
      refine setIntegral_congr_fun (measurableSet_wholeBallExhaustion N n) fun η hη ↦ ?_
      simp [W_u, hφ_one n η hη, Real.one_rpow]
    rw [h_eq_En]
    refine le_antisymm ?_
      (setIntegral_nonneg (measurableSet_wholeBallExhaustion N n) fun η _ ↦
        mul_nonneg (hWu_nn η trivial) (Real.rpow_nonneg (hφ_nn n η) _))
    exact (setIntegral_mono_set h_int_all
      (ae_of_all _ fun η ↦ mul_nonneg (hWu_nn η trivial) (Real.rpow_nonneg (hφ_nn n η) _))
      (Eventually.of_forall (Set.subset_univ _))).trans_eq (by
        rw [← weightedSolutionIntegral_def]; exact hJ_zero n)
  have hWu_int : IntegrableOn W_u (wholeDomain N) volume :=
    integrableOn_of_monotone_exhaustion MeasurableSet.univ hWu_nn hWu_meas
      (measurableSet_wholeBallExhaustion N) (fun _ ↦ Set.subset_univ _)
      (monotone_wholeBallExhaustion N) (fun η _ ↦ cov_wholeBallExhaustion η)
      (fun n ↦ integrableOn_weighted_u_of_cutoff_eq_one (measurableSet_wholeBallExhaustion N n)
        (Set.subset_univ _) hsol (hψ_adm n) (hφ_one n))
      zero_lt_one (fun n ↦ by rw [one_mul, hEn_u_zero n])
  have hWu_lim := tendsto_setIntegral_exhaustion MeasurableSet.univ hWu_nn hWu_int
    (measurableSet_wholeBallExhaustion N) (fun _ ↦ Set.subset_univ _)
    (monotone_wholeBallExhaustion N) (fun η _ ↦ cov_wholeBallExhaustion η)
  have hWu_zero : ∫ η in wholeDomain N, W_u η = 0 :=
    tendsto_nhds_unique (hWu_lim.congr fun n ↦ hEn_u_zero n) tendsto_const_nhds
  exact ⟨ae_eq_zero_of_weighted_integral_eq_zero MeasurableSet.univ (hm₁.trans hq)
    (fun _ _ ↦ zero_lt_one) hWu_int hWu_zero, hv_ae⟩

/-! ### Proof 1 of Theorem 1.1: Quartic Radial Cutoff (`\eqref{1-2}`–`\eqref{1-5}`) -/

private theorem liouville_wholeDomain_of_quarticCutoff_sigmaI1
    {u v : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ : ℝ}
    (hsol : IsWeakSolution (wholeDomain N) p q m₁ m₂ γ₁ γ₂ u v)
    (hm₁ : 0 < m₁) (hq : m₁ < q) (hm₂ : 0 < m₂) (hp : m₂ < p)
    (hsigma : sigmaI1 (homDim N) p q m₁ m₂ γ₁ γ₂ ≤ 0) :
    u =ᵐ[volume.restrict (wholeDomain N)] 0 ∧ v =ᵐ[volume.restrict (wholeDomain N)] 0 := by
  let lam1 := conjugateExp1 p m₂
  let lam2 := conjugateExp2 q m₁
  have hlam1_pos : 0 < lam1 := by linarith [one_lt_conjugateExp1 hm₂ hp]
  have hlam2_pos : 0 < lam2 := by linarith [one_lt_conjugateExp2 hm₁ hq]
  let b : ℝ := 2 * max lam1 lam2 + 3
  have hb : 2 * max lam1 lam2 + 3 ≤ b := le_rfl
  have hb3 : 3 ≤ b := by dsimp only [b]; linarith [le_max_left lam1 lam2]
  have hb_pos : 0 < b := by linarith
  obtain ⟨CK1, hCK1_pos, hCK1⟩ := quarticCutoff_K1_le (N := N) hlam1_pos γ₁
  obtain ⟨CM1, hCM1_pos, hCM1⟩ := quarticCutoff_M1_le (N := N) hlam1_pos γ₁
  obtain ⟨CK2, hCK2_pos, hCK2⟩ := quarticCutoff_K1_le (N := N) hlam2_pos γ₂
  obtain ⟨CM2, hCM2_pos, hCM2⟩ := quarticCutoff_M1_le (N := N) hlam2_pos γ₂
  let CKM1 : ℝ := CK1 + CM1
  let CKM2 : ℝ := CK2 + CM2
  have hCKM1_pos : 0 < CKM1 := add_pos hCK1_pos hCM1_pos
  have hCKM2_pos : 0 < CKM2 := add_pos hCK2_pos hCM2_pos
  let R : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
  have hR_ge1 : ∀ n, 1 ≤ R n := fun _ ↦ one_le_pow₀ one_le_two
  have hR_pos : ∀ n, 0 < R n := fun _ ↦ pow_pos zero_lt_two _
  let φ_seq : ℕ → HeisenbergGroupN N → ℝ := fun n ↦ quarticCutoff (R n)
  let S : ℕ → Set (HeisenbergGroupN N) :=
    fun n ↦ {η | R n ≤ HeisenbergGroupN.koranyiNorm η ∧ HeisenbergGroupN.koranyiNorm η ≤ 2 * R n}
  have hkn_cont : Continuous (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN N → ℝ) := by
    rw [show (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN N → ℝ) = fun η ↦ dist η 1 from
      funext fun η ↦ (HeisenbergGroupN.dist_one_right η).symm]
    exact Continuous.dist continuous_id continuous_const
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦
    ((isClosed_le (continuous_const : Continuous fun _ : HeisenbergGroupN N ↦ R n) hkn_cont).inter
      (isClosed_le hkn_cont
        (continuous_const : Continuous fun _ : HeisenbergGroupN N ↦ 2 * R n))).measurableSet
  have hψ_adm : ∀ n, IsAdmissibleTest (wholeDomain N) (fun η ↦ (1 : ℝ) * φ_seq n η ^ b) := by
    intro n
    simpa only [one_mul] using
      isAdmissibleTest_rpow_wholeDomain (contDiff_quarticCutoff (R n))
        (quarticCutoff_nonneg (R n)) (hasCompactSupport_quarticCutoff (hR_pos n)) hb3
  have hK₁_int : ∀ n, IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp1 p m₂) * γ₁) *
        |HeisenbergGroupN.subLaplacian (φ_seq n) η| ^ conjugateExp1 p m₂)
      (wholeDomain N) volume := fun n ↦ by
    simpa only [mul_one] using
      integrableOn_LaplacianKernel_of_compactSupport_outside_ball (f := fun _ ↦ (1 : ℝ))
        (isOpen_wholeDomain N).measurableSet continuous_const (contDiff_quarticCutoff (R n))
        (hasCompactSupport_quarticCutoff (hR_pos n)) (hR_pos n) hlam1_pos
        (fun η hη ↦ quarticCutoff_eq_one_of_mem_closedBall (hR_pos n)
          (Metric.mem_closedBall.mpr hη.le))
        γ₁
  have hM₁_int : ∀ n, IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp1 p m₂) * γ₁) *
        horizGradNormSq (φ_seq n) η ^ conjugateExp1 p m₂)
      (wholeDomain N) volume := fun n ↦ by
    simpa only [mul_one] using
      integrableOn_gradSqKernel_of_compactSupport_outside_ball (f := fun _ ↦ (1 : ℝ))
        (isOpen_wholeDomain N).measurableSet continuous_const (contDiff_quarticCutoff (R n))
        (hasCompactSupport_quarticCutoff (hR_pos n)) (hR_pos n) hlam1_pos
        (fun η hη ↦ quarticCutoff_eq_one_of_mem_closedBall (hR_pos n)
          (Metric.mem_closedBall.mpr hη.le))
        γ₁
  have hK₂_int : ∀ n, IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp2 q m₁) * γ₂) *
        |HeisenbergGroupN.subLaplacian (φ_seq n) η| ^ conjugateExp2 q m₁)
      (wholeDomain N) volume := fun n ↦ by
    simpa only [mul_one] using
      integrableOn_LaplacianKernel_of_compactSupport_outside_ball (f := fun _ ↦ (1 : ℝ))
        (isOpen_wholeDomain N).measurableSet continuous_const (contDiff_quarticCutoff (R n))
        (hasCompactSupport_quarticCutoff (hR_pos n)) (hR_pos n) hlam2_pos
        (fun η hη ↦ quarticCutoff_eq_one_of_mem_closedBall (hR_pos n)
          (Metric.mem_closedBall.mpr hη.le))
        γ₂
  have hM₂_int : ∀ n, IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp2 q m₁) * γ₂) *
        horizGradNormSq (φ_seq n) η ^ conjugateExp2 q m₁)
      (wholeDomain N) volume := fun n ↦ by
    simpa only [mul_one] using
      integrableOn_gradSqKernel_of_compactSupport_outside_ball (f := fun _ ↦ (1 : ℝ))
        (isOpen_wholeDomain N).measurableSet continuous_const (contDiff_quarticCutoff (R n))
        (hasCompactSupport_quarticCutoff (hR_pos n)) (hR_pos n) hlam2_pos
        (fun η hη ↦ quarticCutoff_eq_one_of_mem_closedBall (hR_pos n)
          (Metric.mem_closedBall.mpr hη.le))
        γ₂
  have hKM₁_n : ∀ n, laplacianKernelNorm (wholeDomain N) lam1 γ₁ (fun _ ↦ 1) (φ_seq n) +
      gradSqKernelNorm (wholeDomain N) lam1 γ₁ (fun _ ↦ 1) (φ_seq n) ≤
      CKM1 * R n ^ (((1 - lam1) * γ₁ + homDim N) / lam1 - 2) := fun n ↦ by
    rw [laplacianKernelNorm_def, gradSqKernelNorm_def]
    exact (add_le_add (hCK1 (hR_ge1 n)) (hCM1 (hR_ge1 n))).trans_eq (by dsimp [CKM1]; ring)
  have hKM₂_n : ∀ n, laplacianKernelNorm (wholeDomain N) lam2 γ₂ (fun _ ↦ 1) (φ_seq n) +
      gradSqKernelNorm (wholeDomain N) lam2 γ₂ (fun _ ↦ 1) (φ_seq n) ≤
      CKM2 * R n ^ (((1 - lam2) * γ₂ + homDim N) / lam2 - 2) := fun n ↦ by
    rw [laplacianKernelNorm_def, gradSqKernelNorm_def]
    exact (add_le_add (hCK2 (hR_ge1 n)) (hCM2 (hR_ge1 n))).trans_eq (by dsimp [CKM2]; ring)
  -- Uniform bound on I(φ_n) for all n
  let C_unif : ℝ :=
    ((b ^ 2) ^ (1 + m₁ / q) * CKM1 ^ (m₁ / q) * CKM2) ^ (1 / (1 - m₁ * m₂ / (p * q)))
  have h_sub_pos : 0 < 1 - m₁ * m₂ / (p * q) := one_sub_mul_div_pos hm₁ hm₂ hp hq
  have hI_unif : ∀ n,
      weightedSolutionIntegral (wholeDomain N) p γ₁ v (fun _ ↦ 1) (φ_seq n) b ≤ C_unif := by
    intro n
    have hap := aPriori_wholeDomain hsol hm₁ hq hm₂ hp hb
      (contDiff_quarticCutoff (R n)) (quarticCutoff_nonneg (R n)) (quarticCutoff_le_one (R n))
      (hasCompactSupport_quarticCutoff (hR_pos n)) (hK₁_int n) (hM₁_int n) (hK₂_int n) (hM₂_int n)
    have hKM1_nn : 0 ≤ laplacianKernelNorm (wholeDomain N) lam1 γ₁ (fun _ ↦ 1) (φ_seq n) +
        gradSqKernelNorm (wholeDomain N) lam1 γ₁ (fun _ ↦ 1) (φ_seq n) :=
      add_nonneg (laplacianKernelNorm_nonneg MeasurableSet.univ lam1 γ₁ (fun _ _ ↦ zero_le_one) _)
        (gradSqKernelNorm_nonneg MeasurableSet.univ lam1 γ₁ (fun _ _ ↦ zero_le_one) _)
    have hKM2_nn : 0 ≤ laplacianKernelNorm (wholeDomain N) lam2 γ₂ (fun _ ↦ 1) (φ_seq n) +
        gradSqKernelNorm (wholeDomain N) lam2 γ₂ (fun _ ↦ 1) (φ_seq n) :=
      add_nonneg (laplacianKernelNorm_nonneg MeasurableSet.univ lam2 γ₂ (fun _ _ ↦ zero_le_one) _)
        (gradSqKernelNorm_nonneg MeasurableSet.univ lam2 γ₂ (fun _ _ ↦ zero_le_one) _)
    have hpow1 := Real.rpow_le_rpow hKM1_nn (hKM₁_n n) (div_pos hm₁ (hm₁.trans hq)).le
    rw [Real.mul_rpow hCKM1_pos.le (Real.rpow_nonneg (hR_pos n).le _),
      ← Real.rpow_mul (hR_pos n).le] at hpow1
    have hprod : (b ^ 2) ^ (1 + m₁ / q) *
        (laplacianKernelNorm (wholeDomain N) lam1 γ₁ (fun _ ↦ 1) (φ_seq n) +
          gradSqKernelNorm (wholeDomain N) lam1 γ₁ (fun _ ↦ 1) (φ_seq n)) ^ (m₁ / q) *
        (laplacianKernelNorm (wholeDomain N) lam2 γ₂ (fun _ ↦ 1) (φ_seq n) +
          gradSqKernelNorm (wholeDomain N) lam2 γ₂ (fun _ ↦ 1) (φ_seq n)) ≤
        ((b ^ 2) ^ (1 + m₁ / q) * CKM1 ^ (m₁ / q) * CKM2) *
          R n ^ sigmaI1 (homDim N) p q m₁ m₂ γ₁ γ₂ := by
      calc (b ^ 2) ^ (1 + m₁ / q) *
              (laplacianKernelNorm (wholeDomain N) lam1 γ₁ (fun _ ↦ 1) (φ_seq n) +
                gradSqKernelNorm (wholeDomain N) lam1 γ₁ (fun _ ↦ 1) (φ_seq n)) ^ (m₁ / q) *
              (laplacianKernelNorm (wholeDomain N) lam2 γ₂ (fun _ ↦ 1) (φ_seq n) +
                gradSqKernelNorm (wholeDomain N) lam2 γ₂ (fun _ ↦ 1) (φ_seq n))
          ≤ (b ^ 2) ^ (1 + m₁ / q) *
              (CKM1 ^ (m₁ / q) * R n ^ ((((1 - lam1) * γ₁ + homDim N) / lam1 - 2) * (m₁ / q))) *
              (CKM2 * R n ^ (((1 - lam2) * γ₂ + homDim N) / lam2 - 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow1 (by positivity)) (hKM₂_n n) hKM2_nn
              (by positivity)
        _ = ((b ^ 2) ^ (1 + m₁ / q) * CKM1 ^ (m₁ / q) * CKM2) *
              (R n ^ ((((1 - lam1) * γ₁ + homDim N) / lam1 - 2) * (m₁ / q)) *
                R n ^ (((1 - lam2) * γ₂ + homDim N) / lam2 - 2)) := by ring
        _ = ((b ^ 2) ^ (1 + m₁ / q) * CKM1 ^ (m₁ / q) * CKM2) *
              R n ^ sigmaI1 (homDim N) p q m₁ m₂ γ₁ γ₂ := by
            rw [← Real.rpow_add (hR_pos n),
              show lam1 = conjugateExp1 p m₂ from rfl, show lam2 = conjugateExp2 q m₁ from rfl,
              mul_comm _ (m₁ / q), scalingExponent_I1 hm₁ hm₂ hp hq]
    have hR_sig : R n ^ sigmaI1 (homDim N) p q m₁ m₂ γ₁ γ₂ ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hR_ge1 n) hsigma
    have hI_pow := hap.1.trans (hprod.trans (mul_le_of_le_one_right (by positivity) hR_sig))
    have hI_nn : 0 ≤ weightedSolutionIntegral (wholeDomain N) p γ₁ v (fun _ ↦ 1) (φ_seq n) b :=
      weightedSolutionIntegral_nonneg MeasurableSet.univ p γ₁ v (fun _ _ ↦ zero_le_one)
        (fun η _ ↦ quarticCutoff_nonneg (R n) η) b
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hI_nn _) hI_pow
      (one_div_nonneg.mpr h_sub_pos.le)
    rwa [← Real.rpow_mul hI_nn, mul_one_div_cancel h_sub_pos.ne', Real.rpow_one] at hrpow
  -- Establish IntegrableOn W_v on wholeDomain N
  let W_v : HeisenbergGroupN N → ℝ := fun η ↦
    HeisenbergGroupN.koranyiNorm η ^ γ₁ * |v η| ^ p * 1
  have hWv_nn : ∀ η ∈ wholeDomain N, 0 ≤ W_v η := fun η _ ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) _)
      (Real.rpow_nonneg (abs_nonneg _) _)) zero_le_one
  have hWv_meas : AEStronglyMeasurable W_v (volume.restrict (wholeDomain N)) := by
    have h1 : AEStronglyMeasurable (fun η : HeisenbergGroupN N ↦
        HeisenbergGroupN.koranyiNorm η ^ γ₁) (volume.restrict (wholeDomain N)) :=
      (hkn_cont.measurable.pow_const γ₁).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun η : HeisenbergGroupN N ↦ |v η| ^ p)
        (volume.restrict (wholeDomain N)) :=
      (hsol.v_mem.1.norm.aemeasurable.pow_const p).aestronglyMeasurable
    exact (h1.mul h2).mul aestronglyMeasurable_const
  have hWv_int : IntegrableOn W_v (wholeDomain N) volume := by
    refine integrableOn_of_monotone_exhaustion (C := C_unif) MeasurableSet.univ hWv_nn hWv_meas
      (measurableSet_wholeBallExhaustion N) (fun _ ↦ Set.subset_univ _)
      (monotone_wholeBallExhaustion N) (fun η _ ↦ cov_wholeBallExhaustion η)
      (fun n ↦ integrableOn_weighted_v_of_cutoff_eq_one (measurableSet_wholeBallExhaustion N n)
        (Set.subset_univ _) hsol (hψ_adm n)
        (fun η hη ↦ quarticCutoff_eq_one_of_mem_closedBall (hR_pos n) hη))
      zero_lt_one (fun n ↦ ?_)
    rw [one_mul]
    have h_int_all : IntegrableOn
        (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ₁ * |v η| ^ p * 1 * φ_seq n η ^ b)
        (wholeDomain N) volume := by
      simpa only [mul_assoc] using hsol.integrableOn_v _ (hψ_adm n)
    have h_eq_En : ∫ η in wholeBallExhaustion N n, W_v η =
        ∫ η in wholeBallExhaustion N n,
          HeisenbergGroupN.koranyiNorm η ^ γ₁ * |v η| ^ p * 1 * φ_seq n η ^ b := by
      refine setIntegral_congr_fun (measurableSet_wholeBallExhaustion N n) fun η hη ↦ ?_
      have h1 : φ_seq n η = 1 := quarticCutoff_eq_one_of_mem_closedBall (hR_pos n) hη
      simp [W_v, h1, Real.one_rpow]
    rw [h_eq_En]
    exact (setIntegral_mono_set h_int_all
      (ae_of_all _ fun η ↦
        mul_nonneg (hWv_nn η trivial) (Real.rpow_nonneg (quarticCutoff_nonneg _ _) _))
      (Eventually.of_forall (Set.subset_univ _))).trans (by
        rw [← weightedSolutionIntegral_def]; exact hI_unif n)
  -- Annulus integral tends to 0 by DCT
  have hS_esc : ∀ η ∈ wholeDomain N, ∀ᶠ n in atTop, η ∉ S n := by
    intro η _
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge (HeisenbergGroupN.koranyiNorm η)
    refine (eventually_gt_atTop n₀).mono fun n hn hηS ↦ ?_
    have h2n : (n : ℝ) < R n := by
      dsimp only [R]; exact_mod_cast Nat.lt_two_pow_self (n := n)
    have hlt : (n₀ : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn
    linarith [hηS.1]
  have h_ann_lim := tendsto_annulus_integral_zero MeasurableSet.univ hWv_nn hWv_int hS_meas hS_esc
  -- Coupled annulus refinement shows I(φ_n) → 0
  let C_coup : ℝ := (b ^ 2) ^ (1 + m₁ / q) * CKM1 ^ (m₁ / q) * CKM2
  have hI_coup_le : ∀ n,
      weightedSolutionIntegral (wholeDomain N) p γ₁ v (fun _ ↦ 1) (φ_seq n) b ≤
        C_coup * (∫ η in wholeDomain N ∩ S n, W_v η) ^ (m₁ * m₂ / (p * q)) := by
    intro n
    have hI_c := aPriori_wholeDomain_coupled_I (hS_meas n) hsol hm₁ hq hb
      (contDiff_quarticCutoff (R n)) (quarticCutoff_nonneg (R n)) (quarticCutoff_le_one (R n))
      (hψ_adm n)
      (fun η hg ↦ by_contra fun hnot ↦
        hg (horizGradNorm_quarticCutoff_eq_zero_of_notMem_annulus (hR_pos n) hnot))
      (fun η hl ↦ by_contra fun hnot ↦
        hl (subLaplacian_quarticCutoff_eq_zero_of_notMem_annulus (hR_pos n) hnot))
      (hK₂_int n) (hM₂_int n)
    have hJ_c := aPriori_wholeDomain_coupled_J (hS_meas n) hsol hm₂ hp hb
      (contDiff_quarticCutoff (R n)) (quarticCutoff_nonneg (R n)) (quarticCutoff_le_one (R n))
      (hψ_adm n)
      (fun η hg ↦ by_contra fun hnot ↦
        hg (horizGradNorm_quarticCutoff_eq_zero_of_notMem_annulus (hR_pos n) hnot))
      (fun η hl ↦ by_contra fun hnot ↦
        hl (subLaplacian_quarticCutoff_eq_zero_of_notMem_annulus (hR_pos n) hnot))
      (hK₁_int n) (hM₁_int n)
    let KM1_n := laplacianKernelNorm (wholeDomain N) lam1 γ₁ (fun _ ↦ 1) (φ_seq n) +
      gradSqKernelNorm (wholeDomain N) lam1 γ₁ (fun _ ↦ 1) (φ_seq n)
    let KM2_n := laplacianKernelNorm (wholeDomain N) lam2 γ₂ (fun _ ↦ 1) (φ_seq n) +
      gradSqKernelNorm (wholeDomain N) lam2 γ₂ (fun _ ↦ 1) (φ_seq n)
    have hKM1_nn : 0 ≤ KM1_n :=
      add_nonneg (laplacianKernelNorm_nonneg MeasurableSet.univ lam1 γ₁ (fun _ _ ↦ zero_le_one) _)
        (gradSqKernelNorm_nonneg MeasurableSet.univ lam1 γ₁ (fun _ _ ↦ zero_le_one) _)
    have hKM2_nn : 0 ≤ KM2_n :=
      add_nonneg (laplacianKernelNorm_nonneg MeasurableSet.univ lam2 γ₂ (fun _ _ ↦ zero_le_one) _)
        (gradSqKernelNorm_nonneg MeasurableSet.univ lam2 γ₂ (fun _ _ ↦ zero_le_one) _)
    let I_Sn := weightedSolutionIntegral (wholeDomain N ∩ S n) p γ₁ v (fun _ ↦ 1) (φ_seq n) b
    have hISn_nn : 0 ≤ I_Sn :=
      weightedSolutionIntegral_nonneg (MeasurableSet.univ.inter (hS_meas n)) p γ₁ v
        (fun _ _ ↦ zero_le_one) (fun η _ ↦ quarticCutoff_nonneg (R n) η) b
    have hISn_le_W : I_Sn ≤ ∫ η in wholeDomain N ∩ S n, W_v η := by
      dsimp only [I_Sn]; rw [weightedSolutionIntegral_def]
      have h_int_all : IntegrableOn
          (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ₁ * |v η| ^ p * 1 * φ_seq n η ^ b)
          (wholeDomain N) volume := by
        simpa only [mul_assoc] using hsol.integrableOn_v _ (hψ_adm n)
      refine setIntegral_mono_on_ae (h_int_all.mono_set Set.inter_subset_left)
        (hWv_int.mono_set Set.inter_subset_left) (MeasurableSet.univ.inter (hS_meas n))
        (ae_of_all _ fun η _ ↦ ?_)
      have hpow1 : φ_seq n η ^ b ≤ 1 :=
        Real.rpow_le_one (quarticCutoff_nonneg (R n) η) (quarticCutoff_le_one (R n) η) hb_pos.le
      exact mul_le_of_le_one_right (hWv_nn η trivial) hpow1
    have hJ_pow := Real.rpow_le_rpow
      (weightedSolutionIntegral_nonneg MeasurableSet.univ q γ₂ u
        (fun _ _ ↦ zero_le_one) (fun η _ ↦ quarticCutoff_nonneg (R n) η) b)
      hJ_c (div_pos hm₁ (hm₁.trans hq)).le
    rw [Real.mul_rpow (by positivity) hKM1_nn,
      Real.mul_rpow (sq_nonneg b) (Real.rpow_nonneg hISn_nn _),
      ← Real.rpow_mul hISn_nn] at hJ_pow
    have hKM₁_pow := Real.rpow_le_rpow hKM1_nn (hKM₁_n n) (div_pos hm₁ (hm₁.trans hq)).le
    rw [Real.mul_rpow hCKM1_pos.le (Real.rpow_nonneg (hR_pos n).le _),
      ← Real.rpow_mul (hR_pos n).le] at hKM₁_pow
    have hJ_Sn_le : weightedSolutionIntegral (wholeDomain N ∩ S n) q γ₂ u
        (fun _ ↦ 1) (φ_seq n) b ≤
        weightedSolutionIntegral (wholeDomain N) q γ₂ u (fun _ ↦ 1) (φ_seq n) b := by
      rw [weightedSolutionIntegral_def, weightedSolutionIntegral_def]
      refine setIntegral_mono_set
        (by simpa only [mul_assoc] using hsol.integrableOn_u _ (hψ_adm n))
        (ae_of_all _ fun η ↦ mul_nonneg (mul_nonneg (mul_nonneg
          (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) _)
          (Real.rpow_nonneg (abs_nonneg _) _)) zero_le_one)
          (Real.rpow_nonneg (quarticCutoff_nonneg (R n) η) _))
        (Eventually.of_forall Set.inter_subset_left)
    have hJ_Sn_pow := Real.rpow_le_rpow
      (weightedSolutionIntegral_nonneg (MeasurableSet.univ.inter (hS_meas n))
        q γ₂ u (fun _ _ ↦ zero_le_one) (fun η _ ↦ quarticCutoff_nonneg (R n) η) b)
      hJ_Sn_le (div_pos hm₁ (hm₁.trans hq)).le
    have hISn_pow := Real.rpow_le_rpow hISn_nn hISn_le_W
      (div_pos (mul_pos hm₁ hm₂) (mul_pos (hm₂.trans hp) (hm₁.trans hq))).le
    have hR_sig : R n ^ sigmaI1 (homDim N) p q m₁ m₂ γ₁ γ₂ ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hR_ge1 n) hsigma
    calc weightedSolutionIntegral (wholeDomain N) p γ₁ v (fun _ ↦ 1) (φ_seq n) b
        ≤ b ^ 2 * weightedSolutionIntegral (wholeDomain N) q γ₂ u (fun _ ↦ 1) (φ_seq n) b ^
            (m₁ / q) * KM2_n :=
          hI_c.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hJ_Sn_pow (sq_nonneg b)) hKM2_nn)
      _ ≤ b ^ 2 * ((b ^ 2) ^ (m₁ / q) * I_Sn ^ (m₂ / p * (m₁ / q)) * KM1_n ^ (m₁ / q)) *
            (CKM2 * R n ^ (((1 - lam2) * γ₂ + homDim N) / lam2 - 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hJ_pow (sq_nonneg b)) (hKM₂_n n) hKM2_nn
            (mul_nonneg (sq_nonneg b)
              (mul_nonneg (mul_nonneg (Real.rpow_nonneg (sq_nonneg b) _)
                (Real.rpow_nonneg hISn_nn _))
                (Real.rpow_nonneg hKM1_nn _)))
      _ ≤ b ^ 2 * ((b ^ 2) ^ (m₁ / q) * I_Sn ^ (m₂ / p * (m₁ / q)) *
            (CKM1 ^ (m₁ / q) * R n ^ ((((1 - lam1) * γ₁ + homDim N) / lam1 - 2) * (m₁ / q)))) *
            (CKM2 * R n ^ (((1 - lam2) * γ₂ + homDim N) / lam2 - 2)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg b))
            (by positivity)
          exact mul_le_mul_of_nonneg_left hKM₁_pow (by positivity)
      _ = C_coup * I_Sn ^ (m₁ * m₂ / (p * q)) * R n ^ sigmaI1 (homDim N) p q m₁ m₂ γ₁ γ₂ := by
          have hexp_m : m₂ / p * (m₁ / q) = m₁ * m₂ / (p * q) := by ring
          rw [hexp_m]
          dsimp only [C_coup]
          calc b ^ 2 * ((b ^ 2) ^ (m₁ / q) * I_Sn ^ (m₁ * m₂ / (p * q)) *
                  (CKM1 ^ (m₁ / q) *
                    R n ^ ((((1 - lam1) * γ₁ + homDim N) / lam1 - 2) * (m₁ / q)))) *
                  (CKM2 * R n ^ (((1 - lam2) * γ₂ + homDim N) / lam2 - 2))
              = ((b ^ 2) * (b ^ 2) ^ (m₁ / q)) * CKM1 ^ (m₁ / q) * CKM2 *
                  I_Sn ^ (m₁ * m₂ / (p * q)) *
                  (R n ^ ((((1 - lam1) * γ₁ + homDim N) / lam1 - 2) * (m₁ / q)) *
                    R n ^ (((1 - lam2) * γ₂ + homDim N) / lam2 - 2)) := by ring
            _ = (b ^ 2) ^ (1 + m₁ / q) * CKM1 ^ (m₁ / q) * CKM2 *
                  I_Sn ^ (m₁ * m₂ / (p * q)) * R n ^ sigmaI1 (homDim N) p q m₁ m₂ γ₁ γ₂ := by
                rw [Real.rpow_add (sq_pos_of_pos hb_pos), Real.rpow_one,
                  ← Real.rpow_add (hR_pos n),
                  show lam1 = conjugateExp1 p m₂ from rfl, show lam2 = conjugateExp2 q m₁ from rfl,
                  mul_comm _ (m₁ / q), scalingExponent_I1 hm₁ hm₂ hp hq]
      _ ≤ C_coup * I_Sn ^ (m₁ * m₂ / (p * q)) :=
          mul_le_of_le_one_right (by positivity) hR_sig
      _ ≤ C_coup * (∫ η in wholeDomain N ∩ S n, W_v η) ^ (m₁ * m₂ / (p * q)) :=
          mul_le_mul_of_nonneg_left hISn_pow (by positivity)
  have h_rhs_tendsto : Tendsto
      (fun n ↦ C_coup * (∫ η in wholeDomain N ∩ S n, W_v η) ^ (m₁ * m₂ / (p * q)))
      atTop (𝓝 0) := by
    have hp_pos : 0 < m₁ * m₂ / (p * q) :=
      div_pos (mul_pos hm₁ hm₂) (mul_pos (hm₂.trans hp) (hm₁.trans hq))
    have h0 : (0 : ℝ) = C_coup * (0 : ℝ) ^ (m₁ * m₂ / (p * q)) := by
      rw [Real.zero_rpow hp_pos.ne', mul_zero]
    rw [h0]
    exact (h_ann_lim.rpow_const (Or.inr hp_pos.le)).const_mul C_coup
  have hI_tendsto : Tendsto
      (fun n ↦ weightedSolutionIntegral (wholeDomain N) p γ₁ v (fun _ ↦ 1) (φ_seq n) b)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rhs_tendsto
      (fun n ↦ weightedSolutionIntegral_nonneg MeasurableSet.univ p γ₁ v (fun _ _ ↦ zero_le_one)
        (fun η _ ↦ quarticCutoff_nonneg (R n) η) b)
      hI_coup_le
  exact sigmaI1_case_implies_wholeDomain_vanishing hsol hm₁ hq hm₂ hp hb3
    φ_seq (fun n ↦ contDiff_quarticCutoff (R n)) (fun n ↦ quarticCutoff_nonneg (R n))
    (fun n ↦ hasCompactSupport_quarticCutoff (hR_pos n))
    (fun n η hη ↦ quarticCutoff_eq_one_of_mem_closedBall (hR_pos n) hη) hI_tendsto

/-- **First proof of Theorem 1.1 (`\label{thm1}`, Section 3)**: nonexistence of non-trivial
weak solutions (including sign-changing solutions) on $\Omega_1 = \mathbf{H}_N$ when
$Q \le \Lambda$, proved via the quartic radial cutoff test function
$\varphi_R(\eta) = \phi((\|x\|^4 + \|y\|^4 + \tau^2)/R^4)$ (`\eqref{1-2}`–`\eqref{1-5}`). -/
theorem liouville_wholeDomain_of_quarticCutoff
    {u v : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ : ℝ}
    (hsol : IsWeakSolution (wholeDomain N) p q m₁ m₂ γ₁ γ₂ u v)
    (hm₁ : 0 < m₁) (hq : m₁ < q) (hm₂ : 0 < m₂) (hp : m₂ < p)
    (hQ : homDim N ≤ criticalExp p q m₁ m₂ γ₁ γ₂) :
    u =ᵐ[volume.restrict (wholeDomain N)] 0 ∧ v =ᵐ[volume.restrict (wholeDomain N)] 0 := by
  rcases (sigmaI1_le_zero_or_sigmaJ1_le_zero_iff hm₁ hm₂ hp hq).mpr hQ with h1 | h2
  · exact liouville_wholeDomain_of_quarticCutoff_sigmaI1 hsol hm₁ hq hm₂ hp h1
  · have hsol_swap : IsWeakSolution (wholeDomain N) q p m₂ m₁ γ₂ γ₁ v u :=
      { u_mem := hsol.v_mem, v_mem := hsol.u_mem,
        integrableOn_v := hsol.integrableOn_u, integrableOn_u := hsol.integrableOn_v,
        integrableOn_um1 := hsol.integrableOn_vm2, integrableOn_vm2 := hsol.integrableOn_um1,
        ineq₁ := hsol.ineq₂, ineq₂ := hsol.ineq₁ }
    have hsigma_swap : sigmaI1 (homDim N) q p m₂ m₁ γ₂ γ₁ ≤ 0 := by
      have hsig_eq : sigmaI1 (homDim N) q p m₂ m₁ γ₂ γ₁ = sigmaJ1 (homDim N) p q m₁ m₂ γ₁ γ₂ := by
        simp only [sigmaI1_def, sigmaJ1_def]; ring
      rw [hsig_eq]; exact h2
    obtain ⟨hv0, hu0⟩ := liouville_wholeDomain_of_quarticCutoff_sigmaI1
      hsol_swap hm₂ hp hm₁ hq hsigma_swap
    exact ⟨hu0, hv0⟩

/-! ### Proof 3 of Theorem 1.1: Cesàro Dyadic Sum Cutoff (`\eqref{1-16}`–`\eqref{1-17}`) -/

private theorem liouville_wholeDomain_of_cesaroDyadicCutoff_sigmaI1
    {u v : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ : ℝ}
    (hsol : IsWeakSolution (wholeDomain N) p q m₁ m₂ γ₁ γ₂ u v)
    (hm₁ : 0 < m₁) (hq : m₁ < q) (hm₂ : 0 < m₂) (hp : m₂ < p)
    (hβ₁ : (1 - conjugateExp1 p m₂) * γ₁ - 2 * conjugateExp1 p m₂ + homDim N ≤ 0)
    (hβ₂ : (1 - conjugateExp2 q m₁) * γ₂ - 2 * conjugateExp2 q m₁ + homDim N ≤ 0)
    (hsigma : sigmaI1 (homDim N) p q m₁ m₂ γ₁ γ₂ ≤ 0) :
    u =ᵐ[volume.restrict (wholeDomain N)] 0 ∧ v =ᵐ[volume.restrict (wholeDomain N)] 0 := by
  let lam1 := conjugateExp1 p m₂
  let lam2 := conjugateExp2 q m₁
  have hlam1_pos : 0 < lam1 := by linarith [one_lt_conjugateExp1 hm₂ hp]
  have hlam2_pos : 0 < lam2 := by linarith [one_lt_conjugateExp2 hm₁ hq]
  let b : ℝ := 2 * max lam1 lam2 + 3
  have hb : 2 * max lam1 lam2 + 3 ≤ b := le_rfl
  have hb3 : 3 ≤ b := by dsimp only [b]; linarith [le_max_left lam1 lam2]
  obtain ⟨CK1, hCK1_pos, hCK1⟩ := cesaroDyadicCutoff_K_le (N := N) hlam1_pos hβ₁
  obtain ⟨CM1, hCM1_pos, hCM1⟩ := cesaroDyadicCutoff_M_le (N := N) hlam1_pos hβ₁
  obtain ⟨CK2, hCK2_pos, hCK2⟩ := cesaroDyadicCutoff_K_le (N := N) hlam2_pos hβ₂
  obtain ⟨CM2, hCM2_pos, hCM2⟩ := cesaroDyadicCutoff_M_le (N := N) hlam2_pos hβ₂
  let CKM1 : ℝ := CK1 + CM1
  let CKM2 : ℝ := CK2 + CM2
  have hCKM1_pos : 0 < CKM1 := add_pos hCK1_pos hCM1_pos
  have hCKM2_pos : 0 < CKM2 := add_pos hCK2_pos hCM2_pos
  let φ_seq : ℕ → HeisenbergGroupN N → ℝ := fun n ↦ cesaroDyadicCutoff (n + 1)
  have hφ_supp : ∀ n, HasCompactSupport (φ_seq n) := fun n ↦
    (isCompact_closedBall_one ((2 : ℝ) ^ (2 * (n + 1)))).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun _ hη ↦ by_contra fun hnot ↦
        hη (cesaroDyadicCutoff_eq_zero_of_notMem_closedBall hnot)) isClosed_closedBall)
  have h_sub_pos : 0 < 1 - m₁ * m₂ / (p * q) := one_sub_mul_div_pos hm₁ hm₂ hp hq
  let C_base : ℝ := (b ^ 2) ^ (1 + m₁ / q) * CKM1 ^ (m₁ / q) * CKM2
  let exp_n : ℝ := (-1 + 1 / lam1) * (m₁ / q) + (-1 + 1 / lam2)
  have hexp_n_eq : exp_n = -(m₁ * (p + m₂) / (p * q)) := by
    dsimp only [exp_n, lam1, lam2]
    rw [conjugateExp1_def, conjugateExp2_def]
    have hp0 : p ≠ 0 := (hm₂.trans hp).ne'
    have hq0 : q ≠ 0 := (hm₁.trans hq).ne'
    field_simp; ring
  have hexp_n_neg : exp_n < 0 := by
    rw [hexp_n_eq]
    exact neg_lt_zero.mpr (div_pos (mul_pos hm₁ (by linarith))
      (mul_pos (hm₂.trans hp) (hm₁.trans hq)))
  have hI_le : ∀ n,
      weightedSolutionIntegral (wholeDomain N) p γ₁ v (fun _ ↦ 1) (φ_seq n) b ≤
        (C_base * ((n + 1 : ℕ) : ℝ) ^ exp_n) ^ (1 / (1 - m₁ * m₂ / (p * q))) := by
    intro n
    have hn1 : 1 ≤ n + 1 := by omega
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hK₁_int : IntegrableOn
        (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp1 p m₂) * γ₁) *
          |HeisenbergGroupN.subLaplacian (φ_seq n) η| ^ conjugateExp1 p m₂)
        (wholeDomain N) volume := by
      simpa only [mul_one] using
        integrableOn_LaplacianKernel_of_compactSupport_outside_ball (f := fun _ ↦ (1 : ℝ))
          (isOpen_wholeDomain N).measurableSet continuous_const
          (contDiff_cesaroDyadicCutoff (n + 1)) (hφ_supp n)
          (pow_pos zero_lt_two (n + 1)) hlam1_pos
          (fun η hη ↦ cesaroDyadicCutoff_eq_one_of_mem_closedBall hn1
            (Metric.mem_closedBall.mpr hη.le))
          γ₁
    have hM₁_int : IntegrableOn
        (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp1 p m₂) * γ₁) *
          horizGradNormSq (φ_seq n) η ^ conjugateExp1 p m₂)
        (wholeDomain N) volume := by
      simpa only [mul_one] using
        integrableOn_gradSqKernel_of_compactSupport_outside_ball (f := fun _ ↦ (1 : ℝ))
          (isOpen_wholeDomain N).measurableSet continuous_const
          (contDiff_cesaroDyadicCutoff (n + 1)) (hφ_supp n)
          (pow_pos zero_lt_two (n + 1)) hlam1_pos
          (fun η hη ↦ cesaroDyadicCutoff_eq_one_of_mem_closedBall hn1
            (Metric.mem_closedBall.mpr hη.le))
          γ₁
    have hK₂_int : IntegrableOn
        (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp2 q m₁) * γ₂) *
          |HeisenbergGroupN.subLaplacian (φ_seq n) η| ^ conjugateExp2 q m₁)
        (wholeDomain N) volume := by
      simpa only [mul_one] using
        integrableOn_LaplacianKernel_of_compactSupport_outside_ball (f := fun _ ↦ (1 : ℝ))
          (isOpen_wholeDomain N).measurableSet continuous_const
          (contDiff_cesaroDyadicCutoff (n + 1)) (hφ_supp n)
          (pow_pos zero_lt_two (n + 1)) hlam2_pos
          (fun η hη ↦ cesaroDyadicCutoff_eq_one_of_mem_closedBall hn1
            (Metric.mem_closedBall.mpr hη.le))
          γ₂
    have hM₂_int : IntegrableOn
        (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp2 q m₁) * γ₂) *
          horizGradNormSq (φ_seq n) η ^ conjugateExp2 q m₁)
        (wholeDomain N) volume := by
      simpa only [mul_one] using
        integrableOn_gradSqKernel_of_compactSupport_outside_ball (f := fun _ ↦ (1 : ℝ))
          (isOpen_wholeDomain N).measurableSet continuous_const
          (contDiff_cesaroDyadicCutoff (n + 1)) (hφ_supp n)
          (pow_pos zero_lt_two (n + 1)) hlam2_pos
          (fun η hη ↦ cesaroDyadicCutoff_eq_one_of_mem_closedBall hn1
            (Metric.mem_closedBall.mpr hη.le))
          γ₂
    have hap := aPriori_wholeDomain hsol hm₁ hq hm₂ hp hb
      (contDiff_cesaroDyadicCutoff (n + 1)) (cesaroDyadicCutoff_nonneg (n + 1))
      (cesaroDyadicCutoff_le_one (n + 1)) (hφ_supp n) hK₁_int hM₁_int hK₂_int hM₂_int
    have hKM₁_n : laplacianKernelNorm (wholeDomain N) lam1 γ₁ (fun _ ↦ 1) (φ_seq n) +
        gradSqKernelNorm (wholeDomain N) lam1 γ₁ (fun _ ↦ 1) (φ_seq n) ≤
        CKM1 * ((n + 1 : ℕ) : ℝ) ^ (-1 + 1 / lam1) *
          (2 : ℝ) ^ ((((1 - lam1) * γ₁ + homDim N) / lam1 - 2) * ((n + 1 : ℕ) : ℝ)) := by
      rw [laplacianKernelNorm_def, gradSqKernelNorm_def]
      exact (add_le_add (hCK1 (n + 1) hn1) (hCM1 (n + 1) hn1)).trans_eq (by dsimp [CKM1]; ring)
    have hKM₂_n : laplacianKernelNorm (wholeDomain N) lam2 γ₂ (fun _ ↦ 1) (φ_seq n) +
        gradSqKernelNorm (wholeDomain N) lam2 γ₂ (fun _ ↦ 1) (φ_seq n) ≤
        CKM2 * ((n + 1 : ℕ) : ℝ) ^ (-1 + 1 / lam2) *
          (2 : ℝ) ^ ((((1 - lam2) * γ₂ + homDim N) / lam2 - 2) * ((n + 1 : ℕ) : ℝ)) := by
      rw [laplacianKernelNorm_def, gradSqKernelNorm_def]
      exact (add_le_add (hCK2 (n + 1) hn1) (hCM2 (n + 1) hn1)).trans_eq (by dsimp [CKM2]; ring)
    have hKM1_nn : 0 ≤ laplacianKernelNorm (wholeDomain N) lam1 γ₁ (fun _ ↦ 1) (φ_seq n) +
        gradSqKernelNorm (wholeDomain N) lam1 γ₁ (fun _ ↦ 1) (φ_seq n) :=
      add_nonneg (laplacianKernelNorm_nonneg MeasurableSet.univ lam1 γ₁ (fun _ _ ↦ zero_le_one) _)
        (gradSqKernelNorm_nonneg MeasurableSet.univ lam1 γ₁ (fun _ _ ↦ zero_le_one) _)
    have hKM2_nn : 0 ≤ laplacianKernelNorm (wholeDomain N) lam2 γ₂ (fun _ ↦ 1) (φ_seq n) +
        gradSqKernelNorm (wholeDomain N) lam2 γ₂ (fun _ ↦ 1) (φ_seq n) :=
      add_nonneg (laplacianKernelNorm_nonneg MeasurableSet.univ lam2 γ₂ (fun _ _ ↦ zero_le_one) _)
        (gradSqKernelNorm_nonneg MeasurableSet.univ lam2 γ₂ (fun _ _ ↦ zero_le_one) _)
    have hpow1 := Real.rpow_le_rpow hKM1_nn hKM₁_n (div_pos hm₁ (hm₁.trans hq)).le
    rw [Real.mul_rpow (mul_nonneg hCKM1_pos.le (Real.rpow_nonneg hn_pos.le _))
        (Real.rpow_nonneg zero_le_two _),
      Real.mul_rpow hCKM1_pos.le (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul zero_le_two] at hpow1
    have h2_sig : (2 : ℝ) ^ (sigmaI1 (homDim N) p q m₁ m₂ γ₁ γ₂ * ((n + 1 : ℕ) : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two
        (mul_nonpos_of_nonpos_of_nonneg hsigma hn_pos.le)
    have hprod : (b ^ 2) ^ (1 + m₁ / q) *
        (laplacianKernelNorm (wholeDomain N) lam1 γ₁ (fun _ ↦ 1) (φ_seq n) +
          gradSqKernelNorm (wholeDomain N) lam1 γ₁ (fun _ ↦ 1) (φ_seq n)) ^ (m₁ / q) *
        (laplacianKernelNorm (wholeDomain N) lam2 γ₂ (fun _ ↦ 1) (φ_seq n) +
          gradSqKernelNorm (wholeDomain N) lam2 γ₂ (fun _ ↦ 1) (φ_seq n)) ≤
        C_base * ((n + 1 : ℕ) : ℝ) ^ exp_n := by
      calc (b ^ 2) ^ (1 + m₁ / q) *
              (laplacianKernelNorm (wholeDomain N) lam1 γ₁ (fun _ ↦ 1) (φ_seq n) +
                gradSqKernelNorm (wholeDomain N) lam1 γ₁ (fun _ ↦ 1) (φ_seq n)) ^ (m₁ / q) *
              (laplacianKernelNorm (wholeDomain N) lam2 γ₂ (fun _ ↦ 1) (φ_seq n) +
                gradSqKernelNorm (wholeDomain N) lam2 γ₂ (fun _ ↦ 1) (φ_seq n))
          ≤ (b ^ 2) ^ (1 + m₁ / q) *
              (CKM1 ^ (m₁ / q) * ((n + 1 : ℕ) : ℝ) ^ ((-1 + 1 / lam1) * (m₁ / q)) *
                (2 : ℝ) ^ ((((1 - lam1) * γ₁ + homDim N) / lam1 - 2) *
                  ((n + 1 : ℕ) : ℝ) * (m₁ / q))) *
              (CKM2 * ((n + 1 : ℕ) : ℝ) ^ (-1 + 1 / lam2) *
                (2 : ℝ) ^ ((((1 - lam2) * γ₂ + homDim N) / lam2 - 2) * ((n + 1 : ℕ) : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow1 (by positivity)) hKM₂_n hKM2_nn
              (by positivity)
        _ = C_base *
              (((n + 1 : ℕ) : ℝ) ^ ((-1 + 1 / lam1) * (m₁ / q)) *
                ((n + 1 : ℕ) : ℝ) ^ (-1 + 1 / lam2)) *
              ((2 : ℝ) ^ ((((1 - lam1) * γ₁ + homDim N) / lam1 - 2) *
                  ((n + 1 : ℕ) : ℝ) * (m₁ / q)) *
                (2 : ℝ) ^ ((((1 - lam2) * γ₂ + homDim N) / lam2 - 2) * ((n + 1 : ℕ) : ℝ))) := by
            dsimp only [C_base]; ring
        _ = C_base * ((n + 1 : ℕ) : ℝ) ^ exp_n *
              (2 : ℝ) ^ (sigmaI1 (homDim N) p q m₁ m₂ γ₁ γ₂ * ((n + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add zero_lt_two]
            have hexp2 :
                (((1 - lam1) * γ₁ + homDim N) / lam1 - 2) * ((n + 1 : ℕ) : ℝ) * (m₁ / q) +
                  (((1 - lam2) * γ₂ + homDim N) / lam2 - 2) * ((n + 1 : ℕ) : ℝ) =
                sigmaI1 (homDim N) p q m₁ m₂ γ₁ γ₂ * ((n + 1 : ℕ) : ℝ) := by
              have hsc := scalingExponent_I1 (Q := homDim N) (γ₁ := γ₁) (γ₂ := γ₂) hm₁ hm₂ hp hq
              calc (((1 - lam1) * γ₁ + homDim N) / lam1 - 2) * ((n + 1 : ℕ) : ℝ) * (m₁ / q) +
                    (((1 - lam2) * γ₂ + homDim N) / lam2 - 2) * ((n + 1 : ℕ) : ℝ)
                  = ((m₁ / q) * (((1 - conjugateExp1 p m₂) * γ₁ + homDim N) /
                      conjugateExp1 p m₂ - 2) + (((1 - conjugateExp2 q m₁) * γ₂ + homDim N) /
                      conjugateExp2 q m₁ - 2)) * ((n + 1 : ℕ) : ℝ) := by
                    dsimp only [lam1, lam2]; ring
                _ = sigmaI1 (homDim N) p q m₁ m₂ γ₁ γ₂ * ((n + 1 : ℕ) : ℝ) := by rw [hsc]
            rw [hexp2]
        _ ≤ C_base * ((n + 1 : ℕ) : ℝ) ^ exp_n :=
            mul_le_of_le_one_right (by positivity) h2_sig
    have hI_pow := hap.1.trans hprod
    have hI_nn : 0 ≤ weightedSolutionIntegral (wholeDomain N) p γ₁ v (fun _ ↦ 1) (φ_seq n) b :=
      weightedSolutionIntegral_nonneg MeasurableSet.univ p γ₁ v (fun _ _ ↦ zero_le_one)
        (fun η _ ↦ cesaroDyadicCutoff_nonneg (n + 1) η) b
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hI_nn _) hI_pow
      (one_div_nonneg.mpr h_sub_pos.le)
    rwa [← Real.rpow_mul hI_nn, mul_one_div_cancel h_sub_pos.ne', Real.rpow_one] at hrpow
  have h_rhs_tendsto : Tendsto
      (fun n : ℕ ↦ (C_base * ((n + 1 : ℕ) : ℝ) ^ exp_n) ^ (1 / (1 - m₁ * m₂ / (p * q))))
      atTop (𝓝 0) := by
    have h_nat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have h_rpow : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ exp_n) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_neg] using
        (tendsto_rpow_neg_atTop (neg_pos.mpr hexp_n_neg)).comp h_nat
    have h_mul : Tendsto (fun n : ℕ ↦ C_base * ((n + 1 : ℕ) : ℝ) ^ exp_n) atTop (𝓝 0) := by
      simpa using h_rpow.const_mul C_base
    have h0 : (0 : ℝ) = (0 : ℝ) ^ (1 / (1 - m₁ * m₂ / (p * q))) := by
      rw [Real.zero_rpow (one_div_ne_zero h_sub_pos.ne')]
    rw [h0]
    exact h_mul.rpow_const (Or.inr (one_div_nonneg.mpr h_sub_pos.le))
  have hI_tendsto : Tendsto
      (fun n ↦ weightedSolutionIntegral (wholeDomain N) p γ₁ v (fun _ ↦ 1) (φ_seq n) b)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rhs_tendsto
      (fun n ↦ weightedSolutionIntegral_nonneg MeasurableSet.univ p γ₁ v (fun _ _ ↦ zero_le_one)
        (fun η _ ↦ cesaroDyadicCutoff_nonneg (n + 1) η) b)
      hI_le
  exact sigmaI1_case_implies_wholeDomain_vanishing hsol hm₁ hq hm₂ hp hb3
    φ_seq (fun n ↦ contDiff_cesaroDyadicCutoff (n + 1))
    (fun n ↦ cesaroDyadicCutoff_nonneg (n + 1)) hφ_supp
    (fun n η hη ↦ cesaroDyadicCutoff_eq_one_of_mem_closedBall (by omega)
      ((monotone_wholeBallExhaustion N (Nat.le_succ n)) hη))
    hI_tendsto

/-- **Third proof of Theorem 1.1 (`\label{thm1}`, Section 3)**: nonexistence of non-trivial
weak solutions (including sign-changing solutions) on $\Omega_1 = \mathbf{H}_N$ when
$Q \le \Lambda$ and both individual dyadic scaling exponents $\beta_1, \beta_2 \le 0$ (required to
repair the geometric-series bound in `\eqref{1-16}`; see `README.md#formalization-notes`), proved
via the Cesàro dyadic
sum cutoff test function
$\varphi^{(3)}_n(\eta) = \frac{1}{n} \sum_{k=n+1}^{2n} \varphi_{2^{k-1}}(\eta)$
(`\eqref{1-16}`–`\eqref{1-17}`). -/
theorem liouville_wholeDomain_of_cesaroDyadicCutoff
    {u v : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ : ℝ}
    (hsol : IsWeakSolution (wholeDomain N) p q m₁ m₂ γ₁ γ₂ u v)
    (hm₁ : 0 < m₁) (hq : m₁ < q) (hm₂ : 0 < m₂) (hp : m₂ < p)
    (hβ₁ : (1 - conjugateExp1 p m₂) * γ₁ - 2 * conjugateExp1 p m₂ + homDim N ≤ 0)
    (hβ₂ : (1 - conjugateExp2 q m₁) * γ₂ - 2 * conjugateExp2 q m₁ + homDim N ≤ 0)
    (hQ : homDim N ≤ criticalExp p q m₁ m₂ γ₁ γ₂) :
    u =ᵐ[volume.restrict (wholeDomain N)] 0 ∧ v =ᵐ[volume.restrict (wholeDomain N)] 0 := by
  rcases (sigmaI1_le_zero_or_sigmaJ1_le_zero_iff hm₁ hm₂ hp hq).mpr hQ with h1 | h2
  · exact liouville_wholeDomain_of_cesaroDyadicCutoff_sigmaI1 hsol hm₁ hq hm₂ hp hβ₁ hβ₂ h1
  · have hsol_swap : IsWeakSolution (wholeDomain N) q p m₂ m₁ γ₂ γ₁ v u :=
      { u_mem := hsol.v_mem, v_mem := hsol.u_mem,
        integrableOn_v := hsol.integrableOn_u, integrableOn_u := hsol.integrableOn_v,
        integrableOn_um1 := hsol.integrableOn_vm2, integrableOn_vm2 := hsol.integrableOn_um1,
        ineq₁ := hsol.ineq₂, ineq₂ := hsol.ineq₁ }
    have hsigma_swap : sigmaI1 (homDim N) q p m₂ m₁ γ₂ γ₁ ≤ 0 := by
      have hsig_eq : sigmaI1 (homDim N) q p m₂ m₁ γ₂ γ₁ = sigmaJ1 (homDim N) p q m₁ m₂ γ₁ γ₂ := by
        simp only [sigmaI1_def, sigmaJ1_def]; ring
      rw [hsig_eq]; exact h2
    obtain ⟨hv0, hu0⟩ := liouville_wholeDomain_of_cesaroDyadicCutoff_sigmaI1
      hsol_swap hm₂ hp hm₁ hq hβ₂ hβ₁ hsigma_swap
    exact ⟨hu0, hv0⟩

/-! ### Theorem 1.1 (`\label{thm1}`) — Main Whole-Space Liouville Statements -/

/-- **Theorem 1.1 (`\label{thm1}`)**: Let $p > m_2 > 0$, $q > m_1 > 0$, and $Q \le \Lambda$. Then
the quasilinear elliptic system
$$\begin{cases}
  \Delta_{\mathrm{H}} u^{m_1} + |\eta|_{\mathrm{H}}^{\gamma_1} |v|^p \le 0, \\
  \Delta_{\mathrm{H}} v^{m_2} + |\eta|_{\mathrm{H}}^{\gamma_2} |u|^q \le 0
\end{cases}$$
admits no non-trivial weak solution $(u, v)$ (including sign-changing solutions) on
$\Omega_1 = \mathbf{H}_N$ (`u =ᵐ[volume] 0` and `v =ᵐ[volume] 0`). -/
theorem liouville_wholeDomain
    {u v : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ : ℝ}
    (hsol : IsWeakSolution (wholeDomain N) p q m₁ m₂ γ₁ γ₂ u v)
    (hm₁ : 0 < m₁) (hq : m₁ < q) (hm₂ : 0 < m₂) (hp : m₂ < p)
    (hQ : homDim N ≤ criticalExp p q m₁ m₂ γ₁ γ₂) :
    u =ᵐ[volume.restrict (wholeDomain N)] 0 ∧ v =ᵐ[volume.restrict (wholeDomain N)] 0 :=
  liouville_wholeDomain_of_quarticCutoff hsol hm₁ hq hm₂ hp hQ

/-- Exact paper-hypothesis form of Theorem 1.1 (`\label{thm1}`, `\eqref{Q-1}`) including
$\gamma_1, \gamma_2 > -2$ (without any positivity assumption on $u$ or $v$). -/
theorem liouville_wholeDomain_with_gamma_hyp
    {u v : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ : ℝ}
    (hsol : IsWeakSolution (wholeDomain N) p q m₁ m₂ γ₁ γ₂ u v)
    (hm₁ : 0 < m₁) (hq : m₁ < q) (hm₂ : 0 < m₂) (hp : m₂ < p)
    (_hγ₁ : -2 < γ₁) (_hγ₂ : -2 < γ₂)
    (hQ : homDim N ≤ criticalExp p q m₁ m₂ γ₁ γ₂) :
    u =ᵐ[volume.restrict (wholeDomain N)] 0 ∧ v =ᵐ[volume.restrict (wholeDomain N)] 0 :=
  liouville_wholeDomain hsol hm₁ hq hm₂ hp hQ

/-- Pointwise corollary of Theorem 1.1 for continuous weak solutions on $\mathbf{H}_N$:
every continuous weak solution (including sign-changing solutions) satisfies $u(\eta) = 0$ and
$v(\eta) = 0$ for all $\eta \in \mathbf{H}_N$. -/
theorem liouville_wholeDomain_of_continuous
    {u v : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ : ℝ}
    (hsol : IsWeakSolution (wholeDomain N) p q m₁ m₂ γ₁ γ₂ u v)
    (hm₁ : 0 < m₁) (hq : m₁ < q) (hm₂ : 0 < m₂) (hp : m₂ < p)
    (hQ : homDim N ≤ criticalExp p q m₁ m₂ γ₁ γ₂)
    (hu_cont : Continuous u) (hv_cont : Continuous v) :
    ∀ η : HeisenbergGroupN N, u η = 0 ∧ v η = 0 := by
  obtain ⟨hu0, hv0⟩ := liouville_wholeDomain hsol hm₁ hq hm₂ hp hQ
  intro η
  exact ⟨eqOn_zero_of_continuousOn_ae_eq_zero (isOpen_wholeDomain N) hu_cont.continuousOn hu0 η
      trivial,
    eqOn_zero_of_continuousOn_ae_eq_zero (isOpen_wholeDomain N) hv_cont.continuousOn hv0 η
      trivial⟩

end WholeSpaceProofs

end Papers.arxiv_2106_01724
