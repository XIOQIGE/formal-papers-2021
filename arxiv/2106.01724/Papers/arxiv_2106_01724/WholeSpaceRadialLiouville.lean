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
public import Papers.arxiv_2106_01724.ExhaustionTools
public import Papers.arxiv_2106_01724.RadialDecayCutoff
public import Papers.arxiv_2106_01724.SubLaplacianCalculus

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Whole-Space Liouville Theorem via Radial Power-Decay Cutoffs (Section 3, Second Proof)

This module proves Theorem 1.1 (`\label{thm1}`, Section 3 of `arXiv:2106.01724`) on
$\Omega_1 = \mathbf{H}_N$ (`wholeDomain N`) via the second test-function construction from the
paper, using the radial power-decay cutoff family
$\varphi_{R,k}(\eta) = \omega(\eta)\xi_k(\eta)$ (`\eqref{1-6}`–`\eqref{1-15}`) with
$\delta = \max\bigl(0, \max_j \frac{\Lambda + (1 - \lambda_j)\gamma_j}{\lambda_j} - 1\bigr)$
and $k_n = n + 1$, $R_n = 2^{n+1}$.

## Main declarations

- `liouville_wholeDomain_of_radialDecayCutoff`: second proof of Theorem 1.1 (`\label{thm1}`) on
  $\Omega_1 = \mathbf{H}_N$.

## Source correspondence

* `main.tex` (`arXiv:2106.01724`):
  * Section 3 (`\eqref{1-6}`–`\eqref{1-15}`): `liouville_wholeDomain_of_radialDecayCutoff`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_01724

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

section RadialDecayProof

variable {N : ℕ}

private theorem radialDecayCutoff_le_four_rpow (R : ℝ) (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (η : HeisenbergGroupN N) :
    radialDecayCutoff R k δ η ≤ (4 : ℝ) ^ δ := by
  rw [radialDecayCutoff_def, smoothDecayProfile_def]
  have h1 : unitCutoff (2 * (HeisenbergGroupN.koranyiNorm η / R)) ≤ 1 := unitCutoff_le_one _
  have h2 : 0 ≤ 1 - unitCutoff (2 * (HeisenbergGroupN.koranyiNorm η / R)) := sub_nonneg.mpr h1
  have hmax : (1 / 4 : ℝ) ≤ max (HeisenbergGroupN.koranyiNorm η / R) (1 / 4) := le_max_right _ _
  have hrpow : max (HeisenbergGroupN.koranyiNorm η / R) (1 / 4) ^ (-δ) ≤ (4 : ℝ) ^ δ := by
    have h := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 4) hmax (neg_nonpos.mpr hδ)
    refine h.trans_eq ?_
    rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), neg_neg]
  have hprof_nn : 0 ≤ unitCutoff (2 * (HeisenbergGroupN.koranyiNorm η / R)) +
      (1 - unitCutoff (2 * (HeisenbergGroupN.koranyiNorm η / R))) *
        max (HeisenbergGroupN.koranyiNorm η / R) (1 / 4) ^ (-δ) :=
    add_nonneg (unitCutoff_nonneg _) (mul_nonneg h2 (Real.rpow_nonneg (by linarith) _))
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ δ := Real.one_le_rpow (by norm_num) hδ
  have h4_nn : 0 ≤ unitCutoff (2 * (HeisenbergGroupN.koranyiNorm η / R)) +
      (1 - unitCutoff (2 * (HeisenbergGroupN.koranyiNorm η / R))) * (4 : ℝ) ^ δ :=
    add_nonneg (unitCutoff_nonneg _) (mul_nonneg h2 (by positivity))
  calc (unitCutoff (2 * (HeisenbergGroupN.koranyiNorm η / R)) +
          (1 - unitCutoff (2 * (HeisenbergGroupN.koranyiNorm η / R))) *
            max (HeisenbergGroupN.koranyiNorm η / R) (1 / 4) ^ (-δ)) *
        unitCutoff (HeisenbergGroupN.koranyiNorm η / ((k : ℝ) * R))
      ≤ (unitCutoff (2 * (HeisenbergGroupN.koranyiNorm η / R)) +
          (1 - unitCutoff (2 * (HeisenbergGroupN.koranyiNorm η / R))) * (4 : ℝ) ^ δ) * 1 :=
        mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left hrpow h2))
          (unitCutoff_le_one _) (unitCutoff_nonneg _) h4_nn
    _ ≤ unitCutoff (2 * (HeisenbergGroupN.koranyiNorm η / R)) * (4 : ℝ) ^ δ +
          (1 - unitCutoff (2 * (HeisenbergGroupN.koranyiNorm η / R))) * (4 : ℝ) ^ δ := by
        nlinarith [unitCutoff_nonneg (2 * (HeisenbergGroupN.koranyiNorm η / R))]
    _ = (4 : ℝ) ^ δ := by ring

private theorem subLaplacian_eq_zero_of_eventuallyEq_const {c : ℝ}
    {φ : HeisenbergGroupN N → ℝ} {η : HeisenbergGroupN N} (hev : φ =ᶠ[𝓝 η] fun _ ↦ c) :
    HeisenbergGroupN.subLaplacian φ η = 0 := by
  have hX_ev : ∀ j : Fin N, HeisenbergGroupN.leftFieldX j φ =ᶠ[𝓝 η] 0 := fun j ↦ by
    filter_upwards [eventually_eventually_nhds.mpr hev] with ζ hζ
    rw [HeisenbergGroupN.leftFieldX_def]
    have hcurve : (fun s : ℝ ↦ φ (ζ * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =ᶠ[
        𝓝 (0 : ℝ)] fun _ ↦ c := by
      have h0 : ζ * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩ = ζ := by ext <;> simp
      have hcont : Continuous (fun s : ℝ ↦ ζ * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) := by
        rw [← HeisenbergGroupN.homeomorphProd.comp_continuous_iff]
        have hcomp : HeisenbergGroupN.homeomorphProd ∘
            (fun s : ℝ ↦ ζ * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) =
            fun s : ℝ ↦ (ζ.x + s • EuclideanSpace.single j 1, ζ.y,
              ζ.τ - 2 * inner ℝ (s • EuclideanSpace.single j 1) ζ.y) := by
          ext s <;>
            [simp; simp; (simp only [Function.comp_apply, HeisenbergGroupN.homeomorphProd_apply,
              HeisenbergGroupN.mul_τ, inner_zero_right, zero_sub]; ring)]
        rw [hcomp]; fun_prop
      have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto
      rw [h0] at ht
      exact ht.eventually hζ
    rw [Filter.EventuallyEq.deriv_eq hcurve]; simp
  have hY_ev : ∀ j : Fin N, HeisenbergGroupN.leftFieldY j φ =ᶠ[𝓝 η] 0 := fun j ↦ by
    filter_upwards [eventually_eventually_nhds.mpr hev] with ζ hζ
    rw [HeisenbergGroupN.leftFieldY_def]
    have hcurve : (fun s : ℝ ↦ φ (ζ * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =ᶠ[
        𝓝 (0 : ℝ)] fun _ ↦ c := by
      have h0 : ζ * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩ = ζ := by ext <;> simp
      have hcont : Continuous (fun s : ℝ ↦ ζ * ⟨0, s • EuclideanSpace.single j 1, 0⟩) := by
        rw [← HeisenbergGroupN.homeomorphProd.comp_continuous_iff]
        have hcomp : HeisenbergGroupN.homeomorphProd ∘
            (fun s : ℝ ↦ ζ * ⟨0, s • EuclideanSpace.single j 1, 0⟩) =
            fun s : ℝ ↦ (ζ.x, ζ.y + s • EuclideanSpace.single j 1,
              ζ.τ + 2 * inner ℝ ζ.x (s • EuclideanSpace.single j 1)) := by
          ext s <;>
            [simp; simp; (simp only [Function.comp_apply, HeisenbergGroupN.homeomorphProd_apply,
              HeisenbergGroupN.mul_τ, inner_zero_left, sub_zero]; ring)]
        rw [hcomp]; fun_prop
      have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto
      rw [h0] at ht
      exact ht.eventually hζ
    rw [Filter.EventuallyEq.deriv_eq hcurve]; simp
  rw [HeisenbergGroupN.subLaplacian_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hXX : HeisenbergGroupN.leftFieldX j (HeisenbergGroupN.leftFieldX j φ) η = 0 := by
    rw [HeisenbergGroupN.leftFieldX_def]
    have h0 : η * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩ = η := by ext <;> simp
    have hcont : Continuous (fun s : ℝ ↦ η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) := by
      rw [← HeisenbergGroupN.homeomorphProd.comp_continuous_iff]
      have hcomp : HeisenbergGroupN.homeomorphProd ∘
          (fun s : ℝ ↦ η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) =
          fun s : ℝ ↦ (η.x + s • EuclideanSpace.single j 1, η.y,
            η.τ - 2 * inner ℝ (s • EuclideanSpace.single j 1) η.y) := by
        ext s <;>
          [simp; simp; (simp only [Function.comp_apply, HeisenbergGroupN.homeomorphProd_apply,
            HeisenbergGroupN.mul_τ, inner_zero_right, zero_sub]; ring)]
      rw [hcomp]; fun_prop
    have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto
    rw [h0] at ht
    have hcurve : (fun s : ℝ ↦ HeisenbergGroupN.leftFieldX j φ
        (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =ᶠ[𝓝 (0 : ℝ)] 0 := ht.eventually (hX_ev j)
    rw [Filter.EventuallyEq.deriv_eq hcurve]; simp
  have hYY : HeisenbergGroupN.leftFieldY j (HeisenbergGroupN.leftFieldY j φ) η = 0 := by
    rw [HeisenbergGroupN.leftFieldY_def]
    have h0 : η * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩ = η := by ext <;> simp
    have hcont : Continuous (fun s : ℝ ↦ η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) := by
      rw [← HeisenbergGroupN.homeomorphProd.comp_continuous_iff]
      have hcomp : HeisenbergGroupN.homeomorphProd ∘
          (fun s : ℝ ↦ η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) =
          fun s : ℝ ↦ (η.x, η.y + s • EuclideanSpace.single j 1,
            η.τ + 2 * inner ℝ η.x (s • EuclideanSpace.single j 1)) := by
        ext s <;>
          [simp; simp; (simp only [Function.comp_apply, HeisenbergGroupN.homeomorphProd_apply,
            HeisenbergGroupN.mul_τ, inner_zero_left, sub_zero]; ring)]
      rw [hcomp]; fun_prop
    have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto
    rw [h0] at ht
    have hcurve : (fun s : ℝ ↦ HeisenbergGroupN.leftFieldY j φ
        (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =ᶠ[𝓝 (0 : ℝ)] 0 := ht.eventually (hY_ev j)
    rw [Filter.EventuallyEq.deriv_eq hcurve]; simp
  rw [hXX, hYY, add_zero]

private theorem liouville_wholeDomain_of_radialDecayCutoff_sigmaI1
    {u v : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ : ℝ}
    (hsol : IsWeakSolution (wholeDomain N) p q m₁ m₂ γ₁ γ₂ u v)
    (hm₁ : 0 < m₁) (hq : m₁ < q) (hm₂ : 0 < m₂) (hp : m₂ < p)
    (hQ : homDim N ≤ criticalExp p q m₁ m₂ γ₁ γ₂)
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
  let Λ := criticalExp p q m₁ m₂ γ₁ γ₂
  let δ : ℝ := max 0 (max ((Λ + (1 - lam1) * γ₁) / lam1 - 1) ((Λ + (1 - lam2) * γ₂) / lam2 - 1))
  have hδ_nn : 0 ≤ δ := le_max_left _ _
  have hδ1 : (Λ + (1 - lam1) * γ₁) / lam1 - 2 < δ := by
    have h1 : (Λ + (1 - lam1) * γ₁) / lam1 - 1 ≤ δ :=
      (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hδ2 : (Λ + (1 - lam2) * γ₂) / lam2 - 2 < δ := by
    have h2 : (Λ + (1 - lam2) * γ₂) / lam2 - 1 ≤ δ :=
      (le_max_right _ _).trans (le_max_right _ _)
    linarith
  obtain ⟨CK1, hCK1_pos, hCK1⟩ := radialDecayCutoff_K_le (N := N) hlam1_pos hδ_nn hQ hδ1
  obtain ⟨CK2, hCK2_pos, hCK2⟩ := radialDecayCutoff_K_le (N := N) hlam2_pos hδ_nn hQ hδ2
  obtain ⟨CM1, hCM1_pos, hCM1⟩ := radialDecayCutoff_M_le (N := N) hlam1_pos hδ_nn hQ hδ1
  obtain ⟨CM2, hCM2_pos, hCM2⟩ := radialDecayCutoff_M_le (N := N) hlam2_pos hδ_nn hQ hδ2
  let R : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (n + 1)
  have hR_ge1 : ∀ n, 1 ≤ R n := fun _ ↦ one_le_pow₀ one_le_two
  have hR_pos : ∀ n, 0 < R n := fun _ ↦ pow_pos zero_lt_two _
  let k : ℕ → ℕ := fun n ↦ n + 1
  have hk_ge1 : ∀ n, 1 ≤ k n := fun n ↦ by dsimp only [k]; omega
  let c₀ : ℝ := (4 : ℝ) ^ (-δ)
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (by norm_num) _
  let φ_seq : ℕ → HeisenbergGroupN N → ℝ := fun n η ↦ c₀ * radialDecayCutoff (R n) (k n) δ η
  have hφ_cd : ∀ n, ContDiff ℝ 2 (φ_seq n ∘ HeisenbergGroupN.equivProd.symm) := fun n ↦
    contDiff_const.mul (contDiff_radialDecayCutoff (hR_pos n) (hk_ge1 n) δ)
  have hφ_nn : ∀ n η, 0 ≤ φ_seq n η := fun n η ↦
    mul_nonneg hc₀_pos.le (radialDecayCutoff_nonneg (R n) (k n) δ η)
  have hφ_le1 : ∀ n η, φ_seq n η ≤ 1 := fun n η ↦ by
    calc c₀ * radialDecayCutoff (R n) (k n) δ η
        ≤ (4 : ℝ) ^ (-δ) * (4 : ℝ) ^ δ :=
          mul_le_mul_of_nonneg_left (radialDecayCutoff_le_four_rpow (R n) (k n) hδ_nn η) hc₀_pos.le
      _ = 1 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4), neg_add_cancel, Real.rpow_zero]
  have hφ_supp : ∀ n, HasCompactSupport (φ_seq n) := fun n ↦
    (isAdmissibleTest_radialDecayCutoff (hR_pos n) (hk_ge1 n) δ).2.1.mul_left
  have hφ_const_half : ∀ n, ∀ η ∈ Metric.ball (1 : HeisenbergGroupN N) (R n / 2),
      φ_seq n η = c₀ := by
    intro n η hη
    have hd : dist η 1 < R n / 2 := Metric.mem_ball.mp hη
    have hle : HeisenbergGroupN.koranyiNorm η ≤ R n / 2 :=
      (HeisenbergGroupN.dist_one_right η).symm ▸ hd.le
    simp [φ_seq, radialDecayCutoff_eq_one_of_le_half (hR_pos n) (hk_ge1 n) δ hle]
  have hψ_adm : ∀ n, IsAdmissibleTest (wholeDomain N) (fun η ↦ (1 : ℝ) * φ_seq n η ^ b) := by
    intro n
    simpa only [one_mul] using
      isAdmissibleTest_rpow_wholeDomain (hφ_cd n) (hφ_nn n) (hφ_supp n) hb3
  have hK₁_int : ∀ n, IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp1 p m₂) * γ₁) *
        |HeisenbergGroupN.subLaplacian (φ_seq n) η| ^ conjugateExp1 p m₂)
      (wholeDomain N) volume := fun n ↦ by
    simpa only [mul_one] using
      integrableOn_LaplacianKernel_of_compactSupport_outside_ball (f := fun _ ↦ (1 : ℝ))
        (isOpen_wholeDomain N).measurableSet continuous_const (hφ_cd n) (hφ_supp n)
        (half_pos (hR_pos n)) hlam1_pos (hφ_const_half n) γ₁
  have hM₁_int : ∀ n, IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp1 p m₂) * γ₁) *
        horizGradNormSq (φ_seq n) η ^ conjugateExp1 p m₂)
      (wholeDomain N) volume := fun n ↦ by
    simpa only [mul_one] using
      integrableOn_gradSqKernel_of_compactSupport_outside_ball (f := fun _ ↦ (1 : ℝ))
        (isOpen_wholeDomain N).measurableSet continuous_const (hφ_cd n) (hφ_supp n)
        (half_pos (hR_pos n)) hlam1_pos (hφ_const_half n) γ₁
  have hK₂_int : ∀ n, IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp2 q m₁) * γ₂) *
        |HeisenbergGroupN.subLaplacian (φ_seq n) η| ^ conjugateExp2 q m₁)
      (wholeDomain N) volume := fun n ↦ by
    simpa only [mul_one] using
      integrableOn_LaplacianKernel_of_compactSupport_outside_ball (f := fun _ ↦ (1 : ℝ))
        (isOpen_wholeDomain N).measurableSet continuous_const (hφ_cd n) (hφ_supp n)
        (half_pos (hR_pos n)) hlam2_pos (hφ_const_half n) γ₂
  have hM₂_int : ∀ n, IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp2 q m₁) * γ₂) *
        horizGradNormSq (φ_seq n) η ^ conjugateExp2 q m₁)
      (wholeDomain N) volume := fun n ↦ by
    simpa only [mul_one] using
      integrableOn_gradSqKernel_of_compactSupport_outside_ball (f := fun _ ↦ (1 : ℝ))
        (isOpen_wholeDomain N).measurableSet continuous_const (hφ_cd n) (hφ_supp n)
        (half_pos (hR_pos n)) hlam2_pos (hφ_const_half n) γ₂
  let CKM1 : ℝ := c₀ * CK1 + c₀ ^ 2 * CM1
  let CKM2 : ℝ := c₀ * CK2 + c₀ ^ 2 * CM2
  have hCKM1_pos : 0 < CKM1 := by dsimp only [CKM1]; positivity
  have hCKM2_pos : 0 < CKM2 := by dsimp only [CKM2]; positivity
  have hKM₁_scaled : ∀ n,
      laplacianKernelNorm (wholeDomain N) lam1 γ₁ (fun _ ↦ 1) (φ_seq n) +
        gradSqKernelNorm (wholeDomain N) lam1 γ₁ (fun _ ↦ 1) (φ_seq n) ≤
        CKM1 * R n ^ (((1 - lam1) * γ₁ + homDim N) / lam1 - 2) := by
    intro n
    have hK : laplacianKernelNorm (wholeDomain N) lam1 γ₁ (fun _ ↦ 1) (φ_seq n) ≤
        (c₀ * CK1) * R n ^ (((1 - lam1) * γ₁ + homDim N) / lam1 - 2) := by
      rw [laplacianKernelNorm_def]
      have h_eq : (fun η : HeisenbergGroupN N ↦
          HeisenbergGroupN.koranyiNorm η ^ ((1 - lam1) * γ₁) * (1 : ℝ) *
            |HeisenbergGroupN.subLaplacian (φ_seq n) η| ^ lam1) =
          fun η ↦ c₀ ^ lam1 *
            (HeisenbergGroupN.koranyiNorm η ^ ((1 - lam1) * γ₁) * (1 : ℝ) *
              |HeisenbergGroupN.subLaplacian (radialDecayCutoff (R n) (k n) δ) η| ^ lam1) := by
        ext η
        rw [subLaplacian_const_mul_of_contDiff (contDiff_radialDecayCutoff (hR_pos n) (hk_ge1 n) δ),
          abs_mul, abs_of_nonneg hc₀_pos.le, Real.mul_rpow hc₀_pos.le (abs_nonneg _)]
        ring
      rw [h_eq, integral_const_mul,
        Real.mul_rpow (Real.rpow_nonneg hc₀_pos.le _)
          (setIntegral_nonneg (isOpen_wholeDomain N).measurableSet fun η _ ↦
            mul_nonneg (mul_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) _)
              zero_le_one) (Real.rpow_nonneg (abs_nonneg _) _)),
        ← Real.rpow_mul hc₀_pos.le, mul_one_div_cancel hlam1_pos.ne', Real.rpow_one]
      have hK' := hCK1 (hR_ge1 n) (hk_ge1 n)
      rw [subLaplacianTestIntegral_def] at hK'
      exact (mul_le_mul_of_nonneg_left hK' hc₀_pos.le).trans_eq (by ring)
    have hM : gradSqKernelNorm (wholeDomain N) lam1 γ₁ (fun _ ↦ 1) (φ_seq n) ≤
        (c₀ ^ 2 * CM1) * R n ^ (((1 - lam1) * γ₁ + homDim N) / lam1 - 2) := by
      rw [gradSqKernelNorm_def]
      have h_eq : (fun η : HeisenbergGroupN N ↦
          HeisenbergGroupN.koranyiNorm η ^ ((1 - lam1) * γ₁) * (1 : ℝ) *
            horizGradNormSq (φ_seq n) η ^ lam1) =
          fun η ↦ (c₀ ^ 2) ^ lam1 *
            (HeisenbergGroupN.koranyiNorm η ^ ((1 - lam1) * γ₁) * (1 : ℝ) *
              horizGradNormSq (radialDecayCutoff (R n) (k n) δ) η ^ lam1) := by
        ext η
        rw [horizGradNormSq_const_mul_of_contDiff
            (contDiff_radialDecayCutoff (hR_pos n) (hk_ge1 n) δ),
          Real.mul_rpow (sq_nonneg c₀) (horizGradNormSq_nonneg _ _)]
        ring
      rw [h_eq, integral_const_mul,
        Real.mul_rpow (Real.rpow_nonneg (sq_nonneg c₀) _)
          (setIntegral_nonneg (isOpen_wholeDomain N).measurableSet fun η _ ↦
            mul_nonneg (mul_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) _)
              zero_le_one) (Real.rpow_nonneg (horizGradNormSq_nonneg _ _) _)),
        ← Real.rpow_mul (sq_nonneg c₀), mul_one_div_cancel hlam1_pos.ne', Real.rpow_one]
      have hM' := hCM1 (hR_ge1 n) (hk_ge1 n)
      rw [gradSqTestIntegral_def] at hM'
      exact (mul_le_mul_of_nonneg_left hM' (sq_nonneg c₀)).trans_eq (by ring)
    exact (add_le_add hK hM).trans_eq (by dsimp only [CKM1]; ring)
  have hKM₂_scaled : ∀ n,
      laplacianKernelNorm (wholeDomain N) lam2 γ₂ (fun _ ↦ 1) (φ_seq n) +
        gradSqKernelNorm (wholeDomain N) lam2 γ₂ (fun _ ↦ 1) (φ_seq n) ≤
        CKM2 * R n ^ (((1 - lam2) * γ₂ + homDim N) / lam2 - 2) := by
    intro n
    have hK : laplacianKernelNorm (wholeDomain N) lam2 γ₂ (fun _ ↦ 1) (φ_seq n) ≤
        (c₀ * CK2) * R n ^ (((1 - lam2) * γ₂ + homDim N) / lam2 - 2) := by
      rw [laplacianKernelNorm_def]
      have h_eq : (fun η : HeisenbergGroupN N ↦
          HeisenbergGroupN.koranyiNorm η ^ ((1 - lam2) * γ₂) * (1 : ℝ) *
            |HeisenbergGroupN.subLaplacian (φ_seq n) η| ^ lam2) =
          fun η ↦ c₀ ^ lam2 *
            (HeisenbergGroupN.koranyiNorm η ^ ((1 - lam2) * γ₂) * (1 : ℝ) *
              |HeisenbergGroupN.subLaplacian (radialDecayCutoff (R n) (k n) δ) η| ^ lam2) := by
        ext η
        rw [subLaplacian_const_mul_of_contDiff (contDiff_radialDecayCutoff (hR_pos n) (hk_ge1 n) δ),
          abs_mul, abs_of_nonneg hc₀_pos.le, Real.mul_rpow hc₀_pos.le (abs_nonneg _)]
        ring
      rw [h_eq, integral_const_mul,
        Real.mul_rpow (Real.rpow_nonneg hc₀_pos.le _)
          (setIntegral_nonneg (isOpen_wholeDomain N).measurableSet fun η _ ↦
            mul_nonneg (mul_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) _)
              zero_le_one) (Real.rpow_nonneg (abs_nonneg _) _)),
        ← Real.rpow_mul hc₀_pos.le, mul_one_div_cancel hlam2_pos.ne', Real.rpow_one]
      have hK' := hCK2 (hR_ge1 n) (hk_ge1 n)
      rw [subLaplacianTestIntegral_def] at hK'
      exact (mul_le_mul_of_nonneg_left hK' hc₀_pos.le).trans_eq (by ring)
    have hM : gradSqKernelNorm (wholeDomain N) lam2 γ₂ (fun _ ↦ 1) (φ_seq n) ≤
        (c₀ ^ 2 * CM2) * R n ^ (((1 - lam2) * γ₂ + homDim N) / lam2 - 2) := by
      rw [gradSqKernelNorm_def]
      have h_eq : (fun η : HeisenbergGroupN N ↦
          HeisenbergGroupN.koranyiNorm η ^ ((1 - lam2) * γ₂) * (1 : ℝ) *
            horizGradNormSq (φ_seq n) η ^ lam2) =
          fun η ↦ (c₀ ^ 2) ^ lam2 *
            (HeisenbergGroupN.koranyiNorm η ^ ((1 - lam2) * γ₂) * (1 : ℝ) *
              horizGradNormSq (radialDecayCutoff (R n) (k n) δ) η ^ lam2) := by
        ext η
        rw [horizGradNormSq_const_mul_of_contDiff
            (contDiff_radialDecayCutoff (hR_pos n) (hk_ge1 n) δ),
          Real.mul_rpow (sq_nonneg c₀) (horizGradNormSq_nonneg _ _)]
        ring
      rw [h_eq, integral_const_mul,
        Real.mul_rpow (Real.rpow_nonneg (sq_nonneg c₀) _)
          (setIntegral_nonneg (isOpen_wholeDomain N).measurableSet fun η _ ↦
            mul_nonneg (mul_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) _)
              zero_le_one) (Real.rpow_nonneg (horizGradNormSq_nonneg _ _) _)),
        ← Real.rpow_mul (sq_nonneg c₀), mul_one_div_cancel hlam2_pos.ne', Real.rpow_one]
      have hM' := hCM2 (hR_ge1 n) (hk_ge1 n)
      rw [gradSqTestIntegral_def] at hM'
      exact (mul_le_mul_of_nonneg_left hM' (sq_nonneg c₀)).trans_eq (by ring)
    exact (add_le_add hK hM).trans_eq (by dsimp only [CKM2]; ring)
  have hkn_cont : Continuous (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN N → ℝ) := by
    rw [show (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN N → ℝ) = fun η ↦ dist η 1 from
      funext fun η ↦ (HeisenbergGroupN.dist_one_right η).symm]
    exact Continuous.dist continuous_id continuous_const
  let S : ℕ → Set (HeisenbergGroupN N) :=
    fun n ↦ {η | R n / 2 ≤ HeisenbergGroupN.koranyiNorm η}
  have hS_meas : ∀ n, MeasurableSet (S n) :=
    fun _ ↦ (isClosed_le (continuous_const : Continuous fun _ : HeisenbergGroupN N ↦ R _ / 2)
      hkn_cont).measurableSet
  -- Uniform bound on I(φ_n)
  let C_unif : ℝ := ((b ^ 2) ^ (1 + m₁ / q) * CKM1 ^ (m₁ / q) * CKM2) ^
    (1 / (1 - m₁ * m₂ / (p * q)))
  have h_sub_pos : 0 < 1 - m₁ * m₂ / (p * q) := one_sub_mul_div_pos hm₁ hm₂ hp hq
  have hI_unif : ∀ n,
      weightedSolutionIntegral (wholeDomain N) p γ₁ v (fun _ ↦ 1) (φ_seq n) b ≤ C_unif := by
    intro n
    have hap := aPriori_wholeDomain hsol hm₁ hq hm₂ hp hb
      (hφ_cd n) (hφ_nn n) (hφ_le1 n) (hφ_supp n)
      (hK₁_int n) (hM₁_int n) (hK₂_int n) (hM₂_int n)
    let KM1 := laplacianKernelNorm (wholeDomain N) lam1 γ₁ (fun _ ↦ 1) (φ_seq n) +
      gradSqKernelNorm (wholeDomain N) lam1 γ₁ (fun _ ↦ 1) (φ_seq n)
    let KM2 := laplacianKernelNorm (wholeDomain N) lam2 γ₂ (fun _ ↦ 1) (φ_seq n) +
      gradSqKernelNorm (wholeDomain N) lam2 γ₂ (fun _ ↦ 1) (φ_seq n)
    have hKM1_nn : 0 ≤ KM1 := add_nonneg
      (laplacianKernelNorm_nonneg MeasurableSet.univ lam1 γ₁ (fun _ _ ↦ zero_le_one) _)
      (gradSqKernelNorm_nonneg MeasurableSet.univ lam1 γ₁ (fun _ _ ↦ zero_le_one) _)
    have hKM2_nn : 0 ≤ KM2 := add_nonneg
      (laplacianKernelNorm_nonneg MeasurableSet.univ lam2 γ₂ (fun _ _ ↦ zero_le_one) _)
      (gradSqKernelNorm_nonneg MeasurableSet.univ lam2 γ₂ (fun _ _ ↦ zero_le_one) _)
    have hpow1 := Real.rpow_le_rpow hKM1_nn (hKM₁_scaled n) (div_pos hm₁ (hm₁.trans hq)).le
    rw [Real.mul_rpow hCKM1_pos.le (Real.rpow_nonneg (hR_pos n).le _),
      ← Real.rpow_mul (hR_pos n).le] at hpow1
    have hprod : (b ^ 2) ^ (1 + m₁ / q) * KM1 ^ (m₁ / q) * KM2 ≤
        ((b ^ 2) ^ (1 + m₁ / q) * CKM1 ^ (m₁ / q) * CKM2) *
          R n ^ sigmaI1 (homDim N) p q m₁ m₂ γ₁ γ₂ := by
      calc (b ^ 2) ^ (1 + m₁ / q) * KM1 ^ (m₁ / q) * KM2
          ≤ (b ^ 2) ^ (1 + m₁ / q) *
              (CKM1 ^ (m₁ / q) *
                R n ^ ((((1 - lam1) * γ₁ + homDim N) / lam1 - 2) * (m₁ / q))) *
              (CKM2 * R n ^ (((1 - lam2) * γ₂ + homDim N) / lam2 - 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow1 (by positivity)) (hKM₂_scaled n)
              hKM2_nn (by positivity)
        _ = ((b ^ 2) ^ (1 + m₁ / q) * CKM1 ^ (m₁ / q) * CKM2) *
              (R n ^ ((((1 - lam1) * γ₁ + homDim N) / lam1 - 2) * (m₁ / q)) *
                R n ^ (((1 - lam2) * γ₂ + homDim N) / lam2 - 2)) := by ring
        _ = ((b ^ 2) ^ (1 + m₁ / q) * CKM1 ^ (m₁ / q) * CKM2) *
              R n ^ sigmaI1 (homDim N) p q m₁ m₂ γ₁ γ₂ := by
            rw [← Real.rpow_add (hR_pos n),
              mul_comm (((1 - lam1) * γ₁ + homDim N) / lam1 - 2) (m₁ / q),
              show lam1 = conjugateExp1 p m₂ from rfl, show lam2 = conjugateExp2 q m₁ from rfl,
              scalingExponent_I1 hm₁ hm₂ hp hq]
    have hR_sig : R n ^ sigmaI1 (homDim N) p q m₁ m₂ γ₁ γ₂ ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hR_ge1 n) hsigma
    have hI_pow := hap.1.trans (hprod.trans (mul_le_of_le_one_right (by positivity) hR_sig))
    have hI_nn : 0 ≤ weightedSolutionIntegral (wholeDomain N) p γ₁ v (fun _ ↦ 1) (φ_seq n) b :=
      weightedSolutionIntegral_nonneg MeasurableSet.univ p γ₁ v (fun _ _ ↦ zero_le_one)
        (fun η _ ↦ hφ_nn n η) b
    have hrpow :=
      Real.rpow_le_rpow (Real.rpow_nonneg hI_nn _) hI_pow (one_div_nonneg.mpr h_sub_pos.le)
    rwa [← Real.rpow_mul hI_nn, mul_one_div_cancel h_sub_pos.ne', Real.rpow_one] at hrpow
  -- Integrability of W_v via MCT on closed balls B_n = closedBall 1 (2 ^ n)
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
  have hEn_le_I : ∀ n, c₀ ^ b * ∫ η in wholeBallExhaustion N n, W_v η ≤
      weightedSolutionIntegral (wholeDomain N) p γ₁ v (fun _ ↦ 1) (φ_seq n) b := by
    intro n
    rw [weightedSolutionIntegral_def]
    have h_int_all : IntegrableOn
        (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ₁ * |v η| ^ p * 1 * φ_seq n η ^ b)
        (wholeDomain N) volume := by
      simpa only [mul_assoc] using hsol.integrableOn_v _ (hψ_adm n)
    have h_eq_En : c₀ ^ b * ∫ η in wholeBallExhaustion N n, W_v η =
        ∫ η in wholeBallExhaustion N n,
          HeisenbergGroupN.koranyiNorm η ^ γ₁ * |v η| ^ p * 1 * φ_seq n η ^ b := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_wholeBallExhaustion N n) fun η hη ↦ ?_
      have hnorm : HeisenbergGroupN.koranyiNorm η ≤ R n / 2 := by
        have hle : HeisenbergGroupN.koranyiNorm η ≤ (2 : ℝ) ^ n := by
          simpa [wholeBallExhaustion_def, Metric.mem_closedBall, dist_one_right] using hη
        dsimp only [R]; rw [pow_succ]; linarith
      have h1 : φ_seq n η = c₀ := by
        simp [φ_seq, radialDecayCutoff_eq_one_of_le_half (hR_pos n) (hk_ge1 n) δ hnorm]
      dsimp only [W_v]; rw [h1]; ring
    rw [h_eq_En]
    exact setIntegral_mono_set h_int_all
      (ae_of_all _ fun η ↦ mul_nonneg (hWv_nn η trivial) (Real.rpow_nonneg (hφ_nn n η) _))
      (Eventually.of_forall (Set.subset_univ _))
  have hWv_int_E : ∀ n, IntegrableOn W_v (wholeBallExhaustion N n) volume := by
    intro n
    have h_int_all : IntegrableOn
        (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ₁ * |v η| ^ p * 1 * φ_seq n η ^ b)
        (wholeDomain N) volume := by
      simpa only [mul_assoc] using hsol.integrableOn_v _ (hψ_adm n)
    have h_scaled : IntegrableOn
        (fun η ↦ c₀ ^ b * W_v η) (wholeBallExhaustion N n) volume := by
      refine (h_int_all.mono_set (Set.subset_univ _)).congr_fun (fun η hη ↦ ?_)
        (measurableSet_wholeBallExhaustion N n)
      have hnorm : HeisenbergGroupN.koranyiNorm η ≤ R n / 2 := by
        have hle : HeisenbergGroupN.koranyiNorm η ≤ (2 : ℝ) ^ n := by
          simpa [wholeBallExhaustion_def, Metric.mem_closedBall, dist_one_right] using hη
        dsimp only [R]; rw [pow_succ]; linarith
      have h1 : φ_seq n η = c₀ := by
        simp [φ_seq, radialDecayCutoff_eq_one_of_le_half (hR_pos n) (hk_ge1 n) δ hnorm]
      dsimp only [W_v]; rw [h1]; ring
    have hc_ne : c₀ ^ b ≠ 0 := (Real.rpow_pos_of_pos hc₀_pos b).ne'
    have h_inv : IntegrableOn
        (fun η ↦ (c₀ ^ b)⁻¹ * (c₀ ^ b * W_v η)) (wholeBallExhaustion N n) volume :=
      Integrable.const_mul h_scaled ((c₀ ^ b)⁻¹)
    exact h_inv.congr_fun (fun η _ ↦ by simp [hc_ne]) (measurableSet_wholeBallExhaustion N n)
  have hWv_int : IntegrableOn W_v (wholeDomain N) volume :=
    integrableOn_of_monotone_exhaustion MeasurableSet.univ hWv_nn hWv_meas
      (measurableSet_wholeBallExhaustion N) (fun _ ↦ Set.subset_univ _)
      (monotone_wholeBallExhaustion N) (fun η _ ↦ cov_wholeBallExhaustion η) hWv_int_E
      (Real.rpow_pos_of_pos hc₀_pos b)
      (fun n ↦ (hEn_le_I n).trans (hI_unif n))
  -- Annulus integral tends to 0 by DCT on S_n = {koranyiNorm ≥ R_n / 2 = 2^n}
  have hS_esc : ∀ η ∈ wholeDomain N, ∀ᶠ n in atTop, η ∉ S n := by
    intro η _
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge (HeisenbergGroupN.koranyiNorm η)
    refine (eventually_gt_atTop n₀).mono fun n hn hηS ↦ ?_
    have h2n : (n : ℝ) < R n / 2 := by
      have : R n / 2 = (2 : ℝ) ^ n := by dsimp only [R]; rw [pow_succ]; ring
      rw [this]; exact_mod_cast Nat.lt_two_pow_self (n := n)
    have hlt : (n₀ : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn
    linarith [show R n / 2 ≤ HeisenbergGroupN.koranyiNorm η from hηS]
  have h_ann_lim := tendsto_annulus_integral_zero MeasurableSet.univ hWv_nn hWv_int hS_meas hS_esc
  -- Coupled refinement on S_n shows I(φ_n) → 0
  let C_coup : ℝ := (b ^ 2) ^ (1 + m₁ / q) * CKM1 ^ (m₁ / q) * CKM2
  have hI_coup_le : ∀ n,
      weightedSolutionIntegral (wholeDomain N) p γ₁ v (fun _ ↦ 1) (φ_seq n) b ≤
        C_coup * (∫ η in wholeDomain N ∩ S n, W_v η) ^ (m₁ * m₂ / (p * q)) := by
    intro n
    have h_notS : ∀ η ∉ S n, φ_seq n =ᶠ[𝓝 η] fun _ ↦ c₀ := by
      intro η hηS
      have hlt : HeisenbergGroupN.koranyiNorm η < R n / 2 := not_le.mp hηS
      filter_upwards [(hkn_cont.continuousAt (x := η)).eventually
        (Iio_mem_nhds hlt)] with ζ hζ
      have hle : HeisenbergGroupN.koranyiNorm ζ ≤ R n / 2 := (mem_Iio.mp hζ).le
      simp [φ_seq, radialDecayCutoff_eq_one_of_le_half (hR_pos n) (hk_ge1 n) δ hle]
    have h_grad_zero_notS : ∀ η ∉ S n, horizGradNorm (φ_seq n) η = 0 := by
      intro η hnot
      rw [horizGradNorm_def, horizGradNormSq_def]
      have : ∀ j : Fin N, HeisenbergGroupN.leftFieldX j (φ_seq n) η ^ 2 +
          HeisenbergGroupN.leftFieldY j (φ_seq n) η ^ 2 = 0 := fun j ↦ by
        have hevX : (fun s : ℝ ↦ φ_seq n (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =ᶠ[
            𝓝 (0 : ℝ)] fun _ ↦ c₀ := by
          have h0 : η * (⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩ : HeisenbergGroupN N) = η := by
            ext <;> simp
          have hcont : Continuous
              (fun s : ℝ ↦ η * (⟨s • EuclideanSpace.single j 1, 0, 0⟩ : HeisenbergGroupN N)) := by
            rw [← HeisenbergGroupN.homeomorphProd.comp_continuous_iff]
            have hcomp : HeisenbergGroupN.homeomorphProd ∘
                (fun s : ℝ ↦ η * (⟨s • EuclideanSpace.single j 1, 0, 0⟩ : HeisenbergGroupN N)) =
                fun s : ℝ ↦ (η.x + s • EuclideanSpace.single j 1, η.y,
                  η.τ - 2 * inner ℝ (s • EuclideanSpace.single j 1) η.y) := by
              ext s <;>
                [simp; simp; (simp only [Function.comp_apply, HeisenbergGroupN.homeomorphProd_apply,
                  HeisenbergGroupN.mul_τ, inner_zero_right, zero_sub]; ring)]
            rw [hcomp]; fun_prop
          have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto
          rw [h0] at ht
          exact ht.eventually (h_notS η hnot)
        have hevY : (fun s : ℝ ↦ φ_seq n (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =ᶠ[
            𝓝 (0 : ℝ)] fun _ ↦ c₀ := by
          have h0 : η * (⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩ : HeisenbergGroupN N) = η := by
            ext <;> simp
          have hcont : Continuous
              (fun s : ℝ ↦ η * (⟨0, s • EuclideanSpace.single j 1, 0⟩ : HeisenbergGroupN N)) := by
            rw [← HeisenbergGroupN.homeomorphProd.comp_continuous_iff]
            have hcomp : HeisenbergGroupN.homeomorphProd ∘
                (fun s : ℝ ↦ η * (⟨0, s • EuclideanSpace.single j 1, 0⟩ : HeisenbergGroupN N)) =
                fun s : ℝ ↦ (η.x, η.y + s • EuclideanSpace.single j 1,
                  η.τ + 2 * inner ℝ η.x (s • EuclideanSpace.single j 1)) := by
              ext s <;>
                [simp; simp; (simp only [Function.comp_apply, HeisenbergGroupN.homeomorphProd_apply,
                  HeisenbergGroupN.mul_τ, inner_zero_left, sub_zero]; ring)]
            rw [hcomp]; fun_prop
          have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto
          rw [h0] at ht
          exact ht.eventually (h_notS η hnot)
        rw [HeisenbergGroupN.leftFieldX_def, HeisenbergGroupN.leftFieldY_def,
          Filter.EventuallyEq.deriv_eq hevX, Filter.EventuallyEq.deriv_eq hevY]; simp
      simp [this]
    have hI_c := aPriori_wholeDomain_coupled_I (hS_meas n) hsol hm₁ hq hb
      (hφ_cd n) (hφ_nn n) (hφ_le1 n) (hψ_adm n)
      (fun η hg ↦ by by_contra hnot; exact hg (h_grad_zero_notS η hnot))
      (fun η hl ↦ by
        by_contra hnot
        exact hl (subLaplacian_eq_zero_of_eventuallyEq_const (h_notS η hnot)))
      (hK₂_int n) (hM₂_int n)
    have hJ_c := aPriori_wholeDomain_coupled_J (hS_meas n) hsol hm₂ hp hb
      (hφ_cd n) (hφ_nn n) (hφ_le1 n) (hψ_adm n)
      (fun η hg ↦ by by_contra hnot; exact hg (h_grad_zero_notS η hnot))
      (fun η hl ↦ by
        by_contra hnot
        exact hl (subLaplacian_eq_zero_of_eventuallyEq_const (h_notS η hnot)))
      (hK₁_int n) (hM₁_int n)
    let KM1 := laplacianKernelNorm (wholeDomain N) lam1 γ₁ (fun _ ↦ 1) (φ_seq n) +
      gradSqKernelNorm (wholeDomain N) lam1 γ₁ (fun _ ↦ 1) (φ_seq n)
    let KM2 := laplacianKernelNorm (wholeDomain N) lam2 γ₂ (fun _ ↦ 1) (φ_seq n) +
      gradSqKernelNorm (wholeDomain N) lam2 γ₂ (fun _ ↦ 1) (φ_seq n)
    have hKM1_nn : 0 ≤ KM1 := add_nonneg
      (laplacianKernelNorm_nonneg MeasurableSet.univ lam1 γ₁ (fun _ _ ↦ zero_le_one) _)
      (gradSqKernelNorm_nonneg MeasurableSet.univ lam1 γ₁ (fun _ _ ↦ zero_le_one) _)
    have hKM2_nn : 0 ≤ KM2 := add_nonneg
      (laplacianKernelNorm_nonneg MeasurableSet.univ lam2 γ₂ (fun _ _ ↦ zero_le_one) _)
      (gradSqKernelNorm_nonneg MeasurableSet.univ lam2 γ₂ (fun _ _ ↦ zero_le_one) _)
    let I_Sn := weightedSolutionIntegral (wholeDomain N ∩ S n) p γ₁ v (fun _ ↦ 1) (φ_seq n) b
    have hISn_nn : 0 ≤ I_Sn :=
      weightedSolutionIntegral_nonneg (MeasurableSet.univ.inter (hS_meas n)) p γ₁ v
        (fun _ _ ↦ zero_le_one) (fun η _ ↦ hφ_nn n η) b
    have hISn_le_W : I_Sn ≤ ∫ η in wholeDomain N ∩ S n, W_v η := by
      dsimp only [I_Sn]; rw [weightedSolutionIntegral_def]
      have h_int_all : IntegrableOn
          (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ₁ * |v η| ^ p * 1 * φ_seq n η ^ b)
          (wholeDomain N) volume := by
        simpa only [mul_assoc] using hsol.integrableOn_v _ (hψ_adm n)
      refine setIntegral_mono_on_ae (h_int_all.mono_set Set.inter_subset_left)
        (hWv_int.mono_set Set.inter_subset_left) (MeasurableSet.univ.inter (hS_meas n))
        (ae_of_all _ fun η _ ↦ ?_)
      have hpow1 : φ_seq n η ^ b ≤ 1 := Real.rpow_le_one (hφ_nn n η) (hφ_le1 n η) hb_pos.le
      exact mul_le_of_le_one_right (hWv_nn η trivial) hpow1
    have hJ_pow := Real.rpow_le_rpow
      (weightedSolutionIntegral_nonneg MeasurableSet.univ q γ₂ u
        (fun _ _ ↦ zero_le_one) (fun η _ ↦ hφ_nn n η) b)
      hJ_c (div_pos hm₁ (hm₁.trans hq)).le
    change weightedSolutionIntegral (wholeDomain N) q γ₂ u (fun _ ↦ 1) (φ_seq n) b ^ (m₁ / q) ≤
      (b ^ 2 * I_Sn ^ (m₂ / p) * KM1) ^ (m₁ / q) at hJ_pow
    rw [Real.mul_rpow (by positivity) hKM1_nn,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hISn_nn _),
      ← Real.rpow_mul hISn_nn] at hJ_pow
    have hKM₁_pow := Real.rpow_le_rpow hKM1_nn (hKM₁_scaled n) (div_pos hm₁ (hm₁.trans hq)).le
    rw [Real.mul_rpow hCKM1_pos.le (Real.rpow_nonneg (hR_pos n).le _),
      ← Real.rpow_mul (hR_pos n).le] at hKM₁_pow
    have hISn_pow := Real.rpow_le_rpow hISn_nn hISn_le_W
      (div_pos (mul_pos hm₁ hm₂) (mul_pos (hm₂.trans hp) (hm₁.trans hq))).le
    have hR_sig : R n ^ sigmaI1 (homDim N) p q m₁ m₂ γ₁ γ₂ ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hR_ge1 n) hsigma
    have hJ_Sn_le_J :
        weightedSolutionIntegral (wholeDomain N ∩ S n) q γ₂ u (fun _ ↦ 1) (φ_seq n) b ^ (m₁ / q) ≤
          weightedSolutionIntegral (wholeDomain N) q γ₂ u (fun _ ↦ 1) (φ_seq n) b ^ (m₁ / q) := by
      refine Real.rpow_le_rpow
        (weightedSolutionIntegral_nonneg ((isOpen_wholeDomain N).measurableSet.inter (hS_meas n))
          q γ₂ u (fun _ _ ↦ zero_le_one) (fun η _ ↦ hφ_nn n η) b) ?_
        (div_pos hm₁ (hm₁.trans hq)).le
      rw [weightedSolutionIntegral_def, weightedSolutionIntegral_def]
      have h_int_u : IntegrableOn
          (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ₂ * |u η| ^ q * 1 * φ_seq n η ^ b)
          (wholeDomain N) volume := by
        simpa only [mul_assoc] using hsol.integrableOn_u _ (hψ_adm n)
      exact setIntegral_mono_set h_int_u
        (ae_of_all _ fun η ↦ mul_nonneg (mul_nonneg
          (mul_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) _)
            (Real.rpow_nonneg (abs_nonneg _) _)) zero_le_one)
          (Real.rpow_nonneg (hφ_nn n η) _))
        (Eventually.of_forall Set.inter_subset_left)
    have hI_c' :
        weightedSolutionIntegral (wholeDomain N) p γ₁ v (fun _ ↦ 1) (φ_seq n) b ≤
          b ^ 2 * weightedSolutionIntegral (wholeDomain N) q γ₂ u (fun _ ↦ 1) (φ_seq n) b ^
            (m₁ / q) * KM2 :=
      hI_c.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hJ_Sn_le_J (sq_nonneg b)) hKM2_nn)
    calc weightedSolutionIntegral (wholeDomain N) p γ₁ v (fun _ ↦ 1) (φ_seq n) b
        ≤ b ^ 2 * weightedSolutionIntegral (wholeDomain N) q γ₂ u (fun _ ↦ 1) (φ_seq n) b ^
            (m₁ / q) * KM2 := hI_c'
      _ ≤ b ^ 2 * ((b ^ 2) ^ (m₁ / q) * I_Sn ^ (m₂ / p * (m₁ / q)) *
            KM1 ^ (m₁ / q)) *
            (CKM2 * R n ^ (((1 - lam2) * γ₂ + homDim N) / lam2 - 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hJ_pow (sq_nonneg b)) (hKM₂_scaled n)
            hKM2_nn (by positivity)
      _ ≤ b ^ 2 * ((b ^ 2) ^ (m₁ / q) * I_Sn ^ (m₂ / p * (m₁ / q)) *
            (CKM1 ^ (m₁ / q) *
              R n ^ ((((1 - lam1) * γ₁ + homDim N) / lam1 - 2) * (m₁ / q)))) *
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
                  mul_comm (((1 - lam1) * γ₁ + homDim N) / lam1 - 2) (m₁ / q),
                  show lam1 = conjugateExp1 p m₂ from rfl, show lam2 = conjugateExp2 q m₁ from rfl,
                  scalingExponent_I1 hm₁ hm₂ hp hq]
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
        (fun η _ ↦ hφ_nn n η) b)
      hI_coup_le
  -- Conclude via scaled exhaustion (φ_seq n = c₀ on wholeBallExhaustion N n)
  have hWv_lim := tendsto_setIntegral_exhaustion MeasurableSet.univ hWv_nn hWv_int
    (measurableSet_wholeBallExhaustion N) (fun _ ↦ Set.subset_univ _)
    (monotone_wholeBallExhaustion N) (fun η _ ↦ cov_wholeBallExhaustion η)
  have hWv_zero : ∫ η in wholeDomain N, W_v η = 0 := by
    have h_scaled : Tendsto (fun n ↦ c₀ ^ b * ∫ η in wholeBallExhaustion N n, W_v η)
        atTop (𝓝 (c₀ ^ b * ∫ η in wholeDomain N, W_v η)) := hWv_lim.const_mul (c₀ ^ b)
    have h_le0 : c₀ ^ b * ∫ η in wholeDomain N, W_v η ≤ 0 :=
      le_of_tendsto_of_tendsto h_scaled hI_tendsto (Eventually.of_forall hEn_le_I)
    have h_ge0 : 0 ≤ c₀ ^ b * ∫ η in wholeDomain N, W_v η :=
      mul_nonneg (Real.rpow_nonneg hc₀_pos.le b) (setIntegral_nonneg MeasurableSet.univ hWv_nn)
    exact (mul_eq_zero.mp (le_antisymm h_le0 h_ge0)).resolve_left
      (Real.rpow_pos_of_pos hc₀_pos b).ne'
  have hv_ae : v =ᵐ[volume.restrict (wholeDomain N)] 0 :=
    ae_eq_zero_of_weighted_integral_eq_zero MeasurableSet.univ (hm₂.trans hp)
      (fun _ _ ↦ zero_lt_one) hWv_int hWv_zero
  -- Deduce u =ᵐ 0 via the second weak differential inequality
  have hJ_zero : ∀ n,
      weightedSolutionIntegral (wholeDomain N) q γ₂ u (fun _ ↦ 1) (φ_seq n) b = 0 := by
    intro n
    have hJ_le := aPriori_wholeDomain_coupled_J MeasurableSet.univ hsol hm₂ hp hb
      (hφ_cd n) (hφ_nn n) (hφ_le1 n) (hψ_adm n)
      (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) (hK₁_int n) (hM₁_int n)
    have hI_n_zero :
        weightedSolutionIntegral (wholeDomain N ∩ Set.univ) p γ₁ v (fun _ ↦ 1) (φ_seq n) b = 0 := by
      rw [weightedSolutionIntegral_def, Set.inter_univ]
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      refine (ae_restrict_iff' MeasurableSet.univ).mp (hv_ae.mono fun η hη ↦ ?_)
      simp [hη, Real.zero_rpow (hm₂.trans hp).ne']
    rw [hI_n_zero, Real.zero_rpow (div_pos hm₂ (hm₂.trans hp)).ne', mul_zero, zero_mul] at hJ_le
    exact le_antisymm hJ_le
      (weightedSolutionIntegral_nonneg MeasurableSet.univ q γ₂ u (fun _ _ ↦ zero_le_one)
        (fun η _ ↦ hφ_nn n η) b)
  let W_u : HeisenbergGroupN N → ℝ := fun η ↦
    HeisenbergGroupN.koranyiNorm η ^ γ₂ * |u η| ^ q * 1
  have hWu_nn : ∀ η ∈ wholeDomain N, 0 ≤ W_u η := fun η _ ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) _)
      (Real.rpow_nonneg (abs_nonneg _) _)) zero_le_one
  have hWu_meas : AEStronglyMeasurable W_u (volume.restrict (wholeDomain N)) := by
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
    have h_eq_En : c₀ ^ b * ∫ η in wholeBallExhaustion N n, W_u η =
        ∫ η in wholeBallExhaustion N n,
          HeisenbergGroupN.koranyiNorm η ^ γ₂ * |u η| ^ q * 1 * φ_seq n η ^ b := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_wholeBallExhaustion N n) fun η hη ↦ ?_
      have hnorm : HeisenbergGroupN.koranyiNorm η ≤ R n / 2 := by
        have hle : HeisenbergGroupN.koranyiNorm η ≤ (2 : ℝ) ^ n := by
          simpa [wholeBallExhaustion_def, Metric.mem_closedBall, dist_one_right] using hη
        dsimp only [R]; rw [pow_succ]; linarith
      have h1 : φ_seq n η = c₀ := by
        simp [φ_seq, radialDecayCutoff_eq_one_of_le_half (hR_pos n) (hk_ge1 n) δ hnorm]
      dsimp only [W_u]; rw [h1]; ring
    have hle : c₀ ^ b * ∫ η in wholeBallExhaustion N n, W_u η ≤ 0 := by
      rw [h_eq_En]
      exact (setIntegral_mono_set h_int_all
        (ae_of_all _ fun η ↦ mul_nonneg (hWu_nn η trivial) (Real.rpow_nonneg (hφ_nn n η) _))
        (Eventually.of_forall (Set.subset_univ _))).trans_eq (by
          rw [← weightedSolutionIntegral_def]; exact hJ_zero n)
    have hge : 0 ≤ c₀ ^ b * ∫ η in wholeBallExhaustion N n, W_u η :=
      mul_nonneg (Real.rpow_nonneg hc₀_pos.le b)
        (setIntegral_nonneg (measurableSet_wholeBallExhaustion N n) fun η _ ↦ hWu_nn η trivial)
    exact (mul_eq_zero.mp (le_antisymm hle hge)).resolve_left
      (Real.rpow_pos_of_pos hc₀_pos b).ne'
  have hWu_int_E : ∀ n, IntegrableOn W_u (wholeBallExhaustion N n) volume := by
    intro n
    have h_int_all : IntegrableOn
        (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ₂ * |u η| ^ q * 1 * φ_seq n η ^ b)
        (wholeDomain N) volume := by
      simpa only [mul_assoc] using hsol.integrableOn_u _ (hψ_adm n)
    have h_scaled : IntegrableOn
        (fun η ↦ c₀ ^ b * W_u η) (wholeBallExhaustion N n) volume := by
      refine (h_int_all.mono_set (Set.subset_univ _)).congr_fun (fun η hη ↦ ?_)
        (measurableSet_wholeBallExhaustion N n)
      have hnorm : HeisenbergGroupN.koranyiNorm η ≤ R n / 2 := by
        have hle : HeisenbergGroupN.koranyiNorm η ≤ (2 : ℝ) ^ n := by
          simpa [wholeBallExhaustion_def, Metric.mem_closedBall, dist_one_right] using hη
        dsimp only [R]; rw [pow_succ]; linarith
      have h1 : φ_seq n η = c₀ := by
        simp [φ_seq, radialDecayCutoff_eq_one_of_le_half (hR_pos n) (hk_ge1 n) δ hnorm]
      dsimp only [W_u]; rw [h1]; ring
    have hc_ne : c₀ ^ b ≠ 0 := (Real.rpow_pos_of_pos hc₀_pos b).ne'
    have h_inv : IntegrableOn
        (fun η ↦ (c₀ ^ b)⁻¹ * (c₀ ^ b * W_u η)) (wholeBallExhaustion N n) volume :=
      Integrable.const_mul h_scaled ((c₀ ^ b)⁻¹)
    exact h_inv.congr_fun (fun η _ ↦ by simp [hc_ne]) (measurableSet_wholeBallExhaustion N n)
  have hWu_int : IntegrableOn W_u (wholeDomain N) volume :=
    integrableOn_of_monotone_exhaustion MeasurableSet.univ hWu_nn hWu_meas
      (measurableSet_wholeBallExhaustion N) (fun _ ↦ Set.subset_univ _)
      (monotone_wholeBallExhaustion N) (fun η _ ↦ cov_wholeBallExhaustion η) hWu_int_E
      zero_lt_one (fun n ↦ by rw [one_mul, hEn_u_zero n])
  have hWu_lim := tendsto_setIntegral_exhaustion MeasurableSet.univ hWu_nn hWu_int
    (measurableSet_wholeBallExhaustion N) (fun _ ↦ Set.subset_univ _)
    (monotone_wholeBallExhaustion N) (fun η _ ↦ cov_wholeBallExhaustion η)
  have hWu_zero : ∫ η in wholeDomain N, W_u η = 0 :=
    tendsto_nhds_unique (hWu_lim.congr fun n ↦ hEn_u_zero n) tendsto_const_nhds
  exact ⟨ae_eq_zero_of_weighted_integral_eq_zero MeasurableSet.univ (hm₁.trans hq)
    (fun _ _ ↦ zero_lt_one) hWu_int hWu_zero, hv_ae⟩

/-- **Second proof of Theorem 1.1 (`\label{thm1}`, Section 3)**: nonexistence of non-trivial
(possibly sign-changing) weak solutions on $\Omega_1 = \mathbf{H}_N$ when $Q \le \Lambda$, proved
via the radial power-decay cutoff test function $\varphi_{R,k}(\eta) = \omega(\eta)\xi_k(\eta)$
(`\eqref{1-6}`–`\eqref{1-15}`). -/
theorem liouville_wholeDomain_of_radialDecayCutoff
    {u v : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ : ℝ}
    (hsol : IsWeakSolution (wholeDomain N) p q m₁ m₂ γ₁ γ₂ u v)
    (hm₁ : 0 < m₁) (hq : m₁ < q) (hm₂ : 0 < m₂) (hp : m₂ < p)
    (hQ : homDim N ≤ criticalExp p q m₁ m₂ γ₁ γ₂) :
    u =ᵐ[volume.restrict (wholeDomain N)] 0 ∧ v =ᵐ[volume.restrict (wholeDomain N)] 0 := by
  rcases (sigmaI1_le_zero_or_sigmaJ1_le_zero_iff hm₁ hm₂ hp hq).mpr hQ with h1 | h2
  · exact liouville_wholeDomain_of_radialDecayCutoff_sigmaI1 hsol hm₁ hq hm₂ hp hQ h1
  · have hsol_swap : IsWeakSolution (wholeDomain N) q p m₂ m₁ γ₂ γ₁ v u :=
      { u_mem := hsol.v_mem, v_mem := hsol.u_mem,
        integrableOn_v := hsol.integrableOn_u, integrableOn_u := hsol.integrableOn_v,
        integrableOn_um1 := hsol.integrableOn_vm2, integrableOn_vm2 := hsol.integrableOn_um1,
        ineq₁ := hsol.ineq₂, ineq₂ := hsol.ineq₁ }
    have hQ_swap : homDim N ≤ criticalExp q p m₂ m₁ γ₂ γ₁ := by
      have hcrit_eq : criticalExp q p m₂ m₁ γ₂ γ₁ = criticalExp p q m₁ m₂ γ₁ γ₂ := by
        simp only [criticalExp_def]
        rw [max_comm]
        congr 1; ring_nf
      rw [hcrit_eq]; exact hQ
    have hsigma_swap : sigmaI1 (homDim N) q p m₂ m₁ γ₂ γ₁ ≤ 0 := by
      have hsig_eq : sigmaI1 (homDim N) q p m₂ m₁ γ₂ γ₁ = sigmaJ1 (homDim N) p q m₁ m₂ γ₁ γ₂ := by
        simp only [sigmaI1_def, sigmaJ1_def]; ring
      rw [hsig_eq]; exact h2
    obtain ⟨hv0, hu0⟩ := liouville_wholeDomain_of_radialDecayCutoff_sigmaI1
      hsol_swap hm₂ hp hm₁ hq hQ_swap hsigma_swap
    exact ⟨hu0, hv0⟩

end RadialDecayProof

end Papers.arxiv_2106_01724
