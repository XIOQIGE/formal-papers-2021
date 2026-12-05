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

public import Papers.arxiv_2106_01724.TestFunctions

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Korányi Gauge Sub-Laplacian and Radial Decay Cutoff Test Functions (Section 3, Second Proof)

This module computes the exact horizontal gradient norm squared and sub-Laplacian of the
Korányi gauge $|\eta|_{\mathrm{H}}$ away from the identity
($\Delta_{\mathrm{H}}(|\eta|_{\mathrm{H}}) = \frac{Q - 1}{|\eta|_{\mathrm{H}}}
\frac{\|x\|^2 + \|y\|^2}{|\eta|_{\mathrm{H}}^2}$), constructs
the radial power-decay cutoff family $\varphi_{R,k}(\eta)$ realizing $\omega(\eta)\xi_k(\eta)$
from Section 3 of `arXiv:2106.01724` (`\eqref{1-6}`–`\eqref{1-15}`), proves its admissibility
(`isAdmissibleTest_radialDecayCutoff`), and establishes the $k$-uniform integral scaling bound
`radialDecayCutoff_K_le` (`\eqref{1-15}`).

## Main declarations

- **Korányi gauge sub-Laplacian**: `horizGradNormSq_koranyiNorm`,
  `horizGradNorm_koranyiNorm_le_one`, `subLaplacian_koranyiNorm`.
- **Radial decay cutoff (`\eqref{1-6}`–`\eqref{1-15}`)**: `radialDecayWeight` ($\omega$),
  `radialAnnulusCutoff` ($\xi_k$), `smoothDecayProfile`, `radialDecayCutoff` ($\varphi_{R,k}$),
  `radialDecayCutoff_nonneg`, `radialDecayCutoff_eq_one_of_le_half`,
  `radialDecayCutoff_eq_radialDecayWeight_of_mem`, `radialDecayCutoff_eq_zero_of_two_mul_le`,
  `tendsto_radialDecayCutoff_atTop`, `contDiff_radialDecayCutoff`,
  `isAdmissibleTest_radialDecayCutoff`, `radialDecayCutoff_K_le` (`\eqref{1-15}`).

## Source correspondence

* `main.tex` (`arXiv:2106.01724`):
  * Section 3 (`\eqref{1-6}`–`\eqref{1-15}`): `subLaplacian_koranyiNorm`, `radialDecayWeight`,
    `radialAnnulusCutoff`, `radialDecayCutoff`, `isAdmissibleTest_radialDecayCutoff`,
    `radialDecayCutoff_K_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_01724

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

section TestFunction2

variable {N : ℕ}

private abbrev ProdSpace (N : ℕ) := EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × ℝ

private noncomputable def koranyiFourth (η : HeisenbergGroupN N) : ℝ :=
  (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) ^ 2 + η.τ ^ 2

private theorem koranyiFourth_eq (η : HeisenbergGroupN N) :
    koranyiFourth η = HeisenbergGroupN.koranyiNorm η ^ 4 :=
  (HeisenbergGroupN.koranyiNorm_pow_four η).symm

private theorem contDiff_koranyiFourth :
    ContDiff ℝ 2 (koranyiFourth ∘ HeisenbergGroupN.equivProd.symm : ProdSpace N → ℝ) := by
  have hx2 : ContDiff ℝ 2 (fun p : ProdSpace N ↦ ‖p.1‖ ^ 2) := by
    have heq : (fun p : ProdSpace N ↦ ‖p.1‖ ^ 2) = fun p ↦ inner ℝ p.1 p.1 :=
      funext fun p ↦ (real_inner_self_eq_norm_sq p.1).symm
    rw [heq]; exact ContDiff.inner (𝕜 := ℝ) contDiff_fst contDiff_fst
  have hy2 : ContDiff ℝ 2 (fun p : ProdSpace N ↦ ‖p.2.1‖ ^ 2) := by
    have heq : (fun p : ProdSpace N ↦ ‖p.2.1‖ ^ 2) = fun p ↦ inner ℝ p.2.1 p.2.1 :=
      funext fun p ↦ (real_inner_self_eq_norm_sq p.2.1).symm
    rw [heq]
    exact ContDiff.inner (𝕜 := ℝ) (contDiff_fst.comp contDiff_snd) (contDiff_fst.comp contDiff_snd)
  exact ((hx2.add hy2).pow 2).add ((contDiff_snd.comp contDiff_snd).pow 2)

private theorem norm_add_smul_single_sq (v : EuclideanSpace ℝ (Fin N)) (j : Fin N) (s : ℝ) :
    ‖v + s • EuclideanSpace.single j 1‖ ^ 2 = ‖v‖ ^ 2 + 2 * s * v j + s ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right]
  simp; ring

private theorem deriv_cubicPoly (c₀ c₁ c₂ c₃ : ℝ) :
    deriv (fun s : ℝ ↦ c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3) 0 = c₁ := by
  have hd : deriv (fun s : ℝ ↦ c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3) 0 =
      0 + c₁ * 1 + c₂ * (↑(2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1) +
        c₃ * (↑(3 : ℕ) * (0 : ℝ) ^ (3 - 1) * 1) :=
    ((((hasDerivAt_const 0 c₀).add (HasDerivAt.const_mul c₁ (hasDerivAt_id 0))).add
      (HasDerivAt.const_mul c₂ ((hasDerivAt_id 0).pow 2))).add
      (HasDerivAt.const_mul c₃ ((hasDerivAt_id 0).pow 3))).deriv
  exact hd.trans (by norm_num)

private theorem deriv_quarticPoly (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    deriv (fun s : ℝ ↦ c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4) 0 = c₁ := by
  have hd : deriv (fun s : ℝ ↦ c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4) 0 =
      0 + c₁ * 1 + c₂ * (↑(2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1) +
        c₃ * (↑(3 : ℕ) * (0 : ℝ) ^ (3 - 1) * 1) +
        c₄ * (↑(4 : ℕ) * (0 : ℝ) ^ (4 - 1) * 1) :=
    (((((hasDerivAt_const 0 c₀).add (HasDerivAt.const_mul c₁ (hasDerivAt_id 0))).add
      (HasDerivAt.const_mul c₂ ((hasDerivAt_id 0).pow 2))).add
      (HasDerivAt.const_mul c₃ ((hasDerivAt_id 0).pow 3))).add
      (HasDerivAt.const_mul c₄ ((hasDerivAt_id 0).pow 4))).deriv
  exact hd.trans (by norm_num)

private theorem leftFieldX_koranyiFourth (j : Fin N) (η : HeisenbergGroupN N) :
    HeisenbergGroupN.leftFieldX j koranyiFourth η =
      4 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) * η.x j - 4 * η.τ * η.y j := by
  rw [HeisenbergGroupN.leftFieldX_def]
  have hfun : (fun s : ℝ ↦ koranyiFourth (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =
      fun s ↦ koranyiFourth η + (4 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) * η.x j - 4 * η.τ * η.y j) * s +
        (2 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) + 4 * η.x j ^ 2 + 4 * η.y j ^ 2) * s ^ 2 +
        (4 * η.x j) * s ^ 3 + 1 * s ^ 4 := funext fun s ↦ by
    have hx : (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩).x =
        η.x + s • EuclideanSpace.single j 1 := rfl
    have hy : (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩).y = η.y := add_zero _
    have hτ : (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩).τ = η.τ - 2 * (s * η.y j) := by
      simp [HeisenbergGroupN.mul_τ, real_inner_smul_left, EuclideanSpace.inner_single_left]; ring
    simp only [koranyiFourth, hx, hy, hτ, norm_add_smul_single_sq]; ring
  rw [hfun, deriv_quarticPoly]

private theorem leftFieldY_koranyiFourth (j : Fin N) (η : HeisenbergGroupN N) :
    HeisenbergGroupN.leftFieldY j koranyiFourth η =
      4 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) * η.y j + 4 * η.τ * η.x j := by
  rw [HeisenbergGroupN.leftFieldY_def]
  have hfun : (fun s : ℝ ↦ koranyiFourth (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =
      fun s ↦ koranyiFourth η + (4 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) * η.y j + 4 * η.τ * η.x j) * s +
        (2 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) + 4 * η.y j ^ 2 + 4 * η.x j ^ 2) * s ^ 2 +
        (4 * η.y j) * s ^ 3 + 1 * s ^ 4 := funext fun s ↦ by
    have hx : (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩).x = η.x := add_zero _
    have hy : (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩).y =
        η.y + s • EuclideanSpace.single j 1 := rfl
    have hτ : (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩).τ = η.τ + 2 * (s * η.x j) := by
      simp [HeisenbergGroupN.mul_τ, real_inner_smul_right, EuclideanSpace.inner_single_right]
    simp only [koranyiFourth, hx, hy, hτ, norm_add_smul_single_sq]; ring
  rw [hfun, deriv_quarticPoly]

private theorem subLaplacian_koranyiFourth (η : HeisenbergGroupN N) :
    HeisenbergGroupN.subLaplacian koranyiFourth η =
      4 * (homDim N + 2) * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) := by
  rw [HeisenbergGroupN.subLaplacian_def]
  have hXX : ∀ j : Fin N,
      HeisenbergGroupN.leftFieldX j (HeisenbergGroupN.leftFieldX j koranyiFourth) η =
        4 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) + 8 * η.x j ^ 2 + 8 * η.y j ^ 2 := fun j ↦ by
    rw [HeisenbergGroupN.leftFieldX_def]
    have hfun : (fun s : ℝ ↦
        HeisenbergGroupN.leftFieldX j koranyiFourth (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =
        fun s ↦ (4 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) * η.x j - 4 * η.τ * η.y j) +
          (4 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) + 8 * η.x j ^ 2 + 8 * η.y j ^ 2) * s +
          (12 * η.x j) * s ^ 2 + 4 * s ^ 3 := funext fun s ↦ by
      have hx : (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩).x =
          η.x + s • EuclideanSpace.single j 1 := rfl
      have hy : (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩).y = η.y := add_zero _
      have hτ : (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩).τ = η.τ - 2 * (s * η.y j) := by
        simp [HeisenbergGroupN.mul_τ, real_inner_smul_left, EuclideanSpace.inner_single_left]; ring
      have hxj : (η.x + (s • EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin N))) j =
          η.x j + s := by
        simp
      simp only [leftFieldX_koranyiFourth, hx, hy, hτ, hxj, norm_add_smul_single_sq]; ring
    rw [hfun, deriv_cubicPoly]
  have hYY : ∀ j : Fin N,
      HeisenbergGroupN.leftFieldY j (HeisenbergGroupN.leftFieldY j koranyiFourth) η =
        4 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) + 8 * η.y j ^ 2 + 8 * η.x j ^ 2 := fun j ↦ by
    rw [HeisenbergGroupN.leftFieldY_def]
    have hfun : (fun s : ℝ ↦
        HeisenbergGroupN.leftFieldY j koranyiFourth (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =
        fun s ↦ (4 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) * η.y j + 4 * η.τ * η.x j) +
          (4 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) + 8 * η.y j ^ 2 + 8 * η.x j ^ 2) * s +
          (12 * η.y j) * s ^ 2 + 4 * s ^ 3 := funext fun s ↦ by
      have hx : (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩).x = η.x := add_zero _
      have hy : (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩).y =
          η.y + s • EuclideanSpace.single j 1 := rfl
      have hτ : (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩).τ = η.τ + 2 * (s * η.x j) := by
        simp [HeisenbergGroupN.mul_τ, real_inner_smul_right, EuclideanSpace.inner_single_right]
      have hyj : (η.y + (s • EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin N))) j =
          η.y j + s := by
        simp
      simp only [leftFieldY_koranyiFourth, hx, hy, hτ, hyj, norm_add_smul_single_sq]; ring
    rw [hfun, deriv_cubicPoly]
  have hx_sq : ∑ i : Fin N, η.x.ofLp i ^ 2 = ‖η.x‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq η.x).symm
  have hy_sq : ∑ i : Fin N, η.y.ofLp i ^ 2 = ‖η.y‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq η.y).symm
  simp only [hXX, hYY, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.mul_sum, hx_sq, hy_sq, homDim_eq]
  ring

private theorem contDiffAt_koranyiNorm_of_ne_one {η : HeisenbergGroupN N} (hη : η ≠ 1) :
    ContDiffAt ℝ 2 (HeisenbergGroupN.koranyiNorm ∘ HeisenbergGroupN.equivProd.symm)
      (HeisenbergGroupN.equivProd η) := by
  have hρ_pos : 0 < HeisenbergGroupN.koranyiNorm η :=
    lt_of_le_of_ne (HeisenbergGroupN.koranyiNorm_nonneg η)
      (Ne.symm (HeisenbergGroupN.koranyiNorm_eq_zero_iff.not.mpr hη))
  have hG_pos : 0 < koranyiFourth η := by rw [koranyiFourth_eq]; positivity
  have hev : (HeisenbergGroupN.koranyiNorm ∘ HeisenbergGroupN.equivProd.symm) =ᶠ[
      𝓝 (HeisenbergGroupN.equivProd η)]
      fun p : ProdSpace N ↦ (koranyiFourth (HeisenbergGroupN.equivProd.symm p)) ^ (1 / 4 : ℝ) := by
    filter_upwards [(contDiff_koranyiFourth.continuous.continuousAt
      (x := HeisenbergGroupN.equivProd η)).eventually (Ioi_mem_nhds (by simpa using hG_pos))]
      with p _
    simp only [Function.comp_apply, HeisenbergGroupN.koranyiNorm_eq_rpow, koranyiFourth]
  exact ((contDiff_koranyiFourth.contDiffAt (x := HeisenbergGroupN.equivProd η)).rpow_const_of_ne
    (by simpa using hG_pos.ne')).congr_of_eventuallyEq hev

private theorem subLaplacian_congr_of_eventuallyEq {f g : HeisenbergGroupN N → ℝ}
    {η : HeisenbergGroupN N}
    (hf : ContDiffAt ℝ 2 (f ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η))
    (hg : ContDiffAt ℝ 2 (g ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η))
    (hev : f =ᶠ[𝓝 η] g) :
    HeisenbergGroupN.subLaplacian f η = HeisenbergGroupN.subLaplacian g η := by
  rw [HeisenbergGroupN.subLaplacian_eq_fderiv hf, HeisenbergGroupN.subLaplacian_eq_fderiv hg]
  have ht : Tendsto HeisenbergGroupN.homeomorphProd.symm
      (𝓝 (HeisenbergGroupN.equivProd η)) (𝓝 η) := by
    simpa using (HeisenbergGroupN.homeomorphProd.symm.continuous.continuousAt
      (x := HeisenbergGroupN.equivProd η)).tendsto
  have hev_prod : (f ∘ HeisenbergGroupN.equivProd.symm) =ᶠ[
      𝓝 (HeisenbergGroupN.equivProd η)] (g ∘ HeisenbergGroupN.equivProd.symm) :=
    ht.eventually hev
  rw [hev_prod.fderiv.fderiv_eq]

/-- Squared horizontal gradient norm of the Korányi gauge for $\eta \ne 1$:
$|\nabla_{\mathrm{H}} |\eta|_{\mathrm{H}}|^2 = \frac{\|x\|^2 + \|y\|^2}{|\eta|_{\mathrm{H}}^2}$. -/
theorem horizGradNormSq_koranyiNorm {η : HeisenbergGroupN N} (hη : η ≠ 1) :
    horizGradNormSq HeisenbergGroupN.koranyiNorm η =
      (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) / HeisenbergGroupN.koranyiNorm η ^ 2 := by
  have hρ_pos : 0 < HeisenbergGroupN.koranyiNorm η :=
    lt_of_le_of_ne (HeisenbergGroupN.koranyiNorm_nonneg η)
      (Ne.symm (HeisenbergGroupN.koranyiNorm_eq_zero_iff.not.mpr hη))
  have hdiff := (contDiffAt_koranyiNorm_of_ne_one hη).differentiableAt two_ne_zero
  have hX : ∀ j : Fin N, HeisenbergGroupN.leftFieldX j koranyiFourth η =
      4 * HeisenbergGroupN.koranyiNorm η ^ 3 *
        HeisenbergGroupN.leftFieldX j HeisenbergGroupN.koranyiNorm η := fun j ↦ by
    rw [HeisenbergGroupN.leftFieldX_def, HeisenbergGroupN.leftFieldX_def,
      show (fun s : ℝ ↦ koranyiFourth (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =
        fun s ↦ HeisenbergGroupN.koranyiNorm (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) ^ 4 from
          funext fun _ ↦ koranyiFourth_eq _]
    have hd := ((differentiableAt_curveX hdiff j).hasDerivAt.pow 4).deriv
    rw [show η * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩ = η by ext <;> simp] at hd
    exact hd.trans (by ring)
  have hY : ∀ j : Fin N, HeisenbergGroupN.leftFieldY j koranyiFourth η =
      4 * HeisenbergGroupN.koranyiNorm η ^ 3 *
        HeisenbergGroupN.leftFieldY j HeisenbergGroupN.koranyiNorm η := fun j ↦ by
    rw [HeisenbergGroupN.leftFieldY_def, HeisenbergGroupN.leftFieldY_def,
      show (fun s : ℝ ↦ koranyiFourth (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =
        fun s ↦ HeisenbergGroupN.koranyiNorm (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) ^ 4 from
          funext fun _ ↦ koranyiFourth_eq _]
    have hd := ((differentiableAt_curveY hdiff j).hasDerivAt.pow 4).deriv
    rw [show η * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩ = η by ext <;> simp] at hd
    exact hd.trans (by ring)
  have hnx : ∑ j : Fin N, η.x j ^ 2 = ‖η.x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hny : ∑ j : Fin N, η.y j ^ 2 = ‖η.y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hG_grad : horizGradNormSq koranyiFourth η =
      16 * HeisenbergGroupN.koranyiNorm η ^ 4 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) := by
    rw [horizGradNormSq_def]; simp only [leftFieldX_koranyiFourth, leftFieldY_koranyiFourth]
    have hsum : ∑ j : Fin N,
        ((4 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) * η.x j - 4 * η.τ * η.y j) ^ 2 +
          (4 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) * η.y j + 4 * η.τ * η.x j) ^ 2) =
        16 * ((‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) ^ 2 + η.τ ^ 2) *
          (∑ j : Fin N, (η.x j ^ 2 + η.y j ^ 2)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum, Finset.sum_add_distrib, hnx, hny, ← koranyiFourth, koranyiFourth_eq]
  have hG_rel : horizGradNormSq koranyiFourth η =
      16 * HeisenbergGroupN.koranyiNorm η ^ 6 *
        horizGradNormSq HeisenbergGroupN.koranyiNorm η := by
    rw [horizGradNormSq_def, horizGradNormSq_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hX, hY]; ring
  rw [eq_div_iff (pow_ne_zero 2 hρ_pos.ne')]
  exact mul_left_cancel₀ (by positivity : 16 * HeisenbergGroupN.koranyiNorm η ^ 4 ≠ 0) <| by
    calc 16 * HeisenbergGroupN.koranyiNorm η ^ 4 *
          (horizGradNormSq HeisenbergGroupN.koranyiNorm η * HeisenbergGroupN.koranyiNorm η ^ 2)
        = 16 * HeisenbergGroupN.koranyiNorm η ^ 6 *
            horizGradNormSq HeisenbergGroupN.koranyiNorm η := by ring
      _ = horizGradNormSq koranyiFourth η := hG_rel.symm
      _ = 16 * HeisenbergGroupN.koranyiNorm η ^ 4 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) := hG_grad

/-- The horizontal gradient norm of the Korányi gauge satisfies
$|\nabla_{\mathrm{H}} |\eta|_{\mathrm{H}}| \le 1$ for all $\eta \ne 1$. -/
theorem horizGradNorm_koranyiNorm_le_one {η : HeisenbergGroupN N} (hη : η ≠ 1) :
    horizGradNorm HeisenbergGroupN.koranyiNorm η ≤ 1 := by
  have hρ_pos : 0 < HeisenbergGroupN.koranyiNorm η :=
    lt_of_le_of_ne (HeisenbergGroupN.koranyiNorm_nonneg η)
      (Ne.symm (HeisenbergGroupN.koranyiNorm_eq_zero_iff.not.mpr hη))
  rw [horizGradNorm_def, horizGradNormSq_koranyiNorm hη]
  exact Real.sqrt_le_one.mpr ((div_le_one (pow_pos hρ_pos 2)).mpr
    (HeisenbergGroupN.norm_sq_add_norm_sq_le_koranyiNorm_sq η))

private noncomputable def smoothKoranyiFourth (c : ℝ) (ξ : HeisenbergGroupN N) : ℝ :=
  koranyiFourth ξ + c * unitCutoff (4 * koranyiFourth ξ * c⁻¹)

private theorem contDiff_smooth_koranyiNorm_aux (c : ℝ) :
    ContDiff ℝ 2 (smoothKoranyiFourth (N := N) c ∘ HeisenbergGroupN.equivProd.symm) :=
  contDiff_koranyiFourth.add
    (contDiff_const.mul ((contDiff_unitCutoff.of_le (by simp)).comp
      ((contDiff_const.mul contDiff_koranyiFourth).mul contDiff_const)))

private theorem continuous_koranyiFourth : Continuous (koranyiFourth (N := N)) := by
  have h : koranyiFourth (N := N) = fun ξ ↦ HeisenbergGroupN.koranyiNorm ξ ^ 4 :=
    funext koranyiFourth_eq
  rw [h]
  exact continuous_koranyiNorm.pow 4

private theorem exists_smooth_koranyiNorm_near {η : HeisenbergGroupN N} (hη : η ≠ 1) :
    ∃ ρt : HeisenbergGroupN N → ℝ,
      ContDiff ℝ 2 (ρt ∘ HeisenbergGroupN.equivProd.symm) ∧
      (∀ ξ, 0 ≤ ρt ξ) ∧
      ρt η ≠ 0 ∧
      ρt =ᶠ[𝓝 η] HeisenbergGroupN.koranyiNorm := by
  have hρ_pos : 0 < HeisenbergGroupN.koranyiNorm η :=
    lt_of_le_of_ne (HeisenbergGroupN.koranyiNorm_nonneg η)
      (Ne.symm (HeisenbergGroupN.koranyiNorm_eq_zero_iff.not.mpr hη))
  obtain ⟨c, hc_eq⟩ : ∃ c, c = koranyiFourth η := ⟨koranyiFourth η, rfl⟩
  have hc_pos : 0 < c := by rw [hc_eq, koranyiFourth_eq]; exact pow_pos hρ_pos 4
  have hH_pos : ∀ ξ : HeisenbergGroupN N, c / 4 ≤ smoothKoranyiFourth c ξ := fun ξ ↦ by
    dsimp only [smoothKoranyiFourth]
    by_cases h1 : 4 * koranyiFourth ξ * c⁻¹ < 1
    · rw [unitCutoff_eq_one h1.le, mul_one]
      have hnn : 0 ≤ koranyiFourth ξ := by
        rw [koranyiFourth_eq]; exact pow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg ξ) 4
      have hc4 : c / 4 ≤ c := by linarith
      exact hc4.trans (le_add_of_nonneg_left hnn)
    · push Not at h1
      have hge4 : c ≤ 4 * koranyiFourth ξ := by
        have hdiv : 1 ≤ 4 * koranyiFourth ξ / c := by simpa [div_eq_mul_inv] using h1
        simpa [one_mul] using (le_div_iff₀ hc_pos).mp hdiv
      have hterm2 : 0 ≤ c * unitCutoff (4 * koranyiFourth ξ * c⁻¹) :=
        mul_nonneg hc_pos.le (unitCutoff_nonneg _)
      have hc4 : c / 4 ≤ koranyiFourth ξ := by linarith
      exact hc4.trans (le_add_of_nonneg_right hterm2)
  refine ⟨fun ξ ↦ smoothKoranyiFourth c ξ ^ (1 / 4 : ℝ), ?_,
    fun ξ ↦ Real.rpow_nonneg ((by positivity : 0 < c / 4).le.trans (hH_pos ξ)) _,
    (Real.rpow_pos_of_pos ((by positivity : 0 < c / 4).trans_le (hH_pos η)) _).ne', ?_⟩
  · rw [contDiff_iff_contDiffAt]; intro p
    have hp := hH_pos (HeisenbergGroupN.equivProd.symm p)
    have hne0 : smoothKoranyiFourth c (HeisenbergGroupN.equivProd.symm p) ≠ 0 :=
      ((by positivity : 0 < c / 4).trans_le hp).ne'
    have hcd_at : ContDiffAt ℝ 2
        (fun q : ProdSpace N ↦ smoothKoranyiFourth c (HeisenbergGroupN.equivProd.symm q)) p :=
      (contDiff_smooth_koranyiNorm_aux c).contDiffAt
    exact hcd_at.rpow_const_of_ne hne0
  · filter_upwards [(continuous_koranyiFourth.continuousAt (x := η)).eventually
      (Ioi_mem_nhds (half_lt_self (hc_eq ▸ hc_pos)))] with ξ hξ
    have hξ' : c / 2 < koranyiFourth ξ := by rw [hc_eq]; exact hξ
    have h4 : 2 ≤ 4 * koranyiFourth ξ * c⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hc_pos]
      linarith
    have hsm : smoothKoranyiFourth c ξ = koranyiFourth ξ := by
      dsimp only [smoothKoranyiFourth]
      rw [unitCutoff_eq_zero h4, mul_zero, add_zero]
    rw [hsm, koranyiFourth_eq, ← Real.rpow_natCast,
      ← Real.rpow_mul (HeisenbergGroupN.koranyiNorm_nonneg ξ)]
    norm_num

/-- Exact sub-Laplacian of the Korányi gauge (`\eqref{1-6}`): for $\eta \ne 1$,
$$\Delta_{\mathrm{H}}(|\eta|_{\mathrm{H}}) =
\frac{Q - 1}{|\eta|_{\mathrm{H}}} \cdot \frac{\|x\|^2 + \|y\|^2}{|\eta|_{\mathrm{H}}^2}.$$ -/
theorem subLaplacian_koranyiNorm {η : HeisenbergGroupN N} (hη : η ≠ 1) :
    HeisenbergGroupN.subLaplacian HeisenbergGroupN.koranyiNorm η =
      ((homDim N : ℝ) - 1) / HeisenbergGroupN.koranyiNorm η *
        ((‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) / HeisenbergGroupN.koranyiNorm η ^ 2) := by
  have hρ_pos : 0 < HeisenbergGroupN.koranyiNorm η :=
    lt_of_le_of_ne (HeisenbergGroupN.koranyiNorm_nonneg η)
      (Ne.symm (HeisenbergGroupN.koranyiNorm_eq_zero_iff.not.mpr hη))
  obtain ⟨ρt, hρt_cd, hρt_nn, hρt_ne, hev_ρt⟩ := exists_smooth_koranyiNorm_near hη
  have hpow := subLaplacian_rpow hρt_cd hρt_nn (b := 4) (by norm_num) η
  have hpow1 : HeisenbergGroupN.subLaplacian (fun ξ ↦ ρt ξ ^ (4 : ℝ)) η =
      HeisenbergGroupN.subLaplacian koranyiFourth η :=
    subLaplacian_congr_of_eventuallyEq
      ((hρt_cd.contDiffAt (x := HeisenbergGroupN.equivProd η)).rpow_const_of_ne hρt_ne)
      contDiff_koranyiFourth.contDiffAt
      (by
        filter_upwards [hev_ρt] with ξ hξ
        rw [hξ, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, koranyiFourth_eq])
  have hgrad_eq : horizGradNormSq ρt η = horizGradNormSq HeisenbergGroupN.koranyiNorm η := by
    rw [horizGradNormSq_def, horizGradNormSq_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hevX : (fun s : ℝ ↦ ρt (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =ᶠ[𝓝 (0 : ℝ)]
        fun s ↦ HeisenbergGroupN.koranyiNorm (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) :=
      (tendsto_curveX η j).eventually hev_ρt
    have hevY : (fun s : ℝ ↦ ρt (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =ᶠ[𝓝 (0 : ℝ)]
        fun s ↦ HeisenbergGroupN.koranyiNorm (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) :=
      (tendsto_curveY η j).eventually hev_ρt
    rw [HeisenbergGroupN.leftFieldX_def, HeisenbergGroupN.leftFieldX_def,
      HeisenbergGroupN.leftFieldY_def, HeisenbergGroupN.leftFieldY_def,
      hevX.deriv_eq, hevY.deriv_eq]
  have hsub_eq : HeisenbergGroupN.subLaplacian ρt η =
      HeisenbergGroupN.subLaplacian HeisenbergGroupN.koranyiNorm η :=
    subLaplacian_congr_of_eventuallyEq hρt_cd.contDiffAt
      (contDiffAt_koranyiNorm_of_ne_one hη) hev_ρt
  rw [hpow1, subLaplacian_koranyiFourth, hgrad_eq, horizGradNormSq_koranyiNorm hη,
    hsub_eq, hev_ρt.eq_of_nhds,
    show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num,
    show (4 : ℝ) - 2 = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast, Nat.cast_ofNat] at hpow
  have h1 : 4 * (3 : ℝ) * HeisenbergGroupN.koranyiNorm η ^ 2 *
      ((‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) / HeisenbergGroupN.koranyiNorm η ^ 2) =
      12 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) := by
    calc 4 * (3 : ℝ) * HeisenbergGroupN.koranyiNorm η ^ 2 *
            ((‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) / HeisenbergGroupN.koranyiNorm η ^ 2)
        = 12 * (HeisenbergGroupN.koranyiNorm η ^ 2 *
            ((‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) / HeisenbergGroupN.koranyiNorm η ^ 2)) := by ring
      _ = 12 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) := by
          rw [mul_div_cancel₀ _ (pow_ne_zero 2 hρ_pos.ne')]
  rw [h1] at hpow
  have h3 : 4 * HeisenbergGroupN.koranyiNorm η ^ 3 *
      HeisenbergGroupN.subLaplacian HeisenbergGroupN.koranyiNorm η =
      4 * ((homDim N : ℝ) - 1) * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) := by linarith
  calc HeisenbergGroupN.subLaplacian HeisenbergGroupN.koranyiNorm η
      = (4 * HeisenbergGroupN.koranyiNorm η ^ 3 *
          HeisenbergGroupN.subLaplacian HeisenbergGroupN.koranyiNorm η) /
          (4 * HeisenbergGroupN.koranyiNorm η ^ 3) :=
        (mul_div_cancel_left₀ _ (by positivity)).symm
    _ = (4 * ((homDim N : ℝ) - 1) * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2)) /
          (4 * HeisenbergGroupN.koranyiNorm η ^ 3) := by rw [h3]
    _ = ((homDim N : ℝ) - 1) / HeisenbergGroupN.koranyiNorm η *
          ((‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) / HeisenbergGroupN.koranyiNorm η ^ 2) := by
        rw [div_mul_div_comm, show 4 * ((homDim N : ℝ) - 1) * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) =
          4 * (((homDim N : ℝ) - 1) * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2)) by ring,
          show 4 * HeisenbergGroupN.koranyiNorm η ^ 3 =
          4 * (HeisenbergGroupN.koranyiNorm η * HeisenbergGroupN.koranyiNorm η ^ 2) by ring,
          mul_div_mul_left _ _ four_ne_zero]

/-- Radial power decay weight $\omega(\eta)$ from Section 3:
$\omega(\eta) = 1$ for $|\eta|_{\mathrm{H}} < R$ and $(|\eta|_{\mathrm{H}}/R)^{-\delta}$ for
$|\eta|_{\mathrm{H}} \ge R$. -/
noncomputable def radialDecayWeight (R δ : ℝ) (η : HeisenbergGroupN N) : ℝ :=
  if HeisenbergGroupN.koranyiNorm η < R then 1 else (HeisenbergGroupN.koranyiNorm η / R) ^ (-δ)

/-- Piecewise linear radial annulus cutoff $\xi_k(\eta)$ from Section 3:
$\xi_k(\eta) = 1$ for $|\eta|_{\mathrm{H}} \le kR$, $2 - |\eta|_{\mathrm{H}}/(kR)$ for
$kR \le |\eta|_{\mathrm{H}} \le 2kR$, and $0$ for $|\eta|_{\mathrm{H}} \ge 2kR$. -/
noncomputable def radialAnnulusCutoff (R : ℝ) (k : ℕ) (η : HeisenbergGroupN N) : ℝ :=
  let ρ := HeisenbergGroupN.koranyiNorm η
  if ρ ≤ (k : ℝ) * R then 1
  else if ρ ≤ 2 * (k : ℝ) * R then 2 - ρ / ((k : ℝ) * R)
  else 0

/-- Smooth radial profile interpolating between $1$ (for $t \le 1/2$) and $t^{-\delta}$
(for $t \ge 1$). -/
noncomputable def smoothDecayProfile (δ t : ℝ) : ℝ :=
  unitCutoff (2 * t) + (1 - unitCutoff (2 * t)) * max t (1 / 4) ^ (-δ)

/-- Definitional unfolding of `smoothDecayProfile`. -/
theorem smoothDecayProfile_def (δ t : ℝ) :
    smoothDecayProfile δ t =
      unitCutoff (2 * t) + (1 - unitCutoff (2 * t)) * max t (1 / 4) ^ (-δ) := rfl

/-- Smooth $C^2$ compactly supported radial decay test function $\varphi_{R,k}(\eta)$
realizing $\omega(\eta)\xi_k(\eta)$ on $\mathbf{H}_N$ (`\eqref{1-6}`–`\eqref{1-15}`). -/
noncomputable def radialDecayCutoff (R : ℝ) (k : ℕ) (δ : ℝ) (η : HeisenbergGroupN N) : ℝ :=
  smoothDecayProfile δ (HeisenbergGroupN.koranyiNorm η / R) *
    unitCutoff (HeisenbergGroupN.koranyiNorm η / ((k : ℝ) * R))

/-- Definitional unfolding of `radialDecayCutoff`. -/
theorem radialDecayCutoff_def (R : ℝ) (k : ℕ) (δ : ℝ) (η : HeisenbergGroupN N) :
    radialDecayCutoff R k δ η =
      smoothDecayProfile δ (HeisenbergGroupN.koranyiNorm η / R) *
        unitCutoff (HeisenbergGroupN.koranyiNorm η / ((k : ℝ) * R)) := rfl

/-- Nonnegativity `0 ≤ radialDecayCutoff R k δ η`. -/
theorem radialDecayCutoff_nonneg (R : ℝ) (k : ℕ) (δ : ℝ) (η : HeisenbergGroupN N) :
    0 ≤ radialDecayCutoff R k δ η :=
  mul_nonneg (add_nonneg (unitCutoff_nonneg _) (mul_nonneg (sub_nonneg.mpr (unitCutoff_le_one _))
    (Real.rpow_nonneg (by linarith [le_max_right (HeisenbergGroupN.koranyiNorm η / R) (1 / 4)]) _)))
    (unitCutoff_nonneg _)

/-- `radialDecayCutoff R k δ η = 1` on $\overline{B}(1, R/2)$ for $R > 0$ and $k \ge 1$. -/
theorem radialDecayCutoff_eq_one_of_le_half {R : ℝ} (hR : 0 < R) {k : ℕ} (hk : 1 ≤ k)
    (δ : ℝ) {η : HeisenbergGroupN N} (hη : HeisenbergGroupN.koranyiNorm η ≤ R / 2) :
    radialDecayCutoff R k δ η = 1 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hu1 : unitCutoff (2 * (HeisenbergGroupN.koranyiNorm η / R)) = 1 :=
    unitCutoff_eq_one (by rw [mul_div_assoc']; exact (div_le_one hR).mpr (by linarith))
  have hu2 : unitCutoff (HeisenbergGroupN.koranyiNorm η / ((k : ℝ) * R)) = 1 :=
    unitCutoff_eq_one ((div_le_one (mul_pos hk_pos hR)).mpr
      (by nlinarith [HeisenbergGroupN.koranyiNorm_nonneg η]))
  simp [radialDecayCutoff, smoothDecayProfile, hu1, hu2]

/-- `radialDecayCutoff R k δ η` agrees with `radialDecayWeight R δ η` on the annulus
$R \le |\eta|_{\mathrm{H}} \le kR$ ($R > 0$, $k \ge 1$). -/
theorem radialDecayCutoff_eq_radialDecayWeight_of_mem {R : ℝ} (hR : 0 < R) {k : ℕ} (hk : 1 ≤ k)
    (δ : ℝ) {η : HeisenbergGroupN N} (h₁ : R ≤ HeisenbergGroupN.koranyiNorm η)
    (h₂ : HeisenbergGroupN.koranyiNorm η ≤ (k : ℝ) * R) :
    radialDecayCutoff R k δ η = radialDecayWeight R δ η := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hu0 : unitCutoff (2 * (HeisenbergGroupN.koranyiNorm η / R)) = 0 :=
    unitCutoff_eq_zero (by rw [mul_div_assoc', le_div_iff₀ hR]; linarith)
  have hmax : max (HeisenbergGroupN.koranyiNorm η / R) (4⁻¹ : ℝ) =
      HeisenbergGroupN.koranyiNorm η / R :=
    max_eq_left ((by norm_num : (4⁻¹ : ℝ) ≤ 1).trans ((one_le_div hR).mpr h₁))
  simp [radialDecayCutoff, radialDecayWeight, smoothDecayProfile, h₁.not_gt, hu0, hmax,
    unitCutoff_eq_one ((div_le_one (mul_pos hk_pos hR)).mpr h₂)]

/-- `radialDecayCutoff R k δ η = 0` whenever $|\eta|_{\mathrm{H}} \ge 2kR$ ($R > 0$, $k \ge 1$). -/
theorem radialDecayCutoff_eq_zero_of_two_mul_le {R : ℝ} (hR : 0 < R) {k : ℕ} (hk : 1 ≤ k)
    (δ : ℝ) {η : HeisenbergGroupN N} (hη : 2 * (k : ℝ) * R ≤ HeisenbergGroupN.koranyiNorm η) :
    radialDecayCutoff R k δ η = 0 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  simp [radialDecayCutoff,
    unitCutoff_eq_zero ((le_div_iff₀ (mul_pos hk_pos hR)).mpr (by linarith))]

/-- Pointwise convergence $\varphi_{R,k}(\eta) \to \omega(\eta)$ as $k \to \infty$ for
$|\eta|_{\mathrm{H}} \ge R > 0$. -/
theorem tendsto_radialDecayCutoff_atTop {R : ℝ} (hR : 0 < R) (δ : ℝ)
    {η : HeisenbergGroupN N} (hη : R ≤ HeisenbergGroupN.koranyiNorm η) :
    Tendsto (fun k : ℕ ↦ radialDecayCutoff R k δ η) atTop
      (𝓝 (radialDecayWeight R δ η)) := by
  obtain ⟨K, hK⟩ := exists_nat_ge (HeisenbergGroupN.koranyiNorm η / R)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (max K 1)] with k hk
  exact (radialDecayCutoff_eq_radialDecayWeight_of_mem hR ((le_max_right K 1).trans hk) δ hη
    ((div_le_iff₀ hR).mp (hK.trans (Nat.cast_le.mpr ((le_max_left K 1).trans hk))))).symm

private theorem contDiff_smoothDecayProfile (δ : ℝ) :
    ContDiff ℝ 2 (smoothDecayProfile δ) := by
  rw [contDiff_iff_contDiffAt (f := smoothDecayProfile δ)]; intro t
  rcases lt_or_ge t (1 / 2) with ht | ht
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs
    simp [smoothDecayProfile, unitCutoff_eq_one (by linarith [mem_Iio.mp hs] : 2 * s ≤ 1)]
  · have hev : smoothDecayProfile δ =ᶠ[𝓝 t]
        fun s ↦ unitCutoff (2 * s) + (1 - unitCutoff (2 * s)) * s ^ (-δ) := by
      filter_upwards [Ioi_mem_nhds (by linarith : (1 / 4 : ℝ) < t)] with s hs
      have hs4 : (4⁻¹ : ℝ) ≤ s := by linarith [mem_Ioi.mp hs]
      simp [smoothDecayProfile, max_eq_left hs4]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hu : ContDiffAt ℝ 2 (fun s : ℝ ↦ unitCutoff (2 * s)) t :=
      ((contDiff_unitCutoff.of_le (by simp)).contDiffAt (x := 2 * t)).comp t
        (contDiffAt_const.mul contDiffAt_id)
    exact hu.add ((contDiffAt_const.sub hu).mul
      ((contDiffAt_id (x := t)).rpow_const_of_ne (by linarith : t ≠ 0)))

/-- `radialDecayCutoff R k δ` is globally $C^2$ on $\mathbf{H}_N$ for $R > 0$ and $k \ge 1$. -/
theorem contDiff_radialDecayCutoff {N : ℕ} {R : ℝ} (hR : 0 < R) {k : ℕ} (hk : 1 ≤ k) (δ : ℝ) :
    ContDiff ℝ 2 (radialDecayCutoff (N := N) R k δ ∘ HeisenbergGroupN.equivProd.symm) := by
  rw [contDiff_iff_contDiffAt
    (f := radialDecayCutoff (N := N) R k δ ∘ HeisenbergGroupN.equivProd.symm)]; intro p
  let η : HeisenbergGroupN N := HeisenbergGroupN.equivProd.symm p
  have hp : HeisenbergGroupN.equivProd η = p := HeisenbergGroupN.equivProd.apply_symm_apply p
  rcases lt_or_ge (HeisenbergGroupN.koranyiNorm η) (R / 2) with hlt | hge
  · have hcont : Continuous (HeisenbergGroupN.koranyiNorm ∘ HeisenbergGroupN.equivProd.symm :
        ProdSpace N → ℝ) :=
      continuous_koranyiNorm.comp HeisenbergGroupN.homeomorphProd.symm.continuous
    refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(hcont.continuousAt (x := p)).eventually (Iio_mem_nhds hlt)] with q hq
    exact radialDecayCutoff_eq_one_of_le_half hR hk δ (mem_Iio.mp hq).le
  · have hη_ne : η ≠ 1 := fun h1 ↦ by
      rw [h1, HeisenbergGroupN.koranyiNorm_one] at hge; linarith
    have hρ : ContDiffAt ℝ 2
        (HeisenbergGroupN.koranyiNorm ∘ HeisenbergGroupN.equivProd.symm) p := by
      rw [← hp]; exact contDiffAt_koranyiNorm_of_ne_one hη_ne
    exact ((contDiff_smoothDecayProfile δ).contDiffAt.comp p (hρ.div_const R)).mul
      (((contDiff_unitCutoff.of_le (by simp)).contDiffAt).comp p
        (hρ.div_const ((k : ℝ) * R)))

/-- `radialDecayCutoff R k δ` is an admissible test function on $\Omega_1 = \mathbf{H}_N$ for
$R > 0$ and $k \ge 1$. -/
theorem isAdmissibleTest_radialDecayCutoff {R : ℝ} (hR : 0 < R) {k : ℕ} (hk : 1 ≤ k) (δ : ℝ) :
    IsAdmissibleTest (wholeDomain N) (radialDecayCutoff R k δ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hts : tsupport (radialDecayCutoff R k δ) ⊆
      Metric.closedBall (1 : HeisenbergGroupN N) (2 * (k : ℝ) * R) := by
    refine closure_minimal (fun η hη ↦ ?_) isClosed_closedBall
    by_contra hnot
    exact hη (radialDecayCutoff_eq_zero_of_two_mul_le hR hk δ
      (by simpa [Metric.mem_closedBall] using hnot :
        2 * (k : ℝ) * R < HeisenbergGroupN.koranyiNorm η).le)
  exact isAdmissibleTest_of_contDiff_tsupport_subset (isOpen_wholeDomain N)
    (contDiff_radialDecayCutoff hR hk δ) (radialDecayCutoff_nonneg R k δ)
    ((isCompact_closedBall_one (2 * (k : ℝ) * R)).of_isClosed_subset (isClosed_tsupport _) hts)
    (Set.subset_univ _)

private theorem radial_horizGradNorm_le {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    {η : HeisenbergGroupN N} (hη : η ≠ 1) :
    horizGradNorm (fun ξ ↦ g (HeisenbergGroupN.koranyiNorm ξ)) η ≤
      |deriv g (HeisenbergGroupN.koranyiNorm η)| := by
  have hρ := (contDiffAt_koranyiNorm_of_ne_one hη).differentiableAt two_ne_zero
  have hg' : DifferentiableAt ℝ g (HeisenbergGroupN.koranyiNorm η) :=
    (hg.differentiable two_ne_zero).differentiableAt
  have hsq : horizGradNormSq (fun ξ ↦ g (HeisenbergGroupN.koranyiNorm ξ)) η =
      deriv g (HeisenbergGroupN.koranyiNorm η) ^ 2 *
        horizGradNormSq HeisenbergGroupN.koranyiNorm η := by
    rw [horizGradNormSq_def, horizGradNormSq_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hX : HeisenbergGroupN.leftFieldX j (fun ξ ↦ g (HeisenbergGroupN.koranyiNorm ξ)) η =
        deriv g (HeisenbergGroupN.koranyiNorm η) *
          HeisenbergGroupN.leftFieldX j HeisenbergGroupN.koranyiNorm η := by
      have h0 : η * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩ = η := by ext <;> simp
      have hg0 : DifferentiableAt ℝ g
          (HeisenbergGroupN.koranyiNorm (η * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩)) := by
        rwa [h0]
      rw [HeisenbergGroupN.leftFieldX_def, HeisenbergGroupN.leftFieldX_def]
      have hd := (hg0.hasDerivAt.comp (0 : ℝ) (differentiableAt_curveX hρ j).hasDerivAt).deriv
      rwa [h0] at hd
    have hY : HeisenbergGroupN.leftFieldY j (fun ξ ↦ g (HeisenbergGroupN.koranyiNorm ξ)) η =
        deriv g (HeisenbergGroupN.koranyiNorm η) *
          HeisenbergGroupN.leftFieldY j HeisenbergGroupN.koranyiNorm η := by
      have h0 : η * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩ = η := by ext <;> simp
      have hg0 : DifferentiableAt ℝ g
          (HeisenbergGroupN.koranyiNorm (η * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩)) := by
        rwa [h0]
      rw [HeisenbergGroupN.leftFieldY_def, HeisenbergGroupN.leftFieldY_def]
      have hd := (hg0.hasDerivAt.comp (0 : ℝ) (differentiableAt_curveY hρ j).hasDerivAt).deriv
      rwa [h0] at hd
    rw [hX, hY]; ring
  rw [horizGradNorm_def, hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, ← horizGradNorm_def]
  exact mul_le_of_le_one_right (abs_nonneg _) (horizGradNorm_koranyiNorm_le_one hη)

private theorem leftField_koranyiNorm_differentiableAt {η : HeisenbergGroupN N} (hη : η ≠ 1)
    (j : Fin N) :
    DifferentiableAt ℝ
      (HeisenbergGroupN.leftFieldX j HeisenbergGroupN.koranyiNorm ∘ HeisenbergGroupN.equivProd.symm)
      (HeisenbergGroupN.equivProd η) ∧
    DifferentiableAt ℝ
      (HeisenbergGroupN.leftFieldY j HeisenbergGroupN.koranyiNorm ∘ HeisenbergGroupN.equivProd.symm)
      (HeisenbergGroupN.equivProd η) := by
  let F : ProdSpace N → ℝ := HeisenbergGroupN.koranyiNorm ∘ HeisenbergGroupN.equivProd.symm
  have hρ_cd := contDiffAt_koranyiNorm_of_ne_one hη
  obtain ⟨u, hu, h'u⟩ := hρ_cd.contDiffOn (m := 2) le_rfl (by simp)
  rcases _root_.mem_nhds_iff.mp hu with ⟨v, hv, hv_op, hpv⟩
  have hF' := (hρ_cd.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  constructor
  · have hev : (HeisenbergGroupN.leftFieldX j HeisenbergGroupN.koranyiNorm ∘
        HeisenbergGroupN.equivProd.symm) =ᶠ[𝓝 (HeisenbergGroupN.equivProd η)]
        fun p : ProdSpace N ↦ fderiv ℝ F p (EuclideanSpace.single j 1, 0, 0) -
          2 * p.2.1 j * fderiv ℝ F p (0, 0, 1) := by
      filter_upwards [hv_op.mem_nhds hpv] with p hp
      have hdF : DifferentiableAt ℝ F p :=
        ((h'u.mono hv p hp).contDiffAt (hv_op.mem_nhds hp)).differentiableAt two_ne_zero
      have hξ := HeisenbergGroupN.equivProd.apply_symm_apply p
      have hdF' : DifferentiableAt ℝ F
          (HeisenbergGroupN.equivProd (HeisenbergGroupN.equivProd.symm p)) := by rw [hξ]; exact hdF
      change HeisenbergGroupN.leftFieldX j HeisenbergGroupN.koranyiNorm
        (HeisenbergGroupN.equivProd.symm p) = _
      rw [HeisenbergGroupN.leftFieldX_eq_fderiv j hdF',
        HeisenbergGroupN.centralDeriv_eq_fderiv hdF', hξ]; rfl
    rw [hev.differentiableAt_iff]
    let hyj : ProdSpace N →L[ℝ] ℝ := (EuclideanSpace.proj j).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
    exact (hF'.clm_apply (differentiableAt_const _)).sub
      (((differentiableAt_const (2 : ℝ)).mul hyj.differentiableAt).mul
        (hF'.clm_apply (differentiableAt_const _)))
  · have hev : (HeisenbergGroupN.leftFieldY j HeisenbergGroupN.koranyiNorm ∘
        HeisenbergGroupN.equivProd.symm) =ᶠ[𝓝 (HeisenbergGroupN.equivProd η)]
        fun p : ProdSpace N ↦ fderiv ℝ F p (0, EuclideanSpace.single j 1, 0) +
          2 * p.1 j * fderiv ℝ F p (0, 0, 1) := by
      filter_upwards [hv_op.mem_nhds hpv] with p hp
      have hdF : DifferentiableAt ℝ F p :=
        ((h'u.mono hv p hp).contDiffAt (hv_op.mem_nhds hp)).differentiableAt two_ne_zero
      have hξ := HeisenbergGroupN.equivProd.apply_symm_apply p
      have hdF' : DifferentiableAt ℝ F
          (HeisenbergGroupN.equivProd (HeisenbergGroupN.equivProd.symm p)) := by rw [hξ]; exact hdF
      change HeisenbergGroupN.leftFieldY j HeisenbergGroupN.koranyiNorm
        (HeisenbergGroupN.equivProd.symm p) = _
      rw [HeisenbergGroupN.leftFieldY_eq_fderiv j hdF',
        HeisenbergGroupN.centralDeriv_eq_fderiv hdF', hξ]; rfl
    rw [hev.differentiableAt_iff]
    let hxj : ProdSpace N →L[ℝ] ℝ :=
      (EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ℝ _ _)
    exact (hF'.clm_apply (differentiableAt_const _)).add
      (((differentiableAt_const (2 : ℝ)).mul hxj.differentiableAt).mul
        (hF'.clm_apply (differentiableAt_const _)))

private theorem radial_abs_subLaplacian_le {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    {η : HeisenbergGroupN N} (hη : η ≠ 1) :
    |HeisenbergGroupN.subLaplacian (fun ξ ↦ g (HeisenbergGroupN.koranyiNorm ξ)) η| ≤
      |deriv (deriv g) (HeisenbergGroupN.koranyiNorm η)| +
        ((homDim N : ℝ) - 1) * |deriv g (HeisenbergGroupN.koranyiNorm η)| /
          HeisenbergGroupN.koranyiNorm η := by
  have hρ_pos : 0 < HeisenbergGroupN.koranyiNorm η :=
    lt_of_le_of_ne (HeisenbergGroupN.koranyiNorm_nonneg η)
      (Ne.symm (HeisenbergGroupN.koranyiNorm_eq_zero_iff.not.mpr hη))
  have hρ_diff := (contDiffAt_koranyiNorm_of_ne_one hη).differentiableAt two_ne_zero
  have hg1 : Differentiable ℝ (deriv g) :=
    ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero
  have hne : ∀ᶠ ξ in 𝓝 η, ξ ≠ 1 :=
    ((continuous_koranyiNorm.continuousAt (x := η)).eventually (Ioi_mem_nhds hρ_pos)).mono
      fun ξ hξ h1 ↦ by rw [h1, HeisenbergGroupN.koranyiNorm_one] at hξ; linarith
  have hXX : ∀ j : Fin N,
      HeisenbergGroupN.leftFieldX j
        (HeisenbergGroupN.leftFieldX j (fun ξ ↦ g (HeisenbergGroupN.koranyiNorm ξ))) η =
      deriv (deriv g) (HeisenbergGroupN.koranyiNorm η) *
          HeisenbergGroupN.leftFieldX j HeisenbergGroupN.koranyiNorm η ^ 2 +
        deriv g (HeisenbergGroupN.koranyiNorm η) *
          HeisenbergGroupN.leftFieldX j
            (HeisenbergGroupN.leftFieldX j HeisenbergGroupN.koranyiNorm) η := fun j ↦ by
    have hev : HeisenbergGroupN.leftFieldX j (fun ξ ↦ g (HeisenbergGroupN.koranyiNorm ξ)) =ᶠ[𝓝 η]
        fun ξ ↦ deriv g (HeisenbergGroupN.koranyiNorm ξ) *
          HeisenbergGroupN.leftFieldX j HeisenbergGroupN.koranyiNorm ξ := by
      filter_upwards [hne] with ξ hξ
      have h0 : ξ * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩ = ξ := by ext <;> simp
      have hg0 : DifferentiableAt ℝ g
          (HeisenbergGroupN.koranyiNorm (ξ * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩)) := by
        rw [h0]; exact (hg.differentiable two_ne_zero).differentiableAt
      rw [HeisenbergGroupN.leftFieldX_def, HeisenbergGroupN.leftFieldX_def]
      have hd := (hg0.hasDerivAt.comp (0 : ℝ)
        (differentiableAt_curveX ((contDiffAt_koranyiNorm_of_ne_one hξ).differentiableAt
          two_ne_zero) j).hasDerivAt).deriv
      rwa [h0] at hd
    have hevX : (fun s : ℝ ↦ HeisenbergGroupN.leftFieldX j
        (fun ξ ↦ g (HeisenbergGroupN.koranyiNorm ξ))
        (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =ᶠ[𝓝 (0 : ℝ)]
        fun s ↦ deriv g (HeisenbergGroupN.koranyiNorm (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) *
          HeisenbergGroupN.leftFieldX j HeisenbergGroupN.koranyiNorm
            (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) :=
      (tendsto_curveX η j).eventually hev
    rw [HeisenbergGroupN.leftFieldX_def, hevX.deriv_eq, HeisenbergGroupN.leftFieldX_def]
    have hd := (((hg1 _).hasDerivAt.comp (0 : ℝ) (differentiableAt_curveX hρ_diff j).hasDerivAt).mul
      (differentiableAt_curveX (leftField_koranyiNorm_differentiableAt hη j).1 j).hasDerivAt).deriv
    have h0_pt : η * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩ = η := by ext <;> simp
    simp only [h0_pt, Function.comp_apply, ← HeisenbergGroupN.leftFieldX_def] at hd
    rw [← HeisenbergGroupN.leftFieldX_def]
    exact hd.trans (by ring)
  have hYY : ∀ j : Fin N,
      HeisenbergGroupN.leftFieldY j
        (HeisenbergGroupN.leftFieldY j (fun ξ ↦ g (HeisenbergGroupN.koranyiNorm ξ))) η =
      deriv (deriv g) (HeisenbergGroupN.koranyiNorm η) *
          HeisenbergGroupN.leftFieldY j HeisenbergGroupN.koranyiNorm η ^ 2 +
        deriv g (HeisenbergGroupN.koranyiNorm η) *
          HeisenbergGroupN.leftFieldY j
            (HeisenbergGroupN.leftFieldY j HeisenbergGroupN.koranyiNorm) η := fun j ↦ by
    have hev : HeisenbergGroupN.leftFieldY j (fun ξ ↦ g (HeisenbergGroupN.koranyiNorm ξ)) =ᶠ[𝓝 η]
        fun ξ ↦ deriv g (HeisenbergGroupN.koranyiNorm ξ) *
          HeisenbergGroupN.leftFieldY j HeisenbergGroupN.koranyiNorm ξ := by
      filter_upwards [hne] with ξ hξ
      have h0 : ξ * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩ = ξ := by ext <;> simp
      have hg0 : DifferentiableAt ℝ g
          (HeisenbergGroupN.koranyiNorm (ξ * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩)) := by
        rw [h0]; exact (hg.differentiable two_ne_zero).differentiableAt
      rw [HeisenbergGroupN.leftFieldY_def, HeisenbergGroupN.leftFieldY_def]
      have hd := (hg0.hasDerivAt.comp (0 : ℝ)
        (differentiableAt_curveY ((contDiffAt_koranyiNorm_of_ne_one hξ).differentiableAt
          two_ne_zero) j).hasDerivAt).deriv
      rwa [h0] at hd
    have hevY : (fun s : ℝ ↦ HeisenbergGroupN.leftFieldY j
        (fun ξ ↦ g (HeisenbergGroupN.koranyiNorm ξ))
        (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =ᶠ[𝓝 (0 : ℝ)]
        fun s ↦ deriv g (HeisenbergGroupN.koranyiNorm (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) *
          HeisenbergGroupN.leftFieldY j HeisenbergGroupN.koranyiNorm
            (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) :=
      (tendsto_curveY η j).eventually hev
    rw [HeisenbergGroupN.leftFieldY_def, hevY.deriv_eq, HeisenbergGroupN.leftFieldY_def]
    have hd := (((hg1 _).hasDerivAt.comp (0 : ℝ) (differentiableAt_curveY hρ_diff j).hasDerivAt).mul
      (differentiableAt_curveY (leftField_koranyiNorm_differentiableAt hη j).2 j).hasDerivAt).deriv
    have h0_pt : η * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩ = η := by ext <;> simp
    simp only [h0_pt, Function.comp_apply, ← HeisenbergGroupN.leftFieldY_def] at hd
    rw [← HeisenbergGroupN.leftFieldY_def]
    exact hd.trans (by ring)
  have hlap : HeisenbergGroupN.subLaplacian (fun ξ ↦ g (HeisenbergGroupN.koranyiNorm ξ)) η =
      deriv (deriv g) (HeisenbergGroupN.koranyiNorm η) *
          horizGradNormSq HeisenbergGroupN.koranyiNorm η +
        deriv g (HeisenbergGroupN.koranyiNorm η) *
          HeisenbergGroupN.subLaplacian HeisenbergGroupN.koranyiNorm η := by
    rw [HeisenbergGroupN.subLaplacian_def, HeisenbergGroupN.subLaplacian_def, horizGradNormSq_def]
    simp only [hXX, hYY, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  have hQ : (1 : ℝ) ≤ homDim N := Nat.one_le_cast.mpr (by linarith [two_le_homDim N])
  have hgrad_le : horizGradNormSq HeisenbergGroupN.koranyiNorm η ≤ 1 := by
    rw [horizGradNormSq_koranyiNorm hη, div_le_one (pow_pos hρ_pos 2)]
    exact HeisenbergGroupN.norm_sq_add_norm_sq_le_koranyiNorm_sq η
  have hsub_nn : 0 ≤ HeisenbergGroupN.subLaplacian HeisenbergGroupN.koranyiNorm η := by
    rw [subLaplacian_koranyiNorm hη]; positivity
  have hsub_le : HeisenbergGroupN.subLaplacian HeisenbergGroupN.koranyiNorm η ≤
      ((homDim N : ℝ) - 1) / HeisenbergGroupN.koranyiNorm η := by
    rw [subLaplacian_koranyiNorm hη]
    exact mul_le_of_le_one_right (by positivity)
      ((div_le_one (pow_pos hρ_pos 2)).mpr
        (HeisenbergGroupN.norm_sq_add_norm_sq_le_koranyiNorm_sq η))
  rw [hlap]; refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (horizGradNormSq_nonneg _ _), abs_of_nonneg hsub_nn]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hgrad_le)
    ((mul_le_mul_of_nonneg_left hsub_le (abs_nonneg _)).trans_eq (by ring))

private theorem continuous_deriv_of_contDiff2 {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    Continuous (deriv g) ∧ Continuous (deriv (deriv g)) := by
  have hg1_cd : ContDiff ℝ 1 (deriv g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  exact ⟨hg1_cd.continuous,
    (hg1_cd.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const⟩

private theorem exists_smoothDecayProfile_bounds {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ K₀ K₁ K₂ : ℝ, 0 < K₀ ∧ 0 < K₁ ∧ 0 < K₂ ∧ ∀ {t : ℝ}, 1 / 2 ≤ t →
      smoothDecayProfile δ t ≤ K₀ * t ^ (-δ) ∧
      |deriv (smoothDecayProfile δ) t| ≤ K₁ * t ^ (-δ - 1) ∧
      |deriv (deriv (smoothDecayProfile δ)) t| ≤ K₂ * t ^ (-δ - 2) := by
  have hc0 : Continuous (smoothDecayProfile δ) := (contDiff_smoothDecayProfile δ).continuous
  obtain ⟨hc1, hc2⟩ := continuous_deriv_of_contDiff2 (contDiff_smoothDecayProfile δ)
  have hne : (Icc (1 / 2 : ℝ) 1).Nonempty := ⟨1, right_mem_Icc.mpr (by norm_num)⟩
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn hne hc0.continuousOn
  obtain ⟨t₁, _, ht₁⟩ := isCompact_Icc.exists_isMaxOn hne hc1.abs.continuousOn
  obtain ⟨t₂, _, ht₂⟩ := isCompact_Icc.exists_isMaxOn hne hc2.abs.continuousOn
  let A := max (smoothDecayProfile δ t₀)
    (max |deriv (smoothDecayProfile δ) t₁| |deriv (deriv (smoothDecayProfile δ)) t₂|)
  refine ⟨max A 0 + 1, max A 0 + δ + 1, max A 0 + δ * (δ + 1) + 1,
    by positivity, by positivity, by positivity, fun {t} ht ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  rcases le_or_gt t 1 with ht1 | ht1
  · have hA_le : ∀ {p : ℝ}, p ≤ 0 → max A 0 ≤ max A 0 * t ^ p := fun {p} hp ↦
      le_mul_of_one_le_right (le_max_right _ _)
        ((Real.one_rpow p).symm.trans_le (Real.rpow_le_rpow_of_nonpos ht_pos ht1 hp))
    have h0 : smoothDecayProfile δ t₀ ≤ A := le_max_left _ _
    have h1 : |deriv (smoothDecayProfile δ) t₁| ≤ A :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h2 : |deriv (deriv (smoothDecayProfile δ)) t₂| ≤ A :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hA0 : max A 0 ≤ max A 0 + 1 := by linarith
    have hA1 : max A 0 ≤ max A 0 + δ + 1 := by linarith
    have hA2 : max A 0 ≤ max A 0 + δ * (δ + 1) + 1 := by
      linarith [mul_nonneg hδ (by linarith : 0 ≤ δ + 1)]
    refine ⟨(ht₀ ⟨ht, ht1⟩).trans (h0.trans ((le_max_left A 0).trans ((hA_le (by linarith)).trans
        (mul_le_mul_of_nonneg_right hA0 (Real.rpow_nonneg ht_pos.le (-δ)))))),
      (ht₁ ⟨ht, ht1⟩).trans (h1.trans ((le_max_left A 0).trans ((hA_le (by linarith)).trans
        (mul_le_mul_of_nonneg_right hA1 (Real.rpow_nonneg ht_pos.le (-δ - 1)))))),
      (ht₂ ⟨ht, ht1⟩).trans (h2.trans ((le_max_left A 0).trans ((hA_le (by linarith)).trans
        (mul_le_mul_of_nonneg_right hA2 (Real.rpow_nonneg ht_pos.le (-δ - 2))))))⟩
  · have hev_rpow : ∀ {u : ℝ}, 1 < u → smoothDecayProfile δ =ᶠ[𝓝 u] fun s : ℝ ↦ s ^ (-δ) := by
      intro u hu; filter_upwards [Ioi_mem_nhds hu] with s hs
      have hs1 := mem_Ioi.mp hs
      have hs4 : (4⁻¹ : ℝ) ≤ s := by linarith
      simp [smoothDecayProfile, unitCutoff_eq_zero (by linarith : 2 ≤ 2 * s), max_eq_left hs4]
    have hev1 : deriv (smoothDecayProfile δ) =ᶠ[𝓝 t] fun s : ℝ ↦ (-δ) * s ^ (-δ - 1) := by
      filter_upwards [Ioi_mem_nhds ht1] with s hs
      rw [(hev_rpow (mem_Ioi.mp hs)).deriv_eq]
      exact (Real.hasDerivAt_rpow_const (Or.inl (by linarith [mem_Ioi.mp hs] : s ≠ 0))).deriv
    have hd2 : deriv (deriv (smoothDecayProfile δ)) t = (-δ) * (-δ - 1) * t ^ (-δ - 2) := by
      rw [hev1.deriv_eq]
      have hd' := (HasDerivAt.const_mul (-δ)
        (Real.hasDerivAt_rpow_const (p := -δ - 1) (Or.inl ht_pos.ne'))).deriv
      rw [show -δ - 1 - 1 = -δ - 2 by ring] at hd'
      exact hd'.trans (by ring)
    have hone_le : (1 : ℝ) ≤ max A 0 + 1 := by linarith [le_max_right A 0]
    refine ⟨(hev_rpow ht1).eq_of_nhds.symm ▸
        le_mul_of_one_le_left (Real.rpow_nonneg ht_pos.le (-δ)) hone_le, ?_, ?_⟩
    · rw [hev1.eq_of_nhds, abs_mul, abs_neg, abs_of_nonneg hδ,
        abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
      exact mul_le_mul_of_nonneg_right (by linarith [le_max_right A 0])
        (Real.rpow_nonneg ht_pos.le _)
    · have habs1 : |-δ - 1| = δ + 1 := by
        rw [show -δ - 1 = -(δ + 1) by ring, abs_neg, abs_of_pos (by linarith)]
      rw [hd2, abs_mul, abs_mul, abs_neg, abs_of_nonneg hδ, habs1,
        abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
      exact mul_le_mul_of_nonneg_right (by linarith [le_max_right A 0])
        (Real.rpow_nonneg ht_pos.le _)

private theorem exists_unitCutoff_deriv_bounds :
    ∃ M₁ M₂ : ℝ, 0 < M₁ ∧ 0 < M₂ ∧ ∀ t : ℝ,
      |deriv unitCutoff t| ≤ M₁ ∧ |deriv (deriv unitCutoff) t| ≤ M₂ := by
  obtain ⟨hc1, hc2⟩ := continuous_deriv_of_contDiff2
    (contDiff_unitCutoff.of_le (by simp))
  have hne : (Icc (1 : ℝ) 2).Nonempty := ⟨1, left_mem_Icc.mpr one_le_two⟩
  obtain ⟨t₁, _, ht₁⟩ := isCompact_Icc.exists_isMaxOn hne hc1.abs.continuousOn
  obtain ⟨t₂, _, ht₂⟩ := isCompact_Icc.exists_isMaxOn hne hc2.abs.continuousOn
  refine ⟨max |deriv unitCutoff t₁| 1, max |deriv (deriv unitCutoff) t₂| 1,
    by positivity, by positivity, fun t ↦ ?_⟩
  by_cases ht1 : t < 1
  · have hev : unitCutoff =ᶠ[𝓝 t] 1 := by
      filter_upwards [Iio_mem_nhds ht1] with s hs; exact unitCutoff_eq_one (mem_Iio.mp hs).le
    have hev' : deriv unitCutoff =ᶠ[𝓝 t] 0 := by
      filter_upwards [Iio_mem_nhds ht1] with s hs
      have h' : unitCutoff =ᶠ[𝓝 s] 1 := by
        filter_upwards [Iio_mem_nhds (mem_Iio.mp hs)] with u hu
        exact unitCutoff_eq_one (mem_Iio.mp hu).le
      rw [h'.deriv_eq]; simp
    rw [hev.deriv_eq, hev'.deriv_eq]; simp
  · by_cases ht2 : 2 < t
    · have hev : unitCutoff =ᶠ[𝓝 t] 0 := by
        filter_upwards [Ioi_mem_nhds ht2] with s hs; exact unitCutoff_eq_zero (mem_Ioi.mp hs).le
      have hev' : deriv unitCutoff =ᶠ[𝓝 t] 0 := by
        filter_upwards [Ioi_mem_nhds ht2] with s hs
        have h' : unitCutoff =ᶠ[𝓝 s] 0 := by
          filter_upwards [Ioi_mem_nhds (mem_Ioi.mp hs)] with u hu
          exact unitCutoff_eq_zero (mem_Ioi.mp hu).le
        rw [h'.deriv_eq]; simp
      rw [hev.deriv_eq, hev'.deriv_eq]; simp
    · push Not at ht1 ht2
      exact ⟨(ht₁ ⟨ht1, ht2⟩).trans (le_max_left _ _), (ht₂ ⟨ht1, ht2⟩).trans (le_max_left _ _)⟩

private theorem deriv_comp_div_const {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (a : ℝ) :
    (deriv (fun t : ℝ ↦ g (t / a)) = fun t ↦ deriv g (t / a) * a⁻¹) ∧
    (deriv (deriv (fun t : ℝ ↦ g (t / a))) =
      fun t ↦ deriv (deriv g) (t / a) * (a⁻¹) ^ 2) := by
  have hd1 : deriv (fun t : ℝ ↦ g (t / a)) = fun t ↦ deriv g (t / a) * a⁻¹ :=
    funext fun t ↦ by
      have hd' := (((hg.differentiable two_ne_zero (t / a)).hasDerivAt).comp t
        ((hasDerivAt_id t).div_const a)).deriv
      exact hd'.trans (by ring)
  have hg1 : Differentiable ℝ (deriv g) :=
    ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero
  refine ⟨hd1, funext fun t ↦ ?_⟩
  rw [hd1]
  have hd2 :=
    (((hg1 (t / a)).hasDerivAt.comp t ((hasDerivAt_id t).div_const a)).mul_const a⁻¹).deriv
  exact hd2.trans (by ring)

private theorem radialDecay_annulus_rpow_le {lam δ γ C₀ C_geom : ℝ}
    (hlam : 0 < lam) (hC₀_pos : 0 < C₀) (hC_geom_pos : 0 < C_geom)
    (hC_geom : ∀ {r : ℝ}, 0 < r → ∀ {M : ℝ},
      ∫ η in {η : HeisenbergGroupN N |
        r ≤ HeisenbergGroupN.koranyiNorm η ∧ HeisenbergGroupN.koranyiNorm η ≤ M},
        HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ - (δ + 2) * lam) ≤
      C_geom * r ^ ((1 - lam) * γ - (δ + 2) * lam + homDim N))
    {R : ℝ} (hR_pos : 0 < R) (k : ℕ)
    {D : HeisenbergGroupN N → ℝ} (hD_nn : ∀ η, 0 ≤ D η)
    (hD_pt : ∀ η ∈ {η : HeisenbergGroupN N |
        R / 2 ≤ HeisenbergGroupN.koranyiNorm η ∧ HeisenbergGroupN.koranyiNorm η ≤ 2 * (k : ℝ) * R},
      D η ≤ C₀ * R ^ δ * HeisenbergGroupN.koranyiNorm η ^ (-(δ + 2)))
    (hD_out : ∀ η ∉ {η : HeisenbergGroupN N |
        R / 2 ≤ HeisenbergGroupN.koranyiNorm η ∧ HeisenbergGroupN.koranyiNorm η ≤ 2 * (k : ℝ) * R},
      D η = 0) :
    (∫ η in wholeDomain N,
      HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * 1 * D η ^ lam) ^ (1 / lam) ≤
      (C₀ ^ lam * C_geom * (1 / 2 : ℝ) ^ ((1 - lam) * γ - (δ + 2) * lam + homDim N)) ^ (1 / lam) *
        R ^ (((1 - lam) * γ + homDim N) / lam - 2) := by
  let s_int : ℝ := (1 - lam) * γ - (δ + 2) * lam
  let C_base := C₀ ^ lam * C_geom * (1 / 2 : ℝ) ^ (s_int + homDim N)
  have hC_base_pos : 0 < C_base := by dsimp only [C_base]; positivity
  let C_tot := C_base ^ (1 / lam)
  let E := {η : HeisenbergGroupN N |
    R / 2 ≤ HeisenbergGroupN.koranyiNorm η ∧ HeisenbergGroupN.koranyiNorm η ≤ 2 * (k : ℝ) * R}
  have hE_meas : MeasurableSet E :=
    ((isClosed_le continuous_const continuous_koranyiNorm).inter
      (isClosed_le continuous_koranyiNorm continuous_const)).measurableSet
  have hdom_int : IntegrableOn (fun η : HeisenbergGroupN N ↦
      C₀ ^ lam * R ^ (δ * lam) * HeisenbergGroupN.koranyiNorm η ^ s_int) E :=
    (integrableOn_rpow_koranyiNorm_annulus (half_pos hR_pos) s_int).const_mul
      (C₀ ^ lam * R ^ (δ * lam))
  have hint_eq : ∫ η in wholeDomain N,
      HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * 1 * D η ^ lam =
      ∫ η in E, HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * 1 * D η ^ lam := by
    rw [wholeDomain_def, setIntegral_univ, ← integral_indicator hE_meas]
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    by_cases hηE : η ∈ E
    · simp [hηE]
    · simp [hηE, hD_out η hηE, Real.zero_rpow hlam.ne']
  have hint_le : ∫ η in E, HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * 1 * D η ^ lam ≤
      C_tot ^ lam * R ^ ((1 - lam) * γ - 2 * lam + homDim N) := by
    have hrhs : ∫ η in E, C₀ ^ lam * R ^ (δ * lam) * HeisenbergGroupN.koranyiNorm η ^ s_int ≤
        C_tot ^ lam * R ^ ((1 - lam) * γ - 2 * lam + homDim N) := by
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (hC_geom (half_pos hR_pos)) (by positivity)).trans_eq ?_
      have hhalf : (R / 2) ^ (s_int + homDim N) =
          (1 / 2 : ℝ) ^ (s_int + homDim N) * R ^ (s_int + homDim N) := by
        rw [div_eq_mul_inv, Real.mul_rpow hR_pos.le (by norm_num), one_div]; ring
      have hexp : δ * lam + (s_int + homDim N) = (1 - lam) * γ - 2 * lam + homDim N := by
        dsimp only [s_int]; ring
      calc C₀ ^ lam * R ^ (δ * lam) * (C_geom * (R / 2) ^ (s_int + homDim N))
          = C₀ ^ lam * C_geom * (1 / 2 : ℝ) ^ (s_int + homDim N) *
              (R ^ (δ * lam) * R ^ (s_int + homDim N)) := by rw [hhalf]; ring
        _ = C_base * R ^ ((1 - lam) * γ - 2 * lam + homDim N) := by
            rw [← Real.rpow_add hR_pos, hexp]
        _ = C_tot ^ lam * R ^ ((1 - lam) * γ - 2 * lam + homDim N) := by
            dsimp only [C_tot]; rw [← Real.rpow_mul hC_base_pos.le, one_div_mul_cancel hlam.ne',
              Real.rpow_one]
    by_cases hint : IntegrableOn (fun η ↦
          HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * 1 * D η ^ lam) E
    · refine (setIntegral_mono_on_ae hint hdom_int hE_meas (ae_of_all _ fun η hηE ↦ ?_)).trans hrhs
      have hρ_pos : 0 < HeisenbergGroupN.koranyiNorm η := by linarith [hηE.1]
      have hD_rpow : D η ^ lam ≤
          C₀ ^ lam * R ^ (δ * lam) * HeisenbergGroupN.koranyiNorm η ^ (-(δ + 2) * lam) := by
        refine (Real.rpow_le_rpow (hD_nn η) (hD_pt η hηE) hlam.le).trans_eq ?_
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hρ_pos.le _),
          Real.mul_rpow hC₀_pos.le (Real.rpow_nonneg hR_pos.le _),
          ← Real.rpow_mul hR_pos.le, ← Real.rpow_mul hρ_pos.le]
      refine (mul_three_le (Real.rpow_nonneg hρ_pos.le _) zero_le_one
        (Real.rpow_nonneg (hD_nn η) _) le_rfl le_rfl hD_rpow).trans_eq ?_
      calc HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * 1 *
              (C₀ ^ lam * R ^ (δ * lam) * HeisenbergGroupN.koranyiNorm η ^ (-(δ + 2) * lam))
          = C₀ ^ lam * R ^ (δ * lam) *
              (HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) *
                HeisenbergGroupN.koranyiNorm η ^ (-(δ + 2) * lam)) := by ring
        _ = C₀ ^ lam * R ^ (δ * lam) * HeisenbergGroupN.koranyiNorm η ^ s_int := by
            rw [← Real.rpow_add hρ_pos]; dsimp only [s_int]; congr 2; ring
    · rw [integral_undef hint]
      exact mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hC_base_pos.le _) _)
        (Real.rpow_nonneg hR_pos.le _)
  have hCtot_nn : 0 ≤ C_tot := Real.rpow_nonneg hC_base_pos.le _
  have hhint_nn : 0 ≤ ∫ η in E,
      HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * 1 * D η ^ lam :=
    setIntegral_nonneg hE_meas fun η _ ↦ mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) _) zero_le_one)
      (Real.rpow_nonneg (hD_nn η) _)
  rw [hint_eq]
  refine (Real.rpow_le_rpow hhint_nn hint_le (one_div_nonneg.mpr hlam.le)).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hCtot_nn lam) (Real.rpow_nonneg hR_pos.le _),
    ← Real.rpow_mul hCtot_nn, ← Real.rpow_mul hR_pos.le, mul_one_div_cancel hlam.ne',
    Real.rpow_one, mul_one_div]
  have hexp : ((1 - lam) * γ - 2 * lam + homDim N) / lam =
      ((1 - lam) * γ + homDim N) / lam - 2 := by field_simp; ring
  rw [hexp]

/-- Integral scaling bound for $K_{1,j}(\varphi_{R,k})$ (`\eqref{1-15}`):
for $0 < \lambda$, $0 \le \delta$, $\Lambda \ge Q$, and
$\delta > \frac{\Lambda + (1 - \lambda)\gamma}{\lambda} - 2$, there exists $C > 0$ such that
for all $R \ge 1$ and $k \ge 1$ (in particular, for all sufficiently large $k$),
$$K(\mathbf{H}_N, 1, \gamma, \lambda, \varphi_{R,k}) \le
C R^{((1 - \lambda)\gamma + Q)/\lambda - 2}.$$ -/
theorem radialDecayCutoff_K_le {lam δ Λ γ : ℝ} (hlam : 0 < lam) (hδ : 0 ≤ δ)
    (hΛ : (homDim N : ℝ) ≤ Λ)
    (hδ_gt : (Λ + (1 - lam) * γ) / lam - 2 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ {k : ℕ}, 1 ≤ k →
      subLaplacianTestIntegral (wholeDomain N) (fun _ ↦ 1) γ lam (radialDecayCutoff R k δ) ≤
        C * R ^ (((1 - lam) * γ + homDim N) / lam - 2) := by
  obtain ⟨K₀, K₁, K₂, hK₀, hK₁, hK₂, hprof⟩ := exists_smoothDecayProfile_bounds hδ
  obtain ⟨M₁, M₂, hM₁_pos, hM₂_pos, hM_le⟩ := exists_unitCutoff_deriv_bounds
  have hQ : (1 : ℝ) ≤ homDim N := Nat.one_le_cast.mpr (by linarith [two_le_homDim N])
  let C_lap : ℝ := K₂ + (homDim N : ℝ) * K₁ + K₀ * (4 * M₂ + 2 * (homDim N : ℝ) * M₁) +
    4 * K₁ * M₁ + 1
  have hC_lap_pos : 0 < C_lap := by positivity
  let s_int : ℝ := (1 - lam) * γ - (δ + 2) * lam
  have hs_neg : s_int + homDim N < 0 := by
    have h1 : Λ + (1 - lam) * γ - 2 * lam < δ * lam := by
      have := (div_lt_iff₀ hlam).mp (by linarith : (Λ + (1 - lam) * γ) / lam < δ + 2)
      linarith
    dsimp only [s_int]; linarith
  let C_geom := max 1 ((2 : ℝ) ^ s_int) * (HeisenbergGroupN.unitKoranyiBallVol N).toReal *
    (2 : ℝ) ^ homDim N / (1 - (2 : ℝ) ^ (s_int + homDim N))
  have hC_geom_pos : 0 < C_geom := by
    have hq : (2 : ℝ) ^ (s_int + homDim N) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hs_neg
    dsimp only [C_geom]; positivity [unitKoranyiBallVol_toReal_pos N]
  let C_base := C_lap ^ lam * C_geom * (1 / 2 : ℝ) ^ (s_int + homDim N)
  have hC_base_pos : 0 < C_base := by dsimp only [C_base]; positivity
  let C_tot := C_base ^ (1 / lam)
  refine ⟨C_tot, Real.rpow_pos_of_pos hC_base_pos _, fun {R} hR {k} hk ↦ ?_⟩
  have hR_pos : 0 < R := by linarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let E := {η : HeisenbergGroupN N |
    R / 2 ≤ HeisenbergGroupN.koranyiNorm η ∧ HeisenbergGroupN.koranyiNorm η ≤ 2 * (k : ℝ) * R}
  let ωR : HeisenbergGroupN N → ℝ :=
    fun η ↦ smoothDecayProfile δ (HeisenbergGroupN.koranyiNorm η / R)
  let ξk : HeisenbergGroupN N → ℝ :=
    fun η ↦ unitCutoff (HeisenbergGroupN.koranyiNorm η / ((k : ℝ) * R))
  have hlap_pt : ∀ η ∈ E,
      |HeisenbergGroupN.subLaplacian (radialDecayCutoff R k δ) η| ≤
        C_lap * R ^ δ * HeisenbergGroupN.koranyiNorm η ^ (-(δ + 2)) := by
    intro η ⟨hη₁, hη₂⟩
    set ρ := HeisenbergGroupN.koranyiNorm η
    have hρ_pos : 0 < ρ := by linarith
    have hη_ne : η ≠ 1 := fun h1 ↦ by simp [ρ, h1] at hρ_pos
    have hρ_cd := contDiffAt_koranyiNorm_of_ne_one hη_ne
    have hω_cd : ContDiffAt ℝ 2 (ωR ∘ HeisenbergGroupN.equivProd.symm)
        (HeisenbergGroupN.equivProd η) :=
      (contDiff_smoothDecayProfile δ).contDiffAt.comp _ (hρ_cd.div_const R)
    have hξ_cd : ContDiffAt ℝ 2 (ξk ∘ HeisenbergGroupN.equivProd.symm)
        (HeisenbergGroupN.equivProd η) :=
      ((contDiff_unitCutoff.of_le (by simp)).contDiffAt).comp _
        (hρ_cd.div_const ((k : ℝ) * R))
    have hm := subLaplacian_mul hω_cd hξ_cd
    obtain ⟨hb0, hb1, hb2⟩ := hprof (t := ρ / R) ((le_div_iff₀ hR_pos).mpr (by linarith))
    have hω_le : ωR η ≤ K₀ * R ^ δ * ρ ^ (-δ) := hb0.trans_eq <| by
      rw [div_eq_mul_inv, Real.mul_rpow hρ_pos.le (inv_nonneg.mpr hR_pos.le),
        Real.inv_rpow hR_pos.le, ← Real.rpow_neg hR_pos.le, neg_neg]; ring
    have hgω_cd : ContDiff ℝ 2 (fun t : ℝ ↦ smoothDecayProfile δ (t / R)) :=
      (contDiff_smoothDecayProfile δ).comp (contDiff_id.div_const R)
    obtain ⟨hdω1, hdω2⟩ := deriv_comp_div_const (contDiff_smoothDecayProfile δ) R
    have hω_grad : horizGradNorm ωR η ≤ K₁ * R ^ δ * ρ ^ (-δ - 1) := by
      refine (radial_horizGradNorm_le hgω_cd hη_ne).trans ?_
      rw [congrFun hdω1 ρ, abs_mul, abs_of_nonneg (inv_nonneg.mpr hR_pos.le)]
      refine (mul_le_mul_of_nonneg_right hb1 (inv_nonneg.mpr hR_pos.le)).trans_eq ?_
      rw [div_eq_mul_inv, Real.mul_rpow hρ_pos.le (inv_nonneg.mpr hR_pos.le),
        Real.inv_rpow hR_pos.le, ← Real.rpow_neg hR_pos.le, neg_sub, sub_neg_eq_add,
        add_comm 1 δ, Real.rpow_add hR_pos, Real.rpow_one]
      calc K₁ * (ρ ^ (-δ - 1) * (R ^ δ * R)) * R⁻¹
          = K₁ * ρ ^ (-δ - 1) * R ^ δ * (R * R⁻¹) := by ring
        _ = K₁ * R ^ δ * ρ ^ (-δ - 1) := by rw [mul_inv_cancel₀ hR_pos.ne']; ring
    have hω_lap : |HeisenbergGroupN.subLaplacian ωR η| ≤
        (K₂ + (homDim N : ℝ) * K₁) * R ^ δ * ρ ^ (-(δ + 2)) := by
      refine (radial_abs_subLaplacian_le hgω_cd hη_ne).trans ?_
      rw [congrFun hdω2 ρ, congrFun hdω1 ρ, abs_mul, abs_mul,
        abs_of_nonneg (sq_nonneg (R⁻¹)), abs_of_nonneg (inv_nonneg.mpr hR_pos.le)]
      have hterm1 : |deriv (deriv (smoothDecayProfile δ)) (ρ / R)| * (R⁻¹) ^ 2 ≤
          K₂ * R ^ δ * ρ ^ (-(δ + 2)) :=
        (mul_le_mul_of_nonneg_right hb2 (sq_nonneg _)).trans_eq <| by
          rw [div_eq_mul_inv, Real.mul_rpow hρ_pos.le (inv_nonneg.mpr hR_pos.le),
            Real.inv_rpow hR_pos.le, ← Real.rpow_neg hR_pos.le,
            show -(-δ - 2) = δ + 2 by ring, Real.rpow_add hR_pos,
            show -δ - 2 = -(δ + 2) by ring,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp [hR_pos.ne']
      have hterm2 : ((homDim N : ℝ) - 1) * (|deriv (smoothDecayProfile δ) (ρ / R)| * R⁻¹) / ρ ≤
          (homDim N : ℝ) * K₁ * R ^ δ * ρ ^ (-(δ + 2)) := by
        have hstep := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hb1 (inv_nonneg.mpr hR_pos.le))
          (by linarith : (0 : ℝ) ≤ homDim N - 1)
        refine (div_le_div_of_nonneg_right hstep hρ_pos.le).trans ?_
        have hleQ : ((homDim N : ℝ) - 1) * (K₁ * (ρ / R) ^ (-δ - 1) * R⁻¹) / ρ ≤
            (homDim N : ℝ) * (K₁ * (ρ / R) ^ (-δ - 1) * R⁻¹) / ρ :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hρ_pos.le
        refine hleQ.trans_eq ?_
        rw [div_eq_mul_inv, div_eq_mul_inv, Real.mul_rpow hρ_pos.le (inv_nonneg.mpr hR_pos.le),
          Real.inv_rpow hR_pos.le, ← Real.rpow_neg hR_pos.le, neg_sub, sub_neg_eq_add,
          add_comm 1 δ, Real.rpow_add hR_pos, Real.rpow_one,
          show -(δ + 2) = (-δ - 1) + (-1 : ℝ) by ring, Real.rpow_add hρ_pos, Real.rpow_neg_one]
        calc (homDim N : ℝ) * (K₁ * (ρ ^ (-δ - 1) * (R ^ δ * R)) * R⁻¹) * ρ⁻¹
            = (homDim N : ℝ) * K₁ * ρ ^ (-δ - 1) * R ^ δ * (R * R⁻¹) * ρ⁻¹ := by ring
          _ = (homDim N : ℝ) * K₁ * R ^ δ * (ρ ^ (-δ - 1) * ρ⁻¹) := by
              rw [mul_inv_cancel₀ hR_pos.ne']; ring
      exact (add_le_add hterm1 hterm2).trans_eq (by ring)
    have hξ_bounds : horizGradNorm ξk η ≤ 2 * M₁ * ρ⁻¹ ∧
        |HeisenbergGroupN.subLaplacian ξk η| ≤
          (4 * M₂ + 2 * (homDim N : ℝ) * M₁) * ρ ^ (-2 : ℝ) := by
      by_cases hkR : ρ < (k : ℝ) * R
      · have hev : ξk =ᶠ[𝓝 η] fun _ ↦ (1 : ℝ) := by
          filter_upwards [(continuous_koranyiNorm.continuousAt (x := η)).eventually
            (Iio_mem_nhds hkR)] with ζ hζ
          exact unitCutoff_eq_one ((div_le_one (mul_pos hk_pos hR_pos)).mpr (mem_Iio.mp hζ).le)
        have hg0 : horizGradNorm ξk η = 0 := by
          rw [horizGradNorm_def, horizGradNormSq_def]
          have : ∀ j : Fin N, HeisenbergGroupN.leftFieldX j ξk η ^ 2 +
              HeisenbergGroupN.leftFieldY j ξk η ^ 2 = 0 := fun j ↦ by
            have hevX : (fun s : ℝ ↦ ξk (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =ᶠ[
                𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) := (tendsto_curveX η j).eventually hev
            have hevY : (fun s : ℝ ↦ ξk (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =ᶠ[
                𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) := (tendsto_curveY η j).eventually hev
            rw [HeisenbergGroupN.leftFieldX_def, HeisenbergGroupN.leftFieldY_def,
              hevX.deriv_eq, hevY.deriv_eq]; simp
          simp [this]
        have hl0 : HeisenbergGroupN.subLaplacian ξk η = 0 := by
          rw [subLaplacian_congr_of_eventuallyEq hξ_cd contDiffAt_const hev, subLaplacian_const]
        rw [hg0, hl0, abs_zero]; exact ⟨by positivity, by positivity⟩
      · push Not at hkR
        have hkR_pos : 0 < (k : ℝ) * R := mul_pos hk_pos hR_pos
        have hkr_inv : ((k : ℝ) * R)⁻¹ ≤ 2 * ρ⁻¹ := by
          rw [inv_le_comm₀ (a := (k : ℝ) * R) (b := 2 * ρ⁻¹) hkR_pos (by positivity)]
          have : (2 * ρ⁻¹)⁻¹ = ρ / 2 := by rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
          linarith
        have huc2 : ContDiff ℝ 2 unitCutoff :=
          contDiff_unitCutoff.of_le (by simp)
        have hg_cd : ContDiff ℝ 2 (fun t : ℝ ↦ unitCutoff (t / ((k : ℝ) * R))) :=
          huc2.comp (contDiff_id.div_const ((k : ℝ) * R))
        obtain ⟨hd1_fun, hd2_fun⟩ := deriv_comp_div_const huc2 ((k : ℝ) * R)
        refine ⟨(radial_horizGradNorm_le hg_cd hη_ne).trans ?_,
          (radial_abs_subLaplacian_le hg_cd hη_ne).trans ?_⟩
        · rw [congrFun hd1_fun ρ, abs_mul, abs_of_nonneg (inv_nonneg.mpr hkR_pos.le)]
          exact (mul_le_mul_of_nonneg_right (hM_le _).1 (inv_nonneg.mpr hkR_pos.le)).trans
            (by nlinarith)
        · rw [congrFun hd2_fun ρ, congrFun hd1_fun ρ, abs_mul, abs_mul,
            abs_of_nonneg (sq_nonneg (((k : ℝ) * R)⁻¹)),
            abs_of_nonneg (inv_nonneg.mpr hkR_pos.le)]
          have ht1 : |deriv (deriv unitCutoff) (ρ / ((k : ℝ) * R))| * (((k : ℝ) * R)⁻¹) ^ 2 ≤
              4 * M₂ * ρ ^ (-2 : ℝ) :=
            (mul_le_mul_of_nonneg_right (hM_le _).2 (sq_nonneg _)).trans <| by
              have hsq : (((k : ℝ) * R)⁻¹) ^ 2 ≤ (2 * ρ⁻¹) ^ 2 :=
                pow_le_pow_left₀ (inv_nonneg.mpr hkR_pos.le) hkr_inv 2
              refine (mul_le_mul_of_nonneg_left hsq hM₂_pos.le).trans_eq ?_
              rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hρ_pos.le,
                Real.rpow_natCast]; ring
          have ht2 : ((homDim N : ℝ) - 1) * (|deriv unitCutoff (ρ / ((k : ℝ) * R))| *
              ((k : ℝ) * R)⁻¹) / ρ ≤ 2 * (homDim N : ℝ) * M₁ * ρ ^ (-2 : ℝ) := by
            have hnum : ((homDim N : ℝ) - 1) * (|deriv unitCutoff (ρ / ((k : ℝ) * R))| *
                ((k : ℝ) * R)⁻¹) ≤ (homDim N : ℝ) * (M₁ * (2 * ρ⁻¹)) :=
              mul_le_mul (by linarith)
                (mul_le_mul (hM_le _).1 hkr_inv (inv_nonneg.mpr hkR_pos.le) hM₁_pos.le)
                (by positivity) (by positivity)
            refine (div_le_div_of_nonneg_right hnum hρ_pos.le).trans_eq ?_
            rw [div_eq_mul_inv, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_neg hρ_pos.le, Real.rpow_natCast]; ring
          linarith
    have hρ_pow : ρ ^ (-δ) * ρ ^ (-2 : ℝ) = ρ ^ (-(δ + 2)) := by
      rw [← Real.rpow_add hρ_pos]; congr 1; ring
    have hρ_pow2 : ρ ^ (-δ - 1) * ρ⁻¹ = ρ ^ (-(δ + 2)) := by
      conv_rhs => rw [show -(δ + 2) = (-δ - 1) + (-1 : ℝ) by ring, Real.rpow_add hρ_pos,
        Real.rpow_neg_one]
    have hrad_eq : radialDecayCutoff R k δ = fun ζ ↦ ωR ζ * ξk ζ := by
      ext ζ; dsimp only [radialDecayCutoff, ωR, ξk]
    rw [hrad_eq, hm]
    have htri : |ωR η * HeisenbergGroupN.subLaplacian ξk η +
          2 * horizGradInner ωR ξk η + ξk η * HeisenbergGroupN.subLaplacian ωR η| ≤
        |ωR η * HeisenbergGroupN.subLaplacian ξk η| +
          (|2 * horizGradInner ωR ξk η| + |ξk η * HeisenbergGroupN.subLaplacian ωR η|) := by
      have hreassoc : ωR η * HeisenbergGroupN.subLaplacian ξk η +
            2 * horizGradInner ωR ξk η + ξk η * HeisenbergGroupN.subLaplacian ωR η =
          ωR η * HeisenbergGroupN.subLaplacian ξk η +
            (2 * horizGradInner ωR ξk η + ξk η * HeisenbergGroupN.subLaplacian ωR η) := by ring
      rw [hreassoc]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    have hω_nn : 0 ≤ ωR η := by
      dsimp only [ωR, smoothDecayProfile]
      exact add_nonneg (unitCutoff_nonneg _)
        (mul_nonneg (sub_nonneg.mpr (unitCutoff_le_one _))
          (Real.rpow_nonneg (by linarith [le_max_right (ρ / R) (1 / 4)]) _))
    have hp1 : |ωR η * HeisenbergGroupN.subLaplacian ξk η| ≤
        (K₀ * (4 * M₂ + 2 * (homDim N : ℝ) * M₁)) * R ^ δ * ρ ^ (-(δ + 2)) := by
      rw [abs_mul, abs_of_nonneg hω_nn]
      refine (mul_le_mul hω_le hξ_bounds.2 (abs_nonneg _) (by positivity)).trans_eq ?_
      calc K₀ * R ^ δ * ρ ^ (-δ) * ((4 * M₂ + 2 * (homDim N : ℝ) * M₁) * ρ ^ (-2 : ℝ))
          = (K₀ * (4 * M₂ + 2 * (homDim N : ℝ) * M₁)) * R ^ δ * (ρ ^ (-δ) * ρ ^ (-2 : ℝ)) := by ring
        _ = (K₀ * (4 * M₂ + 2 * (homDim N : ℝ) * M₁)) * R ^ δ * ρ ^ (-(δ + 2)) := by rw [hρ_pow]
    have hp2 : |2 * horizGradInner ωR ξk η| ≤
        (4 * K₁ * M₁) * R ^ δ * ρ ^ (-(δ + 2)) := by
      rw [abs_mul, Nat.abs_ofNat]
      refine (mul_le_mul_of_nonneg_left ((abs_horizGradInner_le ωR ξk η).trans
        (mul_le_mul hω_grad hξ_bounds.1 (horizGradNorm_nonneg _ _) (by positivity)))
        zero_le_two).trans_eq ?_
      calc 2 * (K₁ * R ^ δ * ρ ^ (-δ - 1) * (2 * M₁ * ρ⁻¹))
          = (4 * K₁ * M₁) * R ^ δ * (ρ ^ (-δ - 1) * ρ⁻¹) := by ring
        _ = (4 * K₁ * M₁) * R ^ δ * ρ ^ (-(δ + 2)) := by rw [hρ_pow2]
    have hp3 : |ξk η * HeisenbergGroupN.subLaplacian ωR η| ≤
        (K₂ + (homDim N : ℝ) * K₁) * R ^ δ * ρ ^ (-(δ + 2)) := by
      rw [abs_mul, abs_of_nonneg (unitCutoff_nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (unitCutoff_le_one _)).trans hω_lap
    have hsum_le : (K₀ * (4 * M₂ + 2 * (homDim N : ℝ) * M₁)) * R ^ δ * ρ ^ (-(δ + 2)) +
          ((4 * K₁ * M₁) * R ^ δ * ρ ^ (-(δ + 2)) +
            (K₂ + (homDim N : ℝ) * K₁) * R ^ δ * ρ ^ (-(δ + 2))) ≤
        C_lap * R ^ δ * ρ ^ (-(δ + 2)) := by
      have hnn : 0 ≤ R ^ δ * ρ ^ (-(δ + 2)) :=
        mul_nonneg (Real.rpow_nonneg hR_pos.le _) (Real.rpow_nonneg hρ_pos.le _)
      calc _ = (C_lap - 1) * (R ^ δ * ρ ^ (-(δ + 2))) := by dsimp only [C_lap]; ring
        _ ≤ C_lap * (R ^ δ * ρ ^ (-(δ + 2))) := mul_le_mul_of_nonneg_right (by linarith) hnn
        _ = C_lap * R ^ δ * ρ ^ (-(δ + 2)) := by ring
    exact htri.trans ((add_le_add hp1 (add_le_add hp2 hp3)).trans hsum_le)
  have hzero_out : ∀ η ∉ E,
      |HeisenbergGroupN.subLaplacian (radialDecayCutoff R k δ) η| = 0 := by
    intro η hηE
    rw [abs_eq_zero]
    rcases lt_or_ge (HeisenbergGroupN.koranyiNorm η) (R / 2) with hlt | hge
    · have hev : radialDecayCutoff R k δ =ᶠ[𝓝 η] fun _ ↦ (1 : ℝ) := by
        filter_upwards [(continuous_koranyiNorm.continuousAt (x := η)).eventually
          (Iio_mem_nhds hlt)] with ζ hζ
        exact radialDecayCutoff_eq_one_of_le_half hR_pos hk δ (mem_Iio.mp hζ).le
      rw [subLaplacian_congr_of_eventuallyEq (contDiff_radialDecayCutoff hR_pos hk δ).contDiffAt
        contDiffAt_const hev, subLaplacian_const]
    · have hgt : 2 * (k : ℝ) * R < HeisenbergGroupN.koranyiNorm η := by
        by_contra hle; exact hηE ⟨hge, by linarith⟩
      have hev : radialDecayCutoff R k δ =ᶠ[𝓝 η] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(continuous_koranyiNorm.continuousAt (x := η)).eventually
          (Ioi_mem_nhds hgt)] with ζ hζ
        exact radialDecayCutoff_eq_zero_of_two_mul_le hR_pos hk δ (mem_Ioi.mp hζ).le
      rw [subLaplacian_congr_of_eventuallyEq (contDiff_radialDecayCutoff hR_pos hk δ).contDiffAt
        contDiffAt_const hev, subLaplacian_const]
  rw [subLaplacianTestIntegral_def]
  exact radialDecay_annulus_rpow_le hlam hC_lap_pos hC_geom_pos
    (fun hr ↦ setIntegral_annulus_rpow_le (N := N) hs_neg hr)
    hR_pos k (fun _ ↦ abs_nonneg _) hlap_pt hzero_out

/-- Integral scaling bound for the squared horizontal-gradient test integral of $\varphi_{R,k}$:
for $0 < \lambda$, $0 \le \delta$, $\Lambda \ge Q$, and
$\delta > \frac{\Lambda + (1 - \lambda)\gamma}{\lambda} - 2$, there exists $C > 0$ such that
for all $R \ge 1$ and $k \ge 1$,
$$M(\mathbf{H}_N, 1, \gamma, \lambda, \varphi_{R,k}) \le
C R^{((1 - \lambda)\gamma + Q)/\lambda - 2}.$$ -/
theorem radialDecayCutoff_M_le {lam δ Λ γ : ℝ} (hlam : 0 < lam) (hδ : 0 ≤ δ)
    (hΛ : (homDim N : ℝ) ≤ Λ)
    (hδ_gt : (Λ + (1 - lam) * γ) / lam - 2 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ {k : ℕ}, 1 ≤ k →
      gradSqTestIntegral (wholeDomain N) (fun _ ↦ 1) γ lam (radialDecayCutoff R k δ) ≤
        C * R ^ (((1 - lam) * γ + homDim N) / lam - 2) := by
  obtain ⟨K₀, K₁, _K₂, hK₀, hK₁, _hK₂, hprof⟩ := exists_smoothDecayProfile_bounds hδ
  obtain ⟨M₁, _M₂, hM₁_pos, _hM₂_pos, hM_le⟩ := exists_unitCutoff_deriv_bounds
  let C_gradSq : ℝ := (2 * K₁ ^ 2 + 8 * K₀ ^ 2 * M₁ ^ 2 + 1) * (2 : ℝ) ^ δ
  have hC_gradSq_pos : 0 < C_gradSq := by dsimp only [C_gradSq]; positivity
  let s_int : ℝ := (1 - lam) * γ - (δ + 2) * lam
  have hs_neg : s_int + homDim N < 0 := by
    have h1 : Λ + (1 - lam) * γ - 2 * lam < δ * lam := by
      have := (div_lt_iff₀ hlam).mp (by linarith : (Λ + (1 - lam) * γ) / lam < δ + 2)
      linarith
    dsimp only [s_int]; linarith
  let C_geom := max 1 ((2 : ℝ) ^ s_int) * (HeisenbergGroupN.unitKoranyiBallVol N).toReal *
    (2 : ℝ) ^ homDim N / (1 - (2 : ℝ) ^ (s_int + homDim N))
  have hC_geom_pos : 0 < C_geom := by
    have hq : (2 : ℝ) ^ (s_int + homDim N) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hs_neg
    dsimp only [C_geom]; positivity [unitKoranyiBallVol_toReal_pos N]
  let C_base := C_gradSq ^ lam * C_geom * (1 / 2 : ℝ) ^ (s_int + homDim N)
  have hC_base_pos : 0 < C_base := by dsimp only [C_base]; positivity
  let C_tot := C_base ^ (1 / lam)
  refine ⟨C_tot, Real.rpow_pos_of_pos hC_base_pos _, fun {R} hR {k} hk ↦ ?_⟩
  have hR_pos : 0 < R := by linarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let E := {η : HeisenbergGroupN N |
    R / 2 ≤ HeisenbergGroupN.koranyiNorm η ∧ HeisenbergGroupN.koranyiNorm η ≤ 2 * (k : ℝ) * R}
  let ωR : HeisenbergGroupN N → ℝ :=
    fun η ↦ smoothDecayProfile δ (HeisenbergGroupN.koranyiNorm η / R)
  let ξk : HeisenbergGroupN N → ℝ :=
    fun η ↦ unitCutoff (HeisenbergGroupN.koranyiNorm η / ((k : ℝ) * R))
  have hsq_pt : ∀ η ∈ E,
      horizGradNormSq (radialDecayCutoff R k δ) η ≤
        C_gradSq * R ^ δ * HeisenbergGroupN.koranyiNorm η ^ (-(δ + 2)) := by
    intro η ⟨hη₁, _hη₂⟩
    set ρ := HeisenbergGroupN.koranyiNorm η
    have hρ_pos : 0 < ρ := by linarith
    have hη_ne : η ≠ 1 := fun h1 ↦ by simp [ρ, h1] at hρ_pos
    have hρ_cd := contDiffAt_koranyiNorm_of_ne_one hη_ne
    have hω_cd : ContDiffAt ℝ 2 (ωR ∘ HeisenbergGroupN.equivProd.symm)
        (HeisenbergGroupN.equivProd η) :=
      (contDiff_smoothDecayProfile δ).contDiffAt.comp _ (hρ_cd.div_const R)
    have hξ_cd : ContDiffAt ℝ 2 (ξk ∘ HeisenbergGroupN.equivProd.symm)
        (HeisenbergGroupN.equivProd η) :=
      ((contDiff_unitCutoff.of_le (by simp)).contDiffAt).comp _
        (hρ_cd.div_const ((k : ℝ) * R))
    obtain ⟨hb0, hb1, _⟩ := hprof (t := ρ / R) ((le_div_iff₀ hR_pos).mpr (by linarith))
    have hω_nn : 0 ≤ ωR η := by
      dsimp only [ωR, smoothDecayProfile]
      exact add_nonneg (unitCutoff_nonneg _)
        (mul_nonneg (sub_nonneg.mpr (unitCutoff_le_one _))
          (Real.rpow_nonneg (by linarith [le_max_right (ρ / R) (1 / 4)]) _))
    have hω_le : ωR η ≤ K₀ * R ^ δ * ρ ^ (-δ) := hb0.trans_eq <| by
      rw [div_eq_mul_inv, Real.mul_rpow hρ_pos.le (inv_nonneg.mpr hR_pos.le),
        Real.inv_rpow hR_pos.le, ← Real.rpow_neg hR_pos.le, neg_neg]; ring
    have hgω_cd : ContDiff ℝ 2 (fun t : ℝ ↦ smoothDecayProfile δ (t / R)) :=
      (contDiff_smoothDecayProfile δ).comp (contDiff_id.div_const R)
    obtain ⟨hdω1, _⟩ := deriv_comp_div_const (contDiff_smoothDecayProfile δ) R
    have hω_grad : horizGradNorm ωR η ≤ K₁ * R ^ δ * ρ ^ (-δ - 1) := by
      refine (radial_horizGradNorm_le hgω_cd hη_ne).trans ?_
      rw [congrFun hdω1 ρ, abs_mul, abs_of_nonneg (inv_nonneg.mpr hR_pos.le)]
      refine (mul_le_mul_of_nonneg_right hb1 (inv_nonneg.mpr hR_pos.le)).trans_eq ?_
      rw [div_eq_mul_inv, Real.mul_rpow hρ_pos.le (inv_nonneg.mpr hR_pos.le),
        Real.inv_rpow hR_pos.le, ← Real.rpow_neg hR_pos.le, neg_sub, sub_neg_eq_add,
        add_comm 1 δ, Real.rpow_add hR_pos, Real.rpow_one]
      calc K₁ * (ρ ^ (-δ - 1) * (R ^ δ * R)) * R⁻¹
          = K₁ * ρ ^ (-δ - 1) * R ^ δ * (R * R⁻¹) := by ring
        _ = K₁ * R ^ δ * ρ ^ (-δ - 1) := by rw [mul_inv_cancel₀ hR_pos.ne']; ring
    have hξ_grad : horizGradNorm ξk η ≤ 2 * M₁ * ρ⁻¹ := by
      by_cases hkR : ρ < (k : ℝ) * R
      · have hev : ξk =ᶠ[𝓝 η] fun _ ↦ (1 : ℝ) := by
          filter_upwards [(continuous_koranyiNorm.continuousAt (x := η)).eventually
            (Iio_mem_nhds hkR)] with ζ hζ
          exact unitCutoff_eq_one ((div_le_one (mul_pos hk_pos hR_pos)).mpr (mem_Iio.mp hζ).le)
        have hg0 : horizGradNorm ξk η = 0 := by
          rw [horizGradNorm_def, horizGradNormSq_def]
          have : ∀ j : Fin N, HeisenbergGroupN.leftFieldX j ξk η ^ 2 +
              HeisenbergGroupN.leftFieldY j ξk η ^ 2 = 0 := fun j ↦ by
            have hevX : (fun s : ℝ ↦ ξk (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =ᶠ[
                𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) := (tendsto_curveX η j).eventually hev
            have hevY : (fun s : ℝ ↦ ξk (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =ᶠ[
                𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) := (tendsto_curveY η j).eventually hev
            rw [HeisenbergGroupN.leftFieldX_def, HeisenbergGroupN.leftFieldY_def,
              hevX.deriv_eq, hevY.deriv_eq]; simp
          simp [this]
        rw [hg0]; positivity
      · push Not at hkR
        have hkR_pos : 0 < (k : ℝ) * R := mul_pos hk_pos hR_pos
        have hkr_inv : ((k : ℝ) * R)⁻¹ ≤ 2 * ρ⁻¹ := by
          rw [inv_le_comm₀ (a := (k : ℝ) * R) (b := 2 * ρ⁻¹) hkR_pos (by positivity)]
          have : (2 * ρ⁻¹)⁻¹ = ρ / 2 := by rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
          linarith
        have huc2 : ContDiff ℝ 2 unitCutoff := contDiff_unitCutoff.of_le (by simp)
        have hg_cd : ContDiff ℝ 2 (fun t : ℝ ↦ unitCutoff (t / ((k : ℝ) * R))) :=
          huc2.comp (contDiff_id.div_const ((k : ℝ) * R))
        obtain ⟨hd1_fun, _⟩ := deriv_comp_div_const huc2 ((k : ℝ) * R)
        refine (radial_horizGradNorm_le hg_cd hη_ne).trans ?_
        rw [congrFun hd1_fun ρ, abs_mul, abs_of_nonneg (inv_nonneg.mpr hkR_pos.le)]
        exact (mul_le_mul_of_nonneg_right (hM_le _).1 (inv_nonneg.mpr hkR_pos.le)).trans
          (by nlinarith)
    have hprod_sq : horizGradNormSq (radialDecayCutoff R k δ) η ≤
        2 * ξk η ^ 2 * horizGradNorm ωR η ^ 2 + 2 * ωR η ^ 2 * horizGradNorm ξk η ^ 2 := by
      have hrad_eq : radialDecayCutoff R k δ = fun ζ ↦ ωR ζ * ξk ζ := rfl
      rw [hrad_eq, horizGradNormSq_def, horizGradNorm_sq, horizGradNorm_sq, horizGradNormSq_def,
        horizGradNormSq_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [leftFieldX_mul (hω_cd.differentiableAt two_ne_zero)
          (hξ_cd.differentiableAt two_ne_zero) j,
        leftFieldY_mul (hω_cd.differentiableAt two_ne_zero)
          (hξ_cd.differentiableAt two_ne_zero) j]
      nlinarith [sq_nonneg (HeisenbergGroupN.leftFieldX j ωR η * ξk η -
          ωR η * HeisenbergGroupN.leftFieldX j ξk η),
        sq_nonneg (HeisenbergGroupN.leftFieldY j ωR η * ξk η -
          ωR η * HeisenbergGroupN.leftFieldY j ξk η)]
    have hξ_sq : ξk η ^ 2 ≤ 1 := by
      nlinarith [unitCutoff_nonneg (ρ / ((k : ℝ) * R)), unitCutoff_le_one (ρ / ((k : ℝ) * R))]
    have hω_grad_sq : horizGradNorm ωR η ^ 2 ≤ K₁ ^ 2 * (R ^ δ * ρ ^ (-δ - 1)) ^ 2 :=
      (pow_le_pow_left₀ (horizGradNorm_nonneg _ _) hω_grad 2).trans_eq (by ring)
    have hω_ξ_sq : ωR η ^ 2 * horizGradNorm ξk η ^ 2 ≤
        4 * K₀ ^ 2 * M₁ ^ 2 * (R ^ δ * ρ ^ (-δ - 1)) ^ 2 := by
      have h1 : ωR η * horizGradNorm ξk η ≤
          2 * K₀ * M₁ * (R ^ δ * ρ ^ (-δ - 1)) := by
        refine (mul_le_mul hω_le hξ_grad (horizGradNorm_nonneg _ _) (by positivity)).trans_eq ?_
        have hρ_pow : ρ ^ (-δ) * ρ⁻¹ = ρ ^ (-δ - 1) := by
          rw [show -δ - 1 = -δ + (-1 : ℝ) by ring, Real.rpow_add hρ_pos, Real.rpow_neg_one]
        calc K₀ * R ^ δ * ρ ^ (-δ) * (2 * M₁ * ρ⁻¹)
            = 2 * K₀ * M₁ * (R ^ δ * (ρ ^ (-δ) * ρ⁻¹)) := by ring
          _ = 2 * K₀ * M₁ * (R ^ δ * ρ ^ (-δ - 1)) := by rw [hρ_pow]
      rw [← mul_pow]
      exact (pow_le_pow_left₀ (mul_nonneg hω_nn (horizGradNorm_nonneg _ _)) h1 2).trans_eq (by ring)
    have hsq_factor : (R ^ δ * ρ ^ (-δ - 1)) ^ 2 ≤
        (2 : ℝ) ^ δ * (R ^ δ * ρ ^ (-(δ + 2))) := by
      have hdiv_le : R / ρ ≤ 2 := (div_le_iff₀ hρ_pos).mpr (by linarith)
      have hrpow_div : (R / ρ) ^ δ ≤ (2 : ℝ) ^ δ :=
        Real.rpow_le_rpow (div_nonneg hR_pos.le hρ_pos.le) hdiv_le hδ
      have hsplit : (R ^ δ * ρ ^ (-δ - 1)) ^ 2 =
          (R / ρ) ^ δ * (R ^ δ * ρ ^ (-(δ + 2))) := by
        rw [Real.div_rpow hR_pos.le hρ_pos.le]
        have hρ2 : (ρ ^ (-δ - 1)) ^ 2 = ρ ^ (-δ) * ρ ^ (-(δ + 2)) := by
          rw [sq, ← Real.rpow_add hρ_pos, ← Real.rpow_add hρ_pos]; congr 1; ring
        calc (R ^ δ * ρ ^ (-δ - 1)) ^ 2 = (R ^ δ) ^ 2 * (ρ ^ (-δ - 1)) ^ 2 := by ring
          _ = (R ^ δ) ^ 2 * (ρ ^ (-δ) * ρ ^ (-(δ + 2))) := by rw [hρ2]
          _ = (R ^ δ / ρ ^ δ) * (R ^ δ * ρ ^ (-(δ + 2))) := by
              rw [Real.rpow_neg hρ_pos.le, div_eq_mul_inv]; ring
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right hrpow_div
        (mul_nonneg (Real.rpow_nonneg hR_pos.le _) (Real.rpow_nonneg hρ_pos.le _))
    have hA_le : 2 * ξk η ^ 2 * horizGradNorm ωR η ^ 2 ≤
        2 * (K₁ ^ 2 * (R ^ δ * ρ ^ (-δ - 1)) ^ 2) := by
      have h1 : ξk η ^ 2 * horizGradNorm ωR η ^ 2 ≤ 1 * (K₁ ^ 2 * (R ^ δ * ρ ^ (-δ - 1)) ^ 2) :=
        mul_le_mul hξ_sq hω_grad_sq (sq_nonneg _) zero_le_one
      rw [one_mul] at h1
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h1 zero_le_two
    have hB_le : 2 * ωR η ^ 2 * horizGradNorm ξk η ^ 2 ≤
        2 * (4 * K₀ ^ 2 * M₁ ^ 2 * (R ^ δ * ρ ^ (-δ - 1)) ^ 2) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hω_ξ_sq zero_le_two
    have hAB_le : 2 * (K₁ ^ 2 * (R ^ δ * ρ ^ (-δ - 1)) ^ 2) +
        2 * (4 * K₀ ^ 2 * M₁ ^ 2 * (R ^ δ * ρ ^ (-δ - 1)) ^ 2) ≤
        (2 * K₁ ^ 2 + 8 * K₀ ^ 2 * M₁ ^ 2 + 1) * (R ^ δ * ρ ^ (-δ - 1)) ^ 2 := by
      have hsq_nn : 0 ≤ (R ^ δ * ρ ^ (-δ - 1)) ^ 2 := sq_nonneg _
      calc 2 * (K₁ ^ 2 * (R ^ δ * ρ ^ (-δ - 1)) ^ 2) +
              2 * (4 * K₀ ^ 2 * M₁ ^ 2 * (R ^ δ * ρ ^ (-δ - 1)) ^ 2)
          = (2 * K₁ ^ 2 + 8 * K₀ ^ 2 * M₁ ^ 2) * (R ^ δ * ρ ^ (-δ - 1)) ^ 2 := by ring
        _ ≤ (2 * K₁ ^ 2 + 8 * K₀ ^ 2 * M₁ ^ 2) * (R ^ δ * ρ ^ (-δ - 1)) ^ 2 +
              (R ^ δ * ρ ^ (-δ - 1)) ^ 2 := le_add_of_nonneg_right hsq_nn
        _ = (2 * K₁ ^ 2 + 8 * K₀ ^ 2 * M₁ ^ 2 + 1) * (R ^ δ * ρ ^ (-δ - 1)) ^ 2 := by ring
    calc horizGradNormSq (radialDecayCutoff R k δ) η
        ≤ 2 * (K₁ ^ 2 * (R ^ δ * ρ ^ (-δ - 1)) ^ 2) +
            2 * (4 * K₀ ^ 2 * M₁ ^ 2 * (R ^ δ * ρ ^ (-δ - 1)) ^ 2) :=
          hprod_sq.trans (add_le_add hA_le hB_le)
      _ ≤ (2 * K₁ ^ 2 + 8 * K₀ ^ 2 * M₁ ^ 2 + 1) * (R ^ δ * ρ ^ (-δ - 1)) ^ 2 := hAB_le
      _ ≤ (2 * K₁ ^ 2 + 8 * K₀ ^ 2 * M₁ ^ 2 + 1) *
            ((2 : ℝ) ^ δ * (R ^ δ * ρ ^ (-(δ + 2)))) :=
          mul_le_mul_of_nonneg_left hsq_factor (by positivity)
      _ = C_gradSq * R ^ δ * ρ ^ (-(δ + 2)) := by dsimp only [C_gradSq]; ring
  have hzero_out : ∀ η ∉ E, horizGradNormSq (radialDecayCutoff R k δ) η = 0 := by
    intro η hηE
    rcases lt_or_ge (HeisenbergGroupN.koranyiNorm η) (R / 2) with hlt | hge
    · have hev : radialDecayCutoff R k δ =ᶠ[𝓝 η] fun _ ↦ (1 : ℝ) := by
        filter_upwards [(continuous_koranyiNorm.continuousAt (x := η)).eventually
          (Iio_mem_nhds hlt)] with ζ hζ
        exact radialDecayCutoff_eq_one_of_le_half hR_pos hk δ (mem_Iio.mp hζ).le
      rw [horizGradNormSq_def]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hevX : (fun s : ℝ ↦ radialDecayCutoff R k δ
          (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
        (tendsto_curveX η j).eventually hev
      have hevY : (fun s : ℝ ↦ radialDecayCutoff R k δ
          (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
        (tendsto_curveY η j).eventually hev
      rw [HeisenbergGroupN.leftFieldX_def, HeisenbergGroupN.leftFieldY_def,
        Filter.EventuallyEq.deriv_eq hevX, Filter.EventuallyEq.deriv_eq hevY]; simp
    · have hgt : 2 * (k : ℝ) * R < HeisenbergGroupN.koranyiNorm η := by
        by_contra hle; exact hηE ⟨hge, by linarith⟩
      have hev : radialDecayCutoff R k δ =ᶠ[𝓝 η] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(continuous_koranyiNorm.continuousAt (x := η)).eventually
          (Ioi_mem_nhds hgt)] with ζ hζ
        exact radialDecayCutoff_eq_zero_of_two_mul_le hR_pos hk δ (mem_Ioi.mp hζ).le
      rw [horizGradNormSq_def]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hevX : (fun s : ℝ ↦ radialDecayCutoff R k δ
          (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) :=
        (tendsto_curveX η j).eventually hev
      have hevY : (fun s : ℝ ↦ radialDecayCutoff R k δ
          (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) :=
        (tendsto_curveY η j).eventually hev
      rw [HeisenbergGroupN.leftFieldX_def, HeisenbergGroupN.leftFieldY_def,
        Filter.EventuallyEq.deriv_eq hevX, Filter.EventuallyEq.deriv_eq hevY]; simp
  rw [gradSqTestIntegral_def]
  exact radialDecay_annulus_rpow_le hlam hC_gradSq_pos hC_geom_pos
    (fun hr ↦ setIntegral_annulus_rpow_le (N := N) hs_neg hr)
    hR_pos k (horizGradNormSq_nonneg _) hsq_pt hzero_out

end TestFunction2

end Papers.arxiv_2106_01724
