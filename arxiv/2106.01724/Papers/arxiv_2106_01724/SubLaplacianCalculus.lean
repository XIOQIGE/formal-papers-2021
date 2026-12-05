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

public import Papers.arxiv_2106_01724.Definitions

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Sub-Laplacian Calculus, Half-Space Weights, and Admissible Weighted Cutoffs

This module develops the product and power chain rules for the horizontal vector fields and
sub-Laplacian $\Delta_{\mathrm{H}}$ on `HeisenbergGroupN N`, computes the exact horizontal
gradients and sub-Laplacians of affine half-space weights $w(\eta)^\alpha$, and proves test
function admissibility (`IsAdmissibleTest`) for weighted cutoffs $w_+^\alpha \varphi^b$.

## Main declarations

- **Sub-Laplacian product & power rules**: `leftFieldX_mul`, `leftFieldY_mul`, `subLaplacian_mul`,
  `contDiff_posPart_rpow`, `subLaplacian_rpow`, `subLaplacian_rpow_ge`,
  `subLaplacian_mul_rpow_ge`.
- **Affine half-space weights**: `affineWeight`, `affineHalfSpace`, `affinePowerWeight`,
  `subLaplacian_affineWeight`, `horizGradNorm_affinePowerWeight`,
  `subLaplacian_affinePowerWeight_eq`, `subLaplacian_affinePowerWeight_nonneg`.
- **Test function admissibility**: `isAdmissibleTest_rpow_wholeDomain`,
  `isAdmissibleTest_affinePowerWeight_mul_rpow`.

## Source correspondence

* `main.tex` (`arXiv:2106.01724`):
  * Section 1, Remark 1.4: `affineWeight`, `affineHalfSpace`, `affinePowerWeight`.
  * Section 2, Lemma 2.2 (`\eqref{es-3}`): `subLaplacian_mul`, `subLaplacian_rpow`,
    `subLaplacian_mul_rpow_ge`, `subLaplacian_affinePowerWeight_nonneg`,
    `isAdmissibleTest_affinePowerWeight_mul_rpow`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_01724

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Product and Power Chain Rules for the Sub-Laplacian -/

section SubLaplacianRules

variable {N : ℕ}

private abbrev ProdSpace (N : ℕ) := EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × ℝ

private theorem curveX_eq_prod (η : HeisenbergGroupN N) (j : Fin N) :
    (fun s : ℝ ↦
        HeisenbergGroupN.equivProd (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =
      fun s : ℝ ↦ (η.x + s • EuclideanSpace.single j 1, η.y, η.τ - 2 * (s * η.y j)) := by
  ext s
  · simp
  · simp
  · have hin : inner ℝ (s • EuclideanSpace.single j (1 : ℝ)) η.y = s * η.y j := by
      rw [real_inner_smul_left, EuclideanSpace.inner_single_left]; simp
    simp only [HeisenbergGroupN.equivProd_apply, HeisenbergGroupN.mul_τ,
      inner_zero_right, zero_sub, hin]; ring

private theorem curveY_eq_prod (η : HeisenbergGroupN N) (j : Fin N) :
    (fun s : ℝ ↦
        HeisenbergGroupN.equivProd (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =
      fun s : ℝ ↦ (η.x, η.y + s • EuclideanSpace.single j 1, η.τ + 2 * (s * η.x j)) := by
  ext s
  · simp
  · simp
  · have hin : inner ℝ η.x (s • EuclideanSpace.single j (1 : ℝ)) = s * η.x j := by
      rw [real_inner_smul_right, EuclideanSpace.inner_single_right]; simp
    simp only [HeisenbergGroupN.equivProd_apply, HeisenbergGroupN.mul_τ,
      inner_zero_left, sub_zero, hin]; ring

private theorem differentiableAt_curve_X {f : HeisenbergGroupN N → ℝ} {η : HeisenbergGroupN N}
    (hf : DifferentiableAt ℝ (f ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η))
    (j : Fin N) :
    DifferentiableAt ℝ (fun s : ℝ ↦ f (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) 0 := by
  have h0 : HeisenbergGroupN.equivProd (η * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩) =
      HeisenbergGroupN.equivProd η := by ext <;> simp
  have hdiff_curve : DifferentiableAt ℝ (fun s : ℝ ↦
      HeisenbergGroupN.equivProd (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) 0 := by
    rw [curveX_eq_prod]; fun_prop
  let F := f ∘ HeisenbergGroupN.equivProd.symm
  let γ : ℝ → ProdSpace N :=
    fun s ↦ HeisenbergGroupN.equivProd (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)
  have hf' : DifferentiableAt ℝ F (γ 0) := by
    change DifferentiableAt ℝ (f ∘ HeisenbergGroupN.equivProd.symm)
      (HeisenbergGroupN.equivProd (η * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩))
    rwa [h0]
  exact hf'.comp (0 : ℝ) hdiff_curve

private theorem differentiableAt_curve_Y {f : HeisenbergGroupN N → ℝ} {η : HeisenbergGroupN N}
    (hf : DifferentiableAt ℝ (f ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η))
    (j : Fin N) :
    DifferentiableAt ℝ (fun s : ℝ ↦ f (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) 0 := by
  have h0 : HeisenbergGroupN.equivProd (η * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩) =
      HeisenbergGroupN.equivProd η := by ext <;> simp
  have hdiff_curve : DifferentiableAt ℝ (fun s : ℝ ↦
      HeisenbergGroupN.equivProd (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) 0 := by
    rw [curveY_eq_prod]; fun_prop
  let F := f ∘ HeisenbergGroupN.equivProd.symm
  let γ : ℝ → ProdSpace N :=
    fun s ↦ HeisenbergGroupN.equivProd (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)
  have hf' : DifferentiableAt ℝ F (γ 0) := by
    change DifferentiableAt ℝ (f ∘ HeisenbergGroupN.equivProd.symm)
      (HeisenbergGroupN.equivProd (η * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩))
    rwa [h0]
  exact hf'.comp (0 : ℝ) hdiff_curve

private theorem leftFieldX_differentiableAt_of_contDiffAt {f : HeisenbergGroupN N → ℝ}
    {η : HeisenbergGroupN N}
    (hf : ContDiffAt ℝ 2 (f ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η))
    (j : Fin N) :
    DifferentiableAt ℝ (HeisenbergGroupN.leftFieldX j f ∘ HeisenbergGroupN.equivProd.symm)
      (HeisenbergGroupN.equivProd η) := by
  let F := f ∘ HeisenbergGroupN.equivProd.symm
  obtain ⟨u, hu, h'u⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  rcases _root_.mem_nhds_iff.mp hu with ⟨v, hv, hv_open, hpv⟩
  have hev : (HeisenbergGroupN.leftFieldX j f ∘ HeisenbergGroupN.equivProd.symm) =ᶠ[
      𝓝 (HeisenbergGroupN.equivProd η)]
      fun p : ProdSpace N ↦
        fderiv ℝ F p (EuclideanSpace.single j 1, 0, 0) - 2 * p.2.1 j * fderiv ℝ F p (0, 0, 1) := by
    filter_upwards [hv_open.mem_nhds hpv] with p hp
    have hdiff : DifferentiableAt ℝ F p :=
      ((h'u.mono hv p hp).contDiffAt (hv_open.mem_nhds hp)).differentiableAt two_ne_zero
    have hξ : HeisenbergGroupN.equivProd (HeisenbergGroupN.equivProd.symm p) = p :=
      HeisenbergGroupN.equivProd.apply_symm_apply p
    have hdiff' : DifferentiableAt ℝ F
        (HeisenbergGroupN.equivProd (HeisenbergGroupN.equivProd.symm p)) := by rwa [hξ]
    change HeisenbergGroupN.leftFieldX j f (HeisenbergGroupN.equivProd.symm p) = _
    rw [HeisenbergGroupN.leftFieldX_eq_fderiv j hdiff',
      HeisenbergGroupN.centralDeriv_eq_fderiv hdiff', hξ]
    rfl
  rw [hev.differentiableAt_iff]
  have hF' : DifferentiableAt ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η) :=
    (hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have happ1 : DifferentiableAt ℝ (fun p : ProdSpace N ↦
      fderiv ℝ F p (EuclideanSpace.single j 1, 0, 0)) (HeisenbergGroupN.equivProd η) :=
    hF'.clm_apply (differentiableAt_const _)
  have happ2 : DifferentiableAt ℝ (fun p : ProdSpace N ↦
      fderiv ℝ F p (0, 0, 1)) (HeisenbergGroupN.equivProd η) :=
    hF'.clm_apply (differentiableAt_const _)
  let hyj_clm : ProdSpace N →L[ℝ] ℝ :=
    (EuclideanSpace.proj j).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  exact happ1.sub (((differentiableAt_const (2 : ℝ)).mul hyj_clm.differentiableAt).mul happ2)

private theorem leftFieldY_differentiableAt_of_contDiffAt {f : HeisenbergGroupN N → ℝ}
    {η : HeisenbergGroupN N}
    (hf : ContDiffAt ℝ 2 (f ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η))
    (j : Fin N) :
    DifferentiableAt ℝ (HeisenbergGroupN.leftFieldY j f ∘ HeisenbergGroupN.equivProd.symm)
      (HeisenbergGroupN.equivProd η) := by
  let F := f ∘ HeisenbergGroupN.equivProd.symm
  obtain ⟨u, hu, h'u⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  rcases _root_.mem_nhds_iff.mp hu with ⟨v, hv, hv_open, hpv⟩
  have hev : (HeisenbergGroupN.leftFieldY j f ∘ HeisenbergGroupN.equivProd.symm) =ᶠ[
      𝓝 (HeisenbergGroupN.equivProd η)]
      fun p : ProdSpace N ↦
        fderiv ℝ F p (0, EuclideanSpace.single j 1, 0) + 2 * p.1 j * fderiv ℝ F p (0, 0, 1) := by
    filter_upwards [hv_open.mem_nhds hpv] with p hp
    have hdiff : DifferentiableAt ℝ F p :=
      ((h'u.mono hv p hp).contDiffAt (hv_open.mem_nhds hp)).differentiableAt two_ne_zero
    have hξ : HeisenbergGroupN.equivProd (HeisenbergGroupN.equivProd.symm p) = p :=
      HeisenbergGroupN.equivProd.apply_symm_apply p
    have hdiff' : DifferentiableAt ℝ F
        (HeisenbergGroupN.equivProd (HeisenbergGroupN.equivProd.symm p)) := by rwa [hξ]
    change HeisenbergGroupN.leftFieldY j f (HeisenbergGroupN.equivProd.symm p) = _
    rw [HeisenbergGroupN.leftFieldY_eq_fderiv j hdiff',
      HeisenbergGroupN.centralDeriv_eq_fderiv hdiff', hξ]
    rfl
  rw [hev.differentiableAt_iff]
  have hF' : DifferentiableAt ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η) :=
    (hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have happ1 : DifferentiableAt ℝ (fun p : ProdSpace N ↦
      fderiv ℝ F p (0, EuclideanSpace.single j 1, 0)) (HeisenbergGroupN.equivProd η) :=
    hF'.clm_apply (differentiableAt_const _)
  have happ2 : DifferentiableAt ℝ (fun p : ProdSpace N ↦
      fderiv ℝ F p (0, 0, 1)) (HeisenbergGroupN.equivProd η) :=
    hF'.clm_apply (differentiableAt_const _)
  let hxj_clm : ProdSpace N →L[ℝ] ℝ :=
    (EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ℝ _ _)
  exact happ1.add (((differentiableAt_const (2 : ℝ)).mul hxj_clm.differentiableAt).mul happ2)

/-- Product rule for the left-invariant horizontal vector field $X_j$. -/
theorem leftFieldX_mul {f g : HeisenbergGroupN N → ℝ} {η : HeisenbergGroupN N}
    (hf : DifferentiableAt ℝ (f ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η))
    (hg : DifferentiableAt ℝ (g ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η))
    (j : Fin N) :
    HeisenbergGroupN.leftFieldX j (fun ξ ↦ f ξ * g ξ) η =
      HeisenbergGroupN.leftFieldX j f η * g η + f η * HeisenbergGroupN.leftFieldX j g η := by
  have h1 := differentiableAt_curve_X hf j
  have h2 := differentiableAt_curve_X hg j
  have hmul : η * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩ = η := by ext <;> simp
  rw [HeisenbergGroupN.leftFieldX_def, HeisenbergGroupN.leftFieldX_def,
    HeisenbergGroupN.leftFieldX_def]
  have hder := (h1.hasDerivAt.mul h2.hasDerivAt).deriv
  rw [hmul] at hder
  exact hder

/-- Product rule for the left-invariant horizontal vector field $Y_j$. -/
theorem leftFieldY_mul {f g : HeisenbergGroupN N → ℝ} {η : HeisenbergGroupN N}
    (hf : DifferentiableAt ℝ (f ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η))
    (hg : DifferentiableAt ℝ (g ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η))
    (j : Fin N) :
    HeisenbergGroupN.leftFieldY j (fun ξ ↦ f ξ * g ξ) η =
      HeisenbergGroupN.leftFieldY j f η * g η + f η * HeisenbergGroupN.leftFieldY j g η := by
  have h1 := differentiableAt_curve_Y hf j
  have h2 := differentiableAt_curve_Y hg j
  have hmul : η * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩ = η := by ext <;> simp
  rw [HeisenbergGroupN.leftFieldY_def, HeisenbergGroupN.leftFieldY_def,
    HeisenbergGroupN.leftFieldY_def]
  have hder := (h1.hasDerivAt.mul h2.hasDerivAt).deriv
  rw [hmul] at hder
  exact hder

/-- Leibniz product formula for the sub-Laplacian:
$\Delta_{\mathrm{H}}(fg) = f \Delta_{\mathrm{H}} g + 2 \nabla_{\mathrm{H}} f \cdot
\nabla_{\mathrm{H}} g + g \Delta_{\mathrm{H}} f$. -/
theorem subLaplacian_mul {f g : HeisenbergGroupN N → ℝ} {η : HeisenbergGroupN N}
    (hf : ContDiffAt ℝ 2 (f ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η))
    (hg : ContDiffAt ℝ 2 (g ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η)) :
    HeisenbergGroupN.subLaplacian (fun ξ ↦ f ξ * g ξ) η =
      f η * HeisenbergGroupN.subLaplacian g η +
        2 * horizGradInner f g η +
        g η * HeisenbergGroupN.subLaplacian f η := by
  obtain ⟨uf, huf, h'uf⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  rcases _root_.mem_nhds_iff.mp huf with ⟨vf, hvf, hvf_open, hpvf⟩
  obtain ⟨ug, hug, h'ug⟩ := hg.contDiffOn (m := 2) le_rfl (by simp)
  rcases _root_.mem_nhds_iff.mp hug with ⟨vg, hvg, hvg_open, hpvg⟩
  have hev_prod : ∀ᶠ p in 𝓝 (HeisenbergGroupN.equivProd η),
      DifferentiableAt ℝ (f ∘ HeisenbergGroupN.equivProd.symm) p ∧
        DifferentiableAt ℝ (g ∘ HeisenbergGroupN.equivProd.symm) p := by
    filter_upwards [hvf_open.mem_nhds hpvf, hvg_open.mem_nhds hpvg] with p hpf hpg
    exact ⟨((h'uf.mono hvf p hpf).contDiffAt (hvf_open.mem_nhds hpf)).differentiableAt two_ne_zero,
      ((h'ug.mono hvg p hpg).contDiffAt (hvg_open.mem_nhds hpg)).differentiableAt two_ne_zero⟩
  have hXt : ∀ j : Fin N, Tendsto
      (fun s : ℝ ↦ HeisenbergGroupN.equivProd (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩))
      (𝓝 (0 : ℝ)) (𝓝 (HeisenbergGroupN.equivProd η)) := fun j ↦ by
    have h0 : HeisenbergGroupN.equivProd (η * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩) =
        HeisenbergGroupN.equivProd η := by ext <;> simp
    have hcont : Continuous (fun s : ℝ ↦
        HeisenbergGroupN.equivProd (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) := by
      rw [curveX_eq_prod]; fun_prop
    have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto
    rwa [h0] at ht
  have hYt : ∀ j : Fin N, Tendsto
      (fun s : ℝ ↦ HeisenbergGroupN.equivProd (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩))
      (𝓝 (0 : ℝ)) (𝓝 (HeisenbergGroupN.equivProd η)) := fun j ↦ by
    have h0 : HeisenbergGroupN.equivProd (η * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩) =
        HeisenbergGroupN.equivProd η := by ext <;> simp
    have hcont : Continuous (fun s : ℝ ↦
        HeisenbergGroupN.equivProd (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) := by
      rw [curveY_eq_prod]; fun_prop
    have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto
    rwa [h0] at ht
  simp only [HeisenbergGroupN.subLaplacian_def, horizGradInner_def, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hXX : HeisenbergGroupN.leftFieldX j
      (HeisenbergGroupN.leftFieldX j (fun ξ ↦ f ξ * g ξ)) η =
      HeisenbergGroupN.leftFieldX j (HeisenbergGroupN.leftFieldX j f) η * g η +
        2 * (HeisenbergGroupN.leftFieldX j f η * HeisenbergGroupN.leftFieldX j g η) +
        f η * HeisenbergGroupN.leftFieldX j (HeisenbergGroupN.leftFieldX j g) η := by
    have hev_X : HeisenbergGroupN.leftFieldX j (fun ξ ↦ f ξ * g ξ) =ᶠ[𝓝 η]
        fun ξ ↦ HeisenbergGroupN.leftFieldX j f ξ * g ξ +
          f ξ * HeisenbergGroupN.leftFieldX j g ξ := by
      have ht_nhds : Tendsto HeisenbergGroupN.homeomorphProd (𝓝 η)
          (𝓝 (HeisenbergGroupN.equivProd η)) :=
        HeisenbergGroupN.homeomorphProd.continuous.continuousAt.tendsto
      filter_upwards [ht_nhds.eventually hev_prod] with ξ ⟨hξf, hξg⟩
      exact leftFieldX_mul hξf hξg j
    have hev_s : (fun s : ℝ ↦ HeisenbergGroupN.leftFieldX j (fun ξ ↦ f ξ * g ξ)
        (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =ᶠ[𝓝 (0 : ℝ)]
        fun s : ℝ ↦ HeisenbergGroupN.leftFieldX j f (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) *
            g (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) +
          f (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) *
            HeisenbergGroupN.leftFieldX j g (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) := by
      have ht_grp : Tendsto (fun s : ℝ ↦ η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)
          (𝓝 (0 : ℝ)) (𝓝 η) := by
        have hcomp : (fun s : ℝ ↦ η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) =
            HeisenbergGroupN.homeomorphProd.symm ∘
              (fun s : ℝ ↦
                HeisenbergGroupN.equivProd (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) :=
          funext fun s ↦ (HeisenbergGroupN.homeomorphProd.symm_apply_apply _).symm
        rw [hcomp]
        simpa using (HeisenbergGroupN.homeomorphProd.symm.continuous.continuousAt.tendsto).comp
          (hXt j)
      exact ht_grp.eventually hev_X
    rw [HeisenbergGroupN.leftFieldX_def, hev_s.deriv_eq]
    have hXf_d := differentiableAt_curve_X (leftFieldX_differentiableAt_of_contDiffAt hf j) j
    have hXg_d := differentiableAt_curve_X (leftFieldX_differentiableAt_of_contDiffAt hg j) j
    have hf_d := differentiableAt_curve_X (hf.differentiableAt two_ne_zero) j
    have hg_d := differentiableAt_curve_X (hg.differentiableAt two_ne_zero) j
    have hder := ((hXf_d.hasDerivAt.mul hg_d.hasDerivAt).add
      (hf_d.hasDerivAt.mul hXg_d.hasDerivAt)).deriv
    have hmul : η * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩ = η := by ext <;> simp
    change deriv (fun s : ℝ ↦
        HeisenbergGroupN.leftFieldX j f (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) *
            g (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) +
          f (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) *
            HeisenbergGroupN.leftFieldX j g (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) 0 = _
      at hder
    rw [hder]
    simp only [hmul, ← HeisenbergGroupN.leftFieldX_def]
    ring
  have hYY : HeisenbergGroupN.leftFieldY j
      (HeisenbergGroupN.leftFieldY j (fun ξ ↦ f ξ * g ξ)) η =
      HeisenbergGroupN.leftFieldY j (HeisenbergGroupN.leftFieldY j f) η * g η +
        2 * (HeisenbergGroupN.leftFieldY j f η * HeisenbergGroupN.leftFieldY j g η) +
        f η * HeisenbergGroupN.leftFieldY j (HeisenbergGroupN.leftFieldY j g) η := by
    have hev_Y : HeisenbergGroupN.leftFieldY j (fun ξ ↦ f ξ * g ξ) =ᶠ[𝓝 η]
        fun ξ ↦ HeisenbergGroupN.leftFieldY j f ξ * g ξ +
          f ξ * HeisenbergGroupN.leftFieldY j g ξ := by
      have ht_nhds : Tendsto HeisenbergGroupN.homeomorphProd (𝓝 η)
          (𝓝 (HeisenbergGroupN.equivProd η)) :=
        HeisenbergGroupN.homeomorphProd.continuous.continuousAt.tendsto
      filter_upwards [ht_nhds.eventually hev_prod] with ξ ⟨hξf, hξg⟩
      exact leftFieldY_mul hξf hξg j
    have hev_s : (fun s : ℝ ↦ HeisenbergGroupN.leftFieldY j (fun ξ ↦ f ξ * g ξ)
        (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =ᶠ[𝓝 (0 : ℝ)]
        fun s : ℝ ↦ HeisenbergGroupN.leftFieldY j f (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) *
            g (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) +
          f (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) *
            HeisenbergGroupN.leftFieldY j g (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) := by
      have ht_grp : Tendsto (fun s : ℝ ↦ η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)
          (𝓝 (0 : ℝ)) (𝓝 η) := by
        have hcomp : (fun s : ℝ ↦ η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) =
            HeisenbergGroupN.homeomorphProd.symm ∘
              (fun s : ℝ ↦
                HeisenbergGroupN.equivProd (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) :=
          funext fun s ↦ (HeisenbergGroupN.homeomorphProd.symm_apply_apply _).symm
        rw [hcomp]
        simpa using (HeisenbergGroupN.homeomorphProd.symm.continuous.continuousAt.tendsto).comp
          (hYt j)
      exact ht_grp.eventually hev_Y
    rw [HeisenbergGroupN.leftFieldY_def, hev_s.deriv_eq]
    have hYf_d := differentiableAt_curve_Y (leftFieldY_differentiableAt_of_contDiffAt hf j) j
    have hYg_d := differentiableAt_curve_Y (leftFieldY_differentiableAt_of_contDiffAt hg j) j
    have hf_d := differentiableAt_curve_Y (hf.differentiableAt two_ne_zero) j
    have hg_d := differentiableAt_curve_Y (hg.differentiableAt two_ne_zero) j
    have hder := ((hYf_d.hasDerivAt.mul hg_d.hasDerivAt).add
      (hf_d.hasDerivAt.mul hYg_d.hasDerivAt)).deriv
    have hmul : η * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩ = η := by ext <;> simp
    change deriv (fun s : ℝ ↦
        HeisenbergGroupN.leftFieldY j f (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) *
            g (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) +
          f (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) *
            HeisenbergGroupN.leftFieldY j g (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) 0 = _
      at hder
    rw [hder]
    simp only [hmul, ← HeisenbergGroupN.leftFieldY_def]
    ring
  rw [hXX, hYY]
  ring

private theorem hasDerivAt_posPart_rpow {b : ℝ} (hb : 1 < b) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max s 0) ^ b) (b * (max t 0) ^ (b - 1)) t := by
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · have hev : (fun s : ℝ ↦ (max s 0) ^ b) =ᶠ[𝓝 t] 0 := by
      filter_upwards [Iio_mem_nhds hneg] with s hs
      simp [max_eq_right (mem_Iio.mp hs).le, Real.zero_rpow (by linarith : b ≠ 0)]
    have hval : b * (max t 0) ^ (b - 1) = 0 := by
      simp [max_eq_right hneg.le, Real.zero_rpow (by linarith : b - 1 ≠ 0)]
    rw [hval]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add]
    have h0 : (max (0 : ℝ) 0) ^ b = 0 := by
      simp [Real.zero_rpow (by linarith : b ≠ 0)]
    have hval : b * (max (0 : ℝ) 0) ^ (b - 1) = 0 := by
      simp [Real.zero_rpow (by linarith : b - 1 ≠ 0)]
    rw [h0, hval]
    have hb1 : 0 < b - 1 := by linarith
    have htend1 : Tendsto (fun s : ℝ ↦ (max s 0) ^ (b - 1)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hcont : Continuous (fun s : ℝ ↦ (max s 0) ^ (b - 1)) :=
        (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by linarith)
      have hc := (hcont.continuousAt (x := (0 : ℝ))).tendsto
      simp only [max_self, Real.zero_rpow hb1.ne'] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    refine htend1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsne : s ≠ 0 := mem_compl_singleton_iff.mp hs
    rcases lt_or_gt_of_ne hsne with hlt | hgt
    · simp [smul_eq_mul, max_eq_right hlt.le, Real.zero_rpow (by linarith : b ≠ 0),
        Real.zero_rpow hb1.ne']
    · rw [smul_eq_mul, sub_zero, max_eq_left hgt.le,
        show s ^ b = s * s ^ (b - 1) by
          conv_lhs => rw [show b = 1 + (b - 1) by ring, Real.rpow_add hgt, Real.rpow_one],
        inv_mul_cancel_left₀ hgt.ne']
  · have hev : (fun s : ℝ ↦ (max s 0) ^ b) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ b := by
      filter_upwards [Ioi_mem_nhds hpos] with s hs
      rw [max_eq_left (mem_Ioi.mp hs).le]
    rw [max_eq_left hpos.le]
    exact (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).congr_of_eventuallyEq hev

/-- For $\alpha > 1$, the positive-part power $t \mapsto (\max(t, 0))^\alpha$ is globally $C^1$ on
$\mathbb{R}$. -/
theorem contDiff_one_posPart_rpow {α : ℝ} (hα : 1 < α) :
    ContDiff ℝ 1 (fun t : ℝ ↦ (max t 0) ^ α) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiff_succ_iff_deriv]
  have h1 : Differentiable ℝ (fun s : ℝ ↦ (max s 0) ^ α) := fun t ↦
    (hasDerivAt_posPart_rpow hα t).differentiableAt
  have hderiv1 : deriv (fun s : ℝ ↦ (max s 0) ^ α) = fun t : ℝ ↦ α * (max t 0) ^ (α - 1) :=
    funext fun t ↦ (hasDerivAt_posPart_rpow hα t).deriv
  refine ⟨h1, by simp, ?_⟩
  rw [hderiv1, contDiff_zero]
  exact continuous_const.mul
    ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by linarith))

/-- For $b \ge 3$, the positive-part power $t \mapsto (\max(t, 0))^b$ is globally $C^2$ on
$\mathbb{R}$. -/
theorem contDiff_posPart_rpow {b : ℝ} (hb : 3 ≤ b) :
    ContDiff ℝ 2 (fun t : ℝ ↦ (max t 0) ^ b) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  have h1 : Differentiable ℝ (fun s : ℝ ↦ (max s 0) ^ b) := fun t ↦
    (hasDerivAt_posPart_rpow (by linarith) t).differentiableAt
  have hderiv1 : deriv (fun s : ℝ ↦ (max s 0) ^ b) = fun t : ℝ ↦ b * (max t 0) ^ (b - 1) :=
    funext fun t ↦ (hasDerivAt_posPart_rpow (by linarith) t).deriv
  refine ⟨h1, by simp, ?_⟩
  rw [hderiv1, show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiff_succ_iff_deriv]
  have h2 : Differentiable ℝ (fun t : ℝ ↦ b * (max t 0) ^ (b - 1)) := fun t ↦
    ((hasDerivAt_posPart_rpow (by linarith : 1 < b - 1) t).const_mul b).differentiableAt
  refine ⟨h2, by simp, ?_⟩
  have hderiv2 : deriv (fun t : ℝ ↦ b * (max t 0) ^ (b - 1)) =
      fun t : ℝ ↦ b * ((b - 1) * (max t 0) ^ (b - 2)) :=
    funext fun t ↦ by
      simpa [show b - 1 - 1 = b - 2 by ring] using
        ((hasDerivAt_posPart_rpow (by linarith : 1 < b - 1) t).const_mul b).deriv
  rw [hderiv2, contDiff_zero]
  exact continuous_const.mul (continuous_const.mul
    ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by linarith)))

/-- Power chain rule for the sub-Laplacian: for a nonnegative $C^2$ function $\varphi$ and
$b \ge 3$,
$\Delta_{\mathrm{H}}(\varphi^b) = b(b-1)\varphi^{b-2}|\nabla_{\mathrm{H}}\varphi|^2 +
b\varphi^{b-1}\Delta_{\mathrm{H}}\varphi$. -/
theorem subLaplacian_rpow {φ : HeisenbergGroupN N → ℝ}
    (hφ : ContDiff ℝ 2 (φ ∘ HeisenbergGroupN.equivProd.symm))
    (hφ_nonneg : ∀ η, 0 ≤ φ η) {b : ℝ} (hb : 3 ≤ b) (η : HeisenbergGroupN N) :
    HeisenbergGroupN.subLaplacian (fun ξ ↦ φ ξ ^ b) η =
      b * (b - 1) * φ η ^ (b - 2) * horizGradNormSq φ η +
        b * φ η ^ (b - 1) * HeisenbergGroupN.subLaplacian φ η := by
  let g : ℝ → ℝ := fun t ↦ (max t 0) ^ b
  have hcomp_eq : (fun ξ ↦ φ ξ ^ b) = g ∘ φ := by
    ext ξ; simp [g, max_eq_left (hφ_nonneg ξ)]
  have hφ_diff : Differentiable ℝ (φ ∘ HeisenbergGroupN.equivProd.symm) :=
    hφ.differentiable two_ne_zero
  have hX : ∀ j : Fin N, HeisenbergGroupN.leftFieldX j (fun ξ ↦ φ ξ ^ b) =
      fun ξ ↦ b * φ ξ ^ (b - 1) * HeisenbergGroupN.leftFieldX j φ ξ := fun j ↦ by
    ext ξ
    rw [hcomp_eq, HeisenbergGroupN.leftFieldX_def, HeisenbergGroupN.leftFieldX_def]
    have hcurve := differentiableAt_curve_X (hφ_diff (HeisenbergGroupN.equivProd ξ)) j
    have h0 : ξ * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩ = ξ := by ext <;> simp
    have hpos_der : HasDerivAt (fun s : ℝ ↦ (max s 0) ^ b)
        (b * (max (φ (ξ * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩)) 0) ^ (b - 1))
        (φ (ξ * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩)) :=
      hasDerivAt_posPart_rpow (by linarith) _
    have hder := (hpos_der.comp (0 : ℝ) hcurve.hasDerivAt).deriv
    rw [h0, max_eq_left (hφ_nonneg ξ)] at hder
    exact hder
  have hY : ∀ j : Fin N, HeisenbergGroupN.leftFieldY j (fun ξ ↦ φ ξ ^ b) =
      fun ξ ↦ b * φ ξ ^ (b - 1) * HeisenbergGroupN.leftFieldY j φ ξ := fun j ↦ by
    ext ξ
    rw [hcomp_eq, HeisenbergGroupN.leftFieldY_def, HeisenbergGroupN.leftFieldY_def]
    have hcurve := differentiableAt_curve_Y (hφ_diff (HeisenbergGroupN.equivProd ξ)) j
    have h0 : ξ * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩ = ξ := by ext <;> simp
    have hpos_der : HasDerivAt (fun s : ℝ ↦ (max s 0) ^ b)
        (b * (max (φ (ξ * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩)) 0) ^ (b - 1))
        (φ (ξ * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩)) :=
      hasDerivAt_posPart_rpow (by linarith) _
    have hder := (hpos_der.comp (0 : ℝ) hcurve.hasDerivAt).deriv
    rw [h0, max_eq_left (hφ_nonneg ξ)] at hder
    exact hder
  have h1_diff : DifferentiableAt ℝ
      ((fun ξ ↦ b * φ ξ ^ (b - 1)) ∘ HeisenbergGroupN.equivProd.symm)
      (HeisenbergGroupN.equivProd η) := by
    have heq : ((fun ξ ↦ b * φ ξ ^ (b - 1)) ∘ HeisenbergGroupN.equivProd.symm) =
        (fun t : ℝ ↦ b * (max t 0) ^ (b - 1)) ∘ (φ ∘ HeisenbergGroupN.equivProd.symm) := by
      ext p
      exact congrArg (fun x ↦ b * x ^ (b - 1))
        (max_eq_left (hφ_nonneg (HeisenbergGroupN.equivProd.symm p))).symm
    rw [heq]
    exact (((hasDerivAt_posPart_rpow (by linarith : 1 < b - 1)
      (φ η)).const_mul b).differentiableAt).comp
      (HeisenbergGroupN.equivProd η) (hφ_diff (HeisenbergGroupN.equivProd η))
  rw [HeisenbergGroupN.subLaplacian_def, HeisenbergGroupN.subLaplacian_def, horizGradNormSq_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hX j, hY j]
  have hX_mul := leftFieldX_mul h1_diff
    (leftFieldX_differentiableAt_of_contDiffAt hφ.contDiffAt j) j
  have hY_mul := leftFieldY_mul h1_diff
    (leftFieldY_differentiableAt_of_contDiffAt hφ.contDiffAt j) j
  have hX_pow : HeisenbergGroupN.leftFieldX j (fun ξ ↦ b * φ ξ ^ (b - 1)) η =
      b * (b - 1) * φ η ^ (b - 2) * HeisenbergGroupN.leftFieldX j φ η := by
    rw [HeisenbergGroupN.leftFieldX_def, HeisenbergGroupN.leftFieldX_def]
    have hcurve := differentiableAt_curve_X (hφ_diff (HeisenbergGroupN.equivProd η)) j
    have h0 : η * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩ = η := by ext <;> simp
    have hpos_der := (hasDerivAt_posPart_rpow (by linarith : 1 < b - 1)
      (φ (η * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩))).const_mul b
    have hder := (hpos_der.comp (0 : ℝ) hcurve.hasDerivAt).deriv
    rw [h0, max_eq_left (hφ_nonneg η), show b - 1 - 1 = b - 2 by ring] at hder
    simp only [Function.comp_def, max_eq_left (hφ_nonneg _)] at hder
    rw [hder]
    ring
  have hY_pow : HeisenbergGroupN.leftFieldY j (fun ξ ↦ b * φ ξ ^ (b - 1)) η =
      b * (b - 1) * φ η ^ (b - 2) * HeisenbergGroupN.leftFieldY j φ η := by
    rw [HeisenbergGroupN.leftFieldY_def, HeisenbergGroupN.leftFieldY_def]
    have hcurve := differentiableAt_curve_Y (hφ_diff (HeisenbergGroupN.equivProd η)) j
    have h0 : η * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩ = η := by ext <;> simp
    have hpos_der := (hasDerivAt_posPart_rpow (by linarith : 1 < b - 1)
      (φ (η * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩))).const_mul b
    have hder := (hpos_der.comp (0 : ℝ) hcurve.hasDerivAt).deriv
    rw [h0, max_eq_left (hφ_nonneg η), show b - 1 - 1 = b - 2 by ring] at hder
    simp only [Function.comp_def, max_eq_left (hφ_nonneg _)] at hder
    rw [hder]
    ring
  rw [hX_mul, hY_mul, hX_pow, hY_pow]
  ring

/-- Sub-Laplacian power lower bound $\Delta_{\mathrm{H}}(\varphi^b) \ge b \varphi^{b-1}
\Delta_{\mathrm{H}} \varphi$ for $b \ge 3$ and $\varphi \ge 0$. -/
theorem subLaplacian_rpow_ge {φ : HeisenbergGroupN N → ℝ}
    (hφ : ContDiff ℝ 2 (φ ∘ HeisenbergGroupN.equivProd.symm))
    (hφ_nonneg : ∀ η, 0 ≤ φ η) {b : ℝ} (hb : 3 ≤ b) (η : HeisenbergGroupN N) :
    b * φ η ^ (b - 1) * HeisenbergGroupN.subLaplacian φ η ≤
      HeisenbergGroupN.subLaplacian (fun ξ ↦ φ ξ ^ b) η := by
  rw [subLaplacian_rpow hφ hφ_nonneg hb η]
  have hterm : 0 ≤ b * (b - 1) * φ η ^ (b - 2) * horizGradNormSq φ η := by
    have hb0 : 0 ≤ b := by linarith
    have hb1 : 0 ≤ b - 1 := by linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg hb0 hb1) (Real.rpow_nonneg (hφ_nonneg η) _))
      (horizGradNormSq_nonneg φ η)
  linarith

/-- Key differential inequality (`\eqref{es-3}` of `arXiv:2106.01724`): if $f$ is $C^2$ at $\eta$
with $0 \le f(\eta)$ and $0 \le \Delta_{\mathrm{H}} f(\eta)$, $\varphi$ is globally $C^2$ with
$0 \le \varphi$, and $3 \le b$, then
$\Delta_{\mathrm{H}}(f \varphi^b)(\eta) \ge b f(\eta) \varphi(\eta)^{b-1}
\Delta_{\mathrm{H}} \varphi(\eta) + 2 b \varphi(\eta)^{b-1}
\nabla_{\mathrm{H}} f(\eta) \cdot \nabla_{\mathrm{H}} \varphi(\eta)$. -/
theorem subLaplacian_mul_rpow_ge {f φ : HeisenbergGroupN N → ℝ} {η : HeisenbergGroupN N}
    (hf : ContDiffAt ℝ 2 (f ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η))
    (hf_nonneg : 0 ≤ f η) (hf_sub : 0 ≤ HeisenbergGroupN.subLaplacian f η)
    (hφ : ContDiff ℝ 2 (φ ∘ HeisenbergGroupN.equivProd.symm))
    (hφ_nonneg : ∀ ξ, 0 ≤ φ ξ) {b : ℝ} (hb : 3 ≤ b) :
    b * f η * φ η ^ (b - 1) * HeisenbergGroupN.subLaplacian φ η +
      2 * b * φ η ^ (b - 1) * horizGradInner f φ η ≤
      HeisenbergGroupN.subLaplacian (fun ξ ↦ f ξ * φ ξ ^ b) η := by
  have hφ_diff : Differentiable ℝ (φ ∘ HeisenbergGroupN.equivProd.symm) :=
    hφ.differentiable two_ne_zero
  have hφb_contDiff : ContDiff ℝ 2
      ((fun ξ ↦ φ ξ ^ b) ∘ HeisenbergGroupN.equivProd.symm) := by
    have hcomp : ((fun ξ ↦ φ ξ ^ b) ∘ HeisenbergGroupN.equivProd.symm) =
        (fun t : ℝ ↦ (max t 0) ^ b) ∘ (φ ∘ HeisenbergGroupN.equivProd.symm) := by
      ext p
      exact congrArg (fun x ↦ x ^ b)
        (max_eq_left (hφ_nonneg (HeisenbergGroupN.equivProd.symm p))).symm
    rw [hcomp]
    exact (contDiff_posPart_rpow hb).comp hφ
  rw [subLaplacian_mul hf hφb_contDiff.contDiffAt]
  have h1 : f η * (b * φ η ^ (b - 1) * HeisenbergGroupN.subLaplacian φ η) ≤
      f η * HeisenbergGroupN.subLaplacian (fun ξ ↦ φ ξ ^ b) η :=
    mul_le_mul_of_nonneg_left (subLaplacian_rpow_ge hφ hφ_nonneg hb η) hf_nonneg
  have h2 : 0 ≤ φ η ^ b * HeisenbergGroupN.subLaplacian f η :=
    mul_nonneg (Real.rpow_nonneg (hφ_nonneg η) _) hf_sub
  have hgrad : horizGradInner f (fun ξ ↦ φ ξ ^ b) η =
      b * φ η ^ (b - 1) * horizGradInner f φ η := by
    rw [horizGradInner_def, horizGradInner_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hX : HeisenbergGroupN.leftFieldX j (fun ξ ↦ φ ξ ^ b) η =
        b * φ η ^ (b - 1) * HeisenbergGroupN.leftFieldX j φ η := by
      rw [HeisenbergGroupN.leftFieldX_def, HeisenbergGroupN.leftFieldX_def]
      have hcurve := differentiableAt_curve_X (hφ_diff (HeisenbergGroupN.equivProd η)) j
      have h0 : η * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩ = η := by ext <;> simp
      have hpos_der := hasDerivAt_posPart_rpow (by linarith : 1 < b)
        (φ (η * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩))
      have hder := (hpos_der.comp (0 : ℝ) hcurve.hasDerivAt).deriv
      rw [h0, max_eq_left (hφ_nonneg η)] at hder
      simp only [Function.comp_def, max_eq_left (hφ_nonneg _)] at hder
      exact hder
    have hY : HeisenbergGroupN.leftFieldY j (fun ξ ↦ φ ξ ^ b) η =
        b * φ η ^ (b - 1) * HeisenbergGroupN.leftFieldY j φ η := by
      rw [HeisenbergGroupN.leftFieldY_def, HeisenbergGroupN.leftFieldY_def]
      have hcurve := differentiableAt_curve_Y (hφ_diff (HeisenbergGroupN.equivProd η)) j
      have h0 : η * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩ = η := by ext <;> simp
      have hpos_der := hasDerivAt_posPart_rpow (by linarith : 1 < b)
        (φ (η * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩))
      have hder := (hpos_der.comp (0 : ℝ) hcurve.hasDerivAt).deriv
      rw [h0, max_eq_left (hφ_nonneg η)] at hder
      simp only [Function.comp_def, max_eq_left (hφ_nonneg _)] at hder
      exact hder
    rw [hX, hY]; ring
  rw [hgrad]
  linarith

end SubLaplacianRules

/-! ### 2. Affine Half-Space Weights and Their Horizontal Derivatives -/

section AffineWeights

variable {N : ℕ}

/-- Affine function $w(\eta) = \langle a, x \rangle + \langle b, y \rangle + c \tau + d$ on
`HeisenbergGroupN N`. -/
noncomputable def affineWeight (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ)
    (η : HeisenbergGroupN N) : ℝ :=
  inner ℝ a η.x + inner ℝ b η.y + c * η.τ + d

/-- Definitional unfolding of `affineWeight`. -/
theorem affineWeight_def (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ)
    (η : HeisenbergGroupN N) :
    affineWeight a b c d η = inner ℝ a η.x + inner ℝ b η.y + c * η.τ + d := rfl

/-- Open half-space $\{\eta \in \mathbf{H}_N : w(\eta) > 0\}$ cut out by an affine weight. -/
def affineHalfSpace (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ) : Set (HeisenbergGroupN N) :=
  {η | 0 < affineWeight a b c d η}

/-- Definitional unfolding of `affineHalfSpace`. -/
theorem affineHalfSpace_def (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ) :
    affineHalfSpace a b c d = {η | 0 < affineWeight a b c d η} := rfl

/-- Positive-part power weight $f(\eta) = (\max(w(\eta), 0))^\alpha$ associated to an affine
weight $w$. -/
noncomputable def affinePowerWeight (α : ℝ) (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ)
    (η : HeisenbergGroupN N) : ℝ :=
  (max (affineWeight a b c d η) 0) ^ α

/-- Definitional unfolding of `affinePowerWeight`. -/
theorem affinePowerWeight_def (α : ℝ) (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ)
    (η : HeisenbergGroupN N) :
    affinePowerWeight α a b c d η = (max (affineWeight a b c d η) 0) ^ α := rfl

private theorem contDiff_affineWeight (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ) :
    ContDiff ℝ 2 (affineWeight a b c d ∘ HeisenbergGroupN.equivProd.symm) := by
  have ha : ContDiff ℝ 2 (fun p : ProdSpace N ↦ inner ℝ a p.1) :=
    (innerSL ℝ a).contDiff.comp contDiff_fst
  have hb : ContDiff ℝ 2 (fun p : ProdSpace N ↦ inner ℝ b p.2.1) :=
    (innerSL ℝ b).contDiff.comp (contDiff_fst.comp contDiff_snd)
  have hc : ContDiff ℝ 2 (fun p : ProdSpace N ↦ c * p.2.2 + d) :=
    (contDiff_const.mul (contDiff_snd.comp contDiff_snd)).add contDiff_const
  have hcomp : (affineWeight a b c d ∘ HeisenbergGroupN.equivProd.symm) =
      fun p : ProdSpace N ↦ inner ℝ a p.1 + inner ℝ b p.2.1 + (c * p.2.2 + d) := by
    ext p; simp [affineWeight, add_assoc]
  rw [hcomp]
  exact (ha.add hb).add hc

/-- `affineHalfSpace a b c d` is open. -/
theorem isOpen_affineHalfSpace (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ) :
    IsOpen (affineHalfSpace a b c d) := by
  have hcont : Continuous (affineWeight a b c d) :=
    (contDiff_affineWeight a b c d).continuous.comp HeisenbergGroupN.homeomorphProd.continuous
  exact isOpen_lt continuous_const hcont

/-- Horizontal derivative $X_j w(\eta) = a_j - 2 c y_j$. -/
theorem leftFieldX_affineWeight (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ)
    (j : Fin N) (η : HeisenbergGroupN N) :
    HeisenbergGroupN.leftFieldX j (affineWeight a b c d) η = a j - 2 * c * η.y j := by
  rw [HeisenbergGroupN.leftFieldX_def]
  have hcurve : (fun s : ℝ ↦ affineWeight a b c d (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =
      fun s : ℝ ↦ affineWeight a b c d η + s * (a j - 2 * c * η.y j) := by
    ext s
    have hax : inner ℝ a (s • EuclideanSpace.single j (1 : ℝ)) = s * a j := by
      rw [real_inner_smul_right, EuclideanSpace.inner_single_right]; simp
    have hsy : inner ℝ (s • EuclideanSpace.single j (1 : ℝ)) η.y = s * η.y j := by
      rw [real_inner_smul_left, EuclideanSpace.inner_single_left]; simp
    simp only [affineWeight, HeisenbergGroupN.mul_x, HeisenbergGroupN.mul_y,
      HeisenbergGroupN.mul_τ, inner_add_right, inner_zero_right, zero_sub, hax, hsy]
    ring
  rw [hcurve]
  have hder : HasDerivAt (fun s : ℝ ↦ affineWeight a b c d η + s * (a j - 2 * c * η.y j))
      (a j - 2 * c * η.y j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (a j - 2 * c * η.y j)).const_add
      (affineWeight a b c d η)
  exact hder.deriv

/-- Horizontal derivative $Y_j w(\eta) = b_j + 2 c x_j$. -/
theorem leftFieldY_affineWeight (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ)
    (j : Fin N) (η : HeisenbergGroupN N) :
    HeisenbergGroupN.leftFieldY j (affineWeight a b c d) η = b j + 2 * c * η.x j := by
  rw [HeisenbergGroupN.leftFieldY_def]
  have hcurve : (fun s : ℝ ↦ affineWeight a b c d (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =
      fun s : ℝ ↦ affineWeight a b c d η + s * (b j + 2 * c * η.x j) := by
    ext s
    have hby : inner ℝ b (s • EuclideanSpace.single j (1 : ℝ)) = s * b j := by
      rw [real_inner_smul_right, EuclideanSpace.inner_single_right]; simp
    have hsx : inner ℝ η.x (s • EuclideanSpace.single j (1 : ℝ)) = s * η.x j := by
      rw [real_inner_smul_right, EuclideanSpace.inner_single_right]; simp
    simp only [affineWeight, HeisenbergGroupN.mul_x, HeisenbergGroupN.mul_y,
      HeisenbergGroupN.mul_τ, inner_add_right, inner_zero_right, inner_zero_left,
      sub_zero, hby, hsx]
    ring
  rw [hcurve]
  have hder : HasDerivAt (fun s : ℝ ↦ affineWeight a b c d η + s * (b j + 2 * c * η.x j))
      (b j + 2 * c * η.x j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (b j + 2 * c * η.x j)).const_add
      (affineWeight a b c d η)
  exact hder.deriv

/-- Every affine function $w(\eta) = \langle a, x \rangle + \langle b, y \rangle + c \tau + d$ is
sub-harmonic: $\Delta_{\mathrm{H}} w(\eta) = 0$. -/
theorem subLaplacian_affineWeight (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ)
    (η : HeisenbergGroupN N) :
    HeisenbergGroupN.subLaplacian (affineWeight a b c d) η = 0 := by
  rw [HeisenbergGroupN.subLaplacian_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hX : HeisenbergGroupN.leftFieldX j (affineWeight a b c d) =
      fun ξ ↦ a j - 2 * c * ξ.y j := funext (leftFieldX_affineWeight a b c d j)
  have hY : HeisenbergGroupN.leftFieldY j (affineWeight a b c d) =
      fun ξ ↦ b j + 2 * c * ξ.x j := funext (leftFieldY_affineWeight a b c d j)
  rw [hX, hY, HeisenbergGroupN.leftFieldX_def, HeisenbergGroupN.leftFieldY_def]
  simp

private theorem leftFieldX_affinePowerWeight_of_mem {α : ℝ}
    (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ) (j : Fin N) {η : HeisenbergGroupN N}
    (hη : η ∈ affineHalfSpace a b c d) :
    HeisenbergGroupN.leftFieldX j (affinePowerWeight α a b c d) η =
      α * affineWeight a b c d η ^ (α - 1) *
        HeisenbergGroupN.leftFieldX j (affineWeight a b c d) η := by
  have hw_pos : 0 < affineWeight a b c d η := hη
  have hw_diff := (contDiff_affineWeight a b c d).differentiable two_ne_zero
  rw [HeisenbergGroupN.leftFieldX_def, HeisenbergGroupN.leftFieldX_def]
  have hcurve := differentiableAt_curve_X (hw_diff (HeisenbergGroupN.equivProd η)) j
  have h0 : η * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩ = η := by ext <;> simp
  have ht : Tendsto (fun s : ℝ ↦ affineWeight a b c d
      (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) (𝓝 (0 : ℝ)) (𝓝 (affineWeight a b c d η)) := by
    have ht0 := hcurve.continuousAt.tendsto
    rwa [h0] at ht0
  have hev : (fun s : ℝ ↦ affinePowerWeight α a b c d
      (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ ↦ affineWeight a b c d (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) ^ α := by
    filter_upwards [ht.eventually (Ioi_mem_nhds hw_pos)] with s hs
    simp [affinePowerWeight, max_eq_left (mem_Ioi.mp hs).le]
  rw [hev.deriv_eq]
  have hw0_pos : 0 < affineWeight a b c d
      (η * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩) := by rwa [h0]
  have hder := ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hw0_pos.ne')).comp (0 : ℝ)
    hcurve.hasDerivAt).deriv
  rw [h0] at hder
  exact hder

private theorem leftFieldY_affinePowerWeight_of_mem {α : ℝ}
    (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ) (j : Fin N) {η : HeisenbergGroupN N}
    (hη : η ∈ affineHalfSpace a b c d) :
    HeisenbergGroupN.leftFieldY j (affinePowerWeight α a b c d) η =
      α * affineWeight a b c d η ^ (α - 1) *
        HeisenbergGroupN.leftFieldY j (affineWeight a b c d) η := by
  have hw_pos : 0 < affineWeight a b c d η := hη
  have hw_diff := (contDiff_affineWeight a b c d).differentiable two_ne_zero
  rw [HeisenbergGroupN.leftFieldY_def, HeisenbergGroupN.leftFieldY_def]
  have hcurve := differentiableAt_curve_Y (hw_diff (HeisenbergGroupN.equivProd η)) j
  have h0 : η * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩ = η := by ext <;> simp
  have ht : Tendsto (fun s : ℝ ↦ affineWeight a b c d
      (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) (𝓝 (0 : ℝ)) (𝓝 (affineWeight a b c d η)) := by
    have ht0 := hcurve.continuousAt.tendsto
    rwa [h0] at ht0
  have hev : (fun s : ℝ ↦ affinePowerWeight α a b c d
      (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ ↦ affineWeight a b c d (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) ^ α := by
    filter_upwards [ht.eventually (Ioi_mem_nhds hw_pos)] with s hs
    simp [affinePowerWeight, max_eq_left (mem_Ioi.mp hs).le]
  rw [hev.deriv_eq]
  have hw0_pos : 0 < affineWeight a b c d
      (η * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩) := by rwa [h0]
  have hder := ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hw0_pos.ne')).comp (0 : ℝ)
    hcurve.hasDerivAt).deriv
  rw [h0] at hder
  exact hder

/-- Horizontal gradient norm of `affinePowerWeight α a b c d` on $\{w > 0\}$:
$|\nabla_{\mathrm{H}}(w^\alpha)(\eta)| = \alpha w(\eta)^{\alpha - 1} |\nabla_{\mathrm{H}} w(\eta)|$
for $\alpha > 0$. -/
theorem horizGradNorm_affinePowerWeight {α : ℝ} (hα : 0 < α)
    (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ) {η : HeisenbergGroupN N}
    (hη : η ∈ affineHalfSpace a b c d) :
    horizGradNorm (affinePowerWeight α a b c d) η =
      α * affineWeight a b c d η ^ (α - 1) * horizGradNorm (affineWeight a b c d) η := by
  have hsq : horizGradNormSq (affinePowerWeight α a b c d) η =
      (α * affineWeight a b c d η ^ (α - 1)) ^ 2 * horizGradNormSq (affineWeight a b c d) η := by
    rw [horizGradNormSq_def, horizGradNormSq_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [leftFieldX_affinePowerWeight_of_mem a b c d j hη,
      leftFieldY_affinePowerWeight_of_mem a b c d j hη]
    ring
  rw [horizGradNorm_def, horizGradNorm_def, hsq,
    Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (mul_nonneg hα.le (Real.rpow_nonneg (le_of_lt hη) _))]

/-- Exact formula for $\Delta_{\mathrm{H}}(w^\alpha)(\eta)$ on $\{w > 0\}$:
$\Delta_{\mathrm{H}}(w^\alpha)(\eta) = \alpha(\alpha - 1) w(\eta)^{\alpha - 2}
|\nabla_{\mathrm{H}} w(\eta)|^2$. -/
theorem subLaplacian_affinePowerWeight_eq {α : ℝ} (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ)
    {η : HeisenbergGroupN N} (hη : η ∈ affineHalfSpace a b c d) :
    HeisenbergGroupN.subLaplacian (affinePowerWeight α a b c d) η =
      α * (α - 1) * affineWeight a b c d η ^ (α - 2) *
        horizGradNormSq (affineWeight a b c d) η := by
  have hw_pos : 0 < affineWeight a b c d η := hη
  have hcontDiff_w := contDiff_affineWeight a b c d
  have hw_diff := hcontDiff_w.differentiable two_ne_zero
  have hopen := isOpen_affineHalfSpace a b c d
  have hsub_w := subLaplacian_affineWeight a b c d η
  rw [HeisenbergGroupN.subLaplacian_def] at hsub_w
  rw [HeisenbergGroupN.subLaplacian_def, horizGradNormSq_def, Finset.mul_sum]
  have hzero_term : α * affineWeight a b c d η ^ (α - 1) *
      (∑ j : Fin N,
        (HeisenbergGroupN.leftFieldX j (HeisenbergGroupN.leftFieldX j (affineWeight a b c d)) η +
          HeisenbergGroupN.leftFieldY j
            (HeisenbergGroupN.leftFieldY j (affineWeight a b c d)) η)) = 0 := by
    rw [hsub_w, mul_zero]
  conv_rhs =>
    rw [← add_zero (∑ i : Fin N, α * (α - 1) * affineWeight a b c d η ^ (α - 2) *
        (HeisenbergGroupN.leftFieldX i (affineWeight a b c d) η ^ 2 +
          HeisenbergGroupN.leftFieldY i (affineWeight a b c d) η ^ 2)), ← hzero_term,
      Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hXX : HeisenbergGroupN.leftFieldX j
      (HeisenbergGroupN.leftFieldX j (affinePowerWeight α a b c d)) η =
      α * (α - 1) * affineWeight a b c d η ^ (α - 2) *
          HeisenbergGroupN.leftFieldX j (affineWeight a b c d) η ^ 2 +
        α * affineWeight a b c d η ^ (α - 1) *
          HeisenbergGroupN.leftFieldX j
            (HeisenbergGroupN.leftFieldX j (affineWeight a b c d)) η := by
    have hcurve := differentiableAt_curve_X (hw_diff (HeisenbergGroupN.equivProd η)) j
    have hX2 := differentiableAt_curve_X
      (leftFieldX_differentiableAt_of_contDiffAt
        (hcontDiff_w.contDiffAt (x := HeisenbergGroupN.equivProd η)) j) j
    have h0 : η * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩ = η := by ext <;> simp
    have hev_s : (fun s : ℝ ↦ HeisenbergGroupN.leftFieldX j (affinePowerWeight α a b c d)
        (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =ᶠ[𝓝 (0 : ℝ)]
        fun s : ℝ ↦ (α * affineWeight a b c d
            (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) ^ (α - 1)) *
          HeisenbergGroupN.leftFieldX j (affineWeight a b c d)
            (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) := by
      have hcont : Continuous (fun s : ℝ ↦
          HeisenbergGroupN.equivProd (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) := by
        rw [curveX_eq_prod]; fun_prop
      have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto
      rw [h0] at ht
      have hcomp : (fun s : ℝ ↦ η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) =
          HeisenbergGroupN.homeomorphProd.symm ∘
            (fun s : ℝ ↦
              HeisenbergGroupN.equivProd (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) :=
        funext fun s ↦ (HeisenbergGroupN.homeomorphProd.symm_apply_apply _).symm
      have ht_grp : Tendsto (fun s : ℝ ↦ η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)
          (𝓝 (0 : ℝ)) (𝓝 η) := by
        rw [hcomp]
        simpa using (HeisenbergGroupN.homeomorphProd.symm.continuous.continuousAt.tendsto).comp ht
      filter_upwards [ht_grp.eventually (hopen.mem_nhds hη)] with s hs
      exact leftFieldX_affinePowerWeight_of_mem a b c d j hs
    rw [HeisenbergGroupN.leftFieldX_def, hev_s.deriv_eq]
    have hw0_pos : 0 < affineWeight a b c d
        (η * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩) := by rwa [h0]
    have h1 := ((Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hw0_pos.ne')).comp (0 : ℝ)
      hcurve.hasDerivAt).const_mul α
    rw [h0] at h1
    have hpow_der : HasDerivAt (fun s : ℝ ↦
        α * affineWeight a b c d (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) ^ (α - 1))
        (α * ((α - 1) * affineWeight a b c d η ^ (α - 1 - 1) *
          HeisenbergGroupN.leftFieldX j (affineWeight a b c d) η)) 0 := by
      simpa [HeisenbergGroupN.leftFieldX_def] using h1
    exact (hpow_der.mul hX2.hasDerivAt).deriv.trans (by
      simp only [h0, ← HeisenbergGroupN.leftFieldX_def, show α - 1 - 1 = α - 2 by ring]
      ring)
  have hYY : HeisenbergGroupN.leftFieldY j
      (HeisenbergGroupN.leftFieldY j (affinePowerWeight α a b c d)) η =
      α * (α - 1) * affineWeight a b c d η ^ (α - 2) *
          HeisenbergGroupN.leftFieldY j (affineWeight a b c d) η ^ 2 +
        α * affineWeight a b c d η ^ (α - 1) *
          HeisenbergGroupN.leftFieldY j
            (HeisenbergGroupN.leftFieldY j (affineWeight a b c d)) η := by
    have hcurve := differentiableAt_curve_Y (hw_diff (HeisenbergGroupN.equivProd η)) j
    have hY2 := differentiableAt_curve_Y
      (leftFieldY_differentiableAt_of_contDiffAt
        (hcontDiff_w.contDiffAt (x := HeisenbergGroupN.equivProd η)) j) j
    have h0 : η * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩ = η := by ext <;> simp
    have hev_s : (fun s : ℝ ↦ HeisenbergGroupN.leftFieldY j (affinePowerWeight α a b c d)
        (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =ᶠ[𝓝 (0 : ℝ)]
        fun s : ℝ ↦ (α * affineWeight a b c d
            (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) ^ (α - 1)) *
          HeisenbergGroupN.leftFieldY j (affineWeight a b c d)
            (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) := by
      have hcont : Continuous (fun s : ℝ ↦
          HeisenbergGroupN.equivProd (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) := by
        rw [curveY_eq_prod]; fun_prop
      have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto
      rw [h0] at ht
      have hcomp : (fun s : ℝ ↦ η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) =
          HeisenbergGroupN.homeomorphProd.symm ∘
            (fun s : ℝ ↦
              HeisenbergGroupN.equivProd (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) :=
        funext fun s ↦ (HeisenbergGroupN.homeomorphProd.symm_apply_apply _).symm
      have ht_grp : Tendsto (fun s : ℝ ↦ η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)
          (𝓝 (0 : ℝ)) (𝓝 η) := by
        rw [hcomp]
        simpa using (HeisenbergGroupN.homeomorphProd.symm.continuous.continuousAt.tendsto).comp ht
      filter_upwards [ht_grp.eventually (hopen.mem_nhds hη)] with s hs
      exact leftFieldY_affinePowerWeight_of_mem a b c d j hs
    rw [HeisenbergGroupN.leftFieldY_def, hev_s.deriv_eq]
    have hw0_pos : 0 < affineWeight a b c d
        (η * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩) := by rwa [h0]
    have h1 := ((Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hw0_pos.ne')).comp (0 : ℝ)
      hcurve.hasDerivAt).const_mul α
    rw [h0] at h1
    have hpow_der : HasDerivAt (fun s : ℝ ↦
        α * affineWeight a b c d (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) ^ (α - 1))
        (α * ((α - 1) * affineWeight a b c d η ^ (α - 1 - 1) *
          HeisenbergGroupN.leftFieldY j (affineWeight a b c d) η)) 0 := by
      simpa [HeisenbergGroupN.leftFieldY_def] using h1
    exact (hpow_der.mul hY2.hasDerivAt).deriv.trans (by
      simp only [h0, ← HeisenbergGroupN.leftFieldY_def, show α - 1 - 1 = α - 2 by ring]
      ring)
  rw [hXX, hYY]
  ring

/-- Nonnegativity $\Delta_{\mathrm{H}}(w^\alpha)(\eta) \ge 0$ on $\{w > 0\}$ whenever
$\alpha \ge 1$. -/
theorem subLaplacian_affinePowerWeight_nonneg {α : ℝ} (hα : 1 ≤ α)
    (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ) {η : HeisenbergGroupN N}
    (hη : η ∈ affineHalfSpace a b c d) :
    0 ≤ HeisenbergGroupN.subLaplacian (affinePowerWeight α a b c d) η := by
  rw [subLaplacian_affinePowerWeight_eq a b c d hη]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
    (Real.rpow_nonneg (le_of_lt hη) _)) (horizGradNormSq_nonneg _ _)

end AffineWeights

/-! ### 3. Admissibility of Weighted Cutoff Test Functions -/

section TestAdmissibility

variable {N : ℕ}

/-- Raising a nonnegative compactly supported $C^2$ cutoff to a power $b \ge 3$ produces an
admissible test function on the whole Heisenberg group. -/
theorem isAdmissibleTest_rpow_wholeDomain {φ : HeisenbergGroupN N → ℝ}
    (hφ : ContDiff ℝ 2 (φ ∘ HeisenbergGroupN.equivProd.symm))
    (hφ_nonneg : ∀ η, 0 ≤ φ η) (hφ_supp : HasCompactSupport φ) {b : ℝ} (hb : 3 ≤ b) :
    IsAdmissibleTest (wholeDomain N) (fun η ↦ φ η ^ b) := by
  have hcomp : ((fun η ↦ φ η ^ b) ∘ HeisenbergGroupN.equivProd.symm) =
      (fun t : ℝ ↦ (max t 0) ^ b) ∘ (φ ∘ HeisenbergGroupN.equivProd.symm) := by
    ext p
    exact congrArg (fun x ↦ x ^ b)
      (max_eq_left (hφ_nonneg (HeisenbergGroupN.equivProd.symm p))).symm
  have hcontDiff : ContDiff ℝ 2 ((fun η ↦ φ η ^ b) ∘ HeisenbergGroupN.equivProd.symm) := by
    rw [hcomp]; exact (contDiff_posPart_rpow hb).comp hφ
  have hsupp : HasCompactSupport (fun η ↦ φ η ^ b) := by
    refine IsCompact.of_isClosed_subset hφ_supp (isClosed_tsupport _) ?_
    refine closure_minimal (fun η hη ↦ subset_tsupport φ fun h0 ↦ hη ?_) (isClosed_tsupport φ)
    simp [h0, Real.zero_rpow (by linarith : b ≠ 0)]
  exact isAdmissibleTest_of_contDiff_tsupport_subset (isOpen_wholeDomain N) hcontDiff
    (fun η ↦ Real.rpow_nonneg (hφ_nonneg η) b) hsupp (Set.subset_univ _)


end TestAdmissibility

end Papers.arxiv_2106_01724
