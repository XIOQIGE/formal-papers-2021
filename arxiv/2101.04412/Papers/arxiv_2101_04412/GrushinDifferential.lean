module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Pozzoli, "Quantum confinement in
   $\alpha$-Grushin planes", arXiv:2101.04412 (v1), https://arxiv.org/abs/2101.04412. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.TitchmarshWeyl.HalfLineWeyl
public import Papers.arxiv_2101_04412.GrushinOperators

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Grushin Differential Operators $\Delta_\alpha$, $A_\alpha$, $A_\alpha(\xi)$, and $B_\alpha$

This module constructs the minimal Laplace–Beltrami operator $\Delta_\alpha$ on
$C_c^\infty(\mathbb{R}^+ \times \mathbb{R})$, its unitarily equivalent operator
$A_\alpha = (\mathcal{F}_2 \circ U_\alpha)\,\Delta_\alpha\,(\mathcal{F}_2 \circ U_\alpha)^{-1}$,
the 1D Sturm–Liouville fiber operators $A_\alpha(\xi)$, and the constant-fiber direct integral
operator $B_\alpha = \int_{\mathbb{R}}^\oplus \overline{A_\alpha(\xi)}\,\mathrm{d}\xi$ from
Sections 1–2 of Eugenio Pozzoli, *Quantum confinement in $\alpha$-Grushin planes*
(`arXiv:2101.04412v1`, `Quantum_confinement.tex:304-345`).

## Main definitions

* `Papers.«arxiv-2101.04412».grushinLaplaceBeltramiComplexExpr` and
  `Papers.«arxiv-2101.04412».grushinLaplaceTestFun`: complex Laplace–Beltrami differential
  expression on $\mathbb{R}^+ \times \mathbb{R}$ and its action on `𝓓(grushinPlaneOpen, ℂ)`.
* `Papers.«arxiv-2101.04412».grushinLaplaceBeltramiHalfPlaneOp` and
  `Papers.«arxiv-2101.04412».grushinLaplaceBeltramiOp`: minimal Laplace–Beltrami operator
  $\Delta_\alpha$ on `GrushinHalfPlaneL2 α` and `GrushinManifoldL2 α` (`\eqref{laplace}`).
* `Papers.«arxiv-2101.04412».grushinSchrodingerOp`: unitarily equivalent operator $A_\alpha$ on
  `GrushinDirectIntL2` (`\eqref{equivalent}`).
* `Papers.«arxiv-2101.04412».grushinFiberOp`: 1D fiber Sturm–Liouville operator $A_\alpha(\xi)$ on
  `GrushinFiberL2` (`Quantum_confinement.tex:335`).
* `Papers.«arxiv-2101.04412».grushinDirectIntegralOp`: constant-fiber direct integral operator
  $B_\alpha = \int_{\mathbb{R}}^\oplus \overline{A_\alpha(\xi)}\,\mathrm{d}\xi$
  (`\eqref{integrale}`).

## Main results

* `Papers.«arxiv-2101.04412».grushinLaplaceBeltramiOp_eq_laplaceBeltrami`: agreement of
  $\Delta_\alpha$ with `TauCeti.Manifold.laplaceBeltrami` on `GrushinPlane α`.
* `Papers.«arxiv-2101.04412».isClosed_grushinDirectIntegralOp` and
  `Papers.«arxiv-2101.04412».isFormalAdjoint_grushinDirectIntegralOp`: $B_\alpha$ is closed and
  symmetric on `GrushinDirectIntL2`.
* `Papers.«arxiv-2101.04412».isEssentiallySelfAdjoint_grushinLaplaceBeltramiOp_iff`:
  $\Delta_\alpha$ is essentially self-adjoint iff $A_\alpha$ is essentially self-adjoint.
-/

public section

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff Distributions ENNReal InnerProductSpace LineDeriv
  LinearPMap Manifold Topology

noncomputable section

namespace Papers.arxiv_2101_04412

/-! ### 1. Minimal Laplace–Beltrami Operator $\Delta_\alpha$ (`\eqref{laplace}`) -/

/-- Complex 2D Grushin Laplace–Beltrami differential expression on
$\mathbb{R}^+ \times \mathbb{R}$:
$$\Delta_\alpha u(x, y) = \partial_x^2 u(x, y) + x^{2\alpha}\,\partial_y^2 u(x, y) -
\frac{\alpha}{x}\,\partial_x u(x, y)$$
(`Quantum_confinement.tex:306`, Equation `\eqref{laplace}`). -/
def grushinLaplaceBeltramiComplexExpr (α : ℝ) (u : ℝ × ℝ → ℂ) (x y : ℝ) : ℂ :=
  deriv (deriv (fun s ↦ u (s, y))) x +
    ((x ^ (2 * α) : ℝ) : ℂ) * deriv (deriv (fun t ↦ u (x, t))) y -
    ((α / x : ℝ) : ℂ) * deriv (fun s ↦ u (s, y)) x

theorem grushinLaplaceBeltramiComplexExpr_def (α : ℝ) (u : ℝ × ℝ → ℂ) (x y : ℝ) :
    grushinLaplaceBeltramiComplexExpr α u x y =
      deriv (deriv (fun s ↦ u (s, y))) x +
        ((x ^ (2 * α) : ℝ) : ℂ) * deriv (deriv (fun t ↦ u (x, t))) y -
        ((α / x : ℝ) : ℂ) * deriv (fun s ↦ u (s, y)) x := by rfl

theorem deriv_comp_re_prod_fst {u : ℝ × ℝ → ℂ} {x y : ℝ}
    (hu : DifferentiableAt ℝ (fun s ↦ u (s, y)) x) :
    deriv (fun s ↦ (u (s, y)).re) x = (deriv (fun s ↦ u (s, y)) x).re :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hu.hasDerivAt).deriv

theorem deriv_comp_im_prod_fst {u : ℝ × ℝ → ℂ} {x y : ℝ}
    (hu : DifferentiableAt ℝ (fun s ↦ u (s, y)) x) :
    deriv (fun s ↦ (u (s, y)).im) x = (deriv (fun s ↦ u (s, y)) x).im :=
  (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hu.hasDerivAt).deriv

theorem deriv_comp_re_prod_snd {u : ℝ × ℝ → ℂ} {x y : ℝ}
    (hu : DifferentiableAt ℝ (fun t ↦ u (x, t)) y) :
    deriv (fun t ↦ (u (x, t)).re) y = (deriv (fun t ↦ u (x, t)) y).re :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hu.hasDerivAt).deriv

theorem deriv_comp_im_prod_snd {u : ℝ × ℝ → ℂ} {x y : ℝ}
    (hu : DifferentiableAt ℝ (fun t ↦ u (x, t)) y) :
    deriv (fun t ↦ (u (x, t)).im) y = (deriv (fun t ↦ u (x, t)) y).im :=
  (Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hu.hasDerivAt).deriv

/-- Decomposition of `grushinLaplaceBeltramiComplexExpr` into real and imaginary parts. -/
theorem grushinLaplaceBeltramiComplexExpr_eq_re_add_I_im (α : ℝ) {u : ℝ × ℝ → ℂ} {x y : ℝ}
    (hu : ContDiffAt ℝ 2 u (x, y)) :
    grushinLaplaceBeltramiComplexExpr α u x y =
      (grushinLaplaceBeltramiExpr α (fun s t ↦ (u (s, t)).re) x y : ℂ) +
        Complex.I * (grushinLaplaceBeltramiExpr α (fun s t ↦ (u (s, t)).im) x y : ℂ) := by
  have hu_nhds : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, y), ContDiffAt ℝ 2 u p :=
    hu.eventually (by decide : (2 : ℕ∞ω) ≠ (∞ : ℕ∞ω))
  have hx_nhds : ∀ᶠ s : ℝ in 𝓝 x, DifferentiableAt ℝ (fun r ↦ u (r, y)) s := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds hu_nhds]
      with s hs
    have hs' : ContDiffAt ℝ 2 u (s, y) := hs
    exact (hs'.differentiableAt (by decide)).comp s
      (differentiableAt_id.prodMk (differentiableAt_const y))
  have hy_nhds : ∀ᶠ t : ℝ in 𝓝 y, DifferentiableAt ℝ (fun r ↦ u (x, r)) t := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds hu_nhds]
      with t ht
    have ht' : ContDiffAt ℝ 2 u (x, t) := ht
    exact (ht'.differentiableAt (by decide)).comp t
      ((differentiableAt_const x).prodMk differentiableAt_id)
  have hx_diff1 : DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ u (r, y)) s) x := by
    have hfd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ u p ((1, 0) : ℝ × ℝ)) (x, y) :=
      (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have hd : DifferentiableAt ℝ (fun s ↦ fderiv ℝ u (s, y) ((1, 0) : ℝ × ℝ)) x :=
      DifferentiableAt.comp (g := fun p : ℝ × ℝ ↦ fderiv ℝ u p ((1, 0) : ℝ × ℝ)) x
        (hfd.differentiableAt one_ne_zero)
        (differentiableAt_id.prodMk (differentiableAt_const y))
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds hu_nhds]
      with s hs
    have hs' : ContDiffAt ℝ 2 u (s, y) := hs
    have h1 : HasFDerivAt (fun r : ℝ ↦ (r, y)) (ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
      (hasFDerivAt_id s).prodMk (hasFDerivAt_const y s)
    exact ((hs'.differentiableAt (by decide)).hasFDerivAt.comp s h1).hasDerivAt.deriv
  have hy_diff1 : DifferentiableAt ℝ (fun t ↦ deriv (fun r ↦ u (x, r)) t) y := by
    have hfd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ u p ((0, 1) : ℝ × ℝ)) (x, y) :=
      (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have hd : DifferentiableAt ℝ (fun t ↦ fderiv ℝ u (x, t) ((0, 1) : ℝ × ℝ)) y :=
      DifferentiableAt.comp (g := fun p : ℝ × ℝ ↦ fderiv ℝ u p ((0, 1) : ℝ × ℝ)) y
        (hfd.differentiableAt one_ne_zero)
        ((differentiableAt_const x).prodMk differentiableAt_id)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds hu_nhds]
      with t ht
    have ht' : ContDiffAt ℝ 2 u (x, t) := ht
    have h1 : HasFDerivAt (fun r : ℝ ↦ (x, r)) (ContinuousLinearMap.inr ℝ ℝ ℝ) t :=
      (hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)
    exact ((ht'.differentiableAt (by decide)).hasFDerivAt.comp t h1).hasDerivAt.deriv
  have hdx_re : deriv (fun s ↦ (u (s, y)).re) x = (deriv (fun s ↦ u (s, y)) x).re :=
    deriv_comp_re_prod_fst hx_nhds.self_of_nhds
  have hdx_im : deriv (fun s ↦ (u (s, y)).im) x = (deriv (fun s ↦ u (s, y)) x).im :=
    deriv_comp_im_prod_fst hx_nhds.self_of_nhds
  have hxx_re : deriv (deriv (fun s ↦ (u (s, y)).re)) x =
      (deriv (deriv (fun s ↦ u (s, y))) x).re := by
    have hev : deriv (fun s ↦ (u (s, y)).re) =ᶠ[𝓝 x] fun s ↦ (deriv (fun r ↦ u (r, y)) s).re :=
      hx_nhds.mono fun s hs ↦ deriv_comp_re_prod_fst hs
    rw [hev.deriv_eq]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hx_diff1.hasDerivAt).deriv
  have hxx_im : deriv (deriv (fun s ↦ (u (s, y)).im)) x =
      (deriv (deriv (fun s ↦ u (s, y))) x).im := by
    have hev : deriv (fun s ↦ (u (s, y)).im) =ᶠ[𝓝 x] fun s ↦ (deriv (fun r ↦ u (r, y)) s).im :=
      hx_nhds.mono fun s hs ↦ deriv_comp_im_prod_fst hs
    rw [hev.deriv_eq]
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hx_diff1.hasDerivAt).deriv
  have hyy_re : deriv (deriv (fun t ↦ (u (x, t)).re)) y =
      (deriv (deriv (fun t ↦ u (x, t))) y).re := by
    have hev : deriv (fun t ↦ (u (x, t)).re) =ᶠ[𝓝 y] fun t ↦ (deriv (fun r ↦ u (x, r)) t).re :=
      hy_nhds.mono fun t ht ↦ deriv_comp_re_prod_snd ht
    rw [hev.deriv_eq]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hy_diff1.hasDerivAt).deriv
  have hyy_im : deriv (deriv (fun t ↦ (u (x, t)).im)) y =
      (deriv (deriv (fun t ↦ u (x, t))) y).im := by
    have hev : deriv (fun t ↦ (u (x, t)).im) =ᶠ[𝓝 y] fun t ↦ (deriv (fun r ↦ u (x, r)) t).im :=
      hy_nhds.mono fun t ht ↦ deriv_comp_im_prod_snd ht
    rw [hev.deriv_eq]
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hy_diff1.hasDerivAt).deriv
  rw [grushinLaplaceBeltramiComplexExpr_def, grushinLaplaceBeltramiExpr_def,
    grushinLaplaceBeltramiExpr_def, hdx_re, hdx_im, hxx_re, hxx_im, hyy_re, hyy_im]
  apply Complex.ext <;> simp

theorem lineDeriv_fst_eq_deriv (φ : 𝓓(grushinPlaneOpen, ℂ)) (p : ℝ × ℝ) :
    ∂_{((1, 0) : ℝ × ℝ)} φ p = deriv (fun s ↦ φ (s, p.2)) p.1 := by
  rw [TestFunction.lineDerivOp_apply_eq_fderiv]
  have h1 : HasFDerivAt (fun s : ℝ ↦ (s, p.2)) (ContinuousLinearMap.inl ℝ ℝ ℝ) p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  have hφ : DifferentiableAt ℝ (φ : ℝ × ℝ → ℂ) p :=
    (φ.contDiff.differentiable (by simp)).differentiableAt
  exact ((hφ.hasFDerivAt.comp p.1 h1).hasDerivAt.deriv).symm

theorem lineDeriv_snd_eq_deriv (φ : 𝓓(grushinPlaneOpen, ℂ)) (p : ℝ × ℝ) :
    ∂_{((0, 1) : ℝ × ℝ)} φ p = deriv (fun t ↦ φ (p.1, t)) p.2 := by
  rw [TestFunction.lineDerivOp_apply_eq_fderiv]
  have h1 : HasFDerivAt (fun t : ℝ ↦ (p.1, t)) (ContinuousLinearMap.inr ℝ ℝ ℝ) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have hφ : DifferentiableAt ℝ (φ : ℝ × ℝ → ℂ) p :=
    (φ.contDiff.differentiable (by simp)).differentiableAt
  exact ((hφ.hasFDerivAt.comp p.2 h1).hasDerivAt.deriv).symm

theorem lineDeriv_fst_twice_eq_deriv (φ : 𝓓(grushinPlaneOpen, ℂ)) (p : ℝ × ℝ) :
    ∂_{((1, 0) : ℝ × ℝ)} (∂_{((1, 0) : ℝ × ℝ)} φ) p =
      deriv (deriv (fun s ↦ φ (s, p.2))) p.1 := by
  rw [lineDeriv_fst_eq_deriv]
  congr 1
  funext s
  exact lineDeriv_fst_eq_deriv φ (s, p.2)

theorem lineDeriv_snd_twice_eq_deriv (φ : 𝓓(grushinPlaneOpen, ℂ)) (p : ℝ × ℝ) :
    ∂_{((0, 1) : ℝ × ℝ)} (∂_{((0, 1) : ℝ × ℝ)} φ) p =
      deriv (deriv (fun t ↦ φ (p.1, t))) p.2 := by
  rw [lineDeriv_snd_eq_deriv]
  congr 1
  funext t
  exact lineDeriv_snd_eq_deriv φ (p.1, t)

private lemma contDiffOn_rpow_two_mul_fst (α : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ p.1 ^ (2 * α)) grushinPlaneOpen := fun p hp ↦
  ((Real.contDiffAt_rpow_const_of_ne (n := (∞ : ℕ∞ω))
    (mem_grushinPlaneOpen_iff.mp hp).ne').comp p contDiffAt_fst).contDiffWithinAt

private lemma contDiffOn_div_fst (α : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ α / p.1) grushinPlaneOpen := fun _ hp ↦
  (contDiffAt_const.div contDiffAt_fst (mem_grushinPlaneOpen_iff.mp hp).ne').contDiffWithinAt

private def mulContDiffOnTestFun {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g grushinPlaneOpen)
    (φ : 𝓓(grushinPlaneOpen, ℂ)) : 𝓓(grushinPlaneOpen, ℂ) :=
  (TestFunction.exists_coe_eq_smul_of_contDiffOn hg φ).choose

private lemma mulContDiffOnTestFun_apply {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g grushinPlaneOpen)
    (φ : 𝓓(grushinPlaneOpen, ℂ)) (p : ℝ × ℝ) :
    mulContDiffOnTestFun hg φ p = ((g p : ℝ) : ℂ) * φ p := by
  have h := (TestFunction.exists_coe_eq_smul_of_contDiffOn hg φ).choose_spec
  simpa [mulContDiffOnTestFun, Complex.real_smul] using congrFun h p

private def csmulPlaneTestFun (c : ℂ) (φ : 𝓓(grushinPlaneOpen, ℂ)) :
    𝓓(grushinPlaneOpen, ℂ) :=
  ⟨fun p ↦ c * φ p, contDiff_const.mul φ.contDiff, φ.hasCompactSupport.mul_left,
    (tsupport_mul_subset_right (f := fun _ : ℝ × ℝ ↦ c)).trans φ.tsupport_subset⟩

private lemma csmulPlaneTestFun_apply (c : ℂ) (φ : 𝓓(grushinPlaneOpen, ℂ)) (p : ℝ × ℝ) :
    csmulPlaneTestFun c φ p = c * φ p := rfl

/-- Action of $\Delta_\alpha$ on test functions `𝓓(grushinPlaneOpen, ℂ)`. -/
def grushinLaplaceTestFun (α : ℝ) (φ : 𝓓(grushinPlaneOpen, ℂ)) :
    𝓓(grushinPlaneOpen, ℂ) :=
  ∂_{((1, 0) : ℝ × ℝ)} (∂_{((1, 0) : ℝ × ℝ)} φ) +
    mulContDiffOnTestFun (contDiffOn_rpow_two_mul_fst α)
      (∂_{((0, 1) : ℝ × ℝ)} (∂_{((0, 1) : ℝ × ℝ)} φ)) -
    mulContDiffOnTestFun (contDiffOn_div_fst α) (∂_{((1, 0) : ℝ × ℝ)} φ)

@[simp]
theorem grushinLaplaceTestFun_apply (α : ℝ) (φ : 𝓓(grushinPlaneOpen, ℂ)) (p : ℝ × ℝ) :
    grushinLaplaceTestFun α φ p =
      grushinLaplaceBeltramiComplexExpr α φ p.1 p.2 := by
  change (∂_{((1, 0) : ℝ × ℝ)} (∂_{((1, 0) : ℝ × ℝ)} φ) +
      mulContDiffOnTestFun (contDiffOn_rpow_two_mul_fst α)
        (∂_{((0, 1) : ℝ × ℝ)} (∂_{((0, 1) : ℝ × ℝ)} φ)) -
      mulContDiffOnTestFun (contDiffOn_div_fst α) (∂_{((1, 0) : ℝ × ℝ)} φ)) p = _
  simp only [FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply,
    mulContDiffOnTestFun_apply, lineDeriv_snd_twice_eq_deriv, lineDeriv_fst_eq_deriv,
    grushinLaplaceBeltramiComplexExpr_def]

private lemma grushinTestToLp_csmul_eq (α : ℝ) (c : ℂ) (φ : 𝓓(grushinPlaneOpen, ℂ)) :
    grushinTestToLp α (csmulPlaneTestFun c φ) = c • grushinTestToLp α φ := by
  apply Lp.ext
  filter_upwards [coeFn_grushinTestToLp α (csmulPlaneTestFun c φ),
    Lp.coeFn_smul c (grushinTestToLp α φ), coeFn_grushinTestToLp α φ] with p h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, csmulPlaneTestFun_apply, smul_eq_mul]

private lemma lineDerivOp_add_testFun (v : ℝ × ℝ) (φ₁ φ₂ : 𝓓(grushinPlaneOpen, ℂ)) :
    ∂_{v} (φ₁ + φ₂) = ∂_{v} φ₁ + ∂_{v} φ₂ := by
  ext p
  simp only [TestFunction.lineDerivOp_apply_eq_fderiv, FunLike.coe_add]
  rw [fderiv_add ((φ₁.contDiff.differentiable (by simp)).differentiableAt)
    ((φ₂.contDiff.differentiable (by simp)).differentiableAt)]
  rfl

private lemma grushinLaplaceBeltramiComplexExpr_add (α : ℝ) (φ₁ φ₂ : 𝓓(grushinPlaneOpen, ℂ))
    (x y : ℝ) :
    grushinLaplaceBeltramiComplexExpr α (φ₁ + φ₂ : 𝓓(grushinPlaneOpen, ℂ)) x y =
      grushinLaplaceBeltramiComplexExpr α φ₁ x y +
        grushinLaplaceBeltramiComplexExpr α φ₂ x y := by
  rw [← grushinLaplaceTestFun_apply α (φ₁ + φ₂) (x, y),
    ← grushinLaplaceTestFun_apply α φ₁ (x, y), ← grushinLaplaceTestFun_apply α φ₂ (x, y)]
  have h1 : ∂_{((1, 0) : ℝ × ℝ)} (∂_{((1, 0) : ℝ × ℝ)} (φ₁ + φ₂)) (x, y) =
      ∂_{((1, 0) : ℝ × ℝ)} (∂_{((1, 0) : ℝ × ℝ)} φ₁) (x, y) +
        ∂_{((1, 0) : ℝ × ℝ)} (∂_{((1, 0) : ℝ × ℝ)} φ₂) (x, y) := by
    rw [lineDerivOp_add_testFun, lineDerivOp_add_testFun]; rfl
  have h2 : ∂_{((0, 1) : ℝ × ℝ)} (∂_{((0, 1) : ℝ × ℝ)} (φ₁ + φ₂)) (x, y) =
      ∂_{((0, 1) : ℝ × ℝ)} (∂_{((0, 1) : ℝ × ℝ)} φ₁) (x, y) +
        ∂_{((0, 1) : ℝ × ℝ)} (∂_{((0, 1) : ℝ × ℝ)} φ₂) (x, y) := by
    rw [lineDerivOp_add_testFun, lineDerivOp_add_testFun]; rfl
  have h3 : ∂_{((1, 0) : ℝ × ℝ)} (φ₁ + φ₂) (x, y) =
      ∂_{((1, 0) : ℝ × ℝ)} φ₁ (x, y) + ∂_{((1, 0) : ℝ × ℝ)} φ₂ (x, y) := by
    rw [lineDerivOp_add_testFun]; rfl
  change (∂_{((1, 0) : ℝ × ℝ)} (∂_{((1, 0) : ℝ × ℝ)} (φ₁ + φ₂)) +
      mulContDiffOnTestFun (contDiffOn_rpow_two_mul_fst α)
        (∂_{((0, 1) : ℝ × ℝ)} (∂_{((0, 1) : ℝ × ℝ)} (φ₁ + φ₂))) -
      mulContDiffOnTestFun (contDiffOn_div_fst α) (∂_{((1, 0) : ℝ × ℝ)} (φ₁ + φ₂))) (x, y) =
    (∂_{((1, 0) : ℝ × ℝ)} (∂_{((1, 0) : ℝ × ℝ)} φ₁) +
      mulContDiffOnTestFun (contDiffOn_rpow_two_mul_fst α)
        (∂_{((0, 1) : ℝ × ℝ)} (∂_{((0, 1) : ℝ × ℝ)} φ₁)) -
      mulContDiffOnTestFun (contDiffOn_div_fst α) (∂_{((1, 0) : ℝ × ℝ)} φ₁)) (x, y) +
    (∂_{((1, 0) : ℝ × ℝ)} (∂_{((1, 0) : ℝ × ℝ)} φ₂) +
      mulContDiffOnTestFun (contDiffOn_rpow_two_mul_fst α)
        (∂_{((0, 1) : ℝ × ℝ)} (∂_{((0, 1) : ℝ × ℝ)} φ₂)) -
      mulContDiffOnTestFun (contDiffOn_div_fst α) (∂_{((1, 0) : ℝ × ℝ)} φ₂)) (x, y)
  simp only [FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply,
    mulContDiffOnTestFun_apply, h1, h2, h3]
  ring

private lemma grushinLaplaceBeltramiComplexExpr_csmul (α : ℝ) (c : ℂ)
    (φ : 𝓓(grushinPlaneOpen, ℂ)) (x y : ℝ) :
    grushinLaplaceBeltramiComplexExpr α (csmulPlaneTestFun c φ) x y =
      c * grushinLaplaceBeltramiComplexExpr α φ x y := by
  rw [grushinLaplaceBeltramiComplexExpr_def, grushinLaplaceBeltramiComplexExpr_def]
  have hx1 : (fun s ↦ (csmulPlaneTestFun c φ : ℝ × ℝ → ℂ) (s, y)) =
      fun s ↦ c * φ (s, y) := rfl
  have hy1 : (fun t ↦ (csmulPlaneTestFun c φ : ℝ × ℝ → ℂ) (x, t)) =
      fun t ↦ c * φ (x, t) := rfl
  have hdx : deriv (fun s ↦ c * φ (s, y)) = fun s ↦ c * deriv (fun r ↦ φ (r, y)) s := by
    funext s
    exact deriv_const_mul c (((φ.contDiff.differentiable (by simp)).differentiableAt).comp s
      (differentiableAt_id.prodMk (differentiableAt_const y)))
  have hdy : deriv (fun t ↦ c * φ (x, t)) = fun t ↦ c * deriv (fun r ↦ φ (x, r)) t := by
    funext t
    exact deriv_const_mul c (((φ.contDiff.differentiable (by simp)).differentiableAt).comp t
      ((differentiableAt_const x).prodMk differentiableAt_id))
  have hdxx_diff : DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ φ (r, y)) s) x := by
    rw [show (fun s ↦ deriv (fun r ↦ φ (r, y)) s) =
        fun s ↦ ∂_{((1, 0) : ℝ × ℝ)} φ (s, y)
      from funext fun s ↦ (lineDeriv_fst_eq_deriv φ (s, y)).symm]
    exact (((∂_{((1, 0) : ℝ × ℝ)} φ).contDiff.comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp)).differentiableAt
  have hdyy_diff : DifferentiableAt ℝ (fun t ↦ deriv (fun r ↦ φ (x, r)) t) y := by
    rw [show (fun t ↦ deriv (fun r ↦ φ (x, r)) t) =
        fun t ↦ ∂_{((0, 1) : ℝ × ℝ)} φ (x, t)
      from funext fun t ↦ (lineDeriv_snd_eq_deriv φ (x, t)).symm]
    exact (((∂_{((0, 1) : ℝ × ℝ)} φ).contDiff.comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp)).differentiableAt
  rw [hx1, hy1, hdx, hdy, deriv_const_mul c hdxx_diff, deriv_const_mul c hdyy_diff]
  dsimp only
  ring

/-- The minimal Laplace–Beltrami operator $\Delta_\alpha$ on $L^2(\mathbb{R}^+ \times \mathbb{R},
x^{-\alpha}\,\mathrm{d}x\,\mathrm{d}y)$ with domain `grushinManifoldTestSubmodule α`
(`Quantum_confinement.tex:306-308`, `\eqref{laplace}`). -/
def grushinLaplaceBeltramiHalfPlaneOp (α : ℝ) :
    GrushinHalfPlaneL2 α →ₗ.[ℂ] GrushinHalfPlaneL2 α where
  domain := grushinManifoldTestSubmodule α
  toFun :=
    { toFun := fun u ↦
        let φ := ((mem_grushinManifoldTestSubmodule_iff α u.1).mp u.2).choose
        grushinTestToLp α (grushinLaplaceTestFun α φ)
      map_add' := fun u₁ u₂ ↦ by
        have h1 : grushinTestToLp α ((mem_grushinManifoldTestSubmodule_iff α u₁.1).mp u₁.2).choose =
            u₁.1 := ((mem_grushinManifoldTestSubmodule_iff α u₁.1).mp u₁.2).choose_spec
        have h2 : grushinTestToLp α ((mem_grushinManifoldTestSubmodule_iff α u₂.1).mp u₂.2).choose =
            u₂.1 := ((mem_grushinManifoldTestSubmodule_iff α u₂.1).mp u₂.2).choose_spec
        have h12 : grushinTestToLp α
            ((mem_grushinManifoldTestSubmodule_iff α
              (u₁ + u₂ : grushinManifoldTestSubmodule α).1).mp (u₁ + u₂).2).choose =
            (u₁ + u₂ : grushinManifoldTestSubmodule α).1 :=
          ((mem_grushinManifoldTestSubmodule_iff α
            (u₁ + u₂ : grushinManifoldTestSubmodule α).1).mp (u₁ + u₂).2).choose_spec
        have hφ : ((mem_grushinManifoldTestSubmodule_iff α
              (u₁ + u₂ : grushinManifoldTestSubmodule α).1).mp (u₁ + u₂).2).choose =
            ((mem_grushinManifoldTestSubmodule_iff α u₁.1).mp u₁.2).choose +
              ((mem_grushinManifoldTestSubmodule_iff α u₂.1).mp u₂.2).choose :=
          injective_grushinTestToLp α <| by rw [h12, (grushinTestToLp α).map_add, h1, h2]; rfl
        dsimp only
        rw [hφ, ← (grushinTestToLp α).map_add]
        congr 1
        ext ⟨x, y⟩
        simp only [grushinLaplaceTestFun_apply, FunLike.coe_add, Pi.add_apply]
        exact grushinLaplaceBeltramiComplexExpr_add α _ _ x y
      map_smul' := fun c u ↦ by
        have h1 : grushinTestToLp α ((mem_grushinManifoldTestSubmodule_iff α u.1).mp u.2).choose =
            u.1 := ((mem_grushinManifoldTestSubmodule_iff α u.1).mp u.2).choose_spec
        have hc : grushinTestToLp α
            ((mem_grushinManifoldTestSubmodule_iff α
              (c • u : grushinManifoldTestSubmodule α).1).mp (c • u).2).choose =
            (c • u : grushinManifoldTestSubmodule α).1 :=
          ((mem_grushinManifoldTestSubmodule_iff α
            (c • u : grushinManifoldTestSubmodule α).1).mp (c • u).2).choose_spec
        have hφ : ((mem_grushinManifoldTestSubmodule_iff α
              (c • u : grushinManifoldTestSubmodule α).1).mp (c • u).2).choose =
            csmulPlaneTestFun c ((mem_grushinManifoldTestSubmodule_iff α u.1).mp u.2).choose :=
          injective_grushinTestToLp α <| by rw [hc, grushinTestToLp_csmul_eq, h1]; rfl
        dsimp only
        rw [RingHom.id_apply, hφ, ← grushinTestToLp_csmul_eq]
        congr 1
        ext ⟨x, y⟩
        simp only [grushinLaplaceTestFun_apply, csmulPlaneTestFun_apply]
        exact grushinLaplaceBeltramiComplexExpr_csmul α c _ x y }

theorem grushinLaplaceBeltramiHalfPlaneOp_domain (α : ℝ) :
    (grushinLaplaceBeltramiHalfPlaneOp α).domain = grushinManifoldTestSubmodule α := by rfl

theorem grushinTestToLp_mem_laplaceHalfPlaneDomain (α : ℝ) (φ : 𝓓(grushinPlaneOpen, ℂ)) :
    grushinTestToLp α φ ∈ (grushinLaplaceBeltramiHalfPlaneOp α).domain :=
  grushinTestToLp_mem_grushinManifoldTestSubmodule α φ

theorem grushinLaplaceBeltramiHalfPlaneOp_apply (α : ℝ) (φ : 𝓓(grushinPlaneOpen, ℂ)) :
    grushinLaplaceBeltramiHalfPlaneOp α
        ⟨grushinTestToLp α φ, grushinTestToLp_mem_laplaceHalfPlaneDomain α φ⟩ =
      grushinTestToLp α (grushinLaplaceTestFun α φ) := by
  dsimp only [grushinLaplaceBeltramiHalfPlaneOp, LinearPMap.mk_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  exact congrArg (fun ψ ↦ grushinTestToLp α (grushinLaplaceTestFun α ψ))
    (injective_grushinTestToLp α
      ((mem_grushinManifoldTestSubmodule_iff α (grushinTestToLp α φ)).mp
        (grushinTestToLp_mem_laplaceHalfPlaneDomain α φ)).choose_spec)

/-- The minimal Laplace–Beltrami operator $\Delta_\alpha$ on the Riemannian manifold Hilbert space
$L^2(M_\alpha)$ (`Quantum_confinement.tex:306-308`). -/
def grushinLaplaceBeltramiOp (α : ℝ) : GrushinManifoldL2 α →ₗ.[ℂ] GrushinManifoldL2 α :=
  LinearPMap.unitaryConj (grushinManifoldToHalfPlaneL2 α).symm
    (grushinLaplaceBeltramiHalfPlaneOp α)

theorem grushinLaplaceBeltramiOp_def (α : ℝ) :
    grushinLaplaceBeltramiOp α =
      LinearPMap.unitaryConj (grushinManifoldToHalfPlaneL2 α).symm
        (grushinLaplaceBeltramiHalfPlaneOp α) := by rfl

theorem dense_grushinLaplaceBeltramiHalfPlaneOp_domain (α : ℝ) :
    Dense ((grushinLaplaceBeltramiHalfPlaneOp α).domain : Set (GrushinHalfPlaneL2 α)) :=
  dense_grushinManifoldTestSubmodule α

theorem dense_grushinLaplaceBeltramiOp_domain (α : ℝ) :
    Dense ((grushinLaplaceBeltramiOp α).domain : Set (GrushinManifoldL2 α)) :=
  LinearPMap.dense_unitaryConj_domain _ _ (dense_grushinLaplaceBeltramiHalfPlaneOp_domain α)

/-- Agreement of the minimal Hilbert-space operator `grushinLaplaceBeltramiOp α` with the geometric
Riemannian `TauCeti.Manifold.laplaceBeltrami` operator on `GrushinPlane α`. -/
theorem grushinLaplaceBeltramiOp_eq_laplaceBeltrami (α : ℝ) (φ : 𝓓(grushinPlaneOpen, ℂ)) :
    ∃ hdom : (grushinManifoldToHalfPlaneL2 α).symm (grushinTestToLp α φ) ∈
        (grushinLaplaceBeltramiOp α).domain,
      ⇑(grushinLaplaceBeltramiOp α
          ⟨(grushinManifoldToHalfPlaneL2 α).symm (grushinTestToLp α φ), hdom⟩) =ᵐ[
          TauCeti.riemannianVolume (𝓘(ℝ).prod 𝓘(ℝ)) (GrushinPlane α)]
        fun q : GrushinPlane α ↦
          (TauCeti.Manifold.laplaceBeltrami (𝓘(ℝ).prod 𝓘(ℝ))
              (fun r ↦ (φ (grushinPlaneToHalfPlane α r)).re) q : ℂ) +
            Complex.I * (TauCeti.Manifold.laplaceBeltrami (𝓘(ℝ).prod 𝓘(ℝ))
              (fun r ↦ (φ (grushinPlaneToHalfPlane α r)).im) q : ℂ) := by
  let y : (grushinLaplaceBeltramiHalfPlaneOp α).domain :=
    ⟨grushinTestToLp α φ, grushinTestToLp_mem_laplaceHalfPlaneDomain α φ⟩
  have hdom : (grushinManifoldToHalfPlaneL2 α).symm (grushinTestToLp α φ) ∈
      (grushinLaplaceBeltramiOp α).domain :=
    LinearPMap.map_mem_unitaryConj_domain (grushinManifoldToHalfPlaneL2 α).symm
      (grushinLaplaceBeltramiHalfPlaneOp α) y
  refine ⟨hdom, ?_⟩
  have heq : (grushinLaplaceBeltramiOp α
      ⟨(grushinManifoldToHalfPlaneL2 α).symm (grushinTestToLp α φ), hdom⟩) =
      (grushinManifoldToHalfPlaneL2 α).symm (grushinTestToLp α (grushinLaplaceTestFun α φ)) := by
    dsimp only [grushinLaplaceBeltramiOp]
    rw [LinearPMap.unitaryConj_apply_map (grushinManifoldToHalfPlaneL2 α).symm
        (grushinLaplaceBeltramiHalfPlaneOp α) y,
      grushinLaplaceBeltramiHalfPlaneOp_apply]
  rw [heq]
  have hmp : MeasurePreserving (grushinPlaneToHalfPlane α)
      (TauCeti.riemannianVolume (𝓘(ℝ).prod 𝓘(ℝ)) (GrushinPlane α)) (grushinMeasure α) :=
    ⟨(measurableEmbedding_grushinPlaneToHalfPlane α).measurable,
      map_grushinPlaneToHalfPlane_riemannianVolume α⟩
  have h1 := coeFn_grushinManifoldToHalfPlaneL2_symm α
    (grushinTestToLp α (grushinLaplaceTestFun α φ))
  have h2 := hmp.quasiMeasurePreserving.ae_eq_comp
    (coeFn_grushinTestToLp α (grushinLaplaceTestFun α φ))
  filter_upwards [h1, h2] with q hq1 hq2
  dsimp only [Function.comp_apply] at hq1 hq2
  rw [hq1, hq2, grushinLaplaceTestFun_apply]
  have hu_re : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (φ p).re) (grushinPlaneToHalfPlane α q) :=
    ((Complex.reCLM.contDiff.comp φ.contDiff).of_le (by simp)).contDiffAt
  have hu_im : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (φ p).im) (grushinPlaneToHalfPlane α q) :=
    ((Complex.imCLM.contDiff.comp φ.contDiff).of_le (by simp)).contDiffAt
  rw [laplaceBeltrami_grushinPlane α q hu_re, laplaceBeltrami_grushinPlane α q hu_im,
    grushinLaplaceBeltramiComplexExpr_eq_re_add_I_im α (φ.contDiff.of_le (by simp)).contDiffAt]

/-! ### 2. Unitarily Equivalent Operator $A_\alpha$ and Fiber Operators $A_\alpha(\xi)$ -/

/-- The unitarily equivalent Schrödinger-type operator
$A_\alpha = U_{\mathrm{tot}} \Delta_\alpha U_{\mathrm{tot}}^{-1}$ on `GrushinDirectIntL2`
(`Quantum_confinement.tex:312-324`, Equation `\eqref{equivalent}`). -/
def grushinSchrodingerOp (α : ℝ) : GrushinDirectIntL2 →ₗ.[ℂ] GrushinDirectIntL2 :=
  LinearPMap.unitaryConj (grushinTotalEquiv α) (grushinLaplaceBeltramiOp α)

theorem grushinSchrodingerOp_def (α : ℝ) :
    grushinSchrodingerOp α =
      LinearPMap.unitaryConj (grushinTotalEquiv α) (grushinLaplaceBeltramiOp α) := by rfl

theorem dense_grushinSchrodingerOp_domain (α : ℝ) :
    Dense ((grushinSchrodingerOp α).domain : Set GrushinDirectIntL2) :=
  LinearPMap.dense_unitaryConj_domain _ _ (dense_grushinLaplaceBeltramiOp_domain α)

theorem isEssentiallySelfAdjoint_grushinLaplaceBeltramiOp_iff (α : ℝ) :
    (grushinLaplaceBeltramiOp α).IsEssentiallySelfAdjoint ↔
      (grushinSchrodingerOp α).IsEssentiallySelfAdjoint :=
  (LinearPMap.isEssentiallySelfAdjoint_unitaryConj_iff (grushinTotalEquiv α)
    (grushinLaplaceBeltramiOp α)).symm

theorem isEssentiallySelfAdjoint_grushinLaplaceBeltramiHalfPlaneOp_iff (α : ℝ) :
    (grushinLaplaceBeltramiHalfPlaneOp α).IsEssentiallySelfAdjoint ↔
      (grushinLaplaceBeltramiOp α).IsEssentiallySelfAdjoint :=
  (LinearPMap.isEssentiallySelfAdjoint_unitaryConj_iff (grushinManifoldToHalfPlaneL2 α).symm
    (grushinLaplaceBeltramiHalfPlaneOp α)).symm

private lemma mem_grushinSchrodingerOp_domain_eq (α : ℝ) (u : GrushinDirectIntL2) :
    u ∈ (grushinSchrodingerOp α).domain ↔
      grushinPartialFourierEquiv.symm u ∈
        (LinearPMap.unitaryConj (grushinGaugeEquiv α)
          (grushinLaplaceBeltramiHalfPlaneOp α)).domain := by
  rw [grushinSchrodingerOp_def, grushinLaplaceBeltramiOp_def, LinearPMap.mem_unitaryConj_domain_iff,
    LinearPMap.mem_unitaryConj_domain_iff, LinearPMap.mem_unitaryConj_domain_iff,
    grushinTotalEquiv_def, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_trans]
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.apply_symm_apply]

/-- Domain characterization $\mathcal{D}(A_\alpha) = \mathcal{F}_2\,C_c^\infty(\mathbb{R}^+ \times
\mathbb{R})$ (`Quantum_confinement.tex:324`). -/
theorem mem_grushinSchrodingerOp_domain_iff (α : ℝ) (u : GrushinDirectIntL2) :
    u ∈ (grushinSchrodingerOp α).domain ↔
      ∃ ψ : 𝓓(grushinPlaneOpen, ℂ),
        grushinPartialFourierEquiv (TestFunction.ambientToLp 2
          ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)) ψ) = u := by
  rw [mem_grushinSchrodingerOp_domain_eq, LinearPMap.mem_unitaryConj_domain_iff,
    grushinLaplaceBeltramiHalfPlaneOp_domain, mem_grushinManifoldTestSubmodule_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨grushinGaugeTestFun (-α) φ, ?_⟩
    rw [← grushinGaugeEquiv_grushinTestToLp, hφ, (grushinGaugeEquiv α).apply_symm_apply,
      grushinPartialFourierEquiv.apply_symm_apply]
  · rintro ⟨ψ, rfl⟩
    refine ⟨grushinGaugeTestFun α ψ, ?_⟩
    rw [grushinPartialFourierEquiv.symm_apply_apply, grushinGaugeEquiv_symm_ambientToLp]

theorem grushinSchrodingerOp_domain_mem (α : ℝ) (ψ : 𝓓(grushinPlaneOpen, ℂ)) :
    grushinPartialFourierEquiv (TestFunction.ambientToLp 2
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)) ψ) ∈
        (grushinSchrodingerOp α).domain :=
  (mem_grushinSchrodingerOp_domain_iff α _).mpr ⟨ψ, rfl⟩

theorem neg_grushinFiberPotential_aestronglyMeasurable (α ξ : ℝ) :
    AEStronglyMeasurable (fun x : ℝ ↦ -grushinFiberPotential α ξ x)
      (volume.restrict (Ioi (0 : ℝ))) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ -grushinFiberPotential α ξ x) (Ioi (0 : ℝ)) := by
    intro x hx
    simp only [grushinFiberPotential_def, neg_sub]
    have hx_ne : x ≠ 0 := hx.ne'
    have h1 : ContinuousAt (fun t : ℝ ↦ α * (2 + α) / (4 * t ^ 2)) x :=
      continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx_ne))
    have h2 : ContinuousAt (fun t : ℝ ↦ -(ξ ^ 2) * t ^ (2 * α)) x :=
      continuousAt_const.mul (ContinuousAt.rpow_const continuousAt_id (Or.inl hx_ne))
    exact (h1.sub h2).continuousWithinAt
  exact hcont.aestronglyMeasurable measurableSet_Ioi

theorem neg_grushinFiberPotential_sq_locallyIntegrableOn (α ξ : ℝ) :
    LocallyIntegrableOn (fun x : ℝ ↦ (-grushinFiberPotential α ξ x) ^ 2)
      (Ioi (0 : ℝ)) volume := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (-grushinFiberPotential α ξ x) ^ 2) (Ioi (0 : ℝ)) := by
    intro x hx
    simp only [grushinFiberPotential_def, neg_sub]
    have hx_ne : x ≠ 0 := hx.ne'
    have h1 : ContinuousAt (fun t : ℝ ↦ α * (2 + α) / (4 * t ^ 2)) x :=
      continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx_ne))
    have h2 : ContinuousAt (fun t : ℝ ↦ -(ξ ^ 2) * t ^ (2 * α)) x :=
      continuousAt_const.mul (ContinuousAt.rpow_const continuousAt_id (Or.inl hx_ne))
    exact ((h1.sub h2).pow 2).continuousWithinAt
  exact hcont.locallyIntegrableOn measurableSet_Ioi

/-- Conversion from `𝓓(grushinOpenPosReal, ℂ)` to `𝓓(TitchmarshWeyl.posHalfLine, ℂ)`. -/
def toPosHalfLineTest (φ : 𝓓(grushinOpenPosReal, ℂ)) : 𝓓(TitchmarshWeyl.posHalfLine, ℂ) where
  toFun := φ
  contDiff' := φ.contDiff
  hasCompactSupport' := φ.hasCompactSupport
  tsupport_subset' := by
    rw [TitchmarshWeyl.posHalfLine_coe, ← coe_grushinOpenPosReal]
    exact φ.tsupport_subset

/-- Conversion from `𝓓(TitchmarshWeyl.posHalfLine, ℂ)` to `𝓓(grushinOpenPosReal, ℂ)`. -/
def ofPosHalfLineTest (φ : 𝓓(TitchmarshWeyl.posHalfLine, ℂ)) : 𝓓(grushinOpenPosReal, ℂ) where
  toFun := φ
  contDiff' := φ.contDiff
  hasCompactSupport' := φ.hasCompactSupport
  tsupport_subset' := by
    rw [coe_grushinOpenPosReal, ← TitchmarshWeyl.posHalfLine_coe]
    exact φ.tsupport_subset

theorem ambientToLp_toPosHalfLineTest (φ : 𝓓(grushinOpenPosReal, ℂ)) :
    TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) (toPosHalfLineTest φ) =
      TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) φ := by
  apply Lp.ext
  filter_upwards [TestFunction.coeFn_ambientToLp (p := 2) (ν := volume.restrict (Ioi (0 : ℝ)))
      (toPosHalfLineTest φ),
    TestFunction.coeFn_ambientToLp (p := 2) (ν := volume.restrict (Ioi (0 : ℝ))) φ] with x h1 h2
  rw [h1, h2]
  rfl

theorem ambientToLp_ofPosHalfLineTest (φ : 𝓓(TitchmarshWeyl.posHalfLine, ℂ)) :
    TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) (ofPosHalfLineTest φ) =
      TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) φ := by
  apply Lp.ext
  filter_upwards [TestFunction.coeFn_ambientToLp (p := 2) (ν := volume.restrict (Ioi (0 : ℝ)))
      (ofPosHalfLineTest φ),
    TestFunction.coeFn_ambientToLp (p := 2) (ν := volume.restrict (Ioi (0 : ℝ))) φ] with x h1 h2
  rw [h1, h2]
  rfl

/-- The 1D fiber Sturm–Liouville operator
$$A_\alpha(\xi) = \frac{\mathrm{d}^2}{\mathrm{d}x^2} - \xi^2 x^{2\alpha} -
\frac{\alpha(2 + \alpha)}{4 x^2}$$
acting on $L^2(\mathbb{R}^+, \mathrm{d}x)$ with domain $C_c^\infty(\mathbb{R}^+)$
(`Quantum_confinement.tex:335`). Defined as
`-(posHalfLineSchrodingerOp (-grushinFiberPotential α ξ))`. -/
def grushinFiberOp (α ξ : ℝ) : GrushinFiberL2 →ₗ.[ℂ] GrushinFiberL2 :=
  -(TitchmarshWeyl.posHalfLineSchrodingerOp (fun x ↦ -grushinFiberPotential α ξ x)
    (neg_grushinFiberPotential_aestronglyMeasurable α ξ)
    (neg_grushinFiberPotential_sq_locallyIntegrableOn α ξ))

theorem grushinFiberOp_def (α ξ : ℝ) :
    grushinFiberOp α ξ =
      -(TitchmarshWeyl.posHalfLineSchrodingerOp (fun x ↦ -grushinFiberPotential α ξ x)
        (neg_grushinFiberPotential_aestronglyMeasurable α ξ)
        (neg_grushinFiberPotential_sq_locallyIntegrableOn α ξ)) := by rfl

theorem grushinFiberOp_domain_eq_posHalfLine (α ξ : ℝ) :
    (grushinFiberOp α ξ).domain = TitchmarshWeyl.posHalfLineTestSubmodule := by
  rw [grushinFiberOp_def, LinearPMap.neg_domain, TitchmarshWeyl.posHalfLineSchrodingerOp_domain]

theorem grushinFiberOp_domain (α ξ : ℝ) :
    (grushinFiberOp α ξ).domain = posRealTestSubmodule := by
  ext u
  rw [grushinFiberOp_domain_eq_posHalfLine, TitchmarshWeyl.mem_posHalfLineTestSubmodule_iff,
    mem_posRealTestSubmodule_iff]
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨ofPosHalfLineTest φ, ambientToLp_ofPosHalfLineTest φ⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨toPosHalfLineTest φ, ambientToLp_toPosHalfLineTest φ⟩

theorem ambientToLp_mem_grushinFiberOp_domain (α ξ : ℝ) (φ : 𝓓(grushinOpenPosReal, ℂ)) :
    TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) φ ∈
      (grushinFiberOp α ξ).domain := by
  rw [grushinFiberOp_domain]
  exact ambientToLp_mem_posRealTestSubmodule φ

theorem dense_grushinFiberOp_domain (α ξ : ℝ) :
    Dense ((grushinFiberOp α ξ).domain : Set GrushinFiberL2) := by
  rw [grushinFiberOp_domain]
  exact dense_posRealTestSubmodule

theorem isFormalAdjoint_grushinFiberOp (α ξ : ℝ) :
    (grushinFiberOp α ξ).IsFormalAdjoint (grushinFiberOp α ξ) := by
  let T := TitchmarshWeyl.posHalfLineSchrodingerOp (fun x ↦ -grushinFiberPotential α ξ x)
    (neg_grushinFiberPotential_aestronglyMeasurable α ξ)
    (neg_grushinFiberPotential_sq_locallyIntegrableOn α ξ)
  have hs : T.IsFormalAdjoint T :=
    TitchmarshWeyl.isFormalAdjoint_posHalfLineSchrodingerOp _ _ _
  change (-T).IsFormalAdjoint (-T)
  intro x y
  simp only [LinearPMap.neg_apply, inner_neg_left, inner_neg_right, hs x y]

theorem isClosable_grushinFiberOp (α ξ : ℝ) : (grushinFiberOp α ξ).IsClosable :=
  (isFormalAdjoint_grushinFiberOp α ξ).isClosable (dense_grushinFiberOp_domain α ξ)

theorem grushinFiberOp_apply_ambientToLp_ae (α ξ : ℝ) (φ : 𝓓(grushinOpenPosReal, ℂ)) :
    ⇑(grushinFiberOp α ξ ⟨TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) φ,
        ambientToLp_mem_grushinFiberOp_domain α ξ φ⟩)
      =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun x ↦ deriv (deriv (φ : ℝ → ℂ)) x + (grushinFiberPotential α ξ x : ℂ) * φ x := by
  let T := TitchmarshWeyl.posHalfLineSchrodingerOp (fun x ↦ -grushinFiberPotential α ξ x)
    (neg_grushinFiberPotential_aestronglyMeasurable α ξ)
    (neg_grushinFiberPotential_sq_locallyIntegrableOn α ξ)
  let φ' := toPosHalfLineTest φ
  have hmemT : TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) φ' ∈ T.domain :=
    TitchmarshWeyl.ambientToLp_mem_posHalfLineSchrodingerOp_domain _ _ _ φ'
  have hsub : (⟨TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) φ,
      ambientToLp_mem_grushinFiberOp_domain α ξ φ⟩ : (grushinFiberOp α ξ).domain) =
      (⟨TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) φ', hmemT⟩ :
        (-T).domain) :=
    Subtype.ext (ambientToLp_toPosHalfLineTest φ).symm
  have hae := TitchmarshWeyl.posHalfLineSchrodingerOp_apply_ambientToLp_ae
    (fun x ↦ -grushinFiberPotential α ξ x)
    (neg_grushinFiberPotential_aestronglyMeasurable α ξ)
    (neg_grushinFiberPotential_sq_locallyIntegrableOn α ξ) φ'
  have hneg := Lp.coeFn_neg (T ⟨TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) φ',
    hmemT⟩)
  filter_upwards [hneg, hae] with x hx1 hx2
  rw [hsub]
  change (-(T ⟨TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) φ', hmemT⟩)) x = _
  rw [hx1, Pi.neg_apply, hx2]
  have hφ_eq : (φ' : ℝ → ℂ) = (φ : ℝ → ℂ) := rfl
  rw [hφ_eq]
  simp only [Complex.ofReal_neg]
  ring

/-! ### 3. Direct Integral Operator $B_\alpha$ (`\eqref{integrale}`) and Inclusion -/

/-- The constant-fiber direct integral operator
$$B_\alpha := \int_{\mathbb{R}}^\oplus \overline{A_\alpha(\xi)}\,\mathrm{d}\xi$$
on $L^2(\mathbb{R}, \mathrm{d}\xi; L^2(\mathbb{R}^+, \mathrm{d}x))$
(`Quantum_confinement.tex:339-343`, Equation `\eqref{integrale}`). -/
def grushinDirectIntegralOp (α : ℝ) : GrushinDirectIntL2 →ₗ.[ℂ] GrushinDirectIntL2 :=
  MeasureTheory.fiberedOp (volume : Measure ℝ) (fun ξ ↦ (grushinFiberOp α ξ).closure)

theorem grushinDirectIntegralOp_def (α : ℝ) :
    grushinDirectIntegralOp α =
      MeasureTheory.fiberedOp (volume : Measure ℝ) (fun ξ ↦ (grushinFiberOp α ξ).closure) := by
  rfl

theorem isFormalAdjoint_grushinDirectIntegralOp (α : ℝ) :
    (grushinDirectIntegralOp α).IsFormalAdjoint (grushinDirectIntegralOp α) :=
  MeasureTheory.isFormalAdjoint_fiberedOp (volume : Measure ℝ)
    (fun ξ ↦ (grushinFiberOp α ξ).closure)
    (Eventually.of_forall fun ξ ↦ (isFormalAdjoint_grushinFiberOp α ξ).closure)

/-- Part of Theorem 1(1) (`\label{lavoro}`, `Quantum_confinement.tex:348`): $B_\alpha$ is
closed. -/
theorem isClosed_grushinDirectIntegralOp (α : ℝ) :
    (grushinDirectIntegralOp α).IsClosed := by
  change IsClosed ((MeasureTheory.fiberedOp (volume : Measure ℝ)
    (fun ξ ↦ (grushinFiberOp α ξ).closure)).graph : Set (GrushinDirectIntL2 × GrushinDirectIntL2))
  rw [← isSeqClosed_iff_isClosed]
  rintro p p_lim hp_mem hp_tend
  have hp1_tend : Filter.Tendsto (fun n ↦ (p n).1) Filter.atTop (𝓝 p_lim.1) :=
    continuous_fst.continuousAt.tendsto.comp hp_tend
  have hp2_tend : Filter.Tendsto (fun n ↦ (p n).2) Filter.atTop (𝓝 p_lim.2) :=
    continuous_snd.continuousAt.tendsto.comp hp_tend
  have hm1 : TendstoInMeasure (volume : Measure ℝ) (fun n ξ ↦ ((p n).1 : ℝ → GrushinFiberL2) ξ)
      Filter.atTop ((p_lim.1 : ℝ → GrushinFiberL2)) :=
    tendstoInMeasure_of_tendsto_Lp hp1_tend
  obtain ⟨ns₁, hns₁_mono, hns₁_ae⟩ := hm1.exists_seq_tendsto_ae
  have hm2 : TendstoInMeasure (volume : Measure ℝ)
      (fun k ξ ↦ ((p (ns₁ k)).2 : ℝ → GrushinFiberL2) ξ)
      Filter.atTop ((p_lim.2 : ℝ → GrushinFiberL2)) :=
    (tendstoInMeasure_of_tendsto_Lp hp2_tend).comp hns₁_mono.tendsto_atTop
  obtain ⟨ns₂, hns₂_mono, hns₂_ae⟩ := hm2.exists_seq_tendsto_ae
  have hmem_ae : ∀ᵐ ξ ∂(volume : Measure ℝ), ∀ k : ℕ,
      ∃ h : ((p (ns₁ (ns₂ k))).1 : ℝ → GrushinFiberL2) ξ ∈ (grushinFiberOp α ξ).closure.domain,
        ((p (ns₁ (ns₂ k))).2 : ℝ → GrushinFiberL2) ξ =
          (grushinFiberOp α ξ).closure ⟨((p (ns₁ (ns₂ k))).1 : ℝ → GrushinFiberL2) ξ, h⟩ := by
    rw [ae_all_iff]
    intro k
    obtain ⟨yk, hy1, hy2⟩ := (LinearPMap.mem_graph_iff
      (MeasureTheory.fiberedOp (volume : Measure ℝ)
        (fun ξ ↦ (grushinFiberOp α ξ).closure))).mp (hp_mem (ns₁ (ns₂ k)))
    filter_upwards [fiberedOp_apply_ae_mem (volume : Measure ℝ)
        (fun ξ ↦ (grushinFiberOp α ξ).closure) yk] with ξ ⟨hdom, heq⟩
    have hmem : ((p (ns₁ (ns₂ k))).1 : ℝ → GrushinFiberL2) ξ ∈
        (grushinFiberOp α ξ).closure.domain := by
      rw [← hy1]; exact hdom
    refine ⟨hmem, ?_⟩
    have hsub : (⟨((p (ns₁ (ns₂ k))).1 : ℝ → GrushinFiberL2) ξ, hmem⟩ :
        (grushinFiberOp α ξ).closure.domain) = ⟨(yk : ℝ → GrushinFiberL2) ξ, hdom⟩ :=
      Subtype.ext (congrArg (fun f : GrushinDirectIntL2 ↦ (f : ℝ → GrushinFiberL2) ξ) hy1.symm)
    exact (congrArg (fun z : GrushinDirectIntL2 ↦ (z : ℝ → GrushinFiberL2) ξ) hy2.symm).trans
      (heq.trans (congrArg _ hsub.symm))
  have hgraph_ae : ∀ᵐ ξ ∂(volume : Measure ℝ),
      ∃ h : (p_lim.1 : ℝ → GrushinFiberL2) ξ ∈ (grushinFiberOp α ξ).closure.domain,
        (p_lim.2 : ℝ → GrushinFiberL2) ξ =
          (grushinFiberOp α ξ).closure ⟨(p_lim.1 : ℝ → GrushinFiberL2) ξ, h⟩ := by
    filter_upwards [hns₁_ae, hns₂_ae, hmem_ae] with ξ h1 h2 hk
    have hcl : IsClosed ((grushinFiberOp α ξ).closure.graph :
        Set (GrushinFiberL2 × GrushinFiberL2)) :=
      (isClosable_grushinFiberOp α ξ).closure_isClosed
    have hpt_tend : Filter.Tendsto
        (fun k ↦ (((p (ns₁ (ns₂ k))).1 : ℝ → GrushinFiberL2) ξ,
          ((p (ns₁ (ns₂ k))).2 : ℝ → GrushinFiberL2) ξ))
        Filter.atTop (𝓝 ((p_lim.1 : ℝ → GrushinFiberL2) ξ, (p_lim.2 : ℝ → GrushinFiberL2) ξ)) :=
      (h1.comp hns₂_mono.tendsto_atTop).prodMk_nhds h2
    have hpt_mem : ∀ k, (((p (ns₁ (ns₂ k))).1 : ℝ → GrushinFiberL2) ξ,
        ((p (ns₁ (ns₂ k))).2 : ℝ → GrushinFiberL2) ξ) ∈ (grushinFiberOp α ξ).closure.graph :=
      fun k ↦ let ⟨h, heq⟩ := hk k; (LinearPMap.mem_graph_iff _).mpr ⟨⟨_, h⟩, rfl, heq.symm⟩
    have hlim_mem := hcl.mem_of_tendsto hpt_tend (Filter.Eventually.of_forall hpt_mem)
    obtain ⟨y_lim, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).mp hlim_mem
    dsimp only at hy1 hy2
    have hmem_lim : (p_lim.1 : ℝ → GrushinFiberL2) ξ ∈ (grushinFiberOp α ξ).closure.domain := by
      rw [← hy1]; exact y_lim.2
    have hsub_lim : (⟨(p_lim.1 : ℝ → GrushinFiberL2) ξ, hmem_lim⟩ :
        (grushinFiberOp α ξ).closure.domain) = y_lim :=
      Subtype.ext hy1.symm
    exact ⟨hmem_lim, hy2.symm.trans (congrArg _ hsub_lim.symm)⟩
  have hdom_mem : p_lim.1 ∈ (MeasureTheory.fiberedOp (volume : Measure ℝ)
      (fun ξ ↦ (grushinFiberOp α ξ).closure)).domain := by
    rw [mem_fiberedOp_domain_iff]
    refine ⟨hgraph_ae.mono fun ξ ⟨h, _⟩ ↦ h, ?_⟩
    refine (Lp.memLp p_lim.2).ae_eq ?_
    filter_upwards [hgraph_ae] with ξ ⟨h, heq⟩
    rw [heq]
    split_ifs <;> rfl
  refine (LinearPMap.mem_graph_iff _).mpr ⟨⟨p_lim.1, hdom_mem⟩, rfl, Lp.ext ?_⟩
  filter_upwards [fiberedOp_apply_ae_mem (volume : Measure ℝ)
      (fun ξ ↦ (grushinFiberOp α ξ).closure) ⟨p_lim.1, hdom_mem⟩,
    hgraph_ae] with ξ ⟨h1, heq1⟩ ⟨h2, heq2⟩
  rw [heq1, show (⟨(p_lim.1 : ℝ → GrushinFiberL2) ξ, h1⟩ :
      (grushinFiberOp α ξ).closure.domain) = ⟨(p_lim.1 : ℝ → GrushinFiberL2) ξ, h2⟩ from
      Subtype.ext rfl, ← heq2]

end Papers.arxiv_2101_04412
