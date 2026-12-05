module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Munshi, Rongwei Yang, "Maxwell's
   Equations in Complex Variables", arXiv:2101.09534, https://arxiv.org/abs/2101.09534. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09534.LorenzGauge

/-!
# Section 5 (Part 2): Gauge Transformations (`gauge1`, `gauge2`) and Corollary 5.3

This module formalizes the second half of Section 5 of Sachin Munshi and Rongwei Yang,
*Maxwell's Equations in Complex Variables* (`arXiv:2101.09534`, lines 949–972):

1. **Gauge invariance (`gauge_transform_curvatureForm`, `gauge1_eucl`, `gauge2_mink`,
   eqs. (5.5)–(5.6), lines 949–962)**:
   - Under $\omega' = \omega + du$ ($f'_j = f_j + \partial_j u$,
     $f'_{\bar{j}} = f_{\bar{j}} + \bar{\partial}_j u$), the curvature $2$-form is invariant
     ($F_{\omega'} = F_\omega$), while $d^*_{\mathrm{Eucl}}\omega' = d^*_{\mathrm{Eucl}}\omega -
     \nabla^2 u$ and $d^*_{\mathrm{Mink}}\omega' = d^*_{\mathrm{Mink}}\omega - \Box u$.
2. **Harmonicity and wavelikeness of vacuum Maxwell curvature fields (Corollary 5.3,
   lines 963–972)**:
   - `cor_5_3_eucl`: any $C^3$ vacuum Maxwell curvature field $F_\omega$ under the Euclidean
     metric has Euclidean harmonic components ($\nabla^2 F_{12} = \nabla^2 F_{\bar{1}\bar{2}} =
     \nabla^2 F_{j\bar{k}} = 0$).
   - `cor_5_3_mink`: any $C^3$ vacuum Maxwell curvature field $F_\omega$ under the Minkowski
     metric is wavelike (`IsWavelikeCurvature`).
   - `cor_5_3_via_gauge_eucl`, `cor_5_3_via_gauge_mink`: gauge-fixing deduction from
     $\nabla^2 u = d^*_{\mathrm{Eucl}}\omega$ (resp. $\Box u = d^*_{\mathrm{Mink}}\omega$) and
     Corollary 5.2 (`omega`).
-/

namespace Papers.arxiv_2101_09534

open ContinuousAlternatingMap

@[expose] public section

/-! ### Gauge Transformations (`gauge1`, `gauge2`) and Corollary 5.3 -/

section GaugeInvarianceAndCorollary53

/-- **Lines 949–952**: Gauge transformation $\omega' = \omega + du$ with
$f'_j = f_j + \partial_j u$ and $f'_{\bar{j}} = f_{\bar{j}} + \bar{\partial}_j u$ leaves the
curvature $2$-form invariant: $F_{\omega'} = F_\omega$. -/
theorem gauge_transform_curvatureForm {f₁ f₂ fb₁ fb₂ u : C2 → ℂ}
    (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂)
    (hfb₁ : Differentiable ℝ fb₁) (hfb₂ : Differentiable ℝ fb₂)
    (hu : ContDiff ℝ 2 u) :
    let f₁' : C2 → ℂ := fun z ↦ f₁ z + del1 u z
    let f₂' : C2 → ℂ := fun z ↦ f₂ z + del2 u z
    let fb₁' : C2 → ℂ := fun z ↦ fb₁ z + delBar1 u z
    let fb₂' : C2 → ℂ := fun z ↦ fb₂ z + delBar2 u z
    (∀ z : C2, complexPotentialForm f₁' f₂' fb₁' fb₂' z =
      complexPotentialForm f₁ f₂ fb₁ fb₂ z + extDeriv (fun y ↦ constZeroForm (u y)) z) ∧
    curvatureForm f₁' f₂' fb₁' fb₂' = curvatureForm f₁ f₂ fb₁ fb₂ := by
  intro f₁' f₂' fb₁' fb₂'
  have hu1 : Differentiable ℝ (del1 u) := fun z ↦
    differentiableAt_del1 (hu.contDiffAt (x := z))
  have hu2 : Differentiable ℝ (del2 u) := fun z ↦
    differentiableAt_del2 (hu.contDiffAt (x := z))
  have hub1 : Differentiable ℝ (delBar1 u) := fun z ↦
    differentiableAt_delBar1 (hu.contDiffAt (x := z))
  have hub2 : Differentiable ℝ (delBar2 u) := fun z ↦
    differentiableAt_delBar2 (hu.contDiffAt (x := z))
  refine ⟨fun z ↦ ?_, ?_⟩
  · rw [extDeriv_zeroForm_eq_del_add_delBar (hu.differentiable two_ne_zero z),
      delOp0_apply, delBarOp0_apply, complexPotentialForm_def, complexPotentialForm_def]
    dsimp only [f₁', f₂', fb₁', fb₂']
    module
  · ext z v
    have h1 := extDeriv_complexPotentialForm ((hf₁.add hu1) z) ((hf₂.add hu2) z)
      ((hfb₁.add hub1) z) ((hfb₂.add hub2) z)
    have h2 := extDeriv_complexPotentialForm (hf₁ z) (hf₂ z) (hfb₁ z) (hfb₂ z)
    have hfun : complexPotentialForm f₁' f₂' fb₁' fb₂' =
        complexPotentialForm f₁ f₂ fb₁ fb₂ +
        (fun y ↦ extDeriv (fun w ↦ constZeroForm (u w)) y) := by
      ext y w
      rw [Pi.add_apply, ContinuousAlternatingMap.add_apply,
        extDeriv_zeroForm_eq_del_add_delBar (hu.differentiable two_ne_zero y),
        delOp0_apply, delBarOp0_apply, complexPotentialForm_def, complexPotentialForm_def]
      dsimp only [f₁', f₂', fb₁', fb₂']
      simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul]
      ring
    have hd_pot : DifferentiableAt ℝ (complexPotentialForm f₁ f₂ fb₁ fb₂) z :=
      ((((hf₁ z).smul_const dz1Form).fun_add ((hf₂ z).smul_const dz2Form)).fun_add
        ((hfb₁ z).smul_const dzBar1Form)).fun_add ((hfb₂ z).smul_const dzBar2Form)
    have hd_du : DifferentiableAt ℝ (fun y ↦ extDeriv (fun w ↦ constZeroForm (u w)) y) z := by
      have hc : ContDiff ℝ 2 (fun y ↦ constZeroForm (u y)) := by
        have hconst0 : (fun y ↦ constZeroForm (u y)) = fun y ↦ u y • constZeroForm 1 := by
          ext y w; simp
        rw [hconst0]
        exact hu.smul contDiff_const
      have h2' := hc.contDiffAt (x := z)
      have hdf : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ constZeroForm (u y))) z :=
        (h2'.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt one_ne_zero
      let altCLM := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ C2 ℂ (n := 0)
      exact altCLM.differentiableAt.comp z hdf
    have hd2_u : extDeriv (fun y ↦ extDeriv (fun w ↦ constZeroForm (u w)) y) z = 0 := by
      have hc : ContDiff ℝ 2 (fun y ↦ constZeroForm (u y)) := by
        have hconst0 : (fun y ↦ constZeroForm (u y)) = fun y ↦ u y • constZeroForm 1 := by
          ext y w; simp
        rw [hconst0]
        exact hu.smul contDiff_const
      exact extDeriv_extDeriv_apply (hc.contDiffAt (x := z)) (by simp)
    have hf1' : f₁' = f₁ + del1 u := rfl
    have hf2' : f₂' = f₂ + del2 u := rfl
    have hfb1' : fb₁' = fb₁ + delBar1 u := rfl
    have hfb2' : fb₂' = fb₂ + delBar2 u := rfl
    rw [hf1', hf2', hfb1', hfb2', ← h1, ← hf1', ← hf2', ← hfb1', ← hfb2',
      hfun, extDeriv_add hd_pot hd_du, hd2_u, add_zero, h2]

/-- **Equation (5.5)** (`\label{gauge1}`, lines 954–957): Under $f'_j = f_j + \partial_j u$ and
$f'_{\bar{j}} = f_{\bar{j}} + \bar{\partial}_j u$,
$\bar{\partial}_1 f'_1 + \bar{\partial}_2 f'_2 + \partial_1 f'_{\bar{1}} +
\partial_2 f'_{\bar{2}} =
\bar{\partial}_1 f_1 + \bar{\partial}_2 f_2 + \partial_1 f_{\bar{1}} +
\partial_2 f_{\bar{2}} + \frac{1}{2}\nabla^2 u$, and
$d^*_{\mathrm{Eucl}}(\omega + du) = d^*_{\mathrm{Eucl}}\omega - \nabla^2 u$. -/
theorem gauge1_eucl {f₁ f₂ fb₁ fb₂ u : C2 → ℂ}
    (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂)
    (hfb₁ : Differentiable ℝ fb₁) (hfb₂ : Differentiable ℝ fb₂)
    (hu : ContDiff ℝ 2 u) (z : C2) :
    let f₁' : C2 → ℂ := fun y ↦ f₁ y + del1 u y
    let f₂' : C2 → ℂ := fun y ↦ f₂ y + del2 u y
    let fb₁' : C2 → ℂ := fun y ↦ fb₁ y + delBar1 u y
    let fb₂' : C2 → ℂ := fun y ↦ fb₂ y + delBar2 u y
    (delBar1 f₁' z + delBar2 f₂' z + del1 fb₁' z + del2 fb₂' z =
      delBar1 f₁ z + delBar2 f₂ z + del1 fb₁ z + del2 fb₂ z + (1 / 2 : ℂ) * euclLaplacian u z) ∧
    codiffEucl1 (complexPotentialForm f₁' f₂' fb₁' fb₂') z =
      codiffEucl1 (complexPotentialForm f₁ f₂ fb₁ fb₂) z - euclLaplacian u z := by
  intro f₁' f₂' fb₁' fb₂'
  have cu := hu.contDiffAt (x := z)
  have hu1 := differentiableAt_del1 cu
  have hu2 := differentiableAt_del2 cu
  have hub1 := differentiableAt_delBar1 cu
  have hub2 := differentiableAt_delBar2 cu
  have hsum : delBar1 f₁' z + delBar2 f₂' z + del1 fb₁' z + del2 fb₂' z =
      delBar1 f₁ z + delBar2 f₂ z + del1 fb₁ z + del2 fb₂ z + (1 / 2 : ℂ) * euclLaplacian u z := by
    dsimp only [f₁', f₂', fb₁', fb₂']
    rw [euclLaplacian_apply, delBar1_add (hf₁ z) hu1, delBar2_add (hf₂ z) hu2,
      del1_add (hfb₁ z) hub1, del2_add (hfb₂ z) hub2,
      del1_delBar1_comm cu, del2_delBar2_comm cu]
    ring
  refine ⟨hsum, ?_⟩
  have hf1' : f₁' = f₁ + del1 u := rfl
  have hf2' : f₂' = f₂ + del2 u := rfl
  have hfb1' : fb₁' = fb₁ + delBar1 u := rfl
  have hfb2' : fb₂' = fb₂ + delBar2 u := rfl
  rw [hf1', hf2', hfb1', hfb2',
    codiffEucl1_complexPotentialForm ((hf₁ z).add hu1) ((hf₂ z).add hu2)
      ((hfb₁ z).add hub1) ((hfb₂ z).add hub2),
    codiffEucl1_complexPotentialForm (hf₁ z) (hf₂ z) (hfb₁ z) (hfb₂ z),
    ← hf1', ← hf2', ← hfb1', ← hfb2', hsum]
  ring

/-- **Equation (5.6)** (`\label{gauge2}`, lines 959–962): Under $f'_j = f_j + \partial_j u$ and
$f'_{\bar{j}} = f_{\bar{j}} + \bar{\partial}_j u$,
$\partial_1 f'_1 - \bar{\partial}_2 f'_2 + \bar{\partial}_1 f'_{\bar{1}} -
\partial_2 f'_{\bar{2}} =
\partial_1 f_1 - \bar{\partial}_2 f_2 + \bar{\partial}_1 f_{\bar{1}} -
\partial_2 f_{\bar{2}} + \frac{1}{2}\Box u$, and
$d^*_{\mathrm{Mink}}(\omega + du) = d^*_{\mathrm{Mink}}\omega - \Box u$. -/
theorem gauge2_mink {f₁ f₂ fb₁ fb₂ u : C2 → ℂ}
    (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂)
    (hfb₁ : Differentiable ℝ fb₁) (hfb₂ : Differentiable ℝ fb₂)
    (hu : ContDiff ℝ 2 u) (z : C2) :
    let f₁' : C2 → ℂ := fun y ↦ f₁ y + del1 u y
    let f₂' : C2 → ℂ := fun y ↦ f₂ y + del2 u y
    let fb₁' : C2 → ℂ := fun y ↦ fb₁ y + delBar1 u y
    let fb₂' : C2 → ℂ := fun y ↦ fb₂ y + delBar2 u y
    (del1 f₁' z - delBar2 f₂' z + delBar1 fb₁' z - del2 fb₂' z =
      del1 f₁ z - delBar2 f₂ z + delBar1 fb₁ z - del2 fb₂ z + (1 / 2 : ℂ) * dAlembert u z) ∧
    codiffMink1 (complexPotentialForm f₁' f₂' fb₁' fb₂') z =
      codiffMink1 (complexPotentialForm f₁ f₂ fb₁ fb₂) z - dAlembert u z := by
  intro f₁' f₂' fb₁' fb₂'
  have cu := hu.contDiffAt (x := z)
  have hu1 := differentiableAt_del1 cu
  have hu2 := differentiableAt_del2 cu
  have hub1 := differentiableAt_delBar1 cu
  have hub2 := differentiableAt_delBar2 cu
  have hsum : del1 f₁' z - delBar2 f₂' z + delBar1 fb₁' z - del2 fb₂' z =
      del1 f₁ z - delBar2 f₂ z + delBar1 fb₁ z - del2 fb₂ z + (1 / 2 : ℂ) * dAlembert u z := by
    dsimp only [f₁', f₂', fb₁', fb₂']
    rw [dAlembert_apply, del1_add (hf₁ z) hu1, delBar2_add (hf₂ z) hu2,
      delBar1_add (hfb₁ z) hub1, del2_add (hfb₂ z) hub2,
      del2_delBar2_comm cu]
    ring
  refine ⟨hsum, ?_⟩
  have hf1' : f₁' = f₁ + del1 u := rfl
  have hf2' : f₂' = f₂ + del2 u := rfl
  have hfb1' : fb₁' = fb₁ + delBar1 u := rfl
  have hfb2' : fb₂' = fb₂ + delBar2 u := rfl
  rw [hf1', hf2', hfb1', hfb2',
    codiffMink1_complexPotentialForm ((hf₁ z).add hu1) ((hf₂ z).add hu2)
      ((hfb₁ z).add hub1) ((hfb₂ z).add hub2),
    codiffMink1_complexPotentialForm (hf₁ z) (hf₂ z) (hfb₁ z) (hfb₂ z),
    ← hf1', ← hf2', ← hfb1', ← hfb2', hsum]
  ring

private theorem euclLaplacian_del1 {f : C2 → ℂ} (hf : ContDiff ℝ 3 f) (z : C2) :
    euclLaplacian (del1 f) z = del1 (euclLaplacian f) z := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have cb1 := (contDiff_delBar1 hf).contDiffAt (x := z)
  have cb2 := (contDiff_delBar2 hf).contDiffAt (x := z)
  have h11 : delBar1 (del1 f) = del1 (delBar1 f) :=
    funext fun y ↦ (del1_delBar1_comm (hf2.contDiffAt (x := y))).symm
  have h1b2 : delBar2 (del1 f) = del1 (delBar2 f) :=
    funext fun y ↦ (del1_delBar2_comm (hf2.contDiffAt (x := y))).symm
  have hfun : euclLaplacian f = fun y ↦ 4 * (del1 (delBar1 f) y + del2 (delBar2 f) y) :=
    funext (euclLaplacian_apply f)
  rw [hfun,
    del1_const_smul (4 : ℂ) (f := fun y ↦ del1 (delBar1 f) y + del2 (delBar2 f) y)
      ((differentiableAt_del1 cb1).add (differentiableAt_del2 cb2)),
    del1_add (f := del1 (delBar1 f)) (g := del2 (delBar2 f))
      (differentiableAt_del1 cb1) (differentiableAt_del2 cb2),
    euclLaplacian_apply, h11, h1b2, del1_del2_comm cb2]

private theorem euclLaplacian_del2 {f : C2 → ℂ} (hf : ContDiff ℝ 3 f) (z : C2) :
    euclLaplacian (del2 f) z = del2 (euclLaplacian f) z := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have cb1 := (contDiff_delBar1 hf).contDiffAt (x := z)
  have cb2 := (contDiff_delBar2 hf).contDiffAt (x := z)
  have h2b1 : delBar1 (del2 f) = del2 (delBar1 f) :=
    funext fun y ↦ (del2_delBar1_comm (hf2.contDiffAt (x := y))).symm
  have h2b2 : delBar2 (del2 f) = del2 (delBar2 f) :=
    funext fun y ↦ (del2_delBar2_comm (hf2.contDiffAt (x := y))).symm
  have hfun : euclLaplacian f = fun y ↦ 4 * (del1 (delBar1 f) y + del2 (delBar2 f) y) :=
    funext (euclLaplacian_apply f)
  rw [hfun,
    del2_const_smul (4 : ℂ) (f := fun y ↦ del1 (delBar1 f) y + del2 (delBar2 f) y)
      ((differentiableAt_del1 cb1).add (differentiableAt_del2 cb2)),
    del2_add (f := del1 (delBar1 f)) (g := del2 (delBar2 f))
      (differentiableAt_del1 cb1) (differentiableAt_del2 cb2),
    euclLaplacian_apply, h2b1, h2b2, del1_del2_comm cb1]

private theorem euclLaplacian_delBar1 {f : C2 → ℂ} (hf : ContDiff ℝ 3 f) (z : C2) :
    euclLaplacian (delBar1 f) z = delBar1 (euclLaplacian f) z := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have cb1 := (contDiff_delBar1 hf).contDiffAt (x := z)
  have cb2 := (contDiff_delBar2 hf).contDiffAt (x := z)
  have hb2b1 : delBar2 (delBar1 f) = delBar1 (delBar2 f) :=
    funext fun y ↦ (delBar1_delBar2_comm (hf2.contDiffAt (x := y))).symm
  have hfun : euclLaplacian f = fun y ↦ 4 * (del1 (delBar1 f) y + del2 (delBar2 f) y) :=
    funext (euclLaplacian_apply f)
  rw [hfun,
    delBar1_const_smul (4 : ℂ) (f := fun y ↦ del1 (delBar1 f) y + del2 (delBar2 f) y)
      ((differentiableAt_del1 cb1).add (differentiableAt_del2 cb2)),
    delBar1_add (f := del1 (delBar1 f)) (g := del2 (delBar2 f))
      (differentiableAt_del1 cb1) (differentiableAt_del2 cb2),
    euclLaplacian_apply, hb2b1, del1_delBar1_comm cb1, del2_delBar1_comm cb2]

private theorem euclLaplacian_delBar2 {f : C2 → ℂ} (hf : ContDiff ℝ 3 f) (z : C2) :
    euclLaplacian (delBar2 f) z = delBar2 (euclLaplacian f) z := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have cb1 := (contDiff_delBar1 hf).contDiffAt (x := z)
  have cb2 := (contDiff_delBar2 hf).contDiffAt (x := z)
  have hb2b1 : delBar2 (delBar1 f) = delBar1 (delBar2 f) :=
    funext fun y ↦ (delBar1_delBar2_comm (hf2.contDiffAt (x := y))).symm
  have hfun : euclLaplacian f = fun y ↦ 4 * (del1 (delBar1 f) y + del2 (delBar2 f) y) :=
    funext (euclLaplacian_apply f)
  rw [hfun,
    delBar2_const_smul (4 : ℂ) (f := fun y ↦ del1 (delBar1 f) y + del2 (delBar2 f) y)
      ((differentiableAt_del1 cb1).add (differentiableAt_del2 cb2)),
    delBar2_add (f := del1 (delBar1 f)) (g := del2 (delBar2 f))
      (differentiableAt_del1 cb1) (differentiableAt_del2 cb2),
    euclLaplacian_apply, ← hb2b1, del1_delBar2_comm cb1, del2_delBar2_comm cb2]

private theorem euclLaplacian_sub {f g : C2 → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (z : C2) :
    euclLaplacian (fun y ↦ f y - g y) z = euclLaplacian f z - euclLaplacian g z := by
  have c1 := hf.contDiffAt (x := z)
  have c2 := hg.contDiffAt (x := z)
  rw [euclLaplacian_apply, euclLaplacian_apply, euclLaplacian_apply]
  have hb1 : delBar1 (fun y ↦ f y - g y) = fun y ↦ delBar1 f y - delBar1 g y :=
    funext fun y ↦ delBar1_sub (hf.differentiable two_ne_zero y) (hg.differentiable two_ne_zero y)
  have hb2 : delBar2 (fun y ↦ f y - g y) = fun y ↦ delBar2 f y - delBar2 g y :=
    funext fun y ↦ delBar2_sub (hf.differentiable two_ne_zero y) (hg.differentiable two_ne_zero y)
  rw [hb1, hb2,
    del1_sub (differentiableAt_delBar1 c1) (differentiableAt_delBar1 c2),
    del2_sub (differentiableAt_delBar2 c1) (differentiableAt_delBar2 c2)]
  ring

/-- **Corollary 5.3 (Euclidean metric case, lines 969–972)**: If $F_\omega$ is a $C^3$ solution
to Maxwell's equations in vacuum under the Euclidean metric, then all six component functions
$F_{12}, F_{\bar{1}\bar{2}}, F_{1\bar{1}}, F_{2\bar{2}}, F_{1\bar{2}}, F_{2\bar{1}}$ of $F_\omega$
are Euclidean harmonic. -/
theorem cor_5_3_eucl {f₁ f₂ fb₁ fb₂ : C2 → ℂ}
    (hf₁ : ContDiff ℝ 3 f₁) (hf₂ : ContDiff ℝ 3 f₂)
    (hfb₁ : ContDiff ℝ 3 fb₁) (hfb₂ : ContDiff ℝ 3 fb₂)
    (hmax : IsEuclVacuumMaxwell (curvatureForm f₁ f₂ fb₁ fb₂)) :
    IsEuclHarmonic (F12 f₁ f₂) ∧ IsEuclHarmonic (Fb1b2 fb₁ fb₂) ∧
    IsEuclHarmonic (F1b1 f₁ fb₁) ∧ IsEuclHarmonic (F2b2 f₂ fb₂) ∧
    IsEuclHarmonic (F1b2 f₁ fb₂) ∧ IsEuclHarmonic (F2b1 f₂ fb₁) := by
  have c1_2 : ContDiff ℝ 2 f₁ := hf₁.of_le (by norm_num)
  have c2_2 : ContDiff ℝ 2 f₂ := hf₂.of_le (by norm_num)
  have cb1_2 : ContDiff ℝ 2 fb₁ := hfb₁.of_le (by norm_num)
  have cb2_2 : ContDiff ℝ 2 fb₂ := hfb₂.of_le (by norm_num)
  let ω := complexPotentialForm f₁ f₂ fb₁ fb₂
  have hrel : ∀ z : C2,
      euclLaplacian f₂ z = -del2 (codiffEucl1 ω) z ∧
      euclLaplacian f₁ z = -del1 (codiffEucl1 ω) z ∧
      euclLaplacian fb₂ z = -delBar2 (codiffEucl1 ω) z ∧
      euclLaplacian fb₁ z = -delBar1 (codiffEucl1 ω) z := by
    intro z
    have hz := hmax.2 z
    rw [extDeriv_hodgeEucl2_curvatureForm_eq_laplacian_codiff c1_2 c2_2 cb1_2 cb2_2 z,
      Pi.zero_apply] at hz
    have hlin : hodgeEucl3
        (((1 / 2 : ℂ) * euclLaplacian f₂ z + (1 / 2 : ℂ) * del2 (codiffEucl1 ω) z) •
          dz1_dz2_dzBar1 -
        ((1 / 2 : ℂ) * euclLaplacian f₁ z + (1 / 2 : ℂ) * del1 (codiffEucl1 ω) z) •
          dz1_dz2_dzBar2 +
        ((1 / 2 : ℂ) * euclLaplacian fb₂ z + (1 / 2 : ℂ) * delBar2 (codiffEucl1 ω) z) •
          dz1_dzBar1_dzBar2 -
        ((1 / 2 : ℂ) * euclLaplacian fb₁ z + (1 / 2 : ℂ) * delBar1 (codiffEucl1 ω) z) •
          dz2_dzBar1_dzBar2) =
        hodgeEucl3
          (((1 / 2 : ℂ) * euclLaplacian f₂ z + (1 / 2 : ℂ) * del2 (codiffEucl1 ω) z) •
            dz1_dz2_dzBar1 +
          (-((1 / 2 : ℂ) * euclLaplacian f₁ z + (1 / 2 : ℂ) * del1 (codiffEucl1 ω) z)) •
            dz1_dz2_dzBar2 +
          ((1 / 2 : ℂ) * euclLaplacian fb₂ z + (1 / 2 : ℂ) * delBar2 (codiffEucl1 ω) z) •
            dz1_dzBar1_dzBar2 +
          (-((1 / 2 : ℂ) * euclLaplacian fb₁ z + (1 / 2 : ℂ) * delBar1 (codiffEucl1 ω) z)) •
            dz2_dzBar1_dzBar2) := by
      congr 1; module
    rw [hlin, hodgeEucl3_eq_zero_iff] at hz
    obtain ⟨h_f2, h_f1, h_fb2, h_fb1⟩ := hz
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (2 : ℂ) * h_f2
    · linear_combination -(2 : ℂ) * h_f1
    · linear_combination (2 : ℂ) * h_fb2
    · linear_combination -(2 : ℂ) * h_fb1
  have hcod_eq : codiffEucl1 ω = fun y ↦
      -2 * (delBar1 f₁ y + delBar2 f₂ y + del1 fb₁ y + del2 fb₂ y) :=
    funext fun y ↦ codiffEucl1_complexPotentialForm (c1_2.differentiable two_ne_zero y)
      (c2_2.differentiable two_ne_zero y) (cb1_2.differentiable two_ne_zero y)
      (cb2_2.differentiable two_ne_zero y)
  have hcod_c2 : ContDiff ℝ 2 (codiffEucl1 ω) := by
    rw [hcod_eq]
    exact ((((contDiff_delBar1 hf₁).add (contDiff_delBar2 hf₂)).add
      (contDiff_del1 hfb₁)).add (contDiff_del2 hfb₂)).const_smul (-2 : ℂ)
  have hf1_eq : euclLaplacian f₁ = fun y ↦ -del1 (codiffEucl1 ω) y :=
    funext fun y ↦ (hrel y).2.1
  have hf2_eq : euclLaplacian f₂ = fun y ↦ -del2 (codiffEucl1 ω) y :=
    funext fun y ↦ (hrel y).1
  have hfb1_eq : euclLaplacian fb₁ = fun y ↦ -delBar1 (codiffEucl1 ω) y :=
    funext fun y ↦ (hrel y).2.2.2
  have hfb2_eq : euclLaplacian fb₂ = fun y ↦ -delBar2 (codiffEucl1 ω) y :=
    funext fun y ↦ (hrel y).2.2.1
  refine ⟨fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · change euclLaplacian (fun y ↦ del1 f₂ y - del2 f₁ y) z = 0
    rw [euclLaplacian_sub (contDiff_del1 hf₂) (contDiff_del2 hf₁) z,
      euclLaplacian_del1 hf₂ z, euclLaplacian_del2 hf₁ z, hf2_eq, hf1_eq]
    have hd1 : del1 (fun y ↦ -del2 (codiffEucl1 ω) y) z = -del1 (del2 (codiffEucl1 ω)) z := by
      have hneg : (fun y ↦ -del2 (codiffEucl1 ω) y) =
          fun y ↦ (-1 : ℂ) * del2 (codiffEucl1 ω) y := by ext y; ring
      rw [hneg, del1_const_smul (-1) (differentiableAt_del2 (hcod_c2.contDiffAt (x := z)))]; ring
    have hd2 : del2 (fun y ↦ -del1 (codiffEucl1 ω) y) z = -del2 (del1 (codiffEucl1 ω)) z := by
      have hneg : (fun y ↦ -del1 (codiffEucl1 ω) y) =
          fun y ↦ (-1 : ℂ) * del1 (codiffEucl1 ω) y := by ext y; ring
      rw [hneg, del2_const_smul (-1) (differentiableAt_del1 (hcod_c2.contDiffAt (x := z)))]; ring
    rw [hd1, hd2, del1_del2_comm (hcod_c2.contDiffAt (x := z)), sub_self]
  · change euclLaplacian (fun y ↦ delBar1 fb₂ y - delBar2 fb₁ y) z = 0
    rw [euclLaplacian_sub (contDiff_delBar1 hfb₂) (contDiff_delBar2 hfb₁) z,
      euclLaplacian_delBar1 hfb₂ z, euclLaplacian_delBar2 hfb₁ z, hfb2_eq, hfb1_eq]
    have hd1 : delBar1 (fun y ↦ -delBar2 (codiffEucl1 ω) y) z =
        -delBar1 (delBar2 (codiffEucl1 ω)) z := by
      have hneg : (fun y ↦ -delBar2 (codiffEucl1 ω) y) =
          fun y ↦ (-1 : ℂ) * delBar2 (codiffEucl1 ω) y := by ext y; ring
      rw [hneg, delBar1_const_smul (-1) (differentiableAt_delBar2 (hcod_c2.contDiffAt (x := z)))]
      ring
    have hd2 : delBar2 (fun y ↦ -delBar1 (codiffEucl1 ω) y) z =
        -delBar2 (delBar1 (codiffEucl1 ω)) z := by
      have hneg : (fun y ↦ -delBar1 (codiffEucl1 ω) y) =
          fun y ↦ (-1 : ℂ) * delBar1 (codiffEucl1 ω) y := by ext y; ring
      rw [hneg, delBar2_const_smul (-1) (differentiableAt_delBar1 (hcod_c2.contDiffAt (x := z)))]
      ring
    rw [hd1, hd2, delBar1_delBar2_comm (hcod_c2.contDiffAt (x := z)), sub_self]
  · change euclLaplacian (fun y ↦ del1 fb₁ y - delBar1 f₁ y) z = 0
    rw [euclLaplacian_sub (contDiff_del1 hfb₁) (contDiff_delBar1 hf₁) z,
      euclLaplacian_del1 hfb₁ z, euclLaplacian_delBar1 hf₁ z, hfb1_eq, hf1_eq]
    have hd1 : del1 (fun y ↦ -delBar1 (codiffEucl1 ω) y) z =
        -del1 (delBar1 (codiffEucl1 ω)) z := by
      have hneg : (fun y ↦ -delBar1 (codiffEucl1 ω) y) =
          fun y ↦ (-1 : ℂ) * delBar1 (codiffEucl1 ω) y := by ext y; ring
      rw [hneg, del1_const_smul (-1) (differentiableAt_delBar1 (hcod_c2.contDiffAt (x := z)))]; ring
    have hd2 : delBar1 (fun y ↦ -del1 (codiffEucl1 ω) y) z =
        -delBar1 (del1 (codiffEucl1 ω)) z := by
      have hneg : (fun y ↦ -del1 (codiffEucl1 ω) y) =
          fun y ↦ (-1 : ℂ) * del1 (codiffEucl1 ω) y := by ext y; ring
      rw [hneg, delBar1_const_smul (-1) (differentiableAt_del1 (hcod_c2.contDiffAt (x := z)))]; ring
    rw [hd1, hd2, del1_delBar1_comm (hcod_c2.contDiffAt (x := z)), sub_self]
  · change euclLaplacian (fun y ↦ del2 fb₂ y - delBar2 f₂ y) z = 0
    rw [euclLaplacian_sub (contDiff_del2 hfb₂) (contDiff_delBar2 hf₂) z,
      euclLaplacian_del2 hfb₂ z, euclLaplacian_delBar2 hf₂ z, hfb2_eq, hf2_eq]
    have hd1 : del2 (fun y ↦ -delBar2 (codiffEucl1 ω) y) z =
        -del2 (delBar2 (codiffEucl1 ω)) z := by
      have hneg : (fun y ↦ -delBar2 (codiffEucl1 ω) y) =
          fun y ↦ (-1 : ℂ) * delBar2 (codiffEucl1 ω) y := by ext y; ring
      rw [hneg, del2_const_smul (-1) (differentiableAt_delBar2 (hcod_c2.contDiffAt (x := z)))]; ring
    have hd2 : delBar2 (fun y ↦ -del2 (codiffEucl1 ω) y) z =
        -delBar2 (del2 (codiffEucl1 ω)) z := by
      have hneg : (fun y ↦ -del2 (codiffEucl1 ω) y) =
          fun y ↦ (-1 : ℂ) * del2 (codiffEucl1 ω) y := by ext y; ring
      rw [hneg, delBar2_const_smul (-1) (differentiableAt_del2 (hcod_c2.contDiffAt (x := z)))]; ring
    rw [hd1, hd2, del2_delBar2_comm (hcod_c2.contDiffAt (x := z)), sub_self]
  · change euclLaplacian (fun y ↦ del1 fb₂ y - delBar2 f₁ y) z = 0
    rw [euclLaplacian_sub (contDiff_del1 hfb₂) (contDiff_delBar2 hf₁) z,
      euclLaplacian_del1 hfb₂ z, euclLaplacian_delBar2 hf₁ z, hfb2_eq, hf1_eq]
    have hd1 : del1 (fun y ↦ -delBar2 (codiffEucl1 ω) y) z =
        -del1 (delBar2 (codiffEucl1 ω)) z := by
      have hneg : (fun y ↦ -delBar2 (codiffEucl1 ω) y) =
          fun y ↦ (-1 : ℂ) * delBar2 (codiffEucl1 ω) y := by ext y; ring
      rw [hneg, del1_const_smul (-1) (differentiableAt_delBar2 (hcod_c2.contDiffAt (x := z)))]; ring
    have hd2 : delBar2 (fun y ↦ -del1 (codiffEucl1 ω) y) z =
        -delBar2 (del1 (codiffEucl1 ω)) z := by
      have hneg : (fun y ↦ -del1 (codiffEucl1 ω) y) =
          fun y ↦ (-1 : ℂ) * del1 (codiffEucl1 ω) y := by ext y; ring
      rw [hneg, delBar2_const_smul (-1) (differentiableAt_del1 (hcod_c2.contDiffAt (x := z)))]; ring
    rw [hd1, hd2, del1_delBar2_comm (hcod_c2.contDiffAt (x := z)), sub_self]
  · change euclLaplacian (fun y ↦ del2 fb₁ y - delBar1 f₂ y) z = 0
    rw [euclLaplacian_sub (contDiff_del2 hfb₁) (contDiff_delBar1 hf₂) z,
      euclLaplacian_del2 hfb₁ z, euclLaplacian_delBar1 hf₂ z, hfb1_eq, hf2_eq]
    have hd1 : del2 (fun y ↦ -delBar1 (codiffEucl1 ω) y) z =
        -del2 (delBar1 (codiffEucl1 ω)) z := by
      have hneg : (fun y ↦ -delBar1 (codiffEucl1 ω) y) =
          fun y ↦ (-1 : ℂ) * delBar1 (codiffEucl1 ω) y := by ext y; ring
      rw [hneg, del2_const_smul (-1) (differentiableAt_delBar1 (hcod_c2.contDiffAt (x := z)))]; ring
    have hd2 : delBar1 (fun y ↦ -del2 (codiffEucl1 ω) y) z =
        -delBar1 (del2 (codiffEucl1 ω)) z := by
      have hneg : (fun y ↦ -del2 (codiffEucl1 ω) y) =
          fun y ↦ (-1 : ℂ) * del2 (codiffEucl1 ω) y := by ext y; ring
      rw [hneg, delBar1_const_smul (-1) (differentiableAt_del2 (hcod_c2.contDiffAt (x := z)))]; ring
    rw [hd1, hd2, del2_delBar1_comm (hcod_c2.contDiffAt (x := z)), sub_self]

/-- **Corollary 5.3 (Minkowski metric case, lines 969–972)**: If $F_\omega$ is a $C^3$ solution
to Maxwell's equations in vacuum under the Minkowski metric, then $F_\omega$ is wavelike
(`IsWavelikeCurvature`). -/
theorem cor_5_3_mink {f₁ f₂ fb₁ fb₂ : C2 → ℂ}
    (hf₁ : ContDiff ℝ 3 f₁) (hf₂ : ContDiff ℝ 3 f₂)
    (hfb₁ : ContDiff ℝ 3 fb₁) (hfb₂ : ContDiff ℝ 3 fb₂)
    (hmax : IsMinkVacuumMaxwell (curvatureForm f₁ f₂ fb₁ fb₂)) :
    IsWavelikeCurvature f₁ f₂ fb₁ fb₂ := by
  have c1_2 : ContDiff ℝ 2 f₁ := hf₁.of_le (by norm_num)
  have c2_2 : ContDiff ℝ 2 f₂ := hf₂.of_le (by norm_num)
  have cb1_2 : ContDiff ℝ 2 fb₁ := hfb₁.of_le (by norm_num)
  have cb2_2 : ContDiff ℝ 2 fb₂ := hfb₂.of_le (by norm_num)
  let ω := complexPotentialForm f₁ f₂ fb₁ fb₂
  have hrel : ∀ z : C2,
      dAlembert f₂ z = -del2 (codiffMink1 ω) z ∧
      dAlembert fb₁ z = -delBar1 (codiffMink1 ω) z ∧
      dAlembert fb₂ z = -delBar2 (codiffMink1 ω) z ∧
      dAlembert f₁ z = -del1 (codiffMink1 ω) z := by
    intro z
    have hz : hodgeMink3 ((2 : ℂ) •
        extDeriv (fun y ↦ hodgeMink2 (curvatureForm f₁ f₂ fb₁ fb₂ y)) z) = 0 := by
      have hlin : hodgeMink3 ((2 : ℂ) •
          extDeriv (fun y ↦ hodgeMink2 (curvatureForm f₁ f₂ fb₁ fb₂ y)) z) =
          (2 : ℂ) • hodgeMink3
            (extDeriv (fun y ↦ hodgeMink2 (curvatureForm f₁ f₂ fb₁ fb₂ y)) z) := by
        rw [hodgeMink3_def, hodgeMink3_def]; ext v; simp; ring
      rw [hlin, hmax.2 z, Pi.zero_apply, smul_zero]
    rw [two_mul_extDeriv_hodgeMink2_curvatureForm_eq_dAlembert_codiff c1_2 c2_2 cb1_2 cb2_2 z,
      hodgeMink3_eq_zero_iff] at hz
    obtain ⟨h_f2, h_fb1, h_fb2, h_f1⟩ := hz
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination -h_f2
    · linear_combination -h_fb1
    · linear_combination -h_fb2
    · linear_combination -h_f1
  have hcod_eq : codiffMink1 ω = fun y ↦
      -2 * (del1 f₁ y - delBar2 f₂ y + delBar1 fb₁ y - del2 fb₂ y) :=
    funext fun y ↦ codiffMink1_complexPotentialForm (c1_2.differentiable two_ne_zero y)
      (c2_2.differentiable two_ne_zero y) (cb1_2.differentiable two_ne_zero y)
      (cb2_2.differentiable two_ne_zero y)
  have hcod_c2 : ContDiff ℝ 2 (codiffMink1 ω) := by
    rw [hcod_eq]
    exact ((((contDiff_del1 hf₁).sub (contDiff_delBar2 hf₂)).add
      (contDiff_delBar1 hfb₁)).sub (contDiff_del2 hfb₂)).const_smul (-2 : ℂ)
  have hf1_eq : dAlembert f₁ = fun y ↦ -del1 (codiffMink1 ω) y :=
    funext fun y ↦ (hrel y).2.2.2
  have hf2_eq : dAlembert f₂ = fun y ↦ -del2 (codiffMink1 ω) y :=
    funext fun y ↦ (hrel y).1
  have hfb1_eq : dAlembert fb₁ = fun y ↦ -delBar1 (codiffMink1 ω) y :=
    funext fun y ↦ (hrel y).2.1
  have hfb2_eq : dAlembert fb₂ = fun y ↦ -delBar2 (codiffMink1 ω) y :=
    funext fun y ↦ (hrel y).2.2.1
  refine ⟨fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · change dAlembert (fun y ↦ del1 f₂ y - del2 f₁ y) z = 0
    rw [dAlembert_sub (contDiff_del1 hf₂) (contDiff_del2 hf₁) z,
      dAlembert_del1 hf₂ z, dAlembert_del2 hf₁ z, hf2_eq, hf1_eq]
    have hd1 : del1 (fun y ↦ -del2 (codiffMink1 ω) y) z = -del1 (del2 (codiffMink1 ω)) z := by
      have hneg : (fun y ↦ -del2 (codiffMink1 ω) y) =
          fun y ↦ (-1 : ℂ) * del2 (codiffMink1 ω) y := by ext y; ring
      rw [hneg, del1_const_smul (-1) (differentiableAt_del2 (hcod_c2.contDiffAt (x := z)))]; ring
    have hd2 : del2 (fun y ↦ -del1 (codiffMink1 ω) y) z = -del2 (del1 (codiffMink1 ω)) z := by
      have hneg : (fun y ↦ -del1 (codiffMink1 ω) y) =
          fun y ↦ (-1 : ℂ) * del1 (codiffMink1 ω) y := by ext y; ring
      rw [hneg, del2_const_smul (-1) (differentiableAt_del1 (hcod_c2.contDiffAt (x := z)))]; ring
    rw [hd1, hd2, del1_del2_comm (hcod_c2.contDiffAt (x := z)), sub_self]
  · change dAlembert (fun y ↦ delBar1 fb₂ y - delBar2 fb₁ y) z = 0
    rw [dAlembert_sub (contDiff_delBar1 hfb₂) (contDiff_delBar2 hfb₁) z,
      dAlembert_delBar1 hfb₂ z, dAlembert_delBar2 hfb₁ z, hfb2_eq, hfb1_eq]
    have hd1 : delBar1 (fun y ↦ -delBar2 (codiffMink1 ω) y) z =
        -delBar1 (delBar2 (codiffMink1 ω)) z := by
      have hneg : (fun y ↦ -delBar2 (codiffMink1 ω) y) =
          fun y ↦ (-1 : ℂ) * delBar2 (codiffMink1 ω) y := by ext y; ring
      rw [hneg, delBar1_const_smul (-1) (differentiableAt_delBar2 (hcod_c2.contDiffAt (x := z)))]
      ring
    have hd2 : delBar2 (fun y ↦ -delBar1 (codiffMink1 ω) y) z =
        -delBar2 (delBar1 (codiffMink1 ω)) z := by
      have hneg : (fun y ↦ -delBar1 (codiffMink1 ω) y) =
          fun y ↦ (-1 : ℂ) * delBar1 (codiffMink1 ω) y := by ext y; ring
      rw [hneg, delBar2_const_smul (-1) (differentiableAt_delBar1 (hcod_c2.contDiffAt (x := z)))]
      ring
    rw [hd1, hd2, delBar1_delBar2_comm (hcod_c2.contDiffAt (x := z)), sub_self]
  · change dAlembert (fun y ↦ del1 fb₁ y - delBar1 f₁ y) z = 0
    rw [dAlembert_sub (contDiff_del1 hfb₁) (contDiff_delBar1 hf₁) z,
      dAlembert_del1 hfb₁ z, dAlembert_delBar1 hf₁ z, hfb1_eq, hf1_eq]
    have hd1 : del1 (fun y ↦ -delBar1 (codiffMink1 ω) y) z =
        -del1 (delBar1 (codiffMink1 ω)) z := by
      have hneg : (fun y ↦ -delBar1 (codiffMink1 ω) y) =
          fun y ↦ (-1 : ℂ) * delBar1 (codiffMink1 ω) y := by ext y; ring
      rw [hneg, del1_const_smul (-1) (differentiableAt_delBar1 (hcod_c2.contDiffAt (x := z)))]; ring
    have hd2 : delBar1 (fun y ↦ -del1 (codiffMink1 ω) y) z =
        -delBar1 (del1 (codiffMink1 ω)) z := by
      have hneg : (fun y ↦ -del1 (codiffMink1 ω) y) =
          fun y ↦ (-1 : ℂ) * del1 (codiffMink1 ω) y := by ext y; ring
      rw [hneg, delBar1_const_smul (-1) (differentiableAt_del1 (hcod_c2.contDiffAt (x := z)))]; ring
    rw [hd1, hd2, del1_delBar1_comm (hcod_c2.contDiffAt (x := z)), sub_self]
  · change dAlembert (fun y ↦ del2 fb₂ y - delBar2 f₂ y) z = 0
    rw [dAlembert_sub (contDiff_del2 hfb₂) (contDiff_delBar2 hf₂) z,
      dAlembert_del2 hfb₂ z, dAlembert_delBar2 hf₂ z, hfb2_eq, hf2_eq]
    have hd1 : del2 (fun y ↦ -delBar2 (codiffMink1 ω) y) z =
        -del2 (delBar2 (codiffMink1 ω)) z := by
      have hneg : (fun y ↦ -delBar2 (codiffMink1 ω) y) =
          fun y ↦ (-1 : ℂ) * delBar2 (codiffMink1 ω) y := by ext y; ring
      rw [hneg, del2_const_smul (-1) (differentiableAt_delBar2 (hcod_c2.contDiffAt (x := z)))]; ring
    have hd2 : delBar2 (fun y ↦ -del2 (codiffMink1 ω) y) z =
        -delBar2 (del2 (codiffMink1 ω)) z := by
      have hneg : (fun y ↦ -del2 (codiffMink1 ω) y) =
          fun y ↦ (-1 : ℂ) * del2 (codiffMink1 ω) y := by ext y; ring
      rw [hneg, delBar2_const_smul (-1) (differentiableAt_del2 (hcod_c2.contDiffAt (x := z)))]; ring
    rw [hd1, hd2, del2_delBar2_comm (hcod_c2.contDiffAt (x := z)), sub_self]
  · change dAlembert (fun y ↦ del1 fb₂ y - delBar2 f₁ y) z = 0
    rw [dAlembert_sub (contDiff_del1 hfb₂) (contDiff_delBar2 hf₁) z,
      dAlembert_del1 hfb₂ z, dAlembert_delBar2 hf₁ z, hfb2_eq, hf1_eq]
    have hd1 : del1 (fun y ↦ -delBar2 (codiffMink1 ω) y) z =
        -del1 (delBar2 (codiffMink1 ω)) z := by
      have hneg : (fun y ↦ -delBar2 (codiffMink1 ω) y) =
          fun y ↦ (-1 : ℂ) * delBar2 (codiffMink1 ω) y := by ext y; ring
      rw [hneg, del1_const_smul (-1) (differentiableAt_delBar2 (hcod_c2.contDiffAt (x := z)))]; ring
    have hd2 : delBar2 (fun y ↦ -del1 (codiffMink1 ω) y) z =
        -delBar2 (del1 (codiffMink1 ω)) z := by
      have hneg : (fun y ↦ -del1 (codiffMink1 ω) y) =
          fun y ↦ (-1 : ℂ) * del1 (codiffMink1 ω) y := by ext y; ring
      rw [hneg, delBar2_const_smul (-1) (differentiableAt_del1 (hcod_c2.contDiffAt (x := z)))]; ring
    rw [hd1, hd2, del1_delBar2_comm (hcod_c2.contDiffAt (x := z)), sub_self]
  · change dAlembert (fun y ↦ del2 fb₁ y - delBar1 f₂ y) z = 0
    rw [dAlembert_sub (contDiff_del2 hfb₁) (contDiff_delBar1 hf₂) z,
      dAlembert_del2 hfb₁ z, dAlembert_delBar1 hf₂ z, hfb1_eq, hf2_eq]
    have hd1 : del2 (fun y ↦ -delBar1 (codiffMink1 ω) y) z =
        -del2 (delBar1 (codiffMink1 ω)) z := by
      have hneg : (fun y ↦ -delBar1 (codiffMink1 ω) y) =
          fun y ↦ (-1 : ℂ) * delBar1 (codiffMink1 ω) y := by ext y; ring
      rw [hneg, del2_const_smul (-1) (differentiableAt_delBar1 (hcod_c2.contDiffAt (x := z)))]; ring
    have hd2 : delBar1 (fun y ↦ -del2 (codiffMink1 ω) y) z =
        -delBar1 (del2 (codiffMink1 ω)) z := by
      have hneg : (fun y ↦ -del2 (codiffMink1 ω) y) =
          fun y ↦ (-1 : ℂ) * del2 (codiffMink1 ω) y := by ext y; ring
      rw [hneg, delBar1_const_smul (-1) (differentiableAt_del2 (hcod_c2.contDiffAt (x := z)))]; ring
    rw [hd1, hd2, del2_delBar1_comm (hcod_c2.contDiffAt (x := z)), sub_self]

/-- **Lines 963–967** (Lorenz gauge-fixing deduction, Euclidean case): Whenever a gauge function
$u \in C^3$ satisfies $\nabla^2 u = d^*_{\mathrm{Eucl}}\omega$, the gauge-transformed potential
$\omega' = \omega + du$ lies in the Euclidean Lorenz gauge and has harmonic potential
coefficients (and hence harmonic curvature $F_\omega = F_{\omega'}$). -/
theorem cor_5_3_via_gauge_eucl {f₁ f₂ fb₁ fb₂ u : C2 → ℂ}
    (hf₁ : ContDiff ℝ 3 f₁) (hf₂ : ContDiff ℝ 3 f₂)
    (hfb₁ : ContDiff ℝ 3 fb₁) (hfb₂ : ContDiff ℝ 3 fb₂)
    (hu : ContDiff ℝ 3 u)
    (hmax : IsEuclVacuumMaxwell (curvatureForm f₁ f₂ fb₁ fb₂))
    (hpois : ∀ z : C2, euclLaplacian u z =
      codiffEucl1 (complexPotentialForm f₁ f₂ fb₁ fb₂) z) :
    let f₁' : C2 → ℂ := fun y ↦ f₁ y + del1 u y
    let f₂' : C2 → ℂ := fun y ↦ f₂ y + del2 u y
    let fb₁' : C2 → ℂ := fun y ↦ fb₁ y + delBar1 u y
    let fb₂' : C2 → ℂ := fun y ↦ fb₂ y + delBar2 u y
    IsEuclLorenzGauge (complexPotentialForm f₁' f₂' fb₁' fb₂') ∧
    IsEuclHarmonic f₁' ∧ IsEuclHarmonic f₂' ∧ IsEuclHarmonic fb₁' ∧ IsEuclHarmonic fb₂' := by
  intro f₁' f₂' fb₁' fb₂'
  have c1_2 : ContDiff ℝ 2 f₁ := hf₁.of_le (by norm_num)
  have c2_2 : ContDiff ℝ 2 f₂ := hf₂.of_le (by norm_num)
  have cb1_2 : ContDiff ℝ 2 fb₁ := hfb₁.of_le (by norm_num)
  have cb2_2 : ContDiff ℝ 2 fb₂ := hfb₂.of_le (by norm_num)
  have cu_2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have c1' : ContDiff ℝ 2 f₁' := c1_2.add (contDiff_del1 hu)
  have c2' : ContDiff ℝ 2 f₂' := c2_2.add (contDiff_del2 hu)
  have cb1' : ContDiff ℝ 2 fb₁' := cb1_2.add (contDiff_delBar1 hu)
  have cb2' : ContDiff ℝ 2 fb₂' := cb2_2.add (contDiff_delBar2 hu)
  have hlz : IsEuclLorenzGauge (complexPotentialForm f₁' f₂' fb₁' fb₂') := by
    refine ⟨0, fun z ↦ ?_⟩
    rw [(gauge1_eucl (c1_2.differentiable two_ne_zero) (c2_2.differentiable two_ne_zero)
      (cb1_2.differentiable two_ne_zero) (cb2_2.differentiable two_ne_zero) cu_2 z).2,
      hpois z, sub_self]
  have hcurv' : curvatureForm f₁' f₂' fb₁' fb₂' = curvatureForm f₁ f₂ fb₁ fb₂ :=
    (gauge_transform_curvatureForm (c1_2.differentiable two_ne_zero)
      (c2_2.differentiable two_ne_zero) (cb1_2.differentiable two_ne_zero)
      (cb2_2.differentiable two_ne_zero) cu_2).2
  have hmax' : IsEuclVacuumMaxwell (curvatureForm f₁' f₂' fb₁' fb₂') := hcurv' ▸ hmax
  obtain ⟨hh1, hh2, hhb1, hhb2⟩ := ((cor_5_2_eucl c1' c2' cb1' cb2' hmax').1).mp hlz
  exact ⟨hlz, hh1, hh2, hhb1, hhb2⟩

/-- **Lines 963–967** (Lorenz gauge-fixing deduction, Minkowski case): Whenever a gauge function
$u \in C^3$ satisfies $\Box u = d^*_{\mathrm{Mink}}\omega$, the gauge-transformed potential
$\omega' = \omega + du$ lies in the Minkowski Lorenz gauge and is wavelike (and hence its
curvature $F_\omega = F_{\omega'}$ is wavelike). -/
theorem cor_5_3_via_gauge_mink {f₁ f₂ fb₁ fb₂ u : C2 → ℂ}
    (hf₁ : ContDiff ℝ 3 f₁) (hf₂ : ContDiff ℝ 3 f₂)
    (hfb₁ : ContDiff ℝ 3 fb₁) (hfb₂ : ContDiff ℝ 3 fb₂)
    (hu : ContDiff ℝ 3 u)
    (hmax : IsMinkVacuumMaxwell (curvatureForm f₁ f₂ fb₁ fb₂))
    (hwave : ∀ z : C2, dAlembert u z =
      codiffMink1 (complexPotentialForm f₁ f₂ fb₁ fb₂) z) :
    let f₁' : C2 → ℂ := fun y ↦ f₁ y + del1 u y
    let f₂' : C2 → ℂ := fun y ↦ f₂ y + del2 u y
    let fb₁' : C2 → ℂ := fun y ↦ fb₁ y + delBar1 u y
    let fb₂' : C2 → ℂ := fun y ↦ fb₂ y + delBar2 u y
    IsMinkLorenzGauge (complexPotentialForm f₁' f₂' fb₁' fb₂') ∧
    IsWavelikePotential f₁' f₂' fb₁' fb₂' := by
  intro f₁' f₂' fb₁' fb₂'
  have c1_2 : ContDiff ℝ 2 f₁ := hf₁.of_le (by norm_num)
  have c2_2 : ContDiff ℝ 2 f₂ := hf₂.of_le (by norm_num)
  have cb1_2 : ContDiff ℝ 2 fb₁ := hfb₁.of_le (by norm_num)
  have cb2_2 : ContDiff ℝ 2 fb₂ := hfb₂.of_le (by norm_num)
  have cu_2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have c1' : ContDiff ℝ 2 f₁' := c1_2.add (contDiff_del1 hu)
  have c2' : ContDiff ℝ 2 f₂' := c2_2.add (contDiff_del2 hu)
  have cb1' : ContDiff ℝ 2 fb₁' := cb1_2.add (contDiff_delBar1 hu)
  have cb2' : ContDiff ℝ 2 fb₂' := cb2_2.add (contDiff_delBar2 hu)
  have hlz : IsMinkLorenzGauge (complexPotentialForm f₁' f₂' fb₁' fb₂') := by
    refine ⟨0, fun z ↦ ?_⟩
    rw [(gauge2_mink (c1_2.differentiable two_ne_zero) (c2_2.differentiable two_ne_zero)
      (cb1_2.differentiable two_ne_zero) (cb2_2.differentiable two_ne_zero) cu_2 z).2,
      hwave z, sub_self]
  have hcurv' : curvatureForm f₁' f₂' fb₁' fb₂' = curvatureForm f₁ f₂ fb₁ fb₂ :=
    (gauge_transform_curvatureForm (c1_2.differentiable two_ne_zero)
      (c2_2.differentiable two_ne_zero) (cb1_2.differentiable two_ne_zero)
      (cb2_2.differentiable two_ne_zero) cu_2).2
  have hmax' : IsMinkVacuumMaxwell (curvatureForm f₁' f₂' fb₁' fb₂') := hcurv' ▸ hmax
  exact ⟨hlz, ((cor_5_2_mink c1' c2' cb1' cb2' hmax').1).mp hlz⟩

end GaugeInvarianceAndCorollary53

end

end Papers.arxiv_2101_09534
