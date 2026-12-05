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

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Papers.arxiv_2101_09534.Maxwell
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Section 4.2 (Part 1): Minkowski Hodge Dual, Self-Duality, and $d\star_{\mathrm{Mink}} F_\omega$

This module formalizes the first half of Section 4.2 of Sachin Munshi and Rongwei Yang,
*Maxwell's Equations in Complex Variables* (`arXiv:2101.09534`, lines 757–807):

1. **Wavelike potentials and curvature fields (Definition 4.9, lines 757–762)**:
   - `IsWavelikePotential` ($\Box f_j = \Box f_{\bar{j}} = 0$) and `IsWavelikeCurvature`
     ($\Box F_{12} = \Box F_{\bar{1}\bar{2}} = \Box F_{j\bar{k}} = 0$).
   - Commutation of $\Box$ with $\partial_j, \bar{\partial}_j$ on $C^3$ functions and wave
     propagation for $F_\omega$, $\mathbf{E}$, and $\mathbf{B}$ when $\omega$ is wavelike.
2. **Minkowski Hodge Dual & Self-Duality (Equations (4.23)–(4.25), Corollary 4.10)**:
   - Explicit expansion of $\star_{\mathrm{Mink}} F_\omega$ (eq. (4.23)).
   - Component criteria for Minkowski self-duality $\star_{\mathrm{Mink}} F_\omega = i F_\omega$
     (eq. (4.24)) and anti-self-duality $\star_{\mathrm{Mink}} F_\omega = -i F_\omega$ (eq. (4.25)).
   - Corollary 4.10: for a Minkowski self-dual or anti-self-dual solution, $\langle \mathbf{E},
     \mathbf{B} \rangle = \mp 4i(|F_{1\bar{1}}|^2 + |F_{12}|^2 + |F_{1\bar{2}}|^2)$ has zero real
     part, and vanishes when $\omega$ is real.
3. **Minkowski Current Form (Equation (4.26))**:
   - Explicit formula `extDeriv_hodgeMink2_curvatureForm` for $d\star_{\mathrm{Mink}} F_\omega$
     (eq. (4.26)) and component characterization `isMinkVacuumMaxwell_curvatureForm_iff`.
-/

namespace Papers.arxiv_2101_09534

open scoped Manifold

@[expose] public section

/-! ### 1. Wavelike Potentials and Curvature Fields (Definition 4.9) -/

section Wavelike

/-- **Definition 4.9** (part 2): A complex potential $1$-form $\omega$ with coefficients
$f_1, f_2, f_{\bar{1}}, f_{\bar{2}}$ is **wavelike** if each coefficient is $M$-harmonic
($\Box f_j = \Box f_{\bar{j}} = 0$). -/
def IsWavelikePotential (f₁ f₂ fb₁ fb₂ : C2 → ℂ) : Prop :=
  IsMHarmonic f₁ ∧ IsMHarmonic f₂ ∧ IsMHarmonic fb₁ ∧ IsMHarmonic fb₂

/-- **Definition 4.9** (part 3): The curvature $2$-form $F_\omega$ is **wavelike** if its six
complex component functions $F_{12}, F_{\bar{1}\bar{2}}, F_{1\bar{1}}, F_{2\bar{2}}, F_{1\bar{2}},
F_{2\bar{1}}$ are all $M$-harmonic. -/
def IsWavelikeCurvature (f₁ f₂ fb₁ fb₂ : C2 → ℂ) : Prop :=
  IsMHarmonic (F12 f₁ f₂) ∧ IsMHarmonic (Fb1b2 fb₁ fb₂) ∧
  IsMHarmonic (F1b1 f₁ fb₁) ∧ IsMHarmonic (F2b2 f₂ fb₂) ∧
  IsMHarmonic (F1b2 f₁ fb₂) ∧ IsMHarmonic (F2b1 f₂ fb₁)

private lemma dAlembert_fn_eq {f : C2 → ℂ} (hf : ContDiff ℝ 3 f) (z : C2) :
    ContDiff ℝ 2 f ∧
    ContDiffAt ℝ 2 (del1 f) z ∧
    ContDiffAt ℝ 2 (delBar1 f) z ∧
    ContDiffAt ℝ 2 (delBar2 f) z ∧
    dAlembert f =
      (fun y ↦ (2 : ℂ) * ((del1 (del1 f) y + delBar1 (delBar1 f) y) -
        (2 : ℂ) * del2 (delBar2 f) y)) ∧
    DifferentiableAt ℝ (fun y ↦ del1 (del1 f) y + delBar1 (delBar1 f) y) z ∧
    DifferentiableAt ℝ (fun y ↦ (2 : ℂ) * del2 (delBar2 f) y) z ∧
    DifferentiableAt ℝ
      (fun y ↦ (del1 (del1 f) y + delBar1 (delBar1 f) y) - (2 : ℂ) * del2 (delBar2 f) y) z := by
  have c1 := (contDiff_del1 hf).contDiffAt (x := z)
  have cb1 := (contDiff_delBar1 hf).contDiffAt (x := z)
  have cb2 := (contDiff_delBar2 hf).contDiffAt (x := z)
  have hg1 : DifferentiableAt ℝ (fun y ↦ del1 (del1 f) y + delBar1 (delBar1 f) y) z :=
    (differentiableAt_del1 c1).add (differentiableAt_delBar1 cb1)
  have hg2 : DifferentiableAt ℝ (fun y ↦ (2 : ℂ) * del2 (delBar2 f) y) z :=
    (differentiableAt_del2 cb2).const_smul (2 : ℂ)
  refine ⟨hf.of_le (by norm_num), c1, cb1, cb2, funext fun y ↦ ?_, hg1, hg2, hg1.sub hg2⟩
  rw [dAlembert_apply]

/-- Commutation of $\Box$ with $\partial_1$ on $C^3$ functions (line 761). -/
theorem dAlembert_del1 {f : C2 → ℂ} (hf : ContDiff ℝ 3 f) (z : C2) :
    dAlembert (del1 f) z = del1 (dAlembert f) z := by
  obtain ⟨hf2, c1, cb1, cb2, hfun, hg1, hg2, hg⟩ := dAlembert_fn_eq hf z
  rw [hfun,
    del1_const_smul (2 : ℂ) hg,
    del1_sub hg1 hg2,
    del1_add (differentiableAt_del1 c1) (differentiableAt_delBar1 cb1),
    del1_const_smul (2 : ℂ) (differentiableAt_del2 cb2),
    dAlembert_apply]
  have hb11 : delBar1 (del1 f) = del1 (delBar1 f) :=
    funext fun y ↦ (del1_delBar1_comm (hf2.contDiffAt (x := y))).symm
  have h1b2 : del1 (delBar2 f) = delBar2 (del1 f) :=
    funext fun y ↦ del1_delBar2_comm (hf2.contDiffAt (x := y))
  rw [hb11, ← del1_delBar1_comm cb1, del1_del2_comm cb2, h1b2]

/-- Commutation of $\Box$ with $\partial_2$ on $C^3$ functions (line 761). -/
theorem dAlembert_del2 {f : C2 → ℂ} (hf : ContDiff ℝ 3 f) (z : C2) :
    dAlembert (del2 f) z = del2 (dAlembert f) z := by
  obtain ⟨hf2, c1, cb1, cb2, hfun, hg1, hg2, hg⟩ := dAlembert_fn_eq hf z
  rw [hfun,
    del2_const_smul (2 : ℂ) hg,
    del2_sub hg1 hg2,
    del2_add (differentiableAt_del1 c1) (differentiableAt_delBar1 cb1),
    del2_const_smul (2 : ℂ) (differentiableAt_del2 cb2),
    dAlembert_apply]
  have h12 : del1 (del2 f) = del2 (del1 f) :=
    funext fun y ↦ del1_del2_comm (hf2.contDiffAt (x := y))
  have h2b1 : delBar1 (del2 f) = del2 (delBar1 f) :=
    funext fun y ↦ (del2_delBar1_comm (hf2.contDiffAt (x := y))).symm
  have h2b2 : delBar2 (del2 f) = del2 (delBar2 f) :=
    funext fun y ↦ (del2_delBar2_comm (hf2.contDiffAt (x := y))).symm
  rw [← del1_del2_comm c1, h12, h2b1, ← del2_delBar1_comm cb1, h2b2]

/-- Commutation of $\Box$ with $\bar{\partial}_1$ on $C^3$ functions. -/
theorem dAlembert_delBar1 {f : C2 → ℂ} (hf : ContDiff ℝ 3 f) (z : C2) :
    dAlembert (delBar1 f) z = delBar1 (dAlembert f) z := by
  obtain ⟨hf2, c1, cb1, cb2, hfun, hg1, hg2, hg⟩ := dAlembert_fn_eq hf z
  rw [hfun,
    delBar1_const_smul (2 : ℂ) hg,
    delBar1_sub hg1 hg2,
    delBar1_add (differentiableAt_del1 c1) (differentiableAt_delBar1 cb1),
    delBar1_const_smul (2 : ℂ) (differentiableAt_del2 cb2),
    dAlembert_apply]
  have h1b1 : del1 (delBar1 f) = delBar1 (del1 f) :=
    funext fun y ↦ del1_delBar1_comm (hf2.contDiffAt (x := y))
  have hb1b2 : delBar2 (delBar1 f) = delBar1 (delBar2 f) :=
    funext fun y ↦ (delBar1_delBar2_comm (hf2.contDiffAt (x := y))).symm
  rw [← del1_delBar1_comm c1, h1b1, ← del2_delBar1_comm cb2, hb1b2]

/-- Commutation of $\Box$ with $\bar{\partial}_2$ on $C^3$ functions. -/
theorem dAlembert_delBar2 {f : C2 → ℂ} (hf : ContDiff ℝ 3 f) (z : C2) :
    dAlembert (delBar2 f) z = delBar2 (dAlembert f) z := by
  obtain ⟨hf2, c1, cb1, cb2, hfun, hg1, hg2, hg⟩ := dAlembert_fn_eq hf z
  rw [hfun,
    delBar2_const_smul (2 : ℂ) hg,
    delBar2_sub hg1 hg2,
    delBar2_add (differentiableAt_del1 c1) (differentiableAt_delBar1 cb1),
    delBar2_const_smul (2 : ℂ) (differentiableAt_del2 cb2),
    dAlembert_apply]
  have h1b2 : del1 (delBar2 f) = delBar2 (del1 f) :=
    funext fun y ↦ del1_delBar2_comm (hf2.contDiffAt (x := y))
  have hb1b2 : delBar1 (delBar2 f) = delBar2 (delBar1 f) :=
    funext fun y ↦ delBar1_delBar2_comm (hf2.contDiffAt (x := y))
  rw [← del1_delBar2_comm c1, h1b2, ← delBar1_delBar2_comm cb1, hb1b2, ← del2_delBar2_comm cb2]

theorem dAlembert_sub {f g : C2 → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (z : C2) :
    dAlembert (fun y ↦ f y - g y) z = dAlembert f z - dAlembert g z := by
  have c1 := hf.contDiffAt (x := z)
  have c2 := hg.contDiffAt (x := z)
  rw [dAlembert_apply, dAlembert_apply, dAlembert_apply]
  have h1 : del1 (fun y ↦ f y - g y) = fun y ↦ del1 f y - del1 g y :=
    funext fun y ↦ del1_sub (hf.differentiable two_ne_zero y) (hg.differentiable two_ne_zero y)
  have hb1 : delBar1 (fun y ↦ f y - g y) = fun y ↦ delBar1 f y - delBar1 g y :=
    funext fun y ↦ delBar1_sub (hf.differentiable two_ne_zero y) (hg.differentiable two_ne_zero y)
  have hb2 : delBar2 (fun y ↦ f y - g y) = fun y ↦ delBar2 f y - delBar2 g y :=
    funext fun y ↦ delBar2_sub (hf.differentiable two_ne_zero y) (hg.differentiable two_ne_zero y)
  rw [h1, hb1, hb2,
    del1_sub (differentiableAt_del1 c1) (differentiableAt_del1 c2),
    delBar1_sub (differentiableAt_delBar1 c1) (differentiableAt_delBar1 c2),
    del2_sub (differentiableAt_delBar2 c1) (differentiableAt_delBar2 c2)]
  ring

private theorem dAlembert_add {f g : C2 → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (z : C2) :
    dAlembert (fun y ↦ f y + g y) z = dAlembert f z + dAlembert g z := by
  have c1 := hf.contDiffAt (x := z)
  have c2 := hg.contDiffAt (x := z)
  rw [dAlembert_apply, dAlembert_apply, dAlembert_apply]
  have h1 : del1 (fun y ↦ f y + g y) = fun y ↦ del1 f y + del1 g y :=
    funext fun y ↦ del1_add (hf.differentiable two_ne_zero y) (hg.differentiable two_ne_zero y)
  have hb1 : delBar1 (fun y ↦ f y + g y) = fun y ↦ delBar1 f y + delBar1 g y :=
    funext fun y ↦ delBar1_add (hf.differentiable two_ne_zero y) (hg.differentiable two_ne_zero y)
  have hb2 : delBar2 (fun y ↦ f y + g y) = fun y ↦ delBar2 f y + delBar2 g y :=
    funext fun y ↦ delBar2_add (hf.differentiable two_ne_zero y) (hg.differentiable two_ne_zero y)
  rw [h1, hb1, hb2,
    del1_add (differentiableAt_del1 c1) (differentiableAt_del1 c2),
    delBar1_add (differentiableAt_delBar1 c1) (differentiableAt_delBar1 c2),
    del2_add (differentiableAt_delBar2 c1) (differentiableAt_delBar2 c2)]
  ring

theorem dAlembert_const_smul (c : ℂ) {f : C2 → ℂ} (hf : ContDiff ℝ 2 f) (z : C2) :
    dAlembert (fun y ↦ c * f y) z = c * dAlembert f z := by
  have c1 := hf.contDiffAt (x := z)
  rw [dAlembert_apply, dAlembert_apply]
  have h1 : del1 (fun y ↦ c * f y) = fun y ↦ c * del1 f y :=
    funext fun y ↦ del1_const_smul c (hf.differentiable two_ne_zero y)
  have hb1 : delBar1 (fun y ↦ c * f y) = fun y ↦ c * delBar1 f y :=
    funext fun y ↦ delBar1_const_smul c (hf.differentiable two_ne_zero y)
  have hb2 : delBar2 (fun y ↦ c * f y) = fun y ↦ c * delBar2 f y :=
    funext fun y ↦ delBar2_const_smul c (hf.differentiable two_ne_zero y)
  rw [h1, hb1, hb2,
    del1_const_smul c (differentiableAt_del1 c1),
    delBar1_const_smul c (differentiableAt_delBar1 c1),
    del2_const_smul c (differentiableAt_delBar2 c1)]
  ring

/-- **Section 4.2 (lines 760–762)**: If $\omega$ is a $C^3$ wavelike potential, then its
curvature $F_\omega$ is wavelike, and all components of $\mathbf{E}$ and $\mathbf{B}$ are
$M$-harmonic ($\Box E_j = \Box B_j = 0$). -/
theorem isWavelikeCurvature_of_isWavelikePotential {f₁ f₂ fb₁ fb₂ : C2 → ℂ}
    (hf₁ : ContDiff ℝ 3 f₁) (hf₂ : ContDiff ℝ 3 f₂)
    (hfb₁ : ContDiff ℝ 3 fb₁) (hfb₂ : ContDiff ℝ 3 fb₂)
    (hw : IsWavelikePotential f₁ f₂ fb₁ fb₂) :
    IsWavelikeCurvature f₁ f₂ fb₁ fb₂ ∧
    (∀ i : Fin 3, IsMHarmonic (fun z ↦ electricField f₁ f₂ fb₁ fb₂ z i)) ∧
    (∀ i : Fin 3, IsMHarmonic (fun z ↦ magneticField f₁ f₂ fb₁ fb₂ z i)) := by
  have h01 : dAlembert f₁ = fun _ ↦ (0 : ℂ) := funext hw.1
  have h02 : dAlembert f₂ = fun _ ↦ (0 : ℂ) := funext hw.2.1
  have h0b1 : dAlembert fb₁ = fun _ ↦ (0 : ℂ) := funext hw.2.2.1
  have h0b2 : dAlembert fb₂ = fun _ ↦ (0 : ℂ) := funext hw.2.2.2
  have w12 : IsMHarmonic (F12 f₁ f₂) := fun z ↦ by
    change dAlembert (fun y ↦ del1 f₂ y - del2 f₁ y) z = 0
    rw [dAlembert_sub (contDiff_del1 hf₂) (contDiff_del2 hf₁) z,
      dAlembert_del1 hf₂ z, dAlembert_del2 hf₁ z, h02, h01, del1_const, del2_const, sub_self]
  have wb12 : IsMHarmonic (Fb1b2 fb₁ fb₂) := fun z ↦ by
    change dAlembert (fun y ↦ delBar1 fb₂ y - delBar2 fb₁ y) z = 0
    rw [dAlembert_sub (contDiff_delBar1 hfb₂) (contDiff_delBar2 hfb₁) z,
      dAlembert_delBar1 hfb₂ z, dAlembert_delBar2 hfb₁ z, h0b2, h0b1,
      delBar1_const, delBar2_const, sub_self]
  have w1b1 : IsMHarmonic (F1b1 f₁ fb₁) := fun z ↦ by
    change dAlembert (fun y ↦ del1 fb₁ y - delBar1 f₁ y) z = 0
    rw [dAlembert_sub (contDiff_del1 hfb₁) (contDiff_delBar1 hf₁) z,
      dAlembert_del1 hfb₁ z, dAlembert_delBar1 hf₁ z, h0b1, h01,
      del1_const, delBar1_const, sub_self]
  have w2b2 : IsMHarmonic (F2b2 f₂ fb₂) := fun z ↦ by
    change dAlembert (fun y ↦ del2 fb₂ y - delBar2 f₂ y) z = 0
    rw [dAlembert_sub (contDiff_del2 hfb₂) (contDiff_delBar2 hf₂) z,
      dAlembert_del2 hfb₂ z, dAlembert_delBar2 hf₂ z, h0b2, h02,
      del2_const, delBar2_const, sub_self]
  have w1b2 : IsMHarmonic (F1b2 f₁ fb₂) := fun z ↦ by
    change dAlembert (fun y ↦ del1 fb₂ y - delBar2 f₁ y) z = 0
    rw [dAlembert_sub (contDiff_del1 hfb₂) (contDiff_delBar2 hf₁) z,
      dAlembert_del1 hfb₂ z, dAlembert_delBar2 hf₁ z, h0b2, h01,
      del1_const, delBar2_const, sub_self]
  have w2b1 : IsMHarmonic (F2b1 f₂ fb₁) := fun z ↦ by
    change dAlembert (fun y ↦ del2 fb₁ y - delBar1 f₂ y) z = 0
    rw [dAlembert_sub (contDiff_del2 hfb₁) (contDiff_delBar1 hf₂) z,
      dAlembert_del2 hfb₁ z, dAlembert_delBar1 hf₂ z, h0b1, h02,
      del2_const, delBar1_const, sub_self]
  have c12 : ContDiff ℝ 2 (F12 f₁ f₂) := (contDiff_del1 hf₂).sub (contDiff_del2 hf₁)
  have cb12 : ContDiff ℝ 2 (Fb1b2 fb₁ fb₂) := (contDiff_delBar1 hfb₂).sub (contDiff_delBar2 hfb₁)
  have c1b1 : ContDiff ℝ 2 (F1b1 f₁ fb₁) := (contDiff_del1 hfb₁).sub (contDiff_delBar1 hf₁)
  have c2b2 : ContDiff ℝ 2 (F2b2 f₂ fb₂) := (contDiff_del2 hfb₂).sub (contDiff_delBar2 hf₂)
  have c1b2 : ContDiff ℝ 2 (F1b2 f₁ fb₂) := (contDiff_del1 hfb₂).sub (contDiff_delBar2 hf₁)
  have c2b1 : ContDiff ℝ 2 (F2b1 f₂ fb₁) := (contDiff_del2 hfb₁).sub (contDiff_delBar1 hf₂)
  refine ⟨⟨w12, wb12, w1b1, w2b2, w1b2, w2b1⟩, fun i z ↦ ?_, fun i z ↦ ?_⟩
  · fin_cases i
    · change dAlembert (fun y ↦ 2 * Complex.I * F1b1 f₁ fb₁ y) z = 0
      rw [dAlembert_const_smul (2 * Complex.I) c1b1 z, w1b1 z, mul_zero]
    · change dAlembert (fun y ↦ -(F12 f₁ f₂ y + Fb1b2 fb₁ fb₂ y +
        F1b2 f₁ fb₂ y - F2b1 f₂ fb₁ y)) z = 0
      have hneg : (fun y ↦ -(F12 f₁ f₂ y + Fb1b2 fb₁ fb₂ y + F1b2 f₁ fb₂ y - F2b1 f₂ fb₁ y)) =
          fun y ↦ (-1 : ℂ) * (F12 f₁ f₂ y + Fb1b2 fb₁ fb₂ y + F1b2 f₁ fb₂ y - F2b1 f₂ fb₁ y) := by
        ext y; ring
      rw [hneg, dAlembert_const_smul (-1) (((c12.add cb12).add c1b2).sub c2b1) z,
        dAlembert_sub ((c12.add cb12).add c1b2) c2b1 z,
        dAlembert_add (c12.add cb12) c1b2 z, dAlembert_add c12 cb12 z,
        w12 z, wb12 z, w1b2 z, w2b1 z]
      ring
    · change dAlembert (fun y ↦ -Complex.I * (F12 f₁ f₂ y - Fb1b2 fb₁ fb₂ y -
        F1b2 f₁ fb₂ y - F2b1 f₂ fb₁ y)) z = 0
      rw [dAlembert_const_smul (-Complex.I) (((c12.sub cb12).sub c1b2).sub c2b1) z,
        dAlembert_sub ((c12.sub cb12).sub c1b2) c2b1 z,
        dAlembert_sub (c12.sub cb12) c1b2 z, dAlembert_sub c12 cb12 z,
        w12 z, wb12 z, w1b2 z, w2b1 z]
      ring
  · fin_cases i
    · change dAlembert (fun y ↦ 2 * Complex.I * F2b2 f₂ fb₂ y) z = 0
      rw [dAlembert_const_smul (2 * Complex.I) c2b2 z, w2b2 z, mul_zero]
    · change dAlembert (fun y ↦ -F12 f₁ f₂ y - Fb1b2 fb₁ fb₂ y +
        F1b2 f₁ fb₂ y - F2b1 f₂ fb₁ y) z = 0
      have hneg1 : ContDiff ℝ 2 (fun y ↦ (-1 : ℂ) * F12 f₁ f₂ y) := c12.const_smul (-1 : ℂ)
      have h12b : ContDiff ℝ 2 (fun y ↦ (-1 : ℂ) * F12 f₁ f₂ y - Fb1b2 fb₁ fb₂ y) :=
        hneg1.sub cb12
      have h34 : ContDiff ℝ 2 (fun y ↦ F1b2 f₁ fb₂ y - F2b1 f₂ fb₁ y) := c1b2.sub c2b1
      have hneg : (fun y ↦ -F12 f₁ f₂ y - Fb1b2 fb₁ fb₂ y + F1b2 f₁ fb₂ y - F2b1 f₂ fb₁ y) =
          fun y ↦ ((-1 : ℂ) * F12 f₁ f₂ y - Fb1b2 fb₁ fb₂ y) +
            (F1b2 f₁ fb₂ y - F2b1 f₂ fb₁ y) := by
        ext y; ring
      rw [hneg, dAlembert_add h12b h34 z,
        dAlembert_sub hneg1 cb12 z,
        dAlembert_const_smul (-1 : ℂ) c12 z,
        dAlembert_sub c1b2 c2b1 z,
        w12 z, wb12 z, w1b2 z, w2b1 z]
      ring
    · change dAlembert (fun y ↦ -Complex.I * (F12 f₁ f₂ y - Fb1b2 fb₁ fb₂ y +
        F1b2 f₁ fb₂ y + F2b1 f₂ fb₁ y)) z = 0
      rw [dAlembert_const_smul (-Complex.I) (((c12.sub cb12).add c1b2).add c2b1) z,
        dAlembert_add ((c12.sub cb12).add c1b2) c2b1 z,
        dAlembert_add (c12.sub cb12) c1b2 z, dAlembert_sub c12 cb12 z,
        w12 z, wb12 z, w1b2 z, w2b1 z]
      ring

end Wavelike

/-! ### 2. Minkowski Hodge Dual, Self-Duality, and Corollary 4.10 (Eqs. (4.23)–(4.25)) -/

section MinkowskiSelfDuality

/-- **Equation (4.23)**: Minkowski Hodge dual of the curvature $2$-form $F_\omega$:
$\star_{\mathrm{Mink}} F_\omega =
(\bar{\partial}_1 f_{\bar{2}} - \bar{\partial}_2 f_{\bar{1}})\,dz_1\wedge d\bar{z}_2 +
(\partial_2 f_1 - \partial_1 f_2)\,dz_2\wedge d\bar{z}_1 +
(\partial_2 f_{\bar{1}} - \bar{\partial}_1 f_2)\,dz_1\wedge dz_2 +
(\bar{\partial}_2 f_1 - \partial_1 f_{\bar{2}})\,d\bar{z}_1\wedge d\bar{z}_2 +
(\partial_2 f_{\bar{2}} - \bar{\partial}_2 f_2)\,dz_1\wedge d\bar{z}_1 +
(\bar{\partial}_1 f_1 - \partial_1 f_{\bar{1}})\,dz_2\wedge d\bar{z}_2$. -/
theorem hodgeMink2_curvatureForm (f₁ f₂ fb₁ fb₂ : C2 → ℂ) (z : C2) :
    hodgeMink2 (curvatureForm f₁ f₂ fb₁ fb₂ z) =
      Fb1b2 fb₁ fb₂ z • dz1_dzBar2 -
      F12 f₁ f₂ z • dz2_dzBar1 +
      F2b1 f₂ fb₁ z • dz1_dz2 -
      F1b2 f₁ fb₂ z • dzBar1_dzBar2 +
      F2b2 f₂ fb₂ z • dz1_dzBar1 -
      F1b1 f₁ fb₁ z • dz2_dzBar2 := by
  rw [curvatureForm_def, hodgeMink2_basis]
  module

/-- **Equation (4.24)**: In the Minkowski metric, $F_\omega$ is self-dual
($\star_{\mathrm{Mink}} F_\omega = i F_\omega$) at $z$ if and only if
$\partial_2 f_{\bar{1}} - \bar{\partial}_1 f_2 = i(\partial_1 f_2 - \partial_2 f_1)$,
$\bar{\partial}_1 f_{\bar{2}} - \bar{\partial}_2 f_{\bar{1}} =
i(\partial_1 f_{\bar{2}} - \bar{\partial}_2 f_1)$, and
$\partial_2 f_{\bar{2}} - \bar{\partial}_2 f_2 =
i(\partial_1 f_{\bar{1}} - \bar{\partial}_1 f_1)$. -/
theorem isMinkSelfDual2_curvatureForm_iff (f₁ f₂ fb₁ fb₂ : C2 → ℂ) (z : C2) :
    IsMinkSelfDual2 (curvatureForm f₁ f₂ fb₁ fb₂ z) ↔
      del2 fb₁ z - delBar1 f₂ z = Complex.I * (del1 f₂ z - del2 f₁ z) ∧
      delBar1 fb₂ z - delBar2 fb₁ z = Complex.I * (del1 fb₂ z - delBar2 f₁ z) ∧
      del2 fb₂ z - delBar2 f₂ z = Complex.I * (del1 fb₁ z - delBar1 f₁ z) := by
  rw [curvatureForm_def, isMinkSelfDual2_basis_iff,
    F2b1_def, F12_def, Fb1b2_def, F1b2_def, F2b2_def, F1b1_def]
  tauto

/-- **Equation (4.25)**: In the Minkowski metric, $F_\omega$ is anti-self-dual
($\star_{\mathrm{Mink}} F_\omega = -i F_\omega$) at $z$ if and only if
$\partial_2 f_{\bar{1}} - \bar{\partial}_1 f_2 = -i(\partial_1 f_2 - \partial_2 f_1)$,
$\bar{\partial}_1 f_{\bar{2}} - \bar{\partial}_2 f_{\bar{1}} =
-i(\partial_1 f_{\bar{2}} - \bar{\partial}_2 f_1)$, and
$\partial_2 f_{\bar{2}} - \bar{\partial}_2 f_2 =
-i(\partial_1 f_{\bar{1}} - \bar{\partial}_1 f_1)$. -/
theorem isMinkAntiSelfDual2_curvatureForm_iff (f₁ f₂ fb₁ fb₂ : C2 → ℂ) (z : C2) :
    IsMinkAntiSelfDual2 (curvatureForm f₁ f₂ fb₁ fb₂ z) ↔
      del2 fb₁ z - delBar1 f₂ z = -Complex.I * (del1 f₂ z - del2 f₁ z) ∧
      delBar1 fb₂ z - delBar2 fb₁ z = -Complex.I * (del1 fb₂ z - delBar2 f₁ z) ∧
      del2 fb₂ z - delBar2 f₂ z = -Complex.I * (del1 fb₁ z - delBar1 f₁ z) := by
  rw [curvatureForm_def, isMinkAntiSelfDual2_basis_iff,
    F2b1_def, F12_def, Fb1b2_def, F1b2_def, F2b2_def, F1b1_def]
  tauto

/-- **Corollary 4.10** (self-dual case): If $F_\omega$ is Minkowski self-dual at $z$, then
$\langle \mathbf{E}, \mathbf{B} \rangle =
-4i(|F_{1\bar{1}}|^2 + |F_{12}|^2 + |F_{1\bar{2}}|^2)$, which is either $0$ or purely
imaginary (`re = 0`). -/
theorem cor_4_10_selfDual {f₁ f₂ fb₁ fb₂ : C2 → ℂ} {z : C2}
    (hsd : IsMinkSelfDual2 (curvatureForm f₁ f₂ fb₁ fb₂ z)) :
    ebInner (electricField f₁ f₂ fb₁ fb₂ z) (magneticField f₁ f₂ fb₁ fb₂ z) =
      -4 * Complex.I * ((Complex.normSq (F1b1 f₁ fb₁ z) + Complex.normSq (F12 f₁ f₂ z) +
        Complex.normSq (F1b2 f₁ fb₂ z) : ℝ) : ℂ) ∧
    (ebInner (electricField f₁ f₂ fb₁ fb₂ z) (magneticField f₁ f₂ fb₁ fb₂ z)).re = 0 := by
  obtain ⟨h21, hb12, h22⟩ := (isMinkSelfDual2_curvatureForm_iff f₁ f₂ fb₁ fb₂ z).mp hsd
  have h21' : F2b1 f₂ fb₁ z = Complex.I * F12 f₁ f₂ z := h21
  have hb12' : Fb1b2 fb₁ fb₂ z = Complex.I * F1b2 f₁ fb₂ z := hb12
  have h22' : F2b2 f₂ fb₂ z = Complex.I * F1b1 f₁ fb₁ z := h22
  have hinner : ebInner (electricField f₁ f₂ fb₁ fb₂ z) (magneticField f₁ f₂ fb₁ fb₂ z) =
      -4 * Complex.I * ((Complex.normSq (F1b1 f₁ fb₁ z) + Complex.normSq (F12 f₁ f₂ z) +
        Complex.normSq (F1b2 f₁ fb₂ z) : ℝ) : ℂ) := by
    rw [ebInner_eq, h21', hb12', h22']
    simp only [Complex.ofReal_add, Complex.normSq_eq_conj_mul_self,
      starRingEnd_apply, star_add, star_sub, star_mul]
    rw [Complex.star_def, Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq]
    ring
  refine ⟨hinner, ?_⟩
  rw [hinner]
  simp

/-- **Corollary 4.10** (anti-self-dual case): If $F_\omega$ is Minkowski anti-self-dual at $z$,
then $\langle \mathbf{E}, \mathbf{B} \rangle =
4i(|F_{1\bar{1}}|^2 + |F_{12}|^2 + |F_{1\bar{2}}|^2)$, which is either $0$ or purely
imaginary (`re = 0`). -/
theorem cor_4_10_antiSelfDual {f₁ f₂ fb₁ fb₂ : C2 → ℂ} {z : C2}
    (hasd : IsMinkAntiSelfDual2 (curvatureForm f₁ f₂ fb₁ fb₂ z)) :
    ebInner (electricField f₁ f₂ fb₁ fb₂ z) (magneticField f₁ f₂ fb₁ fb₂ z) =
      4 * Complex.I * ((Complex.normSq (F1b1 f₁ fb₁ z) + Complex.normSq (F12 f₁ f₂ z) +
        Complex.normSq (F1b2 f₁ fb₂ z) : ℝ) : ℂ) ∧
    (ebInner (electricField f₁ f₂ fb₁ fb₂ z) (magneticField f₁ f₂ fb₁ fb₂ z)).re = 0 := by
  obtain ⟨h21, hb12, h22⟩ := (isMinkAntiSelfDual2_curvatureForm_iff f₁ f₂ fb₁ fb₂ z).mp hasd
  have h21' : F2b1 f₂ fb₁ z = -Complex.I * F12 f₁ f₂ z := h21
  have hb12' : Fb1b2 fb₁ fb₂ z = -Complex.I * F1b2 f₁ fb₂ z := hb12
  have h22' : F2b2 f₂ fb₂ z = -Complex.I * F1b1 f₁ fb₁ z := h22
  have hinner : ebInner (electricField f₁ f₂ fb₁ fb₂ z) (magneticField f₁ f₂ fb₁ fb₂ z) =
      4 * Complex.I * ((Complex.normSq (F1b1 f₁ fb₁ z) + Complex.normSq (F12 f₁ f₂ z) +
        Complex.normSq (F1b2 f₁ fb₂ z) : ℝ) : ℂ) := by
    rw [ebInner_eq, h21', hb12', h22']
    simp only [Complex.ofReal_add, Complex.normSq_eq_conj_mul_self,
      starRingEnd_apply, star_add, star_sub, star_mul, star_neg]
    rw [Complex.star_def, Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq]
    ring
  refine ⟨hinner, ?_⟩
  rw [hinner]
  simp

/-- **Corollary 4.10** (real potential case): If $\omega$ is a real Minkowski self-dual or
anti-self-dual solution ($f_{\bar{j}} = \overline{f_j}$, $j = 1, 2$), then
$\langle \mathbf{E}, \mathbf{B} \rangle = 0$. -/
theorem cor_4_10_real {f₁ f₂ fb₁ fb₂ : C2 → ℂ}
    (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂)
    (hreal : IsRealPotential f₁ f₂ fb₁ fb₂) {z : C2}
    (hsd : IsMinkSelfDual2 (curvatureForm f₁ f₂ fb₁ fb₂ z) ∨
      IsMinkAntiSelfDual2 (curvatureForm f₁ f₂ fb₁ fb₂ z)) :
    ebInner (electricField f₁ f₂ fb₁ fb₂ z) (magneticField f₁ f₂ fb₁ fb₂ z) = 0 := by
  have hre : (ebInner (electricField f₁ f₂ fb₁ fb₂ z) (magneticField f₁ f₂ fb₁ fb₂ z)).re = 0 := by
    rcases hsd with h1 | h2
    · exact (cor_4_10_selfDual h1).2
    · exact (cor_4_10_antiSelfDual h2).2
  obtain ⟨_, _, h11, h22⟩ := realPotential_curvature_symm hf₁ hf₂ hreal z
  have him : (ebInner (electricField f₁ f₂ fb₁ fb₂ z) (magneticField f₁ f₂ fb₁ fb₂ z)).im = 0 := by
    rw [ebInner_realPotential hf₁ hf₂ hreal z, h22]
    have hprod : F1b1 f₁ fb₁ z * -F2b2 f₂ fb₂ z =
        (((F1b1 f₁ fb₁ z).im * (F2b2 f₂ fb₂ z).im : ℝ) : ℂ) := by
      have hr1 : (F1b1 f₁ fb₁ z).re = 0 := by
        have := congr_arg Complex.re h11; simp at this; linarith
      have hr2 : (F2b2 f₂ fb₂ z).re = 0 := by
        have := congr_arg Complex.re h22; simp at this; linarith
      apply Complex.ext <;> simp [hr1, hr2]
    rw [hprod]
    simp
  exact Complex.ext hre him

end MinkowskiSelfDuality

/-! ### 3. Minkowski Current Form, Holomorphic Solutions, and Non-Wavelike Examples -/

section MinkowskiHolomorphicAndNonWavelike

private theorem extDeriv_formField_add {n : ℕ} {ω₁ ω₂ : FormFieldC2 n} {z : C2}
    (h₁ : DifferentiableAt ℝ ω₁ z) (h₂ : DifferentiableAt ℝ ω₂ z) :
    extDeriv (ω₁ + ω₂) z = extDeriv ω₁ z + extDeriv ω₂ z :=
  extDeriv_add h₁ h₂

private theorem extDeriv_formField_sub {n : ℕ} {ω₁ ω₂ : FormFieldC2 n} {z : C2}
    (h₁ : DifferentiableAt ℝ ω₁ z) (h₂ : DifferentiableAt ℝ ω₂ z) :
    extDeriv (ω₁ - ω₂) z = extDeriv ω₁ z - extDeriv ω₂ z := by
  have hsub : ω₁ - ω₂ = ω₁ + (-1 : ℂ) • ω₂ := by ext y v; simp; abel
  rw [hsub, extDeriv_add h₁ (h₂.const_smul (-1 : ℂ))]
  change extDeriv ω₁ z + extDeriv (fun y ↦ (-1 : ℂ) • ω₂ y) z = extDeriv ω₁ z - extDeriv ω₂ z
  rw [extDeriv_complex_smul (-1 : ℂ) h₂]
  ext v; simp; abel

private theorem diffAt_F12 {f₁ f₂ : C2 → ℂ} {z : C2}
    (hf₁ : ContDiffAt ℝ 2 f₁ z) (hf₂ : ContDiffAt ℝ 2 f₂ z) :
    DifferentiableAt ℝ (F12 f₁ f₂) z :=
  (differentiableAt_del1 hf₂).sub (differentiableAt_del2 hf₁)

private theorem diffAt_Fb1b2 {fb₁ fb₂ : C2 → ℂ} {z : C2}
    (hfb₁ : ContDiffAt ℝ 2 fb₁ z) (hfb₂ : ContDiffAt ℝ 2 fb₂ z) :
    DifferentiableAt ℝ (Fb1b2 fb₁ fb₂) z :=
  (differentiableAt_delBar1 hfb₂).sub (differentiableAt_delBar2 hfb₁)

private theorem diffAt_F1b1 {f₁ fb₁ : C2 → ℂ} {z : C2}
    (hf₁ : ContDiffAt ℝ 2 f₁ z) (hfb₁ : ContDiffAt ℝ 2 fb₁ z) :
    DifferentiableAt ℝ (F1b1 f₁ fb₁) z :=
  (differentiableAt_del1 hfb₁).sub (differentiableAt_delBar1 hf₁)

private theorem diffAt_F2b2 {f₂ fb₂ : C2 → ℂ} {z : C2}
    (hf₂ : ContDiffAt ℝ 2 f₂ z) (hfb₂ : ContDiffAt ℝ 2 fb₂ z) :
    DifferentiableAt ℝ (F2b2 f₂ fb₂) z :=
  (differentiableAt_del2 hfb₂).sub (differentiableAt_delBar2 hf₂)

private theorem diffAt_F1b2 {f₁ fb₂ : C2 → ℂ} {z : C2}
    (hf₁ : ContDiffAt ℝ 2 f₁ z) (hfb₂ : ContDiffAt ℝ 2 fb₂ z) :
    DifferentiableAt ℝ (F1b2 f₁ fb₂) z :=
  (differentiableAt_del1 hfb₂).sub (differentiableAt_delBar2 hf₁)

private theorem diffAt_F2b1 {f₂ fb₁ : C2 → ℂ} {z : C2}
    (hf₂ : ContDiffAt ℝ 2 f₂ z) (hfb₁ : ContDiffAt ℝ 2 fb₁ z) :
    DifferentiableAt ℝ (F2b1 f₂ fb₁) z :=
  (differentiableAt_del2 hfb₁).sub (differentiableAt_delBar1 hf₂)

private theorem extDeriv_basis2Form_smul {g : C2 → ℂ} {z : C2} (hg : DifferentiableAt ℝ g z)
    (α : FormC2 2) :
    extDeriv (fun y ↦ g y • α) z = wedge1 (delOp0 g z + delBarOp0 g z) α := by
  rw [extDeriv_complex_smul_const hg α, delOp0_apply, delBarOp0_apply,
    wedge1_add_left, wedge1_add_left, wedge1_add_left]
  simp only [wedge1_smul_left]
  module

/-- **Equation (4.26)**: Exterior derivative of $\star_{\mathrm{Mink}} F_\omega$ for $C^2$
potentials:
$d\star_{\mathrm{Mink}} F_\omega =
(\partial_1\partial_2 f_1 - (\partial_1^2 + \bar{\partial}_1^2 - \partial_2\bar{\partial}_2) f_2 +
\partial_2\bar{\partial}_1 f_{\bar{1}} - \partial_2^2 f_{\bar{2}})\,dz_1\wedge dz_2\wedge
d\bar{z}_1 +
(\partial_1\bar{\partial}_1 f_1 - \bar{\partial}_1\bar{\partial}_2 f_2 -
(\partial_1^2 - 2\partial_2\bar{\partial}_2) f_{\bar{1}} -
\partial_2\bar{\partial}_1 f_{\bar{2}})\,dz_1\wedge dz_2\wedge d\bar{z}_2 +
(\partial_1\bar{\partial}_2 f_1 - \bar{\partial}_2^2 f_2 + \bar{\partial}_1\bar{\partial}_2
f_{\bar{1}} - (\partial_1^2 + \bar{\partial}_1^2 - \partial_2\bar{\partial}_2)
f_{\bar{2}})\,dz_1\wedge d\bar{z}_1\wedge d\bar{z}_2 +
(-(\bar{\partial}_1^2 - 2\partial_2\bar{\partial}_2) f_1 - \partial_1\bar{\partial}_2 f_2 +
\partial_1\bar{\partial}_1 f_{\bar{1}} -
\partial_1\partial_2 f_{\bar{2}})\,dz_2\wedge d\bar{z}_1\wedge d\bar{z}_2$. -/
theorem extDeriv_hodgeMink2_curvatureForm {f₁ f₂ fb₁ fb₂ : C2 → ℂ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hfb₁ : ContDiff ℝ 2 fb₁) (hfb₂ : ContDiff ℝ 2 fb₂) (z : C2) :
    extDeriv (fun y ↦ hodgeMink2 (curvatureForm f₁ f₂ fb₁ fb₂ y)) z =
      (del1 (del2 f₁) z -
        (del1 (del1 f₂) z + delBar1 (delBar1 f₂) z - del2 (delBar2 f₂) z) +
        del2 (delBar1 fb₁) z - del2 (del2 fb₂) z) • dz1_dz2_dzBar1 +
      (del1 (delBar1 f₁) z - delBar1 (delBar2 f₂) z -
        (del1 (del1 fb₁) z - 2 * del2 (delBar2 fb₁) z) -
        del2 (delBar1 fb₂) z) • dz1_dz2_dzBar2 +
      (del1 (delBar2 f₁) z - delBar2 (delBar2 f₂) z + delBar1 (delBar2 fb₁) z -
        (del1 (del1 fb₂) z + delBar1 (delBar1 fb₂) z - del2 (delBar2 fb₂) z)) •
        dz1_dzBar1_dzBar2 +
      (-(delBar1 (delBar1 f₁) z - 2 * del2 (delBar2 f₁) z) - del1 (delBar2 f₂) z +
        del1 (delBar1 fb₁) z - del1 (del2 fb₂) z) • dz2_dzBar1_dzBar2 := by
  have c1 := hf₁.contDiffAt (x := z)
  have c2 := hf₂.contDiffAt (x := z)
  have cb1 := hfb₁.contDiffAt (x := z)
  have cb2 := hfb₂.contDiffAt (x := z)
  have d12 := diffAt_F12 c1 c2
  have db12 := diffAt_Fb1b2 cb1 cb2
  have d1b2 := diffAt_F1b2 c1 cb2
  have d2b1 := diffAt_F2b1 c2 cb1
  have d2b2 := diffAt_F2b2 c2 cb2
  have d1b1 := diffAt_F1b1 c1 cb1
  set t1 : FormFieldC2 2 := fun y ↦ Fb1b2 fb₁ fb₂ y • dz1_dzBar2
  set t2 : FormFieldC2 2 := fun y ↦ F12 f₁ f₂ y • dz2_dzBar1
  set t3 : FormFieldC2 2 := fun y ↦ F2b1 f₂ fb₁ y • dz1_dz2
  set t4 : FormFieldC2 2 := fun y ↦ F1b2 f₁ fb₂ y • dzBar1_dzBar2
  set t5 : FormFieldC2 2 := fun y ↦ F2b2 f₂ fb₂ y • dz1_dzBar1
  set t6 : FormFieldC2 2 := fun y ↦ F1b1 f₁ fb₁ y • dz2_dzBar2
  have ht1 : DifferentiableAt ℝ t1 z := db12.smul_const dz1_dzBar2
  have ht2 : DifferentiableAt ℝ t2 z := d12.smul_const dz2_dzBar1
  have ht3 : DifferentiableAt ℝ t3 z := d2b1.smul_const dz1_dz2
  have ht4 : DifferentiableAt ℝ t4 z := d1b2.smul_const dzBar1_dzBar2
  have ht5 : DifferentiableAt ℝ t5 z := d2b2.smul_const dz1_dzBar1
  have ht6 : DifferentiableAt ℝ t6 z := d1b1.smul_const dz2_dzBar2
  have hfun : (fun y ↦ hodgeMink2 (curvatureForm f₁ f₂ fb₁ fb₂ y)) =
      t1 - t2 + t3 - t4 + t5 - t6 :=
    funext (hodgeMink2_curvatureForm f₁ f₂ fb₁ fb₂)
  rw [hfun,
    extDeriv_formField_sub ((((ht1.sub ht2).add ht3).sub ht4).add ht5) ht6,
    extDeriv_formField_add (((ht1.sub ht2).add ht3).sub ht4) ht5,
    extDeriv_formField_sub ((ht1.sub ht2).add ht3) ht4,
    extDeriv_formField_add (ht1.sub ht2) ht3,
    extDeriv_formField_sub ht1 ht2]
  dsimp only [t1, t2, t3, t4, t5, t6]
  rw [extDeriv_basis2Form_smul db12, extDeriv_basis2Form_smul d12,
    extDeriv_basis2Form_smul d2b1, extDeriv_basis2Form_smul d1b2,
    extDeriv_basis2Form_smul d2b2, extDeriv_basis2Form_smul d1b1]
  simp only [delOp0_apply, delBarOp0_apply, wedge1_add_left, wedge1_smul_left,
    wedge1_dz1_dz12, wedge1_dz1_dz1b1, wedge1_dz1_dz1b2,
    wedge1_dz1_dz2b1, wedge1_dz1_dz2b2, wedge1_dz1_dzb1b2,
    wedge1_dz2_dz12, wedge1_dz2_dz1b1, wedge1_dz2_dz1b2,
    wedge1_dz2_dz2b1, wedge1_dz2_dz2b2, wedge1_dz2_dzb1b2,
    wedge1_dzb1_dz12, wedge1_dzb1_dz1b1, wedge1_dzb1_dz1b2,
    wedge1_dzb1_dz2b1, wedge1_dzb1_dz2b2, wedge1_dzb1_dzb1b2,
    wedge1_dzb2_dz12, wedge1_dzb2_dz1b1, wedge1_dzb2_dz1b2,
    wedge1_dzb2_dz2b1, wedge1_dzb2_dz2b2, wedge1_dzb2_dzb1b2,
    smul_zero, smul_neg, add_zero, zero_add]
  have h12_1 : del1 (F12 f₁ f₂) z = del1 (del1 f₂) z - del1 (del2 f₁) z :=
    del1_sub (differentiableAt_del1 c2) (differentiableAt_del2 c1)
  have h12_b2 : delBar2 (F12 f₁ f₂) z = delBar2 (del1 f₂) z - delBar2 (del2 f₁) z :=
    delBar2_sub (differentiableAt_del1 c2) (differentiableAt_del2 c1)
  have hb12_2 : del2 (Fb1b2 fb₁ fb₂) z = del2 (delBar1 fb₂) z - del2 (delBar2 fb₁) z :=
    del2_sub (differentiableAt_delBar1 cb2) (differentiableAt_delBar2 cb1)
  have hb12_b1 : delBar1 (Fb1b2 fb₁ fb₂) z = delBar1 (delBar1 fb₂) z - delBar1 (delBar2 fb₁) z :=
    delBar1_sub (differentiableAt_delBar1 cb2) (differentiableAt_delBar2 cb1)
  have h1b2_1 : del1 (F1b2 f₁ fb₂) z = del1 (del1 fb₂) z - del1 (delBar2 f₁) z :=
    del1_sub (differentiableAt_del1 cb2) (differentiableAt_delBar2 c1)
  have h1b2_2 : del2 (F1b2 f₁ fb₂) z = del2 (del1 fb₂) z - del2 (delBar2 f₁) z :=
    del2_sub (differentiableAt_del1 cb2) (differentiableAt_delBar2 c1)
  have h2b1_b1 : delBar1 (F2b1 f₂ fb₁) z = delBar1 (del2 fb₁) z - delBar1 (delBar1 f₂) z :=
    delBar1_sub (differentiableAt_del2 cb1) (differentiableAt_delBar1 c2)
  have h2b1_b2 : delBar2 (F2b1 f₂ fb₁) z = delBar2 (del2 fb₁) z - delBar2 (delBar1 f₂) z :=
    delBar2_sub (differentiableAt_del2 cb1) (differentiableAt_delBar1 c2)
  have h2b2_2 : del2 (F2b2 f₂ fb₂) z = del2 (del2 fb₂) z - del2 (delBar2 f₂) z :=
    del2_sub (differentiableAt_del2 cb2) (differentiableAt_delBar2 c2)
  have h2b2_b2 : delBar2 (F2b2 f₂ fb₂) z = delBar2 (del2 fb₂) z - delBar2 (delBar2 f₂) z :=
    delBar2_sub (differentiableAt_del2 cb2) (differentiableAt_delBar2 c2)
  have h1b1_1 : del1 (F1b1 f₁ fb₁) z = del1 (del1 fb₁) z - del1 (delBar1 f₁) z :=
    del1_sub (differentiableAt_del1 cb1) (differentiableAt_delBar1 c1)
  have h1b1_b1 : delBar1 (F1b1 f₁ fb₁) z = delBar1 (del1 fb₁) z - delBar1 (delBar1 f₁) z :=
    delBar1_sub (differentiableAt_del1 cb1) (differentiableAt_delBar1 c1)
  simp only [h12_1, h12_b2, hb12_2, hb12_b1, h1b2_1, h1b2_2, h2b1_b1, h2b1_b2,
    h2b2_2, h2b2_b2, h1b1_1, h1b1_b1,
    del1_del2_comm cb2, del2_delBar1_comm cb1, del2_delBar2_comm cb1, del2_delBar2_comm c1,
    del2_delBar2_comm c2, delBar1_delBar2_comm cb1, delBar1_delBar2_comm c2, del1_delBar1_comm c1,
    del1_delBar2_comm c1, del2_delBar2_comm cb2,
    del1_delBar2_comm c2, del2_delBar1_comm cb2, del1_delBar1_comm cb1]
  module

theorem contDiff_complexPotentialForm {f₁ f₂ fb₁ fb₂ : C2 → ℂ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hfb₁ : ContDiff ℝ 2 fb₁) (hfb₂ : ContDiff ℝ 2 fb₂) :
    ContDiff ℝ 2 (complexPotentialForm f₁ f₂ fb₁ fb₂) := by
  rw [complexPotentialForm_def]
  exact (((hf₁.smul contDiff_const).add (hf₂.smul contDiff_const)).add
    (hfb₁.smul contDiff_const)).add (hfb₂.smul contDiff_const)

theorem isMinkVacuumMaxwell_curvatureForm_iff {f₁ f₂ fb₁ fb₂ : C2 → ℂ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hfb₁ : ContDiff ℝ 2 fb₁) (hfb₂ : ContDiff ℝ 2 fb₂) :
    IsMinkVacuumMaxwell (curvatureForm f₁ f₂ fb₁ fb₂) ↔
      ∀ z : C2,
        del1 (del2 f₁) z -
          (del1 (del1 f₂) z + delBar1 (delBar1 f₂) z - del2 (delBar2 f₂) z) +
          del2 (delBar1 fb₁) z - del2 (del2 fb₂) z = 0 ∧
        del1 (delBar1 f₁) z - delBar1 (delBar2 f₂) z -
          (del1 (del1 fb₁) z - 2 * del2 (delBar2 fb₁) z) -
          del2 (delBar1 fb₂) z = 0 ∧
        del1 (delBar2 f₁) z - delBar2 (delBar2 f₂) z + delBar1 (delBar2 fb₁) z -
          (del1 (del1 fb₂) z + delBar1 (delBar1 fb₂) z - del2 (delBar2 fb₂) z) = 0 ∧
        -(delBar1 (delBar1 f₁) z - 2 * del2 (delBar2 f₁) z) - del1 (delBar2 f₂) z +
          del1 (delBar1 fb₁) z - del1 (del2 fb₂) z = 0 := by
  have hcurv : curvatureForm f₁ f₂ fb₁ fb₂ =
      extDeriv (complexPotentialForm f₁ f₂ fb₁ fb₂) :=
    funext fun z ↦ (extDeriv_complexPotentialForm (hf₁.differentiable two_ne_zero z)
      (hf₂.differentiable two_ne_zero z) (hfb₁.differentiable two_ne_zero z)
      (hfb₂.differentiable two_ne_zero z)).symm
  have hclosed : ∀ z : C2, extDeriv (curvatureForm f₁ f₂ fb₁ fb₂) z = 0 := fun z ↦ by
    rw [hcurv]
    exact extDeriv_extDeriv_apply
      ((contDiff_complexPotentialForm hf₁ hf₂ hfb₁ hfb₂).contDiffAt (x := z)) (by simp)
  have h0 : (0 : FormC2 1) = (0 : ℂ) • dz1Form + (0 : ℂ) • dz2Form +
      (0 : ℂ) • dzBar1Form + (0 : ℂ) • dzBar2Form := by module
  rw [isMinkVacuumMaxwell_iff, isMinkMaxwell_iff]
  refine ⟨fun ⟨_, hJ⟩ z ↦ ?_, fun h ↦ ⟨hclosed, fun z ↦ ?_⟩⟩
  · have hz := hJ z
    rw [extDeriv_hodgeMink2_curvatureForm hf₁ hf₂ hfb₁ hfb₂ z, hodgeMink3_basis, Pi.zero_apply,
      h0] at hz
    obtain ⟨c1, c2, cb1, cb2⟩ := basis_1form_inj hz
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (1 / 2 : ℂ) * c2
    · linear_combination (1 / 2 : ℂ) * cb1
    · linear_combination (1 / 2 : ℂ) * cb2
    · linear_combination (1 / 2 : ℂ) * c1
  · obtain ⟨h1, h2, h3, h4⟩ := h z
    rw [extDeriv_hodgeMink2_curvatureForm hf₁ hf₂ hfb₁ hfb₂ z, hodgeMink3_basis, h1, h2, h3, h4]
    simp

end MinkowskiHolomorphicAndNonWavelike

end

end Papers.arxiv_2101_09534
