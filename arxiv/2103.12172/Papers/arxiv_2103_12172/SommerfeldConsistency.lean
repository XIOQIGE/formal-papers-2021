module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan North, Semyon Tsynkov, Eli Turkel,
   "Non-iterative domain decomposition for the Helmholtz equation using the method of difference
   potentials", arXiv:2103.12172 (v1), https://arxiv.org/abs/2103.12172. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2103_12172.CompactScheme

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Sommerfeld Boundary Stencil Discrepancy Witness and Fourth-Order Consistency

This module establishes the boundary consistency analysis for the discrete auxiliary problem of the
Method of Difference Potentials under standard Lean axioms:
1. A smooth ($C^\infty$) standing-assumption-compliant witness `sommerfeldCounterexample` on
   $\Omega_0 = (-1.1, 1.1)^2$ with wavenumber $k = 13$ showing that the verbatim printed right
   Sommerfeld stencil `printedSommerfeldRightZ` converges as $h \to 0^+$ to $169 - 13 i \neq 0$.
2. $\mathcal{O}(h^4)$ truncation consistency of the repaired Britt--Tsynkov--Turkel fourth-order
   half-node Sommerfeld stencils `sommerfeldRight4Z` and `sommerfeldLeft4Z`.

## Main declarations

* `Papers.arxiv_2103_12172.auxOmegaY`, `Papers.arxiv_2103_12172.auxMuX`,
  `Papers.arxiv_2103_12172.auxRightMode`, `Papers.arxiv_2103_12172.auxLeftMode`,
  `Papers.arxiv_2103_12172.auxBlendX`, `Papers.arxiv_2103_12172.sommerfeldCounterexample`:
  smooth exact auxiliary-domain test function on $\Omega_0 = (-1.1, 1.1)^2$ for wavenumber $k = 13$.
* `Papers.arxiv_2103_12172.contDiff_sommerfeldCounterexample`,
  `Papers.arxiv_2103_12172.sommerfeldCounterexample_top_bottom_bc`,
  `Papers.arxiv_2103_12172.sommerfeldCounterexample_sommerfeld_bc`,
  `Papers.arxiv_2103_12172.sommerfeldCounterexample_source_zero_outer`:
  smoothness, exact Dirichlet and Sommerfeld boundary conditions, and outer-strip homogeneous
  Helmholtz PDE satisfaction of `sommerfeldCounterexample`.
* `Papers.arxiv_2103_12172.printedSommerfeldRightZ_tendsto_counterexample`,
  `Papers.arxiv_2103_12172.not_isBigO_printedSommerfeldRightZ_counterexample`:
  inconsistency of the verbatim printed right Sommerfeld boundary formula as $h \to 0^+$.
* `Papers.arxiv_2103_12172.sommerfeldRight4Z_isBigO`,
  `Papers.arxiv_2103_12172.sommerfeldLeft4Z_isBigO`:
  $\mathcal{O}(h^4)$ consistency of the fourth-order half-node Sommerfeld boundary stencils.

## Source correspondence

* `EvanNorth-elsevier.tex` (`arXiv:2103.12172v1`):
  * ``, ``, ``,
    ``, ``, ``
    (lines 439--486): continuous and discrete auxiliary problem boundary conditions.

## Formalization Notes

* In `arXiv:2103.12172v1`, `` and ``
  (lines 470--480), the leading term inside $\pm i k (\cdots)$ is printed as the difference
  quotient $(u_{M,n} - u_{M-1,n}) / h$ (and $(u_{1,n} - u_{0,n}) / h$) rather than the half-node
  average $u_{M - 1/2, n}$ (and $u_{1/2, n}$), and the higher-order tangential/wavenumber weights
  are printed as $-1/(6h)$, $-k^2 h / 24$, and $1/2$ rather than $+1/(24h)$, $+k^2 h / 24$, and
  $1/8$ from the cited Britt--Tsynkov--Turkel derivation. As $h \to 0^+$, the printed expression
  converges to $(\partial_x u \pm i k \partial_x u)$ rather than $(\partial_x u \pm i k u)$; for
  `sommerfeldCounterexample` ($k = 13$ on $\Omega_0 = (-1.1, 1.1)^2$), it converges at $(1.1, 0)$
  to $169 - 13 i \neq 0$, whereas `sommerfeldRight4Z` and `sommerfeldLeft4Z` are $\mathcal{O}(h^4)$.
-/

public section

open Filter Set
open scoped Asymptotics ContDiff InnerProductSpace Laplacian Matrix Topology

namespace Papers.arxiv_2103_12172

/-! ### 1. Standing-Assumption-Compliant Disproof Witness (`k = 13`, `Ω₀ = (-1.1, 1.1)²`) -/

/-- Vertical wavenumber $\omega_y = 5\pi / 11$ for the disproof witness on $(-1.1, 1.1)^2$. -/
noncomputable def auxOmegaY : ℝ := 5 * Real.pi / 11

/-- Definitional unfolding of `auxOmegaY`. -/
theorem auxOmegaY_def : auxOmegaY = 5 * Real.pi / 11 :=
  by rfl

/-- Horizontal wavenumber $\mu_x = \sqrt{13^2 - \omega_y^2}$ for the disproof witness. -/
noncomputable def auxMuX : ℝ := Real.sqrt (169 - auxOmegaY ^ 2)

/-- Definitional unfolding of `auxMuX`. -/
theorem auxMuX_def : auxMuX = Real.sqrt (169 - auxOmegaY ^ 2) :=
  by rfl

private lemma auxMuX_sq_pos : 0 < 169 - auxOmegaY ^ 2 := by
  have hpi : auxOmegaY < 2 := by
    dsimp [auxOmegaY]; linarith [Real.pi_lt_four]
  have h0 : 0 < auxOmegaY := by dsimp [auxOmegaY]; positivity
  nlinarith

private lemma auxMuX_pos : 0 < auxMuX := Real.sqrt_pos.mpr auxMuX_sq_pos

private lemma auxMuX_sq : auxMuX ^ 2 = 169 - auxOmegaY ^ 2 := Real.sq_sqrt auxMuX_sq_pos.le

/-- Right-side outgoing Helmholtz profile
$\cos(\mu_x (x - 1.1)) - (13 i / \mu_x) \sin(\mu_x (x - 1.1))$. -/
noncomputable def auxRightMode (x : ℝ) : ℂ :=
  (Real.cos (auxMuX * (x - 11 / 10)) : ℂ) -
    (Complex.I * 13 / (auxMuX : ℂ)) * (Real.sin (auxMuX * (x - 11 / 10)) : ℂ)

/-- Definitional unfolding of `auxRightMode`. -/
theorem auxRightMode_def (x : ℝ) :
    auxRightMode x =
      (Real.cos (auxMuX * (x - 11 / 10)) : ℂ) -
        (Complex.I * 13 / (auxMuX : ℂ)) * (Real.sin (auxMuX * (x - 11 / 10)) : ℂ) :=
  by rfl

/-- Left-side outgoing Helmholtz profile
$\cos(\mu_x (x + 1.1)) + (13 i / \mu_x) \sin(\mu_x (x + 1.1))$. -/
noncomputable def auxLeftMode (x : ℝ) : ℂ :=
  (Real.cos (auxMuX * (x + 11 / 10)) : ℂ) +
    (Complex.I * 13 / (auxMuX : ℂ)) * (Real.sin (auxMuX * (x + 11 / 10)) : ℂ)

/-- Definitional unfolding of `auxLeftMode`. -/
theorem auxLeftMode_def (x : ℝ) :
    auxLeftMode x =
      (Real.cos (auxMuX * (x + 11 / 10)) : ℂ) +
        (Complex.I * 13 / (auxMuX : ℂ)) * (Real.sin (auxMuX * (x + 11 / 10)) : ℂ) :=
  by rfl

/-- Smooth horizontal transition blending `auxLeftMode` on $x \le -0.5$ to `auxRightMode` on
$x \ge 0.5$. -/
noncomputable def auxBlendX (x : ℝ) : ℂ :=
  (1 - (Real.smoothTransition (x + 1 / 2) : ℂ)) * auxLeftMode x +
    (Real.smoothTransition (x + 1 / 2) : ℂ) * auxRightMode x

/-- Definitional unfolding of `auxBlendX`. -/
theorem auxBlendX_def (x : ℝ) :
    auxBlendX x =
      (1 - (Real.smoothTransition (x + 1 / 2) : ℂ)) * auxLeftMode x +
        (Real.smoothTransition (x + 1 / 2) : ℂ) * auxRightMode x :=
  by rfl

/-- Smooth ($C^\infty$) exact auxiliary-domain test function on $\Omega_0 = (-1.1, 1.1)^2$ for
wavenumber $k = 13$ satisfying homogeneous Dirichlet boundary conditions on $y = \pm 1.1$, exact
Sommerfeld boundary conditions $(\partial_x u \pm 13 i u)(\pm 1.1, y) = 0$ on $x = \pm 1.1$, and
vanishing source $g = \Delta u + 13^2 u = 0$ for $|x| \ge 0.6$ and on $\partial\Omega_0$. -/
noncomputable def sommerfeldCounterexample (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  auxBlendX (p 0) * (Real.cos (auxOmegaY * p 1) : ℂ)

/-- Definitional unfolding of `sommerfeldCounterexample`. -/
theorem sommerfeldCounterexample_def (p : EuclideanSpace ℝ (Fin 2)) :
    sommerfeldCounterexample p = auxBlendX (p 0) * (Real.cos (auxOmegaY * p 1) : ℂ) :=
  by rfl

/-- `sommerfeldCounterexample` is $C^\infty$-smooth on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_sommerfeldCounterexample : ContDiff ℝ ∞ sommerfeldCounterexample := by
  let pr0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let pr1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hofR : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → ContDiff ℝ ∞ (fun x ↦ (g x : ℂ)) := fun hg ↦
    Complex.ofRealCLM.contDiff.comp hg
  have hR : ContDiff ℝ ∞ auxRightMode := by
    unfold auxRightMode
    exact (hofR (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))).sub
      (contDiff_const.mul
        (hofR (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))))
  have hL : ContDiff ℝ ∞ auxLeftMode := by
    unfold auxLeftMode
    exact (hofR (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.add contDiff_const)))).add
      (contDiff_const.mul
        (hofR (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.add contDiff_const)))))
  have htr : ContDiff ℝ ∞ (fun x : ℝ ↦ (Real.smoothTransition (x + 1 / 2) : ℂ)) :=
    hofR (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))
  have hB : ContDiff ℝ ∞ auxBlendX := by
    unfold auxBlendX
    exact ((contDiff_const.sub htr).mul hL).add (htr.mul hR)
  have hY : ContDiff ℝ ∞ (fun y : ℝ ↦ (Real.cos (auxOmegaY * y) : ℂ)) :=
    hofR (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have heq : sommerfeldCounterexample =
      fun p ↦ (auxBlendX ∘ pr0) p * ((fun y ↦ (Real.cos (auxOmegaY * y) : ℂ)) ∘ pr1) p := by rfl
  rw [heq]
  exact (hB.comp pr0.contDiff).mul (hY.comp pr1.contDiff)

/-- `sommerfeldCounterexample` satisfies the top and bottom homogeneous Dirichlet conditions
$u(x, \pm 1.1) = 0$ of the auxiliary problem. -/
theorem sommerfeldCounterexample_top_bottom_bc (x : ℝ) :
    sommerfeldCounterexample !₂[x, 11 / 10] = 0 ∧
      sommerfeldCounterexample !₂[x, -(11 / 10)] = 0 := by
  have h1 : auxOmegaY * (11 / 10 : ℝ) = Real.pi / 2 := by dsimp [auxOmegaY]; ring
  have h2 : auxOmegaY * -(11 / 10 : ℝ) = -(Real.pi / 2) := by dsimp [auxOmegaY]; ring
  simp [sommerfeldCounterexample_def, h1, h2, Real.cos_pi_div_two]

private lemma hasDerivAt_auxRightMode (x : ℝ) :
    HasDerivAt auxRightMode
      ((-(auxMuX : ℂ)) * (Real.sin (auxMuX * (x - 11 / 10)) : ℂ) -
        Complex.I * 13 * (Real.cos (auxMuX * (x - 11 / 10)) : ℂ)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ auxMuX * (t - 11 / 10)) auxMuX x := by
    simpa using ((hasDerivAt_id x).sub_const (11 / 10 : ℝ)).const_mul auxMuX
  have hc := hlin.cos.ofReal_comp
  have hs := hlin.sin.ofReal_comp
  have hmu_ne : (auxMuX : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr auxMuX_pos.ne'
  have hsub := hc.sub (hs.const_mul (Complex.I * 13 / (auxMuX : ℂ)))
  have hfun : ((fun t : ℝ ↦ (Real.cos (auxMuX * (t - 11 / 10)) : ℂ)) -
      fun y : ℝ ↦ (Complex.I * 13 / (auxMuX : ℂ)) * (Real.sin (auxMuX * (y - 11 / 10)) : ℂ)) =
      auxRightMode := rfl
  rw [hfun] at hsub
  convert hsub using 1
  push_cast; field_simp

private lemma hasDerivAt_auxLeftMode (x : ℝ) :
    HasDerivAt auxLeftMode
      ((-(auxMuX : ℂ)) * (Real.sin (auxMuX * (x + 11 / 10)) : ℂ) +
        Complex.I * 13 * (Real.cos (auxMuX * (x + 11 / 10)) : ℂ)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ auxMuX * (t + 11 / 10)) auxMuX x := by
    simpa using ((hasDerivAt_id x).add_const (11 / 10 : ℝ)).const_mul auxMuX
  have hc := hlin.cos.ofReal_comp
  have hs := hlin.sin.ofReal_comp
  have hmu_ne : (auxMuX : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr auxMuX_pos.ne'
  have hadd := hc.add (hs.const_mul (Complex.I * 13 / (auxMuX : ℂ)))
  have hfun : ((fun t : ℝ ↦ (Real.cos (auxMuX * (t + 11 / 10)) : ℂ)) +
      fun y : ℝ ↦ (Complex.I * 13 / (auxMuX : ℂ)) * (Real.sin (auxMuX * (y + 11 / 10)) : ℂ)) =
      auxLeftMode := rfl
  rw [hfun] at hadd
  convert hadd using 1
  push_cast; field_simp

private lemma sommerfeldCounterexample_eq_right_of_ge {p : EuclideanSpace ℝ (Fin 2)}
    (hp : (1 / 2 : ℝ) ≤ p 0) :
    sommerfeldCounterexample p = auxRightMode (p 0) * (Real.cos (auxOmegaY * p 1) : ℂ) := by
  rw [sommerfeldCounterexample_def]
  have htr : Real.smoothTransition (p 0 + 1 / 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  dsimp only [auxBlendX]
  rw [htr]
  simp

private lemma sommerfeldCounterexample_eq_left_of_le {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p 0 ≤ -(1 / 2 : ℝ)) :
    sommerfeldCounterexample p = auxLeftMode (p 0) * (Real.cos (auxOmegaY * p 1) : ℂ) := by
  rw [sommerfeldCounterexample_def]
  have htr : Real.smoothTransition (p 0 + 1 / 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  dsimp only [auxBlendX]
  rw [htr]
  simp

/-- `sommerfeldCounterexample` satisfies the exact continuous Sommerfeld boundary conditions
$(\partial_x u + 13 i u)(1.1, y) = 0$ and $(\partial_x u - 13 i u)(-1.1, y) = 0$ for all $y$. -/
theorem sommerfeldCounterexample_sommerfeld_bc (y : ℝ) :
    fderiv ℝ sommerfeldCounterexample !₂[11 / 10, y] (EuclideanSpace.single 0 1) +
        Complex.I * 13 * sommerfeldCounterexample !₂[11 / 10, y] = 0 ∧
      fderiv ℝ sommerfeldCounterexample !₂[-(11 / 10), y] (EuclideanSpace.single 0 1) -
        Complex.I * 13 * sommerfeldCounterexample !₂[-(11 / 10), y] = 0 := by
  let pr0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let pr1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let hY : ℝ → ℂ := fun t ↦ (Real.cos (auxOmegaY * t) : ℂ)
  have hhY_diff : ∀ t, DifferentiableAt ℝ hY t := fun t ↦
    (((hasDerivAt_id t).const_mul auxOmegaY).cos.ofReal_comp).differentiableAt
  constructor
  · let pR : EuclideanSpace ℝ (Fin 2) := !₂[11 / 10, y]
    have hev : sommerfeldCounterexample =ᶠ[𝓝 pR] fun q ↦ auxRightMode (pr0 q) * hY (pr1 q) := by
      have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 2) | (1 / 2 : ℝ) < pr0 q} :=
        isOpen_lt continuous_const pr0.continuous
      filter_upwards [hopen.mem_nhds (by dsimp only [pR, pr0]; simp; norm_num)] with q hq
      exact sommerfeldCounterexample_eq_right_of_ge (le_of_lt hq)
    have hfdX : HasFDerivAt (fun q ↦ auxRightMode (pr0 q))
        (pr0.smulRight (-Complex.I * 13)) pR := by
      have hd := hasDerivAt_auxRightMode (11 / 10)
      simp only [sub_self, mul_zero, Real.sin_zero, Complex.ofReal_zero, Real.cos_zero,
        Complex.ofReal_one, mul_one, zero_sub] at hd
      rw [show -(Complex.I * 13) = -Complex.I * 13 by ring] at hd
      have hp0 : pr0 pR = 11 / 10 := by dsimp only [pR, pr0]; simp
      rw [← hp0] at hd
      exact (hd.hasFDerivAt.comp pR pr0.hasFDerivAt).congr_fderiv (by ext v; simp)
    have hfdY : DifferentiableAt ℝ (fun q ↦ hY (pr1 q)) pR :=
      (hhY_diff (pr1 pR)).comp pR pr1.differentiableAt
    have heqMul : (fun q ↦ auxRightMode (pr0 q) * hY (pr1 q)) =
        ((fun q ↦ auxRightMode (pr0 q)) * fun q ↦ hY (pr1 q)) := by rfl
    rw [hev.fderiv_eq, heqMul, fderiv_mul hfdX.differentiableAt hfdY, hfdX.fderiv,
      sommerfeldCounterexample_eq_right_of_ge (by dsimp only [pR]; simp; norm_num)]
    have hpr1_e0 : fderiv ℝ (fun q ↦ hY (pr1 q)) pR (EuclideanSpace.single 0 1) = 0 := by
      have hfdY' := (hhY_diff (pr1 pR)).hasFDerivAt.comp pR pr1.hasFDerivAt
      change fderiv ℝ (hY ∘ ⇑pr1) pR (EuclideanSpace.single 0 1) = 0
      rw [hfdY'.fderiv]; simp [pr1]
    simp only [add_apply, smul_apply, hpr1_e0, smul_zero, ContinuousLinearMap.smulRight_apply]
    have hval : auxRightMode (pR 0) = 1 := by dsimp only [pR]; simp [auxRightMode]
    have hpr0_e0 : pr0 (EuclideanSpace.single 0 1) = 1 := by simp [pr0]
    rw [hpr0_e0, one_smul, hval]; dsimp only [pR, pr1, hY]; simp; ring
  · let pL : EuclideanSpace ℝ (Fin 2) := !₂[-(11 / 10), y]
    have hev : sommerfeldCounterexample =ᶠ[𝓝 pL] fun q ↦ auxLeftMode (pr0 q) * hY (pr1 q) := by
      have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 2) | pr0 q < -(1 / 2 : ℝ)} :=
        isOpen_lt pr0.continuous continuous_const
      filter_upwards [hopen.mem_nhds (by dsimp only [pL, pr0]; simp; norm_num)] with q hq
      exact sommerfeldCounterexample_eq_left_of_le (le_of_lt hq)
    have hfdX : HasFDerivAt (fun q ↦ auxLeftMode (pr0 q))
        (pr0.smulRight (Complex.I * 13)) pL := by
      have hd := hasDerivAt_auxLeftMode (-(11 / 10))
      simp only [neg_add_cancel, mul_zero, Real.sin_zero, Complex.ofReal_zero,
        Real.cos_zero, Complex.ofReal_one, mul_one, zero_add] at hd
      have hp0 : pr0 pL = -(11 / 10) := by dsimp only [pL, pr0]; simp
      rw [← hp0] at hd
      exact (hd.hasFDerivAt.comp pL pr0.hasFDerivAt).congr_fderiv (by ext v; simp)
    have hfdY : DifferentiableAt ℝ (fun q ↦ hY (pr1 q)) pL :=
      (hhY_diff (pr1 pL)).comp pL pr1.differentiableAt
    have heqMul : (fun q ↦ auxLeftMode (pr0 q) * hY (pr1 q)) =
        ((fun q ↦ auxLeftMode (pr0 q)) * fun q ↦ hY (pr1 q)) := rfl
    rw [hev.fderiv_eq, heqMul, fderiv_mul hfdX.differentiableAt hfdY, hfdX.fderiv,
      sommerfeldCounterexample_eq_left_of_le (by dsimp only [pL]; simp; norm_num)]
    have hpr1_e0 : fderiv ℝ (fun q ↦ hY (pr1 q)) pL (EuclideanSpace.single 0 1) = 0 := by
      have hfdY' := (hhY_diff (pr1 pL)).hasFDerivAt.comp pL pr1.hasFDerivAt
      change fderiv ℝ (hY ∘ ⇑pr1) pL (EuclideanSpace.single 0 1) = 0
      rw [hfdY'.fderiv]; simp [pr1]
    simp only [add_apply, smul_apply, hpr1_e0, smul_zero, ContinuousLinearMap.smulRight_apply]
    have hval : auxLeftMode (pL 0) = 1 := by dsimp only [pL]; simp [auxLeftMode]
    have hpr0_e0 : pr0 (EuclideanSpace.single 0 1) = 1 := by simp [pr0]
    rw [hpr0_e0, one_smul, hval]; dsimp only [pL, pr1, hY]; simp; ring

/-- The Helmholtz source $g = \Delta u + 13^2 u$ of `sommerfeldCounterexample` vanishes identically
throughout the outer strips $|x| \ge 0.6$ (and hence in a neighborhood of $x = \pm 1.1$). -/
theorem sommerfeldCounterexample_source_zero_outer {p : EuclideanSpace ℝ (Fin 2)}
    (hp : (3 / 5 : ℝ) ≤ |p 0|) :
    Δ sommerfeldCounterexample p + (13 : ℂ) ^ 2 * sommerfeldCounterexample p = 0 := by
  let pr0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let pr1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hcos_d2 : ∀ (om a : ℝ),
      iteratedDeriv 2 (fun s : ℝ ↦ (Real.cos (om * (a + s)) : ℂ)) 0 =
        -((om : ℂ) ^ 2) * (Real.cos (om * a) : ℂ) := by
    intro om a
    have hd1 : ∀ s : ℝ, deriv (fun t : ℝ ↦ (Real.cos (om * (a + t)) : ℂ)) s =
        -(om : ℂ) * (Real.sin (om * (a + s)) : ℂ) := fun s ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ om * (a + t)) om s := by
        simpa using ((hasDerivAt_id s).const_add a).const_mul om
      convert hlin.cos.ofReal_comp.deriv using 1; push_cast; ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ -(om : ℂ) * (Real.sin (om * (a + s)) : ℂ))
        (-((om : ℂ) ^ 2) * (Real.cos (om * (a + 0)) : ℂ)) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ om * (a + t)) om 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add a).const_mul om
      convert hlin.sin.ofReal_comp.const_mul (-(om : ℂ)) using 1; push_cast; ring
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1, hd2.deriv, add_zero]
  have hsin_d2 : ∀ (om a : ℝ),
      iteratedDeriv 2 (fun s : ℝ ↦ (Real.sin (om * (a + s)) : ℂ)) 0 =
        -((om : ℂ) ^ 2) * (Real.sin (om * a) : ℂ) := by
    intro om a
    have hd1 : ∀ s : ℝ, deriv (fun t : ℝ ↦ (Real.sin (om * (a + t)) : ℂ)) s =
        (om : ℂ) * (Real.cos (om * (a + s)) : ℂ) := fun s ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ om * (a + t)) om s := by
        simpa using ((hasDerivAt_id s).const_add a).const_mul om
      convert hlin.sin.ofReal_comp.deriv using 1; push_cast; ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ (om : ℂ) * (Real.cos (om * (a + s)) : ℂ))
        (-((om : ℂ) ^ 2) * (Real.sin (om * (a + 0)) : ℂ)) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ om * (a + t)) om 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add a).const_mul om
      convert hlin.cos.ofReal_comp.const_mul (om : ℂ) using 1; push_cast; ring
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1, hd2.deriv, add_zero]
  have hmode_lap : ∀ (c : ℝ) (sgn : ℂ),
      let M : ℝ → ℂ := fun x ↦ (Real.cos (auxMuX * (x + c)) : ℂ) +
        (sgn * Complex.I * 13 / (auxMuX : ℂ)) * (Real.sin (auxMuX * (x + c)) : ℂ)
      let U : EuclideanSpace ℝ (Fin 2) → ℂ :=
        fun q ↦ M (q 0) * (Real.cos (auxOmegaY * q 1) : ℂ)
      ∀ q, Δ U q + (13 : ℂ) ^ 2 * U q = 0 := by
    intro c sgn M U q
    have hcd_cos : ∀ d : ℝ, ContDiff ℝ 2 (fun s : ℝ ↦ (Real.cos (auxMuX * (d + s)) : ℂ)) :=
      fun d ↦ Complex.ofRealCLM.contDiff.comp
        (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_const.add contDiff_id)))
    have hcd_sin : ∀ d : ℝ, ContDiff ℝ 2 (fun s : ℝ ↦ (Real.sin (auxMuX * (d + s)) : ℂ)) :=
      fun d ↦ Complex.ofRealCLM.contDiff.comp
        (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_const.add contDiff_id)))
    have hM_cd : ContDiff ℝ 2 M := by
      dsimp [M]
      exact (Complex.ofRealCLM.contDiff.comp
          (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.add contDiff_const)))).add
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
          (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.add contDiff_const)))))
    have hU_cd : ContDiff ℝ 2 U :=
      (hM_cd.comp pr0.contDiff).mul ((Complex.ofRealCLM.contDiff.comp
        (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).comp pr1.contDiff)
    have hx_ray : TauCeti.iteratedFDerivAlong ℝ [e0Vec, e0Vec] U q =
        -((auxMuX : ℂ) ^ 2) * U q := by
      have hr := iteratedDeriv_ray_eq_along hU_cd le_rfl q e0Vec 0
      simp only [List.replicate, zero_smul, add_zero] at hr
      rw [← hr]
      let f1 : ℝ → ℂ := fun s ↦ (Real.cos (auxMuX * ((q 0 + c) + s)) : ℂ)
      let f2 : ℝ → ℂ := fun s ↦ (sgn * Complex.I * 13 / (auxMuX : ℂ)) *
        (Real.sin (auxMuX * ((q 0 + c) + s)) : ℂ)
      have hfun : (fun s : ℝ ↦ U (q + s • e0Vec)) =
          fun s ↦ (Real.cos (auxOmegaY * q 1) : ℂ) * (f1 s + f2 s) := by
        ext s; dsimp only [U, M, f1, f2]; simp [add_right_comm, add_assoc]; ring
      have hcd1 : ContDiffAt ℝ 2 f1 0 := (hcd_cos (q 0 + c)).contDiffAt
      have hcd2 : ContDiffAt ℝ 2 f2 0 := (contDiff_const.mul (hcd_sin (q 0 + c))).contDiffAt
      have hadd := iteratedDeriv_fun_add (n := 2) (f := f1) (g := f2) (x := 0) hcd1 hcd2
      rw [hfun, iteratedDeriv_const_mul_field]
      change (Real.cos (auxOmegaY * q 1) : ℂ) * iteratedDeriv 2 (fun s ↦ f1 s + f2 s) 0 =
        -((auxMuX : ℂ) ^ 2) * U q
      rw [hadd]
      dsimp only [f1, f2]
      rw [iteratedDeriv_const_mul_field, hcos_d2, hsin_d2]
      dsimp [U, M]; ring
    have hy_ray : TauCeti.iteratedFDerivAlong ℝ [e1Vec, e1Vec] U q =
        -((auxOmegaY : ℂ) ^ 2) * U q := by
      have hr := iteratedDeriv_ray_eq_along hU_cd le_rfl q e1Vec 0
      simp only [List.replicate, zero_smul, add_zero] at hr
      rw [← hr]
      have hfun : (fun s : ℝ ↦ U (q + s • e1Vec)) =
          fun s ↦ M (q 0) * (Real.cos (auxOmegaY * (q 1 + s)) : ℂ) := by
        ext s; dsimp only [U]; simp
      rw [hfun, iteratedDeriv_const_mul_field, hcos_d2]
      dsimp [U]; ring
    rw [laplacian_eq_along_two hU_cd q, hx_ray, hy_ray]
    have hsq : (auxMuX : ℂ) ^ 2 + (auxOmegaY : ℂ) ^ 2 = (13 : ℂ) ^ 2 := by
      exact_mod_cast (by linarith [auxMuX_sq] : auxMuX ^ 2 + auxOmegaY ^ 2 = 13 ^ 2)
    linear_combination -U q * hsq
  rcases le_abs.mp hp with hpR | hpL
  · let UR : EuclideanSpace ℝ (Fin 2) → ℂ :=
      fun q ↦ auxRightMode (q 0) * (Real.cos (auxOmegaY * q 1) : ℂ)
    have hev : sommerfeldCounterexample =ᶠ[𝓝 p] UR := by
      have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 2) | (1 / 2 : ℝ) < pr0 q} :=
        isOpen_lt continuous_const pr0.continuous
      filter_upwards [hopen.mem_nhds (by simp [pr0]; linarith)] with q hq
      exact sommerfeldCounterexample_eq_right_of_ge (le_of_lt hq)
    rw [(InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds, hev.self_of_nhds]
    have hUR : UR = fun q ↦
        ((Real.cos (auxMuX * (q 0 + -(11 / 10))) : ℂ) +
          ((-1 : ℂ) * Complex.I * 13 / (auxMuX : ℂ)) *
            (Real.sin (auxMuX * (q 0 + -(11 / 10))) : ℂ)) *
          (Real.cos (auxOmegaY * q 1) : ℂ) := by
      ext q; dsimp [UR, auxRightMode]
      rw [show q 0 - 11 / 10 = q 0 + -(11 / 10) by ring]; ring
    rw [hUR]
    exact hmode_lap (-(11 / 10)) (-1) p
  · let UL : EuclideanSpace ℝ (Fin 2) → ℂ :=
      fun q ↦ auxLeftMode (q 0) * (Real.cos (auxOmegaY * q 1) : ℂ)
    have hev : sommerfeldCounterexample =ᶠ[𝓝 p] UL := by
      have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 2) | pr0 q < -(1 / 2 : ℝ)} :=
        isOpen_lt pr0.continuous continuous_const
      filter_upwards [hopen.mem_nhds (by simp [pr0]; linarith)] with q hq
      exact sommerfeldCounterexample_eq_left_of_le (le_of_lt hq)
    rw [(InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds, hev.self_of_nhds]
    have hUL : UL = fun q ↦
        ((Real.cos (auxMuX * (q 0 + 11 / 10)) : ℂ) +
          ((1 : ℂ) * Complex.I * 13 / (auxMuX : ℂ)) *
            (Real.sin (auxMuX * (q 0 + 11 / 10)) : ℂ)) *
          (Real.cos (auxOmegaY * q 1) : ℂ) := by
      ext q; dsimp [UL, auxLeftMode]; ring
    rw [hUL]
    exact hmode_lap (11 / 10) 1 p

/-- **Inconsistency of the Printed Right Sommerfeld Stencil**: on the smooth
standing-assumption-compliant witness `sommerfeldCounterexample` ($k = 13$ on
$\Omega_0 = (-1.1, 1.1)^2$), evaluating `printedSommerfeldRightZ` at the right boundary point
$(1.1, 0)$ converges as $h \to 0^+$ to $(1 + 13 i)(-13 i) = 169 - 13 i \neq 0$. -/
theorem printedSommerfeldRightZ_tendsto_counterexample (m n : ℤ) :
    Tendsto
      (fun h : ℝ ↦
        printedSommerfeldRightZ h 13
          (sampleZ (11 / 10 - ((m : ℝ) - 1 / 2) * h) (-(n : ℝ) * h) h sommerfeldCounterexample)
          m n)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ((169 : ℂ) - 13 * Complex.I)) := by
  have hslope_p : Tendsto
      (fun h : ℝ ↦ (auxRightMode (11 / 10 + h / 2) - auxRightMode (11 / 10)) / (h / 2 : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-Complex.I * 13)) := by
    have hd := hasDerivAt_auxRightMode (11 / 10)
    simp only [sub_self, mul_zero, Real.sin_zero, Complex.ofReal_zero, Real.cos_zero,
      Complex.ofReal_one, mul_one, zero_sub] at hd
    have hmap : Tendsto (fun h : ℝ ↦ 11 / 10 + h / 2) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin (11 / 10) {11 / 10}ᶜ) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun h : ℝ ↦ (11 / 10 : ℝ) + h / 2) := by fun_prop
        simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        simp only [mem_compl_singleton_iff]; linarith
    have hc0 : (-(Complex.I * 13)) = -Complex.I * 13 := by ring
    rw [← hc0]
    refine (hd.tendsto_slope.comp hmap).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    simp only [Function.comp_apply, slope_def_module, add_sub_cancel_left, Complex.real_smul]
    push_cast; field_simp
  have hslope_m : Tendsto
      (fun h : ℝ ↦ (auxRightMode (11 / 10) - auxRightMode (11 / 10 - h / 2)) / (h / 2 : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-Complex.I * 13)) := by
    have hd := hasDerivAt_auxRightMode (11 / 10)
    simp only [sub_self, mul_zero, Real.sin_zero, Complex.ofReal_zero, Real.cos_zero,
      Complex.ofReal_one, mul_one, zero_sub] at hd
    have hmap : Tendsto (fun h : ℝ ↦ 11 / 10 - h / 2) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin (11 / 10) {11 / 10}ᶜ) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun h : ℝ ↦ (11 / 10 : ℝ) - h / 2) := by fun_prop
        simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        simp only [mem_compl_singleton_iff]; linarith
    have hc0 : (-(Complex.I * 13)) = -Complex.I * 13 := by ring
    rw [← hc0]
    refine (hd.tendsto_slope.comp hmap).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    simp only [Function.comp_apply, slope_def_module, sub_sub_cancel_left, Complex.real_smul]
    push_cast; field_simp; ring
  have hdiff_lim : Tendsto
      (fun h : ℝ ↦ (auxRightMode (11 / 10 + h / 2) - auxRightMode (11 / 10 - h / 2)) / (h : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-Complex.I * 13)) := by
    have havg := (hslope_p.add hslope_m).const_mul (1 / 2 : ℂ)
    rw [show (1 / 2 : ℂ) * (-Complex.I * 13 + -Complex.I * 13) = -Complex.I * 13 by ring] at havg
    refine havg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    field_simp; ring
  have hR_cont : Continuous auxRightMode := by
    unfold auxRightMode; fun_prop
  have havg_lim : Tendsto
      (fun h : ℝ ↦ (auxRightMode (11 / 10 + h / 2) + auxRightMode (11 / 10 - h / 2)) / 2)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
    have hc : Continuous (fun h : ℝ ↦
        (auxRightMode (11 / 10 + h / 2) + auxRightMode (11 / 10 - h / 2)) / 2) :=
      ((hR_cont.comp (by fun_prop)).add (hR_cont.comp (by fun_prop))).div_const 2
    have h0 : (auxRightMode (11 / 10 + 0 / 2) + auxRightMode (11 / 10 - 0 / 2)) / 2 = 1 := by
      simp [auxRightMode]
    exact h0 ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcos_lim : Tendsto (fun h : ℝ ↦ (Real.cos (auxOmegaY * h) : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
    have hc : Continuous (fun h : ℝ ↦ (Real.cos (auxOmegaY * h) : ℂ)) :=
      Complex.ofRealCLM.continuous.comp (Real.continuous_cos.comp (by fun_prop))
    simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hh_lim : Tendsto (fun h : ℝ ↦ (h : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  let F : ℝ → ℂ := fun h ↦
    let D := (auxRightMode (11 / 10 + h / 2) - auxRightMode (11 / 10 - h / 2)) / (h : ℂ)
    let A := (auxRightMode (11 / 10 + h / 2) + auxRightMode (11 / 10 - h / 2)) / 2
    let C := (Real.cos (auxOmegaY * h) : ℂ)
    (D - (1 / 6 : ℂ) * D * (2 * C - 2) - ((13 : ℂ) ^ 2 * (h : ℂ) ^ 2 / 24) * D) +
      Complex.I * 13 *
        (D + ((h : ℂ) ^ 2 * (13 : ℂ) ^ 2 / 8) * A + A * (C - 1))
  have hF_lim : Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((169 : ℂ) - 13 * Complex.I)) := by
    have ht1 : Tendsto (fun h : ℝ ↦ ((13 : ℂ) ^ 2 * (h : ℂ) ^ 2 / 24))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have ht : Tendsto (fun h : ℝ ↦ ((13 : ℂ) ^ 2 / 24) * (h : ℂ) ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        simpa using (hh_lim.pow 2).const_mul ((13 : ℂ) ^ 2 / 24)
      exact ht.congr (fun h ↦ by ring)
    have ht2 : Tendsto (fun h : ℝ ↦ ((h : ℂ) ^ 2 * (13 : ℂ) ^ 2 / 8))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have ht : Tendsto (fun h : ℝ ↦ ((13 : ℂ) ^ 2 / 8) * (h : ℂ) ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        simpa using (hh_lim.pow 2).const_mul ((13 : ℂ) ^ 2 / 8)
      exact ht.congr (fun h ↦ by ring)
    have hcos_sub : Tendsto (fun h : ℝ ↦ (Real.cos (auxOmegaY * h) : ℂ) - 1)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      simpa using hcos_lim.sub (tendsto_const_nhds (x := (1 : ℂ)))
    have h2cos_sub : Tendsto (fun h : ℝ ↦ 2 * (Real.cos (auxOmegaY * h) : ℂ) - 2)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      simpa using (hcos_lim.const_mul 2).sub (tendsto_const_nhds (x := (2 : ℂ)))
    have hraw :=
      ((hdiff_lim.sub ((hdiff_lim.const_mul (1 / 6 : ℂ)).mul h2cos_sub)).sub
          (ht1.mul hdiff_lim)).add
        (((hdiff_lim.add (ht2.mul havg_lim)).add (havg_lim.mul hcos_sub)).const_mul
          (Complex.I * 13))
    convert hraw using 2
    rw [show (-Complex.I * 13 - 1 / 6 * (-Complex.I * 13) * 0 - 0 * (-Complex.I * 13) +
        Complex.I * 13 * (-Complex.I * 13 + 0 * 1 + 1 * 0)) =
        -(Complex.I * 13) - Complex.I ^ 2 * 169 by ring, Complex.I_sq]
    ring
  refine hF_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h ⟨hh_pos, hh_lt⟩
  have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh_pos.ne'
  let x₀ := 11 / 10 - ((m : ℝ) - 1 / 2) * h
  let y₀ := -(n : ℝ) * h
  have hpt : ∀ (dm dn : ℤ),
      gridPoint2D x₀ y₀ h (m + dm) (n + dn) =
        !₂[11 / 10 + ((dm : ℝ) + 1 / 2) * h, (dn : ℝ) * h] := by
    intro dm dn; ext i
    fin_cases i <;> dsimp only [x₀, y₀] <;> simp [Int.cast_add] <;> ring
  have evalR : ∀ (dm dn : ℤ), (-1 : ℤ) ≤ dm →
      sampleZ x₀ y₀ h sommerfeldCounterexample (m + dm, n + dn) =
        auxRightMode (11 / 10 + ((dm : ℝ) + 1 / 2) * h) *
          (Real.cos (auxOmegaY * ((dn : ℝ) * h)) : ℂ) := by
    intro dm dn hdm
    rw [sampleZ_apply, hpt]
    have hge : (1 / 2 : ℝ) ≤ 11 / 10 + ((dm : ℝ) + 1 / 2) * h := by
      have hdmR : (-1 : ℝ) ≤ (dm : ℝ) := by exact_mod_cast hdm
      nlinarith
    exact sommerfeldCounterexample_eq_right_of_ge (by simpa using hge)
  have hm0 := evalR 0 0 (by omega)
  have hm_10 := evalR (-1) 0 (by omega)
  have hm01 := evalR 0 1 (by omega)
  have hm_11 := evalR (-1) 1 (by omega)
  have hm0_1 := evalR 0 (-1) (by omega)
  have hm_1_1 := evalR (-1) (-1) (by omega)
  simp only [add_zero, Int.cast_zero, zero_mul, Int.cast_one, one_mul, Int.cast_neg, neg_one_mul,
    mul_neg, Real.cos_neg] at hm0 hm_10 hm01 hm_11 hm0_1 hm_1_1
  have hsub : ∀ a : ℤ, a - 1 = a + (-1) := fun _ ↦ rfl
  rw [printedSommerfeldRightZ_def]
  simp only [halfNodeAvgXZ_def, hsub]
  rw [hm0, hm_10, hm01, hm_11, hm0_1, hm_1_1]
  dsimp only [F]
  rw [show (11 / 10 : ℝ) + ((0 : ℝ) + 1 / 2) * h = 11 / 10 + h / 2 by ring,
    show (11 / 10 : ℝ) + ((-1 : ℝ) + 1 / 2) * h = 11 / 10 - h / 2 by ring]
  simp only [mul_zero, Real.cos_zero, Complex.ofReal_one, mul_one]
  field_simp; ring

/-- The verbatim printed right Sommerfeld boundary operator is **neither** $\mathcal{O}(h^4)$ nor
convergent to $0$ as $h \to 0^+$ on `sommerfeldCounterexample`. -/
theorem not_isBigO_printedSommerfeldRightZ_counterexample (m n : ℤ) :
    ¬ Tendsto
        (fun h : ℝ ↦
          printedSommerfeldRightZ h 13
            (sampleZ (11 / 10 - ((m : ℝ) - 1 / 2) * h) (-(n : ℝ) * h) h sommerfeldCounterexample)
            m n)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) ∧
      ¬ Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
        (fun h : ℝ ↦
          printedSommerfeldRightZ h 13
            (sampleZ (11 / 10 - ((m : ℝ) - 1 / 2) * h) (-(n : ℝ) * h) h sommerfeldCounterexample)
            m n)
        (fun h : ℝ ↦ h ^ 4) := by
  have hlim := printedSommerfeldRightZ_tendsto_counterexample m n
  have hne : ((169 : ℂ) - 13 * Complex.I) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
  have hnot0 : ¬ Tendsto
      (fun h : ℝ ↦
        printedSommerfeldRightZ h 13
          (sampleZ (11 / 10 - ((m : ℝ) - 1 / 2) * h) (-(n : ℝ) * h) h sommerfeldCounterexample)
          m n)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := fun h0 ↦
    hne (tendsto_nhds_unique hlim h0)
  refine ⟨hnot0, fun hO ↦ hnot0 ?_⟩
  have hh4 : Tendsto (fun h : ℝ ↦ h ^ 4) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hc : Continuous (fun h : ℝ ↦ h ^ 4) := by fun_prop
    simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  exact hO.trans_tendsto hh4

/-! ### 2. Repaired Fourth-Order Sommerfeld Consistency Theorem -/

private lemma oddDiff_bound_three {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : ContDiff ℝ 3 u) (p v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ ≤ 1)
    {h C : ℝ} (hh : 0 < h)
    (hC : ∀ t ∈ Set.Icc (-(h / 2)) (h / 2), ‖iteratedFDeriv ℝ 3 u (p + t • v)‖ ≤ C) :
    ‖(u (p + (h / 2) • v) - u (p - (h / 2) • v)) -
        (h : ℂ) * TauCeti.iteratedFDerivAlong ℝ [v] u p‖ ≤ (C / 8) * h ^ 3 := by
  have hδ : 0 < h / 2 := half_pos hh
  have hp := ray_taylor_bound 2 hu p v hv hδ fun t ht ↦ hC t ⟨by linarith [ht.1], ht.2⟩
  have hm := ray_taylor_neg_bound 2 hu p v hv hδ fun t ht ↦ hC t ⟨ht.1, by linarith [ht.2]⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial,
    List.replicate, TauCeti.iteratedFDerivAlong_nil, Complex.real_smul] at hp hm
  let rp := u (p + (h / 2) • v) - ((((1 : ℕ) : ℝ)⁻¹ * (h / 2) ^ 0 : ℝ) • u p +
    ((((1 : ℕ) : ℝ)⁻¹ * (h / 2) ^ 1 : ℝ) : ℂ) * TauCeti.iteratedFDerivAlong ℝ [v] u p +
    ((((2 : ℕ) : ℝ)⁻¹ * (h / 2) ^ 2 : ℝ) : ℂ) * TauCeti.iteratedFDerivAlong ℝ [v, v] u p)
  let rm := u (p - (h / 2) • v) - ((((1 : ℕ) : ℝ)⁻¹ * (-(h / 2)) ^ 0 : ℝ) • u p +
    ((((1 : ℕ) : ℝ)⁻¹ * (-(h / 2)) ^ 1 : ℝ) : ℂ) * TauCeti.iteratedFDerivAlong ℝ [v] u p +
    ((((2 : ℕ) : ℝ)⁻¹ * (-(h / 2)) ^ 2 : ℝ) : ℂ) * TauCeti.iteratedFDerivAlong ℝ [v, v] u p)
  have hdecomp : (u (p + (h / 2) • v) - u (p - (h / 2) • v)) -
      (h : ℂ) * TauCeti.iteratedFDerivAlong ℝ [v] u p = rp - rm := by
    dsimp only [rp, rm]; simp only [Complex.real_smul]; push_cast; ring
  rw [hdecomp]
  calc ‖rp - rm‖ ≤ ‖rp‖ + ‖rm‖ := norm_sub_le rp rm
    _ ≤ C * (h / 2) ^ 3 / ((2 : ℕ) : ℝ) + C * (h / 2) ^ 3 / ((2 : ℕ) : ℝ) := by
        refine add_le_add ?_ ?_
        · simpa [rp, Complex.real_smul] using hp
        · simpa [rm, Complex.real_smul] using hm
    _ = (C / 8) * h ^ 3 := by push_cast; ring

private lemma oddDiff_bound_five {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : ContDiff ℝ 5 u) (p v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ ≤ 1)
    {h C : ℝ} (hh : 0 < h)
    (hC : ∀ t ∈ Set.Icc (-(h / 2)) (h / 2), ‖iteratedFDeriv ℝ 5 u (p + t • v)‖ ≤ C) :
    ‖(u (p + (h / 2) • v) - u (p - (h / 2) • v)) -
        ((h : ℂ) * TauCeti.iteratedFDerivAlong ℝ [v] u p +
          ((h : ℂ) ^ 3 / 24) * TauCeti.iteratedFDerivAlong ℝ [v, v, v] u p)‖ ≤
      (C / 384) * h ^ 5 := by
  have hδ : 0 < h / 2 := half_pos hh
  have hp := ray_taylor_bound 4 hu p v hv hδ fun t ht ↦ hC t ⟨by linarith [ht.1], ht.2⟩
  have hm := ray_taylor_neg_bound 4 hu p v hv hδ fun t ht ↦ hC t ⟨ht.1, by linarith [ht.2]⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial,
    List.replicate, TauCeti.iteratedFDerivAlong_nil, Complex.real_smul] at hp hm
  let rp := u (p + (h / 2) • v) - (((((1 : ℕ) : ℝ)⁻¹ * (h / 2) ^ 0 : ℝ) : ℂ) * u p +
    ((((1 : ℕ) : ℝ)⁻¹ * (h / 2) ^ 1 : ℝ) : ℂ) * TauCeti.iteratedFDerivAlong ℝ [v] u p +
    ((((2 : ℕ) : ℝ)⁻¹ * (h / 2) ^ 2 : ℝ) : ℂ) * TauCeti.iteratedFDerivAlong ℝ [v, v] u p +
    ((((6 : ℕ) : ℝ)⁻¹ * (h / 2) ^ 3 : ℝ) : ℂ) * TauCeti.iteratedFDerivAlong ℝ [v, v, v] u p +
    ((((24 : ℕ) : ℝ)⁻¹ * (h / 2) ^ 4 : ℝ) : ℂ) *
      TauCeti.iteratedFDerivAlong ℝ [v, v, v, v] u p)
  let rm := u (p - (h / 2) • v) - (((((1 : ℕ) : ℝ)⁻¹ * (-(h / 2)) ^ 0 : ℝ) : ℂ) * u p +
    ((((1 : ℕ) : ℝ)⁻¹ * (-(h / 2)) ^ 1 : ℝ) : ℂ) * TauCeti.iteratedFDerivAlong ℝ [v] u p +
    ((((2 : ℕ) : ℝ)⁻¹ * (-(h / 2)) ^ 2 : ℝ) : ℂ) * TauCeti.iteratedFDerivAlong ℝ [v, v] u p +
    ((((6 : ℕ) : ℝ)⁻¹ * (-(h / 2)) ^ 3 : ℝ) : ℂ) * TauCeti.iteratedFDerivAlong ℝ [v, v, v] u p +
    ((((24 : ℕ) : ℝ)⁻¹ * (-(h / 2)) ^ 4 : ℝ) : ℂ) *
      TauCeti.iteratedFDerivAlong ℝ [v, v, v, v] u p)
  have hdecomp : (u (p + (h / 2) • v) - u (p - (h / 2) • v)) -
      ((h : ℂ) * TauCeti.iteratedFDerivAlong ℝ [v] u p +
        ((h : ℂ) ^ 3 / 24) * TauCeti.iteratedFDerivAlong ℝ [v, v, v] u p) = rp - rm := by
    dsimp only [rp, rm]; push_cast; ring
  rw [hdecomp]
  calc ‖rp - rm‖ ≤ ‖rp‖ + ‖rm‖ := norm_sub_le rp rm
    _ ≤ C * (h / 2) ^ 5 / ((24 : ℕ) : ℝ) + C * (h / 2) ^ 5 / ((24 : ℕ) : ℝ) := by
        refine add_le_add ?_ ?_
        · simpa [rp] using hp
        · simpa [rm] using hm
    _ = (C / 384) * h ^ 5 := by push_cast; ring

private lemma evenAvg_bound_two {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : ContDiff ℝ 2 u) (p v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ ≤ 1)
    {h C : ℝ} (hh : 0 < h)
    (hC : ∀ t ∈ Set.Icc (-(h / 2)) (h / 2), ‖iteratedFDeriv ℝ 2 u (p + t • v)‖ ≤ C) :
    ‖(u (p + (h / 2) • v) + u (p - (h / 2) • v)) / 2 - u p‖ ≤ (C / 4) * h ^ 2 := by
  have hb := centeredDiff2_bound_two hu p v hv (half_pos hh) hC
  have hid : (u (p + (h / 2) • v) + u (p - (h / 2) • v)) / 2 - u p =
      (1 / 2 : ℂ) * (u (p + (h / 2) • v) - 2 * u p + u (p - (h / 2) • v)) := by ring
  rw [hid, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  calc (1 / 2 : ℝ) * ‖u (p + (h / 2) • v) - 2 * u p + u (p - (h / 2) • v)‖
      ≤ (1 / 2 : ℝ) * (2 * C * (h / 2) ^ 2) := by gcongr
    _ = (C / 4) * h ^ 2 := by ring

private lemma evenAvg_bound_four {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : ContDiff ℝ 4 u) (p v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ ≤ 1)
    {h C : ℝ} (hh : 0 < h)
    (hC : ∀ t ∈ Set.Icc (-(h / 2)) (h / 2), ‖iteratedFDeriv ℝ 4 u (p + t • v)‖ ≤ C) :
    ‖(u (p + (h / 2) • v) + u (p - (h / 2) • v)) / 2 -
        (u p + ((h : ℂ) ^ 2 / 8) * TauCeti.iteratedFDerivAlong ℝ [v, v] u p)‖ ≤
      (C / 96) * h ^ 4 := by
  have hb := centeredDiff2_bound_four hu p v hv (half_pos hh) hC
  let e := (u (p + (h / 2) • v) - 2 * u p + u (p - (h / 2) • v)) -
    ((h / 2 : ℝ) : ℂ) ^ 2 * TauCeti.iteratedFDerivAlong ℝ [v, v] u p
  have hid : (u (p + (h / 2) • v) + u (p - (h / 2) • v)) / 2 -
        (u p + ((h : ℂ) ^ 2 / 8) * TauCeti.iteratedFDerivAlong ℝ [v, v] u p) =
      (1 / 2 : ℂ) * e := by dsimp only [e]; push_cast; ring
  rw [hid, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  calc (1 / 2 : ℝ) * ‖e‖ ≤ (1 / 2 : ℝ) * ((C / 3) * (h / 2) ^ 4) := by gcongr
    _ = (C / 96) * h ^ 4 := by ring

private noncomputable def sommerfeldHalfNode4Z (sgn : ℂ) (h : ℝ) (k : ℂ)
    (u : ℤ × ℤ → ℂ) (m n : ℤ) : ℂ :=
  ((u (m, n) - u (m - 1, n)) / (h : ℂ) +
      (1 / (24 * (h : ℂ))) *
        (u (m, n + 1) - u (m - 1, n + 1) + u (m, n - 1) - u (m - 1, n - 1) -
          2 * (u (m, n) - u (m - 1, n))) +
      (k ^ 2 * (h : ℂ) / 24) * (u (m, n) - u (m - 1, n))) +
    sgn * (Complex.I * k *
      (halfNodeAvgXZ u m n +
        ((h : ℂ) ^ 2 * k ^ 2 / 8) * halfNodeAvgXZ u m n +
        (1 / 8 : ℂ) *
          (halfNodeAvgXZ u m (n + 1) - 2 * halfNodeAvgXZ u m n + halfNodeAvgXZ u m (n - 1))))

private lemma sommerfeldHalfNode4Z_residual_isBigO (sgn : ℂ) {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : ContDiff ℝ 5 u) (xStar yStar : ℝ) (k : ℂ) (m n : ℤ)
    (hhelm : ∀ᶠ q in 𝓝 (!₂[xStar, yStar]), Δ u q + k ^ 2 * u q = 0) :
    let pStar : EuclideanSpace ℝ (Fin 2) := !₂[xStar, yStar]
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun h : ℝ ↦
        sommerfeldHalfNode4Z sgn h k
          (sampleZ (xStar - ((m : ℝ) - 1 / 2) * h) (yStar - (n : ℝ) * h) h u) m n -
          (fderiv ℝ u pStar (EuclideanSpace.single 0 1) + sgn * (Complex.I * k * u pStar)))
      (fun h : ℝ ↦ h ^ 4) := by
  intro pStar
  let ux := TauCeti.iteratedFDerivAlong ℝ [e0Vec] u
  let uxx := TauCeti.iteratedFDerivAlong ℝ [e0Vec, e0Vec] u
  let uxxx := TauCeti.iteratedFDerivAlong ℝ [e0Vec, e0Vec, e0Vec] u
  let uyy := TauCeti.iteratedFDerivAlong ℝ [e1Vec, e1Vec] u
  let uyy_x := TauCeti.iteratedFDerivAlong ℝ [e1Vec, e1Vec, e0Vec] u
  have hhelm0 : uxx pStar + uyy pStar + k ^ 2 * u pStar = 0 := by
    have h0 := hhelm.self_of_nhds
    rwa [laplacian_eq_along_two (hu.of_le (by norm_num)) pStar] at h0
  have hhelm_x : uxxx pStar + uyy_x pStar + k ^ 2 * ux pStar = 0 := by
    have hev : (fun q ↦ uxx q + uyy q + k ^ 2 * u q) =ᶠ[𝓝 pStar] 0 := by
      filter_upwards [hhelm] with q hq
      rwa [laplacian_eq_along_two (hu.of_le (by norm_num)) q] at hq
    have hz := TauCeti.iteratedFDerivAlong_eq_zero_of_eventuallyEq_zero (𝕜 := ℝ) hev [e0Vec]
    have hcd2_x : ContDiff ℝ 1 uxx := hu.iteratedFDerivAlong [e0Vec, e0Vec] (by norm_num)
    have hcd2_y : ContDiff ℝ 1 uyy := hu.iteratedFDerivAlong [e1Vec, e1Vec] (by norm_num)
    have hcd_ku : ContDiff ℝ 1 (k ^ 2 • u) := (hu.of_le (by norm_num)).const_smul (k ^ 2)
    have hadd2 := congrFun (TauCeti.iteratedFDerivAlong_add hcd2_x hcd2_y [e0Vec]
      (by norm_num)) pStar
    have hsmul := congrFun (TauCeti.iteratedFDerivAlong_const_smul (n := (1 : ℕ∞ω))
      (hu.of_le (by norm_num)) (k ^ 2) [e0Vec] (by norm_num)) pStar
    have heq_fn : (fun q ↦ uxx q + uyy q + k ^ 2 * u q) =
        (fun q ↦ uxx q + uyy q) + k ^ 2 • u := by
      ext q; simp [Pi.add_apply, Pi.smul_apply]
    change TauCeti.iteratedFDerivAlong ℝ [e0Vec] (fun q ↦ uxx q + uyy q + k ^ 2 * u q) pStar =
        0 at hz
    rw [heq_fn] at hz
    have hadd1' := congrFun (TauCeti.iteratedFDerivAlong_add (n := (1 : ℕ∞ω))
      (f := fun q ↦ uxx q + uyy q) (g := k ^ 2 • u) (hcd2_x.add hcd2_y) hcd_ku [e0Vec]
      (by norm_num)) pStar
    rw [hadd1', Pi.add_apply] at hz
    change TauCeti.iteratedFDerivAlong ℝ [e0Vec] (uxx + uyy) pStar +
        TauCeti.iteratedFDerivAlong ℝ [e0Vec] (k ^ 2 • u) pStar = 0 at hz
    rw [hadd2, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul] at hz
    have hx3 : TauCeti.iteratedFDerivAlong ℝ [e0Vec] uxx pStar = uxxx pStar := by
      rw [← TauCeti.iteratedFDerivAlong_append]; rfl
    have hxyy : TauCeti.iteratedFDerivAlong ℝ [e0Vec] uyy pStar = uyy_x pStar := by
      have happ : TauCeti.iteratedFDerivAlong ℝ [e0Vec] uyy pStar =
          TauCeti.iteratedFDerivAlong ℝ [e0Vec, e1Vec, e1Vec] u pStar := by
        rw [← TauCeti.iteratedFDerivAlong_append]; rfl
      have hperm : ([e0Vec, e1Vec, e1Vec] : List (EuclideanSpace ℝ (Fin 2))).Perm
          [e1Vec, e1Vec, e0Vec] :=
        (List.Perm.swap e1Vec e0Vec [e1Vec]).trans
          (List.Perm.cons e1Vec (List.Perm.swap e1Vec e0Vec []))
      have hu3 : ContDiff ℝ (([e0Vec, e1Vec, e1Vec] : List (EuclideanSpace ℝ (Fin 2))).length)
          u := hu.of_le (by norm_num)
      rw [happ, congrFun (hperm.iteratedFDerivAlong_eq hu3 le_rfl) pStar]
    rwa [hx3, hxyy] at hz
  let B := Metric.closedBall pStar 2
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall pStar 2).exists_bound_of_continuousOn
    ((hu.of_le (by norm_num)).continuous_iteratedFDeriv (m := 2) le_rfl).norm.continuousOn
  obtain ⟨M₃, hM₃⟩ := (isCompact_closedBall pStar 2).exists_bound_of_continuousOn
    ((hu.of_le (by norm_num)).continuous_iteratedFDeriv (m := 3) le_rfl).norm.continuousOn
  obtain ⟨M₄, hM₄⟩ := (isCompact_closedBall pStar 2).exists_bound_of_continuousOn
    ((hu.of_le (by norm_num)).continuous_iteratedFDeriv (m := 4) le_rfl).norm.continuousOn
  obtain ⟨M₅, hM₅⟩ := (isCompact_closedBall pStar 2).exists_bound_of_continuousOn
    (hu.continuous_iteratedFDeriv le_rfl).norm.continuousOn
  let Ctot : ℝ :=
    (|M₅| / 384 + (1 / 24) * (|M₅| / 3 + |M₅| / 12 + |M₅| / 96) + ‖k‖ ^ 2 * |M₃| / 192) +
      ‖sgn‖ * ‖k‖ *
        (|M₄| / 96 + ‖k‖ ^ 2 * |M₂| / 32 + (1 / 8) * (|M₄| / 3 + |M₄| / 4 + |M₄| / 24))
  refine Asymptotics.IsBigO.of_bound Ctot ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h ⟨hh, hh_le⟩
  have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have he0 : ‖e0Vec‖ ≤ 1 := norm_e0Vec.le
  have he1 : ‖e1Vec‖ ≤ 1 := norm_e1Vec.le
  have hmemB : ∀ a b : ℝ, |a| ≤ h / 2 → |b| ≤ h → pStar + a • e0Vec + b • e1Vec ∈ B := by
    intro a b ha hb
    rw [Metric.mem_closedBall, dist_eq_norm,
      show pStar + a • e0Vec + b • e1Vec - pStar = a • e0Vec + b • e1Vec by abel]
    calc ‖a • e0Vec + b • e1Vec‖ ≤ ‖a • e0Vec‖ + ‖b • e1Vec‖ := norm_add_le _ _
      _ = |a| + |b| := by simp [norm_smul]
      _ ≤ 2 := by linarith
  have hb2 : ∀ a b : ℝ, |a| ≤ h / 2 → |b| ≤ h →
      ‖iteratedFDeriv ℝ 2 u (pStar + a • e0Vec + b • e1Vec)‖ ≤ |M₂| := fun a b ha hb ↦ by
    simpa using (hM₂ _ (hmemB a b ha hb)).trans (le_abs_self M₂)
  have hb3 : ∀ a b : ℝ, |a| ≤ h / 2 → |b| ≤ h →
      ‖iteratedFDeriv ℝ 3 u (pStar + a • e0Vec + b • e1Vec)‖ ≤ |M₃| := fun a b ha hb ↦ by
    simpa using (hM₃ _ (hmemB a b ha hb)).trans (le_abs_self M₃)
  have hb4 : ∀ a b : ℝ, |a| ≤ h / 2 → |b| ≤ h →
      ‖iteratedFDeriv ℝ 4 u (pStar + a • e0Vec + b • e1Vec)‖ ≤ |M₄| := fun a b ha hb ↦ by
    simpa using (hM₄ _ (hmemB a b ha hb)).trans (le_abs_self M₄)
  have hb5 : ∀ a b : ℝ, |a| ≤ h / 2 → |b| ≤ h →
      ‖iteratedFDeriv ℝ 5 u (pStar + a • e0Vec + b • e1Vec)‖ ≤ |M₅| := fun a b ha hb ↦ by
    simpa using (hM₅ _ (hmemB a b ha hb)).trans (le_abs_self M₅)
  let D (b : ℝ) : ℂ :=
    (u (pStar + (h / 2) • e0Vec + b • e1Vec) - u (pStar - (h / 2) • e0Vec + b • e1Vec)) / (h : ℂ)
  let A (b : ℝ) : ℂ :=
    (u (pStar + (h / 2) • e0Vec + b • e1Vec) + u (pStar - (h / 2) • e0Vec + b • e1Vec)) / 2
  let x₀ := xStar - ((m : ℝ) - 1 / 2) * h
  let y₀ := yStar - (n : ℝ) * h
  have hstn : sommerfeldHalfNode4Z sgn h k (sampleZ x₀ y₀ h u) m n =
      (D 0 + (1 / 24 : ℂ) * (D h - 2 * D 0 + D (-h)) + (k ^ 2 * (h : ℂ) ^ 2 / 24) * D 0) +
        sgn * (Complex.I * k *
          (A 0 + ((h : ℂ) ^ 2 * k ^ 2 / 8) * A 0 + (1 / 8 : ℂ) * (A h - 2 * A 0 + A (-h)))) := by
    have hpt : ∀ (dm dn : ℤ),
        sampleZ x₀ y₀ h u (m + dm, n + dn) =
          u (pStar + (((dm : ℝ) + 1 / 2) * h) • e0Vec + ((dn : ℝ) * h) • e1Vec) := by
      intro dm dn; rw [sampleZ_apply]
      congr 1; ext i
      fin_cases i <;> dsimp only [pStar, x₀, y₀] <;> simp [Int.cast_add] <;> ring
    have hs00 : sampleZ x₀ y₀ h u (m, n) = u (pStar + ((1 / 2 : ℝ) * h) • e0Vec) := by
      simpa using hpt 0 0
    have hs_10 : sampleZ x₀ y₀ h u (m - 1, n) =
        u (pStar + ((-1 + 1 / 2 : ℝ) * h) • e0Vec) := by
      simpa [sub_eq_add_neg] using hpt (-1) 0
    have hs01 : sampleZ x₀ y₀ h u (m, n + 1) =
        u (pStar + ((1 / 2 : ℝ) * h) • e0Vec + h • e1Vec) := by
      simpa using hpt 0 1
    have hs_11 : sampleZ x₀ y₀ h u (m - 1, n + 1) =
        u (pStar + ((-1 + 1 / 2 : ℝ) * h) • e0Vec + h • e1Vec) := by
      simpa [sub_eq_add_neg] using hpt (-1) 1
    have hs0_1 : sampleZ x₀ y₀ h u (m, n - 1) =
        u (pStar + ((1 / 2 : ℝ) * h) • e0Vec - h • e1Vec) := by
      simpa [sub_eq_add_neg] using hpt 0 (-1)
    have hs_1_1 : sampleZ x₀ y₀ h u (m - 1, n - 1) =
        u (pStar + ((-1 + 1 / 2 : ℝ) * h) • e0Vec - h • e1Vec) := by
      simpa [sub_eq_add_neg] using hpt (-1) (-1)
    rw [sommerfeldHalfNode4Z]
    simp only [halfNodeAvgXZ_def, hs00, hs_10, hs01, hs_11, hs0_1, hs_1_1]
    dsimp only [D, A]
    simp only [zero_smul, add_zero]
    rw [show ((1 / 2 : ℝ) * h) • e0Vec = (h / 2) • e0Vec by congr 1; ring,
      show ((-1 + 1 / 2 : ℝ) * h) • e0Vec = -((h / 2) • e0Vec) by rw [← neg_smul]; congr 1; ring,
      ← sub_eq_add_neg,
      show pStar + (h / 2) • e0Vec - h • e1Vec = pStar + (h / 2) • e0Vec + (-h) • e1Vec by
        rw [neg_smul, sub_eq_add_neg],
      show pStar - (h / 2) • e0Vec - h • e1Vec = pStar - (h / 2) • e0Vec + (-h) • e1Vec by
        rw [neg_smul, sub_eq_add_neg]]
    field_simp; ring
  have hD0_5 : ‖D 0 - (ux pStar + ((h : ℂ) ^ 2 / 24) * uxxx pStar)‖ ≤ (|M₅| / 384) * h ^ 4 := by
    have hb := oddDiff_bound_five (C := |M₅|) hu pStar e0Vec he0 hh fun t ht ↦ by
      simpa using hb5 t 0 (abs_le.mpr ht) (by simp [hh.le])
    let ed := (u (pStar + (h / 2) • e0Vec) - u (pStar - (h / 2) • e0Vec)) -
      ((h : ℂ) * ux pStar + ((h : ℂ) ^ 3 / 24) * uxxx pStar)
    have hid : D 0 - (ux pStar + ((h : ℂ) ^ 2 / 24) * uxxx pStar) = (1 / (h : ℂ)) * ed := by
      dsimp only [D, ed]; simp only [zero_smul, add_zero]; field_simp
    rw [hid, norm_mul, show ‖(1 / (h : ℂ))‖ = h⁻¹ by simp [abs_of_pos hh]]
    calc h⁻¹ * ‖ed‖ ≤ h⁻¹ * ((|M₅| / 384) * h ^ 5) := by gcongr
      _ = (|M₅| / 384) * h ^ 4 := by have : h ≠ 0 := hh.ne'; field_simp
  have hD0_2 : ‖D 0 - ux pStar‖ ≤ (|M₃| / 8) * h ^ 2 := by
    have hb := oddDiff_bound_three (C := |M₃|) (hu.of_le (by norm_num)) pStar e0Vec he0 hh
      fun t ht ↦ by simpa using hb3 t 0 (abs_le.mpr ht) (by simp [hh.le])
    let ed := (u (pStar + (h / 2) • e0Vec) - u (pStar - (h / 2) • e0Vec)) - (h : ℂ) * ux pStar
    have hid : D 0 - ux pStar = (1 / (h : ℂ)) * ed := by
      dsimp only [D, ed]; simp only [zero_smul, add_zero]; field_simp
    rw [hid, norm_mul, show ‖(1 / (h : ℂ))‖ = h⁻¹ by simp [abs_of_pos hh]]
    calc h⁻¹ * ‖ed‖ ≤ h⁻¹ * ((|M₃| / 8) * h ^ 3) := by gcongr
      _ = (|M₃| / 8) * h ^ 2 := by have : h ≠ 0 := hh.ne'; field_simp
  have hDyy : ‖(D h - 2 * D 0 + D (-h)) - (h : ℂ) ^ 2 * uyy_x pStar‖ ≤
      (|M₅| / 3 + |M₅| / 12 + |M₅| / 96) * h ^ 4 := by
    let Rd (b : ℝ) : ℂ :=
      D b - ux (pStar + b • e1Vec) - ((h : ℂ) ^ 2 / 24) * uxxx (pStar + b • e1Vec)
    have hRd : ∀ b : ℝ, |b| ≤ h → ‖Rd b‖ ≤ (|M₅| / 384) * h ^ 4 := by
      intro b hb
      have h5 := oddDiff_bound_five (C := |M₅|) hu (pStar + b • e1Vec) e0Vec he0 hh fun t ht ↦ by
        rw [show pStar + b • e1Vec + t • e0Vec = pStar + t • e0Vec + b • e1Vec by abel]
        exact hb5 t b (abs_le.mpr ht) hb
      let ed := (u (pStar + b • e1Vec + (h / 2) • e0Vec) -
          u (pStar + b • e1Vec - (h / 2) • e0Vec)) -
        ((h : ℂ) * ux (pStar + b • e1Vec) + ((h : ℂ) ^ 3 / 24) * uxxx (pStar + b • e1Vec))
      have hid : Rd b = (1 / (h : ℂ)) * ed := by
        dsimp only [Rd, D, ed]
        rw [show pStar + (h / 2) • e0Vec + b • e1Vec = pStar + b • e1Vec + (h / 2) • e0Vec by abel,
          show pStar - (h / 2) • e0Vec + b • e1Vec = pStar + b • e1Vec - (h / 2) • e0Vec by abel]
        field_simp; ring
      rw [hid, norm_mul, show ‖(1 / (h : ℂ))‖ = h⁻¹ by simp [abs_of_pos hh]]
      calc h⁻¹ * ‖ed‖ ≤ h⁻¹ * ((|M₅| / 384) * h ^ 5) := by gcongr
        _ = (|M₅| / 384) * h ^ 4 := by have : h ≠ 0 := hh.ne'; field_simp
    have hux_cd : ContDiff ℝ 4 ux := hu.iteratedFDerivAlong [e0Vec] (by norm_num)
    have huxxx_cd : ContDiff ℝ 2 uxxx := hu.iteratedFDerivAlong [e0Vec, e0Vec, e0Vec] (by norm_num)
    have hux_yy := centeredDiff2_bound_four (C := |M₅|) hux_cd pStar e1Vec he1 hh fun b hb ↦
      (norm_iteratedFDeriv_along_le 4 [e0Vec] hu (by simp) (pStar + b • e1Vec)).trans
        (by simpa using hb5 0 b (by simp [(half_pos hh).le]) (abs_le.mpr hb))
    have hux_yy_eq : TauCeti.iteratedFDerivAlong ℝ [e1Vec, e1Vec] ux pStar = uyy_x pStar := by
      rw [← TauCeti.iteratedFDerivAlong_append]; rfl
    rw [hux_yy_eq] at hux_yy
    have huxxx_yy := centeredDiff2_bound_two (C := |M₅|) huxxx_cd pStar e1Vec he1 hh fun b hb ↦
      (norm_iteratedFDeriv_along_le 2 [e0Vec, e0Vec, e0Vec] hu (by simp)
        (pStar + b • e1Vec)).trans
        (by simpa using hb5 0 b (by simp [(half_pos hh).le]) (abs_le.mpr hb))
    let s1 := (ux (pStar + h • e1Vec) - 2 * ux pStar + ux (pStar - h • e1Vec)) -
      (h : ℂ) ^ 2 * uyy_x pStar
    let s2 := uxxx (pStar + h • e1Vec) - 2 * uxxx pStar + uxxx (pStar - h • e1Vec)
    let s3 := Rd h - 2 * Rd 0 + Rd (-h)
    have hid : (D h - 2 * D 0 + D (-h)) - (h : ℂ) ^ 2 * uyy_x pStar =
        s1 + ((h : ℂ) ^ 2 / 24) * s2 + s3 := by
      dsimp only [s1, s2, s3, Rd]
      simp only [zero_smul, add_zero, neg_smul, ← sub_eq_add_neg]; ring
    have hs3 : ‖s3‖ ≤ (|M₅| / 96) * h ^ 4 := by
      have hp := hRd h (by rw [abs_of_pos hh])
      have h0 := hRd 0 (by simp [hh.le])
      have hm := hRd (-h) (by rw [abs_neg, abs_of_pos hh])
      dsimp only [s3]
      calc ‖Rd h - 2 * Rd 0 + Rd (-h)‖
          ≤ ‖Rd h - 2 * Rd 0‖ + ‖Rd (-h)‖ := norm_add_le _ _
        _ ≤ ‖Rd h‖ + ‖(2 : ℂ) * Rd 0‖ + ‖Rd (-h)‖ := by gcongr; exact norm_sub_le _ _
        _ = ‖Rd h‖ + 2 * ‖Rd 0‖ + ‖Rd (-h)‖ := by rw [norm_mul, Complex.norm_ofNat]
        _ ≤ (|M₅| / 384) * h ^ 4 + 2 * ((|M₅| / 384) * h ^ 4) + (|M₅| / 384) * h ^ 4 := by gcongr
        _ = (|M₅| / 96) * h ^ 4 := by ring
    rw [hid]
    calc ‖s1 + ((h : ℂ) ^ 2 / 24) * s2 + s3‖
        ≤ ‖s1 + ((h : ℂ) ^ 2 / 24) * s2‖ + ‖s3‖ := norm_add_le _ _
      _ ≤ ‖s1‖ + ‖((h : ℂ) ^ 2 / 24) * s2‖ + ‖s3‖ := by gcongr; exact norm_add_le _ _
      _ = ‖s1‖ + (h ^ 2 / 24) * ‖s2‖ + ‖s3‖ := by
          rw [norm_mul, show ‖((h : ℂ) ^ 2 / 24)‖ = h ^ 2 / 24 by simp [abs_of_pos hh]]
      _ ≤ (|M₅| / 3) * h ^ 4 + (h ^ 2 / 24) * (2 * |M₅| * h ^ 2) + (|M₅| / 96) * h ^ 4 := by gcongr
      _ = (|M₅| / 3 + |M₅| / 12 + |M₅| / 96) * h ^ 4 := by ring
  have huxx_e0 : TauCeti.iteratedFDerivAlong ℝ [e0Vec, e0Vec] u pStar = uxx pStar := rfl
  have hA0_4 : ‖A 0 - (u pStar + ((h : ℂ) ^ 2 / 8) * uxx pStar)‖ ≤ (|M₄| / 96) * h ^ 4 := by
    have hb := evenAvg_bound_four (C := |M₄|) (hu.of_le (by norm_num)) pStar e0Vec he0 hh
      fun t ht ↦ by simpa using hb4 t 0 (abs_le.mpr ht) (by simp [hh.le])
    simpa [A, huxx_e0] using hb
  have hA0_2 : ‖A 0 - u pStar‖ ≤ (|M₂| / 4) * h ^ 2 := by
    simpa [A] using evenAvg_bound_two (C := |M₂|) (hu.of_le (by norm_num)) pStar e0Vec he0 hh
      fun t ht ↦ by simpa using hb2 t 0 (abs_le.mpr ht) (by simp [hh.le])
  have hAyy : ‖(A h - 2 * A 0 + A (-h)) - (h : ℂ) ^ 2 * uyy pStar‖ ≤
      (|M₄| / 3 + |M₄| / 4 + |M₄| / 24) * h ^ 4 := by
    let Ra (b : ℝ) : ℂ :=
      A b - u (pStar + b • e1Vec) - ((h : ℂ) ^ 2 / 8) * uxx (pStar + b • e1Vec)
    have hRa : ∀ b : ℝ, |b| ≤ h → ‖Ra b‖ ≤ (|M₄| / 96) * h ^ 4 := by
      intro b hb
      have h4 := evenAvg_bound_four (C := |M₄|) (hu.of_le (by norm_num)) (pStar + b • e1Vec)
        e0Vec he0 hh fun t ht ↦ by
          rw [show pStar + b • e1Vec + t • e0Vec = pStar + t • e0Vec + b • e1Vec by abel]
          exact hb4 t b (abs_le.mpr ht) hb
      have hid : Ra b =
          (u (pStar + b • e1Vec + (h / 2) • e0Vec) +
              u (pStar + b • e1Vec - (h / 2) • e0Vec)) / 2 -
            (u (pStar + b • e1Vec) + ((h : ℂ) ^ 2 / 8) * uxx (pStar + b • e1Vec)) := by
        dsimp only [Ra, A]
        rw [show pStar + (h / 2) • e0Vec + b • e1Vec = pStar + b • e1Vec + (h / 2) • e0Vec by abel,
          show pStar - (h / 2) • e0Vec + b • e1Vec = pStar + b • e1Vec - (h / 2) • e0Vec by abel]
        ring
      rwa [hid]
    have huxx_cd : ContDiff ℝ 2 uxx := hu.iteratedFDerivAlong [e0Vec, e0Vec] (by norm_num)
    have hu_yy := centeredDiff2_bound_four (C := |M₄|) (hu.of_le (by norm_num)) pStar e1Vec he1 hh
      fun b hb ↦ by simpa using hb4 0 b (by simp [(half_pos hh).le]) (abs_le.mpr hb)
    have huxx_yy := centeredDiff2_bound_two (C := |M₄|) huxx_cd pStar e1Vec he1 hh fun b hb ↦
      (norm_iteratedFDeriv_along_le 2 [e0Vec, e0Vec] (hu.of_le (by norm_num)) (by simp)
        (pStar + b • e1Vec)).trans
        (by simpa using hb4 0 b (by simp [(half_pos hh).le]) (abs_le.mpr hb))
    let s1 :=
      (u (pStar + h • e1Vec) - 2 * u pStar + u (pStar - h • e1Vec)) - (h : ℂ) ^ 2 * uyy pStar
    let s2 := uxx (pStar + h • e1Vec) - 2 * uxx pStar + uxx (pStar - h • e1Vec)
    let s3 := Ra h - 2 * Ra 0 + Ra (-h)
    have hid : (A h - 2 * A 0 + A (-h)) - (h : ℂ) ^ 2 * uyy pStar =
        s1 + ((h : ℂ) ^ 2 / 8) * s2 + s3 := by
      dsimp only [s1, s2, s3, Ra]
      simp only [zero_smul, add_zero, neg_smul, ← sub_eq_add_neg]; ring
    have hs3 : ‖s3‖ ≤ (|M₄| / 24) * h ^ 4 := by
      have hp := hRa h (by rw [abs_of_pos hh])
      have h0 := hRa 0 (by simp [hh.le])
      have hm := hRa (-h) (by rw [abs_neg, abs_of_pos hh])
      dsimp only [s3]
      calc ‖Ra h - 2 * Ra 0 + Ra (-h)‖
          ≤ ‖Ra h - 2 * Ra 0‖ + ‖Ra (-h)‖ := norm_add_le _ _
        _ ≤ ‖Ra h‖ + ‖(2 : ℂ) * Ra 0‖ + ‖Ra (-h)‖ := by gcongr; exact norm_sub_le _ _
        _ = ‖Ra h‖ + 2 * ‖Ra 0‖ + ‖Ra (-h)‖ := by rw [norm_mul, Complex.norm_ofNat]
        _ ≤ (|M₄| / 96) * h ^ 4 + 2 * ((|M₄| / 96) * h ^ 4) + (|M₄| / 96) * h ^ 4 := by gcongr
        _ = (|M₄| / 24) * h ^ 4 := by ring
    rw [hid]
    calc ‖s1 + ((h : ℂ) ^ 2 / 8) * s2 + s3‖
        ≤ ‖s1 + ((h : ℂ) ^ 2 / 8) * s2‖ + ‖s3‖ := norm_add_le _ _
      _ ≤ ‖s1‖ + ‖((h : ℂ) ^ 2 / 8) * s2‖ + ‖s3‖ := by gcongr; exact norm_add_le _ _
      _ = ‖s1‖ + (h ^ 2 / 8) * ‖s2‖ + ‖s3‖ := by
          rw [norm_mul, show ‖((h : ℂ) ^ 2 / 8)‖ = h ^ 2 / 8 by simp [abs_of_pos hh]]
      _ ≤ (|M₄| / 3) * h ^ 4 + (h ^ 2 / 8) * (2 * |M₄| * h ^ 2) + (|M₄| / 24) * h ^ 4 := by gcongr
      _ = (|M₄| / 3 + |M₄| / 4 + |M₄| / 24) * h ^ 4 := by ring
  have hux_eq : fderiv ℝ u pStar (EuclideanSpace.single 0 1) = ux pStar := by
    have h1 := TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv (hu.of_le (by norm_num))
      (fun _ : Fin 1 ↦ e0Vec) pStar
    have hof : List.ofFn (fun _ : Fin 1 ↦ e0Vec) = [e0Vec] := List.ofFn_succ
    rw [hof] at h1
    dsimp [ux]
    rw [h1, iteratedFDeriv_one_apply, ← e0Vec_def]
  let ed1 := D 0 - (ux pStar + ((h : ℂ) ^ 2 / 24) * uxxx pStar)
  let ed2 := (D h - 2 * D 0 + D (-h)) - (h : ℂ) ^ 2 * uyy_x pStar
  let ed3 := D 0 - ux pStar
  let ea1 := A 0 - (u pStar + ((h : ℂ) ^ 2 / 8) * uxx pStar)
  let ea2 := A 0 - u pStar
  let ea3 := (A h - 2 * A 0 + A (-h)) - (h : ℂ) ^ 2 * uyy pStar
  have htot_eq : sommerfeldHalfNode4Z sgn h k (sampleZ x₀ y₀ h u) m n -
        (fderiv ℝ u pStar (EuclideanSpace.single 0 1) + sgn * (Complex.I * k * u pStar)) =
      (ed1 + (1 / 24 : ℂ) * ed2 + (k ^ 2 * (h : ℂ) ^ 2 / 24) * ed3) +
        sgn * (Complex.I * k *
          (ea1 + ((h : ℂ) ^ 2 * k ^ 2 / 8) * ea2 + (1 / 8 : ℂ) * ea3)) := by
    rw [hstn, hux_eq]
    dsimp only [ed1, ed2, ed3, ea1, ea2, ea3]
    linear_combination
      ((h : ℂ) ^ 2 / 24) * hhelm_x + sgn * Complex.I * k * ((h : ℂ) ^ 2 / 8) * hhelm0
  have hbD : ‖ed1 + (1 / 24 : ℂ) * ed2 + (k ^ 2 * (h : ℂ) ^ 2 / 24) * ed3‖ ≤
      (|M₅| / 384 + (1 / 24) * (|M₅| / 3 + |M₅| / 12 + |M₅| / 96) + ‖k‖ ^ 2 * |M₃| / 192) *
        h ^ 4 := by
    calc ‖ed1 + (1 / 24 : ℂ) * ed2 + (k ^ 2 * (h : ℂ) ^ 2 / 24) * ed3‖
        ≤ ‖ed1 + (1 / 24 : ℂ) * ed2‖ + ‖(k ^ 2 * (h : ℂ) ^ 2 / 24) * ed3‖ := norm_add_le _ _
      _ ≤ ‖ed1‖ + ‖(1 / 24 : ℂ) * ed2‖ + ‖(k ^ 2 * (h : ℂ) ^ 2 / 24) * ed3‖ := by
          gcongr; exact norm_add_le _ _
      _ = ‖ed1‖ + (1 / 24 : ℝ) * ‖ed2‖ + (‖k‖ ^ 2 * h ^ 2 / 24) * ‖ed3‖ := by
          simp [abs_of_pos hh]
      _ ≤ (|M₅| / 384) * h ^ 4 + (1 / 24 : ℝ) * ((|M₅| / 3 + |M₅| / 12 + |M₅| / 96) * h ^ 4) +
            (‖k‖ ^ 2 * h ^ 2 / 24) * ((|M₃| / 8) * h ^ 2) := by gcongr
      _ = (|M₅| / 384 + (1 / 24) * (|M₅| / 3 + |M₅| / 12 + |M₅| / 96) +
            ‖k‖ ^ 2 * |M₃| / 192) * h ^ 4 := by ring
  have hbA : ‖ea1 + ((h : ℂ) ^ 2 * k ^ 2 / 8) * ea2 + (1 / 8 : ℂ) * ea3‖ ≤
      (|M₄| / 96 + ‖k‖ ^ 2 * |M₂| / 32 + (1 / 8) * (|M₄| / 3 + |M₄| / 4 + |M₄| / 24)) *
        h ^ 4 := by
    calc ‖ea1 + ((h : ℂ) ^ 2 * k ^ 2 / 8) * ea2 + (1 / 8 : ℂ) * ea3‖
        ≤ ‖ea1 + ((h : ℂ) ^ 2 * k ^ 2 / 8) * ea2‖ + ‖(1 / 8 : ℂ) * ea3‖ := norm_add_le _ _
      _ ≤ ‖ea1‖ + ‖((h : ℂ) ^ 2 * k ^ 2 / 8) * ea2‖ + ‖(1 / 8 : ℂ) * ea3‖ := by
          gcongr; exact norm_add_le _ _
      _ = ‖ea1‖ + (h ^ 2 * ‖k‖ ^ 2 / 8) * ‖ea2‖ + (1 / 8 : ℝ) * ‖ea3‖ := by
          simp [abs_of_pos hh]
      _ ≤ (|M₄| / 96) * h ^ 4 + (h ^ 2 * ‖k‖ ^ 2 / 8) * ((|M₂| / 4) * h ^ 2) +
            (1 / 8 : ℝ) * ((|M₄| / 3 + |M₄| / 4 + |M₄| / 24) * h ^ 4) := by gcongr
      _ = (|M₄| / 96 + ‖k‖ ^ 2 * |M₂| / 32 +
            (1 / 8) * (|M₄| / 3 + |M₄| / 4 + |M₄| / 24)) * h ^ 4 := by ring
  change ‖sommerfeldHalfNode4Z sgn h k (sampleZ x₀ y₀ h u) m n - _‖ ≤ Ctot * ‖h ^ 4‖
  rw [htot_eq, Real.norm_eq_abs, abs_pow, abs_of_pos hh]
  calc ‖(ed1 + (1 / 24 : ℂ) * ed2 + (k ^ 2 * (h : ℂ) ^ 2 / 24) * ed3) +
          sgn * (Complex.I * k * (ea1 + ((h : ℂ) ^ 2 * k ^ 2 / 8) * ea2 + (1 / 8 : ℂ) * ea3))‖
      ≤ ‖ed1 + (1 / 24 : ℂ) * ed2 + (k ^ 2 * (h : ℂ) ^ 2 / 24) * ed3‖ +
          ‖sgn * (Complex.I * k *
            (ea1 + ((h : ℂ) ^ 2 * k ^ 2 / 8) * ea2 + (1 / 8 : ℂ) * ea3))‖ := norm_add_le _ _
    _ = ‖ed1 + (1 / 24 : ℂ) * ed2 + (k ^ 2 * (h : ℂ) ^ 2 / 24) * ed3‖ +
          ‖sgn‖ * ‖k‖ * ‖ea1 + ((h : ℂ) ^ 2 * k ^ 2 / 8) * ea2 + (1 / 8 : ℂ) * ea3‖ := by
        simp [mul_assoc]
    _ ≤ _ + ‖sgn‖ * ‖k‖ * _ := add_le_add hbD
          (mul_le_mul_of_nonneg_left hbA (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    _ = Ctot * h ^ 4 := by dsimp [Ctot]; ring

/-- **Repaired Fourth-Order Right Sommerfeld Consistency Theorem**: for any $C^5$ function `u`
satisfying $\Delta u + k^2 u = 0$ in a neighborhood of the right boundary point `(xStar, yStar)`
and $(\partial_x u + i k u)(x_*, y_*) = 0$, the Britt--Tsynkov--Turkel half-node stencil
`sommerfeldRight4Z` is $\mathcal{O}(h^4)$ as $h \to 0^+$. -/
theorem sommerfeldRight4Z_isBigO {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : ContDiff ℝ 5 u) (xStar yStar : ℝ) (k : ℂ) (m n : ℤ)
    (hhelm : ∀ᶠ q in 𝓝 (!₂[xStar, yStar]), Δ u q + k ^ 2 * u q = 0)
    (hbc : fderiv ℝ u !₂[xStar, yStar] (EuclideanSpace.single 0 1) +
      Complex.I * k * u !₂[xStar, yStar] = 0) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun h : ℝ ↦
        sommerfeldRight4Z h k
          (sampleZ (xStar - ((m : ℝ) - 1 / 2) * h) (yStar - (n : ℝ) * h) h u) m n)
      (fun h : ℝ ↦ h ^ 4) := by
  have h := sommerfeldHalfNode4Z_residual_isBigO 1 hu xStar yStar k m n hhelm
  refine h.congr_left fun h' ↦ ?_
  simp [sommerfeldHalfNode4Z, sommerfeldRight4Z_def, hbc]

/-- **Repaired Fourth-Order Left Sommerfeld Consistency Theorem**: for any $C^5$ function `u`
satisfying $\Delta u + k^2 u = 0$ in a neighborhood of the left boundary point `(xStar, yStar)`
and $(\partial_x u - i k u)(x_*, y_*) = 0$, `sommerfeldLeft4Z` is $\mathcal{O}(h^4)$ as
$h \to 0^+$. -/
theorem sommerfeldLeft4Z_isBigO {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : ContDiff ℝ 5 u) (xStar yStar : ℝ) (k : ℂ) (m n : ℤ)
    (hhelm : ∀ᶠ q in 𝓝 (!₂[xStar, yStar]), Δ u q + k ^ 2 * u q = 0)
    (hbc : fderiv ℝ u !₂[xStar, yStar] (EuclideanSpace.single 0 1) -
      Complex.I * k * u !₂[xStar, yStar] = 0) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun h : ℝ ↦
        sommerfeldLeft4Z h k
          (sampleZ (xStar - ((m : ℝ) - 1 / 2) * h) (yStar - (n : ℝ) * h) h u) m n)
      (fun h : ℝ ↦ h ^ 4) := by
  have h := sommerfeldHalfNode4Z_residual_isBigO (-1) hu xStar yStar k m n hhelm
  refine h.congr_left fun h' ↦ ?_
  have hbc' : fderiv ℝ u !₂[xStar, yStar] (EuclideanSpace.single 0 1) +
      (-1 : ℂ) * (Complex.I * k * u !₂[xStar, yStar]) = 0 := by
    linear_combination hbc
  rw [hbc', sub_zero]
  simp [sommerfeldHalfNode4Z, sommerfeldLeft4Z_def, sub_eq_add_neg]

end Papers.arxiv_2103_12172
