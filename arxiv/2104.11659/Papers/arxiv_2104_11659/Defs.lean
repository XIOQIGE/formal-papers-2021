module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maikel W. M. C. Bertens, Ellen M. T. Vugts,
   Martijn J. H. Anthonissen, Jan H. M. ten Thije Boonkkamp, Wilbert L. IJzerman, "Numerical
   Methods for the Hyperbolic Monge-Ampère Equation Based on the Method of Characteristics",
   arXiv:2104.11659 (v1), https://arxiv.org/abs/2104.11659, DOI:
   https://doi.org/10.1007/s42985-022-00181-4. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.RCLike.Basic

/-!
# Strips, Bivariate Partial Derivatives, and Monge–Ampère Operators

Foundational definitions and calculus lemmas for second-order nonlinear partial differential
equations in two independent variables, general and standard hyperbolic Monge–Ampère equations,
parameterized base curves, strips of zeroth, first, and second order, first-, second-, and
third-order strip conditions, free versus characteristic strips, and the strip inclusion theorem.

## Main declarations

- `Papers.arxiv_2104_11659.partialX`, `Papers.arxiv_2104_11659.partialY`,
  `Papers.arxiv_2104_11659.partialXX`, `Papers.arxiv_2104_11659.partialXY`,
  `Papers.arxiv_2104_11659.partialYX`, `Papers.arxiv_2104_11659.partialYY`,
  `Papers.arxiv_2104_11659.hessianMatrix2D`, `Papers.arxiv_2104_11659.mongeAmpereDet`:
  bivariate partial derivatives, $2 \times 2$ Hessian matrix, and Monge–Ampère Hessian determinant
  $u_{xx} u_{yy} - u_{xy}^2$, with Schwarz symmetry (`partialXY_eq_partialYX`,
  `partialY_partialXX_eq_partialX_partialXY`, `partialY_partialXY_eq_partialX_partialYY`).
- `Papers.arxiv_2104_11659.GeneralMongeAmpereCoeffs`,
  `Papers.arxiv_2104_11659.IsGeneralMongeAmpereSol`, `Papers.arxiv_2104_11659.Jet2State`,
  `Papers.arxiv_2104_11659.IsIntegralSurface`, `Papers.arxiv_2104_11659.hyperbolicMAOp`,
  `Papers.arxiv_2104_11659.IsHyperbolicMASol`: general Monge–Ampère equation, second-order jet
  locus $F(x, y, u, p, q, r, s, t) = 0$, and standard hyperbolic Monge–Ampère equation
  $u_{xx} u_{yy} - u_{xy}^2 + f^2 = 0$.
- `Papers.arxiv_2104_11659.BaseCurve`, `Papers.arxiv_2104_11659.Strip0`,
  `Papers.arxiv_2104_11659.Strip1`, `Papers.arxiv_2104_11659.Strip2Gen`,
  `Papers.arxiv_2104_11659.Strip2`: parameterized curves and strips of order $0$, $1$, and $2$,
  together with strip conditions, induced strips of integral surfaces, free versus characteristic
  pointwise and curve predicates, and the strip inclusion theorem
  `Papers.arxiv_2104_11659.strip1_lies_on_integral_surface`.

## Source correspondence

`ms.tex` (`arXiv:2104.11659v1`):
- Section 1 (`ms.tex:55–143`), Equations (1)–(2): `GeneralMongeAmpereCoeffs`,
  `IsGeneralMongeAmpereSol`, `mongeAmpereDet`, `IsHyperbolicMASol`, `standardHyperbolicMACoeffs`,
  `isGeneralMongeAmpereSol_standard_iff`.
- Section 2 (`ms.tex:144–163`), Equation (3): `Jet2State`, `jet2Of`,
  `IsIntegralSurface`, `hyperbolicMAOp`, `isIntegralSurface_hyperbolicMAOp_iff`.
- Section 2.1 (`ms.tex:164–380`), Equations (4)–(12): `BaseCurve`, `BaseCurve.IsRegularAt`,
  `BaseCurve.IsRegularOn`, `Strip0`, `Strip1`, `Strip1.SatisfiesStripCondAt`,
  `Strip1.SatisfiesStripCondOn`, `inducedStrip1`, `inducedStrip1_satisfiesStripCondAt`,
  `Strip2Gen`, `Strip2`, `inducedStrip2`, `inducedStrip2_satisfiesStripCond2At`,
  `third_order_strip_r`, `third_order_strip_s`, `third_order_strip_t`, `IsSecondOrderExtension`,
  `Strip1.IsFreeAt`, `Strip1.IsCharacteristicAt`, `Strip2.IsIntegralStripOn`,
  `vertical_strip_isFreeAt_hyperbolicMA`, `deriv_signedVerticalDist_eq_zero`,
  `strip1_lies_on_integral_surface`.
-/

public section

open scoped ContDiff

namespace Papers.arxiv_2104_11659

/-! ### 1. Bivariate Partial Derivatives, Schwarz Symmetry, and Hessian Determinant -/

/-- First partial derivative $u_x(x, y)$ of a bivariate function $u : \mathbb{R} \times \mathbb{R}
\to \mathbb{R}$ at $z = (x, y)$. -/
noncomputable def partialX (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ u (x, z.2)) z.1

lemma partialX_def (u : ℝ × ℝ → ℝ) :
    partialX u = fun z ↦ deriv (fun x ↦ u (x, z.2)) z.1 := by rfl

@[simp, grind =]
lemma partialX_apply (u : ℝ × ℝ → ℝ) (x y : ℝ) :
    partialX u (x, y) = deriv (fun s ↦ u (s, y)) x := by rfl

/-- First partial derivative $u_y(x, y)$ of a bivariate function $u : \mathbb{R} \times \mathbb{R}
\to \mathbb{R}$ at $z = (x, y)$. -/
noncomputable def partialY (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  deriv (fun y ↦ u (z.1, y)) z.2

lemma partialY_def (u : ℝ × ℝ → ℝ) :
    partialY u = fun z ↦ deriv (fun y ↦ u (z.1, y)) z.2 := by rfl

@[simp, grind =]
lemma partialY_apply (u : ℝ × ℝ → ℝ) (x y : ℝ) :
    partialY u (x, y) = deriv (fun s ↦ u (x, s)) y := by rfl

/-- Second partial derivative $r = u_{xx} = (u_x)_x$ at $z = (x, y)$. -/
noncomputable def partialXX (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  partialX (partialX u) z

lemma partialXX_def (u : ℝ × ℝ → ℝ) :
    partialXX u = partialX (partialX u) := by rfl

@[simp, grind =]
lemma partialXX_apply (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    partialXX u z = partialX (partialX u) z := by rfl

/-- Mixed second partial derivative $s = u_{xy} = (u_x)_y$ at $z = (x, y)$. -/
noncomputable def partialXY (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  partialY (partialX u) z

lemma partialXY_def (u : ℝ × ℝ → ℝ) :
    partialXY u = partialY (partialX u) := by rfl

@[simp, grind =]
lemma partialXY_apply (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    partialXY u z = partialY (partialX u) z := by rfl

/-- Mixed second partial derivative $\tilde{s} = u_{yx} = (u_y)_x$ at $z = (x, y)$. -/
noncomputable def partialYX (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  partialX (partialY u) z

lemma partialYX_def (u : ℝ × ℝ → ℝ) :
    partialYX u = partialX (partialY u) := by rfl

@[simp, grind =]
lemma partialYX_apply (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    partialYX u z = partialX (partialY u) z := by rfl

/-- Second partial derivative $t = u_{yy} = (u_y)_y$ at $z = (x, y)$. -/
noncomputable def partialYY (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  partialY (partialY u) z

lemma partialYY_def (u : ℝ × ℝ → ℝ) :
    partialYY u = partialY (partialY u) := by rfl

@[simp, grind =]
lemma partialYY_apply (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    partialYY u z = partialY (partialY u) z := by rfl

/-- The $2 \times 2$ Hessian matrix $\begin{pmatrix} u_{xx} & u_{xy} \\ u_{yx} & u_{yy}
\end{pmatrix}$ of $u$ at $z$. -/
noncomputable def hessianMatrix2D (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => partialXX u z
    | ⟨0, _⟩, ⟨1, _⟩ => partialXY u z
    | ⟨1, _⟩, ⟨0, _⟩ => partialYX u z
    | ⟨1, _⟩, ⟨1, _⟩ => partialYY u z

lemma hessianMatrix2D_def (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    hessianMatrix2D u z = Matrix.of fun i j ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => partialXX u z
      | ⟨0, _⟩, ⟨1, _⟩ => partialXY u z
      | ⟨1, _⟩, ⟨0, _⟩ => partialYX u z
      | ⟨1, _⟩, ⟨1, _⟩ => partialYY u z := by rfl

/-- The Monge–Ampère Hessian determinant expression $u_{xx} u_{yy} - u_{xy}^2$ at $z$. -/
noncomputable def mongeAmpereDet (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  partialXX u z * partialYY u z - partialXY u z ^ 2

lemma mongeAmpereDet_def (u : ℝ × ℝ → ℝ) :
    mongeAmpereDet u = fun z ↦ partialXX u z * partialYY u z - partialXY u z ^ 2 := by rfl

@[simp, grind =]
lemma mongeAmpereDet_apply (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    mongeAmpereDet u z = partialXX u z * partialYY u z - partialXY u z ^ 2 := by rfl

/-- First coordinate slice differentiability from Fréchet differentiability on $\mathbb{R}^2$. -/
theorem hasDerivAt_sectionX {u : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {L : ℝ × ℝ →L[ℝ] ℝ}
    (hu : HasFDerivAt u L z) :
    HasDerivAt (fun x ↦ u (x, z.2)) (L (1, 0)) z.1 := by
  have hslice : HasDerivAt (fun x : ℝ ↦ (x, z.2)) (1, 0) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  exact hu.comp_hasDerivAt z.1 hslice

/-- Second coordinate slice differentiability from Fréchet differentiability on $\mathbb{R}^2$. -/
theorem hasDerivAt_sectionY {u : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {L : ℝ × ℝ →L[ℝ] ℝ}
    (hu : HasFDerivAt u L z) :
    HasDerivAt (fun y ↦ u (z.1, y)) (L (0, 1)) z.2 := by
  have hslice : HasDerivAt (fun y : ℝ ↦ (z.1, y)) (0, 1) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  exact hu.comp_hasDerivAt z.2 hslice

/-- For $u$ differentiable at $z$, `partialX u z` agrees with `fderiv ℝ u z (1, 0)`. -/
theorem partialX_eq_fderiv {u : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hu : DifferentiableAt ℝ u z) :
    partialX u z = fderiv ℝ u z (1, 0) :=
  (hasDerivAt_sectionX hu.hasFDerivAt).deriv

/-- For $u$ differentiable at $z$, `partialY u z` agrees with `fderiv ℝ u z (0, 1)`. -/
theorem partialY_eq_fderiv {u : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hu : DifferentiableAt ℝ u z) :
    partialY u z = fderiv ℝ u z (0, 1) :=
  (hasDerivAt_sectionY hu.hasFDerivAt).deriv

private lemma prod_decomp (v : ℝ × ℝ) :
    v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
  ext <;> simp

/-- Chain rule along a planar curve $\lambda \mapsto (X(\lambda), Y(\lambda))$ for a differentiable
bivariate function $u$. -/
theorem hasDerivAt_comp_curve {u : ℝ × ℝ → ℝ} {X Y : ℝ → ℝ} {l : ℝ} {dx dy : ℝ}
    (hu : DifferentiableAt ℝ u (X l, Y l)) (hX : HasDerivAt X dx l) (hY : HasDerivAt Y dy l) :
    HasDerivAt (fun s ↦ u (X s, Y s))
      (partialX u (X l, Y l) * dx + partialY u (X l, Y l) * dy) l := by
  have hXY : HasDerivAt (fun s ↦ (X s, Y s)) (dx, dy) l := hX.prodMk hY
  have hcomp := hu.hasFDerivAt.comp_hasDerivAt l hXY
  have heq : fderiv ℝ u (X l, Y l) (dx, dy) =
      partialX u (X l, Y l) * dx + partialY u (X l, Y l) * dy := by
    rw [partialX_eq_fderiv hu, partialY_eq_fderiv hu]
    conv_lhs => rw [prod_decomp (dx, dy)]
    rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul]
    simp only [smul_eq_mul]
    ring
  exact heq ▸ hcomp

/-- Derivative formula along a planar curve $\lambda \mapsto (X(\lambda), Y(\lambda))$. -/
theorem deriv_comp_curve {u : ℝ × ℝ → ℝ} {X Y : ℝ → ℝ} {l : ℝ}
    (hu : DifferentiableAt ℝ u (X l, Y l))
    (hX : DifferentiableAt ℝ X l) (hY : DifferentiableAt ℝ Y l) :
    deriv (fun s ↦ u (X s, Y s)) l =
      partialX u (X l, Y l) * deriv X l + partialY u (X l, Y l) * deriv Y l :=
  (hasDerivAt_comp_curve hu hX.hasDerivAt hY.hasDerivAt).deriv

/-- Smoothness transfer: if $u$ is $C^{n+1}$ at $z$ ($n \in \mathbb{N}$), then `partialX u` is
$C^n$ at $z$. -/
theorem contDiffAt_partialX {u : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {n : ℕ}
    (hu : ContDiffAt ℝ (↑(n + 1) : ℕ∞ω) u z) :
    ContDiffAt ℝ (n : ℕ∞ω) (partialX u) z := by
  have hfd : ContDiffAt ℝ (n : ℕ∞ω) (fun w ↦ fderiv ℝ u w (1, 0)) z := by
    have h1 : ContDiffAt ℝ (n : ℕ∞ω) (fderiv ℝ u) z := by
      simpa using hu.fderiv_right (m := (n : ℕ∞ω)) (by norm_cast)
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp z h1
  obtain ⟨U, hU, hUdiff⟩ :=
    hu.contDiffOn (m := (↑(n + 1) : ℕ∞ω)) le_rfl (by simp)
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVopen, hzV⟩
  refine hfd.congr_of_eventuallyEq ?_
  filter_upwards [hVopen.mem_nhds hzV] with w hw
  have hw_cd : ContDiffAt ℝ (↑(n + 1) : ℕ∞ω) u w :=
    (hUdiff.mono hVU w hw).contDiffAt (hVopen.mem_nhds hw)
  exact partialX_eq_fderiv (hw_cd.differentiableAt (by norm_cast))

/-- Smoothness transfer: if $u$ is $C^{n+1}$ at $z$ ($n \in \mathbb{N}$), then `partialY u` is
$C^n$ at $z$. -/
theorem contDiffAt_partialY {u : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {n : ℕ}
    (hu : ContDiffAt ℝ (↑(n + 1) : ℕ∞ω) u z) :
    ContDiffAt ℝ (n : ℕ∞ω) (partialY u) z := by
  have hfd : ContDiffAt ℝ (n : ℕ∞ω) (fun w ↦ fderiv ℝ u w (0, 1)) z := by
    have h1 : ContDiffAt ℝ (n : ℕ∞ω) (fderiv ℝ u) z := by
      simpa using hu.fderiv_right (m := (n : ℕ∞ω)) (by norm_cast)
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.contDiffAt.comp z h1
  obtain ⟨U, hU, hUdiff⟩ :=
    hu.contDiffOn (m := (↑(n + 1) : ℕ∞ω)) le_rfl (by simp)
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVopen, hzV⟩
  refine hfd.congr_of_eventuallyEq ?_
  filter_upwards [hVopen.mem_nhds hzV] with w hw
  have hw_cd : ContDiffAt ℝ (↑(n + 1) : ℕ∞ω) u w :=
    (hUdiff.mono hVU w hw).contDiffAt (hVopen.mem_nhds hw)
  exact partialY_eq_fderiv (hw_cd.differentiableAt (by norm_cast))

/-- **Schwarz symmetry of mixed partials** ($u_{xy} = u_{yx}$) for any $u$ that is $C^2$ at $z$. -/
theorem partialXY_eq_partialYX {u : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u z) :
    partialXY u z = partialYX u z := by
  have hsymm : IsSymmSndFDerivAt ℝ u z :=
    hu.isSymmSndFDerivAt (by simp)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  obtain ⟨U, hU, hUdiff⟩ := hu.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVopen, hzV⟩
  have hevX : partialX u =ᶠ[nhds z] fun w ↦ fderiv ℝ u w (1, 0) := by
    filter_upwards [hVopen.mem_nhds hzV] with w hw
    exact partialX_eq_fderiv
      (((hUdiff.mono hVU w hw).contDiffAt (hVopen.mem_nhds hw)).differentiableAt two_ne_zero)
  have hevY : partialY u =ᶠ[nhds z] fun w ↦ fderiv ℝ u w (0, 1) := by
    filter_upwards [hVopen.mem_nhds hzV] with w hw
    exact partialY_eq_fderiv
      (((hUdiff.mono hVU w hw).contDiffAt (hVopen.mem_nhds hw)).differentiableAt two_ne_zero)
  have happX : HasFDerivAt (fun w ↦ fderiv ℝ u w (1, 0))
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp (fderiv ℝ (fderiv ℝ u) z)) z :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp z hfd_diff.hasFDerivAt
  have happY : HasFDerivAt (fun w ↦ fderiv ℝ u w (0, 1))
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ u) z)) z :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp z hfd_diff.hasFDerivAt
  have hpX : HasFDerivAt (partialX u) _ z := happX.congr_of_eventuallyEq hevX
  have hpY : HasFDerivAt (partialY u) _ z := happY.congr_of_eventuallyEq hevY
  rcases z with ⟨x, y⟩
  rw [partialXY_apply, partialY_apply, (hasDerivAt_sectionY hpX).deriv,
    partialYX_apply, partialX_apply, (hasDerivAt_sectionX hpY).deriv]
  simpa using (hsymm.eq (1, 0) (0, 1)).symm

/-- For $u$ of class $C^2$ at $z$, the determinant of `hessianMatrix2D u z` equals
`mongeAmpereDet u z` ($u_{xx} u_{yy} - u_{xy}^2$). -/
theorem det_hessianMatrix2D_eq_mongeAmpereDet {u : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u z) :
    (hessianMatrix2D u z).det = mongeAmpereDet u z := by
  rw [Matrix.det_fin_two, hessianMatrix2D_def, mongeAmpereDet_apply, ← partialXY_eq_partialYX hu]
  simp [sq]

/-- Third-order mixed partial symmetry $r_y = s_x$ ($u_{xxy} = u_{xyx}$) for $C^3$ functions. -/
theorem partialY_partialXX_eq_partialX_partialXY {u : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hu : ContDiffAt ℝ 3 u z) :
    partialY (partialXX u) z = partialX (partialXY u) z := by
  have hp : ContDiffAt ℝ 2 (partialX u) z := contDiffAt_partialX (n := 2) hu
  exact partialXY_eq_partialYX hp

/-- Third-order mixed partial symmetry $s_y = t_x$ ($u_{xyy} = u_{yyx}$) for $C^3$ functions. -/
theorem partialY_partialXY_eq_partialX_partialYY {u : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hu : ContDiffAt ℝ 3 u z) :
    partialY (partialXY u) z = partialX (partialYY u) z := by
  have hq : ContDiffAt ℝ 2 (partialY u) z := contDiffAt_partialY (n := 2) hu
  have hev : partialXY u =ᶠ[nhds z] partialYX u := by
    obtain ⟨U, hU, hUdiff⟩ := hu.contDiffOn (m := 3) le_rfl (by simp)
    rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVopen, hzV⟩
    filter_upwards [hVopen.mem_nhds hzV] with w hw
    have hw3 : ContDiffAt ℝ 3 u w := (hUdiff.mono hVU w hw).contDiffAt (hVopen.mem_nhds hw)
    exact partialXY_eq_partialYX (hw3.of_le (by decide))
  rcases z with ⟨x, y⟩
  have hslice : (fun s ↦ partialXY u (x, s)) =ᶠ[nhds y] (fun s ↦ partialYX u (x, s)) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ (x, s)) y :=
      continuousAt_const.prodMk continuousAt_id
    exact hcont.eventually hev
  rw [partialY_apply, hslice.deriv_eq, ← partialY_apply]
  exact partialXY_eq_partialYX hq

/-! ### 2. General Second-Order PDEs and Monge–Ampère Equations -/

/-- State tuple $(x, y, u, p, q, r, s, t) \in \mathbb{R}^8$ representing a second-order jet of a
scalar function $u(x, y)$. -/
@[ext]
structure Jet2State where
  /-- First spatial coordinate $x$. -/
  x : ℝ
  /-- Second spatial coordinate $y$. -/
  y : ℝ
  /-- Function value $u$. -/
  u : ℝ
  /-- First $x$-derivative $p = u_x$. -/
  p : ℝ
  /-- First $y$-derivative $q = u_y$. -/
  q : ℝ
  /-- Second derivative $r = u_{xx}$. -/
  r : ℝ
  /-- Mixed second derivative $s = u_{xy}$. -/
  s : ℝ
  /-- Second derivative $t = u_{yy}$. -/
  t : ℝ

/-- Evaluate the second-order jet $(x, y, u, u_x, u_y, u_{xx}, u_{xy}, u_{yy})$ of $u$ at $z$. -/
noncomputable def jet2Of (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : Jet2State where
  x := z.1
  y := z.2
  u := u z
  p := partialX u z
  q := partialY u z
  r := partialXX u z
  s := partialXY u z
  t := partialYY u z

lemma jet2Of_def (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    jet2Of u z = ⟨z.1, z.2, u z, partialX u z, partialY u z,
      partialXX u z, partialXY u z, partialYY u z⟩ := by rfl

@[simp, grind =] lemma jet2Of_x (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : (jet2Of u z).x = z.1 := by rfl
@[simp, grind =] lemma jet2Of_y (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : (jet2Of u z).y = z.2 := by rfl
@[simp, grind =] lemma jet2Of_u (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : (jet2Of u z).u = u z := by rfl
@[simp, grind =] lemma jet2Of_p (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    (jet2Of u z).p = partialX u z := by rfl
@[simp, grind =] lemma jet2Of_q (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    (jet2Of u z).q = partialY u z := by rfl
@[simp, grind =] lemma jet2Of_r (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    (jet2Of u z).r = partialXX u z := by rfl
@[simp, grind =] lemma jet2Of_s (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    (jet2Of u z).s = partialXY u z := by rfl
@[simp, grind =] lemma jet2Of_t (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    (jet2Of u z).t = partialYY u z := by rfl

/-- First-order jet coefficient functions $(A, B, C, D, E)$ of the general Monge–Ampère equation
$A(u_{xx} u_{yy} - u_{xy}^2) + B u_{xx} + C u_{xy} + D u_{yy} + E = 0$, each depending on
$(x, y, u, u_x, u_y)$. -/
@[ext]
structure GeneralMongeAmpereCoeffs where
  /-- Coefficient $A(x, y, u, p, q)$ of the Hessian determinant $u_{xx} u_{yy} - u_{xy}^2$. -/
  A : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  /-- Coefficient $B(x, y, u, p, q)$ of $u_{xx}$. -/
  B : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  /-- Coefficient $C(x, y, u, p, q)$ of $u_{xy}$. -/
  C : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  /-- Coefficient $D(x, y, u, p, q)$ of $u_{yy}$. -/
  D : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  /-- Zero-order term $E(x, y, u, p, q)$. -/
  E : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ

/-- PDE operator for the general Monge–Ampère equation on `Jet2State`. -/
def GeneralMongeAmpereCoeffs.evalJet (c : GeneralMongeAmpereCoeffs) (j : Jet2State) : ℝ :=
  c.A j.x j.y j.u j.p j.q * (j.r * j.t - j.s ^ 2) +
    c.B j.x j.y j.u j.p j.q * j.r +
    c.C j.x j.y j.u j.p j.q * j.s +
    c.D j.x j.y j.u j.p j.q * j.t +
    c.E j.x j.y j.u j.p j.q

lemma GeneralMongeAmpereCoeffs.evalJet_def (c : GeneralMongeAmpereCoeffs) (j : Jet2State) :
    c.evalJet j =
      c.A j.x j.y j.u j.p j.q * (j.r * j.t - j.s ^ 2) +
        c.B j.x j.y j.u j.p j.q * j.r +
        c.C j.x j.y j.u j.p j.q * j.s +
        c.D j.x j.y j.u j.p j.q * j.t +
        c.E j.x j.y j.u j.p j.q := by rfl

@[simp, grind =]
lemma GeneralMongeAmpereCoeffs.evalJet_apply (c : GeneralMongeAmpereCoeffs) (j : Jet2State) :
    c.evalJet j =
      c.A j.x j.y j.u j.p j.q * (j.r * j.t - j.s ^ 2) +
        c.B j.x j.y j.u j.p j.q * j.r +
        c.C j.x j.y j.u j.p j.q * j.s +
        c.D j.x j.y j.u j.p j.q * j.t +
        c.E j.x j.y j.u j.p j.q := by rfl

/-- An integral surface $z = u(x, y)$ of a general second-order PDE $F(x, y, u, p, q, r, s, t) = 0$
on $\Omega \subseteq \mathbb{R}^2$. -/
def IsIntegralSurface (F : Jet2State → ℝ) (Ω : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ z ∈ Ω, F (jet2Of u z) = 0

lemma isIntegralSurface_def (F : Jet2State → ℝ) (Ω : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) :
    IsIntegralSurface F Ω u = ∀ z ∈ Ω, F (jet2Of u z) = 0 := by rfl

@[simp, grind =]
lemma isIntegralSurface_iff {F : Jet2State → ℝ} {Ω : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} :
    IsIntegralSurface F Ω u ↔ ∀ z ∈ Ω, F (jet2Of u z) = 0 := by rfl

/-- Solution predicate for the general Monge–Ampère equation on $\Omega$. -/
def IsGeneralMongeAmpereSol (c : GeneralMongeAmpereCoeffs) (Ω : Set (ℝ × ℝ))
    (u : ℝ × ℝ → ℝ) : Prop :=
  IsIntegralSurface c.evalJet Ω u

lemma isGeneralMongeAmpereSol_def (c : GeneralMongeAmpereCoeffs) (Ω : Set (ℝ × ℝ))
    (u : ℝ × ℝ → ℝ) :
    IsGeneralMongeAmpereSol c Ω u = IsIntegralSurface c.evalJet Ω u := by rfl

@[simp, grind =]
lemma isGeneralMongeAmpereSol_iff {c : GeneralMongeAmpereCoeffs} {Ω : Set (ℝ × ℝ)}
    {u : ℝ × ℝ → ℝ} :
    IsGeneralMongeAmpereSol c Ω u ↔ ∀ z ∈ Ω, c.evalJet (jet2Of u z) = 0 := by rfl

/-- The standard hyperbolic Monge–Ampère operator
$F(x, y, u, p, q, r, s, t) = r t - s^2 + f(x, y)^2$. -/
def hyperbolicMAOp (f : ℝ × ℝ → ℝ) (j : Jet2State) : ℝ :=
  j.r * j.t - j.s ^ 2 + f (j.x, j.y) ^ 2

lemma hyperbolicMAOp_def (f : ℝ × ℝ → ℝ) :
    hyperbolicMAOp f = fun j ↦ j.r * j.t - j.s ^ 2 + f (j.x, j.y) ^ 2 := by rfl

@[simp, grind =]
lemma hyperbolicMAOp_apply (f : ℝ × ℝ → ℝ) (j : Jet2State) :
    hyperbolicMAOp f j = j.r * j.t - j.s ^ 2 + f (j.x, j.y) ^ 2 := by rfl

/-- Solution predicate for the standard hyperbolic Monge–Ampère equation
$u_{xx} u_{yy} - u_{xy}^2 + f(x, y)^2 = 0$ on $\Omega$. -/
def IsHyperbolicMASol (f : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ z ∈ Ω, mongeAmpereDet u z + f z ^ 2 = 0

lemma isHyperbolicMASol_def (f : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) :
    IsHyperbolicMASol f Ω u = ∀ z ∈ Ω, mongeAmpereDet u z + f z ^ 2 = 0 := by rfl

@[simp, grind =]
lemma isHyperbolicMASol_iff {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} :
    IsHyperbolicMASol f Ω u ↔ ∀ z ∈ Ω, mongeAmpereDet u z + f z ^ 2 = 0 := by rfl

/-- `IsIntegralSurface (hyperbolicMAOp f) Ω u` is equivalent to `IsHyperbolicMASol f Ω u`. -/
theorem isIntegralSurface_hyperbolicMAOp_iff (f : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ))
    (u : ℝ × ℝ → ℝ) :
    IsIntegralSurface (hyperbolicMAOp f) Ω u ↔ IsHyperbolicMASol f Ω u := by
  simp [IsIntegralSurface, IsHyperbolicMASol, hyperbolicMAOp_apply, mongeAmpereDet_apply]

/-- Specialization of `GeneralMongeAmpereCoeffs` with $A = 1$, $B = C = D = 0$, and $E = f(x,y)^2$
recovering `hyperbolicMAOp f`. -/
def standardHyperbolicMACoeffs (f : ℝ × ℝ → ℝ) : GeneralMongeAmpereCoeffs where
  A _ _ _ _ _ := 1
  B _ _ _ _ _ := 0
  C _ _ _ _ _ := 0
  D _ _ _ _ _ := 0
  E x y _ _ _ := f (x, y) ^ 2

/-- Evaluating `standardHyperbolicMACoeffs f` on any 2-jet equals `hyperbolicMAOp f`. -/
@[grind =]
theorem standardHyperbolicMACoeffs_evalJet (f : ℝ × ℝ → ℝ) (j : Jet2State) :
    (standardHyperbolicMACoeffs f).evalJet j = hyperbolicMAOp f j := by
  simp [standardHyperbolicMACoeffs, GeneralMongeAmpereCoeffs.evalJet_apply, hyperbolicMAOp_apply]

/-- Solving the standard hyperbolic Monge–Ampère equation is equivalent to solving the general
Monge–Ampère equation with `standardHyperbolicMACoeffs f`. -/
theorem isGeneralMongeAmpereSol_standard_iff (f : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ))
    (u : ℝ × ℝ → ℝ) :
    IsGeneralMongeAmpereSol (standardHyperbolicMACoeffs f) Ω u ↔ IsHyperbolicMASol f Ω u := by
  rw [isGeneralMongeAmpereSol_def, ← isIntegralSurface_hyperbolicMAOp_iff]
  simp only [isIntegralSurface_iff, standardHyperbolicMACoeffs_evalJet]

/-! ### 3. Base Curves, Higher-Order Strips, and Strip Conditions -/

/-- Parameterized planar base curve $C_{\mathrm{b}} : \lambda \mapsto (X(\lambda), Y(\lambda))$. -/
@[ext]
structure BaseCurve where
  /-- First planar coordinate $X(\lambda)$. -/
  X : ℝ → ℝ
  /-- Second planar coordinate $Y(\lambda)$. -/
  Y : ℝ → ℝ

/-- Pointwise coordinate evaluation `(γ.X l, γ.Y l)` of a `BaseCurve`. -/
def BaseCurve.eval (γ : BaseCurve) (l : ℝ) : ℝ × ℝ := (γ.X l, γ.Y l)

@[simp, grind =]
lemma BaseCurve.eval_apply (γ : BaseCurve) (l : ℝ) : γ.eval l = (γ.X l, γ.Y l) := by rfl

/-- Pointwise regularity of a base curve at $\lambda$: differentiability with
$X_\lambda(\lambda)^2 + Y_\lambda(\lambda)^2 \neq 0$. -/
def BaseCurve.IsRegularAt (γ : BaseCurve) (l : ℝ) : Prop :=
  DifferentiableAt ℝ γ.X l ∧ DifferentiableAt ℝ γ.Y l ∧
    deriv γ.X l ^ 2 + deriv γ.Y l ^ 2 ≠ 0

lemma BaseCurve.isRegularAt_def (γ : BaseCurve) (l : ℝ) :
    γ.IsRegularAt l = (DifferentiableAt ℝ γ.X l ∧ DifferentiableAt ℝ γ.Y l ∧
      deriv γ.X l ^ 2 + deriv γ.Y l ^ 2 ≠ 0) := by rfl

@[simp, grind =]
lemma BaseCurve.isRegularAt_iff {γ : BaseCurve} {l : ℝ} :
    γ.IsRegularAt l ↔ DifferentiableAt ℝ γ.X l ∧ DifferentiableAt ℝ γ.Y l ∧
      deriv γ.X l ^ 2 + deriv γ.Y l ^ 2 ≠ 0 := by rfl

/-- Regularity of a base curve across a parameter set $I \subseteq \mathbb{R}$. -/
def BaseCurve.IsRegularOn (γ : BaseCurve) (I : Set ℝ) : Prop :=
  ∀ l ∈ I, γ.IsRegularAt l

@[simp, grind =]
lemma BaseCurve.isRegularOn_iff {γ : BaseCurve} {I : Set ℝ} :
    γ.IsRegularOn I ↔ ∀ l ∈ I, γ.IsRegularAt l := by rfl

/-- Non-vanishing of $X_\lambda^2 + Y_\lambda^2$ is equivalent to $(X_\lambda, Y_\lambda) \neq
(0, 0)$. -/
theorem BaseCurve.sq_add_sq_ne_zero_iff (dx dy : ℝ) :
    dx ^ 2 + dy ^ 2 ≠ 0 ↔ (dx, dy) ≠ (0, 0) := by
  constructor
  · rintro h ⟨rfl, rfl⟩
    exact h (by norm_num)
  · intro h hsum
    apply h
    have hx : dx = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
    have hy : dy = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
    exact Prod.ext hx hy

/-- Zeroth-order spatial curve $C_0 : \lambda \mapsto (X(\lambda), Y(\lambda), U(\lambda))$ in
$(x, y, z)$-space. -/
@[ext]
structure Strip0 extends BaseCurve where
  /-- Height coordinate $U(\lambda)$ along the curve. -/
  U : ℝ → ℝ

/-- Projection of $C_0$ onto the $(x, y)$-plane yields its base curve $C_{\mathrm{b}}$. -/
@[simp, grind =]
lemma Strip0.proj_xy (c : Strip0) (l : ℝ) :
    ((c.X l, c.Y l, c.U l).1, (c.X l, c.Y l, c.U l).2.1) = c.toBaseCurve.eval l := by rfl

/-- First-order strip $C_1 : \lambda \mapsto (X(\lambda), Y(\lambda), U(\lambda), P(\lambda),
Q(\lambda))$ pairing $C_0$ with tangent-plane slopes $(P, Q)$. -/
@[ext]
structure Strip1 extends Strip0 where
  /-- First tangent-plane slope $P(\lambda)$. -/
  P : ℝ → ℝ
  /-- Second tangent-plane slope $Q(\lambda)$. -/
  Q : ℝ → ℝ

/-- Tangent vector $\mathbf{v}(\lambda) = (X_\lambda, Y_\lambda, U_\lambda)$ to $C_0$. -/
noncomputable def Strip1.tangentVec (σ : Strip1) (l : ℝ) : Fin 3 → ℝ :=
  ![deriv σ.X l, deriv σ.Y l, deriv σ.U l]

/-- Normal vector $\mathbf{n}(\lambda) = (P(\lambda), Q(\lambda), -1)$ of the tangent plane along
$C_1$. -/
def Strip1.normalVec (σ : Strip1) (l : ℝ) : Fin 3 → ℝ :=
  ![σ.P l, σ.Q l, -1]

/-- First-order strip condition $P X_\lambda + Q Y_\lambda - U_\lambda = 0$ at $\lambda$. -/
def Strip1.SatisfiesStripCondAt (σ : Strip1) (l : ℝ) : Prop :=
  σ.P l * deriv σ.X l + σ.Q l * deriv σ.Y l - deriv σ.U l = 0

lemma Strip1.satisfiesStripCondAt_def (σ : Strip1) (l : ℝ) :
    σ.SatisfiesStripCondAt l =
      (σ.P l * deriv σ.X l + σ.Q l * deriv σ.Y l - deriv σ.U l = 0) := by rfl

@[simp, grind =]
lemma Strip1.satisfiesStripCondAt_iff {σ : Strip1} {l : ℝ} :
    σ.SatisfiesStripCondAt l ↔
      σ.P l * deriv σ.X l + σ.Q l * deriv σ.Y l - deriv σ.U l = 0 := by rfl

/-- First-order strip condition on an interval or set $I \subseteq \mathbb{R}$. -/
def Strip1.SatisfiesStripCondOn (σ : Strip1) (I : Set ℝ) : Prop :=
  ∀ l ∈ I, σ.SatisfiesStripCondAt l

@[simp, grind =]
lemma Strip1.satisfiesStripCondOn_iff {σ : Strip1} {I : Set ℝ} :
    σ.SatisfiesStripCondOn I ↔ ∀ l ∈ I, σ.SatisfiesStripCondAt l := by rfl

/-- Orthogonality $\mathbf{v} \cdot \mathbf{n} = 0$ is equivalent to the first-order strip
condition $P X_\lambda + Q Y_\lambda - U_\lambda = 0$. -/
theorem Strip1.dot_tangent_normal_eq_zero_iff (σ : Strip1) (l : ℝ) :
    (∑ i : Fin 3, σ.tangentVec l i * σ.normalVec l i) = 0 ↔ σ.SatisfiesStripCondAt l := by
  simp only [Strip1.tangentVec, Strip1.normalVec, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Strip1.satisfiesStripCondAt_iff]
  constructor <;> intro h <;> linarith

/-- The $C_1$-strip naturally induced by a surface $z = u(x, y)$ along a base curve $\gamma$. -/
noncomputable def inducedStrip1 (u : ℝ × ℝ → ℝ) (γ : BaseCurve) : Strip1 where
  X := γ.X
  Y := γ.Y
  U l := u (γ.X l, γ.Y l)
  P l := partialX u (γ.X l, γ.Y l)
  Q l := partialY u (γ.X l, γ.Y l)

@[simp, grind =] lemma inducedStrip1_X (u : ℝ × ℝ → ℝ) (γ : BaseCurve) :
    (inducedStrip1 u γ).X = γ.X := by rfl
@[simp, grind =] lemma inducedStrip1_Y (u : ℝ × ℝ → ℝ) (γ : BaseCurve) :
    (inducedStrip1 u γ).Y = γ.Y := by rfl
@[simp, grind =] lemma inducedStrip1_U (u : ℝ × ℝ → ℝ) (γ : BaseCurve) :
    (inducedStrip1 u γ).U = fun l ↦ u (γ.X l, γ.Y l) := by rfl
@[simp, grind =] lemma inducedStrip1_P (u : ℝ × ℝ → ℝ) (γ : BaseCurve) :
    (inducedStrip1 u γ).P = fun l ↦ partialX u (γ.X l, γ.Y l) := by rfl
@[simp, grind =] lemma inducedStrip1_Q (u : ℝ × ℝ → ℝ) (γ : BaseCurve) :
    (inducedStrip1 u γ).Q = fun l ↦ partialY u (γ.X l, γ.Y l) := by rfl

/-- Chain-rule verification that the $C_1$-strip induced by a differentiable surface $z = u(x, y)$
satisfies $u_\lambda = p X_\lambda + q Y_\lambda$. -/
theorem inducedStrip1_satisfiesStripCondAt {u : ℝ × ℝ → ℝ} {γ : BaseCurve} {l : ℝ}
    (hu : DifferentiableAt ℝ u (γ.X l, γ.Y l))
    (hX : DifferentiableAt ℝ γ.X l) (hY : DifferentiableAt ℝ γ.Y l) :
    (inducedStrip1 u γ).SatisfiesStripCondAt l := by
  rw [Strip1.satisfiesStripCondAt_iff, inducedStrip1_X, inducedStrip1_Y, inducedStrip1_U,
    inducedStrip1_P, inducedStrip1_Q, deriv_comp_curve hu hX hY]
  ring

/-- General second-order strip $C_2 = (X, Y, U, P, Q, R, S, \tilde{S}, T)$ allowing $S \neq
\tilde{S}$ prior to imposing $C^2$ symmetry. -/
@[ext]
structure Strip2Gen extends Strip1 where
  /-- Normal component $R(\lambda)$ for the $(X, Y, P)$ tangent plane. -/
  R : ℝ → ℝ
  /-- Normal component $S(\lambda)$ for the $(X, Y, P)$ tangent plane. -/
  S : ℝ → ℝ
  /-- Normal component $\tilde{S}(\lambda)$ for the $(X, Y, Q)$ tangent plane. -/
  Stilde : ℝ → ℝ
  /-- Normal component $T(\lambda)$ for the $(X, Y, Q)$ tangent plane. -/
  T : ℝ → ℝ

/-- General second-order strip conditions $P_\lambda = R X_\lambda + S Y_\lambda$ and
$Q_\lambda = \tilde{S} X_\lambda + T Y_\lambda$. -/
def Strip2Gen.SatisfiesStripCond2At (τ : Strip2Gen) (l : ℝ) : Prop :=
  deriv τ.P l = τ.R l * deriv τ.X l + τ.S l * deriv τ.Y l ∧
    deriv τ.Q l = τ.Stilde l * deriv τ.X l + τ.T l * deriv τ.Y l

@[simp, grind =]
lemma Strip2Gen.satisfiesStripCond2At_iff {τ : Strip2Gen} {l : ℝ} :
    τ.SatisfiesStripCond2At l ↔
      deriv τ.P l = τ.R l * deriv τ.X l + τ.S l * deriv τ.Y l ∧
        deriv τ.Q l = τ.Stilde l * deriv τ.X l + τ.T l * deriv τ.Y l := by rfl

/-- Symmetric second-order strip $C_2 = (X, Y, U, P, Q, R, S, T)$ with $S = \tilde{S}$. -/
@[ext]
structure Strip2 extends Strip1 where
  /-- Second-order component $R(\lambda)$ corresponding to $r = u_{xx}$. -/
  R : ℝ → ℝ
  /-- Second-order component $S(\lambda)$ corresponding to $s = u_{xy} = u_{yx}$. -/
  S : ℝ → ℝ
  /-- Second-order component $T(\lambda)$ corresponding to $t = u_{yy}$. -/
  T : ℝ → ℝ

/-- Second-order strip conditions $p_\lambda = r X_\lambda + s Y_\lambda$ and
$q_\lambda = s X_\lambda + t Y_\lambda$. -/
def Strip2.SatisfiesStripCond2At (τ : Strip2) (l : ℝ) : Prop :=
  deriv τ.P l = τ.R l * deriv τ.X l + τ.S l * deriv τ.Y l ∧
    deriv τ.Q l = τ.S l * deriv τ.X l + τ.T l * deriv τ.Y l

@[simp, grind =]
lemma Strip2.satisfiesStripCond2At_iff {τ : Strip2} {l : ℝ} :
    τ.SatisfiesStripCond2At l ↔
      deriv τ.P l = τ.R l * deriv τ.X l + τ.S l * deriv τ.Y l ∧
        deriv τ.Q l = τ.S l * deriv τ.X l + τ.T l * deriv τ.Y l := by rfl

/-- Symmetric `Strip2` induced by a twice continuously differentiable surface $z = u(x, y)$ along a
base curve $\gamma$. -/
noncomputable def inducedStrip2 (u : ℝ × ℝ → ℝ) (γ : BaseCurve) : Strip2 where
  toStrip1 := inducedStrip1 u γ
  R l := partialXX u (γ.X l, γ.Y l)
  S l := partialXY u (γ.X l, γ.Y l)
  T l := partialYY u (γ.X l, γ.Y l)

@[simp, grind =] lemma inducedStrip2_toStrip1 (u : ℝ × ℝ → ℝ) (γ : BaseCurve) :
    (inducedStrip2 u γ).toStrip1 = inducedStrip1 u γ := by rfl
@[simp, grind =] lemma inducedStrip2_R (u : ℝ × ℝ → ℝ) (γ : BaseCurve) (l : ℝ) :
    (inducedStrip2 u γ).R l = partialXX u (γ.X l, γ.Y l) := by rfl
@[simp, grind =] lemma inducedStrip2_S (u : ℝ × ℝ → ℝ) (γ : BaseCurve) (l : ℝ) :
    (inducedStrip2 u γ).S l = partialXY u (γ.X l, γ.Y l) := by rfl
@[simp, grind =] lemma inducedStrip2_T (u : ℝ × ℝ → ℝ) (γ : BaseCurve) (l : ℝ) :
    (inducedStrip2 u γ).T l = partialYY u (γ.X l, γ.Y l) := by rfl

/-- For $u$ of class $C^2$ at $(X(\lambda), Y(\lambda))$, `inducedStrip2 u γ` satisfies both
second-order strip conditions $p_\lambda = r X_\lambda + s Y_\lambda$ and
$q_\lambda = s X_\lambda + t Y_\lambda$. -/
theorem inducedStrip2_satisfiesStripCond2At {u : ℝ × ℝ → ℝ} {γ : BaseCurve} {l : ℝ}
    (hu : ContDiffAt ℝ 2 u (γ.X l, γ.Y l))
    (hX : DifferentiableAt ℝ γ.X l) (hY : DifferentiableAt ℝ γ.Y l) :
    (inducedStrip2 u γ).SatisfiesStripCond2At l := by
  have hp_diff : DifferentiableAt ℝ (partialX u) (γ.X l, γ.Y l) :=
    (contDiffAt_partialX (n := 1) hu).differentiableAt one_ne_zero
  have hq_diff : DifferentiableAt ℝ (partialY u) (γ.X l, γ.Y l) :=
    (contDiffAt_partialY (n := 1) hu).differentiableAt one_ne_zero
  rw [Strip2.satisfiesStripCond2At_iff]
  simp only [inducedStrip2_toStrip1, inducedStrip1_X, inducedStrip1_Y, inducedStrip1_P,
    inducedStrip1_Q, inducedStrip2_R, inducedStrip2_S, inducedStrip2_T]
  refine ⟨deriv_comp_curve hp_diff hX hY, ?_⟩
  rw [deriv_comp_curve hq_diff hX hY, ← partialYX_apply, ← partialYY_apply,
    ← partialXY_eq_partialYX hu]

/-- Third-order strip condition for $r_\lambda$:
$r_\lambda = r_x X_\lambda + r_y Y_\lambda = r_x X_\lambda + s_x Y_\lambda$. -/
theorem third_order_strip_r {u : ℝ × ℝ → ℝ} {γ : BaseCurve} {l : ℝ}
    (hu : ContDiffAt ℝ 3 u (γ.X l, γ.Y l))
    (hX : DifferentiableAt ℝ γ.X l) (hY : DifferentiableAt ℝ γ.Y l) :
    deriv (fun s ↦ partialXX u (γ.X s, γ.Y s)) l =
        partialX (partialXX u) (γ.X l, γ.Y l) * deriv γ.X l +
          partialY (partialXX u) (γ.X l, γ.Y l) * deriv γ.Y l ∧
      partialX (partialXX u) (γ.X l, γ.Y l) * deriv γ.X l +
          partialY (partialXX u) (γ.X l, γ.Y l) * deriv γ.Y l =
        partialX (partialXX u) (γ.X l, γ.Y l) * deriv γ.X l +
          partialX (partialXY u) (γ.X l, γ.Y l) * deriv γ.Y l := by
  have hr_cd : ContDiffAt ℝ 1 (partialXX u) (γ.X l, γ.Y l) :=
    contDiffAt_partialX (n := 1) (contDiffAt_partialX (n := 2) hu)
  refine ⟨deriv_comp_curve (hr_cd.differentiableAt one_ne_zero) hX hY, ?_⟩
  rw [partialY_partialXX_eq_partialX_partialXY hu]

/-- Third-order strip condition for $s_\lambda$:
$s_\lambda = s_x X_\lambda + s_y Y_\lambda = s_x X_\lambda + t_x Y_\lambda =
r_y X_\lambda + s_y Y_\lambda$. -/
theorem third_order_strip_s {u : ℝ × ℝ → ℝ} {γ : BaseCurve} {l : ℝ}
    (hu : ContDiffAt ℝ 3 u (γ.X l, γ.Y l))
    (hX : DifferentiableAt ℝ γ.X l) (hY : DifferentiableAt ℝ γ.Y l) :
    deriv (fun s ↦ partialXY u (γ.X s, γ.Y s)) l =
        partialX (partialXY u) (γ.X l, γ.Y l) * deriv γ.X l +
          partialY (partialXY u) (γ.X l, γ.Y l) * deriv γ.Y l ∧
      partialX (partialXY u) (γ.X l, γ.Y l) * deriv γ.X l +
          partialY (partialXY u) (γ.X l, γ.Y l) * deriv γ.Y l =
        partialX (partialXY u) (γ.X l, γ.Y l) * deriv γ.X l +
          partialX (partialYY u) (γ.X l, γ.Y l) * deriv γ.Y l ∧
      partialX (partialXY u) (γ.X l, γ.Y l) * deriv γ.X l +
          partialY (partialXY u) (γ.X l, γ.Y l) * deriv γ.Y l =
        partialY (partialXX u) (γ.X l, γ.Y l) * deriv γ.X l +
          partialY (partialXY u) (γ.X l, γ.Y l) * deriv γ.Y l := by
  have hs_cd : ContDiffAt ℝ 1 (partialXY u) (γ.X l, γ.Y l) :=
    contDiffAt_partialY (n := 1) (contDiffAt_partialX (n := 2) hu)
  refine ⟨deriv_comp_curve (hs_cd.differentiableAt one_ne_zero) hX hY, ?_, ?_⟩
  · rw [partialY_partialXY_eq_partialX_partialYY hu]
  · rw [partialY_partialXX_eq_partialX_partialXY hu]

/-- Third-order strip condition for $t_\lambda$:
$t_\lambda = t_x X_\lambda + t_y Y_\lambda = s_y X_\lambda + t_y Y_\lambda$. -/
theorem third_order_strip_t {u : ℝ × ℝ → ℝ} {γ : BaseCurve} {l : ℝ}
    (hu : ContDiffAt ℝ 3 u (γ.X l, γ.Y l))
    (hX : DifferentiableAt ℝ γ.X l) (hY : DifferentiableAt ℝ γ.Y l) :
    deriv (fun s ↦ partialYY u (γ.X s, γ.Y s)) l =
        partialX (partialYY u) (γ.X l, γ.Y l) * deriv γ.X l +
          partialY (partialYY u) (γ.X l, γ.Y l) * deriv γ.Y l ∧
      partialX (partialYY u) (γ.X l, γ.Y l) * deriv γ.X l +
          partialY (partialYY u) (γ.X l, γ.Y l) * deriv γ.Y l =
        partialY (partialXY u) (γ.X l, γ.Y l) * deriv γ.X l +
          partialY (partialYY u) (γ.X l, γ.Y l) * deriv γ.Y l := by
  have ht_cd : ContDiffAt ℝ 1 (partialYY u) (γ.X l, γ.Y l) :=
    contDiffAt_partialY (n := 1) (contDiffAt_partialY (n := 2) hu)
  refine ⟨deriv_comp_curve (ht_cd.differentiableAt one_ne_zero) hX hY, ?_⟩
  rw [partialY_partialXY_eq_partialX_partialYY hu]

/-! ### 4. Free Strips, Characteristic Strips, Integral Strips, and Strip Inclusion -/

/-- Pointwise compatibility of a triple $(r, s, t) \in \mathbb{R}^3$ extending a first-order strip
$\sigma$ at $\lambda$ with respect to the PDE $F = 0$ and the second-order strip conditions. -/
def IsSecondOrderExtension (F : Jet2State → ℝ) (σ : Strip1) (l : ℝ)
    (v : ℝ × ℝ × ℝ) : Prop :=
  F ⟨σ.X l, σ.Y l, σ.U l, σ.P l, σ.Q l, v.1, v.2.1, v.2.2⟩ = 0 ∧
    v.1 * deriv σ.X l + v.2.1 * deriv σ.Y l = deriv σ.P l ∧
    v.2.1 * deriv σ.X l + v.2.2 * deriv σ.Y l = deriv σ.Q l

lemma isSecondOrderExtension_def (F : Jet2State → ℝ) (σ : Strip1) (l : ℝ)
    (v : ℝ × ℝ × ℝ) :
    IsSecondOrderExtension F σ l v =
      (F ⟨σ.X l, σ.Y l, σ.U l, σ.P l, σ.Q l, v.1, v.2.1, v.2.2⟩ = 0 ∧
        v.1 * deriv σ.X l + v.2.1 * deriv σ.Y l = deriv σ.P l ∧
        v.2.1 * deriv σ.X l + v.2.2 * deriv σ.Y l = deriv σ.Q l) := by rfl

@[simp, grind =]
lemma isSecondOrderExtension_iff {F : Jet2State → ℝ} {σ : Strip1} {l : ℝ}
    {v : ℝ × ℝ × ℝ} :
    IsSecondOrderExtension F σ l v ↔
      F ⟨σ.X l, σ.Y l, σ.U l, σ.P l, σ.Q l, v.1, v.2.1, v.2.2⟩ = 0 ∧
        v.1 * deriv σ.X l + v.2.1 * deriv σ.Y l = deriv σ.P l ∧
        v.2.1 * deriv σ.X l + v.2.2 * deriv σ.Y l = deriv σ.Q l := by rfl

/-- A first-order strip $\sigma$ is *free* at $\lambda$ for $F = 0$ if there exists a unique
second-order extension $(r, s, t)$ determined solely by $F = 0$ and the second-order strip
conditions. -/
def Strip1.IsFreeAt (σ : Strip1) (F : Jet2State → ℝ) (l : ℝ) : Prop :=
  ∃! v : ℝ × ℝ × ℝ, IsSecondOrderExtension F σ l v

@[simp, grind =]
lemma Strip1.isFreeAt_iff {σ : Strip1} {F : Jet2State → ℝ} {l : ℝ} :
    σ.IsFreeAt F l ↔ ∃! v : ℝ × ℝ × ℝ, IsSecondOrderExtension F σ l v := by rfl

/-- A first-order strip $\sigma$ is *characteristic* at $\lambda$ for $F = 0$ if it is not free at
$\lambda$ (not all second-order derivatives are uniquely determined by $F = 0$ and the strip
conditions). -/
def Strip1.IsCharacteristicAt (σ : Strip1) (F : Jet2State → ℝ) (l : ℝ) : Prop :=
  ¬ σ.IsFreeAt F l

@[simp, grind =]
lemma Strip1.isCharacteristicAt_iff {σ : Strip1} {F : Jet2State → ℝ} {l : ℝ} :
    σ.IsCharacteristicAt F l ↔ ¬ σ.IsFreeAt F l := by rfl

/-- Free-strip predicate across a parameter set $I \subseteq \mathbb{R}$. -/
def Strip1.IsFreeOn (σ : Strip1) (F : Jet2State → ℝ) (I : Set ℝ) : Prop :=
  ∀ l ∈ I, σ.IsFreeAt F l

/-- Characteristic-strip predicate across a parameter set $I \subseteq \mathbb{R}$. -/
def Strip1.IsCharacteristicOn (σ : Strip1) (F : Jet2State → ℝ) (I : Set ℝ) : Prop :=
  ∀ l ∈ I, σ.IsCharacteristicAt F l

/-- A second-order strip $\tau$ is an *integral strip* on $I$ if its underlying $C_1$-strip is free
on $I$, satisfies the first-order strip condition on $I$, and $(R(\lambda), S(\lambda), T(\lambda))$
is the unique second-order extension at every $\lambda \in I$. -/
def Strip2.IsIntegralStripOn (τ : Strip2) (F : Jet2State → ℝ) (I : Set ℝ) : Prop :=
  τ.toStrip1.SatisfiesStripCondOn I ∧ τ.toStrip1.IsFreeOn F I ∧
    ∀ l ∈ I, IsSecondOrderExtension F τ.toStrip1 l (τ.R l, τ.S l, τ.T l)

/-- Along a vertical line segment $X(\lambda) = x_0$, $Y(\lambda) = \lambda$, a first-order strip
with $Q_\lambda(\lambda) \neq 0$ is a free strip for the standard hyperbolic Monge–Ampère operator,
with unique extension $s = P_\lambda$, $t = Q_\lambda$, and $r = (s^2 - f^2) / t$. -/
theorem vertical_strip_isFreeAt_hyperbolicMA (f : ℝ × ℝ → ℝ) (x₀ : ℝ) (U P Q : ℝ → ℝ) (l : ℝ)
    (hQ : deriv Q l ≠ 0) :
    (Strip1.mk ⟨⟨fun _ ↦ x₀, id⟩, U⟩ P Q).IsFreeAt (hyperbolicMAOp f) l := by
  rw [Strip1.isFreeAt_iff]
  have hdX : deriv (fun _ : ℝ ↦ x₀) l = 0 := deriv_const l x₀
  have hdY : deriv (id : ℝ → ℝ) l = 1 := deriv_id l
  let s₀ := deriv P l
  let t₀ := deriv Q l
  let r₀ := (s₀ ^ 2 - f (x₀, l) ^ 2) / t₀
  refine ⟨(r₀, s₀, t₀), ?_, ?_⟩
  · change IsSecondOrderExtension (hyperbolicMAOp f)
      (Strip1.mk ⟨⟨fun _ ↦ x₀, id⟩, U⟩ P Q) l (r₀, s₀, t₀)
    rw [isSecondOrderExtension_iff, hyperbolicMAOp_apply]
    simp only [hdX, hdY, mul_zero, zero_add, mul_one, id_eq]
    refine ⟨?_, rfl, rfl⟩
    dsimp only [r₀, s₀, t₀]
    field_simp [hQ]
    ring
  · rintro ⟨r₁, s₁, t₁⟩ h₁
    rw [isSecondOrderExtension_iff, hyperbolicMAOp_apply] at h₁
    simp only [hdX, hdY, mul_zero, zero_add, mul_one, id_eq] at h₁
    rcases h₁ with ⟨hpde, rfl, rfl⟩
    have hr₁ : r₁ = r₀ := by
      dsimp only [r₀, s₀, t₀]
      rw [eq_div_iff hQ]
      linarith
    simp [hr₁, s₀, t₀]

/-- Pointwise signed vertical distance $d(\lambda) = U(\lambda) - u(X(\lambda), Y(\lambda))$
between a first-order strip $\sigma$ and a surface $z = u(x, y)$. -/
def signedVerticalDist (u : ℝ × ℝ → ℝ) (σ : Strip1) (l : ℝ) : ℝ :=
  σ.U l - u (σ.X l, σ.Y l)

@[simp, grind =]
lemma signedVerticalDist_apply (u : ℝ × ℝ → ℝ) (σ : Strip1) (l : ℝ) :
    signedVerticalDist u σ l = σ.U l - u (σ.X l, σ.Y l) := by rfl

/-- If $\sigma$ satisfies the first-order strip condition at $\lambda$ and its tangent plane agrees
with that of $z = u(x, y)$ at $(X(\lambda), Y(\lambda))$, then the signed vertical distance has
zero derivative at $\lambda$: $d'(\lambda) = 0$. -/
theorem hasDerivAt_signedVerticalDist_zero {u : ℝ × ℝ → ℝ} {σ : Strip1} {l : ℝ}
    (hu : DifferentiableAt ℝ u (σ.X l, σ.Y l))
    (hX : DifferentiableAt ℝ σ.X l) (hY : DifferentiableAt ℝ σ.Y l)
    (hU : DifferentiableAt ℝ σ.U l)
    (hP : σ.P l = partialX u (σ.X l, σ.Y l))
    (hQ : σ.Q l = partialY u (σ.X l, σ.Y l))
    (hstrip : σ.SatisfiesStripCondAt l) :
    HasDerivAt (signedVerticalDist u σ) 0 l := by
  have hcomp := hasDerivAt_comp_curve hu hX.hasDerivAt hY.hasDerivAt
  have hsub := hU.hasDerivAt.sub hcomp
  rw [Strip1.satisfiesStripCondAt_iff, hP, hQ] at hstrip
  have hzero : deriv σ.U l -
      (partialX u (σ.X l, σ.Y l) * deriv σ.X l + partialY u (σ.X l, σ.Y l) * deriv σ.Y l) = 0 := by
    linarith
  exact hzero ▸ hsub

/-- Vanishing derivative $d'(\lambda) = 0$ of the signed vertical distance along a tangent-matched
first-order strip. -/
theorem deriv_signedVerticalDist_eq_zero {u : ℝ × ℝ → ℝ} {σ : Strip1} {l : ℝ}
    (hu : DifferentiableAt ℝ u (σ.X l, σ.Y l))
    (hX : DifferentiableAt ℝ σ.X l) (hY : DifferentiableAt ℝ σ.Y l)
    (hU : DifferentiableAt ℝ σ.U l)
    (hP : σ.P l = partialX u (σ.X l, σ.Y l))
    (hQ : σ.Q l = partialY u (σ.X l, σ.Y l))
    (hstrip : σ.SatisfiesStripCondAt l) :
    deriv (signedVerticalDist u σ) l = 0 :=
  (hasDerivAt_signedVerticalDist_zero hu hX hY hU hP hQ hstrip).deriv

/-- **Strip inclusion theorem**: every first-order strip $\sigma$ parameterized by a convex real
interval $I$ that shares at least one point $\lambda_0 \in I$ with a differentiable surface
$z = u(x, y)$ and whose tangent planes match $(u_x, u_y)$ along $I$ while satisfying the
first-order strip condition lies entirely on the surface $z = u(x, y)$. -/
theorem strip1_lies_on_integral_surface {u : ℝ × ℝ → ℝ} {σ : Strip1} {I : Set ℝ} {l₀ : ℝ}
    (hI : Convex ℝ I) (hl₀ : l₀ ∈ I)
    (hu : ∀ l ∈ I, DifferentiableAt ℝ u (σ.X l, σ.Y l))
    (hX : ∀ l ∈ I, DifferentiableAt ℝ σ.X l)
    (hY : ∀ l ∈ I, DifferentiableAt ℝ σ.Y l)
    (hU : ∀ l ∈ I, DifferentiableAt ℝ σ.U l)
    (hP : ∀ l ∈ I, σ.P l = partialX u (σ.X l, σ.Y l))
    (hQ : ∀ l ∈ I, σ.Q l = partialY u (σ.X l, σ.Y l))
    (hstrip : σ.SatisfiesStripCondOn I)
    (hpt : σ.U l₀ = u (σ.X l₀, σ.Y l₀)) :
    ∀ l ∈ I, σ.U l = u (σ.X l, σ.Y l) := by
  intro l hl
  have hd_fderiv : ∀ s ∈ I, HasFDerivWithinAt (signedVerticalDist u σ) (0 : ℝ →L[ℝ] ℝ) I s := by
    intro s hs
    have h0 := (hasDerivAt_signedVerticalDist_zero (hu s hs) (hX s hs) (hY s hs) (hU s hs)
      (hP s hs) (hQ s hs) (hstrip s hs)).hasFDerivAt
    simpa using h0.hasFDerivWithinAt
  have hle := hI.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0) hd_fderiv
    (fun _ _ ↦ by simp) hl₀ hl
  have heq : signedVerticalDist u σ l = signedVerticalDist u σ l₀ := by
    simpa [sub_eq_zero] using hle
  simp only [signedVerticalDist_apply] at heq
  linarith

end Papers.arxiv_2104_11659

end
