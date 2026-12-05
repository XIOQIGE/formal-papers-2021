module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maikel W. M. C. Bertens, Ellen M. T. Vugts,
   Martijn J. H. Anthonissen, Jan H. M. ten Thije Boonkkamp, Wilbert L. IJzerman, "Numerical
   Methods for the Hyperbolic Monge-Amp\`ere Equation Based on the Method of Characteristics",
   arXiv:2104.11659 (v1), https://arxiv.org/abs/2104.11659, DOI:
   https://doi.org/10.1007/s42985-022-00181-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2104_11659.NumericalSchemes

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Analytical Test Cases, Boundary Classifications, and Corner Regularity

Formalizes all five analytical test cases and boundary-value configurations in Section 5 of
Bertens et al. (`arXiv:2104.11659v1`), together with machine-checked counterexamples and sharp
repairs for the two local Section 5 formula discrepancies:

## Main declarations

- **Section 5.1 Default Test Case** (`defaultDomain`, `defaultU`, `defaultF`,
  `default_holomorphic_and_hma`, `default_partials_and_slopes`, `default_initial_strip`,
  `default_boundary_classification`): holomorphic generation from $w(\zeta) = \cos(i \zeta)$,
  exact hyperbolic Monge–Ampère solution on $\mathbb{R}^2$, characteristic slopes $a < 0 < b$ on
  $[0, 1] \times [-1/2, 1/2]$, initial-strip reconstruction at $x = 0$, and full West/East/North/
  South boundary classification.
- **Section 5.2 Aggregated Example** (`aggregatedDomain`, `aggregatedU`, `aggregatedF`,
  `aggregated_holomorphic_and_hma`, `aggregated_partials_and_slopes`,
  `aggregated_boundary_classification`): holomorphic generation from $w(\zeta) = e^\zeta$ on
  $[0, 2] \times [-1/3, 2/3]$, exact solution, closed-form slopes $a = -(\sin y + 1)/\cos y < 0$
  and $b = (-\sin y + 1)/\cos y > 0$, and boundary classification.
- **Section 5.3 Two-Edge Initial Strip** (`twoEdgeDomain`, `twoEdgeU`, `twoEdgeF`,
  `twoEdge_partials_and_hma`, `twoEdge_slopes_neg`,
  `counterexample_twoEdge_swapped_NE_normals`, `twoEdge_domain_nonvacuous`,
  `twoEdge_boundary_classification_repaired`, `twoEdge_initial_strips_reconstruct`): exact
  polynomial solution $u = x^3 y^2 + 1$, $f = 2\sqrt{6} x^2 y$ on $[1, 2]^2$, negative slopes
  $a, b < 0$, counterexample and sharp repair for the swapped $\hat{\mathbf{n}}_{\mathrm{N}}$ /
  $\hat{\mathbf{n}}_{\mathrm{E}}$ subscripts in `ms.tex:2230–2231`, and exact Western and Northern
  initial-strip reconstructions.
- **Section 5.4 Varying Boundary Conditions** (`varyingDomain`, `varyingU`, `varyingF`,
  `varying_partials_and_hma`, `varying_slopes_and_signs`, `varying_boundary_table`): exact solution
  $u = 1 + e^{2y/x}$, $f = \frac{2}{x^2} e^{2y/x}$ on $[1, 2.5] \times [-2, -1.5]$, slopes
  $a = 1 + y/x$ and $b = y/x < 0$, sign transition across $x = -y$, and all six rows of the
  varying boundary-condition classification table.
- **Section 5.5 Nonsmooth Boundary Conditions** (`nonsmoothPrescribedASouth`,
  `nonsmoothPrescribedBNorth`, `nonsmooth_corner_continuity`, `hma_ax_algebraic_identity`,
  `counterexample_nonsmooth_eq53_and_deriv`, `nonsmooth_corner_c1_matching_and_jump_repaired`):
  corner $C^0$ continuity at $(0, \pm 1/2)$, initial-strip $a_x$ derivative identity yielding
  $a_x^{\mathrm{default}}(0, -1/2) = \tan(1/2)$, counterexamples to the literal $y$-derivative RHS
  in `ms.tex:2388` and the $-0.878$ derivative value in `ms.tex:2396`, and sharp repaired $C^1$
  matching at $(0, 1/2)$ vs $C^1$ jump discontinuity $3/2 \neq \tan(1/2)$ at $(0, -1/2)$.

## Source correspondence

`ms.tex` (`arXiv:2104.11659v1`):
- Section 5.1 (`ms.tex:2019–2070`),
  `\label{eqn:defaultExampleCaseInitialStrip}`: `defaultDomain`, `defaultU`, `defaultF`,
  `default_holomorphic_and_hma`, `default_partials_and_slopes`, `default_initial_strip`,
  `default_boundary_classification`.
- Section 5.2 (`ms.tex:2169–2194`),
  `\label{eqn:combinedInitialStrip}`: `aggregatedDomain`, `aggregatedU`, `aggregatedF`,
  `aggregated_holomorphic_and_hma`, `aggregated_partials_and_slopes`,
  `aggregated_boundary_classification`.
- Section 5.3 (`ms.tex:2211–2244`), `\label{eqn:ufCase23}`:
  `twoEdgeDomain`, `twoEdgeU`, `twoEdgeF`, `twoEdge_partials_and_hma`, `twoEdge_slopes_neg`,
  `counterexample_twoEdge_swapped_NE_normals`, `twoEdge_domain_nonvacuous`,
  `twoEdge_boundary_classification_repaired`, `twoEdge_initial_strips_reconstruct`.
- Section 5.4 (`ms.tex:2278–2315`), `\label{sec:varyingBoundaryConditions}`: `varyingDomain`,
  `varyingU`, `varyingF`, `varying_partials_and_hma`, `varying_slopes_and_signs`,
  `varying_boundary_table`.
- Section 5.5 (`ms.tex:2374–2397`),
  `\label{eqn:a_nonsmooth_prescribed}`: `nonsmoothPrescribedASouth`, `nonsmoothPrescribedBNorth`,
  `nonsmooth_corner_continuity`, `hma_ax_algebraic_identity`,
  `counterexample_nonsmooth_eq53_and_deriv`, `nonsmooth_corner_c1_matching_and_jump_repaired`.

## Formalization Notes

- Section 5.3 (`ms.tex:2230–2231`): the third and fourth lines of the boundary inner-product
  display swap the outward-normal subscripts $\hat{\mathbf{n}}_{\mathrm{N}}$ and
  $\hat{\mathbf{n}}_{\mathrm{E}}$ at $(2, y)$ and $(x, 2)$
  (`counterexample_twoEdge_swapped_NE_normals`, repaired in
  `twoEdge_boundary_classification_repaired`).
- Section 5.5 (`ms.tex:2388, 2396`): line 2388 equates $\left.\frac{db(x, 0.5)}{dx}\right|_{x=0}$
  ($= -\tan(0.5) \neq 0$) to $\left.\frac{db(0, y)}{dy}\right|_{y=-0.5}$ ($= 0$) rather than the
  interior $x$-derivative $b_x(0, 0.5) = -\tan(0.5)$, and line 2396 states $a_x(0, -0.5) \approx
  -0.878$ (`= -\cos(0.5)`) for $-e^{-3x/2}(x^2 + 1)$, whose actual $x$-derivative at $x = 0$ is
  $+3/2 = 1.5 \neq \tan(0.5)$ (`counterexample_nonsmooth_eq53_and_deriv`, repaired in
  `nonsmooth_corner_c1_matching_and_jump_repaired`).
-/

public section

open scoped ContDiff

namespace Papers.arxiv_2104_11659

/-! ### 1. Section 5.1: Default Test Case ($u = \cos(y)\cosh(x)$) -/

/-- Default computational domain $\Omega = [0, 1] \times [-1/2, 1/2]$. -/
noncomputable def defaultDomain : RectDomain :=
  ⟨0, 1, -1 / 2, 1 / 2, by norm_num, by norm_num⟩

/-- Exact solution $u(x, y) = \cos(y) \cosh(x)$ of the default test case. -/
noncomputable def defaultU (z : ℝ × ℝ) : ℝ :=
  Real.cos z.2 * Real.cosh z.1

/-- Right-hand side $f(x, y) = \sqrt{(\cos(2 y) + \cosh(2 x)) / 2}$ of the default test case. -/
noncomputable def defaultF (z : ℝ × ℝ) : ℝ :=
  Real.sqrt ((Real.cos (2 * z.2) + Real.cosh (2 * z.1)) / 2)

@[simp, grind =]
lemma defaultU_apply (x y : ℝ) : defaultU (x, y) = Real.cos y * Real.cosh x := by rfl

@[simp, grind =]
lemma defaultF_apply (x y : ℝ) :
    defaultF (x, y) = Real.sqrt ((Real.cos (2 * y) + Real.cosh (2 * x)) / 2) := by rfl

private lemma cos_two_add_cosh_two_half (x y : ℝ) :
    (Real.cos (2 * y) + Real.cosh (2 * x)) / 2 =
      (Real.cos y * Real.cosh x) ^ 2 + (Real.sin y * Real.sinh x) ^ 2 := by
  have hcos : Real.cos (2 * y) = 2 * Real.cos y ^ 2 - 1 := Real.cos_two_mul y
  have hcosh2 : Real.cosh (2 * x) = 2 * Real.sinh x ^ 2 + 1 := by
    rw [Real.cosh_eq, Real.sinh_eq]
    have hexp1 : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    have hexp2 : Real.exp (-(2 * x)) = Real.exp (-x) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    have hprod : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hexp1, hexp2]
    linear_combination hprod
  have hcosh_sq : Real.cosh x ^ 2 = 1 + Real.sinh x ^ 2 := by
    linear_combination Real.cosh_sq_sub_sinh_sq x
  have htrig : Real.cos y ^ 2 + Real.sin y ^ 2 = 1 := Real.cos_sq_add_sin_sq y
  rw [hcos, hcosh2]
  linear_combination -Real.sinh x ^ 2 * htrig - Real.cos y ^ 2 * hcosh_sq

private lemma cos_pos_of_abs_le_two_thirds {y : ℝ} (hy1 : -2 / 3 ≤ y) (hy2 : y ≤ 2 / 3) :
    0 < Real.cos y := by
  apply Real.cos_pos_of_mem_Ioo
  have hpi := Real.pi_gt_three
  constructor <;> linarith

/-- **Holomorphic generation and global PDE verification for the default test case**:
for $w(\zeta) = \cos(i \zeta)$ (`w''(\zeta) = \cos(i \zeta)`), $\mathrm{Re}(w(x + i y)) =
\cos(y)\cosh(x)$, $\|w''(x + i y)\| = \sqrt{(\cos(2y) + \cosh(2x)) / 2}$, and `(defaultU, defaultF)`
solves the hyperbolic Monge–Ampère equation on $\mathbb{R}^2$. -/
theorem default_holomorphic_and_hma :
    (∀ z : ℝ × ℝ, (Complex.cos (Complex.I * complexEmbed z)).re = defaultU z) ∧
      (∀ z : ℝ × ℝ, ‖Complex.cos (Complex.I * complexEmbed z)‖ = defaultF z) ∧
      IsHyperbolicMASol defaultF Set.univ defaultU := by
  have harg : ∀ x y : ℝ, Complex.I * complexEmbed (x, y) = -(y : ℂ) + (x : ℂ) * Complex.I :=
    fun x y ↦ by
      rw [complexEmbed_apply]
      ring_nf
      simp [Complex.I_sq]
      ring
  have hcos_eval : ∀ x y : ℝ, Complex.cos (Complex.I * complexEmbed (x, y)) =
      (Real.cos y * Real.cosh x : ℝ) + (Real.sin y * Real.sinh x : ℝ) * Complex.I :=
    fun x y ↦ by
      rw [harg x y,
        show (-(y : ℂ) + (x : ℂ) * Complex.I) = -((y : ℂ) - (x : ℂ) * Complex.I) by ring,
        Complex.cos_neg, Complex.cos_sub, Complex.cos_mul_I, Complex.sin_mul_I]
      push_cast
      ring
  have hre : ∀ z : ℝ × ℝ, (Complex.cos (Complex.I * complexEmbed z)).re = defaultU z := by
    rintro ⟨x, y⟩
    rw [hcos_eval x y, ← Complex.mk_eq_add_mul_I, defaultU_apply]
  have hnorm : ∀ z : ℝ × ℝ, ‖Complex.cos (Complex.I * complexEmbed z)‖ = defaultF z := by
    rintro ⟨x, y⟩
    rw [hcos_eval x y, Complex.norm_add_mul_I, defaultF_apply, cos_two_add_cosh_two_half x y]
  have hw1 : ∀ ζ ∈ (Set.univ : Set ℂ),
      HasDerivAt (fun z ↦ Complex.cos (Complex.I * z))
        (-Complex.I * Complex.sin (Complex.I * ζ)) ζ := fun ζ _ ↦ by
    have hmul : HasDerivAt (fun z : ℂ ↦ Complex.I * z) Complex.I ζ := by
      simpa using (hasDerivAt_id ζ).const_mul Complex.I
    exact ((Complex.hasDerivAt_cos (Complex.I * ζ)).comp ζ hmul).congr_deriv (by ring)
  have hw2 : ∀ ζ ∈ (Set.univ : Set ℂ),
      HasDerivAt (fun z ↦ -Complex.I * Complex.sin (Complex.I * z))
        (Complex.cos (Complex.I * ζ)) ζ := fun ζ _ ↦ by
    have hmul : HasDerivAt (fun z : ℂ ↦ Complex.I * z) Complex.I ζ := by
      simpa using (hasDerivAt_id ζ).const_mul Complex.I
    exact (((Complex.hasDerivAt_sin (Complex.I * ζ)).comp ζ hmul).const_mul
      (-Complex.I)).congr_deriv (by ring_nf; simp [Complex.I_sq])
  have hsol := holomorphic_re_solves_hma isOpen_univ (Ω := Set.univ) (fun _ _ ↦ trivial) hw1 hw2
  refine ⟨hre, hnorm, ?_⟩
  convert hsol using 1
  · ext z; exact (hnorm z).symm
  · ext z; exact (hre z).symm

/-- Exact partial derivatives and characteristic slopes $a < 0 < b$ of the default test case on
$\Omega = [0, 1] \times [-1/2, 1/2]$. -/
theorem default_partials_and_slopes :
    (∀ x y : ℝ,
      partialX defaultU (x, y) = Real.cos y * Real.sinh x ∧
        partialY defaultU (x, y) = -Real.sin y * Real.cosh x ∧
        partialXX defaultU (x, y) = Real.cos y * Real.cosh x ∧
        partialXY defaultU (x, y) = -Real.sin y * Real.sinh x ∧
        partialYY defaultU (x, y) = -Real.cos y * Real.cosh x) ∧
      (∀ z ∈ defaultDomain.toSet,
        0 < defaultF z ∧
          hmaCharSlopeA (partialXY defaultU z) (partialYY defaultU z) (defaultF z) =
            -(Real.sin z.2 * Real.sinh z.1 + defaultF z) / (Real.cos z.2 * Real.cosh z.1) ∧
          hmaCharSlopeB (partialXY defaultU z) (partialYY defaultU z) (defaultF z) =
            (-Real.sin z.2 * Real.sinh z.1 + defaultF z) / (Real.cos z.2 * Real.cosh z.1) ∧
          hmaCharSlopeA (partialXY defaultU z) (partialYY defaultU z) (defaultF z) < 0 ∧
          0 < hmaCharSlopeB (partialXY defaultU z) (partialYY defaultU z) (defaultF z)) := by
  have hpx : ∀ x y : ℝ, partialX defaultU (x, y) = Real.cos y * Real.sinh x := fun x y ↦ by
    rw [partialX_apply]
    exact ((Real.hasDerivAt_cosh x).const_mul (Real.cos y)).deriv
  have hpy : ∀ x y : ℝ, partialY defaultU (x, y) = -Real.sin y * Real.cosh x := fun x y ↦ by
    rw [partialY_apply]
    exact ((Real.hasDerivAt_cos y).mul_const (Real.cosh x)).deriv
  have hpxx : ∀ x y : ℝ, partialXX defaultU (x, y) = Real.cos y * Real.cosh x := fun x y ↦ by
    rw [partialXX_apply, partialX_apply]
    have heq : (fun s ↦ partialX defaultU (s, y)) = fun s ↦ Real.cos y * Real.sinh s :=
      funext fun s ↦ hpx s y
    rw [heq]
    exact ((Real.hasDerivAt_sinh x).const_mul (Real.cos y)).deriv
  have hpxy : ∀ x y : ℝ, partialXY defaultU (x, y) = -Real.sin y * Real.sinh x := fun x y ↦ by
    rw [partialXY_apply, partialY_apply]
    have heq : (fun s ↦ partialX defaultU (x, s)) = fun s ↦ Real.cos s * Real.sinh x :=
      funext fun s ↦ hpx x s
    rw [heq]
    exact ((Real.hasDerivAt_cos y).mul_const (Real.sinh x)).deriv
  have hpyy : ∀ x y : ℝ, partialYY defaultU (x, y) = -Real.cos y * Real.cosh x := fun x y ↦ by
    rw [partialYY_apply, partialY_apply]
    have heq : (fun s ↦ partialY defaultU (x, s)) = fun s ↦ -Real.sin s * Real.cosh x :=
      funext fun s ↦ hpy x s
    rw [heq]
    exact (((Real.hasDerivAt_sin y).neg).mul_const (Real.cosh x)).deriv
  refine ⟨fun x y ↦ ⟨hpx x y, hpy x y, hpxx x y, hpxy x y, hpyy x y⟩, ?_⟩
  rintro ⟨x, y⟩ hz
  rw [RectDomain.mem_toSet_iff] at hz
  have hy_cos : 0 < Real.cos y :=
    cos_pos_of_abs_le_two_thirds (by dsimp [defaultDomain] at hz; linarith [hz.2.1])
      (by dsimp [defaultDomain] at hz; linarith [hz.2.2])
  have hcosh_pos : 0 < Real.cosh x := Real.cosh_pos x
  have hden_pos : 0 < Real.cos y * Real.cosh x := mul_pos hy_cos hcosh_pos
  have hf_sq : defaultF (x, y) ^ 2 =
      (Real.cos y * Real.cosh x) ^ 2 + (Real.sin y * Real.sinh x) ^ 2 := by
    rw [defaultF_apply, cos_two_add_cosh_two_half x y,
      Real.sq_sqrt (by positivity)]
  have hf_pos : 0 < defaultF (x, y) := by
    rw [defaultF_apply, cos_two_add_cosh_two_half x y]
    exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hden_pos) (sq_nonneg _))
  have hsl_lt : |Real.sin y * Real.sinh x| < defaultF (x, y) := by
    rw [← abs_of_pos hf_pos, ← sq_lt_sq, hf_sq]
    linarith [sq_pos_of_pos hden_pos]
  have hden_neg_ne : -Real.cos y * Real.cosh x ≠ 0 := by nlinarith
  have ha_eq : hmaCharSlopeA (partialXY defaultU (x, y)) (partialYY defaultU (x, y))
      (defaultF (x, y)) =
      -(Real.sin y * Real.sinh x + defaultF (x, y)) / (Real.cos y * Real.cosh x) := by
    rw [hmaCharSlopeA_apply, hpxy x y, hpyy x y, div_eq_div_iff hden_neg_ne hden_pos.ne']
    ring
  have hb_eq : hmaCharSlopeB (partialXY defaultU (x, y)) (partialYY defaultU (x, y))
      (defaultF (x, y)) =
      (-Real.sin y * Real.sinh x + defaultF (x, y)) / (Real.cos y * Real.cosh x) := by
    rw [hmaCharSlopeB_apply, hpxy x y, hpyy x y, div_eq_div_iff hden_neg_ne hden_pos.ne']
    ring
  have hnum_a : 0 < Real.sin y * Real.sinh x + defaultF (x, y) := by
    linarith [(abs_lt.mp hsl_lt).1]
  have hnum_b : 0 < -Real.sin y * Real.sinh x + defaultF (x, y) := by
    linarith [(abs_lt.mp hsl_lt).2]
  refine ⟨hf_pos, ha_eq, hb_eq, ?_, ?_⟩
  · rw [ha_eq, neg_div]
    exact neg_lt_zero.mpr (div_pos hnum_a hden_pos)
  · rw [hb_eq]
    exact div_pos hnum_b hden_pos

/-- Exact initial-strip reconstruction at $x = 0$ for the default test case (`ms.tex:2041–2054`):
from $u(0, y) = \cos y$ and $p(0, y) = 0$ on $[-1/2, 1/2]$, `westernInitialStripExt` yields
$q = -\sin y$, $t = -\cos y$, $s = 0$, $a = -1$, $b = 1$, and $r = \cos y$. -/
theorem default_initial_strip {y : ℝ} (hy : y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    let d := westernInitialStripExt Real.cos (fun _ ↦ 0) (fun s ↦ defaultF (0, s)) y
    defaultF (0, y) = Real.cos y ∧
      d.q = -Real.sin y ∧ d.t = -Real.cos y ∧ d.s = 0 ∧
      d.a = -1 ∧ d.b = 1 ∧ d.r = Real.cos y := by
  intro d
  have hcos_pos : 0 < Real.cos y :=
    cos_pos_of_abs_le_two_thirds (by linarith [hy.1]) (by linarith [hy.2])
  have hf0 : defaultF (0, y) = Real.cos y := by
    rw [defaultF_apply, cos_two_add_cosh_two_half 0 y,
      show (Real.cos y * Real.cosh 0) ^ 2 + (Real.sin y * Real.sinh 0) ^ 2 = Real.cos y ^ 2 by
        rw [Real.cosh_zero, Real.sinh_zero]; ring,
      Real.sqrt_sq hcos_pos.le]
  have hq : deriv Real.cos y = -Real.sin y := (Real.hasDerivAt_cos y).deriv
  have ht : deriv (deriv Real.cos) y = -Real.cos y := by
    have heq : deriv Real.cos = fun s ↦ -Real.sin s := funext fun s ↦ (Real.hasDerivAt_cos s).deriv
    rw [heq]
    exact ((Real.hasDerivAt_sin y).neg).deriv
  have hs : deriv (fun _ : ℝ ↦ (0 : ℝ)) y = 0 := deriv_const y 0
  have hcos_ne : Real.cos y ≠ 0 := hcos_pos.ne'
  have ha_val : (-0 + Real.cos y) / -Real.cos y = -1 := by
    rw [neg_zero, zero_add, div_neg, div_self hcos_ne]
  have hb_val : (-0 - Real.cos y) / -Real.cos y = 1 := by
    rw [neg_zero, zero_sub, div_self (neg_ne_zero.mpr hcos_ne)]
  refine ⟨hf0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [westernInitialStripExt_q, hq]
  · rw [westernInitialStripExt_t, ht]
  · rw [westernInitialStripExt_s, hs]
  · rw [westernInitialStripExt_a, hs, hf0, ht, ha_val]
  · rw [westernInitialStripExt_b, hs, hf0, ht, hb_val]
  · rw [westernInitialStripExt_r, hs, hf0, ht, ha_val, hb_val]; ring

/-- Boundary characteristic classification for the default test case across all four segments of
$\Omega = [0, 1] \times [-1/2, 1/2]$ (`ms.tex:2056–2070`). -/
theorem default_boundary_classification {z : ℝ × ℝ} (hz : z ∈ defaultDomain.toSet) :
    let a := hmaCharSlopeA (partialXY defaultU z) (partialYY defaultU z) (defaultF z)
    let b := hmaCharSlopeB (partialXY defaultU z) (partialYY defaultU z) (defaultF z)
    classifyBoundaryChar (charTangent2D a) normalWest = .entering ∧
      classifyBoundaryChar (charTangent2D b) normalWest = .entering ∧
      classifyBoundaryChar (charTangent2D a) normalEast = .leaving ∧
      classifyBoundaryChar (charTangent2D b) normalEast = .leaving ∧
      (classifyBoundaryChar (charTangent2D a) normalNorth = .entering ∧
        classifyBoundaryChar (charTangent2D b) normalNorth = .leaving) ∧
      (classifyBoundaryChar (charTangent2D a) normalSouth = .leaving ∧
        classifyBoundaryChar (charTangent2D b) normalSouth = .entering) := by
  intro a b
  obtain ⟨_, _, _, ha_neg, hb_pos⟩ := default_partials_and_slopes.2 z hz
  refine ⟨(western_boundary_both_entering a b).2.2.1, (western_boundary_both_entering a b).2.2.2,
    (eastern_boundary_both_leaving a b).2.2.1, (eastern_boundary_both_leaving a b).2.2.2,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [classifyBoundaryChar_eq_entering_iff]
    simp only [dot2D_apply, charTangent2D_apply, normalNorth_eq]; linarith
  · rw [classifyBoundaryChar_eq_leaving_iff]
    simp only [dot2D_apply, charTangent2D_apply, normalNorth_eq]; linarith
  · rw [classifyBoundaryChar_eq_leaving_iff]
    simp only [dot2D_apply, charTangent2D_apply, normalSouth_eq]; linarith
  · rw [classifyBoundaryChar_eq_entering_iff]
    simp only [dot2D_apply, charTangent2D_apply, normalSouth_eq]; linarith

/-! ### 2. Section 5.2: Aggregated Example ($u = e^x \cos(y)$, $f = e^x$) -/

/-- Computational domain $\Omega = [0, 2] \times [-1/3, 2/3]$ of the aggregated example. -/
noncomputable def aggregatedDomain : RectDomain :=
  ⟨0, 2, -1 / 3, 2 / 3, by norm_num, by norm_num⟩

/-- Exact solution $u(x, y) = e^x \cos(y)$ of the aggregated example. -/
noncomputable def aggregatedU (z : ℝ × ℝ) : ℝ :=
  Real.exp z.1 * Real.cos z.2

/-- Right-hand side $f(x, y) = e^x$ of the aggregated example. -/
noncomputable def aggregatedF (z : ℝ × ℝ) : ℝ :=
  Real.exp z.1

@[simp, grind =]
lemma aggregatedU_apply (x y : ℝ) : aggregatedU (x, y) = Real.exp x * Real.cos y := by rfl

@[simp, grind =]
lemma aggregatedF_apply (x y : ℝ) : aggregatedF (x, y) = Real.exp x := by rfl

/-- Holomorphic generation of `(aggregatedU, aggregatedF)` from $w(\zeta) = e^\zeta$ and exact
hyperbolic Monge–Ampère verification on $\mathbb{R}^2$. -/
theorem aggregated_holomorphic_and_hma :
    (∀ z : ℝ × ℝ, (Complex.exp (complexEmbed z)).re = aggregatedU z) ∧
      (∀ z : ℝ × ℝ, ‖Complex.exp (complexEmbed z)‖ = aggregatedF z) ∧
      IsHyperbolicMASol aggregatedF Set.univ aggregatedU := by
  have hre : ∀ z : ℝ × ℝ, (Complex.exp (complexEmbed z)).re = aggregatedU z := by
    rintro ⟨x, y⟩
    have heq : Complex.exp (complexEmbed (x, y)) =
        ((Real.exp x * Real.cos y : ℝ) : ℂ) +
          ((Real.exp x * Real.sin y : ℝ) : ℂ) * Complex.I := by
      rw [complexEmbed_apply, Complex.exp_add_mul_I]
      push_cast; ring
    rw [heq, ← Complex.mk_eq_add_mul_I, aggregatedU_apply]
  have hnorm : ∀ z : ℝ × ℝ, ‖Complex.exp (complexEmbed z)‖ = aggregatedF z := by
    rintro ⟨x, y⟩
    rw [complexEmbed_apply, Complex.norm_exp]
    simp [aggregatedF_apply]
  have hw : ∀ ζ ∈ (Set.univ : Set ℂ), HasDerivAt Complex.exp (Complex.exp ζ) ζ :=
    fun ζ _ ↦ Complex.hasDerivAt_exp ζ
  have hsol := holomorphic_re_solves_hma isOpen_univ (Ω := Set.univ) (fun _ _ ↦ trivial) hw hw
  refine ⟨hre, hnorm, ?_⟩
  convert hsol using 1
  · ext z; exact (hnorm z).symm
  · ext z; exact (hre z).symm

/-- Exact first/second partial derivatives and characteristic slopes $a = -(\sin y + 1) / \cos y <
0$ and $b = (-\sin y + 1) / \cos y > 0$ on $\Omega = [0, 2] \times [-1/3, 2/3]$
(`ms.tex:2187–2193`). -/
theorem aggregated_partials_and_slopes {z : ℝ × ℝ} (hz : z ∈ aggregatedDomain.toSet) :
    partialX aggregatedU z = Real.exp z.1 * Real.cos z.2 ∧
      partialY aggregatedU z = -Real.exp z.1 * Real.sin z.2 ∧
      hmaCharSlopeA (partialXY aggregatedU z) (partialYY aggregatedU z) (aggregatedF z) =
        -(Real.sin z.2 + 1) / Real.cos z.2 ∧
      hmaCharSlopeB (partialXY aggregatedU z) (partialYY aggregatedU z) (aggregatedF z) =
        (-Real.sin z.2 + 1) / Real.cos z.2 ∧
      hmaCharSlopeA (partialXY aggregatedU z) (partialYY aggregatedU z) (aggregatedF z) < 0 ∧
      0 < hmaCharSlopeB (partialXY aggregatedU z) (partialYY aggregatedU z) (aggregatedF z) := by
  rcases z with ⟨x, y⟩
  rw [RectDomain.mem_toSet_iff] at hz
  have hpx_all : ∀ x' y' : ℝ, partialX aggregatedU (x', y') = Real.exp x' * Real.cos y' :=
    fun x' y' ↦ by
      rw [partialX_apply]
      exact ((Real.hasDerivAt_exp x').mul_const (Real.cos y')).deriv
  have hpy_all : ∀ x' y' : ℝ, partialY aggregatedU (x', y') = -Real.exp x' * Real.sin y' :=
    fun x' y' ↦ by
      rw [partialY_apply]
      exact (((Real.hasDerivAt_cos y').const_mul (Real.exp x')).congr_deriv (by ring)).deriv
  have hpxy : partialXY aggregatedU (x, y) = -Real.exp x * Real.sin y := by
    rw [partialXY_apply, partialY_apply]
    have heq : (fun s ↦ partialX aggregatedU (x, s)) = fun s ↦ Real.exp x * Real.cos s :=
      funext fun s ↦ hpx_all x s
    rw [heq]
    exact (((Real.hasDerivAt_cos y).const_mul (Real.exp x)).congr_deriv (by ring)).deriv
  have hpyy : partialYY aggregatedU (x, y) = -Real.exp x * Real.cos y := by
    rw [partialYY_apply, partialY_apply]
    have heq : (fun s ↦ partialY aggregatedU (x, s)) = fun s ↦ -Real.exp x * Real.sin s :=
      funext fun s ↦ hpy_all x s
    rw [heq]
    exact ((Real.hasDerivAt_sin y).const_mul (-Real.exp x)).deriv
  have hcos_pos : 0 < Real.cos y :=
    cos_pos_of_abs_le_two_thirds (by dsimp [aggregatedDomain] at hz; linarith [hz.2.1])
      (by dsimp [aggregatedDomain] at hz; linarith [hz.2.2])
  have hexp_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have hcos_ne : Real.cos y ≠ 0 := hcos_pos.ne'
  have hden_ne : -Real.exp x * Real.cos y ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hexp_ne) hcos_ne
  have hsin_sq : Real.sin y ^ 2 < 1 ^ 2 := by
    have h1 := Real.cos_sq_add_sin_sq y
    have h2 : 0 < Real.cos y ^ 2 := sq_pos_of_pos hcos_pos
    linarith
  have hsin_abs : |Real.sin y| < 1 := by
    rwa [sq_lt_sq, abs_one] at hsin_sq
  have ha_eq : hmaCharSlopeA (partialXY aggregatedU (x, y)) (partialYY aggregatedU (x, y))
      (aggregatedF (x, y)) = -(Real.sin y + 1) / Real.cos y := by
    rw [hmaCharSlopeA_apply, hpxy, hpyy, aggregatedF_apply, div_eq_div_iff hden_ne hcos_ne]
    ring
  have hb_eq : hmaCharSlopeB (partialXY aggregatedU (x, y)) (partialYY aggregatedU (x, y))
      (aggregatedF (x, y)) = (-Real.sin y + 1) / Real.cos y := by
    rw [hmaCharSlopeB_apply, hpxy, hpyy, aggregatedF_apply, div_eq_div_iff hden_ne hcos_ne]
    ring
  refine ⟨hpx_all x y, hpy_all x y, ha_eq, hb_eq, ?_, ?_⟩
  · rw [ha_eq, neg_div]
    exact neg_lt_zero.mpr (div_pos (by linarith [(abs_lt.mp hsin_abs).1]) hcos_pos)
  · rw [hb_eq]
    exact div_pos (by linarith [(abs_lt.mp hsin_abs).2]) hcos_pos

/-- Boundary characteristic classification for the aggregated example on
$\Omega = [0, 2] \times [-1/3, 2/3]$. -/
theorem aggregated_boundary_classification {z : ℝ × ℝ} (hz : z ∈ aggregatedDomain.toSet) :
    let a := hmaCharSlopeA (partialXY aggregatedU z) (partialYY aggregatedU z) (aggregatedF z)
    let b := hmaCharSlopeB (partialXY aggregatedU z) (partialYY aggregatedU z) (aggregatedF z)
    classifyBoundaryChar (charTangent2D a) normalWest = .entering ∧
      classifyBoundaryChar (charTangent2D b) normalWest = .entering ∧
      classifyBoundaryChar (charTangent2D a) normalEast = .leaving ∧
      classifyBoundaryChar (charTangent2D b) normalEast = .leaving ∧
      classifyBoundaryChar (charTangent2D a) normalNorth = .entering ∧
      classifyBoundaryChar (charTangent2D b) normalNorth = .leaving ∧
      classifyBoundaryChar (charTangent2D a) normalSouth = .leaving ∧
      classifyBoundaryChar (charTangent2D b) normalSouth = .entering := by
  intro a b
  obtain ⟨_, _, _, _, ha_neg, hb_pos⟩ := aggregated_partials_and_slopes hz
  refine ⟨(western_boundary_both_entering a b).2.2.1, (western_boundary_both_entering a b).2.2.2,
    (eastern_boundary_both_leaving a b).2.2.1, (eastern_boundary_both_leaving a b).2.2.2,
    ?_, ?_, ?_, ?_⟩
  · rw [classifyBoundaryChar_eq_entering_iff]
    simp only [dot2D_apply, charTangent2D_apply, normalNorth_eq]; linarith
  · rw [classifyBoundaryChar_eq_leaving_iff]
    simp only [dot2D_apply, charTangent2D_apply, normalNorth_eq]; linarith
  · rw [classifyBoundaryChar_eq_leaving_iff]
    simp only [dot2D_apply, charTangent2D_apply, normalSouth_eq]; linarith
  · rw [classifyBoundaryChar_eq_entering_iff]
    simp only [dot2D_apply, charTangent2D_apply, normalSouth_eq]; linarith

/-! ### 3. Section 5.3: Two-Edge Initial Strip ($u = x^3 y^2 + 1$) and Erratum #2 -/

/-- Computational domain $\Omega = [1, 2]^2$ of Section 5.3. -/
def twoEdgeDomain : RectDomain :=
  ⟨1, 2, 1, 2, by norm_num, by norm_num⟩

/-- Exact polynomial solution $u(x, y) = x^3 y^2 + 1$ of Section 5.3. -/
def twoEdgeU (z : ℝ × ℝ) : ℝ :=
  z.1 ^ 3 * z.2 ^ 2 + 1

/-- Right-hand side $f(x, y) = 2\sqrt{6}\, x^2 y$ of Section 5.3. -/
noncomputable def twoEdgeF (z : ℝ × ℝ) : ℝ :=
  2 * Real.sqrt 6 * z.1 ^ 2 * z.2

@[simp, grind =]
lemma twoEdgeU_apply (x y : ℝ) : twoEdgeU (x, y) = x ^ 3 * y ^ 2 + 1 := by rfl

@[simp, grind =]
lemma twoEdgeF_apply (x y : ℝ) : twoEdgeF (x, y) = 2 * Real.sqrt 6 * x ^ 2 * y := by rfl

/-- Exact partial derivatives and global hyperbolic Monge–Ampère PDE verification for
`(twoEdgeU, twoEdgeF)`. -/
theorem twoEdge_partials_and_hma :
    (∀ x y : ℝ,
      partialX twoEdgeU (x, y) = 3 * x ^ 2 * y ^ 2 ∧
        partialY twoEdgeU (x, y) = 2 * x ^ 3 * y ∧
        partialXX twoEdgeU (x, y) = 6 * x * y ^ 2 ∧
        partialXY twoEdgeU (x, y) = 6 * x ^ 2 * y ∧
        partialYY twoEdgeU (x, y) = 2 * x ^ 3) ∧
      IsHyperbolicMASol twoEdgeF Set.univ twoEdgeU := by
  have hpx : ∀ x y : ℝ, partialX twoEdgeU (x, y) = 3 * x ^ 2 * y ^ 2 := fun x y ↦ by
    rw [partialX_apply]
    exact ((((hasDerivAt_pow 3 x).mul_const (y ^ 2)).add_const 1).congr_deriv (by ring)).deriv
  have hpy : ∀ x y : ℝ, partialY twoEdgeU (x, y) = 2 * x ^ 3 * y := fun x y ↦ by
    rw [partialY_apply]
    exact ((((hasDerivAt_pow 2 y).const_mul (x ^ 3)).add_const 1).congr_deriv (by ring)).deriv
  have hpxx : ∀ x y : ℝ, partialXX twoEdgeU (x, y) = 6 * x * y ^ 2 := fun x y ↦ by
    rw [partialXX_apply, partialX_apply]
    have heq : (fun s ↦ partialX twoEdgeU (s, y)) = fun s ↦ (3 * y ^ 2) * s ^ 2 :=
      funext fun s ↦ by rw [hpx s y]; ring
    rw [heq]
    exact (((hasDerivAt_pow 2 x).const_mul (3 * y ^ 2)).congr_deriv (by ring)).deriv
  have hpxy : ∀ x y : ℝ, partialXY twoEdgeU (x, y) = 6 * x ^ 2 * y := fun x y ↦ by
    rw [partialXY_apply, partialY_apply]
    have heq : (fun s ↦ partialX twoEdgeU (x, s)) = fun s ↦ (3 * x ^ 2) * s ^ 2 :=
      funext fun s ↦ hpx x s
    rw [heq]
    exact (((hasDerivAt_pow 2 y).const_mul (3 * x ^ 2)).congr_deriv (by ring)).deriv
  have hpyy : ∀ x y : ℝ, partialYY twoEdgeU (x, y) = 2 * x ^ 3 := fun x y ↦ by
    rw [partialYY_apply, partialY_apply]
    have heq : (fun s ↦ partialY twoEdgeU (x, s)) = fun s ↦ (2 * x ^ 3) * s :=
      funext fun s ↦ hpy x s
    rw [heq]
    exact (((hasDerivAt_id y).const_mul (2 * x ^ 3)).congr_deriv (by ring)).deriv
  refine ⟨fun x y ↦ ⟨hpx x y, hpy x y, hpxx x y, hpxy x y, hpyy x y⟩, ?_⟩
  rw [isHyperbolicMASol_iff]
  rintro ⟨x, y⟩ _
  rw [mongeAmpereDet_apply, hpxx x y, hpxy x y, hpyy x y, twoEdgeF_apply]
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  calc
    6 * x * y ^ 2 * (2 * x ^ 3) - (6 * x ^ 2 * y) ^ 2 + (2 * Real.sqrt 6 * x ^ 2 * y) ^ 2
        = (-24 + 4 * Real.sqrt 6 ^ 2) * x ^ 4 * y ^ 2 := by ring
    _ = 0 := by rw [hs6]; ring

/-- Closed-form slopes $a = (-3 + \sqrt{6}) y / x < 0$ and $b = -(3 + \sqrt{6}) y / x < 0$ on
$\Omega = [1, 2]^2$ (`ms.tex:2222–2225`). -/
theorem twoEdge_slopes_neg {z : ℝ × ℝ} (hz : z ∈ twoEdgeDomain.toSet) :
    let a := hmaCharSlopeA (partialXY twoEdgeU z) (partialYY twoEdgeU z) (twoEdgeF z)
    let b := hmaCharSlopeB (partialXY twoEdgeU z) (partialYY twoEdgeU z) (twoEdgeF z)
    a = (-3 + Real.sqrt 6) * z.2 / z.1 ∧
      b = -(3 + Real.sqrt 6) * z.2 / z.1 ∧
      a < 0 ∧ b < 0 := by
  intro a b
  rcases z with ⟨x, y⟩
  rw [RectDomain.mem_toSet_iff] at hz
  have hx_pos : 0 < x := by dsimp [twoEdgeDomain] at hz; linarith [hz.1.1]
  have hy_pos : 0 < y := by dsimp [twoEdgeDomain] at hz; linarith [hz.2.1]
  obtain ⟨_, _, _, hpxy, hpyy⟩ := twoEdge_partials_and_hma.1 x y
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have h2x3_ne : 2 * x ^ 3 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 3 hx_ne)
  have ha_eq : a = (-3 + Real.sqrt 6) * y / x := by
    dsimp only [a]
    rw [hmaCharSlopeA_apply, hpxy, hpyy, twoEdgeF_apply, div_eq_div_iff h2x3_ne hx_ne]
    ring
  have hb_eq : b = -(3 + Real.sqrt 6) * y / x := by
    dsimp only [b]
    rw [hmaCharSlopeB_apply, hpxy, hpyy, twoEdgeF_apply, div_eq_div_iff h2x3_ne hx_ne]
    ring
  have hs6_lt : Real.sqrt 6 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨ha_eq, hb_eq, ?_, ?_⟩
  · rw [ha_eq]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hy_pos) hx_pos
  · rw [hb_eq]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hy_pos) hx_pos

/-- Non-vacuity witness for Section 5.3 on $\Omega = [1, 2]^2$ at $(3/2, 3/2)$. -/
theorem twoEdge_domain_nonvacuous :
    ((3 / 2 : ℝ), (3 / 2 : ℝ)) ∈ twoEdgeDomain.toSet ∧
      IsHyperbolicMASol twoEdgeF twoEdgeDomain.toSet twoEdgeU ∧
      0 < twoEdgeF (3 / 2, 3 / 2) := by
  refine ⟨by rw [RectDomain.mem_toSet_iff]; norm_num [twoEdgeDomain],
    isHyperbolicMASol_iff.mpr fun z _ ↦ isHyperbolicMASol_iff.mp twoEdge_partials_and_hma.2 z
      trivial, ?_⟩
  rw [twoEdgeF_apply]
  have hs6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  positivity

/-- **Disproof of the literal swapped normal subscripts in `ms.tex:2230–2231`**:
for every $x, y \in [1, 2]$, the printed third and fourth lines
$\mathbf{x}_{\alpha,\beta}(2, y) \cdot \hat{\mathbf{n}}_{\mathrm{N}} > 0$ and
$\mathbf{x}_{\alpha,\beta}(x, 2) \cdot \hat{\mathbf{n}}_{\mathrm{E}} < 0$ fail because
$\mathbf{x}_{\alpha,\beta}(2, y) \cdot \hat{\mathbf{n}}_{\mathrm{N}} < 0$ and
$\mathbf{x}_{\alpha,\beta}(x, 2) \cdot \hat{\mathbf{n}}_{\mathrm{E}} = 1 > 0$. -/
theorem counterexample_twoEdge_swapped_NE_normals {x y : ℝ}
    (hx : x ∈ Set.Icc (1 : ℝ) 2) (hy : y ∈ Set.Icc (1 : ℝ) 2) :
    let aE := hmaCharSlopeA (partialXY twoEdgeU (2, y)) (partialYY twoEdgeU (2, y))
      (twoEdgeF (2, y))
    let bE := hmaCharSlopeB (partialXY twoEdgeU (2, y)) (partialYY twoEdgeU (2, y))
      (twoEdgeF (2, y))
    let aN := hmaCharSlopeA (partialXY twoEdgeU (x, 2)) (partialYY twoEdgeU (x, 2))
      (twoEdgeF (x, 2))
    let bN := hmaCharSlopeB (partialXY twoEdgeU (x, 2)) (partialYY twoEdgeU (x, 2))
      (twoEdgeF (x, 2))
    aN < 0 ∧ bN < 0 ∧
      ¬ (0 < dot2D (charTangent2D aE) normalNorth) ∧
      ¬ (0 < dot2D (charTangent2D bE) normalNorth) ∧
      ¬ (dot2D (charTangent2D aN) normalEast < 0) ∧
      ¬ (dot2D (charTangent2D bN) normalEast < 0) := by
  intro aE bE aN bN
  have h2y : ((2 : ℝ), y) ∈ twoEdgeDomain.toSet := by
    rw [RectDomain.mem_toSet_iff]
    exact ⟨by norm_num [twoEdgeDomain], hy⟩
  have hx2 : (x, (2 : ℝ)) ∈ twoEdgeDomain.toSet := by
    rw [RectDomain.mem_toSet_iff]
    exact ⟨hx, by norm_num [twoEdgeDomain]⟩
  obtain ⟨_, _, haE_neg, hbE_neg⟩ := twoEdge_slopes_neg h2y
  obtain ⟨_, _, haN_neg, hbN_neg⟩ := twoEdge_slopes_neg hx2
  refine ⟨haN_neg, hbN_neg, ?_, ?_, ?_, ?_⟩
  · simp only [dot2D_apply, charTangent2D_apply, normalNorth_eq]; linarith
  · simp only [dot2D_apply, charTangent2D_apply, normalNorth_eq]; linarith
  · simp only [dot2D_apply, charTangent2D_apply, normalEast_eq]; norm_num
  · simp only [dot2D_apply, charTangent2D_apply, normalEast_eq]; norm_num

/-- **Sharp repaired boundary inner-product signs and classifications for Section 5.3**:
at West $(1, y)$ with $\hat{\mathbf{n}}_{\mathrm{W}}$ and North $(x, 2)$ with
$\hat{\mathbf{n}}_{\mathrm{N}}$ both characteristics enter (two initial strips), whereas at South
$(x, 1)$ with $\hat{\mathbf{n}}_{\mathrm{S}}$ and East $(2, y)$ with $\hat{\mathbf{n}}_{\mathrm{E}}$
both characteristics leave (zero boundary conditions). -/
theorem twoEdge_boundary_classification_repaired {x y : ℝ}
    (hx : x ∈ Set.Icc (1 : ℝ) 2) (hy : y ∈ Set.Icc (1 : ℝ) 2) :
    let slopeA := fun z ↦ hmaCharSlopeA (partialXY twoEdgeU z) (partialYY twoEdgeU z) (twoEdgeF z)
    let slopeB := fun z ↦ hmaCharSlopeB (partialXY twoEdgeU z) (partialYY twoEdgeU z) (twoEdgeF z)
    (slopeA (1, y) < 0 ∧ slopeB (1, y) < 0) ∧
      (classifyBoundaryChar (charTangent2D (slopeA (1, y))) normalWest = .entering ∧
        classifyBoundaryChar (charTangent2D (slopeB (1, y))) normalWest = .entering) ∧
      (classifyBoundaryChar (charTangent2D (slopeA (x, 1))) normalSouth = .leaving ∧
        classifyBoundaryChar (charTangent2D (slopeB (x, 1))) normalSouth = .leaving) ∧
      (classifyBoundaryChar (charTangent2D (slopeA (2, y))) normalEast = .leaving ∧
        classifyBoundaryChar (charTangent2D (slopeB (2, y))) normalEast = .leaving) ∧
      (classifyBoundaryChar (charTangent2D (slopeA (x, 2))) normalNorth = .entering ∧
        classifyBoundaryChar (charTangent2D (slopeB (x, 2))) normalNorth = .entering) := by
  intro slopeA slopeB
  have hW : ((1 : ℝ), y) ∈ twoEdgeDomain.toSet := by
    rw [RectDomain.mem_toSet_iff]
    exact ⟨by norm_num [twoEdgeDomain], hy⟩
  have hS : (x, (1 : ℝ)) ∈ twoEdgeDomain.toSet := by
    rw [RectDomain.mem_toSet_iff]
    exact ⟨hx, by norm_num [twoEdgeDomain]⟩
  have hN : (x, (2 : ℝ)) ∈ twoEdgeDomain.toSet := by
    rw [RectDomain.mem_toSet_iff]
    exact ⟨hx, by norm_num [twoEdgeDomain]⟩
  obtain ⟨_, _, haW, hbW⟩ := twoEdge_slopes_neg hW
  obtain ⟨_, _, haS, hbS⟩ := twoEdge_slopes_neg hS
  obtain ⟨_, _, haN, hbN⟩ := twoEdge_slopes_neg hN
  refine ⟨⟨haW, hbW⟩,
    (western_boundary_both_entering (slopeA (1, y)) (slopeB (1, y))).2.2,
    ⟨?_, ?_⟩,
    (eastern_boundary_both_leaving (slopeA (2, y)) (slopeB (2, y))).2.2,
    ⟨?_, ?_⟩⟩
  · rw [classifyBoundaryChar_eq_leaving_iff]
    simp only [dot2D_apply, charTangent2D_apply, normalSouth_eq, slopeA]; linarith
  · rw [classifyBoundaryChar_eq_leaving_iff]
    simp only [dot2D_apply, charTangent2D_apply, normalSouth_eq, slopeB]; linarith
  · rw [classifyBoundaryChar_eq_entering_iff]
    simp only [dot2D_apply, charTangent2D_apply, normalNorth_eq, slopeA]; linarith
  · rw [classifyBoundaryChar_eq_entering_iff]
    simp only [dot2D_apply, charTangent2D_apply, normalNorth_eq, slopeB]; linarith

/-- Exact reconstruction of both initial strips ($x = 1$ Western and $y = 2$ Northern) in Section
5.3 (`ms.tex:2237–2243`). -/
theorem twoEdge_initial_strips_reconstruct {x y : ℝ}
    (hx : x ∈ Set.Icc (1 : ℝ) 2) (hy : y ∈ Set.Icc (1 : ℝ) 2) :
    let dW := westernInitialStripExt (fun s ↦ s ^ 2 + 1) (fun s ↦ 3 * s ^ 2)
      (fun s ↦ twoEdgeF (1, s)) y
    let dN := southernStripExt (fun s ↦ 4 * s ^ 3 + 1) (fun s ↦ 4 * s ^ 3)
      (fun s ↦ twoEdgeF (s, 2)) x
    (dW.q = 2 * y ∧ dW.t = 2 ∧ dW.s = 6 * y ∧
      dW.a = (-3 + Real.sqrt 6) * y ∧ dW.b = -(3 + Real.sqrt 6) * y ∧ dW.r = 6 * y ^ 2) ∧
      (dN.p = 12 * x ^ 2 ∧ dN.r = 24 * x ∧ dN.s = 12 * x ^ 2 ∧
        dN.a = 2 * (-3 + Real.sqrt 6) / x ∧ dN.b = -2 * (3 + Real.sqrt 6) / x ∧
        dN.t = 2 * x ^ 3) := by
  intro dW dN
  have hx_pos : 0 < x := by linarith [hx.1]
  have hy_pos : 0 < y := by linarith [hy.1]
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have hy_ne : y ≠ 0 := hy_pos.ne'
  have hs6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hs6_ne : Real.sqrt 6 ≠ 0 := hs6_pos.ne'
  have hs6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs6_lt : Real.sqrt 6 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hd_uW : ∀ s : ℝ, deriv (fun u ↦ u ^ 2 + 1) s = 2 * s := fun s ↦
    (((hasDerivAt_pow 2 s).add_const 1).congr_deriv (by ring)).deriv
  have hdd_uW : deriv (deriv (fun u : ℝ ↦ u ^ 2 + 1)) y = 2 := by
    rw [funext hd_uW]
    exact (((hasDerivAt_id y).const_mul 2).congr_deriv (by ring)).deriv
  have hd_pW : deriv (fun u : ℝ ↦ 3 * u ^ 2) y = 6 * y :=
    (((hasDerivAt_pow 2 y).const_mul 3).congr_deriv (by ring)).deriv
  have hd_uN : ∀ s : ℝ, deriv (fun u ↦ 4 * u ^ 3 + 1) s = 12 * s ^ 2 := fun s ↦
    ((((hasDerivAt_pow 3 s).const_mul 4).add_const 1).congr_deriv (by ring)).deriv
  have hdd_uN : deriv (deriv (fun u : ℝ ↦ 4 * u ^ 3 + 1)) x = 24 * x := by
    rw [funext hd_uN]
    exact (((hasDerivAt_pow 2 x).const_mul 12).congr_deriv (by ring)).deriv
  have hd_qN : deriv (fun u : ℝ ↦ 4 * u ^ 3) x = 12 * x ^ 2 :=
    (((hasDerivAt_pow 3 x).const_mul 4).congr_deriv (by ring)).deriv
  have hdenN1 : 3 + Real.sqrt 6 ≠ 0 := by linarith
  have hdenN2 : 3 - Real.sqrt 6 ≠ 0 := by linarith
  have haW : (-(6 * y) + 2 * Real.sqrt 6 * 1 ^ 2 * y) / 2 = (-3 + Real.sqrt 6) * y := by ring
  have hbW : (-(6 * y) - 2 * Real.sqrt 6 * 1 ^ 2 * y) / 2 = -(3 + Real.sqrt 6) * y := by ring
  have haN : -(24 * x) / (12 * x ^ 2 + 2 * Real.sqrt 6 * x ^ 2 * 2) =
      2 * (-3 + Real.sqrt 6) / x := by
    have h1 : 12 * x ^ 2 + 2 * Real.sqrt 6 * x ^ 2 * 2 = 4 * x ^ 2 * (3 + Real.sqrt 6) := by ring
    rw [h1, div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx_ne)) hdenN1)
      hx_ne]
    linear_combination -8 * x ^ 2 * hs6_sq
  have hbN : -(24 * x) / (12 * x ^ 2 - 2 * Real.sqrt 6 * x ^ 2 * 2) =
      -2 * (3 + Real.sqrt 6) / x := by
    have h1 : 12 * x ^ 2 - 2 * Real.sqrt 6 * x ^ 2 * 2 = 4 * x ^ 2 * (3 - Real.sqrt 6) := by ring
    rw [h1, div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx_ne)) hdenN2)
      hx_ne]
    linear_combination -8 * x ^ 2 * hs6_sq
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [westernInitialStripExt_q, hd_uW]
  · rw [westernInitialStripExt_t, hdd_uW]
  · rw [westernInitialStripExt_s, hd_pW]
  · rw [westernInitialStripExt_a, hd_pW, hdd_uW, twoEdgeF_apply, haW]
  · rw [westernInitialStripExt_b, hd_pW, hdd_uW, twoEdgeF_apply, hbW]
  · rw [westernInitialStripExt_r, hd_pW, hdd_uW, twoEdgeF_apply, haW, hbW,
      show (-3 + Real.sqrt 6) * y - -(3 + Real.sqrt 6) * y = 2 * Real.sqrt 6 * y by ring,
      div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero hs6_ne) hy_ne)]
    linear_combination -4 * Real.sqrt 6 * y ^ 3 * hs6_sq
  · rw [southernStripExt_p, hd_uN]
  · rw [southernStripExt_r, hdd_uN]
  · rw [southernStripExt_s, hd_qN]
  · rw [southernStripExt_a, hdd_uN, hd_qN, twoEdgeF_apply, haN]
  · rw [southernStripExt_b, hdd_uN, hd_qN, twoEdgeF_apply, hbN]
  · rw [southernStripExt_t, hdd_uN, hd_qN, twoEdgeF_apply, haN, hbN, ← sub_div,
      show 2 * (-3 + Real.sqrt 6) - -2 * (3 + Real.sqrt 6) = 4 * Real.sqrt 6 by ring,
      div_eq_iff (div_ne_zero (mul_ne_zero (by norm_num) hs6_ne) hx_ne),
      show 2 * x ^ 3 * (4 * Real.sqrt 6 / x) = 8 * Real.sqrt 6 * x ^ 2 * (x / x) by ring,
      div_self hx_ne]
    ring

/-! ### 4. Section 5.4: Varying Number of Boundary Conditions ($u = 1 + e^{2y/x}$) -/

/-- Computational domain $\Omega = [1, 5/2] \times [-2, -3/2]$ of Section 5.4. -/
noncomputable def varyingDomain : RectDomain :=
  ⟨1, 5 / 2, -2, -3 / 2, by norm_num, by norm_num⟩

/-- Exact solution $u(x, y) = 1 + e^{2 y / x}$ of Section 5.4. -/
noncomputable def varyingU (z : ℝ × ℝ) : ℝ :=
  1 + Real.exp (2 * z.2 / z.1)

/-- Right-hand side $f(x, y) = \frac{2}{x^2} e^{2 y / x}$ of Section 5.4. -/
noncomputable def varyingF (z : ℝ × ℝ) : ℝ :=
  2 / z.1 ^ 2 * Real.exp (2 * z.2 / z.1)

@[simp, grind =]
lemma varyingU_apply (x y : ℝ) : varyingU (x, y) = 1 + Real.exp (2 * y / x) := by rfl

@[simp, grind =]
lemma varyingF_apply (x y : ℝ) :
    varyingF (x, y) = 2 / x ^ 2 * Real.exp (2 * y / x) := by rfl

private lemma hasDerivAt_varying_expX {x y : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (2 * y / s))
      (-2 * y / x ^ 2 * Real.exp (2 * y / x)) x := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 2 * y / s) (-(2 * y) / x ^ 2) x := by
    have hd : HasDerivAt (fun s : ℝ ↦ 2 * y * s⁻¹) (-(2 * y) / x ^ 2) x := by
      refine ((hasDerivAt_inv hx).const_mul (2 * y)).congr_deriv ?_
      rw [div_eq_mul_inv]; ring
    simpa only [div_eq_mul_inv] using hd
  refine ((Real.hasDerivAt_exp (2 * y / x)).comp x h1).congr_deriv ?_
  ring

private lemma hasDerivAt_varying_expY (x y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s / x))
      (2 / x * Real.exp (2 * y / x)) y := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s / x) (2 / x) y := by
    refine (((hasDerivAt_id y).const_mul 2).div_const x).congr_deriv ?_
    ring
  refine ((Real.hasDerivAt_exp (2 * y / x)).comp y h1).congr_deriv ?_
  ring

/-- Partial derivatives and exact hyperbolic Monge–Ampère verification for `(varyingU, varyingF)` on
$\{z \mid z.1 \neq 0\}$ (and in particular on $\Omega = [1, 5/2] \times [-2, -3/2]$). -/
theorem varying_partials_and_hma :
    (∀ x y : ℝ, x ≠ 0 →
      partialX varyingU (x, y) = -2 * y / x ^ 2 * Real.exp (2 * y / x) ∧
        partialY varyingU (x, y) = 2 / x * Real.exp (2 * y / x) ∧
        partialXX varyingU (x, y) =
          (4 * y / x ^ 3 + 4 * y ^ 2 / x ^ 4) * Real.exp (2 * y / x) ∧
        partialXY varyingU (x, y) =
          (-2 / x ^ 2 - 4 * y / x ^ 3) * Real.exp (2 * y / x) ∧
        partialYY varyingU (x, y) = 4 / x ^ 2 * Real.exp (2 * y / x)) ∧
      IsHyperbolicMASol varyingF varyingDomain.toSet varyingU := by
  have hpx : ∀ x y : ℝ, x ≠ 0 →
      partialX varyingU (x, y) = -2 * y / x ^ 2 * Real.exp (2 * y / x) := fun x y hx ↦ by
    rw [partialX_apply]
    exact ((hasDerivAt_varying_expX hx).const_add 1).deriv
  have hpy : ∀ x y : ℝ,
      partialY varyingU (x, y) = 2 / x * Real.exp (2 * y / x) := fun x y ↦ by
    rw [partialY_apply]
    exact ((hasDerivAt_varying_expY x y).const_add 1).deriv
  have hpxx : ∀ x y : ℝ, x ≠ 0 →
      partialXX varyingU (x, y) =
        (4 * y / x ^ 3 + 4 * y ^ 2 / x ^ 4) * Real.exp (2 * y / x) := fun x y hx ↦ by
    rw [partialXX_apply, partialX_apply]
    have hnhds : {s : ℝ | s ≠ 0} ∈ nhds x := isOpen_ne.mem_nhds hx
    have hev : (fun s ↦ partialX varyingU (s, y)) =ᶠ[nhds x]
        fun s ↦ (-2 * y) / s ^ 2 * Real.exp (2 * y / s) := by
      filter_upwards [hnhds] with s hs
      exact hpx s y hs
    rw [hev.deriv_eq]
    have hq : HasDerivAt (fun s : ℝ ↦ (-2 * y) / s ^ 2) (4 * y / x ^ 3) x := by
      have hd := (hasDerivAt_const x (-2 * y)).div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx)
      refine hd.congr_deriv ?_
      have hx4 : (x ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero 2 hx)
      have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
      rw [div_eq_div_iff hx4 hx3]; ring
    have hprod := (hq.mul (hasDerivAt_varying_expX hx)).congr_deriv (by
      have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
      have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
      have hx4 : x ^ 4 ≠ 0 := pow_ne_zero 4 hx
      suffices hs : ((4 * y / x ^ 3 * Real.exp (2 * y / x) +
          -2 * y / x ^ 2 * (-2 * y / x ^ 2 * Real.exp (2 * y / x))) -
          (4 * y / x ^ 3 + 4 * y ^ 2 / x ^ 4) * Real.exp (2 * y / x)) * x ^ 4 = 0 by
        exact sub_eq_zero.mp (mul_right_cancel₀ hx4 (hs.trans (zero_mul _).symm))
      calc
        ((4 * y / x ^ 3 * Real.exp (2 * y / x) +
            -2 * y / x ^ 2 * (-2 * y / x ^ 2 * Real.exp (2 * y / x))) -
            (4 * y / x ^ 3 + 4 * y ^ 2 / x ^ 4) * Real.exp (2 * y / x)) * x ^ 4
            = (4 * y * (x ^ 3 / x ^ 3) * x + 4 * y ^ 2 * (x ^ 2 / x ^ 2) * (x ^ 2 / x ^ 2) -
                (4 * y * (x ^ 3 / x ^ 3) * x + 4 * y ^ 2 * (x ^ 4 / x ^ 4))) *
                Real.exp (2 * y / x) := by ring
        _ = 0 := by rw [div_self hx3, div_self hx2, div_self hx4]; ring)
    exact hprod.deriv
  have hpxy : ∀ x y : ℝ, x ≠ 0 →
      partialXY varyingU (x, y) =
        (-2 / x ^ 2 - 4 * y / x ^ 3) * Real.exp (2 * y / x) := fun x y hx ↦ by
    rw [partialXY_apply, partialY_apply]
    have heq : (fun s ↦ partialX varyingU (x, s)) =
        fun s ↦ (-2 / x ^ 2 * s) * Real.exp (2 * s / x) :=
      funext fun s ↦ by rw [hpx x s hx]; ring
    rw [heq]
    have hlin : HasDerivAt (fun s : ℝ ↦ -2 / x ^ 2 * s) (-2 / x ^ 2) y := by
      simpa using (hasDerivAt_id y).const_mul (-2 / x ^ 2)
    have hprod := (hlin.mul (hasDerivAt_varying_expY x y)).congr_deriv (by
      have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
      have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
      suffices hs : ((-2 / x ^ 2 * Real.exp (2 * y / x) +
          -2 / x ^ 2 * y * (2 / x * Real.exp (2 * y / x))) -
          (-2 / x ^ 2 - 4 * y / x ^ 3) * Real.exp (2 * y / x)) * x ^ 3 = 0 by
        exact sub_eq_zero.mp (mul_right_cancel₀ hx3 (hs.trans (zero_mul _).symm))
      calc
        ((-2 / x ^ 2 * Real.exp (2 * y / x) +
            -2 / x ^ 2 * y * (2 / x * Real.exp (2 * y / x))) -
            (-2 / x ^ 2 - 4 * y / x ^ 3) * Real.exp (2 * y / x)) * x ^ 3
            = (-2 * (x ^ 2 / x ^ 2) * x - 4 * y * (x ^ 2 / x ^ 2) * (x / x) -
                (-2 * (x ^ 2 / x ^ 2) * x - 4 * y * (x ^ 3 / x ^ 3))) *
                Real.exp (2 * y / x) := by ring
        _ = 0 := by rw [div_self hx2, div_self hx, div_self hx3]; ring)
    exact hprod.deriv
  have hpyy : ∀ x y : ℝ, x ≠ 0 →
      partialYY varyingU (x, y) = 4 / x ^ 2 * Real.exp (2 * y / x) := fun x y hx ↦ by
    rw [partialYY_apply, partialY_apply]
    have heq : (fun s ↦ partialY varyingU (x, s)) = fun s ↦ 2 / x * Real.exp (2 * s / x) :=
      funext fun s ↦ hpy x s
    rw [heq]
    exact (((hasDerivAt_varying_expY x y).const_mul (2 / x)).congr_deriv (by ring)).deriv
  refine ⟨fun x y hx ↦ ⟨hpx x y hx, hpy x y, hpxx x y hx, hpxy x y hx, hpyy x y hx⟩, ?_⟩
  rw [isHyperbolicMASol_iff]
  rintro ⟨x, y⟩ hz
  rw [RectDomain.mem_toSet_iff] at hz
  have hx_ne : x ≠ 0 := by dsimp [varyingDomain] at hz; linarith [hz.1.1]
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx_ne
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx_ne
  have hx4 : x ^ 4 ≠ 0 := pow_ne_zero 4 hx_ne
  have hx6 : x ^ 6 ≠ 0 := pow_ne_zero 6 hx_ne
  rw [mongeAmpereDet_apply, hpxx x y hx_ne, hpxy x y hx_ne, hpyy x y hx_ne, varyingF_apply]
  suffices hs : (((4 * y / x ^ 3 + 4 * y ^ 2 / x ^ 4) * Real.exp (2 * y / x)) *
      (4 / x ^ 2 * Real.exp (2 * y / x)) -
      ((-2 / x ^ 2 - 4 * y / x ^ 3) * Real.exp (2 * y / x)) ^ 2 +
      (2 / x ^ 2 * Real.exp (2 * y / x)) ^ 2) * x ^ 6 = 0 from
    mul_right_cancel₀ hx6 (hs.trans (zero_mul _).symm)
  calc
    (((4 * y / x ^ 3 + 4 * y ^ 2 / x ^ 4) * Real.exp (2 * y / x)) *
        (4 / x ^ 2 * Real.exp (2 * y / x)) -
        ((-2 / x ^ 2 - 4 * y / x ^ 3) * Real.exp (2 * y / x)) ^ 2 +
        (2 / x ^ 2 * Real.exp (2 * y / x)) ^ 2) * x ^ 6
        = ((16 * y * (x ^ 3 / x ^ 3) * (x ^ 2 / x ^ 2) * x +
              16 * y ^ 2 * (x ^ 4 / x ^ 4) * (x ^ 2 / x ^ 2)) -
            (4 * (x ^ 2 / x ^ 2) ^ 2 * x ^ 2 +
              16 * y * (x ^ 2 / x ^ 2) * (x ^ 3 / x ^ 3) * x +
              16 * y ^ 2 * (x ^ 3 / x ^ 3) ^ 2) +
            4 * (x ^ 2 / x ^ 2) ^ 2 * x ^ 2) * Real.exp (2 * y / x) ^ 2 := by ring
    _ = 0 := by rw [div_self hx2, div_self hx3, div_self hx4]; ring

/-- Characteristic slopes $a(x, y) = 1 + y / x$ and $b(x, y) = y / x < 0$ on
$\Omega = [1, 5/2] \times [-2, -3/2]$, with $a \le 0$ for $x \le -y$ and $a > 0$ for $x > -y$
(`ms.tex:2286–2288`). -/
theorem varying_slopes_and_signs {z : ℝ × ℝ} (hz : z ∈ varyingDomain.toSet) :
    let a := hmaCharSlopeA (partialXY varyingU z) (partialYY varyingU z) (varyingF z)
    let b := hmaCharSlopeB (partialXY varyingU z) (partialYY varyingU z) (varyingF z)
    a = 1 + z.2 / z.1 ∧
      b = z.2 / z.1 ∧
      b < 0 ∧
      (z.1 ≤ -z.2 → a ≤ 0) ∧
      (-z.2 < z.1 → 0 < a) := by
  intro a b
  rcases z with ⟨x, y⟩
  rw [RectDomain.mem_toSet_iff] at hz
  have hx_pos : 0 < x := by dsimp [varyingDomain] at hz; linarith [hz.1.1]
  have hy_neg : y < 0 := by dsimp [varyingDomain] at hz; linarith [hz.2.2]
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx_ne
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx_ne
  have hexp_ne : Real.exp (2 * y / x) ≠ 0 := (Real.exp_pos _).ne'
  have hden_ne : 4 / x ^ 2 * Real.exp (2 * y / x) ≠ 0 :=
    mul_ne_zero (div_ne_zero (by norm_num) hx2) hexp_ne
  obtain ⟨_, _, _, hpxy, hpyy⟩ := varying_partials_and_hma.1 x y hx_ne
  have ha_eq : a = 1 + y / x := by
    dsimp only [a]
    rw [hmaCharSlopeA_apply, hpxy, hpyy, varyingF_apply, div_eq_iff hden_ne]
    suffices hs : (-((-2 / x ^ 2 - 4 * y / x ^ 3) * Real.exp (2 * y / x)) +
        2 / x ^ 2 * Real.exp (2 * y / x) -
        (1 + y / x) * (4 / x ^ 2 * Real.exp (2 * y / x))) * x ^ 3 = 0 by
      exact sub_eq_zero.mp (mul_right_cancel₀ hx3 (hs.trans (zero_mul _).symm))
    calc
      (-((-2 / x ^ 2 - 4 * y / x ^ 3) * Real.exp (2 * y / x)) +
          2 / x ^ 2 * Real.exp (2 * y / x) -
          (1 + y / x) * (4 / x ^ 2 * Real.exp (2 * y / x))) * x ^ 3
          = (2 * (x ^ 2 / x ^ 2) * x + 4 * y * (x ^ 3 / x ^ 3) + 2 * (x ^ 2 / x ^ 2) * x -
              4 * (x ^ 2 / x ^ 2) * x - 4 * y * (x / x) * (x ^ 2 / x ^ 2)) *
              Real.exp (2 * y / x) := by ring
      _ = 0 := by rw [div_self hx2, div_self hx3, div_self hx_ne]; ring
  have hb_eq : b = y / x := by
    dsimp only [b]
    rw [hmaCharSlopeB_apply, hpxy, hpyy, varyingF_apply, div_eq_div_iff hden_ne hx_ne]
    suffices hs : ((-((-2 / x ^ 2 - 4 * y / x ^ 3) * Real.exp (2 * y / x)) -
        2 / x ^ 2 * Real.exp (2 * y / x)) * x -
        y * (4 / x ^ 2 * Real.exp (2 * y / x))) * x ^ 2 = 0 by
      exact sub_eq_zero.mp (mul_right_cancel₀ hx2 (hs.trans (zero_mul _).symm))
    calc
      ((-((-2 / x ^ 2 - 4 * y / x ^ 3) * Real.exp (2 * y / x)) -
          2 / x ^ 2 * Real.exp (2 * y / x)) * x -
          y * (4 / x ^ 2 * Real.exp (2 * y / x))) * x ^ 2
          = (2 * (x ^ 2 / x ^ 2) * x + 4 * y * (x ^ 3 / x ^ 3) - 2 * (x ^ 2 / x ^ 2) * x -
              4 * y * (x ^ 2 / x ^ 2)) * Real.exp (2 * y / x) := by ring
      _ = 0 := by rw [div_self hx2, div_self hx3]; ring
  refine ⟨ha_eq, hb_eq, ?_, fun hge ↦ ?_, fun hlt ↦ ?_⟩
  · rw [hb_eq]; exact div_neg_of_neg_of_pos hy_neg hx_pos
  · dsimp at hge
    rw [ha_eq, one_add_div hx_ne]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hx_pos.le
  · dsimp at hlt
    rw [ha_eq, one_add_div hx_ne]
    exact div_pos (by linarith) hx_pos

/-- Complete verification of all six rows of the varying boundary-condition classification table in
Section 5.4 (`ms.tex:2305–2314`, Figure 14). -/
theorem varying_boundary_table :
    let slopeA := fun z ↦ hmaCharSlopeA (partialXY varyingU z) (partialYY varyingU z) (varyingF z)
    let slopeB := fun z ↦ hmaCharSlopeB (partialXY varyingU z) (partialYY varyingU z) (varyingF z)
    (∀ y ∈ Set.Icc (-2 : ℝ) (-3 / 2),
      classifyBoundaryChar (charTangent2D (slopeA (1, y))) normalWest = .entering ∧
        classifyBoundaryChar (charTangent2D (slopeB (1, y))) normalWest = .entering) ∧
      (∀ x ∈ Set.Ico (1 : ℝ) 2,
        classifyBoundaryChar (charTangent2D (slopeA (x, -2))) normalSouth = .leaving ∧
          classifyBoundaryChar (charTangent2D (slopeB (x, -2))) normalSouth = .leaving) ∧
      (∀ x ∈ Set.Ioc (2 : ℝ) (5 / 2),
        classifyBoundaryChar (charTangent2D (slopeA (x, -2))) normalSouth = .entering ∧
          classifyBoundaryChar (charTangent2D (slopeB (x, -2))) normalSouth = .leaving) ∧
      (∀ x ∈ Set.Ico (1 : ℝ) (3 / 2),
        classifyBoundaryChar (charTangent2D (slopeA (x, -3 / 2))) normalNorth = .entering ∧
          classifyBoundaryChar (charTangent2D (slopeB (x, -3 / 2))) normalNorth = .entering) ∧
      (∀ x ∈ Set.Ioc (3 / 2 : ℝ) (5 / 2),
        classifyBoundaryChar (charTangent2D (slopeA (x, -3 / 2))) normalNorth = .leaving ∧
          classifyBoundaryChar (charTangent2D (slopeB (x, -3 / 2))) normalNorth = .entering) ∧
      (∀ y ∈ Set.Icc (-2 : ℝ) (-3 / 2),
        classifyBoundaryChar (charTangent2D (slopeA (5 / 2, y))) normalEast = .leaving ∧
          classifyBoundaryChar (charTangent2D (slopeB (5 / 2, y))) normalEast = .leaving) := by
  intro slopeA slopeB
  refine ⟨fun y _ ↦ (western_boundary_both_entering (slopeA (1, y)) (slopeB (1, y))).2.2,
    fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun y _ ↦ (eastern_boundary_both_leaving (slopeA (5 / 2, y)) (slopeB (5 / 2, y))).2.2⟩
  · have hz : (x, (-2 : ℝ)) ∈ varyingDomain.toSet := by
      rw [RectDomain.mem_toSet_iff]
      exact ⟨⟨hx.1, by norm_num [varyingDomain]; linarith [hx.2]⟩, by norm_num [varyingDomain]⟩
    obtain ⟨ha, _, hb_neg, _, _⟩ := varying_slopes_and_signs hz
    have hx_pos : 0 < x := by linarith [hx.1]
    have ha_neg : slopeA (x, -2) < 0 := by
      change hmaCharSlopeA _ _ _ < 0
      rw [ha, one_add_div hx_pos.ne']
      exact div_neg_of_neg_of_pos (by linarith [hx.2]) hx_pos
    refine ⟨?_, ?_⟩
    · rw [classifyBoundaryChar_eq_leaving_iff]
      simp only [dot2D_apply, charTangent2D_apply, normalSouth_eq]; linarith
    · rw [classifyBoundaryChar_eq_leaving_iff]
      simp only [dot2D_apply, charTangent2D_apply, normalSouth_eq, slopeB]; linarith
  · have hz : (x, (-2 : ℝ)) ∈ varyingDomain.toSet := by
      rw [RectDomain.mem_toSet_iff]
      exact ⟨⟨by norm_num [varyingDomain]; linarith [hx.1], hx.2⟩, by norm_num [varyingDomain]⟩
    obtain ⟨_, _, hb_neg, _, ha_pos_fn⟩ := varying_slopes_and_signs hz
    have ha_pos : 0 < slopeA (x, -2) := ha_pos_fn (by dsimp; linarith [hx.1])
    refine ⟨?_, ?_⟩
    · rw [classifyBoundaryChar_eq_entering_iff]
      simp only [dot2D_apply, charTangent2D_apply, normalSouth_eq]; linarith
    · rw [classifyBoundaryChar_eq_leaving_iff]
      simp only [dot2D_apply, charTangent2D_apply, normalSouth_eq, slopeB]; linarith
  · have hz : (x, (-3 / 2 : ℝ)) ∈ varyingDomain.toSet := by
      rw [RectDomain.mem_toSet_iff]
      exact ⟨⟨hx.1, by norm_num [varyingDomain]; linarith [hx.2]⟩, by norm_num [varyingDomain]⟩
    obtain ⟨ha, _, hb_neg, _, _⟩ := varying_slopes_and_signs hz
    have hx_pos : 0 < x := by linarith [hx.1]
    have ha_neg : slopeA (x, -3 / 2) < 0 := by
      change hmaCharSlopeA _ _ _ < 0
      rw [ha, one_add_div hx_pos.ne']
      exact div_neg_of_neg_of_pos (by linarith [hx.2]) hx_pos
    refine ⟨?_, ?_⟩
    · rw [classifyBoundaryChar_eq_entering_iff]
      simp only [dot2D_apply, charTangent2D_apply, normalNorth_eq]; linarith
    · rw [classifyBoundaryChar_eq_entering_iff]
      simp only [dot2D_apply, charTangent2D_apply, normalNorth_eq, slopeB]; linarith
  · have hz : (x, (-3 / 2 : ℝ)) ∈ varyingDomain.toSet := by
      rw [RectDomain.mem_toSet_iff]
      exact ⟨⟨by norm_num [varyingDomain]; linarith [hx.1], hx.2⟩, by norm_num [varyingDomain]⟩
    obtain ⟨_, _, hb_neg, _, ha_pos_fn⟩ := varying_slopes_and_signs hz
    have ha_pos : 0 < slopeA (x, -3 / 2) := ha_pos_fn (by dsimp; linarith [hx.1])
    refine ⟨?_, ?_⟩
    · rw [classifyBoundaryChar_eq_leaving_iff]
      simp only [dot2D_apply, charTangent2D_apply, normalNorth_eq]; linarith
    · rw [classifyBoundaryChar_eq_entering_iff]
      simp only [dot2D_apply, charTangent2D_apply, normalNorth_eq, slopeB]; linarith

/-! ### 5. Section 5.5: Nonsmooth Boundary Conditions and Erratum #3 -/

/-- Nonsmooth Southern boundary slope $a_{\mathrm{S}}(x) = -e^{-3x/2} (x^2 + 1)$ (`ms.tex:2381`). -/
noncomputable def nonsmoothPrescribedASouth (x : ℝ) : ℝ :=
  -Real.exp (-3 * x / 2) * (x ^ 2 + 1)

/-- Smooth Northern boundary slope $b_{\mathrm{N}}(x) = \frac{-\sin(1/2) \sinh(x) + f(x,
1/2)}{\cos(1/2) \cosh(x)}$ (`ms.tex:2383`). -/
noncomputable def nonsmoothPrescribedBNorth (x : ℝ) : ℝ :=
  (-Real.sin (1 / 2) * Real.sinh x + defaultF (x, 1 / 2)) / (Real.cos (1 / 2) * Real.cosh x)

/-- Corner $C^0$ continuity at $(0, -1/2)$ and $(0, 1/2)$: $a_{\mathrm{S}}(0) = -1$ and
$b_{\mathrm{N}}(0) = 1$, matching the Western initial-strip values $a(0, -1/2) = -1$ and
$b(0, 1/2) = 1$. -/
theorem nonsmooth_corner_continuity :
    nonsmoothPrescribedASouth 0 = -1 ∧
      nonsmoothPrescribedBNorth 0 = 1 ∧
      hmaCharSlopeA (partialXY defaultU (0, -1 / 2)) (partialYY defaultU (0, -1 / 2))
        (defaultF (0, -1 / 2)) = -1 ∧
      hmaCharSlopeB (partialXY defaultU (0, 1 / 2)) (partialYY defaultU (0, 1 / 2))
        (defaultF (0, 1 / 2)) = 1 := by
  have hcos_pos : 0 < Real.cos (1 / 2 : ℝ) :=
    cos_pos_of_abs_le_two_thirds (by norm_num) (by norm_num)
  have hf0_pos : defaultF (0, 1 / 2) = Real.cos (1 / 2) :=
    (default_initial_strip ⟨by norm_num, by norm_num⟩).1
  have hf0_neg : defaultF (0, -1 / 2) = Real.cos (-1 / 2) :=
    (default_initial_strip ⟨by norm_num, by norm_num⟩).1
  obtain ⟨_, _, _, hxy1, hyy1⟩ := default_partials_and_slopes.1 0 (-1 / 2)
  obtain ⟨_, _, _, hxy2, hyy2⟩ := default_partials_and_slopes.1 0 (1 / 2)
  have hcos_neg_pos : 0 < Real.cos (-1 / 2 : ℝ) :=
    cos_pos_of_abs_le_two_thirds (by norm_num) (by norm_num)
  refine ⟨by simp [nonsmoothPrescribedASouth], ?_, ?_, ?_⟩
  · rw [nonsmoothPrescribedBNorth, Real.sinh_zero, mul_zero, zero_add, Real.cosh_zero, mul_one,
      hf0_pos, div_self hcos_pos.ne']
  · rw [hmaCharSlopeA_apply, hxy1, hyy1, hf0_neg, Real.sinh_zero, mul_zero, neg_zero, zero_add,
      Real.cosh_zero, mul_one, div_neg, div_self hcos_neg_pos.ne']
  · rw [hmaCharSlopeB_apply, hxy2, hyy2, hf0_pos, Real.sinh_zero, mul_zero, neg_zero, zero_sub,
      Real.cosh_zero, mul_one, div_self (neg_ne_zero.mpr hcos_pos.ne')]

/-- Algebraic initial-strip $a_x$ identity $\frac{-s_x + f_x}{t} - \frac{-s + f}{t^2} t_x =
\frac{-s_x + f_x - a t_x}{t}$ (`ms.tex:2393`). -/
theorem hma_ax_algebraic_identity (s t fval sx fx tx : ℝ) :
    let a := hmaCharSlopeA s t fval
    (-sx + fx) / t - (-s + fval) / t ^ 2 * tx = (-sx + fx - a * tx) / t := by
  intro a
  dsimp only [a]
  simp only [hmaCharSlopeA_apply, sub_div, div_mul_eq_mul_div, div_div, sq]

private lemma hasDerivAt_defaultF_at_zero {y : ℝ} (hy : y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    HasDerivAt (fun x ↦ defaultF (x, y)) 0 0 := by
  have hcos_pos : 0 < Real.cos y :=
    cos_pos_of_abs_le_two_thirds (by linarith [hy.1]) (by linarith [hy.2])
  have hinner : HasDerivAt (fun x ↦ (Real.cos (2 * y) + Real.cosh (2 * x)) / 2) 0 0 := by
    have hm : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
    refine ((((Real.hasDerivAt_cosh (2 * (0 : ℝ))).comp (0 : ℝ) hm).const_add
      (Real.cos (2 * y))).div_const 2).congr_deriv ?_
    simp [Real.sinh_zero]
  have hval_pos : (Real.cos (2 * y) + Real.cosh (2 * (0 : ℝ))) / 2 ≠ 0 := by
    rw [cos_two_add_cosh_two_half 0 y,
      show (Real.cos y * Real.cosh 0) ^ 2 + (Real.sin y * Real.sinh 0) ^ 2 = Real.cos y ^ 2 by
        rw [Real.cosh_zero, Real.sinh_zero]; ring]
    exact (sq_pos_of_pos hcos_pos).ne'
  refine (hinner.sqrt hval_pos).congr_deriv ?_
  simp

private lemma hasDerivAt_nonsmoothASouth_zero :
    HasDerivAt nonsmoothPrescribedASouth (3 / 2) 0 := by
  have hlin : HasDerivAt (fun x : ℝ ↦ -3 * x / 2) (-3 / 2) 0 := by
    refine (((hasDerivAt_id (0 : ℝ)).const_mul (-3)).div_const 2).congr_deriv ?_
    ring
  have hexp : HasDerivAt (fun x : ℝ ↦ -Real.exp (-3 * x / 2)) (3 / 2) 0 := by
    have hc : HasDerivAt (fun x : ℝ ↦ Real.exp (-3 * x / 2)) (-3 / 2) 0 := by
      refine ((Real.hasDerivAt_exp (-3 * (0 : ℝ) / 2)).comp (0 : ℝ) hlin).congr_deriv ?_
      norm_num
    refine hc.neg.congr_deriv ?_
    norm_num
  have hpoly : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) 0 0 := by
    refine ((hasDerivAt_pow 2 (0 : ℝ)).add_const 1).congr_deriv ?_
    norm_num
  refine (hexp.mul hpoly).congr_deriv ?_
  norm_num

private lemma hasDerivAt_nonsmoothBNorth_zero :
    HasDerivAt nonsmoothPrescribedBNorth (-Real.tan (1 / 2)) 0 := by
  have hcos_pos : 0 < Real.cos (1 / 2 : ℝ) :=
    cos_pos_of_abs_le_two_thirds (by norm_num) (by norm_num)
  have hnum : HasDerivAt (fun x ↦ -Real.sin (1 / 2) * Real.sinh x + defaultF (x, 1 / 2))
      (-Real.sin (1 / 2)) 0 := by
    refine (((Real.hasDerivAt_sinh 0).const_mul (-Real.sin (1 / 2))).add
      (hasDerivAt_defaultF_at_zero ⟨by norm_num, by norm_num⟩)).congr_deriv ?_
    simp [Real.cosh_zero]
  have hden : HasDerivAt (fun x ↦ Real.cos (1 / 2) * Real.cosh x) 0 0 := by
    refine ((Real.hasDerivAt_cosh 0).const_mul (Real.cos (1 / 2))).congr_deriv ?_
    simp [Real.sinh_zero]
  have hden_ne : Real.cos (1 / 2) * Real.cosh 0 ≠ 0 := by
    rw [Real.cosh_zero, mul_one]; exact hcos_pos.ne'
  refine (hnum.div hden hden_ne).congr_deriv ?_
  rw [Real.cosh_zero, mul_one, mul_zero, sub_zero, sq, mul_div_mul_right _ _ hcos_pos.ne',
    neg_div, Real.tan_eq_sin_div_cos]

/-- **Disproof of the literal Eq. (53a) RHS (`ms.tex:2388`) and the `-0.878` derivative value
(`ms.tex:2396`)**:
1. Along the Western initial strip $x = 0$, $b^{\mathrm{default}}(0, y) \equiv 1$ on $[-1/2, 1/2]$,
   so its $y$-derivative at $y = -1/2$ vanishes ($0$), whereas
   $\left.\frac{d}{dx} b_{\mathrm{N}}(x)\right|_{x=0} = -\tan(1 / 2) < 0$.
2. For $a_{\mathrm{S}}(x) = -e^{-3x/2}(x^2 + 1)$, $a_{\mathrm{S}}'(0) = 3 / 2 = 1.5 > 0$, so
   $a_{\mathrm{S}}'(0) \neq -878 / 1000$. -/
theorem counterexample_nonsmooth_eq53_and_deriv :
    let bWest : ℝ → ℝ := fun y ↦
      hmaCharSlopeB (partialXY defaultU (0, y)) (partialYY defaultU (0, y)) (defaultF (0, y))
    deriv nonsmoothPrescribedBNorth 0 = -Real.tan (1 / 2) ∧
      deriv bWest (-1 / 2) = 0 ∧
      deriv nonsmoothPrescribedBNorth 0 ≠ deriv bWest (-1 / 2) ∧
      deriv nonsmoothPrescribedASouth 0 = 3 / 2 ∧
      deriv nonsmoothPrescribedASouth 0 ≠ -878 / 1000 := by
  intro bWest
  have hbn : deriv nonsmoothPrescribedBNorth 0 = -Real.tan (1 / 2) :=
    hasDerivAt_nonsmoothBNorth_zero.deriv
  have has : deriv nonsmoothPrescribedASouth 0 = 3 / 2 :=
    hasDerivAt_nonsmoothASouth_zero.deriv
  have hbW_ev : bWest =ᶠ[nhds (-1 / 2 : ℝ)] fun _ ↦ (1 : ℝ) := by
    have hmem : Set.Ioo (-2 / 3 : ℝ) (2 / 3) ∈ nhds (-1 / 2 : ℝ) :=
      isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩
    filter_upwards [hmem] with y hy
    dsimp only [bWest]
    obtain ⟨_, _, _, hxy, hyy⟩ := default_partials_and_slopes.1 0 y
    have hcos_pos : 0 < Real.cos y := cos_pos_of_abs_le_two_thirds hy.1.le hy.2.le
    have hf0 : defaultF (0, y) = Real.cos y := by
      rw [defaultF_apply, cos_two_add_cosh_two_half 0 y,
        show (Real.cos y * Real.cosh 0) ^ 2 + (Real.sin y * Real.sinh 0) ^ 2 = Real.cos y ^ 2 by
          rw [Real.cosh_zero, Real.sinh_zero]; ring,
        Real.sqrt_sq hcos_pos.le]
    rw [hmaCharSlopeB_apply, hxy, hyy, hf0, Real.sinh_zero, mul_zero, neg_zero, zero_sub,
      Real.cosh_zero, mul_one, div_self (neg_ne_zero.mpr hcos_pos.ne')]
  have hbW_deriv : deriv bWest (-1 / 2) = 0 := by
    rw [hbW_ev.deriv_eq, deriv_const]
  have hsin_pos : 0 < Real.sin (1 / 2 : ℝ) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hcos_pos : 0 < Real.cos (1 / 2 : ℝ) :=
    cos_pos_of_abs_le_two_thirds (by norm_num) (by norm_num)
  have htan_pos : 0 < Real.tan (1 / 2 : ℝ) := by
    rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin_pos hcos_pos
  refine ⟨hbn, hbW_deriv, ?_, has, ?_⟩
  · rw [hbn, hbW_deriv]; linarith
  · rw [has]; norm_num

/-- **Sharp repaired $C^1$ corner matching at $(0, 1/2)$ and $C^1$ corner jump discontinuity at
$(0, -1/2)$**:
1. At the upper-left corner $(0, 1/2)$, $b_{\mathrm{N}}'(0) = -\tan(1/2)$ matches the interior
   $x$-derivative $b_x^{\mathrm{default}}(0, 1/2) = -\tan(1/2)$.
2. At the lower-left corner $(0, -1/2)$, the smooth initial strip induces interior $x$-derivative
   $a_x^{\mathrm{default}}(0, -1/2) = \tan(1/2) < 1$, whereas $a_{\mathrm{S}}'(0) = 3/2 > 1$, so
   $a_{\mathrm{S}}'(0) \neq a_x^{\mathrm{default}}(0, -1/2)$. -/
theorem nonsmooth_corner_c1_matching_and_jump_repaired :
    let aDefSouth : ℝ → ℝ := fun x ↦
      hmaCharSlopeA (partialXY defaultU (x, -1 / 2)) (partialYY defaultU (x, -1 / 2))
        (defaultF (x, -1 / 2))
    let bDefNorth : ℝ → ℝ := fun x ↦
      hmaCharSlopeB (partialXY defaultU (x, 1 / 2)) (partialYY defaultU (x, 1 / 2))
        (defaultF (x, 1 / 2))
    deriv bDefNorth 0 = -Real.tan (1 / 2) ∧
      deriv nonsmoothPrescribedBNorth 0 = deriv bDefNorth 0 ∧
      deriv aDefSouth 0 = Real.tan (1 / 2) ∧
      deriv nonsmoothPrescribedASouth 0 = 3 / 2 ∧
      deriv nonsmoothPrescribedASouth 0 ≠ deriv aDefSouth 0 := by
  intro aDefSouth bDefNorth
  have hb_eq : bDefNorth = nonsmoothPrescribedBNorth := by
    ext x
    dsimp only [bDefNorth, nonsmoothPrescribedBNorth]
    obtain ⟨_, _, _, hxy, hyy⟩ := default_partials_and_slopes.1 x (1 / 2)
    have hcos_pos : 0 < Real.cos (1 / 2 : ℝ) :=
      cos_pos_of_abs_le_two_thirds (by norm_num) (by norm_num)
    have hden_pos : 0 < Real.cos (1 / 2) * Real.cosh x := mul_pos hcos_pos (Real.cosh_pos x)
    have hden_neg_ne : -Real.cos (1 / 2) * Real.cosh x ≠ 0 := by nlinarith
    rw [hmaCharSlopeB_apply, hxy, hyy, div_eq_div_iff hden_neg_ne hden_pos.ne']
    ring
  have ha_ev : aDefSouth = fun x ↦
      -(Real.sin (-1 / 2) * Real.sinh x + defaultF (x, -1 / 2)) /
        (Real.cos (-1 / 2) * Real.cosh x) := by
    ext x
    dsimp only [aDefSouth]
    obtain ⟨_, _, _, hxy, hyy⟩ := default_partials_and_slopes.1 x (-1 / 2)
    have hcos_pos : 0 < Real.cos (-1 / 2 : ℝ) :=
      cos_pos_of_abs_le_two_thirds (by norm_num) (by norm_num)
    have hden_pos : 0 < Real.cos (-1 / 2) * Real.cosh x := mul_pos hcos_pos (Real.cosh_pos x)
    have hden_neg_ne : -Real.cos (-1 / 2) * Real.cosh x ≠ 0 := by nlinarith
    rw [hmaCharSlopeA_apply, hxy, hyy, div_eq_div_iff hden_neg_ne hden_pos.ne']
    ring
  have ha_deriv : deriv aDefSouth 0 = Real.tan (1 / 2) := by
    rw [ha_ev]
    have hnhalf : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by norm_num
    have hcos_pos : 0 < Real.cos (-1 / 2 : ℝ) :=
      cos_pos_of_abs_le_two_thirds (by norm_num) (by norm_num)
    have hnum : HasDerivAt (fun x ↦ -(Real.sin (-1 / 2) * Real.sinh x + defaultF (x, -1 / 2)))
        (Real.sin (1 / 2)) 0 := by
      refine ((((Real.hasDerivAt_sinh 0).const_mul (Real.sin (-1 / 2))).add
        (hasDerivAt_defaultF_at_zero ⟨by norm_num, by norm_num⟩)).neg).congr_deriv ?_
      rw [Real.cosh_zero, mul_one, add_zero, hnhalf, Real.sin_neg, neg_neg]
    have hden : HasDerivAt (fun x ↦ Real.cos (-1 / 2) * Real.cosh x) 0 0 := by
      refine ((Real.hasDerivAt_cosh 0).const_mul (Real.cos (-1 / 2))).congr_deriv ?_
      simp [Real.sinh_zero]
    have hden_ne : Real.cos (-1 / 2) * Real.cosh 0 ≠ 0 := by
      rw [Real.cosh_zero, mul_one]; exact hcos_pos.ne'
    have hquo : HasDerivAt
        (fun x ↦ -(Real.sin (-1 / 2) * Real.sinh x + defaultF (x, -1 / 2)) /
          (Real.cos (-1 / 2) * Real.cosh x))
        (Real.tan (1 / 2)) 0 := by
      refine (hnum.div hden hden_ne).congr_deriv ?_
      have hcp : Real.cos (1 / 2 : ℝ) ≠ 0 :=
        (cos_pos_of_abs_le_two_thirds (by norm_num) (by norm_num)).ne'
      rw [Real.cosh_zero, mul_one, mul_zero, sub_zero, hnhalf, Real.cos_neg, sq,
        mul_div_mul_right _ _ hcp, Real.tan_eq_sin_div_cos]
    exact hquo.deriv
  have htan_lt_one : Real.tan (1 / 2 : ℝ) < 1 := by
    have hsin_le : Real.sin (1 / 2 : ℝ) ≤ 1 / 2 := Real.sin_le (by norm_num)
    have hpi := Real.pi_gt_three
    have hcos_gt : 1 / 2 < Real.cos (1 / 2 : ℝ) := by
      calc
        (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
        _ < Real.cos (1 / 2) :=
          Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) (by linarith)
    have hcos_pos : 0 < Real.cos (1 / 2 : ℝ) := by linarith
    rw [Real.tan_eq_sin_div_cos, div_lt_one hcos_pos]
    linarith
  have hbn := hasDerivAt_nonsmoothBNorth_zero.deriv
  have has := hasDerivAt_nonsmoothASouth_zero.deriv
  refine ⟨by rw [hb_eq, hbn], by rw [hb_eq], ha_deriv, has, ?_⟩
  rw [has, ha_deriv]
  linarith

end Papers.arxiv_2104_11659

end
