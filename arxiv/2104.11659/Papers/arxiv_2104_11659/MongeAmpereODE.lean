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

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2104_11659.Characteristics

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Hyperbolic Monge–Ampère ODE Reduction, Boundary Conditions, and Holomorphic Generator

Specializes the general characteristic framework to the standard hyperbolic Monge–Ampère equation
$u_{xx} u_{yy} - u_{xy}^2 + f(x, y)^2 = 0$, proves the coupled $6 + 6$ characteristic ODE systems,
classifies entering, leaving, and boundary characteristics on rectangular domains along with the
algebraic boundary-condition reconstructions (Cases 1, 2, and 3), and formalizes the complex
analytic solution-pair generator $u(x, y) = \mathrm{Re}(w(x + i y))$, $f(x, y) = \|w''(x + i y)\|$
and its sign and imaginary-part variants.

## Main declarations

- `Papers.arxiv_2104_11659.hmaCharSlopeA`, `Papers.arxiv_2104_11659.hmaCharSlopeB`,
  `Papers.arxiv_2104_11659.hmaRhsAlpha`, `Papers.arxiv_2104_11659.hmaRhsBeta`,
  `Papers.arxiv_2104_11659.hma_reduced_alpha_ode`,
  `Papers.arxiv_2104_11659.hma_reduced_beta_ode`: characteristic slopes $a = (-s + f) / t$ and
  $b = (-s - f) / t$, algebraic equivalence relations, $\theta^\alpha$-cancellation in $b_\alpha$,
  and verification of the reduced $6 + 6$ characteristic ODE systems on $C^3$ integral surfaces.
- `Papers.arxiv_2104_11659.RectDomain`, `Papers.arxiv_2104_11659.BoundaryCharClass`,
  `Papers.arxiv_2104_11659.classifyBoundaryChar`,
  `Papers.arxiv_2104_11659.westernInitialStripExt`,
  `Papers.arxiv_2104_11659.westernInitialStrip_solves_hma`,
  `Papers.arxiv_2104_11659.case1_invert_a_from_b`,
  `Papers.arxiv_2104_11659.southernStripExt`,
  `Papers.arxiv_2104_11659.southernStrip_solves_hma`,
  `Papers.arxiv_2104_11659.eastern_boundary_both_leaving`: boundary outward normals, entering vs
  leaving characteristic classification, Western and Southern free-strip extensions, Case-1 single
  boundary inversions, and Case-3 Eastern outflow.
- `Papers.arxiv_2104_11659.holomorphic_re_partials`,
  `Papers.arxiv_2104_11659.holomorphic_re_solves_hma`,
  `Papers.arxiv_2104_11659.holomorphic_variants_solve_hma`: complex-analytic generation of exact
  hyperbolic Monge–Ampère solution pairs $(u, f)$ via $\pm \mathrm{Re}(w(x + i y))$ and
  $\pm \mathrm{Im}(w(x + i y))$.

## Source correspondence

`ms.tex` (`arXiv:2104.11659v1`):
- Section 3 (`ms.tex:883–1053`), `\label{eqn:odeSystem_vwg}`: `hma_pde_partials`,
  `hma_discriminant_eq`, `hmaCharSlopeA`, `hmaCharSlopeB`, `hmaCharSlope_rationalized`,
  `hma_vieta_relations`, `hma_rst_of_ab`, `hma_a_alpha_evolution`, `hma_b_alpha_evolution`,
  `hma_full_scaled_ode_relations`, `hmaRhsAlpha`, `hmaRhsBeta`, `hma_reduced_alpha_ode`,
  `hma_reduced_beta_ode`.
- Section 3.1 (`ms.tex:1054–1290`), `\label{eqn:aAsFunctionsOfb}`: `RectDomain`,
  `normalWest`, `normalEast`, `normalSouth`, `normalNorth`, `BoundaryCharClass`,
  `classifyBoundaryChar`, `westernInitialStripExt`, `westernInitialStrip_solves_hma`,
  `western_boundary_both_entering`, `case1_invert_a_from_b`, `case1_invert_b_from_a`,
  `southernStripExt`, `southernStrip_solves_hma`, `eastern_boundary_both_leaving`.
- Appendix B (`ms.tex:3325–3342`), `\label{app:generateSolutionPair}`: `complexEmbed`,
  `holomorphic_re_partials`, `holomorphic_re_solves_hma`, `holomorphic_converse_re_solves_hma`,
  `holomorphic_variants_solve_hma`.

## Formalization Notes

None in this module.
-/

public section

open scoped ContDiff

namespace Papers.arxiv_2104_11659

/-! ### 1. Standard Hyperbolic Monge–Ampère Characteristic Algebra and Coupled ODEs -/

/-- Principal PDE partial derivatives $F_r = t$, $F_s = -2 s$, $F_t = r$, and auxiliary terms
$F^x = 2 f f_x$, $F^y = 2 f f_y$ for `hyperbolicMAOp f`. -/
theorem hma_pde_partials {f : ℝ × ℝ → ℝ} {j : Jet2State}
    (hf : DifferentiableAt ℝ f (j.x, j.y)) :
    pdeFr (hyperbolicMAOp f) j = j.t ∧
      pdeFs (hyperbolicMAOp f) j = -2 * j.s ∧
      pdeFt (hyperbolicMAOp f) j = j.r ∧
      pdeAuxX (hyperbolicMAOp f) j = 2 * f (j.x, j.y) * partialX f (j.x, j.y) ∧
      pdeAuxY (hyperbolicMAOp f) j = 2 * f (j.x, j.y) * partialY f (j.x, j.y) := by
  have hFr : HasDerivAt (fun v ↦ v * j.t - j.s ^ 2 + f (j.x, j.y) ^ 2) j.t j.r := by
    simpa using (((hasDerivAt_id j.r).mul_const j.t).sub_const (j.s ^ 2)).add_const
      (f (j.x, j.y) ^ 2)
  have hFs : HasDerivAt (fun v ↦ j.r * j.t - v ^ 2 + f (j.x, j.y) ^ 2) (-2 * j.s) j.s := by
    have h1 := ((hasDerivAt_pow 2 j.s).const_sub (j.r * j.t)).add_const (f (j.x, j.y) ^ 2)
    convert h1 using 1; ring
  have hFt : HasDerivAt (fun v ↦ j.r * v - j.s ^ 2 + f (j.x, j.y) ^ 2) j.r j.t := by
    simpa using (((hasDerivAt_id j.t).const_mul j.r).sub_const (j.s ^ 2)).add_const
      (f (j.x, j.y) ^ 2)
  have hFu : pdeFu (hyperbolicMAOp f) j = 0 := by
    simp [pdeFu_apply, hyperbolicMAOp_apply]
  have hFp : pdeFp (hyperbolicMAOp f) j = 0 := by
    simp [pdeFp_apply, hyperbolicMAOp_apply]
  have hFq : pdeFq (hyperbolicMAOp f) j = 0 := by
    simp [pdeFq_apply, hyperbolicMAOp_apply]
  have hfx : HasDerivAt (fun v ↦ f (v, j.y)) (partialX f (j.x, j.y)) j.x := by
    rw [partialX_eq_fderiv hf]
    exact hasDerivAt_sectionX hf.hasFDerivAt
  have hfy : HasDerivAt (fun v ↦ f (j.x, v)) (partialY f (j.x, j.y)) j.y := by
    rw [partialY_eq_fderiv hf]
    exact hasDerivAt_sectionY hf.hasFDerivAt
  have hFx : HasDerivAt (fun v ↦ j.r * j.t - j.s ^ 2 + f (v, j.y) ^ 2)
      (2 * f (j.x, j.y) * partialX f (j.x, j.y)) j.x := by
    have h1 := (hfx.pow 2).const_add (j.r * j.t - j.s ^ 2)
    convert h1 using 1; ring
  have hFy : HasDerivAt (fun v ↦ j.r * j.t - j.s ^ 2 + f (j.x, v) ^ 2)
      (2 * f (j.x, j.y) * partialY f (j.x, j.y)) j.y := by
    have h1 := (hfy.pow 2).const_add (j.r * j.t - j.s ^ 2)
    convert h1 using 1; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [pdeFr_apply, hyperbolicMAOp_apply]
    exact hFr.deriv
  · simp only [pdeFs_apply, hyperbolicMAOp_apply]
    exact hFs.deriv
  · simp only [pdeFt_apply, hyperbolicMAOp_apply]
    exact hFt.deriv
  · rw [pdeAuxX_apply, hFu, hFp, hFq]
    simp only [pdeFx_apply, hyperbolicMAOp_apply]
    rw [hFx.deriv]; ring
  · rw [pdeAuxY_apply, hFu, hFp, hFq]
    simp only [pdeFy_apply, hyperbolicMAOp_apply]
    rw [hFy.deriv]; ring

/-- On any solution of $r t - s^2 + f^2 = 0$ with $f \neq 0$, the discriminant equals
$\Delta = 4 s^2 - 4 r t = 4 f^2 > 0$, proving global hyperbolicity. -/
theorem hma_discriminant_eq {r s t fval : ℝ} (hma : r * t - s ^ 2 + fval ^ 2 = 0)
    (hf : fval ≠ 0) :
    pdeDiscriminant t (-2 * s) r = 4 * fval ^ 2 ∧
      IsHyperbolicDiscriminant t (-2 * s) r := by
  have heq : pdeDiscriminant t (-2 * s) r = 4 * fval ^ 2 := by
    rw [pdeDiscriminant_apply]; linarith
  exact ⟨heq, by rw [isHyperbolicDiscriminant_iff, heq]; positivity⟩

/-- Characteristic slope $a = (-s + f) / t$ of the hyperbolic Monge–Ampère equation. -/
noncomputable def hmaCharSlopeA (s t fval : ℝ) : ℝ :=
  (-s + fval) / t

/-- Characteristic slope $b = (-s - f) / t$ of the hyperbolic Monge–Ampère equation. -/
noncomputable def hmaCharSlopeB (s t fval : ℝ) : ℝ :=
  (-s - fval) / t

@[simp, grind =]
lemma hmaCharSlopeA_apply (s t fval : ℝ) : hmaCharSlopeA s t fval = (-s + fval) / t := by rfl

@[simp, grind =]
lemma hmaCharSlopeB_apply (s t fval : ℝ) : hmaCharSlopeB s t fval = (-s - fval) / t := by rfl

/-- Agreement of `hmaCharSlopeA` and `hmaCharSlopeB` with `charRootA` and `charRootB` when $f > 0$,
and with the rationalized expressions $r / (-s - f)$ and $r / (-s + f)$ whenever $t \neq 0$ and
$s \neq \pm f$. -/
theorem hmaCharSlope_rationalized {r s t fval : ℝ}
    (hma : r * t - s ^ 2 + fval ^ 2 = 0) (ht : t ≠ 0) :
    (0 < fval → charRootA t (-2 * s) r = hmaCharSlopeA s t fval ∧
        charRootB t (-2 * s) r = hmaCharSlopeB s t fval) ∧
      (-s - fval ≠ 0 → hmaCharSlopeA s t fval = r / (-s - fval)) ∧
      (-s + fval ≠ 0 → hmaCharSlopeB s t fval = r / (-s + fval)) := by
  have hdisc : pdeDiscriminant t (-2 * s) r = (2 * fval) ^ 2 := by
    rw [pdeDiscriminant_apply]; linarith
  refine ⟨fun hfpos ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hsqrt : Real.sqrt (pdeDiscriminant t (-2 * s) r) = 2 * fval := by
      rw [hdisc, Real.sqrt_sq (by linarith)]
    rw [charRootA_apply, charRootB_apply, hmaCharSlopeA_apply, hmaCharSlopeB_apply, hsqrt]
    constructor <;> field_simp [ht]
  · rw [hmaCharSlopeA_apply, div_eq_div_iff ht h1]
    linarith
  · rw [hmaCharSlopeB_apply, div_eq_div_iff ht h2]
    linarith

/-- Equivalence relations $a + b = -2 s / t$, $a - b = 2 f / t$, and $a b = (s^2 - f^2) / t^2 =
r / t$. -/
theorem hma_vieta_relations {r s t fval : ℝ}
    (hma : r * t - s ^ 2 + fval ^ 2 = 0) (ht : t ≠ 0) :
    let a := hmaCharSlopeA s t fval
    let b := hmaCharSlopeB s t fval
    a + b = -2 * s / t ∧ a - b = 2 * fval / t ∧
      a * b = (s ^ 2 - fval ^ 2) / t ^ 2 ∧ (s ^ 2 - fval ^ 2) / t ^ 2 = r / t := by
  intro a b
  dsimp only [a, b, hmaCharSlopeA, hmaCharSlopeB]
  refine ⟨by field_simp [ht]; ring, by field_simp [ht]; ring,
    by field_simp [ht]; ring, by field_simp [ht]; linarith⟩

/-- Reconstruction of $(r, s, t)$ from $(a, b, f)$:
$r = \frac{2 a b}{a - b} f$, $s = -\frac{a + b}{a - b} f$, and $t = \frac{2 f}{a - b}$. -/
theorem hma_rst_of_ab {r s t fval : ℝ}
    (hma : r * t - s ^ 2 + fval ^ 2 = 0) (ht : t ≠ 0) (hf : fval ≠ 0) :
    let a := hmaCharSlopeA s t fval
    let b := hmaCharSlopeB s t fval
    a ≠ b ∧
      r = 2 * a * b / (a - b) * fval ∧
      s = -(a + b) / (a - b) * fval ∧
      t = 2 * fval / (a - b) := by
  intro a b
  obtain ⟨hsum, hdiff, _, _⟩ := hma_vieta_relations hma ht
  have hab_prod : a * b = r / t := by
    dsimp only [a, b, hmaCharSlopeA, hmaCharSlopeB]
    field_simp [ht]; linarith
  have hne : a ≠ b := by
    intro heq
    have h0 : a - b = 0 := sub_eq_zero.mpr heq
    rw [h0] at hdiff
    exact div_ne_zero (mul_ne_zero two_ne_zero hf) ht hdiff.symm
  refine ⟨hne, ?_, ?_, ?_⟩
  · rw [mul_assoc 2 a b, hab_prod, hdiff]; field_simp [ht, hf]
  · rw [hsum, hdiff]; field_simp [ht, hf]
  · rw [hdiff]; field_simp [ht, hf]

/-- Evolution identity for $a_\alpha$ along the $\alpha$-characteristic, retaining $\theta^\alpha$:
$a_\alpha = \frac{1}{t}(1 - \frac{a}{b})\theta^\alpha + \frac{1}{\kappa^\alpha}(f_x + \frac{a^2}{b}
f_y)$. -/
theorem hma_a_alpha_evolution {s t fval fx fy κ θ b : ℝ}
    (ht : t ≠ 0) (hb : b ≠ 0) (hκ : κ ≠ 0) (hb_def : b = hmaCharSlopeB s t fval) :
    let a := hmaCharSlopeA s t fval
    let sα := -θ
    let fα := (fx + a * fy) * (t / κ)
    let tα := (1 / b) * (θ - (1 / κ) * (2 * fval * fy))
    (-sα + fα) / t - a / t * tα =
      (1 / t) * (1 - a / b) * θ + (1 / κ) * (fx + a ^ 2 / b * fy) := by
  intro a sα fα tα
  have hab : a - b = 2 * fval / t := by
    rw [hb_def]
    dsimp only [a, hmaCharSlopeA, hmaCharSlopeB]
    field_simp [ht]; ring
  dsimp only [sα, fα, tα]
  have h2f : 2 * fval = (a - b) * t := by rw [hab]; field_simp [ht]
  rw [h2f]
  field_simp [ht, hb, hκ]
  ring

/-- Cancellation of $\theta^\alpha$ in the $b_\alpha$ evolution along the $\alpha$-characteristic:
$b_\alpha = -\frac{1}{\kappa^\alpha}(f_x + b f_y)$. -/
theorem hma_b_alpha_evolution {s t fval fx fy κ θ : ℝ}
    (ht : t ≠ 0) (hκ : κ ≠ 0) (hb : hmaCharSlopeB s t fval ≠ 0) :
    let a := hmaCharSlopeA s t fval
    let b := hmaCharSlopeB s t fval
    let sα := -θ
    let fα := (fx + a * fy) * (t / κ)
    let tα := (1 / b) * (θ - (1 / κ) * (2 * fval * fy))
    (-sα - fα) / t - b / t * tα = -(1 / κ) * (fx + b * fy) := by
  intro a b sα fα tα
  have hb' : b ≠ 0 := hb
  have hab : a - b = 2 * fval / t := by
    dsimp only [a, b, hmaCharSlopeA, hmaCharSlopeB]
    field_simp [ht]; ring
  have h2f : 2 * fval = (a - b) * t := by rw [hab]; field_simp [ht]
  dsimp only [sα, fα, tα]
  rw [h2f]
  field_simp [ht, hb', hκ]
  ring

/-- Algebraic identities reducing the $10$-equation $\kappa = t$ characteristic system:
$r + a s = -a f$, $s + a t = f$, $r + b s = b f$, $s + b t = -f$, and $2 f / t = a - b$. -/
theorem hma_full_scaled_ode_relations {r s t fval : ℝ}
    (hma : r * t - s ^ 2 + fval ^ 2 = 0) (ht : t ≠ 0) :
    let a := hmaCharSlopeA s t fval
    let b := hmaCharSlopeB s t fval
    r + a * s = -a * fval ∧
      s + a * t = fval ∧
      r + b * s = b * fval ∧
      s + b * t = -fval ∧
      2 * fval / t = a - b := by
  intro a b
  dsimp only [a, b, hmaCharSlopeA, hmaCharSlopeB]
  refine ⟨by field_simp [ht]; linarith, by field_simp [ht]; ring,
    by field_simp [ht]; linarith, by field_simp [ht]; ring,
    by field_simp [ht]; ring⟩

/-- State vector $\mathbf{v}^\alpha = (x, y, u, p, q, b) \in \mathbb{R}^6$ carried by an
$\alpha$-characteristic (and symmetrically $\mathbf{v}^\beta = (x, y, u, p, q, a)$ on a
$\beta$-characteristic). -/
abbrev CharState := Fin 6 → ℝ

/-- Right-hand side $\mathbf{g}^\alpha(\mathbf{v}^\alpha, a)$ of the reduced $\alpha$-characteristic
ODE system `(1, a, p + a q, -a f, f, ((b - a) / (2 f)) * (f_x + b f_y))`. -/
noncomputable def hmaRhsAlpha (f : ℝ × ℝ → ℝ) (v : CharState) (a : ℝ) : CharState :=
  let z := (v 0, v 1)
  let p := v 3
  let q := v 4
  let b := v 5
  let fv := f z
  ![1, a, p + a * q, -a * fv, fv, (b - a) / (2 * fv) * (partialX f z + b * partialY f z)]

@[simp, grind =]
lemma hmaRhsAlpha_apply (f : ℝ × ℝ → ℝ) (v : CharState) (a : ℝ) :
    hmaRhsAlpha f v a =
      ![1, a, v 3 + a * v 4, -a * f (v 0, v 1), f (v 0, v 1),
        (v 5 - a) / (2 * f (v 0, v 1)) *
          (partialX f (v 0, v 1) + v 5 * partialY f (v 0, v 1))] := by rfl

/-- Right-hand side $\mathbf{g}^\beta(\mathbf{v}^\beta, b)$ of the reduced $\beta$-characteristic
ODE system `(1, b, p + b q, b f, -f, ((a - b) / (2 f)) * (f_x + a f_y))`. -/
noncomputable def hmaRhsBeta (f : ℝ × ℝ → ℝ) (v : CharState) (b : ℝ) : CharState :=
  let z := (v 0, v 1)
  let p := v 3
  let q := v 4
  let a := v 5
  let fv := f z
  ![1, b, p + b * q, b * fv, -fv, (a - b) / (2 * fv) * (partialX f z + a * partialY f z)]

@[simp, grind =]
lemma hmaRhsBeta_apply (f : ℝ × ℝ → ℝ) (v : CharState) (b : ℝ) :
    hmaRhsBeta f v b =
      ![1, b, v 3 + b * v 4, b * f (v 0, v 1), -f (v 0, v 1),
        (v 5 - b) / (2 * f (v 0, v 1)) *
          (partialX f (v 0, v 1) + v 5 * partialY f (v 0, v 1))] := by rfl

/-- **Exact verification of the reduced $\alpha$-characteristic ODE system** on any $C^3$ solution
$u$ of the standard hyperbolic Monge–Ampère equation $u_{xx} u_{yy} - u_{xy}^2 + f^2 = 0$ along an
$x$-parameterized $\alpha$-characteristic $y'(\alpha) = a(\alpha, y(\alpha))$. -/
theorem hma_reduced_alpha_ode {u f : ℝ × ℝ → ℝ} {y : ℝ → ℝ} {α : ℝ}
    (hu : ContDiffAt ℝ 3 u (α, y α))
    (hf : ContDiffAt ℝ 1 f (α, y α))
    (hy : HasDerivAt y
      (hmaCharSlopeA (partialXY u (α, y α)) (partialYY u (α, y α)) (f (α, y α))) α)
    (hma_near : ∀ᶠ z in nhds (α, y α), mongeAmpereDet u z + f z ^ 2 = 0)
    (ht : partialYY u (α, y α) ≠ 0)
    (hf_ne : f (α, y α) ≠ 0) :
    let z := (α, y α)
    let a := hmaCharSlopeA (partialXY u z) (partialYY u z) (f z)
    let v : ℝ → CharState := fun x ↦
      ![x, y x, u (x, y x), partialX u (x, y x), partialY u (x, y x),
        hmaCharSlopeB (partialXY u (x, y x)) (partialYY u (x, y x)) (f (x, y x))]
    ∀ k : Fin 6, deriv (fun x ↦ v x k) α = hmaRhsAlpha f (v α) a k := by
  intro z a v k
  have hma_z : partialXX u z * partialYY u z - partialXY u z ^ 2 + f z ^ 2 = 0 := by
    have h0 := hma_near.self_of_nhds
    rwa [mongeAmpereDet_apply] at h0
  have hx_deriv : HasDerivAt (fun x : ℝ ↦ x) 1 α := hasDerivAt_id α
  have hu1 : DifferentiableAt ℝ u z := (hu.of_le (by decide)).differentiableAt one_ne_zero
  have hp1 : DifferentiableAt ℝ (partialX u) z :=
    (contDiffAt_partialX (n := 2) hu).differentiableAt two_ne_zero
  have hq1 : DifferentiableAt ℝ (partialY u) z :=
    (contDiffAt_partialY (n := 2) hu).differentiableAt two_ne_zero
  have hf1 : DifferentiableAt ℝ f z := hf.differentiableAt one_ne_zero
  have hs1 : DifferentiableAt ℝ (partialXY u) z := by
    rw [partialXY_def]
    exact (contDiffAt_partialY (n := 1) (contDiffAt_partialX (n := 2) hu)).differentiableAt
      one_ne_zero
  have ht1 : DifferentiableAt ℝ (partialYY u) z := by
    rw [partialYY_def]
    exact (contDiffAt_partialY (n := 1) (contDiffAt_partialY (n := 2) hu)).differentiableAt
      one_ne_zero
  have hr_diff : DifferentiableAt ℝ (partialXX u) z := by
    rw [partialXX_def]
    exact (contDiffAt_partialX (n := 1) (contDiffAt_partialX (n := 2) hu)).differentiableAt
      one_ne_zero
  have hdet_y : HasDerivAt (fun s ↦ mongeAmpereDet u (α, s) + f (α, s) ^ 2)
      (partialY (partialXX u) z * partialYY u z + partialXX u z * partialY (partialYY u) z -
        2 * partialXY u z * partialY (partialXY u) z + 2 * f z * partialY f z) (y α) := by
    have hry : HasDerivAt (fun s ↦ partialXX u (α, s)) (partialY (partialXX u) z) (y α) := by
      rw [partialY_eq_fderiv hr_diff]; exact hasDerivAt_sectionY hr_diff.hasFDerivAt
    have hsy : HasDerivAt (fun s ↦ partialXY u (α, s)) (partialY (partialXY u) z) (y α) := by
      rw [partialY_eq_fderiv hs1]; exact hasDerivAt_sectionY hs1.hasFDerivAt
    have hty : HasDerivAt (fun s ↦ partialYY u (α, s)) (partialY (partialYY u) z) (y α) := by
      rw [partialY_eq_fderiv ht1]; exact hasDerivAt_sectionY ht1.hasFDerivAt
    have hfy : HasDerivAt (fun s ↦ f (α, s)) (partialY f z) (y α) := by
      rw [partialY_eq_fderiv hf1]; exact hasDerivAt_sectionY hf1.hasFDerivAt
    have hcomb := ((hry.mul hty).sub (hsy.pow 2)).add (hfy.pow 2)
    have hfun_eq : (fun s ↦ mongeAmpereDet u (α, s) + f (α, s) ^ 2) =
        (((fun s ↦ partialXX u (α, s)) * fun s ↦ partialYY u (α, s)) -
          (fun s ↦ partialXY u (α, s)) ^ 2 + (fun s ↦ f (α, s)) ^ 2) := by
      ext s; rw [mongeAmpereDet_apply]; rfl
    rw [hfun_eq]
    convert hcomb using 1
    dsimp only [z]
    norm_num
  have hdet_y_zero :
      partialY (partialXX u) z * partialYY u z + partialXX u z * partialY (partialYY u) z -
        2 * partialXY u z * partialY (partialXY u) z + 2 * f z * partialY f z = 0 := by
    have hev : (fun s ↦ mongeAmpereDet u (α, s) + f (α, s) ^ 2) =ᶠ[nhds (y α)] fun _ ↦ 0 :=
      (continuousAt_const.prodMk continuousAt_id).eventually hma_near
    have hd0 : HasDerivAt (fun s ↦ mongeAmpereDet u (α, s) + f (α, s) ^ 2) 0 (y α) :=
      (hasDerivAt_const (y α) (0 : ℝ)).congr_of_eventuallyEq hev
    exact hdet_y.unique hd0
  have hry_eq : partialY (partialXX u) z = partialX (partialXY u) z :=
    partialY_partialXX_eq_partialX_partialXY hu
  have hsy_eq : partialY (partialXY u) z = partialX (partialYY u) z :=
    partialY_partialXY_eq_partialX_partialYY hu
  fin_cases k
  · simp [v, hmaRhsAlpha]
  · simpa [v, hmaRhsAlpha, a, z] using hy.deriv
  · have hd := hasDerivAt_comp_curve hu1 hx_deriv hy
    simp only [Fin.reduceFinMk, v, Matrix.cons_val, hmaRhsAlpha]
    rw [hd.deriv]
    dsimp only [z, a]
    ring
  · have hd := hasDerivAt_comp_curve hp1 hx_deriv hy
    simp only [Fin.reduceFinMk, v, Matrix.cons_val, hmaRhsAlpha]
    rw [hd.deriv, ← partialXX_apply, ← partialXY_apply]
    dsimp only [a, z, hmaCharSlopeA] at hma_z ht ⊢
    field_simp [ht]
    linarith
  · have hd := hasDerivAt_comp_curve hq1 hx_deriv hy
    have hu2 : ContDiffAt ℝ 2 u z := hu.of_le (by decide)
    simp only [Fin.reduceFinMk, v, Matrix.cons_val, hmaRhsAlpha]
    rw [hd.deriv, ← partialYX_apply, ← partialYY_apply, ← partialXY_eq_partialYX hu2]
    dsimp only [a, z, hmaCharSlopeA]
    field_simp [ht]
    ring
  · have hds := hasDerivAt_comp_curve hs1 hx_deriv hy
    have hdt := hasDerivAt_comp_curve ht1 hx_deriv hy
    have hdf := hasDerivAt_comp_curve hf1 hx_deriv hy
    have hquot : HasDerivAt
        (fun x ↦ (-partialXY u (x, y x) - f (x, y x)) / partialYY u (x, y x)) _ α :=
      ((hds.neg).sub hdf).div hdt ht
    simp only [Fin.reduceFinMk, v, Matrix.cons_val, hmaRhsAlpha, hmaCharSlopeB]
    rw [hquot.deriv]
    have hkey :
        (-(partialX (partialXY u) z * 1 + partialY (partialXY u) z * a) -
            (partialX f z * 1 + partialY f z * a)) * partialYY u z -
          (-partialXY u z - f z) *
            (partialX (partialYY u) z * 1 + partialY (partialYY u) z * a) =
        -partialX f z * partialYY u z + (partialXY u z + f z) * partialY f z := by
      rw [hry_eq, hsy_eq] at hdet_y_zero
      rw [hsy_eq]
      apply mul_right_cancel₀ ht
      have ha_t : a * partialYY u z - (-partialXY u z + f z) = 0 := by
        dsimp only [a, hmaCharSlopeA]
        rw [div_mul_cancel₀ _ ht, sub_self]
      linear_combination
        -partialYY u z * hdet_y_zero + partialY (partialYY u) z * hma_z +
          (-partialX (partialYY u) z * partialYY u z - partialY f z * partialYY u z +
            (partialXY u z + f z) * partialY (partialYY u) z) * ha_t
    have hrhs :
        ((-partialXY u z - f z) / partialYY u z - a) / (2 * f z) *
          (partialX f z + (-partialXY u z - f z) / partialYY u z * partialY f z) =
        (-partialX f z * partialYY u z + (partialXY u z + f z) * partialY f z) /
          partialYY u z ^ 2 := by
      dsimp only [a, z, hmaCharSlopeA] at ht hf_ne ⊢
      field_simp [ht, hf_ne]
      ring
    dsimp only [z, a] at hkey hrhs
    change ((-(partialX (partialXY u) (α, y α) * 1 +
          partialY (partialXY u) (α, y α) *
            hmaCharSlopeA (partialXY u (α, y α)) (partialYY u (α, y α)) (f (α, y α))) -
        (partialX f (α, y α) * 1 +
          partialY f (α, y α) *
            hmaCharSlopeA (partialXY u (α, y α)) (partialYY u (α, y α)) (f (α, y α)))) *
        partialYY u (α, y α) -
      (-partialXY u (α, y α) - f (α, y α)) *
        (partialX (partialYY u) (α, y α) * 1 +
          partialY (partialYY u) (α, y α) *
            hmaCharSlopeA (partialXY u (α, y α)) (partialYY u (α, y α)) (f (α, y α)))) /
      partialYY u (α, y α) ^ 2 = _
    rw [hkey, hrhs]

/-- **Exact verification of the reduced $\beta$-characteristic ODE system** on any $C^3$ solution
$u$ of the standard hyperbolic Monge–Ampère equation $u_{xx} u_{yy} - u_{xy}^2 + f^2 = 0$ along an
$x$-parameterized $\beta$-characteristic $y'(\beta) = b(\beta, y(\beta))$. -/
theorem hma_reduced_beta_ode {u f : ℝ × ℝ → ℝ} {y : ℝ → ℝ} {β : ℝ}
    (hu : ContDiffAt ℝ 3 u (β, y β))
    (hf : ContDiffAt ℝ 1 f (β, y β))
    (hy : HasDerivAt y
      (hmaCharSlopeB (partialXY u (β, y β)) (partialYY u (β, y β)) (f (β, y β))) β)
    (hma_near : ∀ᶠ z in nhds (β, y β), mongeAmpereDet u z + f z ^ 2 = 0)
    (ht : partialYY u (β, y β) ≠ 0)
    (hf_ne : f (β, y β) ≠ 0) :
    let z := (β, y β)
    let b := hmaCharSlopeB (partialXY u z) (partialYY u z) (f z)
    let v : ℝ → CharState := fun x ↦
      ![x, y x, u (x, y x), partialX u (x, y x), partialY u (x, y x),
        hmaCharSlopeA (partialXY u (x, y x)) (partialYY u (x, y x)) (f (x, y x))]
    ∀ k : Fin 6, deriv (fun x ↦ v x k) β = hmaRhsBeta f (v β) b k := by
  have hneg_f : ContDiffAt ℝ 1 (fun q ↦ -f q) (β, y β) := hf.neg
  have hma_neg : ∀ᶠ z in nhds (β, y β), mongeAmpereDet u z + (-f z) ^ 2 = 0 := by
    filter_upwards [hma_near] with q hq
    simpa using hq
  have hy_neg : HasDerivAt y
      (hmaCharSlopeA (partialXY u (β, y β)) (partialYY u (β, y β)) (-f (β, y β))) β := by
    simpa [hmaCharSlopeA_apply, hmaCharSlopeB_apply, sub_eq_add_neg] using hy
  have hα := hma_reduced_alpha_ode hu hneg_f hy_neg hma_neg ht (neg_ne_zero.mpr hf_ne)
  intro z b v k
  have hk := hα k
  have hfx_neg : partialX (fun q ↦ -f q) z = -partialX f z := by
    rcases z with ⟨x₀, y₀⟩
    rw [partialX_apply, partialX_apply]
    exact deriv.neg
  have hfy_neg : partialY (fun q ↦ -f q) z = -partialY f z := by
    rcases z with ⟨x₀, y₀⟩
    rw [partialY_apply, partialY_apply]
    exact deriv.neg
  have hslopes : ∀ q, hmaCharSlopeB (partialXY u q) (partialYY u q) (-f q) =
      hmaCharSlopeA (partialXY u q) (partialYY u q) (f q) := fun q ↦ by
    simp [hmaCharSlopeA_apply, hmaCharSlopeB_apply]
  have hb_eq : hmaCharSlopeA (partialXY u z) (partialYY u z) (-f z) = b := by
    simp [b, hmaCharSlopeA_apply, hmaCharSlopeB_apply, sub_eq_add_neg]
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, v, hmaRhsBeta, hmaRhsAlpha,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hslopes] at hk ⊢
  · exact hk
  · dsimp only [z] at hb_eq; rw [← hb_eq]; exact hk
  · dsimp only [z] at hb_eq; rw [← hb_eq]; exact hk
  · dsimp only [z] at hb_eq; rw [hb_eq] at hk; linarith
  · exact hk
  · rw [hk]
    dsimp only [z] at hb_eq hfx_neg hfy_neg
    rw [hb_eq, hfx_neg, hfy_neg]
    field_simp [hf_ne]
    ring

/-! ### 2. Boundary Conditions on Rectangular Domains -/

/-- Axis-aligned rectangular domain $\Omega = [x_{\min}, x_{\max}] \times [y_{\min}, y_{\max}]$. -/
@[ext]
structure RectDomain where
  /-- Left ($x$-minimum, Western) coordinate. -/
  xmin : ℝ
  /-- Right ($x$-maximum, Eastern) coordinate. -/
  xmax : ℝ
  /-- Lower ($y$-minimum, Southern) coordinate. -/
  ymin : ℝ
  /-- Upper ($y$-maximum, Northern) coordinate. -/
  ymax : ℝ
  /-- Non-empty horizontal extent $x_{\min} < x_{\max}$. -/
  hxmin_lt : xmin < xmax
  /-- Non-empty vertical extent $y_{\min} < y_{\max}$. -/
  hymin_lt : ymin < ymax

/-- Underlying closed subset $[x_{\min}, x_{\max}] \times [y_{\min}, y_{\max}] \subseteq
\mathbb{R}^2$. -/
def RectDomain.toSet (D : RectDomain) : Set (ℝ × ℝ) :=
  Set.Icc D.xmin D.xmax ×ˢ Set.Icc D.ymin D.ymax

@[simp, grind =]
lemma RectDomain.mem_toSet_iff (D : RectDomain) (z : ℝ × ℝ) :
    z ∈ D.toSet ↔ z.1 ∈ Set.Icc D.xmin D.xmax ∧ z.2 ∈ Set.Icc D.ymin D.ymax := by rfl

/-- Outward unit normal $\hat{\mathbf{n}}_{\mathrm{W}} = (-1, 0)$ on the Western boundary
$x = x_{\min}$. -/
def normalWest : ℝ × ℝ := (-1, 0)

@[simp, grind =] lemma normalWest_eq : normalWest = (-1, 0) := by rfl

/-- Outward unit normal $\hat{\mathbf{n}}_{\mathrm{E}} = (1, 0)$ on the Eastern boundary
$x = x_{\max}$. -/
def normalEast : ℝ × ℝ := (1, 0)

@[simp, grind =] lemma normalEast_eq : normalEast = (1, 0) := by rfl

/-- Outward unit normal $\hat{\mathbf{n}}_{\mathrm{S}} = (0, -1)$ on the Southern boundary
$y = y_{\min}$. -/
def normalSouth : ℝ × ℝ := (0, -1)

@[simp, grind =] lemma normalSouth_eq : normalSouth = (0, -1) := by rfl

/-- Outward unit normal $\hat{\mathbf{n}}_{\mathrm{N}} = (0, 1)$ on the Northern boundary
$y = y_{\max}$. -/
def normalNorth : ℝ × ℝ := (0, 1)

@[simp, grind =] lemma normalNorth_eq : normalNorth = (0, 1) := by rfl

/-- Planar dot product $\mathbf{v} \cdot \mathbf{n} = v_1 n_1 + v_2 n_2$. -/
def dot2D (v n : ℝ × ℝ) : ℝ :=
  v.1 * n.1 + v.2 * n.2

@[simp, grind =]
lemma dot2D_apply (v n : ℝ × ℝ) : dot2D v n = v.1 * n.1 + v.2 * n.2 := by rfl

/-- Characteristic tangent vector $\mathbf{x}_\mu = (1, \mu)$ in the $x$-scaled parameterization
$x_\alpha = x_\beta = 1$. -/
def charTangent2D (μ : ℝ) : ℝ × ℝ := (1, μ)

@[simp, grind =]
lemma charTangent2D_apply (μ : ℝ) : charTangent2D μ = (1, μ) := by rfl

/-- Classification of a characteristic at a boundary point with outward unit normal
$\hat{\mathbf{n}}$. -/
inductive BoundaryCharClass where
  /-- Leaving characteristic: $\mathbf{x}_\mu \cdot \hat{\mathbf{n}} > 0$. -/
  | leaving
  /-- Entering characteristic: $\mathbf{x}_\mu \cdot \hat{\mathbf{n}} < 0$. -/
  | entering
  /-- Boundary-tangent characteristic: $\mathbf{x}_\mu \cdot \hat{\mathbf{n}} = 0$. -/
  | boundary
  deriving DecidableEq, Repr

/-- Classify a characteristic direction `v` against an outward normal `n` via the sign of
`dot2D v n`. -/
noncomputable def classifyBoundaryChar (v n : ℝ × ℝ) : BoundaryCharClass :=
  if dot2D v n > 0 then .leaving
  else if dot2D v n < 0 then .entering
  else .boundary

@[simp, grind =]
theorem classifyBoundaryChar_eq_leaving_iff {v n : ℝ × ℝ} :
    classifyBoundaryChar v n = .leaving ↔ 0 < dot2D v n := by
  rw [classifyBoundaryChar]
  split_ifs with h1 h2
  · exact iff_of_true rfl h1
  · exact iff_of_false (by decide) h1
  · exact iff_of_false (by decide) h1

@[simp, grind =]
theorem classifyBoundaryChar_eq_entering_iff {v n : ℝ × ℝ} :
    classifyBoundaryChar v n = .entering ↔ dot2D v n < 0 := by
  rw [classifyBoundaryChar]
  split_ifs with h1 h2
  · exact iff_of_false (by decide) (not_lt_of_gt h1)
  · exact iff_of_true rfl h2
  · exact iff_of_false (by decide) h2

@[simp, grind =]
theorem classifyBoundaryChar_eq_boundary_iff {v n : ℝ × ℝ} :
    classifyBoundaryChar v n = .boundary ↔ dot2D v n = 0 := by
  rw [classifyBoundaryChar]
  split_ifs with h1 h2
  · exact iff_of_false (by decide) (ne_of_gt h1)
  · exact iff_of_false (by decide) (ne_of_lt h2)
  · exact iff_of_true rfl (le_antisymm (not_lt.mp h1) (not_lt.mp h2))

/-- Reconstructed $(q, t, s, a, b, r)$ tuple along the Western initial strip $x = x_{\min}$ from
prescribed Cauchy data $(u_{\mathrm{W}}, p_{\mathrm{W}})$ and $f_{\mathrm{W}}(y) = f(x_{\min},
y)$. -/
@[ext]
structure WesternStripData where
  /-- Tangential derivative $q = u_{\mathrm{W}}'(y)$. -/
  q : ℝ
  /-- Second $y$-derivative $t = u_{\mathrm{W}}''(y)$. -/
  t : ℝ
  /-- Mixed derivative $s = p_{\mathrm{W}}'(y)$. -/
  s : ℝ
  /-- First characteristic slope $a = (-s + f_{\mathrm{W}}) / t$. -/
  a : ℝ
  /-- Second characteristic slope $b = (-s - f_{\mathrm{W}}) / t$. -/
  b : ℝ
  /-- Second $x$-derivative $r = \frac{2 a b}{a - b} f_{\mathrm{W}}$. -/
  r : ℝ

/-- Compute `WesternStripData` at $y$ from $(u_{\mathrm{W}}, p_{\mathrm{W}}, f_{\mathrm{W}})$. -/
noncomputable def westernInitialStripExt (uW pW fW : ℝ → ℝ) (y : ℝ) : WesternStripData :=
  let q := deriv uW y
  let t := deriv (deriv uW) y
  let s := deriv pW y
  let a := (-s + fW y) / t
  let b := (-s - fW y) / t
  let r := 2 * a * b / (a - b) * fW y
  ⟨q, t, s, a, b, r⟩

@[simp, grind =]
lemma westernInitialStripExt_q (uW pW fW : ℝ → ℝ) (y : ℝ) :
    (westernInitialStripExt uW pW fW y).q = deriv uW y := by rfl

@[simp, grind =]
lemma westernInitialStripExt_t (uW pW fW : ℝ → ℝ) (y : ℝ) :
    (westernInitialStripExt uW pW fW y).t = deriv (deriv uW) y := by rfl

@[simp, grind =]
lemma westernInitialStripExt_s (uW pW fW : ℝ → ℝ) (y : ℝ) :
    (westernInitialStripExt uW pW fW y).s = deriv pW y := by rfl

@[simp, grind =]
lemma westernInitialStripExt_a (uW pW fW : ℝ → ℝ) (y : ℝ) :
    (westernInitialStripExt uW pW fW y).a = (-deriv pW y + fW y) / deriv (deriv uW) y := by rfl

@[simp, grind =]
lemma westernInitialStripExt_b (uW pW fW : ℝ → ℝ) (y : ℝ) :
    (westernInitialStripExt uW pW fW y).b = (-deriv pW y - fW y) / deriv (deriv uW) y := by rfl

@[simp, grind =]
lemma westernInitialStripExt_r (uW pW fW : ℝ → ℝ) (y : ℝ) :
    (westernInitialStripExt uW pW fW y).r =
      2 * ((-deriv pW y + fW y) / deriv (deriv uW) y) *
        ((-deriv pW y - fW y) / deriv (deriv uW) y) /
        ((-deriv pW y + fW y) / deriv (deriv uW) y -
          (-deriv pW y - fW y) / deriv (deriv uW) y) * fW y := by rfl

/-- Whenever $u_{\mathrm{W}}''(y) \neq 0$ and $f_{\mathrm{W}}(y) \neq 0$, `westernInitialStripExt`
uniquely satisfies $r t - s^2 + f_{\mathrm{W}}(y)^2 = 0$ with $a \neq b$. -/
theorem westernInitialStrip_solves_hma {uW pW fW : ℝ → ℝ} {y : ℝ}
    (ht : deriv (deriv uW) y ≠ 0) (hf : fW y ≠ 0) :
    let d := westernInitialStripExt uW pW fW y
    d.a ≠ d.b ∧ d.r * d.t - d.s ^ 2 + fW y ^ 2 = 0 := by
  intro d
  dsimp only [d, westernInitialStripExt]
  have hdiff : (-deriv pW y + fW y) / deriv (deriv uW) y -
      (-deriv pW y - fW y) / deriv (deriv uW) y = 2 * fW y / deriv (deriv uW) y := by
    field_simp [ht]; ring
  have hne : (-deriv pW y + fW y) / deriv (deriv uW) y ≠
      (-deriv pW y - fW y) / deriv (deriv uW) y := by
    intro heq
    have h0 : (-deriv pW y + fW y) / deriv (deriv uW) y -
        (-deriv pW y - fW y) / deriv (deriv uW) y = 0 := sub_eq_zero.mpr heq
    rw [hdiff] at h0
    exact div_ne_zero (mul_ne_zero two_ne_zero hf) ht h0
  refine ⟨hne, ?_⟩
  rw [hdiff]
  field_simp [ht, hf]
  ring

/-- On the Western boundary ($x = x_{\min}$, $\hat{\mathbf{n}}_{\mathrm{W}} = (-1, 0)$), both
$\mathbf{x}_\alpha = (1, a)$ and $\mathbf{x}_\beta = (1, b)$ have inner product $-1 < 0$ and are
therefore entering characteristics (Case 2). -/
theorem western_boundary_both_entering (a b : ℝ) :
    dot2D (charTangent2D a) normalWest = -1 ∧
      dot2D (charTangent2D b) normalWest = -1 ∧
      classifyBoundaryChar (charTangent2D a) normalWest = .entering ∧
      classifyBoundaryChar (charTangent2D b) normalWest = .entering := by
  refine ⟨by simp [dot2D, charTangent2D, normalWest],
    by simp [dot2D, charTangent2D, normalWest], ?_, ?_⟩ <;>
    (rw [classifyBoundaryChar_eq_entering_iff]; simp [dot2D, charTangent2D, normalWest])

/-- **Case 1 boundary inversions**: when $r, s, t$ and $a, b, f$ are linked by the hyperbolic
Monge–Ampère equivalence relations ($r = \frac{2 a b}{a - b} f$, $s = -\frac{a + b}{a - b} f$,
$t = \frac{2 f}{a - b}$ with $a \neq b$, $f \neq 0$), $a$ is uniquely recovered from $b$ and any
one of $r, s, t$ via $a = \frac{b r}{r - 2 b f}$, $a = \frac{s - f}{s + f} b$, and
$a = b + \frac{2 f}{t}$. -/
theorem case1_invert_a_from_b {a b fval r s t : ℝ}
    (hab : a ≠ b) (hf : fval ≠ 0)
    (hr : r = 2 * a * b / (a - b) * fval)
    (hs : s = -(a + b) / (a - b) * fval)
    (ht : t = 2 * fval / (a - b)) :
    (r - 2 * b * fval ≠ 0 → a = b * r / (r - 2 * b * fval)) ∧
      (s + fval ≠ 0 → a = (s - fval) / (s + fval) * b) ∧
      t ≠ 0 ∧ a = b + 2 * fval / t := by
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
  have ht_ne : t ≠ 0 := by rw [ht]; exact div_ne_zero (mul_ne_zero two_ne_zero hf) hsub
  refine ⟨fun hden ↦ ?_, fun hden ↦ ?_, ht_ne, ?_⟩
  · rw [eq_div_iff hden, hr]
    field_simp [hsub]; ring
  · have hs_rel : s * (a - b) = -(a + b) * fval := by
      rw [hs]; field_simp [hsub]
    have hlin : a * (s + fval) = (s - fval) * b := by linarith
    field_simp [hden]
    linarith
  · rw [ht]
    field_simp [hsub, hf]
    ring

/-- Symmetric Case 1 boundary inversions recovering $b$ from $a$ and any one of $r, s, t$. -/
theorem case1_invert_b_from_a {a b fval r s t : ℝ}
    (hab : a ≠ b) (hf : fval ≠ 0)
    (hr : r = 2 * a * b / (a - b) * fval)
    (hs : s = -(a + b) / (a - b) * fval)
    (ht : t = 2 * fval / (a - b)) :
    (r + 2 * a * fval ≠ 0 → b = a * r / (r + 2 * a * fval)) ∧
      (s - fval ≠ 0 → b = (s + fval) / (s - fval) * a) ∧
      t ≠ 0 ∧ b = a - 2 * fval / t := by
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
  have ht_ne : t ≠ 0 := by rw [ht]; exact div_ne_zero (mul_ne_zero two_ne_zero hf) hsub
  refine ⟨fun hden ↦ ?_, fun hden ↦ ?_, ht_ne, ?_⟩
  · rw [eq_div_iff hden, hr]
    field_simp [hsub]; ring
  · have hs_rel : s * (a - b) = -(a + b) * fval := by
      rw [hs]; field_simp [hsub]
    field_simp [hden]
    linarith
  · rw [ht]
    field_simp [hsub, hf]
    ring

/-- Reconstructed $(p, r, s, a, b, t)$ tuple along a horizontal initial strip $y = y_{\mathrm{b}}$
(Case 2, two characteristics entering) from prescribed $(u_{\mathrm{S}}, q_{\mathrm{S}},
f_{\mathrm{S}})$. -/
@[ext]
structure HorizontalStripData where
  /-- Tangential derivative $p = u_{\mathrm{S}}'(x)$. -/
  p : ℝ
  /-- Second $x$-derivative $r = u_{\mathrm{S}}''(x)$. -/
  r : ℝ
  /-- Mixed derivative $s = q_{\mathrm{S}}'(x)$. -/
  s : ℝ
  /-- First characteristic slope $a = -r / (s + f_{\mathrm{S}})$. -/
  a : ℝ
  /-- Second characteristic slope $b = -r / (s - f_{\mathrm{S}})$. -/
  b : ℝ
  /-- Second $y$-derivative $t = 2 f_{\mathrm{S}} / (a - b)$. -/
  t : ℝ

/-- Compute `HorizontalStripData` at $x$ from $(u_{\mathrm{S}}, q_{\mathrm{S}}, f_{\mathrm{S}})$. -/
noncomputable def southernStripExt (uS qS fS : ℝ → ℝ) (x : ℝ) : HorizontalStripData :=
  let p := deriv uS x
  let r := deriv (deriv uS) x
  let s := deriv qS x
  let a := -r / (s + fS x)
  let b := -r / (s - fS x)
  let t := 2 * fS x / (a - b)
  ⟨p, r, s, a, b, t⟩

@[simp, grind =]
lemma southernStripExt_p (uS qS fS : ℝ → ℝ) (x : ℝ) :
    (southernStripExt uS qS fS x).p = deriv uS x := by rfl

@[simp, grind =]
lemma southernStripExt_r (uS qS fS : ℝ → ℝ) (x : ℝ) :
    (southernStripExt uS qS fS x).r = deriv (deriv uS) x := by rfl

@[simp, grind =]
lemma southernStripExt_s (uS qS fS : ℝ → ℝ) (x : ℝ) :
    (southernStripExt uS qS fS x).s = deriv qS x := by rfl

@[simp, grind =]
lemma southernStripExt_a (uS qS fS : ℝ → ℝ) (x : ℝ) :
    (southernStripExt uS qS fS x).a = -deriv (deriv uS) x / (deriv qS x + fS x) := by rfl

@[simp, grind =]
lemma southernStripExt_b (uS qS fS : ℝ → ℝ) (x : ℝ) :
    (southernStripExt uS qS fS x).b = -deriv (deriv uS) x / (deriv qS x - fS x) := by rfl

@[simp, grind =]
lemma southernStripExt_t (uS qS fS : ℝ → ℝ) (x : ℝ) :
    (southernStripExt uS qS fS x).t =
      2 * fS x /
        (-deriv (deriv uS) x / (deriv qS x + fS x) -
          -deriv (deriv uS) x / (deriv qS x - fS x)) := by rfl

/-- Whenever $u_{\mathrm{S}}''(x) \neq 0$, $f_{\mathrm{S}}(x) \neq 0$, and $q_{\mathrm{S}}'(x) \neq
\pm f_{\mathrm{S}}(x)$, `southernStripExt` satisfies $a \neq b$ and $r t - s^2 +
f_{\mathrm{S}}(x)^2 = 0$. -/
theorem southernStrip_solves_hma {uS qS fS : ℝ → ℝ} {x : ℝ}
    (hr : deriv (deriv uS) x ≠ 0) (hf : fS x ≠ 0)
    (hs1 : deriv qS x + fS x ≠ 0) (hs2 : deriv qS x - fS x ≠ 0) :
    let d := southernStripExt uS qS fS x
    d.a ≠ d.b ∧ d.r * d.t - d.s ^ 2 + fS x ^ 2 = 0 := by
  intro d
  dsimp only [d, southernStripExt]
  have hdiff : -deriv (deriv uS) x / (deriv qS x + fS x) -
      (-deriv (deriv uS) x / (deriv qS x - fS x)) =
      2 * fS x * deriv (deriv uS) x / ((deriv qS x + fS x) * (deriv qS x - fS x)) := by
    field_simp [hs1, hs2]; ring
  have hne : -deriv (deriv uS) x / (deriv qS x + fS x) ≠
      -deriv (deriv uS) x / (deriv qS x - fS x) := by
    intro heq
    have h0 := sub_eq_zero.mpr heq
    rw [hdiff] at h0
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hf) hr) (mul_ne_zero hs1 hs2) h0
  refine ⟨hne, ?_⟩
  rw [hdiff]
  field_simp [hr, hf, hs1, hs2]
  ring

/-- On the Eastern boundary ($x = x_{\max}$, $\hat{\mathbf{n}}_{\mathrm{E}} = (1, 0)$), both
$\mathbf{x}_\alpha = (1, a)$ and $\mathbf{x}_\beta = (1, b)$ have inner product $+1 > 0$ and are
leaving characteristics (Case 3: zero boundary conditions prescribed). -/
theorem eastern_boundary_both_leaving (a b : ℝ) :
    dot2D (charTangent2D a) normalEast = 1 ∧
      dot2D (charTangent2D b) normalEast = 1 ∧
      classifyBoundaryChar (charTangent2D a) normalEast = .leaving ∧
      classifyBoundaryChar (charTangent2D b) normalEast = .leaving := by
  refine ⟨by simp [dot2D, charTangent2D, normalEast],
    by simp [dot2D, charTangent2D, normalEast], ?_, ?_⟩ <;>
    (rw [classifyBoundaryChar_eq_leaving_iff]; simp [dot2D, charTangent2D, normalEast])

/-! ### 3. Holomorphic Solution-Pair Generator (Appendix B) -/

/-- Planar embedding $(x, y) \mapsto x + i y \in \mathbb{C}$. -/
def complexEmbed (z : ℝ × ℝ) : ℂ :=
  (z.1 : ℂ) + (z.2 : ℂ) * Complex.I

@[simp, grind =]
lemma complexEmbed_apply (x y : ℝ) : complexEmbed (x, y) = (x : ℂ) + (y : ℂ) * Complex.I := by rfl

private lemma hasDerivAt_complex_sliceX {g : ℂ → ℂ} {d : ℂ} (x y : ℝ)
    (hg : HasDerivAt g d (complexEmbed (x, y))) :
    HasDerivAt (fun s : ℝ ↦ (g (complexEmbed (s, y))).re) d.re x ∧
      HasDerivAt (fun s : ℝ ↦ (g (complexEmbed (s, y))).im) d.im x := by
  have h_emb : HasFDerivAt (fun s : ℝ ↦ complexEmbed (s, y)) Complex.ofRealCLM x :=
    ((Complex.ofRealCLM.hasFDerivAt (x := x)).add_const
      ((y : ℂ) * Complex.I)).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (funext fun s ↦ by simp [complexEmbed_apply]))
  have hgR := hg.hasFDerivAt.restrictScalars ℝ
  have hre := ((Complex.reCLM.hasFDerivAt.comp _ hgR).comp x h_emb).hasDerivAt
  have him := ((Complex.imCLM.hasFDerivAt.comp _ hgR).comp x h_emb).hasDerivAt
  refine ⟨?_, ?_⟩
  · convert hre using 1
    · rfl
    · simp
  · convert him using 1
    · rfl
    · simp

private lemma hasDerivAt_complex_sliceY {g : ℂ → ℂ} {d : ℂ} (x y : ℝ)
    (hg : HasDerivAt g d (complexEmbed (x, y))) :
    HasDerivAt (fun s : ℝ ↦ (g (complexEmbed (x, s))).re) (-d.im) y ∧
      HasDerivAt (fun s : ℝ ↦ (g (complexEmbed (x, s))).im) d.re y := by
  let L_y : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  have h_emb : HasFDerivAt (fun s : ℝ ↦ complexEmbed (x, s)) L_y y :=
    (((Complex.ofRealCLM.hasFDerivAt (x := y)).const_smul Complex.I).const_add
      (x : ℂ)).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (funext fun s ↦ by simp [complexEmbed_apply, mul_comm]))
  have hgR := hg.hasFDerivAt.restrictScalars ℝ
  have hre := ((Complex.reCLM.hasFDerivAt.comp _ hgR).comp y h_emb).hasDerivAt
  have him := ((Complex.imCLM.hasFDerivAt.comp _ hgR).comp y h_emb).hasDerivAt
  refine ⟨?_, ?_⟩
  · convert hre using 1
    · rfl
    · dsimp only [L_y]; simp
  · convert him using 1
    · rfl
    · dsimp only [L_y]; simp

/-- **Cauchy–Riemann second-derivative identities for $u(x, y) = \mathrm{Re}(w(x + i y))$**:
if $w : \mathbb{C} \to \mathbb{C}$ has complex derivative $w'$ on an open set $U \subseteq
\mathbb{C}$ and $w'$ has complex derivative $w''(\zeta_0)$ at $\zeta_0 = x + i y \in U$, then
$u_x = \mathrm{Re}(w')$, $u_y = -\mathrm{Im}(w')$, $u_{xx} = \mathrm{Re}(w'')$,
$u_{xy} = -\mathrm{Im}(w'')$, and $u_{yy} = -\mathrm{Re}(w'')$ at $(x, y)$. -/
theorem holomorphic_re_partials {w w' : ℂ → ℂ} {w2 : ℂ} {U : Set ℂ} {z : ℝ × ℝ}
    (hU : IsOpen U) (hz : complexEmbed z ∈ U)
    (hw : ∀ ζ ∈ U, HasDerivAt w (w' ζ) ζ)
    (hw' : HasDerivAt w' w2 (complexEmbed z)) :
    let u : ℝ × ℝ → ℝ := fun q ↦ (w (complexEmbed q)).re
    partialX u z = (w' (complexEmbed z)).re ∧
      partialY u z = -(w' (complexEmbed z)).im ∧
      partialXX u z = w2.re ∧
      partialXY u z = -w2.im ∧
      partialYY u z = -w2.re := by
  intro u
  rcases z with ⟨x, y⟩
  have hcont_emb : Continuous complexEmbed :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hmem_nhds : complexEmbed ⁻¹' U ∈ nhds (x, y) :=
    (hU.preimage hcont_emb).mem_nhds hz
  have hpx_ev : partialX u =ᶠ[nhds (x, y)] fun q ↦ (w' (complexEmbed q)).re := by
    filter_upwards [hmem_nhds] with ⟨x', y'⟩ hq
    rw [partialX_apply]
    exact (hasDerivAt_complex_sliceX x' y' (hw _ hq)).1.deriv
  have hpy_ev : partialY u =ᶠ[nhds (x, y)] fun q ↦ -(w' (complexEmbed q)).im := by
    filter_upwards [hmem_nhds] with ⟨x', y'⟩ hq
    rw [partialY_apply]
    exact (hasDerivAt_complex_sliceY x' y' (hw _ hq)).1.deriv
  have hpx_z : partialX u (x, y) = (w' (complexEmbed (x, y))).re := hpx_ev.self_of_nhds
  have hpy_z : partialY u (x, y) = -(w' (complexEmbed (x, y))).im := hpy_ev.self_of_nhds
  have hslice_xx : (fun s ↦ partialX u (s, y)) =ᶠ[nhds x]
      fun s ↦ (w' (complexEmbed (s, y))).re :=
    (continuousAt_id.prodMk continuousAt_const).eventually hpx_ev
  have hslice_xy : (fun s ↦ partialX u (x, s)) =ᶠ[nhds y]
      fun s ↦ (w' (complexEmbed (x, s))).re :=
    (continuousAt_const.prodMk continuousAt_id).eventually hpx_ev
  have hslice_yy : (fun s ↦ partialY u (x, s)) =ᶠ[nhds y]
      fun s ↦ -(w' (complexEmbed (x, s))).im :=
    (continuousAt_const.prodMk continuousAt_id).eventually hpy_ev
  refine ⟨hpx_z, hpy_z, ?_, ?_, ?_⟩
  · rw [partialXX_apply, partialX_apply, hslice_xx.deriv_eq]
    exact (hasDerivAt_complex_sliceX x y hw').1.deriv
  · rw [partialXY_apply, partialY_apply, hslice_xy.deriv_eq]
    exact (hasDerivAt_complex_sliceY x y hw').1.deriv
  · rw [partialYY_apply, partialY_apply, hslice_yy.deriv_eq]
    have him := (hasDerivAt_complex_sliceY x y hw').2.neg
    exact him.deriv

/-- **Holomorphic solution-pair generator**: for any complex-analytic function $w$ on an open set
$U \subseteq \mathbb{C}$ containing `complexEmbed '' Ω` with first and second complex derivatives
$w', w''$, the pair $u(x, y) = \mathrm{Re}(w(x + i y))$ and $f(x, y) = \|w''(x + i y)\|$ solves
the standard hyperbolic Monge–Ampère equation $u_{xx} u_{yy} - u_{xy}^2 + f(x, y)^2 = 0$ on
$\Omega$. -/
theorem holomorphic_re_solves_hma {w w' w'' : ℂ → ℂ} {U : Set ℂ} {Ω : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hΩ : ∀ z ∈ Ω, complexEmbed z ∈ U)
    (hw : ∀ ζ ∈ U, HasDerivAt w (w' ζ) ζ)
    (hw' : ∀ ζ ∈ U, HasDerivAt w' (w'' ζ) ζ) :
    IsHyperbolicMASol (fun z ↦ ‖w'' (complexEmbed z)‖) Ω
      (fun z ↦ (w (complexEmbed z)).re) := by
  rw [isHyperbolicMASol_iff]
  intro z hz
  obtain ⟨_, _, hxx, hxy, hyy⟩ :=
    holomorphic_re_partials hU (hΩ z hz) hw (hw' _ (hΩ z hz))
  rw [mongeAmpereDet_apply, hxx, hxy, hyy, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- **Converse holomorphic representation**: if $f(x, y)^2 = \|w''(x + i y)\|^2$ on $\Omega$ for a
complex-analytic function $w$ on an open neighborhood $U$ of `complexEmbed '' Ω`, then
$u(x, y) = \mathrm{Re}(w(x + i y))$ solves $u_{xx} u_{yy} - u_{xy}^2 + f(x, y)^2 = 0$ on
$\Omega$. -/
theorem holomorphic_converse_re_solves_hma {w w' w'' : ℂ → ℂ} {f : ℝ × ℝ → ℝ}
    {U : Set ℂ} {Ω : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hΩ : ∀ z ∈ Ω, complexEmbed z ∈ U)
    (hw : ∀ ζ ∈ U, HasDerivAt w (w' ζ) ζ)
    (hw' : ∀ ζ ∈ U, HasDerivAt w' (w'' ζ) ζ)
    (hf : ∀ z ∈ Ω, f z ^ 2 = ‖w'' (complexEmbed z)‖ ^ 2) :
    IsHyperbolicMASol f Ω (fun z ↦ (w (complexEmbed z)).re) := by
  have hbase := holomorphic_re_solves_hma hU hΩ hw hw'
  rw [isHyperbolicMASol_iff] at hbase ⊢
  intro z hz
  rw [hf z hz]
  exact hbase z hz

/-- **Sign and imaginary-part variants**: under the same hypotheses, $-\mathrm{Re}(w(x + i y))$,
$\mathrm{Im}(w(x + i y))$, and $-\mathrm{Im}(w(x + i y))$ all solve the standard hyperbolic
Monge–Ampère equation with $f(x, y) = \|w''(x + i y)\|$ on $\Omega$. -/
theorem holomorphic_variants_solve_hma {w w' w'' : ℂ → ℂ} {U : Set ℂ} {Ω : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hΩ : ∀ z ∈ Ω, complexEmbed z ∈ U)
    (hw : ∀ ζ ∈ U, HasDerivAt w (w' ζ) ζ)
    (hw' : ∀ ζ ∈ U, HasDerivAt w' (w'' ζ) ζ) :
    let f : ℝ × ℝ → ℝ := fun z ↦ ‖w'' (complexEmbed z)‖
    IsHyperbolicMASol f Ω (fun z ↦ -(w (complexEmbed z)).re) ∧
      IsHyperbolicMASol f Ω (fun z ↦ (w (complexEmbed z)).im) ∧
      IsHyperbolicMASol f Ω (fun z ↦ -(w (complexEmbed z)).im) := by
  intro f
  -- Notice `-Re(w) = Re(-w)`, `Im(w) = Re(-I * w)`, and `-Im(w) = Re(I * w)`:
  have h1 : IsHyperbolicMASol (fun z ↦ ‖-(w'' (complexEmbed z))‖) Ω
      (fun z ↦ ((-w (complexEmbed z))).re) :=
    holomorphic_re_solves_hma hU hΩ (fun ζ hζ ↦ (hw ζ hζ).neg) (fun ζ hζ ↦ (hw' ζ hζ).neg)
  have h2 : IsHyperbolicMASol (fun z ↦ ‖-Complex.I * w'' (complexEmbed z)‖) Ω
      (fun z ↦ ((-Complex.I * w (complexEmbed z))).re) :=
    holomorphic_re_solves_hma hU hΩ (fun ζ hζ ↦ (hw ζ hζ).const_mul (-Complex.I))
      (fun ζ hζ ↦ (hw' ζ hζ).const_mul (-Complex.I))
  have h3 : IsHyperbolicMASol (fun z ↦ ‖Complex.I * w'' (complexEmbed z)‖) Ω
      (fun z ↦ ((Complex.I * w (complexEmbed z))).re) :=
    holomorphic_re_solves_hma hU hΩ (fun ζ hζ ↦ (hw ζ hζ).const_mul Complex.I)
      (fun ζ hζ ↦ (hw' ζ hζ).const_mul Complex.I)
  refine ⟨?_, ?_, ?_⟩
  · simpa [f] using h1
  · convert h2 using 2 with z
    · simp [f]
    · simp
  · convert h3 using 2 with z
    · simp [f]
    · simp

end Papers.arxiv_2104_11659

end
