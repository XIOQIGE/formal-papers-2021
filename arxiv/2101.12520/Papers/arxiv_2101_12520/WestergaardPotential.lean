module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Pandolfi, Kerstin Weinberg, Michael
   Ortiz, "A comparative accuracy and convergence study of eigenerosion and phase-field models
   of fracture", arXiv:2101.12520, https://arxiv.org/abs/2101.12520, DOI:
   https://doi.org/10.1016/j.cma.2021.114078. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Analysis.Complex.SlitPlane
public import TauCeti.Analysis.Complex.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.Deriv.Complex
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Complex Westergaard Potential and Stress Field for a Straight Slit Crack

Formalization of Section 3.1 (`\label{sec:theoreticalExample}`, Fig. `reference.eps`,
`\ref{rSE8Tn}`, `\ref{eq:analyticalStressx}`–`\ref{eq:analyticalStressxy}`,
`\ref{eq:farFieldStress}`) of Pandolfi, Weinberg, and Ortiz (`arXiv:2101.12520v1`) under
standard Lean axioms:

1. **Slit-crack geometry and complex Westergaard potentials (`reference.eps`)**:
   - Closed horizontal slit crack `crackSlit a = {z : ℂ | z.im = 0 ∧ |z.re| ≤ a}` and proof
     that $(z + a) / (z - a) \in \mathbb{C} \setminus (-\infty, 0]$ off `crackSlit a`.
   - Principal branch `westergaardSqrt a z = (z - a) * Complex.sqrt ((z + a) / (z - a))`,
     stress potential `westergaardZ a σ₀ z = σ₀ * z / westergaardSqrt a z`, its complex
     derivative `westergaardZDeriv`, holomorphicity and continuity on `(crackSlit a)ᶜ`, and $a = 0$
     reduction.
2. **Westergaard Cauchy stress tensor (`\ref{rSE8Tn}`, `\ref{eq:farFieldStress}`)**:
   - Stress field `westergaardStress`, symmetry, trace identity, $a = 0$ reduction, exact polar
     trigonometric equivalence (`\ref{eq:analyticalStressx}`–`\ref{eq:analyticalStressxy}`),
     pointwise elastostatic equilibrium, traction-free crack flanks, far-field limit, $x_1$
     reflection symmetry, and `complex_sqrt_ofReal_nonneg`.
3. **Far-field asymptotic expansions (`‖z‖ > |a|`, `2 * |a| ≤ ‖z‖`)**:
   - Exact branch identity `westergaardSqrt a z = z * Complex.sqrt (1 - (a : ℂ) ^ 2 / z ^ 2)` for
     `|a| < ‖z‖`, and explicit $O(1/R^k)$ remainder bounds for `westergaardSqrt`,
     `westergaardZ`, and `westergaardZDeriv`.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_12520

open Complex Filter Matrix Set Topology

/-! ### 1. Slit-Crack Geometry and Complex Westergaard Potentials -/

section ComplexWestergaard

/-- Closed horizontal slit crack $[-a, a] \times \{0\} \subset \mathbb{C}$ of half-length $a$
(`reference.eps`). -/
def crackSlit (a : ℝ) : Set ℂ := {z : ℂ | z.im = 0 ∧ |z.re| ≤ a}

theorem crackSlit_def (a : ℝ) : crackSlit a = {z : ℂ | z.im = 0 ∧ |z.re| ≤ a} := by rfl

@[simp, grind =]
theorem mem_crackSlit_iff (a : ℝ) (z : ℂ) : z ∈ crackSlit a ↔ z.im = 0 ∧ |z.re| ≤ a := by rfl

/-- The slit crack `crackSlit a` is closed in $\mathbb{C}$. -/
theorem isClosed_crackSlit (a : ℝ) : IsClosed (crackSlit a) :=
  (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const)

/-- For $a \ge 0$ and $z \notin [-a, a]$, the right crack tip $z - a$ is nonzero. -/
theorem sub_tip_ne_zero_of_not_mem_crackSlit {a : ℝ} (ha : 0 ≤ a) {z : ℂ}
    (hz : z ∉ crackSlit a) : z - (a : ℂ) ≠ 0 := fun h ↦
  hz (by simp [sub_eq_zero.mp h, abs_of_nonneg ha])

/-- For $a \ge 0$ and $z \notin [-a, a]$, the left crack tip $z + a$ is nonzero. -/
theorem add_tip_ne_zero_of_not_mem_crackSlit {a : ℝ} (ha : 0 ≤ a) {z : ℂ}
    (hz : z ∉ crackSlit a) : z + (a : ℂ) ≠ 0 := fun h ↦
  hz (by simp [eq_neg_of_add_eq_zero_left h, abs_of_nonneg ha])

/-- For $a \ge 0$ and $z \notin [-a, a]$, $(z + a) / (z - a) \in \mathrm{slitPlane}$. -/
theorem div_mem_slitPlane_of_not_mem_crackSlit {a : ℝ} (ha : 0 ≤ a) {z : ℂ}
    (hz : z ∉ crackSlit a) : (z + (a : ℂ)) / (z - (a : ℂ)) ∈ Complex.slitPlane := by
  rcases lt_trichotomy z.im 0 with h | him | h
  · exact TauCeti.div_mem_slitPlane_of_im_neg (by simpa) (by simpa)
  · have habs : a < |z.re| := by by_contra hle; exact hz ⟨him, not_lt.mp hle⟩
    rcases lt_or_gt_of_ne (fun hre : z.re = 0 ↦ by simp [hre] at habs; linarith) with hre | hre
    · rw [abs_of_neg hre] at habs
      exact TauCeti.div_mem_slitPlane_of_re_neg (by simp; linarith) (by simp; linarith)
    · rw [abs_of_pos hre] at habs
      exact TauCeti.div_mem_slitPlane_of_re_pos (by simp; linarith) (by simp; linarith)
  · exact TauCeti.div_mem_slitPlane_of_im_pos (by simpa) (by simpa)

/-- Principal Westergaard branch $\sqrt{z^2 - a^2} = (z - a)\sqrt{(z + a)/(z - a)}$ on
$\mathbb{C} \setminus [-a, a]$, asymptotic to $+z$ as $|z| \to \infty$. -/
def westergaardSqrt (a : ℝ) (z : ℂ) : ℂ :=
  (z - (a : ℂ)) * Complex.sqrt ((z + (a : ℂ)) / (z - (a : ℂ)))

theorem westergaardSqrt_def (a : ℝ) (z : ℂ) :
    westergaardSqrt a z = (z - (a : ℂ)) * Complex.sqrt ((z + (a : ℂ)) / (z - (a : ℂ))) := by rfl

/-- Algebraic square identity $(\sqrt{z^2 - a^2})^2 = z^2 - a^2$ for $z \ne a$. -/
theorem westergaardSqrt_sq {a : ℝ} {z : ℂ} (hza : z ≠ (a : ℂ)) :
    westergaardSqrt a z ^ 2 = z ^ 2 - (a : ℂ) ^ 2 := by
  have hsub : z - (a : ℂ) ≠ 0 := sub_ne_zero.mpr hza
  rw [westergaardSqrt_def, mul_pow, Complex.sq_sqrt]; field_simp; ring

/-- Nonvanishing of `westergaardSqrt a z` off `crackSlit a` for $a \ge 0$. -/
theorem westergaardSqrt_ne_zero {a : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : z ∉ crackSlit a) :
    westergaardSqrt a z ≠ 0 := fun h0 ↦ by
  have hsub := sub_tip_ne_zero_of_not_mem_crackSlit ha hz
  have hsq := westergaardSqrt_sq (sub_ne_zero.mp hsub)
  rw [h0, zero_pow two_ne_zero] at hsq
  rcases mul_eq_zero.mp (by linear_combination hsq.symm : (z - a) * (z + a) = 0) with h | h
  exacts [hsub h, add_tip_ne_zero_of_not_mem_crackSlit ha hz h]

/-- At $a = 0$ and $z \ne 0$, `westergaardSqrt 0 z = z`. -/
@[simp, grind =]
theorem westergaardSqrt_zero_crack {z : ℂ} (hz : z ≠ 0) : westergaardSqrt 0 z = z := by
  simp [westergaardSqrt_def, div_self hz]

private lemma hasDerivAt_complex_sqrt_inv {q : ℂ} (hq : q ∈ Complex.slitPlane) :
    HasDerivAt Complex.sqrt (1 / (2 * Complex.sqrt q)) q := by
  have hq0 := Complex.slitPlane_ne_zero hq
  have hsq0 : Complex.sqrt q ≠ 0 := fun h0 ↦ hq0 <| by simpa [h0] using (Complex.sq_sqrt q).symm
  have hcpow : Complex.sqrt q * q ^ (-1 / 2 : ℂ) = 1 := by
    rw [Complex.sqrt, ← Complex.cpow_add _ _ hq0]; norm_num
  convert Complex.hasDerivAt_sqrt hq using 1
  rw [div_eq_div_iff (mul_ne_zero two_ne_zero hsq0) two_ne_zero]; linear_combination 2 * hcpow.symm

/-- Complex differentiability of `westergaardSqrt a` on $\mathbb{C} \setminus [-a, a]$:
$\frac{d}{dz}\sqrt{z^2 - a^2} = \frac{z}{\sqrt{z^2 - a^2}}$. -/
theorem hasDerivAt_westergaardSqrt {a : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : z ∉ crackSlit a) :
    HasDerivAt (westergaardSqrt a) (z / westergaardSqrt a z) z := by
  have hsub := sub_tip_ne_zero_of_not_mem_crackSlit ha hz
  have hdiv := ((hasDerivAt_id z).add_const (a : ℂ)).div ((hasDerivAt_id z).sub_const (a : ℂ)) hsub
  have hcomp :=
    (hasDerivAt_complex_sqrt_inv (div_mem_slitPlane_of_not_mem_crackSlit ha hz)).comp z hdiv
  rw [funext (westergaardSqrt_def a)]
  refine (((hasDerivAt_id z).sub_const (a : ℂ)).mul hcomp).congr_deriv ?_
  have hsqrt_ne : Complex.sqrt ((z + (a : ℂ)) / (z - (a : ℂ))) ≠ 0 := fun h0 ↦
    westergaardSqrt_ne_zero ha hz (by simp [westergaardSqrt_def, h0])
  have hsq' : (z - a) * Complex.sqrt ((z + a) / (z - a)) ^ 2 = z + a := by
    rw [Complex.sq_sqrt, mul_div_cancel₀ _ hsub]
  dsimp only [Function.comp_apply, Pi.div_apply]; field_simp [hsub, hsqrt_ne]; simp only [id_eq]
  linear_combination (2 * z - 2 * (a : ℂ)) * hsq'

/-- Westergaard complex stress function $Z(z) = \sigma_0 z / \sqrt{z^2 - a^2}$ for equibiaxial
remote tension $\sigma_0$ and crack half-length $a$. -/
def westergaardZ (a σ₀ : ℝ) (z : ℂ) : ℂ := (σ₀ : ℂ) * z / westergaardSqrt a z

theorem westergaardZ_def (a σ₀ : ℝ) (z : ℂ) :
    westergaardZ a σ₀ z = (σ₀ : ℂ) * z / westergaardSqrt a z := by rfl

/-- Complex derivative $Z'(z) = -\sigma_0 a^2 / (z^2 - a^2)^{3/2}$ off the crack slit. -/
def westergaardZDeriv (a σ₀ : ℝ) (z : ℂ) : ℂ := -(σ₀ : ℂ) * (a : ℂ) ^ 2 / westergaardSqrt a z ^ 3

theorem westergaardZDeriv_def (a σ₀ : ℝ) (z : ℂ) :
    westergaardZDeriv a σ₀ z = -(σ₀ : ℂ) * (a : ℂ) ^ 2 / westergaardSqrt a z ^ 3 := by rfl

/-- Complex differentiability of `westergaardZ a σ₀` on $\mathbb{C} \setminus [-a, a]$:
$Z'(z) = -\sigma_0 a^2 / (z^2 - a^2)^{3/2}$. -/
theorem hasDerivAt_westergaardZ {a : ℝ} (ha : 0 ≤ a) (σ₀ : ℝ) {z : ℂ} (hz : z ∉ crackSlit a) :
    HasDerivAt (westergaardZ a σ₀) (westergaardZDeriv a σ₀ z) z := by
  have hg0 := westergaardSqrt_ne_zero ha hz
  have hsub := sub_tip_ne_zero_of_not_mem_crackSlit ha hz
  have htop : HasDerivAt (fun w : ℂ ↦ (σ₀ : ℂ) * w) (σ₀ : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (σ₀ : ℂ)
  rw [funext (westergaardZ_def a σ₀)]
  refine (htop.div (hasDerivAt_westergaardSqrt ha hz) hg0).congr_deriv ?_
  rw [westergaardZDeriv_def]; field_simp [hg0]
  linear_combination (σ₀ : ℂ) * westergaardSqrt_sq (sub_ne_zero.mp hsub)

/-- Complex differentiability of `westergaardZDeriv a σ₀` on $\mathbb{C} \setminus [-a, a]$. -/
theorem hasDerivAt_westergaardZDeriv {a : ℝ} (ha : 0 ≤ a) (σ₀ : ℝ) {z : ℂ}
    (hz : z ∉ crackSlit a) :
    HasDerivAt (westergaardZDeriv a σ₀)
      (3 * (σ₀ : ℂ) * (a : ℂ) ^ 2 * z / westergaardSqrt a z ^ 5) z := by
  have hg0 := westergaardSqrt_ne_zero ha hz
  have hbot : HasDerivAt (fun w : ℂ ↦ westergaardSqrt a w ^ 3)
      (3 * westergaardSqrt a z ^ 2 * (z / westergaardSqrt a z)) z := by
    simpa using (hasDerivAt_westergaardSqrt ha hz).fun_pow 3
  rw [funext (westergaardZDeriv_def a σ₀)]
  refine ((hasDerivAt_const z _).div hbot (pow_ne_zero 3 hg0)).congr_deriv ?_
  field_simp [hg0]; ring

/-- Continuity of `westergaardSqrt a` off `crackSlit a` ($a \ge 0$). -/
theorem continuousOn_westergaardSqrt {a : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (westergaardSqrt a) (crackSlit a)ᶜ :=
  HasDerivAt.continuousOn fun _ hz ↦ hasDerivAt_westergaardSqrt ha hz

/-- Continuity of `westergaardZ a σ₀` off `crackSlit a` ($a \ge 0$). -/
theorem continuousOn_westergaardZ {a : ℝ} (ha : 0 ≤ a) (σ₀ : ℝ) :
    ContinuousOn (westergaardZ a σ₀) (crackSlit a)ᶜ :=
  HasDerivAt.continuousOn fun _ hz ↦ hasDerivAt_westergaardZ ha σ₀ hz

/-- Continuity of `westergaardZDeriv a σ₀` off `crackSlit a` ($a \ge 0$). -/
theorem continuousOn_westergaardZDeriv {a : ℝ} (ha : 0 ≤ a) (σ₀ : ℝ) :
    ContinuousOn (westergaardZDeriv a σ₀) (crackSlit a)ᶜ :=
  HasDerivAt.continuousOn fun _ hz ↦ hasDerivAt_westergaardZDeriv ha σ₀ hz

/-- For an uncracked body ($a = 0$, $z \ne 0$), $Z(z) = \sigma_0$. -/
@[simp, grind =]
theorem westergaardZ_zero_crack (σ₀ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    westergaardZ 0 σ₀ z = (σ₀ : ℂ) := by
  rw [westergaardZ_def, westergaardSqrt_zero_crack hz]; field_simp [hz]

/-- For an uncracked body ($a = 0$), $Z'(z) = 0$. -/
@[simp, grind =]
theorem westergaardZDeriv_zero_crack (σ₀ : ℝ) (z : ℂ) : westergaardZDeriv 0 σ₀ z = 0 := by
  simp [westergaardZDeriv_def]

end ComplexWestergaard

/-! ### 2. Westergaard Cauchy Stress Tensor, Polar Formulas, Equilibrium, and Symmetry -/

section WestergaardStressField

/-- Planar Westergaard Mode-I Cauchy stress tensor $\sigma(z)$ (`\ref{rSE8Tn}`) for a straight
crack $[-a, a] \times \{0\}$ under equibiaxial far-field tension $\sigma_0$. -/
def westergaardStress (a σ₀ : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(westergaardZ a σ₀ z).re - z.im * (westergaardZDeriv a σ₀ z).im,
     -z.im * (westergaardZDeriv a σ₀ z).re;
     -z.im * (westergaardZDeriv a σ₀ z).re,
     (westergaardZ a σ₀ z).re + z.im * (westergaardZDeriv a σ₀ z).im]

theorem westergaardStress_def (a σ₀ : ℝ) (z : ℂ) :
    westergaardStress a σ₀ z =
      !![(westergaardZ a σ₀ z).re - z.im * (westergaardZDeriv a σ₀ z).im,
         -z.im * (westergaardZDeriv a σ₀ z).re;
         -z.im * (westergaardZDeriv a σ₀ z).re,
         (westergaardZ a σ₀ z).re + z.im * (westergaardZDeriv a σ₀ z).im] := by rfl

@[simp, grind =]
theorem westergaardStress_apply_zero_zero (a σ₀ : ℝ) (z : ℂ) :
    westergaardStress a σ₀ z 0 0 =
      (westergaardZ a σ₀ z).re - z.im * (westergaardZDeriv a σ₀ z).im := by rfl

@[simp, grind =]
theorem westergaardStress_apply_zero_one (a σ₀ : ℝ) (z : ℂ) :
    westergaardStress a σ₀ z 0 1 = -z.im * (westergaardZDeriv a σ₀ z).re := by rfl

@[simp, grind =]
theorem westergaardStress_apply_one_zero (a σ₀ : ℝ) (z : ℂ) :
    westergaardStress a σ₀ z 1 0 = -z.im * (westergaardZDeriv a σ₀ z).re := by rfl

@[simp, grind =]
theorem westergaardStress_apply_one_one (a σ₀ : ℝ) (z : ℂ) :
    westergaardStress a σ₀ z 1 1 =
      (westergaardZ a σ₀ z).re + z.im * (westergaardZDeriv a σ₀ z).im := by rfl

/-- The Westergaard Cauchy stress tensor is symmetric everywhere. -/
theorem isSymm_westergaardStress (a σ₀ : ℝ) (z : ℂ) : (westergaardStress a σ₀ z).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Trace identity $\mathrm{tr} \sigma(z) = 2 \mathrm{Re} Z(z)$. -/
@[simp, grind =]
theorem trace_westergaardStress (a σ₀ : ℝ) (z : ℂ) :
    (westergaardStress a σ₀ z).trace = 2 * (westergaardZ a σ₀ z).re := by
  simp [Matrix.trace, Fin.sum_univ_two]; ring

/-- Crack-free reduction (`\ref{eq:farFieldStress}`): for $a = 0$ and $z \ne 0$,
$\sigma(z) = \sigma_0 I_2$. -/
@[simp, grind =]
theorem westergaardStress_zero_crack (σ₀ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    westergaardStress 0 σ₀ z = σ₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hz]

private lemma arg_div_tips_eq_sub {a : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : z ∉ crackSlit a) :
    Complex.arg ((z + (a : ℂ)) / (z - (a : ℂ))) =
      Complex.arg (z + (a : ℂ)) - Complex.arg (z - (a : ℂ)) := by
  rcases lt_trichotomy z.im 0 with h | him | h
  · exact Complex.arg_div_of_im_neg (by simpa) (by simpa)
  · have habs : a < |z.re| := by by_contra hle; exact hz ⟨him, not_lt.mp hle⟩
    rcases lt_or_gt_of_ne (fun hre : z.re = 0 ↦ by simp [hre] at habs; linarith) with hre | hre
    · rw [abs_of_neg hre] at habs
      have h1 : z + (a : ℂ) = ((z.re + a : ℝ) : ℂ) := Complex.ext rfl (by simpa)
      have h2 : z - (a : ℂ) = ((z.re - a : ℝ) : ℂ) := Complex.ext rfl (by simpa)
      have ha1 : (z + (a : ℂ)).arg = Real.pi := h1 ▸ Complex.arg_ofReal_of_neg (by linarith)
      have ha2 : (z - (a : ℂ)).arg = Real.pi := h2 ▸ Complex.arg_ofReal_of_neg (by linarith)
      rw [show (z + (a : ℂ)) / (z - (a : ℂ)) = (((z.re + a) / (z.re - a) : ℝ) : ℂ) by
          rw [h1, h2, Complex.ofReal_div], ha1, ha2, sub_self]
      exact Complex.arg_ofReal_of_nonneg (div_nonneg_of_nonpos (by linarith) (by linarith))
    · rw [abs_of_pos hre] at habs
      exact Complex.arg_div_of_re_pos (by simp; linarith) (by simp; linarith)
  · exact Complex.arg_div_of_im_pos (by simpa) (by simpa)

private lemma polar_form_of_ne_zero {w : ℂ} (hw : w ≠ 0) :
    w = (‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * I) := by
  rw [Complex.exp_arg_mul_I hw,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))]

private lemma complex_sqrt_polar {q : ℂ} (hq : q ≠ 0) :
    Complex.sqrt q = (Real.sqrt ‖q‖ : ℂ) * Complex.exp (((Complex.arg q / 2 : ℝ) : ℂ) * I) := by
  rw [Complex.sqrt, Complex.cpow_def_of_ne_zero hq, Complex.log,
    show ((Real.log ‖q‖ : ℂ) + (Complex.arg q : ℂ) * I) * 2⁻¹ =
      ((Real.log ‖q‖ / 2 : ℝ) : ℂ) + ((Complex.arg q / 2 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp, Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hq)]
  congr 1; congr 1; congr 2; ring

private lemma real_mul_sqrt_div {r₁ r₂ : ℝ} (hr1 : 0 < r₁) :
    r₁ * Real.sqrt (r₂ / r₁) = Real.sqrt (r₁ * r₂) := by
  rw [show r₁ * r₂ = r₁ ^ 2 * (r₂ / r₁) by field_simp [hr1.ne'],
    Real.sqrt_mul (sq_nonneg r₁), Real.sqrt_sq hr1.le]

private lemma westergaardSqrt_polar {a : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : z ∉ crackSlit a) :
    westergaardSqrt a z = (Real.sqrt (‖z - (a : ℂ)‖ * ‖z + (a : ℂ)‖) : ℂ) * Complex.exp
      ((((Complex.arg (z - (a : ℂ)) + Complex.arg (z + (a : ℂ))) / 2 : ℝ) : ℂ) * I) := by
  have hsub := sub_tip_ne_zero_of_not_mem_crackSlit ha hz
  have hadd := add_tip_ne_zero_of_not_mem_crackSlit ha hz
  rw [westergaardSqrt_def, complex_sqrt_polar (div_ne_zero hadd hsub), norm_div,
    arg_div_tips_eq_sub ha hz]
  conv_lhs => arg 1; rw [polar_form_of_ne_zero hsub]
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul, real_mul_sqrt_div (norm_pos_iff.mpr hsub),
    ← Complex.exp_add]
  congr 3; push_cast; ring

/-- Exact equivalence (`\ref{rSE8Tn}`, `\ref{eq:analyticalStressx}`–`\ref{eq:analyticalStressxy}`)
between the complex Westergaard stress tensor and the polar trigonometric formulas in terms of
$r = |z|$, $\theta = \arg z$, $r_1 = |z - a|$, $\theta_1 = \arg(z - a)$, $r_2 = |z + a|$, and
$\theta_2 = \arg(z + a)$ across $\mathbb{C} \setminus [-a, a]$ (`reference.eps`). -/
theorem westergaardStress_polar_eq {a : ℝ} (ha : 0 ≤ a) (σ₀ : ℝ) {z : ℂ}
    (hz : z ∉ crackSlit a) (hz0 : z ≠ 0) :
    let r := ‖z‖; let θ := Complex.arg z
    let r₁ := ‖z - (a : ℂ)‖; let θ₁ := Complex.arg (z - (a : ℂ))
    let r₂ := ‖z + (a : ℂ)‖; let θ₂ := Complex.arg (z + (a : ℂ))
    westergaardStress a σ₀ z 0 0 =
      σ₀ * (r / Real.sqrt (r₁ * r₂)) *
        (Real.cos (θ - (1 / 2) * θ₁ - (1 / 2) * θ₂) -
          (a ^ 2 / (r₁ * r₂)) * Real.sin θ * Real.sin ((3 / 2) * (θ₁ + θ₂))) ∧
    westergaardStress a σ₀ z 1 1 =
      σ₀ * (r / Real.sqrt (r₁ * r₂)) *
        (Real.cos (θ - (1 / 2) * θ₁ - (1 / 2) * θ₂) +
          (a ^ 2 / (r₁ * r₂)) * Real.sin θ * Real.sin ((3 / 2) * (θ₁ + θ₂))) ∧
    westergaardStress a σ₀ z 0 1 =
      σ₀ * (r / Real.sqrt (r₁ * r₂)) *
        ((a ^ 2 / (r₁ * r₂)) * Real.sin θ * Real.cos ((3 / 2) * (θ₁ + θ₂))) := by
  dsimp only; set r := ‖z‖; set θ := Complex.arg z; set r₁ := ‖z - (a : ℂ)‖
  set θ₁ := Complex.arg (z - (a : ℂ)); set r₂ := ‖z + (a : ℂ)‖; set θ₂ := Complex.arg (z + (a : ℂ))
  have hr12 : 0 < r₁ * r₂ := mul_pos (norm_pos_iff.mpr (sub_tip_ne_zero_of_not_mem_crackSlit ha hz))
    (norm_pos_iff.mpr (add_tip_ne_zero_of_not_mem_crackSlit ha hz))
  have hs12 : Real.sqrt (r₁ * r₂) ≠ 0 := Real.sqrt_ne_zero'.mpr hr12
  have hg := westergaardSqrt_polar ha hz
  have hZ : westergaardZ a σ₀ z = ((σ₀ * (r / Real.sqrt (r₁ * r₂)) : ℝ) : ℂ) *
      Complex.exp (((θ - (1 / 2) * θ₁ - (1 / 2) * θ₂ : ℝ) : ℂ) * I) := by
    rw [westergaardZ_def, hg]; conv_lhs => arg 1; arg 2; rw [polar_form_of_ne_zero hz0]
    rw [show (σ₀ : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) /
        ((Real.sqrt (r₁ * r₂) : ℂ) * Complex.exp ((((θ₁ + θ₂) / 2 : ℝ) : ℂ) * I)) =
        ((σ₀ * (r / Real.sqrt (r₁ * r₂)) : ℝ) : ℂ) *
          (Complex.exp ((θ : ℂ) * I) / Complex.exp ((((θ₁ + θ₂) / 2 : ℝ) : ℂ) * I)) by
        push_cast; ring, ← Complex.exp_sub]
    congr 3; push_cast; ring
  have hZ' : westergaardZDeriv a σ₀ z =
      ((-σ₀ * a ^ 2 / (Real.sqrt (r₁ * r₂) * (r₁ * r₂)) : ℝ) : ℂ) *
        Complex.exp (((-((3 / 2) * (θ₁ + θ₂)) : ℝ) : ℂ) * I) := by
    have hsq3 : (Real.sqrt (r₁ * r₂) : ℂ) ^ 3 = ((Real.sqrt (r₁ * r₂) * (r₁ * r₂) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, show Real.sqrt (r₁ * r₂) ^ 3 =
        Real.sqrt (r₁ * r₂) * Real.sqrt (r₁ * r₂) ^ 2 by ring, Real.sq_sqrt hr12.le]
    rw [westergaardZDeriv_def, hg, mul_pow, ← Complex.exp_nat_mul, div_eq_mul_inv, mul_inv,
      ← Complex.exp_neg, hsq3, show Complex.exp (-((3 : ℕ) * ((((θ₁ + θ₂) / 2 : ℝ) : ℂ) * I))) =
        Complex.exp (((-((3 / 2) * (θ₁ + θ₂)) : ℝ) : ℂ) * I) by congr 1; push_cast; ring]
    push_cast; ring
  have hZre : (westergaardZ a σ₀ z).re =
      σ₀ * (r / Real.sqrt (r₁ * r₂)) * Real.cos (θ - (1 / 2) * θ₁ - (1 / 2) * θ₂) := by
    rw [hZ, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hZ're : (westergaardZDeriv a σ₀ z).re =
      (-σ₀ * a ^ 2 / (Real.sqrt (r₁ * r₂) * (r₁ * r₂))) * Real.cos ((3 / 2) * (θ₁ + θ₂)) := by
    rw [hZ', Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hZ'im : (westergaardZDeriv a σ₀ z).im =
      (σ₀ * a ^ 2 / (Real.sqrt (r₁ * r₂) * (r₁ * r₂))) * Real.sin ((3 / 2) * (θ₁ + θ₂)) := by
    rw [hZ', Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg]; ring
  have hy : z.im = r * Real.sin θ := (Complex.norm_mul_sin_arg z).symm
  refine ⟨?_, ?_, ?_⟩ <;> simp only [westergaardStress_apply_zero_zero,
    westergaardStress_apply_one_one, westergaardStress_apply_zero_one, hZre, hZ're, hZ'im, hy] <;>
    field_simp [hs12, hr12.ne']

/-- Cauchy–Riemann partial derivatives in $x_1 = \mathrm{Re}\, z$ of a complex-differentiable
function. -/
theorem holomorphic_partial_x1 {f : ℂ → ℂ} {f' : ℂ} {z : ℂ} (hf : HasDerivAt f f' z) :
    HasDerivAt (fun x : ℝ ↦ (f ⟨x, z.im⟩).re) f'.re z.re ∧
    HasDerivAt (fun x : ℝ ↦ (f ⟨x, z.im⟩).im) f'.im z.re := by
  have hs : HasDerivAt (fun x : ℝ ↦ f ⟨x, z.im⟩) f' z.re := by
    simpa using (hf.hasFDerivAt.restrictScalars ℝ).hasDerivAt_re_slice
  exact ⟨Complex.reCLM.hasFDerivAt.comp_hasDerivAt z.re hs,
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt z.re hs⟩

/-- Cauchy–Riemann partial derivatives in $x_2 = \mathrm{Im}\, z$ of a complex-differentiable
function. -/
theorem holomorphic_partial_x2 {f : ℂ → ℂ} {f' : ℂ} {z : ℂ} (hf : HasDerivAt f f' z) :
    HasDerivAt (fun y : ℝ ↦ (f ⟨z.re, y⟩).re) (-f'.im) z.im ∧
    HasDerivAt (fun y : ℝ ↦ (f ⟨z.re, y⟩).im) f'.re z.im := by
  have hs : HasDerivAt (fun y : ℝ ↦ f ⟨z.re, y⟩) (f' * I) z.im := by
    simpa [mul_comm] using (hf.hasFDerivAt.restrictScalars ℝ).hasDerivAt_im_slice
  exact ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivAt z.im hs).congr_deriv (by simp [Complex.mul_re]),
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt z.im hs).congr_deriv (by simp [Complex.mul_im])⟩

/-- Pointwise elastostatic Cauchy equilibrium equations
$\partial \sigma_{11}/\partial x_1 + \partial \sigma_{12}/\partial x_2 = 0$ and
$\partial \sigma_{12}/\partial x_1 + \partial \sigma_{22}/\partial x_2 = 0$
for the Westergaard stress field everywhere on $\mathbb{C} \setminus [-a, a]$. -/
theorem westergaardStress_equilibrium {a : ℝ} (ha : 0 ≤ a) (σ₀ : ℝ) {z : ℂ}
    (hz : z ∉ crackSlit a) :
    deriv (fun x : ℝ ↦ westergaardStress a σ₀ ⟨x, z.im⟩ 0 0) z.re +
      deriv (fun y : ℝ ↦ westergaardStress a σ₀ ⟨z.re, y⟩ 0 1) z.im = 0 ∧
    deriv (fun x : ℝ ↦ westergaardStress a σ₀ ⟨x, z.im⟩ 1 0) z.re +
      deriv (fun y : ℝ ↦ westergaardStress a σ₀ ⟨z.re, y⟩ 1 1) z.im = 0 := by
  obtain ⟨hZ1, _⟩ := holomorphic_partial_x1 (hasDerivAt_westergaardZ ha σ₀ hz)
  obtain ⟨hZ2, _⟩ := holomorphic_partial_x2 (hasDerivAt_westergaardZ ha σ₀ hz)
  obtain ⟨hZ'1r, hZ'1i⟩ := holomorphic_partial_x1 (hasDerivAt_westergaardZDeriv ha σ₀ hz)
  obtain ⟨hZ'2r, hZ'2i⟩ := holomorphic_partial_x2 (hasDerivAt_westergaardZDeriv ha σ₀ hz)
  have hd11 := hZ1.fun_sub (hZ'1i.const_mul z.im)
  have hd12 : HasDerivAt (fun y : ℝ ↦ (-y) * (westergaardZDeriv a σ₀ ⟨z.re, y⟩).re) _ z.im :=
    ((hasDerivAt_id z.im).fun_neg).fun_mul hZ'2r
  have hd21 := hZ'1r.const_mul (-z.im)
  have hd22 : HasDerivAt (fun y : ℝ ↦
      (westergaardZ a σ₀ ⟨z.re, y⟩).re + y * (westergaardZDeriv a σ₀ ⟨z.re, y⟩).im) _ z.im :=
    hZ2.fun_add ((hasDerivAt_id z.im).fun_mul hZ'2i)
  simp only [westergaardStress_apply_zero_zero, westergaardStress_apply_zero_one,
    westergaardStress_apply_one_zero, westergaardStress_apply_one_one]
  rw [hd11.deriv, hd12.deriv, hd21.deriv, hd22.deriv]; simp only [id_eq]; exact ⟨by ring, by ring⟩

/-- Traction-free crack flanks (`\ref{rSE8Tn}`): for $|x_1| < a$, $\sigma_{22}, \sigma_{12} \to 0$
as $x_2 \to 0$. -/
theorem tendsto_westergaardStress_crackFlank {a x : ℝ} (hx : |x| < a) (σ₀ : ℝ) :
    Tendsto (fun y : ℝ ↦ westergaardStress a σ₀ ((x : ℂ) + (y : ℂ) * I) 1 1) (𝓝 0) (𝓝 0) ∧
    Tendsto (fun y : ℝ ↦ westergaardStress a σ₀ ((x : ℂ) + (y : ℂ) * I) 0 1) (𝓝 0) (𝓝 0) := by
  let zOf : ℝ → ℂ := fun y ↦ (x : ℂ) + (y : ℂ) * I
  have hzne : ∀ y : ℝ, zOf y ≠ (a : ℂ) := fun y h ↦ by
    have hre := congrArg Complex.re h; simp [zOf] at hre; linarith [(abs_lt.mp hx).2]
  have ha2x2 : 0 < a ^ 2 - x ^ 2 := by nlinarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
  have hdiff0 : zOf 0 ^ 2 - (a : ℂ) ^ 2 = ((x ^ 2 - a ^ 2 : ℝ) : ℂ) := by
    simp only [zOf, Complex.ofReal_zero, zero_mul, add_zero]; push_cast; ring
  have hval : ‖zOf 0 ^ 2 - (a : ℂ) ^ 2‖ = a ^ 2 - x ^ 2 := by
    rw [hdiff0, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; ring
  have hnorm_sq_lim :
      Tendsto (fun y : ℝ ↦ ‖westergaardSqrt a (zOf y)‖ ^ 2) (𝓝 0) (𝓝 (a ^ 2 - x ^ 2)) := by
    simpa only [← norm_pow, westergaardSqrt_sq (hzne _), hval] using
      (by fun_prop : Continuous fun y : ℝ ↦ ‖zOf y ^ 2 - (a : ℂ) ^ 2‖).tendsto 0
  have hg_norm_lim :
      Tendsto (fun y : ℝ ↦ ‖westergaardSqrt a (zOf y)‖) (𝓝 0) (𝓝 (Real.sqrt (a ^ 2 - x ^ 2))) :=
    ((Real.continuous_sqrt.tendsto (a ^ 2 - x ^ 2)).comp hnorm_sq_lim).congr
      fun y ↦ Real.sqrt_sq (norm_nonneg _)
  have hg_re_lim : Tendsto (fun y : ℝ ↦ (westergaardSqrt a (zOf y)).re) (𝓝 0) (𝓝 0) := by
    have hg_re_sq : ∀ y : ℝ, 2 * (westergaardSqrt a (zOf y)).re ^ 2 =
        ‖zOf y ^ 2 - (a : ℂ) ^ 2‖ + (zOf y ^ 2 - (a : ℂ) ^ 2).re := fun y ↦ by
      set w := westergaardSqrt a (zOf y)
      rw [← westergaardSqrt_sq (hzne y), norm_pow, Complex.sq_norm, Complex.normSq_apply,
        show (w ^ 2).re = w.re ^ 2 - w.im ^ 2 by simp [sq, Complex.mul_re]]; ring
    have hsq0 : Tendsto (fun y : ℝ ↦ (westergaardSqrt a (zOf y)).re ^ 2) (𝓝 0) (𝓝 0) := by
      have h2 : Tendsto (fun y : ℝ ↦ 2 * (westergaardSqrt a (zOf y)).re ^ 2) (𝓝 0) (𝓝 0) := by
        have hval2 : ‖zOf 0 ^ 2 - (a : ℂ) ^ 2‖ + (zOf 0 ^ 2 - (a : ℂ) ^ 2).re = 0 := by
          rw [hval, hdiff0, Complex.ofReal_re]; ring
        simpa only [hg_re_sq, hval2] using (by fun_prop : Continuous
          fun y : ℝ ↦ ‖zOf y ^ 2 - (a : ℂ) ^ 2‖ + (zOf y ^ 2 - (a : ℂ) ^ 2).re).tendsto 0
      convert h2.const_mul (1 / 2 : ℝ) using 1 <;> [ext y; norm_num]; ring
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp hsq0; rw [Real.sqrt_zero] at hcomp
    exact hcomp.congr fun y ↦ by dsimp only [Function.comp_apply]; rw [Real.sqrt_sq_eq_abs]; rfl
  have hy_im_lim : Tendsto (fun y : ℝ ↦ y * (westergaardSqrt a (zOf y)).im) (𝓝 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_)
      (by simpa [mul_zero] using (continuous_abs.tendsto (0 : ℝ)).mul hg_norm_lim)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (abs_nonneg y)
  have hZ_re_lim : Tendsto (fun y : ℝ ↦ (westergaardZ a σ₀ (zOf y)).re) (𝓝 0) (𝓝 0) := by
    simp_rw [fun y : ℝ ↦ show (westergaardZ a σ₀ (zOf y)).re =
        σ₀ * (x * (westergaardSqrt a (zOf y)).re + y * (westergaardSqrt a (zOf y)).im) /
          ‖westergaardSqrt a (zOf y)‖ ^ 2 by
      rw [westergaardZ_def, div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.re_mul_ofReal,
        Complex.normSq_eq_norm_sq, div_eq_mul_inv]
      congr 1; simp [zOf, Complex.mul_re, Complex.mul_im]; ring]
    have hdiv := (((hg_re_lim.const_mul x).add hy_im_lim).const_mul σ₀).div hnorm_sq_lim ha2x2.ne'
    rwa [show σ₀ * (x * 0 + 0) / (a ^ 2 - x ^ 2) = 0 by ring] at hdiv
  have hZ'_norm_lim : Tendsto (fun y : ℝ ↦ ‖westergaardZDeriv a σ₀ (zOf y)‖) (𝓝 0)
      (𝓝 (|σ₀| * a ^ 2 / Real.sqrt (a ^ 2 - x ^ 2) ^ 3)) := by
    rw [show (fun y : ℝ ↦ ‖westergaardZDeriv a σ₀ (zOf y)‖) =
      fun y : ℝ ↦ |σ₀| * a ^ 2 / ‖westergaardSqrt a (zOf y)‖ ^ 3 by
        ext y; simp [westergaardZDeriv_def, norm_pow]]
    exact tendsto_const_nhds.div (hg_norm_lim.pow 3) (pow_ne_zero 3 (Real.sqrt_ne_zero'.mpr ha2x2))
  have hyZ' (f : ℂ → ℝ) (hf : ∀ w : ℂ, |f w| ≤ ‖w‖) :
      Tendsto (fun y : ℝ ↦ (zOf y).im * f (westergaardZDeriv a σ₀ (zOf y))) (𝓝 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_)
      (by simpa [mul_zero] using (continuous_abs.tendsto (0 : ℝ)).mul hZ'_norm_lim)
    simp only [zOf, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hf _) (abs_nonneg y)
  refine ⟨?_, ?_⟩
  · simpa only [add_zero] using (hZ_re_lim.add (hyZ' Complex.im Complex.abs_im_le_norm)).congr
      fun y ↦ by rw [westergaardStress_apply_one_one]
  · simpa only [neg_zero] using (hyZ' Complex.re Complex.abs_re_le_norm).neg.congr
      fun y ↦ by rw [westergaardStress_apply_zero_one]; simp [zOf]

/-- Far-field equibiaxial limit (`\ref{eq:farFieldStress}`): as $|z| \to \infty$
(`Filter.cocompact ℂ`), $\sigma(z) \to \sigma_0 I_2$. -/
theorem tendsto_westergaardStress_cocompact (a σ₀ : ℝ) :
    Tendsto (westergaardStress a σ₀) (cocompact ℂ) (𝓝 (σ₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  have hinv : Tendsto (fun z : ℂ ↦ (1 : ℂ) / z) (cocompact ℂ) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      (tendsto_const_nhds.div_atTop tendsto_norm_cocompact_atTop).congr fun z ↦ by
        rw [norm_div, norm_one]
  have hshift (c : ℂ) : Tendsto (fun z : ℂ ↦ (z + c) / z) (cocompact ℂ) (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℂ))).add (hinv.const_mul c)
    rw [mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
    have hz0 : z ≠ 0 := hz; field_simp [hz0]
  have hsub : Tendsto (fun z : ℂ ↦ (z - (a : ℂ)) / z) (cocompact ℂ) (𝓝 1) := by
    simpa only [sub_eq_add_neg] using hshift (-(a : ℂ))
  have hratio : Tendsto (fun z : ℂ ↦ (z + (a : ℂ)) / (z - (a : ℂ))) (cocompact ℂ) (𝓝 1) := by
    have h1 := (hshift (a : ℂ)).div hsub one_ne_zero; rw [div_one] at h1
    refine h1.congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact,
      (isCompact_singleton (x := (a : ℂ))).compl_mem_cocompact] with z hz hza
    have hz0 : z ≠ 0 := hz; have hsub0 : z - (a : ℂ) ≠ 0 := sub_ne_zero.mpr hza
    simp only [Pi.div_apply]; field_simp [hz0, hsub0]
  have hg_div_z : Tendsto (fun z : ℂ ↦ westergaardSqrt a z / z) (cocompact ℂ) (𝓝 1) := by
    have hsqrt := (Complex.continuousAt_sqrt (Or.inl zero_le_one)).tendsto.comp hratio
    rw [show Complex.sqrt 1 = 1 by simp] at hsqrt
    have h1 := hsub.mul hsqrt; rw [mul_one] at h1
    exact h1.congr fun z ↦ by
      dsimp only [Function.comp_apply]; rw [westergaardSqrt_def, div_mul_eq_mul_div]
  have hZ_lim : Tendsto (westergaardZ a σ₀) (cocompact ℂ) (𝓝 (σ₀ : ℂ)) := by
    have h1 := (tendsto_const_nhds (x := (σ₀ : ℂ))).div hg_div_z one_ne_zero; rw [div_one] at h1
    exact h1.congr fun z ↦ by simp only [Pi.div_apply, westergaardZ_def, div_div_eq_mul_div]
  have hzZ'_lim : Tendsto (fun z : ℂ ↦ z * westergaardZDeriv a σ₀ z) (cocompact ℂ) (𝓝 0) := by
    have h1 := ((hinv.pow 2).const_mul (-(σ₀ : ℂ) * (a : ℂ) ^ 2)).div (hg_div_z.pow 3)
      (pow_ne_zero 3 one_ne_zero)
    rw [show (-(σ₀ : ℂ) * (a : ℂ) ^ 2 * 0 ^ 2 / 1 ^ 3 : ℂ) = 0 by norm_num] at h1
    refine h1.congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
    have hz0 : z ≠ 0 := hz; simp only [Pi.div_apply, westergaardZDeriv_def]; field_simp [hz0]
  have hyZ'_lim :
      Tendsto (fun z : ℂ ↦ (z.im : ℂ) * westergaardZDeriv a σ₀ z) (cocompact ℂ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun z ↦ ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp hzZ'_lim)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) (norm_nonneg _)
  have hZ_re := Complex.continuous_re.continuousAt.tendsto.comp hZ_lim
  have hyZ'_re := Complex.continuous_re.continuousAt.tendsto.comp hyZ'_lim
  have hyZ'_im := Complex.continuous_im.continuousAt.tendsto.comp hyZ'_lim
  let g : ℂ → Fin 2 → Fin 2 → ℝ := fun z i j ↦ westergaardStress a σ₀ z i j
  let L : Fin 2 → Fin 2 → ℝ := fun i j ↦ (σ₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j
  have hgL : Tendsto g (cocompact ℂ) (𝓝 L) := by
    rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
    fin_cases i <;> fin_cases j <;> dsimp only [g, L]
    · simpa [westergaardStress_apply_zero_zero] using hZ_re.sub hyZ'_im
    · simpa [westergaardStress_apply_zero_one] using hyZ'_re.neg
    · simpa [westergaardStress_apply_one_zero] using hyZ'_re.neg
    · simpa [westergaardStress_apply_one_one] using hZ_re.add hyZ'_im
  exact ((continuous_id : Continuous
    (Matrix.of : (Fin 2 → Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)).tendsto L).comp hgL

private lemma complex_sqrt_ofReal_mul {c : ℝ} (hc : 0 ≤ c) (q : ℂ) :
    Complex.sqrt ((c : ℂ) * q) = (Real.sqrt c : ℂ) * Complex.sqrt q := by
  rcases eq_or_lt_of_le hc with rfl | hpos; · simp
  rcases eq_or_ne q 0 with rfl | hq0; · simp
  have hcq : (c : ℂ) * q ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne') hq0
  rw [Complex.sqrt, Complex.sqrt, Complex.cpow_def_of_ne_zero hcq, Complex.cpow_def_of_ne_zero hq0,
    Complex.log, Complex.log, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc,
    Real.log_mul hpos.ne' (norm_ne_zero_iff.mpr hq0), Complex.arg_real_mul q hpos,
    show (((Real.log c + Real.log ‖q‖ : ℝ) : ℂ) + (q.arg : ℂ) * I) * 2⁻¹ =
      ((Real.log c / 2 : ℝ) : ℂ) + ((Real.log ‖q‖ : ℂ) + (q.arg : ℂ) * I) * 2⁻¹ by
      push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]
  congr 1; congr 2; ring

/-- Principal square root on nonnegative real numbers agrees with `Real.sqrt`. -/
theorem complex_sqrt_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  simpa using complex_sqrt_ofReal_mul hx (1 : ℂ)

/-- Mode-I $x_1$-reflection symmetry of the Westergaard complex potential:
at $z^* = -x_1 + i x_2 = -\overline{z}$, $\sqrt{(z^*)^2 - a^2} = -\overline{\sqrt{z^2 - a^2}}$. -/
theorem westergaardSqrt_reflect_re {a : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : z ∉ crackSlit a) :
    westergaardSqrt a (-starRingEnd ℂ z) = -starRingEnd ℂ (westergaardSqrt a z) := by
  have hsub := sub_tip_ne_zero_of_not_mem_crackSlit ha hz
  have hadd := add_tip_ne_zero_of_not_mem_crackSlit ha hz
  set q : ℂ := (z + a) / (z - a); have hq0 : q ≠ 0 := div_ne_zero hadd hsub
  have h1 : (-starRingEnd ℂ z) + a = -starRingEnd ℂ (z - a) := by simp [sub_eq_add_neg, add_comm]
  have h2 : (-starRingEnd ℂ z) - a = -starRingEnd ℂ (z + a) := by simp [sub_eq_add_neg, add_comm]
  have hratio : ((-starRingEnd ℂ z) + a) / ((-starRingEnd ℂ z) - a) =
      (((‖q‖ ^ 2)⁻¹ : ℝ) : ℂ) * q := by
    rw [h1, h2, neg_div_neg_eq, ← map_div₀,
      show starRingEnd ℂ ((z - a) / (z + a)) = (starRingEnd ℂ q)⁻¹ by rw [← map_inv₀, inv_div],
      Complex.ofReal_inv, show ((‖q‖ ^ 2 : ℝ) : ℂ) = q * starRingEnd ℂ q by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]]
    field_simp [hq0, star_ne_zero.mpr hq0]
  have hsq_q : Complex.sqrt q ^ 2 = q := Complex.sq_sqrt q
  have hn1 : ‖z - (a : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hsub
  have hn2 : ‖z + (a : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hadd
  refine mul_right_cancel₀ (westergaardSqrt_ne_zero ha hz) (Eq.trans
    (b := -((‖z - (a : ℂ)‖ * ‖z + (a : ℂ)‖ : ℝ) : ℂ)) ?_ (Eq.symm ?_))
  · rw [westergaardSqrt_def, westergaardSqrt_def, hratio,
      complex_sqrt_ofReal_mul (inv_nonneg.mpr (sq_nonneg ‖q‖)), Real.sqrt_inv,
      Real.sqrt_sq (norm_nonneg q), h2, Complex.ofReal_inv,
      show -starRingEnd ℂ (z + a) * ((‖q‖ : ℂ)⁻¹ * Complex.sqrt q) * ((z - a) * Complex.sqrt q) =
        -(‖q‖ : ℂ)⁻¹ * (starRingEnd ℂ (z + a) * ((z - a) * Complex.sqrt q ^ 2)) by ring,
      hsq_q, show (z - (a : ℂ)) * q = z + a by simp only [q]; field_simp [hsub],
      mul_comm (starRingEnd ℂ (z + a)), Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_div]
    push_cast; field_simp [hn1, hn2]
  · have hsqn : Complex.sqrt q * starRingEnd ℂ (Complex.sqrt q) =
        ((‖z + (a : ℂ)‖ / ‖z - (a : ℂ)‖ : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← norm_pow, hsq_q, norm_div]
    rw [westergaardSqrt_def, map_mul,
      show -(starRingEnd ℂ (z - a) * starRingEnd ℂ (Complex.sqrt q)) *
          ((z - a) * Complex.sqrt q) =
        -((z - a) * starRingEnd ℂ (z - a)) * (Complex.sqrt q * starRingEnd ℂ (Complex.sqrt q)) by
          ring, Complex.mul_conj, Complex.normSq_eq_norm_sq, hsqn]
    push_cast; field_simp [hn1]

/-- Reflection symmetry of the Westergaard Cauchy stress tensor under $x_1 \mapsto -x_1$. -/
theorem westergaardStress_reflect_re {a : ℝ} (ha : 0 ≤ a) (σ₀ : ℝ) {z : ℂ}
    (hz : z ∉ crackSlit a) :
    westergaardStress a σ₀ (-starRingEnd ℂ z) 0 0 = westergaardStress a σ₀ z 0 0 ∧
    westergaardStress a σ₀ (-starRingEnd ℂ z) 1 1 = westergaardStress a σ₀ z 1 1 ∧
    westergaardStress a σ₀ (-starRingEnd ℂ z) 0 1 = -westergaardStress a σ₀ z 0 1 := by
  have hg := westergaardSqrt_reflect_re ha hz
  have hZ : westergaardZ a σ₀ (-starRingEnd ℂ z) = starRingEnd ℂ (westergaardZ a σ₀ z) := by
    simp only [westergaardZ_def, hg, map_div₀, map_mul, Complex.conj_ofReal]; ring
  have hZ' : westergaardZDeriv a σ₀ (-starRingEnd ℂ z) =
      -starRingEnd ℂ (westergaardZDeriv a σ₀ z) := by
    simp only [westergaardZDeriv_def, hg, map_div₀, map_neg, map_mul, map_pow,
      Complex.conj_ofReal]; ring
  simp only [westergaardStress_apply_zero_zero, westergaardStress_apply_one_one,
    westergaardStress_apply_zero_one, hZ, hZ', Complex.neg_im, Complex.conj_im,
    Complex.neg_re, Complex.conj_re]
  exact ⟨by ring, by ring, by ring⟩

end WestergaardStressField

/-! ### 3. Far-Field Complex Branch Identity and Quantitative $O(1/R^k)$ Bounds -/

section FarFieldAsymptotics

private lemma re_pos_of_norm_sub_one_lt {q : ℂ} (hq : ‖q - 1‖ < 1) : 0 < q.re := by
  have hre := Complex.re_le_norm (1 - q)
  rw [norm_sub_rev] at hre; simp only [Complex.sub_re, Complex.one_re] at hre; linarith

private lemma eq_of_sq_eq_of_re_pos {x y : ℂ} (hsq : x ^ 2 = y ^ 2)
    (hx : 0 < x.re) (hy : 0 < y.re) : x = y := by
  rcases mul_eq_zero.mp (by linear_combination hsq : (x - y) * (x + y) = 0) with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · have hre := congrArg Complex.re hadd
    simp only [Complex.add_re, Complex.zero_re] at hre; linarith

/-- For $|a| < |z|$, the principal branch `westergaardSqrt a z` factors cleanly as
$z \sqrt{1 - a^2 / z^2}$. -/
theorem westergaardSqrt_eq_mul_sqrt_one_sub {a : ℝ} {z : ℂ} (hz : |a| < ‖z‖) :
    westergaardSqrt a z = z * Complex.sqrt (1 - (a : ℂ) ^ 2 / z ^ 2) := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (abs_nonneg a) hz)
  set w : ℂ := (a : ℂ) / z
  have hw : ‖w‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    exact (div_lt_one (norm_pos_iff.mpr hz0)).mpr hz
  have hw2_re : 0 < (1 - w ^ 2).re := re_pos_of_norm_sub_one_lt <| by
    rw [sub_sub_cancel_left, norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg w) hw two_ne_zero
  let g : ℝ → ℂ := fun t ↦ (1 - t * w) * Complex.sqrt ((1 + t * w) / (1 - t * w))
  have htw_lt : ∀ t ∈ Icc (0 : ℝ) 1, ‖(t : ℂ) * w‖ < 1 := fun t ht ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg w) ht.2) hw
  have hsub_ne : ∀ t ∈ Icc (0 : ℝ) 1, (1 : ℂ) - t * w ≠ 0 := fun t ht h0 ↦ by
    have hre : 0 < (1 - (t : ℂ) * w).re := re_pos_of_norm_sub_one_lt <| by
      rw [sub_sub_cancel_left, norm_neg]; exact htw_lt t ht
    rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  have hquot_re : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ((1 + t * w) / (1 - t * w)).re := fun t ht ↦ by
    set u := (t : ℂ) * w; have hu := htw_lt t ht
    have hre_num : ((1 + u) * starRingEnd ℂ (1 - u)).re = 1 - ‖u‖ ^ 2 := by
      rw [show (1 + u) * starRingEnd ℂ (1 - u) =
          1 - u * starRingEnd ℂ u + (u - starRingEnd ℂ u) by rw [map_sub, map_one]; ring,
        Complex.add_re, show (u - starRingEnd ℂ u).re = 0 by simp, add_zero, Complex.sub_re,
        Complex.one_re, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.normSq_eq_norm_sq, hre_num]
    simpa only [mul_zero, sub_zero] using mul_pos (by nlinarith [norm_nonneg u] : 0 < 1 - ‖u‖ ^ 2)
      (inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr (hsub_ne t ht))))
  have hg_sq : ∀ t ∈ Icc (0 : ℝ) 1, g t ^ 2 = 1 - ((t : ℂ) * w) ^ 2 := fun t ht ↦ by
    dsimp only [g]; rw [mul_pow, Complex.sq_sqrt]; field_simp [hsub_ne t ht]; ring
  have hg_re_ne : ∀ t ∈ Icc (0 : ℝ) 1, (g t).re ≠ 0 := fun t ht hre0 ↦ by
    have hsq_re : (g t ^ 2).re = (g t).re ^ 2 - (g t).im ^ 2 := by simp [sq, Complex.mul_re]
    have h1t_re : 0 < (1 - ((t : ℂ) * w) ^ 2).re := re_pos_of_norm_sub_one_lt <| by
      rw [sub_sub_cancel_left, norm_neg, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (htw_lt t ht) two_ne_zero
    rw [hg_sq t ht, hre0, zero_pow two_ne_zero, zero_sub] at hsq_re; linarith [sq_nonneg (g t).im]
  have hg_cont : ContinuousOn (fun t : ℝ ↦ (g t).re) (Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn <| ContinuousOn.mul
      (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousOn <|
      ContinuousOn.comp (t := {q : ℂ | 0 < q.re}) (g := Complex.sqrt)
        (fun _ hq ↦ (Complex.continuousAt_sqrt (Or.inl (le_of_lt hq))).continuousWithinAt)
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn.div
          (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousOn
          hsub_ne) hquot_re
  have hg1_pos : 0 < (g 1).re := by
    by_contra hle
    obtain ⟨t, ht, hgt0⟩ := intermediate_value_Icc' zero_le_one hg_cont ⟨not_lt.mp hle, by simp [g]⟩
    exact hg_re_ne t ht hgt0
  have hg1_eq : g 1 = Complex.sqrt (1 - w ^ 2) :=
    eq_of_sq_eq_of_re_pos (by rw [hg_sq 1 ⟨zero_le_one, le_rfl⟩, Complex.sq_sqrt]; simp)
      hg1_pos ((Complex.sqrt_re_pos_iff _).mpr (Or.inl hw2_re))
  have hg1_orig : z * g 1 = westergaardSqrt a z := by
    dsimp only [g]
    rw [← mul_assoc, show z * (1 - (1 : ℝ) * w) = z - a by
        simp only [w, Complex.ofReal_one, one_mul, mul_sub, mul_one, mul_div_cancel₀ _ hz0],
      show (1 + (1 : ℝ) * w) / (1 - (1 : ℝ) * w) = (z + a) / (z - a) by
        simp only [w, Complex.ofReal_one, one_mul]; field_simp [hz0], westergaardSqrt_def]
  rw [← hg1_orig, hg1_eq, show (1 : ℂ) - w ^ 2 = 1 - (a : ℂ) ^ 2 / z ^ 2 by simp [w, div_pow]]

private lemma far_field_u_bound {a : ℝ} {z : ℂ} (hz0 : 0 < ‖z‖) (hza : 2 * |a| ≤ ‖z‖) :
    ‖(a : ℂ) ^ 2 / z ^ 2‖ ≤ 1 / 4 := by
  rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    div_le_div_iff₀ (sq_pos_of_pos hz0) (by norm_num)]
  nlinarith [sq_abs a, abs_nonneg a]

private lemma far_field_sqrt_bounds {u : ℂ} (hu : ‖u‖ ≤ 1 / 4) :
    let s := Complex.sqrt (1 - u)
    1 / 2 ≤ ‖s‖ ∧ ‖s‖ ≤ 7 / 6 ∧ 3 / 5 ≤ ‖s ^ 3‖ ∧
      ‖s - 1‖ ≤ 2 / 3 * ‖u‖ ∧ ‖s - (1 - u / 2)‖ ≤ ‖u‖ ^ 2 / 4 := by
  dsimp only; set s := Complex.sqrt (1 - u); have hs_sq : s ^ 2 = 1 - u := Complex.sq_sqrt (1 - u)
  have hs_nsq : ‖s‖ ^ 2 = ‖1 - u‖ := by rw [← norm_pow, hs_sq]
  have h1u_ge : 3 / 4 ≤ ‖1 - u‖ := by
    have := norm_sub_norm_le (1 : ℂ) u; rw [norm_one] at this; linarith
  have h1u_le : ‖1 - u‖ ≤ 5 / 4 := by
    have := norm_add_le (1 : ℂ) (-u); rw [norm_neg, norm_one] at this; rw [sub_eq_add_neg]; linarith
  have hs_norm : 1 / 2 ≤ ‖s‖ := by nlinarith [norm_nonneg s]
  have hs_le : ‖s‖ ≤ 7 / 6 := by nlinarith [norm_nonneg s]
  have hs3 : 3 / 5 ≤ ‖s ^ 3‖ := by rw [norm_pow]; nlinarith [norm_nonneg s]
  have hs_re : 1 / 2 ≤ s.re := by
    have h1u_re : 3 / 4 ≤ (1 - u).re := by
      have := Complex.re_le_norm u; simp only [Complex.sub_re, Complex.one_re]; linarith
    have hre : s.re ^ 2 - s.im ^ 2 = (1 - u).re := by
      simpa [sq, Complex.mul_re] using congrArg Complex.re hs_sq
    have h1 : 2 * s.re ^ 2 = ‖s‖ ^ 2 + (s.re ^ 2 - s.im ^ 2) := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hs_nsq, hre] at h1; nlinarith [Complex.sqrt_re_nonneg (1 - u), sq_nonneg (s.re - 1 / 2)]
  have hs_sub1 : ‖s - 1‖ ≤ 2 / 3 * ‖u‖ := by
    have hs_add1 : 3 / 2 ≤ ‖s + 1‖ := by
      have := Complex.re_le_norm (s + 1)
      simp only [Complex.add_re, Complex.one_re] at this; linarith
    have h := congrArg (‖·‖) (show (s - 1) * (s + 1) = -u by linear_combination hs_sq)
    rw [norm_mul, norm_neg] at h; nlinarith [norm_nonneg (s - 1)]
  have hs_sub_approx : ‖s - (1 - u / 2)‖ ≤ ‖u‖ ^ 2 / 4 := by
    have hs_add_approx : 1 ≤ ‖s + (1 - u / 2)‖ := by
      have := Complex.re_le_norm (s + (1 - u / 2)); have := Complex.re_le_norm (u / 2)
      have : ‖u / 2‖ ≤ 1 / 8 := by rw [norm_div, Complex.norm_ofNat]; linarith
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re] at *; linarith
    have h := congrArg (‖·‖)
      (show (s - (1 - u / 2)) * (s + (1 - u / 2)) = -(u ^ 2 / 4) by linear_combination hs_sq)
    rw [norm_mul, norm_neg, norm_div, norm_pow, Complex.norm_ofNat] at h
    nlinarith [norm_nonneg (s - (1 - u / 2))]
  exact ⟨hs_norm, hs_le, hs3, hs_sub1, hs_sub_approx⟩

private lemma u_norm_eq (a : ℝ) (z : ℂ) : ‖(a : ℂ) ^ 2 / z ^ 2‖ = a ^ 2 / ‖z‖ ^ 2 := by
  simp [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Quantitative far-field expansion bound for `westergaardSqrt`:
$|\sqrt{z^2 - a^2} - (z - a^2 / (2z))| \le a^4 / |z|^3$ for $0 < |z|$ and $2|a| \le |z|$. -/
theorem norm_westergaardSqrt_sub_approx_le {a : ℝ} {z : ℂ} (hz0 : 0 < ‖z‖)
    (hza : 2 * |a| ≤ ‖z‖) :
    ‖westergaardSqrt a z - (z - (a : ℂ) ^ 2 / (2 * z))‖ ≤ a ^ 4 / ‖z‖ ^ 3 := by
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz0
  set u : ℂ := (a : ℂ) ^ 2 / z ^ 2
  obtain ⟨_, _, _, _, hs_sub⟩ := far_field_sqrt_bounds (far_field_u_bound hz0 hza)
  rw [show westergaardSqrt a z - (z - (a : ℂ) ^ 2 / (2 * z)) =
      z * (Complex.sqrt (1 - u) - (1 - u / 2)) by
      rw [westergaardSqrt_eq_mul_sqrt_one_sub (by linarith [abs_nonneg a])]
      simp only [u]; field_simp [hz_ne], norm_mul]
  calc ‖z‖ * ‖Complex.sqrt (1 - u) - (1 - u / 2)‖ ≤ ‖z‖ * (‖u‖ ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left hs_sub (norm_nonneg z)
    _ = a ^ 4 / (4 * ‖z‖ ^ 3) := by rw [u_norm_eq]; field_simp [hz0.ne']
    _ ≤ a ^ 4 / ‖z‖ ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hz0 3) (by linarith [pow_pos hz0 3])

/-- Quantitative far-field expansion bound for `westergaardZ`:
$|Z(z) - (\sigma_0 + \sigma_0 a^2 / (2 z^2))| \le 4 |\sigma_0| a^4 / |z|^4$ for $0 < |z|$ and
$2|a| \le |z|$. -/
theorem norm_westergaardZ_sub_approx_le {a : ℝ} (σ₀ : ℝ) {z : ℂ} (hz0 : 0 < ‖z‖)
    (hza : 2 * |a| ≤ ‖z‖) :
    ‖westergaardZ a σ₀ z - ((σ₀ : ℂ) + (σ₀ : ℂ) * (a : ℂ) ^ 2 / (2 * z ^ 2))‖ ≤
      4 * |σ₀| * a ^ 4 / ‖z‖ ^ 4 := by
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz0
  set u : ℂ := (a : ℂ) ^ 2 / z ^ 2; set s : ℂ := Complex.sqrt (1 - u)
  obtain ⟨hs_norm, _, _, hs_sub1, hs_sub⟩ := far_field_sqrt_bounds (far_field_u_bound hz0 hza)
  have hs0 : s ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [show westergaardZ a σ₀ z - ((σ₀ : ℂ) + (σ₀ : ℂ) * (a : ℂ) ^ 2 / (2 * z ^ 2)) =
      (σ₀ : ℂ) * (((1 - u / 2) - s) / s + u * (1 - s) / (2 * s)) by
      rw [westergaardZ_def, westergaardSqrt_eq_mul_sqrt_one_sub (by linarith [abs_nonneg a])]
      change (σ₀ : ℂ) * z / (z * s) - ((σ₀ : ℂ) + (σ₀ : ℂ) * (a : ℂ) ^ 2 / (2 * z ^ 2)) = _
      simp only [u]; field_simp [hz_ne, hs0]; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : ‖((1 - u / 2) - s) / s‖ ≤ ‖u‖ ^ 2 / 2 := by
    rw [norm_div, norm_sub_rev]
    exact (div_le_div₀ (by positivity) hs_sub (by positivity) hs_norm).trans_eq (by ring)
  have h2 : ‖u * (1 - s) / (2 * s)‖ ≤ ‖u‖ ^ 2 := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, norm_sub_rev]
    exact (show ‖u‖ * ‖s - 1‖ / (2 * ‖s‖) ≤ ‖u‖ * ‖u‖ / (2 * (1 / 2)) from
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg u]) (norm_nonneg u))
        (by positivity) (by linarith)).trans_eq (by ring)
  calc |σ₀| * ‖((1 - u / 2) - s) / s + u * (1 - s) / (2 * s)‖ ≤ |σ₀| * (4 * ‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (by linarith [norm_add_le (((1 - u / 2) - s) / s) (u * (1 - s) / (2 * s)), sq_nonneg ‖u‖])
          (abs_nonneg σ₀)
    _ = 4 * |σ₀| * a ^ 4 / ‖z‖ ^ 4 := by rw [u_norm_eq]; field_simp [hz0.ne']

/-- Quantitative far-field expansion bound for `westergaardZDeriv`:
$|Z'(z) - (-\sigma_0 a^2 / z^3)| \le 8 |\sigma_0| a^4 / |z|^5$ for $0 < |z|$ and $2|a| \le |z|$. -/
theorem norm_westergaardZDeriv_sub_approx_le {a : ℝ} (σ₀ : ℝ) {z : ℂ} (hz0 : 0 < ‖z‖)
    (hza : 2 * |a| ≤ ‖z‖) :
    ‖westergaardZDeriv a σ₀ z - (-(σ₀ : ℂ) * (a : ℂ) ^ 2 / z ^ 3)‖ ≤
      8 * |σ₀| * a ^ 4 / ‖z‖ ^ 5 := by
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz0
  set u : ℂ := (a : ℂ) ^ 2 / z ^ 2; set s : ℂ := Complex.sqrt (1 - u)
  obtain ⟨hs_norm, hs_le, hs3_ge, hs_sub1, _⟩ :=
    far_field_sqrt_bounds (far_field_u_bound hz0 hza)
  have hs0 : s ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [show westergaardZDeriv a σ₀ z - (-(σ₀ : ℂ) * (a : ℂ) ^ 2 / z ^ 3) =
      (-(σ₀ : ℂ) * u / z) * ((1 - s ^ 3) / s ^ 3) by
      rw [westergaardZDeriv_def, westergaardSqrt_eq_mul_sqrt_one_sub (by linarith [abs_nonneg a])]
      change -(σ₀ : ℂ) * (a : ℂ) ^ 2 / (z * s) ^ 3 - -(σ₀ : ℂ) * (a : ℂ) ^ 2 / z ^ 3 = _
      simp only [u]; field_simp [hz_ne, hs0]; ring,
    norm_mul, norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have h1s3 : ‖1 - s ^ 3‖ ≤ 24 / 5 * ‖u‖ := by
    rw [show 1 - s ^ 3 = (1 - s) * (1 + s + s ^ 2) by ring, norm_mul, norm_sub_rev]
    have h1 := norm_add_le (1 + s) (s ^ 2); have h2 := norm_add_le (1 : ℂ) s
    rw [norm_one] at h2; rw [norm_pow] at h1
    have hpoly : ‖1 + s + s ^ 2‖ ≤ 1 + 7 / 6 + (7 / 6) ^ 2 := by nlinarith [norm_nonneg s]
    linarith [mul_le_mul hs_sub1 hpoly (norm_nonneg _) (by positivity), norm_nonneg u]
  have hfrac : ‖(1 - s ^ 3) / s ^ 3‖ ≤ 8 * ‖u‖ := by
    rw [norm_div]
    exact (div_le_div₀ (by positivity) h1s3 (by positivity) hs3_ge).trans_eq (by ring)
  calc |σ₀| * ‖u‖ / ‖z‖ * ‖(1 - s ^ 3) / s ^ 3‖ ≤ (|σ₀| * ‖u‖ / ‖z‖) * (8 * ‖u‖) :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = 8 * |σ₀| * a ^ 4 / ‖z‖ ^ 5 := by rw [u_norm_eq]; field_simp [hz0.ne']

end FarFieldAsymptotics

end Papers.arxiv_2101_12520
