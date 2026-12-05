module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mario DeFranco, "On Taylor series of zeros with general base function", arXiv:2103.07831 (v1),
https://arxiv.org/abs/2103.07831. Original paper copyright (c) 2021 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Analysis.Analytic.PartialDeriv
public import PaperLib.Geometry.Complex.RiemannDomain

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import TauCeti.Analysis.Complex.ImplicitFunction

/-!
# Riemann Surface for the Logarithm, Complex-Exponent Polynomials, and Implicit Zeros

Formalization of Section 1 of Mario DeFranco, *On Taylor series of zeros with general base
function* (`arXiv:2103.07831v1`, `main.tex`), constructing:

* The Riemann surface $L = \{(r, \theta, n) \mid r \in \mathbb{R}^+, \theta \in (-\pi, \pi],
  n \in \mathbb{Z}\}$ for the complex logarithm (`LogSurface`), together with its logarithmic
  coordinate `logVal`, complex power `cpow`, base projection `proj`, surface power `pow`, global
  bijection `logEquiv : LogSurface ≃ ℂ`, equivalence `equivExpRiemannDomain` to
  `Complex.ExpRiemannDomain (id : ℂ → ℂ)`, induced Hausdorff topology, global complex chart, and
  complex manifold structure `IsManifold 𝓘(ℂ, ℂ) n LogSurface`.
* Complex-exponent polynomials (`complexExponentPoly`), perturbed base functions
  (`perturbedBaseFun`), and base Taylor coefficients (`baseTaylorCoeff`) together with Taylor
  series convergence (`hasSum_baseTaylorCoeff`).
* Multi-index and ordered-multiset partial derivative operators (`partialDerivTuple`,
  `multisetCount`, `partialDerivMultiset`), algebraic/differential rules including the
  coordinate-multiplication identity `partialDerivMultiset_coord_mul`, and holomorphic implicit
  root existence (`exists_holomorphic_implicit_zero`).

## Main declarations

* `Papers.arxiv_2103_07831.LogSurface`, `LogSurface.logVal`, `LogSurface.cpow`,
  `LogSurface.proj`, `LogSurface.pow`, `LogSurface.logEquiv`, `LogSurface.equivExpRiemannDomain`,
  `LogSurface.logHomeomorph`, `LogSurface.instTopologicalSpace`, `LogSurface.instT2Space`,
  `LogSurface.instChartedSpace`, `LogSurface.instIsManifold`.
* `Papers.arxiv_2103_07831.complexExponentPoly`, `perturbedBaseFun`, `baseTaylorCoeff`,
  `hasSum_baseTaylorCoeff`.
* `Papers.arxiv_2103_07831.partialDerivTuple`, `multisetCount`, `partialDerivMultiset`,
  `partialDerivMultiset_cons`, `partialDerivMultiset_perm`, `partialDerivMultiset_add`,
  `partialDerivMultiset_smul`, `partialDerivMultiset_congr`, `partialDerivMultiset_coord_mul`,
  `exists_holomorphic_implicit_zero`.

## Source correspondence

* `main.tex` (`arXiv:2103.07831v1`):
  * Lines 82–89: `LogSurface`, `LogSurface.logVal`, `LogSurface.cpow`, `LogSurface.proj`,
    `LogSurface.pow`, `LogSurface.logEquiv`, `LogSurface.equivExpRiemannDomain`.
  * Definition `\ref{complex exponent poly}` (lines 91–105): `complexExponentPoly`.
  * Equation `\eqref{general base}` (lines 106–115): `baseTaylorCoeff`, `hasSum_baseTaylorCoeff`.
  * Equations `\eqref{zero}`, `\eqref{phi zero}` (lines 116–133): `perturbedBaseFun`,
    `exists_holomorphic_implicit_zero`.
  * Lines 135–155 and 240–255: `partialDerivTuple`, `multisetCount`, `partialDerivMultiset`, and
    partial derivative identities.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_07831

open Filter IsManifold Set Topology
open scoped ContDiff Manifold

/-! ### 1. The Riemann surface `LogSurface` for the logarithm -/

/-- The Riemann surface $L = \{(r, \theta, n) \mid r \in \mathbb{R}^+, \theta \in (-\pi, \pi],
n \in \mathbb{Z}\}$ for the complex logarithm. -/
@[ext]
structure LogSurface where
  /-- Radial coordinate $r \in \mathbb{R}^+$. -/
  r : ℝ
  /-- Principal angle coordinate $\theta \in (-\pi, \pi]$. -/
  θ : ℝ
  /-- Sheet index $n \in \mathbb{Z}$. -/
  n : ℤ
  /-- Strict positivity $0 < r$ of the radial coordinate. -/
  r_pos : 0 < r
  /-- Strict lower bound $-\pi < \theta$ on the angle coordinate. -/
  θ_gt_neg_pi : -Real.pi < θ
  /-- Upper bound $\theta \le \pi$ on the angle coordinate. -/
  θ_le_pi : θ ≤ Real.pi

namespace LogSurface

/-- Logarithmic coordinate $\ln r + i (\theta + 2\pi n)$ of a point on `LogSurface`. -/
noncomputable def logVal (z : LogSurface) : ℂ :=
  (Real.log z.r : ℂ) + Complex.I * ((z.θ : ℂ) + 2 * Real.pi * (z.n : ℂ))

/-- Definitional formula for `LogSurface.logVal`. -/
theorem logVal_def (z : LogSurface) :
    z.logVal = (Real.log z.r : ℂ) + Complex.I * ((z.θ : ℂ) + 2 * Real.pi * (z.n : ℂ)) :=
  rfl

@[simp, grind =]
theorem logVal_re (z : LogSurface) : z.logVal.re = Real.log z.r := by
  have him : ((z.θ : ℂ) + 2 * Real.pi * (z.n : ℂ)) =
      ((z.θ + 2 * Real.pi * (z.n : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [logVal_def, him, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, zero_mul, Complex.ofReal_im, mul_zero, sub_zero, add_zero]

@[simp, grind =]
theorem logVal_im (z : LogSurface) : z.logVal.im = z.θ + 2 * Real.pi * (z.n : ℝ) := by
  have him : ((z.θ : ℂ) + 2 * Real.pi * (z.n : ℂ)) =
      ((z.θ + 2 * Real.pi * (z.n : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [logVal_def, him, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul, zero_add]

/-- Complex power $z^\gamma = \exp(\gamma \cdot \mathrm{logVal}(z))$ for $z \in L$ and
$\gamma \in \mathbb{C}$. -/
noncomputable def cpow (z : LogSurface) (γ : ℂ) : ℂ :=
  Complex.exp (γ * z.logVal)

/-- Definitional formula for `LogSurface.cpow`. -/
theorem cpow_def (z : LogSurface) (γ : ℂ) : z.cpow γ = Complex.exp (γ * z.logVal) := rfl

/-- Base projection $z \mapsto z^1 \in \mathbb{C} \setminus \{0\}$ from `LogSurface` to
$\mathbb{C}$. -/
noncomputable def proj (z : LogSurface) : ℂ :=
  z.cpow 1

/-- Definitional formula for `LogSurface.proj`. -/
theorem proj_def (z : LogSurface) : z.proj = z.cpow 1 := rfl

/-- Relation between the base projection and the exponential of `logVal`. -/
theorem proj_eq_exp_logVal (z : LogSurface) : z.proj = Complex.exp z.logVal := by
  rw [proj_def, cpow_def, one_mul]

@[simp]
theorem proj_ne_zero (z : LogSurface) : z.proj ≠ 0 := by
  rw [proj_eq_exp_logVal]
  exact Complex.exp_ne_zero z.logVal

@[simp, grind =]
theorem cpow_zero (z : LogSurface) : z.cpow 0 = 1 := by
  rw [cpow_def, zero_mul, Complex.exp_zero]

@[simp, grind =]
theorem cpow_one (z : LogSurface) : z.cpow 1 = z.proj := rfl

/-- Exponential additivity of `LogSurface.cpow`:
$z^{\gamma_1 + \gamma_2} = z^{\gamma_1} z^{\gamma_2}$. -/
theorem cpow_add (z : LogSurface) (γ₁ γ₂ : ℂ) :
    z.cpow (γ₁ + γ₂) = z.cpow γ₁ * z.cpow γ₂ := by
  rw [cpow_def, cpow_def, cpow_def, add_mul, Complex.exp_add]

/-- Polar coordinate formula $z^1 = r e^{i \theta}$ for the base projection. -/
theorem proj_eq_polar (z : LogSurface) :
    z.proj = (z.r : ℂ) * Complex.exp ((z.θ : ℂ) * Complex.I) := by
  rw [proj_eq_exp_logVal, logVal_def, Complex.exp_add, ← Complex.ofReal_exp,
    Real.exp_log z.r_pos, mul_add, Complex.exp_add]
  have hper : Complex.exp (Complex.I * (2 * Real.pi * (z.n : ℂ))) = 1 := by
    rw [show Complex.I * (2 * Real.pi * (z.n : ℂ)) = (z.n : ℂ) * (2 * Real.pi * Complex.I) by
      ring]
    exact Complex.exp_int_mul_two_pi_mul_I z.n
  rw [hper, mul_one, mul_comm Complex.I (z.θ : ℂ)]

/-- Canonical bijection `LogSurface ≃ ℂ` given by the logarithmic coordinate `logVal`. -/
noncomputable def logEquiv : LogSurface ≃ ℂ where
  toFun := LogSurface.logVal
  invFun w :=
    let n : ℤ := ⌈(w.im - Real.pi) / (2 * Real.pi)⌉
    let θ : ℝ := w.im - 2 * Real.pi * (n : ℝ)
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hθ_le : θ ≤ Real.pi := by
      have h1 : (w.im - Real.pi) / (2 * Real.pi) ≤ (n : ℝ) := Int.le_ceil _
      have h2 : w.im - Real.pi ≤ 2 * Real.pi * (n : ℝ) := by
        calc w.im - Real.pi = (w.im - Real.pi) / (2 * Real.pi) * (2 * Real.pi) := by
              field_simp [h2pi.ne']
          _ ≤ (n : ℝ) * (2 * Real.pi) := mul_le_mul_of_nonneg_right h1 h2pi.le
          _ = 2 * Real.pi * (n : ℝ) := mul_comm _ _
      dsimp [θ]
      linarith
    have hθ_gt : -Real.pi < θ := by
      have h1 : (n : ℝ) < (w.im - Real.pi) / (2 * Real.pi) + 1 := Int.ceil_lt_add_one _
      have h2 : 2 * Real.pi * (n : ℝ) < w.im + Real.pi := by
        calc 2 * Real.pi * (n : ℝ) = (n : ℝ) * (2 * Real.pi) := mul_comm _ _
          _ < ((w.im - Real.pi) / (2 * Real.pi) + 1) * (2 * Real.pi) :=
            mul_lt_mul_of_pos_right h1 h2pi
          _ = w.im + Real.pi := by field_simp [h2pi.ne']; ring
      dsimp [θ]
      linarith
    { r := Real.exp w.re
      θ := θ
      n := n
      r_pos := Real.exp_pos w.re
      θ_gt_neg_pi := hθ_gt
      θ_le_pi := hθ_le }
  left_inv z := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hceil : ⌈(z.logVal.im - Real.pi) / (2 * Real.pi)⌉ = z.n := by
      rw [logVal_im, Int.ceil_eq_iff]
      have hdiv : (z.θ + 2 * Real.pi * (z.n : ℝ) - Real.pi) / (2 * Real.pi) =
          (z.θ - Real.pi) / (2 * Real.pi) + (z.n : ℝ) := by
        field_simp [h2pi.ne']
        ring
      rw [hdiv]
      constructor
      · have hlt : -1 < (z.θ - Real.pi) / (2 * Real.pi) := by
          rw [lt_div_iff₀ h2pi]
          linarith [z.θ_gt_neg_pi]
        linarith
      · have hle : (z.θ - Real.pi) / (2 * Real.pi) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr z.θ_le_pi) h2pi.le
        linarith
    apply LogSurface.ext
    · change Real.exp z.logVal.re = z.r
      rw [logVal_re, Real.exp_log z.r_pos]
    · change z.logVal.im - 2 * Real.pi * (⌈(z.logVal.im - Real.pi) / (2 * Real.pi)⌉ : ℝ) = z.θ
      rw [hceil, logVal_im]
      ring
    · exact hceil
  right_inv w := by
    apply Complex.ext
    · rw [logVal_re]
      exact Real.log_exp w.re
    · rw [logVal_im]
      dsimp only
      ring

@[simp, grind =]
theorem logEquiv_apply (z : LogSurface) : logEquiv z = z.logVal := rfl

@[simp, grind =]
theorem logVal_logEquiv_symm (w : ℂ) : (logEquiv.symm w).logVal = w :=
  logEquiv.apply_symm_apply w

@[simp]
theorem logEquiv_symm_logVal (z : LogSurface) : logEquiv.symm z.logVal = z :=
  logEquiv.symm_apply_apply z

/-- Injectivity of `LogSurface.logVal`. -/
theorem logVal_injective : Function.Injective LogSurface.logVal :=
  logEquiv.injective

/-- Surface exponentiation $z \mapsto z^c$ on `LogSurface`, scaling `logVal` by
$c \in \mathbb{C}$. -/
noncomputable def pow (z : LogSurface) (c : ℂ) : LogSurface :=
  logEquiv.symm (c * z.logVal)

/-- Definitional formula for `LogSurface.pow`. -/
theorem pow_def (z : LogSurface) (c : ℂ) : z.pow c = logEquiv.symm (c * z.logVal) := rfl

@[simp, grind =]
theorem pow_logVal (z : LogSurface) (c : ℂ) : (z.pow c).logVal = c * z.logVal :=
  logEquiv.apply_symm_apply (c * z.logVal)

@[simp, grind =]
theorem pow_cpow (z : LogSurface) (c δ : ℂ) : (z.pow c).cpow δ = z.cpow (c * δ) := by
  rw [cpow_def, pow_logVal, cpow_def]
  ring_nf

@[simp, grind =]
theorem pow_proj (z : LogSurface) (c : ℂ) : (z.pow c).proj = z.cpow c := by
  rw [proj_def, pow_cpow, mul_one]

/-- Canonical bijection between `LogSurface` and the exponential Riemann domain
`Complex.ExpRiemannDomain (id : ℂ → ℂ)`. -/
noncomputable def equivExpRiemannDomain :
    LogSurface ≃ Complex.ExpRiemannDomain (id : ℂ → ℂ) where
  toFun z := ⟨(z.proj, z.logVal), z.proj_eq_exp_logVal⟩
  invFun q := logEquiv.symm q.logVal
  left_inv z := by
    have hq : Complex.ExpRiemannDomain.logVal
        (⟨(z.proj, z.logVal), z.proj_eq_exp_logVal⟩ :
          Complex.ExpRiemannDomain (id : ℂ → ℂ)) = z.logVal :=
      Complex.ExpRiemannDomain.logVal_def _
    change logEquiv.symm (Complex.ExpRiemannDomain.logVal
      (⟨(z.proj, z.logVal), z.proj_eq_exp_logVal⟩ :
        Complex.ExpRiemannDomain (id : ℂ → ℂ))) = z
    rw [hq]
    exact logEquiv_symm_logVal z
  right_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · change (logEquiv.symm q.logVal).proj = q.1.1
      rw [proj_eq_exp_logVal, logVal_logEquiv_symm, q.exp_logVal, Complex.ExpRiemannDomain.proj_def]
      rfl
    · change (logEquiv.symm q.logVal).logVal = q.1.2
      rw [logVal_logEquiv_symm, Complex.ExpRiemannDomain.logVal_def]

@[simp, grind =]
theorem equivExpRiemannDomain_apply_proj (z : LogSurface) :
    (equivExpRiemannDomain z).proj = z.proj := rfl

@[simp, grind =]
theorem equivExpRiemannDomain_apply_logVal (z : LogSurface) :
    (equivExpRiemannDomain z).logVal = z.logVal := rfl

@[simp, grind =]
theorem equivExpRiemannDomain_symm_apply (q : Complex.ExpRiemannDomain (id : ℂ → ℂ)) :
    equivExpRiemannDomain.symm q = logEquiv.symm q.logVal := rfl

/-- Topology on `LogSurface` induced by the global logarithmic coordinate `logVal`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace LogSurface :=
  TopologicalSpace.induced LogSurface.logVal inferInstance

/-- `LogSurface.logVal` is a topological inducing map. -/
theorem isInducing_logVal : Topology.IsInducing LogSurface.logVal := ⟨rfl⟩

/-- `LogSurface.logVal` is a topological embedding. -/
theorem isEmbedding_logVal : Topology.IsEmbedding LogSurface.logVal :=
  ⟨isInducing_logVal, logVal_injective⟩

/-- `LogSurface` is a Hausdorff topological space. -/
instance instT2Space : T2Space LogSurface :=
  isEmbedding_logVal.t2Space

/-- Continuity of `LogSurface.logVal`. -/
@[continuity, fun_prop]
theorem continuous_logVal : Continuous LogSurface.logVal :=
  continuous_induced_dom

/-- Continuity of `LogSurface.proj`. -/
@[continuity, fun_prop]
theorem continuous_proj : Continuous LogSurface.proj := by
  have hfun : LogSurface.proj = fun z : LogSurface ↦ Complex.exp z.logVal :=
    funext proj_eq_exp_logVal
  rw [hfun]
  exact Complex.continuous_exp.comp continuous_logVal

/-- Continuity of `LogSurface.logEquiv.symm`. -/
@[continuity, fun_prop]
theorem continuous_logEquiv_symm : Continuous (logEquiv.symm : ℂ → LogSurface) := by
  rw [isInducing_logVal.continuous_iff]
  have hfun : (LogSurface.logVal ∘ (logEquiv.symm : ℂ → LogSurface)) = id :=
    funext logVal_logEquiv_symm
  rw [hfun]
  exact continuous_id

/-- Global homeomorphism `LogSurface ≃ₜ ℂ` given by `logVal`. -/
noncomputable def logHomeomorph : LogSurface ≃ₜ ℂ where
  toEquiv := logEquiv
  continuous_toFun := continuous_logVal
  continuous_invFun := continuous_logEquiv_symm

@[simp, grind =]
theorem logHomeomorph_apply (z : LogSurface) : logHomeomorph z = z.logVal := rfl

@[simp, grind =]
theorem logHomeomorph_symm_apply (w : ℂ) : logHomeomorph.symm w = logEquiv.symm w := rfl

/-- Global `ChartedSpace ℂ` structure on `LogSurface` induced by `logHomeomorph`. -/
@[instance_reducible]
noncomputable instance instChartedSpace : ChartedSpace ℂ LogSurface where
  atlas := {logHomeomorph.toOpenPartialHomeomorph}
  chartAt _ := logHomeomorph.toOpenPartialHomeomorph
  mem_chart_source _ := Set.mem_univ _
  chart_mem_atlas _ := Set.mem_singleton _

/-- `LogSurface` is a `C^n` complex manifold (for every `n : ℕ∞ω`, in particular `n = 1` and
`n = ω`). -/
instance instIsManifold {n : ℕ∞ω} : IsManifold 𝓘(ℂ, ℂ) n LogSurface :=
  isManifold_of_contDiffOn 𝓘(ℂ, ℂ) n LogSurface fun e e' he he' ↦ by
    obtain rfl : e = logHomeomorph.toOpenPartialHomeomorph := he
    obtain rfl : e' = logHomeomorph.toOpenPartialHomeomorph := he'
    refine contDiffOn_id.congr fun w _ ↦ ?_
    simp [logHomeomorph]

/-- Holomorphy of `LogSurface.logVal` as a map between complex manifolds. -/
theorem mdifferentiable_logVal : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) LogSurface.logVal := by
  intro z
  rw [mdifferentiableAt_iff]
  refine ⟨continuous_logVal.continuousAt, ?_⟩
  have hid : writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z LogSurface.logVal = id := by
    ext w
    change (logHomeomorph.symm w).logVal = w
    rw [logHomeomorph_symm_apply, logVal_logEquiv_symm]
  rw [hid]
  exact differentiableWithinAt_id

/-- Holomorphy of `LogSurface.proj` as a map between complex manifolds. -/
theorem mdifferentiable_proj : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) LogSurface.proj := by
  have hfun : LogSurface.proj = Complex.exp ∘ LogSurface.logVal :=
    funext proj_eq_exp_logVal
  rw [hfun]
  exact Complex.differentiable_exp.mdifferentiable.comp mdifferentiable_logVal

end LogSurface

/-! ### 2. Complex-exponent polynomials and base function setup -/

/-- Complex-exponent polynomial $\sum_{i=1}^d a_i z^{\gamma_i}$ on `LogSurface`. -/
noncomputable def complexExponentPoly {d : ℕ} (a γ : Fin d → ℂ) (z : LogSurface) : ℂ :=
  ∑ i : Fin d, a i * z.cpow (γ i)

/-- Definitional formula for `complexExponentPoly`. -/
theorem complexExponentPoly_def {d : ℕ} (a γ : Fin d → ℂ) (z : LogSurface) :
    complexExponentPoly a γ z = ∑ i : Fin d, a i * z.cpow (γ i) := rfl

@[simp, grind =]
theorem complexExponentPoly_zero_coeffs {d : ℕ} (γ : Fin d → ℂ) (z : LogSurface) :
    complexExponentPoly (0 : Fin d → ℂ) γ z = 0 := by
  simp [complexExponentPoly_def]

/-- Perturbed base function $f(z; \mathbf{a}, \boldsymbol{\gamma}, g) = g(z^1) +
\sum_{i=1}^d a_i z^{\gamma_i}$ on `LogSurface`. -/
noncomputable def perturbedBaseFun {d : ℕ} (g : ℂ → ℂ) (a γ : Fin d → ℂ) (z : LogSurface) : ℂ :=
  g z.proj + complexExponentPoly a γ z

/-- Definitional formula for `perturbedBaseFun`. -/
theorem perturbedBaseFun_def {d : ℕ} (g : ℂ → ℂ) (a γ : Fin d → ℂ) (z : LogSurface) :
    perturbedBaseFun g a γ z = g z.proj + complexExponentPoly a γ z := rfl

@[simp, grind =]
theorem perturbedBaseFun_zero_coeffs {d : ℕ} (g : ℂ → ℂ) (γ : Fin d → ℂ) (z : LogSurface) :
    perturbedBaseFun g 0 γ z = g z.proj := by
  simp [perturbedBaseFun_def]

/-- Taylor coefficient $c_k = g^{(k)}(\alpha^1) / k!$ of the base function $g$ expanded around
$\alpha^1$. -/
noncomputable def baseTaylorCoeff (g : ℂ → ℂ) (α : LogSurface) (k : ℕ) : ℂ :=
  iteratedDeriv k g α.proj / (k.factorial : ℂ)

/-- Definitional formula for `baseTaylorCoeff`. -/
theorem baseTaylorCoeff_def (g : ℂ → ℂ) (α : LogSurface) (k : ℕ) :
    baseTaylorCoeff g α k = iteratedDeriv k g α.proj / (k.factorial : ℂ) := rfl

@[simp, grind =]
theorem baseTaylorCoeff_zero (g : ℂ → ℂ) (α : LogSurface) :
    baseTaylorCoeff g α 0 = g α.proj := by
  simp [baseTaylorCoeff_def]

@[simp, grind =]
theorem baseTaylorCoeff_one (g : ℂ → ℂ) (α : LogSurface) :
    baseTaylorCoeff g α 1 = deriv g α.proj := by
  simp [baseTaylorCoeff_def]

/-- Local Taylor series expansion $g(z) = \sum_{k=0}^\infty c_k (z - \alpha^1)^k$ on a ball
around $\alpha^1$ when `g` is complex-analytic at $\alpha^1$. -/
theorem hasSum_baseTaylorCoeff {g : ℂ → ℂ} {α : LogSurface} (hg : AnalyticAt ℂ g α.proj) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball α.proj r,
      HasSum (fun k : ℕ ↦ baseTaylorCoeff g α k * (z - α.proj) ^ k) (g z) := by
  obtain ⟨r, hr, hball⟩ := hg.exists_ball_analyticOnNhd
  refine ⟨r, hr, fun z hz ↦ ?_⟩
  have hsum := Complex.hasSum_taylorSeries_on_ball hball.differentiableOn hz
  refine hsum.congr_fun fun k ↦ ?_
  rw [baseTaylorCoeff_def, smul_eq_mul, smul_eq_mul, div_eq_mul_inv]
  ring

/-! ### 3. Partial derivatives and holomorphic implicit root existence -/

/-- Tuple-indexed partial derivative $\partial_{\mathbf{n}} \psi(\mathbf{a})$ on
$\mathbb{C}^d$. -/
noncomputable def partialDerivTuple {d : ℕ} (ψ : (Fin d → ℂ) → ℂ) (n : Fin d → ℕ)
    (a : Fin d → ℂ) : ℂ :=
  partialDerivVec ℂ n ψ a

/-- Definitional formula for `partialDerivTuple`. -/
theorem partialDerivTuple_def {d : ℕ} (ψ : (Fin d → ℂ) → ℂ) (n : Fin d → ℕ)
    (a : Fin d → ℂ) :
    partialDerivTuple ψ n a = partialDerivVec ℂ n ψ a := rfl

/-- Multiplicity multi-index $i \mapsto \mathrm{count}(i, I)$ associated to an ordered multiset
$I \in \mathrm{List}(\mathrm{Fin}\, d)$. -/
def multisetCount {d : ℕ} (I : List (Fin d)) : Fin d → ℕ :=
  fun i ↦ I.count i

/-- Definitional formula for `multisetCount`. -/
theorem multisetCount_def {d : ℕ} (I : List (Fin d)) :
    multisetCount I = fun i ↦ I.count i := rfl

@[simp, grind =]
theorem multisetCount_apply {d : ℕ} (I : List (Fin d)) (i : Fin d) :
    multisetCount I i = I.count i := rfl

@[simp, grind =]
theorem multisetCount_nil {d : ℕ} :
    multisetCount ([] : List (Fin d)) = 0 := by
  ext i
  rfl

@[simp, grind =]
theorem multisetCount_cons {d : ℕ} (i : Fin d) (I : List (Fin d)) :
    multisetCount (i :: I) = Pi.single i 1 + multisetCount I := by
  ext j
  by_cases h : j = i
  · subst h
    simp [multisetCount_def, List.count_cons_self, add_comm]
  · simp [multisetCount_def, List.count_cons_of_ne (Ne.symm h), h]

/-- Total degree of `multisetCount I` equals the list length `I.length`. -/
theorem degree_multisetCount {d : ℕ} (I : List (Fin d)) :
    MultiIndex.degree (multisetCount I) = I.length := by
  induction I with
  | nil => simp [multisetCount_nil]
  | cons i I ih =>
    rw [multisetCount_cons, MultiIndex.degree_add, MultiIndex.degree_single, ih,
      List.length_cons, add_comm]

/-- Ordered-multiset partial derivative $\left(\prod_{k} \frac{\partial}{\partial a_{I(k)}}\right)
\psi(\mathbf{a})$ on $\mathbb{C}^d$. -/
noncomputable def partialDerivMultiset {d : ℕ} (ψ : (Fin d → ℂ) → ℂ) (I : List (Fin d))
    (a : Fin d → ℂ) : ℂ :=
  partialDerivVec ℂ (multisetCount I) ψ a

/-- Definitional formula for `partialDerivMultiset`. -/
theorem partialDerivMultiset_def {d : ℕ} (ψ : (Fin d → ℂ) → ℂ) (I : List (Fin d))
    (a : Fin d → ℂ) :
    partialDerivMultiset ψ I a = partialDerivVec ℂ (multisetCount I) ψ a := rfl

/-- Evaluating `partialDerivMultiset` on the empty list `[]` returns `ψ a`. -/
@[simp, grind =]
theorem partialDerivMultiset_nil {d : ℕ} (ψ : (Fin d → ℂ) → ℂ) (a : Fin d → ℂ) :
    partialDerivMultiset ψ [] a = ψ a := by
  rw [partialDerivMultiset_def, multisetCount_nil, partialDerivVec_zero]

/-- Analyticity is preserved by `partialDerivMultiset`. -/
theorem analyticAt_partialDerivMultiset {d : ℕ} {ψ : (Fin d → ℂ) → ℂ} {a : Fin d → ℂ}
    (hψ : AnalyticAt ℂ ψ a) (I : List (Fin d)) :
    AnalyticAt ℂ (partialDerivMultiset ψ I) a := by
  obtain ⟨U, hUa, hψU⟩ := hψ.exists_mem_nhds_analyticOnNhd
  let α : MultiIndex d := multisetCount I
  let v : Fin α.degree → Fin d → ℂ := fun k ↦ Pi.single (α.coordFun k) 1
  have happ : AnalyticAt ℂ (fun x ↦ iteratedFDeriv ℂ α.degree ψ x v) a :=
    ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin α.degree ↦ Fin d → ℂ) ℂ v).comp_analyticOnNhd
      (hψU.iteratedFDeriv α.degree)) a (mem_of_mem_nhds hUa)
  refine happ.congr (Eventually.of_forall fun x ↦ ?_)
  rw [partialDerivMultiset_def, partialDerivVec_def]

/-- Differentiating with respect to an additional coordinate `i :: I` applies the Fréchet
derivative in direction `Pi.single i 1`. -/
theorem partialDerivMultiset_cons {d : ℕ} {ψ : (Fin d → ℂ) → ℂ} {a : Fin d → ℂ}
    (hψ : AnalyticAt ℂ ψ a) (i : Fin d) (I : List (Fin d)) :
    partialDerivMultiset ψ (i :: I) a =
      fderiv ℂ (partialDerivMultiset ψ I) a (Pi.single i 1) := by
  have hcd : ContDiffAt ℂ (MultiIndex.degree (multisetCount I) + 1 : ℕ) ψ a :=
    hψ.contDiffAt.of_le le_top
  rw [partialDerivMultiset_def, multisetCount_cons, partialDerivVec_single_add i _ hcd]
  rw [show partialDerivVec ℂ (multisetCount I) ψ = partialDerivMultiset ψ I from
    funext fun b ↦ (partialDerivMultiset_def ψ I b).symm]

/-- Permutation invariance of `partialDerivMultiset`. -/
theorem partialDerivMultiset_perm {d : ℕ} (ψ : (Fin d → ℂ) → ℂ) {I J : List (Fin d)}
    (hIJ : I.Perm J) (a : Fin d → ℂ) :
    partialDerivMultiset ψ I a = partialDerivMultiset ψ J a := by
  have hcnt : multisetCount I = multisetCount J := funext fun i ↦ hIJ.count_eq i
  rw [partialDerivMultiset_def, partialDerivMultiset_def, hcnt]

/-- Additivity of `partialDerivMultiset` on analytic functions. -/
theorem partialDerivMultiset_add {d : ℕ} {ψ₁ ψ₂ : (Fin d → ℂ) → ℂ} {a : Fin d → ℂ}
    (hψ₁ : AnalyticAt ℂ ψ₁ a) (hψ₂ : AnalyticAt ℂ ψ₂ a) (I : List (Fin d)) :
    partialDerivMultiset (ψ₁ + ψ₂) I a =
      partialDerivMultiset ψ₁ I a + partialDerivMultiset ψ₂ I a := by
  rw [partialDerivMultiset_def, partialDerivMultiset_def, partialDerivMultiset_def]
  exact partialDerivVec_add (hψ₁.contDiffAt.of_le le_top) (hψ₂.contDiffAt.of_le le_top)

/-- Scalar homogeneity of `partialDerivMultiset` on analytic functions. -/
theorem partialDerivMultiset_smul {d : ℕ} {ψ : (Fin d → ℂ) → ℂ} {a : Fin d → ℂ}
    (c : ℂ) (hψ : AnalyticAt ℂ ψ a) (I : List (Fin d)) :
    partialDerivMultiset (c • ψ) I a = c * partialDerivMultiset ψ I a := by
  rw [partialDerivMultiset_def, partialDerivMultiset_def]
  simpa only [smul_eq_mul] using partialDerivVec_smul c (hψ.contDiffAt.of_le le_top)

/-- Germ congruence for `partialDerivMultiset`. -/
theorem partialDerivMultiset_congr {d : ℕ} {ψ₁ ψ₂ : (Fin d → ℂ) → ℂ} {a : Fin d → ℂ}
    (h : ψ₁ =ᶠ[𝓝 a] ψ₂) (I : List (Fin d)) :
    partialDerivMultiset ψ₁ I a = partialDerivMultiset ψ₂ I a := by
  rw [partialDerivMultiset_def, partialDerivMultiset_def]
  exact partialDerivVec_congr_of_eventuallyEq h (multisetCount I)

private theorem partialDerivMultiset_coord_mul_at {d : ℕ} (i : Fin d) :
    ∀ (I : List (Fin d)) {h : (Fin d → ℂ) → ℂ} {a : Fin d → ℂ}, AnalyticAt ℂ h a →
      partialDerivMultiset (fun b ↦ b i * h b) I a =
        a i * partialDerivMultiset h I a +
          ∑ p : Fin I.length,
            if I[p] = i then partialDerivMultiset h (I.eraseIdx p) a else 0
  | [], h, a, _ => by simp
  | j :: I, h, a, hh => by
    have hproj : AnalyticAt ℂ (fun b : Fin d → ℂ ↦ b i) a :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) i).analyticAt a
    have hmul : AnalyticAt ℂ (fun b ↦ b i * h b) a := hproj.mul hh
    have hev : partialDerivMultiset (fun b ↦ b i * h b) I =ᶠ[𝓝 a]
        fun b ↦ b i * partialDerivMultiset h I b +
          ∑ p : Fin I.length,
            if I[p] = i then partialDerivMultiset h (I.eraseIdx p) b else 0 := by
      filter_upwards [hh.eventually_analyticAt] with b hb
      exact partialDerivMultiset_coord_mul_at i I hb
    have hI_an : AnalyticAt ℂ (partialDerivMultiset h I) a :=
      analyticAt_partialDerivMultiset hh I
    have ht1 : HasFDerivAt (fun b : Fin d → ℂ ↦ b i * partialDerivMultiset h I b)
        (a i • fderiv ℂ (partialDerivMultiset h I) a +
          partialDerivMultiset h I a • ContinuousLinearMap.proj (R := ℂ) i) a :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) i).hasFDerivAt.mul
        hI_an.differentiableAt.hasFDerivAt
    have hE_diff : ∀ p : Fin I.length,
        DifferentiableAt ℂ
          (fun b ↦ if I[p] = i then partialDerivMultiset h (I.eraseIdx p) b else 0) a := by
      intro p
      by_cases hp : I[p] = i
      · simp only [hp, ↓reduceIte]
        exact (analyticAt_partialDerivMultiset hh (I.eraseIdx p)).differentiableAt
      · simp only [hp, ↓reduceIte]
        exact differentiableAt_const 0
    have ht2 : HasFDerivAt
        (fun b : Fin d → ℂ ↦ ∑ p : Fin I.length,
          if I[p] = i then partialDerivMultiset h (I.eraseIdx p) b else 0)
        (∑ p : Fin I.length, fderiv ℂ
          (fun b ↦ if I[p] = i then partialDerivMultiset h (I.eraseIdx p) b else 0) a) a :=
      HasFDerivAt.fun_sum fun p _ ↦ (hE_diff p).hasFDerivAt
    rw [partialDerivMultiset_cons hmul j I, hev.fderiv_eq, (ht1.fun_add ht2).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply,
      FunLike.coe_sum, Finset.sum_apply]
    have hsingle : (Pi.single j (1 : ℂ) : Fin d → ℂ) i = if j = i then 1 else 0 := by
      by_cases hji : j = i
      · subst hji; simp
      · simp [Ne.symm hji, hji]
    have htail :
        (∑ p : Fin I.length,
          fderiv ℂ (fun b ↦ if I[p] = i then partialDerivMultiset h (I.eraseIdx p) b else 0) a
            (Pi.single j 1)) =
        ∑ p : Fin I.length,
          if I[p] = i then partialDerivMultiset h (j :: I.eraseIdx p) a else 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : I[p] = i
      · simp only [hp, ↓reduceIte]
        exact (partialDerivMultiset_cons hh j (I.eraseIdx p)).symm
      · simp only [hp, ↓reduceIte, (hasFDerivAt_const (0 : ℂ) a).fderiv, zero_apply]
    rw [← partialDerivMultiset_cons hh j I, hsingle, mul_ite, mul_one, mul_zero, htail]
    have hsum :
        (∑ p : Fin (j :: I).length,
          if (j :: I)[p] = i then partialDerivMultiset h ((j :: I).eraseIdx p) a else 0) =
        (if j = i then partialDerivMultiset h I a else 0) +
          ∑ p : Fin I.length,
            if I[p] = i then partialDerivMultiset h (j :: I.eraseIdx p) a else 0 := by
      refine (Fintype.sum_equiv (finCongr List.length_cons) _
        (fun q : Fin (I.length + 1) ↦
          if (j :: I)[q.1] = i then partialDerivMultiset h ((j :: I).eraseIdx q.1) a else 0)
        fun _ ↦ rfl).trans ?_
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getElem_cons_zero, List.eraseIdx_zero, List.tail_cons,
        Fin.val_succ, List.getElem_cons_succ, List.eraseIdx_cons_succ]
      rfl
    rw [hsum]
    ring

/-- Coordinate-multiplication derivative formula at the origin:
$\partial_I (a_i h(\mathbf{a}))|_{\mathbf{0}} =
\sum_{p : I[p] = i} \partial_{I(\hat{p})} h(\mathbf{0})$. -/
theorem partialDerivMultiset_coord_mul {d : ℕ} {h : (Fin d → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (i : Fin d) (I : List (Fin d)) :
    partialDerivMultiset (fun a ↦ a i * h a) I 0 =
      ∑ p : Fin I.length, if I[p] = i then partialDerivMultiset h (I.eraseIdx p) 0 else 0 := by
  simpa using partialDerivMultiset_coord_mul_at i I hh

/-- **Holomorphic implicit function theorem on `LogSurface`.** If $g : \mathbb{C} \to \mathbb{C}$
is analytic at $\alpha^1$ with $g(\alpha^1) = 0$ and $g'(\alpha^1) \neq 0$, then for any
$d \in \mathbb{N}$ and $\boldsymbol{\gamma} \in \mathbb{C}^d$ there exist an open neighborhood
$U \subseteq \mathbb{C}^d$ of $\mathbf{0}$ and a map $\phi : \mathbb{C}^d \to L$ whose
logarithmic coordinate $\mathbf{a} \mapsto \mathrm{logVal}(\phi(\mathbf{a}))$ is analytic on $U$,
with $\phi(\mathbf{0}) = \alpha$ and $f(\phi(\mathbf{a}); \mathbf{a}, \boldsymbol{\gamma}, g) = 0$
for all $\mathbf{a} \in U$. -/
theorem exists_holomorphic_implicit_zero {d : ℕ} (g : ℂ → ℂ) (α : LogSurface) (γ : Fin d → ℂ)
    (hg : AnalyticAt ℂ g α.proj) (hg0 : g α.proj = 0) (hg' : deriv g α.proj ≠ 0) :
    ∃ (U : Set (Fin d → ℂ)) (φ : (Fin d → ℂ) → LogSurface),
      IsOpen U ∧ (0 : Fin d → ℂ) ∈ U ∧ AnalyticOnNhd ℂ (fun a ↦ (φ a).logVal) U ∧
      φ 0 = α ∧ ∀ a ∈ U, perturbedBaseFun g a γ (φ a) = 0 := by
  let G : (Fin d → ℂ) × ℂ → ℂ :=
    fun p ↦ g (Complex.exp p.2) + ∑ i : Fin d, p.1 i * Complex.exp (γ i * p.2)
  let u : (Fin d → ℂ) × ℂ := (0, α.logVal)
  have hGu : G u = 0 := by
    simp [G, u, ← LogSurface.proj_eq_exp_logVal, hg0]
  have hG : ∀ᶠ p in 𝓝 u, DifferentiableAt ℂ G p := by
    have hcont : ContinuousAt (fun p : (Fin d → ℂ) × ℂ ↦ Complex.exp p.2) u :=
      (Complex.continuous_exp.comp continuous_snd).continuousAt
    have hcexp : Complex.exp u.2 = α.proj := α.proj_eq_exp_logVal.symm
    have hg_ev : ∀ᶠ z in 𝓝 (Complex.exp u.2), AnalyticAt ℂ g z :=
      hcexp ▸ hg.eventually_analyticAt
    filter_upwards [hcont.eventually hg_ev] with p hgp
    refine (hgp.differentiableAt.comp p
      (Complex.differentiableAt_exp.comp p differentiableAt_snd) :
        DifferentiableAt ℂ (fun q : (Fin d → ℂ) × ℂ ↦ g (Complex.exp q.2)) p).fun_add ?_
    exact DifferentiableAt.fun_sum fun i _ ↦
      (by fun_prop :
        DifferentiableAt ℂ (fun q : (Fin d → ℂ) × ℂ ↦ q.1 i * Complex.exp (γ i * q.2)) p)
  have hc : deriv g α.proj * α.proj ≠ 0 := mul_ne_zero hg' α.proj_ne_zero
  have hpartial : fderiv ℂ G u ∘L ContinuousLinearMap.inr ℂ (Fin d → ℂ) ℂ =
      ContinuousLinearEquiv.unitsEquivAut ℂ (.mk0 _ hc) := by
    have hGd : DifferentiableAt ℂ G u := hG.self_of_nhds
    have hfd : HasFDerivAt (fun t : ℂ ↦ G (0, t))
        (fderiv ℂ G u ∘L ContinuousLinearMap.inr ℂ (Fin d → ℂ) ℂ) α.logVal :=
      hGd.hasFDerivAt.comp α.logVal (hasFDerivAt_prodMk_right 0 α.logVal)
    have hslice : (fun t : ℂ ↦ G (0, t)) = fun t : ℂ ↦ g (Complex.exp t) := by
      ext t; simp [G]
    have hcomp : HasDerivAt (fun t : ℂ ↦ G (0, t)) (deriv g α.proj * α.proj) α.logVal := by
      rw [hslice]
      have hg_exp : DifferentiableAt ℂ g (Complex.exp α.logVal) :=
        α.proj_eq_exp_logVal ▸ hg.differentiableAt
      exact (hg_exp.hasDerivAt.comp α.logVal (Complex.hasDerivAt_exp α.logVal)).congr_deriv
        (by rw [← α.proj_eq_exp_logVal])
    apply ContinuousLinearMap.ext
    intro t
    have h1 := (hfd.hasDerivAt.deriv.symm.trans hcomp.deriv)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.unitsEquivAut_apply,
      Units.val_mk0] at h1 ⊢
    have hlin : (fderiv ℂ G u) (0, t) = t * (fderiv ℂ G u) (0, 1) := by
      have := (fderiv ℂ G u ∘L ContinuousLinearMap.inr ℂ (Fin d → ℂ) ℂ).map_smul t 1
      simpa [smul_eq_mul] using this
    rw [hlin, h1]
  have hinv : (fderiv ℂ G u ∘L ContinuousLinearMap.inr ℂ (Fin d → ℂ) ℂ).IsInvertible :=
    ⟨_, hpartial.symm⟩
  obtain ⟨ψ, hψ_an, hψ0, hψ_eq, _⟩ :=
    TauCeti.exists_jointImplicitFunction_of_eventually_differentiableAt hG hinv
  let w : (Fin d → ℂ) → ℂ := fun a ↦ ψ (a, 0)
  have hw0 : w 0 = α.logVal := by simpa [w, u, hGu] using hψ0
  have hcont0 : ContinuousAt (fun a : Fin d → ℂ ↦ (a, (0 : ℂ))) 0 :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hev : ∀ᶠ a in 𝓝 (0 : Fin d → ℂ), AnalyticAt ℂ w a ∧ G (a, w a) = 0 := by
    have h1 : ∀ᶠ a in 𝓝 (0 : Fin d → ℂ), AnalyticAt ℂ ψ (a, 0) :=
      hcont0.eventually (by simpa [u, hGu] using hψ_an)
    have h2 : ∀ᶠ a in 𝓝 (0 : Fin d → ℂ), G (a, ψ (a, 0)) = 0 :=
      hcont0.eventually (by simpa [u, hGu] using hψ_eq)
    filter_upwards [h1, h2] with a ha1 ha2
    exact ⟨ha1.comp (f := fun x : Fin d → ℂ ↦ (x, (0 : ℂ)))
      (analyticAt_id.prod analyticAt_const), ha2⟩
  obtain ⟨U, hU_sub, hU_open, h0U⟩ := eventually_nhds_iff.mp hev
  let φ : (Fin d → ℂ) → LogSurface := fun a ↦ LogSurface.logEquiv.symm (w a)
  refine ⟨U, φ, hU_open, h0U, ?_, ?_, ?_⟩
  · intro a ha
    have hfun : (fun b ↦ (φ b).logVal) = w := funext fun b ↦ LogSurface.logVal_logEquiv_symm (w b)
    rw [hfun]
    exact (hU_sub a ha).1
  · simp [φ, hw0]
  · intro a ha
    rw [perturbedBaseFun_def, complexExponentPoly_def]
    have hlog : (φ a).logVal = w a := LogSurface.logVal_logEquiv_symm (w a)
    have hproj : (φ a).proj = Complex.exp (w a) := by
      rw [LogSurface.proj_eq_exp_logVal, hlog]
    have hcpow : ∀ i : Fin d, (φ a).cpow (γ i) = Complex.exp (γ i * w a) := fun i ↦ by
      rw [LogSurface.cpow_def, hlog]
    simpa [G, hproj, hcpow] using (hU_sub a ha).2

/-- Concrete non-vacuity witness on the non-principal sheet $n = 1$ of `LogSurface` for
$g(z) = z - 1$ at $\alpha = (1, 0, 1)$. -/
theorem exists_holomorphic_implicit_zero_witness :
    let α : LogSurface := ⟨1, 0, 1, one_pos, neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
    ∃ (U : Set (Fin 1 → ℂ)) (φ : (Fin 1 → ℂ) → LogSurface),
      IsOpen U ∧ (0 : Fin 1 → ℂ) ∈ U ∧ AnalyticOnNhd ℂ (fun a ↦ (φ a).logVal) U ∧
      φ 0 = α ∧ ∀ a ∈ U, perturbedBaseFun (fun z ↦ z - 1) a (fun _ ↦ 1 / 2) (φ a) = 0 := by
  let α : LogSurface := ⟨1, 0, 1, one_pos, neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
  have hproj : α.proj = 1 := by simp [LogSurface.proj_eq_polar, α]
  have hg : AnalyticAt ℂ (fun z : ℂ ↦ z - 1) α.proj := analyticAt_id.sub analyticAt_const
  have hg0 : (fun z : ℂ ↦ z - 1) α.proj = 0 := by simp [hproj]
  have hg' : deriv (fun z : ℂ ↦ z - 1) α.proj ≠ 0 := by simp
  exact exists_holomorphic_implicit_zero (fun z ↦ z - 1) α (fun _ ↦ 1 / 2) hg hg0 hg'

end Papers.arxiv_2103_07831
