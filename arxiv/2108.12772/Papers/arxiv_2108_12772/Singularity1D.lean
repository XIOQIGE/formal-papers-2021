module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hasnaa Alzahrani, George Turkiyyah, Omar Knio, David Keyes, "Space-Fractional Diffusion with
Variable Order and Diffusivity: Discretization and Direct Solution Strategies", arXiv:2108.12772,
https://arxiv.org/abs/2108.12772. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2108_12772.Formulation
public import Papers.arxiv_2108_12772.Window

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# 1D Singularity Subtraction and Non-Symmetric Regularization

Formalization of the one-dimensional singularity-aware discretizations for spatially varying
diffusivity $\kappa(x) = c(x)^2$ and spatially varying fractional order $\beta(x)$, together
with the non-symmetric one-dimensional flux regularization and errata repairs from Alzahrani,
Turkiyyah, Knio, and Keyes (`arXiv:2108.12772`).

## Main declarations

* **1D variable-diffusivity singularity subtraction and discrete operator**:
  - `Papers.arxiv_2108_12772.symmKernel1D`, `Papers.arxiv_2108_12772.symmOp1DOn`:
    1D geometric-mean symmetric kernel $\gamma(x, y) = c(x)c(y) / |y - x|^{1 + 2\beta}$ and
    domain-restricted diffusion operator.
  - `Papers.arxiv_2108_12772.desingNumKappa1D`, `Papers.arxiv_2108_12772.ubarSecond1D`,
    `Papers.arxiv_2108_12772.desingNumKappa1D_eq_odd_add_even`,
    `Papers.arxiv_2108_12772.symmOp1DOn_eq_regularized_sub`: local polynomial
    desingularization numerator, generalized second derivative $\overline{u''}$, odd/even
    decomposition, and regularized integral splitting.
  - `Papers.arxiv_2108_12772.isBigO_desingNumKappa1D_remainder`,
    `Papers.arxiv_2108_12772.tendsto_desingNumKappa1D_div_rpow`: $O(|y - x|^3)$
    numerator cancellation and vanishing of the regularized integrand at $y = x$.
  - `Papers.arxiv_2108_12772.ubarSecond1DDisc`, `Papers.arxiv_2108_12772.denseOffDiag1D`,
    `Papers.arxiv_2108_12772.diagLump1D`, `Papers.arxiv_2108_12772.tridiagCorr1D`,
    `Papers.arxiv_2108_12772.tridiagCorr1DKappa`, `Papers.arxiv_2108_12772.discreteOp1D`,
    `Papers.arxiv_2108_12772.discreteOp1DKappa`: symmetric 3-point stencil for
    $\overline{u''_i}$ and symmetric discrete matrix assembly $A = B + D + C$.
* **1D variable-order singularity subtraction and symmetrized operator**:
  - `Papers.arxiv_2108_12772.varOrderKernel1D`, `Papers.arxiv_2108_12772.desingVarOrder1D`,
    `Papers.arxiv_2108_12772.varOrderKernel1D_rpow_eq_mul_exp`,
    `Papers.arxiv_2108_12772.varOrderOp1D_eq_regularized_sub`: variable-order kernel,
    exponential Taylor factorization, and logarithmic regularized integral splitting.
  - `Papers.arxiv_2108_12772.denseOffDiagVarOrder1D`,
    `Papers.arxiv_2108_12772.diagLumpVarOrder1D`,
    `Papers.arxiv_2108_12772.tridiagCorrVarOrder1D`,
    `Papers.arxiv_2108_12772.discreteVarOrderOp1D`, `Papers.arxiv_2108_12772.symmPart`,
    `Papers.arxiv_2108_12772.symmDiscreteVarOrderOp1D`: discrete variable-order matrix
    assembly $A_{\mathrm{var}} = B_{\mathrm{var}} + D_{\mathrm{var}} + C_{\mathrm{var}}$ and
    symmetry of its symmetrized correction $(C_{\mathrm{var}} + C_{\mathrm{var}}^T)/2$.
* **Non-symmetric 1D regularization and Appendix A errata repairs**:
  - `Papers.arxiv_2108_12772.nonSymmKernel1D`, `Papers.arxiv_2108_12772.desingNonSymm1D`,
    `Papers.arxiv_2108_12772.nonSymmOp1D_eq_regularized_add`,
    `Papers.arxiv_2108_12772.integral_desingNonSymm1D_eq`,
    `Papers.arxiv_2108_12772.erratum_appA_eq51_counterexample`: non-symmetric kernel
    regularization, sharp unit outer coefficient repair, and counterexample to the spurious
    $u'(x)$ prefactor.
  - `Papers.arxiv_2108_12772.nonSymmDiscFlux1D`, `Papers.arxiv_2108_12772.nonSymmDiscOp1D`,
    `Papers.arxiv_2108_12772.nonSymmPaperEq58Op1D`,
    `Papers.arxiv_2108_12772.nonSymmDiscOp1D_eq_paperEq58_sub`,
    `Papers.arxiv_2108_12772.erratum_appA_eq58_counterexample`: exact flux-difference
    discretization with spatially varying $\kappa(x)\omega(x)$ and counterexample to pulling out
    a constant prefactor $-\kappa(x_i)\omega(x_i)$.

## Source correspondence

- ``, ``: `symmKernel1D`, `symmOp1DOn`,
  `symmOp1DOn_eq_two_mul_sub_left`, `symmOp1DOn_neg_sub_left`.
- ``, ``, ``: `desingNumKappa1D`,
  `isBigO_desingNumKappa1D_remainder`, `tendsto_desingNumKappa1D_div_rpow`.
- ``, ``, ``: `ubarSecond1D`,
  `desingNumKappa1D_eq_odd_add_even`, `symmOp1DOn_eq_regularized_sub`.
- ``, ``: `ubarSecond1DDisc`, `ubarSecond1DDisc_eq_expanded`,
  `ubarSecond1DDisc_midpoint`, `ubarSecond1DDisc_const`, `denseOffDiag1D`, `diagLump1D`,
  `tridiagCorr1D`, `tridiagCorr1DKappa`, `discreteOp1D`, `discreteOp1DKappa`,
  `discreteOp1D_isSymm`, `discreteOp1DKappa_isSymm`.
- ``, ``, ``,
  ``: `varOrderKernel1D`, `varOrderKernel1D_rpow_eq_mul_exp`,
  `varOrderKernel1D_eq_div_mul_exp`.
- ``, ``, ``: `desingVarOrder1D`,
  `varOrderOp1D_eq_regularized_sub`, `denseOffDiagVarOrder1D`, `diagLumpVarOrder1D`,
  `tridiagCorrVarOrder1D`, `discreteVarOrderOp1D`, `symmPart`, `symmDiscreteVarOrderOp1D`,
  `symmDiscreteVarOrderOp1D_isSymm`.
- ``, ``, ``,
  ``, ``: `nonSymmKernel1D`, `desingNonSymm1D`,
  `nonSymmOp1D_eq_regularized_add`, `integral_desingNonSymm1D_eq`,
  `erratum_appA_eq51_counterexample`, `nonSymmDiscFlux1D`, `nonSymmDiscOp1D`,
  `nonSymmPaperEq58Op1D`, `nonSymmDiscOp1D_eq_paperEq58_sub`, `nonSymmDiscOp1D_eq_paperEq58_iff`,
  `erratum_appA_eq58_counterexample`.

## Formalization Notes

Two algebraic typos in Appendix A of `arXiv:2108.12772` are recorded with formal repairs and
counterexamples:
1. In `` (the first unnumbered display after ``),
   the compensating second integral has a spurious outer factor $u'(x)$ multiplying
   $\int_\Omega (y - x) w(y - x)[u(x) + u'(x)(y - x)] / |y - x|^{\beta(x) + 2}\,dy$; the
   correct outer coefficient is $1$ (`integral_desingNonSymm1D_eq`,
   `erratum_appA_eq51_counterexample`).
2. In ``, the finite-difference quotient
   $(Q^\beta(x_{i+1}) - Q^\beta(x_i)) / h$ pulls out a common prefactor
   $-\kappa(x_i)\omega(x_i)$ rather than evaluating $-\kappa(x_{i+1})\omega(x_{i+1})$ on
   $Q^\beta(x_{i+1})$ (`nonSymmDiscOp1D_eq_paperEq58_sub`, `erratum_appA_eq58_counterexample`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Matrix

namespace Papers.arxiv_2108_12772

/-! ### Section 3.1: 1D variable diffusivity singularity subtraction -/

section VariableDiffusivity1D

/-- One-dimensional symmetric geometric-mean fractional kernel
$$\gamma(x, y) = \frac{c(x)\,c(y)}{|y - x|^{1 + 2\beta}}.$$ -/
noncomputable def symmKernel1D (c : ℝ → ℝ) (β x y : ℝ) : ℝ :=
  c x * c y / |y - x| ^ (1 + 2 * β)

/-- Definitional unfolding of `symmKernel1D`. -/
theorem symmKernel1D_def (c : ℝ → ℝ) (β x y : ℝ) :
    symmKernel1D c β x y = c x * c y / |y - x| ^ (1 + 2 * β) :=
  rfl

/-- Symmetry of `symmKernel1D`: $\gamma(y, x) = \gamma(x, y)$. -/
theorem symmKernel1D_symm (c : ℝ → ℝ) (β x y : ℝ) :
    symmKernel1D c β y x = symmKernel1D c β x y := by
  rw [symmKernel1D_def, symmKernel1D_def, abs_sub_comm, mul_comm (c y) (c x)]

/-- One-dimensional domain-restricted symmetric fractional diffusion operator
$$\mathcal{L}_S u(x) = -2 \int_S (u(y) - u(x))\,\gamma(x, y)\,dy.$$ -/
noncomputable def symmOp1DOn (S : Set ℝ) (c : ℝ → ℝ) (β : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -2 * ∫ y in S, (u y - u x) * symmKernel1D c β x y

/-- Definitional unfolding of `symmOp1DOn`. -/
theorem symmOp1DOn_def (S : Set ℝ) (c : ℝ → ℝ) (β : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    symmOp1DOn S c β u x = -2 * ∫ y in S, (u y - u x) * symmKernel1D c β x y :=
  rfl

/-- Sign-flipped integrand form of `symmOp1DOn` using $u(x) - u(y)$. -/
theorem symmOp1DOn_eq_two_mul_sub_left (S : Set ℝ) (c : ℝ → ℝ) (β : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    symmOp1DOn S c β u x =
      2 * ∫ y in S, (u x - u y) * c x * c y / |y - x| ^ (1 + 2 * β) := by
  rw [symmOp1DOn_def]
  have hcongr :
      ∫ y in S, (u y - u x) * symmKernel1D c β x y =
        ∫ y in S, -((u x - u y) * c x * c y / |y - x| ^ (1 + 2 * β)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [symmKernel1D_def]
    ring
  rw [hcongr, integral_neg]
  ring

/-- Negated left-difference form matching $-2 \int_S [u(x) - u(y)] \gamma\,dy$. -/
theorem symmOp1DOn_neg_sub_left (S : Set ℝ) (c : ℝ → ℝ) (β : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    -2 * ∫ y in S, (u x - u y) * c x * c y / |y - x| ^ (1 + 2 * β) =
      -symmOp1DOn S c β u x := by
  rw [symmOp1DOn_eq_two_mul_sub_left]
  ring

/-- Local polynomial desingularization numerator
$$p_x(y) = 2\,w_\delta(y - x)\,\left[u'(x)(y - x) + \tfrac{1}{2}u''(x)(y - x)^2\right]
  \left[c(x)^2 + c(x)c'(x)(y - x)\right].$$ -/
noncomputable def desingNumKappa1D (δ c c' u' u'' x y : ℝ) : ℝ :=
  2 * windowFn δ (y - x) * (u' * (y - x) + (1 / 2) * u'' * (y - x) ^ 2) *
    (c ^ 2 + c * c' * (y - x))

/-- Definitional unfolding of `desingNumKappa1D`. -/
theorem desingNumKappa1D_def (δ c c' u' u'' x y : ℝ) :
    desingNumKappa1D δ c c' u' u'' x y =
      2 * windowFn δ (y - x) * (u' * (y - x) + (1 / 2) * u'' * (y - x) ^ 2) *
        (c ^ 2 + c * c' * (y - x)) :=
  rfl

/-- Generalized variable-diffusivity second derivative
$$\overline{u''} = c\,[2(c' u' + c u'') - c u''].$$ -/
def ubarSecond1D (c c' u' u'' : ℝ) : ℝ :=
  c * (2 * (c' * u' + c * u'') - c * u'')

/-- Definitional unfolding of `ubarSecond1D`. -/
theorem ubarSecond1D_def (c c' u' u'' : ℝ) :
    ubarSecond1D c c' u' u'' = c * (2 * (c' * u' + c * u'') - c * u'') :=
  rfl

/-- Simplified polynomial form $\overline{u''} = 2 c c' u' + c^2 u''$. -/
theorem ubarSecond1D_eq (c c' u' u'' : ℝ) :
    ubarSecond1D c c' u' u'' = 2 * c * c' * u' + c ^ 2 * u'' := by
  rw [ubarSecond1D_def]
  ring

/-- Exact decomposition of `desingNumKappa1D` into an odd part in $y - x$ and the even quadratic
part $w_\delta(y - x)\,\overline{u''}\,(y - x)^2$. -/
theorem desingNumKappa1D_eq_odd_add_even (δ c c' u' u'' x y : ℝ) :
    desingNumKappa1D δ c c' u' u'' x y =
      2 * windowFn δ (y - x) *
        (u' * c ^ 2 * (y - x) + (1 / 2) * u'' * c * c' * (y - x) ^ 3) +
      windowFn δ (y - x) * ubarSecond1D c c' u' u'' * (y - x) ^ 2 := by
  rw [desingNumKappa1D_def, ubarSecond1D_def]
  ring

private lemma ae_ne_point (x : ℝ) : ∀ᵐ y : ℝ ∂volume, y ≠ x :=
  ae_iff.mpr (by simp)

private lemma even_window_rpow_ae_eq (δ β a x : ℝ) :
    (fun y : ℝ ↦ windowFn δ (y - x) * a * (y - x) ^ 2 / |y - x| ^ (1 + 2 * β)) =ᵐ[volume]
      fun y : ℝ ↦ a * ((1 / |y - x| ^ (2 * β - 1)) * windowFn δ (y - x)) := by
  filter_upwards [ae_ne_point x] with y hy
  have hr : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hy)
  have hsq : (y - x) ^ 2 = |y - x| ^ (2 : ℝ) := by
    rw [← sq_abs, Real.rpow_two]
  have hdiv : |y - x| ^ (2 : ℝ) / |y - x| ^ (1 + 2 * β) = 1 / |y - x| ^ (2 * β - 1) := by
    rw [← Real.rpow_sub hr, one_div, ← Real.rpow_neg hr.le]
    congr 1
    ring
  calc
    windowFn δ (y - x) * a * (y - x) ^ 2 / |y - x| ^ (1 + 2 * β)
        = windowFn δ (y - x) * a * (|y - x| ^ (2 : ℝ) / |y - x| ^ (1 + 2 * β)) := by
          rw [hsq]; ring
    _ = a * ((1 / |y - x| ^ (2 * β - 1)) * windowFn δ (y - x)) := by
          rw [hdiv]; ring

private lemma integrable_shifted_windowFn_div_rpow {δ β x : ℝ}
    (hδ : 0 < δ) (hβ : β ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun y : ℝ ↦ (1 / |y - x| ^ (2 * β - 1)) * windowFn δ (y - x)) := by
  have hint := (integrable_windowFn_div_rpow hδ hβ).comp_sub_right x
  refine hint.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [Function.comp_apply]
  ring

/-- Regularized 1D variable-diffusivity integral splitting: when $B(x, \delta) \subseteq S$,
$\delta > 0$, $\beta \in (0, 1)$, and both the singular operator integrand and the
desingularization quotient are integrable on $S$,
$$\mathcal{L}_S u(x) = \int_S \left[-2(u(y) - u(x))\gamma(x, y)
  + \frac{p_x(y)}{|y - x|^{1 + 2\beta}}\right] dy
  - \overline{u''} \int_{\mathbb{R}} \frac{w_\delta(t)}{|t|^{2\beta - 1}}\,dt.$$ -/
theorem symmOp1DOn_eq_regularized_sub {S : Set ℝ} {c u : ℝ → ℝ} {δ β c' u' u'' x : ℝ}
    (hδ : 0 < δ) (hβ : β ∈ Ioo (0 : ℝ) 1) (hball : Metric.ball x δ ⊆ S)
    (hIntOp : IntegrableOn (fun y ↦ (u y - u x) * symmKernel1D c β x y) S)
    (hIntDesing : IntegrableOn
      (fun y ↦ desingNumKappa1D δ (c x) c' u' u'' x y / |y - x| ^ (1 + 2 * β)) S) :
    symmOp1DOn S c β u x =
      (∫ y in S, (-2 * (u y - u x) * symmKernel1D c β x y +
        desingNumKappa1D δ (c x) c' u' u'' x y / |y - x| ^ (1 + 2 * β))) -
      ubarSecond1D (c x) c' u' u'' * (∫ t, windowFn δ t / |t| ^ (2 * β - 1)) := by
  let a : ℝ := ubarSecond1D (c x) c' u' u''
  let fOp : ℝ → ℝ := fun y ↦ -2 * ((u y - u x) * symmKernel1D c β x y)
  let fDes : ℝ → ℝ := fun y ↦ desingNumKappa1D δ (c x) c' u' u'' x y / |y - x| ^ (1 + 2 * β)
  let fEven : ℝ → ℝ := fun y ↦ windowFn δ (y - x) * a * (y - x) ^ 2 / |y - x| ^ (1 + 2 * β)
  let fOdd : ℝ → ℝ := fun y ↦
    2 * windowFn δ (y - x) *
      (u' * (c x) ^ 2 * (y - x) + (1 / 2) * u'' * c x * c' * (y - x) ^ 3) /
        |y - x| ^ (1 + 2 * β)
  have hIntEvenRef : IntegrableOn
      (fun y : ℝ ↦ a * ((1 / |y - x| ^ (2 * β - 1)) * windowFn δ (y - x))) S :=
    ((integrable_shifted_windowFn_div_rpow hδ hβ).const_mul a).integrableOn
  have hIntEven : IntegrableOn fEven S :=
    hIntEvenRef.congr_fun_ae (ae_restrict_of_ae (even_window_rpow_ae_eq δ β a x).symm)
  have hDecomp : ∀ y : ℝ, fDes y = fOdd y + fEven y := by
    intro y
    dsimp only [fDes, fOdd, fEven, a]
    rw [desingNumKappa1D_eq_odd_add_even, add_div]
  have hIntOdd : IntegrableOn fOdd S := by
    have hsub : IntegrableOn (fun y ↦ fDes y - fEven y) S := hIntDesing.sub hIntEven
    refine hsub.congr_fun_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [hDecomp y]
    ring
  have hOddZero : ∫ y in S, fOdd y = 0 := by
    have hS_full : ∫ y in S, fOdd y = ∫ y, fOdd y := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
      have hnot : y ∉ Metric.ball x δ := fun h ↦ hy (hball h)
      rw [Metric.mem_ball, Real.dist_eq, not_lt] at hnot
      simp [fOdd, windowFn_eq_zero_of_le hnot]
    have hB_full : ∫ y in Metric.ball x δ, fOdd y = ∫ y, fOdd y := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, not_lt] at hy
      simp [fOdd, windowFn_eq_zero_of_le hy]
    rw [hS_full, ← hB_full]
    have htrans : ∫ y in Metric.ball x δ, fOdd y = ∫ t in Metric.ball (0 : ℝ) δ, fOdd (x + t) := by
      have hmp : MeasurePreserving (fun t : ℝ ↦ x + t) volume volume :=
        measurePreserving_add_left volume x
      have hpre : (fun t : ℝ ↦ x + t) ⁻¹' Metric.ball x δ = Metric.ball (0 : ℝ) δ := by
        ext t
        simp [Metric.mem_ball]
      rw [← hpre]
      exact (hmp.setIntegral_preimage_emb
        (MeasurableEquiv.addLeft x).measurableEmbedding fOdd (Metric.ball x δ)).symm
    rw [htrans]
    refine integral_odd_eq_zero_of_symm ?_ ?_
    · intro t
      simp [Metric.mem_ball]
    · intro t
      simp only [fOdd, add_sub_cancel_left, windowFn_neg, abs_neg]
      ring
  have hEvenVal :
      ∫ y in S, fEven y = a * (∫ t, windowFn δ t / |t| ^ (2 * β - 1)) := by
    rw [integral_congr_ae (ae_restrict_of_ae (even_window_rpow_ae_eq δ β a x)),
      integral_const_mul,
      setIntegral_windowFn_sub_eq_integral (f := fun t ↦ 1 / |t| ^ (2 * β - 1)) hball]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    ring
  have hDesVal :
      ∫ y in S, fDes y = a * (∫ t, windowFn δ t / |t| ^ (2 * β - 1)) := by
    have hpt : (fun y ↦ fDes y) = fun y ↦ fOdd y + fEven y := funext hDecomp
    rw [hpt, integral_add hIntOdd hIntEven, hOddZero, zero_add, hEvenVal]
  have hAdd :
      ∫ y in S, (-2 * (u y - u x) * symmKernel1D c β x y + fDes y) =
        (∫ y in S, fOp y) + ∫ y in S, fDes y := by
    have hpt :
        (fun y ↦ -2 * (u y - u x) * symmKernel1D c β x y + fDes y) =
          fun y ↦ fOp y + fDes y := by
      ext y
      dsimp only [fOp]
      ring
    rw [hpt, integral_add (hIntOp.const_mul (-2)) hIntDesing]
  rw [symmOp1DOn_def, hAdd, hDesVal, integral_const_mul]
  dsimp only [a]
  ring

private lemma iteratedDerivWithin_uIcc_one {f : ℝ → ℝ} {x y : ℝ} (hxy : x ≠ y)
    (hf : DifferentiableAt ℝ f x) :
    iteratedDerivWithin 1 f (uIcc x y) x = deriv f x := by
  rw [iteratedDerivWithin_one]
  exact hf.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_uIcc hxy x left_mem_uIcc)

private lemma iteratedDerivWithin_uIcc_two {f : ℝ → ℝ} {x y : ℝ} (hxy : x ≠ y)
    (hf : ContDiff ℝ 2 f) :
    iteratedDerivWithin 2 f (uIcc x y) x = deriv (deriv f) x := by
  have hu : UniqueDiffOn ℝ (uIcc x y) := uniqueDiffOn_uIcc hxy
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have heq : (uIcc x y).EqOn (derivWithin f (uIcc x y)) (deriv f) := by
    intro z hz
    have hdz := (hf.differentiable (by norm_num) z).hasDerivAt
    exact hdz.hasDerivWithinAt.derivWithin (hu z hz)
  rw [derivWithin_congr heq (heq left_mem_uIcc)]
  have hf' : ContDiff ℝ ((1 : ℕ) + 1) f := hf
  have hd2 : DifferentiableAt ℝ (deriv f) x :=
    ((contDiff_succ_iff_deriv.mp hf').2.2.differentiable (by norm_num)).differentiableAt
  exact hd2.hasDerivAt.hasDerivWithinAt.derivWithin (hu x left_mem_uIcc)

private lemma dist_le_of_mem_uIoo {x y z : ℝ} (hz : z ∈ uIoo x y) :
    |z - x| ≤ |y - x| := by
  rw [uIoo] at hz
  rcases le_total x y with hle | hle
  · rw [min_eq_left hle, max_eq_right hle] at hz
    rw [abs_of_nonneg (by linarith [hz.1]), abs_of_nonneg (by linarith)]
    linarith [hz.2]
  · rw [min_eq_right hle, max_eq_left hle] at hz
    rw [abs_of_nonpos (by linarith [hz.2]), abs_of_nonpos (by linarith)]
    linarith [hz.1]

private lemma isBigO_taylor_order_one {c : ℝ → ℝ} (hc : ContDiff ℝ 2 c) (x : ℝ) :
    (fun y ↦ c y - (c x + deriv c x * (y - x))) =O[nhds x] fun y ↦ |y - x| ^ 2 := by
  let C : ℝ := ‖iteratedDeriv 2 c x‖ + 1
  have hC0 : 0 ≤ C := by positivity
  have hcont2 : Continuous (iteratedDeriv 2 c) := hc.continuous_iteratedDeriv (m := 2) (by norm_num)
  have hnhds : {z : ℝ | ‖iteratedDeriv 2 c z‖ ≤ C} ∈ nhds x :=
    hcont2.norm.continuousAt.preimage_mem_nhds (Iic_mem_nhds (lt_add_one _))
  obtain ⟨r, hrpos, hrsub⟩ := Metric.nhds_basis_ball.mem_iff.mp hnhds
  refine Asymptotics.IsBigO.of_bound (C / 2) ?_
  filter_upwards [Metric.ball_mem_nhds x hrpos] with y hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg |y - x|)]
  rcases eq_or_ne y x with rfl | hyx
  · simp
  · have hxy : x ≠ y := hyx.symm
    obtain ⟨x', hx'mem, hrem⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hxy hc.contDiffOn
    have hpoly : taylorWithinEval c 1 (uIcc x y) x y = c x + deriv c x * (y - x) := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one,
        one_mul, iteratedDerivWithin_zero, smul_eq_mul]
      rw [iteratedDerivWithin_uIcc_one hxy ((hc.differentiable (by norm_num)).differentiableAt)]
      ring
    have hx'ball : x' ∈ Metric.ball x r := by
      rw [Metric.mem_ball, Real.dist_eq] at hy ⊢
      exact lt_of_le_of_lt (dist_le_of_mem_uIoo hx'mem) hy
    have hbound : ‖iteratedDeriv 2 c x'‖ ≤ C := hrsub hx'ball
    rw [Real.norm_eq_abs] at hbound
    rw [← hpoly, hrem, abs_div, abs_mul, abs_pow]
    have hfact2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
    rw [hfact2, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    calc
      |iteratedDeriv 2 c x'| * |y - x| ^ 2 / 2
          ≤ C * |y - x| ^ 2 / 2 := by gcongr
      _ = C / 2 * |y - x| ^ 2 := by ring

private lemma isBigO_taylor_order_two {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u) (x : ℝ) :
    (fun y ↦ u y - (u x + deriv u x * (y - x) + (1 / 2) * deriv (deriv u) x * (y - x) ^ 2))
      =O[nhds x] fun y ↦ |y - x| ^ 3 := by
  let C : ℝ := ‖iteratedDeriv 3 u x‖ + 1
  have hC0 : 0 ≤ C := by positivity
  have hcont3 : Continuous (iteratedDeriv 3 u) := hu.continuous_iteratedDeriv (m := 3) (by norm_num)
  have hnhds : {z : ℝ | ‖iteratedDeriv 3 u z‖ ≤ C} ∈ nhds x :=
    hcont3.norm.continuousAt.preimage_mem_nhds (Iic_mem_nhds (lt_add_one _))
  obtain ⟨r, hrpos, hrsub⟩ := Metric.nhds_basis_ball.mem_iff.mp hnhds
  refine Asymptotics.IsBigO.of_bound (C / 6) ?_
  filter_upwards [Metric.ball_mem_nhds x hrpos] with y hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg (y - x)) 3)]
  rcases eq_or_ne y x with rfl | hyx
  · simp
  · have hxy : x ≠ y := hyx.symm
    obtain ⟨x', hx'mem, hrem⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hxy hu.contDiffOn
    have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
    have hpoly :
        taylorWithinEval u 2 (uIcc x y) x y =
          u x + deriv u x * (y - x) + (1 / 2) * deriv (deriv u) x * (y - x) ^ 2 := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
        Nat.cast_ofNat, inv_one, pow_zero, pow_one, one_mul, iteratedDerivWithin_zero,
        smul_eq_mul]
      rw [iteratedDerivWithin_uIcc_one hxy ((hu2.differentiable (by norm_num)).differentiableAt),
        iteratedDerivWithin_uIcc_two hxy hu2]
      ring
    have hx'ball : x' ∈ Metric.ball x r := by
      rw [Metric.mem_ball, Real.dist_eq] at hy ⊢
      exact lt_of_le_of_lt (dist_le_of_mem_uIoo hx'mem) hy
    have hbound : ‖iteratedDeriv 3 u x'‖ ≤ C := hrsub hx'ball
    rw [Real.norm_eq_abs] at hbound
    rw [← hpoly, hrem, abs_div, abs_mul, abs_pow]
    have hfact3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
    rw [hfact3, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    calc
      |iteratedDeriv 3 u x'| * |y - x| ^ 3 / 6
          ≤ C * |y - x| ^ 3 / 6 := by gcongr
      _ = C / 6 * |y - x| ^ 3 := by ring

/-- Cubic asymptotic cancellation of the regularized numerator at $y = x$: for $u \in C^3$,
$c \in C^2$, and $\delta > 0$,
$$-2(u(y) - u(x))\,c(x)c(y) + p_x(y) = O(|y - x|^3) \quad \text{as } y \to x.$$ -/
theorem isBigO_desingNumKappa1D_remainder {u c : ℝ → ℝ} {δ x : ℝ}
    (hδ : 0 < δ) (hu : ContDiff ℝ 3 u) (hc : ContDiff ℝ 2 c) :
    (fun y ↦ -2 * (u y - u x) * (c x * c y) +
      desingNumKappa1D δ (c x) (deriv c x) (deriv u x) (deriv (deriv u) x) x y)
      =O[nhds x] fun y ↦ |y - x| ^ 3 := by
  let c₀ : ℝ := c x
  let c' : ℝ := deriv c x
  let u' : ℝ := deriv u x
  let u'' : ℝ := deriv (deriv u) x
  let Pu : ℝ → ℝ := fun y ↦ u' * (y - x) + (1 / 2) * u'' * (y - x) ^ 2
  let Pc : ℝ → ℝ := fun y ↦ c₀ + c' * (y - x)
  let ru : ℝ → ℝ := fun y ↦ u y - (u x + Pu y)
  let rc : ℝ → ℝ := fun y ↦ c y - Pc y
  let rwFn : ℝ → ℝ := fun y ↦ windowFn δ (y - x) - 1
  have hru : ru =O[nhds x] fun y ↦ |y - x| ^ 3 := by
    simpa only [ru, Pu, u', u'', add_assoc] using isBigO_taylor_order_two hu x
  have hrc : rc =O[nhds x] fun y ↦ |y - x| ^ 2 := by
    simpa only [rc, Pc, c₀, c', add_assoc] using isBigO_taylor_order_one hc x
  have hrw : rwFn =O[nhds x] fun y ↦ |y - x| ^ 4 := by
    have hsub_cont : Continuous (fun y : ℝ ↦ y - x) := by fun_prop
    have hsub_tendsto : Tendsto (fun y : ℝ ↦ y - x) (nhds x) (nhds 0) := by
      have h0 : x - x = 0 := sub_self x
      rw [← h0]
      exact hsub_cont.continuousAt.tendsto
    have hcomp := (isBigO_windowFn_sub_one hδ).comp_tendsto hsub_tendsto
    simpa only [rwFn, Function.comp_def] using hcomp
  have hlin : (fun y : ℝ ↦ y - x) =O[nhds x] fun y ↦ |y - x| := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun y ↦ ?_)
    simp
  have hsq : (fun y : ℝ ↦ (y - x) ^ 2) =O[nhds x] fun y ↦ |y - x| := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_abs, one_mul, sq]
    exact mul_le_of_le_one_left (abs_nonneg _) hy.le
  have hPu : Pu =O[nhds x] fun y ↦ |y - x| :=
    (hlin.const_mul_left u').add (hsq.const_mul_left ((1 / 2) * u''))
  have hPc : Pc =O[nhds x] fun _ : ℝ ↦ (1 : ℝ) := by
    have h1 : (fun _ : ℝ ↦ c₀ * 1) =O[nhds x] fun _ : ℝ ↦ (1 : ℝ) :=
      (Asymptotics.isBigO_refl (fun _ : ℝ ↦ (1 : ℝ)) (nhds x)).const_mul_left c₀
    have h2 : (fun y : ℝ ↦ c' * (y - x)) =O[nhds x] fun _ : ℝ ↦ (1 : ℝ) := by
      refine Asymptotics.IsBigO.of_bound |c'| ?_
      filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
      rw [Metric.mem_ball, Real.dist_eq] at hy
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_one, mul_one]
      exact mul_le_of_le_one_right (abs_nonneg _) hy.le
    simpa only [Pc, mul_one] using h1.add h2
  have hpow53 : (fun y : ℝ ↦ |y - x| ^ 5) =O[nhds x] fun y ↦ |y - x| ^ 3 := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (abs_nonneg (y - x)) 5),
      abs_of_nonneg (pow_nonneg (abs_nonneg (y - x)) 3), one_mul]
    exact pow_le_pow_of_le_one (abs_nonneg _) hy.le (by norm_num)
  have ht1 : (fun y ↦ 2 * c₀ * rwFn y * Pu y * Pc y) =O[nhds x] fun y ↦ |y - x| ^ 3 := by
    have hm := (((hrw.const_mul_left (2 * c₀)).mul hPu).mul hPc)
    refine hm.trans (hpow53.congr' (Filter.Eventually.of_forall fun y ↦ ?_) EventuallyEq.rfl)
    ring
  have ht2 : (fun y ↦ -2 * c₀ * ru y * Pc y) =O[nhds x] fun y ↦ |y - x| ^ 3 := by
    have hm := (hru.const_mul_left (-2 * c₀)).mul hPc
    simpa [mul_one] using hm
  have ht3 : (fun y ↦ -2 * c₀ * Pu y * rc y) =O[nhds x] fun y ↦ |y - x| ^ 3 := by
    have hm := (hPu.const_mul_left (-2 * c₀)).mul hrc
    refine hm.congr' EventuallyEq.rfl (Filter.Eventually.of_forall fun y ↦ ?_)
    ring
  have ht4 : (fun y ↦ -2 * c₀ * ru y * rc y) =O[nhds x] fun y ↦ |y - x| ^ 3 := by
    have hm := (hru.const_mul_left (-2 * c₀)).mul hrc
    refine hm.trans (hpow53.congr' (Filter.Eventually.of_forall fun y ↦ ?_) EventuallyEq.rfl)
    ring
  have hsum :
      (fun y ↦ 2 * c₀ * rwFn y * Pu y * Pc y + (-2 * c₀ * ru y * Pc y) +
        (-2 * c₀ * Pu y * rc y) + (-2 * c₀ * ru y * rc y)) =O[nhds x] fun y ↦ |y - x| ^ 3 :=
    ((ht1.add ht2).add ht3).add ht4
  refine hsum.congr' (Filter.Eventually.of_forall fun y ↦ ?_) EventuallyEq.rfl
  dsimp only [rwFn, ru, rc, Pu, Pc, c₀, c', u', u'']
  rw [desingNumKappa1D_def]
  ring

/-- Vanishing of the desingularized integrand as $y \to x$ for $\beta < 1$, justifying trapezoidal
quadrature across the diagonal $y = x$. -/
theorem tendsto_desingNumKappa1D_div_rpow {u c : ℝ → ℝ} {δ β x : ℝ}
    (hδ : 0 < δ) (hβ : β < 1) (hu : ContDiff ℝ 3 u) (hc : ContDiff ℝ 2 c) :
    Tendsto
      (fun y ↦ (-2 * (u y - u x) * (c x * c y) +
        desingNumKappa1D δ (c x) (deriv c x) (deriv u x) (deriv (deriv u) x) x y) /
          |y - x| ^ (1 + 2 * β))
      (nhds x) (nhds 0) := by
  let R : ℝ → ℝ := fun y ↦ -2 * (u y - u x) * (c x * c y) +
    desingNumKappa1D δ (c x) (deriv c x) (deriv u x) (deriv (deriv u) x) x y
  obtain ⟨C, hC⟩ := (isBigO_desingNumKappa1D_remainder hδ hu hc).bound
  let C' : ℝ := max C 0
  have hC'0 : 0 ≤ C' := le_max_right C 0
  let p : ℝ := 2 - 2 * β
  have hp : 0 < p := by dsimp [p]; linarith
  have hdom : Tendsto (fun y : ℝ ↦ C' * |y - x| ^ p) (nhds x) (nhds 0) := by
    have hcont : Continuous (fun y : ℝ ↦ C' * |y - x| ^ p) :=
      continuous_const.mul ((continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const
        (fun _ ↦ Or.inr hp.le))
    have hval : C' * |x - x| ^ p = 0 := by
      simp [Real.zero_rpow hp.ne']
    rw [← hval]
    exact hcont.continuousAt.tendsto
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [hC] with y hy
  simp only [Real.norm_eq_abs] at hy ⊢
  rw [abs_of_nonneg (pow_nonneg (abs_nonneg (y - x)) 3)] at hy
  rcases eq_or_ne y x with rfl | hyx
  · simp [desingNumKappa1D_def, Real.zero_rpow hp.ne']
  · have hr : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hyx)
    have hC_le : |R y| ≤ C' * |y - x| ^ 3 :=
      hy.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hr.le 3))
    rw [abs_of_nonneg (abs_nonneg _), abs_div,
      abs_of_nonneg (Real.rpow_nonneg hr.le (1 + 2 * β))]
    calc
      |-2 * (u y - u x) * (c x * c y) +
          desingNumKappa1D δ (c x) (deriv c x) (deriv u x) (deriv (deriv u) x) x y| /
            |y - x| ^ (1 + 2 * β)
          ≤ (C' * |y - x| ^ 3) / |y - x| ^ (1 + 2 * β) :=
            div_le_div_of_nonneg_right hC_le (Real.rpow_nonneg hr.le _)
      _ = C' * (|y - x| ^ (3 : ℝ) / |y - x| ^ (1 + 2 * β)) := by
            rw [← Real.rpow_natCast]; norm_num; ring
      _ = C' * |y - x| ^ p := by
            rw [← Real.rpow_sub hr]
            congr 2
            dsimp [p]
            ring

/-- Symmetric three-point finite-difference stencil for the generalized second derivative
$\overline{u''_i}$ on a uniform grid of spacing $h$. -/
noncomputable def ubarSecond1DDisc (h c_im12 c_i c_ip12 u_im1 u_i u_ip1 : ℝ) : ℝ :=
  let k_m := c_i * (2 * c_im12 - c_i)
  let k_p := c_i * (2 * c_ip12 - c_i)
  (k_m * u_im1 - (k_m + k_p) * u_i + k_p * u_ip1) / h ^ 2

/-- Definitional unfolding of `ubarSecond1DDisc`. -/
theorem ubarSecond1DDisc_def (h c_im12 c_i c_ip12 u_im1 u_i u_ip1 : ℝ) :
    ubarSecond1DDisc h c_im12 c_i c_ip12 u_im1 u_i u_ip1 =
      let k_m := c_i * (2 * c_im12 - c_i)
      let k_p := c_i * (2 * c_ip12 - c_i)
      (k_m * u_im1 - (k_m + k_p) * u_i + k_p * u_ip1) / h ^ 2 :=
  rfl

/-- Expanded flux-difference form of `ubarSecond1DDisc` before grouping $k_{i\pm 1}$. -/
theorem ubarSecond1DDisc_eq_expanded (h c_im12 c_i c_ip12 u_im1 u_i u_ip1 : ℝ) :
    ubarSecond1DDisc h c_im12 c_i c_ip12 u_im1 u_i u_ip1 =
      c_i * (2 * (c_im12 * u_im1 - (c_im12 + c_ip12) * u_i + c_ip12 * u_ip1) -
        (c_i * u_im1 - 2 * c_i * u_i + c_i * u_ip1)) / h ^ 2 := by
  rw [ubarSecond1DDisc_def]
  dsimp only
  ring

/-- Midpoint-average specialization $c_{i-1/2} = \frac{1}{2}(c_{i-1} + c_i)$,
$c_{i+1/2} = \frac{1}{2}(c_i + c_{i+1})$, yielding $k_{i\pm 1} = c_i c_{i\pm 1}$. -/
theorem ubarSecond1DDisc_midpoint (h c_im1 c_i c_ip1 u_im1 u_i u_ip1 : ℝ) :
    ubarSecond1DDisc h ((c_im1 + c_i) / 2) c_i ((c_i + c_ip1) / 2) u_im1 u_i u_ip1 =
      ((c_i * c_im1) * u_im1 - (c_i * c_im1 + c_i * c_ip1) * u_i +
        (c_i * c_ip1) * u_ip1) / h ^ 2 := by
  rw [ubarSecond1DDisc_def]
  dsimp only
  ring

/-- Constant-diffusivity reduction: when $c_{i-1/2} = c_{i+1/2} = c_i = \sqrt{\kappa}$ for
$\kappa \ge 0$, `ubarSecond1DDisc` reduces to the classical 3-point Laplacian stencil
$(\kappa u_{i-1} - 2\kappa u_i + \kappa u_{i+1}) / h^2$. -/
theorem ubarSecond1DDisc_const {κ : ℝ} (hκ : 0 ≤ κ) (h u_im1 u_i u_ip1 : ℝ) :
    ubarSecond1DDisc h (Real.sqrt κ) (Real.sqrt κ) (Real.sqrt κ) u_im1 u_i u_ip1 =
      (κ * u_im1 - 2 * κ * u_i + κ * u_ip1) / h ^ 2 := by
  rw [ubarSecond1DDisc_def]
  dsimp only
  have hsq : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ
  have hk : Real.sqrt κ * (2 * Real.sqrt κ - Real.sqrt κ) = κ := by
    calc
      Real.sqrt κ * (2 * Real.sqrt κ - Real.sqrt κ)
          = Real.sqrt κ * Real.sqrt κ := by ring
      _ = κ := hsq
  rw [hk]
  ring

/-- Dense off-diagonal interaction matrix $B \in \mathbb{R}^{N \times N}$ with entries
$B_{ij} = -2 h \gamma(x_i, x_j)$ for $i \ne j$ and $B_{ii} = 0$. -/
noncomputable def denseOffDiag1D {N : ℕ} (h : ℝ) (c : ℝ → ℝ) (β : ℝ)
    (x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else -2 * h * symmKernel1D c β (x i) (x j)

/-- Definitional unfolding of `denseOffDiag1D`. -/
theorem denseOffDiag1D_def {N : ℕ} (h : ℝ) (c : ℝ → ℝ) (β : ℝ)
    (x : Fin N → ℝ) :
    denseOffDiag1D h c β x =
      Matrix.of fun i j ↦ if i = j then 0 else -2 * h * symmKernel1D c β (x i) (x j) :=
  rfl

/-- Symmetry of the dense off-diagonal matrix $B$. -/
theorem denseOffDiag1D_isSymm {N : ℕ} (h : ℝ) (c : ℝ → ℝ) (β : ℝ) (x : Fin N → ℝ) :
    (denseOffDiag1D h c β x).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  rw [denseOffDiag1D_def, Matrix.of_apply, Matrix.of_apply]
  split_ifs with hji hij1 hij2 <;> simp_all [symmKernel1D_symm]

/-- Diagonal lumped matrix $D \in \mathbb{R}^{N \times N}$ incorporating interior off-diagonal
weights and extended exterior Dirichlet grid points $x^{\mathrm{ext}}_m \in \Omega_0$. -/
noncomputable def diagLump1D {N M : ℕ} (h : ℝ) (c : ℝ → ℝ) (β : ℝ)
    (x : Fin N → ℝ) (xExt : Fin M → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i ↦
    2 * h * (∑ j ∈ Finset.univ.erase i, symmKernel1D c β (x i) (x j)) +
      2 * h * (∑ m : Fin M, symmKernel1D c β (x i) (xExt m))

/-- Definitional unfolding of `diagLump1D`. -/
theorem diagLump1D_def {N M : ℕ} (h : ℝ) (c : ℝ → ℝ) (β : ℝ)
    (x : Fin N → ℝ) (xExt : Fin M → ℝ) :
    diagLump1D h c β x xExt =
      Matrix.diagonal fun i ↦
        2 * h * (∑ j ∈ Finset.univ.erase i, symmKernel1D c β (x i) (x j)) +
          2 * h * (∑ m : Fin M, symmKernel1D c β (x i) (xExt m)) :=
  rfl

/-- Symmetry of the diagonal matrix $D$. -/
theorem diagLump1D_isSymm {N M : ℕ} (h : ℝ) (c : ℝ → ℝ) (β : ℝ)
    (x : Fin N → ℝ) (xExt : Fin M → ℝ) :
    (diagLump1D h c β x xExt).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Symmetric tridiagonal regularization matrix $C \in \mathbb{R}^{N \times N}$ with diagonal
entries `diag` and symmetric super/sub-diagonal couplings `off`. -/
def tridiagCorr1D {N : ℕ} (diag off : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then diag i
    else if j.1 = i.1 + 1 then off i
    else if i.1 = j.1 + 1 then off j
    else 0

/-- Definitional unfolding of `tridiagCorr1D`. -/
theorem tridiagCorr1D_def {N : ℕ} (diag off : Fin N → ℝ) :
    tridiagCorr1D diag off =
      Matrix.of fun i j ↦
        if i = j then diag i
        else if j.1 = i.1 + 1 then off i
        else if i.1 = j.1 + 1 then off j
        else 0 :=
  rfl

/-- Symmetry of `tridiagCorr1D`. -/
theorem tridiagCorr1D_isSymm {N : ℕ} (diag off : Fin N → ℝ) :
    (tridiagCorr1D diag off).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  rw [tridiagCorr1D_def, Matrix.of_apply, Matrix.of_apply]
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  split_ifs <;> simp only [Fin.mk.injEq] at * <;> first | subst_vars; rfl | omega

/-- Variable-diffusivity tridiagonal regularization matrix $C$ with symmetric off-diagonal couplings
$-(w\,k_{i+1}) / h^2$ for $k_{i+1} = c_i c_{i+1}$. -/
noncomputable def tridiagCorr1DKappa {N : ℕ} (h w : ℝ) (c : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  tridiagCorr1D
    (fun i ↦
      w * ((if 0 < i.1 then c i * c ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ else 0) +
        (if hiN : i.1 + 1 < N then c i * c ⟨i.1 + 1, hiN⟩ else 0)) / h ^ 2)
    (fun i ↦
      if hiN : i.1 + 1 < N then -(w * (c i * c ⟨i.1 + 1, hiN⟩)) / h ^ 2 else 0)

/-- Definitional unfolding of `tridiagCorr1DKappa`. -/
theorem tridiagCorr1DKappa_def {N : ℕ} (h w : ℝ) (c : Fin N → ℝ) :
    tridiagCorr1DKappa h w c =
      tridiagCorr1D
        (fun i ↦
          w * ((if 0 < i.1 then
              c i * c ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
            else 0) +
            (if hiN : i.1 + 1 < N then c i * c ⟨i.1 + 1, hiN⟩ else 0)) / h ^ 2)
        (fun i ↦
          if hiN : i.1 + 1 < N then -(w * (c i * c ⟨i.1 + 1, hiN⟩)) / h ^ 2 else 0) :=
  rfl

/-- Symmetry of `tridiagCorr1DKappa`. -/
theorem tridiagCorr1DKappa_isSymm {N : ℕ} (h w : ℝ) (c : Fin N → ℝ) :
    (tridiagCorr1DKappa h w c).IsSymm :=
  tridiagCorr1D_isSymm _ _

/-- Assembled discrete 1D operator $A = B + D + C \in \mathbb{R}^{N \times N}$. -/
noncomputable def discreteOp1D {N M : ℕ} (h : ℝ) (c : ℝ → ℝ) (β : ℝ)
    (x : Fin N → ℝ) (xExt : Fin M → ℝ) (diag off : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  denseOffDiag1D h c β x + diagLump1D h c β x xExt + tridiagCorr1D diag off

/-- Definitional unfolding of `discreteOp1D`. -/
theorem discreteOp1D_def {N M : ℕ} (h : ℝ) (c : ℝ → ℝ) (β : ℝ)
    (x : Fin N → ℝ) (xExt : Fin M → ℝ) (diag off : Fin N → ℝ) :
    discreteOp1D h c β x xExt diag off =
      denseOffDiag1D h c β x + diagLump1D h c β x xExt + tridiagCorr1D diag off :=
  rfl

/-- Symmetry of the assembled discrete 1D operator $A = B + D + C$. -/
theorem discreteOp1D_isSymm {N M : ℕ} (h : ℝ) (c : ℝ → ℝ) (β : ℝ)
    (x : Fin N → ℝ) (xExt : Fin M → ℝ) (diag off : Fin N → ℝ) :
    (discreteOp1D h c β x xExt diag off).IsSymm :=
  ((denseOffDiag1D_isSymm h c β x).add (diagLump1D_isSymm h c β x xExt)).add
    (tridiagCorr1D_isSymm diag off)

/-- Variable-diffusivity discrete 1D operator $A = B + D + C_\kappa$. -/
noncomputable def discreteOp1DKappa {N M : ℕ} (h w : ℝ) (c : ℝ → ℝ) (β : ℝ)
    (x : Fin N → ℝ) (xExt : Fin M → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  denseOffDiag1D h c β x + diagLump1D h c β x xExt + tridiagCorr1DKappa h w (fun i ↦ c (x i))

/-- Definitional unfolding of `discreteOp1DKappa`. -/
theorem discreteOp1DKappa_def {N M : ℕ} (h w : ℝ) (c : ℝ → ℝ) (β : ℝ)
    (x : Fin N → ℝ) (xExt : Fin M → ℝ) :
    discreteOp1DKappa h w c β x xExt =
      denseOffDiag1D h c β x + diagLump1D h c β x xExt + tridiagCorr1DKappa h w (fun i ↦ c (x i)) :=
  rfl

/-- Symmetry of the variable-diffusivity discrete 1D operator $A = B + D + C_\kappa$. -/
theorem discreteOp1DKappa_isSymm {N M : ℕ} (h w : ℝ) (c : ℝ → ℝ) (β : ℝ)
    (x : Fin N → ℝ) (xExt : Fin M → ℝ) :
    (discreteOp1DKappa h w c β x xExt).IsSymm :=
  ((denseOffDiag1D_isSymm h c β x).add (diagLump1D_isSymm h c β x xExt)).add
    (tridiagCorr1DKappa_isSymm h w _)

end VariableDiffusivity1D

/-! ### Section 3.2: 1D variable fractional order singularity subtraction -/

section VariableOrder1D

/-- One-dimensional symmetric variable-order fractional kernel
$$\gamma(x, y) = \frac{1}{|y - x|^{1 + \beta(x) + \beta(y)}}.$$ -/
noncomputable def varOrderKernel1D (β : ℝ → ℝ) (x y : ℝ) : ℝ :=
  1 / |y - x| ^ (1 + β x + β y)

/-- Definitional unfolding of `varOrderKernel1D`. -/
theorem varOrderKernel1D_def (β : ℝ → ℝ) (x y : ℝ) :
    varOrderKernel1D β x y = 1 / |y - x| ^ (1 + β x + β y) :=
  rfl

/-- Symmetry of `varOrderKernel1D`: $\gamma(y, x) = \gamma(x, y)$. -/
theorem varOrderKernel1D_symm (β : ℝ → ℝ) (x y : ℝ) :
    varOrderKernel1D β y x = varOrderKernel1D β x y := by
  rw [varOrderKernel1D_def, varOrderKernel1D_def, abs_sub_comm]
  congr 2
  ring

/-- Variable-order local desingularization term
$$\frac{w_\delta(y - x)\,\left(u''(x)(y - x)^2 - 2 u'(x)\beta'(x)(y - x)^2 \log|y - x|\right)}
  {|y - x|^{1 + 2\beta(x)}}.$$ -/
noncomputable def desingVarOrder1D (δ β β' u' u'' x y : ℝ) : ℝ :=
  windowFn δ (y - x) *
    (u'' * (y - x) ^ 2 - 2 * u' * β' * (y - x) ^ 2 * Real.log |y - x|) /
      |y - x| ^ (1 + 2 * β)

/-- Definitional unfolding of `desingVarOrder1D`. -/
theorem desingVarOrder1D_def (δ β β' u' u'' x y : ℝ) :
    desingVarOrder1D δ β β' u' u'' x y =
      windowFn δ (y - x) *
        (u'' * (y - x) ^ 2 - 2 * u' * β' * (y - x) ^ 2 * Real.log |y - x|) /
          |y - x| ^ (1 + 2 * β) :=
  rfl

/-- Exponential factorization of the variable-order power kernel for $y \ne x$:
$$|y - x|^{-(1 + \beta(x) + \beta(y))}
  = |y - x|^{-(1 + 2\beta(x))} \exp\left(-(\beta(y) - \beta(x))\log|y - x|\right).$$ -/
theorem varOrderKernel1D_rpow_eq_mul_exp (β : ℝ → ℝ) {x y : ℝ} (hxy : y ≠ x) :
    |y - x| ^ (-(1 + β x + β y)) =
      |y - x| ^ (-(1 + 2 * β x)) * Real.exp (-(β y - β x) * Real.log |y - x|) := by
  have hr : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  rw [Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hr, ← Real.exp_add]
  congr 1
  ring

/-- Quotient form of the variable-order exponential factorization for $y \ne x$. -/
theorem varOrderKernel1D_eq_div_mul_exp (β : ℝ → ℝ) {x y : ℝ} (hxy : y ≠ x) :
    varOrderKernel1D β x y =
      (1 / |y - x| ^ (1 + 2 * β x)) * Real.exp (-(β y - β x) * Real.log |y - x|) := by
  have hr : 0 ≤ |y - x| := abs_nonneg _
  rw [varOrderKernel1D_def, one_div, ← Real.rpow_neg hr,
    varOrderKernel1D_rpow_eq_mul_exp β hxy, one_div, ← Real.rpow_neg hr]

private lemma desingVarOrder1D_ae_eq (δ β β' u' u'' x : ℝ) :
    (fun y : ℝ ↦ desingVarOrder1D δ β β' u' u'' x y) =ᵐ[volume]
      fun y : ℝ ↦
        u'' * (windowFn δ (y - x) / |y - x| ^ (2 * β - 1)) -
          (2 * u' * β') * (windowFn δ (y - x) * Real.log |y - x| / |y - x| ^ (2 * β - 1)) := by
  filter_upwards [ae_ne_point x] with y hy
  have hr : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hy)
  have hsq : (y - x) ^ 2 = |y - x| ^ (2 : ℝ) := by
    rw [← sq_abs, Real.rpow_two]
  have hdiv : |y - x| ^ (2 : ℝ) / |y - x| ^ (1 + 2 * β) = 1 / |y - x| ^ (2 * β - 1) := by
    rw [← Real.rpow_sub hr, one_div, ← Real.rpow_neg hr.le]
    congr 1
    ring
  rw [desingVarOrder1D_def]
  calc
    windowFn δ (y - x) *
        (u'' * (y - x) ^ 2 - 2 * u' * β' * (y - x) ^ 2 * Real.log |y - x|) /
          |y - x| ^ (1 + 2 * β)
        = (u'' * windowFn δ (y - x) - 2 * u' * β' * windowFn δ (y - x) * Real.log |y - x|) *
            ((y - x) ^ 2 / |y - x| ^ (1 + 2 * β)) := by ring
    _ = (u'' * windowFn δ (y - x) - 2 * u' * β' * windowFn δ (y - x) * Real.log |y - x|) *
            (1 / |y - x| ^ (2 * β - 1)) := by rw [hsq, hdiv]
    _ = u'' * (windowFn δ (y - x) / |y - x| ^ (2 * β - 1)) -
          (2 * u' * β') * (windowFn δ (y - x) * Real.log |y - x| / |y - x| ^ (2 * β - 1)) := by
          ring

/-- Regularized 1D variable-order integral splitting: for $B(x, \delta) \subseteq S$,
$\delta > 0$, and $\beta(x) \in (0, 1)$,
$$-2 \int_S (u(y) - u(x))\,\gamma(x, y)\,dy
  = \int_S \left[-2(u(y) - u(x))\,\gamma(x, y) + \mathrm{desingVarOrder1D}\right] dy
  - u'' \int_{\mathbb{R}} \frac{w_\delta(t)}{|t|^{2\beta(x) - 1}}\,dt
  + 2 u' \beta' \int_{\mathbb{R}} \frac{w_\delta(t)\log|t|}{|t|^{2\beta(x) - 1}}\,dt.$$ -/
theorem varOrderOp1D_eq_regularized_sub {S : Set ℝ} {β u : ℝ → ℝ} {δ β' u' u'' x : ℝ}
    (hδ : 0 < δ) (hβ : β x ∈ Ioo (0 : ℝ) 1) (hball : Metric.ball x δ ⊆ S)
    (hIntOp : IntegrableOn (fun y ↦ (u y - u x) * varOrderKernel1D β x y) S) :
    -2 * ∫ y in S, (u y - u x) * varOrderKernel1D β x y =
      (∫ y in S, (-2 * (u y - u x) * varOrderKernel1D β x y +
        desingVarOrder1D δ (β x) β' u' u'' x y)) -
      u'' * (∫ t, windowFn δ t / |t| ^ (2 * β x - 1)) +
      2 * u' * β' * (∫ t, windowFn δ t * Real.log |t| / |t| ^ (2 * β x - 1)) := by
  let f₁ : ℝ → ℝ := fun y ↦ u'' * (windowFn δ (y - x) / |y - x| ^ (2 * β x - 1))
  let f₂ : ℝ → ℝ :=
    fun y ↦ (2 * u' * β') * (windowFn δ (y - x) * Real.log |y - x| / |y - x| ^ (2 * β x - 1))
  have hInt1 : IntegrableOn f₁ S :=
    (((integrable_windowFn_div_rpow hδ hβ).comp_sub_right x).const_mul u'').integrableOn
  have hInt2 : IntegrableOn f₂ S :=
    (((integrable_windowFn_mul_log_div_rpow hδ hβ).comp_sub_right x).const_mul
      (2 * u' * β')).integrableOn
  have hIntDes : IntegrableOn (fun y ↦ desingVarOrder1D δ (β x) β' u' u'' x y) S :=
    (hInt1.sub hInt2).congr_fun_ae
      (ae_restrict_of_ae (desingVarOrder1D_ae_eq δ (β x) β' u' u'' x).symm)
  have hval1 : ∫ y in S, f₁ y = u'' * ∫ t, windowFn δ t / |t| ^ (2 * β x - 1) := by
    dsimp only [f₁]
    rw [integral_const_mul]
    congr 1
    have hpt :
        (fun y ↦ windowFn δ (y - x) / |y - x| ^ (2 * β x - 1)) =
          fun y ↦ (1 / |y - x| ^ (2 * β x - 1)) * windowFn δ (y - x) := by
      ext y; ring
    rw [hpt, setIntegral_windowFn_sub_eq_integral (f := fun t ↦ 1 / |t| ^ (2 * β x - 1)) hball]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    ring
  have hval2 :
      ∫ y in S, f₂ y =
        2 * u' * β' * ∫ t, windowFn δ t * Real.log |t| / |t| ^ (2 * β x - 1) := by
    dsimp only [f₂]
    rw [integral_const_mul]
    congr 1
    have hpt :
        (fun y ↦ windowFn δ (y - x) * Real.log |y - x| / |y - x| ^ (2 * β x - 1)) =
          fun y ↦ (Real.log |y - x| / |y - x| ^ (2 * β x - 1)) * windowFn δ (y - x) := by
      ext y; ring
    rw [hpt,
      setIntegral_windowFn_sub_eq_integral
        (f := fun t ↦ Real.log |t| / |t| ^ (2 * β x - 1)) hball]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    ring
  have hDesVal :
      ∫ y in S, desingVarOrder1D δ (β x) β' u' u'' x y =
        u'' * (∫ t, windowFn δ t / |t| ^ (2 * β x - 1)) -
          2 * u' * β' * (∫ t, windowFn δ t * Real.log |t| / |t| ^ (2 * β x - 1)) := by
    rw [integral_congr_ae (ae_restrict_of_ae (desingVarOrder1D_ae_eq δ (β x) β' u' u'' x)),
      integral_sub hInt1 hInt2, hval1, hval2]
  have hAdd :
      ∫ y in S, (-2 * (u y - u x) * varOrderKernel1D β x y +
        desingVarOrder1D δ (β x) β' u' u'' x y) =
      (∫ y in S, (-2) * ((u y - u x) * varOrderKernel1D β x y)) +
        ∫ y in S, desingVarOrder1D δ (β x) β' u' u'' x y := by
    have hpt :
        (fun y ↦ -2 * (u y - u x) * varOrderKernel1D β x y +
          desingVarOrder1D δ (β x) β' u' u'' x y) =
        fun y ↦ (-2) * ((u y - u x) * varOrderKernel1D β x y) +
          desingVarOrder1D δ (β x) β' u' u'' x y := by
      ext y; ring
    rw [hpt, integral_add (hIntOp.const_mul (-2)) hIntDes]
  rw [hAdd, integral_const_mul, hDesVal]
  ring

/-- Dense off-diagonal variable-order matrix $B_{\mathrm{var}} \in \mathbb{R}^{N \times N}$. -/
noncomputable def denseOffDiagVarOrder1D {N : ℕ} (h : ℝ) (β : ℝ → ℝ)
    (x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else -2 * h * varOrderKernel1D β (x i) (x j)

/-- Definitional unfolding of `denseOffDiagVarOrder1D`. -/
theorem denseOffDiagVarOrder1D_def {N : ℕ} (h : ℝ) (β : ℝ → ℝ) (x : Fin N → ℝ) :
    denseOffDiagVarOrder1D h β x =
      Matrix.of fun i j ↦ if i = j then 0 else -2 * h * varOrderKernel1D β (x i) (x j) :=
  rfl

/-- Symmetry of $B_{\mathrm{var}}$. -/
theorem denseOffDiagVarOrder1D_isSymm {N : ℕ} (h : ℝ) (β : ℝ → ℝ) (x : Fin N → ℝ) :
    (denseOffDiagVarOrder1D h β x).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  rw [denseOffDiagVarOrder1D_def, Matrix.of_apply, Matrix.of_apply]
  split_ifs with hji hij1 hij2 <;> simp_all [varOrderKernel1D_symm]

/-- Diagonal lumped variable-order matrix $D_{\mathrm{var}} \in \mathbb{R}^{N \times N}$. -/
noncomputable def diagLumpVarOrder1D {N M : ℕ} (h : ℝ) (β : ℝ → ℝ)
    (x : Fin N → ℝ) (xExt : Fin M → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i ↦
    2 * h * (∑ j ∈ Finset.univ.erase i, varOrderKernel1D β (x i) (x j)) +
      2 * h * (∑ m : Fin M, varOrderKernel1D β (x i) (xExt m))

/-- Definitional unfolding of `diagLumpVarOrder1D`. -/
theorem diagLumpVarOrder1D_def {N M : ℕ} (h : ℝ) (β : ℝ → ℝ)
    (x : Fin N → ℝ) (xExt : Fin M → ℝ) :
    diagLumpVarOrder1D h β x xExt =
      Matrix.diagonal fun i ↦
        2 * h * (∑ j ∈ Finset.univ.erase i, varOrderKernel1D β (x i) (x j)) +
          2 * h * (∑ m : Fin M, varOrderKernel1D β (x i) (xExt m)) :=
  rfl

/-- Symmetry of $D_{\mathrm{var}}$. -/
theorem diagLumpVarOrder1D_isSymm {N M : ℕ} (h : ℝ) (β : ℝ → ℝ)
    (x : Fin N → ℝ) (xExt : Fin M → ℝ) :
    (diagLumpVarOrder1D h β x xExt).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Tridiagonal regularization matrix $C_{\mathrm{var}} \in \mathbb{R}^{N \times N}$ arising from
$O(h^2)$ central differences for $u''_i$ and $u'_i$ with node-dependent quadrature weights
$w_{a, i}, w_{b, i}$ and order gradients $\beta'_i$. -/
noncomputable def tridiagCorrVarOrder1D {N : ℕ} (h : ℝ) (wa wb β' : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then -2 * wa i / h ^ 2
    else if j.1 = i.1 + 1 then wa i / h ^ 2 - wb i * β' i / h
    else if i.1 = j.1 + 1 then wa i / h ^ 2 + wb i * β' i / h
    else 0

/-- Definitional unfolding of `tridiagCorrVarOrder1D`. -/
theorem tridiagCorrVarOrder1D_def {N : ℕ} (h : ℝ) (wa wb β' : Fin N → ℝ) :
    tridiagCorrVarOrder1D h wa wb β' =
      Matrix.of fun i j ↦
        if i = j then -2 * wa i / h ^ 2
        else if j.1 = i.1 + 1 then wa i / h ^ 2 - wb i * β' i / h
        else if i.1 = j.1 + 1 then wa i / h ^ 2 + wb i * β' i / h
        else 0 :=
  rfl

/-- Unsymmetrized discrete variable-order operator
$A_{\mathrm{var}} = B_{\mathrm{var}} + D_{\mathrm{var}} + C_{\mathrm{var}}$. -/
noncomputable def discreteVarOrderOp1D {N M : ℕ} (h : ℝ) (β : ℝ → ℝ)
    (x : Fin N → ℝ) (xExt : Fin M → ℝ) (wa wb β' : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  denseOffDiagVarOrder1D h β x + diagLumpVarOrder1D h β x xExt + tridiagCorrVarOrder1D h wa wb β'

/-- Definitional unfolding of `discreteVarOrderOp1D`. -/
theorem discreteVarOrderOp1D_def {N M : ℕ} (h : ℝ) (β : ℝ → ℝ)
    (x : Fin N → ℝ) (xExt : Fin M → ℝ) (wa wb β' : Fin N → ℝ) :
    discreteVarOrderOp1D h β x xExt wa wb β' =
      denseOffDiagVarOrder1D h β x + diagLumpVarOrder1D h β x xExt +
        tridiagCorrVarOrder1D h wa wb β' :=
  rfl

/-- Symmetric part $\frac{1}{2}(C + C^T)$ of a square real matrix $C$. -/
noncomputable def symmPart {N : ℕ} (C : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 / 2 : ℝ) • (C + Cᵀ)

/-- Definitional unfolding of `symmPart`. -/
theorem symmPart_def {N : ℕ} (C : Matrix (Fin N) (Fin N) ℝ) :
    symmPart C = (1 / 2 : ℝ) • (C + Cᵀ) :=
  rfl

/-- Symmetry of $\frac{1}{2}(C + C^T)$ for any matrix $C$. -/
theorem symmPart_isSymm {N : ℕ} (C : Matrix (Fin N) (Fin N) ℝ) :
    (symmPart C).IsSymm := by
  rw [symmPart_def]
  exact (Matrix.isSymm_add_transpose_self C).smul _

/-- Symmetrized discrete variable-order operator
$A_{\mathrm{var}}^{\mathrm{sym}} = B_{\mathrm{var}} + D_{\mathrm{var}}
  + \frac{1}{2}(C_{\mathrm{var}} + C_{\mathrm{var}}^T)$. -/
noncomputable def symmDiscreteVarOrderOp1D {N M : ℕ} (h : ℝ) (β : ℝ → ℝ)
    (x : Fin N → ℝ) (xExt : Fin M → ℝ) (wa wb β' : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  denseOffDiagVarOrder1D h β x + diagLumpVarOrder1D h β x xExt +
    symmPart (tridiagCorrVarOrder1D h wa wb β')

/-- Definitional unfolding of `symmDiscreteVarOrderOp1D`. -/
theorem symmDiscreteVarOrderOp1D_def {N M : ℕ} (h : ℝ) (β : ℝ → ℝ)
    (x : Fin N → ℝ) (xExt : Fin M → ℝ) (wa wb β' : Fin N → ℝ) :
    symmDiscreteVarOrderOp1D h β x xExt wa wb β' =
      denseOffDiagVarOrder1D h β x + diagLumpVarOrder1D h β x xExt +
        symmPart (tridiagCorrVarOrder1D h wa wb β') :=
  rfl

/-- Symmetry of the symmetrized discrete variable-order operator
$A_{\mathrm{var}}^{\mathrm{sym}}$. -/
theorem symmDiscreteVarOrderOp1D_isSymm {N M : ℕ} (h : ℝ) (β : ℝ → ℝ)
    (x : Fin N → ℝ) (xExt : Fin M → ℝ) (wa wb β' : Fin N → ℝ) :
    (symmDiscreteVarOrderOp1D h β x xExt wa wb β').IsSymm :=
  ((denseOffDiagVarOrder1D_isSymm h β x).add (diagLumpVarOrder1D_isSymm h β x xExt)).add
    (symmPart_isSymm _)

end VariableOrder1D

/-! ### Appendix A: Non-symmetric 1D regularization and errata repairs -/

section NonSymmetric1D

/-- One-dimensional non-symmetric fractional gradient kernel
$$K_{\mathrm{ns}}(x, y) = \frac{y - x}{|y - x|^{\beta + 2}}.$$ -/
noncomputable def nonSymmKernel1D (β x y : ℝ) : ℝ :=
  (y - x) / |y - x| ^ (β + 2)

/-- Definitional unfolding of `nonSymmKernel1D`. -/
theorem nonSymmKernel1D_def (β x y : ℝ) :
    nonSymmKernel1D β x y = (y - x) / |y - x| ^ (β + 2) :=
  rfl

/-- Local polynomial desingularization integrand for the non-symmetric 1D fractional gradient:
$$\frac{(y - x)\,w_\delta(y - x)\,[u_0 + u'(y - x)]}{|y - x|^{\beta + 2}}.$$ -/
noncomputable def desingNonSymm1D (δ β u₀ u' x y : ℝ) : ℝ :=
  (y - x) * windowFn δ (y - x) * (u₀ + u' * (y - x)) / |y - x| ^ (β + 2)

/-- Definitional unfolding of `desingNonSymm1D`. -/
theorem desingNonSymm1D_def (δ β u₀ u' x y : ℝ) :
    desingNonSymm1D δ β u₀ u' x y =
      (y - x) * windowFn δ (y - x) * (u₀ + u' * (y - x)) / |y - x| ^ (β + 2) :=
  rfl

/-- Pointwise odd-plus-even decomposition of `desingNonSymm1D` for $\beta > 0$:
$$\mathrm{desingNonSymm1D}
  = \frac{(y - x)\,w_\delta(y - x)\,u_0}{|y - x|^{\beta + 2}}
  + u'\,\frac{w_\delta(y - x)}{|y - x|^\beta}.$$ -/
theorem desingNonSymm1D_eq_odd_add_even {β : ℝ} (hβ : 0 < β) (δ u₀ u' x y : ℝ) :
    desingNonSymm1D δ β u₀ u' x y =
      (y - x) * windowFn δ (y - x) * u₀ / |y - x| ^ (β + 2) +
      u' * (windowFn δ (y - x) / |y - x| ^ β) := by
  rw [desingNonSymm1D_def]
  rcases eq_or_ne y x with rfl | hyx
  · simp [Real.zero_rpow hβ.ne']
  · have hr : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hyx)
    have hsq : (y - x) ^ 2 = |y - x| ^ (2 : ℝ) := by
      rw [← sq_abs, Real.rpow_two]
    have hpow : |y - x| ^ (β + 2) = |y - x| ^ β * |y - x| ^ (2 : ℝ) :=
      Real.rpow_add hr β 2
    have hdiv : (y - x) ^ 2 / |y - x| ^ (β + 2) = 1 / |y - x| ^ β := by
      rw [hsq, hpow, div_mul_eq_div_div, div_right_comm,
        div_self (Real.rpow_pos_of_pos hr 2).ne', one_div]
    calc
      (y - x) * windowFn δ (y - x) * (u₀ + u' * (y - x)) / |y - x| ^ (β + 2)
          = (y - x) * windowFn δ (y - x) * u₀ / |y - x| ^ (β + 2) +
              u' * windowFn δ (y - x) * ((y - x) ^ 2 / |y - x| ^ (β + 2)) := by ring
      _ = (y - x) * windowFn δ (y - x) * u₀ / |y - x| ^ (β + 2) +
              u' * (windowFn δ (y - x) / |y - x| ^ β) := by rw [hdiv]; ring

/-- Exact regularized splitting for the 1D non-symmetric fractional gradient integral:
when $B(x, \delta) \subseteq S$, $\delta > 0$, and $\beta \in (0, 1)$,
$$\int_S \frac{y - x}{|y - x|^{\beta + 2}}\,u(y)\,dy
  = \int_S \left[\frac{y - x}{|y - x|^{\beta + 2}}\,u(y)
    - u'\,\frac{w_\delta(y - x)}{|y - x|^\beta}\right] dy
  + u' \int_{\mathbb{R}} \frac{w_\delta(t)}{|t|^\beta}\,dt.$$ -/
theorem nonSymmOp1D_eq_regularized_add {S : Set ℝ} {β u : ℝ → ℝ} {δ u' x : ℝ}
    (hδ : 0 < δ) (hβ : β x ∈ Ioo (0 : ℝ) 1) (hball : Metric.ball x δ ⊆ S)
    (hIntOp : IntegrableOn (fun y ↦ nonSymmKernel1D (β x) x y * u y) S) :
    ∫ y in S, nonSymmKernel1D (β x) x y * u y =
      (∫ y in S, (nonSymmKernel1D (β x) x y * u y -
        u' * (windowFn δ (y - x) / |y - x| ^ β x))) +
      u' * (∫ t, windowFn δ t / |t| ^ β x) := by
  let g : ℝ → ℝ := fun y ↦ u' * (windowFn δ (y - x) / |y - x| ^ β x)
  have hIntG : IntegrableOn g S :=
    (((integrable_windowFn_div_rpow_beta hδ hβ).comp_sub_right x).const_mul u').integrableOn
  have hGVal : ∫ y in S, g y = u' * ∫ t, windowFn δ t / |t| ^ β x := by
    dsimp only [g]
    rw [integral_const_mul]
    congr 1
    have hpt :
        (fun y ↦ windowFn δ (y - x) / |y - x| ^ β x) =
          fun y ↦ (1 / |y - x| ^ β x) * windowFn δ (y - x) := by
      ext y; ring
    rw [hpt, setIntegral_windowFn_sub_eq_integral (f := fun t ↦ 1 / |t| ^ β x) hball]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    ring
  rw [integral_sub hIntOp hIntG, hGVal, sub_add_cancel]

/-- Exact evaluation of the Appendix A desingularization integral with unit outer coefficient:
$$\int_S \frac{(y - x)\,w_\delta(y - x)\,[u_0 + u'(y - x)]}{|y - x|^{\beta + 2}}\,dy
  = u' \int_{\mathbb{R}} \frac{w_\delta(t)}{|t|^\beta}\,dt.$$ -/
theorem integral_desingNonSymm1D_eq {S : Set ℝ} {δ β u₀ u' x : ℝ}
    (hδ : 0 < δ) (hβ : β ∈ Ioo (0 : ℝ) 1) (hball : Metric.ball x δ ⊆ S)
    (hIntDesing : IntegrableOn (fun y ↦ desingNonSymm1D δ β u₀ u' x y) S) :
    ∫ y in S, desingNonSymm1D δ β u₀ u' x y =
      u' * (∫ t, windowFn δ t / |t| ^ β) := by
  let fOdd : ℝ → ℝ := fun y ↦ (y - x) * windowFn δ (y - x) * u₀ / |y - x| ^ (β + 2)
  let fEven : ℝ → ℝ := fun y ↦ u' * (windowFn δ (y - x) / |y - x| ^ β)
  have hIntEven : IntegrableOn fEven S :=
    (((integrable_windowFn_div_rpow_beta hδ hβ).comp_sub_right x).const_mul u').integrableOn
  have hDecomp : ∀ y, desingNonSymm1D δ β u₀ u' x y = fOdd y + fEven y :=
    desingNonSymm1D_eq_odd_add_even hβ.1 δ u₀ u' x
  have hIntOdd : IntegrableOn fOdd S := by
    have hsub : IntegrableOn (fun y ↦ desingNonSymm1D δ β u₀ u' x y - fEven y) S :=
      hIntDesing.sub hIntEven
    refine hsub.congr_fun_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [hDecomp y]
    ring
  have hOddZero : ∫ y in S, fOdd y = 0 := by
    have hS_full : ∫ y in S, fOdd y = ∫ y, fOdd y := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
      have hnot : y ∉ Metric.ball x δ := fun h ↦ hy (hball h)
      rw [Metric.mem_ball, Real.dist_eq, not_lt] at hnot
      simp [fOdd, windowFn_eq_zero_of_le hnot]
    have hB_full : ∫ y in Metric.ball x δ, fOdd y = ∫ y, fOdd y := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, not_lt] at hy
      simp [fOdd, windowFn_eq_zero_of_le hy]
    rw [hS_full, ← hB_full]
    have htrans : ∫ y in Metric.ball x δ, fOdd y = ∫ t in Metric.ball (0 : ℝ) δ, fOdd (x + t) := by
      have hmp : MeasurePreserving (fun t : ℝ ↦ x + t) volume volume :=
        measurePreserving_add_left volume x
      have hpre : (fun t : ℝ ↦ x + t) ⁻¹' Metric.ball x δ = Metric.ball (0 : ℝ) δ := by
        ext t
        simp [Metric.mem_ball]
      rw [← hpre]
      exact (hmp.setIntegral_preimage_emb
        (MeasurableEquiv.addLeft x).measurableEmbedding fOdd (Metric.ball x δ)).symm
    rw [htrans]
    refine integral_odd_eq_zero_of_symm ?_ ?_
    · intro t
      simp [Metric.mem_ball]
    · intro t
      simp only [fOdd, add_sub_cancel_left, windowFn_neg, abs_neg]
      ring
  have hEvenVal : ∫ y in S, fEven y = u' * ∫ t, windowFn δ t / |t| ^ β := by
    dsimp only [fEven]
    rw [integral_const_mul]
    congr 1
    have hpt :
        (fun y ↦ windowFn δ (y - x) / |y - x| ^ β) =
          fun y ↦ (1 / |y - x| ^ β) * windowFn δ (y - x) := by
      ext y; ring
    rw [hpt, setIntegral_windowFn_sub_eq_integral (f := fun t ↦ 1 / |t| ^ β) hball]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    ring
  have hpt : (fun y ↦ desingNonSymm1D δ β u₀ u' x y) = fun y ↦ fOdd y + fEven y := funext hDecomp
  rw [hpt, integral_add hIntOdd hIntEven, hOddZero, zero_add, hEvenVal]

/-- Appendix A counterexample (first unnumbered display after ``):
for $u(y) = 2 y$ at $x = 0$ ($u(0) = 0$, $u'(0) = 2$) on $S = (-1, 1)$ with $\delta = 1$ and
$\beta = 1/2$, multiplying the compensating integral by $u'(0) = 2$ doubles the positive
correction integral and therefore fails to reproduce the original integral. -/
theorem erratum_appA_eq51_counterexample :
    2 * (∫ y in Ioo (-1 : ℝ) 1, desingNonSymm1D 1 (1 / 2) 0 2 0 y) ≠
      ∫ y in Ioo (-1 : ℝ) 1, desingNonSymm1D 1 (1 / 2) 0 2 0 y := by
  have hδ : (0 : ℝ) < 1 := zero_lt_one
  have hβ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hball : Metric.ball (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 1 := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hy
    exact hy
  have hInt : IntegrableOn (fun y ↦ desingNonSymm1D 1 (1 / 2) 0 2 0 y) (Ioo (-1 : ℝ) 1) := by
    have hpt :
        (fun y ↦ desingNonSymm1D 1 (1 / 2) 0 2 0 y) =
          fun y ↦ 2 * (windowFn 1 (y - 0) / |y - 0| ^ (1 / 2 : ℝ)) := by
      ext y
      rw [desingNonSymm1D_eq_odd_add_even hβ.1]
      ring
    rw [hpt]
    exact (((integrable_windowFn_div_rpow_beta hδ hβ).comp_sub_right 0).const_mul 2).integrableOn
  have heval := integral_desingNonSymm1D_eq hδ hβ hball hInt
  have hpos := integral_windowFn_div_rpow_beta_pos hδ hβ
  rw [heval]
  linarith

/-- Discrete non-symmetric fractional flux at node $i$:
$$Q^\beta_{\mathrm{disc}}(x_i) = -\kappa_i\,\omega_i\,F_i.$$ -/
def nonSymmDiscFlux1D (κ ω F : ℝ) : ℝ :=
  -κ * ω * F

/-- Definitional unfolding of `nonSymmDiscFlux1D`. -/
theorem nonSymmDiscFlux1D_def (κ ω F : ℝ) :
    nonSymmDiscFlux1D κ ω F = -κ * ω * F :=
  rfl

/-- Exact forward finite-difference discretization of $\frac{d Q^\beta(x_i)}{dx}$:
$$\frac{1}{h}\left(Q^\beta_{\mathrm{disc}}(x_{i+1}) - Q^\beta_{\mathrm{disc}}(x_i)\right)
  = \frac{-\kappa_{i+1}\omega_{i+1} F_{i+1} + \kappa_i \omega_i F_i}{h}.$$ -/
noncomputable def nonSymmDiscOp1D (h κ_i ω_i F_i κ_ip1 ω_ip1 F_ip1 : ℝ) : ℝ :=
  (nonSymmDiscFlux1D κ_ip1 ω_ip1 F_ip1 - nonSymmDiscFlux1D κ_i ω_i F_i) / h

/-- Definitional unfolding of `nonSymmDiscOp1D`. -/
theorem nonSymmDiscOp1D_def (h κ_i ω_i F_i κ_ip1 ω_ip1 F_ip1 : ℝ) :
    nonSymmDiscOp1D h κ_i ω_i F_i κ_ip1 ω_ip1 F_ip1 =
      (nonSymmDiscFlux1D κ_ip1 ω_ip1 F_ip1 - nonSymmDiscFlux1D κ_i ω_i F_i) / h :=
  rfl

/-- Formula written in ``, which pulls out a common prefactor
$-\kappa_i \omega_i$ instead of evaluating $-\kappa_{i+1}\omega_{i+1}$ on $F_{i+1}$. -/
noncomputable def nonSymmPaperEq58Op1D (h κ_i ω_i F_i F_ip1 : ℝ) : ℝ :=
  -κ_i * ω_i * ((F_ip1 - F_i) / h)

/-- Definitional unfolding of `nonSymmPaperEq58Op1D`. -/
theorem nonSymmPaperEq58Op1D_def (h κ_i ω_i F_i F_ip1 : ℝ) :
    nonSymmPaperEq58Op1D h κ_i ω_i F_i F_ip1 = -κ_i * ω_i * ((F_ip1 - F_i) / h) :=
  rfl

/-- Exact relation between the true discrete flux difference and ``:
$$\frac{Q^\beta(x_{i+1}) - Q^\beta(x_i)}{h}
  = -\kappa_i \omega_i \frac{F_{i+1} - F_i}{h}
    - \frac{\kappa_{i+1}\omega_{i+1} - \kappa_i \omega_i}{h}\,F_{i+1}.$$ -/
theorem nonSymmDiscOp1D_eq_paperEq58_sub (h κ_i ω_i F_i κ_ip1 ω_ip1 F_ip1 : ℝ) :
    nonSymmDiscOp1D h κ_i ω_i F_i κ_ip1 ω_ip1 F_ip1 =
      nonSymmPaperEq58Op1D h κ_i ω_i F_i F_ip1 -
        ((κ_ip1 * ω_ip1 - κ_i * ω_i) / h) * F_ip1 := by
  rw [nonSymmDiscOp1D_def, nonSymmDiscFlux1D_def, nonSymmDiscFlux1D_def, nonSymmPaperEq58Op1D_def]
  ring

/-- For $h \ne 0$, `` agrees with the exact discrete flux difference if and
only if $\kappa_{i+1}\omega_{i+1} = \kappa_i \omega_i$ or $F_{i+1} = 0$. -/
theorem nonSymmDiscOp1D_eq_paperEq58_iff {h : ℝ} (hh : h ≠ 0)
    (κ_i ω_i F_i κ_ip1 ω_ip1 F_ip1 : ℝ) :
    nonSymmDiscOp1D h κ_i ω_i F_i κ_ip1 ω_ip1 F_ip1 =
      nonSymmPaperEq58Op1D h κ_i ω_i F_i F_ip1 ↔
      κ_ip1 * ω_ip1 = κ_i * ω_i ∨ F_ip1 = 0 := by
  rw [nonSymmDiscOp1D_eq_paperEq58_sub, sub_eq_self, mul_eq_zero, div_eq_zero_iff, sub_eq_zero]
  simp [hh]

/-- Appendix A counterexample (``): for spatially varying diffusivity
$\kappa_i = 1$, $\kappa_{i+1} = 2$ ($\omega_i = \omega_{i+1} = 1$, $h = 1$, $F_i = 0$,
$F_{i+1} = 1$), the true flux difference equals $-2$ whereas `` gives $-1$. -/
theorem erratum_appA_eq58_counterexample :
    nonSymmDiscOp1D 1 1 1 0 2 1 1 ≠ nonSymmPaperEq58Op1D 1 1 1 0 1 := by
  rw [nonSymmDiscOp1D_def, nonSymmDiscFlux1D_def, nonSymmDiscFlux1D_def, nonSymmPaperEq58Op1D_def]
  norm_num

end NonSymmetric1D

end Papers.arxiv_2108_12772
