module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hasnaa Alzahrani, George Turkiyyah, Omar Knio, David Keyes, "Space-Fractional Diffusion with
Variable Order and Diffusivity: Discretization and Direct Solution Strategies", arXiv:2108.12772,
https://arxiv.org/abs/2108.12772. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2108_12772.Formulation
public import Papers.arxiv_2108_12772.Window

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Multidimensional Singularity-Aware Discretization

Formalization of the $n$-dimensional singularity subtraction, coordinate-reflection cancellation,
$n = 1$ reduction, $(2n + 1)$-point Cartesian stencil decomposition $A = B + D + C$, and
variable-order logarithmic desingularization from Section 4 of Alzahrani, Turkiyyah, Knio, and
Keyes (`arXiv:2108.12772`).

## Main declarations

* **$n$-dimensional variable diffusivity (``)**:
  - `Papers.arxiv_2108_12772.symmKernelND`,
    `Papers.arxiv_2108_12772.symmOpNDOn`: $n$-dimensional geometric-mean diffusivity kernel
    $c(x) c(y) / \|y - x\|^{n + 2\beta}$ and domain-restricted fractional diffusion operator.
  - `Papers.arxiv_2108_12772.desingFullKappaND`,
    `Papers.arxiv_2108_12772.ubarPartialSqND`,
    `Papers.arxiv_2108_12772.desingDiagKappaND`: full quadratic Taylor desingularization
    numerator, generalized directional second derivative
    $\overline{\partial^2_{dd} u_i} = 2 c_i (\partial_d c_i\,\partial_d u_i
    + c_i \partial^2_{dd} u_i) - c_i^2 \partial^2_{dd} u_i$, and coordinate-diagonalized
    singularity-subtraction term.
  - `Papers.arxiv_2108_12772.integral_desingFullKappaND_eq_diag`,
    `Papers.arxiv_2108_12772.integral_desingDiagKappaND_eq_sum`,
    `Papers.arxiv_2108_12772.symmOpNDOn_eq_regularized_sub`: vanishing of odd linear,
    off-diagonal cross-coordinate, and cubic terms under coordinate reflection and the resulting
    regularized integral splitting.
* **$n = 1$ specialization (``, ``)**:
  - `Papers.arxiv_2108_12772.ubarPartialSqND_one`,
    `Papers.arxiv_2108_12772.desingDiagKappaND_one`,
    `Papers.arxiv_2108_12772.integral_windowND_one_eq_windowFn`,
    `Papers.arxiv_2108_12772.discreteKappaND_one_eq`: exact specialization of the $n$D
    desingularization and discrete quadrature formulas at $n = 1$ to the 1D expressions.
* **$(2n + 1)$-point Cartesian stencil decomposition $A = B + D + C$**:
  - `Papers.arxiv_2108_12772.denseOffDiagND`,
    `Papers.arxiv_2108_12772.diagLumpND`,
    `Papers.arxiv_2108_12772.stencilCorrND`,
    `Papers.arxiv_2108_12772.discreteOpND`: matrix splitting $A = B + D + C$ on a regular
    Cartesian grid, symmetry of $B$, $D$, and uniform-weight $C$, row sparsity bound
    $\le 2n + 1$ ($5$-point in 2D, $7$-point in 3D), and scaled discrete Laplacian reduction
    for constant diffusivity.
* **$n$-dimensional variable fractional order
  (``–``)**:
  - `Papers.arxiv_2108_12772.varOrderKernelND`,
    `Papers.arxiv_2108_12772.desingFullVarOrderND`,
    `Papers.arxiv_2108_12772.desingDiagVarOrderND`: variable-order kernel
    $1 / \|y - x\|^{n + \beta(x) + \beta(y)}$ and full vs. coordinate-diagonalized logarithmic
    desingularization terms.
  - `Papers.arxiv_2108_12772.integral_desingFullVarOrderND_eq_diag`,
    `Papers.arxiv_2108_12772.varOrderOpND_eq_regularized_sub`: off-diagonal cross-term
    cancellation and regularized splitting for variable fractional order $\beta(x)$.

## Source correspondence

- ``, ``, ``:
  `symmKernelND`, `symmOpNDOn`, `symmKernelND_eq_varOrderKernel`,
  `symmOpNDOn_eq_symmFractionalOpOn`.
- ``, ``, ``,
  ``: `desingFullKappaND`, `ubarPartialSqND`, `desingDiagKappaND`,
  `integral_desingFullKappaND_eq_diag`, `integral_desingDiagKappaND_eq_sum`,
  `symmOpNDOn_eq_regularized_sub`, `discreteKappaND_one_eq`, `denseOffDiagND`, `diagLumpND`,
  `stencilCorrND`, `discreteOpND`, `stencilCorrND_row_support_card_le`,
  `stencilCorrND_const_diffusivity`.
- ``, ``, ``,
  ``: `varOrderKernelND`, `varOrderKernelND_eq_rpow_mul_exp`,
  `desingFullVarOrderND`, `desingDiagVarOrderND`, `integral_desingFullVarOrderND_eq_diag`,
  `varOrderOpND_eq_regularized_sub`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter Matrix
open scoped RealInnerProductSpace

namespace Papers.arxiv_2108_12772

private lemma inner_euclideanSpace_eq {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u v = ∑ i : Fin n, u i * v i := by
  simp [PiLp.inner_apply, mul_comm]

private lemma integral_radial_mul_coord_triple_eq_zero {n : ℕ} {g : ℝ → ℝ}
    (p q k : Fin n) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : ∀ t, reflectCoord p t ∈ S ↔ t ∈ S)
    (hSq : ∀ t, reflectCoord q t ∈ S ↔ t ∈ S)
    (hSk : ∀ t, reflectCoord k t ∈ S ↔ t ∈ S) :
    ∫ t in S, g ‖t‖ * (t p * t q * t k) = 0 := by
  have hrefl : ∀ d : Fin n, (∀ t, reflectCoord d t ∈ S ↔ t ∈ S) →
      (∀ t : EuclideanSpace ℝ (Fin n),
        reflectCoord d t p * reflectCoord d t q * reflectCoord d t k = -(t p * t q * t k)) →
      ∫ t in S, g ‖t‖ * (t p * t q * t k) = 0 := by
    intro d hd hodd
    have hpre : reflectCoord d ⁻¹' S = S := Set.ext hd
    have heq : ∫ t in S, g ‖t‖ * (t p * t q * t k) =
        -(∫ t in S, g ‖t‖ * (t p * t q * t k)) := by
      calc
        ∫ t in S, g ‖t‖ * (t p * t q * t k)
            = ∫ t in reflectCoord d ⁻¹' S,
                g ‖reflectCoord d t‖ *
                  (reflectCoord d t p * reflectCoord d t q * reflectCoord d t k) :=
              ((reflectCoord_measurePreserving d).setIntegral_preimage_emb
                (reflectCoord d).toMeasurableEquiv.measurableEmbedding
                (fun t ↦ g ‖t‖ * (t p * t q * t k)) S).symm
        _ = ∫ t in S, -(g ‖t‖ * (t p * t q * t k)) := by
              rw [hpre]
              refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
              dsimp only
              rw [(reflectCoord d).norm_map t, hodd t, mul_neg]
        _ = -(∫ t in S, g ‖t‖ * (t p * t q * t k)) := integral_neg _
    linarith
  by_cases hpq : p = q
  · by_cases hpk : p = k
    · subst hpq hpk; exact hrefl p hS fun t ↦ by simp [mul_neg, neg_mul]
    · subst hpq; exact hrefl k hSk fun t ↦ by simp [hpk, mul_neg]
  · by_cases hpk : p = k
    · subst hpk; exact hrefl q hSq fun t ↦ by simp [hpq, mul_neg, neg_mul]
    · exact hrefl p hS fun t ↦ by simp [Ne.symm hpq, Ne.symm hpk, neg_mul]

private lemma integrable_offDiag_sum {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))} {g : ℝ → ℝ}
    (hg_int : ∀ p q : Fin n, Integrable (fun t : EuclideanSpace ℝ (Fin n) ↦ g ‖t‖ * (t p * t q)))
    (a : Fin n → Fin n → ℝ) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      ∑ p : Fin n, ∑ q : Fin n, if p = q then 0 else
        a p q * (g ‖y - x‖ * ((y - x) p * (y - x) q))) S := by
  refine integrable_finsetSum Finset.univ fun p _ ↦
    integrable_finsetSum Finset.univ fun q _ ↦ ?_
  split_ifs
  · exact integrableOn_zero
  · exact ((hg_int p q).comp_sub_right x).integrableOn.const_mul _

private lemma integral_offDiag_sum_eq_zero {n : ℕ} {δ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hball : Metric.ball x δ ⊆ S) {g : ℝ → ℝ} (hsupp : ∀ r, δ ≤ r → g r = 0)
    (hg_int : ∀ p q : Fin n, Integrable (fun t : EuclideanSpace ℝ (Fin n) ↦ g ‖t‖ * (t p * t q)))
    (a : Fin n → Fin n → ℝ) :
    (∫ y in S, ∑ p : Fin n, ∑ q : Fin n, if p = q then 0 else
      a p q * (g ‖y - x‖ * ((y - x) p * (y - x) q))) = 0 := by
  rw [integral_finsetSum Finset.univ]
  · refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [integral_finsetSum Finset.univ]
    · refine Finset.sum_eq_zero fun q _ ↦ ?_
      split_ifs with hpq
      · simp
      · rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero,
          integral_sub_right_eq_self (fun t : EuclideanSpace ℝ (Fin n) ↦ g ‖t‖ * (t p * t q)) x,
          ← setIntegral_univ,
          integral_radial_mul_coord_mul_coord_eq_zero_of_ne hpq (fun _ ↦ by simp), mul_zero]
        intro y hy
        have hnot : y ∉ Metric.ball x δ := fun h ↦ hy (hball h)
        rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
        simp [hsupp ‖y - x‖ hnot]
    · intro q _
      split_ifs
      · exact integrableOn_zero
      · exact ((hg_int p q).comp_sub_right x).integrableOn.const_mul _
  · intro p _
    refine integrable_finsetSum Finset.univ fun q _ ↦ ?_
    split_ifs
    · exact integrableOn_zero
    · exact ((hg_int p q).comp_sub_right x).integrableOn.const_mul _

private lemma integrable_windowND_coord_mul_coord_div_rpow {n : ℕ} {δ β : ℝ} (hδ : 0 < δ)
    (hβ : β ∈ Ioo (0 : ℝ) 1) (p q : Fin n) :
    Integrable (fun t : EuclideanSpace ℝ (Fin n) ↦
      windowFn δ ‖t‖ / ‖t‖ ^ ((n : ℝ) + 2 * β) * (t p * t q)) := by
  have hdom := (integrable_windowND_coord_sq_div_rpow hδ hβ p).add
    (integrable_windowND_coord_sq_div_rpow hδ hβ q)
  have hmeas : AEStronglyMeasurable (fun t : EuclideanSpace ℝ (Fin n) ↦
      windowFn δ ‖t‖ / ‖t‖ ^ ((n : ℝ) + 2 * β) * (t p * t q)) volume :=
    ((((continuous_windowFn hδ).comp continuous_norm).measurable.div
      (continuous_norm.measurable.pow_const ((n : ℝ) + 2 * β))).mul
      (((EuclideanSpace.proj p).continuous.measurable).mul
        ((EuclideanSpace.proj q).continuous.measurable))).aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (windowFn_nonneg δ ‖t‖),
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg t) _), abs_mul]
  have hamgm : |t p| * |t q| ≤ (t p) ^ 2 + (t q) ^ 2 := by
    nlinarith [sq_nonneg (|t p| - |t q|), sq_abs (t p), sq_abs (t q)]
  calc
    windowFn δ ‖t‖ / ‖t‖ ^ ((n : ℝ) + 2 * β) * (|t p| * |t q|)
        ≤ windowFn δ ‖t‖ / ‖t‖ ^ ((n : ℝ) + 2 * β) * ((t p) ^ 2 + (t q) ^ 2) :=
          mul_le_mul_of_nonneg_left hamgm
            (div_nonneg (windowFn_nonneg δ ‖t‖) (Real.rpow_nonneg (norm_nonneg t) _))
    _ = (windowFn δ ‖t‖ * (t p) ^ 2 / ‖t‖ ^ ((n : ℝ) + 2 * β)) +
          (windowFn δ ‖t‖ * (t q) ^ 2 / ‖t‖ ^ ((n : ℝ) + 2 * β)) := by ring

private lemma integrable_windowND_coord_triple_div_rpow {n : ℕ} {δ β : ℝ} (hδ : 0 < δ)
    (hβ : β ∈ Ioo (0 : ℝ) 1) (p q k : Fin n) :
    Integrable (fun t : EuclideanSpace ℝ (Fin n) ↦
      windowFn δ ‖t‖ / ‖t‖ ^ ((n : ℝ) + 2 * β) * (t p * t q * t k)) := by
  have hdom := ((integrable_windowND_coord_sq_div_rpow hδ hβ p).add
    (integrable_windowND_coord_sq_div_rpow hδ hβ q)).const_mul δ
  have hmeas : AEStronglyMeasurable (fun t : EuclideanSpace ℝ (Fin n) ↦
      windowFn δ ‖t‖ / ‖t‖ ^ ((n : ℝ) + 2 * β) * (t p * t q * t k)) volume :=
    ((((continuous_windowFn hδ).comp continuous_norm).measurable.div
      (continuous_norm.measurable.pow_const ((n : ℝ) + 2 * β))).mul
      ((((EuclideanSpace.proj p).continuous.measurable).mul
        ((EuclideanSpace.proj q).continuous.measurable)).mul
        ((EuclideanSpace.proj k).continuous.measurable))).aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun t ↦ ?_)
  by_cases ht : ‖t‖ < δ
  · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (windowFn_nonneg δ ‖t‖),
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg t) _), abs_mul, abs_mul]
    have hamgm : |t p| * |t q| ≤ (t p) ^ 2 + (t q) ^ 2 := by
      nlinarith [sq_nonneg (|t p| - |t q|), sq_abs (t p), sq_abs (t q)]
    have hk_le : |t k| ≤ δ :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le t k : |t k| ≤ ‖t‖).trans ht.le
    have hprod_le : |t p| * |t q| * |t k| ≤ δ * ((t p) ^ 2 + (t q) ^ 2) := by
      calc |t p| * |t q| * |t k| ≤ ((t p) ^ 2 + (t q) ^ 2) * δ :=
            mul_le_mul hamgm hk_le (abs_nonneg _) (by positivity)
        _ = δ * ((t p) ^ 2 + (t q) ^ 2) := mul_comm _ _
    calc
      windowFn δ ‖t‖ / ‖t‖ ^ ((n : ℝ) + 2 * β) * (|t p| * |t q| * |t k|)
          ≤ windowFn δ ‖t‖ / ‖t‖ ^ ((n : ℝ) + 2 * β) * (δ * ((t p) ^ 2 + (t q) ^ 2)) :=
            mul_le_mul_of_nonneg_left hprod_le
              (div_nonneg (windowFn_nonneg δ ‖t‖) (Real.rpow_nonneg (norm_nonneg t) _))
      _ = δ * ((windowFn δ ‖t‖ * (t p) ^ 2 / ‖t‖ ^ ((n : ℝ) + 2 * β)) +
            (windowFn δ ‖t‖ * (t q) ^ 2 / ‖t‖ ^ ((n : ℝ) + 2 * β))) := by ring
  · push Not at ht
    have hge : δ ≤ |‖t‖| := by rwa [abs_of_nonneg (norm_nonneg t)]
    simp [windowFn_eq_zero_of_le hge]

/-! ### Section 4.1: $n$-dimensional variable-diffusivity desingularization -/

section VariableDiffusivityND

variable {n : ℕ}

/-- $n$-dimensional geometric-mean variable-diffusivity kernel
$$\gamma(x, y) = \frac{c(x)\,c(y)}{\|y - x\|^{n + 2\beta}}$$
where $c(x) = \sqrt{\kappa(x)}$. -/
noncomputable def symmKernelND
    (c : EuclideanSpace ℝ (Fin n) → ℝ) (β : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  c x * c y / ‖y - x‖ ^ ((n : ℝ) + 2 * β)

/-- Definitional unfolding of `symmKernelND`. -/
theorem symmKernelND_def
    (c : EuclideanSpace ℝ (Fin n) → ℝ) (β : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    symmKernelND c β x y = c x * c y / ‖y - x‖ ^ ((n : ℝ) + 2 * β) := rfl

/-- Symmetry of `symmKernelND`: $\gamma(y, x) = \gamma(x, y)$. -/
theorem symmKernelND_symm
    (c : EuclideanSpace ℝ (Fin n) → ℝ) (β : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    symmKernelND c β y x = symmKernelND c β x y := by
  rw [symmKernelND_def, symmKernelND_def, mul_comm (c y) (c x), norm_sub_rev]

/-- Compatibility of `symmKernelND` with `varOrderKernel` when $c(x) = \sqrt{\kappa(x)}$
($\kappa \ge 0$) and $\beta$ is constant. -/
theorem symmKernelND_eq_varOrderKernel
    {κ : EuclideanSpace ℝ (Fin n) → ℝ} (hκ : ∀ z, 0 ≤ κ z) (β : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    symmKernelND (fun z ↦ Real.sqrt (κ z)) β x y = varOrderKernel κ (fun _ ↦ β) x y := by
  rw [symmKernelND_def, varOrderKernel_def, geoMeanDiffusivity_eq_mul_sqrt hκ]
  congr 2; ring

/-- Domain-restricted $n$-dimensional symmetric fractional diffusion operator
$$\mathcal{L}[u(x)] = -2 \int_S (u(y) - u(x))\,\frac{c(x)\,c(y)}{\|y - x\|^{n + 2\beta}}\,dy.$$ -/
noncomputable def symmOpNDOn
    (S : Set (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n) → ℝ) (β : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -2 * ∫ y in S, (u y - u x) * symmKernelND c β x y

/-- Definitional unfolding of `symmOpNDOn`. -/
theorem symmOpNDOn_def
    (S : Set (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n) → ℝ) (β : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    symmOpNDOn S c β u x = -2 * ∫ y in S, (u y - u x) * symmKernelND c β x y := rfl

/-- Compatibility of `symmOpNDOn` with `symmFractionalOpOn` when $c(x) = \sqrt{\kappa(x)}$
($\kappa \ge 0$) and $\beta$ is constant. -/
theorem symmOpNDOn_eq_symmFractionalOpOn
    (S : Set (EuclideanSpace ℝ (Fin n))) {κ : EuclideanSpace ℝ (Fin n) → ℝ} (hκ : ∀ z, 0 ≤ κ z)
    (β : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    symmOpNDOn S (fun z ↦ Real.sqrt (κ z)) β u x =
      symmFractionalOpOn S κ (fun _ ↦ β) u x := by
  rw [symmOpNDOn_def, symmFractionalOpOn_def]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [symmKernelND_eq_varOrderKernel hκ]

/-- Full quadratic Taylor desingularization numerator for $n$-dimensional variable diffusivity:
$$2\,w_\delta(\|r\|)\left(\nabla u_i^T r + \tfrac{1}{2} r^T \nabla^2 u_i r\right)
  \left(c_i^2 + c_i \nabla c_i^T r\right).$$ -/
noncomputable def desingFullKappaND
    (δ c_i : ℝ) (grad_c grad_u : EuclideanSpace ℝ (Fin n))
    (hess_u : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n)) : ℝ :=
  2 * windowFn δ ‖r‖ *
    (inner ℝ grad_u r + (1 / 2) * ∑ p : Fin n, ∑ q : Fin n, hess_u p q * r p * r q) *
    (c_i ^ 2 + c_i * inner ℝ grad_c r)

/-- Definitional unfolding of `desingFullKappaND`. -/
theorem desingFullKappaND_def
    (δ c_i : ℝ) (grad_c grad_u : EuclideanSpace ℝ (Fin n))
    (hess_u : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n)) :
    desingFullKappaND δ c_i grad_c grad_u hess_u r =
      2 * windowFn δ ‖r‖ *
        (inner ℝ grad_u r + (1 / 2) * ∑ p : Fin n, ∑ q : Fin n, hess_u p q * r p * r q) *
        (c_i ^ 2 + c_i * inner ℝ grad_c r) := rfl

/-- Generalized directional second derivative
$$\overline{\partial^2_{dd} u_i} = 2 c_i (\partial_d c_i\,\partial_d u_i + c_i \partial^2_{dd} u_i)
  - c_i^2 \partial^2_{dd} u_i.$$ -/
def ubarPartialSqND
    (c_i : ℝ) (grad_c grad_u : EuclideanSpace ℝ (Fin n))
    (hess_u : Matrix (Fin n) (Fin n) ℝ) (d : Fin n) : ℝ :=
  2 * c_i * (grad_c d * grad_u d + c_i * hess_u d d) - c_i ^ 2 * hess_u d d

/-- Definitional unfolding of `ubarPartialSqND`. -/
theorem ubarPartialSqND_def
    (c_i : ℝ) (grad_c grad_u : EuclideanSpace ℝ (Fin n))
    (hess_u : Matrix (Fin n) (Fin n) ℝ) (d : Fin n) :
    ubarPartialSqND c_i grad_c grad_u hess_u d =
      2 * c_i * (grad_c d * grad_u d + c_i * hess_u d d) - c_i ^ 2 * hess_u d d := rfl

/-- Coordinate-diagonalized desingularization term for $n$-dimensional variable diffusivity:
$$\sum_{d = 1}^n \overline{\partial^2_{dd} u_i}\,
  \frac{w_\delta(\|r\|)\,r_d^2}{\|r\|^{n + 2\beta}}.$$ -/
noncomputable def desingDiagKappaND
    (δ c_i β : ℝ) (grad_c grad_u : EuclideanSpace ℝ (Fin n))
    (hess_u : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ d : Fin n, ubarPartialSqND c_i grad_c grad_u hess_u d *
    (windowFn δ ‖r‖ * (r d) ^ 2 / ‖r‖ ^ ((n : ℝ) + 2 * β))

/-- Definitional unfolding of `desingDiagKappaND`. -/
theorem desingDiagKappaND_def
    (δ c_i β : ℝ) (grad_c grad_u : EuclideanSpace ℝ (Fin n))
    (hess_u : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n)) :
    desingDiagKappaND δ c_i β grad_c grad_u hess_u r =
      ∑ d : Fin n, ubarPartialSqND c_i grad_c grad_u hess_u d *
        (windowFn δ ‖r‖ * (r d) ^ 2 / ‖r‖ ^ ((n : ℝ) + 2 * β)) := rfl

/-- Pointwise algebraic decomposition of `desingFullKappaND / ‖r‖ ^ (n + 2β)` into its diagonal
quadratic part `desingDiagKappaND`, linear odd terms, off-diagonal cross-coordinate quadratic
terms, and cubic odd terms. -/
theorem desingFullKappaND_div_rpow_eq
    (δ c_i β : ℝ) (grad_c grad_u : EuclideanSpace ℝ (Fin n))
    (hess_u : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n)) :
    desingFullKappaND δ c_i grad_c grad_u hess_u r / ‖r‖ ^ ((n : ℝ) + 2 * β) =
      desingDiagKappaND δ c_i β grad_c grad_u hess_u r +
        (∑ p : Fin n, (2 * c_i ^ 2 * grad_u p) *
          (windowFn δ ‖r‖ / ‖r‖ ^ ((n : ℝ) + 2 * β) * r p)) +
        (∑ p : Fin n, ∑ q : Fin n, if p = q then 0 else
          (2 * c_i * grad_c q * grad_u p + c_i ^ 2 * hess_u p q) *
            (windowFn δ ‖r‖ / ‖r‖ ^ ((n : ℝ) + 2 * β) * (r p * r q))) +
        (∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n,
          (c_i * hess_u p q * grad_c k) *
            (windowFn δ ‖r‖ / ‖r‖ ^ ((n : ℝ) + 2 * β) * (r p * r q * r k))) := by
  set W : ℝ := windowFn δ ‖r‖ / ‖r‖ ^ ((n : ℝ) + 2 * β)
  have hlin : 2 * c_i ^ 2 * inner ℝ grad_u r * W =
      ∑ p : Fin n, (2 * c_i ^ 2 * grad_u p) * (W * r p) := by
    rw [inner_euclideanSpace_eq, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hquad_cross : 2 * c_i * inner ℝ grad_u r * inner ℝ grad_c r * W =
      ∑ p : Fin n, ∑ q : Fin n, (2 * c_i * grad_c q * grad_u p) * (W * (r p * r q)) := by
    rw [mul_right_comm (2 * c_i) (inner ℝ grad_u r) (inner ℝ grad_c r),
      inner_euclideanSpace_eq, inner_euclideanSpace_eq]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  have hquad_hess : c_i ^ 2 * (∑ p : Fin n, ∑ q : Fin n, hess_u p q * r p * r q) * W =
      ∑ p : Fin n, ∑ q : Fin n, (c_i ^ 2 * hess_u p q) * (W * (r p * r q)) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  have hquad_split :
      (∑ p : Fin n, ∑ q : Fin n, (2 * c_i * grad_c q * grad_u p) * (W * (r p * r q))) +
        (∑ p : Fin n, ∑ q : Fin n, (c_i ^ 2 * hess_u p q) * (W * (r p * r q))) =
        desingDiagKappaND δ c_i β grad_c grad_u hess_u r +
        ∑ p : Fin n, ∑ q : Fin n, if p = q then 0 else
          (2 * c_i * grad_c q * grad_u p + c_i ^ 2 * hess_u p q) * (W * (r p * r q)) := by
    simp_rw [← Finset.sum_add_distrib, ← add_mul]
    rw [desingDiagKappaND_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
    simp only [ite_true, zero_add]
    have hdiag : (2 * c_i * grad_c p * grad_u p + c_i ^ 2 * hess_u p p) * (W * (r p * r p)) =
        ubarPartialSqND c_i grad_c grad_u hess_u p *
          (windowFn δ ‖r‖ * (r p) ^ 2 / ‖r‖ ^ ((n : ℝ) + 2 * β)) := by
      simp only [ubarPartialSqND_def, W]; ring
    rw [hdiag]
    congr 1
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [ite_eq_right_iff.mpr fun hpq ↦ (Finset.ne_of_mem_erase hq hpq.symm).elim]
  have hcubic : c_i * (∑ p : Fin n, ∑ q : Fin n, hess_u p q * r p * r q) * inner ℝ grad_c r * W =
      ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n,
        (c_i * hess_u p q * grad_c k) * (W * (r p * r q * r k)) := by
    rw [mul_right_comm c_i _ (inner ℝ grad_c r), inner_euclideanSpace_eq]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  have hmain : desingFullKappaND δ c_i grad_c grad_u hess_u r / ‖r‖ ^ ((n : ℝ) + 2 * β) =
      2 * c_i ^ 2 * inner ℝ grad_u r * W +
      (2 * c_i * inner ℝ grad_u r * inner ℝ grad_c r * W +
        c_i ^ 2 * (∑ p : Fin n, ∑ q : Fin n, hess_u p q * r p * r q) * W) +
      c_i * (∑ p : Fin n, ∑ q : Fin n, hess_u p q * r p * r q) * inner ℝ grad_c r * W := by
    simp only [desingFullKappaND_def, W]; ring
  linarith

/-- Global Bochner integrability of `desingDiagKappaND` for $\delta > 0$ and $\beta \in (0, 1)$. -/
theorem integrable_desingDiagKappaND
    {δ : ℝ} (hδ : 0 < δ) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    (c_i : ℝ) (grad_c grad_u : EuclideanSpace ℝ (Fin n))
    (hess_u : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (desingDiagKappaND δ c_i β grad_c grad_u hess_u) := by
  change Integrable (fun t : EuclideanSpace ℝ (Fin n) ↦
    ∑ d : Fin n, ubarPartialSqND c_i grad_c grad_u hess_u d *
      (windowFn δ ‖t‖ * (t d) ^ 2 / ‖t‖ ^ ((n : ℝ) + 2 * β)))
  exact integrable_finsetSum Finset.univ fun d _ ↦
    (integrable_windowND_coord_sq_div_rpow hδ hβ d).const_mul _

/-- Reduction of the set integral of `desingDiagKappaND` over any set containing `Metric.ball x δ`
to the coordinate-wise sum of full-space radial-weighted integrals. -/
theorem integral_desingDiagKappaND_eq_sum
    {δ : ℝ} (hδ : 0 < δ) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hball : Metric.ball x δ ⊆ S) (c_i : ℝ) (grad_c grad_u : EuclideanSpace ℝ (Fin n))
    (hess_u : Matrix (Fin n) (Fin n) ℝ) :
    ∫ y in S, desingDiagKappaND δ c_i β grad_c grad_u hess_u (y - x) =
      ∑ d : Fin n, ubarPartialSqND c_i grad_c grad_u hess_u d *
        (∫ t : EuclideanSpace ℝ (Fin n),
          windowFn δ ‖t‖ * (t d) ^ 2 / ‖t‖ ^ ((n : ℝ) + 2 * β)) := by
  dsimp only [desingDiagKappaND]
  rw [integral_finsetSum Finset.univ]
  · refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero,
      integral_sub_right_eq_self
        (fun t : EuclideanSpace ℝ (Fin n) ↦
          windowFn δ ‖t‖ * (t d) ^ 2 / ‖t‖ ^ ((n : ℝ) + 2 * β)) x]
    intro y hy
    have hnot : y ∉ Metric.ball x δ := fun h ↦ hy (hball h)
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
    simp [windowFn_eq_zero_of_le (hnot.trans (le_abs_self _))]
  · intro d _
    exact ((integrable_windowND_coord_sq_div_rpow hδ hβ d).comp_sub_right x).integrableOn.const_mul
      _

/-- Multidimensional cancellation theorem for `desingFullKappaND`: over any domain $S$ containing
`Metric.ball x δ`, the odd linear terms, off-diagonal cross-coordinate quadratic terms, and cubic
terms integrate to zero, reducing the full desingularization integral to `desingDiagKappaND`. -/
theorem integral_desingFullKappaND_eq_diag
    {δ : ℝ} (hδ : 0 < δ) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hball : Metric.ball x δ ⊆ S) (c_i : ℝ) (grad_c grad_u : EuclideanSpace ℝ (Fin n))
    (hess_u : Matrix (Fin n) (Fin n) ℝ)
    (hIntLin : ∀ p : Fin n, IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        windowFn δ ‖y - x‖ / ‖y - x‖ ^ ((n : ℝ) + 2 * β) * (y - x) p) S) :
    ∫ y in S, desingFullKappaND δ c_i grad_c grad_u hess_u (y - x) /
        ‖y - x‖ ^ ((n : ℝ) + 2 * β) =
      ∫ y in S, desingDiagKappaND δ c_i β grad_c grad_u hess_u (y - x) := by
  have hdiag_int : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        desingDiagKappaND δ c_i β grad_c grad_u hess_u (y - x)) S :=
    ((integrable_desingDiagKappaND hδ hβ c_i grad_c grad_u hess_u).comp_sub_right x).integrableOn
  have hlin_int : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        ∑ p : Fin n, (2 * c_i ^ 2 * grad_u p) *
          (windowFn δ ‖y - x‖ / ‖y - x‖ ^ ((n : ℝ) + 2 * β) * (y - x) p)) S :=
    integrable_finsetSum Finset.univ fun p _ ↦ (hIntLin p).const_mul _
  have hcross_int := integrable_offDiag_sum (n := n) (x := x) (S := S)
    (g := fun r ↦ windowFn δ r / r ^ ((n : ℝ) + 2 * β))
    (integrable_windowND_coord_mul_coord_div_rpow (n := n) hδ hβ)
    (fun p q ↦ 2 * c_i * grad_c q * grad_u p + c_i ^ 2 * hess_u p q)
  have hcubic_int : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n,
          (c_i * hess_u p q * grad_c k) *
            (windowFn δ ‖y - x‖ / ‖y - x‖ ^ ((n : ℝ) + 2 * β) *
              ((y - x) p * (y - x) q * (y - x) k))) S :=
    integrable_finsetSum Finset.univ fun p _ ↦
      integrable_finsetSum Finset.univ fun q _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦
        ((integrable_windowND_coord_triple_div_rpow hδ hβ p q k).comp_sub_right
          x).integrableOn.const_mul _
  simp_rw [desingFullKappaND_div_rpow_eq]
  erw [integral_add ((hdiag_int.add hlin_int).add hcross_int) hcubic_int,
    integral_add (hdiag_int.add hlin_int) hcross_int, integral_add hdiag_int hlin_int]
  have hcompl : ∀ y ∉ S, δ ≤ ‖y - x‖ := by
    intro y hy
    have hnot : y ∉ Metric.ball x δ := fun h ↦ hy (hball h)
    rwa [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
  have hlin_zero :
      (∫ y in S, ∑ p : Fin n, (2 * c_i ^ 2 * grad_u p) *
        (windowFn δ ‖y - x‖ / ‖y - x‖ ^ ((n : ℝ) + 2 * β) * (y - x) p)) = 0 := by
    rw [integral_finsetSum Finset.univ fun p _ ↦ (hIntLin p).const_mul _]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero,
      integral_sub_right_eq_self
        (fun t : EuclideanSpace ℝ (Fin n) ↦
          windowFn δ ‖t‖ / ‖t‖ ^ ((n : ℝ) + 2 * β) * t p) x,
      ← setIntegral_univ,
      integral_radial_mul_coord_eq_zero (g := fun r ↦ windowFn δ r / r ^ ((n : ℝ) + 2 * β)) p
        (fun _ ↦ by simp),
      mul_zero]
    intro y hy
    simp [windowFn_eq_zero_of_le ((hcompl y hy).trans (le_abs_self _))]
  have hcross_zero := integral_offDiag_sum_eq_zero (n := n) (x := x) (S := S) hball
    (g := fun r ↦ windowFn δ r / r ^ ((n : ℝ) + 2 * β))
    (fun r hr ↦ by simp [windowFn_eq_zero_of_le (hr.trans (le_abs_self r))])
    (integrable_windowND_coord_mul_coord_div_rpow (n := n) hδ hβ)
    (fun p q ↦ 2 * c_i * grad_c q * grad_u p + c_i ^ 2 * hess_u p q)
  have hcubic_zero :
      (∫ y in S, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n,
        (c_i * hess_u p q * grad_c k) *
          (windowFn δ ‖y - x‖ / ‖y - x‖ ^ ((n : ℝ) + 2 * β) *
            ((y - x) p * (y - x) q * (y - x) k))) = 0 := by
    rw [integral_finsetSum Finset.univ]
    · refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [integral_finsetSum Finset.univ]
      · refine Finset.sum_eq_zero fun q _ ↦ ?_
        rw [integral_finsetSum Finset.univ]
        · refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero,
            integral_sub_right_eq_self
              (fun t : EuclideanSpace ℝ (Fin n) ↦
                windowFn δ ‖t‖ / ‖t‖ ^ ((n : ℝ) + 2 * β) * (t p * t q * t k)) x,
            ← setIntegral_univ,
            integral_radial_mul_coord_triple_eq_zero
              (g := fun r ↦ windowFn δ r / r ^ ((n : ℝ) + 2 * β)) p q k
              (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp),
            mul_zero]
          intro y hy
          simp [windowFn_eq_zero_of_le ((hcompl y hy).trans (le_abs_self _))]
        · intro k _
          exact ((integrable_windowND_coord_triple_div_rpow hδ hβ p q k).comp_sub_right
            x).integrableOn.const_mul _
      · intro q _
        exact integrable_finsetSum Finset.univ fun k _ ↦
          ((integrable_windowND_coord_triple_div_rpow hδ hβ p q k).comp_sub_right
            x).integrableOn.const_mul _
    · intro p _
      exact integrable_finsetSum Finset.univ fun q _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦
          ((integrable_windowND_coord_triple_div_rpow hδ hβ p q k).comp_sub_right
            x).integrableOn.const_mul _
  rw [hlin_zero, hcross_zero, hcubic_zero, add_zero, add_zero, add_zero]

/-- Unconditional multidimensional cancellation theorem for `desingFullKappaND` when
$\beta \in (0, 1/2)$, where the linear odd term is directly Bochner integrable on
$\mathbb{R}^n$. -/
theorem integral_desingFullKappaND_eq_diag_of_lt_half
    {δ : ℝ} (hδ : 0 < δ) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) (1 / 2))
    {x : EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hball : Metric.ball x δ ⊆ S) (c_i : ℝ) (grad_c grad_u : EuclideanSpace ℝ (Fin n))
    (hess_u : Matrix (Fin n) (Fin n) ℝ) :
    ∫ y in S, desingFullKappaND δ c_i grad_c grad_u hess_u (y - x) /
        ‖y - x‖ ^ ((n : ℝ) + 2 * β) =
      ∫ y in S, desingDiagKappaND δ c_i β grad_c grad_u hess_u (y - x) := by
  refine integral_desingFullKappaND_eq_diag hδ ⟨hβ.1, by linarith [hβ.2]⟩ hball c_i grad_c
    grad_u hess_u fun p ↦ ?_
  have : Nonempty (Fin n) := ⟨p⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  have hdom : IntegrableOn
      (fun t : EuclideanSpace ℝ (Fin n) ↦ ‖t‖ ^ (1 - ((n : ℝ) + 2 * β)))
      (Metric.ball 0 δ) volume :=
    (TauCeti.integrableOn_norm_rpow_ball_iff hδ).mpr (by
      rw [finrank_euclideanSpace_fin]; linarith [hβ.2])
  have hmeas : AEStronglyMeasurable
      (fun t : EuclideanSpace ℝ (Fin n) ↦
        windowFn δ ‖t‖ / ‖t‖ ^ ((n : ℝ) + 2 * β) * t p) volume :=
    ((((continuous_windowFn hδ).comp continuous_norm).measurable.div
      (continuous_norm.measurable.pow_const ((n : ℝ) + 2 * β))).mul
      ((EuclideanSpace.proj p).continuous.measurable)).aestronglyMeasurable
  have hon : IntegrableOn
      (fun t : EuclideanSpace ℝ (Fin n) ↦
        windowFn δ ‖t‖ / ‖t‖ ^ ((n : ℝ) + 2 * β) * t p)
      (Metric.ball 0 δ) volume := by
    refine hdom.mono' hmeas.restrict (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (windowFn_nonneg δ ‖t‖),
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg t) _)]
    by_cases ht : t = 0
    · subst ht
      simp only [norm_zero, PiLp.zero_apply, abs_zero, mul_zero]
      exact Real.rpow_nonneg le_rfl _
    · have hnpos : 0 < ‖t‖ := norm_pos_iff.mpr ht
      have hcoord : |t p| ≤ ‖t‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le t p
      calc
        windowFn δ ‖t‖ / ‖t‖ ^ ((n : ℝ) + 2 * β) * |t p|
            ≤ 1 / ‖t‖ ^ ((n : ℝ) + 2 * β) * ‖t‖ := by
              refine mul_le_mul (div_le_div_of_nonneg_right (windowFn_le_one δ ‖t‖)
                (Real.rpow_nonneg (norm_nonneg t) _)) hcoord (abs_nonneg _) (by positivity)
        _ = ‖t‖ ^ (1 : ℝ) / ‖t‖ ^ ((n : ℝ) + 2 * β) := by rw [Real.rpow_one]; ring
        _ = ‖t‖ ^ (1 - ((n : ℝ) + 2 * β)) := by rw [← Real.rpow_sub hnpos]
  rw [← integrable_indicator_iff measurableSet_ball] at hon
  have hint : Integrable
      (fun t : EuclideanSpace ℝ (Fin n) ↦
        windowFn δ ‖t‖ / ‖t‖ ^ ((n : ℝ) + 2 * β) * t p) := by
    refine hon.congr (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ
    · simp [ht]
    · rw [Metric.mem_ball, dist_zero_right, not_lt] at ht
      have hge : δ ≤ |‖t‖| := by rwa [abs_of_nonneg (norm_nonneg t)]
      simp [Set.indicator_of_notMem, Metric.mem_ball, dist_zero_right, not_lt.mpr ht,
        windowFn_eq_zero_of_le hge]
  exact (hint.comp_sub_right x).integrableOn

/-- Regularized integral splitting theorem for $n$-dimensional variable diffusivity:
$$\mathcal{L}[u(x)] = \int_S \left[\frac{-2(u(y) - u(x))\,c(x)\,c(y)}{\|y - x\|^{n + 2\beta}}
  + \sum_{d=1}^n \overline{\partial^2_{dd} u_i}\,\frac{w_\delta(\|y - x\|)\,(y_d - x_d)^2}
    {\|y - x\|^{n + 2\beta}}\right] dy
  - \sum_{d=1}^n \overline{\partial^2_{dd} u_i}
    \int_{\mathbb{R}^n} \frac{w_\delta(\|t\|)\,t_d^2}{\|t\|^{n + 2\beta}}\,dt.$$ -/
theorem symmOpNDOn_eq_regularized_sub
    {δ : ℝ} (hδ : 0 < δ) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hball : Metric.ball x δ ⊆ S) (c u : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad_c grad_u : EuclideanSpace ℝ (Fin n)) (hess_u : Matrix (Fin n) (Fin n) ℝ)
    (hIntReg : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        -2 * (u y - u x) * symmKernelND c β x y +
          desingDiagKappaND δ (c x) β grad_c grad_u hess_u (y - x)) S) :
    symmOpNDOn S c β u x =
      (∫ y in S, (-2 * (u y - u x) * symmKernelND c β x y +
        desingDiagKappaND δ (c x) β grad_c grad_u hess_u (y - x))) -
      ∑ d : Fin n, ubarPartialSqND (c x) grad_c grad_u hess_u d *
        (∫ t : EuclideanSpace ℝ (Fin n),
          windowFn δ ‖t‖ * (t d) ^ 2 / ‖t‖ ^ ((n : ℝ) + 2 * β)) := by
  have hdiag_int : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        desingDiagKappaND δ (c x) β grad_c grad_u hess_u (y - x)) S :=
    ((integrable_desingDiagKappaND hδ hβ (c x) grad_c grad_u hess_u).comp_sub_right x).integrableOn
  have hsing_int : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin n) ↦ -2 * (u y - u x) * symmKernelND c β x y) S :=
    (hIntReg.sub hdiag_int).congr (Filter.Eventually.of_forall fun y ↦ by
      dsimp only [Pi.sub_apply]; ring)
  have hsplit := integral_add hsing_int hdiag_int
  have hdiag_sum := integral_desingDiagKappaND_eq_sum hδ hβ hball (c x) grad_c grad_u hess_u
  have hsing_eq :
      -2 * (∫ y in S, (u y - u x) * symmKernelND c β x y) =
        ∫ y in S, -2 * (u y - u x) * symmKernelND c β x y := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; ring
  rw [symmOpNDOn_def]
  linarith

end VariableDiffusivityND

/-! ### $n = 1$ specialization to the 1D formulation -/

section OneDimSpecialization

/-- Linear isometry equivalence between `EuclideanSpace ℝ (Fin 1)` and `ℝ`. -/
private noncomputable def euclideanSpaceOneEquiv :
    EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv :=
    (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).trans (LinearEquiv.funUnique (Fin 1) ℝ ℝ)
  norm_map' t := by
    simp [EuclideanSpace.norm_eq, Finset.univ_unique, Real.sqrt_sq_eq_abs]

/-- At $n = 1$, `ubarPartialSqND` specializes identically to the 1D generalized second derivative
$\overline{u''_i} = c_i [2 (c'_i u'_i + c_i u''_i) - c_i u''_i]$. -/
theorem ubarPartialSqND_one
    (c_i : ℝ) (grad_c grad_u : EuclideanSpace ℝ (Fin 1))
    (hess_u : Matrix (Fin 1) (Fin 1) ℝ) :
    ubarPartialSqND c_i grad_c grad_u hess_u 0 =
      c_i * (2 * (grad_c 0 * grad_u 0 + c_i * hess_u 0 0) - c_i * hess_u 0 0) := by
  rw [ubarPartialSqND_def]; ring

/-- At $n = 1$, `desingDiagKappaND` specializes for $r_0 \ne 0$ to the 1D singular subtraction term
$\overline{u''_i}\,w_\delta(r_0) / |r_0|^{2\beta - 1}$. -/
theorem desingDiagKappaND_one
    (δ c_i β : ℝ) (grad_c grad_u : EuclideanSpace ℝ (Fin 1))
    (hess_u : Matrix (Fin 1) (Fin 1) ℝ)
    {r : EuclideanSpace ℝ (Fin 1)} (hr : r 0 ≠ 0) :
    desingDiagKappaND δ c_i β grad_c grad_u hess_u r =
      ubarPartialSqND c_i grad_c grad_u hess_u 0 *
        (windowFn δ (r 0) / |r 0| ^ (2 * β - 1)) := by
  have hnorm : ‖r‖ = |r 0| := (euclideanSpaceOneEquiv.norm_map r).symm
  have habs_pos : 0 < |r 0| := abs_pos.mpr hr
  rw [desingDiagKappaND_def, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero,
    Nat.cast_one, hnorm, windowFn_abs]
  congr 1
  have hsq : (r 0) ^ 2 = |r 0| ^ (2 : ℝ) := by
    rw [← sq_abs, ← Real.rpow_natCast |r 0| 2]; norm_num
  rw [hsq, div_eq_div_iff (Real.rpow_pos_of_pos habs_pos _).ne'
    (Real.rpow_pos_of_pos habs_pos _).ne', mul_assoc, ← Real.rpow_add habs_pos]
  congr 2; ring

/-- At $n = 1$, the 1D coordinate-squared window integral coincides with the 1D analytic
regularization integral $\int_{\mathbb{R}} w_\delta(s) / |s|^{2\beta - 1}\,ds$. -/
theorem integral_windowND_one_eq_windowFn (δ β : ℝ) :
    (∫ t : EuclideanSpace ℝ (Fin 1),
      windowFn δ ‖t‖ * (t 0) ^ 2 / ‖t‖ ^ ((1 : ℝ) + 2 * β)) =
      ∫ s : ℝ, windowFn δ s / |s| ^ (2 * β - 1) := by
  have hmp : MeasurePreserving euclideanSpaceOneEquiv volume volume :=
    euclideanSpaceOneEquiv.measurePreserving
  rw [← hmp.integral_comp euclideanSpaceOneEquiv.toMeasurableEquiv.measurableEmbedding
    (fun s : ℝ ↦ windowFn δ s / |s| ^ (2 * β - 1))]
  have hae : ∀ᵐ t : EuclideanSpace ℝ (Fin 1) ∂volume, t ≠ 0 := by
    simp [ae_iff]
  refine integral_congr_ae ?_
  filter_upwards [hae] with t ht
  have ht0 : t 0 ≠ 0 := by
    intro h0; apply ht; ext d; fin_cases d; exact h0
  have heq0 : euclideanSpaceOneEquiv t = t 0 := rfl
  have hnorm : ‖t‖ = |t 0| := (euclideanSpaceOneEquiv.norm_map t).symm
  rw [heq0, hnorm, windowFn_abs]
  have habs_pos : 0 < |t 0| := abs_pos.mpr ht0
  have hsq : (t 0) ^ 2 = |t 0| ^ (2 : ℝ) := by
    rw [← sq_abs, ← Real.rpow_natCast |t 0| 2]; norm_num
  rw [hsq, div_eq_div_iff (Real.rpow_pos_of_pos habs_pos _).ne'
    (Real.rpow_pos_of_pos habs_pos _).ne', mul_assoc, ← Real.rpow_add habs_pos]
  congr 2; ring

/-- Exact specialization of the discrete $n$D quadrature formula at $n = 1$ to the 1D
discretized operator (`eq:I1` minus `eq:I2`). -/
theorem discreteKappaND_one_eq
    {N : ℕ} (h δ β : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 1)) (hx : Function.Injective x)
    (c : EuclideanSpace ℝ (Fin 1) → ℝ) (u : Fin N → ℝ)
    (grad_c grad_u : EuclideanSpace ℝ (Fin 1))
    (hess_u : Matrix (Fin 1) (Fin 1) ℝ) (i : Fin N) :
    h ^ 1 * ∑ j ∈ Finset.univ.erase i,
        (-2 * (u j - u i) * symmKernelND c β (x i) (x j) +
          desingDiagKappaND δ (c (x i)) β grad_c grad_u hess_u (x j - x i)) -
      ∑ d : Fin 1, ubarPartialSqND (c (x i)) grad_c grad_u hess_u d *
        (∫ t : EuclideanSpace ℝ (Fin 1),
          windowFn δ ‖t‖ * (t d) ^ 2 / ‖t‖ ^ ((1 : ℝ) + 2 * β)) =
      h * ∑ j ∈ Finset.univ.erase i,
        (-2 * (u j - u i) * (c (x i) * c (x j) / |x j 0 - x i 0| ^ (1 + 2 * β)) +
          ubarPartialSqND (c (x i)) grad_c grad_u hess_u 0 *
            (windowFn δ (x j 0 - x i 0) / |x j 0 - x i 0| ^ (2 * β - 1))) -
      ubarPartialSqND (c (x i)) grad_c grad_u hess_u 0 *
        (∫ s : ℝ, windowFn δ s / |s| ^ (2 * β - 1)) := by
  rw [pow_one, Finset.univ_unique (α := Fin 1), Finset.sum_singleton, Fin.default_eq_zero,
    integral_windowND_one_eq_windowFn]
  congr 2
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  have hdiff : (x j - x i) 0 ≠ 0 := by
    intro hzero; apply hji; apply hx; ext d; fin_cases d; exact sub_eq_zero.mp hzero
  have hnorm : ‖x j - x i‖ = |x j 0 - x i 0| :=
    (euclideanSpaceOneEquiv.norm_map (x j - x i)).symm
  rw [desingDiagKappaND_one δ (c (x i)) β grad_c grad_u hess_u hdiff, symmKernelND_def, hnorm]
  simp only [Nat.cast_one, PiLp.sub_apply]

end OneDimSpecialization

/-! ### $(2n + 1)$-point Cartesian stencil decomposition $A = B + D + C$ -/

section StencilDecompositionND

variable {n N N₀ : ℕ}

/-- Directional central-difference approximation of $\overline{\partial^2_{dd} u_i}$ on a regular
Cartesian grid with spacing $h$ and extended Dirichlet values $u = 0$ on exterior nodes, using
$k^\pm_{i, d} = c(x_i)\,c(x_i \pm h e_d)$. -/
noncomputable def ubarPartialSqNDDisc
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (h : ℝ) (c : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : Fin N → ℝ) (i : Fin N) (d : Fin n) : ℝ :=
  let e_d : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single d 1
  let k_m := c (x i) * c (x i - h • e_d)
  let k_p := c (x i) * c (x i + h • e_d)
  let u_m := ∑ j : Fin N, if x j = x i - h • e_d then u j else 0
  let u_p := ∑ j : Fin N, if x j = x i + h • e_d then u j else 0
  (k_m * u_m - (k_m + k_p) * u i + k_p * u_p) / h ^ 2

/-- Regularization quadrature weight $W_{i, d}$ multiplying $\overline{\partial^2_{dd} u_i}$ at
interior node $x_i$ in coordinate direction $d$. -/
noncomputable def regWeightND
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (xExt : Fin N₀ → EuclideanSpace ℝ (Fin n))
    (h δ β : ℝ) (quadW : Fin n → ℝ) (i : Fin N) (d : Fin n) : ℝ :=
  h ^ n *
    ((∑ j ∈ Finset.univ.erase i,
        windowFn δ ‖x j - x i‖ * ((x j - x i) d) ^ 2 / ‖x j - x i‖ ^ ((n : ℝ) + 2 * β)) +
      ∑ k : Fin N₀,
        windowFn δ ‖xExt k - x i‖ * ((xExt k - x i) d) ^ 2 /
          ‖xExt k - x i‖ ^ ((n : ℝ) + 2 * β)) -
    quadW d

/-- Complete discretized $n$-dimensional operator at node $x_i$ with extended Dirichlet boundary
condition $u = 0$ on `xExt`. -/
noncomputable def discreteKappaNDOp
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (xExt : Fin N₀ → EuclideanSpace ℝ (Fin n))
    (h δ β : ℝ) (c : EuclideanSpace ℝ (Fin n) → ℝ) (quadW : Fin n → ℝ)
    (u : Fin N → ℝ) (i : Fin N) : ℝ :=
  h ^ n *
      ((∑ j ∈ Finset.univ.erase i, -2 * (u j - u i) * symmKernelND c β (x i) (x j)) +
        ∑ k : Fin N₀, -2 * (0 - u i) * symmKernelND c β (x i) (xExt k)) +
    ∑ d : Fin n, regWeightND x xExt h δ β quadW i d * ubarPartialSqNDDisc x h c u i d

/-- Dense off-diagonal kernel matrix $B_{ij} = -2 h^n \gamma(x_i, x_j)$ ($i \ne j$),
$B_{ii} = 0$. -/
noncomputable def denseOffDiagND
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (h β : ℝ)
    (c : EuclideanSpace ℝ (Fin n) → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else -2 * h ^ n * symmKernelND c β (x i) (x j)

/-- Diagonal lumping matrix $D$ summing interior and exterior kernel interactions. -/
noncomputable def diagLumpND
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (xExt : Fin N₀ → EuclideanSpace ℝ (Fin n))
    (h β : ℝ) (c : EuclideanSpace ℝ (Fin n) → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i ↦
    2 * h ^ n *
      ((∑ j ∈ Finset.univ.erase i, symmKernelND c β (x i) (x j)) +
        ∑ k : Fin N₀, symmKernelND c β (x i) (xExt k))

/-- Sparse $(2n + 1)$-point regularization stencil matrix $C$ on a regular Cartesian grid. -/
noncomputable def stencilCorrND
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (xExt : Fin N₀ → EuclideanSpace ℝ (Fin n))
    (h δ β : ℝ) (c : EuclideanSpace ℝ (Fin n) → ℝ)
    (quadW : Fin n → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    ∑ d : Fin n,
      let e_d : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single d 1
      let k_m := c (x i) * c (x i - h • e_d)
      let k_p := c (x i) * c (x i + h • e_d)
      (regWeightND x xExt h δ β quadW i d / h ^ 2) *
        ((if x j = x i - h • e_d then k_m else 0) -
          (if j = i then k_m + k_p else 0) +
          (if x j = x i + h • e_d then k_p else 0))

/-- Full discrete operator matrix $A = B + D + C$. -/
noncomputable def discreteOpND
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (xExt : Fin N₀ → EuclideanSpace ℝ (Fin n))
    (h δ β : ℝ) (c : EuclideanSpace ℝ (Fin n) → ℝ)
    (quadW : Fin n → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  denseOffDiagND x h β c + diagLumpND x xExt h β c + stencilCorrND x xExt h δ β c quadW

/-- Symmetry of the dense off-diagonal matrix $B$. -/
theorem denseOffDiagND_isSymm
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (h β : ℝ) (c : EuclideanSpace ℝ (Fin n) → ℝ) :
    (denseOffDiagND x h β c).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, denseOffDiagND, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij, symmKernelND_symm]

/-- Zero diagonal of $B$. -/
@[simp]
theorem denseOffDiagND_diag
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (h β : ℝ) (c : EuclideanSpace ℝ (Fin n) → ℝ)
    (i : Fin N) : denseOffDiagND x h β c i i = 0 := by
  simp [denseOffDiagND]

/-- Off-diagonal vanishing of the diagonal lumping matrix $D$. -/
theorem diagLumpND_offDiag
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (xExt : Fin N₀ → EuclideanSpace ℝ (Fin n))
    (h β : ℝ) (c : EuclideanSpace ℝ (Fin n) → ℝ) {i j : Fin N} (hij : i ≠ j) :
    diagLumpND x xExt h β c i j = 0 := by
  simp [diagLumpND, hij]

/-- Symmetry of the diagonal lumping matrix $D$. -/
theorem diagLumpND_isSymm
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (xExt : Fin N₀ → EuclideanSpace ℝ (Fin n))
    (h β : ℝ) (c : EuclideanSpace ℝ (Fin n) → ℝ) :
    (diagLumpND x xExt h β c).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Exact matrix-vector decomposition $(B + D + C)\,u = \mathcal{L}_h u$ at every interior grid
node $i \in \mathrm{Fin}\,N$. -/
theorem discreteOpND_mulVec_eq
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (xExt : Fin N₀ → EuclideanSpace ℝ (Fin n))
    (h δ β : ℝ) (c : EuclideanSpace ℝ (Fin n) → ℝ) (quadW : Fin n → ℝ)
    (u : Fin N → ℝ) (i : Fin N) :
    (discreteOpND x xExt h δ β c quadW).mulVec u i =
      discreteKappaNDOp x xExt h δ β c quadW u i := by
  rw [discreteOpND, Matrix.add_mulVec, Matrix.add_mulVec, Pi.add_apply, Pi.add_apply]
  have hB : (denseOffDiagND x h β c).mulVec u i =
      ∑ j ∈ Finset.univ.erase i, -2 * h ^ n * symmKernelND c β (x i) (x j) * u j := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [denseOffDiagND_diag, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [denseOffDiagND, Matrix.of_apply,
      ite_eq_right_iff.mpr fun h ↦ (Finset.ne_of_mem_erase hj h.symm).elim]
  have hD : (diagLumpND x xExt h β c).mulVec u i =
      2 * h ^ n *
        ((∑ j ∈ Finset.univ.erase i, symmKernelND c β (x i) (x j)) +
          ∑ k : Fin N₀, symmKernelND c β (x i) (xExt k)) * u i := by
    rw [diagLumpND, Matrix.mulVec_diagonal]
  have hBD : (denseOffDiagND x h β c).mulVec u i + (diagLumpND x xExt h β c).mulVec u i =
      h ^ n *
        ((∑ j ∈ Finset.univ.erase i, -2 * (u j - u i) * symmKernelND c β (x i) (x j)) +
          ∑ k : Fin N₀, -2 * (0 - u i) * symmKernelND c β (x i) (xExt k)) := by
    rw [hB, hD, mul_add (2 * h ^ n), add_mul _ _ (u i), mul_add (h ^ n)]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hC : (stencilCorrND x xExt h δ β c quadW).mulVec u i =
      ∑ d : Fin n, regWeightND x xExt h δ β quadW i d * ubarPartialSqNDDisc x h c u i d := by
    simp only [Matrix.mulVec, dotProduct, stencilCorrND, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [ubarPartialSqNDDisc, Finset.mul_sum]
    have hui : (c (x i) * c (x i - h • EuclideanSpace.single d 1) +
        c (x i) * c (x i + h • EuclideanSpace.single d 1)) * u i =
        ∑ j : Fin N, if j = i then
          (c (x i) * c (x i - h • EuclideanSpace.single d 1) +
            c (x i) * c (x i + h • EuclideanSpace.single d 1)) * u j else 0 := by
      rw [Finset.sum_ite_eq']; simp
    rw [hui, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hBD, hC, discreteKappaNDOp]

/-- Row sparsity bound for $C$: on an injective regular Cartesian grid `x`, each row of $C$ has
at most $2n + 1$ nonzero entries (center node plus two axial neighbors per coordinate direction). -/
theorem stencilCorrND_row_support_card_le
    {x : Fin N → EuclideanSpace ℝ (Fin n)} (hx : Function.Injective x)
    (xExt : Fin N₀ → EuclideanSpace ℝ (Fin n)) (h δ β : ℝ)
    (c : EuclideanSpace ℝ (Fin n) → ℝ) (quadW : Fin n → ℝ) (i : Fin N) :
    (Finset.univ.filter fun j : Fin N ↦
      stencilCorrND x xExt h δ β c quadW i j ≠ 0).card ≤ 2 * n + 1 := by
  let S_m : Fin n → Finset (Fin N) := fun d ↦
    Finset.univ.filter fun j : Fin N ↦ x j = x i - h • EuclideanSpace.single d 1
  let S_p : Fin n → Finset (Fin N) := fun d ↦
    Finset.univ.filter fun j : Fin N ↦ x j = x i + h • EuclideanSpace.single d 1
  let supSet : Finset (Fin N) :=
    insert i (Finset.univ.biUnion fun d : Fin n ↦ S_m d ∪ S_p d)
  have hsub : (Finset.univ.filter fun j : Fin N ↦
      stencilCorrND x xExt h δ β c quadW i j ≠ 0) ⊆ supSet := by
    intro j hj
    rw [Finset.mem_filter] at hj
    by_contra hnot
    apply hj.2
    simp only [stencilCorrND, Matrix.of_apply]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    have hji : j ≠ i := fun h1 ↦ hnot (Finset.mem_insert.mpr (Or.inl h1))
    have hjm : x j ≠ x i - h • EuclideanSpace.single d 1 := fun h1 ↦ hnot <|
      Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ d,
        Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩))⟩))
    have hjp : x j ≠ x i + h • EuclideanSpace.single d 1 := fun h1 ↦ hnot <|
      Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ d,
        Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩))⟩))
    simp [hji, hjm, hjp]
  have hcard_m : ∀ d : Fin n, (S_m d).card ≤ 1 := fun d ↦
    Finset.card_le_one.mpr fun a ha b hb ↦
      hx ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have hcard_p : ∀ d : Fin n, (S_p d).card ≤ 1 := fun d ↦
    Finset.card_le_one.mpr fun a ha b hb ↦
      hx ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have hcard_sup : supSet.card ≤ 2 * n + 1 := by
    calc supSet.card ≤ (Finset.univ.biUnion fun d : Fin n ↦ S_m d ∪ S_p d).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (∑ d : Fin n, (S_m d ∪ S_p d).card) + 1 := by gcongr; exact Finset.card_biUnion_le
      _ ≤ (∑ _d : Fin n, 2) + 1 := by
          gcongr with d _
          calc (S_m d ∪ S_p d).card ≤ (S_m d).card + (S_p d).card := Finset.card_union_le _ _
            _ ≤ 1 + 1 := add_le_add (hcard_m d) (hcard_p d)
      _ = 2 * n + 1 := by simp [mul_comm]
  exact (Finset.card_le_card hsub).trans hcard_sup

/-- In 2D ($n = 2$), the regularization matrix $C$ has at most $5$ nonzeros per row (the standard
5-point Laplacian stencil). -/
theorem stencilCorrND_row_support_card_le_five
    {x : Fin N → EuclideanSpace ℝ (Fin 2)} (hx : Function.Injective x)
    (xExt : Fin N₀ → EuclideanSpace ℝ (Fin 2)) (h δ β : ℝ)
    (c : EuclideanSpace ℝ (Fin 2) → ℝ) (quadW : Fin 2 → ℝ) (i : Fin N) :
    (Finset.univ.filter fun j : Fin N ↦
      stencilCorrND x xExt h δ β c quadW i j ≠ 0).card ≤ 5 :=
  stencilCorrND_row_support_card_le hx xExt h δ β c quadW i

/-- In 3D ($n = 3$), the regularization matrix $C$ has at most $7$ nonzeros per row (the standard
7-point Laplacian stencil). -/
theorem stencilCorrND_row_support_card_le_seven
    {x : Fin N → EuclideanSpace ℝ (Fin 3)} (hx : Function.Injective x)
    (xExt : Fin N₀ → EuclideanSpace ℝ (Fin 3)) (h δ β : ℝ)
    (c : EuclideanSpace ℝ (Fin 3) → ℝ) (quadW : Fin 3 → ℝ) (i : Fin N) :
    (Finset.univ.filter fun j : Fin N ↦
      stencilCorrND x xExt h δ β c quadW i j ≠ 0).card ≤ 7 :=
  stencilCorrND_row_support_card_le hx xExt h δ β c quadW i

/-- Symmetry of $C$ (and hence of $A = B + D + C$) when the regularization weights $W_{i, d} = W_0$
are spatially uniform across interior grid points and coordinate directions. -/
theorem stencilCorrND_isSymm
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (xExt : Fin N₀ → EuclideanSpace ℝ (Fin n))
    (h δ β : ℝ) (c : EuclideanSpace ℝ (Fin n) → ℝ) (quadW : Fin n → ℝ) {W₀ : ℝ}
    (hW : ∀ i d, regWeightND x xExt h δ β quadW i d = W₀) :
    (stencilCorrND x xExt h δ β c quadW).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, stencilCorrND, Matrix.of_apply, hW]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  congr 1
  set e_d : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single d 1
  have hm_iff : x i = x j - h • e_d ↔ x j = x i + h • e_d :=
    ⟨fun h1 ↦ by rw [h1, sub_add_cancel], fun h1 ↦ by rw [h1, add_sub_cancel_right]⟩
  have hp_iff : x i = x j + h • e_d ↔ x j = x i - h • e_d :=
    ⟨fun h1 ↦ by rw [h1, add_sub_cancel_right], fun h1 ↦ by rw [h1, sub_add_cancel]⟩
  have h1 : (if x i = x j - h • e_d then c (x j) * c (x j - h • e_d) else 0) =
      if x j = x i + h • e_d then c (x i) * c (x i + h • e_d) else 0 := by
    by_cases hcond : x j = x i + h • e_d
    · have hcond' : x i = x j - h • e_d := hm_iff.mpr hcond
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond').elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim), ← hcond', ← hcond, mul_comm]
    · have hcond' : ¬(x i = x j - h • e_d) := fun h' ↦ hcond (hm_iff.mp h')
      rw [ite_eq_right_iff.mpr (fun h ↦ (hcond' h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hcond h).elim)]
  have h2 : (if x i = x j + h • e_d then c (x j) * c (x j + h • e_d) else 0) =
      if x j = x i - h • e_d then c (x i) * c (x i - h • e_d) else 0 := by
    by_cases hcond : x j = x i - h • e_d
    · have hcond' : x i = x j + h • e_d := hp_iff.mpr hcond
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond').elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim), ← hcond', ← hcond, mul_comm]
    · have hcond' : ¬(x i = x j + h • e_d) := fun h' ↦ hcond (hp_iff.mp h')
      rw [ite_eq_right_iff.mpr (fun h ↦ (hcond' h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hcond h).elim)]
  have h3 : (if i = j then c (x j) * c (x j - h • e_d) + c (x j) * c (x j + h • e_d) else 0) =
      if j = i then c (x i) * c (x i - h • e_d) + c (x i) * c (x i + h • e_d) else 0 := by
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hij h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hij h.symm).elim)]
  rw [h1, h2, h3]; ring

/-- Constant-diffusivity reduction: when $\kappa \ge 0$, $c \equiv \sqrt{\kappa}$, and
$W_{i, d} = W_0$, $C$ reduces to $W_0 \kappa / h^2$ times the standard $(2n + 1)$-point
discrete Laplacian stencil. -/
theorem stencilCorrND_const_diffusivity
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (xExt : Fin N₀ → EuclideanSpace ℝ (Fin n))
    (h δ β : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (quadW : Fin n → ℝ) {W₀ : ℝ}
    (hW : ∀ i d, regWeightND x xExt h δ β quadW i d = W₀) (i j : Fin N) :
    stencilCorrND x xExt h δ β (fun _ ↦ Real.sqrt κ) quadW i j =
      (W₀ * κ / h ^ 2) *
        ∑ d : Fin n,
          ((if x j = x i - h • EuclideanSpace.single d 1 then (1 : ℝ) else 0) -
            (if j = i then (2 : ℝ) else 0) +
            (if x j = x i + h • EuclideanSpace.single d 1 then (1 : ℝ) else 0)) := by
  simp only [stencilCorrND, Matrix.of_apply, hW, Real.mul_self_sqrt hκ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs <;> ring

end StencilDecompositionND

/-! ### Section 4.2: $n$-dimensional variable fractional order -/

section VariableOrderND

variable {n : ℕ}

/-- $n$-dimensional variable-order kernel
$$\gamma(x, y) = \frac{1}{\|y - x\|^{n + \beta(x) + \beta(y)}}.$$ -/
noncomputable def varOrderKernelND
    (β : EuclideanSpace ℝ (Fin n) → ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 / ‖y - x‖ ^ ((n : ℝ) + β x + β y)

/-- Definitional unfolding of `varOrderKernelND`. -/
theorem varOrderKernelND_def
    (β : EuclideanSpace ℝ (Fin n) → ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    varOrderKernelND β x y = 1 / ‖y - x‖ ^ ((n : ℝ) + β x + β y) := rfl

/-- Symmetry of `varOrderKernelND`: $\gamma(y, x) = \gamma(x, y)$. -/
theorem varOrderKernelND_symm
    (β : EuclideanSpace ℝ (Fin n) → ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    varOrderKernelND β y x = varOrderKernelND β x y := by
  rw [varOrderKernelND_def, varOrderKernelND_def, norm_sub_rev]; congr 2; ring

/-- Compatibility of `varOrderKernelND` with unit-diffusivity `varOrderKernel`. -/
theorem varOrderKernelND_eq_varOrderKernel
    (β : EuclideanSpace ℝ (Fin n) → ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    varOrderKernelND β x y = varOrderKernel (fun _ ↦ 1) β x y := by
  rw [varOrderKernelND_def, varOrderKernel_def, geoMeanDiffusivity_const 1 zero_le_one]

/-- Exact logarithmic expansion factor of the variable-order kernel
(``):
$$\frac{1}{\|y - x\|^{n + \beta(x) + \beta(y)}}
  = \frac{1}{\|y - x\|^{n + 2\beta(x)}} \exp\big(-(\beta(y) - \beta(x))\log\|y - x\|\big)$$
for $y \ne x$. -/
theorem varOrderKernelND_eq_rpow_mul_exp
    (β : EuclideanSpace ℝ (Fin n) → ℝ) {x y : EuclideanSpace ℝ (Fin n)} (hxy : y ≠ x) :
    varOrderKernelND β x y =
      (1 / ‖y - x‖ ^ ((n : ℝ) + 2 * β x)) *
        Real.exp (-(β y - β x) * Real.log ‖y - x‖) := by
  have hr : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  rw [varOrderKernelND_def, one_div, one_div, ← Real.rpow_neg hr.le, ← Real.rpow_neg hr.le,
    Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hr, ← Real.exp_add]
  congr 1; ring

/-- Full quadratic/logarithmic desingularization term for $n$-dimensional variable fractional order
(``):
$$C(y) = \frac{w_\delta(\|r\|)\,\left(r^T \nabla^2 u_i r
  - 2\,(r^T \nabla \beta(x_i))(\nabla u(x_i)^T r)\log\|r\|\right)}{\|r\|^{n + 2\beta_i}}.$$ -/
noncomputable def desingFullVarOrderND
    (δ β_i : ℝ) (grad_β grad_u : EuclideanSpace ℝ (Fin n))
    (hess_u : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n)) : ℝ :=
  windowFn δ ‖r‖ *
    ((∑ p : Fin n, ∑ q : Fin n, hess_u p q * r p * r q) -
      2 * inner ℝ r grad_β * inner ℝ grad_u r * Real.log ‖r‖) /
    ‖r‖ ^ ((n : ℝ) + 2 * β_i)

/-- Definitional unfolding of `desingFullVarOrderND`. -/
theorem desingFullVarOrderND_def
    (δ β_i : ℝ) (grad_β grad_u : EuclideanSpace ℝ (Fin n))
    (hess_u : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n)) :
    desingFullVarOrderND δ β_i grad_β grad_u hess_u r =
      windowFn δ ‖r‖ *
        ((∑ p : Fin n, ∑ q : Fin n, hess_u p q * r p * r q) -
          2 * inner ℝ r grad_β * inner ℝ grad_u r * Real.log ‖r‖) /
        ‖r‖ ^ ((n : ℝ) + 2 * β_i) := rfl

/-- Coordinate-diagonalized desingularization term for $n$-dimensional variable fractional order:
$$\sum_{d = 1}^n \frac{w_\delta(\|r\|)\,(\partial^2_{dd} u_i\,r_d^2
  - 2\,\partial_d u_i\,\partial_d \beta_i\,r_d^2\log\|r\|)}{\|r\|^{n + 2\beta_i}}.$$ -/
noncomputable def desingDiagVarOrderND
    (δ β_i : ℝ) (grad_β grad_u : EuclideanSpace ℝ (Fin n))
    (hess_u : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ d : Fin n,
    windowFn δ ‖r‖ *
      (hess_u d d * (r d) ^ 2 - 2 * grad_u d * grad_β d * (r d) ^ 2 * Real.log ‖r‖) /
      ‖r‖ ^ ((n : ℝ) + 2 * β_i)

/-- Definitional unfolding of `desingDiagVarOrderND`. -/
theorem desingDiagVarOrderND_def
    (δ β_i : ℝ) (grad_β grad_u : EuclideanSpace ℝ (Fin n))
    (hess_u : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n)) :
    desingDiagVarOrderND δ β_i grad_β grad_u hess_u r =
      ∑ d : Fin n,
        windowFn δ ‖r‖ *
          (hess_u d d * (r d) ^ 2 - 2 * grad_u d * grad_β d * (r d) ^ 2 * Real.log ‖r‖) /
          ‖r‖ ^ ((n : ℝ) + 2 * β_i) := rfl

private lemma integrable_windowND_coord_mul_coord_mul_log_div_rpow {δ β : ℝ} (hδ : 0 < δ)
    (hβ : β ∈ Ioo (0 : ℝ) 1) (p q : Fin n) :
    Integrable (fun t : EuclideanSpace ℝ (Fin n) ↦
      windowFn δ ‖t‖ * Real.log ‖t‖ / ‖t‖ ^ ((n : ℝ) + 2 * β) * (t p * t q)) := by
  have hdom : Integrable (fun t : EuclideanSpace ℝ (Fin n) ↦
      ‖windowFn δ ‖t‖ * (t p) ^ 2 * Real.log ‖t‖ / ‖t‖ ^ ((n : ℝ) + 2 * β)‖ +
        ‖windowFn δ ‖t‖ * (t q) ^ 2 * Real.log ‖t‖ / ‖t‖ ^ ((n : ℝ) + 2 * β)‖) :=
    (integrable_windowND_coord_sq_mul_log_div_rpow hδ hβ p).norm.add
      (integrable_windowND_coord_sq_mul_log_div_rpow hδ hβ q).norm
  have hmeas : AEStronglyMeasurable (fun t : EuclideanSpace ℝ (Fin n) ↦
      windowFn δ ‖t‖ * Real.log ‖t‖ / ‖t‖ ^ ((n : ℝ) + 2 * β) * (t p * t q)) volume :=
    (((((continuous_windowFn hδ).comp continuous_norm).measurable.mul
      (Real.measurable_log.comp continuous_norm.measurable)).div
      (continuous_norm.measurable.pow_const ((n : ℝ) + 2 * β))).mul
      (((EuclideanSpace.proj p).continuous.measurable).mul
        ((EuclideanSpace.proj q).continuous.measurable))).aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_nonneg (windowFn_nonneg δ ‖t‖),
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg t) _), abs_mul,
    Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_nonneg (windowFn_nonneg δ ‖t‖),
    abs_of_nonneg (sq_nonneg (t p)), abs_of_nonneg (Real.rpow_nonneg (norm_nonneg t) _),
    Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_nonneg (windowFn_nonneg δ ‖t‖),
    abs_of_nonneg (sq_nonneg (t q)), abs_of_nonneg (Real.rpow_nonneg (norm_nonneg t) _)]
  have hamgm : |t p| * |t q| ≤ (t p) ^ 2 + (t q) ^ 2 := by
    nlinarith [sq_nonneg (|t p| - |t q|), sq_abs (t p), sq_abs (t q)]
  have hnonneg : 0 ≤ windowFn δ ‖t‖ * |Real.log ‖t‖| / ‖t‖ ^ ((n : ℝ) + 2 * β) :=
    div_nonneg (mul_nonneg (windowFn_nonneg δ ‖t‖) (abs_nonneg _))
      (Real.rpow_nonneg (norm_nonneg t) _)
  calc windowFn δ ‖t‖ * |Real.log ‖t‖| / ‖t‖ ^ ((n : ℝ) + 2 * β) * (|t p| * |t q|)
      ≤ windowFn δ ‖t‖ * |Real.log ‖t‖| / ‖t‖ ^ ((n : ℝ) + 2 * β) * ((t p) ^ 2 + (t q) ^ 2) :=
        mul_le_mul_of_nonneg_left hamgm hnonneg
    _ = windowFn δ ‖t‖ * (t p) ^ 2 * |Real.log ‖t‖| / ‖t‖ ^ ((n : ℝ) + 2 * β) +
          windowFn δ ‖t‖ * (t q) ^ 2 * |Real.log ‖t‖| / ‖t‖ ^ ((n : ℝ) + 2 * β) := by ring

/-- Pointwise algebraic decomposition of `desingFullVarOrderND` into `desingDiagVarOrderND` plus
off-diagonal ($p \ne q$) Hessian and gradient-product logarithmic terms. -/
theorem desingFullVarOrderND_eq
    (δ β_i : ℝ) (grad_β grad_u : EuclideanSpace ℝ (Fin n))
    (hess_u : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n)) :
    desingFullVarOrderND δ β_i grad_β grad_u hess_u r =
      desingDiagVarOrderND δ β_i grad_β grad_u hess_u r +
        (∑ p : Fin n, ∑ q : Fin n, if p = q then 0 else
          hess_u p q * (windowFn δ ‖r‖ / ‖r‖ ^ ((n : ℝ) + 2 * β_i) * (r p * r q))) +
        (∑ p : Fin n, ∑ q : Fin n, if p = q then 0 else
          (-2 * grad_β p * grad_u q) *
            (windowFn δ ‖r‖ * Real.log ‖r‖ / ‖r‖ ^ ((n : ℝ) + 2 * β_i) * (r p * r q))) := by
  set W : ℝ := windowFn δ ‖r‖ / ‖r‖ ^ ((n : ℝ) + 2 * β_i)
  set WL : ℝ := windowFn δ ‖r‖ * Real.log ‖r‖ / ‖r‖ ^ ((n : ℝ) + 2 * β_i)
  have hhess_split :
      windowFn δ ‖r‖ * (∑ p : Fin n, ∑ q : Fin n, hess_u p q * r p * r q) /
          ‖r‖ ^ ((n : ℝ) + 2 * β_i) =
        (∑ d : Fin n, windowFn δ ‖r‖ * (hess_u d d * (r d) ^ 2) / ‖r‖ ^ ((n : ℝ) + 2 * β_i)) +
        ∑ p : Fin n, ∑ q : Fin n, if p = q then 0 else hess_u p q * (W * (r p * r q)) := by
    rw [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
    simp only [ite_true, zero_add]
    have hdiag : windowFn δ ‖r‖ * (hess_u p p * r p * r p) * (‖r‖ ^ ((n : ℝ) + 2 * β_i))⁻¹ =
        windowFn δ ‖r‖ * (hess_u p p * (r p) ^ 2) / ‖r‖ ^ ((n : ℝ) + 2 * β_i) := by ring
    rw [hdiag]
    congr 1
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [ite_eq_right_iff.mpr fun hpq ↦ (Finset.ne_of_mem_erase hq hpq.symm).elim]
    simp only [W]; ring
  have hgrad_split :
      windowFn δ ‖r‖ * (-(2 * inner ℝ r grad_β * inner ℝ grad_u r * Real.log ‖r‖)) /
          ‖r‖ ^ ((n : ℝ) + 2 * β_i) =
        (∑ d : Fin n,
          windowFn δ ‖r‖ * (-2 * grad_u d * grad_β d * (r d) ^ 2 * Real.log ‖r‖) /
            ‖r‖ ^ ((n : ℝ) + 2 * β_i)) +
        ∑ p : Fin n, ∑ q : Fin n, if p = q then 0 else
          (-2 * grad_β p * grad_u q) * (WL * (r p * r q)) := by
    have hexp : windowFn δ ‖r‖ * (-(2 * inner ℝ r grad_β * inner ℝ grad_u r * Real.log ‖r‖)) /
          ‖r‖ ^ ((n : ℝ) + 2 * β_i) =
        ∑ p : Fin n, ∑ q : Fin n, (-2 * grad_β p * grad_u q) * (WL * (r p * r q)) := by
      rw [inner_euclideanSpace_eq, inner_euclideanSpace_eq, div_eq_mul_inv]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_neg, neg_mul, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
        simp only [WL]; ring
    rw [hexp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
    simp only [ite_true, zero_add]
    have hdiag : (-2 * grad_β p * grad_u p) * (WL * (r p * r p)) =
        windowFn δ ‖r‖ * (-2 * grad_u p * grad_β p * (r p) ^ 2 * Real.log ‖r‖) /
          ‖r‖ ^ ((n : ℝ) + 2 * β_i) := by simp only [WL]; ring
    rw [hdiag]
    congr 1
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [ite_eq_right_iff.mpr fun hpq ↦ (Finset.ne_of_mem_erase hq hpq.symm).elim]
  have hmain : desingFullVarOrderND δ β_i grad_β grad_u hess_u r =
      windowFn δ ‖r‖ * (∑ p : Fin n, ∑ q : Fin n, hess_u p q * r p * r q) /
        ‖r‖ ^ ((n : ℝ) + 2 * β_i) +
      windowFn δ ‖r‖ * (-(2 * inner ℝ r grad_β * inner ℝ grad_u r * Real.log ‖r‖)) /
        ‖r‖ ^ ((n : ℝ) + 2 * β_i) := by
    simp only [desingFullVarOrderND_def]; ring
  have hdiag_combine :
      (∑ d : Fin n, windowFn δ ‖r‖ * (hess_u d d * (r d) ^ 2) / ‖r‖ ^ ((n : ℝ) + 2 * β_i)) +
        (∑ d : Fin n,
          windowFn δ ‖r‖ * (-2 * grad_u d * grad_β d * (r d) ^ 2 * Real.log ‖r‖) /
            ‖r‖ ^ ((n : ℝ) + 2 * β_i)) =
      desingDiagVarOrderND δ β_i grad_β grad_u hess_u r := by
    rw [desingDiagVarOrderND_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ ↦ by ring
  linarith

/-- Global Bochner integrability of `desingDiagVarOrderND` for $\delta > 0$ and
$\beta_i \in (0, 1)$. -/
theorem integrable_desingDiagVarOrderND
    {δ : ℝ} (hδ : 0 < δ) {β_i : ℝ} (hβ : β_i ∈ Ioo (0 : ℝ) 1)
    (grad_β grad_u : EuclideanSpace ℝ (Fin n)) (hess_u : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (desingDiagVarOrderND δ β_i grad_β grad_u hess_u) := by
  change Integrable (fun t : EuclideanSpace ℝ (Fin n) ↦ ∑ d : Fin n,
    windowFn δ ‖t‖ *
      (hess_u d d * (t d) ^ 2 - 2 * grad_u d * grad_β d * (t d) ^ 2 * Real.log ‖t‖) /
      ‖t‖ ^ ((n : ℝ) + 2 * β_i))
  refine integrable_finsetSum Finset.univ fun d _ ↦ ?_
  have h1 := (integrable_windowND_coord_sq_div_rpow hδ hβ d).const_mul (hess_u d d)
  have h2 := (integrable_windowND_coord_sq_mul_log_div_rpow hδ hβ d).const_mul
    (2 * grad_u d * grad_β d)
  exact (h1.sub h2).congr (Eventually.of_forall fun t ↦ by dsimp only [Pi.sub_apply]; ring)

/-- Reduction of the set integral of `desingDiagVarOrderND` over any set containing
`Metric.ball x δ` to the coordinate-wise sum of full-space radial-weighted integrals. -/
theorem integral_desingDiagVarOrderND_eq_sum
    {δ : ℝ} (hδ : 0 < δ) {β_i : ℝ} (hβ : β_i ∈ Ioo (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hball : Metric.ball x δ ⊆ S) (grad_β grad_u : EuclideanSpace ℝ (Fin n))
    (hess_u : Matrix (Fin n) (Fin n) ℝ) :
    ∫ y in S, desingDiagVarOrderND δ β_i grad_β grad_u hess_u (y - x) =
      (∑ d : Fin n, hess_u d d *
        (∫ t : EuclideanSpace ℝ (Fin n),
          windowFn δ ‖t‖ * (t d) ^ 2 / ‖t‖ ^ ((n : ℝ) + 2 * β_i))) -
      2 * ∑ d : Fin n, grad_u d * grad_β d *
        (∫ t : EuclideanSpace ℝ (Fin n),
          windowFn δ ‖t‖ * (t d) ^ 2 * Real.log ‖t‖ / ‖t‖ ^ ((n : ℝ) + 2 * β_i)) := by
  dsimp only [desingDiagVarOrderND]
  rw [integral_finsetSum Finset.univ]
  · have hterm : ∀ d : Fin n,
        (∫ y in S,
          windowFn δ ‖y - x‖ *
            (hess_u d d * ((y - x) d) ^ 2 -
              2 * grad_u d * grad_β d * ((y - x) d) ^ 2 * Real.log ‖y - x‖) /
            ‖y - x‖ ^ ((n : ℝ) + 2 * β_i)) =
        hess_u d d *
          (∫ t : EuclideanSpace ℝ (Fin n),
            windowFn δ ‖t‖ * (t d) ^ 2 / ‖t‖ ^ ((n : ℝ) + 2 * β_i)) -
        2 * (grad_u d * grad_β d *
          (∫ t : EuclideanSpace ℝ (Fin n),
            windowFn δ ‖t‖ * (t d) ^ 2 * Real.log ‖t‖ / ‖t‖ ^ ((n : ℝ) + 2 * β_i))) := by
      intro d
      have hi1 : IntegrableOn
          (fun y : EuclideanSpace ℝ (Fin n) ↦
            hess_u d d *
              (windowFn δ ‖y - x‖ * ((y - x) d) ^ 2 / ‖y - x‖ ^ ((n : ℝ) + 2 * β_i))) S :=
        (((integrable_windowND_coord_sq_div_rpow hδ hβ d).comp_sub_right
          x).integrableOn (s := S)).const_mul (hess_u d d)
      have hi2 : IntegrableOn
          (fun y : EuclideanSpace ℝ (Fin n) ↦
            2 * (grad_u d * grad_β d *
              (windowFn δ ‖y - x‖ * ((y - x) d) ^ 2 * Real.log ‖y - x‖ /
                ‖y - x‖ ^ ((n : ℝ) + 2 * β_i)))) S :=
        ((((integrable_windowND_coord_sq_mul_log_div_rpow hδ hβ d).comp_sub_right
          x).integrableOn (s := S)).const_mul (grad_u d * grad_β d)).const_mul 2
      have hsplit :
          (fun y : EuclideanSpace ℝ (Fin n) ↦
            windowFn δ ‖y - x‖ *
              (hess_u d d * ((y - x) d) ^ 2 -
                2 * grad_u d * grad_β d * ((y - x) d) ^ 2 * Real.log ‖y - x‖) /
              ‖y - x‖ ^ ((n : ℝ) + 2 * β_i)) =
          fun y ↦
            hess_u d d *
              (windowFn δ ‖y - x‖ * ((y - x) d) ^ 2 / ‖y - x‖ ^ ((n : ℝ) + 2 * β_i)) -
            2 * (grad_u d * grad_β d *
              (windowFn δ ‖y - x‖ * ((y - x) d) ^ 2 * Real.log ‖y - x‖ /
                ‖y - x‖ ^ ((n : ℝ) + 2 * β_i))) := by funext y; ring
      have hcompl : ∀ y ∉ S, δ ≤ ‖y - x‖ := by
        intro y hy
        have hnot : y ∉ Metric.ball x δ := fun h ↦ hy (hball h)
        rwa [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
      rw [hsplit, integral_sub hi1 hi2, integral_const_mul, integral_const_mul, integral_const_mul,
        setIntegral_eq_integral_of_forall_compl_eq_zero,
        integral_sub_right_eq_self
          (fun t : EuclideanSpace ℝ (Fin n) ↦
            windowFn δ ‖t‖ * (t d) ^ 2 / ‖t‖ ^ ((n : ℝ) + 2 * β_i)) x,
        setIntegral_eq_integral_of_forall_compl_eq_zero,
        integral_sub_right_eq_self
          (fun t : EuclideanSpace ℝ (Fin n) ↦
            windowFn δ ‖t‖ * (t d) ^ 2 * Real.log ‖t‖ / ‖t‖ ^ ((n : ℝ) + 2 * β_i)) x]
      · intro y hy; simp [windowFn_eq_zero_of_le ((hcompl y hy).trans (le_abs_self _))]
      · intro y hy; simp [windowFn_eq_zero_of_le ((hcompl y hy).trans (le_abs_self _))]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  · intro d _
    have h1 := ((integrable_windowND_coord_sq_div_rpow hδ hβ d).comp_sub_right
      x).integrableOn (s := S) |>.const_mul (hess_u d d)
    have h2 := ((integrable_windowND_coord_sq_mul_log_div_rpow hδ hβ d).comp_sub_right
      x).integrableOn (s := S) |>.const_mul (2 * grad_u d * grad_β d)
    exact (h1.sub h2).congr (Eventually.of_forall fun y ↦ by dsimp only [Pi.sub_apply]; ring)

/-- Cross-term cancellation theorem for variable fractional order: over any domain $S$ containing
`Metric.ball x δ`, all off-diagonal ($p \ne q$) quadratic and logarithmic cross-coordinate terms in
`desingFullVarOrderND` integrate to zero by coordinate reflection. -/
theorem integral_desingFullVarOrderND_eq_diag
    {δ : ℝ} (hδ : 0 < δ) {β_i : ℝ} (hβ : β_i ∈ Ioo (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hball : Metric.ball x δ ⊆ S) (grad_β grad_u : EuclideanSpace ℝ (Fin n))
    (hess_u : Matrix (Fin n) (Fin n) ℝ) :
    ∫ y in S, desingFullVarOrderND δ β_i grad_β grad_u hess_u (y - x) =
      ∫ y in S, desingDiagVarOrderND δ β_i grad_β grad_u hess_u (y - x) := by
  have hdiag_int : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        desingDiagVarOrderND δ β_i grad_β grad_u hess_u (y - x)) S :=
    ((integrable_desingDiagVarOrderND hδ hβ grad_β grad_u hess_u).comp_sub_right x).integrableOn
  have hcross1_int := integrable_offDiag_sum (n := n) (x := x) (S := S)
    (g := fun r ↦ windowFn δ r / r ^ ((n : ℝ) + 2 * β_i))
    (integrable_windowND_coord_mul_coord_div_rpow (n := n) hδ hβ) (fun p q ↦ hess_u p q)
  have hcross2_int := integrable_offDiag_sum (n := n) (x := x) (S := S)
    (g := fun r ↦ windowFn δ r * Real.log r / r ^ ((n : ℝ) + 2 * β_i))
    (integrable_windowND_coord_mul_coord_mul_log_div_rpow (n := n) hδ hβ)
    (fun p q ↦ -2 * grad_β p * grad_u q)
  simp_rw [desingFullVarOrderND_eq]
  erw [integral_add (hdiag_int.add hcross1_int) hcross2_int, integral_add hdiag_int hcross1_int]
  have hcross1_zero := integral_offDiag_sum_eq_zero (n := n) (x := x) (S := S) hball
    (g := fun r ↦ windowFn δ r / r ^ ((n : ℝ) + 2 * β_i))
    (fun r hr ↦ by simp [windowFn_eq_zero_of_le (hr.trans (le_abs_self r))])
    (integrable_windowND_coord_mul_coord_div_rpow (n := n) hδ hβ) (fun p q ↦ hess_u p q)
  have hcross2_zero := integral_offDiag_sum_eq_zero (n := n) (x := x) (S := S) hball
    (g := fun r ↦ windowFn δ r * Real.log r / r ^ ((n : ℝ) + 2 * β_i))
    (fun r hr ↦ by simp [windowFn_eq_zero_of_le (hr.trans (le_abs_self r))])
    (integrable_windowND_coord_mul_coord_mul_log_div_rpow (n := n) hδ hβ)
    (fun p q ↦ -2 * grad_β p * grad_u q)
  rw [hcross1_zero, hcross2_zero, add_zero, add_zero]

/-- Regularized integral splitting theorem for $n$-dimensional variable fractional order
(``):
$$-2 \int_S \frac{u(y) - u(x)}{\|y - x\|^{n + \beta(x) + \beta(y)}}\,dy
  = \int_S \left[\frac{-2(u(y) - u(x))}{\|y - x\|^{n + \beta(x) + \beta(y)}}
    + C_{\mathrm{diag}}(y)\right] dy
  - \sum_{d=1}^n \partial^2_{dd} u_i \int_{\mathbb{R}^n} \frac{w_\delta(\|t\|)\,t_d^2}
    {\|t\|^{n + 2\beta(x)}}\,dt
  + 2 \sum_{d=1}^n \partial_d u_i\,\partial_d \beta_i
    \int_{\mathbb{R}^n} \frac{w_\delta(\|t\|)\,t_d^2 \log\|t\|}{\|t\|^{n + 2\beta(x)}}\,dt.$$ -/
theorem varOrderOpND_eq_regularized_sub
    {δ : ℝ} (hδ : 0 < δ) {β u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hβ : β x ∈ Ioo (0 : ℝ) 1)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hball : Metric.ball x δ ⊆ S)
    (grad_β grad_u : EuclideanSpace ℝ (Fin n)) (hess_u : Matrix (Fin n) (Fin n) ℝ)
    (hIntReg : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        -2 * (u y - u x) * varOrderKernelND β x y +
          desingDiagVarOrderND δ (β x) grad_β grad_u hess_u (y - x)) S) :
    -2 * ∫ y in S, (u y - u x) * varOrderKernelND β x y =
      (∫ y in S, (-2 * (u y - u x) * varOrderKernelND β x y +
        desingDiagVarOrderND δ (β x) grad_β grad_u hess_u (y - x))) -
      (∑ d : Fin n, hess_u d d *
        (∫ t : EuclideanSpace ℝ (Fin n),
          windowFn δ ‖t‖ * (t d) ^ 2 / ‖t‖ ^ ((n : ℝ) + 2 * β x))) +
      2 * ∑ d : Fin n, grad_u d * grad_β d *
        (∫ t : EuclideanSpace ℝ (Fin n),
          windowFn δ ‖t‖ * (t d) ^ 2 * Real.log ‖t‖ / ‖t‖ ^ ((n : ℝ) + 2 * β x)) := by
  have hdiag_int : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        desingDiagVarOrderND δ (β x) grad_β grad_u hess_u (y - x)) S :=
    ((integrable_desingDiagVarOrderND hδ hβ grad_β grad_u hess_u).comp_sub_right x).integrableOn
  have hsing_int : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin n) ↦ -2 * (u y - u x) * varOrderKernelND β x y) S :=
    (hIntReg.sub hdiag_int).congr (Filter.Eventually.of_forall fun y ↦ by
      dsimp only [Pi.sub_apply]; ring)
  have hsplit := integral_add hsing_int hdiag_int
  have hdiag_sum := integral_desingDiagVarOrderND_eq_sum hδ hβ hball grad_β grad_u hess_u
  have hsing_eq :
      -2 * (∫ y in S, (u y - u x) * varOrderKernelND β x y) =
        ∫ y in S, -2 * (u y - u x) * varOrderKernelND β x y := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; ring
  linarith

end VariableOrderND

end Papers.arxiv_2108_12772
