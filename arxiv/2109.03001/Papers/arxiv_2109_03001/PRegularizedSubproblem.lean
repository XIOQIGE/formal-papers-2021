module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijia Yang, Yong Xia, Shu Wang, "Unifying
   Farkas lemma and S-lemma: new theory and applications in nonquadratic nonconvex
   optimization", arXiv:2109.03001, https://arxiv.org/abs/2109.03001. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03001.BlockSchur
public import Papers.arxiv_2109_03001.Preliminaries

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2109_03001.ULemma

/-!
# Hidden Convexity of the Generalized $p$-Regularized Subproblem ($p > 2$)

This module formalizes Section 4.1 of Yang, Xia, and Wang (`arXiv:2109.03001v1`) in Lean with
standard axioms:

1. **Objective, coercivity, and positive-weight scaling reduction (`pRegObj`, `pRegVal`,
   `bddBelow_range_pRegObj`, `pRegObj_scaling`, `pRegVal_scaling`)**:
   for $h_{\rho}(x) = x^T A x + b^T x + \rho \|x\|^p$ with $p > 2$ and $\rho > 0$, the change of
   variables $x = \rho^{-\frac{1}{p-2}} \tilde{x}$ reduces the problem without loss of generality
   to $\rho = 1$ with scaled linear vector $\rho^{\frac{1}{p-2}} b$ and optimal value scaling
   $v_{\rho} = \rho^{-\frac{2}{p-2}} v_1$.
2. **Closed-form dual function $\Phi(\lambda)$ and concavity (`pRegPhi`, `pRegZStar`, `pRegPhi_le`,
   `pRegPhi_attained`, `pRegPhi_eq_sInf`, `pRegPhi_concaveOn`)**:
   for $p > 2$ and $\lambda \ge 0$,
   $\Phi(\lambda) = \min_{z \ge 0} \{z^{p/2} - \lambda z\} =
   \lambda^{\frac{p}{p-2}} ((2/p)^{\frac{p}{p-2}} - (2/p)^{\frac{2}{p-2}})$, attained at
   $z^* = (2\lambda/p)^{\frac{2}{p-2}}$ and concave on $[0, \infty)$.
3. **Epigraph lifting, U-lemma duality, block LMI, and univariate hidden convexity
   (`pReg_epigraph_iff`, `pReg_uLemma_iff`, `pReg_blockLMI_iff`, `pReg_schur_easy_iff`,
   `pReg_schur_hard_iff`, `pReg_hidden_convexity_easy`, `pReg_hidden_convexity_hard`,
   `pReg_hidden_convexity`)**:
   for symmetric $A$ with $\lambda_{\min}(A) < 0$, the nonconvex $p$-regularized subproblem is
   equivalent to maximizing the concave univariate function
   $\Phi(\lambda) - \frac{1}{4} b^T (A + \lambda I)^{-1} b$ on $(-\lambda_{\min}(A), \infty)$ in the
   easy case $b \notin \mathrm{Range}(A - \lambda_{\min}(A) I)$, or
   $\Phi(\lambda) - \frac{1}{4} b^T (A + \lambda I)^+ b$ on $[-\lambda_{\min}(A), \infty)$ in the
   hard case $b \in \mathrm{Range}(A - \lambda_{\min}(A) I)$.
4. **Global minimizer recovery (`pReg_recover_easy`, `pReg_recover_easy_of_isLocalMax`,
   `pReg_recover_hard`)**:
   from an optimal dual multiplier $\lambda^*$ and $z^* = (2\lambda^*/p)^{\frac{2}{p-2}}$, the
   global minimizer $x^*$ is recovered explicitly as $x^* = -\frac{1}{2} (A + \lambda^* I)^{-1} b$
   when $\lambda^* > -\lambda_{\min}(A)$ (with $(x^*)^T x^* = z^*$ enforced automatically by
   stationarity of the dual objective), or as any solution to $2(A + \lambda^* I)x + b = 0$ and
   $x^T x = z^*$ when $\lambda^* = -\lambda_{\min}(A)$.

## Main declarations

- `Papers.arxiv_2109_03001.euclidNorm`, `Papers.arxiv_2109_03001.pRegObj`,
  `Papers.arxiv_2109_03001.pRegVal`: Euclidean $\ell_2$ norm $\sqrt{x^T x}$, objective
  $x^T A x + b^T x + \rho \|x\|^p$, and optimal value $\inf_x h_{\rho}(x)$.
- `Papers.arxiv_2109_03001.pRegObj_scaling`, `Papers.arxiv_2109_03001.pRegVal_scaling`:
  exact reduction of $\rho > 0$ to $\rho = 1$.
- `Papers.arxiv_2109_03001.pRegPhi`, `Papers.arxiv_2109_03001.pRegZStar`: closed-form dual
  function $\Phi(\lambda)$ and minimizer $z^*(\lambda) = (2\lambda/p)^{\frac{2}{p-2}}$.
- `Papers.arxiv_2109_03001.pRegPhi_eq_sInf`, `Papers.arxiv_2109_03001.pRegPhi_concaveOn`:
  variational identity and concavity of $\Phi$ on $[0, \infty)$.
- `Papers.arxiv_2109_03001.pReg_hidden_convexity_easy`,
  `Papers.arxiv_2109_03001.pReg_hidden_convexity_hard`,
  `Papers.arxiv_2109_03001.pReg_hidden_convexity`: hidden-convexity univariate reformulations
  of ($p$-RS) in the easy and hard cases.
- `Papers.arxiv_2109_03001.pReg_recover_easy`,
  `Papers.arxiv_2109_03001.pReg_recover_easy_of_isLocalMax`,
  `Papers.arxiv_2109_03001.pReg_recover_hard`: global minimizer recovery in the easy and hard
  cases.

## Source correspondence

Source file `main.tex` (`arXiv:2109.03001v1`):
- Section 4.1, problem definition & $\rho = 1$ scaling reduction (lines 373–377):
  `euclidNorm`, `pRegObj`, `pRegVal`, `bddBelow_range_pRegObj`, `pRegObj_scaling`,
  `pRegVal_scaling`.
- Section 4.1, Eq. (14) (`\label{Phi:1}`, lines 418–424):
  `pRegPhi`, `pRegZStar`, `pRegPhi_le`, `pRegPhi_attained`, `pRegPhi_eq_sInf`,
  `pRegPhi_concaveOn`.
- Section 4.1, Eqs. (9)–(13) (`\label{prs:0}`, `\label{prs:1}`, `\label{prs:2}`, `\label{prs:hc}`,
  `\label{prs:3}`, lines 385–416):
  `pReg_epigraph_iff`, `pReg_uLemma_iff`, `pReg_blockLMI_iff`, `pReg_schur_easy_iff`,
  `pReg_schur_hard_iff`, `pReg_hidden_convexity_easy`, `pReg_hidden_convexity_hard`,
  `pReg_hidden_convexity`.
- Section 4.1, optimal solution recovery (lines 426–434):
  `pReg_recover_easy`, `pReg_recover_easy_of_isLocalMax`, `pReg_recover_hard`.
-/

public section

open Matrix
open scoped BigOperators Matrix MatrixOrder

namespace Papers.arxiv_2109_03001

/-! ### Euclidean Norm, $p$-Regularized Objective, Coercivity, and $\rho > 0$ Scaling Reduction -/

/-- Standard Euclidean $\ell_2$ norm `‖x‖ = √(x ⬝ᵥ x)` on `n → ℝ`. -/
noncomputable def euclidNorm {n : Type*} [Fintype n] (x : n → ℝ) : ℝ :=
  Real.sqrt (x ⬝ᵥ x)

/-- `euclidNorm x` is always nonnegative. -/
lemma euclidNorm_nonneg {n : Type*} [Fintype n] (x : n → ℝ) :
    0 ≤ euclidNorm x :=
  Real.sqrt_nonneg _

/-- The square of `euclidNorm x` equals `x ⬝ᵥ x`. -/
@[simp]
lemma euclidNorm_sq {n : Type*} [Fintype n] (x : n → ℝ) :
    euclidNorm x ^ 2 = x ⬝ᵥ x :=
  Real.sq_sqrt (dotProduct_self_star_nonneg x)

/-- `euclidNorm x = 0` if and only if `x = 0`. -/
lemma euclidNorm_eq_zero_iff {n : Type*} [Fintype n] (x : n → ℝ) :
    euclidNorm x = 0 ↔ x = 0 := by
  have hx_nn : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_self_star_nonneg x
  rw [euclidNorm, Real.sqrt_eq_zero hx_nn, dotProduct,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (x i)]
  simp [funext_iff]

/-- `euclidNorm (c • x) = |c| * euclidNorm x`. -/
lemma euclidNorm_smul {n : Type*} [Fintype n] (c : ℝ) (x : n → ℝ) :
    euclidNorm (c • x) = |c| * euclidNorm x := by
  simp only [euclidNorm, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have hid : c * (c * (x ⬝ᵥ x)) = c ^ 2 * (x ⬝ᵥ x) := by ring
  rw [hid, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma abs_dotProduct_le_euclidNorm_mul {n : Type*} [Fintype n] (b x : n → ℝ) :
    |b ⬝ᵥ x| ≤ euclidNorm b * euclidNorm x := by
  have h := abs_real_inner_le_norm (WithLp.toLp 2 b) (WithLp.toLp 2 x)
  simpa [PiLp.inner_apply, EuclideanSpace.norm_eq, euclidNorm, dotProduct, mul_comm, sq] using h

private lemma abs_quad_le_sum_abs_mul_sq {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (x : n → ℝ) :
    |x ⬝ᵥ A *ᵥ x| ≤ (∑ i : n, ∑ j : n, |A i j|) * euclidNorm x ^ 2 := by
  rw [euclidNorm_sq]
  have hdot : x ⬝ᵥ A *ᵥ x = ∑ i : n, ∑ j : n, x i * (A i j * x j) := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hdot_sq : x ⬝ᵥ x = ∑ k : n, x k ^ 2 := by simp [dotProduct, sq]
  rw [hdot]
  calc |∑ i : n, ∑ j : n, x i * (A i j * x j)|
      ≤ ∑ i : n, |∑ j : n, x i * (A i j * x j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : n, ∑ j : n, |x i * (A i j * x j)| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : n, ∑ j : n, |A i j| * (x ⬝ᵥ x) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hxi : x i ^ 2 ≤ x ⬝ᵥ x := by
            rw [hdot_sq]
            exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (x k)) (Finset.mem_univ i)
          have hxj : x j ^ 2 ≤ x ⬝ᵥ x := by
            rw [hdot_sq]
            exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (x k)) (Finset.mem_univ j)
          have habs_ij : |x i * x j| ≤ x ⬝ᵥ x := by
            rw [abs_mul]
            nlinarith [abs_nonneg (x i), abs_nonneg (x j), sq_abs (x i), sq_abs (x j)]
          have hid : |x i * (A i j * x j)| = |A i j| * |x i * x j| := by
            rw [abs_mul, abs_mul, abs_mul]; ring
          rw [hid]
          exact mul_le_mul_of_nonneg_left habs_ij (abs_nonneg _)
    _ = (∑ i : n, ∑ j : n, |A i j|) * (x ⬝ᵥ x) := by
          simp_rw [← Finset.sum_mul]

/-- Objective function `h_ρ(x) = x ⬝ᵥ A *ᵥ x + b ⬝ᵥ x + ρ * (euclidNorm x) ^ p` of the
generalized $p$-regularized subproblem (`p`-RS). -/
noncomputable def pRegObj {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (b : n → ℝ) (p ρ : ℝ) (x : n → ℝ) : ℝ :=
  x ⬝ᵥ A *ᵥ x + b ⬝ᵥ x + ρ * euclidNorm x ^ p

/-- Optimal value `v(p-RS) = sInf (Set.range (pRegObj A b p ρ))` of the generalized
$p$-regularized subproblem. -/
noncomputable def pRegVal {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (b : n → ℝ) (p ρ : ℝ) : ℝ :=
  sInf (Set.range (pRegObj A b p ρ))

/-- For `p > 2` and `ρ > 0`, the objective `pRegObj A b p ρ` is coercive and therefore bounded
below on `n → ℝ`. -/
theorem bddBelow_range_pRegObj {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (b : n → ℝ) {p ρ : ℝ} (hp : 2 < p) (hρ : 0 < ρ) :
    BddBelow (Set.range (pRegObj A b p ρ)) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hp1 : 0 < p - 1 := by linarith
  let cA : ℝ := ∑ i : n, ∑ j : n, |A i j|
  let cb : ℝ := euclidNorm b
  let kA : ℝ := (4 * cA) / (p * ρ)
  let kb : ℝ := cb / ρ
  have hkA : 0 ≤ kA := div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ abs_nonneg _)) (mul_nonneg hp0.le hρ.le)
  have hkb : 0 ≤ kb := div_nonneg (euclidNorm_nonneg b) hρ.le
  let B : ℝ := (p * ρ / 4) * (kA ^ (p / (p - 2)) / (p / (p - 2))) +
    ρ * (kb ^ (p / (p - 1)) / (p / (p - 1)))
  refine ⟨-B, ?_⟩
  rintro _ ⟨x, rfl⟩
  let r : ℝ := euclidNorm x
  have hr : 0 ≤ r := euclidNorm_nonneg x
  have hquad : -(cA * r ^ 2) ≤ x ⬝ᵥ A *ᵥ x := by
    have h := (abs_le.mp (abs_quad_le_sum_abs_mul_sq A x)).1
    linarith
  have hlin : -(cb * r) ≤ b ⬝ᵥ x := by
    have h := (abs_le.mp (abs_dotProduct_le_euclidNorm_mul b x)).1
    linarith
  have hconj2 : (p / 2).HolderConjugate (p / (p - 2)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by linarith, ?_⟩
    field_simp [hp0.ne', hp2.ne']
    ring
  have hconj1 : p.HolderConjugate (p / (p - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by linarith, ?_⟩
    field_simp [hp0.ne', hp1.ne']
    ring
  have hy2 : r ^ 2 * kA ≤ r ^ p / (p / 2) + kA ^ (p / (p - 2)) / (p / (p - 2)) := by
    have h := Real.young_inequality_of_nonneg (sq_nonneg r) hkA hconj2
    have hrp : (r ^ 2) ^ (p / 2) = r ^ p := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr]
      congr 1; ring
    rwa [hrp] at h
  have hy1 : r * kb ≤ r ^ p / p + kb ^ (p / (p - 1)) / (p / (p - 1)) :=
    Real.young_inequality_of_nonneg hr hkb hconj1
  have hboundA : cA * r ^ 2 ≤
      (ρ / 2) * r ^ p + (p * ρ / 4) * (kA ^ (p / (p - 2)) / (p / (p - 2))) := by
    have hmul := mul_le_mul_of_nonneg_left hy2
      (div_nonneg (mul_nonneg hp0.le hρ.le) (by norm_num : (0 : ℝ) ≤ 4))
    have h1 : (p * ρ / 4) * (r ^ 2 * kA) = cA * r ^ 2 := by
      dsimp [kA]; field_simp [hp0.ne', hρ.ne']
    have h2 : (p * ρ / 4) * (r ^ p / (p / 2) + kA ^ (p / (p - 2)) / (p / (p - 2))) =
        (ρ / 2) * r ^ p + (p * ρ / 4) * (kA ^ (p / (p - 2)) / (p / (p - 2))) := by
      rw [mul_add]
      congr 1
      field_simp [hp0.ne']
      ring
    linarith
  have hboundb : cb * r ≤ (ρ / 2) * r ^ p + ρ * (kb ^ (p / (p - 1)) / (p / (p - 1))) := by
    have hmul := mul_le_mul_of_nonneg_left hy1 hρ.le
    have h1 : ρ * (r * kb) = cb * r := by dsimp [kb]; field_simp [hρ.ne']
    have h2 : ρ * (r ^ p / p + kb ^ (p / (p - 1)) / (p / (p - 1))) ≤
        (ρ / 2) * r ^ p + ρ * (kb ^ (p / (p - 1)) / (p / (p - 1))) := by
      have hrp_nn : 0 ≤ ρ * r ^ p := mul_nonneg hρ.le (Real.rpow_nonneg hr p)
      have hdiv : ρ * (r ^ p / p) ≤ ρ * (r ^ p / 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.rpow_nonneg hr p) zero_lt_two
          (by linarith)) hρ.le
      linarith
    linarith
  dsimp [pRegObj]
  change -B ≤ x ⬝ᵥ A *ᵥ x + b ⬝ᵥ x + ρ * r ^ p
  dsimp [B]
  linarith

/-- **Positive-weight scaling reduction**: for `p > 2` and `ρ > 0`, setting `α = ρ ^ (-1 / (p - 2))`
rescales `pRegObj A b p ρ (α • y)` to `α ^ 2 * pRegObj A (α⁻¹ • b) p 1 y`. -/
theorem pRegObj_scaling {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (b : n → ℝ) {p ρ : ℝ} (hp : 2 < p) (hρ : 0 < ρ) (y : n → ℝ) :
    let α : ℝ := ρ ^ (-1 / (p - 2))
    pRegObj A b p ρ (α • y) = α ^ 2 * pRegObj A (α⁻¹ • b) p 1 y := by
  intro α
  have hp2 : 0 < p - 2 := by linarith
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hρ _
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have hα_p : ρ * α ^ p = α ^ 2 := by
    have h1 : α ^ p = ρ ^ (-p / (p - 2)) := by
      dsimp [α]
      rw [← Real.rpow_mul hρ.le]
      congr 1; ring
    have h2 : α ^ 2 = ρ ^ (-2 / (p - 2)) := by
      have h2' : α ^ (2 : ℝ) = ρ ^ (-2 / (p - 2)) := by
        dsimp [α]
        rw [← Real.rpow_mul hρ.le]
        congr 1; ring
      simpa using h2'
    calc ρ * α ^ p
        = ρ ^ (1 : ℝ) * ρ ^ (-p / (p - 2)) := by rw [h1, Real.rpow_one]
      _ = ρ ^ (1 + -p / (p - 2)) := (Real.rpow_add hρ _ _).symm
      _ = ρ ^ (-2 / (p - 2)) := by congr 1; field_simp [hp2.ne']; ring
      _ = α ^ 2 := h2.symm
  have hnorm_p : euclidNorm (α • y) ^ p = α ^ p * euclidNorm y ^ p := by
    rw [euclidNorm_smul, abs_of_pos hα_pos, Real.mul_rpow hα_pos.le (euclidNorm_nonneg y)]
  simp only [pRegObj, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    hnorm_p, one_mul]
  calc α * (α * (y ⬝ᵥ A *ᵥ y)) + α * (b ⬝ᵥ y) + ρ * (α ^ p * euclidNorm y ^ p)
      = α ^ 2 * (y ⬝ᵥ A *ᵥ y + α⁻¹ * (b ⬝ᵥ y)) + (ρ * α ^ p) * euclidNorm y ^ p := by
          field_simp [hα_ne]
    _ = α ^ 2 * (y ⬝ᵥ A *ᵥ y + α⁻¹ * (b ⬝ᵥ y) + euclidNorm y ^ p) := by
          rw [hα_p]; ring

/-- **Optimal-value scaling reduction**: for `p > 2` and `ρ > 0`,
`pRegVal A b p ρ = ρ ^ (-2 / (p - 2)) * pRegVal A (ρ ^ (1 / (p - 2)) • b) p 1`. -/
theorem pRegVal_scaling {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (b : n → ℝ) {p ρ : ℝ} (hp : 2 < p) (hρ : 0 < ρ) :
    pRegVal A b p ρ = ρ ^ (-2 / (p - 2)) * pRegVal A (ρ ^ (1 / (p - 2)) • b) p 1 := by
  let α : ℝ := ρ ^ (-1 / (p - 2))
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hρ _
  have hα_sq_pos : 0 < α ^ 2 := sq_pos_of_pos hα_pos
  have hα_inv : α⁻¹ = ρ ^ (1 / (p - 2)) := by
    dsimp [α]
    rw [← Real.rpow_neg hρ.le]
    congr 1; ring
  have hα_sq : α ^ 2 = ρ ^ (-2 / (p - 2)) := by
    have h2' : α ^ (2 : ℝ) = ρ ^ (-2 / (p - 2)) := by
      dsimp [α]
      rw [← Real.rpow_mul hρ.le]
      congr 1; ring
    simpa using h2'
  rw [← hα_sq, ← hα_inv]
  have hrange : Set.range (pRegObj A b p ρ) =
      (fun v : ℝ ↦ α ^ 2 * v) '' Set.range (pRegObj A (α⁻¹ • b) p 1) := by
    ext t
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨pRegObj A (α⁻¹ • b) p 1 (α⁻¹ • x), ⟨α⁻¹ • x, rfl⟩, ?_⟩
      have hsc := pRegObj_scaling A b hp hρ (α⁻¹ • x)
      dsimp only at hsc
      rw [smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul] at hsc
      exact hsc.symm
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨α • y, pRegObj_scaling A b hp hρ y⟩
  have hne : (Set.range (pRegObj A (α⁻¹ • b) p 1)).Nonempty :=
    ⟨pRegObj A (α⁻¹ • b) p 1 0, 0, rfl⟩
  have hbdd : BddBelow (Set.range (pRegObj A (α⁻¹ • b) p 1)) :=
    bddBelow_range_pRegObj A (α⁻¹ • b) hp zero_lt_one
  obtain ⟨B, hB⟩ := hbdd
  have hbdd_img : BddBelow ((fun v : ℝ ↦ α ^ 2 * v) '' Set.range (pRegObj A (α⁻¹ • b) p 1)) := by
    refine ⟨α ^ 2 * B, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact mul_le_mul_of_nonneg_left (hB hu) hα_sq_pos.le
  dsimp [pRegVal]
  rw [hrange]
  refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' hα_sq_pos]
    refine le_csInf hne ?_
    rintro w hw
    rw [div_le_iff₀' hα_sq_pos]
    exact csInf_le hbdd_img ⟨w, hw, rfl⟩
  · refine le_csInf (hne.image (fun v : ℝ ↦ α ^ 2 * v)) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le ⟨B, hB⟩ hw) hα_sq_pos.le

/-! ### Closed-Form Dual Function $\Phi(\lambda)$ and Concavity on $[0, \infty)$ -/

/-- Closed-form dual function
`Φ(λ) = λ ^ (p / (p - 2)) * ((2 / p) ^ (p / (p - 2)) - (2 / p) ^ (2 / (p - 2)))`
for the $p$-regularized subproblem (`\label{Phi:1}`). -/
noncomputable def pRegPhi (p lam : ℝ) : ℝ :=
  lam ^ (p / (p - 2)) * ((2 / p) ^ (p / (p - 2)) - (2 / p) ^ (2 / (p - 2)))

/-- Optimal radial variable `z^*(λ) = (2 * λ / p) ^ (2 / (p - 2))` attaining `Φ(λ)`. -/
noncomputable def pRegZStar (p lam : ℝ) : ℝ :=
  (2 * lam / p) ^ (2 / (p - 2))

private lemma pRegPhi_coeff_eq (p : ℝ) (hp : 2 < p) :
    (2 / p) ^ (p / (p - 2)) - (2 / p) ^ (2 / (p - 2)) =
      -((p - 2) / 2) * (2 / p) ^ (p / (p - 2)) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have h2p_pos : 0 < 2 / p := div_pos zero_lt_two hp0
  have h2p_ne : 2 / p ≠ 0 := h2p_pos.ne'
  have hexp : p / (p - 2) = 2 / (p - 2) + 1 := by
    field_simp [hp2.ne']; ring
  have hrpow : (2 / p) ^ (p / (p - 2)) = (2 / p) ^ (2 / (p - 2)) * (2 / p) := by
    rw [hexp, Real.rpow_add h2p_pos, Real.rpow_one]
  rw [hrpow]
  field_simp [hp0.ne']
  ring

private lemma pRegPhi_coeff_neg {p : ℝ} (hp : 2 < p) :
    (2 / p) ^ (p / (p - 2)) - (2 / p) ^ (2 / (p - 2)) < 0 := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have h2p_pos : 0 < 2 / p := div_pos zero_lt_two hp0
  have hlt : 2 / (p - 2) < p / (p - 2) := div_lt_div_of_pos_right hp hp2
  have h2p_lt_one : 2 / p < 1 := (div_lt_one hp0).mpr hp
  have hrpow_lt := Real.rpow_lt_rpow_of_exponent_gt h2p_pos h2p_lt_one hlt
  linarith

/-- Lower bound `Φ(λ) ≤ z ^ (p / 2) - λ * z` for all `p > 2`, `λ ≥ 0`, and `z ≥ 0`. -/
theorem pRegPhi_le {p lam z : ℝ} (hp : 2 < p) (hlam : 0 ≤ lam) (hz : 0 ≤ z) :
    pRegPhi p lam ≤ z ^ (p / 2) - lam * z := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have h2p_pos : 0 < 2 / p := div_pos zero_lt_two hp0
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · have hexp_pos : 0 < p / (p - 2) := div_pos hp0 hp2
    simp [pRegPhi, Real.zero_rpow hexp_pos.ne', Real.rpow_nonneg hz]
  · have hconj : (p / 2).HolderConjugate (p / (p - 2)) := by
      rw [Real.holderConjugate_iff]
      refine ⟨by linarith, ?_⟩
      field_simp [hp0.ne', hp2.ne']
      ring
    let v : ℝ := 2 * lam / p
    have hv : 0 ≤ v := div_nonneg (mul_nonneg zero_le_two hlam) hp0.le
    have hy := Real.young_inequality_of_nonneg hz hv hconj
    have hv_pow : v ^ (p / (p - 2)) = lam ^ (p / (p - 2)) * (2 / p) ^ (p / (p - 2)) := by
      have hv_eq : v = lam * (2 / p) := by dsimp [v]; ring
      rw [hv_eq, Real.mul_rpow hlam h2p_pos.le]
    have hmul_p2 : (p / 2) * (z * v) = lam * z := by
      dsimp [v]; field_simp [hp0.ne']
    have hmul_rhs : (p / 2) * (z ^ (p / 2) / (p / 2) + v ^ (p / (p - 2)) / (p / (p - 2))) =
        z ^ (p / 2) + ((p - 2) / 2) * (lam ^ (p / (p - 2)) * (2 / p) ^ (p / (p - 2))) := by
      rw [hv_pow]
      field_simp [hp0.ne', hp2.ne']
    have hle := mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ p / 2)
    rw [hmul_p2, hmul_rhs] at hle
    dsimp [pRegPhi]
    rw [pRegPhi_coeff_eq p hp]
    linarith

/-- Attainment of `Φ(λ)` at `z^*(λ) = (2 * λ / p) ^ (2 / (p - 2))` for `p > 2` and `λ ≥ 0`. -/
theorem pRegPhi_attained {p lam : ℝ} (hp : 2 < p) (hlam : 0 ≤ lam) :
    pRegZStar p lam ^ (p / 2) - lam * pRegZStar p lam = pRegPhi p lam := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have h2p_pos : 0 < 2 / p := div_pos zero_lt_two hp0
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · have hexp1 : 0 < 2 / (p - 2) := div_pos zero_lt_two hp2
    have hexp2 : 0 < p / (p - 2) := div_pos hp0 hp2
    have hexp3 : 0 < p / 2 := by linarith
    simp [pRegZStar, pRegPhi, Real.zero_rpow hexp1.ne', Real.zero_rpow hexp2.ne',
      Real.zero_rpow hexp3.ne']
  · have hv_eq : 2 * lam / p = lam * (2 / p) := by ring
    have hz_eq : pRegZStar p lam = lam ^ (2 / (p - 2)) * (2 / p) ^ (2 / (p - 2)) := by
      dsimp [pRegZStar]
      rw [hv_eq, Real.mul_rpow hlam h2p_pos.le]
    have hz_p2 : pRegZStar p lam ^ (p / 2) =
        lam ^ (p / (p - 2)) * (2 / p) ^ (p / (p - 2)) := by
      dsimp [pRegZStar]
      have hexp_mul : 2 / (p - 2) * (p / 2) = p / (p - 2) := by
        field_simp [hp2.ne']
      rw [← Real.rpow_mul (div_nonneg (mul_nonneg zero_le_two hlam) hp0.le), hexp_mul, hv_eq,
        Real.mul_rpow hlam h2p_pos.le]
    have hlam_z : lam * pRegZStar p lam =
        lam ^ (p / (p - 2)) * (2 / p) ^ (2 / (p - 2)) := by
      rw [hz_eq]
      have hexp : p / (p - 2) = 1 + 2 / (p - 2) := by
        field_simp [hp2.ne']; ring
      have hlam_pow : lam ^ (p / (p - 2)) = lam * lam ^ (2 / (p - 2)) := by
        rw [hexp, Real.rpow_add hlam_pos, Real.rpow_one]
      rw [hlam_pow]; ring
    rw [hz_p2, hlam_z]
    dsimp [pRegPhi]
    ring

/-- Variational identity `Φ(λ) = sInf { z ^ (p / 2) - λ * z | z ≥ 0 }` (`\label{Phi:1}`). -/
theorem pRegPhi_eq_sInf {p lam : ℝ} (hp : 2 < p) (hlam : 0 ≤ lam) :
    pRegPhi p lam = sInf ((fun z : ℝ ↦ z ^ (p / 2) - lam * z) '' Set.Ici 0) := by
  have hz_mem : pRegZStar p lam ∈ Set.Ici (0 : ℝ) :=
    Real.rpow_nonneg (div_nonneg (mul_nonneg zero_le_two hlam) (by linarith)) _
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, ⟨pRegZStar p lam, hz_mem, rfl⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact pRegPhi_le hp hlam hz
  · rw [← pRegPhi_attained hp hlam]
    refine csInf_le ⟨pRegPhi p lam, ?_⟩ ⟨pRegZStar p lam, hz_mem, rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    exact pRegPhi_le hp hlam hz

/-- Concavity of `Φ(λ)` on `[0, ∞)` for `p > 2` (lines 423–424). -/
theorem pRegPhi_concaveOn {p : ℝ} (hp : 2 < p) :
    ConcaveOn ℝ (Set.Ici 0) (pRegPhi p) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hexp_ge_one : 1 ≤ p / (p - 2) := (one_le_div hp2).mpr (by linarith)
  have hconv : ConvexOn ℝ (Set.Ici 0) (fun lam : ℝ ↦ lam ^ (p / (p - 2))) :=
    convexOn_rpow hexp_ge_one
  let c : ℝ := -((2 / p) ^ (p / (p - 2)) - (2 / p) ^ (2 / (p - 2)))
  have hc : 0 ≤ c := by dsimp [c]; linarith [pRegPhi_coeff_neg hp]
  have hconv_neg : ConvexOn ℝ (Set.Ici 0) (fun lam : ℝ ↦ -pRegPhi p lam) := by
    have heq : (fun lam : ℝ ↦ -pRegPhi p lam) = fun lam : ℝ ↦ c * (lam ^ (p / (p - 2))) := by
      ext lam; dsimp [pRegPhi, c]; ring
    rw [heq]
    exact hconv.smul hc
  simpa [ConcaveOn, neg_neg] using hconv_neg.neg

/-! ### Epigraph Lifting, U-Lemma Duality, Block LMI, and Hidden Convexity -/

/-- **Epigraph lifting (`\label{prs:0}`)**: for `p > 2`, `pRegObj A b p 1 x < t` is solvable if
and only if `x ⬝ᵥ A *ᵥ x + b ⬝ᵥ x + z ^ (p / 2) < t` with `x ⬝ᵥ x ≤ z` and `0 ≤ z` is solvable. -/
theorem pReg_epigraph_iff {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (b : n → ℝ) {p : ℝ} (hp : 2 < p) (t : ℝ) :
    (∃ x : n → ℝ, pRegObj A b p 1 x < t) ↔
      ∃ (x : n → ℝ) (z : ℝ), 0 ≤ z ∧
        x ⬝ᵥ A *ᵥ x + b ⬝ᵥ x + z ^ (p / 2) < t ∧ x ⬝ᵥ x - z ≤ 0 := by
  have hp2_pos : 0 < p / 2 := by linarith
  constructor
  · rintro ⟨x, hx⟩
    have hx_nn : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_self_star_nonneg x
    refine ⟨x, x ⬝ᵥ x, hx_nn, ?_, (sub_self (x ⬝ᵥ x)).le⟩
    have hrpow : (x ⬝ᵥ x) ^ (p / 2) = euclidNorm x ^ p := by
      dsimp [euclidNorm]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_nn]
      congr 1; ring
    dsimp [pRegObj] at hx
    linarith
  · rintro ⟨x, z, hz, hlt, hle⟩
    refine ⟨x, ?_⟩
    have hx_nn : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_self_star_nonneg x
    have hrpow : euclidNorm x ^ p = (x ⬝ᵥ x) ^ (p / 2) := by
      dsimp [euclidNorm]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_nn]
      congr 1; ring
    have hmono : (x ⬝ᵥ x) ^ (p / 2) ≤ z ^ (p / 2) :=
      Real.rpow_le_rpow hx_nn (sub_nonpos.mp hle) hp2_pos.le
    dsimp [pRegObj]
    linarith

/-- **U-lemma dual reformulation (`\label{prs:1}`)**: for `p > 2`, `t` is a lower bound on
`pRegObj A b p 1` if and only if there exists `λ ≥ 0` such that
`0 ≤ x ⬝ᵥ (A + λ • 1) *ᵥ x + b ⬝ᵥ x - t + Φ(λ)` for every `x : n → ℝ`. -/
theorem pReg_uLemma_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (b : n → ℝ) {p : ℝ} (hp : 2 < p) (t : ℝ) :
    (∀ x : n → ℝ, t ≤ pRegObj A b p 1 x) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧
        ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (A + lam • 1) *ᵥ x + b ⬝ᵥ x - t + pRegPhi p lam := by
  have hp2_ge_one : 1 ≤ p / 2 := by linarith
  have hno_lt : (∀ x : n → ℝ, t ≤ pRegObj A b p 1 x) ↔
      ¬ ∃ (x : n → ℝ) (z : ℝ), z ∈ Set.Ici (0 : ℝ) ∧
        quadFun A b (-t) x + z ^ (p / 2) < 0 ∧
        quadFun (1 : Matrix n n ℝ) 0 0 x + (-z) ≤ 0 := by
    have h1 : (∀ x : n → ℝ, t ≤ pRegObj A b p 1 x) ↔ ¬ ∃ x : n → ℝ, pRegObj A b p 1 x < t := by
      push Not; rfl
    rw [h1, pReg_epigraph_iff A b hp t]
    simp only [Set.mem_Ici, quadFun_apply, Matrix.one_mulVec, zero_dotProduct, add_zero]
    constructor
    · rintro h ⟨x, z, hz, h1, h2⟩
      exact h ⟨x, z, hz, by linarith, by linarith⟩
    · rintro h ⟨x, z, hz, h1, h2⟩
      exact h ⟨x, z, hz, by linarith, by linarith⟩
  rw [hno_lt]
  have hSlater : ∃ (x₀ : n → ℝ) (z₀ : ℝ),
      z₀ ∈ intrinsicInterior ℝ (Set.Ici (0 : ℝ)) ∧
      quadFun (1 : Matrix n n ℝ) 0 0 x₀ + (-z₀) < 0 :=
    ⟨0, 1, mem_intrinsicInterior_Ici_zero zero_lt_one, by simp [quadFun_apply]⟩
  have hneg_id : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun z : ℝ ↦ -z) := by
    convert ((-1 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).convexOn (convex_Ici 0) using 1
    ext z; simp
  rw [u_lemma_one A (1 : Matrix n n ℝ) b 0 (-t) 0 (convex_Ici 0)
    (convexOn_rpow hp2_ge_one) hneg_id hSlater]
  refine exists_congr fun lam ↦ and_congr_right fun hlam ↦ ?_
  constructor
  · intro hall x
    have h1 := hall x (pRegZStar p lam)
      (Real.rpow_nonneg (div_nonneg (mul_nonneg zero_le_two hlam) (by linarith)) _)
    simp only [quadFun_apply, Matrix.one_mulVec, zero_dotProduct, add_zero] at h1
    have hatt := pRegPhi_attained hp hlam
    have hquad : x ⬝ᵥ (A + lam • 1) *ᵥ x = x ⬝ᵥ A *ᵥ x + lam * (x ⬝ᵥ x) := by
      simp [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith
  · intro hall x z hz
    simp only [Set.mem_Ici] at hz
    simp only [quadFun_apply, Matrix.one_mulVec, zero_dotProduct, add_zero]
    have hquad : x ⬝ᵥ (A + lam • 1) *ᵥ x = x ⬝ᵥ A *ᵥ x + lam * (x ⬝ᵥ x) := by
      simp [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hphi := pRegPhi_le hp hlam hz
    have hx := hall x
    linarith

/-- **Homogenized block LMI reformulation (`\label{prs:2}`)**: for symmetric `A` and `p > 2`,
`t` is a lower bound on `pRegObj A b p 1` if and only if there exists `λ ≥ 0` such that
`Matrix.homogQuadMatrix (A + λ • 1) ((1 / 2 : ℝ) • b) (-t + Φ(λ))` is positive semidefinite. -/
theorem pReg_blockLMI_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (b : n → ℝ) {p : ℝ} (hp : 2 < p) (t : ℝ) :
    (∀ x : n → ℝ, t ≤ pRegObj A b p 1 x) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧
        (Matrix.homogQuadMatrix
          (A + lam • 1) ((1 / 2 : ℝ) • b) (-t + pRegPhi p lam)).PosSemidef := by
  rw [pReg_uLemma_iff A b hp t]
  refine exists_congr fun lam ↦ and_congr_right fun _ ↦ ?_
  have hsymm : (A + lam • (1 : Matrix n n ℝ)).IsSymm := hA.add (Matrix.isSymm_one.smul lam)
  convert homogQuadMatrix_posSemidef_iff hsymm ((1 / 2 : ℝ) • b) (-t + pRegPhi p lam) using 2 with x
  have hlin : 2 * (((1 / 2 : ℝ) • b) ⬝ᵥ x) = b ⬝ᵥ x := by
    rw [smul_dotProduct, smul_eq_mul]; ring
  constructor <;> intro h <;> linarith

/-- **Schur complement in the easy case (`\label{prs:hc}`, branch 1)**: when `A` is symmetric,
`λ_{\min}(A) < 0`, and `b ∉ Set.range (A - hA.minEigenvalue • 1).mulVec`, `t` is a lower bound
on `pRegObj A b p 1` if and only if there exists `λ > -λ_{\min}(A)` with
`t ≤ Φ(λ) - (1 / 4) * (b ⬝ᵥ (A + λ • 1)⁻¹ *ᵥ b)`. -/
theorem pReg_schur_easy_iff {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (hAmin : hA.minEigenvalue < 0)
    {b : n → ℝ} (hb : b ∉ Set.range (A - hA.minEigenvalue • 1).mulVec)
    {p : ℝ} (hp : 2 < p) (t : ℝ) :
    (∀ x : n → ℝ, t ≤ pRegObj A b p 1 x) ↔
      ∃ lam : ℝ, -hA.minEigenvalue < lam ∧
        t ≤ pRegPhi p lam - (1 / 4 : ℝ) * (b ⬝ᵥ (A + lam • 1)⁻¹ *ᵥ b) := by
  rw [pReg_blockLMI_iff hA b hp t]
  constructor
  · rintro ⟨lam, hlam0, hpsd⟩
    obtain ⟨hpsd_shift, hrange, hschur⟩ :=
      (homogQuadMatrix_posSemidef_iff_schur (A + lam • 1) ((1 / 2 : ℝ) • b)
        (-t + pRegPhi p lam)).mp hpsd
    have hge : -hA.minEigenvalue ≤ lam := (posSemidef_add_smul_one_iff hA lam).mp hpsd_shift
    have hne : lam ≠ -hA.minEigenvalue := by
      rintro rfl
      apply hb
      obtain ⟨v, hv⟩ := hrange
      refine ⟨(2 : ℝ) • v, ?_⟩
      have hsub : A - hA.minEigenvalue • (1 : Matrix n n ℝ) = A + (-hA.minEigenvalue) • 1 := by
        rw [sub_eq_add_neg, neg_smul]
      rw [hsub, Matrix.mulVec_smul, hv, smul_smul]
      norm_num
    have hgt : -hA.minEigenvalue < lam := lt_of_le_of_ne hge (Ne.symm hne)
    have hpd : (A + lam • (1 : Matrix n n ℝ)).PosDef :=
      (posDef_add_smul_one_iff hA lam).mpr (by linarith)
    have hschur_inv :=
      (homogQuadMatrix_posSemidef_iff_of_posDef hpd ((1 / 2 : ℝ) • b) (-t + pRegPhi p lam)).mp hpsd
    have hquad_b : ((1 / 2 : ℝ) • b) ⬝ᵥ (A + lam • 1)⁻¹ *ᵥ ((1 / 2 : ℝ) • b) =
        (1 / 4 : ℝ) * (b ⬝ᵥ (A + lam • 1)⁻¹ *ᵥ b) := by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
    rw [hquad_b] at hschur_inv
    exact ⟨lam, hgt, by linarith⟩
  · rintro ⟨lam, hgt, ht⟩
    have hlam0 : 0 ≤ lam := by linarith
    have hpd : (A + lam • (1 : Matrix n n ℝ)).PosDef :=
      (posDef_add_smul_one_iff hA lam).mpr (by linarith)
    have hquad_b : ((1 / 2 : ℝ) • b) ⬝ᵥ (A + lam • 1)⁻¹ *ᵥ ((1 / 2 : ℝ) • b) =
        (1 / 4 : ℝ) * (b ⬝ᵥ (A + lam • 1)⁻¹ *ᵥ b) := by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
    refine ⟨lam, hlam0,
      (homogQuadMatrix_posSemidef_iff_of_posDef hpd ((1 / 2 : ℝ) • b) (-t + pRegPhi p lam)).mpr ?_⟩
    rw [hquad_b]
    linarith

/-- **Schur complement in the hard case (`\label{prs:hc}`, branch 2)**: when `A` is symmetric,
`λ_{\min}(A) < 0`, and `b ∈ Set.range (A - hA.minEigenvalue • 1).mulVec`, `t` is a lower bound
on `pRegObj A b p 1` if and only if there exists `λ ≥ -λ_{\min}(A)` with
`t ≤ Φ(λ) - (1 / 4) * (b ⬝ᵥ (A + λ • 1).pinv *ᵥ b)`. -/
theorem pReg_schur_hard_iff {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (hAmin : hA.minEigenvalue < 0)
    {b : n → ℝ} (hb : b ∈ Set.range (A - hA.minEigenvalue • 1).mulVec)
    {p : ℝ} (hp : 2 < p) (t : ℝ) :
    (∀ x : n → ℝ, t ≤ pRegObj A b p 1 x) ↔
      ∃ lam : ℝ, -hA.minEigenvalue ≤ lam ∧
        t ≤ pRegPhi p lam - (1 / 4 : ℝ) * (b ⬝ᵥ (A + lam • 1).pinv *ᵥ b) := by
  rw [pReg_blockLMI_iff hA b hp t]
  have hquad_b : ∀ lam : ℝ,
      ((1 / 2 : ℝ) • b) ⬝ᵥ (A + lam • 1).pinv *ᵥ ((1 / 2 : ℝ) • b) =
        (1 / 4 : ℝ) * (b ⬝ᵥ (A + lam • 1).pinv *ᵥ b) := fun lam ↦ by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  constructor
  · rintro ⟨lam, _, hpsd⟩
    obtain ⟨hpsd_shift, _, hschur⟩ :=
      (homogQuadMatrix_posSemidef_iff_schur (A + lam • 1) ((1 / 2 : ℝ) • b)
        (-t + pRegPhi p lam)).mp hpsd
    rw [hquad_b] at hschur
    exact ⟨lam, (posSemidef_add_smul_one_iff hA lam).mp hpsd_shift, by linarith⟩
  · rintro ⟨lam, hge, ht⟩
    have hlam0 : 0 ≤ lam := by linarith
    have hpsd_shift : (A + lam • (1 : Matrix n n ℝ)).PosSemidef :=
      (posSemidef_add_smul_one_iff hA lam).mpr hge
    have hrange : (1 / 2 : ℝ) • b ∈ Set.range (A + lam • (1 : Matrix n n ℝ)).mulVec := by
      obtain ⟨v, hv⟩ := mem_range_add_smul_one_of_mem_range_sub_minEigenvalue hA hb hge
      exact ⟨(1 / 2 : ℝ) • v, by rw [Matrix.mulVec_smul, hv]⟩
    refine ⟨lam, hlam0,
      (homogQuadMatrix_posSemidef_iff_schur (A + lam • 1) ((1 / 2 : ℝ) • b)
        (-t + pRegPhi p lam)).mpr ⟨hpsd_shift, hrange, ?_⟩⟩
    rw [hquad_b]
    linarith

/-! ### Concavity of the Univariate Dual Objective (`\label{prs:hc}`) -/

private lemma convexOn_Ioi_inv_add (a : ℝ) :
    ConvexOn ℝ (Set.Ioi (-a)) (fun x : ℝ ↦ 1 / (a + x)) := by
  refine ⟨convex_Ioi (-a), fun x hx y hy s t hs ht hst ↦ ?_⟩
  simp only [Set.mem_Ioi] at hx hy
  have hu : 0 < a + x := by linarith
  have hv : 0 < a + y := by linarith
  have h1 : (s + t) * a = a := by rw [hst, one_mul]
  have hxy : a + (s * x + t * y) = s * (a + x) + t * (a + y) := by linarith
  have hw : 0 < s * (a + x) + t * (a + y) := by
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp only [zero_add] at hst
      rw [hst, one_mul]
      linarith
    · have h1' : 0 < s * (a + x) := mul_pos hs_pos hu
      have h2' : 0 ≤ t * (a + y) := mul_nonneg ht hv.le
      linarith
  simp only [smul_eq_mul, hxy]
  have hdiff : s * (1 / (a + x)) + t * (1 / (a + y)) - 1 / (s * (a + x) + t * (a + y)) =
      (s * t * ((a + x) - (a + y)) ^ 2) / ((a + x) * (a + y) * (s * (a + x) + t * (a + y))) := by
    have hs_eq : s = 1 - t := by linarith
    field_simp [hu.ne', hv.ne', hw.ne']
    rw [hs_eq]
    ring
  have hnonneg : 0 ≤ (s * t * ((a + x) - (a + y)) ^ 2) /
      ((a + x) * (a + y) * (s * (a + x) + t * (a + y))) :=
    div_nonneg (mul_nonneg (mul_nonneg hs ht) (sq_nonneg _))
      (mul_nonneg (mul_nonneg hu.le hv.le) hw.le)
  linarith

private lemma convexOn_finset_sum {ι : Type*} (s : Finset ι) {D : Set ℝ} (hD : Convex ℝ D)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ D (f i)) :
    ConvexOn ℝ D (fun x : ℝ ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using convexOn_const (0 : ℝ) hD
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    convert h1.add h2 using 1
    ext x
    simp [Finset.sum_insert ha]

/-- Univariate dual objective `Φ(λ) - (1 / 4) * (b ⬝ᵥ (A + λ • 1)⁻¹ *ᵥ b)` in the easy case. -/
noncomputable def pRegDualEasy {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (b : n → ℝ) (p lam : ℝ) : ℝ :=
  pRegPhi p lam - (1 / 4 : ℝ) * (b ⬝ᵥ (A + lam • 1)⁻¹ *ᵥ b)

/-- Univariate dual objective `Φ(λ) - (1 / 4) * (b ⬝ᵥ (A + λ • 1).pinv *ᵥ b)` in the hard case. -/
noncomputable def pRegDualHard {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (b : n → ℝ) (p lam : ℝ) : ℝ :=
  pRegPhi p lam - (1 / 4 : ℝ) * (b ⬝ᵥ (A + lam • 1).pinv *ᵥ b)

/-- Concavity of `pRegDualEasy A b p` on `Set.Ioi (-hA.minEigenvalue)` when
`hA.minEigenvalue < 0`. -/
theorem pRegDualEasy_concaveOn {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (hAmin : hA.minEigenvalue < 0)
    (b : n → ℝ) {p : ℝ} (hp : 2 < p) :
    ConcaveOn ℝ (Set.Ioi (-hA.minEigenvalue)) (pRegDualEasy A b p) := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  have hsub : Set.Ioi (-hA.minEigenvalue) ⊆ Set.Ici (0 : ℝ) := fun lam hlam ↦ by
    simp only [Set.mem_Ioi] at hlam
    simp only [Set.mem_Ici]
    linarith
  have hphi_conc : ConcaveOn ℝ (Set.Ioi (-hA.minEigenvalue)) (pRegPhi p) :=
    (pRegPhi_concaveOn hp).subset hsub (convex_Ioi _)
  have hquad_conv : ConvexOn ℝ (Set.Ioi (-hA.minEigenvalue))
      (fun lam : ℝ ↦ (1 / 4 : ℝ) * (b ⬝ᵥ (A + lam • 1)⁻¹ *ᵥ b)) := by
    have hsum_conv : ConvexOn ℝ (Set.Ioi (-hA.minEigenvalue))
        (fun lam : ℝ ↦ ∑ i : n,
          (hH.eigenvectorBasis.repr (WithLp.toLp 2 b) i) ^ 2 * (1 / (hH.eigenvalues i + lam))) := by
      refine convexOn_finset_sum Finset.univ (convex_Ioi _) fun i _ ↦ ?_
      have hsub_i : Set.Ioi (-hA.minEigenvalue) ⊆ Set.Ioi (-hH.eigenvalues i) :=
        fun lam hlam ↦ by
          simp only [Set.mem_Ioi] at hlam ⊢
          linarith [minEigenvalue_le_eigenvalues hA i]
      exact ((convexOn_Ioi_inv_add (hH.eigenvalues i)).subset hsub_i (convex_Ioi _)).smul
        (sq_nonneg _)
    have heq : Set.EqOn
        (fun lam : ℝ ↦ (1 / 4 : ℝ) * (b ⬝ᵥ (A + lam • 1)⁻¹ *ᵥ b))
        (fun lam : ℝ ↦ (1 / 4 : ℝ) * ∑ i : n,
          (hH.eigenvectorBasis.repr (WithLp.toLp 2 b) i) ^ 2 * (1 / (hH.eigenvalues i + lam)))
        (Set.Ioi (-hA.minEigenvalue)) := fun lam hlam ↦ by
      simp only [Set.mem_Ioi] at hlam
      dsimp only
      rw [dotProduct_add_smul_one_inv_mulVec hA hlam b]
      simp only [div_eq_mul_inv, one_mul]
    exact (hsum_conv.smul (by norm_num : (0 : ℝ) ≤ 1 / 4)).congr heq.symm
  convert hphi_conc.add hquad_conv.neg using 1
  ext lam
  dsimp [pRegDualEasy]
  ring

/-- Concavity of `pRegDualHard A b p` on `Set.Ici (-hA.minEigenvalue)` when `hA.minEigenvalue < 0`
and `b ∈ Set.range (A - hA.minEigenvalue • 1).mulVec`. -/
theorem pRegDualHard_concaveOn {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (hAmin : hA.minEigenvalue < 0)
    {b : n → ℝ} (hb : b ∈ Set.range (A - hA.minEigenvalue • 1).mulVec)
    {p : ℝ} (hp : 2 < p) :
    ConcaveOn ℝ (Set.Ici (-hA.minEigenvalue)) (pRegDualHard A b p) := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  have hsub : Set.Ici (-hA.minEigenvalue) ⊆ Set.Ici (0 : ℝ) := fun lam hlam ↦ by
    simp only [Set.mem_Ici] at hlam ⊢
    linarith
  have hphi_conc : ConcaveOn ℝ (Set.Ici (-hA.minEigenvalue)) (pRegPhi p) :=
    (pRegPhi_concaveOn hp).subset hsub (convex_Ici _)
  have hquad_conv : ConvexOn ℝ (Set.Ici (-hA.minEigenvalue))
      (fun lam : ℝ ↦ (1 / 4 : ℝ) * (b ⬝ᵥ (A + lam • 1).pinv *ᵥ b)) := by
    have hsum_conv : ConvexOn ℝ (Set.Ici (-hA.minEigenvalue))
        (fun lam : ℝ ↦ ∑ i : n,
          if hH.eigenvalues i = hA.minEigenvalue then 0
          else (hH.eigenvectorBasis.repr (WithLp.toLp 2 b) i) ^ 2 *
            (1 / (hH.eigenvalues i + lam))) := by
      refine convexOn_finset_sum Finset.univ (convex_Ici _) fun i _ ↦ ?_
      by_cases heig : hH.eigenvalues i = hA.minEigenvalue
      · simp only [heig, ↓reduceIte]
        exact convexOn_const 0 (convex_Ici _)
      · simp only [heig, ↓reduceIte]
        have hlt : hA.minEigenvalue < hH.eigenvalues i :=
          lt_of_le_of_ne (minEigenvalue_le_eigenvalues hA i) (Ne.symm heig)
        have hsub_i : Set.Ici (-hA.minEigenvalue) ⊆ Set.Ioi (-hH.eigenvalues i) :=
          fun lam hlam ↦ by
            simp only [Set.mem_Ici] at hlam
            simp only [Set.mem_Ioi]
            linarith
        exact ((convexOn_Ioi_inv_add (hH.eigenvalues i)).subset hsub_i (convex_Ici _)).smul
          (sq_nonneg _)
    have heq : Set.EqOn
        (fun lam : ℝ ↦ (1 / 4 : ℝ) * (b ⬝ᵥ (A + lam • 1).pinv *ᵥ b))
        (fun lam : ℝ ↦ (1 / 4 : ℝ) * ∑ i : n,
          if hH.eigenvalues i = hA.minEigenvalue then 0
          else (hH.eigenvectorBasis.repr (WithLp.toLp 2 b) i) ^ 2 *
            (1 / (hH.eigenvalues i + lam)))
        (Set.Ici (-hA.minEigenvalue)) := fun lam hlam ↦ by
      simp only [Set.mem_Ici] at hlam
      dsimp only
      rw [dotProduct_add_smul_one_pinv_mulVec_of_mem_range hA hb hlam]
      simp only [div_eq_mul_inv, one_mul]
    exact (hsum_conv.smul (by norm_num : (0 : ℝ) ≤ 1 / 4)).congr heq.symm
  convert hphi_conc.add hquad_conv.neg using 1
  ext lam
  dsimp [pRegDualHard]
  ring

/-- **Hidden-convexity reformulation in the easy case (`\label{prs:hc}`, branch 1)**:
when `A` is symmetric, `λ_{\min}(A) < 0`, and `b ∉ Set.range (A - hA.minEigenvalue • 1).mulVec`,
`pRegVal A b p 1 = sSup (pRegDualEasy A b p '' Set.Ioi (-hA.minEigenvalue))`. -/
theorem pReg_hidden_convexity_easy {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (hAmin : hA.minEigenvalue < 0)
    {b : n → ℝ} (hb : b ∉ Set.range (A - hA.minEigenvalue • 1).mulVec)
    {p : ℝ} (hp : 2 < p) :
    pRegVal A b p 1 = sSup (pRegDualEasy A b p '' Set.Ioi (-hA.minEigenvalue)) := by
  have hne_primal : (Set.range (pRegObj A b p 1)).Nonempty :=
    ⟨pRegObj A b p 1 0, 0, rfl⟩
  have hbdd_primal : BddBelow (Set.range (pRegObj A b p 1)) :=
    bddBelow_range_pRegObj A b hp zero_lt_one
  have hne_dual : (pRegDualEasy A b p '' Set.Ioi (-hA.minEigenvalue)).Nonempty :=
    ⟨pRegDualEasy A b p (-hA.minEigenvalue + 1),
      ⟨-hA.minEigenvalue + 1, by simp only [Set.mem_Ioi]; linarith, rfl⟩⟩
  have hbdd_dual : BddAbove (pRegDualEasy A b p '' Set.Ioi (-hA.minEigenvalue)) := by
    refine ⟨pRegObj A b p 1 0, ?_⟩
    rintro _ ⟨lam, hlam, rfl⟩
    simp only [Set.mem_Ioi] at hlam
    exact ((pReg_schur_easy_iff hA hAmin hb hp (pRegDualEasy A b p lam)).mpr
      ⟨lam, hlam, le_rfl⟩) 0
  refine le_antisymm ?_ ?_
  · obtain ⟨lam, hlam, hle⟩ := (pReg_schur_easy_iff hA hAmin hb hp (pRegVal A b p 1)).mp
      fun x ↦ csInf_le hbdd_primal ⟨x, rfl⟩
    exact hle.trans (le_csSup hbdd_dual ⟨lam, hlam, rfl⟩)
  · refine csSup_le hne_dual ?_
    rintro _ ⟨lam, hlam, rfl⟩
    simp only [Set.mem_Ioi] at hlam
    refine le_csInf hne_primal ?_
    rintro _ ⟨x, rfl⟩
    exact ((pReg_schur_easy_iff hA hAmin hb hp (pRegDualEasy A b p lam)).mpr
      ⟨lam, hlam, le_rfl⟩) x

/-- **Hidden-convexity reformulation in the hard case (`\label{prs:hc}`, branch 2)**:
when `A` is symmetric, `λ_{\min}(A) < 0`, and `b ∈ Set.range (A - hA.minEigenvalue • 1).mulVec`,
`pRegVal A b p 1 = sSup (pRegDualHard A b p '' Set.Ici (-hA.minEigenvalue))`. -/
theorem pReg_hidden_convexity_hard {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (hAmin : hA.minEigenvalue < 0)
    {b : n → ℝ} (hb : b ∈ Set.range (A - hA.minEigenvalue • 1).mulVec)
    {p : ℝ} (hp : 2 < p) :
    pRegVal A b p 1 = sSup (pRegDualHard A b p '' Set.Ici (-hA.minEigenvalue)) := by
  have hne_primal : (Set.range (pRegObj A b p 1)).Nonempty :=
    ⟨pRegObj A b p 1 0, 0, rfl⟩
  have hbdd_primal : BddBelow (Set.range (pRegObj A b p 1)) :=
    bddBelow_range_pRegObj A b hp zero_lt_one
  have hne_dual : (pRegDualHard A b p '' Set.Ici (-hA.minEigenvalue)).Nonempty :=
    ⟨pRegDualHard A b p (-hA.minEigenvalue),
      ⟨-hA.minEigenvalue, le_rfl, rfl⟩⟩
  have hbdd_dual : BddAbove (pRegDualHard A b p '' Set.Ici (-hA.minEigenvalue)) := by
    refine ⟨pRegObj A b p 1 0, ?_⟩
    rintro _ ⟨lam, hlam, rfl⟩
    simp only [Set.mem_Ici] at hlam
    exact ((pReg_schur_hard_iff hA hAmin hb hp (pRegDualHard A b p lam)).mpr
      ⟨lam, hlam, le_rfl⟩) 0
  refine le_antisymm ?_ ?_
  · obtain ⟨lam, hlam, hle⟩ := (pReg_schur_hard_iff hA hAmin hb hp (pRegVal A b p 1)).mp
      fun x ↦ csInf_le hbdd_primal ⟨x, rfl⟩
    exact hle.trans (le_csSup hbdd_dual ⟨lam, hlam, rfl⟩)
  · refine csSup_le hne_dual ?_
    rintro _ ⟨lam, hlam, rfl⟩
    simp only [Set.mem_Ici] at hlam
    refine le_csInf hne_primal ?_
    rintro _ ⟨x, rfl⟩
    exact ((pReg_schur_hard_iff hA hAmin hb hp (pRegDualHard A b p lam)).mpr
      ⟨lam, hlam, le_rfl⟩) x

/-- **Combined hidden-convexity theorem (`\label{prs:hc}`)**: unified piecewise univariate
concave reformulation of ($p$-RS) for `p > 2` and symmetric `A` with `λ_{\min}(A) < 0`. -/
theorem pReg_hidden_convexity {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (hAmin : hA.minEigenvalue < 0)
    (b : n → ℝ) {p : ℝ} (hp : 2 < p) :
    (b ∈ Set.range (A - hA.minEigenvalue • 1).mulVec →
      pRegVal A b p 1 = sSup (pRegDualHard A b p '' Set.Ici (-hA.minEigenvalue))) ∧
    (b ∉ Set.range (A - hA.minEigenvalue • 1).mulVec →
      pRegVal A b p 1 = sSup (pRegDualEasy A b p '' Set.Ioi (-hA.minEigenvalue))) :=
  ⟨fun hb ↦ pReg_hidden_convexity_hard hA hAmin hb hp,
   fun hb ↦ pReg_hidden_convexity_easy hA hAmin hb hp⟩

/-! ### Global Minimizer Recovery (`x^*` from `λ^*` and `z^*`) -/

private lemma hasDerivAt_pRegPhi {p lam : ℝ} (hp : 2 < p) (hlam : 0 < lam) :
    HasDerivAt (pRegPhi p) (-pRegZStar p lam) lam := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have h2p_pos : 0 < 2 / p := div_pos zero_lt_two hp0
  have hbase : HasDerivAt (fun t : ℝ ↦ t ^ (p / (p - 2)))
      ((p / (p - 2)) * lam ^ (p / (p - 2) - 1)) lam :=
    Real.hasDerivAt_rpow_const (Or.inl hlam.ne')
  let c : ℝ := (2 / p) ^ (p / (p - 2)) - (2 / p) ^ (2 / (p - 2))
  have hmul : HasDerivAt (pRegPhi p) (((p / (p - 2)) * lam ^ (p / (p - 2) - 1)) * c) lam := by
    convert hbase.mul_const c using 1
    ext y
    rfl
  have hval : ((p / (p - 2)) * lam ^ (p / (p - 2) - 1)) * c = -pRegZStar p lam := by
    dsimp [c, pRegZStar]
    rw [pRegPhi_coeff_eq p hp]
    have hexp1 : p / (p - 2) - 1 = 2 / (p - 2) := by
      field_simp [hp2.ne']; ring
    have hexp2 : p / (p - 2) = 1 + 2 / (p - 2) := by
      field_simp [hp2.ne']; ring
    have hrpow2 : (2 / p) ^ (p / (p - 2)) = (2 / p) * (2 / p) ^ (2 / (p - 2)) := by
      rw [hexp2, Real.rpow_add h2p_pos, Real.rpow_one]
    have hv_eq : 2 * lam / p = lam * (2 / p) := by ring
    rw [hexp1, hrpow2, hv_eq, Real.mul_rpow hlam.le h2p_pos.le]
    field_simp [hp0.ne', hp2.ne']
  rwa [hval] at hmul

private lemma hasDerivAt_pRegDualEasy {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (hAmin : hA.minEigenvalue < 0)
    (b : n → ℝ) {p lam : ℝ} (hp : 2 < p) (hlam : -hA.minEigenvalue < lam) :
    HasDerivAt (pRegDualEasy A b p)
      (-pRegZStar p lam +
        (1 / 4 : ℝ) * (((A + lam • 1)⁻¹ *ᵥ b) ⬝ᵥ ((A + lam • 1)⁻¹ *ᵥ b))) lam := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  have hlam0 : 0 < lam := by linarith
  have hphi := hasDerivAt_pRegPhi hp hlam0
  let g : ℝ → ℝ := fun t ↦ ∑ i : n,
    (hH.eigenvectorBasis.repr (WithLp.toLp 2 b) i) ^ 2 / (hH.eigenvalues i + t)
  have hg_deriv : HasDerivAt g
      (∑ i : n, -((hH.eigenvectorBasis.repr (WithLp.toLp 2 b) i) ^ 2 /
        (hH.eigenvalues i + lam) ^ 2)) lam := by
    dsimp only [g]
    convert HasDerivAt.sum (𝕜 := ℝ) (F := ℝ)
      (A := fun i (t : ℝ) ↦
        (hH.eigenvectorBasis.repr (WithLp.toLp 2 b) i) ^ 2 / (hH.eigenvalues i + t))
      (fun i _ ↦ ?_) using 1
    · ext t; simp [Finset.sum_apply]
    have hpos_i : 0 < hH.eigenvalues i + lam := by
      linarith [minEigenvalue_le_eigenvalues hA i]
    have hadd : HasDerivAt (fun t : ℝ ↦ hH.eigenvalues i + t) 1 lam :=
      (hasDerivAt_id lam).const_add (hH.eigenvalues i)
    have hinv := hadd.inv hpos_i.ne'
    have hconst := hinv.const_mul ((hH.eigenvectorBasis.repr (WithLp.toLp 2 b) i) ^ 2)
    convert hconst using 1
    · ext t; simp [div_eq_mul_inv]
    · field_simp [hpos_i.ne']
  have heq : pRegDualEasy A b p =ᶠ[nhds lam] fun t ↦ pRegPhi p t - (1 / 4 : ℝ) * g t := by
    filter_upwards [eventually_gt_nhds hlam] with t ht
    dsimp [pRegDualEasy, g, hH]
    rw [dotProduct_add_smul_one_inv_mulVec hA ht b]
  have hcomb := hphi.sub (hg_deriv.const_mul (1 / 4 : ℝ))
  refine (hcomb.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [dotProduct_add_smul_one_inv_mulVec_self hA hlam b, Finset.sum_neg_distrib]
  ring

/-- **Automatic radial matching at an interior dual maximizer**: if `lam* > -λ_{\min}(A)` is a
local maximizer of `pRegDualEasy A b p` (for instance, its global maximizer on
`(-λ_{\min}(A), ∞)`), then `x* = -(1 / 2) • ((A + lam* • 1)⁻¹ *ᵥ b)` satisfies
`x* ⬝ᵥ x* = z^*(lam*)`. -/
theorem pReg_easy_norm_sq_eq_zStar_of_isLocalMax {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (hAmin : hA.minEigenvalue < 0)
    (b : n → ℝ) {p lamStar : ℝ} (hp : 2 < p) (hlam : -hA.minEigenvalue < lamStar)
    (hmax : IsLocalMax (pRegDualEasy A b p) lamStar) :
    let xStar : n → ℝ := -(1 / 2 : ℝ) • ((A + lamStar • 1)⁻¹ *ᵥ b)
    xStar ⬝ᵥ xStar = pRegZStar p lamStar := by
  intro xStar
  have hderiv0 := hmax.hasDerivAt_eq_zero (hasDerivAt_pRegDualEasy hA hAmin b hp hlam)
  have hx_sq : xStar ⬝ᵥ xStar =
      (1 / 4 : ℝ) * (((A + lamStar • 1)⁻¹ *ᵥ b) ⬝ᵥ ((A + lamStar • 1)⁻¹ *ᵥ b)) := by
    dsimp [xStar]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  linarith

/-- **Global minimizer recovery in the easy case (lines 430–431)**: when `A` is symmetric,
`lam* > -λ_{\min}(A)`, and `x* = -(1 / 2) • ((A + lam* • 1)⁻¹ *ᵥ b)` satisfies
`x* ⬝ᵥ x* = z^*(lam*)`, `x*` is a global minimizer of `pRegObj A b p 1` with objective value
`pRegDualEasy A b p lam*`. -/
theorem pReg_recover_easy {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (hAmin : hA.minEigenvalue < 0)
    (b : n → ℝ) {p lamStar : ℝ} (hp : 2 < p) (hlam : -hA.minEigenvalue < lamStar)
    (hnorm :
      let xStar : n → ℝ := -(1 / 2 : ℝ) • ((A + lamStar • 1)⁻¹ *ᵥ b)
      xStar ⬝ᵥ xStar = pRegZStar p lamStar) :
    let xStar : n → ℝ := -(1 / 2 : ℝ) • ((A + lamStar • 1)⁻¹ *ᵥ b)
    pRegObj A b p 1 xStar = pRegDualEasy A b p lamStar ∧
      ∀ x : n → ℝ, pRegObj A b p 1 xStar ≤ pRegObj A b p 1 x := by
  intro xStar
  have hp0 : 0 < p := by linarith
  have hpd : (A + lamStar • (1 : Matrix n n ℝ)).PosDef :=
    (posDef_add_smul_one_iff hA lamStar).mpr (by linarith)
  have hunit : IsUnit (A + lamStar • (1 : Matrix n n ℝ)) := hpd.isUnit
  have hsymm : (A + lamStar • (1 : Matrix n n ℝ)).IsSymm := hA.add (Matrix.isSymm_one.smul lamStar)
  have hsymm_inv : ((A + lamStar • (1 : Matrix n n ℝ))⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hsymm.eq]
  have hx_mul : (A + lamStar • 1) *ᵥ xStar = -(1 / 2 : ℝ) • b := by
    dsimp [xStar]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  have h_inv_comm : ((A + lamStar • 1)⁻¹ *ᵥ b) ⬝ᵥ b = b ⬝ᵥ ((A + lamStar • 1)⁻¹ *ᵥ b) := by
    simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hsym := congrFun (congrFun hsymm_inv.eq j) i
    simp only [Matrix.transpose_apply] at hsym
    rw [hsym]
    ring
  have hx_quad : xStar ⬝ᵥ (A + lamStar • 1) *ᵥ xStar =
      (1 / 4 : ℝ) * (b ⬝ᵥ (A + lamStar • 1)⁻¹ *ᵥ b) := by
    rw [hx_mul]
    dsimp [xStar]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, h_inv_comm]
    ring
  have hx_b : b ⬝ᵥ xStar = -(1 / 2 : ℝ) * (b ⬝ᵥ (A + lamStar • 1)⁻¹ *ᵥ b) := by
    dsimp [xStar]
    rw [dotProduct_smul, smul_eq_mul]
  have hx_shift : xStar ⬝ᵥ (A + lamStar • 1) *ᵥ xStar =
      xStar ⬝ᵥ A *ᵥ xStar + lamStar * (xStar ⬝ᵥ xStar) := by
    simp [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hx_nn : 0 ≤ xStar ⬝ᵥ xStar := by simpa using dotProduct_self_star_nonneg xStar
  have hrpow_x : euclidNorm xStar ^ p = pRegZStar p lamStar ^ (p / 2) := by
    have h1 : euclidNorm xStar ^ p = (xStar ⬝ᵥ xStar) ^ (p / 2) := by
      dsimp [euclidNorm]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_nn]
      congr 1; ring
    rw [h1, hnorm]
  have hval : pRegObj A b p 1 xStar = pRegDualEasy A b p lamStar := by
    have hatt := pRegPhi_attained hp (by linarith : 0 ≤ lamStar)
    have hnorm' : xStar ⬝ᵥ xStar = pRegZStar p lamStar := hnorm
    rw [hnorm'] at hx_shift
    dsimp [pRegObj, pRegDualEasy]
    rw [one_mul, hrpow_x]
    linarith
  refine ⟨hval, fun x ↦ ?_⟩
  rw [hval]
  have hquad_b : ((1 / 2 : ℝ) • b) ⬝ᵥ (A + lamStar • 1)⁻¹ *ᵥ ((1 / 2 : ℝ) • b) =
      (1 / 4 : ℝ) * (b ⬝ᵥ (A + lamStar • 1)⁻¹ *ᵥ b) := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  have hpsd : (Matrix.homogQuadMatrix (A + lamStar • 1) ((1 / 2 : ℝ) • b)
      (-pRegDualEasy A b p lamStar + pRegPhi p lamStar)).PosSemidef := by
    refine (homogQuadMatrix_posSemidef_iff_of_posDef hpd ((1 / 2 : ℝ) • b)
      (-pRegDualEasy A b p lamStar + pRegPhi p lamStar)).mpr ?_
    rw [hquad_b]
    dsimp [pRegDualEasy]; linarith
  exact ((pReg_blockLMI_iff hA b hp (pRegDualEasy A b p lamStar)).mpr
    ⟨lamStar, by linarith, hpsd⟩) x

/-- **Complete easy-case recovery from a dual maximizer**: if `lam* > -λ_{\min}(A)` maximizes
`pRegDualEasy A b p` on `Set.Ioi (-hA.minEigenvalue)`, then
`x* = -(1 / 2) • ((A + lam* • 1)⁻¹ *ᵥ b)` is a global minimizer of `pRegObj A b p 1`. -/
theorem pReg_recover_easy_of_isLocalMax {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (hAmin : hA.minEigenvalue < 0)
    (b : n → ℝ) {p lamStar : ℝ} (hp : 2 < p) (hlam : -hA.minEigenvalue < lamStar)
    (hmax : IsLocalMax (pRegDualEasy A b p) lamStar) :
    let xStar : n → ℝ := -(1 / 2 : ℝ) • ((A + lamStar • 1)⁻¹ *ᵥ b)
    pRegObj A b p 1 xStar = pRegDualEasy A b p lamStar ∧
      ∀ x : n → ℝ, pRegObj A b p 1 xStar ≤ pRegObj A b p 1 x :=
  pReg_recover_easy hA hAmin b hp hlam
    (pReg_easy_norm_sq_eq_zStar_of_isLocalMax hA hAmin b hp hlam hmax)

/-- **Global minimizer recovery in the hard case (lines 431–434)**: when `A` is symmetric,
`b ∈ Set.range (A - hA.minEigenvalue • 1).mulVec`, `lam* = -hA.minEigenvalue` (with
`hA.minEigenvalue < 0`), and `x*` solves the optimality system
`2 • ((A + lam* • 1) *ᵥ x*) + b = 0` and `x* ⬝ᵥ x* = z^*(lam*)`, `x*` is a global minimizer of
`pRegObj A b p 1` with objective value `pRegDualHard A b p lam*`. -/
theorem pReg_recover_hard {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (hAmin : hA.minEigenvalue < 0)
    {b : n → ℝ} (hb : b ∈ Set.range (A - hA.minEigenvalue • 1).mulVec)
    {p lamStar : ℝ} (hp : 2 < p) (hge : -hA.minEigenvalue ≤ lamStar)
    {xStar : n → ℝ}
    (hstat : (2 : ℝ) • ((A + lamStar • 1) *ᵥ xStar) + b = 0)
    (hnorm : xStar ⬝ᵥ xStar = pRegZStar p lamStar) :
    pRegObj A b p 1 xStar = pRegDualHard A b p lamStar ∧
      ∀ x : n → ℝ, pRegObj A b p 1 xStar ≤ pRegObj A b p 1 x := by
  have hpsd_shift : (A + lamStar • (1 : Matrix n n ℝ)).PosSemidef :=
    (posSemidef_add_smul_one_iff hA lamStar).mpr hge
  have hrange : (1 / 2 : ℝ) • b ∈ Set.range (A + lamStar • (1 : Matrix n n ℝ)).mulVec := by
    obtain ⟨v, hv⟩ := mem_range_add_smul_one_of_mem_range_sub_minEigenvalue hA hb hge
    exact ⟨(1 / 2 : ℝ) • v, by rw [Matrix.mulVec_smul, hv]⟩
  have hstat' : (A + lamStar • 1) *ᵥ xStar + (1 / 2 : ℝ) • b = 0 := by
    have h := congrArg (fun v : n → ℝ ↦ (1 / 2 : ℝ) • v) hstat
    simp only [smul_add, smul_smul, smul_zero] at h
    norm_num at h
    exact h
  have hquad_min :
      xStar ⬝ᵥ (A + lamStar • 1) *ᵥ xStar + 2 * (((1 / 2 : ℝ) • b) ⬝ᵥ xStar) +
        ((1 / 2 : ℝ) • b) ⬝ᵥ (A + lamStar • 1).pinv *ᵥ ((1 / 2 : ℝ) • b) = 0 :=
    (quad_add_two_dotProduct_add_pinv_eq_zero_iff hpsd_shift hrange xStar).mpr hstat'
  have hlin_b : 2 * (((1 / 2 : ℝ) • b) ⬝ᵥ xStar) = b ⬝ᵥ xStar := by
    rw [smul_dotProduct, smul_eq_mul]; ring
  have hquad_b : ((1 / 2 : ℝ) • b) ⬝ᵥ (A + lamStar • 1).pinv *ᵥ ((1 / 2 : ℝ) • b) =
      (1 / 4 : ℝ) * (b ⬝ᵥ (A + lamStar • 1).pinv *ᵥ b) := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  have hx_shift : xStar ⬝ᵥ (A + lamStar • 1) *ᵥ xStar =
      xStar ⬝ᵥ A *ᵥ xStar + lamStar * (xStar ⬝ᵥ xStar) := by
    simp [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hx_nn : 0 ≤ xStar ⬝ᵥ xStar := by simpa using dotProduct_self_star_nonneg xStar
  have hrpow_x : euclidNorm xStar ^ p = pRegZStar p lamStar ^ (p / 2) := by
    have h1 : euclidNorm xStar ^ p = (xStar ⬝ᵥ xStar) ^ (p / 2) := by
      dsimp [euclidNorm]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_nn]
      congr 1; ring
    rw [h1, hnorm]
  have hval : pRegObj A b p 1 xStar = pRegDualHard A b p lamStar := by
    have hatt := pRegPhi_attained hp (by linarith : 0 ≤ lamStar)
    rw [hnorm] at hx_shift
    dsimp [pRegObj, pRegDualHard]
    rw [one_mul, hrpow_x]
    linarith
  refine ⟨hval, fun x ↦ ?_⟩
  rw [hval]
  exact ((pReg_schur_hard_iff hA hAmin hb hp (pRegDualHard A b p lamStar)).mpr
    ⟨lamStar, hge, le_rfl⟩) x

end Papers.arxiv_2109_03001

end
