module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangyang Zhang, Chao Shen, Bo Ai, Zhangdui
   Zhong, "Robust Symbol-Level Precoding and Passive Beamforming for IRS-Aided Communications",
   arXiv:2108.13782 (v1), https://arxiv.org/abs/2108.13782. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13782.Defs
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Positivity

/-!
# Worst-Case Robust Problem Reformulation (Section II.D, Eqs. (16)–(21))

This module formalizes Section II.D of `arXiv:2108.13782v1`, establishing:
1. The exact Frobenius-ball infimum Eq. (19) over unstructured real perturbation matrices
   $\bar{\bm{\Delta}}_k \in \mathbb{R}^{2N \times 2M}$ with $\|\bar{\bm{\Delta}}_k\|_F \le
   \delta_k$, and the resulting equivalence between Problem (16) and Problem (21).
2. Sufficiency of Problem (21) for robustness under the original complex channel uncertainty model
   Eq. (8) ($\|\bm{\Delta}_k\|_F \le \frac{\sqrt{2}}{2}\delta_k$).
3. The sharp infimum over structured realified perturbations $\bar{\bm{\Delta}}_k =
   \mathcal{T}(\bm{\Delta}_k)$ with $\|\mathcal{T}(\bm{\Delta}_k)\|_F \le \delta_k$ (equals
   $-\frac{\sqrt{2}}{2}\delta_k \|\tilde{\mathbf{x}}\|_2 \|\tilde{\bm{\theta}}^T
   \mathbf{D}_{k,i}\|_2$), together with the discrepancy witness showing that Eq. (19) is
   strictly conservative by a factor of $\sqrt{2}$ relative to structured complex perturbations
   (see `README.md#formalization-notes`, Erratum 1).

## Main declarations

* `bilinearForm`, `abs_bilinearForm_le_frobNorm`, `worstCaseDelta`,
  `isLeast_bilinearForm_frobBall`, `sInf_bilinearForm_frobBall_eq`: Eq. (19).
* `worstCase_cir_iff_socp`, `IsRobustFeasible`, `IsSOCPReformulatedFeasible`,
  `isRobustFeasible_iff_isSOCPReformulatedFeasible`,
  `sInf_robustObjective_eq_sInf_socpObjective`: equivalence of Problems (16) and (21).
* `IsComplexRobustFeasible`, `isComplexRobustFeasible_of_isSOCPReformulatedFeasible`,
  `sInf_bilinearForm_structuredFrobBall_eq`, `erratum1_structured_inf_gt_unstructured`,
  `erratum1_counterexample_unit`: complex-channel sufficiency and Erratum 1 analysis.
-/

public section

open scoped BigOperators ComplexConjugate Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2108_13782

/-! ### 1. Real Bilinear Form and Unstructured Frobenius-Ball Infimum (Eq. (19)) -/

/-- Real bilinear form $\mathbf{u}^T \bm{\Delta} \mathbf{v}$ on a matrix $\bm{\Delta}$ and vectors
$\mathbf{u}, \mathbf{v}$. -/
def bilinearForm {m n : Type*} [Fintype m] [Fintype n]
    (u : m → ℝ) (Δ : Matrix m n ℝ) (v : n → ℝ) : ℝ :=
  dotProduct u (Δ.mulVec v)

theorem bilinearForm_def {m n : Type*} [Fintype m] [Fintype n]
    (u : m → ℝ) (Δ : Matrix m n ℝ) (v : n → ℝ) :
    bilinearForm u Δ v = dotProduct u (Δ.mulVec v) := by
  rfl

theorem bilinearForm_eq_sum {m n : Type*} [Fintype m] [Fintype n]
    (u : m → ℝ) (Δ : Matrix m n ℝ) (v : n → ℝ) :
    bilinearForm u Δ v = ∑ i : m, ∑ j : n, u i * Δ i j * v j := by
  simp only [bilinearForm, dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ ↦ by ring)

@[simp, grind =]
theorem bilinearForm_zero {m n : Type*} [Fintype m] [Fintype n]
    (u : m → ℝ) (v : n → ℝ) :
    bilinearForm u (0 : Matrix m n ℝ) v = 0 := by
  simp [bilinearForm]

@[simp, grind =]
theorem bilinearForm_add {m n : Type*} [Fintype m] [Fintype n]
    (u : m → ℝ) (A B : Matrix m n ℝ) (v : n → ℝ) :
    bilinearForm u (A + B) v = bilinearForm u A v + bilinearForm u B v := by
  simp [bilinearForm, Matrix.add_mulVec, dotProduct_add]

theorem bilinearForm_sq_le {m n : Type*} [Fintype m] [Fintype n]
    (u : m → ℝ) (Δ : Matrix m n ℝ) (v : n → ℝ) :
    (bilinearForm u Δ v) ^ 2 ≤
      ‖Δ‖ ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 := by
  have hsum :
      bilinearForm u Δ v = ∑ p : m × n, Δ p.1 p.2 * (u p.1 * v p.2) := by
    rw [bilinearForm_eq_sum, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl (fun p _ ↦ by ring)
  have hfrob : ‖Δ‖ ^ 2 = ∑ p : m × n, (Δ p.1 p.2) ^ 2 := by
    rw [frobenius_norm_sq_real, ← Fintype.sum_prod_type']
  have huv :
      ‖WithLp.toLp 2 u‖ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 = ∑ p : m × n, (u p.1 * v p.2) ^ 2 := by
    rw [norm_toLp_sq_eq_sum, norm_toLp_sq_eq_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl (fun p _ ↦ by ring)
  rw [hsum, mul_assoc, hfrob, huv]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : m × n ↦ Δ p.1 p.2) (fun p : m × n ↦ u p.1 * v p.2)

/-- Cauchy–Schwarz inequality for the matrix bilinear form:
$|\mathbf{u}^T \bm{\Delta} \mathbf{v}| \le \|\bm{\Delta}\|_F \|\mathbf{u}\|_2 \|\mathbf{v}\|_2$. -/
theorem abs_bilinearForm_le_frobNorm {m n : Type*} [Fintype m] [Fintype n]
    (u : m → ℝ) (Δ : Matrix m n ℝ) (v : n → ℝ) :
    |bilinearForm u Δ v| ≤ ‖Δ‖ * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  rw [← Real.sqrt_sq_eq_abs]
  have h1 := Real.sqrt_le_sqrt (bilinearForm_sq_le u Δ v)
  rwa [Real.sqrt_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1

theorem neg_mul_norm_le_bilinearForm {m n : Type*} [Fintype m] [Fintype n]
    {δ : ℝ} (u : m → ℝ) {Δ : Matrix m n ℝ} (hΔ : ‖Δ‖ ≤ δ) (v : n → ℝ) :
    -δ * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 u‖ ≤ bilinearForm u Δ v := by
  have habs := (abs_le.mp (abs_bilinearForm_le_frobNorm u Δ v)).1
  have hmul :
      ‖Δ‖ * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ ≤
        δ * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
    have h1 : ‖Δ‖ * ‖WithLp.toLp 2 u‖ ≤ δ * ‖WithLp.toLp 2 u‖ :=
      mul_le_mul_of_nonneg_right hΔ (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  linarith

/-- Rank-one worst-case perturbation matrix
$\bm{\Delta}^\star = -\delta \frac{\mathbf{u} \mathbf{v}^T}{\|\mathbf{u}\|_2 \|\mathbf{v}\|_2}$
(or $\mathbf{0}$ when $\mathbf{u} = 0$ or $\mathbf{v} = 0$) attaining the infimum of
$\mathbf{u}^T \bm{\Delta} \mathbf{v}$ over $\|\bm{\Delta}\|_F \le \delta$
(Section II.D, Eq. (19), line 307). -/
noncomputable def worstCaseDelta {m n : Type*} [Fintype m] [Fintype n]
    (δ : ℝ) (u : m → ℝ) (v : n → ℝ) : Matrix m n ℝ :=
  if ‖WithLp.toLp 2 u‖ = 0 ∨ ‖WithLp.toLp 2 v‖ = 0 then 0
  else Matrix.of (fun i j ↦ -δ * u i * v j / (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖))

theorem worstCaseDelta_def {m n : Type*} [Fintype m] [Fintype n]
    (δ : ℝ) (u : m → ℝ) (v : n → ℝ) :
    worstCaseDelta δ u v =
      if ‖WithLp.toLp 2 u‖ = 0 ∨ ‖WithLp.toLp 2 v‖ = 0 then 0
      else Matrix.of (fun i j ↦ -δ * u i * v j / (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖)) := by
  rfl

/-- For $\delta \ge 0$, the worst-case perturbation matrix lies in the Frobenius ball of radius
$\delta$: $\|\bm{\Delta}^\star\|_F \le \delta$. -/
theorem frobNorm_worstCaseDelta_le {m n : Type*} [Fintype m] [Fintype n]
    {δ : ℝ} (hδ : 0 ≤ δ) (u : m → ℝ) (v : n → ℝ) :
    ‖worstCaseDelta δ u v‖ ≤ δ := by
  rw [worstCaseDelta]
  split_ifs with h
  · simpa using hδ
  · rcases not_or.mp h with ⟨hu, hv⟩
    have hu_sq : ‖WithLp.toLp 2 u‖ ^ 2 ≠ 0 := pow_ne_zero 2 hu
    have hv_sq : ‖WithLp.toLp 2 v‖ ^ 2 ≠ 0 := pow_ne_zero 2 hv
    have hfrob :
        ‖Matrix.of (fun i j ↦ -δ * u i * v j / (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖))‖ ^ 2 =
          δ ^ 2 := by
      calc
        ‖Matrix.of (fun i j ↦ -δ * u i * v j / (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖))‖ ^ 2
          = ∑ i : m, ∑ j : n,
              (δ ^ 2 / (‖WithLp.toLp 2 u‖ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2)) *
                ((u i) ^ 2 * (v j) ^ 2) := by
            rw [frobenius_norm_sq_real]
            refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ ?_))
            simp only [Matrix.of_apply]
            ring
        _ = (δ ^ 2 / (‖WithLp.toLp 2 u‖ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2)) *
              ((∑ i : m, (u i) ^ 2) * (∑ j : n, (v j) ^ 2)) := by
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ ↦ ?_)
            rw [Finset.mul_sum]
        _ = (δ ^ 2 / (‖WithLp.toLp 2 u‖ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2)) *
              (‖WithLp.toLp 2 u‖ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2) := by
            rw [norm_toLp_sq_eq_sum, norm_toLp_sq_eq_sum]
        _ = δ ^ 2 := div_mul_cancel₀ (δ ^ 2) (mul_ne_zero hu_sq hv_sq)
    have hsqrt := congrArg Real.sqrt hfrob
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hδ] at hsqrt
    exact hsqrt.le

/-- The worst-case perturbation matrix achieves the value
$\mathbf{u}^T \bm{\Delta}^\star \mathbf{v} = -\delta \|\mathbf{v}\|_2 \|\mathbf{u}\|_2$. -/
theorem bilinearForm_worstCaseDelta {m n : Type*} [Fintype m] [Fintype n]
    (δ : ℝ) (u : m → ℝ) (v : n → ℝ) :
    bilinearForm u (worstCaseDelta δ u v) v =
      -δ * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 u‖ := by
  rw [worstCaseDelta]
  split_ifs with h
  · rcases h with hu | hv
    · simp [hu]
    · simp [hv]
  · rcases not_or.mp h with ⟨hu, hv⟩
    calc
      bilinearForm u
          (Matrix.of (fun i j ↦ -δ * u i * v j / (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖))) v
        = ∑ i : m, ∑ j : n,
            (-δ / (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖)) * ((u i) ^ 2 * (v j) ^ 2) := by
          rw [bilinearForm_eq_sum]
          refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ ?_))
          simp only [Matrix.of_apply]
          ring
      _ = (-δ / (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖)) *
            ((∑ i : m, (u i) ^ 2) * (∑ j : n, (v j) ^ 2)) := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ ↦ ?_)
          rw [Finset.mul_sum]
      _ = (-δ / (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖)) *
            (‖WithLp.toLp 2 u‖ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2) := by
          rw [norm_toLp_sq_eq_sum, norm_toLp_sq_eq_sum]
      _ = (-δ * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 u‖) *
            (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖) /
            (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖) := by
          ring
      _ = -δ * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 u‖ :=
          mul_div_cancel_right₀ _ (mul_ne_zero hu hv)

/-- For $\delta \ge 0$, $-\delta \|\mathbf{v}\|_2 \|\mathbf{u}\|_2$ is the least element of
$\{\mathbf{u}^T \bm{\Delta} \mathbf{v} \mid \|\bm{\Delta}\|_F \le \delta\}$. -/
theorem isLeast_bilinearForm_frobBall {m n : Type*} [Fintype m] [Fintype n]
    {δ : ℝ} (hδ : 0 ≤ δ) (u : m → ℝ) (v : n → ℝ) :
    IsLeast ((fun Δ : Matrix m n ℝ ↦ bilinearForm u Δ v) '' {Δ | ‖Δ‖ ≤ δ})
      (-δ * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 u‖) := by
  refine ⟨⟨worstCaseDelta δ u v, frobNorm_worstCaseDelta_le hδ u v,
    bilinearForm_worstCaseDelta δ u v⟩, ?_⟩
  rintro _ ⟨Δ, hΔ, rfl⟩
  exact neg_mul_norm_le_bilinearForm u hΔ v

/-- Equation (19) (line 307): for $\delta \ge 0$,
$\inf_{\|\bm{\Delta}\|_F \le \delta} \mathbf{u}^T \bm{\Delta} \mathbf{v} =
-\delta \|\mathbf{v}\|_2 \|\mathbf{u}\|_2$. -/
theorem sInf_bilinearForm_frobBall_eq {m n : Type*} [Fintype m] [Fintype n]
    {δ : ℝ} (hδ : 0 ≤ δ) (u : m → ℝ) (v : n → ℝ) :
    sInf ((fun Δ : Matrix m n ℝ ↦ bilinearForm u Δ v) '' {Δ | ‖Δ‖ ≤ δ}) =
      -δ * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 u‖ :=
  (isLeast_bilinearForm_frobBall hδ u v).csInf_eq

/-- General equivalence between worst-case Frobenius-ball satisfaction of a linear matrix
inequality and the corresponding second-order cone constraint (Section II.D, Eqs. (17)–(20)). -/
theorem forall_frobNorm_le_bilinearForm_ge_iff {m n : Type*} [Fintype m] [Fintype n]
    {δ : ℝ} (hδ : 0 ≤ δ) (u : m → ℝ) (H : Matrix m n ℝ) (v : n → ℝ) (ξ : ℝ) :
    (∀ Δ : Matrix m n ℝ, ‖Δ‖ ≤ δ → ξ ≤ bilinearForm u (H + Δ) v) ↔
      δ * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 u‖ ≤ bilinearForm u H v - ξ := by
  constructor
  · intro h
    have hwc := h (worstCaseDelta δ u v) (frobNorm_worstCaseDelta_le hδ u v)
    rw [bilinearForm_add, bilinearForm_worstCaseDelta] at hwc
    linarith
  · intro h Δ hΔ
    have hlb := neg_mul_norm_le_bilinearForm u hΔ v
    rw [bilinearForm_add]
    linarith

/-! ### 2. Equivalence of Problems (16) and (21) (Section II.C–II.D) -/

/-- Equivalence of the worst-case robust CIR constraint Eq. (16b) and the second-order cone
constraint Eq. (20) / Eq. (21b) (Section II.D, lines 285 and 311). -/
theorem worstCase_cir_iff_socp {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    {δ_k : ℝ} (hδ : 0 ≤ δ_k)
    (a_ki : Unit ⊕ Unit → ℝ) (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (x_tilde : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) (ξ_ki : ℝ) :
    (∀ Δ_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ, ‖Δ_bar‖ ≤ δ_k →
      ξ_ki ≤ bilinearForm (Matrix.vecMul θ_tilde (cirMat a_ki)) (H_bar + Δ_bar) x_tilde) ↔
    δ_k * ‖WithLp.toLp 2 x_tilde‖ * ‖WithLp.toLp 2 (Matrix.vecMul θ_tilde (cirMat a_ki))‖ ≤
      bilinearForm (Matrix.vecMul θ_tilde (cirMat a_ki)) H_bar x_tilde - ξ_ki :=
  forall_frobNorm_le_bilinearForm_ge_iff hδ
    (Matrix.vecMul θ_tilde (cirMat a_ki)) H_bar x_tilde ξ_ki

/-- Feasibility predicate for the worst-case robust joint beamforming Problem (16) over real
Frobenius-ball perturbations $\|\bar{\bm{\Delta}}_k\|_F \le \delta_k$
(Section II.C, Eqs. (16a)–(16c), lines 281–289). -/
def IsRobustFeasible {K N M : Type*} {S : K → Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ)
    (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ)
    (x_tilde : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) : Prop :=
  (∀ (k : K) (i : S k) (Δ_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ),
    ‖Δ_bar‖ ≤ δ k →
      ξ k i ≤ bilinearForm (Matrix.vecMul θ_tilde (cirMat (a k i))) (H_bar k + Δ_bar) x_tilde) ∧
  (∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1)

theorem isRobustFeasible_def {K N M : Type*} {S : K → Type*} [Fintype N] [DecidableEq N]
    [Fintype M]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ)
    (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ)
    (x_tilde : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) :
    IsRobustFeasible a H_bar δ ξ x_tilde θ_tilde ↔
      (∀ (k : K) (i : S k) (Δ_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ),
        ‖Δ_bar‖ ≤ δ k →
          ξ k i ≤
            bilinearForm (Matrix.vecMul θ_tilde (cirMat (a k i))) (H_bar k + Δ_bar) x_tilde) ∧
      (∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1) :=
  Iff.rfl

/-- Feasibility predicate for the SOCP-reformulated joint beamforming Problem (21)
(Section II.D, Eqs. (21a)–(21c), lines 315–322). -/
def IsSOCPReformulatedFeasible {K N M : Type*} {S : K → Type*} [Fintype N] [DecidableEq N]
    [Fintype M]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ)
    (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ)
    (x_tilde : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) : Prop :=
  (∀ (k : K) (i : S k),
    δ k * ‖WithLp.toLp 2 x_tilde‖ * ‖WithLp.toLp 2 (Matrix.vecMul θ_tilde (cirMat (a k i)))‖ ≤
      bilinearForm (Matrix.vecMul θ_tilde (cirMat (a k i))) (H_bar k) x_tilde - ξ k i) ∧
  (∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1)

theorem isSOCPReformulatedFeasible_def {K N M : Type*} {S : K → Type*} [Fintype N] [DecidableEq N]
    [Fintype M]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ)
    (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ)
    (x_tilde : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) :
    IsSOCPReformulatedFeasible a H_bar δ ξ x_tilde θ_tilde ↔
      (∀ (k : K) (i : S k),
        δ k * ‖WithLp.toLp 2 x_tilde‖ * ‖WithLp.toLp 2 (Matrix.vecMul θ_tilde (cirMat (a k i)))‖ ≤
          bilinearForm (Matrix.vecMul θ_tilde (cirMat (a k i))) (H_bar k) x_tilde - ξ k i) ∧
      (∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1) :=
  Iff.rfl

/-- Exact equivalence of the feasible sets of Problem (16) and Problem (21) when $\delta_k \ge 0$
for all $k$ (Section II.D, lines 281–322). -/
theorem isRobustFeasible_iff_isSOCPReformulatedFeasible
    {K N M : Type*} {S : K → Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ)
    (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    {δ : K → ℝ} (hδ : ∀ k : K, 0 ≤ δ k) (ξ : ∀ k : K, S k → ℝ)
    (x_tilde : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) :
    IsRobustFeasible a H_bar δ ξ x_tilde θ_tilde ↔
      IsSOCPReformulatedFeasible a H_bar δ ξ x_tilde θ_tilde := by
  refine and_congr ?_ Iff.rfl
  exact forall_congr' (fun k ↦ forall_congr' (fun i ↦
    worstCase_cir_iff_socp (hδ k) (a k i) (H_bar k) x_tilde θ_tilde (ξ k i)))

/-- Equality of the minimum transmit power optimal objective values of Problem (16) and
Problem (21) (Section II.D, Eqs. (16a) and (21a)). -/
theorem sInf_robustObjective_eq_sInf_socpObjective
    {K N M : Type*} {S : K → Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ)
    (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    {δ : K → ℝ} (hδ : ∀ k : K, 0 ≤ δ k) (ξ : ∀ k : K, S k → ℝ) :
    sInf ((fun p : (M ⊕ M → ℝ) × (N ⊕ N → ℝ) ↦ ‖WithLp.toLp 2 p.1‖ ^ 2) ''
        {p | IsRobustFeasible a H_bar δ ξ p.1 p.2}) =
      sInf ((fun p : (M ⊕ M → ℝ) × (N ⊕ N → ℝ) ↦ ‖WithLp.toLp 2 p.1‖ ^ 2) ''
        {p | IsSOCPReformulatedFeasible a H_bar δ ξ p.1 p.2}) := by
  congr 2
  ext ⟨x_tilde, θ_tilde⟩
  exact isRobustFeasible_iff_isSOCPReformulatedFeasible a H_bar hδ ξ x_tilde θ_tilde

/-! ### 3. Structured Complex Channel Uncertainty (Eq. (8)) and Erratum 1 Analysis -/

/-- Exact feasibility predicate under the structured complex channel uncertainty model Eq. (8)
($\|\bm{\Delta}_k\|_F \le \frac{\sqrt{2}}{2}\delta_k$, equivalently
$\|\mathcal{T}(\bm{\Delta}_k)\|_F \le \delta_k$; lines 199 and 280). -/
def IsComplexRobustFeasible {K N M : Type*} {S : K → Type*} [Fintype N] [DecidableEq N]
    [Fintype M]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ)
    (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ)
    (x_tilde : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) : Prop :=
  (∀ (k : K) (i : S k) (Δ : Matrix N M ℂ),
    ‖Δ‖ ≤ Real.sqrt 2 / 2 * δ k →
      ξ k i ≤ bilinearForm (Matrix.vecMul θ_tilde (cirMat (a k i)))
        (H_bar k + realMat Δ) x_tilde) ∧
  (∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1)

/-- Any feasible solution of the SOCP Problem (21) is guaranteed to satisfy the original complex
channel worst-case robustness constraint Eq. (8). -/
theorem isComplexRobustFeasible_of_isSOCPReformulatedFeasible
    {K N M : Type*} {S : K → Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ)
    (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    {δ : K → ℝ} (hδ : ∀ k : K, 0 ≤ δ k) (ξ : ∀ k : K, S k → ℝ)
    {x_tilde : M ⊕ M → ℝ} {θ_tilde : N ⊕ N → ℝ}
    (h : IsSOCPReformulatedFeasible a H_bar δ ξ x_tilde θ_tilde) :
    IsComplexRobustFeasible a H_bar δ ξ x_tilde θ_tilde := by
  have hrob := (isRobustFeasible_iff_isSOCPReformulatedFeasible a H_bar hδ ξ x_tilde θ_tilde).mpr h
  refine ⟨fun k i Δ hΔ ↦ hrob.1 k i (realMat Δ) ?_, hrob.2⟩
  exact (frobenius_norm_le_sqrt_two_div_two_iff Δ).mp hΔ

/-- Complex inner product expression for a real bilinear form against a realified matrix
$\mathcal{T}(\bm{\Delta})$:
$\mathbf{u}^T \mathcal{T}(\bm{\Delta}) \mathbf{v} =
\Re(\mathbf{u}_{\mathbb{C}}^H \bm{\Delta} \mathbf{v}_{\mathbb{C}})$. -/
theorem bilinearForm_realMat_eq_re {N M : Type*} [Fintype N] [Fintype M]
    (u : N ⊕ N → ℝ) (Δ : Matrix N M ℂ) (v : M ⊕ M → ℝ) :
    bilinearForm u (realMat Δ) v =
      (∑ i : N, ∑ j : M, star (complexOfRealVec u i) * Δ i j * complexOfRealVec v j).re := by
  have hmul : (realMat Δ).mulVec v = realVec (Δ.mulVec (complexOfRealVec v)) := by
    rw [← realMat_mulVec_realVec, realVec_complexOfRealVec]
  rw [bilinearForm_def, hmul]
  simp only [dotProduct, Fintype.sum_sum_type, realVec_inl, realVec_inr, Matrix.mulVec,
    Complex.re_sum, Complex.im_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- Sharp Cauchy–Schwarz bound for realified complex perturbations:
$|\mathbf{u}^T \mathcal{T}(\bm{\Delta}) \mathbf{v}| \le
\|\bm{\Delta}\|_F \|\mathbf{u}\|_2 \|\mathbf{v}\|_2$ (a factor of $\sqrt{2}$ tighter than
using $\|\mathcal{T}(\bm{\Delta})\|_F = \sqrt{2}\|\bm{\Delta}\|_F$). -/
theorem abs_bilinearForm_realMat_le {N M : Type*} [Fintype N] [Fintype M]
    (u : N ⊕ N → ℝ) (Δ : Matrix N M ℂ) (v : M ⊕ M → ℝ) :
    |bilinearForm u (realMat Δ) v| ≤
      ‖Δ‖ * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  let uc : N → ℂ := complexOfRealVec u
  let vc : M → ℂ := complexOfRealVec v
  have huc_norm : ‖WithLp.toLp 2 uc‖ = ‖WithLp.toLp 2 u‖ := by
    rw [← norm_toLp_realVec, realVec_complexOfRealVec]
  have hvc_norm : ‖WithLp.toLp 2 vc‖ = ‖WithLp.toLp 2 v‖ := by
    rw [← norm_toLp_realVec, realVec_complexOfRealVec]
  have hre : |bilinearForm u (realMat Δ) v| ≤
      ‖∑ i : N, ∑ j : M, star (uc i) * Δ i j * vc j‖ := by
    rw [bilinearForm_realMat_eq_re]
    exact Complex.abs_re_le_norm _
  have htri : ‖∑ i : N, ∑ j : M, star (uc i) * Δ i j * vc j‖ ≤
      ∑ p : N × M, ‖Δ p.1 p.2‖ * (‖uc p.1‖ * ‖vc p.2‖) := by
    rw [← Fintype.sum_prod_type']
    refine (norm_sum_le Finset.univ _).trans ?_
    refine le_of_eq (Finset.sum_congr rfl (fun p _ ↦ ?_))
    rw [norm_mul, norm_mul, norm_star]
    ring
  have hcs_sq :
      (∑ p : N × M, ‖Δ p.1 p.2‖ * (‖uc p.1‖ * ‖vc p.2‖)) ^ 2 ≤
        ‖Δ‖ ^ 2 * (‖WithLp.toLp 2 u‖ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2) := by
    have hfrob : ‖Δ‖ ^ 2 = ∑ p : N × M, ‖Δ p.1 p.2‖ ^ 2 := by
      rw [frobenius_norm_sq_complex, ← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl (fun p _ ↦ (Complex.sq_norm _).symm)
    have huv : ‖WithLp.toLp 2 u‖ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 =
        ∑ p : N × M, (‖uc p.1‖ * ‖vc p.2‖) ^ 2 := by
      rw [← huc_norm, ← hvc_norm, norm_toLp_complex_sq_eq_sum, norm_toLp_complex_sq_eq_sum,
        Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl (fun p _ ↦ ?_)
      rw [mul_pow, Complex.sq_norm, Complex.sq_norm]
    rw [hfrob, huv]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p : N × M ↦ ‖Δ p.1 p.2‖) (fun p : N × M ↦ ‖uc p.1‖ * ‖vc p.2‖)
  have hcs : ∑ p : N × M, ‖Δ p.1 p.2‖ * (‖uc p.1‖ * ‖vc p.2‖) ≤
      ‖Δ‖ * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
    have hnn : 0 ≤ ∑ p : N × M, ‖Δ p.1 p.2‖ * (‖uc p.1‖ * ‖vc p.2‖) :=
      Finset.sum_nonneg (fun p _ ↦ by positivity)
    have hsqrt := Real.sqrt_le_sqrt hcs_sq
    rw [Real.sqrt_sq hnn, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _), ← mul_assoc] at hsqrt
    exact hsqrt
  exact hre.trans (htri.trans hcs)

/-- Rank-one complex worst-case perturbation matrix attaining the sharp infimum over
$\{\bm{\Delta} \in \mathbb{C}^{N \times M} \mid \|\mathcal{T}(\bm{\Delta})\|_F \le \delta\}$. -/
noncomputable def worstCaseComplexDelta {N M : Type*} [Fintype N] [Fintype M]
    (δ : ℝ) (u : N ⊕ N → ℝ) (v : M ⊕ M → ℝ) : Matrix N M ℂ :=
  if ‖WithLp.toLp 2 u‖ = 0 ∨ ‖WithLp.toLp 2 v‖ = 0 then 0
  else
    Matrix.of (fun i j ↦
      ((-(Real.sqrt 2 / 2 * δ) / (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖) : ℝ) : ℂ) *
        complexOfRealVec u i * star (complexOfRealVec v j))

/-- Exact infimum of $\mathbf{u}^T \mathcal{T}(\bm{\Delta}) \mathbf{v}$ over structured
realified perturbations $\|\mathcal{T}(\bm{\Delta})\|_F \le \delta$ (equivalently Eq. (8)
$\|\bm{\Delta}\|_F \le \frac{\sqrt{2}}{2}\delta$):
$\inf_{\|\mathcal{T}(\bm{\Delta})\|_F \le \delta} \mathbf{u}^T \mathcal{T}(\bm{\Delta}) \mathbf{v}
= -\frac{\sqrt{2}}{2}\delta \|\mathbf{v}\|_2 \|\mathbf{u}\|_2$. -/
theorem isLeast_bilinearForm_structuredFrobBall {N M : Type*} [Fintype N] [Fintype M]
    {δ : ℝ} (hδ : 0 ≤ δ) (u : N ⊕ N → ℝ) (v : M ⊕ M → ℝ) :
    IsLeast
      ((fun Δ : Matrix N M ℂ ↦ bilinearForm u (realMat Δ) v) '' {Δ | ‖realMat Δ‖ ≤ δ})
      (-(Real.sqrt 2 / 2) * δ * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 u‖) := by
  let uc : N → ℂ := complexOfRealVec u
  let vc : M → ℂ := complexOfRealVec v
  have huc_sq : ∑ i : N, Complex.normSq (uc i) = ‖WithLp.toLp 2 u‖ ^ 2 := by
    rw [← norm_toLp_complex_sq_eq_sum, ← norm_toLp_realVec_sq, realVec_complexOfRealVec]
  have hvc_sq : ∑ j : M, Complex.normSq (vc j) = ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [← norm_toLp_complex_sq_eq_sum, ← norm_toLp_realVec_sq, realVec_complexOfRealVec]
  refine ⟨⟨worstCaseComplexDelta δ u v, ?_, ?_⟩, ?_⟩
  · change ‖realMat (worstCaseComplexDelta δ u v)‖ ≤ δ
    rw [← frobenius_norm_le_sqrt_two_div_two_iff]
    rw [worstCaseComplexDelta]
    split_ifs with h
    · simp only [norm_zero]
      positivity
    · rcases not_or.mp h with ⟨hu, hv⟩
      set c : ℝ := -(Real.sqrt 2 / 2 * δ) / (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖)
      have hsq :
          ‖Matrix.of (fun i j ↦ (c : ℂ) * uc i * star (vc j))‖ ^ 2 =
            (Real.sqrt 2 / 2 * δ) ^ 2 := by
        rw [frobenius_norm_sq_complex]
        have h1 :
            (∑ i : N, ∑ j : M, Complex.normSq ((c : ℂ) * uc i * star (vc j))) =
              c ^ 2 * ((∑ i : N, Complex.normSq (uc i)) * (∑ j : M, Complex.normSq (vc j))) := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ ↦ ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ ↦ ?_)
          simp only [map_mul, Complex.normSq_ofReal, Complex.star_def, Complex.normSq_conj]
          ring
        simp only [Matrix.of_apply]
        rw [h1, huc_sq, hvc_sq]
        dsimp only [c]
        field_simp [hu, hv]
      have hsqrt := congrArg Real.sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt
      exact hsqrt.le
  · dsimp only
    rw [worstCaseComplexDelta]
    split_ifs with h
    · rcases h with hu | hv
      · simp [hu]
      · simp [hv]
    · rcases not_or.mp h with ⟨hu, hv⟩
      set c : ℝ := -(Real.sqrt 2 / 2 * δ) / (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖)
      rw [bilinearForm_realMat_eq_re]
      have hsum :
          (∑ i : N, ∑ j : M, star (uc i) * ((c : ℂ) * uc i * star (vc j)) * vc j) =
            ((c * (‖WithLp.toLp 2 u‖ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2) : ℝ) : ℂ) := by
        have hterm : ∀ i j,
            star (uc i) * ((c : ℂ) * uc i * star (vc j)) * vc j =
              (c : ℂ) * ((Complex.normSq (uc i) : ℂ) * (Complex.normSq (vc j) : ℂ)) := by
          intro i j
          have hu' : star (uc i) * uc i = (Complex.normSq (uc i) : ℂ) := by
            rw [mul_comm, Complex.star_def, Complex.mul_conj]
          have hv' : star (vc j) * vc j = (Complex.normSq (vc j) : ℂ) := by
            rw [mul_comm, Complex.star_def, Complex.mul_conj]
          calc
            star (uc i) * ((c : ℂ) * uc i * star (vc j)) * vc j
              = (c : ℂ) * ((star (uc i) * uc i) * (star (vc j) * vc j)) := by ring
            _ = (c : ℂ) * ((Complex.normSq (uc i) : ℂ) * (Complex.normSq (vc j) : ℂ)) := by
                rw [hu', hv']
        simp_rw [hterm, ← Finset.mul_sum]
        rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum, huc_sq, hvc_sq]
        push_cast
        rfl
      simp only [Matrix.of_apply]
      rw [hsum, Complex.ofReal_re]
      dsimp only [c]
      field_simp [hu, hv]
  · rintro _ ⟨Δ, hΔ, rfl⟩
    have hΔc : ‖Δ‖ ≤ Real.sqrt 2 / 2 * δ :=
      (frobenius_norm_le_sqrt_two_div_two_iff Δ).mpr hΔ
    have habs := (abs_le.mp (abs_bilinearForm_realMat_le u Δ v)).1
    have hmul :
        ‖Δ‖ * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ ≤
          (Real.sqrt 2 / 2 * δ) * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
      have h1 : ‖Δ‖ * ‖WithLp.toLp 2 u‖ ≤ (Real.sqrt 2 / 2 * δ) * ‖WithLp.toLp 2 u‖ :=
        mul_le_mul_of_nonneg_right hΔc (norm_nonneg _)
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    linarith

/-- Sharp infimum over structured realified perturbations
$\|\mathcal{T}(\bm{\Delta})\|_F \le \delta$ equals
$-\frac{\sqrt{2}}{2}\delta \|\mathbf{v}\|_2 \|\mathbf{u}\|_2$. -/
theorem sInf_bilinearForm_structuredFrobBall_eq {N M : Type*} [Fintype N] [Fintype M]
    {δ : ℝ} (hδ : 0 ≤ δ) (u : N ⊕ N → ℝ) (v : M ⊕ M → ℝ) :
    sInf ((fun Δ : Matrix N M ℂ ↦ bilinearForm u (realMat Δ) v) '' {Δ | ‖realMat Δ‖ ≤ δ}) =
      -(Real.sqrt 2 / 2) * δ * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 u‖ :=
  (isLeast_bilinearForm_structuredFrobBall hδ u v).csInf_eq

/-- **Erratum 1 witness** (Section II.C–II.D, line 280 & Eq. (19) line 307):
under the structured definition $\bar{\bm{\Delta}} = \mathcal{T}(\bm{\Delta})$ with
$\|\bar{\bm{\Delta}}\|_F \le \delta$, whenever $\delta > 0$, $\mathbf{u} \ne 0$, and
$\mathbf{v} \ne 0$, the exact infimum
$-\frac{\sqrt{2}}{2}\delta \|\mathbf{v}\|_2 \|\mathbf{u}\|_2$ is strictly greater than
Eq. (19)'s unstructured value $-\delta \|\mathbf{v}\|_2 \|\mathbf{u}\|_2$. -/
theorem erratum1_structured_inf_gt_unstructured {N M : Type*} [Fintype N] [Fintype M]
    {δ : ℝ} (hδ : 0 < δ) {u : N ⊕ N → ℝ} (hu : u ≠ 0) {v : M ⊕ M → ℝ} (hv : v ≠ 0) :
    -δ * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 u‖ <
      sInf ((fun Δ : Matrix N M ℂ ↦ bilinearForm u (realMat Δ) v) '' {Δ | ‖realMat Δ‖ ≤ δ}) := by
  rw [sInf_bilinearForm_structuredFrobBall_eq hδ.le]
  have hu_pos : 0 < ‖WithLp.toLp 2 u‖ :=
    norm_pos_iff.mpr (fun h ↦ hu (congrArg WithLp.ofLp h))
  have hv_pos : 0 < ‖WithLp.toLp 2 v‖ :=
    norm_pos_iff.mpr (fun h ↦ hv (congrArg WithLp.ofLp h))
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hfactor : Real.sqrt 2 / 2 < 1 := by linarith
  have hprod : 0 < δ * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 u‖ := by positivity
  nlinarith

/-- Concrete $1 \times 1$ counterexample witnessing Erratum 1: for $N = M = \mathrm{Unit}$,
$\delta = 1$, $\mathbf{u} = \mathbf{v} = [1, 0]^T$, the structured infimum over
$\|\mathcal{T}(\bm{\Delta})\|_F \le 1$ is $-\frac{\sqrt{2}}{2} \ne -1$. -/
theorem erratum1_counterexample_unit :
    sInf ((fun Δ : Matrix Unit Unit ℂ ↦ bilinearForm (vec2 1 0) (realMat Δ) (vec2 1 0)) ''
        {Δ | ‖realMat Δ‖ ≤ 1}) ≠
      -(1 : ℝ) * ‖WithLp.toLp 2 (vec2 1 0)‖ * ‖WithLp.toLp 2 (vec2 1 0)‖ := by
  have hne : vec2 1 0 ≠ 0 := by
    intro h
    have h1 := congrFun h (Sum.inl ())
    simp [vec2_inl] at h1
  exact ne_of_gt (erratum1_structured_inf_gt_unstructured zero_lt_one hne hne)

end Papers.arxiv_2108_13782
