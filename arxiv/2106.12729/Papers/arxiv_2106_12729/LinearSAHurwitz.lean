module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaiwei Chen, Siva Theja Maguluri, Sanjay
   Shakkottai, Karthikeyan Shanmugam, "Finite-Sample Analysis of Off-Policy TD-Learning via
   Generalized Bellman Operators", arXiv:2106.12729 (v1), https://arxiv.org/abs/2106.12729.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Papers.arxiv_2106_12729.MarkovianSA
public import Papers.arxiv_2106_12729.MatrixMixing

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Linear Stochastic Approximation, Lyapunov Inequality, and Hurwitz Equivalence

Appendix B formalization for `arXiv:2106.12729v1` (*Finite-Sample Analysis of Off-Policy
TD-Learning via Generalized Bellman Operators*), connecting the paper's substochastic-matrix
weighted-$\ell_p$ framework to general Markovian linear stochastic approximation and
Hurwitz-stable linear systems under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_12729.linearSAOp`, `Papers.arxiv_2106_12729.linearSAAlg`,
  `Papers.arxiv_2106_12729.expectedMatrix`, `Papers.arxiv_2106_12729.expectedVec`,
  `Papers.arxiv_2106_12729.expectedSAOp_linearSAOp`,
  `Papers.arxiv_2106_12729.isUnit_one_sub_of_isSubstochasticWithModulus`,
  `Papers.arxiv_2106_12729.contractingWith_linearAffOp`,
  `Papers.arxiv_2106_12729.existsUnique_fixedPoint_linearAffOp`: linear SA update operator,
  recursion matching Algorithm `algo:linear_sa`, stationary affine operator
  $\bar{F}(x) = \bar{A} x + \bar{b}$, $\ell_\infty$-contraction, invertibility of $I - \bar{A}$,
  and existence/uniqueness of $x^*$ solving $(\bar{A} - I)x^* + \bar{b} = 0$.
* `Papers.arxiv_2106_12729.linearSA_weightedLp_sq_bound`,
  `Papers.arxiv_2106_12729.linearSA_unweightedLp_sq_bound`,
  `Papers.arxiv_2106_12729.linearSA_linfty_sq_bound`: finite-sample weighted-$\ell_p$,
  unweighted-$\ell_p$, and $\ell_\infty$ mean-square bounds for linear SA (`thm:linear_SA` and its
  two corollaries), covering both `Fintype.card d = 1` ($p = 2$) and `2 ≤ Fintype.card d`
  ($p = 4\log(1/\mu_{\min})$).
* `Papers.arxiv_2106_12729.isSubstochasticWithModulus_lyapunov_ineq`,
  `Papers.arxiv_2106_12729.isSubstochasticWithModulus_lyapunov_ineq_irreducible`: Loewner
  matrix Lyapunov inequality $(\bar{A} - I)^\top N + N(\bar{A} - I) + \omega' N \preceq 0$ for
  $N = \mathrm{diag}(\mu)$ unconditionally (`eq:Lyapunov_inequality`) and with strictly positive
  weights in the irreducible $\theta = 1$ specialization.
* `Papers.arxiv_2106_12729.isHurwitzStable_sub_one_of_isSubstochasticWithModulus`,
  `Papers.arxiv_2106_12729.exists_innerProduct_contraction_of_isHurwitzStable`: two-part
  Hurwitz/substochastic equivalence lemma via spectral eigenvector bounds and the continuous
  controllability Gramian Lyapunov solution $M'^\top G + G M' = -I$.

## Source correspondence

Corresponds to `appendix.tex` (`arXiv:2106.12729v1`), Appendix B
(`appendix.tex:307-373`):
* Linear SA recursion & stationary operator (`\label{algo:linear_sa}`, `appendix.tex:310-314`):
  `linearSAOp`, `linearSAAlg`, `expectedSAOp_linearSAOp`, `contractingWith_linearAffOp`,
  `existsUnique_fixedPoint_linearAffOp`.
* Theorem (`\label{thm:linear_SA}`, `appendix.tex:316-329`): `linearSA_weightedLp_sq_bound`.
* Unweighted $\ell_p$ and $\ell_\infty$ corollaries (`appendix.tex:332-345`):
  `linearSA_unweightedLp_sq_bound`, `linearSA_linfty_sq_bound`.
* Lyapunov matrix inequality (`\label{eq:Lyapunov_inequality}`, `appendix.tex:353-360`):
  `isSubstochasticWithModulus_lyapunov_ineq`,
  `isSubstochasticWithModulus_lyapunov_ineq_irreducible`.
* Hurwitz/substochastic equivalence lemma (`appendix.tex:364-372`):
  `isHurwitzStable_sub_one_of_isSubstochasticWithModulus`,
  `exists_innerProduct_contraction_of_isHurwitzStable`.

## Formalization Notes

In `appendix.tex:316-337` (`\label{thm:linear_SA}` and its unweighted $\ell_p$ corollary), the
application of Theorem 2.1 omits the lower bound $2 \le p$ required for
$(p - 1)$-smoothness of $\frac{1}{2}\|\cdot\|_{\mu, p}^2$ and the explicit lag guard
$1 \le t_\alpha(\mathcal{MC}_Y)$ needed for $\alpha t_\alpha \le \cdots$ to control $\alpha$.
Both `2 ≤ p` and `1 ≤ M_Y.mixingTime κ_Y α` are enforced explicitly here (see
`README.md#formalization-notes`). Additionally, in `linearSA_linfty_sq_bound`, the choice
$p = 4\log(1/\mu_{\min})$ collapses to $0$ when $|\mathcal{S}|$ / $d = 1$ ($\mu_{\min} = 1$), so
the $d = 1$ case is handled cleanly via $p = 2$.
-/

public section

namespace Papers.arxiv_2106_12729

open scoped BigOperators Matrix NNReal ENNReal Matrix.Norms.Operator
open Filter Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### 1. Linear SA recursion, stationary operator, and fixed-point uniqueness -/

section LinearSAOperators

variable {d 𝓨 : Type*}

/-- Sample-based linear SA operator $F(x, y) = \tilde{A}(y) x + \tilde{b}(y)$ so that
$x + \alpha (F(x, y) - x) = x + \alpha ((\tilde{A}(y) - I) x + \tilde{b}(y))$. -/
def linearSAOp [Fintype d] (A_tilde : 𝓨 → Matrix d d ℝ) (b_tilde : 𝓨 → d → ℝ)
    (x : d → ℝ) (y : 𝓨) : d → ℝ :=
  A_tilde y *ᵥ x + b_tilde y

/-- Definitional unfolding of `linearSAOp`. -/
lemma linearSAOp_def [Fintype d] (A_tilde : 𝓨 → Matrix d d ℝ) (b_tilde : 𝓨 → d → ℝ)
    (x : d → ℝ) (y : 𝓨) :
    linearSAOp A_tilde b_tilde x y = A_tilde y *ᵥ x + b_tilde y := by rfl

/-- Coordinatewise evaluation of `linearSAOp`. -/
@[simp, grind =]
lemma linearSAOp_apply [Fintype d] (A_tilde : 𝓨 → Matrix d d ℝ) (b_tilde : 𝓨 → d → ℝ)
    (x : d → ℝ) (y : 𝓨) (i : d) :
    linearSAOp A_tilde b_tilde x y i = (A_tilde y *ᵥ x) i + b_tilde y i := by rfl

/-- Difference formula $F(x_1, y) - F(x_2, y) = \tilde{A}(y)(x_1 - x_2)$. -/
lemma linearSAOp_sub [Fintype d] (A_tilde : 𝓨 → Matrix d d ℝ) (b_tilde : 𝓨 → d → ℝ)
    (x₁ x₂ : d → ℝ) (y : 𝓨) :
    linearSAOp A_tilde b_tilde x₁ y - linearSAOp A_tilde b_tilde x₂ y =
      A_tilde y *ᵥ (x₁ - x₂) := by
  simp only [linearSAOp_def, add_sub_add_right_eq_sub, Matrix.mulVec_sub]

/-- Evaluation at zero: $F(0, y) = \tilde{b}(y)$. -/
@[simp, grind =]
lemma linearSAOp_zero [Fintype d] (A_tilde : 𝓨 → Matrix d d ℝ) (b_tilde : 𝓨 → d → ℝ)
    (y : 𝓨) :
    linearSAOp A_tilde b_tilde 0 y = b_tilde y := by
  simp [linearSAOp_def]

/-- Linear stochastic approximation algorithm (`algo:linear_sa`):
$x_{k+1} = x_k + \alpha_k ((\tilde{A}(Y_k) - I) x_k + \tilde{b}(Y_k))$. -/
def linearSAAlg [Fintype d] [DecidableEq d] (A_tilde : 𝓨 → Matrix d d ℝ) (b_tilde : 𝓨 → d → ℝ)
    (α : ℕ → ℝ) (x₀ : d → ℝ) (Y : ℕ → 𝓨) : ℕ → d → ℝ
  | 0 => x₀
  | k + 1 =>
      let xk := linearSAAlg A_tilde b_tilde α x₀ Y k
      xk + α k • ((A_tilde (Y k) - 1) *ᵥ xk + b_tilde (Y k))

/-- Initial value of `linearSAAlg`. -/
@[simp, grind =]
lemma linearSAAlg_zero [Fintype d] [DecidableEq d] (A_tilde : 𝓨 → Matrix d d ℝ)
    (b_tilde : 𝓨 → d → ℝ) (α : ℕ → ℝ) (x₀ : d → ℝ) (Y : ℕ → 𝓨) :
    linearSAAlg A_tilde b_tilde α x₀ Y 0 = x₀ := by rfl

/-- One-step update equation of `linearSAAlg`. -/
lemma linearSAAlg_succ [Fintype d] [DecidableEq d] (A_tilde : 𝓨 → Matrix d d ℝ)
    (b_tilde : 𝓨 → d → ℝ) (α : ℕ → ℝ) (x₀ : d → ℝ) (Y : ℕ → 𝓨) (k : ℕ) :
    linearSAAlg A_tilde b_tilde α x₀ Y (k + 1) =
      linearSAAlg A_tilde b_tilde α x₀ Y k +
        α k • ((A_tilde (Y k) - 1) *ᵥ linearSAAlg A_tilde b_tilde α x₀ Y k +
          b_tilde (Y k)) := by
  rfl

/-- Constant-stepsize `linearSAAlg` agrees identically with `saIter (linearSAOp A_tilde b_tilde)`.
-/
lemma linearSAAlg_const_eq_saIter [Fintype d] [DecidableEq d] (A_tilde : 𝓨 → Matrix d d ℝ)
    (b_tilde : 𝓨 → d → ℝ) (α : ℝ) (x₀ : d → ℝ) (Y : ℕ → 𝓨) (k : ℕ) :
    linearSAAlg A_tilde b_tilde (fun _ ↦ α) x₀ Y k =
      saIter (linearSAOp A_tilde b_tilde) α x₀ Y k := by
  induction k with
  | zero => rw [linearSAAlg_zero, saIter_zero]
  | succ k ih =>
      rw [linearSAAlg_succ, saIter_succ, ih]
      congr 2
      rw [linearSAOp_def, Matrix.sub_mulVec, Matrix.one_mulVec]; abel

/-- Stationary matrix expectation $\bar{A} = \sum_{y \in \mathcal{Y}} \kappa(y) \tilde{A}(y)$. -/
def expectedMatrix [Fintype 𝓨] (κ : 𝓨 → ℝ) (A_tilde : 𝓨 → Matrix d d ℝ) : Matrix d d ℝ :=
  ∑ y : 𝓨, κ y • A_tilde y

/-- Definitional unfolding of `expectedMatrix`. -/
lemma expectedMatrix_def [Fintype 𝓨] (κ : 𝓨 → ℝ) (A_tilde : 𝓨 → Matrix d d ℝ) :
    expectedMatrix κ A_tilde = ∑ y : 𝓨, κ y • A_tilde y := by rfl

/-- Entrywise evaluation of `expectedMatrix`. -/
@[simp, grind =]
lemma expectedMatrix_apply [Fintype 𝓨] (κ : 𝓨 → ℝ) (A_tilde : 𝓨 → Matrix d d ℝ) (i j : d) :
    expectedMatrix κ A_tilde i j = ∑ y : 𝓨, κ y * A_tilde y i j := by
  simp [expectedMatrix_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Stationary vector expectation $\bar{b} = \sum_{y \in \mathcal{Y}} \kappa(y) \tilde{b}(y)$. -/
def expectedVec [Fintype 𝓨] (κ : 𝓨 → ℝ) (b_tilde : 𝓨 → d → ℝ) : d → ℝ :=
  ∑ y : 𝓨, κ y • b_tilde y

/-- Definitional unfolding of `expectedVec`. -/
lemma expectedVec_def [Fintype 𝓨] (κ : 𝓨 → ℝ) (b_tilde : 𝓨 → d → ℝ) :
    expectedVec κ b_tilde = ∑ y : 𝓨, κ y • b_tilde y := by rfl

/-- Coordinatewise evaluation of `expectedVec`. -/
@[simp, grind =]
lemma expectedVec_apply [Fintype 𝓨] (κ : 𝓨 → ℝ) (b_tilde : 𝓨 → d → ℝ) (i : d) :
    expectedVec κ b_tilde i = ∑ y : 𝓨, κ y * b_tilde y i := by
  simp [expectedVec_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The stationary expected SA operator of `linearSAOp` equals the affine map
$x \mapsto \bar{A} x + \bar{b}$. -/
theorem expectedSAOp_linearSAOp [Fintype d] [Fintype 𝓨] (κ : 𝓨 → ℝ)
    (A_tilde : 𝓨 → Matrix d d ℝ) (b_tilde : 𝓨 → d → ℝ) (x : d → ℝ) :
    expectedSAOp κ (linearSAOp A_tilde b_tilde) x =
      expectedMatrix κ A_tilde *ᵥ x + expectedVec κ b_tilde := by
  ext i
  simp only [expectedSAOp_apply, linearSAOp_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
    expectedMatrix_apply, expectedVec_apply, Finset.sum_mul]
  simp_rw [mul_add, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_add_distrib, Finset.sum_comm]

/-- Fixed-point equation equivalence $\bar{A} x + \bar{b} = x \iff (\bar{A} - I) x + \bar{b} = 0$.
-/
private lemma linearAffOp_fixedPt_iff_sub_one_mulVec_add_eq_zero [Fintype d] [DecidableEq d]
    (A_bar : Matrix d d ℝ) (b_bar x : d → ℝ) :
    A_bar *ᵥ x + b_bar = x ↔ (A_bar - 1) *ᵥ x + b_bar = 0 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_add_eq_add_sub, sub_eq_zero, eq_comm]

/-- When $\bar{A}$ is substochastic with modulus $\omega' > 0$, $I - \bar{A}$ is invertible. -/
theorem isUnit_one_sub_of_isSubstochasticWithModulus [Fintype d] [DecidableEq d]
    {A_bar : Matrix d d ℝ} {ω' : ℝ} (hω' : 0 < ω')
    (hA : IsSubstochasticWithModulus A_bar ω') :
    IsUnit ((1 : Matrix d d ℝ) - A_bar) := by
  refine Matrix.isUnit_one_sub_of_perronRoot_lt_one
    (Matrix.perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one hA.isRowSubstochastic fun i ↦ ?_)
  exact ⟨1, Nat.one_pos, by rw [pow_one]; exact (hA.row_sum_le i).trans_lt (by linarith)⟩

/-- When $\bar{A}$ is substochastic with modulus $\omega' > 0$, $x \mapsto \bar{A} x + \bar{b}$
is a `ContractingWith` map in the $\ell_\infty$ norm with factor $1 - \omega'$. -/
theorem contractingWith_linearAffOp [Fintype d] {A_bar : Matrix d d ℝ} {ω' : ℝ}
    (hω' : 0 < ω') (hA : IsSubstochasticWithModulus A_bar ω') (b_bar : d → ℝ) :
    ContractingWith ⟨1 - ω', sub_nonneg.mpr hA.beta_le_one⟩
      (fun x : d → ℝ ↦ A_bar *ᵥ x + b_bar) := by
  refine ⟨by exact_mod_cast sub_lt_self 1 hω', LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← Matrix.mulVec_sub]
  exact linfty_norm_mulVec_le_of_isSubstochasticWithModulus hA (x₁ - x₂)

/-- Existence and uniqueness of the fixed point $x^*$ of $x \mapsto \bar{A} x + \bar{b}$ when
$\bar{A}$ is substochastic with positive modulus $\omega' > 0$. -/
theorem existsUnique_fixedPoint_linearAffOp [Fintype d] {A_bar : Matrix d d ℝ} {ω' : ℝ}
    (hω' : 0 < ω') (hA : IsSubstochasticWithModulus A_bar ω') (b_bar : d → ℝ) :
    ∃! xStar : d → ℝ, A_bar *ᵥ xStar + b_bar = xStar :=
  let hc := contractingWith_linearAffOp hω' hA b_bar
  ⟨hc.fixedPoint _, hc.fixedPoint_isFixedPt, fun _ hx ↦ hc.fixedPoint_unique hx⟩

/-- Existence and uniqueness of the solution $x^*$ to $(\bar{A} - I)x^* + \bar{b} = 0$ when
$\bar{A}$ is substochastic with positive modulus $\omega' > 0$. -/
theorem existsUnique_eq_zero_sub_one_mulVec_add [Fintype d] [DecidableEq d]
    {A_bar : Matrix d d ℝ} {ω' : ℝ} (hω' : 0 < ω') (hA : IsSubstochasticWithModulus A_bar ω')
    (b_bar : d → ℝ) :
    ∃! xStar : d → ℝ, (A_bar - 1) *ᵥ xStar + b_bar = 0 := by
  simpa only [← linearAffOp_fixedPt_iff_sub_one_mulVec_add_eq_zero] using
    existsUnique_fixedPoint_linearAffOp hω' hA b_bar

end LinearSAOperators

/-! ### 2. Finite-sample linear SA bounds (`thm:linear_SA` and corollaries) -/

section LinearSABounds

private lemma weightedLpNorm_le_norm {d : Type*} [Fintype d] {μ : d → ℝ} (hμ : IsProbDist μ)
    {p : ℝ} (hp : 1 ≤ p) (v : d → ℝ) :
    weightedLpNorm μ v (ENNReal.ofReal p) ≤ ‖v‖ := by
  have hp0 : 0 < p := by linarith
  have hsum : ∑ i : d, μ i * |v i| ^ p ≤ ‖v‖ ^ p := by
    calc ∑ i : d, μ i * |v i| ^ p
        ≤ ∑ i : d, μ i * ‖v‖ ^ p := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) ((Real.norm_eq_abs _).symm.trans_le
            (norm_le_pi_norm v i)) hp0.le) (hμ.nonneg i)
      _ = ‖v‖ ^ p := by rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul]
  have hsnn : 0 ≤ ∑ i : d, μ i * |v i| ^ p :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ.nonneg i) (Real.rpow_nonneg (abs_nonneg _) _)
  rw [weightedLpNorm_of_ne_zero_ne_top _ _ (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le]
  refine (Real.rpow_le_rpow hsnn hsum (by positivity)).trans_eq ?_
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]

private lemma unweighted_weightedLpNorm_le_weighted {d : Type*} [Fintype d] [Nonempty d]
    {μ : d → ℝ} (hμ_nn : ∀ i : d, 0 ≤ μ i) {p : ℝ} (hp : 1 ≤ p) (v : d → ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty μ) ^ (1 / p) *
        weightedLpNorm (fun _ : d ↦ (1 : ℝ)) v (ENNReal.ofReal p) ≤
      weightedLpNorm μ v (ENNReal.ofReal p) := by
  let μmin : ℝ := Finset.univ.inf' Finset.univ_nonempty μ
  have hp0 : 0 < p := by linarith
  have hμmin_nn : 0 ≤ μmin :=
    (Finset.le_inf'_iff Finset.univ_nonempty μ).mpr fun i _ ↦ hμ_nn i
  have hsum : μmin * ∑ i : d, 1 * |v i| ^ p ≤ ∑ i : d, μ i * |v i| ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (Finset.inf'_le μ (Finset.mem_univ i))
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hsum1_nn : 0 ≤ ∑ i : d, (1 : ℝ) * |v i| ^ p :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg _) _)
  have hrpow := Real.rpow_le_rpow (mul_nonneg hμmin_nn hsum1_nn) hsum (by positivity : 0 ≤ 1 / p)
  rw [Real.mul_rpow hμmin_nn hsum1_nn] at hrpow
  rwa [weightedLpNorm_of_ne_zero_ne_top _ _ (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top,
    weightedLpNorm_of_ne_zero_ne_top μ _ (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le]

private lemma norm_le_unweighted_weightedLpNorm {d : Type*} [Fintype d] {p : ℝ} (hp : 1 ≤ p)
    (v : d → ℝ) :
    ‖v‖ ≤ weightedLpNorm (fun _ : d ↦ (1 : ℝ)) v (ENNReal.ofReal p) := by
  have hp0 : 0 < p := by linarith
  rw [weightedLpNorm_of_ne_zero_ne_top _ _ (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le]
  have hnn : 0 ≤ ∑ j : d, (1 : ℝ) * |v j| ^ p :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg _) _)
  refine (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hnn _)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  have hsingle : |v i| ^ p ≤ ∑ j : d, (1 : ℝ) * |v j| ^ p := by
    simpa only [one_mul] using Finset.single_le_sum
      (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (v j)) p) (Finset.mem_univ i)
  calc |v i| = (|v i| ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ ≤ (∑ j : d, (1 : ℝ) * |v j| ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hsingle (by positivity)

private lemma mul_norm_le_weightedLpNorm {d : Type*} [Fintype d] [Nonempty d]
    {μ : d → ℝ} (hμ_nn : ∀ i : d, 0 ≤ μ i) {p : ℝ} (hp : 1 ≤ p) (v : d → ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty μ) ^ (1 / p) * ‖v‖ ≤
      weightedLpNorm μ v (ENNReal.ofReal p) := by
  have hμmin_nn : 0 ≤ Finset.univ.inf' Finset.univ_nonempty μ :=
    (Finset.le_inf'_iff Finset.univ_nonempty μ).mpr fun i _ ↦ hμ_nn i
  exact (mul_le_mul_of_nonneg_left (norm_le_unweighted_weightedLpNorm hp v)
    (Real.rpow_nonneg hμmin_nn _)).trans (unweighted_weightedLpNorm_le_weighted hμ_nn hp v)

private lemma inf_probDist_le_inv_card {d : Type*} [Fintype d] [Nonempty d] {μ : d → ℝ}
    (hμ : IsProbDist μ) :
    Finset.univ.inf' Finset.univ_nonempty μ ≤ (Fintype.card d : ℝ)⁻¹ := by
  have hsum : (Fintype.card d : ℝ) * Finset.univ.inf' Finset.univ_nonempty μ ≤ 1 := by
    calc (Fintype.card d : ℝ) * Finset.univ.inf' Finset.univ_nonempty μ
        = ∑ _i : d, Finset.univ.inf' Finset.univ_nonempty μ := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : d, μ i := Finset.sum_le_sum fun i _ ↦ Finset.inf'_le μ (Finset.mem_univ i)
      _ = 1 := hμ.sum_eq_one
  rw [← one_div]
  exact (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr (by linarith)

private lemma linearSA_mixingTime_tv_le {𝓨 : Type*} [Fintype 𝓨] [DecidableEq 𝓨]
    {M_Y : Matrix 𝓨 𝓨 ℝ} {κ_Y : 𝓨 → ℝ} {C' σ' α : ℝ}
    (hC' : 0 < C') (hσ' : σ' ∈ Set.Ioo (0 : ℝ) 1)
    (hTv_geom : ∀ k : ℕ, M_Y.maxTvDist κ_Y k ≤ C' * σ' ^ k) (hα_pos : 0 < α) :
    M_Y.maxTvDist κ_Y (M_Y.mixingTime κ_Y α) ≤ α := by
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (div_pos hα_pos hC') hσ'.2
  exact Matrix.maxTvDist_mixingTime_le ⟨t, (hTv_geom t).trans
    ((mul_lt_mul_of_pos_left ht hC').trans_eq (mul_div_cancel₀ α hC'.ne')).le⟩

/-- **Theorem (`thm:linear_SA`, `appendix.tex:316-329`)**: finite-sample weighted-$\ell_p$
mean-square bound for the linear SA recursion `linearSAAlg` (`algo:linear_sa`), guarded by
`2 ≤ p` and `1 ≤ M_Y.mixingTime κ_Y α`. -/
theorem linearSA_weightedLp_sq_bound {Ω 𝓨 d : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype 𝓨] [DecidableEq 𝓨] [MeasurableSpace 𝓨] [MeasurableSingletonClass 𝓨]
    [Fintype d] [DecidableEq d] [Nonempty d]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob]
    {Y : ℕ → Ω → 𝓨} {M_Y : Matrix 𝓨 𝓨 ℝ} (hM : IsStochasticMatrix M_Y)
    (hMC : IsMarkovChain ℱ Y (stochasticMatrixKernel M_Y hM.nonneg hM.row_sum) Prob)
    {κ_Y : 𝓨 → ℝ} (hκ : IsProbDist κ_Y)
    {C' σ' : ℝ} (hC' : 0 < C') (hσ' : σ' ∈ Set.Ioo (0 : ℝ) 1)
    (hTv_geom : ∀ k : ℕ, M_Y.maxTvDist κ_Y k ≤ C' * σ' ^ k)
    (A_tilde : 𝓨 → Matrix d d ℝ) (b_tilde : 𝓨 → d → ℝ)
    {Amax bmax : ℝ} (hAmax_pos : 0 < Amax) (hbmax_pos : 0 < bmax)
    (hAmax : ∀ y : 𝓨, ‖A_tilde y‖ ≤ Amax) (hBmax : ∀ y : 𝓨, ‖b_tilde y‖ ≤ bmax)
    {ω' : ℝ} (hω' : ω' ∈ Set.Ioo (0 : ℝ) 1)
    (hAbar : IsSubstochasticWithModulus (expectedMatrix κ_Y A_tilde) ω')
    {xStar : d → ℝ}
    (hxStar : (expectedMatrix κ_Y A_tilde - 1) *ᵥ xStar + expectedVec κ_Y b_tilde = 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ μ : d → ℝ, IsProbDist μ ∧
      (ω' * (1 - θ) / ((1 - θ * ω') * (Fintype.card d : ℝ)) ≤
        Finset.univ.inf' Finset.univ_nonempty μ) ∧
      ∀ {p α : ℝ}, 2 ≤ p → 0 < α → 1 ≤ M_Y.mixingTime κ_Y α →
        let μmin := Finset.univ.inf' Finset.univ_nonempty μ
        α * (M_Y.mixingTime κ_Y α : ℝ) ≤
          θ * ω' * μmin ^ (2 / p) / (228 * p * (Amax + 1) ^ 2) →
        ∀ (x₀ : d → ℝ) {k : ℕ}, M_Y.mixingTime κ_Y α ≤ k →
          ∫ ω, (weightedLpNorm μ
              (linearSAAlg A_tilde b_tilde (fun _ ↦ α) x₀ (fun j ↦ Y j ω) k - xStar)
              (ENNReal.ofReal p)) ^ 2 ∂Prob ≤
            (weightedLpNorm μ (x₀ - xStar) (ENNReal.ofReal p) +
              weightedLpNorm μ x₀ (ENNReal.ofReal p) +
              bmax * μmin ^ (1 / p) / (Amax + 1)) ^ 2 *
                (1 - θ * ω' * α) ^ (k - M_Y.mixingTime κ_Y α) +
              (228 * p * (weightedLpNorm μ xStar (ENNReal.ofReal p) +
                bmax * μmin ^ (1 / p) / (Amax + 1)) ^ 2 * (Amax + 1) ^ 2 /
                (μmin ^ (2 / p) * θ * ω')) * α * (M_Y.mixingTime κ_Y α : ℝ) := by
  have : Nonempty 𝓨 := hκ.nonempty
  obtain ⟨μ, hμ_prob, hμ_lb, hcontr_all⟩ := matrix_contraction_general_uniform hω' hAbar hθ
  let μmin : ℝ := Finset.univ.inf' Finset.univ_nonempty μ
  have hμmin_lb : ω' * (1 - θ) / ((1 - θ * ω') * (Fintype.card d : ℝ)) ≤ μmin :=
    (Finset.le_inf'_iff Finset.univ_nonempty μ).mpr fun i _ ↦ hμ_lb i
  have hμmin_pos : 0 < μmin := lt_of_lt_of_le (div_pos (mul_pos hω'.1 (sub_pos.mpr hθ.2))
    (mul_pos (by nlinarith [hω'.1, hω'.2, hθ.1, hθ.2])
      (Nat.cast_pos.mpr Fintype.card_pos))) hμmin_lb
  have hμmin_le_one : μmin ≤ 1 := (inf_probDist_le_inv_card hμ_prob).trans
    (inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos))
  have hμ_pos : ∀ i : d, 0 < μ i :=
    fun i ↦ lt_of_lt_of_le hμmin_pos (Finset.inf'_le μ (mem_univ i))
  refine ⟨μ, hμ_prob, hμmin_lb, fun {p α} hp hα_pos hτ hα_step x₀ {k} hk ↦ ?_⟩
  have hp1 : 1 ≤ p := by linarith
  have hμp_pos : 0 < μmin ^ (1 / p) := Real.rpow_pos_of_pos hμmin_pos _
  have hμp_le_one : μmin ^ (1 / p) ≤ 1 :=
    Real.rpow_le_one hμmin_pos.le hμmin_le_one (by positivity)
  have hμ2p_eq : μmin ^ (2 / p) = (μmin ^ (1 / p)) ^ 2 := by
    rw [← Real.rpow_natCast (μmin ^ (1 / p)) 2, ← Real.rpow_mul hμmin_pos.le]
    congr 1; push_cast; ring
  let a₁ : ℝ := (Amax + 1) / μmin ^ (1 / p) - 1
  have ha₁_add : a₁ + 1 = (Amax + 1) / μmin ^ (1 / p) := by dsimp [a₁]; ring
  have ha₁_nn : 0 ≤ a₁ := by
    have h1 : 1 ≤ (Amax + 1) / μmin ^ (1 / p) := (one_le_div hμp_pos).mpr (by linarith)
    dsimp [a₁]; linarith
  have hLip (x₁ x₂ : d → ℝ) (y : 𝓨) :
      weightedLpNorm μ (linearSAOp A_tilde b_tilde x₁ y - linearSAOp A_tilde b_tilde x₂ y)
          (ENNReal.ofReal p) ≤
        a₁ * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p) := by
    rw [linearSAOp_sub]
    have hnorm := (weightedLpNorm_le_norm hμ_prob hp1 (A_tilde y *ᵥ (x₁ - x₂))).trans
      ((Matrix.linfty_opNorm_mulVec (A_tilde y) (x₁ - x₂)).trans
        (mul_le_mul_of_nonneg_right (hAmax y) (norm_nonneg _)))
    have hinf_le : ‖x₁ - x₂‖ ≤
        (1 / μmin ^ (1 / p)) * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hμp_pos, mul_comm]
      exact mul_norm_le_weightedLpNorm hμ_prob.nonneg hp1 (x₁ - x₂)
    have hA_le : Amax / μmin ^ (1 / p) ≤ a₁ := by
      have hdiv : 1 ≤ 1 / μmin ^ (1 / p) := (one_le_div hμp_pos).mpr hμp_le_one
      have hsub : (Amax + 1) / μmin ^ (1 / p) - Amax / μmin ^ (1 / p) =
          1 / μmin ^ (1 / p) := by ring
      dsimp [a₁]; linarith
    refine hnorm.trans ((mul_le_mul_of_nonneg_left hinf_le hAmax_pos.le).trans ?_)
    rw [← mul_assoc, mul_one_div]
    exact mul_le_mul_of_nonneg_right hA_le (weightedLpNorm_nonneg hμ_prob.nonneg _ _)
  have hb₁_bd (y : 𝓨) :
      weightedLpNorm μ (linearSAOp A_tilde b_tilde 0 y) (ENNReal.ofReal p) ≤ bmax := by
    rw [linearSAOp_zero]; exact (weightedLpNorm_le_norm hμ_prob hp1 (b_tilde y)).trans (hBmax y)
  have hFix : expectedSAOp κ_Y (linearSAOp A_tilde b_tilde) xStar = xStar := by
    rw [expectedSAOp_linearSAOp]
    exact (linearAffOp_fixedPt_iff_sub_one_mulVec_add_eq_zero
      (expectedMatrix κ_Y A_tilde) (expectedVec κ_Y b_tilde) xStar).mpr hxStar
  have hContr (x₁ x₂ : d → ℝ) :
      weightedLpNorm μ (expectedSAOp κ_Y (linearSAOp A_tilde b_tilde) x₁ -
          expectedSAOp κ_Y (linearSAOp A_tilde b_tilde) x₂) (ENNReal.ofReal p) ≤
        (1 - θ * ω') * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p) := by
    rw [expectedSAOp_linearSAOp, expectedSAOp_linearSAOp, add_sub_add_right_eq_sub,
      ← Matrix.mulVec_sub]
    exact (hcontr_all p hp1).2 (x₁ - x₂)
  have hγc : (1 - θ * ω') ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨by nlinarith [hω'.1, hω'.2, hθ.1, hθ.2], by nlinarith [hω'.1, hθ.1]⟩
  have hA1_pos : (0 : ℝ) < Amax + 1 := by linarith
  have hstep_eq : (1 - (1 - θ * ω')) / (228 * p * (a₁ + 1) ^ 2) =
      θ * ω' * μmin ^ (2 / p) / (228 * p * (Amax + 1) ^ 2) := by
    rw [ha₁_add, div_pow, ← hμ2p_eq]; field_simp [hμp_pos.ne', hA1_pos.ne', hμmin_pos.ne']; ring
  have hbound := saIter_weightedLp_sq_bound_with_lag hM hMC hκ hμ_pos hp hτ hγc ha₁_nn
    hbmax_pos.le hLip hb₁_bd hFix hContr (linearSA_mixingTime_tv_le hC' hσ' hTv_geom hα_pos)
    hα_pos (hα_step.trans_eq hstep_eq.symm) x₀ hk
  have hb_ratio : bmax / (a₁ + 1) = bmax * μmin ^ (1 / p) / (Amax + 1) := by
    rw [ha₁_add]; field_simp [hμp_pos.ne', hA1_pos.ne']
  have hvar_eq : (228 * p * ((a₁ + 1) * weightedLpNorm μ xStar (ENNReal.ofReal p) + bmax) ^ 2 /
      (θ * ω')) * α * (M_Y.mixingTime κ_Y α : ℝ) =
      (228 * p * (weightedLpNorm μ xStar (ENNReal.ofReal p) +
        bmax * μmin ^ (1 / p) / (Amax + 1)) ^ 2 * (Amax + 1) ^ 2 /
        (μmin ^ (2 / p) * θ * ω')) * α * (M_Y.mixingTime κ_Y α : ℝ) := by
    rw [ha₁_add, hμ2p_eq]; field_simp [hμp_pos.ne', hA1_pos.ne', hθ.1.ne', hω'.1.ne']
  simp_rw [linearSAAlg_const_eq_saIter]
  rwa [show 1 - (1 - θ * ω') = θ * ω' by ring, hb_ratio, hvar_eq] at hbound

/-- **Corollary 1 (`appendix.tex:332-337`)**: finite-sample unweighted-$\ell_p$ mean-square bound
for `linearSAAlg` under the same hypotheses as `linearSA_weightedLp_sq_bound`. -/
theorem linearSA_unweightedLp_sq_bound {Ω 𝓨 d : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype 𝓨] [DecidableEq 𝓨] [MeasurableSpace 𝓨] [MeasurableSingletonClass 𝓨]
    [Fintype d] [DecidableEq d] [Nonempty d]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob]
    {Y : ℕ → Ω → 𝓨} {M_Y : Matrix 𝓨 𝓨 ℝ} (hM : IsStochasticMatrix M_Y)
    (hMC : IsMarkovChain ℱ Y (stochasticMatrixKernel M_Y hM.nonneg hM.row_sum) Prob)
    {κ_Y : 𝓨 → ℝ} (hκ : IsProbDist κ_Y)
    {C' σ' : ℝ} (hC' : 0 < C') (hσ' : σ' ∈ Set.Ioo (0 : ℝ) 1)
    (hTv_geom : ∀ k : ℕ, M_Y.maxTvDist κ_Y k ≤ C' * σ' ^ k)
    (A_tilde : 𝓨 → Matrix d d ℝ) (b_tilde : 𝓨 → d → ℝ)
    {Amax bmax : ℝ} (hAmax_pos : 0 < Amax) (hbmax_pos : 0 < bmax)
    (hAmax : ∀ y : 𝓨, ‖A_tilde y‖ ≤ Amax) (hBmax : ∀ y : 𝓨, ‖b_tilde y‖ ≤ bmax)
    {ω' : ℝ} (hω' : ω' ∈ Set.Ioo (0 : ℝ) 1)
    (hAbar : IsSubstochasticWithModulus (expectedMatrix κ_Y A_tilde) ω')
    {xStar : d → ℝ}
    (hxStar : (expectedMatrix κ_Y A_tilde - 1) *ᵥ xStar + expectedVec κ_Y b_tilde = 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ μ : d → ℝ, IsProbDist μ ∧
      (ω' * (1 - θ) / ((1 - θ * ω') * (Fintype.card d : ℝ)) ≤
        Finset.univ.inf' Finset.univ_nonempty μ) ∧
      ∀ {p α : ℝ}, 2 ≤ p → 0 < α → 1 ≤ M_Y.mixingTime κ_Y α →
        let μmin := Finset.univ.inf' Finset.univ_nonempty μ
        α * (M_Y.mixingTime κ_Y α : ℝ) ≤
          θ * ω' * μmin ^ (2 / p) / (228 * p * (Amax + 1) ^ 2) →
        ∀ (x₀ : d → ℝ) {k : ℕ}, M_Y.mixingTime κ_Y α ≤ k →
          ∫ ω, (weightedLpNorm (fun _ : d ↦ (1 : ℝ))
              (linearSAAlg A_tilde b_tilde (fun _ ↦ α) x₀ (fun j ↦ Y j ω) k - xStar)
              (ENNReal.ofReal p)) ^ 2 ∂Prob ≤
            ((weightedLpNorm μ (x₀ - xStar) (ENNReal.ofReal p) +
              weightedLpNorm μ x₀ (ENNReal.ofReal p) +
              bmax * μmin ^ (1 / p) / (Amax + 1)) ^ 2 / μmin ^ (2 / p)) *
                (1 - θ * ω' * α) ^ (k - M_Y.mixingTime κ_Y α) +
              (228 * p * (weightedLpNorm μ xStar (ENNReal.ofReal p) +
                bmax * μmin ^ (1 / p) / (Amax + 1)) ^ 2 * (Amax + 1) ^ 2 /
                (μmin ^ (4 / p) * θ * ω')) * α * (M_Y.mixingTime κ_Y α : ℝ) := by
  have : Nonempty 𝓨 := hκ.nonempty
  obtain ⟨μ, hμ_prob, hμmin_lb, hbound⟩ := linearSA_weightedLp_sq_bound hM hMC hκ hC' hσ'
    hTv_geom A_tilde b_tilde hAmax_pos hbmax_pos hAmax hBmax hω' hAbar hxStar hθ
  let μmin : ℝ := Finset.univ.inf' Finset.univ_nonempty μ
  have hμmin_pos : 0 < μmin := lt_of_lt_of_le (div_pos (mul_pos hω'.1 (sub_pos.mpr hθ.2))
    (mul_pos (by nlinarith [hω'.1, hω'.2, hθ.1, hθ.2])
      (Nat.cast_pos.mpr Fintype.card_pos))) hμmin_lb
  refine ⟨μ, hμ_prob, hμmin_lb, fun {p α} hp hα_pos hτ hα_step x₀ {k} hk ↦ ?_⟩
  have hp1 : 1 ≤ p := by linarith
  have hμ2p_pos : 0 < μmin ^ (2 / p) := Real.rpow_pos_of_pos hμmin_pos _
  have hμ2p_eq : μmin ^ (2 / p) = (μmin ^ (1 / p)) ^ 2 := by
    rw [← Real.rpow_natCast (μmin ^ (1 / p)) 2, ← Real.rpow_mul hμmin_pos.le]
    congr 1; push_cast; ring
  have hμ4p_eq : μmin ^ (2 / p) * μmin ^ (2 / p) = μmin ^ (4 / p) := by
    rw [← Real.rpow_add hμmin_pos, show (2 : ℝ) / p + 2 / p = 4 / p by ring]
  let err : Ω → d → ℝ :=
    fun ω ↦ linearSAAlg A_tilde b_tilde (fun _ ↦ α) x₀ (fun j ↦ Y j ω) k - xStar
  have hpt (ω : Ω) : (weightedLpNorm (fun _ : d ↦ (1 : ℝ)) (err ω) (ENNReal.ofReal p)) ^ 2 ≤
      (μmin ^ (2 / p))⁻¹ * (weightedLpNorm μ (err ω) (ENNReal.ofReal p)) ^ 2 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hμmin_pos.le _)
      (weightedLpNorm_nonneg (fun _ ↦ zero_le_one) _ _))
      (unweighted_weightedLpNorm_le_weighted hμ_prob.nonneg hp1 (err ω)) 2
    rw [mul_pow, ← hμ2p_eq] at hsq
    rw [← div_eq_inv_mul, le_div_iff₀ hμ2p_pos, mul_comm]
    exact hsq
  have hint1 : Integrable (fun ω ↦
      (weightedLpNorm (fun _ : d ↦ (1 : ℝ)) (err ω) (ENNReal.ofReal p)) ^ 2) Prob := by
    simpa only [err, linearSAAlg_const_eq_saIter] using integrable_sq_weightedLpNorm_saIter_sub
      (Prob := Prob) hMC.adapted (linearSAOp A_tilde b_tilde) α x₀ xStar (fun _ ↦ 1) p k
  have hintμ : Integrable (fun ω ↦ (weightedLpNorm μ (err ω) (ENNReal.ofReal p)) ^ 2) Prob := by
    simpa only [err, linearSAAlg_const_eq_saIter] using integrable_sq_weightedLpNorm_saIter_sub
      (Prob := Prob) hMC.adapted (linearSAOp A_tilde b_tilde) α x₀ xStar μ p k
  have hint_le :
      ∫ ω, (weightedLpNorm (fun _ : d ↦ (1 : ℝ)) (err ω) (ENNReal.ofReal p)) ^ 2 ∂Prob ≤
        (μmin ^ (2 / p))⁻¹ *
          ∫ ω, (weightedLpNorm μ (err ω) (ENNReal.ofReal p)) ^ 2 ∂Prob := by
    rw [← integral_const_mul]; exact integral_mono hint1 (hintμ.const_mul _) hpt
  have hw := hbound hp hα_pos hτ hα_step x₀ hk
  refine hint_le.trans ((mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hμ2p_pos.le)).trans_eq ?_)
  dsimp only [μmin] at hμ2p_pos hμ4p_eq ⊢
  rw [mul_add]; congr 1
  · rw [inv_mul_eq_div]; ring
  · rw [← hμ4p_eq]; field_simp [hμ2p_pos.ne', hθ.1.ne', hω'.1.ne']

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < (2 : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num; exact Real.exp_one_lt_three.trans (by norm_num)
  have hlt : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rwa [← Real.log_exp (1 / 2 : ℝ), Real.log_lt_log_iff (Real.exp_pos _) zero_lt_two]

/-- **Corollary 2 (`appendix.tex:340-345`)**: finite-sample $\ell_\infty$ mean-square bound for
`linearSAAlg` with convergence rate $(1 - \omega' \alpha / 2)^{k - t_\alpha(\mathcal{MC}_Y)}$,
handling both `Fintype.card d = 1` ($p = 2$) and `2 ≤ Fintype.card d` ($p = 4\log(1/\mu_{\min})$).
-/
theorem linearSA_linfty_sq_bound {Ω 𝓨 d : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype 𝓨] [DecidableEq 𝓨] [MeasurableSpace 𝓨] [MeasurableSingletonClass 𝓨]
    [Fintype d] [DecidableEq d] [Nonempty d]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob]
    {Y : ℕ → Ω → 𝓨} {M_Y : Matrix 𝓨 𝓨 ℝ} (hM : IsStochasticMatrix M_Y)
    (hMC : IsMarkovChain ℱ Y (stochasticMatrixKernel M_Y hM.nonneg hM.row_sum) Prob)
    {κ_Y : 𝓨 → ℝ} (hκ : IsProbDist κ_Y)
    {C' σ' : ℝ} (hC' : 0 < C') (hσ' : σ' ∈ Set.Ioo (0 : ℝ) 1)
    (hTv_geom : ∀ k : ℕ, M_Y.maxTvDist κ_Y k ≤ C' * σ' ^ k)
    (A_tilde : 𝓨 → Matrix d d ℝ) (b_tilde : 𝓨 → d → ℝ)
    {Amax bmax : ℝ} (hAmax_pos : 0 < Amax) (hbmax_pos : 0 < bmax)
    (hAmax : ∀ y : 𝓨, ‖A_tilde y‖ ≤ Amax) (hBmax : ∀ y : 𝓨, ‖b_tilde y‖ ≤ bmax)
    {ω' : ℝ} (hω' : ω' ∈ Set.Ioo (0 : ℝ) 1)
    (hAbar : IsSubstochasticWithModulus (expectedMatrix κ_Y A_tilde) ω')
    {xStar : d → ℝ}
    (hxStar : (expectedMatrix κ_Y A_tilde - 1) *ᵥ xStar + expectedVec κ_Y b_tilde = 0)
    {α : ℝ} (hα_pos : 0 < α) (hτ : 1 ≤ M_Y.mixingTime κ_Y α)
    (hα_step : α * (M_Y.mixingTime κ_Y α : ℝ) ≤
      ω' / (1824 * Real.sqrt (Real.exp 1) * Real.log (2 * (Fintype.card d : ℝ) / ω') *
        (Amax + 1) ^ 2))
    (x₀ : d → ℝ) {k : ℕ} (hk : M_Y.mixingTime κ_Y α ≤ k) :
    ∫ ω, ‖linearSAAlg A_tilde b_tilde (fun _ ↦ α) x₀ (fun j ↦ Y j ω) k - xStar‖ ^ 2 ∂Prob ≤
      (‖x₀ - xStar‖ + ‖x₀‖ + bmax / (Amax + 1)) ^ 2 * Real.sqrt (Real.exp 1) *
          (1 - ω' * α / 2) ^ (k - M_Y.mixingTime κ_Y α) +
        (1824 * Real.exp 1 * Real.log (2 * (Fintype.card d : ℝ) / ω') *
          (‖xStar‖ + bmax / (Amax + 1)) ^ 2 * (Amax + 1) ^ 2 / ω') *
          α * (M_Y.mixingTime κ_Y α : ℝ) := by
  have : Nonempty 𝓨 := hκ.nonempty
  obtain ⟨μ, hμ_prob, hμmin_lb, hbound⟩ := linearSA_unweightedLp_sq_bound hM hMC hκ hC' hσ'
    hTv_geom A_tilde b_tilde hAmax_pos hbmax_pos hAmax hBmax hω' hAbar hxStar
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
  let μmin : ℝ := Finset.univ.inf' Finset.univ_nonempty μ
  have hcard_pos : (0 : ℝ) < Fintype.card d := Nat.cast_pos.mpr Fintype.card_pos
  have hμmin_lb' : ω' / (2 * (Fintype.card d : ℝ)) ≤ μmin := by
    rw [show ω' / (2 * (Fintype.card d : ℝ)) =
      ω' * (1 - (1 / 2 : ℝ)) / (Fintype.card d : ℝ) by ring]
    exact (div_le_div_of_nonneg_left (mul_nonneg hω'.1.le (by norm_num))
      (by nlinarith [hω'.1, hω'.2, hcard_pos])
      (by nlinarith [hω'.1, hcard_pos])).trans hμmin_lb
  have hμmin_pos : 0 < μmin :=
    lt_of_lt_of_le (div_pos hω'.1 (mul_pos zero_lt_two hcard_pos)) hμmin_lb'
  have hμmin_le_inv_card : μmin ≤ (Fintype.card d : ℝ)⁻¹ := inf_probDist_le_inv_card hμ_prob
  have hμmin_le_one : μmin ≤ 1 :=
    hμmin_le_inv_card.trans (inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos))
  have hlog12 : (1 / 2 : ℝ) < Real.log (2 * (Fintype.card d : ℝ) / ω') := by
    refine half_lt_log_two.trans_le (Real.log_le_log zero_lt_two ?_)
    rw [le_div_iff₀ hω'.1]
    have h1 : (1 : ℝ) ≤ Fintype.card d := Nat.one_le_cast.mpr Fintype.card_pos
    nlinarith [hω'.2]
  have hlog_pos : 0 < Real.log (2 * (Fintype.card d : ℝ) / ω') := lt_trans (by norm_num) hlog12
  have hsqrt1 : 1 ≤ Real.sqrt (Real.exp 1) := Real.one_le_sqrt.mpr (Real.one_le_exp zero_le_one)
  have hrate_nn : 0 ≤ 1 - ω' * α / 2 := by
    have hτ1 : (1 : ℝ) ≤ (M_Y.mixingTime κ_Y α : ℝ) := by exact_mod_cast hτ
    have h1 : 1 ≤ 1824 * Real.sqrt (Real.exp 1) * Real.log (2 * (Fintype.card d : ℝ) / ω') *
        (Amax + 1) ^ 2 := by
      have hA1 : 1 ≤ (Amax + 1) ^ 2 := by nlinarith [hAmax_pos]
      have hprod := mul_le_mul hsqrt1 hlog12.le (by positivity) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 1824)]
    have hα_le : α ≤ ω' := by
      have hmul : α * 1 ≤ α * (M_Y.mixingTime κ_Y α : ℝ) :=
        mul_le_mul_of_nonneg_left hτ1 hα_pos.le
      have hdiv := div_le_self hω'.1.le h1
      linarith
    nlinarith [hω'.1, hω'.2]
  have hc12_bound (p : ℝ) (hp : 2 ≤ p) :
      (weightedLpNorm μ (x₀ - xStar) (ENNReal.ofReal p) +
        weightedLpNorm μ x₀ (ENNReal.ofReal p) + bmax * μmin ^ (1 / p) / (Amax + 1)) ^ 2 ≤
        (‖x₀ - xStar‖ + ‖x₀‖ + bmax / (Amax + 1)) ^ 2 ∧
      (weightedLpNorm μ xStar (ENNReal.ofReal p) + bmax * μmin ^ (1 / p) / (Amax + 1)) ^ 2 ≤
        (‖xStar‖ + bmax / (Amax + 1)) ^ 2 := by
    have hp1 : 1 ≤ p := by linarith
    have hμp_le : μmin ^ (1 / p) ≤ 1 := Real.rpow_le_one hμmin_pos.le hμmin_le_one (by positivity)
    have hA1 : 0 < Amax + 1 := by linarith
    have hb_le : bmax * μmin ^ (1 / p) / (Amax + 1) ≤ bmax / (Amax + 1) := by
      gcongr; exact mul_le_of_le_one_right hbmax_pos.le hμp_le
    have hx0s := weightedLpNorm_le_norm hμ_prob hp1 (x₀ - xStar)
    have hx0 := weightedLpNorm_le_norm hμ_prob hp1 x₀
    have hxs := weightedLpNorm_le_norm hμ_prob hp1 xStar
    have hwl := weightedLpNorm_nonneg hμ_prob.nonneg
    have := hwl (x₀ - xStar) (ENNReal.ofReal p)
    have := hwl x₀ (ENNReal.ofReal p); have := hwl xStar (ENNReal.ofReal p)
    exact ⟨pow_le_pow_left₀ (by positivity) (by linarith) 2,
      pow_le_pow_left₀ (by positivity) (by linarith) 2⟩
  have hfrom_p (p : ℝ) (hp : 2 ≤ p)
      (hstep : α * (M_Y.mixingTime κ_Y α : ℝ) ≤
        (1 / 2 : ℝ) * ω' * μmin ^ (2 / p) / (228 * p * (Amax + 1) ^ 2))
      (hfac1 : (μmin ^ (2 / p))⁻¹ ≤ Real.sqrt (Real.exp 1))
      (hfac2 : 228 * p / (μmin ^ (4 / p) * ((1 / 2 : ℝ) * ω')) ≤
        1824 * Real.exp 1 * Real.log (2 * (Fintype.card d : ℝ) / ω') / ω') :
      ∫ ω, ‖linearSAAlg A_tilde b_tilde (fun _ ↦ α) x₀ (fun j ↦ Y j ω) k - xStar‖ ^ 2 ∂Prob ≤
        (‖x₀ - xStar‖ + ‖x₀‖ + bmax / (Amax + 1)) ^ 2 * Real.sqrt (Real.exp 1) *
            (1 - ω' * α / 2) ^ (k - M_Y.mixingTime κ_Y α) +
          (1824 * Real.exp 1 * Real.log (2 * (Fintype.card d : ℝ) / ω') *
            (‖xStar‖ + bmax / (Amax + 1)) ^ 2 * (Amax + 1) ^ 2 / ω') *
            α * (M_Y.mixingTime κ_Y α : ℝ) := by
    have hp1 : 1 ≤ p := by linarith
    let err : Ω → d → ℝ :=
      fun ω ↦ linearSAAlg A_tilde b_tilde (fun _ ↦ α) x₀ (fun j ↦ Y j ω) k - xStar
    have hint_lp : Integrable (fun ω ↦
        (weightedLpNorm (fun _ : d ↦ (1 : ℝ)) (err ω) (ENNReal.ofReal p)) ^ 2) Prob := by
      simpa only [err, linearSAAlg_const_eq_saIter] using integrable_sq_weightedLpNorm_saIter_sub
        (Prob := Prob) hMC.adapted (linearSAOp A_tilde b_tilde) α x₀ xStar (fun _ ↦ 1) p k
    have hint_linf : Integrable (fun ω ↦ ‖err ω‖ ^ 2) Prob := by
      have hsm := ((continuous_pow 2).comp
        (continuous_sub_right xStar).norm).comp_stronglyMeasurable
        ((stronglyMeasurable_saIter hMC.adapted (linearSAOp A_tilde b_tilde) α x₀ k).mono
          (ℱ.le k))
      refine hint_lp.mono' ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
      · simpa only [err, linearSAAlg_const_eq_saIter, Function.comp_apply] using
          hsm.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_unweighted_weightedLpNorm hp1 _) 2
    have hmono : ∫ ω, ‖err ω‖ ^ 2 ∂Prob ≤
        ∫ ω, (weightedLpNorm (fun _ : d ↦ (1 : ℝ)) (err ω) (ENNReal.ofReal p)) ^ 2 ∂Prob :=
      integral_mono hint_linf hint_lp fun ω ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_unweighted_weightedLpNorm hp1 _) 2
    have hlp := hbound hp hα_pos hτ hstep x₀ hk
    obtain ⟨hc1, hc2⟩ := hc12_bound p hp
    have hterm1 :
        ((weightedLpNorm μ (x₀ - xStar) (ENNReal.ofReal p) +
            weightedLpNorm μ x₀ (ENNReal.ofReal p) + bmax * μmin ^ (1 / p) / (Amax + 1)) ^ 2 /
          μmin ^ (2 / p)) * ((1 - (1 / 2 : ℝ) * ω' * α) ^ (k - M_Y.mixingTime κ_Y α)) ≤
        (‖x₀ - xStar‖ + ‖x₀‖ + bmax / (Amax + 1)) ^ 2 * Real.sqrt (Real.exp 1) *
          (1 - ω' * α / 2) ^ (k - M_Y.mixingTime κ_Y α) := by
      rw [show (1 - (1 / 2 : ℝ) * ω' * α) = 1 - ω' * α / 2 by ring, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hc1 hfac1 (by positivity) (by positivity))
        (pow_nonneg hrate_nn _)
    have hterm2 :
        (228 * p * (weightedLpNorm μ xStar (ENNReal.ofReal p) +
            bmax * μmin ^ (1 / p) / (Amax + 1)) ^ 2 * (Amax + 1) ^ 2 /
          (μmin ^ (4 / p) * (1 / 2 : ℝ) * ω')) * α * (M_Y.mixingTime κ_Y α : ℝ) ≤
        (1824 * Real.exp 1 * Real.log (2 * (Fintype.card d : ℝ) / ω') *
            (‖xStar‖ + bmax / (Amax + 1)) ^ 2 * (Amax + 1) ^ 2 / ω') *
          α * (M_Y.mixingTime κ_Y α : ℝ) := by
      rw [show 228 * p * (weightedLpNorm μ xStar (ENNReal.ofReal p) +
            bmax * μmin ^ (1 / p) / (Amax + 1)) ^ 2 * (Amax + 1) ^ 2 /
          (μmin ^ (4 / p) * (1 / 2 : ℝ) * ω') =
          (228 * p / (μmin ^ (4 / p) * ((1 / 2 : ℝ) * ω'))) *
            ((weightedLpNorm μ xStar (ENNReal.ofReal p) +
              bmax * μmin ^ (1 / p) / (Amax + 1)) ^ 2 * (Amax + 1) ^ 2) by ring,
        show 1824 * Real.exp 1 * Real.log (2 * (Fintype.card d : ℝ) / ω') *
            (‖xStar‖ + bmax / (Amax + 1)) ^ 2 * (Amax + 1) ^ 2 / ω' =
          (1824 * Real.exp 1 * Real.log (2 * (Fintype.card d : ℝ) / ω') / ω') *
            ((‖xStar‖ + bmax / (Amax + 1)) ^ 2 * (Amax + 1) ^ 2) by ring]
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ?_ hα_pos.le) (Nat.cast_nonneg _)
      exact mul_le_mul hfac2 (mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)) (by positivity)
        (div_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos 1).le) hlog_pos.le)
          hω'.1.le)
    dsimp only [μmin] at hterm1 hterm2 ⊢
    exact hmono.trans (hlp.trans (add_le_add hterm1 hterm2))
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Fintype.card_pos (α := d))) with hcard1 | hcard2
  · have hμmin_eq_one : μmin = 1 := by
      refine le_antisymm hμmin_le_one ?_
      obtain ⟨i₀⟩ := ‹Nonempty d›
      have hsub : Subsingleton d := Fintype.card_le_one_iff_subsingleton.mp hcard1.symm.le
      have hsum1 : ∑ i : d, μ i = μ i₀ := Finset.sum_eq_single i₀
        (fun i _ hi ↦ absurd (Subsingleton.elim i i₀) hi) (fun h ↦ absurd (mem_univ i₀) h)
      have hinf : μmin = μ i₀ := le_antisymm (Finset.inf'_le _ (mem_univ i₀))
        ((Finset.le_inf'_iff Finset.univ_nonempty μ).mpr fun i _ ↦ by rw [Subsingleton.elim i i₀])
      linarith [hμ_prob.sum_eq_one]
    have hcoeff_cmp : (912 : ℝ) ≤ 1824 * Real.sqrt (Real.exp 1) *
        Real.log (2 * (Fintype.card d : ℝ) / ω') := by
      nlinarith [mul_le_mul hsqrt1 hlog12.le (by positivity) (by positivity)]
    have hstep1 : α * (M_Y.mixingTime κ_Y α : ℝ) ≤
        (1 / 2 : ℝ) * ω' * μmin ^ (2 / (2 : ℝ)) / (228 * 2 * (Amax + 1) ^ 2) := by
      rw [hμmin_eq_one, Real.one_rpow, mul_one]
      refine hα_step.trans ?_
      rw [show (1 / 2 : ℝ) * ω' / (228 * 2 * (Amax + 1) ^ 2) = ω' / (912 * (Amax + 1) ^ 2) by
        field_simp; ring]
      exact div_le_div_of_nonneg_left hω'.1.le (by positivity)
        (mul_le_mul_of_nonneg_right hcoeff_cmp (sq_nonneg _))
    have hfac1 : (μmin ^ (2 / (2 : ℝ)))⁻¹ ≤ Real.sqrt (Real.exp 1) := by
      rw [hμmin_eq_one, Real.one_rpow, inv_one]; exact hsqrt1
    have hfac2 : 228 * (2 : ℝ) / (μmin ^ (4 / (2 : ℝ)) * ((1 / 2 : ℝ) * ω')) ≤
        1824 * Real.exp 1 * Real.log (2 * (Fintype.card d : ℝ) / ω') / ω' := by
      rw [hμmin_eq_one, Real.one_rpow, one_mul,
        show 228 * (2 : ℝ) / ((1 / 2 : ℝ) * ω') = 912 / ω' by ring]
      refine div_le_div_of_nonneg_right (hcoeff_cmp.trans ?_) hω'.1.le
      have hsq : Real.sqrt (Real.exp 1) ≤ Real.exp 1 :=
        Real.sqrt_le_iff.mpr ⟨(Real.exp_pos 1).le, by nlinarith [Real.one_le_exp zero_le_one]⟩
      nlinarith [hlog_pos]
    exact hfrom_p 2 le_rfl hstep1 hfac1 hfac2
  · have hμmin_le_half : μmin ≤ 1 / 2 := hμmin_le_inv_card.trans (by
      rw [← one_div]; exact one_div_le_one_div_of_le zero_lt_two (by exact_mod_cast hcard2))
    have hlog_ge_half : (1 / 2 : ℝ) < Real.log (1 / μmin) := half_lt_log_two.trans_le
      (Real.log_le_log zero_lt_two ((le_div_iff₀ hμmin_pos).mpr (by linarith)))
    let p : ℝ := 4 * Real.log (1 / μmin)
    have hp : 2 ≤ p := by dsimp [p]; linarith
    have hlog_inv : Real.log (1 / μmin) = -Real.log μmin := by rw [one_div, Real.log_inv]
    have hp_ne : Real.log μmin ≠ 0 := by linarith [hlog_ge_half, hlog_inv]
    have hμ2p : μmin ^ (2 / p) = (Real.sqrt (Real.exp 1))⁻¹ := by
      rw [Real.rpow_def_of_pos hμmin_pos,
        show Real.log μmin * (2 / p) = -(1 / 2 : ℝ) by
          dsimp [p]; rw [hlog_inv]; field_simp [hp_ne]; ring,
        Real.exp_neg]
      congr 1; symm
      rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_nat_mul]
      norm_num
    have hμ4p : μmin ^ (4 / p) = (Real.exp 1)⁻¹ := by
      rw [show (4 : ℝ) / p = (2 / p) * 2 by ring, Real.rpow_mul hμmin_pos.le,
        Real.rpow_two, hμ2p, inv_pow, Real.sq_sqrt (Real.exp_pos _).le]
    have hlog_le : Real.log (1 / μmin) ≤ Real.log (2 * (Fintype.card d : ℝ) / ω') := by
      refine Real.log_le_log (one_div_pos.mpr hμmin_pos) ?_
      rw [one_div, inv_le_comm₀ hμmin_pos (div_pos (mul_pos zero_lt_two hcard_pos) hω'.1)]
      exact (inv_div (2 * (Fintype.card d : ℝ)) ω').le.trans hμmin_lb'
    have hstep_p : α * (M_Y.mixingTime κ_Y α : ℝ) ≤
        (1 / 2 : ℝ) * ω' * μmin ^ (2 / p) / (228 * p * (Amax + 1) ^ 2) := by
      rw [hμ2p]
      refine hα_step.trans ?_
      rw [show (1 / 2 : ℝ) * ω' * (Real.sqrt (Real.exp 1))⁻¹ / (228 * p * (Amax + 1) ^ 2) =
        ω' / (1824 * Real.sqrt (Real.exp 1) * Real.log (1 / μmin) * (Amax + 1) ^ 2) by
        dsimp [p]; field_simp [(Real.sqrt_pos.mpr (Real.exp_pos 1)).ne']; ring]
      exact div_le_div_of_nonneg_left hω'.1.le
        (mul_pos (mul_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr (Real.exp_pos 1)))
          (lt_trans (by norm_num) hlog_ge_half)) (sq_pos_of_pos (by linarith)))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by positivity))
          (sq_nonneg _))
    have hfac2 : 228 * p / (μmin ^ (4 / p) * ((1 / 2 : ℝ) * ω')) ≤
        1824 * Real.exp 1 * Real.log (2 * (Fintype.card d : ℝ) / ω') / ω' := by
      rw [hμ4p, show 228 * p / ((Real.exp 1)⁻¹ * ((1 / 2 : ℝ) * ω')) =
          1824 * Real.exp 1 * Real.log (1 / μmin) / ω' by
        dsimp [p]; field_simp [(Real.exp_pos 1).ne', hω'.1.ne']; norm_num]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog_le (by positivity)) hω'.1.le
    exact hfrom_p p hp hstep_p (by rw [hμ2p, inv_inv]) hfac2

end LinearSABounds

/-! ### 3. Lyapunov matrix inequality (`eq:Lyapunov_inequality`) -/

section LyapunovMatrixInequality

private lemma dotProduct_diagonal_mulVec_eq_weightedL2_sq {d : Type*} [Fintype d] [DecidableEq d]
    {μ : d → ℝ} (hμ : ∀ i : d, 0 ≤ μ i) (x : d → ℝ) :
    x ⬝ᵥ (Matrix.diagonal μ *ᵥ x) = (weightedLpNorm μ x 2) ^ 2 := by
  rw [weightedLpNorm_two, weightedL2Norm_def,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ i) (sq_nonneg _))]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma lyapunov_ineq_of_weightedL2_contraction {d : Type*} [Fintype d] [DecidableEq d]
    {A_bar : Matrix d d ℝ} {μ : d → ℝ} (hμ : ∀ i : d, 0 ≤ μ i) {η : ℝ}
    (hcontr_sq : ∀ x : d → ℝ,
      (weightedLpNorm μ (A_bar *ᵥ x) 2) ^ 2 ≤ (1 - η) * (weightedLpNorm μ x 2) ^ 2) :
    ((1 - η) • Matrix.diagonal μ - A_barᵀ * Matrix.diagonal μ * A_bar).PosSemidef ∧
      (-((A_bar - 1)ᵀ * Matrix.diagonal μ + Matrix.diagonal μ * (A_bar - 1) +
        η • Matrix.diagonal μ)).PosSemidef := by
  let N : Matrix d d ℝ := Matrix.diagonal μ
  have hN_symm : N.IsSymm := Matrix.diagonal_transpose μ
  have hN_psd : N.PosSemidef := Matrix.PosSemidef.diagonal hμ
  have hATA_herm : ((1 - η) • N - A_barᵀ * N * A_bar).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hN_symm.eq,
      Matrix.mul_assoc]
  have hQuad : ((1 - η) • N - A_barᵀ * N * A_bar).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hATA_herm fun x ↦ ?_
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      dotProduct_diagonal_mulVec_eq_weightedL2_sq hμ x,
      dotProduct_diagonal_mulVec_eq_weightedL2_sq hμ (A_bar *ᵥ x)]
    exact hcontr_sq x
  have hB_psd : ((A_bar - 1)ᵀ * N * (A_bar - 1)).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hN_psd.conjTranspose_mul_mul_same (A_bar - 1)
  have hLyap_eq :
      -((A_bar - 1)ᵀ * N + N * (A_bar - 1) + η • N) =
        ((1 - η) • N - A_barᵀ * N * A_bar) + (A_bar - 1)ᵀ * N * (A_bar - 1) := by
    ext i j
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.transpose_sub, Matrix.transpose_one]
    ring
  rw [hLyap_eq]
  exact ⟨hQuad, hQuad.add hB_psd⟩

/-- **Lyapunov matrix inequality (`eq:Lyapunov_inequality`, `appendix.tex:353-360`)**:
for any substochastic matrix $\bar{A}$ with modulus $\omega' \in (0, 1)$ and any
$\theta \in (0, 1)$, $N = \mathrm{diag}(\mu)$ from `matrix_contraction_general_mulVec` satisfies
$\bar{A}^\top N \bar{A} \preceq (1 - \omega') N$ and
$(\bar{A} - I)^\top N + N(\bar{A} - I) + \omega' N \preceq 0$ unconditionally (without
irreducibility) by squaring the $p = 2$ contraction bound. -/
theorem isSubstochasticWithModulus_lyapunov_ineq {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] {A_bar : Matrix d d ℝ} {ω' : ℝ} (hω' : ω' ∈ Set.Ioo (0 : ℝ) 1)
    (hA : IsSubstochasticWithModulus A_bar ω') {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ μ : d → ℝ, IsProbDist μ ∧
      (∀ i : d, ω' * (1 - θ) / ((1 - θ * ω') * (Fintype.card d : ℝ)) ≤ μ i) ∧
      ((1 - ω') • Matrix.diagonal μ - A_barᵀ * Matrix.diagonal μ * A_bar).PosSemidef ∧
      (-((A_bar - 1)ᵀ * Matrix.diagonal μ + Matrix.diagonal μ * (A_bar - 1) +
        ω' • Matrix.diagonal μ)).PosSemidef := by
  obtain ⟨μ, hμ_prob, hμ_lb, hcontr⟩ := matrix_contraction_general_mulVec hω' hA hθ
  refine ⟨μ, hμ_prob, hμ_lb, lyapunov_ineq_of_weightedL2_contraction hμ_prob.nonneg fun x ↦ ?_⟩
  have h2 := hcontr 2 (by norm_num) x
  rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h2
  have hsq := pow_le_pow_left₀ (weightedLpNorm_nonneg hμ_prob.nonneg _ _) h2 2
  have h1ω : 0 ≤ 1 - ω' := sub_nonneg.mpr hω'.2.le
  have h1θω : 0 ≤ 1 - θ * ω' := by nlinarith [hω'.1, hω'.2, hθ.1, hθ.2]
  have h1θω_le : 1 - θ * ω' ≤ 1 := by nlinarith [hω'.1, hθ.1]
  have hp1 : ((1 - ω') ^ (1 / 2 : ℝ)) ^ 2 = 1 - ω' := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1ω]; norm_num
  have hp2 : ((1 - θ * ω') ^ (1 / 2 : ℝ)) ^ 2 = 1 - θ * ω' := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1θω]; norm_num
  rw [mul_pow, mul_pow, hp1, hp2] at hsq
  exact hsq.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h1ω h1θω_le) (sq_nonneg _))

/-- **Lyapunov matrix inequality (`eq:Lyapunov_inequality`, `appendix.tex:355-360`, irreducible
$\theta = 1$ specialization)**: when $\bar{A}$ is irreducible and substochastic with modulus
$\omega' \in (0, 1)$, there exists a strictly positive $\mu \in \Delta^d$ such that
$\bar{A}^\top N \bar{A} \preceq (1 - \omega') N$ and
$(\bar{A} - I)^\top N + N(\bar{A} - I) + \omega' N \preceq 0$ for $N = \mathrm{diag}(\mu)$. -/
theorem isSubstochasticWithModulus_lyapunov_ineq_irreducible {d : Type*} [Fintype d]
    [DecidableEq d] [Nonempty d] {A_bar : Matrix d d ℝ} {ω' : ℝ} (hω' : ω' ∈ Set.Ioo (0 : ℝ) 1)
    (hA : IsSubstochasticWithModulus A_bar ω') (hIrr : A_bar.IsIrreducible) :
    ∃ μ : d → ℝ, IsProbDist μ ∧ (∀ i : d, 0 < μ i) ∧
      ((1 - ω') • Matrix.diagonal μ - A_barᵀ * Matrix.diagonal μ * A_bar).PosSemidef ∧
      (-((A_bar - 1)ᵀ * Matrix.diagonal μ + Matrix.diagonal μ * (A_bar - 1) +
        ω' • Matrix.diagonal μ)).PosSemidef := by
  obtain ⟨μ, hμ_prob, hμ_pos, hcontr⟩ := matrix_contraction_irreducible_mulVec hω' hA hIrr
  refine ⟨μ, hμ_prob, hμ_pos, lyapunov_ineq_of_weightedL2_contraction hμ_prob.nonneg fun x ↦ ?_⟩
  have h2 := hcontr 2 (by norm_num) x
  rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num] at h2
  have hsq := pow_le_pow_left₀ (weightedLpNorm_nonneg hμ_prob.nonneg _ _) h2 2
  rw [mul_pow] at hsq
  have h1ω_sq : (1 - ω') ^ 2 ≤ 1 - ω' := by nlinarith [hω'.1, hω'.2]
  exact hsq.trans (mul_le_mul_of_nonneg_right h1ω_sq (sq_nonneg _))

end LyapunovMatrixInequality

/-! ### 4. Hurwitz / Substochastic Equivalence Lemma (`appendix.tex:364-372`) -/

section HurwitzSubstochasticEquivalence

/-- **Hurwitz-Substochastic Equivalence, Part (1)** (`appendix.tex:366`): if
$M \in \mathbb{R}^{d \times d}$ is substochastic with positive modulus $\beta > 0$, then
$M' = M - I$ is Hurwitz stable (`Matrix.IsHurwitzStable`). -/
theorem isHurwitzStable_sub_one_of_isSubstochasticWithModulus {d : Type*}
    [Fintype d] [DecidableEq d]
    {M : Matrix d d ℝ} {β : ℝ} (hβ : 0 < β) (hM : IsSubstochasticWithModulus M β) :
    (M - 1).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmv
  have hMv : (M.map (algebraMap ℝ ℂ)) *ᵥ v = (z + 1) • v := by
    have hmap : (M - 1).map (algebraMap ℝ ℂ) = M.map (algebraMap ℝ ℂ) - 1 := by
      ext i j; simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, map_sub]
      split_ifs <;> simp
    rw [hmap, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add] at hmv
    rw [hmv, add_smul, one_smul]
  have hnorm_le : ‖z + 1‖ * ‖v‖ ≤ (1 - β) * ‖v‖ := by
    rw [← norm_smul, ← hMv]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (sub_nonneg.mpr hM.beta_le_one)
      (norm_nonneg v))).mpr fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    calc ‖∑ j : d, (M i j : ℂ) * v j‖
        ≤ ∑ j : d, ‖(M i j : ℂ) * v j‖ := norm_sum_le _ _
      _ = ∑ j : d, M i j * ‖v j‖ := Finset.sum_congr rfl fun j _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hM.nonneg i j)]
      _ ≤ ∑ j : d, M i j * ‖v‖ := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (hM.nonneg i j)
      _ = (∑ j : d, M i j) * ‖v‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 - β) * ‖v‖ := mul_le_mul_of_nonneg_right (hM.row_sum_le i) (norm_nonneg v)
  have hz1_lt : ‖z + 1‖ < 1 :=
    lt_of_le_of_lt ((mul_le_mul_iff_left₀ (norm_pos_iff.mpr hv)).mp hnorm_le) (by linarith)
  have hre : z.re + 1 ≤ ‖z + 1‖ := by
    simpa only [Complex.add_re, Complex.one_re] using Complex.re_le_norm (z + 1)
  linarith

private lemma inner_affine_step_identity {d : Type*} [Fintype d] [DecidableEq d]
    {M' G : Matrix d d ℝ} (hG_symm : G.IsSymm) (hLyap : M'ᵀ * G + G * M' = -1)
    (φ : ℝ) (x : d → ℝ) :
    ((φ • M' + 1) *ᵥ x) ⬝ᵥ (G *ᵥ ((φ • M' + 1) *ᵥ x)) =
      x ⬝ᵥ (G *ᵥ x) - φ * (x ⬝ᵥ x) + φ ^ 2 * ((M' *ᵥ x) ⬝ᵥ (G *ᵥ (M' *ᵥ x))) := by
  have hsymm_cross : (M' *ᵥ x) ⬝ᵥ (G *ᵥ x) = x ⬝ᵥ (G *ᵥ (M' *ᵥ x)) := by
    calc (M' *ᵥ x) ⬝ᵥ (G *ᵥ x) = ((M' *ᵥ x) ᵥ* G) ⬝ᵥ x := Matrix.dotProduct_mulVec _ _ _
      _ = ((M' *ᵥ x) ᵥ* Gᵀ) ⬝ᵥ x := by rw [hG_symm.eq]
      _ = x ⬝ᵥ (G *ᵥ (M' *ᵥ x)) := by rw [Matrix.vecMul_transpose, dotProduct_comm]
  have hsum_cross : 2 * (x ⬝ᵥ (G *ᵥ (M' *ᵥ x))) = -(x ⬝ᵥ x) := by
    calc 2 * (x ⬝ᵥ (G *ᵥ (M' *ᵥ x)))
        = (M' *ᵥ x) ⬝ᵥ (G *ᵥ x) + x ⬝ᵥ (G *ᵥ (M' *ᵥ x)) := by rw [hsymm_cross]; ring
      _ = x ⬝ᵥ ((M'ᵀ * G) *ᵥ x) + x ⬝ᵥ ((G * M') *ᵥ x) := by
          rw [Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose M' x, ← Matrix.dotProduct_mulVec,
            Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ ((M'ᵀ * G + G * M') *ᵥ x) := by rw [← dotProduct_add, ← Matrix.add_mulVec]
      _ = -(x ⬝ᵥ x) := by rw [hLyap, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
    dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, hsymm_cross]
  linear_combination φ * hsum_cross

/-- **Hurwitz-Substochastic Equivalence, Part (2)** (`appendix.tex:367`): if
$M' \in \mathbb{R}^{d \times d}$ is Hurwitz stable (`Matrix.IsHurwitzStable`), then there exists
$\phi \in (0, 1)$ such that $M = \phi M' + I$ is a contraction with respect to a norm induced by
an inner product (`InnerProductSpace.Core ℝ (d → ℝ)`), built explicitly from the continuous
controllability Gramian $G = \int_0^\infty e^{s M'^\top} e^{s M'}\,ds$ solving
$M'^\top G + G M' = -I$. -/
theorem exists_innerProduct_contraction_of_isHurwitzStable {d : Type*} [Fintype d] [DecidableEq d]
    {M' : Matrix d d ℝ} (hM' : M'.IsHurwitzStable) :
    ∃ (φ : ℝ) (_ : φ ∈ Set.Ioo (0 : ℝ) 1) (cd : InnerProductSpace.Core ℝ (d → ℝ)) (γ : ℝ),
      γ ∈ Set.Ico (0 : ℝ) 1 ∧
        ∀ x : d → ℝ,
          Real.sqrt (cd.inner ((φ • M' + 1) *ᵥ x) ((φ • M' + 1) *ᵥ x)) ≤
            γ * Real.sqrt (cd.inner x x) := by
  have hM'T : M'ᵀ.IsHurwitzStable := hM'.transpose
  have hctrl : M'ᵀ.IsControllable (1 : Matrix d d ℝ) :=
    Matrix.isControllable_iff.mpr (Submodule.eq_top_iff'.mpr fun v ↦ by
      simpa using Matrix.mulVec_mem_reachableSubmodule M'ᵀ (1 : Matrix d d ℝ) v)
  let G : Matrix d d ℝ := Matrix.infiniteControllabilityGramian M'ᵀ (1 : Matrix d d ℝ)
  have hG_pd : G.PosDef := hM'T.posDef_infiniteControllabilityGramian hctrl
  have hG_symm : G.IsSymm := Matrix.isSymm_infiniteControllabilityGramian M'ᵀ (1 : Matrix d d ℝ)
  have hLyap : M'ᵀ * G + G * M' = -(1 : Matrix d d ℝ) := by
    simpa [G] using hM'T.mul_infiniteControllabilityGramian_add_mul_transpose (1 : Matrix d d ℝ)
  let cd : InnerProductSpace.Core ℝ (d → ℝ) :=
    { inner := fun x y ↦ x ⬝ᵥ (G *ᵥ y)
      conj_inner_symm := fun x y ↦ by
        simp only [starRingEnd_apply, star_trivial]
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hG_symm.eq]
      re_inner_nonneg := fun x ↦ by
        simpa [star_trivial] using hG_pd.posSemidef.dotProduct_mulVec_nonneg x
      add_left := fun x y z ↦ add_dotProduct x y (G *ᵥ z)
      smul_left := fun x y r ↦ by simp [smul_dotProduct, smul_eq_mul]
      definite := fun x hx ↦ by
        by_contra hx0
        have hpos : 0 < x ⬝ᵥ (G *ᵥ x) := by
          simpa [star_trivial] using hG_pd.dotProduct_mulVec_pos hx0
        exact hpos.ne' hx }
  cases isEmpty_or_nonempty d with
  | inl _ =>
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, cd, 0, ⟨le_rfl, zero_lt_one⟩, fun x ↦ ?_⟩
      have hx0 : x = 0 := Subsingleton.elim x 0
      subst hx0
      rw [Matrix.mulVec_zero]
      change Real.sqrt ((0 : d → ℝ) ⬝ᵥ (G *ᵥ 0)) ≤ 0 * Real.sqrt ((0 : d → ℝ) ⬝ᵥ (G *ᵥ 0))
      simp
  | inr _ =>
      let S : Set (d → ℝ) := Metric.sphere (0 : d → ℝ) 1
      have hS_comp : IsCompact S := isCompact_sphere (0 : d → ℝ) 1
      have hS_ne : S.Nonempty := ⟨fun _ ↦ 1, by
        simp only [S, Metric.mem_sphere, dist_zero_right]
        exact (pi_norm_const (1 : ℝ)).trans (by simp)⟩
      let q : (d → ℝ) → ℝ := fun x ↦ x ⬝ᵥ (G *ᵥ x)
      let qM : (d → ℝ) → ℝ := fun x ↦ (M' *ᵥ x) ⬝ᵥ (G *ᵥ (M' *ᵥ x))
      have hq_cont : Continuous q :=
        continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
      have hqM_cont : Continuous qM :=
        (continuous_const.matrix_mulVec continuous_id).dotProduct
          (continuous_const.matrix_mulVec (continuous_const.matrix_mulVec continuous_id))
      obtain ⟨umin, humin_mem, humin_min⟩ := hS_comp.exists_isMinOn hS_ne hq_cont.continuousOn
      obtain ⟨umax, humax_mem, humax_max⟩ := hS_comp.exists_isMaxOn hS_ne hq_cont.continuousOn
      obtain ⟨uM, huM_mem, huM_max⟩ := hS_comp.exists_isMaxOn hS_ne hqM_cont.continuousOn
      let mG : ℝ := q umin
      let MG : ℝ := q umax
      let KM : ℝ := qM uM
      have humin_ne : umin ≠ 0 := fun h0 ↦ by
        simp only [S, Metric.mem_sphere, dist_zero_right, h0, norm_zero] at humin_mem; linarith
      have hmG_pos : 0 < mG := by
        simpa [mG, q, star_trivial] using hG_pd.dotProduct_mulVec_pos humin_ne
      have hMG_pos : 0 < MG := lt_of_lt_of_le hmG_pos (humin_min humax_mem)
      have hKM_nn : 0 ≤ KM := by
        simpa [KM, qM, star_trivial] using hG_pd.posSemidef.dotProduct_mulVec_nonneg (M' *ᵥ uM)
      have hdot_ge_sq (u : d → ℝ) : ‖u‖ ^ 2 ≤ u ⬝ᵥ u := by
        have hnorm : ‖u‖ ≤ Real.sqrt (u ⬝ᵥ u) := by
          refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
          rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by
            simpa only [dotProduct, sq] using Finset.single_le_sum
              (fun j _ ↦ mul_self_nonneg (u j)) (Finset.mem_univ i))
        exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq
          (Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)))
      let c₁ : ℝ := 1 / MG
      let c₂ : ℝ := KM / mG
      have hc₁_pos : 0 < c₁ := div_pos zero_lt_one hMG_pos
      have hc₂_nn : 0 ≤ c₂ := div_nonneg hKM_nn hmG_pos.le
      have hq_smul (c : ℝ) (v : d → ℝ) : q (c • v) = c ^ 2 * q v := by
        dsimp [q]; simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        ring
      have hqM_smul (c : ℝ) (v : d → ℝ) : qM (c • v) = c ^ 2 * qM v := by
        dsimp [qM]; simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        ring
      have hdot_smul (c : ℝ) (v : d → ℝ) : (c • v) ⬝ᵥ (c • v) = c ^ 2 * (v ⬝ᵥ v) := by
        simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
      have hu_mem_of_ne {x : d → ℝ} (hx0 : x ≠ 0) : ‖x‖⁻¹ • x ∈ S := by
        simp only [S, Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_pos_iff.mpr hx0).ne']
      have hq_sc {x : d → ℝ} (hx0 : x ≠ 0) : q x = ‖x‖ ^ 2 * q (‖x‖⁻¹ • x) := by
        rw [hq_smul]; field_simp [(norm_pos_iff.mpr hx0).ne']
      have hc₁_bound (x : d → ℝ) : c₁ * q x ≤ x ⬝ᵥ x := by
        by_cases hx0 : x = 0
        · simp [hx0, q]
        · have hu := hu_mem_of_ne hx0
          have hdot_sc : x ⬝ᵥ x = ‖x‖ ^ 2 * ((‖x‖⁻¹ • x) ⬝ᵥ (‖x‖⁻¹ • x)) := by
            rw [hdot_smul]; field_simp [(norm_pos_iff.mpr hx0).ne']
          have hdu : 1 ≤ (‖x‖⁻¹ • x) ⬝ᵥ (‖x‖⁻¹ • x) := by
            have hn : ‖‖x‖⁻¹ • x‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hu
            simpa [hn] using hdot_ge_sq (‖x‖⁻¹ • x)
          calc c₁ * q x = ‖x‖ ^ 2 * (q (‖x‖⁻¹ • x) / MG) := by
                dsimp [c₁]; rw [hq_sc hx0]; ring
            _ ≤ ‖x‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left
                ((div_le_one hMG_pos).mpr (humax_max hu)) (sq_nonneg _)
            _ ≤ ‖x‖ ^ 2 * ((‖x‖⁻¹ • x) ⬝ᵥ (‖x‖⁻¹ • x)) :=
                mul_le_mul_of_nonneg_left hdu (sq_nonneg _)
            _ = x ⬝ᵥ x := hdot_sc.symm
      have hc₂_bound (x : d → ℝ) : qM x ≤ c₂ * q x := by
        by_cases hx0 : x = 0
        · simp [hx0, q, qM]
        · have hu := hu_mem_of_ne hx0
          have hqM_sc : qM x = ‖x‖ ^ 2 * qM (‖x‖⁻¹ • x) := by
            rw [hqM_smul]; field_simp [(norm_pos_iff.mpr hx0).ne']
          calc qM x = ‖x‖ ^ 2 * qM (‖x‖⁻¹ • x) := hqM_sc
            _ ≤ ‖x‖ ^ 2 * KM := mul_le_mul_of_nonneg_left (huM_max hu) (sq_nonneg _)
            _ = (KM / mG) * (‖x‖ ^ 2 * mG) := by field_simp [hmG_pos.ne']
            _ ≤ c₂ * (‖x‖ ^ 2 * q (‖x‖⁻¹ • x)) := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (humin_min hu) (sq_nonneg _)) hc₂_nn
            _ = c₂ * q x := by rw [hq_sc hx0]
      let φ : ℝ := min (1 / 2) (c₁ / (2 * (c₂ + 1)))
      have hφ_pos : 0 < φ := lt_min (by norm_num) (div_pos hc₁_pos (by positivity))
      have hφ_lt_one : φ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hquad_bound (x : d → ℝ) :
          cd.inner ((φ • M' + 1) *ᵥ x) ((φ • M' + 1) *ᵥ x) ≤
            (1 - (c₁ / 2) * φ) * cd.inner x x := by
        change q ((φ • M' + 1) *ᵥ x) ≤ (1 - (c₁ / 2) * φ) * q x
        have hid := inner_affine_step_identity hG_symm hLyap φ x
        change q ((φ • M' + 1) *ᵥ x) = q x - φ * (x ⬝ᵥ x) + φ ^ 2 * qM x at hid
        have hc₂φ : c₂ * φ ^ 2 ≤ (c₁ / 2) * φ := by
          have h1 : (c₂ + 1) * φ ≤ c₁ / 2 := by
            have h := mul_le_mul_of_nonneg_left (min_le_right (1 / 2) (c₁ / (2 * (c₂ + 1))))
              (by positivity : 0 ≤ 2 * (c₂ + 1))
            rw [mul_div_cancel₀ _ (by positivity : 2 * (c₂ + 1) ≠ 0)] at h; linarith
          rw [show c₂ * φ ^ 2 = (c₂ * φ) * φ by ring]
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_right (by linarith) hφ_pos.le).trans h1) hφ_pos.le
        have hq_nn : 0 ≤ q x := by
          simpa [q, star_trivial] using hG_pd.posSemidef.dotProduct_mulVec_nonneg x
        nlinarith [mul_le_mul_of_nonneg_left (hc₁_bound x) hφ_pos.le,
          mul_le_mul_of_nonneg_left (hc₂_bound x) (sq_nonneg φ),
          mul_le_mul_of_nonneg_right hc₂φ hq_nn]
      have hfactor_nn : 0 ≤ 1 - (c₁ / 2) * φ := by
        have hx1_pos : 0 < q (fun _ : d ↦ (1 : ℝ)) := by
          simpa [q, star_trivial] using hG_pd.dotProduct_mulVec_pos
            (fun h ↦ one_ne_zero (congrFun h (Classical.arbitrary d)))
        have h0 := hquad_bound (fun _ : d ↦ (1 : ℝ))
        have hL_nn : 0 ≤ q ((φ • M' + 1) *ᵥ (fun _ : d ↦ (1 : ℝ))) := cd.re_inner_nonneg _
        change q ((φ • M' + 1) *ᵥ (fun _ : d ↦ (1 : ℝ))) ≤
          (1 - (c₁ / 2) * φ) * q (fun _ ↦ 1) at h0
        nlinarith
      let γ : ℝ := Real.sqrt (1 - (c₁ / 2) * φ)
      refine ⟨φ, ⟨hφ_pos, hφ_lt_one⟩, cd, γ, ⟨Real.sqrt_nonneg _,
        (Real.sqrt_lt' zero_lt_one).mpr (by simpa using (by nlinarith [hc₁_pos, hφ_pos] :
          1 - (c₁ / 2) * φ < 1))⟩, fun x ↦ ?_⟩
      calc Real.sqrt (cd.inner ((φ • M' + 1) *ᵥ x) ((φ • M' + 1) *ᵥ x))
          ≤ Real.sqrt ((1 - (c₁ / 2) * φ) * cd.inner x x) := Real.sqrt_le_sqrt (hquad_bound x)
        _ = γ * Real.sqrt (cd.inner x x) := Real.sqrt_mul hfactor_nn _

end HurwitzSubstochasticEquivalence

end Papers.arxiv_2106_12729

end
