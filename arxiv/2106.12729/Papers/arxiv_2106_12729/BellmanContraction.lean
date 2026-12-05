module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaiwei Chen, Siva Theja Maguluri, Sanjay
   Shakkottai, Karthikeyan Shanmugam, "Finite-Sample Analysis of Off-Policy TD-Learning via
   Generalized Bellman Operators", arXiv:2106.12729 (v1), https://arxiv.org/abs/2106.12729.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2106_12729.BellmanOperators
public import Papers.arxiv_2106_12729.MatrixMixing

/-!
# Contraction and Fixed-Point Uniqueness of the Asynchronous Generalized Bellman Operator

Theorem 1 (`thm:contraction`) and fixed-point coincidence among $\mathcal{H}_\rho$,
$\mathcal{B}_{c,\rho}$, and $\tilde{\mathcal{B}}_{c,\rho}$ for `arXiv:2106.12729v1`
(*Finite-Sample Analysis of Off-Policy TD-Learning via Generalized Bellman Operators*), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_12729.eq_zero_of_isSubstochasticWithModulus_one`,
  `Papers.arxiv_2106_12729.asyncGenBellmanOp_sub_eq`,
  `Papers.arxiv_2106_12729.omegaModulus_contractionWeight_lower_pos`: modulus-$1$ zero-matrix
  collapse, affine operator difference formula, and strict positivity of the weight lower bound.
* `Papers.arxiv_2106_12729.asyncGenBellmanOp_weightedLp_contraction`,
  `Papers.arxiv_2106_12729.asyncGenBellmanOp_uniform_contraction`,
  `Papers.arxiv_2106_12729.asyncGenBellmanOp_irreducible_contraction`: Theorem 1 (1) weighted
  $\ell_p$-norm contraction bounds for $\tilde{\mathcal{B}}_{c,\rho}$ (general $\theta \in (0, 1)$,
  uniform factor $1 - \theta\omega$ across $p \ge 1$, and irreducible $\theta = 1$ case), plus
  the corresponding `asyncBellmanMatrix` weighted $\ell_p$ operator-norm bounds.
* `Papers.arxiv_2106_12729.norm_asyncGenBellmanOp_sub_le`,
  `Papers.arxiv_2106_12729.contractingWith_asyncGenBellmanOp`: Theorem 1 (2) $\ell_\infty$-norm
  contraction with factor $1 - \omega$.
* `Papers.arxiv_2106_12729.genBellmanOp_bellmanTargetFixedPoint`,
  `Papers.arxiv_2106_12729.asyncGenBellmanOp_fixedPoint_iff_genBellmanOp_fixedPoint`,
  `Papers.arxiv_2106_12729.eq_bellmanTargetFixedPoint_of_asyncGenBellmanOp_fixedPt`,
  `Papers.arxiv_2106_12729.eq_bellmanTargetFixedPoint_of_genBellmanOp_fixedPt`,
  `Papers.arxiv_2106_12729.asyncGenBellmanOp_fixedPoint_iff_bellmanTargetFixedPoint`,
  `Papers.arxiv_2106_12729.genBellmanOp_fixedPoint_iff_bellmanTargetFixedPoint`,
  `Papers.arxiv_2106_12729.bellmanTargetOp_fixedPoint_iff_bellmanTargetFixedPoint`,
  `Papers.arxiv_2106_12729.asyncGenBellmanOp_fixedPoint_iff_bellmanTargetOp_fixedPoint`,
  `Papers.arxiv_2106_12729.genBellmanOp_fixedPoint_iff_bellmanTargetOp_fixedPoint`,
  `Papers.arxiv_2106_12729.tendsto_iterate_asyncGenBellmanOp`: fixed-point uniqueness,
  coincidence of fixed points among $\mathcal{H}_\rho$, $\mathcal{B}_{c,\rho}$, and
  $\tilde{\mathcal{B}}_{c,\rho}$, and Banach fixed-point convergence.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.12729v1`):
* Section 2.2–2.3 (`\label{subsec:Bellman}`, `main.tex:107-109, 126`): fixed-point coincidence and
  uniqueness among $\mathcal{H}_\rho$, $\mathcal{B}_{c,\rho}$, and $\tilde{\mathcal{B}}_{c,\rho}$.
* Section 2.3 (`\label{thm:contraction}`, `main.tex:135-148`): Theorem 1 (1)–(2) and the uniform
  contraction factor $1 - \theta\omega$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_12729

open scoped BigOperators Matrix NNReal ENNReal
open Filter Finset Matrix ProbabilityTheory

/-! ### 1. Affine Difference and Substochastic Modulus-1 Helpers -/

section Helpers

/-- Any substochastic matrix of modulus $1$ is the zero matrix. -/
theorem eq_zero_of_isSubstochasticWithModulus_one {d : Type*} [Fintype d]
    {M : Matrix d d ℝ} (hM : IsSubstochasticWithModulus M 1) :
    M = 0 := by
  ext i j
  have hsum : ∑ k : d, M i k = 0 :=
    le_antisymm (by simpa only [sub_self] using hM.row_sum_le i)
      (Finset.sum_nonneg fun k _ ↦ hM.nonneg i k)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hM.nonneg i k).mp hsum j (Finset.mem_univ j)

private lemma isProbDist_uniform {d : Type*} [Fintype d] [Nonempty d] :
    IsProbDist (fun _ : d ↦ (Fintype.card d : ℝ)⁻¹) := by
  rw [isProbDist_iff]
  refine ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
  have hcard : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ hcard

private lemma uniform_ge_contractionLower_of_one {d : Type*} [Fintype d] [Nonempty d]
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    1 * (1 - θ) / ((1 - θ * 1) * (Fintype.card d : ℝ)) ≤ (Fintype.card d : ℝ)⁻¹ := by
  have h1θ : 1 - θ ≠ 0 := (sub_pos.mpr hθ.2).ne'
  have hcard : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact le_of_eq (by field_simp [h1θ, hcard])

private lemma nonempty_action_of_isStochasticMatrix {S A : Type*} [Fintype A] [Nonempty S]
    {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) : Nonempty A := by
  by_contra hA
  rw [not_nonempty_iff] at hA
  have hsum := hπb.row_sum (Classical.arbitrary S)
  simp at hsum

variable {S A : Type*}

/-- Difference formula $\tilde{\mathcal{B}}_{c,\rho}(Q_1) - \tilde{\mathcal{B}}_{c,\rho}(Q_2) =
A (Q_1 - Q_2)$ derived from the affine decomposition $\tilde{\mathcal{B}}_{c,\rho}(Q) = A Q + b$.
-/
theorem asyncGenBellmanOp_sub_eq [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    {P : S → A → S → ℝ} (R : S → A → ℝ) {πb : Matrix S A ℝ} (hπb : ∀ s a, 0 ≤ πb s a)
    {c ρ : S → A → ℝ} (hc : ∀ s a, 0 ≤ c s a) (hρ : ∀ s a, 0 ≤ ρ s a)
    (γ : ℝ) (n : ℕ) (Q₁ Q₂ : S × A → ℝ) :
    asyncGenBellmanOp P R πb c ρ γ n Q₁ - asyncGenBellmanOp P R πb c ρ γ n Q₂ =
      asyncBellmanMatrix P πb c ρ γ n *ᵥ (Q₁ - Q₂) := by
  rw [asyncGenBellmanOp_eq_affine R hπb hc hρ γ n Q₁,
    asyncGenBellmanOp_eq_affine R hπb hc hρ γ n Q₂,
    add_sub_add_right_eq_sub, Matrix.mulVec_sub]

/-- Strict positivity of the weight lower bound
$\frac{\omega(1 - \theta)}{(1 - \theta\omega)|\mathcal{S}||\mathcal{A}|}$ when $n \ge 1$ and
$\theta \in (0, 1)$. -/
theorem omegaModulus_contractionWeight_lower_pos [Fintype S] [DecidableEq S] [Fintype A]
    [Nonempty S] [Nonempty A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {c ρ : S → A → ℝ} (hcr : IsImportanceRatios c ρ) (hcρ : ∀ s a, c s a ≤ ρ s a)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1) {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < omegaModulus P πb c ρ γ n * (1 - θ) /
      ((1 - θ * omegaModulus P πb c ρ γ n) * (Fintype.card (S × A) : ℝ)) := by
  have hω_pos : 0 < omegaModulus P πb c ρ γ n := omegaModulus_pos hP hπb hErg hcr hγ₀ hD hn
  have hω_le : omegaModulus P πb c ρ γ n ≤ 1 :=
    omegaModulus_le_one hP hπb hErg hcr hcρ hγ₀ hD n
  have hc_pos : 0 < 1 - θ * omegaModulus P πb c ρ γ n := by
    nlinarith [hω_pos, hω_le, hθ.1, hθ.2]
  have hcard_pos : (0 : ℝ) < Fintype.card (S × A) := Nat.cast_pos.mpr Fintype.card_pos
  exact div_pos (mul_pos hω_pos (sub_pos.mpr hθ.2)) (mul_pos hc_pos hcard_pos)

private lemma matrix_contraction_general_mulVec_of_pos {d : Type*} [Fintype d] [Nonempty d]
    {M : Matrix d d ℝ} {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ 1)
    (hM : IsSubstochasticWithModulus M β) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ μ : d → ℝ, IsProbDist μ ∧
      (∀ i : d, β * (1 - θ) / ((1 - θ * β) * (Fintype.card d : ℝ)) ≤ μ i) ∧
      (∀ p : ℝ, 1 ≤ p → ∀ x : d → ℝ,
        weightedLpNorm μ (M *ᵥ x) (ENNReal.ofReal p) ≤
          (1 - β) ^ (1 - 1 / p) * (1 - θ * β) ^ (1 / p) *
            weightedLpNorm μ x (ENNReal.ofReal p)) := by
  rcases lt_or_eq_of_le hβ_le with hβ_lt | rfl
  · exact matrix_contraction_general_mulVec ⟨hβ_pos, hβ_lt⟩ hM hθ
  · have hM0 : M = 0 := eq_zero_of_isSubstochasticWithModulus_one hM
    let μ : d → ℝ := fun _ ↦ (Fintype.card d : ℝ)⁻¹
    refine ⟨μ, isProbDist_uniform, fun _ ↦ uniform_ge_contractionLower_of_one hθ,
      fun p _ x ↦ ?_⟩
    rw [hM0, Matrix.zero_mulVec, weightedLpNorm_zero]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr le_rfl) _)
      (Real.rpow_nonneg (by linarith [hθ.2]) _))
      (weightedLpNorm_nonneg isProbDist_uniform.nonneg _ _)

private lemma matrix_contraction_irreducible_mulVec_of_pos {d : Type*} [Fintype d] [Nonempty d]
    {M : Matrix d d ℝ} {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ 1)
    (hM : IsSubstochasticWithModulus M β) (hIrr : M.IsIrreducible) :
    ∃ μ : d → ℝ, IsProbDist μ ∧ (∀ i : d, 0 < μ i) ∧
      (∀ p : ℝ, 1 ≤ p → ∀ x : d → ℝ,
        weightedLpNorm μ (M *ᵥ x) (ENNReal.ofReal p) ≤
          (1 - β) * weightedLpNorm μ x (ENNReal.ofReal p)) := by
  rcases lt_or_eq_of_le hβ_le with hβ_lt | rfl
  · exact matrix_contraction_irreducible_mulVec ⟨hβ_pos, hβ_lt⟩ hM hIrr
  · have hM0 : M = 0 := eq_zero_of_isSubstochasticWithModulus_one hM
    let μ : d → ℝ := fun _ ↦ (Fintype.card d : ℝ)⁻¹
    refine ⟨μ, isProbDist_uniform, fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos),
      fun p _ x ↦ ?_⟩
    rw [hM0, Matrix.zero_mulVec, weightedLpNorm_zero, sub_self, zero_mul]

end Helpers

/-! ### 2. Weighted $\ell_p$ Contraction (Theorem 1 (1)) -/

section WeightedLpContraction

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty S] [Nonempty A]

/-- Operator-norm form of Theorem 1 (1) on the transition matrix $A$ of
$\tilde{\mathcal{B}}_{c,\rho}$: for every $\theta \in (0, 1)$, there exists a probability
distribution $\mu \in \Delta^{|\mathcal{S}||\mathcal{A}|}$ satisfying the explicit entrywise
lower bound such that $\|A\|_{\mu, p} \le (1 - \omega)^{1 - 1/p}(1 - \theta\omega)^{1/p}$ for
all $p \in [1, \infty)$. -/
theorem asyncBellmanMatrix_weightedLpOpNorm_contraction [DecidableEq A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {πb : Matrix S A ℝ}
    (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {c ρ : S → A → ℝ} (hcr : IsImportanceRatios c ρ) (hcρ : ∀ s a, c s a ≤ ρ s a)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1) {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ μ : S × A → ℝ, IsProbDist μ ∧
      (∀ sa : S × A,
        omegaModulus P πb c ρ γ n * (1 - θ) /
          ((1 - θ * omegaModulus P πb c ρ γ n) * (Fintype.card (S × A) : ℝ)) ≤ μ sa) ∧
      (∀ p : ℝ, 1 ≤ p →
        weightedLpOpNorm μ (asyncBellmanMatrix P πb c ρ γ n) (ENNReal.ofReal p) ≤
          (1 - omegaModulus P πb c ρ γ n) ^ (1 - 1 / p) *
            (1 - θ * omegaModulus P πb c ρ γ n) ^ (1 / p)) := by
  have hω_pos : 0 < omegaModulus P πb c ρ γ n := omegaModulus_pos hP hπb hErg hcr hγ₀ hD hn
  have hω_le : omegaModulus P πb c ρ γ n ≤ 1 :=
    omegaModulus_le_one hP hπb hErg hcr hcρ hγ₀ hD n
  obtain ⟨μ, hμ_prob, hμ_lb, hmul⟩ := matrix_contraction_general_mulVec_of_pos hω_pos hω_le
    (isSubstochasticWithModulus_asyncBellmanMatrix hP hπb hErg hcr hcρ hγ₀ hD n) hθ
  refine ⟨μ, hμ_prob, hμ_lb, fun p hp ↦ weightedLpOpNorm_le_of_mulVec_le ?_ (hmul p hp)⟩
  exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hω_le) _)
    (Real.rpow_nonneg (by nlinarith [hω_pos, hω_le, hθ.1, hθ.2]) _)

/-- **Theorem 1 (1)** (`thm:contraction`): when $c(s, a) \le \rho(s, a)$ everywhere,
$\gamma D_{\rho,\max} < 1$, and $n \ge 1$, for any $\theta \in (0, 1)$ there exists a probability
weight vector $\mu \in \Delta^{|\mathcal{S}||\mathcal{A}|}$ satisfying
$\mu(s, a) \ge \frac{\omega(1 - \theta)}{(1 - \theta\omega)|\mathcal{S}||\mathcal{A}|}$ such
that for every $p \in [1, \infty)$,
$\|\tilde{\mathcal{B}}_{c,\rho}(Q_1) - \tilde{\mathcal{B}}_{c,\rho}(Q_2)\|_{\mu, p} \le
(1 - \omega)^{1 - 1/p}(1 - \theta\omega)^{1/p} \|Q_1 - Q_2\|_{\mu, p}$. -/
theorem asyncGenBellmanOp_weightedLp_contraction {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (R : S → A → ℝ) {πb : Matrix S A ℝ}
    (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {c ρ : S → A → ℝ} (hcr : IsImportanceRatios c ρ) (hcρ : ∀ s a, c s a ≤ ρ s a)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1) {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ μ : S × A → ℝ, IsProbDist μ ∧
      (∀ sa : S × A,
        omegaModulus P πb c ρ γ n * (1 - θ) /
          ((1 - θ * omegaModulus P πb c ρ γ n) * (Fintype.card (S × A) : ℝ)) ≤ μ sa) ∧
      (∀ p : ℝ, 1 ≤ p → ∀ Q₁ Q₂ : S × A → ℝ,
        weightedLpNorm μ
          (asyncGenBellmanOp P R πb c ρ γ n Q₁ - asyncGenBellmanOp P R πb c ρ γ n Q₂)
          (ENNReal.ofReal p) ≤
          (1 - omegaModulus P πb c ρ γ n) ^ (1 - 1 / p) *
            (1 - θ * omegaModulus P πb c ρ γ n) ^ (1 / p) *
            weightedLpNorm μ (Q₁ - Q₂) (ENNReal.ofReal p)) := by
  classical
  obtain ⟨μ, hμ_prob, hμ_lb, hmul⟩ := matrix_contraction_general_mulVec_of_pos
    (omegaModulus_pos hP hπb hErg hcr hγ₀ hD hn)
    (omegaModulus_le_one hP hπb hErg hcr hcρ hγ₀ hD n)
    (isSubstochasticWithModulus_asyncBellmanMatrix hP hπb hErg hcr hcρ hγ₀ hD n) hθ
  refine ⟨μ, hμ_prob, hμ_lb, fun p hp Q₁ Q₂ ↦ ?_⟩
  rw [asyncGenBellmanOp_sub_eq R hπb.nonneg hcr.c_nonneg hcr.rho_nonneg γ n Q₁ Q₂]
  exact hmul p hp (Q₁ - Q₂)

/-- Uniform weighted $\ell_p$-norm contraction corollary of Theorem 1 (1): the contraction factor
$1 - \theta\omega$ holds simultaneously for all $p \in [1, \infty)$ independent of $p$. -/
theorem asyncGenBellmanOp_uniform_contraction {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (R : S → A → ℝ) {πb : Matrix S A ℝ}
    (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {c ρ : S → A → ℝ} (hcr : IsImportanceRatios c ρ) (hcρ : ∀ s a, c s a ≤ ρ s a)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1) {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ μ : S × A → ℝ, IsProbDist μ ∧
      (∀ sa : S × A,
        omegaModulus P πb c ρ γ n * (1 - θ) /
          ((1 - θ * omegaModulus P πb c ρ γ n) * (Fintype.card (S × A) : ℝ)) ≤ μ sa) ∧
      (∀ p : ℝ, 1 ≤ p → ∀ Q₁ Q₂ : S × A → ℝ,
        weightedLpNorm μ
          (asyncGenBellmanOp P R πb c ρ γ n Q₁ - asyncGenBellmanOp P R πb c ρ γ n Q₂)
          (ENNReal.ofReal p) ≤
          (1 - θ * omegaModulus P πb c ρ γ n) *
            weightedLpNorm μ (Q₁ - Q₂) (ENNReal.ofReal p)) := by
  have hω_pos : 0 < omegaModulus P πb c ρ γ n := omegaModulus_pos hP hπb hErg hcr hγ₀ hD hn
  have hω_le : omegaModulus P πb c ρ γ n ≤ 1 :=
    omegaModulus_le_one hP hπb hErg hcr hcρ hγ₀ hD n
  have h1ω : 0 ≤ 1 - omegaModulus P πb c ρ γ n := sub_nonneg.mpr hω_le
  have hc_pos : 0 < 1 - θ * omegaModulus P πb c ρ γ n := by
    nlinarith [hω_pos, hω_le, hθ.1, hθ.2]
  have hle_c : 1 - omegaModulus P πb c ρ γ n ≤ 1 - θ * omegaModulus P πb c ρ γ n := by
    nlinarith [hω_pos, hθ.2]
  obtain ⟨μ, hμ_prob, hμ_lb, hmul⟩ :=
    asyncGenBellmanOp_weightedLp_contraction hP R hπb hErg hcr hcρ hγ₀ hD hn hθ
  refine ⟨μ, hμ_prob, hμ_lb, fun p hp Q₁ Q₂ ↦ ?_⟩
  have h1p : 0 ≤ 1 - 1 / p := sub_nonneg.mpr (div_le_self zero_le_one hp)
  have hfactor :
      (1 - omegaModulus P πb c ρ γ n) ^ (1 - 1 / p) *
          (1 - θ * omegaModulus P πb c ρ γ n) ^ (1 / p) ≤
        1 - θ * omegaModulus P πb c ρ γ n := by
    calc
      (1 - omegaModulus P πb c ρ γ n) ^ (1 - 1 / p) *
          (1 - θ * omegaModulus P πb c ρ γ n) ^ (1 / p)
        ≤ (1 - θ * omegaModulus P πb c ρ γ n) ^ (1 - 1 / p) *
            (1 - θ * omegaModulus P πb c ρ γ n) ^ (1 / p) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h1ω hle_c h1p)
            (Real.rpow_nonneg hc_pos.le (1 / p))
      _ = (1 - θ * omegaModulus P πb c ρ γ n) ^ (1 - 1 / p + 1 / p) :=
          (Real.rpow_add hc_pos _ _).symm
      _ = 1 - θ * omegaModulus P πb c ρ γ n := by rw [sub_add_cancel, Real.rpow_one]
  exact (hmul p hp Q₁ Q₂).trans
    (mul_le_mul_of_nonneg_right hfactor (weightedLpNorm_nonneg hμ_prob.nonneg _ _))

/-- Irreducible case ($\theta = 1$) of Theorem 1 (1): when the transition matrix $A$ of
$\tilde{\mathcal{B}}_{c,\rho}$ is irreducible, there exists a strictly positive probability
distribution $\mu \in \Delta^{|\mathcal{S}||\mathcal{A}|}$ such that $\tilde{\mathcal{B}}_{c,\rho}$
is a $\|\cdot\|_{\mu, p}$-contraction with factor $1 - \omega$ for all $p \in [1, \infty)$. -/
theorem asyncGenBellmanOp_irreducible_contraction [DecidableEq A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (R : S → A → ℝ) {πb : Matrix S A ℝ}
    (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {c ρ : S → A → ℝ} (hcr : IsImportanceRatios c ρ) (hcρ : ∀ s a, c s a ≤ ρ s a)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1) {n : ℕ} (hn : 1 ≤ n)
    (hIrr : (asyncBellmanMatrix P πb c ρ γ n).IsIrreducible) :
    ∃ μ : S × A → ℝ, IsProbDist μ ∧ (∀ sa : S × A, 0 < μ sa) ∧
      (∀ p : ℝ, 1 ≤ p → ∀ Q₁ Q₂ : S × A → ℝ,
        weightedLpNorm μ
          (asyncGenBellmanOp P R πb c ρ γ n Q₁ - asyncGenBellmanOp P R πb c ρ γ n Q₂)
          (ENNReal.ofReal p) ≤
          (1 - omegaModulus P πb c ρ γ n) *
            weightedLpNorm μ (Q₁ - Q₂) (ENNReal.ofReal p)) := by
  obtain ⟨μ, hμ_prob, hμ_pos, hmul⟩ := matrix_contraction_irreducible_mulVec_of_pos
    (omegaModulus_pos hP hπb hErg hcr hγ₀ hD hn)
    (omegaModulus_le_one hP hπb hErg hcr hcρ hγ₀ hD n)
    (isSubstochasticWithModulus_asyncBellmanMatrix hP hπb hErg hcr hcρ hγ₀ hD n) hIrr
  refine ⟨μ, hμ_prob, hμ_pos, fun p hp Q₁ Q₂ ↦ ?_⟩
  rw [asyncGenBellmanOp_sub_eq R hπb.nonneg hcr.c_nonneg hcr.rho_nonneg γ n Q₁ Q₂]
  exact hmul p hp (Q₁ - Q₂)

end WeightedLpContraction

/-! ### 3. $\ell_\infty$ Contraction (Theorem 1 (2)) -/

section LinftyContraction

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty S] [Nonempty A]

/-- Quantitative $\ell_\infty$-norm Lipschitz bound for $\tilde{\mathcal{B}}_{c,\rho}$ from
Theorem 1 (2): $\|\tilde{\mathcal{B}}_{c,\rho}(Q_1) - \tilde{\mathcal{B}}_{c,\rho}(Q_2)\|_\infty
\le (1 - \omega) \|Q_1 - Q_2\|_\infty$ for all $n \ge 0$. -/
theorem norm_asyncGenBellmanOp_sub_le {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (R : S → A → ℝ) {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb)
    (hErg : IsBehaviorErgodic P πb) {c ρ : S → A → ℝ} (hcr : IsImportanceRatios c ρ)
    (hcρ : ∀ s a, c s a ≤ ρ s a) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1)
    (n : ℕ) (Q₁ Q₂ : S × A → ℝ) :
    ‖asyncGenBellmanOp P R πb c ρ γ n Q₁ - asyncGenBellmanOp P R πb c ρ γ n Q₂‖ ≤
      (1 - omegaModulus P πb c ρ γ n) * ‖Q₁ - Q₂‖ := by
  classical
  rw [asyncGenBellmanOp_sub_eq R hπb.nonneg hcr.c_nonneg hcr.rho_nonneg γ n Q₁ Q₂]
  exact linfty_norm_mulVec_le_of_isSubstochasticWithModulus
    (isSubstochasticWithModulus_asyncBellmanMatrix hP hπb hErg hcr hcρ hγ₀ hD n) (Q₁ - Q₂)

/-- **Theorem 1 (2)** (`thm:contraction`): when $c(s, a) \le \rho(s, a)$ everywhere,
$\gamma D_{\rho,\max} < 1$, and $n \ge 1$, the asynchronous generalized Bellman operator
$\tilde{\mathcal{B}}_{c,\rho}$ is a `ContractingWith` mapping with respect to the
$\ell_\infty$-norm with contraction factor $1 - \omega < 1$. -/
theorem contractingWith_asyncGenBellmanOp {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (R : S → A → ℝ) {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb)
    (hErg : IsBehaviorErgodic P πb) {c ρ : S → A → ℝ} (hcr : IsImportanceRatios c ρ)
    (hcρ : ∀ s a, c s a ≤ ρ s a) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ContractingWith
      ⟨1 - omegaModulus P πb c ρ γ n,
        sub_nonneg.mpr (omegaModulus_le_one hP hπb hErg hcr hcρ hγ₀ hD n)⟩
      (asyncGenBellmanOp P R πb c ρ γ n) := by
  have hω_pos : 0 < omegaModulus P πb c ρ γ n := omegaModulus_pos hP hπb hErg hcr hγ₀ hD hn
  refine ⟨by exact_mod_cast sub_lt_self 1 hω_pos, LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_asyncGenBellmanOp_sub_le hP R hπb hErg hcr hcρ hγ₀ hD n Q₁ Q₂

end LinftyContraction

/-! ### 4. Fixed-Point Uniqueness and Coincidence -/

section FixedPointUniqueness

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]

/-- Any fixed point of $\mathcal{H}_\rho$ (in particular $Q^{\pi,\rho}$ when
$\gamma D_{\rho,\max} < 1$) is a fixed point of $\mathcal{B}_{c,\rho}$. -/
theorem genBellmanOp_bellmanTargetFixedPoint {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (R : S → A → ℝ) {πb : Matrix S A ℝ}
    (hπb : IsStochasticMatrix πb) (c : S → A → ℝ) {ρ : S → A → ℝ} (hρ : ∀ s a, 0 ≤ ρ s a)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1) (n : ℕ) :
    genBellmanOp P R πb c ρ γ n (bellmanTargetFixedPoint P R πb ρ γ) =
      bellmanTargetFixedPoint P R πb ρ γ := by
  ext sa
  rw [genBellmanOp_apply, bellmanTargetOp_bellmanTargetFixedPoint hP R hπb hρ hγ₀ hD,
    sub_self, traceOp_zero, Pi.zero_apply, zero_add]

/-- Under Assumption 1 (`IsBehaviorErgodic`), $\tilde{\mathcal{B}}_{c,\rho}$ and
$\mathcal{B}_{c,\rho}$ have the exact same fixed points (`main.tex:107`). -/
theorem asyncGenBellmanOp_fixedPoint_iff_genBellmanOp_fixedPoint [DecidableEq S]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (R : S → A → ℝ)
    {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    (c ρ : S → A → ℝ) (γ : ℝ) (n : ℕ) (Q : S × A → ℝ) :
    asyncGenBellmanOp P R πb c ρ γ n Q = Q ↔ genBellmanOp P R πb c ρ γ n Q = Q := by
  constructor <;> intro hQ <;> ext sa
  · have hsa := congr_fun hQ sa
    rw [asyncGenBellmanOp_apply, add_eq_right, mul_eq_zero] at hsa
    have htr : traceOp P πb c γ n (bellmanTargetOp P R πb ρ γ Q - Q) sa = 0 :=
      hsa.resolve_left (stateActionStationary_pos hP hπb hErg sa).ne'
    rw [genBellmanOp_apply, htr, zero_add]
  · have hsa := congr_fun hQ sa
    rw [genBellmanOp_apply, add_eq_right] at hsa
    rw [asyncGenBellmanOp_apply, hsa, mul_zero, zero_add]

/-- Uniqueness of the fixed point of $\tilde{\mathcal{B}}_{c,\rho}$: any $Q$ satisfying
$\tilde{\mathcal{B}}_{c,\rho}(Q) = Q$ equals $Q^{\pi,\rho}$. -/
theorem eq_bellmanTargetFixedPoint_of_asyncGenBellmanOp_fixedPt [DecidableEq S]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (R : S → A → ℝ)
    {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {c ρ : S → A → ℝ} (hcr : IsImportanceRatios c ρ) (hcρ : ∀ s a, c s a ≤ ρ s a)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1) {n : ℕ} (hn : 1 ≤ n)
    {Q : S × A → ℝ} (hQ : asyncGenBellmanOp P R πb c ρ γ n Q = Q) :
    Q = bellmanTargetFixedPoint P R πb ρ γ := by
  have _ : Nonempty A := nonempty_action_of_isStochasticMatrix hπb
  exact (contractingWith_asyncGenBellmanOp hP R hπb hErg hcr hcρ hγ₀ hD hn).fixedPoint_unique' hQ
    (asyncGenBellmanOp_bellmanTargetFixedPoint hP R hπb c hcr.rho_nonneg hγ₀ hD n)

/-- Uniqueness of the fixed point of $\mathcal{B}_{c,\rho}$: any $Q$ satisfying
$\mathcal{B}_{c,\rho}(Q) = Q$ equals $Q^{\pi,\rho}$. -/
theorem eq_bellmanTargetFixedPoint_of_genBellmanOp_fixedPt [DecidableEq S]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (R : S → A → ℝ)
    {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {c ρ : S → A → ℝ} (hcr : IsImportanceRatios c ρ) (hcρ : ∀ s a, c s a ≤ ρ s a)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1) {n : ℕ} (hn : 1 ≤ n)
    {Q : S × A → ℝ} (hQ : genBellmanOp P R πb c ρ γ n Q = Q) :
    Q = bellmanTargetFixedPoint P R πb ρ γ :=
  eq_bellmanTargetFixedPoint_of_asyncGenBellmanOp_fixedPt hP R hπb hErg hcr hcρ hγ₀ hD hn
    ((asyncGenBellmanOp_fixedPoint_iff_genBellmanOp_fixedPoint hP R hπb hErg c ρ γ n Q).mpr hQ)

/-- Characterization of fixed points of $\tilde{\mathcal{B}}_{c,\rho}$:
$\tilde{\mathcal{B}}_{c,\rho}(Q) = Q \iff Q = Q^{\pi,\rho}$. -/
theorem asyncGenBellmanOp_fixedPoint_iff_bellmanTargetFixedPoint [DecidableEq S]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (R : S → A → ℝ)
    {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {c ρ : S → A → ℝ} (hcr : IsImportanceRatios c ρ) (hcρ : ∀ s a, c s a ≤ ρ s a)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1) {n : ℕ} (hn : 1 ≤ n)
    (Q : S × A → ℝ) :
    asyncGenBellmanOp P R πb c ρ γ n Q = Q ↔ Q = bellmanTargetFixedPoint P R πb ρ γ :=
  ⟨eq_bellmanTargetFixedPoint_of_asyncGenBellmanOp_fixedPt hP R hπb hErg hcr hcρ hγ₀ hD hn,
    fun h ↦ h ▸ asyncGenBellmanOp_bellmanTargetFixedPoint hP R hπb c hcr.rho_nonneg hγ₀ hD n⟩

/-- Characterization of fixed points of $\mathcal{B}_{c,\rho}$:
$\mathcal{B}_{c,\rho}(Q) = Q \iff Q = Q^{\pi,\rho}$. -/
theorem genBellmanOp_fixedPoint_iff_bellmanTargetFixedPoint [DecidableEq S]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (R : S → A → ℝ)
    {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {c ρ : S → A → ℝ} (hcr : IsImportanceRatios c ρ) (hcρ : ∀ s a, c s a ≤ ρ s a)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1) {n : ℕ} (hn : 1 ≤ n)
    (Q : S × A → ℝ) :
    genBellmanOp P R πb c ρ γ n Q = Q ↔ Q = bellmanTargetFixedPoint P R πb ρ γ :=
  (asyncGenBellmanOp_fixedPoint_iff_genBellmanOp_fixedPoint hP R hπb hErg c ρ γ n Q).symm.trans
    (asyncGenBellmanOp_fixedPoint_iff_bellmanTargetFixedPoint hP R hπb hErg hcr hcρ hγ₀ hD hn Q)

/-- Characterization of fixed points of $\mathcal{H}_\rho$:
$\mathcal{H}_\rho(Q) = Q \iff Q = Q^{\pi,\rho}$. -/
theorem bellmanTargetOp_fixedPoint_iff_bellmanTargetFixedPoint {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (R : S → A → ℝ) {πb : Matrix S A ℝ}
    (hπb : IsStochasticMatrix πb) {ρ : S → A → ℝ} (hρ : ∀ s a, 0 ≤ ρ s a)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1) (Q : S × A → ℝ) :
    bellmanTargetOp P R πb ρ γ Q = Q ↔ Q = bellmanTargetFixedPoint P R πb ρ γ :=
  ⟨eq_bellmanTargetFixedPoint_of_fixedPt hP R hπb hρ hγ₀ hD,
    fun h ↦ h ▸ bellmanTargetOp_bellmanTargetFixedPoint hP R hπb hρ hγ₀ hD⟩

/-- Exact fixed-point equivalence between $\tilde{\mathcal{B}}_{c,\rho}$ and $\mathcal{H}_\rho$
(`main.tex:109`). -/
theorem asyncGenBellmanOp_fixedPoint_iff_bellmanTargetOp_fixedPoint [DecidableEq S]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (R : S → A → ℝ)
    {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {c ρ : S → A → ℝ} (hcr : IsImportanceRatios c ρ) (hcρ : ∀ s a, c s a ≤ ρ s a)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1) {n : ℕ} (hn : 1 ≤ n)
    (Q : S × A → ℝ) :
    asyncGenBellmanOp P R πb c ρ γ n Q = Q ↔ bellmanTargetOp P R πb ρ γ Q = Q :=
  (asyncGenBellmanOp_fixedPoint_iff_bellmanTargetFixedPoint
    hP R hπb hErg hcr hcρ hγ₀ hD hn Q).trans
    (bellmanTargetOp_fixedPoint_iff_bellmanTargetFixedPoint hP R hπb hcr.rho_nonneg hγ₀ hD Q).symm

/-- Exact fixed-point equivalence between $\mathcal{B}_{c,\rho}$ and $\mathcal{H}_\rho$
(`main.tex:109`). -/
theorem genBellmanOp_fixedPoint_iff_bellmanTargetOp_fixedPoint [DecidableEq S]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (R : S → A → ℝ)
    {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {c ρ : S → A → ℝ} (hcr : IsImportanceRatios c ρ) (hcρ : ∀ s a, c s a ≤ ρ s a)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1) {n : ℕ} (hn : 1 ≤ n)
    (Q : S × A → ℝ) :
    genBellmanOp P R πb c ρ γ n Q = Q ↔ bellmanTargetOp P R πb ρ γ Q = Q :=
  (genBellmanOp_fixedPoint_iff_bellmanTargetFixedPoint
    hP R hπb hErg hcr hcρ hγ₀ hD hn Q).trans
    (bellmanTargetOp_fixedPoint_iff_bellmanTargetFixedPoint hP R hπb hcr.rho_nonneg hγ₀ hD Q).symm

/-- Value-iteration convergence $\tilde{\mathcal{B}}_{c,\rho}^k(Q_0) \to Q^{\pi,\rho}$ as
$k \to \infty$ from any initial $Q_0$. -/
theorem tendsto_iterate_asyncGenBellmanOp [DecidableEq S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (R : S → A → ℝ) {πb : Matrix S A ℝ}
    (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {c ρ : S → A → ℝ} (hcr : IsImportanceRatios c ρ) (hcρ : ∀ s a, c s a ≤ ρ s a)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1) {n : ℕ} (hn : 1 ≤ n)
    (Q₀ : S × A → ℝ) :
    Tendsto (fun k : ℕ ↦ (asyncGenBellmanOp P R πb c ρ γ n)^[k] Q₀) atTop
      (nhds (bellmanTargetFixedPoint P R πb ρ γ)) := by
  have _ : Nonempty A := nonempty_action_of_isStochasticMatrix hπb
  have hcontr := contractingWith_asyncGenBellmanOp hP R hπb hErg hcr hcρ hγ₀ hD hn
  have hfp : hcontr.fixedPoint (asyncGenBellmanOp P R πb c ρ γ n) =
      bellmanTargetFixedPoint P R πb ρ γ :=
    eq_bellmanTargetFixedPoint_of_asyncGenBellmanOp_fixedPt hP R hπb hErg hcr hcρ hγ₀ hD hn
      hcontr.fixedPoint_isFixedPt
  rw [← hfp]
  exact hcontr.tendsto_iterate_fixedPoint Q₀

end FixedPointUniqueness

end Papers.arxiv_2106_12729
