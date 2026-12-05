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

public import Papers.arxiv_2106_12729.Defs

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Generalized Off-Policy Bellman Operators: Trajectory Bridges, Fixed Points, and Substochasticity

Trajectory expectation identities, target Bellman contraction and fixed-point bounds, affine
decomposition, and substochasticity with modulus $\omega$ for `arXiv:2106.12729v1`
(*Finite-Sample Analysis of Off-Policy TD-Learning via Generalized Bellman Operators*).

## Main declarations

* `Papers.arxiv_2106_12729.bellmanTargetOp_eq_expectation`,
  `Papers.arxiv_2106_12729.traceOp_eq_expectation`,
  `Papers.arxiv_2106_12729.valueFunction_eq_expectation`: probabilistic trajectory bridges
  connecting $\mathcal{H}_\rho$, $\mathcal{T}_c$, and $Q^\pi$ to
  `TauCeti.Probability.markovChainLaw`.
* `Papers.arxiv_2106_12729.contractingWith_bellmanTargetOp`,
  `Papers.arxiv_2106_12729.bellmanTargetOp_bellmanTargetFixedPoint`,
  `Papers.arxiv_2106_12729.eq_bellmanTargetFixedPoint_of_fixedPt`,
  `Papers.arxiv_2106_12729.valueFunction_sub_bellmanTargetFixedPoint_norm_le`,
  `Papers.arxiv_2106_12729.bellmanTargetFixedPoint_norm_le`,
  `Papers.arxiv_2106_12729.bellmanTargetFixedPoint_nonneg`,
  `Papers.arxiv_2106_12729.bellmanTargetFixedPoint_eq_valueFunction`: contraction,
  uniqueness, norm bounds, nonnegativity, and unbiasedness of $Q^{\pi,\rho}$.
* `Papers.arxiv_2106_12729.valueFunction_ne_bellmanTargetFixedPoint_identityMDP`,
  `Papers.arxiv_2106_12729.exists_mdp_valueFunction_ne_bellmanTargetFixedPoint_of_single_ne`,
  `Papers.arxiv_2106_12729.exists_concrete_valueFunction_ne_bellmanTargetFixedPoint`:
  fixed-point mismatch when $\rho$ differs from $\pi / \pi_b$ at a single pair and a concrete
  ergodic `Fin 2 × Fin 2` witness.
* `Papers.arxiv_2106_12729.asyncBellmanMatrix`,
  `Papers.arxiv_2106_12729.asyncBellmanBias`,
  `Papers.arxiv_2106_12729.asyncGenBellmanOp_eq_affine`: explicit affine representation
  $\tilde{\mathcal{B}}_{c,\rho}(Q) = A Q + b$.
* `Papers.arxiv_2106_12729.omegaModulus_pos`,
  `Papers.arxiv_2106_12729.omegaModulus_le_one`,
  `Papers.arxiv_2106_12729.omegaModulus_lt_one_of_nontrivial`,
  `Papers.arxiv_2106_12729.isSubstochasticWithModulus_asyncBellmanMatrix`: modulus bounds and
  substochasticity of $A$ with modulus $\omega$.

## Source correspondence

Corresponds to `arXiv:2106.12729v1`:
* `main.tex`: trajectory bridges.
* `main.tex` & `appendix.tex` Section A.1: contraction and $Q^{\pi,\rho}$
  error/norm bounds.
* `appendix.tex`: fixed-point separation on an identity MDP.
* `main.tex` & `appendix.tex`: affine
  form $\tilde{\mathcal{B}}_{c,\rho}(Q) = A Q + b$.
* `main.tex` & `appendix.tex` Section A.4: substochasticity of $A$
  with modulus $\omega$.

## Formalization Notes

In `appendix.tex`, the fixed-point mismatch claim is stated for
any single pair $(s_0, a_0)$ with $\rho(s_0, a_0) \ne \pi(a_0 \mid s_0)/\pi_b(a_0 \mid s_0)$ by
claiming $Q^\pi(s,a)=0$ for $(s,a)\ne(s_0,a_0)$ on the identity-transition MDP. At $(s_0,a)$ for
$a\ne a_0$, $Q^\pi(s_0,a)=\gamma\pi(a_0\mid s_0)/(1-\gamma)$ can be nonzero, allowing
multi-action cancellations; we formalize the sound single-disagreement theorem and a concrete
witness (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2106_12729

open scoped BigOperators Matrix NNReal ENNReal
open Finset Matrix MeasureTheory ProbabilityTheory

/-! ### 1. Probabilistic Trajectory Bridges -/

section TrajectoryBridges

variable {S A : Type*}

private lemma targetKernelMatrix_const_one (P : S → A → S → ℝ) (π : Matrix S A ℝ) :
    targetKernelMatrix P π (fun _ _ ↦ 1) = stateActionMatrix P π := by
  ext u v; rw [targetKernelMatrix_apply, stateActionMatrix_apply, mul_one]

private lemma probVecMeasure_diracVec_eq_dirac {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (v₀ : V) :
    let dv : V → ℝ := fun v ↦ if v = v₀ then 1 else 0
    have h0 : ∀ v, 0 ≤ dv v := fun v ↦ by dsimp [dv]; split_ifs <;> norm_num
    have h1 : ∑ v : V, dv v = 1 := by simp [dv]
    probVecMeasure dv h0 h1 = Measure.dirac v₀ := by
  intro dv h0 h1
  refine Measure.ext_of_singleton fun v ↦ ?_
  rw [probVecMeasure_apply_singleton, Measure.dirac_apply' _ (measurableSet_singleton v)]
  by_cases hv : v = v₀ <;> simp [dv, hv]

private lemma integral_markovChainLaw_dirac_prefix {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (v₀ : V)
    {M : Matrix V V ℝ} (hM_nonneg : ∀ u v, 0 ≤ M u v) (hM_row : ∀ u, ∑ v : V, M u v = 1)
    (m : ℕ) (G : (Fin (m + 1) → V) → ℝ) :
    ∫ ω, G (fun i : Fin (m + 1) ↦ ω i)
      ∂(TauCeti.Probability.markovChainLaw (Measure.dirac v₀)
        (stochasticMatrixKernel M hM_nonneg hM_row)) =
      ∑ p : Fin (m + 1) → V,
        (if p 0 = v₀ then ∏ i : Fin m, M (p i.castSucc) (p i.succ) else 0) * G p := by
  let dv : V → ℝ := fun v ↦ if v = v₀ then 1 else 0
  have h0 : ∀ v, 0 ≤ dv v := fun v ↦ by dsimp [dv]; split_ifs <;> norm_num
  have h1 : ∑ v : V, dv v = 1 := by simp [dv]
  rw [← probVecMeasure_diracVec_eq_dirac v₀,
    integral_markovChainLaw_prefix h0 h1 hM_nonneg hM_row m G]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp only [dv]
  split_ifs <;> simp

private lemma iterate_mulVec_eq_prefix_sum {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (Q : V → ℝ) :
    ∀ (i : ℕ) (v₀ : V),
      ((fun v ↦ M *ᵥ v)^[i] Q) v₀ =
        ∑ p : Fin (i + 1) → V,
          (if p 0 = v₀ then ∏ j : Fin i, M (p j.castSucc) (p j.succ) else 0) *
            Q (p (Fin.last i))
  | 0, v₀ => by
      simp only [Function.iterate_zero_apply, Fin.last_zero]
      symm
      rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) V) _
        (fun x : V ↦ (if x = v₀ then (1 : ℝ) else 0) * Q x) (fun _ ↦ by simp)]
      simp
  | i + 1, v₀ => by
      have hih := iterate_mulVec_eq_prefix_sum M Q i
      rw [Function.iterate_succ_apply', Matrix.mulVec, dotProduct]
      calc
        ∑ v₁ : V, M v₀ v₁ * ((fun v ↦ M *ᵥ v)^[i] Q) v₁
            = ∑ q : Fin (i + 1) → V,
                M v₀ (q 0) * (∏ j : Fin i, M (q j.castSucc) (q j.succ)) *
                  Q (q (Fin.last i)) := by
              simp_rw [hih, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [Finset.sum_eq_single (q 0)
                (fun x _ hx ↦ by simp only [hx.symm, ite_false, zero_mul, mul_zero])
                (fun h ↦ absurd (Finset.mem_univ _) h)]
              simp [mul_assoc]
        _ = ∑ p : Fin (i + 2) → V,
              (if p 0 = v₀ then ∏ j : Fin (i + 1), M (p j.castSucc) (p j.succ) else 0) *
                Q (p (Fin.last (i + 1))) := by
              symm
              rw [Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (i + 2) ↦ V)).symm _
                (fun x : V × (Fin (i + 1) → V) ↦
                  (if x.1 = v₀ then
                    M x.1 (x.2 0) * ∏ j : Fin i, M (x.2 j.castSucc) (x.2 j.succ)
                  else 0) * Q (x.2 (Fin.last i)))
                (fun p ↦ by
                  simp only [Fin.consEquiv_symm_apply, Fin.prod_univ_succ, Fin.castSucc_zero,
                    Fin.succ_zero_eq_one, Fin.castSucc_succ, Fin.tail, Fin.succ_last]),
                Fintype.sum_prod_type]
              rw [Finset.sum_eq_single v₀
                (fun x _ hx ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx])
                (fun h ↦ absurd (Finset.mem_univ _) h)]
              simp

private lemma traceOp_term_eq_expectation [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {πb : Matrix S A ℝ}
    (hπb : IsStochasticMatrix πb) (c : S → A → ℝ) (i : ℕ) (Q : S × A → ℝ) (sa : S × A) :
    ((fun v ↦ targetKernelMatrix P πb c *ᵥ v)^[i] Q) sa =
      ∫ ω, (∏ j : Fin i, c (ω (j.1 + 1)).1 (ω (j.1 + 1)).2) * Q (ω i)
        ∂(TauCeti.Probability.markovChainLaw (Measure.dirac sa)
          (stochasticMatrixKernel (stateActionMatrix P πb)
            (isStochasticMatrix_stateActionMatrix hP hπb).nonneg
            (isStochasticMatrix_stateActionMatrix hP hπb).row_sum)) := by
  let hSA := isStochasticMatrix_stateActionMatrix hP hπb
  let μ := TauCeti.Probability.markovChainLaw (Measure.dirac sa)
    (stochasticMatrixKernel (stateActionMatrix P πb) hSA.nonneg hSA.row_sum)
  let G : (Fin (i + 1) → S × A) → ℝ := fun p ↦
    (∏ j : Fin i, c (p ⟨j.1 + 1, by omega⟩).1 (p ⟨j.1 + 1, by omega⟩).2) * Q (p (Fin.last i))
  have hint := integral_markovChainLaw_dirac_prefix sa hSA.nonneg hSA.row_sum i G
  change _ = ∫ ω, G (fun k : Fin (i + 1) ↦ ω k) ∂μ
  rw [hint, iterate_mulVec_eq_prefix_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp only [G]
  split_ifs with hp
  · have hprod : (∏ j : Fin i, stateActionMatrix P πb (p j.castSucc) (p j.succ)) *
        (∏ j : Fin i, c (p ⟨j.1 + 1, by omega⟩).1 (p ⟨j.1 + 1, by omega⟩).2) =
        ∏ j : Fin i, targetKernelMatrix P πb c (p j.castSucc) (p j.succ) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [stateActionMatrix_apply, targetKernelMatrix_apply]; rfl
    rw [← hprod, mul_assoc]
  · simp

/-- Trajectory expectation identity for the off-policy target Bellman operator $\mathcal{H}_\rho$:
$[\mathcal{H}_\rho(Q)](s,a) = \mathcal{R}(s,a) + \gamma\,\mathbb{E}_{\pi_b}[\rho(S_1,A_1)
Q(S_1,A_1) \mid S_0=s, A_0=a]$. -/
theorem bellmanTargetOp_eq_expectation [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (R : S → A → ℝ)
    {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) (ρ : S → A → ℝ) (γ : ℝ)
    (Q : S × A → ℝ) (sa : S × A) :
    bellmanTargetOp P R πb ρ γ Q sa =
      R sa.1 sa.2 + γ * ∫ ω, ρ (ω 1).1 (ω 1).2 * Q (ω 1)
        ∂(TauCeti.Probability.markovChainLaw (Measure.dirac sa)
          (stochasticMatrixKernel (stateActionMatrix P πb)
            (isStochasticMatrix_stateActionMatrix hP hπb).nonneg
            (isStochasticMatrix_stateActionMatrix hP hπb).row_sum)) := by
  have h1 := traceOp_term_eq_expectation hP hπb ρ 1 Q sa
  simp only [Function.iterate_one, Fin.prod_univ_one, Fin.val_zero, zero_add] at h1
  rw [bellmanTargetOp_def]
  exact congrArg (fun x ↦ R sa.1 sa.2 + γ * x) h1

/-- Trajectory expectation identity for the multi-step trace operator $\mathcal{T}_c$:
$[\mathcal{T}_c(Q)](s,a) = \sum_{i=0}^{n-1} \gamma^i\,\mathbb{E}_{\pi_b}[\prod_{j=1}^i
c(S_j, A_j)\,Q(S_i, A_i) \mid S_0=s, A_0=a]$. -/
theorem traceOp_eq_expectation [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {πb : Matrix S A ℝ}
    (hπb : IsStochasticMatrix πb) (c : S → A → ℝ) (γ : ℝ) (n : ℕ)
    (Q : S × A → ℝ) (sa : S × A) :
    traceOp P πb c γ n Q sa =
      ∑ i ∈ Finset.range n, γ ^ i * ∫ ω,
        (∏ j : Fin i, c (ω (j.1 + 1)).1 (ω (j.1 + 1)).2) * Q (ω i)
          ∂(TauCeti.Probability.markovChainLaw (Measure.dirac sa)
            (stochasticMatrixKernel (stateActionMatrix P πb)
              (isStochasticMatrix_stateActionMatrix hP hπb).nonneg
              (isStochasticMatrix_stateActionMatrix hP hπb).row_sum)) := by
  rw [traceOp_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [traceOp_term_eq_expectation hP hπb c i Q sa]

/-- Infinite-horizon trajectory expectation formula for the state-action value function:
$Q^\pi(s,a) = \mathbb{E}_\pi[\sum_{k=0}^\infty \gamma^k \mathcal{R}(S_k, A_k) \mid
S_0=s, A_0=a]$. -/
theorem valueFunction_eq_expectation [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {R : S → A → ℝ}
    (hR : IsRewardFunction R) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (sa : S × A) :
    valueFunction P R π γ sa =
      ∫ ω, (∑' k : ℕ, γ ^ k * R (ω k).1 (ω k).2)
        ∂(TauCeti.Probability.markovChainLaw (Measure.dirac sa)
          (stochasticMatrixKernel (stateActionMatrix P π)
            (isStochasticMatrix_stateActionMatrix hP hπ).nonneg
            (isStochasticMatrix_stateActionMatrix hP hπ).row_sum)) := by
  let hSA := isStochasticMatrix_stateActionMatrix hP hπ
  let μ := TauCeti.Probability.markovChainLaw (Measure.dirac sa)
    (stochasticMatrixKernel (stateActionMatrix P π) hSA.nonneg hSA.row_sum)
  let F : ℕ → (ℕ → S × A) → ℝ := fun k ω ↦ γ ^ k * R (ω k).1 (ω k).2
  have hmeas : ∀ k : ℕ, Measurable (F k) := fun k ↦
    measurable_const.mul ((Measurable.of_discrete (f := fun p : S × A ↦ R p.1 p.2)).comp
      (measurable_pi_apply k))
  have hbound : ∀ k ω, ‖F k ω‖ ≤ γ ^ k := fun k ω ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ k),
      abs_of_nonneg (hR.nonneg _ _)]
    exact mul_le_of_le_one_right (pow_nonneg hγ₀ k) (hR.le_one _ _)
  have hInt : ∀ k : ℕ, Integrable (F k) μ := fun k ↦
    Integrable.of_bound (hmeas k).aestronglyMeasurable (γ ^ k)
      (Filter.Eventually.of_forall (hbound k))
  have hNormSum : Summable (fun k : ℕ ↦ ∫ ω, ‖F k ω‖ ∂μ) :=
    (summable_geometric_of_lt_one hγ₀ hγ₁).of_nonneg_of_le
      (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦
      (integral_mono (hInt k).norm (integrable_const _) (hbound k)).trans_eq (by simp)
  rw [← integral_tsum_of_summable_integral_norm hInt hNormSum, valueFunction_def]
  refine tsum_congr fun k ↦ ?_
  have hk := traceOp_term_eq_expectation hP hπ (fun _ _ ↦ 1) k (fun p : S × A ↦ R p.1 p.2) sa
  rw [targetKernelMatrix_const_one] at hk
  simp only [Finset.prod_const_one, one_mul] at hk
  dsimp only [F, μ]
  rw [hk, integral_const_mul]

end TrajectoryBridges

/-! ### 2. Contraction, Fixed Point, and Bounds for $\mathcal{H}_\rho$ (Proposition 1) -/

section TargetBellmanProposition

variable {S A : Type*} [Fintype S]

private lemma targetKernelMatrix_nonneg {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {πb : Matrix S A ℝ} (hπb : ∀ s a, 0 ≤ πb s a) {w : S → A → ℝ} (hw : ∀ s a, 0 ≤ w s a)
    (u v : S × A) : 0 ≤ targetKernelMatrix P πb w u v := by
  rw [targetKernelMatrix_apply]
  exact mul_nonneg (mul_nonneg (hP.nonneg u.1 u.2 v.1) (hπb v.1 v.2)) (hw v.1 v.2)

variable [Fintype A]

private lemma dMax_const_one [Nonempty S] {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    dMax π (fun _ _ ↦ 1) = 1 := by
  refine le_antisymm (dMax_le_iff.mpr fun s ↦ by simp [dVec_apply, hπ.row_sum s]) ?_
  let s₀ := Classical.arbitrary S
  simpa [dVec_apply, hπ.row_sum s₀] using dVec_le_dMax π (fun _ _ ↦ 1) s₀

private lemma mul_dMax_const_one_lt_one [Nonempty S] {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) {γ : ℝ} (hγ₁ : γ < 1) :
    γ * dMax π (fun _ _ ↦ 1) < 1 := by
  rwa [dMax_const_one hπ, mul_one]

private lemma iterate_targetKernelMatrix_nonneg {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {πb : Matrix S A ℝ} (hπb : ∀ s a, 0 ≤ πb s a)
    {w : S → A → ℝ} (hw : ∀ s a, 0 ≤ w s a) {v₀ : S × A → ℝ} (hv₀ : ∀ p, 0 ≤ v₀ p) :
    ∀ (k : ℕ) (p : S × A), 0 ≤ ((fun v ↦ targetKernelMatrix P πb w *ᵥ v)^[k] v₀) p
  | 0, p => hv₀ p
  | k + 1, p => by
      rw [Function.iterate_succ_apply']
      exact Finset.sum_nonneg fun q _ ↦
        mul_nonneg (targetKernelMatrix_nonneg hP hπb hw p q)
          (iterate_targetKernelMatrix_nonneg hP hπb hw hv₀ k q)

private lemma abs_targetKernelMatrix_mulVec_le [Nonempty S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb)
    {w : S → A → ℝ} (hw : ∀ s a, 0 ≤ w s a) (v : S × A → ℝ) (sa : S × A) :
    |(targetKernelMatrix P πb w *ᵥ v) sa| ≤ dMax πb w * ‖v‖ := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, targetKernelMatrix_apply]
  calc
    |∑ s' : S, ∑ a' : A, P sa.1 sa.2 s' * πb s' a' * w s' a' * v (s', a')|
        ≤ ∑ s' : S, ∑ a' : A, |P sa.1 sa.2 s' * πb s' a' * w s' a' * v (s', a')| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ s' : S, P sa.1 sa.2 s' * ∑ a' : A, πb s' a' * w s' a' * |v (s', a')| := by
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (hP.nonneg sa.1 sa.2 s')
            (hπb.nonneg s' a')) (hw s' a'))]
          ring
    _ ≤ ∑ s' : S, P sa.1 sa.2 s' * ∑ a' : A, πb s' a' * w s' a' * ‖v‖ :=
          Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun a' _ ↦ mul_le_mul_of_nonneg_left
              (Real.norm_eq_abs (v (s', a')) ▸ norm_le_pi_norm v (s', a'))
              (mul_nonneg (hπb.nonneg s' a') (hw s' a')))
            (hP.nonneg sa.1 sa.2 s')
    _ = (∑ s' : S, P sa.1 sa.2 s' * dVec πb w s') * ‖v‖ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          rw [← Finset.sum_mul, dVec_apply, mul_assoc]
    _ ≤ (∑ s' : S, P sa.1 sa.2 s' * dMax πb w) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun s' _ ↦
            mul_le_mul_of_nonneg_left (dVec_le_dMax πb w s') (hP.nonneg sa.1 sa.2 s'))
            (norm_nonneg v)
    _ = dMax πb w * ‖v‖ := by rw [← Finset.sum_mul, hP.sum_eq_one sa.1 sa.2, one_mul]

private lemma norm_iterate_targetKernelMatrix_le [Nonempty S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb)
    {w : S → A → ℝ} (hw : ∀ s a, 0 ≤ w s a) (v₀ : S × A → ℝ) :
    ∀ k : ℕ, ‖(fun v ↦ targetKernelMatrix P πb w *ᵥ v)^[k] v₀‖ ≤ dMax πb w ^ k * ‖v₀‖
  | 0 => by simp
  | k + 1 => by
      rw [Function.iterate_succ_apply', pi_norm_le_iff_of_nonneg
        (mul_nonneg (pow_nonneg (dMax_nonneg hπb.nonneg hw) _) (norm_nonneg v₀))]
      intro sa
      rw [Real.norm_eq_abs, pow_succ', mul_assoc]
      exact (abs_targetKernelMatrix_mulVec_le hP hπb hw _ sa).trans
        (mul_le_mul_of_nonneg_left (norm_iterate_targetKernelMatrix_le hP hπb hw v₀ k)
          (dMax_nonneg hπb.nonneg hw))

private lemma fixedPt_eq_tsum_targetKernel [Nonempty S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (R : S → A → ℝ) {πb : Matrix S A ℝ}
    (hπb : IsStochasticMatrix πb) {w : S → A → ℝ} (hw : ∀ s a, 0 ≤ w s a)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb w < 1) :
    let step : (S × A → ℝ) → (S × A → ℝ) := fun v ↦ targetKernelMatrix P πb w *ᵥ v
    let r₀ : S × A → ℝ := fun p ↦ R p.1 p.2
    let Q := fun sa : S × A ↦ ∑' k : ℕ, γ ^ k * (step^[k] r₀) sa
    (∀ sa, Summable (fun k : ℕ ↦ γ ^ k * (step^[k] r₀) sa)) ∧
      bellmanTargetOp P R πb w γ Q = Q := by
  intro step r₀ Q
  have hsum : ∀ sa, Summable (fun k : ℕ ↦ γ ^ k * (step^[k] r₀) sa) := fun sa ↦ by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (mul_nonneg hγ₀ (dMax_nonneg hπb.nonneg hw)) hD).mul_right
        ‖r₀‖)
      fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ k), mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (step^[k] r₀) sa).trans
        (norm_iterate_targetKernelMatrix_le hP hπb hw r₀ k))
      (pow_nonneg hγ₀ k)
  refine ⟨hsum, ?_⟩
  ext sa
  have hsplit : Q sa = R sa.1 sa.2 + ∑' k : ℕ, γ ^ (k + 1) * (step^[k + 1] r₀) sa := by
    dsimp only [Q]
    rw [(hsum sa).tsum_eq_zero_add]
    simp only [pow_zero, Function.iterate_zero_apply, one_mul]; rfl
  rw [hsplit, bellmanTargetOp_def]
  refine congrArg (R sa.1 sa.2 + ·) ?_
  have hterm : ∀ k : ℕ, γ ^ (k + 1) * (step^[k + 1] r₀) sa =
      ∑ q : S × A, γ * targetKernelMatrix P πb w sa q * (γ ^ k * (step^[k] r₀) q) := fun k ↦ by
    rw [pow_succ' γ k, Function.iterate_succ_apply' step k]
    simp only [step, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (fun q _ ↦ (hsum q).mul_left _)]
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  dsimp only [Q]
  rw [tsum_mul_left, mul_assoc]

/-- Summability of the Neumann series defining `bellmanTargetFixedPoint` when $\gamma \ge 0$ and
$\gamma D_{\rho,\max} < 1$. -/
theorem summable_bellmanTargetFixedPoint [Nonempty S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (R : S → A → ℝ) {πb : Matrix S A ℝ}
    (hπb : IsStochasticMatrix πb) {ρ : S → A → ℝ} (hρ : ∀ s a, 0 ≤ ρ s a)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1) (sa : S × A) :
    Summable (fun k : ℕ ↦ γ ^ k *
      ((fun v ↦ targetKernelMatrix P πb ρ *ᵥ v)^[k] (fun p : S × A ↦ R p.1 p.2)) sa) :=
  (fixedPt_eq_tsum_targetKernel hP R hπb hρ hγ₀ hD).1 sa

/-- The target Bellman operator $\mathcal{H}_\rho$ is a contraction with respect to the
$\ell_\infty$-norm with contraction factor $\gamma D_{\rho,\max}$ whenever $\gamma \ge 0$ and
$\gamma D_{\rho,\max} < 1$. -/
theorem contractingWith_bellmanTargetOp [Nonempty S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (R : S → A → ℝ) {πb : Matrix S A ℝ}
    (hπb : IsStochasticMatrix πb) {ρ : S → A → ℝ} (hρ : ∀ s a, 0 ≤ ρ s a)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1) :
    ContractingWith ⟨γ * dMax πb ρ, mul_nonneg hγ₀ (dMax_nonneg hπb.nonneg hρ)⟩
      (bellmanTargetOp P R πb ρ γ) := by
  refine ⟨by exact_mod_cast hD, LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ ?_⟩
  refine (dist_pi_le_iff (mul_nonneg (mul_nonneg hγ₀ (dMax_nonneg hπb.nonneg hρ))
    dist_nonneg)).mpr fun sa ↦ ?_
  rw [Real.dist_eq, bellmanTargetOp_def, bellmanTargetOp_def]
  simp only [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hγ₀]
  rw [← Pi.sub_apply, ← Matrix.mulVec_sub]
  exact (mul_le_mul_of_nonneg_left
    (abs_targetKernelMatrix_mulVec_le hP hπb hρ (Q₁ - Q₂) sa) hγ₀).trans_eq (by
      change γ * (dMax πb ρ * ‖Q₁ - Q₂‖) = γ * dMax πb ρ * dist Q₁ Q₂
      rw [← mul_assoc, dist_eq_norm])

/-- Fixed-point equation $\mathcal{H}_\rho(Q^{\pi,\rho}) = Q^{\pi,\rho}$. -/
theorem bellmanTargetOp_bellmanTargetFixedPoint [Nonempty S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (R : S → A → ℝ) {πb : Matrix S A ℝ}
    (hπb : IsStochasticMatrix πb) {ρ : S → A → ℝ} (hρ : ∀ s a, 0 ≤ ρ s a)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1) :
    bellmanTargetOp P R πb ρ γ (bellmanTargetFixedPoint P R πb ρ γ) =
      bellmanTargetFixedPoint P R πb ρ γ := by
  simpa only [bellmanTargetFixedPoint_def] using
    (fixedPt_eq_tsum_targetKernel hP R hπb hρ hγ₀ hD).2

/-- Uniqueness of the target Bellman fixed point: any $Q$ satisfying $\mathcal{H}_\rho(Q) = Q$
equals $Q^{\pi,\rho}$. -/
theorem eq_bellmanTargetFixedPoint_of_fixedPt [Nonempty S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (R : S → A → ℝ) {πb : Matrix S A ℝ}
    (hπb : IsStochasticMatrix πb) {ρ : S → A → ℝ} (hρ : ∀ s a, 0 ≤ ρ s a)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1)
    {Q : S × A → ℝ} (hQ : bellmanTargetOp P R πb ρ γ Q = Q) :
    Q = bellmanTargetFixedPoint P R πb ρ γ :=
  (contractingWith_bellmanTargetOp hP R hπb hρ hγ₀ hD).fixedPoint_unique' hQ
    (bellmanTargetOp_bellmanTargetFixedPoint hP R hπb hρ hγ₀ hD)

/-- Summability of the discounted series defining $Q^\pi(s,a)$. -/
theorem summable_valueFunction {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (R : S → A → ℝ) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (sa : S × A) :
    Summable (fun k : ℕ ↦ γ ^ k *
      ((fun v ↦ stateActionMatrix P π *ᵥ v)^[k] (fun p : S × A ↦ R p.1 p.2)) sa) := by
  let : Nonempty S := ⟨sa.1⟩
  simpa only [targetKernelMatrix_const_one] using summable_bellmanTargetFixedPoint hP R hπ
    (fun _ _ ↦ zero_le_one) hγ₀ (mul_dMax_const_one_lt_one hπ hγ₁) sa

/-- Fixed-point equation $\mathcal{H}_\pi(Q^\pi) = Q^\pi$ for the on-policy $Q$-value
function. -/
theorem policyQBellmanOp_valueFunction {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (R : S → A → ℝ) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    policyQBellmanOp P R π γ (valueFunction P R π γ) = valueFunction P R π γ := by
  ext sa
  let : Nonempty S := ⟨sa.1⟩
  have hfp := congr_fun (bellmanTargetOp_bellmanTargetFixedPoint hP R hπ (fun _ _ ↦ zero_le_one)
    hγ₀ (mul_dMax_const_one_lt_one hπ hγ₁)) sa
  simpa only [bellmanTargetOp_def, policyQBellmanOp_def, bellmanTargetFixedPoint_def,
    valueFunction_def, targetKernelMatrix_const_one] using hfp

/-- Entrywise nonnegativity of the target Bellman fixed point $Q^{\pi,\rho}$. -/
theorem bellmanTargetFixedPoint_nonneg {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {R : S → A → ℝ} (hR : IsRewardFunction R) {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb)
    {ρ : S → A → ℝ} (hρ : ∀ s a, 0 ≤ ρ s a) {γ : ℝ} (hγ₀ : 0 ≤ γ) (sa : S × A) :
    0 ≤ bellmanTargetFixedPoint P R πb ρ γ sa := by
  rw [bellmanTargetFixedPoint_def]
  exact tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg hγ₀ k)
    (iterate_targetKernelMatrix_nonneg hP hπb.nonneg hρ (fun p ↦ hR.nonneg p.1 p.2) k sa)

/-- Norm bound $\|Q^{\pi,\rho}\|_\infty \le \frac{1}{1 - \gamma D_{\rho,\max}}$ from
Proposition 1 (2). -/
theorem bellmanTargetFixedPoint_norm_le [Nonempty S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {R : S → A → ℝ} (hR : IsRewardFunction R)
    {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) {ρ : S → A → ℝ} (hρ : ∀ s a, 0 ≤ ρ s a)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1) :
    ‖bellmanTargetFixedPoint P R πb ρ γ‖ ≤ 1 / (1 - γ * dMax πb ρ) := by
  have hcontr := contractingWith_bellmanTargetOp hP R hπb hρ hγ₀ hD
  have hfp : Function.IsFixedPt (bellmanTargetOp P R πb ρ γ)
      (bellmanTargetFixedPoint P R πb ρ γ) :=
    bellmanTargetOp_bellmanTargetFixedPoint hP R hπb hρ hγ₀ hD
  have hle := hcontr.dist_le_of_fixedPoint (0 : S × A → ℝ) hfp
  have hdist0 : dist (0 : S × A → ℝ) (bellmanTargetOp P R πb ρ γ 0) ≤ 1 := by
    rw [dist_zero_left, pi_norm_le_iff_of_nonneg zero_le_one]
    intro sa
    rw [bellmanTargetOp_apply, Real.norm_eq_abs]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
      abs_of_nonneg (hR.nonneg sa.1 sa.2)]
    exact hR.le_one sa.1 sa.2
  rw [dist_zero_left] at hle
  exact hle.trans (div_le_div_of_nonneg_right hdist0 (sub_pos.mpr hD).le)

/-- Norm bound $\|Q^\pi\|_\infty \le \frac{1}{1 - \gamma}$ for a policy value function. -/
theorem valueFunction_norm_le {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {R : S → A → ℝ} (hR : IsRewardFunction R) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ‖valueFunction P R π γ‖ ≤ 1 / (1 - γ) := by
  rw [pi_norm_le_iff_of_nonneg (div_nonneg zero_le_one (sub_pos.mpr hγ₁).le)]
  intro sa
  let : Nonempty S := ⟨sa.1⟩
  have hle := bellmanTargetFixedPoint_norm_le hP hR hπ (fun _ _ ↦ zero_le_one) hγ₀
    (mul_dMax_const_one_lt_one hπ hγ₁)
  rw [dMax_const_one hπ, mul_one] at hle
  have heq : bellmanTargetFixedPoint P R π (fun _ _ ↦ 1) γ = valueFunction P R π γ := by
    ext p; simp only [bellmanTargetFixedPoint_def, valueFunction_def, targetKernelMatrix_const_one]
  rw [heq] at hle
  exact (norm_le_pi_norm (valueFunction P R π γ) sa).trans hle

/-- Bias error bound between $Q^\pi$ and $Q^{\pi,\rho}$ (Proposition 1 (1)):
$\|Q^\pi - Q^{\pi,\rho}\|_\infty \le
\frac{\gamma \max_s \sum_a |\pi(a\mid s) - \pi_b(a\mid s)\rho(s,a)|}
{(1-\gamma)(1-\gamma D_{\rho,\max})}$. -/
theorem valueFunction_sub_bellmanTargetFixedPoint_norm_le [Nonempty S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {R : S → A → ℝ} (hR : IsRewardFunction R)
    {π πb : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb)
    {ρ : S → A → ℝ} (hρ : ∀ s a, 0 ≤ ρ s a) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hD : γ * dMax πb ρ < 1) :
    ‖valueFunction P R π γ - bellmanTargetFixedPoint P R πb ρ γ‖ ≤
      (γ * Finset.univ.sup' Finset.univ_nonempty (fun s : S ↦ ∑ a : A, |π s a - πb s a * ρ s a|)) /
        ((1 - γ) * (1 - γ * dMax πb ρ)) := by
  let M : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty (fun s : S ↦ ∑ a : A, |π s a - πb s a * ρ s a|)
  have hQπ_norm : ‖valueFunction P R π γ‖ ≤ 1 / (1 - γ) :=
    valueFunction_norm_le hP hR hπ hγ₀ hγ₁
  have hcontr := contractingWith_bellmanTargetOp hP R hπb hρ hγ₀ hD
  have hfp : Function.IsFixedPt (bellmanTargetOp P R πb ρ γ)
      (bellmanTargetFixedPoint P R πb ρ γ) :=
    bellmanTargetOp_bellmanTargetFixedPoint hP R hπb hρ hγ₀ hD
  have hdist := hcontr.dist_le_of_fixedPoint (valueFunction P R π γ) hfp
  have hM_nonneg : 0 ≤ M :=
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
      (Finset.le_sup' (fun s : S ↦ ∑ a : A, |π s a - πb s a * ρ s a|)
        (Finset.mem_univ (Classical.arbitrary S)))
  have hdiff : dist (valueFunction P R π γ)
      (bellmanTargetOp P R πb ρ γ (valueFunction P R π γ)) ≤ γ * M / (1 - γ) := by
    rw [dist_pi_le_iff (div_nonneg (mul_nonneg hγ₀ hM_nonneg) (sub_pos.mpr hγ₁).le)]
    intro sa
    rw [Real.dist_eq, ← congr_fun (policyQBellmanOp_valueFunction hP R hπ hγ₀ hγ₁) sa,
      policyQBellmanOp_apply, bellmanTargetOp_apply]
    have hexpr :
        (R sa.1 sa.2 + γ * ∑ s' : S, P sa.1 sa.2 s' *
            ∑ a' : A, π s' a' * valueFunction P R π γ (s', a')) -
          (R sa.1 sa.2 + γ * ∑ s' : S, P sa.1 sa.2 s' *
            ∑ a' : A, πb s' a' * ρ s' a' * valueFunction P R π γ (s', a')) =
          γ * ∑ s' : S, P sa.1 sa.2 s' *
            ∑ a' : A, (π s' a' - πb s' a' * ρ s' a') * valueFunction P R π γ (s', a') := by
      rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun a' _ ↦ by ring
    rw [hexpr, abs_mul, abs_of_nonneg hγ₀]
    calc
      γ * |∑ s' : S, P sa.1 sa.2 s' *
          ∑ a' : A, (π s' a' - πb s' a' * ρ s' a') * valueFunction P R π γ (s', a')|
          ≤ γ * ∑ s' : S, P sa.1 sa.2 s' *
              ∑ a' : A, |π s' a' - πb s' a' * ρ s' a'| * |valueFunction P R π γ (s', a')| := by
            refine mul_le_mul_of_nonneg_left
              ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' _ ↦ ?_)) hγ₀
            rw [abs_mul, abs_of_nonneg (hP.nonneg sa.1 sa.2 s')]
            exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun a' _ ↦ by rw [abs_mul])) (hP.nonneg sa.1 sa.2 s')
      _ ≤ γ * ∑ s' : S, P sa.1 sa.2 s' * (M * (1 / (1 - γ))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s' _ ↦
            mul_le_mul_of_nonneg_left ?_ (hP.nonneg sa.1 sa.2 s')) hγ₀
          calc
            ∑ a' : A, |π s' a' - πb s' a' * ρ s' a'| * |valueFunction P R π γ (s', a')|
                ≤ ∑ a' : A, |π s' a' - πb s' a' * ρ s' a'| * (1 / (1 - γ)) :=
                  Finset.sum_le_sum fun a' _ ↦ mul_le_mul_of_nonneg_left
                    ((Real.norm_eq_abs _ ▸
                      norm_le_pi_norm (valueFunction P R π γ) (s', a')).trans hQπ_norm)
                    (abs_nonneg _)
            _ ≤ M * (1 / (1 - γ)) := by
                  rw [← Finset.sum_mul]
                  exact mul_le_mul_of_nonneg_right (Finset.le_sup'
                    (fun s : S ↦ ∑ a : A, |π s a - πb s a * ρ s a|) (Finset.mem_univ s'))
                    (div_nonneg zero_le_one (sub_pos.mpr hγ₁).le)
      _ = γ * M / (1 - γ) := by
          rw [← Finset.sum_mul, hP.sum_eq_one sa.1 sa.2, one_mul]; ring
  rw [← dist_eq_norm]
  exact hdist.trans ((div_le_div_of_nonneg_right hdiff (sub_pos.mpr hD).le).trans_eq (div_div ..))

/-- Exact fixed-point agreement $Q^{\pi,\rho} = Q^\pi$ whenever $\pi_b(a\mid s)\rho(s,a) =
\pi(a\mid s)$ for all $(s, a)$. -/
theorem bellmanTargetFixedPoint_eq_valueFunction (P : S → A → S → ℝ) (R : S → A → ℝ)
    (π πb : Matrix S A ℝ) (ρ : S → A → ℝ) (γ : ℝ)
    (heq : ∀ s a, πb s a * ρ s a = π s a) :
    bellmanTargetFixedPoint P R πb ρ γ = valueFunction P R π γ := by
  have hm : targetKernelMatrix P πb ρ = stateActionMatrix P π := by
    ext u v; rw [targetKernelMatrix_apply, stateActionMatrix_apply, mul_assoc, heq v.1 v.2]
  ext sa
  simp only [bellmanTargetFixedPoint_def, valueFunction_def, hm]

/-- Exact fixed-point agreement $Q^{\pi,\rho} = Q^\pi$ for the vanilla importance sampling ratio
$\rho(s,a) = \pi(a\mid s) / \pi_b(a\mid s)$ when $\pi_b(a\mid s) \ne 0$ everywhere. -/
theorem bellmanTargetFixedPoint_eq_valueFunction_of_vanillaISC (P : S → A → S → ℝ) (R : S → A → ℝ)
    (π πb : Matrix S A ℝ) (γ : ℝ) (hπb : ∀ s a, πb s a ≠ 0) :
    bellmanTargetFixedPoint P R πb (vanillaISC π πb) γ = valueFunction P R π γ :=
  bellmanTargetFixedPoint_eq_valueFunction P R π πb (vanillaISC π πb) γ fun s a ↦ by
    rw [vanillaISC_apply, mul_div_cancel₀ _ (hπb s a)]

end TargetBellmanProposition

/-! ### 3. Fixed-Point Separation on the Identity MDP (Appendix A.2) -/

section FixedPointSeparation

variable {S A : Type*}

/-- On the identity-transition MDP with unit reward concentrated at $(s_0, a_0)$, if $\rho$
differs from $\pi / \pi_b$ only at $(s_0, a_0)$, then $Q^\pi \ne Q^{\pi,\rho}$. -/
theorem valueFunction_ne_bellmanTargetFixedPoint_identityMDP [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] [Nonempty S]
    {π πb : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb)
    (hπb_pos : ∀ s a, 0 < πb s a) {ρ : S → A → ℝ} (hρ : ∀ s a, 0 ≤ ρ s a)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hD : γ * dMax πb ρ < 1)
    (s₀ : S) (a₀ : A) (hne : ρ s₀ a₀ ≠ π s₀ a₀ / πb s₀ a₀)
    (hsingle : ∀ s a, (s, a) ≠ (s₀, a₀) → ρ s a = π s a / πb s a) :
    valueFunction (fun s (_ : A) s' ↦ if s' = s then (1 : ℝ) else 0)
      (fun s a ↦ if s = s₀ ∧ a = a₀ then (1 : ℝ) else 0) π γ ≠
      bellmanTargetFixedPoint (fun s (_ : A) s' ↦ if s' = s then (1 : ℝ) else 0)
        (fun s a ↦ if s = s₀ ∧ a = a₀ then (1 : ℝ) else 0) πb ρ γ := by
  let P : S → A → S → ℝ := fun s _ s' ↦ if s' = s then 1 else 0
  let R : S → A → ℝ := fun s a ↦ if s = s₀ ∧ a = a₀ then 1 else 0
  have hP : IsMDPTransitionKernel P := isMDPTransitionKernel_iff.mpr fun _ ↦
    ⟨fun s s' ↦ by dsimp [P]; split_ifs <;> norm_num, fun s ↦ by simp [P]⟩
  have hR : IsRewardFunction R := isRewardFunction_iff.mpr fun s a ↦ by
    dsimp [R]; split_ifs <;> norm_num
  intro heq
  have h0 : valueFunction P R π γ (s₀, a₀) - bellmanTargetFixedPoint P R πb ρ γ (s₀, a₀) = 0 := by
    rw [heq, sub_self]
  have hfp1 := congr_fun (policyQBellmanOp_valueFunction hP R hπ hγ.1.le hγ.2) (s₀, a₀)
  have hfp2 := congr_fun
    (bellmanTargetOp_bellmanTargetFixedPoint hP R hπb hρ hγ.1.le hD) (s₀, a₀)
  rw [← hfp1, ← hfp2, heq, policyQBellmanOp_apply, bellmanTargetOp_apply, add_sub_add_left_eq_sub,
    ← mul_sub, ← Finset.sum_sub_distrib] at h0
  have hP_s0 : ∀ s' : S,
      P s₀ a₀ s' * (∑ a' : A, π s' a' * bellmanTargetFixedPoint P R πb ρ γ (s', a')) -
        P s₀ a₀ s' * (∑ a' : A, πb s' a' * ρ s' a' *
          bellmanTargetFixedPoint P R πb ρ γ (s', a')) =
        if s' = s₀ then
          (π s₀ a₀ - πb s₀ a₀ * ρ s₀ a₀) * bellmanTargetFixedPoint P R πb ρ γ (s₀, a₀)
        else 0 := fun s' ↦ by
    by_cases hs' : s' = s₀
    · subst hs'
      simp only [P, ↓reduceIte, one_mul, ← Finset.sum_sub_distrib]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
      have hzero : ∑ a' ∈ Finset.univ.erase a₀,
          (π s' a' * bellmanTargetFixedPoint P R πb ρ γ (s', a') -
            πb s' a' * ρ s' a' * bellmanTargetFixedPoint P R πb ρ γ (s', a')) = 0 :=
        Finset.sum_eq_zero fun a' ha' ↦ by
          have hne_pair : (s', a') ≠ (s', a₀) := fun hp ↦
            (Finset.mem_erase.mp ha').1 (Prod.mk.inj hp).2
          rw [hsingle s' a' hne_pair, mul_div_cancel₀ _ (hπb_pos s' a').ne', sub_self]
      rw [hzero, add_zero]; ring
    · simp [P, hs']
  dsimp only at h0
  rw [Finset.sum_congr rfl fun s' _ ↦ hP_s0 s'] at h0
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
  have hQ_pos : 1 ≤ bellmanTargetFixedPoint P R πb ρ γ (s₀, a₀) := by
    rw [← hfp2, bellmanTargetOp_apply]
    have hnonneg : 0 ≤ ∑ s' : S, P s₀ a₀ s' *
        ∑ a' : A, πb s' a' * ρ s' a' * bellmanTargetFixedPoint P R πb ρ γ (s', a') :=
      Finset.sum_nonneg fun s' _ ↦ mul_nonneg (hP.nonneg s₀ a₀ s')
        (Finset.sum_nonneg fun a' _ ↦ mul_nonneg (mul_nonneg (hπb.nonneg s' a') (hρ s' a'))
          (bellmanTargetFixedPoint_nonneg hP hR hπb hρ hγ.1.le (s', a')))
    have hR0 : R s₀ a₀ = 1 := by simp [R]
    linarith [mul_nonneg hγ.1.le hnonneg]
  have hfac : π s₀ a₀ - πb s₀ a₀ * ρ s₀ a₀ = 0 := by
    rcases mul_eq_zero.mp h0 with hleft | hright
    · exact absurd hleft hγ.1.ne'
    · exact (mul_eq_zero.mp hright).resolve_right (by linarith)
  exact hne (eq_div_of_mul_eq (hπb_pos s₀ a₀).ne'
    ((mul_comm _ _).trans (sub_eq_zero.mp hfac).symm))

/-- Existence form of Appendix A.2 (`pf:prop:H_fixed-point`): under a single-pair mismatch
$\rho(s_0, a_0) \ne \pi(a_0 \mid s_0) / \pi_b(a_0 \mid s_0)$, there exists an MDP $(P, \mathcal{R})$
for which $Q^\pi \ne Q^{\pi,\rho}$. -/
theorem exists_mdp_valueFunction_ne_bellmanTargetFixedPoint_of_single_ne [Fintype S] [Fintype A]
    [Nonempty S] {π πb : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb)
    (hπb_pos : ∀ s a, 0 < πb s a) {ρ : S → A → ℝ} (hρ : ∀ s a, 0 ≤ ρ s a)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hD : γ * dMax πb ρ < 1)
    (s₀ : S) (a₀ : A) (hne : ρ s₀ a₀ ≠ π s₀ a₀ / πb s₀ a₀)
    (hsingle : ∀ s a, (s, a) ≠ (s₀, a₀) → ρ s a = π s a / πb s a) :
    ∃ (P : S → A → S → ℝ) (R : S → A → ℝ),
      IsMDPTransitionKernel P ∧ IsRewardFunction R ∧
        valueFunction P R π γ ≠ bellmanTargetFixedPoint P R πb ρ γ := by
  classical
  refine ⟨fun s (_ : A) s' ↦ if s' = s then 1 else 0,
    fun s a ↦ if s = s₀ ∧ a = a₀ then 1 else 0,
    isMDPTransitionKernel_iff.mpr fun _ ↦
      ⟨fun s s' ↦ by split_ifs <;> norm_num, fun s ↦ by simp⟩,
    isRewardFunction_iff.mpr fun s a ↦ by split_ifs <;> norm_num,
    valueFunction_ne_bellmanTargetFixedPoint_identityMDP hπ hπb hπb_pos hρ hγ hD s₀ a₀ hne
      hsingle⟩

/-- Concrete non-degenerate `Fin 2 × Fin 2` witness with an ergodic behavior chain showing
$Q^\pi \ne Q^{\pi,\rho}$. -/
theorem exists_concrete_valueFunction_ne_bellmanTargetFixedPoint :
    ∃ (P : Fin 2 → Fin 2 → Fin 2 → ℝ) (R : Fin 2 → Fin 2 → ℝ)
      (π πb : Matrix (Fin 2) (Fin 2) ℝ) (ρ : Fin 2 → Fin 2 → ℝ) (γ : ℝ),
      IsMDPTransitionKernel P ∧ IsRewardFunction R ∧ IsStochasticMatrix π ∧
        IsStochasticMatrix πb ∧ IsBehaviorErgodic P πb ∧ (∀ s a, 0 ≤ ρ s a) ∧
        γ ∈ Set.Ioo (0 : ℝ) 1 ∧ γ * dMax πb ρ < 1 ∧
        valueFunction P R π γ ≠ bellmanTargetFixedPoint P R πb ρ γ := by
  let P : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 1 / 2
  let R : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let π : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 2
  let ρ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  have hP : IsMDPTransitionKernel P := isMDPTransitionKernel_iff.mpr fun _ ↦
    ⟨fun _ _ ↦ by norm_num [P], fun s ↦ by norm_num [P, Fin.sum_univ_two]⟩
  have hR : IsRewardFunction R := isRewardFunction_iff.mpr fun _ _ ↦ by norm_num [R]
  have hπ : IsStochasticMatrix π := by
    rw [isStochasticMatrix_iff]
    exact ⟨fun _ _ ↦ by norm_num [π], fun s ↦ by norm_num [π, Fin.sum_univ_two]⟩
  have hPrim : (mdpPolicyTransitionMatrix P π).IsPrimitive :=
    ⟨fun _ _ ↦ by norm_num [mdpPolicyTransitionMatrix_apply, P, π, Fin.sum_univ_two],
      ⟨1, one_pos, fun _ _ ↦ by
        simp only [pow_one, mdpPolicyTransitionMatrix_apply, P, π, Matrix.of_apply,
          Fin.sum_univ_two]
        norm_num⟩⟩
  have hErg : IsBehaviorErgodic P π := isBehaviorErgodic_iff.mpr
    ⟨fun _ _ ↦ by norm_num [π],
      ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp hPrim).1,
      ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp hPrim).2⟩
  have hρ : ∀ s a, 0 ≤ ρ s a := fun _ _ ↦ by norm_num [ρ]
  have hd : dMax π ρ = 1 / 2 := le_antisymm
    (dMax_le_iff.mpr fun s ↦ by norm_num [dVec_apply, π, ρ, Fin.sum_univ_two])
    ((show dVec π ρ 0 = 1 / 2 by norm_num [dVec_apply, π, ρ, Fin.sum_univ_two]) ▸
      dVec_le_dMax π ρ 0)
  have hD : (1 / 2 : ℝ) * dMax π ρ < 1 := by rw [hd]; norm_num
  refine ⟨P, R, π, π, ρ, 1 / 2, hP, hR, hπ, hπ, hErg, hρ, ⟨by norm_num, by norm_num⟩, hD, ?_⟩
  have hval : valueFunction P R π (1 / 2) = fun _ ↦ 2 := by
    rw [← bellmanTargetFixedPoint_eq_valueFunction P R π π (fun _ _ ↦ 1) (1 / 2)
      (fun _ _ ↦ mul_one _)]
    refine (eq_bellmanTargetFixedPoint_of_fixedPt hP R hπ (fun _ _ ↦ zero_le_one) (by norm_num)
      (mul_dMax_const_one_lt_one hπ (by norm_num : (1 / 2 : ℝ) < 1)) ?_).symm
    ext sa
    simp only [bellmanTargetOp_apply, P, R, π, Matrix.of_apply, Fin.sum_univ_two]; norm_num
  have hbt : bellmanTargetFixedPoint P R π ρ (1 / 2) = fun _ ↦ 4 / 3 := by
    refine (eq_bellmanTargetFixedPoint_of_fixedPt hP R hπ hρ (by norm_num) hD ?_).symm
    ext sa
    simp only [bellmanTargetOp_apply, P, R, π, ρ, Matrix.of_apply, Fin.sum_univ_two]; norm_num
  intro heq
  have h0 := congr_fun heq (0, 0)
  rw [hval, hbt] at h0; norm_num at h0

end FixedPointSeparation

/-! ### 4. Affine Representation of $\tilde{\mathcal{B}}_{c,\rho}$ (Proposition 2) -/

section AffineRepresentation

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Any fixed point of $\mathcal{H}_\rho$ (in particular $Q^{\pi,\rho}$ when
$\gamma D_{\rho,\max} < 1$) is a fixed point of $\tilde{\mathcal{B}}_{c,\rho}$. -/
theorem asyncGenBellmanOp_bellmanTargetFixedPoint [Nonempty S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (R : S → A → ℝ) {πb : Matrix S A ℝ}
    (hπb : IsStochasticMatrix πb) (c : S → A → ℝ) {ρ : S → A → ℝ} (hρ : ∀ s a, 0 ≤ ρ s a)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1) (n : ℕ) :
    asyncGenBellmanOp P R πb c ρ γ n (bellmanTargetFixedPoint P R πb ρ γ) =
      bellmanTargetFixedPoint P R πb ρ γ := by
  ext sa
  rw [asyncGenBellmanOp_apply, bellmanTargetOp_bellmanTargetFixedPoint hP R hπb hρ hγ₀ hD,
    sub_self, traceOp_zero, Pi.zero_apply, mul_zero, zero_add]

variable [DecidableEq A]

/-- Transition matrix $A$ in the affine decomposition $\tilde{\mathcal{B}}_{c,\rho}(Q) = A Q + b$
from Proposition 2:
$A = I - \mathcal{K}_{SA}\sum_{i=0}^{n-1}(\gamma P_{\pi_c} D_c)^i (I - \gamma P_{\pi_\rho} D_\rho)$.
-/
noncomputable def asyncBellmanMatrix (P : S → A → S → ℝ) (πb : Matrix S A ℝ) (c ρ : S → A → ℝ)
    (γ : ℝ) (n : ℕ) : Matrix (S × A) (S × A) ℝ :=
  1 - kMatSA P πb *
    (∑ i ∈ Finset.range n, (γ • (stateActionMatrix P (inducedPolicy πb c) * dMat πb c)) ^ i) *
    (1 - γ • (stateActionMatrix P (inducedPolicy πb ρ) * dMat πb ρ))

/-- Definitional unfolding of `asyncBellmanMatrix`. -/
lemma asyncBellmanMatrix_def (P : S → A → S → ℝ) (πb : Matrix S A ℝ) (c ρ : S → A → ℝ)
    (γ : ℝ) (n : ℕ) :
    asyncBellmanMatrix P πb c ρ γ n =
      1 - kMatSA P πb *
        (∑ i ∈ Finset.range n,
          (γ • (stateActionMatrix P (inducedPolicy πb c) * dMat πb c)) ^ i) *
        (1 - γ • (stateActionMatrix P (inducedPolicy πb ρ) * dMat πb ρ)) := by rfl

/-- Bias vector $b = \mathcal{K}_{SA}\sum_{i=0}^{n-1}(\gamma P_{\pi_c} D_c)^i R$ in the affine
decomposition $\tilde{\mathcal{B}}_{c,\rho}(Q) = A Q + b$ from Proposition 2. -/
noncomputable def asyncBellmanBias (P : S → A → S → ℝ) (R : S → A → ℝ) (πb : Matrix S A ℝ)
    (c : S → A → ℝ) (γ : ℝ) (n : ℕ) : S × A → ℝ :=
  (kMatSA P πb *
    ∑ i ∈ Finset.range n, (γ • (stateActionMatrix P (inducedPolicy πb c) * dMat πb c)) ^ i) *ᵥ
    (fun p : S × A ↦ R p.1 p.2)

/-- Definitional unfolding of `asyncBellmanBias`. -/
lemma asyncBellmanBias_def (P : S → A → S → ℝ) (R : S → A → ℝ) (πb : Matrix S A ℝ)
    (c : S → A → ℝ) (γ : ℝ) (n : ℕ) :
    asyncBellmanBias P R πb c γ n =
      (kMatSA P πb *
        ∑ i ∈ Finset.range n, (γ • (stateActionMatrix P (inducedPolicy πb c) * dMat πb c)) ^ i) *ᵥ
        (fun p : S × A ↦ R p.1 p.2) := by rfl

private lemma iterate_mulVec_eq_pow_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (v : V → ℝ) :
    ∀ i : ℕ, ((fun x ↦ M *ᵥ x)^[i] v) = (M ^ i) *ᵥ v
  | 0 => by simp
  | i + 1 => by
      rw [Function.iterate_succ_apply', iterate_mulVec_eq_pow_mulVec M v i, Matrix.mulVec_mulVec,
        ← pow_succ']

/-- Matrix-sum formula for the multi-step trace operator $\mathcal{T}_c$:
$\mathcal{T}_c(v) = \bigl(\sum_{i=0}^{n-1} (\gamma P_{\pi_c} D_c)^i\bigr) v$. -/
theorem traceOp_eq_sum_pow_mulVec {P : S → A → S → ℝ} {πb : Matrix S A ℝ}
    (hπb : ∀ s a, 0 ≤ πb s a) {c : S → A → ℝ} (hc : ∀ s a, 0 ≤ c s a)
    (γ : ℝ) (n : ℕ) (v : S × A → ℝ) :
    traceOp P πb c γ n v =
      (∑ i ∈ Finset.range n,
        (γ • (stateActionMatrix P (inducedPolicy πb c) * dMat πb c)) ^ i) *ᵥ v := by
  ext sa
  rw [traceOp_def, Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iterate_mulVec_eq_pow_mulVec, ← targetKernelMatrix_eq_stateAction_mul_dMat hπb hc,
    smul_pow, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]

/-- Explicit affine formula $\tilde{\mathcal{B}}_{c,\rho}(Q) = A Q + b$ (Proposition 2). -/
theorem asyncGenBellmanOp_eq_affine {P : S → A → S → ℝ} (R : S → A → ℝ) {πb : Matrix S A ℝ}
    (hπb : ∀ s a, 0 ≤ πb s a) {c ρ : S → A → ℝ} (hc : ∀ s a, 0 ≤ c s a)
    (hρ : ∀ s a, 0 ≤ ρ s a) (γ : ℝ) (n : ℕ) (Q : S × A → ℝ) :
    asyncGenBellmanOp P R πb c ρ γ n Q =
      asyncBellmanMatrix P πb c ρ γ n *ᵥ Q + asyncBellmanBias P R πb c γ n := by
  let S_c : Matrix (S × A) (S × A) ℝ :=
    ∑ i ∈ Finset.range n, (γ • (stateActionMatrix P (inducedPolicy πb c) * dMat πb c)) ^ i
  let r₀ : S × A → ℝ := fun p ↦ R p.1 p.2
  have hdiff : bellmanTargetOp P R πb ρ γ Q - Q =
      r₀ - (1 - γ • (stateActionMatrix P (inducedPolicy πb ρ) * dMat πb ρ)) *ᵥ Q := by
    ext sa
    rw [Pi.sub_apply, bellmanTargetOp_def, Pi.sub_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      Pi.sub_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      ← targetKernelMatrix_eq_stateAction_mul_dMat hπb hρ]
    dsimp only [r₀]; ring
  have htrace : traceOp P πb c γ n (bellmanTargetOp P R πb ρ γ Q - Q) =
      S_c *ᵥ r₀ -
        (S_c * (1 - γ • (stateActionMatrix P (inducedPolicy πb ρ) * dMat πb ρ))) *ᵥ Q := by
    rw [traceOp_eq_sum_pow_mulVec hπb hc, hdiff, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  have hM : asyncBellmanMatrix P πb c ρ γ n =
      1 - kMatSA P πb *
        (S_c * (1 - γ • (stateActionMatrix P (inducedPolicy πb ρ) * dMat πb ρ))) := by
    rw [asyncBellmanMatrix_def, Matrix.mul_assoc]
  have hb : asyncBellmanBias P R πb c γ n = (kMatSA P πb * S_c) *ᵥ r₀ := by rfl
  have hRHS :
      asyncBellmanMatrix P πb c ρ γ n *ᵥ Q + asyncBellmanBias P R πb c γ n =
        Q + kMatSA P πb *ᵥ traceOp P πb c γ n (bellmanTargetOp P R πb ρ γ Q - Q) := by
    rw [hM, hb, Matrix.sub_mulVec, Matrix.one_mulVec, sub_add_eq_add_sub, add_sub_assoc]
    rw [← Matrix.mulVec_mulVec r₀ (kMatSA P πb) S_c,
      ← Matrix.mulVec_mulVec Q (kMatSA P πb) _, ← Matrix.mulVec_sub, ← htrace]
  ext sa
  rw [hRHS, asyncGenBellmanOp_apply, Pi.add_apply, kMatSA_def, Matrix.mulVec_diagonal]
  ring

end AffineRepresentation

/-! ### 5. Substochasticity of $A$ with Modulus $\omega$ (Proposition 4) -/

section SubstochasticProposition

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty S] [Nonempty A]

private lemma mat_nonneg_mul {V : Type*} [Fintype V] {M₁ M₂ : Matrix V V ℝ}
    (h₁ : ∀ u v, 0 ≤ M₁ u v) (h₂ : ∀ u v, 0 ≤ M₂ u v) (u v : V) :
    0 ≤ (M₁ * M₂) u v :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (h₁ u k) (h₂ k v)

private lemma mat_nonneg_pow {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hM : ∀ u v, 0 ≤ M u v) : ∀ (i : ℕ) (u v : V), 0 ≤ (M ^ i) u v
  | 0, u, v => by rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | i + 1, u, v => by rw [pow_succ']; exact mat_nonneg_mul hM (mat_nonneg_pow hM i) u v

private lemma mat_nonneg_mulVec_mono {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    (hM : ∀ u v, 0 ≤ M u v) {x y : V → ℝ} (hxy : ∀ v, x v ≤ y v) (u : V) :
    (M *ᵥ x) u ≤ (M *ᵥ y) u :=
  Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hxy v) (hM u v)

omit [DecidableEq S] [Nonempty A] in
private lemma fSum_mul_one_sub_dMax_le_one {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb)
    {c ρ : S → A → ℝ} (hcr : IsImportanceRatios c ρ) (hcρ : ∀ s a, c s a ≤ ρ s a)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1) (n : ℕ) :
    fSum n (γ * dMin πb c) * (1 - γ * dMax πb ρ) ≤ 1 := by
  have hc_le_ρ : dMin πb c ≤ dMax πb ρ := (dMin_le_dMax πb c).trans
    (dMax_le_iff.mpr fun s ↦ (dVec_mono hπb.nonneg hcρ s).trans (dVec_le_dMax πb ρ s))
  have h1D : 0 < 1 - γ * dMax πb ρ := sub_pos.mpr hD
  calc
    fSum n (γ * dMin πb c) * (1 - γ * dMax πb ρ)
        ≤ fSum n (γ * dMax πb ρ) * (1 - γ * dMax πb ρ) :=
          mul_le_mul_of_nonneg_right (fSum_mono n
            (mul_nonneg hγ₀ (dMin_nonneg hπb.nonneg hcr.c_nonneg))
            (mul_le_mul_of_nonneg_left hc_le_ρ hγ₀)) h1D.le
    _ = 1 - (γ * dMax πb ρ) ^ n := by rw [fSum_eq_div n hD.ne, div_mul_cancel₀ _ h1D.ne']
    _ ≤ 1 := sub_le_self 1 (pow_nonneg (mul_nonneg hγ₀ (dMax_nonneg hπb.nonneg hcr.rho_nonneg)) n)

/-- Strict positivity of the substochastic modulus $\omega = \mathcal{K}_{SA,\min}
f(\gamma D_{c,\min}) (1 - \gamma D_{\rho,\max})$ when $n \ge 1$. -/
theorem omegaModulus_pos {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {c ρ : S → A → ℝ} (hcr : IsImportanceRatios c ρ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hD : γ * dMax πb ρ < 1) {n : ℕ} (hn : 1 ≤ n) :
    0 < omegaModulus P πb c ρ γ n := by
  rw [omegaModulus_def]
  exact mul_pos (mul_pos (kSAMin_pos hP hπb hErg)
    (fSum_pos hn (mul_nonneg hγ₀ (dMin_nonneg hπb.nonneg hcr.c_nonneg)))) (sub_pos.mpr hD)

/-- Upper bound $\omega \le 1$ on the substochastic modulus. -/
theorem omegaModulus_le_one {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {c ρ : S → A → ℝ} (hcr : IsImportanceRatios c ρ) (hcρ : ∀ s a, c s a ≤ ρ s a)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1) (n : ℕ) :
    omegaModulus P πb c ρ γ n ≤ 1 := by
  have hk_le : kSAMin P πb ≤ 1 := (kSAMin_le_inv_card hP hπb hErg).trans
    (inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos))
  have hf_nonneg : 0 ≤ fSum n (γ * dMin πb c) * (1 - γ * dMax πb ρ) :=
    mul_nonneg (fSum_nonneg n (mul_nonneg hγ₀ (dMin_nonneg hπb.nonneg hcr.c_nonneg)))
      (sub_pos.mpr hD).le
  rw [omegaModulus_def, mul_assoc]
  exact (mul_le_mul hk_le (fSum_mul_one_sub_dMax_le_one hπb hcr hcρ hγ₀ hD n)
    hf_nonneg zero_le_one).trans_eq (one_mul 1)

/-- Strict upper bound $\omega < 1$ whenever $|S \times A| \ge 2$ (`Nontrivial (S × A)`). -/
theorem omegaModulus_lt_one_of_nontrivial [Nontrivial (S × A)] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb)
    (hErg : IsBehaviorErgodic P πb) {c ρ : S → A → ℝ} (hcr : IsImportanceRatios c ρ)
    (hcρ : ∀ s a, c s a ≤ ρ s a) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1) (n : ℕ) :
    omegaModulus P πb c ρ γ n < 1 := by
  have hk_lt : kSAMin P πb < 1 := (kSAMin_le_inv_card hP hπb hErg).trans_lt
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast Fintype.one_lt_card))
  rw [omegaModulus_def, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (fSum_mul_one_sub_dMax_le_one hπb hcr hcρ hγ₀ hD n)
    (kSAMin_pos hP hπb hErg).le).trans_lt (by simpa only [mul_one] using hk_lt)

/-- Strict upper bound $\omega < 1$ whenever $\gamma D_{\rho,\max} > 0$. -/
theorem omegaModulus_lt_one_of_pos {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {c ρ : S → A → ℝ} (hcr : IsImportanceRatios c ρ) (hcρ : ∀ s a, c s a ≤ ρ s a)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1) (hDpos : 0 < γ * dMax πb ρ) (n : ℕ) :
    omegaModulus P πb c ρ γ n < 1 := by
  have hk_le : kSAMin P πb ≤ 1 := (kSAMin_le_inv_card hP hπb hErg).trans
    (inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos))
  have hc_le_ρ : dMin πb c ≤ dMax πb ρ := (dMin_le_dMax πb c).trans
    (dMax_le_iff.mpr fun s ↦ (dVec_mono hπb.nonneg hcρ s).trans (dVec_le_dMax πb ρ s))
  have h1D : 0 < 1 - γ * dMax πb ρ := sub_pos.mpr hD
  have hf_lt : fSum n (γ * dMin πb c) * (1 - γ * dMax πb ρ) < 1 := by
    calc
      fSum n (γ * dMin πb c) * (1 - γ * dMax πb ρ)
          ≤ fSum n (γ * dMax πb ρ) * (1 - γ * dMax πb ρ) :=
            mul_le_mul_of_nonneg_right
              (fSum_mono n (mul_nonneg hγ₀ (dMin_nonneg hπb.nonneg hcr.c_nonneg))
                (mul_le_mul_of_nonneg_left hc_le_ρ hγ₀)) h1D.le
      _ = 1 - (γ * dMax πb ρ) ^ n := by rw [fSum_eq_div n hD.ne, div_mul_cancel₀ _ h1D.ne']
      _ < 1 := sub_lt_self 1 (pow_pos hDpos n)
  rw [omegaModulus_def, mul_assoc]
  exact (mul_le_mul_of_nonneg_right hk_le
    (mul_nonneg (fSum_nonneg n (mul_nonneg hγ₀ (dMin_nonneg hπb.nonneg hcr.c_nonneg)))
      h1D.le)).trans_lt (by simpa only [one_mul] using hf_lt)

variable [DecidableEq A]

omit [Nonempty A] in
private lemma pow_smul_targetKernelMatrix_mulVec_one_ge {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb)
    {c : S → A → ℝ} (hc : ∀ s a, 0 ≤ c s a) {γ : ℝ} (hγ₀ : 0 ≤ γ) :
    ∀ (i : ℕ) (u : S × A),
      (γ * dMin πb c) ^ i ≤ ((γ • targetKernelMatrix P πb c) ^ i *ᵥ (1 : S × A → ℝ)) u
  | 0, u => by simp
  | i + 1, u => by
      have ih := pow_smul_targetKernelMatrix_mulVec_one_ge hP hπb hc hγ₀ i
      have hM : ∀ x y, 0 ≤ (γ • targetKernelMatrix P πb c) x y := fun x y ↦
        mul_nonneg hγ₀ (targetKernelMatrix_nonneg hP hπb.nonneg hc x y)
      rw [pow_succ' (γ • targetKernelMatrix P πb c), ← Matrix.mulVec_mulVec]
      refine le_trans ?_ (mat_nonneg_mulVec_mono hM ih u)
      have hmin_pow : 0 ≤ (γ * dMin πb c) ^ i :=
        pow_nonneg (mul_nonneg hγ₀ (dMin_nonneg hπb.nonneg hc)) i
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
        Fintype.sum_prod_type, targetKernelMatrix_apply]
      calc
        (γ * dMin πb c) ^ (i + 1)
            = (∑ s' : S, P u.1 u.2 s' * dMin πb c) * γ * (γ * dMin πb c) ^ i := by
            rw [← Finset.sum_mul, hP.sum_eq_one u.1 u.2, one_mul, pow_succ']; ring
        _ ≤ (∑ s' : S, P u.1 u.2 s' * dVec πb c s') * γ * (γ * dMin πb c) ^ i :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun s' _ ↦
              mul_le_mul_of_nonneg_left (dMin_le_dVec πb c s') (hP.nonneg u.1 u.2 s')) hγ₀)
              hmin_pow
        _ = ∑ s' : S, ∑ a' : A,
              γ * (P u.1 u.2 s' * πb s' a' * c s' a') * (γ * dMin πb c) ^ i := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            rw [dVec_apply, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a' _ ↦ by ring

omit [Nonempty S] [Nonempty A] in
private lemma asyncBellmanMatrix_split (K Mc Mρ : Matrix (S × A) (S × A) ℝ) (m : ℕ) :
    1 - K * (∑ i ∈ Finset.range (m + 1), Mc ^ i) * (1 - Mρ) =
      (1 - K) + K * (∑ i ∈ Finset.range m, Mc ^ i * (Mρ - Mc)) + K * Mc ^ m * Mρ := by
  have hs1 : ∑ i ∈ Finset.range (m + 1), Mc ^ i = (∑ i ∈ Finset.range m, Mc ^ (i + 1)) + 1 := by
    rw [Finset.sum_range_succ', pow_zero]
  have hs2 : ∑ i ∈ Finset.range (m + 1), Mc ^ i = (∑ i ∈ Finset.range m, Mc ^ i) + Mc ^ m :=
    Finset.sum_range_succ _ _
  have hcomb :
      K * (∑ i ∈ Finset.range m, Mc ^ i) * Mρ - K * ∑ i ∈ Finset.range m, Mc ^ (i + 1) =
        K * ∑ i ∈ Finset.range m, Mc ^ i * (Mρ - Mc) := by
    rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_assoc]
  rw [Matrix.mul_sub, Matrix.mul_one]
  conv_lhs =>
    rhs; lhs
    rw [hs1, Matrix.mul_add, Matrix.mul_one]
  conv_lhs =>
    rhs; rhs
    rw [hs2, Matrix.mul_add, Matrix.add_mul]
  rw [← hcomb]
  abel

/-- Proposition 4 (`prop:substochastic`): when $c(s,a) \le \rho(s,a)$ everywhere and
$\gamma D_{\rho,\max} < 1$, the matrix $A$ in $\tilde{\mathcal{B}}_{c,\rho}(Q) = A Q + b$ is
substochastic with modulus $\omega$. -/
theorem isSubstochasticWithModulus_asyncBellmanMatrix {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb)
    (hErg : IsBehaviorErgodic P πb) {c ρ : S → A → ℝ} (hcr : IsImportanceRatios c ρ)
    (hcρ : ∀ s a, c s a ≤ ρ s a) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1) (n : ℕ) :
    IsSubstochasticWithModulus (asyncBellmanMatrix P πb c ρ γ n)
      (omegaModulus P πb c ρ γ n) := by
  let Mc : Matrix (S × A) (S × A) ℝ := targetKernelMatrix P πb c
  let Mρ : Matrix (S × A) (S × A) ℝ := targetKernelMatrix P πb ρ
  have hA_eq : asyncBellmanMatrix P πb c ρ γ n =
      1 - kMatSA P πb * (∑ i ∈ Finset.range n, (γ • Mc) ^ i) * (1 - γ • Mρ) := by
    rw [asyncBellmanMatrix_def,
      ← targetKernelMatrix_eq_stateAction_mul_dMat hπb.nonneg hcr.c_nonneg,
      ← targetKernelMatrix_eq_stateAction_mul_dMat hπb.nonneg hcr.rho_nonneg]
  have hK_nonneg : ∀ u v, 0 ≤ kMatSA P πb u v := fun u v ↦ by
    rw [kMatSA_apply]; split_ifs
    · exact (stateActionStationary_pos hP hπb hErg u).le
    · exact le_rfl
  have hMc_nonneg : ∀ u v, 0 ≤ (γ • Mc) u v := fun u v ↦
    mul_nonneg hγ₀ (targetKernelMatrix_nonneg hP hπb.nonneg hcr.c_nonneg u v)
  have hMρ_nonneg : ∀ u v, 0 ≤ (γ • Mρ) u v := fun u v ↦
    mul_nonneg hγ₀ (targetKernelMatrix_nonneg hP hπb.nonneg hcr.rho_nonneg u v)
  have hnonneg : ∀ u v, 0 ≤ asyncBellmanMatrix P πb c ρ γ n u v := by
    rw [hA_eq]
    rcases n with _ | m
    · intro u v
      simp only [Finset.range_zero, Finset.sum_empty, Matrix.mul_zero, Matrix.zero_mul, sub_zero,
        Matrix.one_apply]
      split_ifs <;> norm_num
    · have h1K : ∀ u v, 0 ≤ (1 - kMatSA P πb) u v := fun u v ↦ by
        rw [Matrix.sub_apply, Matrix.one_apply, kMatSA_apply]
        split_ifs with huv
        · subst huv
          have hprob := isProbDist_stateActionStationary hP hπb hErg
          have hle1 : stateActionStationary P πb u ≤ 1 :=
            (Finset.single_le_sum (fun x _ ↦ hprob.nonneg x) (Finset.mem_univ u)).trans_eq
              hprob.sum_eq_one
          linarith
        · norm_num
      have hdiff : ∀ u v, 0 ≤ (γ • Mρ - γ • Mc) u v := fun u v ↦ by
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Mc, Mρ,
          targetKernelMatrix_apply]
        rw [show γ * (P u.1 u.2 v.1 * πb v.1 v.2 * ρ v.1 v.2) -
            γ * (P u.1 u.2 v.1 * πb v.1 v.2 * c v.1 v.2) =
            γ * P u.1 u.2 v.1 * πb v.1 v.2 * (ρ v.1 v.2 - c v.1 v.2) by ring]
        exact mul_nonneg (mul_nonneg (mul_nonneg hγ₀ (hP.nonneg u.1 u.2 v.1)) (hπb.nonneg v.1 v.2))
          (sub_nonneg.mpr (hcρ v.1 v.2))
      rw [asyncBellmanMatrix_split]
      intro u v
      refine add_nonneg (add_nonneg (h1K u v) (mat_nonneg_mul hK_nonneg (fun x y ↦ ?_) u v))
        (mat_nonneg_mul (mat_nonneg_mul hK_nonneg (mat_nonneg_pow hMc_nonneg m)) hMρ_nonneg u v)
      rw [Matrix.sum_apply]
      exact Finset.sum_nonneg fun i _ ↦ mat_nonneg_mul (mat_nonneg_pow hMc_nonneg i) hdiff x y
  have hrow : ∀ u : S × A, ∑ v : S × A, asyncBellmanMatrix P πb c ρ γ n u v ≤
      1 - omegaModulus P πb c ρ γ n := by
    intro u
    rw [show ∑ v : S × A, asyncBellmanMatrix P πb c ρ γ n u v =
        (asyncBellmanMatrix P πb c ρ γ n *ᵥ (1 : S × A → ℝ)) u by
      simp [Matrix.mulVec, dotProduct]]
    rw [hA_eq, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec _ (kMatSA P πb) _,
      ← Matrix.mulVec_mulVec _ (∑ i ∈ Finset.range n, (γ • Mc) ^ i) _]
    have hstep1 : ∀ w : S × A, 1 - γ * dMax πb ρ ≤ ((1 - γ • Mρ) *ᵥ (1 : S × A → ℝ)) w := by
      intro w
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.one_apply, Matrix.smul_mulVec,
        Pi.smul_apply, smul_eq_mul]
      refine sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ hγ₀) 1
      simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Fintype.sum_prod_type, Mρ,
        targetKernelMatrix_apply]
      calc
        ∑ s' : S, ∑ a' : A, P w.1 w.2 s' * πb s' a' * ρ s' a'
            = ∑ s' : S, P w.1 w.2 s' * dVec πb ρ s' := Finset.sum_congr rfl fun s' _ ↦ by
              rw [dVec_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ s' : S, P w.1 w.2 s' * dMax πb ρ := Finset.sum_le_sum fun s' _ ↦
            mul_le_mul_of_nonneg_left (dVec_le_dMax πb ρ s') (hP.nonneg w.1 w.2 s')
        _ = dMax πb ρ := by rw [← Finset.sum_mul, hP.sum_eq_one w.1 w.2, one_mul]
    have hstep2 : ∀ w : S × A, fSum n (γ * dMin πb c) * (1 - γ * dMax πb ρ) ≤
        ((∑ i ∈ Finset.range n, (γ • Mc) ^ i) *ᵥ ((1 - γ • Mρ) *ᵥ (1 : S × A → ℝ))) w := by
      intro w
      have hm1 := mat_nonneg_mulVec_mono (M := ∑ i ∈ Finset.range n, (γ • Mc) ^ i)
        (fun x y ↦ by
          rw [Matrix.sum_apply]; exact Finset.sum_nonneg fun i _ ↦ mat_nonneg_pow hMc_nonneg i x y)
        hstep1 w
      have hconst : ((∑ i ∈ Finset.range n, (γ • Mc) ^ i) *ᵥ
          fun _ : S × A ↦ (1 - γ * dMax πb ρ)) w =
          ((∑ i ∈ Finset.range n, (γ • Mc) ^ i) *ᵥ (1 : S × A → ℝ)) w *
            (1 - γ * dMax πb ρ) := by
        rw [show (fun _ : S × A ↦ 1 - γ * dMax πb ρ) = (1 - γ * dMax πb ρ) • (1 : S × A → ℝ) by
          ext; simp, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hconst] at hm1
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (sub_pos.mpr hD).le) hm1
      rw [Matrix.sum_mulVec, Finset.sum_apply, fSum_def]
      exact Finset.sum_le_sum fun i _ ↦ pow_smul_targetKernelMatrix_mulVec_one_ge hP hπb
        hcr.c_nonneg hγ₀ i w
    have hstep3 : omegaModulus P πb c ρ γ n ≤
        (kMatSA P πb *ᵥ ((∑ i ∈ Finset.range n, (γ • Mc) ^ i) *ᵥ
          ((1 - γ • Mρ) *ᵥ (1 : S × A → ℝ)))) u := by
      refine le_trans ?_ (mat_nonneg_mulVec_mono hK_nonneg hstep2 u)
      rw [kMatSA_def, Matrix.mulVec_diagonal, omegaModulus_def, mul_assoc]
      exact mul_le_mul_of_nonneg_right (kSAMin_le P πb u)
        (mul_nonneg (fSum_nonneg n (mul_nonneg hγ₀ (dMin_nonneg hπb.nonneg hcr.c_nonneg)))
          (sub_pos.mpr hD).le)
    exact sub_le_sub_left hstep3 1
  have hω_nonneg : 0 ≤ omegaModulus P πb c ρ γ n := by
    rw [omegaModulus_def]
    exact mul_nonneg (mul_nonneg (kSAMin_pos hP hπb hErg).le
      (fSum_nonneg n (mul_nonneg hγ₀ (dMin_nonneg hπb.nonneg hcr.c_nonneg))))
      (sub_pos.mpr hD).le
  exact isSubstochasticWithModulus_iff.mpr
    ⟨hω_nonneg, omegaModulus_le_one hP hπb hErg hcr hcρ hγ₀ hD n, hnonneg, hrow⟩

end SubstochasticProposition

end Papers.arxiv_2106_12729

end
