module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sissi Xiaoxiao Wu, Gangqiang Li,
   Shengli Zhang, and Xiaohui Lin, "Detection of Insider Attacks in Distributed Projected
   Subgradient Algorithms", arXiv:2101.06917 (v1), https://arxiv.org/abs/2101.06917. Original
   paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2101_06917.GossipAttackModel

import Mathlib.Analysis.Convex.Mul

/-!
# Collaborative Peer-to-Peer Gossip Training for Neural Network Detectors

This module formalizes Section IV-A and Section IV-B (`\label{sec:manner}`, `\eqref{problem}`,
`\eqref{loss}`, `\eqref{problem2}`, `\eqref{merge}`, `\eqref{sgd}`) of Wu, Li,
Zhang, and Lin, *"Detection of Insider Attacks in Distributed Projected Subgradient Algorithms"*
(`arXiv:2101.06917v1`) using standard Lean axioms:

1. **Decentralized empirical risk minimization (`collabExpectedLocalLoss`, `collabGlobalLoss`,
   `collabEmpiricalLocalLoss`, `collabEmpiricalGlobalLoss`)**:
   expected local risk `L_i(\mathbf{W}) = \mathbb{E}_{\varsigma \sim \mathcal{I}_i}[\ell(\mathbf{W},
   \varsigma)]`, global objective `L(\mathbf{W}) = \frac{1}{n} \sum_{i \in
   \mathcal{V}} L_i(\mathbf{W})`, finite-sample empirical risk over local
   datasets `D_i`, exact equivalence with centralized ERM on the pooled
   dataset `D = \bigcup_{i=1}^n D_i`, and global convexity.
2. **Model merging and local SGD updates (`mergeModel`, `localSgdStep`, `gossipSgdRound`)**:
   convex model interpolation `\mathbf{W}_i \leftarrow \mathbf{W}_i (1 - \mu) + \mu
   \mathbf{W}_r`, local SGD step `\mathbf{W}_i \leftarrow \mathbf{W}_i - \eta \hat{\nabla}
   L_i(\mathbf{W}_i)`, Algorithm 2 round composition, and its
   convex subgradient Lyapunov inequality (`norm_gossipSgdRound_sub_sq_le_of_hilbertSubdiff`).
3. **Symmetric gossip parameter averaging and consensus variance contraction (`gossipMergeState`)**:
   for the standard averaging weight `\mu = 1 / 2`, pairwise gossip parameter updates coincide
   with `gossipMatrix i j` (`\label{alg:1}` / `\label{alg:2}`), preserve convexity, conserve the
   network parameter average, contract squared distance to any reference parameter
   `\mathbf{W}^\star` by `\frac{1}{2} \|\mathbf{W}_i - \mathbf{W}_j\|^2`, and average in
   expectation to a doubly stochastic matrix `\mathbf{I} - \frac{1}{2n}\boldsymbol{\Sigma} +
   \frac{\mathbf{P} + \mathbf{P}^\top}{2n}`.

## Main declarations

- `Papers.arxiv_2101_06917.collabExpectedLocalLoss`,
  `Papers.arxiv_2101_06917.collabGlobalLoss`,
  `Papers.arxiv_2101_06917.collabEmpiricalLocalLoss`,
  `Papers.arxiv_2101_06917.collabEmpiricalGlobalLoss`.
- `Papers.arxiv_2101_06917.mergeModel`,
  `Papers.arxiv_2101_06917.localSgdStep`,
  `Papers.arxiv_2101_06917.gossipSgdRound`,
  `Papers.arxiv_2101_06917.norm_gossipSgdRound_sub_sq_le_of_hilbertSubdiff`.
- `Papers.arxiv_2101_06917.gossipMergeState`,
  `Papers.arxiv_2101_06917.gossipMergeState_mem_convex`,
  `Papers.arxiv_2101_06917.sum_norm_sq_gossipMergeState`,
  `Papers.arxiv_2101_06917.expected_gossipMergeState_eq`,
  `Papers.arxiv_2101_06917.expectedGossipMatrix_mem_doublyStochastic`.

## Source correspondence

- `\label{problem}`, `\label{problem2}`: `collabExpectedLocalLoss`,
  `collabGlobalLoss`, `collabEmpiricalLocalLoss`, `collabEmpiricalGlobalLoss`,
  `collabEmpiricalGlobalLoss_eq_pooled`, `convexOn_collabGlobalLoss`.
- `\label{alg:2}`, `\label{sgd}`: `mergeModel`, `localSgdStep`,
  `gossipSgdRound`, `norm_gossipSgdRound_sub_sq_le_of_hilbertSubdiff`, `gossipMergeState`,
  `gossipMergeState_self`, `gossipMergeState_apply_left`, `gossipMergeState_apply_right`,
  `gossipMergeState_apply_of_ne`, `gossipMergeState_mem_convex`, `sum_gossipMergeState`,
  `sum_norm_sq_gossipMergeState`, `expected_gossipMergeState_eq`,
  `expectedGossipMatrix_mem_doublyStochastic`.

## Formalization notes

None.
-/

public section

open MeasureTheory Finset
open scoped BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2101_06917

/-! ### 1. Decentralized Empirical Risk Minimization (`\eqref{problem}`–`\eqref{problem2}`) -/

section DistributedERM

/-- Expected local risk `L_i(\mathbf{W}) = \mathbb{E}_{\varsigma \sim \mathcal{I}_i}
[\ell(\mathbf{W}, \varsigma)]`. -/
noncomputable def collabExpectedLocalLoss {V Sample : Type*} [MeasurableSpace Sample] {P : ℕ}
    (I : V → Measure Sample) (loss : EuclideanSpace ℝ (Fin P) → Sample → ℝ) (i : V)
    (W : EuclideanSpace ℝ (Fin P)) : ℝ :=
  ∫ s, loss W s ∂(I i)

/-- Definitional unfolding of `collabExpectedLocalLoss`. -/
theorem collabExpectedLocalLoss_def {V Sample : Type*} [MeasurableSpace Sample] {P : ℕ}
    (I : V → Measure Sample) (loss : EuclideanSpace ℝ (Fin P) → Sample → ℝ) (i : V)
    (W : EuclideanSpace ℝ (Fin P)) :
    collabExpectedLocalLoss I loss i W = ∫ s, loss W s ∂(I i) := by
  unfold collabExpectedLocalLoss; rfl

/-- Global collaborative objective `L(\mathbf{W}) = \frac{1}{n} \sum_{i \in \mathcal{V}}
L_i(\mathbf{W})`. -/
noncomputable def collabGlobalLoss {V : Type*} [Fintype V] {P : ℕ}
    (localLoss : V → EuclideanSpace ℝ (Fin P) → ℝ) (W : EuclideanSpace ℝ (Fin P)) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, localLoss i W

/-- Definitional unfolding of `collabGlobalLoss`. -/
theorem collabGlobalLoss_def {V : Type*} [Fintype V] {P : ℕ}
    (localLoss : V → EuclideanSpace ℝ (Fin P) → ℝ) (W : EuclideanSpace ℝ (Fin P)) :
    collabGlobalLoss localLoss W = (Fintype.card V : ℝ)⁻¹ * ∑ i : V, localLoss i W := by
  unfold collabGlobalLoss; rfl

/-- Local empirical risk `L_i(\mathbf{W}) = \frac{1}{q} \sum_{\varsigma \in D_i}
\ell(\mathbf{W}, \varsigma)` over `q` local training samples. -/
noncomputable def collabEmpiricalLocalLoss {V Sample : Type*} {P q : ℕ}
    (loss : EuclideanSpace ℝ (Fin P) → Sample → ℝ) (D : V → Fin q → Sample) (i : V)
    (W : EuclideanSpace ℝ (Fin P)) : ℝ :=
  (q : ℝ)⁻¹ * ∑ r : Fin q, loss W (D i r)

/-- Definitional unfolding of `collabEmpiricalLocalLoss`. -/
theorem collabEmpiricalLocalLoss_def {V Sample : Type*} {P q : ℕ}
    (loss : EuclideanSpace ℝ (Fin P) → Sample → ℝ) (D : V → Fin q → Sample) (i : V)
    (W : EuclideanSpace ℝ (Fin P)) :
    collabEmpiricalLocalLoss loss D i W = (q : ℝ)⁻¹ * ∑ r : Fin q, loss W (D i r) := by
  unfold collabEmpiricalLocalLoss; rfl

/-- Decentralized empirical risk minimization objective:
`L(\mathbf{W}) = \frac{1}{n} \sum_{i \in \mathcal{V}} \left(\frac{1}{q} \sum_{\varsigma \in D_i}
\ell(\mathbf{W}, \varsigma)\right)`. -/
noncomputable def collabEmpiricalGlobalLoss {V Sample : Type*} [Fintype V] {P q : ℕ}
    (loss : EuclideanSpace ℝ (Fin P) → Sample → ℝ) (D : V → Fin q → Sample)
    (W : EuclideanSpace ℝ (Fin P)) : ℝ :=
  collabGlobalLoss (collabEmpiricalLocalLoss loss D) W

/-- Definitional unfolding of `collabEmpiricalGlobalLoss`. -/
theorem collabEmpiricalGlobalLoss_def {V Sample : Type*} [Fintype V] {P q : ℕ}
    (loss : EuclideanSpace ℝ (Fin P) → Sample → ℝ) (D : V → Fin q → Sample)
    (W : EuclideanSpace ℝ (Fin P)) :
    collabEmpiricalGlobalLoss loss D W =
      (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ((q : ℝ)⁻¹ * ∑ r : Fin q, loss W (D i r)) := by
  unfold collabEmpiricalGlobalLoss collabGlobalLoss collabEmpiricalLocalLoss; rfl

/-- Pooled-dataset equivalence: `collabEmpiricalGlobalLoss` equals the centralized empirical risk
over all `n * q` samples `(i, r) \in \mathcal{V} \times \mathrm{Fin}\, q`. -/
theorem collabEmpiricalGlobalLoss_eq_pooled {V Sample : Type*} [Fintype V] {P q : ℕ}
    (loss : EuclideanSpace ℝ (Fin P) → Sample → ℝ) (D : V → Fin q → Sample)
    (W : EuclideanSpace ℝ (Fin P)) :
    collabEmpiricalGlobalLoss loss D W =
      ((Fintype.card V * q : ℕ) : ℝ)⁻¹ * ∑ p : V × Fin q, loss W (D p.1 p.2) := by
  rw [collabEmpiricalGlobalLoss_def, ← Finset.mul_sum, ← mul_assoc, ← mul_inv, Nat.cast_mul,
    ← Fintype.sum_prod_type (f := fun p : V × Fin q ↦ loss W (D p.1 p.2))]

/-- Identical-dataset specialization: when every agent holds the same dataset `D i = D i₀`,
`collabEmpiricalGlobalLoss` equals `collabEmpiricalLocalLoss` at `i₀`. -/
theorem collabEmpiricalGlobalLoss_eq_local_of_identical {V Sample : Type*} [Fintype V]
    {P q : ℕ} (loss : EuclideanSpace ℝ (Fin P) → Sample → ℝ) (D : V → Fin q → Sample)
    (i₀ : V) (hid : ∀ i : V, D i = D i₀) (W : EuclideanSpace ℝ (Fin P)) :
    collabEmpiricalGlobalLoss loss D W = collabEmpiricalLocalLoss loss D i₀ W := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (@Fintype.card_pos V _ ⟨i₀⟩)
  rw [collabEmpiricalGlobalLoss_def]
  have hsum : ∑ i : V, ((q : ℝ)⁻¹ * ∑ r : Fin q, loss W (D i r)) =
      ∑ _ : V, collabEmpiricalLocalLoss loss D i₀ W := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [collabEmpiricalLocalLoss_def, hid i]
  rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hn_pos.ne', one_mul]

/-- Global convexity of `collabGlobalLoss` whenever each local objective `localLoss i` is convex
on `ℝ^P`. -/
theorem convexOn_collabGlobalLoss {V : Type*} [Fintype V] {P : ℕ}
    {localLoss : V → EuclideanSpace ℝ (Fin P) → ℝ}
    (hconv : ∀ i : V, ConvexOn ℝ Set.univ (localLoss i)) :
    ConvexOn ℝ Set.univ (collabGlobalLoss localLoss) := by
  have hsum : ConvexOn ℝ Set.univ (fun W ↦ ∑ i : V, localLoss i W) := by
    classical
    suffices h : ∀ s : Finset V, ConvexOn ℝ Set.univ (fun W ↦ ∑ i ∈ s, localLoss i W) from
      h Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using (convexOn_const (0 : ℝ) convex_univ)
    | @insert a s' ha ih =>
      have heq : (fun W ↦ ∑ i ∈ insert a s', localLoss i W) =
          (fun W ↦ localLoss a W + ∑ i ∈ s', localLoss i W) := by
        ext W
        exact Finset.sum_insert ha
      rw [heq]
      exact (hconv a).add ih
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 := hsum.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [collabGlobalLoss_def, smul_eq_mul]
  calc (Fintype.card V : ℝ)⁻¹ * ∑ i : V, localLoss i (a • x + b • y)
      ≤ (Fintype.card V : ℝ)⁻¹ * (a * ∑ i : V, localLoss i x + b * ∑ i : V, localLoss i y) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = a * ((Fintype.card V : ℝ)⁻¹ * ∑ i : V, localLoss i x) +
          b * ((Fintype.card V : ℝ)⁻¹ * ∑ i : V, localLoss i y) := by ring

end DistributedERM

/-! ### 2. `MergeModel` (`\eqref{merge}`) and Local SGD (`\eqref{sgd}`) -/

section GossipSGD

/-- Peer-to-peer parameter merging operation `\textsc{MergeModel}(\mathbf{W}_r, \mathbf{W}_i)`:
`\mathbf{W}_i \leftarrow \mathbf{W}_i (1 - \mu) + \mu \mathbf{W}_r`. -/
noncomputable def mergeModel {P : ℕ} (μ : ℝ)
    (W_r W_i : EuclideanSpace ℝ (Fin P)) : EuclideanSpace ℝ (Fin P) :=
  (1 - μ) • W_i + μ • W_r

/-- Definitional unfolding of `mergeModel`. -/
theorem mergeModel_def {P : ℕ} (μ : ℝ) (W_r W_i : EuclideanSpace ℝ (Fin P)) :
    mergeModel μ W_r W_i = (1 - μ) • W_i + μ • W_r := by
  unfold mergeModel; rfl

@[simp, grind =]
theorem mergeModel_zero {P : ℕ} (W_r W_i : EuclideanSpace ℝ (Fin P)) :
    mergeModel 0 W_r W_i = W_i := by
  simp [mergeModel_def]

@[simp, grind =]
theorem mergeModel_one {P : ℕ} (W_r W_i : EuclideanSpace ℝ (Fin P)) :
    mergeModel 1 W_r W_i = W_r := by
  simp [mergeModel_def]

/-- Midpoint averaging (`\mu = 1 / 2`, Section IV-B):
`\textsc{MergeModel}(\mathbf{W}_r, \mathbf{W}_i) = \frac{1}{2}(\mathbf{W}_i + \mathbf{W}_r)`. -/
theorem mergeModel_half {P : ℕ} (W_r W_i : EuclideanSpace ℝ (Fin P)) :
    mergeModel (1 / 2) W_r W_i = (1 / 2 : ℝ) • (W_i + W_r) := by
  rw [mergeModel_def, smul_add]
  norm_num

/-- Symmetry of `mergeModel` at `\mu = 1 / 2`. -/
theorem mergeModel_half_comm {P : ℕ} (W_r W_i : EuclideanSpace ℝ (Fin P)) :
    mergeModel (1 / 2) W_r W_i = mergeModel (1 / 2) W_i W_r := by
  rw [mergeModel_half, mergeModel_half, add_comm]

/-- Convexity preservation of `mergeModel` for `\mu \in [0, 1]`. -/
theorem mergeModel_mem_convex {P : ℕ} {S : Set (EuclideanSpace ℝ (Fin P))}
    (hS : Convex ℝ S) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {W_r W_i : EuclideanSpace ℝ (Fin P)} (hr : W_r ∈ S) (hi : W_i ∈ S) :
    mergeModel μ W_r W_i ∈ S :=
  hS hi hr (sub_nonneg.mpr hμ1) hμ0 (sub_add_cancel 1 μ)

/-- Error bound of `mergeModel` relative to any target parameter `\mathbf{W}^\star` for
`\mu \in [0, 1]`. -/
theorem norm_mergeModel_sub_le {P : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (W_r W_i W_star : EuclideanSpace ℝ (Fin P)) :
    ‖mergeModel μ W_r W_i - W_star‖ ≤ (1 - μ) * ‖W_i - W_star‖ + μ * ‖W_r - W_star‖ := by
  have hdecomp : mergeModel μ W_r W_i - W_star =
      (1 - μ) • (W_i - W_star) + μ • (W_r - W_star) := by
    rw [mergeModel_def]
    module
  rw [hdecomp]
  calc ‖(1 - μ) • (W_i - W_star) + μ • (W_r - W_star)‖
      ≤ ‖(1 - μ) • (W_i - W_star)‖ + ‖μ • (W_r - W_star)‖ := norm_add_le _ _
    _ = (1 - μ) * ‖W_i - W_star‖ + μ * ‖W_r - W_star‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hμ1),
          Real.norm_of_nonneg hμ0]

/-- Exact parallelogram variance reduction identity for midpoint merging (`\mu = 1 / 2`):
`\|\mathrm{mergeModel}(1/2, \mathbf{W}_r, \mathbf{W}_i) - \mathbf{W}^\star\|^2 +
\frac{1}{4}\|\mathbf{W}_i - \mathbf{W}_r\|^2 =
\frac{1}{2}\|\mathbf{W}_i - \mathbf{W}^\star\|^2 +
\frac{1}{2}\|\mathbf{W}_r - \mathbf{W}^\star\|^2`. -/
theorem norm_mergeModel_half_sub_sq {P : ℕ}
    (W_r W_i W_star : EuclideanSpace ℝ (Fin P)) :
    ‖mergeModel (1 / 2) W_r W_i - W_star‖ ^ 2 + (1 / 4 : ℝ) * ‖W_i - W_r‖ ^ 2 =
      (1 / 2 : ℝ) * ‖W_i - W_star‖ ^ 2 + (1 / 2 : ℝ) * ‖W_r - W_star‖ ^ 2 := by
  have h1 : mergeModel (1 / 2) W_r W_i - W_star =
      (1 / 2 : ℝ) • ((W_i - W_star) + (W_r - W_star)) := by
    rw [mergeModel_half]
    module
  have h2 : W_i - W_r = (W_i - W_star) - (W_r - W_star) := by abel
  rw [h1, h2, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow,
    norm_add_sq_real (W_i - W_star) (W_r - W_star),
    norm_sub_sq_real (W_i - W_star) (W_r - W_star)]
  ring

/-- Local stochastic gradient descent (SGD) parameter update:
`\mathbf{W}_i \leftarrow \mathbf{W}_i - \eta \hat{\nabla} L_i(\mathbf{W}_i)`. -/
noncomputable def localSgdStep {P : ℕ} (η : ℝ)
    (W_i g_i : EuclideanSpace ℝ (Fin P)) : EuclideanSpace ℝ (Fin P) :=
  W_i - η • g_i

/-- Definitional unfolding of `localSgdStep`. -/
theorem localSgdStep_def {P : ℕ} (η : ℝ) (W_i g_i : EuclideanSpace ℝ (Fin P)) :
    localSgdStep η W_i g_i = W_i - η • g_i := by
  unfold localSgdStep; rfl

/-- Combined Algorithm 2 round update: merge received peer parameters `W_r`
with weight `\mu`, then perform a local SGD step with step size `\eta` and stochastic gradient
`g_i`. -/
noncomputable def gossipSgdRound {P : ℕ} (μ η : ℝ)
    (W_r W_i g_i : EuclideanSpace ℝ (Fin P)) : EuclideanSpace ℝ (Fin P) :=
  localSgdStep η (mergeModel μ W_r W_i) g_i

/-- Definitional unfolding of `gossipSgdRound`. -/
theorem gossipSgdRound_def {P : ℕ} (μ η : ℝ) (W_r W_i g_i : EuclideanSpace ℝ (Fin P)) :
    gossipSgdRound μ η W_r W_i g_i = ((1 - μ) • W_i + μ • W_r) - η • g_i := by
  unfold gossipSgdRound localSgdStep mergeModel; rfl

/-- One-step squared-distance identity for `gossipSgdRound` relative to `\mathbf{W}^\star`:
`\|\mathbf{W}_i^{\mathrm{new}} - \mathbf{W}^\star\|^2 =
\|\tilde{\mathbf{W}}_i - \mathbf{W}^\star\|^2 - 2\eta \langle \mathbf{g}_i,
\tilde{\mathbf{W}}_i - \mathbf{W}^\star \rangle + \eta^2 \|\mathbf{g}_i\|^2`,
where `\tilde{\mathbf{W}}_i = \mathrm{mergeModel}(\mu, \mathbf{W}_r, \mathbf{W}_i)`. -/
theorem norm_gossipSgdRound_sub_sq {P : ℕ} (μ η : ℝ)
    (W_r W_i g_i W_star : EuclideanSpace ℝ (Fin P)) :
    ‖gossipSgdRound μ η W_r W_i g_i - W_star‖ ^ 2 =
      ‖mergeModel μ W_r W_i - W_star‖ ^ 2 -
        2 * η * ⟪g_i, mergeModel μ W_r W_i - W_star⟫_ℝ +
        η ^ 2 * ‖g_i‖ ^ 2 := by
  have hsub : gossipSgdRound μ η W_r W_i g_i - W_star =
      (mergeModel μ W_r W_i - W_star) - η • g_i := by
    rw [gossipSgdRound_def, mergeModel_def]
    abel
  rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right, real_inner_comm (mergeModel μ W_r W_i - W_star) g_i]
  ring

/-- Convex subgradient Lyapunov bound for one Algorithm 2 round (`\label{alg:2}`, `\eqref{sgd}`):
when `g_i ∈ ∂ L_i(\tilde{\mathbf{W}}_i)` at `\tilde{\mathbf{W}}_i = \mathrm{mergeModel}(\mu,
\mathbf{W}_r, \mathbf{W}_i)` and `\eta \ge 0`,
`\|\mathbf{W}_i^{\mathrm{new}} - \mathbf{W}^\star\|^2 \le
\|\tilde{\mathbf{W}}_i - \mathbf{W}^\star\|^2 - 2\eta (L_i(\tilde{\mathbf{W}}_i) -
L_i(\mathbf{W}^\star)) + \eta^2 \|\mathbf{g}_i\|^2`. -/
theorem norm_gossipSgdRound_sub_sq_le_of_hilbertSubdiff {V : Type*} {P : ℕ}
    {localLoss : V → EuclideanSpace ℝ (Fin P) → ℝ} {i : V} {μ η : ℝ} (hη : 0 ≤ η)
    {W_r W_i g_i W_star : EuclideanSpace ℝ (Fin P)}
    (hg : g_i ∈ Optimization.hilbertSubdiff (localLoss i) (mergeModel μ W_r W_i)) :
    ‖gossipSgdRound μ η W_r W_i g_i - W_star‖ ^ 2 ≤
      ‖mergeModel μ W_r W_i - W_star‖ ^ 2 -
        2 * η * (localLoss i (mergeModel μ W_r W_i) - localLoss i W_star) +
        η ^ 2 * ‖g_i‖ ^ 2 := by
  have hsub : localLoss i (mergeModel μ W_r W_i) +
      ⟪g_i, W_star - mergeModel μ W_r W_i⟫_ℝ ≤ localLoss i W_star :=
    Optimization.mem_hilbertSubdiff_iff.mp hg W_star
  have hinner : localLoss i (mergeModel μ W_r W_i) - localLoss i W_star ≤
      ⟪g_i, mergeModel μ W_r W_i - W_star⟫_ℝ := by
    have hneg : ⟪g_i, W_star - mergeModel μ W_r W_i⟫_ℝ =
        -⟪g_i, mergeModel μ W_r W_i - W_star⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  have hmul : 2 * η * (localLoss i (mergeModel μ W_r W_i) - localLoss i W_star) ≤
      2 * η * ⟪g_i, mergeModel μ W_r W_i - W_star⟫_ℝ :=
    mul_le_mul_of_nonneg_left hinner (by linarith)
  rw [norm_gossipSgdRound_sub_sq]
  linarith

end GossipSGD

/-! ### 3. Network-Wide Pairwise Gossip Averaging (`\label{alg:2}`, `\mu = 1 / 2`) -/

section NetworkGossipMerge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Network-wide pairwise gossip parameter update at `\mu = 1 / 2`: when agent `i` exchanges
models with agent `j`, each node `u` updates its parameter vector via `gossipMatrix i j`. -/
noncomputable def gossipMergeState {P : ℕ} (i j : V)
    (W : V → EuclideanSpace ℝ (Fin P)) (u : V) : EuclideanSpace ℝ (Fin P) :=
  ∑ v : V, gossipMatrix i j u v • W v

/-- Definitional unfolding of `gossipMergeState`. -/
theorem gossipMergeState_def {P : ℕ} (i j : V)
    (W : V → EuclideanSpace ℝ (Fin P)) (u : V) :
    gossipMergeState i j W u = ∑ v : V, gossipMatrix i j u v • W v := by
  unfold gossipMergeState; rfl

/-- When `i = j`, `gossipMergeState i i W = W`. -/
@[simp]
theorem gossipMergeState_self {P : ℕ} (i : V) (W : V → EuclideanSpace ℝ (Fin P)) :
    gossipMergeState i i W = W := by
  ext u k
  simp [gossipMergeState_def]

/-- For distinct communicating agents `i ≠ j`, `gossipMergeState i j W i` equals
`mergeModel (1 / 2) (W j) (W i)`. -/
theorem gossipMergeState_apply_left {P : ℕ} {i j : V} (hij : i ≠ j)
    (W : V → EuclideanSpace ℝ (Fin P)) :
    gossipMergeState i j W i = mergeModel (1 / 2) (W j) (W i) := by
  rw [gossipMergeState_def, mergeModel_half]
  have hsum : ∑ v : V, gossipMatrix i j i v • W v =
      gossipMatrix i j i i • W i + gossipMatrix i j i j • W j := by
    rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset V)), Finset.sum_pair hij]
    intro v _ hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    simp [gossipMatrix_apply, hij, hv.1, hv.2, Ne.symm hv.1]
  rw [hsum]
  simp [gossipMatrix_apply, hij, smul_add]

/-- For distinct communicating agents `i ≠ j`, `gossipMergeState i j W j` equals
`mergeModel (1 / 2) (W i) (W j)`. -/
theorem gossipMergeState_apply_right {P : ℕ} {i j : V} (hij : i ≠ j)
    (W : V → EuclideanSpace ℝ (Fin P)) :
    gossipMergeState i j W j = mergeModel (1 / 2) (W i) (W j) := by
  rw [gossipMergeState_def, mergeModel_half, add_comm]
  have hji : j ≠ i := Ne.symm hij
  have hsum : ∑ v : V, gossipMatrix i j j v • W v =
      gossipMatrix i j j i • W i + gossipMatrix i j j j • W j := by
    rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset V)), Finset.sum_pair hij]
    intro v _ hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    simp [gossipMatrix_apply, hij, hv.1, hv.2, Ne.symm hv.2]
  rw [hsum]
  simp [gossipMatrix_apply, hij, hji, smul_add]

/-- Every non-participating agent `u ∉ {i, j}` retains its parameter vector `W u`. -/
theorem gossipMergeState_apply_of_ne {P : ℕ} {i j u : V} (hui : u ≠ i) (huj : u ≠ j)
    (W : V → EuclideanSpace ℝ (Fin P)) :
    gossipMergeState i j W u = W u := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [gossipMergeState_def]
    have hsum : ∑ v : V, gossipMatrix i j u v • W v = gossipMatrix i j u u • W u := by
      refine Finset.sum_eq_single u (fun v _ hvu ↦ ?_) (fun hu ↦ absurd (Finset.mem_univ u) hu)
      simp [gossipMatrix_apply, hij, hui, huj, hvu.symm]
    rw [hsum]
    simp [gossipMatrix_apply, hij, hui, huj]

/-- Convexity preservation for `gossipMergeState`: if every agent's parameter vector lies in a
convex set `S`, then so does `gossipMergeState i j W u` for every `u : V`. -/
theorem gossipMergeState_mem_convex {P : ℕ} {S : Set (EuclideanSpace ℝ (Fin P))}
    (hS : Convex ℝ S) (i j : V) {W : V → EuclideanSpace ℝ (Fin P)}
    (hW : ∀ v : V, W v ∈ S) (u : V) :
    gossipMergeState i j W u ∈ S := by
  rw [gossipMergeState_def]
  exact hS.sum_mem (fun v _ ↦ gossipMatrix_nonneg i j u v) (sum_row_gossipMatrix i j u)
    (fun v _ ↦ hW v)

/-- Conservation of the total parameter sum across all agents under `gossipMergeState`. -/
theorem sum_gossipMergeState {P : ℕ} (i j : V) (W : V → EuclideanSpace ℝ (Fin P)) :
    ∑ u : V, gossipMergeState i j W u = ∑ u : V, W u := by
  simp only [gossipMergeState_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.sum_smul]
  have hcol : ∑ u : V, gossipMatrix i j u v = 1 := by
    simpa only [(gossipMatrix_symm i j).apply] using sum_row_gossipMatrix i j v
  rw [hcol, one_smul]

/-- Network-wide squared-distance contraction under pairwise gossip averaging (`i ≠ j`):
`\sum_{u \in \mathcal{V}} \|\mathbf{W}_u^+ - \mathbf{W}^\star\|^2 +
\frac{1}{2} \|\mathbf{W}_i - \mathbf{W}_j\|^2 =
\sum_{u \in \mathcal{V}} \|\mathbf{W}_u - \mathbf{W}^\star\|^2`. -/
theorem sum_norm_sq_gossipMergeState {P : ℕ} {i j : V} (hij : i ≠ j)
    (W : V → EuclideanSpace ℝ (Fin P)) (W_star : EuclideanSpace ℝ (Fin P)) :
    (∑ u : V, ‖gossipMergeState i j W u - W_star‖ ^ 2) +
        (1 / 2 : ℝ) * ‖W i - W j‖ ^ 2 =
      ∑ u : V, ‖W u - W_star‖ ^ 2 := by
  have hpair : ∀ f : V → ℝ, ∑ u : V, f u =
      f i + f j + ∑ u ∈ (Finset.univ.erase i).erase j, f u := by
    intro f
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ i),
      ← Finset.add_sum_erase _ f hj_mem, add_assoc]
  rw [hpair (fun u ↦ ‖gossipMergeState i j W u - W_star‖ ^ 2),
    hpair (fun u ↦ ‖W u - W_star‖ ^ 2)]
  have hrest : ∑ u ∈ (Finset.univ.erase i).erase j, ‖gossipMergeState i j W u - W_star‖ ^ 2 =
      ∑ u ∈ (Finset.univ.erase i).erase j, ‖W u - W_star‖ ^ 2 := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have huj : u ≠ j := (Finset.mem_erase.mp hu).1
    have hui : u ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
    rw [gossipMergeState_apply_of_ne hui huj]
  rw [hrest, gossipMergeState_apply_left hij, gossipMergeState_apply_right hij,
    mergeModel_half_comm (W i) (W j)]
  have hpar := norm_mergeModel_half_sub_sq (W j) (W i) W_star
  linarith

/-- Expected network parameter state after one randomized gossip communication round: when `i`
wakes up uniformly with probability `1 / n` and selects `j` with
probability `P_{ij}` (`P_{ii} = 0`, `∑_j P_{ij} = 1`), the expected parameter vector at node `u`
is governed by `I - (1 / (2n)) Σ + (1 / (2n)) (P + Pᵀ)`. -/
theorem expected_gossipMergeState_eq {P : ℕ} (Prob : Matrix V V ℝ)
    (hdiag : ∀ i : V, Prob i i = 0) (hrow : ∀ i : V, ∑ j : V, Prob i j = 1)
    (W : V → EuclideanSpace ℝ (Fin P)) (u : V) :
    (Fintype.card V : ℝ)⁻¹ •
        ∑ i : V, ∑ j : V, Prob i j • gossipMergeState i j W u =
      ∑ v : V,
        (1 - (2 * (Fintype.card V : ℝ))⁻¹ •
            Matrix.diagonal (fun a : V ↦ ∑ b : V, (Prob a b + Prob b a)) +
          (2 * (Fintype.card V : ℝ))⁻¹ • (Prob + Probᵀ)) u v • W v := by
  ext k
  have hexp := congrFun (congrFun (expectedGossipMatrix_eq_sum Prob hdiag hrow) u)
  simp only [gossipMergeState_def, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
    smul_eq_mul, Finset.mul_sum]
  have hswap : ∀ i : V,
      ∑ j : V, ∑ v : V,
        (Fintype.card V : ℝ)⁻¹ * (Prob i j * (gossipMatrix i j u v * (W v).ofLp k)) =
      ∑ v : V, ∑ j : V,
        (Fintype.card V : ℝ)⁻¹ * (Prob i j * (gossipMatrix i j u v * (W v).ofLp k)) :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← hexp v, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (Fintype.card V : ℝ)⁻¹ * (Prob i j * (gossipMatrix i j u v * (W v).ofLp k)) =
    (Fintype.card V : ℝ)⁻¹ * (Prob i j * gossipMatrix i j u v) * (W v).ofLp k
  ring

/-- The expected gossip transition matrix `I - (1 / (2n)) Σ + (1 / (2n)) (P + Pᵀ)` belongs to
`doublyStochastic ℝ V` whenever `V` is nonempty and `Prob` is a zero-diagonal row-stochastic
matrix. -/
theorem expectedGossipMatrix_mem_doublyStochastic [Nonempty V] (Prob : Matrix V V ℝ)
    (hnn : ∀ i j : V, 0 ≤ Prob i j) (hdiag : ∀ i : V, Prob i i = 0)
    (hrow : ∀ i : V, ∑ j : V, Prob i j = 1) :
    (1 - (2 * (Fintype.card V : ℝ))⁻¹ •
        Matrix.diagonal (fun u : V ↦ ∑ v : V, (Prob u v + Prob v u)) +
      (2 * (Fintype.card V : ℝ))⁻¹ • (Prob + Probᵀ)) ∈ doublyStochastic ℝ V := by
  rw [← expectedGossipMatrix_eq_sum Prob hdiag hrow]
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have heq : (Fintype.card V : ℝ)⁻¹ • ∑ i : V, ∑ j : V, Prob i j • gossipMatrix i j =
      ∑ p : V × V, ((Fintype.card V : ℝ)⁻¹ * Prob p.1 p.2) • gossipMatrix p.1 p.2 := by
    rw [Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]
  have hsum : ∑ p : V × V, (Fintype.card V : ℝ)⁻¹ * Prob p.1 p.2 = 1 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : V, ∑ j : V, (Fintype.card V : ℝ)⁻¹ * Prob i j =
        (Fintype.card V : ℝ)⁻¹ := fun i ↦ by
      rw [← Finset.mul_sum, hrow i, mul_one]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
  rw [heq]
  exact convex_doublyStochastic.sum_mem
    (fun p _ ↦ mul_nonneg (inv_nonneg.mpr hn_pos.le) (hnn p.1 p.2))
    hsum (fun p _ ↦ gossipMatrix_mem_doublyStochastic p.1 p.2)

end NetworkGossipMerge

end Papers.arxiv_2101_06917
