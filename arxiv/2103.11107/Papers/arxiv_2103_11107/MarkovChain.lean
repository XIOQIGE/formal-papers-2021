module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Deshpande, Rameshwar Pratap, "On
   Subspace Approximation and Subset Selection in Fewer Passes by MCMC Sampling",
   arXiv:2103.11107 (v1), https://arxiv.org/abs/2103.11107. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11107.Defs
public import PaperLib.Probability.MarkovChain.FiniteMixing

/-!
# Adaptive Sampling, Metropolis-Hastings MCMC Sampling, and Total Variation Distance

This module formalizes the adaptive sampling distributions, Metropolis-Hastings Markov chain
transition kernels (`ProbabilityTheory.IsStochasticMatrix`), $m$-step MCMC
point/batch/subset/trajectory distributions using `Matrix.vecMul`, multi-round and two-pass
expectation functionals, and finite total variation distance inequalities on canonical
`ProbabilityTheory.tvDistVec` from *On Subspace Approximation and Subset Selection in Fewer
Passes by MCMC Sampling* by Amit Deshpande and Rameshwar Pratap (`arXiv:2103.11107v1`), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_11107.adaptivePointProb`, `Papers.arxiv_2103_11107.adaptiveBatchProb`,
  `Papers.arxiv_2103_11107.adaptiveSubsetProb`: adaptive point, batch, and subset distributions.
* `Papers.arxiv_2103_11107.proposalProb`, `Papers.arxiv_2103_11107.mcmcAcceptProb`,
  `Papers.arxiv_2103_11107.mcmcTransition`,
  `Papers.arxiv_2103_11107.isStochasticMatrix_mcmcTransition`,
  `Papers.arxiv_2103_11107.mcmcPointProb`, `Papers.arxiv_2103_11107.mcmcBatchProb`,
  `Papers.arxiv_2103_11107.mcmcSubsetProb`: Metropolis-Hastings MCMC kernel and sampling laws.
* `Papers.arxiv_2103_11107.batchSet`, `Papers.arxiv_2103_11107.iteratedBatchUnion`,
  `Papers.arxiv_2103_11107.adaptiveTrajectoryProb`,
  `Papers.arxiv_2103_11107.mcmcTrajectoryProb`, `Papers.arxiv_2103_11107.indP`,
  `Papers.arxiv_2103_11107.adaptiveOneRoundExpect`,
  `Papers.arxiv_2103_11107.mcmcOneRoundExpect`,
  `Papers.arxiv_2103_11107.adaptiveMultiRoundExpect`,
  `Papers.arxiv_2103_11107.mcmcMultiRoundExpect`, `Papers.arxiv_2103_11107.twoPassMcmcExpect`,
  `Papers.arxiv_2103_11107.tvDistVec_pushforward_le`,
  `Papers.arxiv_2103_11107.sum_pos_sub_eq_tvDistVec`, and
  `Papers.arxiv_2103_11107.sum_mul_sub_le_tvDistVec_mul`: trajectory laws, expectations, and
  total variation helpers on `ProbabilityTheory.tvDistVec`.

## Source correspondence

* Section 3 (`l_p_subspace.tex`, Algorithm 1, lines 27–50 and Section 3.1, lines 135–167): each
  round draws an i.i.d. batch of $t$ points (`Fin t → Fin n`, mapped to `Finset (Fin n)` via
  `batchSet`, clarifying `While |A_i| <= t` per `l_p_subspace.tex` lines 12, 138–143, 183, 207).
-/

public section

namespace Papers.arxiv_2103_11107

open scoped BigOperators Matrix
open ProbabilityTheory

/-! ### Single-Point and Batch Adaptive Sampling -/

/-- Single-point adaptive sampling probability $p_S(x_i) = d(x_i, \mathrm{span}(S))^p /
\mathrm{err}_p(\mathcal{X}, S)$ (uniform $1/n$ when $\mathrm{err}_p(\mathcal{X}, S) = 0$). -/
noncomputable def adaptivePointProb {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  if subsetErrP p X S = 0 then (if n = 0 then 0 else 1 / (n : ℝ))
  else pointSubspaceDist (X i) (subsetSpan X S) ^ p / subsetErrP p X S
/-- Definitional unfolding of `adaptivePointProb`. -/
theorem adaptivePointProb_def {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) (i : Fin n) :
    adaptivePointProb p X S i =
      if subsetErrP p X S = 0 then (if n = 0 then 0 else 1 / (n : ℝ))
      else pointSubspaceDist (X i) (subsetSpan X S) ^ p / subsetErrP p X S := by rfl
/-- The single-point adaptive sampling probability is non-negative. -/
@[simp] theorem adaptivePointProb_nonneg {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) (i : Fin n) : 0 ≤ adaptivePointProb p X S i := by
  rw [adaptivePointProb_def]; split_ifs
  exacts [le_rfl, by positivity, div_nonneg (Real.rpow_nonneg
    (pointSubspaceDist_nonneg (X i) _) p) (subsetErrP_nonneg p X S)]
/-- Formula for `adaptivePointProb` when $\mathrm{err}_p(\mathcal{X}, S) > 0$. -/
theorem adaptivePointProb_of_pos {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) (i : Fin n) (h : 0 < subsetErrP p X S) :
    adaptivePointProb p X S i =
      pointSubspaceDist (X i) (subsetSpan X S) ^ p / subsetErrP p X S := by
  simp [adaptivePointProb_def, h.ne']
/-- For $n > 0$, the single-point adaptive sampling probabilities sum to $1$. -/
@[simp, grind =] theorem sum_adaptivePointProb {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin n)) (hn : 0 < n) :
    ∑ i : Fin n, adaptivePointProb p X S i = 1 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  by_cases herr : subsetErrP p X S = 0
  · simp [adaptivePointProb_def, herr, hn.ne', hn']
  · have hpt : ∀ i, adaptivePointProb p X S i =
        pointSubspaceDist (X i) (subsetSpan X S) ^ p / subsetErrP p X S := fun i ↦ by
      simp [adaptivePointProb_def, herr]
    simp_rw [hpt, ← Finset.sum_div, ← errP_def, ← subsetErrP_def]; exact div_self herr

/-- Probability $P^{(1)}(B \mid S) = \prod_{j=1}^t p_S(x_{B_j})$ of an i.i.d. adaptive batch. -/
noncomputable def adaptiveBatchProb {n d t : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) (B : Fin t → Fin n) : ℝ :=
  ∏ j : Fin t, adaptivePointProb p X S (B j)
/-- Definitional unfolding of `adaptiveBatchProb`. -/
theorem adaptiveBatchProb_def {n d t : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) (B : Fin t → Fin n) :
    adaptiveBatchProb p X S B = ∏ j : Fin t, adaptivePointProb p X S (B j) := by rfl
/-- The batch adaptive sampling probability is non-negative. -/
@[simp] theorem adaptiveBatchProb_nonneg {n d t : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin n)) (B : Fin t → Fin n) :
    0 ≤ adaptiveBatchProb p X S B := by
  exact Finset.prod_nonneg fun j _ ↦ adaptivePointProb_nonneg p X S (B j)
/-- For $n > 0$, the batch adaptive sampling probabilities sum to $1$ over all $t$-tuples. -/
@[simp, grind =] theorem sum_adaptiveBatchProb {n d t : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin n)) (hn : 0 < n) :
    ∑ B : Fin t → Fin n, adaptiveBatchProb p X S B = 1 := by
  simp_rw [adaptiveBatchProb_def]
  have hpi : (Finset.univ : Finset (Fin t → Fin n)) =
      Fintype.piFinset fun _ : Fin t ↦ (Finset.univ : Finset (Fin n)) := by ext B; simp
  rw [hpi, ← Finset.prod_univ_sum]; simp [sum_adaptivePointProb p X S hn]

/-! ### Metropolis-Hastings Proposal, Transition Kernel, and MCMC Sampling -/

/-- MCMC proposal probability $q(x_i) = \frac{1}{2} p_{\tilde{S}}(x_i) + \frac{1}{2n}$. -/
noncomputable def proposalProb {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde : Finset (Fin n)) (i : Fin n) : ℝ :=
  (1 / 2) * adaptivePointProb p X S_tilde i + (if n = 0 then 0 else 1 / (2 * (n : ℝ)))
/-- Definitional unfolding of `proposalProb`. -/
theorem proposalProb_def {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde : Finset (Fin n)) (i : Fin n) :
    proposalProb p X S_tilde i =
      (1 / 2) * adaptivePointProb p X S_tilde i + (if n = 0 then 0 else 1 / (2 * (n : ℝ))) := by
  rfl
/-- The MCMC proposal probability is non-negative. -/
@[simp] theorem proposalProb_nonneg {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde : Finset (Fin n)) (i : Fin n) : 0 ≤ proposalProb p X S_tilde i := by
  rw [proposalProb_def]; split_ifs <;>
    exact add_nonneg (mul_nonneg (by norm_num) (adaptivePointProb_nonneg p X S_tilde i))
      (by positivity)
/-- For $n > 0$, the MCMC proposal probability $q(x_i)$ is strictly positive. -/
theorem proposalProb_pos {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde : Finset (Fin n)) (i : Fin n) (hn : 0 < n) : 0 < proposalProb p X S_tilde i := by
  rw [proposalProb_def]; simp only [hn.ne', ↓reduceIte]
  have h1 : 0 ≤ (1 / 2 : ℝ) * adaptivePointProb p X S_tilde i :=
    mul_nonneg (by norm_num) (adaptivePointProb_nonneg p X S_tilde i)
  have h2 : 0 < 1 / (2 * (n : ℝ)) := by positivity
  linarith
/-- For $n > 0$, the MCMC proposal probabilities sum to $1$. -/
@[simp, grind =] theorem sum_proposalProb {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde : Finset (Fin n)) (hn : 0 < n) :
    ∑ i : Fin n, proposalProb p X S_tilde i = 1 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpt : ∀ i, proposalProb p X S_tilde i =
      (1 / 2) * adaptivePointProb p X S_tilde i + 1 / (2 * (n : ℝ)) := fun i ↦ by
    simp [proposalProb_def, hn.ne']
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_adaptivePointProb p X S_tilde hn]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp; ring
/-- The proposal probability $q(x_i)$ is at least $\frac{1}{2} p_{\tilde{S}}(x_i)$. -/
theorem half_adaptivePointProb_le_proposalProb {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde : Finset (Fin n)) (i : Fin n) :
    (1 / 2) * adaptivePointProb p X S_tilde i ≤ proposalProb p X S_tilde i := by
  rw [proposalProb_def]; split_ifs <;> exact le_add_of_nonneg_right (by positivity)

/-- Metropolis-Hastings acceptance probability $\min(1, \frac{p_S(y) q(x)}{p_S(x) q(y)})$. -/
noncomputable def mcmcAcceptProb {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde S : Finset (Fin n)) (x y : Fin n) : ℝ :=
  if adaptivePointProb p X S x * proposalProb p X S_tilde y = 0 then 1
  else min 1 ((adaptivePointProb p X S y * proposalProb p X S_tilde x) /
    (adaptivePointProb p X S x * proposalProb p X S_tilde y))
/-- Definitional unfolding of `mcmcAcceptProb`. -/
theorem mcmcAcceptProb_def {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde S : Finset (Fin n)) (x y : Fin n) :
    mcmcAcceptProb p X S_tilde S x y =
      if adaptivePointProb p X S x * proposalProb p X S_tilde y = 0 then 1
      else min 1 ((adaptivePointProb p X S y * proposalProb p X S_tilde x) /
        (adaptivePointProb p X S x * proposalProb p X S_tilde y)) := by rfl
/-- The Metropolis-Hastings acceptance probability is non-negative. -/
@[simp] theorem mcmcAcceptProb_nonneg {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde S : Finset (Fin n)) (x y : Fin n) : 0 ≤ mcmcAcceptProb p X S_tilde S x y := by
  rw [mcmcAcceptProb_def]; split_ifs
  exacts [zero_le_one, le_min zero_le_one (div_nonneg
    (mul_nonneg (adaptivePointProb_nonneg p X S y) (proposalProb_nonneg p X S_tilde x))
    (mul_nonneg (adaptivePointProb_nonneg p X S x) (proposalProb_nonneg p X S_tilde y)))]
/-- The Metropolis-Hastings acceptance probability is at most $1$. -/
theorem mcmcAcceptProb_le_one {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde S : Finset (Fin n)) (x y : Fin n) : mcmcAcceptProb p X S_tilde S x y ≤ 1 := by
  rw [mcmcAcceptProb_def]; split_ifs; exacts [le_rfl, min_le_left 1 _]
/-- The Metropolis-Hastings acceptance probability at $y = x$ equals $1$. -/
@[simp, grind =] theorem mcmcAcceptProb_self {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde S : Finset (Fin n)) (x : Fin n) :
    mcmcAcceptProb p X S_tilde S x x = 1 := by
  rw [mcmcAcceptProb_def]; split_ifs with h
  · rfl
  · rw [div_self h, min_self]

/-- Single-step Metropolis-Hastings transition kernel $K(x, y)$ with proposal $q$ and target
distribution $p_S$. -/
noncomputable def mcmcTransition {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde S : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun x y ↦
    if y = x then
      1 - ∑ z ∈ Finset.univ.erase x, proposalProb p X S_tilde z * mcmcAcceptProb p X S_tilde S x z
    else proposalProb p X S_tilde y * mcmcAcceptProb p X S_tilde S x y
/-- Definitional unfolding of `mcmcTransition`. -/
theorem mcmcTransition_def {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde S : Finset (Fin n)) (x y : Fin n) :
    mcmcTransition p X S_tilde S x y =
      if y = x then
        1 - ∑ z ∈ Finset.univ.erase x,
          proposalProb p X S_tilde z * mcmcAcceptProb p X S_tilde S x z
      else proposalProb p X S_tilde y * mcmcAcceptProb p X S_tilde S x y := by rfl
/-- For $n > 0$, all entries of the MCMC transition kernel are non-negative. -/
theorem mcmcTransition_nonneg {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde S : Finset (Fin n)) (x y : Fin n) (hn : 0 < n) :
    0 ≤ mcmcTransition p X S_tilde S x y := by
  rw [mcmcTransition_def]; split_ifs
  · rw [sub_nonneg]
    refine (Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
      (mcmcAcceptProb_le_one p X S_tilde S x z) (proposalProb_nonneg p X S_tilde z)).trans ?_
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset x Finset.univ)
      fun z _ _ ↦ by simp).trans_eq (by simp [sum_proposalProb p X S_tilde hn])
  · exact mul_nonneg (proposalProb_nonneg p X S_tilde y) (mcmcAcceptProb_nonneg p X S_tilde S x y)
/-- Every row of the MCMC transition kernel sums to $1$. -/
@[simp, grind =] theorem sum_mcmcTransition {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde S : Finset (Fin n)) (x : Fin n) :
    ∑ y : Fin n, mcmcTransition p X S_tilde S x y = 1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
  have hdiag : mcmcTransition p X S_tilde S x x = 1 - ∑ z ∈ Finset.univ.erase x,
      proposalProb p X S_tilde z * mcmcAcceptProb p X S_tilde S x z := by simp [mcmcTransition_def]
  have hoff : ∑ y ∈ Finset.univ.erase x, mcmcTransition p X S_tilde S x y =
      ∑ z ∈ Finset.univ.erase x, proposalProb p X S_tilde z * mcmcAcceptProb p X S_tilde S x z :=
    Finset.sum_congr rfl fun y hy ↦ by simp [mcmcTransition_def, Finset.ne_of_mem_erase hy]
  rw [hdiag, hoff, sub_add_cancel]

/-- For $n > 0$, `mcmcTransition` is a row-stochastic matrix
(`ProbabilityTheory.IsStochasticMatrix`). -/
theorem isStochasticMatrix_mcmcTransition {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde S : Finset (Fin n)) (hn : 0 < n) :
    IsStochasticMatrix (mcmcTransition p X S_tilde S) :=
  ⟨fun x y ↦ mcmcTransition_nonneg p X S_tilde S x y hn, sum_mcmcTransition p X S_tilde S⟩

/-- Single-point distribution $\tilde{P}^{(1)}_m(\cdot \mid S)$ of an $m$-step Metropolis-Hastings
walk initialized at proposal $q$ and evolving for $m - 1$ steps under `mcmcTransition`. -/
noncomputable def mcmcPointProb {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde S : Finset (Fin n)) : ℕ → Fin n → ℝ
  | 0 | 1 => proposalProb p X S_tilde
  | m + 2 => (mcmcPointProb p X S_tilde S (m + 1)) ᵥ* (mcmcTransition p X S_tilde S)
/-- Definitional unfolding of `mcmcPointProb`. -/
theorem mcmcPointProb_def {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde S : Finset (Fin n)) (m : ℕ) :
    mcmcPointProb p X S_tilde S m = match m with
      | 0 | 1 => proposalProb p X S_tilde
      | m' + 2 =>
        (mcmcPointProb p X S_tilde S (m' + 1)) ᵥ* (mcmcTransition p X S_tilde S) := by
  rcases m with _ | _ | _ <;> rfl
/-- At $m = 0$, `mcmcPointProb` is the proposal distribution $q$. -/
@[simp, grind =] theorem mcmcPointProb_zero {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde S : Finset (Fin n)) :
    mcmcPointProb p X S_tilde S 0 = proposalProb p X S_tilde := by rfl
/-- At $m = 1$, `mcmcPointProb` is the initial draw from the proposal distribution $q$. -/
@[simp, grind =] theorem mcmcPointProb_one {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde S : Finset (Fin n)) :
    mcmcPointProb p X S_tilde S 1 = proposalProb p X S_tilde := by rfl
/-- One-step evolution of `mcmcPointProb` from $m + 1$ to $m + 2$ steps. -/
@[simp, grind =] theorem mcmcPointProb_succ_succ {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde S : Finset (Fin n)) (m : ℕ) :
    mcmcPointProb p X S_tilde S (m + 2) =
      (mcmcPointProb p X S_tilde S (m + 1)) ᵥ* (mcmcTransition p X S_tilde S) := by rfl
/-- For $n > 0$, `mcmcPointProb` is a `ProbabilityTheory.IsProbDist`. -/
theorem isProbDist_mcmcPointProb {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde S : Finset (Fin n)) (m : ℕ) (hn : 0 < n) :
    IsProbDist (mcmcPointProb p X S_tilde S m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m'
    · exact ⟨proposalProb_nonneg p X S_tilde, sum_proposalProb p X S_tilde hn⟩
    · exact ⟨proposalProb_nonneg p X S_tilde, sum_proposalProb p X S_tilde hn⟩
    · rw [mcmcPointProb_succ_succ]
      exact (isStochasticMatrix_mcmcTransition p X S_tilde S hn).vecMul_isProbDist
        (ih (m' + 1) (Nat.lt_succ_self _))
/-- For $n > 0$, the $m$-step MCMC single-point sampling probabilities are non-negative. -/
theorem mcmcPointProb_nonneg {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde S : Finset (Fin n)) (m : ℕ) (i : Fin n) (hn : 0 < n) :
    0 ≤ mcmcPointProb p X S_tilde S m i :=
  (isProbDist_mcmcPointProb p X S_tilde S m hn).nonneg i
/-- For $n > 0$, the $m$-step MCMC single-point sampling probabilities sum to $1$. -/
@[simp, grind =] theorem sum_mcmcPointProb {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde S : Finset (Fin n)) (m : ℕ) (hn : 0 < n) :
    ∑ i : Fin n, mcmcPointProb p X S_tilde S m i = 1 :=
  (isProbDist_mcmcPointProb p X S_tilde S m hn).sum_eq_one

/-- Probability $\tilde{P}^{(1)}_m(A \mid S) = \prod_{j=1}^t \tilde{P}^{(1)}_m(A_j \mid S)$ of an
i.i.d. batch of $t$ independent $m$-step MCMC walks. -/
noncomputable def mcmcBatchProb {n d t : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde S : Finset (Fin n)) (m : ℕ) (A : Fin t → Fin n) : ℝ :=
  ∏ j : Fin t, mcmcPointProb p X S_tilde S m (A j)
/-- Definitional unfolding of `mcmcBatchProb`. -/
theorem mcmcBatchProb_def {n d t : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde S : Finset (Fin n)) (m : ℕ) (A : Fin t → Fin n) :
    mcmcBatchProb p X S_tilde S m A = ∏ j : Fin t, mcmcPointProb p X S_tilde S m (A j) := by rfl

/-- For $n > 0$, the MCMC batch sampling probability is non-negative. -/
theorem mcmcBatchProb_nonneg {n d t : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde S : Finset (Fin n)) (m : ℕ) (A : Fin t → Fin n) (hn : 0 < n) :
    0 ≤ mcmcBatchProb p X S_tilde S m A := by
  exact Finset.prod_nonneg fun j _ ↦ mcmcPointProb_nonneg p X S_tilde S m (A j) hn

/-- For $n > 0$, the MCMC batch sampling probabilities sum to $1$ over all $t$-tuples. -/
@[simp, grind =] theorem sum_mcmcBatchProb {n d t : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde S : Finset (Fin n)) (m : ℕ) (hn : 0 < n) :
    ∑ A : Fin t → Fin n, mcmcBatchProb p X S_tilde S m A = 1 := by
  simp_rw [mcmcBatchProb_def]
  have hpi : (Finset.univ : Finset (Fin t → Fin n)) =
      Fintype.piFinset fun _ : Fin t ↦ (Finset.univ : Finset (Fin n)) := by ext A; simp
  rw [hpi, ← Finset.prod_univ_sum]; simp [sum_mcmcPointProb p X S_tilde S m hn]

/-! ### Batch Sets, Subset Pushforward Laws, and Multi-Round Trajectories -/

/-- The finite set of indices $\{B_1, \dots, B_t\} \subseteq [n]$ in a tuple $B$. -/
def batchSet {n t : ℕ} (B : Fin t → Fin n) : Finset (Fin n) := Finset.univ.image B
/-- Definitional unfolding of `batchSet`. -/
theorem batchSet_def {n t : ℕ} (B : Fin t → Fin n) : batchSet B = Finset.univ.image B := by rfl

/-- Membership in `batchSet B` corresponds to being in the range of `B`. -/
@[simp, grind =] theorem mem_batchSet_iff {n t : ℕ} (B : Fin t → Fin n) (i : Fin n) :
    i ∈ batchSet B ↔ ∃ j : Fin t, B j = i := by simp [batchSet_def]

/-- The cardinality of `batchSet B` is at most the batch size $t$. -/
theorem card_batchSet_le {n t : ℕ} (B : Fin t → Fin n) : (batchSet B).card ≤ t := by
  rw [batchSet_def]; exact Finset.card_image_le.trans_eq (by simp)

/-- Adding `batchSet B` to $S$ increases $|S|$ by at most $t$. -/
theorem card_union_batchSet_le {n t : ℕ} (S : Finset (Fin n)) (B : Fin t → Fin n) :
    (S ∪ batchSet B).card ≤ S.card + t :=
  (Finset.card_union_le S (batchSet B)).trans (Nat.add_le_add_left (card_batchSet_le B) S.card)

/-- Subset pushforward probability $P^{(1)}(T \mid S)$ of a $t$-point adaptive batch. -/
noncomputable def adaptiveSubsetProb {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (S T : Finset (Fin n)) : ℝ :=
  ∑ B ∈ Finset.univ.filter (fun B : Fin t → Fin n ↦ batchSet B = T), adaptiveBatchProb p X S B
/-- Definitional unfolding of `adaptiveSubsetProb`. -/
theorem adaptiveSubsetProb_def {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (S T : Finset (Fin n)) :
    adaptiveSubsetProb p X t S T =
      ∑ B ∈ Finset.univ.filter (fun B : Fin t → Fin n ↦ batchSet B = T),
        adaptiveBatchProb p X S B := by rfl

/-- The subset pushforward adaptive sampling probability is non-negative. -/
@[simp] theorem adaptiveSubsetProb_nonneg {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (S T : Finset (Fin n)) :
    0 ≤ adaptiveSubsetProb p X t S T := by
  exact Finset.sum_nonneg fun B _ ↦ adaptiveBatchProb_nonneg p X S B

/-- For $n > 0$, the subset pushforward adaptive probabilities sum to $1$ over all subsets. -/
@[simp, grind =] theorem sum_adaptiveSubsetProb {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (S : Finset (Fin n)) (hn : 0 < n) :
    ∑ T : Finset (Fin n), adaptiveSubsetProb p X t S T = 1 := by
  simp_rw [adaptiveSubsetProb_def, Finset.sum_filter]
  rw [Finset.sum_comm]; simp [sum_adaptiveBatchProb p X S hn]

/-- Subset pushforward probability $\tilde{P}^{(1)}_m(T \mid S)$ of a $t$-point $m$-step MCMC
batch with pivot $\tilde{S}$ and current subset $S$. -/
noncomputable def mcmcSubsetProb {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde S : Finset (Fin n)) (t m : ℕ) (T : Finset (Fin n)) : ℝ :=
  ∑ A ∈ Finset.univ.filter (fun A : Fin t → Fin n ↦ batchSet A = T),
    mcmcBatchProb p X S_tilde S m A
/-- Definitional unfolding of `mcmcSubsetProb`. -/
theorem mcmcSubsetProb_def {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde S : Finset (Fin n)) (t m : ℕ) (T : Finset (Fin n)) :
    mcmcSubsetProb p X S_tilde S t m T =
      ∑ A ∈ Finset.univ.filter (fun A : Fin t → Fin n ↦ batchSet A = T),
        mcmcBatchProb p X S_tilde S m A := by rfl

/-- For $n > 0$, the subset pushforward MCMC probability is non-negative. -/
theorem mcmcSubsetProb_nonneg {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde S : Finset (Fin n)) (t m : ℕ) (T : Finset (Fin n)) (hn : 0 < n) :
    0 ≤ mcmcSubsetProb p X S_tilde S t m T := by
  rw [mcmcSubsetProb_def]
  exact Finset.sum_nonneg fun A _ ↦ mcmcBatchProb_nonneg p X S_tilde S m A hn

/-- For $n > 0$, the subset pushforward MCMC probabilities sum to $1$ over all subsets. -/
@[simp, grind =] theorem sum_mcmcSubsetProb {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde S : Finset (Fin n)) (t m : ℕ) (hn : 0 < n) :
    ∑ T : Finset (Fin n), mcmcSubsetProb p X S_tilde S t m T = 1 := by
  simp_rw [mcmcSubsetProb_def, Finset.sum_filter]
  rw [Finset.sum_comm]; simp [sum_mcmcBatchProb p X S_tilde S m hn]

/-- Iterated union $S_0 \cup B_1 \cup \dots \cup B_l$ of $S_0$ with $l$ batches. -/
def iteratedBatchUnion {n t : ℕ} (S₀ : Finset (Fin n)) {l : ℕ}
    (B : Fin l → Fin t → Fin n) : Finset (Fin n) :=
  match l, B with
  | 0, _ => S₀
  | _ + 1, B => iteratedBatchUnion (S₀ ∪ batchSet (B 0)) (fun r ↦ B r.succ)
/-- Zero batches leave the initial subset $S_0$ unchanged. -/
@[simp, grind =] theorem iteratedBatchUnion_zero {n t : ℕ} (S₀ : Finset (Fin n))
    (B : Fin 0 → Fin t → Fin n) : iteratedBatchUnion S₀ B = S₀ := by rfl
/-- Unfolding of `iteratedBatchUnion` over $l + 1$ batches. -/
@[simp, grind =] theorem iteratedBatchUnion_succ {n t l : ℕ} (S₀ : Finset (Fin n))
    (B : Fin (l + 1) → Fin t → Fin n) :
    iteratedBatchUnion S₀ B =
      iteratedBatchUnion (S₀ ∪ batchSet (B 0)) (fun r ↦ B r.succ) := by rfl

/-- The initial subset $S_0$ is contained in `iteratedBatchUnion S₀ B`. -/
theorem subset_iteratedBatchUnion {n t l : ℕ} (S₀ : Finset (Fin n))
    (B : Fin l → Fin t → Fin n) : S₀ ⊆ iteratedBatchUnion S₀ B := by
  induction l generalizing S₀ with
  | zero => exact Finset.Subset.refl S₀
  | succ l ih =>
    rw [iteratedBatchUnion_succ]
    exact Finset.subset_union_left.trans (ih (S₀ ∪ batchSet (B 0)) (fun r ↦ B r.succ))

/-- Adding $l$ batches of $t$ points increases $|S_0|$ by at most $t l$. -/
theorem card_iteratedBatchUnion_le {n t l : ℕ} (S₀ : Finset (Fin n))
    (B : Fin l → Fin t → Fin n) : (iteratedBatchUnion S₀ B).card ≤ S₀.card + t * l := by
  induction l generalizing S₀ with
  | zero => simp
  | succ l ih =>
    rw [iteratedBatchUnion_succ]
    have h1 := ih (S₀ ∪ batchSet (B 0)) (fun r ↦ B r.succ)
    have h2 := card_union_batchSet_le S₀ (B 0)
    have hmul : t * (l + 1) = t + t * l := by ring
    omega

/-- Probability of an $l$-round adaptive batch trajectory starting from $S_0$. -/
noncomputable def adaptiveTrajectoryProb {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (t : ℕ) {l : ℕ} (S₀ : Finset (Fin n)) (B : Fin l → Fin t → Fin n) : ℝ :=
  match l, B with
  | 0, _ => 1
  | _ + 1, B =>
    adaptiveBatchProb p X S₀ (B 0) *
      adaptiveTrajectoryProb p X t (S₀ ∪ batchSet (B 0)) (fun r ↦ B r.succ)
/-- Zero-round adaptive trajectory probability equals $1$. -/
@[simp, grind =] theorem adaptiveTrajectoryProb_zero {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (S₀ : Finset (Fin n))
    (B : Fin 0 → Fin t → Fin n) : adaptiveTrajectoryProb p X t S₀ B = 1 := by rfl
/-- $(l + 1)$-round adaptive trajectory probability factorization. -/
@[simp, grind =] theorem adaptiveTrajectoryProb_succ {n d l : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (S₀ : Finset (Fin n))
    (B : Fin (l + 1) → Fin t → Fin n) :
    adaptiveTrajectoryProb p X t S₀ B =
      adaptiveBatchProb p X S₀ (B 0) *
        adaptiveTrajectoryProb p X t (S₀ ∪ batchSet (B 0)) (fun r ↦ B r.succ) := by rfl

/-- Adaptive trajectory probabilities are non-negative. -/
@[simp] theorem adaptiveTrajectoryProb_nonneg {n d l : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (S₀ : Finset (Fin n))
    (B : Fin l → Fin t → Fin n) : 0 ≤ adaptiveTrajectoryProb p X t S₀ B := by
  induction l generalizing S₀ with
  | zero => simp
  | succ l ih =>
    rw [adaptiveTrajectoryProb_succ]
    exact mul_nonneg (adaptiveBatchProb_nonneg p X S₀ (B 0)) (ih _ _)

/-- For $n > 0$, $l$-round adaptive trajectory probabilities sum to $1$. -/
@[simp, grind =] theorem sum_adaptiveTrajectoryProb {n d l : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (S₀ : Finset (Fin n)) (hn : 0 < n) :
    ∑ B : Fin l → Fin t → Fin n, adaptiveTrajectoryProb p X t S₀ B = 1 := by
  induction l generalizing S₀ with
  | zero => simp [Finset.univ_unique]
  | succ l ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (l + 1) ↦ Fin t → Fin n)).sum_comp, Fintype.sum_prod_type]
    simp_rw [Fin.consEquiv_apply, adaptiveTrajectoryProb_succ, Fin.cons_zero, Fin.cons_succ,
      ← Finset.mul_sum, ih _, mul_one]
    exact sum_adaptiveBatchProb p X S₀ hn

/-- Probability of an $l$-round $m$-step MCMC batch trajectory with pivot $\tilde{S}$ starting
from $S_0$. -/
noncomputable def mcmcTrajectoryProb {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde : Finset (Fin n)) (t m : ℕ) {l : ℕ} (S₀ : Finset (Fin n))
    (A : Fin l → Fin t → Fin n) : ℝ :=
  match l, A with
  | 0, _ => 1
  | _ + 1, A =>
    mcmcBatchProb p X S_tilde S₀ m (A 0) *
      mcmcTrajectoryProb p X S_tilde t m (S₀ ∪ batchSet (A 0)) (fun r ↦ A r.succ)
/-- Zero-round MCMC trajectory probability equals $1$. -/
@[simp, grind =] theorem mcmcTrajectoryProb_zero {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde : Finset (Fin n)) (t m : ℕ)
    (S₀ : Finset (Fin n)) (A : Fin 0 → Fin t → Fin n) :
    mcmcTrajectoryProb p X S_tilde t m S₀ A = 1 := by rfl
/-- $(l + 1)$-round MCMC trajectory probability factorization. -/
@[simp, grind =] theorem mcmcTrajectoryProb_succ {n d l : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde : Finset (Fin n)) (t m : ℕ)
    (S₀ : Finset (Fin n)) (A : Fin (l + 1) → Fin t → Fin n) :
    mcmcTrajectoryProb p X S_tilde t m S₀ A =
      mcmcBatchProb p X S_tilde S₀ m (A 0) *
        mcmcTrajectoryProb p X S_tilde t m (S₀ ∪ batchSet (A 0)) (fun r ↦ A r.succ) := by rfl

/-- For $n > 0$, MCMC trajectory probabilities are non-negative. -/
theorem mcmcTrajectoryProb_nonneg {n d l : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde : Finset (Fin n)) (t m : ℕ) (S₀ : Finset (Fin n)) (A : Fin l → Fin t → Fin n)
    (hn : 0 < n) : 0 ≤ mcmcTrajectoryProb p X S_tilde t m S₀ A := by
  induction l generalizing S₀ with
  | zero => simp
  | succ l ih =>
    rw [mcmcTrajectoryProb_succ]
    exact mul_nonneg (mcmcBatchProb_nonneg p X S_tilde S₀ m (A 0) hn) (ih _ _)

/-- For $n > 0$, $l$-round MCMC trajectory probabilities sum to $1$. -/
@[simp, grind =] theorem sum_mcmcTrajectoryProb {n d l : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde : Finset (Fin n)) (t m : ℕ)
    (S₀ : Finset (Fin n)) (hn : 0 < n) :
    ∑ A : Fin l → Fin t → Fin n, mcmcTrajectoryProb p X S_tilde t m S₀ A = 1 := by
  induction l generalizing S₀ with
  | zero => simp [Finset.univ_unique]
  | succ l ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (l + 1) ↦ Fin t → Fin n)).sum_comp, Fintype.sum_prod_type]
    simp_rw [Fin.consEquiv_apply, mcmcTrajectoryProb_succ, Fin.cons_zero, Fin.cons_succ,
      ← Finset.mul_sum, ih _, mul_one]
    exact sum_mcmcBatchProb p X S_tilde S₀ m hn

/-! ### Competitive Error Indicator and Multi-Round / Two-Pass Expectations -/

/-- Competitive error indicator $\mathrm{ind}_p(\mathcal{X}, S) = \mathbf{1}(\mathrm{err}_p(
\mathcal{X}, S) \le \varepsilon_1 \mathrm{err}_p(\mathcal{X}, \tilde{S}))$. -/
noncomputable def indP {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde : Finset (Fin n)) (ε₁ : ℝ) (S : Finset (Fin n)) : ℝ :=
  if subsetErrP p X S ≤ ε₁ * subsetErrP p X S_tilde then 1 else 0
/-- Definitional unfolding of `indP`. -/
theorem indP_def {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde : Finset (Fin n)) (ε₁ : ℝ) (S : Finset (Fin n)) :
    indP p X S_tilde ε₁ S =
      if subsetErrP p X S ≤ ε₁ * subsetErrP p X S_tilde then 1 else 0 := by rfl

/-- The indicator $\mathrm{ind}_p(\mathcal{X}, S)$ is non-negative. -/
@[simp] theorem indP_nonneg {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde : Finset (Fin n)) (ε₁ : ℝ) (S : Finset (Fin n)) : 0 ≤ indP p X S_tilde ε₁ S := by
  rw [indP_def]; split_ifs <;> norm_num

/-- The indicator $\mathrm{ind}_p(\mathcal{X}, S)$ is at most $1$. -/
theorem indP_le_one {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde : Finset (Fin n)) (ε₁ : ℝ) (S : Finset (Fin n)) : indP p X S_tilde ε₁ S ≤ 1 := by
  rw [indP_def]; split_ifs <;> norm_num

/-- Characterization of $\mathrm{ind}_p(\mathcal{X}, S) = 1$. -/
@[simp, grind =] theorem indP_eq_one_iff {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde : Finset (Fin n)) (ε₁ : ℝ) (S : Finset (Fin n)) :
    indP p X S_tilde ε₁ S = 1 ↔ subsetErrP p X S ≤ ε₁ * subsetErrP p X S_tilde := by
  rw [indP_def]; split_ifs with h <;> simp [h]

/-- Characterization of $\mathrm{ind}_p(\mathcal{X}, S) = 0$. -/
@[simp, grind =] theorem indP_eq_zero_iff {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde : Finset (Fin n)) (ε₁ : ℝ) (S : Finset (Fin n)) :
    indP p X S_tilde ε₁ S = 0 ↔ ε₁ * subsetErrP p X S_tilde < subsetErrP p X S := by
  rw [indP_def]; split_ifs with h
  · simp [not_lt.mpr h]
  · simp [not_le.mp h]

/-- For $p \ge 0$, `indP` is monotone with respect to subset inclusion. -/
theorem indP_mono {n d : ℕ} {p : ℝ} (hp : 0 ≤ p) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde : Finset (Fin n)) (ε₁ : ℝ) {S₁ S₂ : Finset (Fin n)} (h : S₁ ⊆ S₂) :
    indP p X S_tilde ε₁ S₁ ≤ indP p X S_tilde ε₁ S₂ := by
  rw [indP_def, indP_def]; split_ifs with h₁ h₂ h₂
  exacts [le_rfl, False.elim (h₂ ((subsetErrP_anti hp X h).trans h₁)), zero_le_one, le_rfl]

/-- Single-round adaptive expectation $\mathbb{E}_{B \sim P^{(1)}(\cdot \mid S)}[f(S \cup B)]$. -/
noncomputable def adaptiveOneRoundExpect {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (S : Finset (Fin n)) (f : Finset (Fin n) → ℝ) : ℝ :=
  ∑ B : Fin t → Fin n, adaptiveBatchProb p X S B * f (S ∪ batchSet B)
/-- Definitional unfolding of `adaptiveOneRoundExpect`. -/
theorem adaptiveOneRoundExpect_def {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (S : Finset (Fin n)) (f : Finset (Fin n) → ℝ) :
    adaptiveOneRoundExpect p X t S f =
      ∑ B : Fin t → Fin n, adaptiveBatchProb p X S B * f (S ∪ batchSet B) := by rfl

/-- Single-round $m$-step MCMC expectation $\widetilde{\mathbb{E}}_{A \sim \tilde{P}^{(1)}_m(\cdot
\mid S)}[f(S \cup A)]$ with pivot $\tilde{S}$. -/
noncomputable def mcmcOneRoundExpect {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde : Finset (Fin n)) (t m : ℕ) (S : Finset (Fin n)) (f : Finset (Fin n) → ℝ) : ℝ :=
  ∑ A : Fin t → Fin n, mcmcBatchProb p X S_tilde S m A * f (S ∪ batchSet A)
/-- Definitional unfolding of `mcmcOneRoundExpect`. -/
theorem mcmcOneRoundExpect_def {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde : Finset (Fin n)) (t m : ℕ) (S : Finset (Fin n)) (f : Finset (Fin n) → ℝ) :
    mcmcOneRoundExpect p X S_tilde t m S f =
      ∑ A : Fin t → Fin n, mcmcBatchProb p X S_tilde S m A * f (S ∪ batchSet A) := by rfl

/-- Multi-round expectation $\mathbb{E}_{T_{1:l} \mid S}[f(S \cup T_{1:l})]$ over $l$ adaptive
rounds. -/
noncomputable def adaptiveMultiRoundExpect {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ℕ → Finset (Fin n) → (Finset (Fin n) → ℝ) → ℝ
  | 0, S, f => f S
  | l + 1, S, f =>
    adaptiveOneRoundExpect p X t S (fun S₁ ↦ adaptiveMultiRoundExpect p X t l S₁ f)
/-- Definitional unfolding of `adaptiveMultiRoundExpect`. -/
theorem adaptiveMultiRoundExpect_def {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (t l : ℕ) (S : Finset (Fin n)) (f : Finset (Fin n) → ℝ) :
    adaptiveMultiRoundExpect p X t l S f = match l with
      | 0 => f S
      | l' + 1 =>
        adaptiveOneRoundExpect p X t S (fun S₁ ↦ adaptiveMultiRoundExpect p X t l' S₁ f) := by
  cases l <;> rfl
/-- Zero rounds of adaptive sampling evaluate $f$ at $S$. -/
@[simp, grind =] theorem adaptiveMultiRoundExpect_zero {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (S : Finset (Fin n))
    (f : Finset (Fin n) → ℝ) : adaptiveMultiRoundExpect p X t 0 S f = f S := by rfl
/-- One-round unfolding of $(l + 1)$-round adaptive sampling expectation. -/
@[simp, grind =] theorem adaptiveMultiRoundExpect_succ {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (t l : ℕ) (S : Finset (Fin n))
    (f : Finset (Fin n) → ℝ) :
    adaptiveMultiRoundExpect p X t (l + 1) S f =
      adaptiveOneRoundExpect p X t S (fun S₁ ↦ adaptiveMultiRoundExpect p X t l S₁ f) := by rfl

/-- Trajectory-sum representation of $l$-round adaptive sampling expectation. -/
theorem adaptiveMultiRoundExpect_eq_sum_trajectory {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (t l : ℕ) (S₀ : Finset (Fin n))
    (f : Finset (Fin n) → ℝ) :
    adaptiveMultiRoundExpect p X t l S₀ f =
      ∑ B : Fin l → Fin t → Fin n,
        adaptiveTrajectoryProb p X t S₀ B * f (iteratedBatchUnion S₀ B) := by
  induction l generalizing S₀ with
  | zero => simp
  | succ l ih =>
    rw [adaptiveMultiRoundExpect_succ, adaptiveOneRoundExpect_def,
      ← (Fin.consEquiv (fun _ : Fin (l + 1) ↦ Fin t → Fin n)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun B₀ _ ↦ ?_
    rw [ih (S₀ ∪ batchSet B₀), Finset.mul_sum]
    exact Finset.sum_congr rfl fun B' _ ↦ by simp [Fin.consEquiv_apply, mul_assoc]

/-- Multi-round expectation $\widetilde{\mathbb{E}}_{T_{1:l} \mid S}[f(S \cup T_{1:l})]$ over $l$
rounds of $m$-step MCMC sampling with pivot $\tilde{S}$. -/
noncomputable def mcmcMultiRoundExpect {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde : Finset (Fin n)) (t m : ℕ) : ℕ → Finset (Fin n) → (Finset (Fin n) → ℝ) → ℝ
  | 0, S, f => f S
  | l + 1, S, f =>
    mcmcOneRoundExpect p X S_tilde t m S (fun S₁ ↦ mcmcMultiRoundExpect p X S_tilde t m l S₁ f)
/-- Definitional unfolding of `mcmcMultiRoundExpect`. -/
theorem mcmcMultiRoundExpect_def {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde : Finset (Fin n)) (t m l : ℕ) (S : Finset (Fin n)) (f : Finset (Fin n) → ℝ) :
    mcmcMultiRoundExpect p X S_tilde t m l S f = match l with
      | 0 => f S
      | l' + 1 =>
        mcmcOneRoundExpect p X S_tilde t m S
          (fun S₁ ↦ mcmcMultiRoundExpect p X S_tilde t m l' S₁ f) := by cases l <;> rfl
/-- Zero rounds of MCMC sampling evaluate $f$ at $S$. -/
@[simp, grind =] theorem mcmcMultiRoundExpect_zero {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde : Finset (Fin n)) (t m : ℕ)
    (S : Finset (Fin n)) (f : Finset (Fin n) → ℝ) :
    mcmcMultiRoundExpect p X S_tilde t m 0 S f = f S := by rfl
/-- One-round unfolding of $(l + 1)$-round MCMC sampling expectation. -/
@[simp, grind =] theorem mcmcMultiRoundExpect_succ {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde : Finset (Fin n)) (t m l : ℕ)
    (S : Finset (Fin n)) (f : Finset (Fin n) → ℝ) :
    mcmcMultiRoundExpect p X S_tilde t m (l + 1) S f =
      mcmcOneRoundExpect p X S_tilde t m S
        (fun S₁ ↦ mcmcMultiRoundExpect p X S_tilde t m l S₁ f) := by rfl

/-- Trajectory-sum representation of $l$-round MCMC sampling expectation. -/
theorem mcmcMultiRoundExpect_eq_sum_trajectory {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde : Finset (Fin n)) (t m l : ℕ)
    (S₀ : Finset (Fin n)) (f : Finset (Fin n) → ℝ) :
    mcmcMultiRoundExpect p X S_tilde t m l S₀ f =
      ∑ A : Fin l → Fin t → Fin n,
        mcmcTrajectoryProb p X S_tilde t m S₀ A * f (iteratedBatchUnion S₀ A) := by
  induction l generalizing S₀ with
  | zero => simp
  | succ l ih =>
    rw [mcmcMultiRoundExpect_succ, mcmcOneRoundExpect_def,
      ← (Fin.consEquiv (fun _ : Fin (l + 1) ↦ Fin t → Fin n)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun A₀ _ ↦ ?_
    rw [ih (S₀ ∪ batchSet A₀), Finset.mul_sum]
    exact Finset.sum_congr rfl fun A' _ ↦ by simp [Fin.consEquiv_apply, mul_assoc]

/-- Multi-round adaptive sampling expectation preserves non-negativity. -/
theorem adaptiveMultiRoundExpect_nonneg {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (t l : ℕ) (S : Finset (Fin n)) {f : Finset (Fin n) → ℝ} (hf : ∀ T, 0 ≤ f T) :
    0 ≤ adaptiveMultiRoundExpect p X t l S f := by
  induction l generalizing S with
  | zero => exact hf S
  | succ l ih =>
    rw [adaptiveMultiRoundExpect_succ, adaptiveOneRoundExpect_def]
    exact Finset.sum_nonneg fun B _ ↦
      mul_nonneg (adaptiveBatchProb_nonneg p X S B) (ih (S ∪ batchSet B))

/-- Multi-round adaptive sampling expectation is monotone in $f$. -/
theorem adaptiveMultiRoundExpect_mono {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (t l : ℕ) (S : Finset (Fin n)) {f g : Finset (Fin n) → ℝ} (hfg : ∀ T, f T ≤ g T) :
    adaptiveMultiRoundExpect p X t l S f ≤ adaptiveMultiRoundExpect p X t l S g := by
  induction l generalizing S with
  | zero => exact hfg S
  | succ l ih =>
    rw [adaptiveMultiRoundExpect_succ, adaptiveMultiRoundExpect_succ,
      adaptiveOneRoundExpect_def, adaptiveOneRoundExpect_def]
    exact Finset.sum_le_sum fun B _ ↦
      mul_le_mul_of_nonneg_left (ih (S ∪ batchSet B)) (adaptiveBatchProb_nonneg p X S B)

/-- For $n > 0$ and $p \ge 0$, expected $\ell_p$ subset error over $l$ adaptive rounds is at most
$\mathrm{err}_p(\mathcal{X}, S)$. -/
theorem adaptiveMultiRoundExpect_subsetErrP_le {n d : ℕ} {p : ℝ} (hn : 0 < n) (hp : 0 ≤ p)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (t l : ℕ) (S : Finset (Fin n)) :
    adaptiveMultiRoundExpect p X t l S (subsetErrP p X) ≤ subsetErrP p X S := by
  induction l generalizing S with
  | zero => exact le_rfl
  | succ l ih =>
    rw [adaptiveMultiRoundExpect_succ, adaptiveOneRoundExpect_def]
    refine (Finset.sum_le_sum fun B _ ↦ mul_le_mul_of_nonneg_left
      ((ih (S ∪ batchSet B)).trans (subsetErrP_anti hp X Finset.subset_union_left))
      (adaptiveBatchProb_nonneg p X S B)).trans_eq ?_
    rw [← Finset.sum_mul, sum_adaptiveBatchProb p X S hn, one_mul]

/-- For $n > 0$, multi-round MCMC sampling expectation preserves non-negativity. -/
theorem mcmcMultiRoundExpect_nonneg {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde : Finset (Fin n)) (t m l : ℕ) (S : Finset (Fin n)) {f : Finset (Fin n) → ℝ}
    (hn : 0 < n) (hf : ∀ T, 0 ≤ f T) : 0 ≤ mcmcMultiRoundExpect p X S_tilde t m l S f := by
  induction l generalizing S with
  | zero => exact hf S
  | succ l ih =>
    rw [mcmcMultiRoundExpect_succ, mcmcOneRoundExpect_def]
    exact Finset.sum_nonneg fun A _ ↦
      mul_nonneg (mcmcBatchProb_nonneg p X S_tilde S m A hn) (ih (S ∪ batchSet A))

/-- For $n > 0$, multi-round MCMC sampling expectation is monotone in $f$. -/
theorem mcmcMultiRoundExpect_mono {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S_tilde : Finset (Fin n)) (t m l : ℕ) (S : Finset (Fin n)) {f g : Finset (Fin n) → ℝ}
    (hn : 0 < n) (hfg : ∀ T, f T ≤ g T) :
    mcmcMultiRoundExpect p X S_tilde t m l S f ≤ mcmcMultiRoundExpect p X S_tilde t m l S g := by
  induction l generalizing S with
  | zero => exact hfg S
  | succ l ih =>
    rw [mcmcMultiRoundExpect_succ, mcmcMultiRoundExpect_succ,
      mcmcOneRoundExpect_def, mcmcOneRoundExpect_def]
    exact Finset.sum_le_sum fun A _ ↦
      mul_le_mul_of_nonneg_left (ih (S ∪ batchSet A)) (mcmcBatchProb_nonneg p X S_tilde S m A hn)

/-- For $n > 0$ and $p \ge 0$, expected $\ell_p$ subset error over $l$ MCMC rounds is at most
$\mathrm{err}_p(\mathcal{X}, S)$. -/
theorem mcmcMultiRoundExpect_subsetErrP_le {n d : ℕ} {p : ℝ} (hn : 0 < n) (hp : 0 ≤ p)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde : Finset (Fin n)) (t m l : ℕ)
    (S : Finset (Fin n)) :
    mcmcMultiRoundExpect p X S_tilde t m l S (subsetErrP p X) ≤ subsetErrP p X S := by
  induction l generalizing S with
  | zero => exact le_rfl
  | succ l ih =>
    rw [mcmcMultiRoundExpect_succ, mcmcOneRoundExpect_def]
    refine (Finset.sum_le_sum fun A _ ↦ mul_le_mul_of_nonneg_left
      ((ih (S ∪ batchSet A)).trans (subsetErrP_anti hp X Finset.subset_union_left))
      (mcmcBatchProb_nonneg p X S_tilde S m A hn)).trans_eq ?_
    rw [← Finset.sum_mul, sum_mcmcBatchProb p X S_tilde S m hn, one_mul]

/-- For $n > 0$, the $l$-round MCMC expectation of `indP` is at most $1$. -/
theorem mcmcMultiRoundExpect_indP_le_one {n d : ℕ} (p : ℝ) (hn : 0 < n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde : Finset (Fin n)) (ε₁ : ℝ)
    (t m l : ℕ) (S : Finset (Fin n)) :
    mcmcMultiRoundExpect p X S_tilde t m l S (indP p X S_tilde ε₁) ≤ 1 := by
  induction l generalizing S with
  | zero => exact indP_le_one p X S_tilde ε₁ S
  | succ l ih =>
    rw [mcmcMultiRoundExpect_succ, mcmcOneRoundExpect_def]
    exact (Finset.sum_le_sum fun A _ ↦ mul_le_mul_of_nonneg_left (ih (S ∪ batchSet A))
      (mcmcBatchProb_nonneg p X S_tilde S m A hn)).trans_eq
      (by simp [sum_mcmcBatchProb p X S_tilde S m hn])

/-- If $\mathrm{err}_p(\mathcal{X}, S) \le \varepsilon_1 \mathrm{err}_p(\mathcal{X}, \tilde{S})$,
then for $n > 0$ and $p \ge 0$, the $l$-round MCMC expectation of `indP` equals $1$. -/
theorem mcmcMultiRoundExpect_indP_eq_one_of_le {n d : ℕ} {p : ℝ} (hn : 0 < n) (hp : 0 ≤ p)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde : Finset (Fin n)) (ε₁ : ℝ)
    (t m l : ℕ) {S : Finset (Fin n)} (hS : subsetErrP p X S ≤ ε₁ * subsetErrP p X S_tilde) :
    mcmcMultiRoundExpect p X S_tilde t m l S (indP p X S_tilde ε₁) = 1 := by
  induction l generalizing S with
  | zero => rw [mcmcMultiRoundExpect_zero, (indP_eq_one_iff p X S_tilde ε₁ S).mpr hS]
  | succ l ih =>
    rw [mcmcMultiRoundExpect_succ, mcmcOneRoundExpect_def]
    refine (Finset.sum_congr rfl fun A _ ↦ ?_).trans (sum_mcmcBatchProb p X S_tilde S m hn)
    rw [ih ((subsetErrP_anti hp X Finset.subset_union_left).trans hS), mul_one]

/-- Two-pass expectation $\mathbb{E}_{S_0 \sim \mu}[\widetilde{\mathbb{E}}_{T_{1:l} \mid S_0}[
f(S_0 \cup T_{1:l})]]$ with initial pivot $S_0 \sim \mu$ and $l$ rounds of $m$-step MCMC. -/
noncomputable def twoPassMcmcExpect {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (μ : Finset (Fin n) → ℝ) (t m l : ℕ) (f : Finset (Fin n) → ℝ) : ℝ :=
  ∑ S₀ : Finset (Fin n), μ S₀ * mcmcMultiRoundExpect p X S₀ t m l S₀ f
/-- Definitional unfolding of `twoPassMcmcExpect`. -/
theorem twoPassMcmcExpect_def {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (μ : Finset (Fin n) → ℝ) (t m l : ℕ) (f : Finset (Fin n) → ℝ) :
    twoPassMcmcExpect p X μ t m l f =
      ∑ S₀ : Finset (Fin n), μ S₀ * mcmcMultiRoundExpect p X S₀ t m l S₀ f := by rfl

/-- Support reduction of `twoPassMcmcExpect` when $\mu$ vanishes outside `powersetCard k`. -/
theorem twoPassMcmcExpect_eq_sum_powersetCard {n d k : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {μ : Finset (Fin n) → ℝ}
    (hμ : ∀ S, S ∉ Finset.univ.powersetCard k → μ S = 0) (t m l : ℕ)
    (f : Finset (Fin n) → ℝ) :
    twoPassMcmcExpect p X μ t m l f =
      ∑ S₀ ∈ Finset.univ.powersetCard k, μ S₀ * mcmcMultiRoundExpect p X S₀ t m l S₀ f := by
  rw [twoPassMcmcExpect_def, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.powersetCard k))]
  intro S _ hS; rw [hμ S hS, zero_mul]

/-- Monotonicity of the two-pass MCMC expectation in the objective $f$. -/
theorem twoPassMcmcExpect_mono {n d : ℕ} (p : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    {μ : Finset (Fin n) → ℝ} (t m l : ℕ) {f g : Finset (Fin n) → ℝ}
    (hn : 0 < n) (hμ : ∀ S, 0 ≤ μ S) (hfg : ∀ T, f T ≤ g T) :
    twoPassMcmcExpect p X μ t m l f ≤ twoPassMcmcExpect p X μ t m l g := by
  rw [twoPassMcmcExpect_def, twoPassMcmcExpect_def]
  exact Finset.sum_le_sum fun S₀ _ ↦
    mul_le_mul_of_nonneg_left (mcmcMultiRoundExpect_mono p X S₀ t m l S₀ hn hfg) (hμ S₀)

/-! ### Finite Total Variation Helpers on `ProbabilityTheory.tvDistVec` -/

/-- Data-processing inequality for `ProbabilityTheory.tvDistVec` under pushforward along $g$. -/
theorem tvDistVec_pushforward_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α → β) (P Q : α → ℝ) :
    tvDistVec (fun y ↦ ∑ x ∈ Finset.univ.filter (g · = y), P x)
      (fun y ↦ ∑ x ∈ Finset.univ.filter (g · = y), Q x) ≤ tvDistVec P Q := by
  rw [tvDistVec_apply, tvDistVec_apply]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc
    ∑ y : β, |(∑ x ∈ Finset.univ.filter (g · = y), P x) -
        ∑ x ∈ Finset.univ.filter (g · = y), Q x|
      ≤ ∑ y : β, ∑ x ∈ Finset.univ.filter (g · = y), |P x - Q x| := by
        simp_rw [← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun y _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : α, ∑ y : β, if g x = y then |P x - Q x| else 0 := by
        simp_rw [Finset.sum_filter]; exact Finset.sum_comm
    _ = ∑ x : α, |P x - Q x| := by simp

/-- Scheffé's identity: $\sum_{x : Q(x) < P(x)} (P(x) - Q(x)) = \|P - Q\|_{\mathrm{TV}}$ for
normalized distributions $P, Q$. -/
theorem sum_pos_sub_eq_tvDistVec {α : Type*} [Fintype α] {P Q : α → ℝ}
    (hP : ∑ x : α, P x = 1) (hQ : ∑ x : α, Q x = 1) :
    ∑ x ∈ Finset.univ.filter (fun x ↦ Q x < P x), (P x - Q x) = tvDistVec P Q := by
  rw [tvDistVec_apply, Finset.sum_filter]
  have hpt : ∀ x : α,
      (if Q x < P x then P x - Q x else 0) = (1 / 2) * (|P x - Q x| + (P x - Q x)) := fun x ↦ by
    split_ifs with h
    · rw [abs_of_pos (sub_pos.mpr h)]; ring
    · rw [abs_of_nonpos (sub_nonpos.mpr (not_lt.mp h))]; ring
  simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, hP, hQ,
    sub_self, add_zero]

/-- Expectation-difference bound $\sum_{x \in s} P(x) f(x) - \sum_{x \in s} Q(x) f(x) \le
\|P - Q\|_{\mathrm{TV}} \cdot M$ for $0 \le f \le M$. -/
theorem sum_mul_sub_le_tvDistVec_mul {α : Type*} [Fintype α] {P Q f : α → ℝ} {M : ℝ}
    (hP : ∑ x : α, P x = 1) (hQ : ∑ x : α, Q x = 1)
    (hf0 : ∀ x, 0 ≤ f x) (hfM : ∀ x, f x ≤ M) (s : Finset α) :
    ∑ x ∈ s, P x * f x - ∑ x ∈ s, Q x * f x ≤ tvDistVec P Q * M := by
  have hM : 0 ≤ M := by
    have hne : (Finset.univ : Finset α).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hP; norm_num at hP
    rcases hne with ⟨x₀, _⟩; exact (hf0 x₀).trans (hfM x₀)
  rw [← Finset.sum_sub_distrib, ← sum_pos_sub_eq_tvDistVec hP hQ, Finset.sum_filter,
    Finset.sum_mul]
  calc
    ∑ x ∈ s, (P x * f x - Q x * f x)
      = ∑ x ∈ s, (P x - Q x) * f x := Finset.sum_congr rfl fun x _ ↦ by ring
    _ ≤ ∑ x ∈ s, (if Q x < P x then P x - Q x else 0) * M :=
        Finset.sum_le_sum fun x _ ↦ by
          split_ifs with h
          · exact mul_le_mul_of_nonneg_left (hfM x) (sub_nonneg.mpr h.le)
          · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp h)) (hf0 x)).trans
              (by simp)
    _ ≤ ∑ x : α, (if Q x < P x then P x - Q x else 0) * M :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun x _ _ ↦ by
          split_ifs with h
          · exact mul_nonneg (sub_nonneg.mpr h.le) hM
          · simp

end Papers.arxiv_2103_11107
