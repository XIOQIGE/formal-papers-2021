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

public import Papers.arxiv_2103_11107.MarkovChain

/-!
# Metropolis-Hastings Doeblin Mixing and Multi-Round MCMC Expectation Bounds

This module formalizes the Markov chain mixing analysis, pointwise Doeblin mixture domination,
single-round batch total variation dichotomy, and multi-round MCMC-versus-adaptive expectation
bounds from *On Subspace Approximation and Subset Selection in Fewer Passes by MCMC Sampling* by
Amit Deshpande and Rameshwar Pratap (`arXiv:2103.11107v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_11107.mcmcTransition_isReversibleMeasure`,
  `Papers.arxiv_2103_11107.mcmcTransition_isStationaryMeasure`,
  `Papers.arxiv_2103_11107.mcmcTransition_doeblin_minorization`: detailed balance, stationarity,
  and uniform Doeblin minorization for the independent Metropolis-Hastings kernel.
* `Papers.arxiv_2103_11107.tvDistVec_vecMul_le_of_doeblin`,
  `Papers.arxiv_2103_11107.tvDistVec_mcmcPointProb_le_pow`,
  `Papers.arxiv_2103_11107.tvDistVec_mcmcPointProb_le_exp`,
  `Papers.arxiv_2103_11107.adaptivePointProb_le_two_div_mul_proposalProb`,
  `Papers.arxiv_2103_11107.tvDistVec_mcmcPointProb_le_exp_div_subsetErrP`: Doeblin total
  variation contraction and adaptive-to-proposal ratio bounds.
* `Papers.arxiv_2103_11107.mcmcPointProb_doeblin_domination_pow`,
  `Papers.arxiv_2103_11107.mcmcPointProb_doeblin_domination_exp`,
  `Papers.arxiv_2103_11107.mcmcPointProb_doeblin_domination_div_subsetErrP`: pointwise lower
  domination of the $m$-step MCMC point distribution by `adaptivePointProb`.
* `Papers.arxiv_2103_11107.tvDistVec_pi_prod_le`,
  `Papers.arxiv_2103_11107.tvDistVec_adaptiveBatchProb_mcmcBatchProb_le`,
  `Papers.arxiv_2103_11107.mcmcOneRoundExpect_sub_adaptiveOneRoundExpect_le_of_union`,
  `Papers.arxiv_2103_11107.mcmcOneRoundExpect_sub_adaptiveOneRoundExpect_le`,
  `Papers.arxiv_2103_11107.lem_tv_dist`, `Papers.arxiv_2103_11107.lem_tv_dist_subset`:
  i.i.d. batch total variation subadditivity and single-round batch/subset dichotomy.
* `Papers.arxiv_2103_11107.lemma_induction_strong_of_le_subsetErrP`,
  `Papers.arxiv_2103_11107.lemma_induction_strong`,
  `Papers.arxiv_2103_11107.lemma_induction_of_tv_bound_of_le_subsetErrP`,
  `Papers.arxiv_2103_11107.lemma_induction_of_tv_bound`,
  `Papers.arxiv_2103_11107.mcmcMultiRoundExpect_le_adaptiveMultiRoundExpect_add_div_exp_mul`,
  `Papers.arxiv_2103_11107.lemma_induction_of_le_subsetErrP`,
  `Papers.arxiv_2103_11107.lemma_induction`: multi-round MCMC-versus-adaptive error bounds.

## Source correspondence

* Section 3.1 (`l_p_subspace.tex`, lines 169–188, Lemma 1 `lem:tv-dist`): `lem_tv_dist`,
  `lem_tv_dist_subset`, and supporting Doeblin contraction and product TV subadditivity bounds.
* Section 3.1 (`l_p_subspace.tex`, lines 208–262, Lemma 2 `lemma:induction`):
  `lemma_induction_strong`, `lemma_induction_of_tv_bound`, `lemma_induction` (proving both the
  inductive walk-length bound $m \ge 1 + \frac{2}{\varepsilon_1} \log \frac{1}{\varepsilon_2}$
  and the printed bound $m \ge 1 + \frac{2}{\varepsilon_2} \log \frac{1}{\varepsilon_1}$).
-/

public section

namespace Papers.arxiv_2103_11107

open scoped BigOperators Matrix
open ProbabilityTheory

/-! ### Independent Metropolis-Hastings Stationarity and Doeblin Contraction -/

private theorem mul_mcmcAcceptProb_eq_min {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde S : Finset (Fin n)) (x y : Fin n) :
    adaptivePointProb p X S x * proposalProb p X S_tilde y * mcmcAcceptProb p X S_tilde S x y =
      min (adaptivePointProb p X S x * proposalProb p X S_tilde y)
        (adaptivePointProb p X S y * proposalProb p X S_tilde x) := by
  have ha := mul_nonneg (adaptivePointProb_nonneg p X S x) (proposalProb_nonneg p X S_tilde y)
  have hb := mul_nonneg (adaptivePointProb_nonneg p X S y) (proposalProb_nonneg p X S_tilde x)
  rw [mcmcAcceptProb_def]; split_ifs with h0
  · rw [h0, mul_one, min_eq_left hb]
  · rw [mul_min_of_nonneg _ _ ha, mul_one, mul_div_cancel₀ _ h0]

/-- Detailed balance (`ProbabilityTheory.IsReversibleMeasure`) for the Metropolis-Hastings
transition matrix `mcmcTransition` with respect to `adaptivePointProb`. -/
theorem mcmcTransition_isReversibleMeasure {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde S : Finset (Fin n)) :
    IsReversibleMeasure (mcmcTransition p X S_tilde S) (adaptivePointProb p X S) := by
  rw [isReversibleMeasure_iff]
  intro x y
  by_cases hxy : y = x
  · subst hxy; rfl
  · simp only [mcmcTransition_def, hxy, Ne.symm hxy, ↓reduceIte, ← mul_assoc]
    rw [mul_mcmcAcceptProb_eq_min, mul_mcmcAcceptProb_eq_min, min_comm]

/-- For $n > 0$, `adaptivePointProb` is stationary under `mcmcTransition`
(`ProbabilityTheory.IsStationaryMeasure`). -/
theorem mcmcTransition_isStationaryMeasure {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde S : Finset (Fin n)) (hn : 0 < n) :
    IsStationaryMeasure (mcmcTransition p X S_tilde S) (adaptivePointProb p X S) :=
  (mcmcTransition_isReversibleMeasure p X S_tilde S).isStationaryMeasure
    (isStochasticMatrix_mcmcTransition p X S_tilde S hn)

private theorem proposalProb_mul_mcmcAcceptProb_le_mcmcTransition {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde S : Finset (Fin n)) (x y : Fin n)
    (hn : 0 < n) : proposalProb p X S_tilde y * mcmcAcceptProb p X S_tilde S x y ≤
      mcmcTransition p X S_tilde S x y := by
  rw [mcmcTransition_def]; split_ifs with hxy
  · subst hxy; rw [mcmcAcceptProb_self, mul_one, le_sub_iff_add_le]
    refine (add_le_add_right (Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
      (mcmcAcceptProb_le_one p X S_tilde S y z) (proposalProb_nonneg p X S_tilde z)) _).trans_eq ?_
    simp_rw [mul_one]
    exact (Finset.add_sum_erase Finset.univ (proposalProb p X S_tilde)
      (Finset.mem_univ y)).trans (sum_proposalProb p X S_tilde hn)
  · exact le_rfl

/-- Uniform Doeblin minorization for `mcmcTransition`: if $p_S(x) \le \gamma q(x)$ for all
$x \in [n]$ with $\gamma \ge 1$ and $n > 0$, then $K(x, y) \ge \gamma^{-1} p_S(y)$. -/
theorem mcmcTransition_doeblin_minorization {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde S : Finset (Fin n)) {γ : ℝ}
    (hn : 0 < n) (hγ : 1 ≤ γ)
    (hdom : ∀ x : Fin n, adaptivePointProb p X S x ≤ γ * proposalProb p X S_tilde x)
    (x y : Fin n) :
    (1 / γ) * adaptivePointProb p X S y ≤ mcmcTransition p X S_tilde S x y := by
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
  have hy_bound : (1 / γ) * adaptivePointProb p X S y ≤ proposalProb p X S_tilde y := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀' hγ_pos]; exact hdom y
  refine le_trans ?_ (proposalProb_mul_mcmcAcceptProb_le_mcmcTransition p X S_tilde S x y hn)
  rw [mcmcAcceptProb_def]; split_ifs with h0
  · simpa using hy_bound
  · rw [mul_min_of_nonneg _ _ (proposalProb_nonneg p X S_tilde y), mul_one]
    refine le_min hy_bound ?_
    have hqy_ne : proposalProb p X S_tilde y ≠ 0 := (proposalProb_pos p X S_tilde y hn).ne'
    have hpx_pos : 0 < adaptivePointProb p X S x :=
      lt_of_le_of_ne (adaptivePointProb_nonneg p X S x) fun hpx0 ↦ h0 (by rw [← hpx0, zero_mul])
    have hsimp :
        proposalProb p X S_tilde y * ((adaptivePointProb p X S y * proposalProb p X S_tilde x) /
          (adaptivePointProb p X S x * proposalProb p X S_tilde y)) =
          adaptivePointProb p X S y * (proposalProb p X S_tilde x / adaptivePointProb p X S x) := by
      field_simp
    rw [hsimp, mul_comm (1 / γ)]
    refine mul_le_mul_of_nonneg_left ?_ (adaptivePointProb_nonneg p X S y)
    rw [div_le_div_iff₀ hγ_pos hpx_pos, one_mul, mul_comm]; exact hdom x

private theorem tvDistVec_le_one_sub_of_le {α : Type*} [Fintype α] {P Q : α → ℝ} {c : ℝ}
    (hP : ∑ x : α, P x = 1) (hQ : ∑ x : α, Q x = 1) (hQ_nonneg : ∀ x : α, 0 ≤ Q x)
    (hc : c ≤ 1) (hdom : ∀ x : α, c * Q x ≤ P x) : tvDistVec P Q ≤ 1 - c := by
  rw [tvDistVec_comm, ← sum_pos_sub_eq_tvDistVec hQ hP]
  refine (Finset.sum_le_sum (g := fun x ↦ (1 - c) * Q x) fun x _ ↦ by linarith [hdom x]).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦
    mul_nonneg (sub_nonneg.mpr hc) (hQ_nonneg x)).trans_eq ?_
  rw [← Finset.mul_sum, hQ, mul_one]

/-- One-step Doeblin total variation contraction: if a row-stochastic matrix $K$ leaves $\pi$
stationary and satisfies $K(x, y) \ge c \pi(y)$ for all $x, y$, then for every $\mu$ with
$\sum_x \mu(x) = 1$, $\|\mu K - \pi\|_{\mathrm{TV}} \le (1 - c) \|\mu - \pi\|_{\mathrm{TV}}$. -/
theorem tvDistVec_vecMul_le_of_doeblin {n : ℕ} {μ π : Fin n → ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hμ : ∑ x : Fin n, μ x = 1)
    (hπ : ∑ x : Fin n, π x = 1) (hK : ∀ x : Fin n, ∑ y : Fin n, K x y = 1)
    (hstat : IsStationaryMeasure K π) (hdoeblin : ∀ x y : Fin n, c * π y ≤ K x y) :
    tvDistVec (μ ᵥ* K) π ≤ (1 - c) * tvDistVec μ π := by
  have hdiff : ∀ y : Fin n,
      (μ ᵥ* K) y - π y = ∑ x : Fin n, (μ x - π x) * (K x y - c * π y) := fun y ↦ by
    have hstat_y : ∑ x : Fin n, π x * K x y = π y := by
      simpa [Matrix.vecMul_apply_eq_sum] using congrFun hstat y
    have hzero : ∑ x : Fin n, (μ x - π x) * (c * π y) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hμ, hπ, sub_self, zero_mul]
    calc
      (μ ᵥ* K) y - π y
        = ∑ x : Fin n, μ x * K x y - ∑ x : Fin n, π x * K x y := by
          rw [Matrix.vecMul_apply_eq_sum, hstat_y]
      _ = ∑ x : Fin n, (μ x - π x) * K x y - ∑ x : Fin n, (μ x - π x) * (c * π y) := by
          rw [hzero, sub_zero, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
      _ = ∑ x : Fin n, (μ x - π x) * (K x y - c * π y) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hrow : ∀ x : Fin n, ∑ y : Fin n, (K x y - c * π y) = 1 - c := fun x ↦ by
    rw [Finset.sum_sub_distrib, hK x, ← Finset.mul_sum, hπ, mul_one]
  rw [tvDistVec_apply, tvDistVec_apply]
  calc
    (1 / 2) * ∑ y : Fin n, |(μ ᵥ* K) y - π y|
      ≤ (1 / 2) * ∑ y : Fin n, ∑ x : Fin n, |μ x - π x| * (K x y - c * π y) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ ?_) (by norm_num)
        rw [hdiff y]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hdoeblin x y))]
    _ = (1 / 2) * ∑ x : Fin n, |μ x - π x| * ∑ y : Fin n, (K x y - c * π y) := by
        rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
    _ = (1 - c) * ((1 / 2) * ∑ x : Fin n, |μ x - π x|) := by simp_rw [hrow, ← Finset.sum_mul]; ring

/-- After $m \ge 1$ steps of the independent Metropolis-Hastings walk, the total variation
distance between `mcmcPointProb` and `adaptivePointProb` is at most $(1 - 1 / \gamma)^{m - 1}$
whenever $p_S(x) \le \gamma q(x)$ for all $x \in [n]$. -/
theorem tvDistVec_mcmcPointProb_le_pow {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde S : Finset (Fin n)) {m : ℕ} {γ : ℝ}
    (hn : 0 < n) (hγ : 1 ≤ γ) (hm : 1 ≤ m)
    (hdom : ∀ x : Fin n, adaptivePointProb p X S x ≤ γ * proposalProb p X S_tilde x) :
    tvDistVec (mcmcPointProb p X S_tilde S m) (adaptivePointProb p X S) ≤
      (1 - 1 / γ) ^ (m - 1) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
  have h1c : 0 ≤ 1 - 1 / γ := sub_nonneg.mpr (div_le_one_of_le₀ hγ hγ_pos.le)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
  simp only [Nat.add_sub_cancel]
  induction k with
  | zero =>
    simp only [Nat.zero_add, mcmcPointProb_one, pow_zero]
    have h0 : tvDistVec (proposalProb p X S_tilde) (adaptivePointProb p X S) ≤ 1 - 1 / γ := by
      refine tvDistVec_le_one_sub_of_le (sum_proposalProb p X S_tilde hn)
        (sum_adaptivePointProb p X S hn) (adaptivePointProb_nonneg p X S)
        (div_le_one_of_le₀ hγ hγ_pos.le) fun x ↦ ?_
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀' hγ_pos]; exact hdom x
    linarith [show (0 : ℝ) ≤ 1 / γ by positivity]
  | succ k ih =>
    rw [show k + 1 + 1 = k + 2 from rfl, mcmcPointProb_succ_succ, pow_succ']
    exact (tvDistVec_vecMul_le_of_doeblin (sum_mcmcPointProb p X S_tilde S (k + 1) hn)
      (sum_adaptivePointProb p X S hn) (sum_mcmcTransition p X S_tilde S)
      (mcmcTransition_isStationaryMeasure p X S_tilde S hn)
      (mcmcTransition_doeblin_minorization p X S_tilde S hn hγ hdom)).trans
      (mul_le_mul_of_nonneg_left ih h1c)

private theorem one_sub_one_div_pow_sub_one_le_exp {m : ℕ} {γ : ℝ} (hγ : 1 ≤ γ) (hm : 1 ≤ m) :
    (1 - 1 / γ) ^ (m - 1) ≤ Real.exp (-((m - 1 : ℝ) / γ)) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
  have h1c : 0 ≤ 1 - 1 / γ := sub_nonneg.mpr (div_le_one_of_le₀ hγ hγ_pos.le)
  have hexp1 : 1 - 1 / γ ≤ Real.exp (-(1 / γ)) := by linarith [Real.add_one_le_exp (-(1 / γ))]
  refine (pow_le_pow_left₀ h1c hexp1 (m - 1)).trans_eq ?_
  rw [← Real.exp_nat_mul]; congr 1; rw [Nat.cast_sub hm, Nat.cast_one]; ring

/-- Exponential form of the $m$-step independent Metropolis-Hastings total variation bound:
$\|\tilde{P}^{(1)}_m(\cdot \mid S) - p_S\|_{\mathrm{TV}} \le e^{-(m - 1) / \gamma}$. -/
theorem tvDistVec_mcmcPointProb_le_exp {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde S : Finset (Fin n)) {m : ℕ} {γ : ℝ}
    (hn : 0 < n) (hγ : 1 ≤ γ) (hm : 1 ≤ m)
    (hdom : ∀ x : Fin n, adaptivePointProb p X S x ≤ γ * proposalProb p X S_tilde x) :
    tvDistVec (mcmcPointProb p X S_tilde S m) (adaptivePointProb p X S) ≤
      Real.exp (-((m - 1 : ℝ) / γ)) :=
  (tvDistVec_mcmcPointProb_le_pow p X S_tilde S hn hγ hm hdom).trans
    (one_sub_one_div_pow_sub_one_le_exp hγ hm)

/-! ### Proposal-to-Adaptive Ratio Bound -/

/-- For $n > 0$, $p \ge 0$, $\tilde{S} \subseteq S$, and $0 < r \le 2$ satisfying
$r \cdot \mathrm{err}_p(\mathcal{X}, \tilde{S}) \le \mathrm{err}_p(\mathcal{X}, S)$, the target
adaptive probability satisfies $p_S(x) \le \frac{2}{r} q(x)$ for every $x \in [n]$. -/
theorem adaptivePointProb_le_two_div_mul_proposalProb {n d : ℕ} {p r : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {S_tilde S : Finset (Fin n)}
    (hn : 0 < n) (hp : 0 ≤ p) (hS : S_tilde ⊆ S) (hr : 0 < r) (hr2 : r ≤ 2)
    (herr : r * subsetErrP p X S_tilde ≤ subsetErrP p X S) (x : Fin n) :
    adaptivePointProb p X S x ≤ (2 / r) * proposalProb p X S_tilde x := by
  by_cases h0 : subsetErrP p X S = 0
  · have h_tilde0 : subsetErrP p X S_tilde = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right (herr.trans_eq h0) hr)
        (subsetErrP_nonneg p X S_tilde)
    have hq : proposalProb p X S_tilde x = 1 / (n : ℝ) := by
      rw [proposalProb_def, adaptivePointProb_def]; simp only [h_tilde0, hn.ne', ↓reduceIte]; ring
    have hp_eq : adaptivePointProb p X S x = 1 / (n : ℝ) := by
      rw [adaptivePointProb_def]; simp [h0, hn.ne']
    rw [hp_eq, hq]; exact le_mul_of_one_le_left (by positivity) ((one_le_div hr).mpr hr2)
  · have herr_pos : 0 < subsetErrP p X S :=
      lt_of_le_of_ne (subsetErrP_nonneg p X S) (Ne.symm h0)
    have herr_tilde_pos : 0 < subsetErrP p X S_tilde := herr_pos.trans_le (subsetErrP_anti hp X hS)
    have hdist : pointSubspaceDist (X x) (subsetSpan X S) ^ p ≤
        pointSubspaceDist (X x) (subsetSpan X S_tilde) ^ p :=
      Real.rpow_le_rpow (pointSubspaceDist_nonneg (X x) _)
        (pointSubspaceDist_anti (X x) (subsetSpan_mono X hS)) hp
    rw [adaptivePointProb_of_pos p X S x herr_pos]
    calc
      pointSubspaceDist (X x) (subsetSpan X S) ^ p / subsetErrP p X S
        ≤ pointSubspaceDist (X x) (subsetSpan X S_tilde) ^ p / (r * subsetErrP p X S_tilde) :=
          div_le_div₀ (Real.rpow_nonneg (pointSubspaceDist_nonneg (X x) _) p) hdist
            (mul_pos hr herr_tilde_pos) herr
      _ = (2 / r) * ((1 / 2) * adaptivePointProb p X S_tilde x) := by
          rw [adaptivePointProb_of_pos p X S_tilde x herr_tilde_pos]; ring
      _ ≤ (2 / r) * proposalProb p X S_tilde x :=
          mul_le_mul_of_nonneg_left (half_adaptivePointProb_le_proposalProb p X S_tilde x)
            (by positivity)

private theorem tvDistVec_mcmcPointProb_le_exp_of_ratio_le {n d : ℕ} {p r : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {S_tilde S : Finset (Fin n)} {m : ℕ}
    (hn : 0 < n) (hp : 0 ≤ p) (hS : S_tilde ⊆ S) (hm : 1 ≤ m) (hr : 0 < r) (hr2 : r ≤ 2)
    (herr : r * subsetErrP p X S_tilde ≤ subsetErrP p X S) :
    tvDistVec (mcmcPointProb p X S_tilde S m) (adaptivePointProb p X S) ≤
      Real.exp (-((m - 1 : ℝ) * r / 2)) := by
  refine (tvDistVec_mcmcPointProb_le_exp p X S_tilde S hn ((one_le_div hr).mpr hr2) hm
    (adaptivePointProb_le_two_div_mul_proposalProb X hn hp hS hr hr2 herr)).trans_eq ?_
  rw [div_div_eq_mul_div]

/-- When $\tilde{S} \subseteq S$, $m \ge 1$, and $\mathrm{err}_p(\mathcal{X}, S) > 0$, the error
ratio $r = \mathrm{err}_p(\mathcal{X}, S) / \mathrm{err}_p(\mathcal{X}, \tilde{S})$ satisfies
$\|\tilde{P}^{(1)}_m(\cdot \mid S) - p_S\|_{\mathrm{TV}} \le e^{-(m - 1) r / 2}$. -/
theorem tvDistVec_mcmcPointProb_le_exp_div_subsetErrP {n d : ℕ} {p : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {S_tilde S : Finset (Fin n)} {m : ℕ}
    (hn : 0 < n) (hp : 0 ≤ p) (hS : S_tilde ⊆ S) (hm : 1 ≤ m) (herr_pos : 0 < subsetErrP p X S) :
    tvDistVec (mcmcPointProb p X S_tilde S m) (adaptivePointProb p X S) ≤
      Real.exp (-((m - 1 : ℝ) * (subsetErrP p X S / subsetErrP p X S_tilde) / 2)) := by
  have h_anti : subsetErrP p X S ≤ subsetErrP p X S_tilde := subsetErrP_anti hp X hS
  have herr_tilde_pos : 0 < subsetErrP p X S_tilde := herr_pos.trans_le h_anti
  exact tvDistVec_mcmcPointProb_le_exp_of_ratio_le X hn hp hS hm (div_pos herr_pos herr_tilde_pos)
    (((div_le_one herr_tilde_pos).mpr h_anti).trans (by norm_num))
    (div_mul_cancel₀ _ herr_tilde_pos.ne').le

/-! ### Pointwise Doeblin Mixture Domination -/

/-- Pointwise Doeblin mixture lower bound: for $n > 0$, $\gamma \ge 1$, $m \ge 1$, and
$p_S(x) \le \gamma q(x)$ for all $x \in [n]$, the $m$-step MCMC point distribution dominates
$(1 - (1 - 1 / \gamma)^m) p_S(y)$ at every state $y \in [n]$. -/
theorem mcmcPointProb_doeblin_domination_pow {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde S : Finset (Fin n)) {m : ℕ} {γ : ℝ}
    (hn : 0 < n) (hγ : 1 ≤ γ) (hm : 1 ≤ m)
    (hdom : ∀ x : Fin n, adaptivePointProb p X S x ≤ γ * proposalProb p X S_tilde x)
    (y : Fin n) :
    (1 - (1 - 1 / γ) ^ m) * adaptivePointProb p X S y ≤ mcmcPointProb p X S_tilde S m y := by
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
  induction k generalizing y with
  | zero =>
    simp only [Nat.zero_add, pow_one, mcmcPointProb_one]
    rw [show 1 - (1 - 1 / γ) = 1 / γ by ring, div_mul_eq_mul_div, one_mul, div_le_iff₀' hγ_pos]
    exact hdom y
  | succ k ih =>
    let μ := mcmcPointProb p X S_tilde S (k + 1)
    let π := adaptivePointProb p X S
    let K := mcmcTransition p X S_tilde S
    let c := 1 - (1 - 1 / γ) ^ (k + 1)
    have hstat_y : ∑ x : Fin n, π x * K x y = π y := by
      simpa [Matrix.vecMul_apply_eq_sum] using
        congrFun (mcmcTransition_isStationaryMeasure p X S_tilde S hn) y
    have hrem_nonneg : ∀ x : Fin n, 0 ≤ μ x - c * π x := fun x ↦ sub_nonneg.mpr (ih x)
    have hrem_sum : ∑ x : Fin n, (μ x - c * π x) = 1 - c := by
      rw [Finset.sum_sub_distrib, sum_mcmcPointProb p X S_tilde S (k + 1) hn,
        ← Finset.mul_sum, sum_adaptivePointProb p X S hn, mul_one]
    have hdecomp : mcmcPointProb p X S_tilde S (k + 1 + 1) y =
        c * π y + ∑ x : Fin n, (μ x - c * π x) * K x y := by
      rw [show k + 1 + 1 = k + 2 from rfl, mcmcPointProb_succ_succ, Matrix.vecMul_apply_eq_sum,
        ← hstat_y, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hdecomp]
    calc
      (1 - (1 - 1 / γ) ^ (k + 1 + 1)) * π y
        = c * π y + (1 - c) * ((1 / γ) * π y) := by simp only [c, pow_succ]; ring
      _ = c * π y + ∑ x : Fin n, (μ x - c * π x) * ((1 / γ) * π y) := by
          rw [← Finset.sum_mul, hrem_sum]
      _ ≤ c * π y + ∑ x : Fin n, (μ x - c * π x) * K x y :=
          add_le_add le_rfl (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
            (mcmcTransition_doeblin_minorization p X S_tilde S hn hγ hdom x y) (hrem_nonneg x))

/-- Exponential form of pointwise Doeblin mixture domination:
$(1 - e^{-(m - 1) / \gamma}) p_S(y) \le \tilde{P}^{(1)}_m(y \mid S)$ for every $y \in [n]$. -/
theorem mcmcPointProb_doeblin_domination_exp {n d : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde S : Finset (Fin n)) {m : ℕ} {γ : ℝ}
    (hn : 0 < n) (hγ : 1 ≤ γ) (hm : 1 ≤ m)
    (hdom : ∀ x : Fin n, adaptivePointProb p X S x ≤ γ * proposalProb p X S_tilde x)
    (y : Fin n) :
    (1 - Real.exp (-((m - 1 : ℝ) / γ))) * adaptivePointProb p X S y ≤
      mcmcPointProb p X S_tilde S m y := by
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
  have h1c_nonneg : 0 ≤ 1 - 1 / γ := sub_nonneg.mpr (div_le_one_of_le₀ hγ hγ_pos.le)
  have hpow_le : (1 - 1 / γ) ^ m ≤ Real.exp (-((m - 1 : ℝ) / γ)) :=
    (pow_le_pow_of_le_one h1c_nonneg (sub_le_self 1 (by positivity)) (Nat.sub_le m 1)).trans
      (one_sub_one_div_pow_sub_one_le_exp hγ hm)
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hpow_le 1)
    (adaptivePointProb_nonneg p X S y)).trans
    (mcmcPointProb_doeblin_domination_pow p X S_tilde S hn hγ hm hdom y)

/-- Pointwise Doeblin mixture domination in terms of the subset error ratio
$r = \mathrm{err}_p(\mathcal{X}, S) / \mathrm{err}_p(\mathcal{X}, \tilde{S})$ whenever
$\tilde{S} \subseteq S$, $m \ge 1$, and $\mathrm{err}_p(\mathcal{X}, \tilde{S}) > 0$. -/
theorem mcmcPointProb_doeblin_domination_div_subsetErrP {n d : ℕ} {p : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {S_tilde S : Finset (Fin n)} {m : ℕ}
    (hn : 0 < n) (hp : 0 ≤ p) (hm : 1 ≤ m) (hsub : S_tilde ⊆ S)
    (herr : 0 < subsetErrP p X S_tilde) (y : Fin n) :
    (1 - Real.exp (-(((m : ℝ) - 1) * (subsetErrP p X S / subsetErrP p X S_tilde) / 2))) *
        adaptivePointProb p X S y ≤ mcmcPointProb p X S_tilde S m y := by
  by_cases h0 : subsetErrP p X S = 0
  · rw [h0, zero_div, mul_zero, zero_div, neg_zero, Real.exp_zero, sub_self, zero_mul]
    exact mcmcPointProb_nonneg p X S_tilde S m y hn
  · have herr_S : 0 < subsetErrP p X S := lt_of_le_of_ne (subsetErrP_nonneg p X S) (Ne.symm h0)
    let r := subsetErrP p X S / subsetErrP p X S_tilde
    have hr : 0 < r := div_pos herr_S herr
    have hr2 : r ≤ 2 := ((div_le_one herr).mpr (subsetErrP_anti hp X hsub)).trans (by norm_num)
    have hdom := adaptivePointProb_le_two_div_mul_proposalProb X hn hp hsub hr hr2
      (div_mul_cancel₀ _ herr.ne').le
    have hexp := mcmcPointProb_doeblin_domination_exp p X S_tilde S hn
      ((one_le_div hr).mpr hr2) hm hdom y
    rwa [div_div_eq_mul_div] at hexp

/-! ### i.i.d. Batch Total Variation Subadditivity and Single-Round Dichotomy -/

/-- Total variation subadditivity for $t$-fold i.i.d. product distributions on `[n]`: for
probability distributions $P, Q : \mathrm{Fin}\ n \to \mathbb{R}$ and $t \in \mathbb{N}$,
$\|P^{\otimes t} - Q^{\otimes t}\|_{\mathrm{TV}} \le t \|P - Q\|_{\mathrm{TV}}$. -/
theorem tvDistVec_pi_prod_le {n : ℕ} {P Q : Fin n → ℝ}
    (hP_nonneg : ∀ x : Fin n, 0 ≤ P x) (hP_sum : ∑ x : Fin n, P x = 1)
    (hQ_nonneg : ∀ x : Fin n, 0 ≤ Q x) (hQ_sum : ∑ x : Fin n, Q x = 1) (t : ℕ) :
    tvDistVec (fun B : Fin t → Fin n ↦ ∏ j : Fin t, P (B j))
      (fun B : Fin t → Fin n ↦ ∏ j : Fin t, Q (B j)) ≤
      (t : ℝ) * tvDistVec P Q := by
  have hprod_sum : ∀ s : ℕ, ∑ B : Fin s → Fin n, ∏ j : Fin s, P (B j) = 1 := fun s ↦ by
    have hpi : (Finset.univ : Finset (Fin s → Fin n)) =
        Fintype.piFinset fun _ : Fin s ↦ (Finset.univ : Finset (Fin n)) := by ext B; simp
    rw [hpi, ← Finset.prod_univ_sum]; simp [hP_sum]
  have hprod_nonneg : ∀ (s : ℕ) (B : Fin s → Fin n), 0 ≤ ∏ j : Fin s, P (B j) :=
    fun s B ↦ Finset.prod_nonneg fun j _ ↦ hP_nonneg (B j)
  induction t with
  | zero => simp [tvDistVec_apply]
  | succ t ih =>
    rw [Nat.cast_succ, add_one_mul]
    have hsum_split :
        ∑ B : Fin (t + 1) → Fin n,
            |∏ j : Fin (t + 1), P (B j) - ∏ j : Fin (t + 1), Q (B j)| =
          ∑ x : Fin n, ∑ B' : Fin t → Fin n,
            |P x * ∏ j : Fin t, P (B' j) - Q x * ∏ j : Fin t, Q (B' j)| := by
      rw [← (Fin.consEquiv fun _ : Fin (t + 1) ↦ Fin n).sum_comp, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun B' _ ↦ by
        simp [Fin.prod_univ_succ]
    have hterm_le : ∀ (x : Fin n) (B' : Fin t → Fin n),
        |P x * ∏ j : Fin t, P (B' j) - Q x * ∏ j : Fin t, Q (B' j)| ≤
          |P x - Q x| * ∏ j : Fin t, P (B' j) +
            Q x * |∏ j : Fin t, P (B' j) - ∏ j : Fin t, Q (B' j)| := fun x B' ↦ by
      rw [show P x * ∏ j : Fin t, P (B' j) - Q x * ∏ j : Fin t, Q (B' j) =
        (P x - Q x) * ∏ j : Fin t, P (B' j) +
          Q x * (∏ j : Fin t, P (B' j) - ∏ j : Fin t, Q (B' j)) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (hprod_nonneg t B'), abs_mul, abs_of_nonneg (hQ_nonneg x)]
    have hstep :
        tvDistVec (fun B : Fin (t + 1) → Fin n ↦ ∏ j : Fin (t + 1), P (B j))
          (fun B : Fin (t + 1) → Fin n ↦ ∏ j : Fin (t + 1), Q (B j)) ≤
          tvDistVec P Q +
            tvDistVec (fun B' : Fin t → Fin n ↦ ∏ j : Fin t, P (B' j))
              (fun B' : Fin t → Fin n ↦ ∏ j : Fin t, Q (B' j)) := by
      rw [tvDistVec_apply, tvDistVec_apply, tvDistVec_apply, hsum_split]
      refine (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun B' _ ↦ hterm_le x B')
        (by norm_num)).trans_eq ?_
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hprod_sum t, hQ_sum,
        mul_one, one_mul, mul_add]
    linarith

/-- For $n > 0$, the total variation distance between `adaptiveBatchProb` and `mcmcBatchProb` is
at most $t$ times the single-point total variation distance. -/
theorem tvDistVec_adaptiveBatchProb_mcmcBatchProb_le {n d t m : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde S : Finset (Fin n)) (hn : 0 < n) :
    tvDistVec (adaptiveBatchProb p X S (t := t)) (mcmcBatchProb p X S_tilde S m (t := t)) ≤
      (t : ℝ) * tvDistVec (adaptivePointProb p X S) (mcmcPointProb p X S_tilde S m) := by
  rw [show adaptiveBatchProb p X S (t := t) = _ from funext (adaptiveBatchProb_def p X S),
    show mcmcBatchProb p X S_tilde S m (t := t) = _ from funext (mcmcBatchProb_def p X S_tilde S m)]
  exact tvDistVec_pi_prod_le (adaptivePointProb_nonneg p X S) (sum_adaptivePointProb p X S hn)
    (fun x ↦ mcmcPointProb_nonneg p X S_tilde S m x hn)
    (sum_mcmcPointProb p X S_tilde S m hn) t

/-- For $n > 0$ and any $f$ taking values in $[0, M]$ on all one-round extensions
$S \cup \mathrm{batchSet}(B)$, the one-round MCMC-versus-adaptive expectation difference is at
most $\|\tilde{P}^{(1)}_m(\cdot \mid S) - P^{(1)}(\cdot \mid S)\|_{\mathrm{TV}} \cdot M$. -/
theorem mcmcOneRoundExpect_sub_adaptiveOneRoundExpect_le_of_union {n d t m : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde S : Finset (Fin n))
    {f : Finset (Fin n) → ℝ} {M : ℝ} (hn : 0 < n)
    (hf0 : ∀ B : Fin t → Fin n, 0 ≤ f (S ∪ batchSet B))
    (hfM : ∀ B : Fin t → Fin n, f (S ∪ batchSet B) ≤ M) :
    mcmcOneRoundExpect p X S_tilde t m S f - adaptiveOneRoundExpect p X t S f ≤
      tvDistVec (mcmcBatchProb p X S_tilde S m (t := t))
        (adaptiveBatchProb p X S (t := t)) * M := by
  rw [mcmcOneRoundExpect_def, adaptiveOneRoundExpect_def]
  exact sum_mul_sub_le_tvDistVec_mul (sum_mcmcBatchProb p X S_tilde S m hn)
    (sum_adaptiveBatchProb p X S hn) hf0 hfM Finset.univ

/-- For $n > 0$ and any $f : \mathrm{Finset}(\mathrm{Fin}\ n) \to [0, M]$, the one-round
expectation difference between MCMC and adaptive sampling is at most
$\|\tilde{P}^{(1)}_m(\cdot \mid S) - P^{(1)}(\cdot \mid S)\|_{\mathrm{TV}} \cdot M$. -/
theorem mcmcOneRoundExpect_sub_adaptiveOneRoundExpect_le {n d t m : ℕ} (p : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S_tilde S : Finset (Fin n))
    {f : Finset (Fin n) → ℝ} {M : ℝ} (hn : 0 < n) (hf : ∀ S', 0 ≤ f S' ∧ f S' ≤ M) :
    mcmcOneRoundExpect p X S_tilde t m S f - adaptiveOneRoundExpect p X t S f ≤
      tvDistVec (mcmcBatchProb p X S_tilde S m (t := t))
        (adaptiveBatchProb p X S (t := t)) * M :=
  mcmcOneRoundExpect_sub_adaptiveOneRoundExpect_le_of_union p X S_tilde S hn
    (fun B ↦ (hf (S ∪ batchSet B)).1) (fun B ↦ (hf (S ∪ batchSet B)).2)

private theorem lem_tv_dist_aux {n d t m : ℕ} {p ε₁ ε₂ : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hp : 0 ≤ p)
    (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1) (hε₂ : 0 < ε₂) (hε₂_lt : ε₂ < 1)
    {S_tilde S : Finset (Fin n)} (hsub : S_tilde ⊆ S)
    (hm : 1 + (2 / ε₁) * Real.log (1 / ε₂) ≤ (m : ℝ)) :
    subsetErrP p X S ≤ ε₁ * subsetErrP p X S_tilde ∨
      tvDistVec (adaptiveBatchProb p X S (t := t)) (mcmcBatchProb p X S_tilde S m) ≤
        ε₂ * (t : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Or.inl (by simp [subsetErrP_def, errP_def])
  · by_cases herr : subsetErrP p X S ≤ ε₁ * subsetErrP p X S_tilde
    · exact Or.inl herr
    · refine Or.inr ?_
      replace herr := lt_of_not_ge herr
      have hlog_pos : 0 < Real.log (1 / ε₂) := Real.log_pos ((one_lt_div hε₂).mpr hε₂_lt)
      have hm_gt_one : (1 : ℝ) < (m : ℝ) := by
        linarith [show 0 < (2 / ε₁) * Real.log (1 / ε₂) by positivity]
      have hm_ge_one : 1 ≤ m := by exact_mod_cast hm_gt_one.le
      have hpt_tv := tvDistVec_mcmcPointProb_le_exp_of_ratio_le X hn hp hsub hm_ge_one hε₁
        (hε₁_lt.le.trans (by norm_num)) herr.le
      have hexp_le : Real.exp (-((m - 1 : ℝ) * ε₁ / 2)) ≤ ε₂ := by
        have h1 : (2 / ε₁) * Real.log (1 / ε₂) ≤ (m : ℝ) - 1 := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ε₁ / 2)
        have h3 : (ε₁ / 2) * ((2 / ε₁) * Real.log (1 / ε₂)) = Real.log (1 / ε₂) := by field_simp
        have hlog_inv : Real.log (1 / ε₂) = -Real.log ε₂ := by rw [one_div, Real.log_inv]
        exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hε₂)
      calc
        tvDistVec (adaptiveBatchProb p X S (t := t)) (mcmcBatchProb p X S_tilde S m)
          ≤ (t : ℝ) * tvDistVec (adaptivePointProb p X S) (mcmcPointProb p X S_tilde S m) :=
            tvDistVec_adaptiveBatchProb_mcmcBatchProb_le p X S_tilde S hn
        _ = (t : ℝ) * tvDistVec (mcmcPointProb p X S_tilde S m) (adaptivePointProb p X S) := by
            rw [tvDistVec_comm (adaptivePointProb p X S)]
        _ ≤ (t : ℝ) * ε₂ := mul_le_mul_of_nonneg_left (hpt_tv.trans hexp_le) (Nat.cast_nonneg t)
        _ = ε₂ * (t : ℝ) := mul_comm _ _

/-- Single-round batch total variation dichotomy: for $p \ge 0$, $\varepsilon_1, \varepsilon_2 \in
(0, 1)$, $t > 0$, $\tilde{S} \subseteq S \subseteq [n]$, and
$m \ge 1 + \frac{2}{\varepsilon_1} \log \frac{1}{\varepsilon_2}$, either
$\mathrm{err}_p(\mathcal{X}, S) \le \varepsilon_1 \mathrm{err}_p(\mathcal{X}, \tilde{S})$ or
$\|P^{(1)}(\cdot \mid S) - \tilde{P}^{(1)}_m(\cdot \mid S)\|_{\mathrm{TV}} \le \varepsilon_2 t$. -/
theorem lem_tv_dist {n d t m : ℕ} {p ε₁ ε₂ : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hp : 0 ≤ p)
    (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1) (hε₂ : 0 < ε₂) (hε₂_lt : ε₂ < 1)
    (ht : 0 < t) {S_tilde S : Finset (Fin n)} (hsub : S_tilde ⊆ S)
    (hm : 1 + (2 / ε₁) * Real.log (1 / ε₂) ≤ (m : ℝ)) :
    subsetErrP p X S ≤ ε₁ * subsetErrP p X S_tilde ∨
      tvDistVec (adaptiveBatchProb p X S (t := t)) (mcmcBatchProb p X S_tilde S m) ≤
        ε₂ * (t : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (Fin t → Fin 0) := ⟨fun B ↦ Fin.elim0 (B ⟨0, ht⟩)⟩
    refine Or.inr ?_; rw [tvDistVec_apply, Fintype.sum_empty, mul_zero]
    exact mul_nonneg hε₂.le (Nat.cast_pos.mpr ht).le
  · exact lem_tv_dist_aux X hp hε₁ hε₁_lt hε₂ hε₂_lt hsub hm

/-- Subset-pushforward form of the single-round total variation dichotomy: for $p \ge 0$,
$\varepsilon_1, \varepsilon_2 \in (0, 1)$, $t > 0$, $\tilde{S} \subseteq S \subseteq [n]$, and
$m \ge 1 + \frac{2}{\varepsilon_1} \log \frac{1}{\varepsilon_2}$, either
$\mathrm{err}_p(\mathcal{X}, S) \le \varepsilon_1 \mathrm{err}_p(\mathcal{X}, \tilde{S})$ or
$\|P^{(1)}(\cdot \mid S) - \tilde{P}^{(1)}_m(\cdot \mid S)\|_{\mathrm{TV}} \le \varepsilon_2 t$
on subsets. -/
theorem lem_tv_dist_subset {n d t m : ℕ} {p ε₁ ε₂ : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hp : 0 ≤ p)
    (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1) (hε₂ : 0 < ε₂) (hε₂_lt : ε₂ < 1)
    (ht : 0 < t) {S_tilde S : Finset (Fin n)} (hsub : S_tilde ⊆ S)
    (hm : 1 + (2 / ε₁) * Real.log (1 / ε₂) ≤ (m : ℝ)) :
    subsetErrP p X S ≤ ε₁ * subsetErrP p X S_tilde ∨
      tvDistVec (adaptiveSubsetProb p X t S) (mcmcSubsetProb p X S_tilde S t m) ≤
        ε₂ * (t : ℝ) := by
  rcases lem_tv_dist X hp hε₁ hε₁_lt hε₂ hε₂_lt ht hsub hm with herr | htv
  · exact Or.inl herr
  · refine Or.inr ((?_ : tvDistVec (adaptiveSubsetProb p X t S)
        (mcmcSubsetProb p X S_tilde S t m) ≤
          tvDistVec (adaptiveBatchProb p X S (t := t)) (mcmcBatchProb p X S_tilde S m)).trans htv)
    rw [show adaptiveSubsetProb p X t S = _ from funext (adaptiveSubsetProb_def p X t S),
      show mcmcSubsetProb p X S_tilde S t m = _ from funext (mcmcSubsetProb_def p X S_tilde S t m)]
    exact tvDistVec_pushforward_le batchSet _ _

/-! ### Multi-Round Inductive Expectation Bounds -/

private theorem zero_n_expect_eq_zero {d : ℕ} {p : ℝ} (X : Fin 0 → EuclideanSpace ℝ (Fin d))
    (t l m : ℕ) (S_tilde S₀ : Finset (Fin 0)) {f : Finset (Fin 0) → ℝ}
    (hf : ∀ S, 0 ≤ f S ∧ f S ≤ subsetErrP p X S) :
    mcmcMultiRoundExpect p X S_tilde t m l S₀ f = 0 ∧
      adaptiveMultiRoundExpect p X t l S₀ f = 0 ∧
      subsetErrP p X S_tilde = 0 ∧ subsetErrP p X S₀ = 0 := by
  have h0 : ∀ S : Finset (Fin 0), subsetErrP p X S = 0 := fun S ↦ by simp [subsetErrP_def, errP_def]
  have hf0 : ∀ S : Finset (Fin 0), f S = 0 := fun S ↦
    le_antisymm ((hf S).2.trans_eq (h0 S)) (hf S).1
  simp [mcmcMultiRoundExpect_eq_sum_trajectory, adaptiveMultiRoundExpect_eq_sum_trajectory, hf0, h0]

/-- Strong inductive multi-round expectation bound for any $f$ satisfying
$0 \le f(S) \le \mathrm{err}_p(\mathcal{X}, S)$ under $\tilde{S} \subseteq S_0$ and
$m \ge 1 + \frac{2}{\varepsilon_1} \log \frac{1}{\varepsilon_2}$. -/
theorem lemma_induction_strong_of_le_subsetErrP {n d t l m : ℕ} {p ε₁ ε₂ : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hp : 0 ≤ p)
    (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1) (hε₂ : 0 < ε₂) (hε₂_lt : ε₂ < 1)
    {S_tilde S₀ : Finset (Fin n)} (hS : S_tilde ⊆ S₀)
    (hm : 1 + (2 / ε₁) * Real.log (1 / ε₂) ≤ (m : ℝ))
    {f : Finset (Fin n) → ℝ} (hf : ∀ S, 0 ≤ f S ∧ f S ≤ subsetErrP p X S) :
    mcmcMultiRoundExpect p X S_tilde t m l S₀ f ≤
      adaptiveMultiRoundExpect p X t l S₀ f +
        (ε₁ * mcmcMultiRoundExpect p X S_tilde t m l S₀ (indP p X S_tilde ε₁) +
          ε₂ * (t : ℝ) * (l : ℝ)) * subsetErrP p X S_tilde := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨h1, h2, h3, -⟩ := zero_n_expect_eq_zero X t l m S_tilde S₀ hf; simp [h1, h2, h3]
  · induction l generalizing S₀ with
    | zero =>
      simp only [mcmcMultiRoundExpect_zero, adaptiveMultiRoundExpect_zero, Nat.cast_zero,
        mul_zero, add_zero]
      exact le_add_of_nonneg_right (mul_nonneg
        (mul_nonneg hε₁.le (indP_nonneg p X S_tilde ε₁ S₀)) (subsetErrP_nonneg p X S_tilde))
    | succ l ih =>
      rcases lem_tv_dist_aux (t := t) X hp hε₁ hε₁_lt hε₂ hε₂_lt hS hm with h_small | h_tv
      · have hind_one := mcmcMultiRoundExpect_indP_eq_one_of_le hn hp X S_tilde ε₁ t m (l + 1)
          h_small
        have h_mcmc_le : mcmcMultiRoundExpect p X S_tilde t m (l + 1) S₀ f ≤
            ε₁ * subsetErrP p X S_tilde :=
          (mcmcMultiRoundExpect_mono p X S_tilde t m (l + 1) S₀ hn fun T ↦ (hf T).2).trans
            ((mcmcMultiRoundExpect_subsetErrP_le hn hp X S_tilde t m (l + 1) S₀).trans h_small)
        have hadapt_nonneg := adaptiveMultiRoundExpect_nonneg p X t (l + 1) S₀ fun T ↦ (hf T).1
        have h_extra_nonneg : 0 ≤ ε₂ * (t : ℝ) * ((l + 1 : ℕ) : ℝ) * subsetErrP p X S_tilde :=
          mul_nonneg (mul_nonneg (mul_nonneg hε₂.le (Nat.cast_nonneg t))
            (Nat.cast_nonneg (l + 1))) (subsetErrP_nonneg p X S_tilde)
        rw [hind_one, mul_one, add_mul]; linarith
      · rw [mcmcMultiRoundExpect_succ, adaptiveMultiRoundExpect_succ]
        let g : Finset (Fin n) → ℝ := fun S₁ ↦ adaptiveMultiRoundExpect p X t l S₁ f
        have h_ih_sum : mcmcOneRoundExpect p X S_tilde t m S₀
              (fun S₁ ↦ mcmcMultiRoundExpect p X S_tilde t m l S₁ f) ≤
            mcmcOneRoundExpect p X S_tilde t m S₀ g +
              (ε₁ * mcmcMultiRoundExpect p X S_tilde t m (l + 1) S₀ (indP p X S_tilde ε₁) +
                ε₂ * (t : ℝ) * (l : ℝ)) * subsetErrP p X S_tilde := by
          rw [mcmcOneRoundExpect_def, mcmcOneRoundExpect_def, mcmcMultiRoundExpect_succ,
            mcmcOneRoundExpect_def]
          calc
            ∑ A : Fin t → Fin n, mcmcBatchProb p X S_tilde S₀ m A *
                mcmcMultiRoundExpect p X S_tilde t m l (S₀ ∪ batchSet A) f
              ≤ ∑ A : Fin t → Fin n, mcmcBatchProb p X S_tilde S₀ m A * (g (S₀ ∪ batchSet A) +
                  (ε₁ * mcmcMultiRoundExpect p X S_tilde t m l (S₀ ∪ batchSet A)
                    (indP p X S_tilde ε₁) + ε₂ * (t : ℝ) * (l : ℝ)) * subsetErrP p X S_tilde) :=
                Finset.sum_le_sum fun A _ ↦ mul_le_mul_of_nonneg_left
                  (ih (hS.trans Finset.subset_union_left))
                  (mcmcBatchProb_nonneg p X S_tilde S₀ m A hn)
            _ = ∑ A : Fin t → Fin n, (mcmcBatchProb p X S_tilde S₀ m A * g (S₀ ∪ batchSet A) +
                  mcmcBatchProb p X S_tilde S₀ m A * mcmcMultiRoundExpect p X S_tilde t m l
                    (S₀ ∪ batchSet A) (indP p X S_tilde ε₁) * (ε₁ * subsetErrP p X S_tilde) +
                  mcmcBatchProb p X S_tilde S₀ m A *
                    (ε₂ * (t : ℝ) * (l : ℝ) * subsetErrP p X S_tilde)) :=
                Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = _ := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
                  ← Finset.sum_mul, sum_mcmcBatchProb p X S_tilde S₀ m hn, one_mul]; ring
        have hg0 : ∀ B : Fin t → Fin n, 0 ≤ g (S₀ ∪ batchSet B) :=
          fun B ↦ adaptiveMultiRoundExpect_nonneg p X t l (S₀ ∪ batchSet B) fun T ↦ (hf T).1
        have hgM : ∀ B : Fin t → Fin n, g (S₀ ∪ batchSet B) ≤ subsetErrP p X S_tilde := fun B ↦
          (adaptiveMultiRoundExpect_mono p X t l (S₀ ∪ batchSet B) fun T ↦ (hf T).2).trans
            ((adaptiveMultiRoundExpect_subsetErrP_le hn hp X t l (S₀ ∪ batchSet B)).trans
              (subsetErrP_anti hp X (hS.trans Finset.subset_union_left)))
        have h_one_round : mcmcOneRoundExpect p X S_tilde t m S₀ g -
            adaptiveOneRoundExpect p X t S₀ g ≤ (ε₂ * (t : ℝ)) * subsetErrP p X S_tilde := by
          refine (mcmcOneRoundExpect_sub_adaptiveOneRoundExpect_le_of_union p X S_tilde S₀ hn
            hg0 hgM).trans ?_
          rw [tvDistVec_comm]; exact mul_le_mul_of_nonneg_right h_tv (subsetErrP_nonneg p X S_tilde)
        rw [Nat.cast_succ]; linarith

/-- Strong inductive multi-round expectation bound for `subsetErrP` under $\tilde{S} \subseteq S_0$
and $m \ge 1 + \frac{2}{\varepsilon_1} \log \frac{1}{\varepsilon_2}$. -/
theorem lemma_induction_strong {n d t l m : ℕ} {p ε₁ ε₂ : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hp : 0 ≤ p)
    (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1) (hε₂ : 0 < ε₂) (hε₂_lt : ε₂ < 1)
    {S_tilde S₀ : Finset (Fin n)} (hS : S_tilde ⊆ S₀)
    (hm : 1 + (2 / ε₁) * Real.log (1 / ε₂) ≤ (m : ℝ)) :
    mcmcMultiRoundExpect p X S_tilde t m l S₀ (subsetErrP p X) ≤
      adaptiveMultiRoundExpect p X t l S₀ (subsetErrP p X) +
        (ε₁ * mcmcMultiRoundExpect p X S_tilde t m l S₀ (indP p X S_tilde ε₁) +
          ε₂ * (t : ℝ) * (l : ℝ)) * subsetErrP p X S_tilde :=
  lemma_induction_strong_of_le_subsetErrP X hp hε₁ hε₁_lt hε₂ hε₂_lt hS hm
    fun S ↦ ⟨subsetErrP_nonneg p X S, le_rfl⟩

/-- Multi-round expectation bound for $f$ with $0 \le f(S) \le \mathrm{err}_p(\mathcal{X}, S)$
starting from $S_0 = \tilde{S}$ when
$m \ge 1 + \frac{2}{\varepsilon_1} \log \frac{1}{\varepsilon_2}$. -/
theorem lemma_induction_of_tv_bound_of_le_subsetErrP {n d t l m : ℕ} {p ε₁ ε₂ : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hp : 0 ≤ p)
    (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1) (hε₂ : 0 < ε₂) (hε₂_lt : ε₂ < 1) (S₀ : Finset (Fin n))
    (hm : 1 + (2 / ε₁) * Real.log (1 / ε₂) ≤ (m : ℝ))
    {f : Finset (Fin n) → ℝ} (hf : ∀ S, 0 ≤ f S ∧ f S ≤ subsetErrP p X S) :
    mcmcMultiRoundExpect p X S₀ t m l S₀ f ≤
      adaptiveMultiRoundExpect p X t l S₀ f +
        (ε₁ + ε₂ * (t : ℝ) * (l : ℝ)) * subsetErrP p X S₀ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨h1, h2, -, h4⟩ := zero_n_expect_eq_zero X t l m S₀ S₀ hf; simp [h1, h2, h4]
  · have hstrong := lemma_induction_strong_of_le_subsetErrP (t := t) (l := l) X hp hε₁ hε₁_lt
      hε₂ hε₂_lt (Finset.Subset.refl S₀) hm hf
    have hind := mcmcMultiRoundExpect_indP_le_one p hn X S₀ ε₁ t m l S₀
    have hmul :
        (ε₁ * mcmcMultiRoundExpect p X S₀ t m l S₀ (indP p X S₀ ε₁) + ε₂ * (t : ℝ) * (l : ℝ)) *
            subsetErrP p X S₀ ≤ (ε₁ + ε₂ * (t : ℝ) * (l : ℝ)) * subsetErrP p X S₀ :=
      mul_le_mul_of_nonneg_right (by linarith [mul_le_of_le_one_right hε₁.le hind])
        (subsetErrP_nonneg p X S₀)
    linarith

/-- Multi-round expected $\ell_p$ error bound starting from $S_0 = \tilde{S}$ under
$m \ge 1 + \frac{2}{\varepsilon_1} \log \frac{1}{\varepsilon_2}$. -/
theorem lemma_induction_of_tv_bound {n d t l m : ℕ} {p ε₁ ε₂ : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hp : 0 ≤ p)
    (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1) (hε₂ : 0 < ε₂) (hε₂_lt : ε₂ < 1) (S₀ : Finset (Fin n))
    (hm : 1 + (2 / ε₁) * Real.log (1 / ε₂) ≤ (m : ℝ)) :
    mcmcMultiRoundExpect p X S₀ t m l S₀ (subsetErrP p X) ≤
      adaptiveMultiRoundExpect p X t l S₀ (subsetErrP p X) +
        (ε₁ + ε₂ * (t : ℝ) * (l : ℝ)) * subsetErrP p X S₀ :=
  lemma_induction_of_tv_bound_of_le_subsetErrP X hp hε₁ hε₁_lt hε₂ hε₂_lt S₀ hm
    fun S ↦ ⟨subsetErrP_nonneg p X S, le_rfl⟩

/-! ### Parameter-Free Multi-Round Contraction and Swapped-Parameter Bound -/

private theorem mcmcMultiRoundExpect_le_adaptiveMultiRoundExpect_add_of_oneRound_bound
    {n d t l m : ℕ} {p c : ℝ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (hn : 0 < n) (hp : 0 ≤ p)
    {S_tilde S₀ : Finset (Fin n)} (hS : S_tilde ⊆ S₀)
    (hone : ∀ (S : Finset (Fin n)), S_tilde ⊆ S → ∀ (g : Finset (Fin n) → ℝ),
      (∀ B : Fin t → Fin n, 0 ≤ g (S ∪ batchSet B)) →
      (∀ B : Fin t → Fin n, g (S ∪ batchSet B) ≤ subsetErrP p X S) →
      mcmcOneRoundExpect p X S_tilde t m S g - adaptiveOneRoundExpect p X t S g ≤
        c * (t : ℝ) * subsetErrP p X S_tilde)
    {f : Finset (Fin n) → ℝ} (hf : ∀ S, 0 ≤ f S ∧ f S ≤ subsetErrP p X S) :
    mcmcMultiRoundExpect p X S_tilde t m l S₀ f ≤
      adaptiveMultiRoundExpect p X t l S₀ f +
        c * (t : ℝ) * (l : ℝ) * subsetErrP p X S_tilde := by
  induction l generalizing S₀ with
  | zero => simp
  | succ l ih =>
    rw [mcmcMultiRoundExpect_succ, adaptiveMultiRoundExpect_succ]
    let g : Finset (Fin n) → ℝ := fun S₁ ↦ adaptiveMultiRoundExpect p X t l S₁ f
    have h_ih_sum : mcmcOneRoundExpect p X S_tilde t m S₀
          (fun S₁ ↦ mcmcMultiRoundExpect p X S_tilde t m l S₁ f) ≤
        mcmcOneRoundExpect p X S_tilde t m S₀ g +
          c * (t : ℝ) * (l : ℝ) * subsetErrP p X S_tilde := by
      rw [mcmcOneRoundExpect_def, mcmcOneRoundExpect_def]
      calc
        ∑ A : Fin t → Fin n, mcmcBatchProb p X S_tilde S₀ m A *
            mcmcMultiRoundExpect p X S_tilde t m l (S₀ ∪ batchSet A) f
          ≤ ∑ A : Fin t → Fin n, mcmcBatchProb p X S_tilde S₀ m A *
              (g (S₀ ∪ batchSet A) + c * (t : ℝ) * (l : ℝ) * subsetErrP p X S_tilde) :=
            Finset.sum_le_sum fun A _ ↦ mul_le_mul_of_nonneg_left
              (ih (hS.trans Finset.subset_union_left))
              (mcmcBatchProb_nonneg p X S_tilde S₀ m A hn)
        _ = _ := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
              sum_mcmcBatchProb p X S_tilde S₀ m hn, one_mul]
    have hg0 : ∀ B : Fin t → Fin n, 0 ≤ g (S₀ ∪ batchSet B) :=
      fun B ↦ adaptiveMultiRoundExpect_nonneg p X t l (S₀ ∪ batchSet B) fun T ↦ (hf T).1
    have hgS : ∀ B : Fin t → Fin n, g (S₀ ∪ batchSet B) ≤ subsetErrP p X S₀ := fun B ↦
      (adaptiveMultiRoundExpect_mono p X t l (S₀ ∪ batchSet B) fun T ↦ (hf T).2).trans
        ((adaptiveMultiRoundExpect_subsetErrP_le hn hp X t l (S₀ ∪ batchSet B)).trans
          (subsetErrP_anti hp X Finset.subset_union_left))
    have h_step := hone S₀ hS g hg0 hgS; rw [Nat.cast_succ]; linarith

private theorem ratio_mul_exp_neg_le {m : ℕ} (hm : (1 : ℝ) < (m : ℝ)) (r : ℝ) :
    r * Real.exp (-((m - 1 : ℝ) * r / 2)) ≤ 2 / (Real.exp 1 * ((m : ℝ) - 1)) := by
  have hm1 : 0 < (m : ℝ) - 1 := sub_pos.mpr hm
  let u := ((m : ℝ) - 1) * r / 2
  have hu : u * Real.exp (-u) ≤ 1 / Real.exp 1 := by
    have h1 : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
    calc
      u * Real.exp (-u) ≤ Real.exp (u - 1) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-u)).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
      _ = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
  have hmul := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 / ((m : ℝ) - 1))
  have hlhs : (2 / ((m : ℝ) - 1)) * (u * Real.exp (-u)) =
      r * Real.exp (-((m - 1 : ℝ) * r / 2)) := by simp only [u]; field_simp
  have hrhs : (2 / ((m : ℝ) - 1)) * (1 / Real.exp 1) = 2 / (Real.exp 1 * ((m : ℝ) - 1)) := by
    rw [div_mul_div_comm, mul_one, mul_comm ((m : ℝ) - 1)]
  linarith

private theorem mcmcOneRoundExpect_sub_adaptiveOneRoundExpect_le_div_exp_mul {n d t m : ℕ} {p : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hn : 0 < n) (hp : 0 ≤ p)
    {S_tilde S : Finset (Fin n)} (hS : S_tilde ⊆ S) (hm : (1 : ℝ) < (m : ℝ))
    {g : Finset (Fin n) → ℝ} (hg0 : ∀ B : Fin t → Fin n, 0 ≤ g (S ∪ batchSet B))
    (hgS : ∀ B : Fin t → Fin n, g (S ∪ batchSet B) ≤ subsetErrP p X S) :
    mcmcOneRoundExpect p X S_tilde t m S g - adaptiveOneRoundExpect p X t S g ≤
      (2 / (Real.exp 1 * ((m : ℝ) - 1))) * (t : ℝ) * subsetErrP p X S_tilde := by
  have hm1_pos : 0 < (m : ℝ) - 1 := sub_pos.mpr hm
  have hm_ge_one : 1 ≤ m := by exact_mod_cast hm.le
  by_cases herr0 : subsetErrP p X S = 0
  · refine ((mcmcOneRoundExpect_sub_adaptiveOneRoundExpect_le_of_union p X S_tilde S hn
      hg0 hgS).trans_eq (by rw [herr0, mul_zero])).trans ?_
    have hexp : 0 < Real.exp 1 := Real.exp_pos 1
    have herr_tilde : 0 ≤ subsetErrP p X S_tilde := subsetErrP_nonneg p X S_tilde
    positivity
  · have herr_pos := lt_of_le_of_ne (subsetErrP_nonneg p X S) (Ne.symm herr0)
    have herr_tilde_pos : 0 < subsetErrP p X S_tilde := herr_pos.trans_le (subsetErrP_anti hp X hS)
    let r : ℝ := subsetErrP p X S / subsetErrP p X S_tilde
    have hr_mul : subsetErrP p X S = r * subsetErrP p X S_tilde :=
      (div_mul_cancel₀ _ herr_tilde_pos.ne').symm
    have htv_batch : tvDistVec (mcmcBatchProb p X S_tilde S m (t := t))
        (adaptiveBatchProb p X S (t := t)) ≤ (t : ℝ) * Real.exp (-((m - 1 : ℝ) * r / 2)) := by
      rw [tvDistVec_comm]
      exact (tvDistVec_adaptiveBatchProb_mcmcBatchProb_le p X S_tilde S hn).trans
        (by rw [tvDistVec_comm (adaptivePointProb p X S)]
            exact mul_le_mul_of_nonneg_left
              (tvDistVec_mcmcPointProb_le_exp_div_subsetErrP X hn hp hS hm_ge_one herr_pos)
              (Nat.cast_nonneg t))
    calc
      mcmcOneRoundExpect p X S_tilde t m S g - adaptiveOneRoundExpect p X t S g
        ≤ tvDistVec (mcmcBatchProb p X S_tilde S m (t := t))
            (adaptiveBatchProb p X S (t := t)) * subsetErrP p X S :=
          mcmcOneRoundExpect_sub_adaptiveOneRoundExpect_le_of_union p X S_tilde S hn hg0 hgS
      _ ≤ ((t : ℝ) * Real.exp (-((m - 1 : ℝ) * r / 2))) * (r * subsetErrP p X S_tilde) := by
          rw [← hr_mul]; exact mul_le_mul_of_nonneg_right htv_batch herr_pos.le
      _ = (r * Real.exp (-((m - 1 : ℝ) * r / 2))) * ((t : ℝ) * subsetErrP p X S_tilde) := by ring
      _ ≤ (2 / (Real.exp 1 * ((m : ℝ) - 1))) * ((t : ℝ) * subsetErrP p X S_tilde) :=
          mul_le_mul_of_nonneg_right (ratio_mul_exp_neg_le hm r)
            (mul_nonneg (Nat.cast_nonneg t) herr_tilde_pos.le)
      _ = (2 / (Real.exp 1 * ((m : ℝ) - 1))) * (t : ℝ) * subsetErrP p X S_tilde := by ring

/-- Parameter-free multi-round expectation bound: for $p \ge 0$, $\tilde{S} \subseteq S_0$,
$m > 1$, and $0 \le f(S) \le \mathrm{err}_p(\mathcal{X}, S)$,
$\widetilde{\mathbb{E}}[f(S_0 \cup T_{1:l})] \le \mathbb{E}[f(S_0 \cup T_{1:l})] +
\frac{2 t l}{e (m - 1)} \mathrm{err}_p(\mathcal{X}, \tilde{S})$. -/
theorem mcmcMultiRoundExpect_le_adaptiveMultiRoundExpect_add_div_exp_mul {n d t l m : ℕ} {p : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hp : 0 ≤ p)
    {S_tilde S₀ : Finset (Fin n)} (hS : S_tilde ⊆ S₀) (hm : (1 : ℝ) < (m : ℝ))
    {f : Finset (Fin n) → ℝ} (hf : ∀ S, 0 ≤ f S ∧ f S ≤ subsetErrP p X S) :
    mcmcMultiRoundExpect p X S_tilde t m l S₀ f ≤
      adaptiveMultiRoundExpect p X t l S₀ f +
        (2 / (Real.exp 1 * ((m : ℝ) - 1))) * (t : ℝ) * (l : ℝ) * subsetErrP p X S_tilde := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨h1, h2, h3, -⟩ := zero_n_expect_eq_zero X t l m S_tilde S₀ hf; simp [h1, h2, h3]
  · exact mcmcMultiRoundExpect_le_adaptiveMultiRoundExpect_add_of_oneRound_bound X hn hp hS
      (fun _ hS' _ hg0 hgS ↦
        mcmcOneRoundExpect_sub_adaptiveOneRoundExpect_le_div_exp_mul X hn hp hS' hm hg0 hgS) hf

private theorem div_exp_mul_log_le_add {ε₁ A : ℝ}
    (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1) (hA : 0 ≤ A) (hsum : ε₁ + A < 1) :
    A / (Real.exp 1 * Real.log (1 / ε₁)) ≤ ε₁ + A := by
  have hlog_pos : 0 < Real.log (1 / ε₁) := Real.log_pos ((one_lt_div hε₁).mpr hε₁_lt)
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hdenom_pos : 0 < Real.exp 1 * Real.log (1 / ε₁) := mul_pos hexp_pos hlog_pos
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h1_sub : 1 - ε₁ ≤ Real.log (1 / ε₁) := by
    have h1 := Real.add_one_le_exp (Real.log ε₁); rw [Real.exp_log hε₁] at h1
    rw [one_div, Real.log_inv]; linarith
  by_cases hdenom : 1 ≤ Real.exp 1 * Real.log (1 / ε₁)
  · exact (div_le_div_of_nonneg_left hA zero_lt_one hdenom).trans
      ((div_one A).trans_le (le_add_of_nonneg_left hε₁.le))
  · have hlog_lt_half : Real.log (1 / ε₁) < 1 / 2 :=
      ((lt_div_iff₀' hexp_pos).mpr (lt_of_not_ge hdenom)).trans_le
        (one_div_le_one_div_of_le (by norm_num) h2e)
    calc
      A / (Real.exp 1 * Real.log (1 / ε₁))
        ≤ Real.log (1 / ε₁) / (Real.exp 1 * Real.log (1 / ε₁)) :=
          div_le_div_of_nonneg_right (by linarith) hdenom_pos.le
      _ = 1 / Real.exp 1 := by rw [div_mul_eq_div_div_swap, div_self hlog_pos.ne']
      _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2e
      _ ≤ ε₁ + A := by linarith

/-- General multi-round expectation bound under
$m \ge 1 + \frac{2}{\varepsilon_2} \log \frac{1}{\varepsilon_1}$ for any $f$ satisfying
$0 \le f(S) \le \mathrm{err}_p(\mathcal{X}, S)$. -/
theorem lemma_induction_of_le_subsetErrP {n d t l m : ℕ} {p ε₁ ε₂ : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hp : 0 ≤ p)
    (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1) (hε₂ : 0 < ε₂) (hε₂_lt : ε₂ < 1) (S₀ : Finset (Fin n))
    (hm : 1 + (2 / ε₂) * Real.log (1 / ε₁) ≤ (m : ℝ))
    {f : Finset (Fin n) → ℝ} (hf : ∀ S, 0 ≤ f S ∧ f S ≤ subsetErrP p X S) :
    mcmcMultiRoundExpect p X S₀ t m l S₀ f ≤
      adaptiveMultiRoundExpect p X t l S₀ f +
        (ε₁ + ε₂ * (t : ℝ) * (l : ℝ)) * subsetErrP p X S₀ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨h1, h2, -, h4⟩ := zero_n_expect_eq_zero X t l m S₀ S₀ hf; simp [h1, h2, h4]
  · have hlog_pos : 0 < Real.log (1 / ε₁) := Real.log_pos ((one_lt_div hε₁).mpr hε₁_lt)
    have h2_lt_div : 2 < 2 / ε₂ := (lt_div_iff₀ hε₂).mpr (by linarith [hε₂_lt])
    have hm_term_pos : 0 < (2 / ε₂) * Real.log (1 / ε₁) :=
      mul_pos ((by norm_num : (0 : ℝ) < 2).trans h2_lt_div) hlog_pos
    have hm_gt_one : (1 : ℝ) < (m : ℝ) := by linarith
    by_cases hsum : 1 ≤ ε₁ + ε₂ * (t : ℝ) * (l : ℝ)
    · have hadapt_nonneg := adaptiveMultiRoundExpect_nonneg p X t l S₀ fun T ↦ (hf T).1
      have hmcmc_le : mcmcMultiRoundExpect p X S₀ t m l S₀ f ≤ subsetErrP p X S₀ :=
        (mcmcMultiRoundExpect_mono p X S₀ t m l S₀ hn fun T ↦ (hf T).2).trans
          (mcmcMultiRoundExpect_subsetErrP_le hn hp X S₀ t m l S₀)
      linarith [le_mul_of_one_le_left (subsetErrP_nonneg p X S₀) hsum]
    · have hbase := mcmcMultiRoundExpect_le_adaptiveMultiRoundExpect_add_div_exp_mul (t := t)
        (l := l) X hp (Finset.Subset.refl S₀) hm_gt_one hf
      have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have hdiv : 2 / (Real.exp 1 * ((m : ℝ) - 1)) ≤
          2 / (Real.exp 1 * ((2 / ε₂) * Real.log (1 / ε₁))) :=
        div_le_div_of_nonneg_left (by norm_num) (mul_pos hexp_pos hm_term_pos)
          (mul_le_mul_of_nonneg_left (by linarith) hexp_pos.le)
      have hc_le : (2 / (Real.exp 1 * ((m : ℝ) - 1))) * (t : ℝ) * (l : ℝ) ≤
          (ε₂ * (t : ℝ) * (l : ℝ)) / (Real.exp 1 * Real.log (1 / ε₁)) := by
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_right hdiv (by positivity)).trans_eq (by field_simp)
      have hstep5 := div_exp_mul_log_le_add hε₁ hε₁_lt (by positivity) (lt_of_not_ge hsum)
      linarith [mul_le_mul_of_nonneg_right (hc_le.trans hstep5) (subsetErrP_nonneg p X S₀)]

/-- For any initial subset $S_0 \subseteq [n]$, any $\varepsilon_1, \varepsilon_2 \in (0, 1)$, and
any positive integers $t, l, m$ with
$m \ge 1 + \frac{2}{\varepsilon_2} \log \frac{1}{\varepsilon_1}$,
$\widetilde{\mathbb{E}}[\mathrm{err}_p(\mathcal{X}, S_0 \cup T_{1:l})] \le
\mathbb{E}[\mathrm{err}_p(\mathcal{X}, S_0 \cup T_{1:l})] +
(\varepsilon_1 + \varepsilon_2 t l) \mathrm{err}_p(\mathcal{X}, S_0)$. -/
theorem lemma_induction {n d t l m : ℕ} {p ε₁ ε₂ : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hp : 0 ≤ p)
    (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1) (hε₂ : 0 < ε₂) (hε₂_lt : ε₂ < 1)
    (ht : 0 < t) (hl : 0 < l) (S₀ : Finset (Fin n))
    (hm : 1 + (2 / ε₂) * Real.log (1 / ε₁) ≤ (m : ℝ)) :
    mcmcMultiRoundExpect p X S₀ t m l S₀ (subsetErrP p X) ≤
      adaptiveMultiRoundExpect p X t l S₀ (subsetErrP p X) +
        (ε₁ + ε₂ * (t : ℝ) * (l : ℝ)) * subsetErrP p X S₀ := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · have : IsEmpty (Fin l → Fin t → Fin 0) := ⟨fun B ↦ Fin.elim0 (B ⟨0, hl⟩ ⟨0, ht⟩)⟩
    simp [mcmcMultiRoundExpect_eq_sum_trajectory, adaptiveMultiRoundExpect_eq_sum_trajectory,
      subsetErrP_def, errP_def]
  · exact lemma_induction_of_le_subsetErrP X hp hε₁ hε₁_lt hε₂ hε₂_lt S₀ hm
      fun S ↦ ⟨subsetErrP_nonneg p X S, le_rfl⟩

end Papers.arxiv_2103_11107
