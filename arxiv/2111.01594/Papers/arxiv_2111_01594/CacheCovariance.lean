module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Allmeier, Nicolas Gast, "Mean
   Field and Refined Mean Field Approximations for Heterogeneous Systems: It Works!",
   arXiv:2111.01594 (v1), https://arxiv.org/abs/2111.01594. Original paper copyright (c) 2021
   Sebastian Allmeier, Nicolas Gast, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2111_01594.Applications
public import Papers.arxiv_2111_01594.PairCovariance

/-!
# Cache Popularity `L²` / `L¹` Covariance Bounds and Gast–Van Houdt Theorem 6 Refinement

Formalization of Appendix C.2 (`\label{apx:cache_adaptation2}`, `draft.tex:1155–1209`) of Allmeier
and Gast (`arXiv:2111.01594v1`), proved under standard Lean axioms:

1. Request probability normalization `cacheReqProb`, weighted state sums `weightedStateSum`, and
   list popularities `H_s(t) = ∑_k p_k X_{(k, s)}(t)` (`cacheListPopularity`).
2. Non-inner-product counterexample `supNorm_fin2_not_parallelogram` showing why the discrete
   Martingale recursion (`\label{eq:L2_inequality}`, `draft.tex:1172–1179`) fails for the
   $\ell^\infty$ supremum norm.
3. Exact bilinear/`L²` covariance identity (`\label{eq:L2_equality}`, `draft.tex:1182–1184`; note
   that `draft.tex:1183` prints a typo `s'` on the second factor instead of `s`, corrected in
   `draft.tex:1206`—both the general `(s₁, s₂)` bilinear form and the squared `s₁ = s₂ = s` case
   are proved here).
4. General `O(pMax / n + 1 / n^2)` expansion of `E[(H_s(t) - ρ_s(t))^2]` around the weighted
   refinement covariance `∑_{k₁, k₂} p_{k₁} p_{k₂} w_{(k₁, s), (k₂, s)}(x₀, t)`, together with the
   `O(pMax + 1 / n)` `L²` bound, the supremum-norm `L²` bound, and the Cauchy–Schwarz `L¹` bound.
5. Exact specializations to the heterogeneous `RANDOM(m)` cache model (`randomCachePop`), recovering
   the `O(max_k p_k + max_j (1 / m_j))` and `O(1 / n)` `L²` bounds and the `O(1 / √n)` `L¹` bound
   for Gast and Van Houdt (2015) Theorem 6, together with the concrete `n = 4` heterogeneous witness
   `randomCachePop_popularity_example`.

## Main declarations

* `Papers.arxiv_2111_01594.cacheReqProb`, `Papers.arxiv_2111_01594.weightedStateSum`,
  `Papers.arxiv_2111_01594.cacheListPopularity`.
* `Papers.arxiv_2111_01594.supNorm_fin2_not_parallelogram`: counterexample to the parallelogram
  identity for the supremum norm on `Fin 2 → ℝ` (`draft.tex:1172–1179`).
* `Papers.arxiv_2111_01594.ctmcExpect_weightedStateSum_sub_mul_eq`,
  `Papers.arxiv_2111_01594.ctmcExpect_sq_weightedStateSum_sub_eq`: exact `L²`/bilinear
  covariance identities (`\label{eq:L2_equality}`, `draft.tex:1182–1184`).
* `Papers.arxiv_2111_01594.abs_ctmcExpect_sq_weightedStateSum_sub_refinementW_le`,
  `Papers.arxiv_2111_01594.abs_sum_weightedStateSum_refinementW_le`,
  `Papers.arxiv_2111_01594.ctmcExpect_sq_weightedStateSum_sub_le`,
  `Papers.arxiv_2111_01594.ctmcExpect_sq_sup_weightedStateSum_sub_le`,
  `Papers.arxiv_2111_01594.ctmcExpect_sup_weightedStateSum_sub_le`: general `L²` and `L¹`
  covariance expansion and error bounds.
* `Papers.arxiv_2111_01594.randomCachePop_popularity_L2_expansion`,
  `Papers.arxiv_2111_01594.randomCachePop_popularity_L2_le`,
  `Papers.arxiv_2111_01594.randomCachePop_popularity_L2_admissible_le`,
  `Papers.arxiv_2111_01594.randomCachePop_popularity_sup_L2_le`,
  `Papers.arxiv_2111_01594.randomCachePop_popularity_sup_L1_le`,
  `Papers.arxiv_2111_01594.randomCachePop_popularity_example`: `RANDOM(m)` cache popularity
  refinement and accuracy theorems (`draft.tex:1158–1208`).

## Formalization Notes

None (minor typographic `s'` for `s` at `draft.tex:1183` and `m_s = O(1/n)` for `1/m_s = O(1/n)` at
`draft.tex:1162` are clarified in both formulas).
-/

public section

noncomputable section

open Real Set
open scoped BigOperators

namespace Papers.arxiv_2111_01594

/-! ### 1. Request Probabilities, List Popularities, and Supremum-Norm Non-Hilbert Counterexample -/

section PopularityDefs

/-- Normalized object request probability $p_k = \lambda_k / \sum_{k'} \lambda_{k'}$
(Appendix C.2, `draft.tex:1158`). Evaluates to `0` when all rates vanish. -/
def cacheReqProb {n : ℕ} (lam : Fin n → ℝ) (k : Fin n) : ℝ :=
  lam k / ∑ k' : Fin n, lam k'

/-- Definitional expansion of `cacheReqProb`. -/
theorem cacheReqProb_def {n : ℕ} (lam : Fin n → ℝ) (k : Fin n) :
    cacheReqProb lam k = lam k / ∑ k' : Fin n, lam k' := by rfl

/-- Nonnegativity $0 \le p_k$ when all request rates satisfy $\lambda_{k'} \ge 0$. -/
theorem cacheReqProb_nonneg {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ k, 0 ≤ lam k) (k : Fin n) :
    0 ≤ cacheReqProb lam k :=
  div_nonneg (hlam k) (Finset.sum_nonneg fun k' _ ↦ hlam k')

/-- Total normalized request probability bound $\sum_k p_k \le 1$. -/
theorem sum_cacheReqProb_le_one {n : ℕ} (lam : Fin n → ℝ) :
    ∑ k : Fin n, cacheReqProb lam k ≤ 1 := by
  by_cases hsum : ∑ k' : Fin n, lam k' = 0
  · simp [cacheReqProb_def, hsum]
  · simp_rw [cacheReqProb_def, ← Finset.sum_div, div_self hsum]; exact le_rfl

/-- Exact probability normalization $\sum_k p_k = 1$ whenever $\sum_{k'} \lambda_{k'} \ne 0$. -/
theorem sum_cacheReqProb_eq_one {n : ℕ} {lam : Fin n → ℝ}
    (hsum : ∑ k' : Fin n, lam k' ≠ 0) :
    ∑ k : Fin n, cacheReqProb lam k = 1 := by
  simp_rw [cacheReqProb_def, ← Finset.sum_div, div_self hsum]

/-- Pointwise $O(1/n)$ upper bound $p_k \le (\lambda_{\max} / \lambda_{\min}) / n$ under uniform
positive bounds $0 < \lambda_{\min} \le \lambda_{k'} \le \lambda_{\max}$ (`draft.tex:1162`). -/
theorem cacheReqProb_le_of_bounds {n : ℕ} {lam : Fin n → ℝ} {lamMin lamMax : ℝ}
    (hMin : 0 < lamMin) (h_ge : ∀ k, lamMin ≤ lam k) (h_le : ∀ k, lam k ≤ lamMax)
    (k : Fin n) :
    cacheReqProb lam k ≤ (lamMax / lamMin) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos k)
  have hsum_ge : (n : ℝ) * lamMin ≤ ∑ k' : Fin n, lam k' := by
    calc (n : ℝ) * lamMin = ∑ _k' : Fin n, lamMin := by simp
      _ ≤ ∑ k' : Fin n, lam k' := Finset.sum_le_sum fun k' _ ↦ h_ge k'
  have hlamMax : 0 ≤ lamMax := le_trans hMin.le (le_trans (h_ge k) (h_le k))
  rw [cacheReqProb_def]
  calc lam k / ∑ k' : Fin n, lam k'
      ≤ lamMax / ((n : ℝ) * lamMin) :=
        div_le_div₀ hlamMax (h_le k) (mul_pos hn_pos hMin) hsum_ge
    _ = (lamMax / lamMin) / (n : ℝ) := by rw [mul_comm, ← div_div]

/-- Generic weight-contraction linear combination $\sum_{k=1}^n p_k x_{(k, s)}$ at state `s`. -/
def weightedStateSum {n : ℕ} {S : Type*} (p : Fin n → ℝ) (x : Fin n × S → ℝ) (s : S) : ℝ :=
  ∑ k : Fin n, p k * x (k, s)

/-- Definitional expansion of `weightedStateSum`. -/
theorem weightedStateSum_def {n : ℕ} {S : Type*} (p : Fin n → ℝ) (x : Fin n × S → ℝ) (s : S) :
    weightedStateSum p x s = ∑ k : Fin n, p k * x (k, s) := by rfl

/-- Total list popularity $H_s(\mathbf{x}) = \sum_{k=1}^n p_k x_{(k, s)}$ (or mean-field
popularity $\rho_s(t) = \sum_{k=1}^n p_k \phi_{(k, s)}(\mathbf{x}_0, t)$) in cache state `s`
(Appendix C.2, `draft.tex:1158`). -/
def cacheListPopularity {n ℓ : ℕ} (lam : Fin n → ℝ) (x : Fin n × Fin (ℓ + 1) → ℝ)
    (s : Fin (ℓ + 1)) : ℝ :=
  weightedStateSum (cacheReqProb lam) x s

/-- Definitional expansion of `cacheListPopularity`. -/
theorem cacheListPopularity_def {n ℓ : ℕ} (lam : Fin n → ℝ) (x : Fin n × Fin (ℓ + 1) → ℝ)
    (s : Fin (ℓ + 1)) :
    cacheListPopularity lam x s = ∑ k : Fin n, cacheReqProb lam k * x (k, s) := by rfl

/-- Proportionality `cacheListPopularity lam x s = (1 / ∑ k', lam k') * cacheListRequestRate
lam x s` relating the normalized cache popularity to `cacheListRequestRate`. -/
theorem cacheListPopularity_eq_inv_sum_mul_requestRate {n ℓ : ℕ} (lam : Fin n → ℝ)
    (x : Fin n × Fin (ℓ + 1) → ℝ) (s : Fin (ℓ + 1)) :
    cacheListPopularity lam x s =
      (1 / ∑ k' : Fin n, lam k') * cacheListRequestRate lam x s := by
  rw [cacheListPopularity_def, cacheListRequestRate_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cacheReqProb_def]; ring

/-- Counterexample showing that the supremum norm $\|v\|_\infty = \max(|v_0|, |v_1|)$ on
$\mathbb{R}^2$ violates the parallelogram identity, supporting the critique of
`\eqref{eq:L2_inequality}` in Appendix C.2 (`draft.tex:1172–1179`). -/
theorem supNorm_fin2_not_parallelogram :
    let N : (Fin 2 → ℝ) → ℝ := fun v ↦ max |v 0| |v 1|
    let u : Fin 2 → ℝ := ![1, 0]
    let v : Fin 2 → ℝ := ![0, 1]
    N (u + v) ^ 2 + N (u - v) ^ 2 ≠ 2 * (N u ^ 2 + N v ^ 2) := by
  norm_num

end PopularityDefs

/-! ### 2. Weight Contractions and Exact Bilinear / `L²` Identity -/

section WeightContractionsAndIdentities

private theorem interactionWeight_le_ite_add_inv {n : ℕ} (k₁ k₂ : Fin n) :
    interactionWeight k₁ k₂ ≤ (if k₁ = k₂ then (1 : ℝ) else 0) + 1 / (n : ℝ) := by
  rw [interactionWeight_def]
  split_ifs <;> linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]

/-- Contraction bound for pairwise `interactionWeight`: for weights `0 ≤ p k ≤ pMax` with
`∑ k, p k ≤ 1` and `0 ≤ pMax`,
$\sum_{k_1, k_2} p_{k_1} p_{k_2} c^{k_1}_{k_2} \le p_{\max} + \frac{1}{n}$. -/
theorem sum_mul_interactionWeight_le {n : ℕ} {p : Fin n → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hp_sum : ∑ k : Fin n, p k ≤ 1) {pMax : ℝ} (hpMax : 0 ≤ pMax)
    (hp_le : ∀ k, p k ≤ pMax) :
    ∑ k₁ : Fin n, ∑ k₂ : Fin n, p k₁ * p k₂ * interactionWeight k₁ k₂ ≤
      pMax + 1 / (n : ℝ) := by
  calc ∑ k₁ : Fin n, ∑ k₂ : Fin n, p k₁ * p k₂ * interactionWeight k₁ k₂
      ≤ ∑ k₁ : Fin n, ∑ k₂ : Fin n,
          p k₁ * p k₂ * ((if k₁ = k₂ then (1 : ℝ) else 0) + 1 / (n : ℝ)) := by
        refine Finset.sum_le_sum fun k₁ _ ↦ Finset.sum_le_sum fun k₂ _ ↦
          mul_le_mul_of_nonneg_left (interactionWeight_le_ite_add_inv k₁ k₂)
            (mul_nonneg (hp0 k₁) (hp0 k₂))
    _ = (∑ k₁ : Fin n, p k₁ * p k₁) +
          (∑ k₁ : Fin n, p k₁) * (∑ k₂ : Fin n, p k₂) * (1 / (n : ℝ)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        · simp_rw [← Finset.sum_mul]
          rw [Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm, ← Finset.sum_mul]
    _ ≤ (∑ k₁ : Fin n, p k₁ * pMax) + 1 * 1 * (1 / (n : ℝ)) := by
        have hdiag : ∑ k₁ : Fin n, p k₁ * p k₁ ≤ ∑ k₁ : Fin n, p k₁ * pMax :=
          Finset.sum_le_sum fun k₁ _ ↦ mul_le_mul_of_nonneg_left (hp_le k₁) (hp0 k₁)
        have hsum_nn : 0 ≤ ∑ k : Fin n, p k := Finset.sum_nonneg fun k _ ↦ hp0 k
        have hoff : (∑ k₁ : Fin n, p k₁) * (∑ k₂ : Fin n, p k₂) * (1 / (n : ℝ)) ≤
            1 * 1 * (1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hp_sum hp_sum hsum_nn zero_le_one) (by positivity)
        exact add_le_add hdiag hoff
    _ ≤ pMax + 1 / (n : ℝ) := by
        simp_rw [← Finset.sum_mul, one_mul]
        exact add_le_add (mul_le_of_le_one_left hpMax hp_sum) le_rfl

/-- Scaled contraction bound for `interactionWeight k₁ k₂ / n`:
$\sum_{k_1, k_2} p_{k_1} p_{k_2} \frac{c^{k_1}_{k_2}}{n} \le
\frac{p_{\max}}{n} + \frac{1}{n^2}$. -/
theorem sum_mul_interactionWeight_div_le {n : ℕ} {p : Fin n → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hp_sum : ∑ k : Fin n, p k ≤ 1) {pMax : ℝ} (hpMax : 0 ≤ pMax)
    (hp_le : ∀ k, p k ≤ pMax) :
    ∑ k₁ : Fin n, ∑ k₂ : Fin n, p k₁ * p k₂ * (interactionWeight k₁ k₂ / (n : ℝ)) ≤
      pMax / (n : ℝ) + 1 / (n : ℝ) ^ 2 := by
  have heq : (∑ k₁ : Fin n, ∑ k₂ : Fin n, p k₁ * p k₂ * (interactionWeight k₁ k₂ / (n : ℝ))) =
      (1 / (n : ℝ)) * ∑ k₁ : Fin n, ∑ k₂ : Fin n, p k₁ * p k₂ * interactionWeight k₁ k₂ := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq]
  exact (mul_le_mul_of_nonneg_left (sum_mul_interactionWeight_le hp0 hp_sum hpMax hp_le)
    (by positivity)).trans_eq (by ring)

private theorem pMax_div_add_inv_sq_le (n : ℕ) {pMax : ℝ} (hpMax : 0 ≤ pMax) :
    pMax / (n : ℝ) + 1 / (n : ℝ) ^ 2 ≤ pMax + 1 / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hpMax]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have h1 : pMax / (n : ℝ) ≤ pMax := div_le_self hpMax hn1
    have h2 : 1 / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
      have hn0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
      rw [one_div_le_one_div (sq_pos_of_pos hn0) hn0]
      nlinarith
    exact add_le_add h1 h2

/-- Exact bilinear covariance identity for weighted state sums (`\label{eq:L2_equality}`,
`draft.tex:1182–1184`):
$\mathbb{E}[(H_{s_1}(t) - \rho_{s_1}(t))(H_{s_2}(t) - \rho_{s_2}(t))] =
\sum_{k_1, k_2} p_{k_1} p_{k_2} \mathbb{E}[(X_{(k_1, s_1)}(t) - \phi_{(k_1, s_1)}(\mathbf{x}_0, t))
(X_{(k_2, s_2)}(t) - \phi_{(k_2, s_2)}(\mathbf{x}_0, t))]$. -/
theorem ctmcExpect_weightedStateSum_sub_mul_eq {n dMax : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (M : HeterogeneousPopulation n S dMax)
    (p : Fin n → ℝ) (cfg₀ : Fin n → S) (t : ℝ) (s₁ s₂ : S) :
    M.ctmcExpect cfg₀ t (fun cfg ↦
        (weightedStateSum p (binaryState cfg) s₁ -
          weightedStateSum p (M.meanFieldFlow (binaryState cfg₀) t) s₁) *
        (weightedStateSum p (binaryState cfg) s₂ -
          weightedStateSum p (M.meanFieldFlow (binaryState cfg₀) t) s₂)) =
      ∑ k₁ : Fin n, ∑ k₂ : Fin n,
        p k₁ * p k₂ * M.centeredPairCov cfg₀ t (k₁, s₁) (k₂, s₂) := by
  let x₀ := M.meanFieldFlow (binaryState cfg₀) t
  have hprod : ∀ cfg : Fin n → S,
      (weightedStateSum p (binaryState cfg) s₁ - weightedStateSum p x₀ s₁) *
        (weightedStateSum p (binaryState cfg) s₂ - weightedStateSum p x₀ s₂) =
      ∑ k₁ : Fin n, ∑ k₂ : Fin n, (p k₁ * p k₂) *
        ((binaryState cfg (k₁, s₁) - x₀ (k₁, s₁)) *
          (binaryState cfg (k₂, s₂) - x₀ (k₂, s₂))) := fun cfg ↦ by
    simp_rw [weightedStateSum_def, ← Finset.sum_sub_distrib, ← mul_sub, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [show (fun cfg : Fin n → S ↦
      (weightedStateSum p (binaryState cfg) s₁ -
        weightedStateSum p (M.meanFieldFlow (binaryState cfg₀) t) s₁) *
      (weightedStateSum p (binaryState cfg) s₂ -
        weightedStateSum p (M.meanFieldFlow (binaryState cfg₀) t) s₂)) =
      fun cfg ↦ ∑ k₁ : Fin n, ∑ k₂ : Fin n, (p k₁ * p k₂) *
        ((binaryState cfg (k₁, s₁) - x₀ (k₁, s₁)) *
          (binaryState cfg (k₂, s₂) - x₀ (k₂, s₂))) from funext hprod]
  simp_rw [ce_ctmcExpect_sum]
  refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [M.centeredPairCov_def, HeterogeneousPopulation.ctmcExpect_eq_sum_transitionProb,
    HeterogeneousPopulation.ctmcExpect_eq_sum_transitionProb, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact $L^2$ identity `\label{eq:L2_equality}` (`draft.tex:1182–1184`, `s₁ = s₂ = s`):
$\mathbb{E}[(H_s(t) - \rho_s(t))^2] =
\sum_{k_1, k_2} p_{k_1} p_{k_2} \mathbb{E}[(X_{(k_1, s)}(t) - \phi_{(k_1, s)}(\mathbf{x}_0, t))
(X_{(k_2, s)}(t) - \phi_{(k_2, s)}(\mathbf{x}_0, t))]$. -/
theorem ctmcExpect_sq_weightedStateSum_sub_eq {n dMax : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (M : HeterogeneousPopulation n S dMax)
    (p : Fin n → ℝ) (cfg₀ : Fin n → S) (t : ℝ) (s : S) :
    M.ctmcExpect cfg₀ t (fun cfg ↦
        (weightedStateSum p (binaryState cfg) s -
          weightedStateSum p (M.meanFieldFlow (binaryState cfg₀) t) s) ^ 2) =
      ∑ k₁ : Fin n, ∑ k₂ : Fin n,
        p k₁ * p k₂ * M.centeredPairCov cfg₀ t (k₁, s) (k₂, s) := by
  simp_rw [sq]
  exact ctmcExpect_weightedStateSum_sub_mul_eq M p cfg₀ t s s

end WeightContractionsAndIdentities

/-! ### 3. General Weighted `L²` Expansion, `L²` Accuracy, and Supremum `L¹` Bounds -/

section GeneralWeightedCovariance

private theorem ctmcExpect_abs_le_sqrt_ctmcExpect_sq {n dMax : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (M : HeterogeneousPopulation n S dMax)
    (cfg₀ : Fin n → S) {t : ℝ} (ht : 0 ≤ t) (g : (Fin n → S) → ℝ) :
    M.ctmcExpect cfg₀ t (fun cfg ↦ |g cfg|) ≤
      Real.sqrt (M.ctmcExpect cfg₀ t (fun cfg ↦ g cfg ^ 2)) := by
  have hp : ∀ cfg, 0 ≤ M.transitionProb cfg₀ t cfg := M.transitionProb_nonneg cfg₀ ht
  have h1 : M.ctmcExpect cfg₀ t (fun cfg ↦ |g cfg|) =
      ∑ cfg : Fin n → S, Real.sqrt (M.transitionProb cfg₀ t cfg) *
        (Real.sqrt (M.transitionProb cfg₀ t cfg) * |g cfg|) := by
    rw [M.ctmcExpect_eq_sum_transitionProb]
    refine Finset.sum_congr rfl fun cfg _ ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hp cfg)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → S))
    (fun cfg ↦ Real.sqrt (M.transitionProb cfg₀ t cfg))
    (fun cfg ↦ Real.sqrt (M.transitionProb cfg₀ t cfg) * |g cfg|)
  have hs1 : (∑ cfg : Fin n → S, Real.sqrt (M.transitionProb cfg₀ t cfg) ^ 2) = 1 := by
    simp_rw [Real.sq_sqrt (hp _)]
    exact M.sum_transitionProb_eq_one cfg₀ ht
  have hs2 : (∑ cfg : Fin n → S, (Real.sqrt (M.transitionProb cfg₀ t cfg) * |g cfg|) ^ 2) =
      M.ctmcExpect cfg₀ t (fun cfg ↦ g cfg ^ 2) := by
    rw [M.ctmcExpect_eq_sum_transitionProb]
    refine Finset.sum_congr rfl fun cfg _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hp cfg), sq_abs]
  rw [h1]
  have hsq : (∑ cfg : Fin n → S, Real.sqrt (M.transitionProb cfg₀ t cfg) *
      (Real.sqrt (M.transitionProb cfg₀ t cfg) * |g cfg|)) ^ 2 ≤
      M.ctmcExpect cfg₀ t (fun cfg ↦ g cfg ^ 2) := by
    rw [hs1, hs2, one_mul] at hcs; exact hcs
  have hnn : 0 ≤ ∑ cfg : Fin n → S, Real.sqrt (M.transitionProb cfg₀ t cfg) *
      (Real.sqrt (M.transitionProb cfg₀ t cfg) * |g cfg|) :=
    Finset.sum_nonneg fun cfg _ ↦
      mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
  simpa [Real.sqrt_sq hnn] using Real.sqrt_le_sqrt hsq

/-- $O(p_{\max} / n + 1 / n^2)$ expansion of $\mathbb{E}[(H_s(t) - \rho_s(t))^2]$ around the
weighted covariance refinement term $\sum_{k_1, k_2} p_{k_1} p_{k_2} w_{(k_1, s), (k_2, s)}$
(`draft.tex:1206`). -/
theorem abs_ctmcExpect_sq_weightedStateSum_sub_refinementW_le {n dMax : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) {p : Fin n → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hp_sum : ∑ k : Fin n, p k ≤ 1) {pMax : ℝ} (hpMax : 0 ≤ pMax)
    (hp_le : ∀ k, p k ≤ pMax) (cfg₀ : Fin n → S) {t : ℝ} (ht : 0 ≤ t) (s : S) :
    |M.ctmcExpect cfg₀ t (fun cfg ↦
        (weightedStateSum p (binaryState cfg) s -
          weightedStateSum p (M.meanFieldFlow (binaryState cfg₀) t) s) ^ 2) -
      ∑ k₁ : Fin n, ∑ k₂ : Fin n,
        p k₁ * p k₂ * M.refinementW (binaryState cfg₀) t (k₁, s) (k₂, s)| ≤
      pairCovErrorConst (Fintype.card S) dMax rBar t * (pMax / (n : ℝ) + 1 / (n : ℝ) ^ 2) := by
  have hrBar := hM.rBar_nonneg
  have hC := pairCovErrorConst_nonneg (Fintype.card S) dMax hrBar t
  rw [ctmcExpect_sq_weightedStateSum_sub_eq M p cfg₀ t s, ← Finset.sum_sub_distrib]
  calc |∑ k₁ : Fin n,
          (∑ k₂ : Fin n, p k₁ * p k₂ * M.centeredPairCov cfg₀ t (k₁, s) (k₂, s) -
            ∑ k₂ : Fin n, p k₁ * p k₂ * M.refinementW (binaryState cfg₀) t (k₁, s) (k₂, s))|
      ≤ ∑ k₁ : Fin n, ∑ k₂ : Fin n,
          |p k₁ * p k₂ * (M.centeredPairCov cfg₀ t (k₁, s) (k₂, s) -
            M.refinementW (binaryState cfg₀) t (k₁, s) (k₂, s))| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k₁ _ ↦ ?_)
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k₂ _ ↦ ?_)
        rw [← mul_sub]
    _ ≤ ∑ k₁ : Fin n, ∑ k₂ : Fin n,
          p k₁ * p k₂ *
            (pairCovErrorConst (Fintype.card S) dMax rBar t *
              (interactionWeight k₁ k₂ / (n : ℝ))) := by
        refine Finset.sum_le_sum fun k₁ _ ↦ Finset.sum_le_sum fun k₂ _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (mul_nonneg (hp0 k₁) (hp0 k₂))]
        exact mul_le_mul_of_nonneg_left
          (M.abs_centeredPairCov_sub_refinementW_le hM cfg₀ ht k₁ k₂ s s)
          (mul_nonneg (hp0 k₁) (hp0 k₂))
    _ = pairCovErrorConst (Fintype.card S) dMax rBar t *
          ∑ k₁ : Fin n, ∑ k₂ : Fin n,
            p k₁ * p k₂ * (interactionWeight k₁ k₂ / (n : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ pairCovErrorConst (Fintype.card S) dMax rBar t * (pMax / (n : ℝ) + 1 / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (sum_mul_interactionWeight_div_le hp0 hp_sum hpMax hp_le) hC

/-- $O(p_{\max} + 1 / n)$ bound on the weighted refinement covariance sum
$\sum_{k_1, k_2} p_{k_1} p_{k_2} w_{(k_1, s), (k_2, s)}$ (`draft.tex:1206`). -/
theorem abs_sum_weightedStateSum_refinementW_le {n dMax : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) {p : Fin n → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hp_sum : ∑ k : Fin n, p k ≤ 1) {pMax : ℝ} (hpMax : 0 ≤ pMax)
    (hp_le : ∀ k, p k ≤ pMax) (cfg₀ : Fin n → S) {t : ℝ} (ht : 0 ≤ t) (s : S) :
    |∑ k₁ : Fin n, ∑ k₂ : Fin n,
        p k₁ * p k₂ * M.refinementW (binaryState cfg₀) t (k₁, s) (k₂, s)| ≤
      refinementWConst (Fintype.card S) dMax rBar t * (pMax + 1 / (n : ℝ)) := by
  have hrBar := hM.rBar_nonneg
  have hW := refinementWConst_nonneg (Fintype.card S) dMax hrBar t
  have hx₀ := binaryState_mem_simplexHull cfg₀
  calc |∑ k₁ : Fin n, ∑ k₂ : Fin n,
          p k₁ * p k₂ * M.refinementW (binaryState cfg₀) t (k₁, s) (k₂, s)|
      ≤ ∑ k₁ : Fin n, ∑ k₂ : Fin n,
          |p k₁ * p k₂ * M.refinementW (binaryState cfg₀) t (k₁, s) (k₂, s)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ k₁ : Fin n, ∑ k₂ : Fin n,
          p k₁ * p k₂ *
            (refinementWConst (Fintype.card S) dMax rBar t * interactionWeight k₁ k₂) := by
        refine Finset.sum_le_sum fun k₁ _ ↦ Finset.sum_le_sum fun k₂ _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (mul_nonneg (hp0 k₁) (hp0 k₂))]
        exact mul_le_mul_of_nonneg_left
          (M.abs_refinementW_le hM hrBar hx₀ ht k₁ k₂ s s) (mul_nonneg (hp0 k₁) (hp0 k₂))
    _ = refinementWConst (Fintype.card S) dMax rBar t *
          ∑ k₁ : Fin n, ∑ k₂ : Fin n, p k₁ * p k₂ * interactionWeight k₁ k₂ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ refinementWConst (Fintype.card S) dMax rBar t * (pMax + 1 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_mul_interactionWeight_le hp0 hp_sum hpMax hp_le) hW

/-- Pointwise $O(p_{\max} + 1 / n)$ $L^2$ error bound for weighted state sums
(`draft.tex:1160–1165, 1206`). -/
theorem ctmcExpect_sq_weightedStateSum_sub_le {n dMax : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) {p : Fin n → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hp_sum : ∑ k : Fin n, p k ≤ 1) {pMax : ℝ} (hpMax : 0 ≤ pMax)
    (hp_le : ∀ k, p k ≤ pMax) (cfg₀ : Fin n → S) {t : ℝ} (ht : 0 ≤ t) (s : S) :
    M.ctmcExpect cfg₀ t (fun cfg ↦
        (weightedStateSum p (binaryState cfg) s -
          weightedStateSum p (M.meanFieldFlow (binaryState cfg₀) t) s) ^ 2) ≤
      (pairCovErrorConst (Fintype.card S) dMax rBar t +
        refinementWConst (Fintype.card S) dMax rBar t) * (pMax + 1 / (n : ℝ)) := by
  have hrBar := hM.rBar_nonneg
  have hC := pairCovErrorConst_nonneg (Fintype.card S) dMax hrBar t
  have h1 := abs_ctmcExpect_sq_weightedStateSum_sub_refinementW_le M hM hp0 hp_sum hpMax hp_le
    cfg₀ ht s
  have h2 := abs_sum_weightedStateSum_refinementW_le M hM hp0 hp_sum hpMax hp_le cfg₀ ht s
  have hle : M.ctmcExpect cfg₀ t (fun cfg ↦
        (weightedStateSum p (binaryState cfg) s -
          weightedStateSum p (M.meanFieldFlow (binaryState cfg₀) t) s) ^ 2) ≤
      pairCovErrorConst (Fintype.card S) dMax rBar t * (pMax / (n : ℝ) + 1 / (n : ℝ) ^ 2) +
        refinementWConst (Fintype.card S) dMax rBar t * (pMax + 1 / (n : ℝ)) := by
    have := (abs_sub_le_iff.mp h1).1
    have := (le_abs_self _).trans h2
    linarith
  exact hle.trans (by
    have hmul := mul_le_mul_of_nonneg_left (pMax_div_add_inv_sq_le n hpMax) hC
    linarith)

/-- Supremum-norm $L^2$ error bound $\mathbb{E}[\sup_s |H_s(t) - \rho_s(t)|^2] \le
|\mathcal{S}| \cdot C \cdot (p_{\max} + 1/n)$ on any nonempty finite state space `S`
(`draft.tex:1160–1165, 1178`). -/
theorem ctmcExpect_sq_sup_weightedStateSum_sub_le {n dMax : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S] (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) {p : Fin n → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hp_sum : ∑ k : Fin n, p k ≤ 1) {pMax : ℝ} (hpMax : 0 ≤ pMax)
    (hp_le : ∀ k, p k ≤ pMax) (cfg₀ : Fin n → S) {t : ℝ} (ht : 0 ≤ t) :
    M.ctmcExpect cfg₀ t (fun cfg ↦
        (Finset.univ.sup' Finset.univ_nonempty fun s : S ↦
          |weightedStateSum p (binaryState cfg) s -
            weightedStateSum p (M.meanFieldFlow (binaryState cfg₀) t) s|) ^ 2) ≤
      (Fintype.card S : ℝ) *
        (pairCovErrorConst (Fintype.card S) dMax rBar t +
          refinementWConst (Fintype.card S) dMax rBar t) * (pMax + 1 / (n : ℝ)) := by
  have hpt_le : ∀ cfg : Fin n → S,
      (Finset.univ.sup' Finset.univ_nonempty fun s : S ↦
        |weightedStateSum p (binaryState cfg) s -
          weightedStateSum p (M.meanFieldFlow (binaryState cfg₀) t) s|) ^ 2 ≤
      ∑ s : S,
        (weightedStateSum p (binaryState cfg) s -
          weightedStateSum p (M.meanFieldFlow (binaryState cfg₀) t) s) ^ 2 := fun cfg ↦ by
    obtain ⟨s₀, _, hs₀⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty fun s : S ↦
      |weightedStateSum p (binaryState cfg) s -
        weightedStateSum p (M.meanFieldFlow (binaryState cfg₀) t) s|
    rw [hs₀, sq_abs]
    exact Finset.single_le_sum (fun s _ ↦ sq_nonneg (weightedStateSum p (binaryState cfg) s -
      weightedStateSum p (M.meanFieldFlow (binaryState cfg₀) t) s)) (Finset.mem_univ s₀)
  calc M.ctmcExpect cfg₀ t (fun cfg ↦
        (Finset.univ.sup' Finset.univ_nonempty fun s : S ↦
          |weightedStateSum p (binaryState cfg) s -
            weightedStateSum p (M.meanFieldFlow (binaryState cfg₀) t) s|) ^ 2)
      ≤ M.ctmcExpect cfg₀ t (fun cfg ↦ ∑ s : S,
          (weightedStateSum p (binaryState cfg) s -
            weightedStateSum p (M.meanFieldFlow (binaryState cfg₀) t) s) ^ 2) :=
        ce_ctmcExpect_le_ctmcExpect M cfg₀ ht hpt_le
    _ = ∑ s : S, M.ctmcExpect cfg₀ t (fun cfg ↦
          (weightedStateSum p (binaryState cfg) s -
            weightedStateSum p (M.meanFieldFlow (binaryState cfg₀) t) s) ^ 2) :=
        ce_ctmcExpect_sum M cfg₀ t Finset.univ _
    _ ≤ ∑ _s : S,
          (pairCovErrorConst (Fintype.card S) dMax rBar t +
            refinementWConst (Fintype.card S) dMax rBar t) * (pMax + 1 / (n : ℝ)) :=
        Finset.sum_le_sum fun s _ ↦
          ctmcExpect_sq_weightedStateSum_sub_le M hM hp0 hp_sum hpMax hp_le cfg₀ ht s
    _ = (Fintype.card S : ℝ) *
          (pairCovErrorConst (Fintype.card S) dMax rBar t +
            refinementWConst (Fintype.card S) dMax rBar t) * (pMax + 1 / (n : ℝ)) := by
        simp [mul_assoc]

/-- Supremum-norm $L^1$ error bound $\mathbb{E}[\sup_s |H_s(t) - \rho_s(t)|] \le
\sqrt{|\mathcal{S}| \cdot C \cdot (p_{\max} + 1/n)}$ via Cauchy–Schwarz (`draft.tex:1166–1168`). -/
theorem ctmcExpect_sup_weightedStateSum_sub_le {n dMax : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S] (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) {p : Fin n → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hp_sum : ∑ k : Fin n, p k ≤ 1) {pMax : ℝ} (hpMax : 0 ≤ pMax)
    (hp_le : ∀ k, p k ≤ pMax) (cfg₀ : Fin n → S) {t : ℝ} (ht : 0 ≤ t) :
    M.ctmcExpect cfg₀ t (fun cfg ↦
        Finset.univ.sup' Finset.univ_nonempty fun s : S ↦
          |weightedStateSum p (binaryState cfg) s -
            weightedStateSum p (M.meanFieldFlow (binaryState cfg₀) t) s|) ≤
      Real.sqrt ((Fintype.card S : ℝ) *
        (pairCovErrorConst (Fintype.card S) dMax rBar t +
          refinementWConst (Fintype.card S) dMax rBar t) * (pMax + 1 / (n : ℝ))) := by
  have hnn : ∀ cfg : Fin n → S,
      0 ≤ Finset.univ.sup' Finset.univ_nonempty fun s : S ↦
        |weightedStateSum p (binaryState cfg) s -
          weightedStateSum p (M.meanFieldFlow (binaryState cfg₀) t) s| := fun cfg ↦ by
    obtain ⟨s₀, _, hs₀⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty fun s : S ↦
      |weightedStateSum p (binaryState cfg) s -
        weightedStateSum p (M.meanFieldFlow (binaryState cfg₀) t) s|
    rw [hs₀]; exact abs_nonneg _
  have heq : M.ctmcExpect cfg₀ t (fun cfg ↦
        Finset.univ.sup' Finset.univ_nonempty fun s : S ↦
          |weightedStateSum p (binaryState cfg) s -
            weightedStateSum p (M.meanFieldFlow (binaryState cfg₀) t) s|) =
      M.ctmcExpect cfg₀ t (fun cfg ↦
        |(Finset.univ.sup' Finset.univ_nonempty fun s : S ↦
          |weightedStateSum p (binaryState cfg) s -
            weightedStateSum p (M.meanFieldFlow (binaryState cfg₀) t) s|)|) := by
    refine congrArg (M.ctmcExpect cfg₀ t) (funext fun cfg ↦ (abs_of_nonneg (hnn cfg)).symm)
  rw [heq]
  exact (ctmcExpect_abs_le_sqrt_ctmcExpect_sq M cfg₀ ht _).trans (Real.sqrt_le_sqrt
    (ctmcExpect_sq_sup_weightedStateSum_sub_le M hM hp0 hp_sum hpMax hp_le cfg₀ ht))

end GeneralWeightedCovariance

/-! ### 4. Specializations to `RANDOM(m)` Cache List Popularities (Appendix C.2) -/

section RandomCachePopularity

/-- Exact $O(1/n^2)$ second-order expansion and $O(1/n)$ refinement bound for the cache-list
popularity `cacheListPopularity lam` (`\label{eq:L2_equality}` & `draft.tex:1206`) in `RANDOM(m)`
under bounded request rates $0 < \lambda_{\min} \le \lambda_k \le \lambda_{\max}$ and linear list
capacities $m_j \ge c_{\min} n$. -/
theorem randomCachePop_popularity_L2_expansion {n ℓ : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) {m : Fin ℓ → ℕ} {lamMin lamMax cMin : ℝ}
    (hMin : 0 < lamMin) (hlamMax : 0 ≤ lamMax) (hlam_ge : ∀ k, lamMin ≤ lam k)
    (hlam_le : ∀ k, lam k ≤ lamMax) (hcMin : 0 < cMin)
    (hm_ge : ∀ j : Fin ℓ, cMin * (n : ℝ) ≤ (m j : ℝ))
    (cfg₀ : Fin n → Fin (ℓ + 1)) {t : ℝ} (ht : 0 ≤ t) (s : Fin (ℓ + 1)) :
    (randomCachePop lam hlam m).ctmcExpect cfg₀ t (fun cfg ↦
        (cacheListPopularity lam (binaryState cfg) s -
          cacheListPopularity lam
            ((randomCachePop lam hlam m).meanFieldFlow (binaryState cfg₀) t) s) ^ 2) =
      (∑ k₁ : Fin n, ∑ k₂ : Fin n, cacheReqProb lam k₁ * cacheReqProb lam k₂ *
        (randomCachePop lam hlam m).centeredPairCov cfg₀ t (k₁, s) (k₂, s)) ∧
    |(randomCachePop lam hlam m).ctmcExpect cfg₀ t (fun cfg ↦
        (cacheListPopularity lam (binaryState cfg) s -
          cacheListPopularity lam
            ((randomCachePop lam hlam m).meanFieldFlow (binaryState cfg₀) t) s) ^ 2) -
      ∑ k₁ : Fin n, ∑ k₂ : Fin n, cacheReqProb lam k₁ * cacheReqProb lam k₂ *
        (randomCachePop lam hlam m).refinementW (binaryState cfg₀) t (k₁, s) (k₂, s)| ≤
      pairCovErrorConst (ℓ + 1) 2 (lamMax / cMin) t *
        (((lamMax / lamMin) + 1) / (n : ℝ) ^ 2) ∧
    |∑ k₁ : Fin n, ∑ k₂ : Fin n, cacheReqProb lam k₁ * cacheReqProb lam k₂ *
        (randomCachePop lam hlam m).refinementW (binaryState cfg₀) t (k₁, s) (k₂, s)| ≤
      refinementWConst (ℓ + 1) 2 (lamMax / cMin) t *
        (((lamMax / lamMin) + 1) / (n : ℝ)) := by
  have hM := isRateBounded_randomCachePop hlam hlamMax hcMin hlam_le hm_ge
  let pMax : ℝ := (lamMax / lamMin) / (n : ℝ)
  have hpMax : 0 ≤ pMax := div_nonneg (div_nonneg hlamMax hMin.le) (Nat.cast_nonneg _)
  have hp0 : ∀ k, 0 ≤ cacheReqProb lam k := cacheReqProb_nonneg hlam
  have hpsum := sum_cacheReqProb_le_one lam
  have hple : ∀ k, cacheReqProb lam k ≤ pMax := cacheReqProb_le_of_bounds hMin hlam_ge hlam_le
  have h1 := ctmcExpect_sq_weightedStateSum_sub_eq (randomCachePop lam hlam m)
    (cacheReqProb lam) cfg₀ t s
  have h2 := abs_ctmcExpect_sq_weightedStateSum_sub_refinementW_le (randomCachePop lam hlam m)
    hM hp0 hpsum hpMax hple cfg₀ ht s
  have h3 := abs_sum_weightedStateSum_refinementW_le (randomCachePop lam hlam m)
    hM hp0 hpsum hpMax hple cfg₀ ht s
  simp only [Fintype.card_fin] at h2 h3
  refine ⟨h1, h2.trans_eq ?_, h3.trans_eq ?_⟩ <;> [dsimp [pMax]; dsimp [pMax]] <;> ring

/-- Pointwise $O(p_{\max} + 1/n)$ $L^2$ accuracy bound for `cacheListPopularity` in `RANDOM(m)`
(`draft.tex:1160–1165`). -/
theorem randomCachePop_popularity_L2_le {n ℓ : ℕ} {lam : Fin n → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    {m : Fin ℓ → ℕ} {lamMax cMin : ℝ} (hlamMax : 0 ≤ lamMax) (hcMin : 0 < cMin)
    (hlam_le : ∀ k, lam k ≤ lamMax) (hm_ge : ∀ j : Fin ℓ, cMin * (n : ℝ) ≤ (m j : ℝ))
    {pMax : ℝ} (hpMax : 0 ≤ pMax) (hp_le : ∀ k, cacheReqProb lam k ≤ pMax)
    (cfg₀ : Fin n → Fin (ℓ + 1)) {t : ℝ} (ht : 0 ≤ t) (s : Fin (ℓ + 1)) :
    (randomCachePop lam hlam m).ctmcExpect cfg₀ t (fun cfg ↦
        (cacheListPopularity lam (binaryState cfg) s -
          cacheListPopularity lam
            ((randomCachePop lam hlam m).meanFieldFlow (binaryState cfg₀) t) s) ^ 2) ≤
      (pairCovErrorConst (ℓ + 1) 2 (lamMax / cMin) t +
        refinementWConst (ℓ + 1) 2 (lamMax / cMin) t) * (pMax + 1 / (n : ℝ)) := by
  have h := ctmcExpect_sq_weightedStateSum_sub_le (randomCachePop lam hlam m)
    (isRateBounded_randomCachePop hlam hlamMax hcMin hlam_le hm_ge)
    (cacheReqProb_nonneg hlam) (sum_cacheReqProb_le_one lam) hpMax hp_le cfg₀ ht s
  rw [Fintype.card_fin] at h
  exact h

/-- Gast and Van Houdt (2015) Theorem 6 `L²` bound $O(\max_k p_k + \max_j (1 / m_j))$ on any
admissible `RANDOM(m)` cache configuration (`0 < ℓ`, `∀ j, 0 < m j`, `draft.tex:1160`). -/
theorem randomCachePop_popularity_L2_admissible_le {n ℓ : ℕ} (hℓ : 0 < ℓ)
    {lam : Fin n → ℝ} (hlam : ∀ k, 0 ≤ lam k) {m : Fin ℓ → ℕ}
    (hm_pos : ∀ j : Fin ℓ, 0 < m j) {lamMax cMin : ℝ} (hlamMax : 0 ≤ lamMax) (hcMin : 0 < cMin)
    (hlam_le : ∀ k, lam k ≤ lamMax) (hm_ge : ∀ j : Fin ℓ, cMin * (n : ℝ) ≤ (m j : ℝ))
    {pMax : ℝ} (hpMax : 0 ≤ pMax) (hp_le : ∀ k, cacheReqProb lam k ≤ pMax)
    {cfg₀ : Fin n → Fin (ℓ + 1)} (hadm : IsCacheAdmissible m cfg₀) {t : ℝ} (ht : 0 ≤ t)
    (s : Fin (ℓ + 1)) :
    have : Nonempty (Fin ℓ) := Fin.pos_iff_nonempty.mp hℓ
    (randomCachePop lam hlam m).ctmcExpect cfg₀ t (fun cfg ↦
        (cacheListPopularity lam (binaryState cfg) s -
          cacheListPopularity lam
            ((randomCachePop lam hlam m).meanFieldFlow (binaryState cfg₀) t) s) ^ 2) ≤
      (pairCovErrorConst (ℓ + 1) 2 (lamMax / cMin) t +
        refinementWConst (ℓ + 1) 2 (lamMax / cMin) t) *
        (pMax + Finset.univ.sup' Finset.univ_nonempty fun j : Fin ℓ ↦ 1 / (m j : ℝ)) := by
  have : Nonempty (Fin ℓ) := Fin.pos_iff_nonempty.mp hℓ
  have hbase := randomCachePop_popularity_L2_le hlam hlamMax hcMin hlam_le hm_ge hpMax hp_le
    cfg₀ ht s
  have hj₀ : Fin ℓ := ⟨0, hℓ⟩
  have hm_le_n : m hj₀ ≤ n := by
    have hsum := sum_le_of_isCacheAdmissible hadm
    exact le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ hj₀)) hsum
  have hinv_le : 1 / (n : ℝ) ≤
      Finset.univ.sup' Finset.univ_nonempty fun j : Fin ℓ ↦ 1 / (m j : ℝ) := by
    have hm0 : (0 : ℝ) < (m hj₀ : ℝ) := Nat.cast_pos.mpr (hm_pos hj₀)
    have hmn : (m hj₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hm_le_n
    refine le_trans (one_div_le_one_div_of_le hm0 hmn) ?_
    exact Finset.le_sup' (fun j : Fin ℓ ↦ 1 / (m j : ℝ)) (Finset.mem_univ hj₀)
  have hC : 0 ≤ pairCovErrorConst (ℓ + 1) 2 (lamMax / cMin) t +
      refinementWConst (ℓ + 1) 2 (lamMax / cMin) t := by
    have hrBar : 0 ≤ lamMax / cMin := div_nonneg hlamMax hcMin.le
    exact add_nonneg (pairCovErrorConst_nonneg (ℓ + 1) 2 hrBar t)
      (refinementWConst_nonneg (ℓ + 1) 2 hrBar t)
  exact hbase.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hinv_le) hC)

/-- Supremum-norm $O(1/n)$ $L^2$ bound for `cacheListPopularity` in `RANDOM(m)` under bounded
positive rates $0 < \lambda_{\min} \le \lambda_k \le \lambda_{\max}$ and linear list capacities
$m_j \ge c_{\min} n$ (`draft.tex:1162–1165, 1178`). -/
theorem randomCachePop_popularity_sup_L2_le {n ℓ : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) {m : Fin ℓ → ℕ} {lamMin lamMax cMin : ℝ}
    (hMin : 0 < lamMin) (hlamMax : 0 ≤ lamMax) (hlam_ge : ∀ k, lamMin ≤ lam k)
    (hlam_le : ∀ k, lam k ≤ lamMax) (hcMin : 0 < cMin)
    (hm_ge : ∀ j : Fin ℓ, cMin * (n : ℝ) ≤ (m j : ℝ))
    (cfg₀ : Fin n → Fin (ℓ + 1)) {t : ℝ} (ht : 0 ≤ t) :
    (randomCachePop lam hlam m).ctmcExpect cfg₀ t (fun cfg ↦
        (Finset.univ.sup' Finset.univ_nonempty fun s : Fin (ℓ + 1) ↦
          |cacheListPopularity lam (binaryState cfg) s -
            cacheListPopularity lam
              ((randomCachePop lam hlam m).meanFieldFlow (binaryState cfg₀) t) s|) ^ 2) ≤
      ((ℓ + 1 : ℕ) : ℝ) *
        (pairCovErrorConst (ℓ + 1) 2 (lamMax / cMin) t +
          refinementWConst (ℓ + 1) 2 (lamMax / cMin) t) *
        (((lamMax / lamMin) + 1) / (n : ℝ)) := by
  have h := ctmcExpect_sq_sup_weightedStateSum_sub_le (randomCachePop lam hlam m)
    (isRateBounded_randomCachePop hlam hlamMax hcMin hlam_le hm_ge)
    (cacheReqProb_nonneg hlam) (sum_cacheReqProb_le_one lam)
    (div_nonneg (div_nonneg hlamMax hMin.le) (Nat.cast_nonneg n))
    (cacheReqProb_le_of_bounds hMin hlam_ge hlam_le) cfg₀ ht
  rw [Fintype.card_fin] at h
  exact h.trans_eq (by ring)

/-- Supremum-norm $O(1/\sqrt{n})$ $L^1$ bound for `cacheListPopularity` in `RANDOM(m)` via
Cauchy–Schwarz (`draft.tex:1166–1168`). -/
theorem randomCachePop_popularity_sup_L1_le {n ℓ : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) {m : Fin ℓ → ℕ} {lamMin lamMax cMin : ℝ}
    (hMin : 0 < lamMin) (hlamMax : 0 ≤ lamMax) (hlam_ge : ∀ k, lamMin ≤ lam k)
    (hlam_le : ∀ k, lam k ≤ lamMax) (hcMin : 0 < cMin)
    (hm_ge : ∀ j : Fin ℓ, cMin * (n : ℝ) ≤ (m j : ℝ))
    (cfg₀ : Fin n → Fin (ℓ + 1)) {t : ℝ} (ht : 0 ≤ t) :
    (randomCachePop lam hlam m).ctmcExpect cfg₀ t (fun cfg ↦
        Finset.univ.sup' Finset.univ_nonempty fun s : Fin (ℓ + 1) ↦
          |cacheListPopularity lam (binaryState cfg) s -
            cacheListPopularity lam
              ((randomCachePop lam hlam m).meanFieldFlow (binaryState cfg₀) t) s|) ≤
      Real.sqrt (((ℓ + 1 : ℕ) : ℝ) *
        (pairCovErrorConst (ℓ + 1) 2 (lamMax / cMin) t +
          refinementWConst (ℓ + 1) 2 (lamMax / cMin) t) *
        (((lamMax / lamMin) + 1) / (n : ℝ))) := by
  have h := ctmcExpect_sup_weightedStateSum_sub_le (randomCachePop lam hlam m)
    (isRateBounded_randomCachePop hlam hlamMax hcMin hlam_le hm_ge)
    (cacheReqProb_nonneg hlam) (sum_cacheReqProb_le_one lam)
    (div_nonneg (div_nonneg hlamMax hMin.le) (Nat.cast_nonneg n))
    (cacheReqProb_le_of_bounds hMin hlam_ge hlam_le) cfg₀ ht
  rw [Fintype.card_fin] at h
  exact h.trans_eq (by rw [show ((lamMax / lamMin) / (n : ℝ) + 1 / (n : ℝ)) =
    ((lamMax / lamMin) + 1) / (n : ℝ) by ring])

/-- Concrete non-degenerate heterogeneous witness (`n = 4`, `lam = ![1, 1/2, 1/3, 1/4]`,
`m = ![2]`, `cfg₀ = ![1, 1, 0, 0]`) verifying that `cacheReqProb lam` sums to `1`, has distinct
object probabilities, satisfies `IsCacheAdmissible m cfg₀`, and satisfies all Appendix C.2
expansion, `L²`, and `L¹` bounds simultaneously for all `t ≥ 0`. -/
theorem randomCachePop_popularity_example :
    let lam : Fin 4 → ℝ := ![1, 1 / 2, 1 / 3, 1 / 4]
    let m : Fin 1 → ℕ := ![2]
    let cfg₀ : Fin 4 → Fin 2 := ![1, 1, 0, 0]
    ∃ hlam : ∀ k, 0 ≤ lam k,
      (∑ k : Fin 4, cacheReqProb lam k = 1) ∧
      cacheReqProb lam 0 ≠ cacheReqProb lam 1 ∧
      IsCacheAdmissible m cfg₀ ∧
      (∀ (s : Fin 2) {t : ℝ}, 0 ≤ t →
        |(randomCachePop lam hlam m).ctmcExpect cfg₀ t (fun cfg ↦
            (cacheListPopularity lam (binaryState cfg) s -
              cacheListPopularity lam
                ((randomCachePop lam hlam m).meanFieldFlow (binaryState cfg₀) t) s) ^ 2) -
          ∑ k₁ : Fin 4, ∑ k₂ : Fin 4, cacheReqProb lam k₁ * cacheReqProb lam k₂ *
            (randomCachePop lam hlam m).refinementW (binaryState cfg₀) t (k₁, s) (k₂, s)| ≤
          pairCovErrorConst 2 2 2 t * ((5 : ℝ) / 16)) ∧
      (∀ {t : ℝ}, 0 ≤ t →
        (randomCachePop lam hlam m).ctmcExpect cfg₀ t (fun cfg ↦
            Finset.univ.sup' Finset.univ_nonempty fun s : Fin 2 ↦
              |cacheListPopularity lam (binaryState cfg) s -
                cacheListPopularity lam
                  ((randomCachePop lam hlam m).meanFieldFlow (binaryState cfg₀) t) s|) ≤
          Real.sqrt (2 * (pairCovErrorConst 2 2 2 t + refinementWConst 2 2 2 t) *
            ((5 : ℝ) / 4))) := by
  intro lam m cfg₀
  have hlam : ∀ k, 0 ≤ lam k := fun k ↦ by fin_cases k <;> norm_num [lam]
  have hlam_ge : ∀ k, (1 / 4 : ℝ) ≤ lam k := fun k ↦ by fin_cases k <;> norm_num [lam]
  have hlam_le : ∀ k, lam k ≤ (1 : ℝ) := fun k ↦ by fin_cases k <;> norm_num [lam]
  have hm_ge : ∀ j : Fin 1, (1 / 2 : ℝ) * (4 : ℝ) ≤ (m j : ℝ) := fun j ↦ by
    fin_cases j; norm_num [m]
  have hsum : ∑ k : Fin 4, lam k = (25 / 12 : ℝ) := by
    rw [Fin.sum_univ_four]
    norm_num [lam]
  have hprob_sum : ∑ k : Fin 4, cacheReqProb lam k = 1 :=
    sum_cacheReqProb_eq_one (by rw [hsum]; norm_num)
  have hne : cacheReqProb lam 0 ≠ cacheReqProb lam 1 := by
    rw [cacheReqProb_def, cacheReqProb_def, hsum]
    norm_num [lam]
  have hadm : IsCacheAdmissible m cfg₀ := by
    rw [isCacheAdmissible_iff]
    intro j
    fin_cases j
    decide
  refine ⟨hlam, hprob_sum, hne, hadm, fun s {t} ht ↦ ?_, fun {t} ht ↦ ?_⟩
  · have h := (randomCachePop_popularity_L2_expansion hlam (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (0 : ℝ) ≤ 1) hlam_ge hlam_le (by norm_num : (0 : ℝ) < 1 / 2) hm_ge
      cfg₀ ht s).2.1
    exact h.trans_eq (by simp only [Nat.reduceAdd]; norm_num)
  · have h := randomCachePop_popularity_sup_L1_le hlam (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (0 : ℝ) ≤ 1) hlam_ge hlam_le (by norm_num : (0 : ℝ) < 1 / 2) hm_ge cfg₀ ht
    exact h.trans_eq (by simp only [Nat.reduceAdd]; norm_num)

end RandomCachePopularity

end Papers.arxiv_2111_01594
