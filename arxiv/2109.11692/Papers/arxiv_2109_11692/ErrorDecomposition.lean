module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Alfano, Patrick Rebeschini,
   "Dimension-Free Rates for Natural Policy Gradient in Multi-Agent Reinforcement Learning",
   arXiv:2109.11692 (v1), https://arxiv.org/abs/2109.11692. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11692.CentralizedNPG

import Papers.arxiv_2109_11692.SamplerStatisticalError
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Truncated Score Locality and Three-Term Error Decomposition

Formalizes Appendix E.2 and the locality / coordinate-truncation bridge
between `localScoreGrad` and `localizedScoreGrad` of Alfano and Rebeschini (2021),
*Dimension-Free Rates for Natural Policy Gradient in Multi-Agent Reinforcement Learning*
(`arXiv:2109.11692v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_11692.truncLocalScoreGrad`,
  `Papers.arxiv_2109_11692.localizedScoreGrad`,
  `Papers.arxiv_2109_11692.localizedScoreGrad_congr`: coordinate-truncated and
  neighborhood-spliced local score gradients.
- `Papers.arxiv_2109_11692.restrictCoords_compl_iterates_eq_zero`,
  `Papers.arxiv_2109_11692.inner_localScoreGrad_eq_truncLocalScoreGrad`,
  `Papers.arxiv_2109_11692.decentralizedNPG_iterates_locality`,
  `Papers.arxiv_2109_11692.localizedScoreGrad_eq_truncLocalScoreGrad`: preservation of
  vanishing inactive coordinates and $s_{N^r_k}$-locality along `decentralizedNPGStep` iterates
  under `LocalPolicyAssm`.
- `Papers.arxiv_2109_11692.npgErrTerm_eq_three_terms`,
  `Papers.arxiv_2109_11692.term1_bias_bound`,
  `Papers.arxiv_2109_11692.term2_localization_bound`,
  `Papers.arxiv_2109_11692.localScoreCovQuad_sub_le_localizedLoss_sub`,
  `Papers.arxiv_2109_11692.localScoreCovQuad_le_of_div_le`,
  `Papers.arxiv_2109_11692.term3_stat_bound`: Appendix E.2 three-term decomposition of
  `npgErrTerm` into approximation bias, spatial localization error, and statistical error.
- `Papers.arxiv_2109_11692.npgErrTerm_bound_step`,
  `Papers.arxiv_2109_11692.decentralized_regret_combine`: one-step and trajectory-averaged
  combination lemmas bridging `npg_regret_lemma` and Theorem 9.

## Source correspondence

Corresponds to `MARL_NPG.tex` (`arXiv:2109.11692v1`), Section 4 and Appendix E.2.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2109_11692

/-! ### Truncated Score Locality and Three-Term Error Decomposition (Appendix E.2) -/

section ErrorDecomposition

/-- Active-coordinate-truncated local score gradient
$g_k(\theta, s, a_k) = \nabla_{(\theta_k)_{N^r_k}} \log \pi_{\theta_k}(a_k \mid s)$ obtained by
orthogonal projection onto `activeCoords k` (Section 4, Appendix E.2). -/
def truncLocalScoreGrad {K : Type*} {S : K → Type*} {A : K → Type*} {d : ℕ}
    (activeCoords : K → Finset (Fin d))
    (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → PMF (A k))
    (θ : K → EuclideanSpace ℝ (Fin d)) (k : K) (s : GlobalState S) (a_k : A k) :
    EuclideanSpace ℝ (Fin d) :=
  restrictCoords (activeCoords k) (localScoreGrad πParam θ k s a_k)

/-- Definitional unfolding of `truncLocalScoreGrad`. -/
lemma truncLocalScoreGrad_def {K : Type*} {S : K → Type*} {A : K → Type*} {d : ℕ}
    (activeCoords : K → Finset (Fin d))
    (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → PMF (A k))
    (θ : K → EuclideanSpace ℝ (Fin d)) (k : K) (s : GlobalState S) (a_k : A k) :
    truncLocalScoreGrad activeCoords πParam θ k s a_k =
      restrictCoords (activeCoords k) (localScoreGrad πParam θ k s a_k) := by rfl

/-- Pointwise evaluation of `truncLocalScoreGrad`. -/
@[simp, grind =]
lemma truncLocalScoreGrad_apply {K : Type*} {S : K → Type*} {A : K → Type*} {d : ℕ}
    (activeCoords : K → Finset (Fin d))
    (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → PMF (A k))
    (θ : K → EuclideanSpace ℝ (Fin d)) (k : K) (s : GlobalState S) (a_k : A k) :
    truncLocalScoreGrad activeCoords πParam θ k s a_k =
      restrictCoords (activeCoords k) (localScoreGrad πParam θ k s a_k) := by rfl

/-- Neighborhood-localized score gradient obtained by evaluating `truncLocalScoreGrad` at the
spliced configuration `spliceConfig (ball G k rad) s s_ref`, depending on `s` purely through
$s_{N^r_k}$. -/
def localizedScoreGrad {K : Type*} [Fintype K] (G : SimpleGraph K)
    {S : K → Type*} {A : K → Type*} {d : ℕ} (activeCoords : K → Finset (Fin d))
    (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → PMF (A k))
    (rad : ℕ) (s_ref : GlobalState S) (θ : K → EuclideanSpace ℝ (Fin d))
    (k : K) (s : GlobalState S) (a_k : A k) : EuclideanSpace ℝ (Fin d) :=
  truncLocalScoreGrad activeCoords πParam θ k
    (ProbabilityTheory.spliceConfig (ball G k rad) s s_ref) a_k

/-- Definitional unfolding of `localizedScoreGrad`. -/
lemma localizedScoreGrad_def {K : Type*} [Fintype K] (G : SimpleGraph K)
    {S : K → Type*} {A : K → Type*} {d : ℕ} (activeCoords : K → Finset (Fin d))
    (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → PMF (A k))
    (rad : ℕ) (s_ref : GlobalState S) (θ : K → EuclideanSpace ℝ (Fin d))
    (k : K) (s : GlobalState S) (a_k : A k) :
    localizedScoreGrad G activeCoords πParam rad s_ref θ k s a_k =
      truncLocalScoreGrad activeCoords πParam θ k
        (ProbabilityTheory.spliceConfig (ball G k rad) s s_ref) a_k := by rfl

/-- `localizedScoreGrad` depends on `s` only through $s_{N^r_k}$. -/
lemma localizedScoreGrad_congr {K : Type*} [Fintype K] (G : SimpleGraph K)
    {S : K → Type*} {A : K → Type*} {d : ℕ} (activeCoords : K → Finset (Fin d))
    (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → PMF (A k))
    (rad : ℕ) (s_ref : GlobalState S) (θ : K → EuclideanSpace ℝ (Fin d))
    (k : K) {s s' : GlobalState S} (hs : ∀ j ∈ ball G k rad, s j = s' j) (a_k : A k) :
    localizedScoreGrad G activeCoords πParam rad s_ref θ k s a_k =
      localizedScoreGrad G activeCoords πParam rad s_ref θ k s' a_k := by
  have hsp : ProbabilityTheory.spliceConfig (ball G k rad) s s_ref =
      ProbabilityTheory.spliceConfig (ball G k rad) s' s_ref := by
    ext j; by_cases hj : j ∈ ball G k rad <;> simp [hj, hs]
  simp only [localizedScoreGrad_def, hsp]

/-- Algorithm 1 preserves vanishing inactive coordinates
$(\theta^{(t)}_k)_{N^r_{-k}} = 0$ for every $t \le T$ and every agent $k \in \mathcal{K}$. -/
lemma restrictCoords_compl_iterates_eq_zero {K : Type*} {d T : ℕ} (η γ : ℝ)
    (activeCoords : K → Finset (Fin d))
    (θ_seq : ℕ → K → EuclideanSpace ℝ (Fin d))
    (w_seq : Fin T → K → EuclideanSpace ℝ (Fin d))
    (hθ₀ : ∀ k : K, restrictCoords (activeCoords k)ᶜ (θ_seq 0 k) = 0)
    (hθ_step : ∀ t : Fin T, θ_seq (t.1 + 1) = decentralizedNPGStep η γ (θ_seq t.1) (w_seq t))
    (hw_zero : ∀ (t : Fin T) (k : K), restrictCoords (activeCoords k)ᶜ (w_seq t k) = 0) :
    ∀ t ≤ T, ∀ k : K, restrictCoords (activeCoords k)ᶜ (θ_seq t k) = 0 := by
  intro t ht k
  induction t with
  | zero => exact hθ₀ k
  | succ t ih =>
    have htT : t < T := Nat.lt_of_succ_le ht
    let ft : Fin T := ⟨t, htT⟩
    rw [hθ_step ft]
    exact restrictCoords_compl_decentralizedNPGStep_eq_zero η γ activeCoords
      (ih (Nat.le_of_lt htT)) (hw_zero ft k)

/-- Whenever `(w k)` vanishes outside `activeCoords k`, pairing `w k` with the full local score
gradient coincides with pairing `w k` with `truncLocalScoreGrad` (Appendix E.2). -/
lemma inner_localScoreGrad_eq_truncLocalScoreGrad {K : Type*} {S : K → Type*} {A : K → Type*}
    {d : ℕ} (activeCoords : K → Finset (Fin d))
    (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → PMF (A k))
    (θ : K → EuclideanSpace ℝ (Fin d)) {k : K} (s : GlobalState S) (a_k : A k)
    {w_k : EuclideanSpace ℝ (Fin d)} (hw : restrictCoords (activeCoords k)ᶜ w_k = 0) :
    inner ℝ (localScoreGrad πParam θ k s a_k) w_k =
      inner ℝ (truncLocalScoreGrad activeCoords πParam θ k s a_k) w_k := by
  have hw_eq : restrictCoords (activeCoords k) w_k = w_k := by
    have h := restrictCoords_add_compl (activeCoords k) w_k
    rwa [hw, add_zero] at h
  rw [truncLocalScoreGrad_def]
  conv_lhs => rw [← hw_eq]
  rw [inner_restrictCoords_right, hw_eq]

/-- **Genuine `LocalPolicyAssm` locality along Algorithm 1 iterates**: along every iterate
$t \le T$ of `decentralizedNPGStep` satisfying `LocalPolicyAssm`, both the local policy
$\pi_{\theta^{(t)}_k}(a_k \mid s)$ and the truncated local score gradient
`truncLocalScoreGrad` depend on $s$ solely through $s_{N^r_k}$. -/
theorem decentralizedNPG_iterates_locality {K : Type*} [Fintype K] (G : SimpleGraph K)
    {S : K → Type*} {A : K → Type*} {d T : ℕ} (η γ : ℝ) (rad : ℕ)
    (activeCoords : K → Finset (Fin d))
    (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → PMF (A k))
    (θ_seq : ℕ → K → EuclideanSpace ℝ (Fin d))
    (w_seq : Fin T → K → EuclideanSpace ℝ (Fin d))
    (hlocalPol : LocalPolicyAssm G πParam
      (fun k θ_k s a_k ↦ restrictCoords (activeCoords k)
        (gradient (fun θ' ↦ Real.log ((πParam k θ' s a_k).toReal)) θ_k))
      (fun k θ_k ↦ restrictCoords (activeCoords k)ᶜ θ_k = 0) rad)
    (hθ₀ : ∀ k : K, restrictCoords (activeCoords k)ᶜ (θ_seq 0 k) = 0)
    (hθ_step : ∀ t : Fin T, θ_seq (t.1 + 1) = decentralizedNPGStep η γ (θ_seq t.1) (w_seq t))
    (hw_zero : ∀ (t : Fin T) (k : K), restrictCoords (activeCoords k)ᶜ (w_seq t k) = 0) :
    ∀ t ≤ T, ∀ (k : K) (s s' : GlobalState S), (∀ j ∈ ball G k rad, s j = s' j) →
      πParam k (θ_seq t k) s = πParam k (θ_seq t k) s' ∧
        ∀ a_k : A k,
          truncLocalScoreGrad activeCoords πParam (θ_seq t) k s a_k =
            truncLocalScoreGrad activeCoords πParam (θ_seq t) k s' a_k := by
  intro t ht k s s' hs
  have hzero : restrictCoords (activeCoords k)ᶜ (θ_seq t k) = 0 :=
    restrictCoords_compl_iterates_eq_zero η γ activeCoords θ_seq w_seq hθ₀ hθ_step hw_zero t ht k
  rw [localPolicyAssm_def] at hlocalPol
  refine ⟨hlocalPol.1 k (θ_seq t) hzero s s' hs, fun a_k ↦ ?_⟩
  simpa [truncLocalScoreGrad_def, localScoreGrad_def] using
    hlocalPol.2 k (θ_seq t) hzero s s' a_k hs

/-- Under `LocalPolicyAssm` and `restrictCoords (activeCoords k)ᶜ (θ k) = 0`, the localized score
gradient `localizedScoreGrad` coincides pointwise with `truncLocalScoreGrad`. -/
lemma localizedScoreGrad_eq_truncLocalScoreGrad {K : Type*} [Fintype K] (G : SimpleGraph K)
    {S : K → Type*} {A : K → Type*} {d : ℕ} (activeCoords : K → Finset (Fin d))
    (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → PMF (A k))
    (rad : ℕ) (s_ref : GlobalState S) (θ : K → EuclideanSpace ℝ (Fin d))
    (hlocalPol : LocalPolicyAssm G πParam
      (fun k θ_k s a_k ↦ restrictCoords (activeCoords k)
        (gradient (fun θ' ↦ Real.log ((πParam k θ' s a_k).toReal)) θ_k))
      (fun k θ_k ↦ restrictCoords (activeCoords k)ᶜ θ_k = 0) rad)
    {k : K} (hθ : restrictCoords (activeCoords k)ᶜ (θ k) = 0)
    (s : GlobalState S) (a_k : A k) :
    localizedScoreGrad G activeCoords πParam rad s_ref θ k s a_k =
      truncLocalScoreGrad activeCoords πParam θ k s a_k := by
  rw [localPolicyAssm_def] at hlocalPol
  simpa only [localizedScoreGrad_def, truncLocalScoreGrad_def, localScoreGrad_def] using
    hlocalPol.2 k θ hθ (ProbabilityTheory.spliceConfig (ball G k rad) s s_ref) s a_k
      fun j hj ↦ by simp [hj]

variable {K : Type*} [Fintype K] [DecidableEq K]
variable {S : K → Type*} [∀ k, Fintype (S k)]
variable {A : K → Type*} [∀ k, Fintype (A k)]

/-- **Appendix E.2 (`\label{app:main}`, three-term error decomposition)** — Decomposes
`npgErrTerm` into approximation bias (`Term 1`), spatial localization discrepancy (`Term 2`), and
statistical optimization error (`Term 3`), using `truncLocalScoreGrad` derived from
`inner_localScoreGrad_eq_truncLocalScoreGrad`. -/
theorem npgErrTerm_eq_three_terms {d : ℕ}
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (d_star : GlobalState S × GlobalAction A → ℝ)
    (activeCoords : K → Finset (Fin d))
    (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → PMF (A k))
    (θ : K → EuclideanSpace ℝ (Fin d))
    (A_tilde : K → GlobalState S → GlobalAction A → ℝ)
    (w_t w_star_t : K → EuclideanSpace ℝ (Fin d))
    (hw_zero : ∀ k : K, restrictCoords (activeCoords k)ᶜ (w_t k) = 0) :
    npgErrTerm P r_rew hγ₀ hγ₁ d_star (fun k ↦ πParam k (θ k))
        (localScoreGrad πParam θ) w_t =
      (1 / (Fintype.card K : ℝ)) * ∑ k : K, ∑ s : GlobalState S, ∑ a : GlobalAction A,
        d_star (s, a) *
          (A_tilde k s a - inner ℝ (truncLocalScoreGrad activeCoords πParam θ k s (a k))
            (w_star_t k)) +
      (1 / (Fintype.card K : ℝ)) * ∑ k : K, ∑ s : GlobalState S, ∑ a : GlobalAction A,
        d_star (s, a) * (localAdvantage P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ k)) k s a -
          A_tilde k s a) +
      (1 / (Fintype.card K : ℝ)) * ∑ k : K, ∑ s : GlobalState S, ∑ a : GlobalAction A,
        d_star (s, a) * inner ℝ (truncLocalScoreGrad activeCoords πParam θ k s (a k))
          (w_star_t k - w_t k) := by
  rw [npgErrTerm_def]
  let f : K → GlobalState S → GlobalAction A → ℝ := fun k s a ↦
    d_star (s, a) *
      ((A_tilde k s a -
          inner ℝ (truncLocalScoreGrad activeCoords πParam θ k s (a k)) (w_star_t k)) +
        (localAdvantage P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ k)) k s a - A_tilde k s a) +
        inner ℝ (truncLocalScoreGrad activeCoords πParam θ k s (a k)) (w_star_t k - w_t k))
  have hterm : ∀ s a,
      d_star (s, a) *
          (globalAdvantage P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ k)) s a -
            (1 / (Fintype.card K : ℝ)) * ∑ k : K,
              inner ℝ (localScoreGrad πParam θ k s (a k)) (w_t k)) =
        (1 / (Fintype.card K : ℝ)) * ∑ k : K, f k s a := fun s a ↦ by
    rw [globalAdvantage_def, ← mul_sub, ← Finset.sum_sub_distrib, mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [f]
    rw [inner_localScoreGrad_eq_truncLocalScoreGrad activeCoords πParam θ s (a k) (hw_zero k),
      inner_sub_right]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hswap : (∑ s : GlobalState S, ∑ a : GlobalAction A, ∑ k : K, f k s a) =
      ∑ k : K, ∑ s : GlobalState S, ∑ a : GlobalAction A, f k s a := by
    calc (∑ s : GlobalState S, ∑ a : GlobalAction A, ∑ k : K, f k s a)
        = ∑ s : GlobalState S, ∑ k : K, ∑ a : GlobalAction A, f k s a :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : K, ∑ s : GlobalState S, ∑ a : GlobalAction A, f k s a := Finset.sum_comm
  have hk_swap : (∑ s : GlobalState S, ∑ a : GlobalAction A, ∑ k : K, f k s a) =
      (∑ k : K, ∑ s : GlobalState S, ∑ a : GlobalAction A,
          d_star (s, a) *
            (A_tilde k s a -
              inner ℝ (truncLocalScoreGrad activeCoords πParam θ k s (a k)) (w_star_t k))) +
        (∑ k : K, ∑ s : GlobalState S, ∑ a : GlobalAction A,
          d_star (s, a) *
            (localAdvantage P r_rew hγ₀ hγ₁ (fun j ↦ πParam j (θ j)) k s a - A_tilde k s a)) +
        (∑ k : K, ∑ s : GlobalState S, ∑ a : GlobalAction A,
          d_star (s, a) *
            inner ℝ (truncLocalScoreGrad activeCoords πParam θ k s (a k))
              (w_star_t k - w_t k)) := by
    rw [hswap, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [f]; ring
  rw [hk_swap]; ring

/-- **Appendix E.2 (`Term 1`, bias bound)** — Pointwise over agents, Jensen's inequality bounds the
bias term by $\frac{1}{K} \sum_{k \in \mathcal{K}} \sqrt{\widetilde{L}^r_k(w^\star_k, \theta,
d^\star)}$. -/
lemma term1_bias_bound {d : ℕ}
    (A_tilde : K → GlobalState S → GlobalAction A → ℝ)
    (gradLogLocal : ∀ k, GlobalState S → A k → EuclideanSpace ℝ (Fin d))
    {d_star : GlobalState S × GlobalAction A → ℝ}
    (hd_nonneg : ∀ sa, 0 ≤ d_star sa)
    (hd_sum : ∑ s : GlobalState S, ∑ a : GlobalAction A, d_star (s, a) = 1)
    (w_star : K → EuclideanSpace ℝ (Fin d)) :
    (1 / (Fintype.card K : ℝ)) * ∑ k : K, ∑ s : GlobalState S, ∑ a : GlobalAction A,
        d_star (s, a) * (A_tilde k s a - inner ℝ (gradLogLocal k s (a k)) (w_star k)) ≤
      (1 / (Fintype.card K : ℝ)) * ∑ k : K,
        Real.sqrt (localizedLoss A_tilde gradLogLocal d_star k (w_star k)) := by
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  rw [localizedLoss_def]
  exact sum_dist_mul_le_sqrt_sum_sq hd_nonneg hd_sum
    (fun s a ↦ A_tilde k s a - inner ℝ (gradLogLocal k s (a k)) (w_star k))

/-- **Appendix E.2 (`Term 2`, localization bound)** — Under $(c, \psi)$-Q-decay (`QExpDecayProp`)
and $(c', \phi)$-value-decay (`VExpDecayProp`), replacing `localAdvantage` by `localizedAdvantage`
incurs pointwise error at most $c \psi^{r+1} + c' \phi^{r+1}$. -/
lemma term2_localization_bound (G : SimpleGraph K)
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (rad : ℕ)
    (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    {c ψ c' φ : ℝ}
    (hQ : QExpDecayProp G P r_rew hγ₀ hγ₁ π c ψ)
    (hV : VExpDecayProp G P r_rew hγ₀ hγ₁ π c' φ)
    (k : K) (s : GlobalState S) (a : GlobalAction A) :
    |localAdvantage P r_rew hγ₀ hγ₁ π k s a -
        localizedAdvantage G P r_rew hγ₀ hγ₁ π rad μ_ref ν_ref k s a| ≤
      c * ψ ^ (rad + 1) + c' * φ ^ (rad + 1) := by
  rw [qExpDecayProp_def] at hQ
  rw [vExpDecayProp_def] at hV
  have hQ_diff : |localQ P r_rew hγ₀ hγ₁ π k s a -
      localizedQ G P r_rew hγ₀ hγ₁ π rad ν_ref k s a| ≤ c * ψ ^ (rad + 1) := by
    rw [localizedQ_def]
    have hsum1 : ∑ sa' : GlobalState S × GlobalAction A, (ν_ref sa').toReal = 1 :=
      PMF.sum_toReal_eq_one ν_ref
    have hid : localQ P r_rew hγ₀ hγ₁ π k s a -
        ∑ sa' : GlobalState S × GlobalAction A, (ν_ref sa').toReal *
          localQ P r_rew hγ₀ hγ₁ π k
            (ProbabilityTheory.spliceConfig (ball G k rad) s sa'.1)
            (ProbabilityTheory.spliceConfig (ball G k rad) a sa'.2) =
        ∑ sa' : GlobalState S × GlobalAction A, (ν_ref sa').toReal *
          (localQ P r_rew hγ₀ hγ₁ π k s a -
            localQ P r_rew hγ₀ hγ₁ π k
              (ProbabilityTheory.spliceConfig (ball G k rad) s sa'.1)
              (ProbabilityTheory.spliceConfig (ball G k rad) a sa'.2)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
    rw [hid]
    calc _ ≤ ∑ sa' : GlobalState S × GlobalAction A, (ν_ref sa').toReal *
            |localQ P r_rew hγ₀ hγ₁ π k s a -
              localQ P r_rew hγ₀ hγ₁ π k
                (ProbabilityTheory.spliceConfig (ball G k rad) s sa'.1)
                (ProbabilityTheory.spliceConfig (ball G k rad) a sa'.2)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun sa' _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ ∑ sa' : GlobalState S × GlobalAction A, (ν_ref sa').toReal * (c * ψ ^ (rad + 1)) :=
          Finset.sum_le_sum fun sa' _ ↦ mul_le_mul_of_nonneg_left
            (hQ k rad s _ a _ (fun j hj ↦ by simp [hj]) (fun j hj ↦ by simp [hj]))
            ENNReal.toReal_nonneg
      _ = c * ψ ^ (rad + 1) := by rw [← Finset.sum_mul, hsum1, one_mul]
  have hV_diff : |localValue P r_rew hγ₀ hγ₁ π k s -
      localizedValue G P r_rew hγ₀ hγ₁ π rad μ_ref k s| ≤ c' * φ ^ (rad + 1) := by
    rw [localizedValue_def]
    have hsum1 : ∑ s' : GlobalState S, (μ_ref s').toReal = 1 := PMF.sum_toReal_eq_one μ_ref
    have hid : localValue P r_rew hγ₀ hγ₁ π k s -
        ∑ s' : GlobalState S, (μ_ref s').toReal *
          localValue P r_rew hγ₀ hγ₁ π k (ProbabilityTheory.spliceConfig (ball G k rad) s s') =
        ∑ s' : GlobalState S, (μ_ref s').toReal *
          (localValue P r_rew hγ₀ hγ₁ π k s -
            localValue P r_rew hγ₀ hγ₁ π k
              (ProbabilityTheory.spliceConfig (ball G k rad) s s')) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
    rw [hid]
    calc _ ≤ ∑ s' : GlobalState S, (μ_ref s').toReal *
            |localValue P r_rew hγ₀ hγ₁ π k s -
              localValue P r_rew hγ₀ hγ₁ π k
                (ProbabilityTheory.spliceConfig (ball G k rad) s s')| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ ∑ s' : GlobalState S, (μ_ref s').toReal * (c' * φ ^ (rad + 1)) :=
          Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
            (hV k rad s _ fun j hj ↦ by simp [hj]) ENNReal.toReal_nonneg
      _ = c' * φ ^ (rad + 1) := by rw [← Finset.sum_mul, hsum1, one_mul]
  rw [localAdvantage_def, localizedAdvantage_def]
  calc |(localQ P r_rew hγ₀ hγ₁ π k s a - localValue P r_rew hγ₀ hγ₁ π k s) -
        (localizedQ G P r_rew hγ₀ hγ₁ π rad ν_ref k s a -
          localizedValue G P r_rew hγ₀ hγ₁ π rad μ_ref k s)|
      = |(localQ P r_rew hγ₀ hγ₁ π k s a - localizedQ G P r_rew hγ₀ hγ₁ π rad ν_ref k s a) -
          (localValue P r_rew hγ₀ hγ₁ π k s -
            localizedValue G P r_rew hγ₀ hγ₁ π rad μ_ref k s)| := by ring_nf
    _ ≤ |localQ P r_rew hγ₀ hγ₁ π k s a - localizedQ G P r_rew hγ₀ hγ₁ π rad ν_ref k s a| +
          |localValue P r_rew hγ₀ hγ₁ π k s -
            localizedValue G P r_rew hγ₀ hγ₁ π rad μ_ref k s| := abs_sub _ _
    _ ≤ c * ψ ^ (rad + 1) + c' * φ ^ (rad + 1) := add_le_add hQ_diff hV_diff

/-- First-order ball optimality inequality for `localizedLoss` (Appendix E.2): if $w_{k,\star}$
minimizes `localizedLoss A_tilde gradLogLocal dist_sa k` over $\{u : \|u\| \le W\}$ and
$\|w\| \le W$, then $(w_{k,\star} - w)^\top \Sigma_{\mathrm{dist}, k} (w_{k,\star} - w) \le
\widetilde{L}_k(w) - \widetilde{L}_k(w_{k,\star})$. -/
lemma localScoreCovQuad_sub_le_localizedLoss_sub {d : ℕ}
    (A_tilde : K → GlobalState S → GlobalAction A → ℝ)
    (gradLogLocal : ∀ k, GlobalState S → A k → EuclideanSpace ℝ (Fin d))
    (dist_sa : GlobalState S × GlobalAction A → ℝ)
    (k : K) {W : ℝ} {w w_star : EuclideanSpace ℝ (Fin d)}
    (hw : ‖w‖ ≤ W) (hw_star : ‖w_star‖ ≤ W)
    (hopt : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ W →
      localizedLoss A_tilde gradLogLocal dist_sa k w_star ≤
        localizedLoss A_tilde gradLogLocal dist_sa k u) :
    localScoreCovQuad gradLogLocal dist_sa k (w_star - w) ≤
      localizedLoss A_tilde gradLogLocal dist_sa k w -
        localizedLoss A_tilde gradLogLocal dist_sa k w_star := by
  have h := centralizedScoreCovQuad_sub_le_centralizedLoss_sub
    (A_tilde k) (fun s a ↦ gradLogLocal k s (a k)) dist_sa hw hw_star (fun u hu ↦ by
      simpa only [centralizedLoss_def, localizedLoss_def] using hopt u hu)
  simpa only [centralizedScoreCovQuad_def, localScoreCovQuad_def, centralizedLoss_def,
    localizedLoss_def] using h

/-- Guarded ratio concentrability implies multiplicative local score-covariance concentrability
without division-by-zero degeneracy. -/
lemma localScoreCovQuad_le_of_div_le {d : ℕ}
    (gradLogLocal : ∀ k, GlobalState S → A k → EuclideanSpace ℝ (Fin d))
    {d_star ν_dist : GlobalState S × GlobalAction A → ℝ}
    (hν_nonneg : ∀ sa, 0 ≤ ν_dist sa) (k : K) {κ' : ℝ}
    (hker : ∀ w : EuclideanSpace ℝ (Fin d),
      localScoreCovQuad gradLogLocal ν_dist k w = 0 →
        localScoreCovQuad gradLogLocal d_star k w = 0)
    (hdiv : ∀ w : EuclideanSpace ℝ (Fin d),
      localScoreCovQuad gradLogLocal ν_dist k w ≠ 0 →
        localScoreCovQuad gradLogLocal d_star k w /
          localScoreCovQuad gradLogLocal ν_dist k w ≤ κ')
    (w : EuclideanSpace ℝ (Fin d)) :
    localScoreCovQuad gradLogLocal d_star k w ≤
      κ' * localScoreCovQuad gradLogLocal ν_dist k w := by
  by_cases hzero : localScoreCovQuad gradLogLocal ν_dist k w = 0
  · rw [hker w hzero, hzero, mul_zero]
  · have hnonneg : 0 ≤ localScoreCovQuad gradLogLocal ν_dist k w := by
      rw [localScoreCovQuad_def]
      exact Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦
        mul_nonneg (hν_nonneg (s, a)) (sq_nonneg _)
    exact (div_le_iff₀ (lt_of_le_of_ne hnonneg (Ne.symm hzero))).mp (hdiv w hzero)

/-- **Appendix E.2 (`Term 3`, statistical error bound)** — Deterministic per-agent upper bound on
the third decomposition term via concentrability $\kappa'$ and ball optimality. -/
lemma term3_stat_bound {d : ℕ}
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k))
    (ν : PMF (GlobalState S × GlobalAction A))
    {d_star : GlobalState S × GlobalAction A → ℝ}
    (hd_nonneg : ∀ sa, 0 ≤ d_star sa)
    (hd_sum : ∑ s : GlobalState S, ∑ a : GlobalAction A, d_star (s, a) = 1)
    (A_tilde : K → GlobalState S → GlobalAction A → ℝ)
    (gradLogLocal : ∀ k, GlobalState S → A k → EuclideanSpace ℝ (Fin d))
    {W κ' : ℝ} (hκ' : 0 ≤ κ') (w w_star : K → EuclideanSpace ℝ (Fin d))
    (hw : ∀ k, ‖w k‖ ≤ W) (hw_star : ∀ k, ‖w_star k‖ ≤ W)
    (hopt : ∀ (k : K) (u : EuclideanSpace ℝ (Fin d)), ‖u‖ ≤ W →
      localizedLoss A_tilde gradLogLocal (stateActionVisitation P hγ₀ hγ₁ π ν) k (w_star k) ≤
        localizedLoss A_tilde gradLogLocal (stateActionVisitation P hγ₀ hγ₁ π ν) k u)
    (hcov : ∀ (k : K) (u : EuclideanSpace ℝ (Fin d)),
      localScoreCovQuad gradLogLocal d_star k u ≤
        κ' * localScoreCovQuad gradLogLocal (fun sa ↦ (ν sa).toReal) k u) :
    (1 / (Fintype.card K : ℝ)) * ∑ k : K, ∑ s : GlobalState S, ∑ a : GlobalAction A,
        d_star (s, a) * inner ℝ (gradLogLocal k s (a k)) (w_star k - w k) ≤
      (1 / (Fintype.card K : ℝ)) * ∑ k : K,
        Real.sqrt ((κ' / (1 - γ)) *
          (localizedLoss A_tilde gradLogLocal (stateActionVisitation P hγ₀ hγ₁ π ν) k (w k) -
            localizedLoss A_tilde gradLogLocal
              (stateActionVisitation P hγ₀ hγ₁ π ν) k (w_star k))) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  have hcs : ∑ s : GlobalState S, ∑ a : GlobalAction A,
      d_star (s, a) * inner ℝ (gradLogLocal k s (a k)) (w_star k - w k) ≤
      Real.sqrt (localScoreCovQuad gradLogLocal d_star k (w_star k - w k)) := by
    rw [localScoreCovQuad_def]
    exact sum_dist_mul_le_sqrt_sum_sq hd_nonneg hd_sum _
  have h1 := hcov k (w_star k - w k)
  have h2 : (1 - γ) * localScoreCovQuad gradLogLocal (fun sa ↦ (ν sa).toReal) k (w_star k - w k) ≤
      localScoreCovQuad gradLogLocal (stateActionVisitation P hγ₀ hγ₁ π ν) k (w_star k - w k) := by
    simpa only [centralizedScoreCovQuad_def, localScoreCovQuad_def] using
      one_sub_mul_centralizedScoreCovQuad_le P hγ₀ hγ₁ π ν (fun s a ↦ gradLogLocal k s (a k))
        (w_star k - w k)
  have h3 := localScoreCovQuad_sub_le_localizedLoss_sub A_tilde gradLogLocal
    (stateActionVisitation P hγ₀ hγ₁ π ν) k (hw k) (hw_star k) (hopt k)
  have hdiv : localScoreCovQuad gradLogLocal (fun sa ↦ (ν sa).toReal) k (w_star k - w k) ≤
      (localizedLoss A_tilde gradLogLocal (stateActionVisitation P hγ₀ hγ₁ π ν) k (w k) -
        localizedLoss A_tilde gradLogLocal
          (stateActionVisitation P hγ₀ hγ₁ π ν) k (w_star k)) / (1 - γ) :=
    (le_div_iff₀' h1γ).mpr (h2.trans h3)
  have hcov_bound : localScoreCovQuad gradLogLocal d_star k (w_star k - w k) ≤
      (κ' / (1 - γ)) *
        (localizedLoss A_tilde gradLogLocal (stateActionVisitation P hγ₀ hγ₁ π ν) k (w k) -
          localizedLoss A_tilde gradLogLocal
            (stateActionVisitation P hγ₀ hγ₁ π ν) k (w_star k)) :=
    (h1.trans (mul_le_mul_of_nonneg_left hdiv hκ')).trans_eq (by ring)
  exact hcs.trans (Real.sqrt_le_sqrt hcov_bound)

/-- Single-iteration error bound combining `npgErrTerm_eq_three_terms` with `term1_bias_bound`,
`term2_localization_bound`, and `term3_stat_bound` under `LocalPolicyAssm`. -/
lemma npgErrTerm_bound_step [Nonempty K] (G : SimpleGraph K) {d : ℕ}
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π_star : ∀ k, GlobalState S → PMF (A k)) (μ : PMF (GlobalState S))
    (ν : PMF (GlobalState S × GlobalAction A))
    (rad : ℕ) (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    (s_ref : GlobalState S) (activeCoords : K → Finset (Fin d))
    (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → PMF (A k))
    (θ : K → EuclideanSpace ℝ (Fin d)) (w w_star : K → EuclideanSpace ℝ (Fin d))
    {W κ' c ψ c' φ : ℝ} (hκ' : 0 ≤ κ')
    (hθ_zero : ∀ k, restrictCoords (activeCoords k)ᶜ (θ k) = 0)
    (hw_zero : ∀ k, restrictCoords (activeCoords k)ᶜ (w k) = 0)
    (hw_norm : ∀ k, ‖w k‖ ≤ W) (hw_star_norm : ∀ k, ‖w_star k‖ ≤ W)
    (hlocalPol : LocalPolicyAssm G πParam
      (fun k θ_k s a_k ↦ restrictCoords (activeCoords k)
        (gradient (fun θ' ↦ Real.log ((πParam k θ' s a_k).toReal)) θ_k))
      (fun k θ_k ↦ restrictCoords (activeCoords k)ᶜ θ_k = 0) rad)
    (hQ : QExpDecayProp G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ k)) c ψ)
    (hV : VExpDecayProp G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ k)) c' φ)
    (hopt : ∀ (k : K) (u : EuclideanSpace ℝ (Fin d)), ‖u‖ ≤ W →
      localizedLoss
          (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ k)) rad μ_ref ν_ref)
          (localizedScoreGrad G activeCoords πParam rad s_ref θ)
          (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ k)) ν) k (w_star k) ≤
        localizedLoss
          (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ k)) rad μ_ref ν_ref)
          (localizedScoreGrad G activeCoords πParam rad s_ref θ)
          (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ k)) ν) k u)
    (hcov : ∀ (k : K) (u : EuclideanSpace ℝ (Fin d)),
      localScoreCovQuad (localizedScoreGrad G activeCoords πParam rad s_ref θ)
          (stateActionDist P hγ₀ hγ₁ π_star μ) k u ≤
        κ' * localScoreCovQuad (localizedScoreGrad G activeCoords πParam rad s_ref θ)
          (fun sa ↦ (ν sa).toReal) k u) :
    npgErrTerm P r_rew hγ₀ hγ₁ (stateActionDist P hγ₀ hγ₁ π_star μ)
        (fun k ↦ πParam k (θ k)) (localScoreGrad πParam θ) w ≤
      (1 / (Fintype.card K : ℝ)) * ∑ k : K,
          Real.sqrt (localizedLoss
            (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ k)) rad μ_ref ν_ref)
            (localizedScoreGrad G activeCoords πParam rad s_ref θ)
            (stateActionDist P hγ₀ hγ₁ π_star μ) k (w_star k)) +
        (c * ψ ^ (rad + 1) + c' * φ ^ (rad + 1)) +
        (1 / (Fintype.card K : ℝ)) * ∑ k : K,
          Real.sqrt ((κ' / (1 - γ)) *
            (localizedLoss
                (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ k)) rad μ_ref ν_ref)
                (localizedScoreGrad G activeCoords πParam rad s_ref θ)
                (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ k)) ν) k (w k) -
              localizedLoss
                (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ k)) rad μ_ref ν_ref)
                (localizedScoreGrad G activeCoords πParam rad s_ref θ)
                (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ k)) ν) k (w_star k))) := by
  have hK : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have hd_nonneg := stateActionDist_nonneg P hγ₀ hγ₁ π_star μ
  have hd_sum := sum_stateActionDist_eq_one P hγ₀ hγ₁ π_star μ
  set A_tilde := localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ k)) rad μ_ref ν_ref
  set g_loc := localizedScoreGrad G activeCoords πParam rad s_ref θ
  set d_star := stateActionDist P hγ₀ hγ₁ π_star μ
  have hloc_eq : ∀ (k : K) (s : GlobalState S) (a_k : A k),
      truncLocalScoreGrad activeCoords πParam θ k s a_k = g_loc k s a_k := fun k s a_k ↦
    (localizedScoreGrad_eq_truncLocalScoreGrad G activeCoords πParam rad s_ref θ hlocalPol
      (hθ_zero k) s a_k).symm
  have hdecomp := npgErrTerm_eq_three_terms P r_rew hγ₀ hγ₁ d_star activeCoords πParam θ
    A_tilde w w_star hw_zero
  simp_rw [hloc_eq] at hdecomp
  have hb₁ := term1_bias_bound A_tilde g_loc hd_nonneg hd_sum w_star
  have hb₂ : (1 / (Fintype.card K : ℝ)) * ∑ k : K, ∑ s : GlobalState S, ∑ a : GlobalAction A,
      d_star (s, a) *
        (localAdvantage P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ k)) k s a - A_tilde k s a) ≤
      c * ψ ^ (rad + 1) + c' * φ ^ (rad + 1) := by
    calc
      _ ≤ (1 / (Fintype.card K : ℝ)) * ∑ _k : K, ∑ s : GlobalState S, ∑ a : GlobalAction A,
            d_star (s, a) * (c * ψ ^ (rad + 1) + c' * φ ^ (rad + 1)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
            Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
              mul_le_mul_of_nonneg_left
                ((le_abs_self _).trans (term2_localization_bound G P r_rew hγ₀ hγ₁ _ rad μ_ref
                  ν_ref hQ hV k s a))
                (hd_nonneg (s, a))) (by positivity)
      _ = c * ψ ^ (rad + 1) + c' * φ ^ (rad + 1) := by
          have h1 : (∑ _k : K, ∑ s : GlobalState S, ∑ a : GlobalAction A,
              d_star (s, a) * (c * ψ ^ (rad + 1) + c' * φ ^ (rad + 1))) =
              (Fintype.card K : ℝ) * (c * ψ ^ (rad + 1) + c' * φ ^ (rad + 1)) := by
            have hin : (∑ s : GlobalState S, ∑ a : GlobalAction A,
                d_star (s, a) * (c * ψ ^ (rad + 1) + c' * φ ^ (rad + 1))) =
                c * ψ ^ (rad + 1) + c' * φ ^ (rad + 1) := by
              have hpull : (∑ s : GlobalState S, ∑ a : GlobalAction A,
                  d_star (s, a) * (c * ψ ^ (rad + 1) + c' * φ ^ (rad + 1))) =
                  (∑ s : GlobalState S, ∑ a : GlobalAction A, d_star (s, a)) *
                    (c * ψ ^ (rad + 1) + c' * φ ^ (rad + 1)) := by
                simp_rw [← Finset.sum_mul]
              rw [hpull, hd_sum, one_mul]
            simp only [hin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [h1]; field_simp [hK.ne']
  have hb₃ := term3_stat_bound P hγ₀ hγ₁ (fun k ↦ πParam k (θ k)) ν hd_nonneg hd_sum
    A_tilde g_loc hκ' w w_star hw_norm hw_star_norm hopt hcov
  linarith

/-- Trajectory-level regret combination lemma: converts a modified NPG regret bound with
iteration-rate `L_rate` into the four-term decentralized NPG bound via `npgErrTerm_bound_step`
and uniform per-step bounds `ε_bias`, `ε_stat`. -/
lemma decentralized_regret_combine [Nonempty K] (G : SimpleGraph K) {d T : ℕ}
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π_star : ∀ k, GlobalState S → PMF (A k)) (μ : PMF (GlobalState S))
    (ν : PMF (GlobalState S × GlobalAction A))
    (rad : ℕ) (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    (s_ref : GlobalState S) (activeCoords : K → Finset (Fin d))
    (πParam : ∀ k, EuclideanSpace ℝ (Fin d) → GlobalState S → PMF (A k))
    (θ_seq : ℕ → K → EuclideanSpace ℝ (Fin d))
    (w_seq w_star : Fin T → K → EuclideanSpace ℝ (Fin d))
    (hT : 0 < T) {W η κ' c ψ c' φ ε_bias ε_stat L_rate : ℝ}
    (hκ' : 0 ≤ κ')
    (hθ₀ : ∀ k : K, restrictCoords (activeCoords k)ᶜ (θ_seq 0 k) = 0)
    (hθ_step : ∀ t : Fin T, θ_seq (t.1 + 1) = decentralizedNPGStep η γ (θ_seq t.1) (w_seq t))
    (hw_zero : ∀ (t : Fin T) (k : K), restrictCoords (activeCoords k)ᶜ (w_seq t k) = 0)
    (hw_norm : ∀ (t : Fin T) (k : K), ‖w_seq t k‖ ≤ W)
    (hw_star_norm : ∀ (t : Fin T) (k : K), ‖w_star t k‖ ≤ W)
    (hlocalPol : LocalPolicyAssm G πParam
      (fun k θ_k s a_k ↦ restrictCoords (activeCoords k)
        (gradient (fun θ' ↦ Real.log ((πParam k θ' s a_k).toReal)) θ_k))
      (fun k θ_k ↦ restrictCoords (activeCoords k)ᶜ θ_k = 0) rad)
    (hQ : ∀ t : Fin T, QExpDecayProp G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) c ψ)
    (hV : ∀ t : Fin T, VExpDecayProp G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) c' φ)
    (hopt : ∀ (t : Fin T) (k : K) (u : EuclideanSpace ℝ (Fin d)), ‖u‖ ≤ W →
      localizedLoss
          (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) rad μ_ref ν_ref)
          (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq t.1))
          (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) ν) k (w_star t k) ≤
        localizedLoss
          (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) rad μ_ref ν_ref)
          (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq t.1))
          (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) ν) k u)
    (hcov : ∀ (t : Fin T) (k : K) (u : EuclideanSpace ℝ (Fin d)),
      localScoreCovQuad (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq t.1))
          (stateActionDist P hγ₀ hγ₁ π_star μ) k u ≤
        κ' * localScoreCovQuad (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq t.1))
          (fun sa ↦ (ν sa).toReal) k u)
    (hε_bias : ∀ (t : Fin T) (k : K),
      localizedLoss
          (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) rad μ_ref ν_ref)
          (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq t.1))
          (stateActionDist P hγ₀ hγ₁ π_star μ) k (w_star t k) ≤ ε_bias)
    (hε_stat : ∀ (t : Fin T) (k : K),
      localizedLoss
          (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) rad μ_ref ν_ref)
          (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq t.1))
          (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) ν) k (w_seq t k) -
        localizedLoss
          (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) rad μ_ref ν_ref)
          (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq t.1))
          (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) ν) k (w_star t k) ≤
        ε_stat)
    (hreg : have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT
      Finset.univ.inf' Finset.univ_nonempty (fun t : Fin T ↦
        expectedGlobalValue P r_rew hγ₀ hγ₁ π_star μ -
          expectedGlobalValue P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) μ) ≤
      L_rate + (1 / ((T : ℝ) * (1 - γ))) * ∑ t : Fin T,
        npgErrTerm P r_rew hγ₀ hγ₁ (stateActionDist P hγ₀ hγ₁ π_star μ)
          (fun k ↦ πParam k (θ_seq t.1 k)) (localScoreGrad πParam (θ_seq t.1)) (w_seq t)) :
    have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT
    Finset.univ.inf' Finset.univ_nonempty (fun t : Fin T ↦
      expectedGlobalValue P r_rew hγ₀ hγ₁ π_star μ -
        expectedGlobalValue P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) μ) ≤
      L_rate + Real.sqrt (κ' * ε_stat / (1 - γ) ^ 3) + Real.sqrt ε_bias / (1 - γ) +
        (c * ψ ^ (rad + 1) + c' * φ ^ (rad + 1)) / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hK : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hθ_zero : ∀ t : Fin T, ∀ k : K, restrictCoords (activeCoords k)ᶜ (θ_seq t.1 k) = 0 :=
    fun t k ↦ restrictCoords_compl_iterates_eq_zero η γ activeCoords θ_seq w_seq hθ₀ hθ_step
      hw_zero t.1 t.2.le k
  have herr_t : ∀ t : Fin T,
      npgErrTerm P r_rew hγ₀ hγ₁ (stateActionDist P hγ₀ hγ₁ π_star μ)
          (fun k ↦ πParam k (θ_seq t.1 k)) (localScoreGrad πParam (θ_seq t.1)) (w_seq t) ≤
        Real.sqrt ε_bias + Real.sqrt (κ' * ε_stat / (1 - γ)) +
          (c * ψ ^ (rad + 1) + c' * φ ^ (rad + 1)) := fun t ↦ by
    have hb := npgErrTerm_bound_step G P r_rew hγ₀ hγ₁ π_star μ ν rad μ_ref ν_ref s_ref
      activeCoords πParam (θ_seq t.1) (w_seq t) (w_star t) hκ' (hθ_zero t) (hw_zero t)
      (hw_norm t) (hw_star_norm t) hlocalPol (hQ t) (hV t) (hopt t) (hcov t)
    have ht1 : (1 / (Fintype.card K : ℝ)) * ∑ k : K,
          Real.sqrt (localizedLoss
            (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) rad μ_ref ν_ref)
            (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq t.1))
            (stateActionDist P hγ₀ hγ₁ π_star μ) k (w_star t k)) ≤ Real.sqrt ε_bias := by
      calc
        _ ≤ (1 / (Fintype.card K : ℝ)) * ∑ _k : K, Real.sqrt ε_bias :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun k _ ↦ Real.sqrt_le_sqrt (hε_bias t k)) (by positivity)
        _ = Real.sqrt ε_bias := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hK.ne']
    have ht3 : (1 / (Fintype.card K : ℝ)) * ∑ k : K,
          Real.sqrt ((κ' / (1 - γ)) *
            (localizedLoss
                (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) rad
                  μ_ref ν_ref)
                (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq t.1))
                (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) ν) k
                (w_seq t k) -
              localizedLoss
                (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) rad
                  μ_ref ν_ref)
                (localizedScoreGrad G activeCoords πParam rad s_ref (θ_seq t.1))
                (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) ν) k
                (w_star t k))) ≤ Real.sqrt (κ' * ε_stat / (1 - γ)) := by
      calc
        _ ≤ (1 / (Fintype.card K : ℝ)) * ∑ _k : K, Real.sqrt (κ' * ε_stat / (1 - γ)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ Real.sqrt_le_sqrt ?_)
              (by positivity)
            exact (mul_le_mul_of_nonneg_left (hε_stat t k)
              (by positivity : 0 ≤ κ' / (1 - γ))).trans_eq (by ring)
        _ = Real.sqrt (κ' * ε_stat / (1 - γ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hK.ne']
    linarith
  have hsum_err :
      (1 / ((T : ℝ) * (1 - γ))) *
        ∑ t : Fin T, npgErrTerm P r_rew hγ₀ hγ₁ (stateActionDist P hγ₀ hγ₁ π_star μ)
          (fun k ↦ πParam k (θ_seq t.1 k)) (localScoreGrad πParam (θ_seq t.1)) (w_seq t) ≤
      Real.sqrt (κ' * ε_stat / (1 - γ) ^ 3) + Real.sqrt ε_bias / (1 - γ) +
        (c * ψ ^ (rad + 1) + c' * φ ^ (rad + 1)) / (1 - γ) := by
    calc
      _ ≤ (1 / ((T : ℝ) * (1 - γ))) * ∑ _t : Fin T,
            (Real.sqrt ε_bias + Real.sqrt (κ' * ε_stat / (1 - γ)) +
              (c * ψ ^ (rad + 1) + c' * φ ^ (rad + 1))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ herr_t t) (by positivity)
      _ = (1 / (1 - γ)) * Real.sqrt (κ' * ε_stat / (1 - γ)) + Real.sqrt ε_bias / (1 - γ) +
            (c * ψ ^ (rad + 1) + c' * φ ^ (rad + 1)) / (1 - γ) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hT_pos.ne', h1γ.ne']
          ring
      _ = _ := by
          have hsq : (1 / (1 - γ)) * Real.sqrt (κ' * ε_stat / (1 - γ)) =
              Real.sqrt (κ' * ε_stat / (1 - γ) ^ 3) := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (1 - γ)), ← Real.sqrt_mul (by positivity)]
            congr 1; field_simp [h1γ.ne']
          rw [hsq]
  linarith

end ErrorDecomposition

end Papers.arxiv_2109_11692
