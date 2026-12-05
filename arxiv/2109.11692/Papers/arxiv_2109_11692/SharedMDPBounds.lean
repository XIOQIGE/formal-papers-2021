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

public import Papers.arxiv_2109_11692.Defs

import Papers.arxiv_2109_11692.SamplerStatisticalError
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Shared Visitation Normalization, Moment Inequalities, and MDP Uniform Bounds

Provides shared finite-MDP normalization, Cauchy–Schwarz / Jensen expectation envelopes, and
uniform boundedness estimates for local values, global values, global advantages, and localized
advantages across the centralized and decentralized Natural Policy Gradient proofs in
Alfano and Rebeschini (2021), *Dimension-Free Rates for Natural Policy Gradient in Multi-Agent
Reinforcement Learning* (`arXiv:2109.11692v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_11692.sum_stateActionVisitation_eq_one'`: double-sum normalization of
  `stateActionVisitation` over `GlobalState S` and `GlobalAction A`.
- `Papers.arxiv_2109_11692.sum_dist_mul_le_sqrt_sum_sq`: Jensen / Cauchy–Schwarz inequality for
  a finite probability distribution.
- `Papers.arxiv_2109_11692.hasSum_pmf_toReal_one`,
  `Papers.arxiv_2109_11692.summable_pmf_mul_of_abs_le`,
  `Papers.arxiv_2109_11692.tsum_pmf_mul_sqrt_le`,
  `Papers.arxiv_2109_11692.tsum_pmf_regret_envelope`: countable-space `PMF` summability,
  concave square-root Jensen bound, and stochastic regret-envelope averaging.
- `Papers.arxiv_2109_11692.abs_localValue_le`, `Papers.arxiv_2109_11692.abs_mdp_bounds`:
  policy-independent uniform bounds on `localValue`, `expectedGlobalValue`, `globalAdvantage`,
  and `localizedAdvantage`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2109_11692

/-! ### Visitation Normalization, Finite-Sum & Countable-PMF Moment Bounds -/

section SharedHelpers

/-- Double-sum normalization of discounted state-action visitation weights over
`GlobalState S` and `GlobalAction A`. -/
lemma sum_stateActionVisitation_eq_one' {K : Type*} [Fintype K] [DecidableEq K]
    {S : K → Type*} [∀ k, Fintype (S k)] {A : K → Type*} [∀ k, Fintype (A k)]
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k)) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : ∀ k, GlobalState S → PMF (A k))
    (ν : PMF (GlobalState S × GlobalAction A)) :
    ∑ s : GlobalState S, ∑ a : GlobalAction A,
      stateActionVisitation P hγ₀ hγ₁ π ν (s, a) = 1 :=
  (Fintype.sum_prod_type _).symm.trans (sum_stateActionVisitation_eq_one P hγ₀ hγ₁ π ν)

/-- Jensen / Cauchy–Schwarz inequality $\mathbb{E}_{(s,a) \sim d}[f(s, a)] \le
\sqrt{\mathbb{E}_{(s,a) \sim d}[f(s, a)^2]}$ for any nonnegative normalized distribution
`dist_sa` on a finite product `S' × A'`. -/
lemma sum_dist_mul_le_sqrt_sum_sq {S' A' : Type*} [Fintype S'] [Fintype A']
    {dist_sa : S' × A' → ℝ} (hnn : ∀ sa, 0 ≤ dist_sa sa)
    (hsum : ∑ s : S', ∑ a : A', dist_sa (s, a) = 1) (f : S' → A' → ℝ) :
    ∑ s : S', ∑ a : A', dist_sa (s, a) * f s a ≤
      Real.sqrt (∑ s : S', ∑ a : A', dist_sa (s, a) * (f s a) ^ 2) := by
  set M := ∑ s : S', ∑ a : A', dist_sa (s, a) * f s a
  set S₂ := ∑ s : S', ∑ a : A', dist_sa (s, a) * (f s a) ^ 2
  have hvar : 0 ≤ ∑ s : S', ∑ a : A', dist_sa (s, a) * (f s a - M) ^ 2 :=
    Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦ mul_nonneg (hnn _) (sq_nonneg _)
  have hex : ∑ s : S', ∑ a : A', dist_sa (s, a) * (f s a - M) ^ 2 = S₂ - M ^ 2 := by
    have hp : ∀ s a, dist_sa (s, a) * (f s a - M) ^ 2 = dist_sa (s, a) * (f s a) ^ 2 -
        2 * M * (dist_sa (s, a) * f s a) + M ^ 2 * dist_sa (s, a) := fun _ _ ↦ by ring
    simp_rw [hp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp only [M, S₂]; rw [hsum]; ring
  exact (le_abs_self M).trans_eq (Real.sqrt_sq_eq_abs M).symm |>.trans
    (Real.sqrt_le_sqrt (by linarith))

/-- Real-valued probability masses of any `PMF Ω` are summable with sum `1`. -/
lemma hasSum_pmf_toReal_one {Ω : Type*} (μ_Ω : PMF Ω) :
    HasSum (fun ω : Ω ↦ (μ_Ω ω).toReal) 1 := by
  have h := ENNReal.hasSum_toReal (f := fun ω ↦ μ_Ω ω) (by rw [μ_Ω.tsum_coe]; simp)
  have ht : (∑' ω : Ω, (μ_Ω ω).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun ω ↦ μ_Ω.apply_ne_top ω), μ_Ω.tsum_coe, ENNReal.toReal_one]
  rwa [ht] at h

/-- Any bounded observable `X : Ω → ℝ` is summable against the real-valued weights of `μ_Ω`. -/
lemma summable_pmf_mul_of_abs_le {Ω : Type*} (μ_Ω : PMF Ω)
    {X : Ω → ℝ} {B : ℝ} (hB : ∀ ω, |X ω| ≤ B) :
    Summable (fun ω : Ω ↦ (μ_Ω ω).toReal * X ω) := by
  refine ((hasSum_pmf_toReal_one μ_Ω).summable.mul_left (max B 0)).of_norm_bounded fun ω ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hB ω).trans (le_max_left B 0)) ENNReal.toReal_nonneg

/-- Concave Jensen inequality for `Real.sqrt` under expectation over a countable `PMF Ω`:
$\mathbb{E}_\omega[\sqrt{X(\omega)}] \le \sqrt{\mathbb{E}_\omega[X(\omega)]}$. -/
lemma tsum_pmf_mul_sqrt_le {Ω : Type*} (μ_Ω : PMF Ω) {X : Ω → ℝ}
    (hnn : ∀ ω, 0 ≤ X ω) {B : ℝ} (hB : ∀ ω, X ω ≤ B) :
    ∑' ω : Ω, (μ_Ω ω).toReal * Real.sqrt (X ω) ≤
      Real.sqrt (∑' ω : Ω, (μ_Ω ω).toReal * X ω) := by
  have hsX := summable_pmf_mul_of_abs_le μ_Ω fun ω ↦ (abs_of_nonneg (hnn ω)).symm ▸ hB ω
  have hsSq := summable_pmf_mul_of_abs_le μ_Ω (B := Real.sqrt (max B 0)) fun ω ↦
    (abs_of_nonneg (Real.sqrt_nonneg _)).symm ▸ Real.sqrt_le_sqrt ((hB ω).trans (le_max_left B 0))
  set M := ∑' ω : Ω, (μ_Ω ω).toReal * Real.sqrt (X ω)
  set S := ∑' ω : Ω, (μ_Ω ω).toReal * X ω
  have hM : 0 ≤ M := tsum_nonneg fun ω ↦ mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)
  have hpt : (fun ω : Ω ↦ (μ_Ω ω).toReal * (Real.sqrt (X ω) - M) ^ 2) = fun ω ↦
      ((μ_Ω ω).toReal * X ω - 2 * M * ((μ_Ω ω).toReal * Real.sqrt (X ω))) +
        M ^ 2 * (μ_Ω ω).toReal := funext fun ω ↦ by
    have hsq := Real.sq_sqrt (hnn ω); ring_nf; rw [hsq]; ring
  have hvar : 0 ≤ ∑' ω : Ω, (μ_Ω ω).toReal * (Real.sqrt (X ω) - M) ^ 2 :=
    tsum_nonneg fun ω ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have heq : ∑' ω : Ω, (μ_Ω ω).toReal * (Real.sqrt (X ω) - M) ^ 2 = S - M ^ 2 := by
    rw [hpt, (hsX.sub (hsSq.mul_left (2 * M))).tsum_add
        ((hasSum_pmf_toReal_one μ_Ω).summable.mul_left (M ^ 2)),
      hsX.tsum_sub (hsSq.mul_left (2 * M)), tsum_mul_left, tsum_mul_left,
      (hasSum_pmf_toReal_one μ_Ω).tsum_eq]
    dsimp only [M, S]; ring
  exact (Real.sqrt_sq hM).symm.trans_le (Real.sqrt_le_sqrt (by linarith))

/-- Expectation-averaging envelope converting per-trajectory regret bounds involving sums of
$\sqrt{L_b(\omega, t, k)} + \sqrt{\frac{\kappa}{1 - \gamma} L_s(\omega, t, k)}$ into the
expectation-level bound with $\sqrt{\kappa \varepsilon_{\mathrm{stat}} / (1 - \gamma)^3} +
\sqrt{\varepsilon_{\mathrm{bias}}} / (1 - \gamma) + \varepsilon_{\mathrm{loc}} / (1 - \gamma)$. -/
lemma tsum_pmf_regret_envelope {Ω K' : Type*} [Fintype K'] [Nonempty K'] {T : ℕ}
    (μ_Ω : PMF Ω) (hT : 0 < T) {γ κ ε_bias ε_stat C₀ eps_loc M_F B_loss : ℝ}
    (h1γ : 0 < 1 - γ) (hκ : 0 ≤ κ) (F : Ω → ℝ) (L_b L_s : Ω → Fin T → K' → ℝ)
    (hF_bdd : ∀ ω, |F ω| ≤ M_F) (hLb_nn : ∀ ω t k, 0 ≤ L_b ω t k)
    (hLs_nn : ∀ ω t k, 0 ≤ L_s ω t k) (hLb_bdd : ∀ ω t k, L_b ω t k ≤ B_loss)
    (hLs_bdd : ∀ ω t k, L_s ω t k ≤ B_loss)
    (htraj : ∀ ω : Ω, F ω ≤ C₀ + (1 / ((T : ℝ) * (1 - γ))) * ∑ t : Fin T,
      (eps_loc + (1 / (Fintype.card K' : ℝ)) * ∑ k : K',
        (Real.sqrt (L_b ω t k) + Real.sqrt ((κ / (1 - γ)) * L_s ω t k))))
    (hε_bias : ∀ t k, ∑' ω : Ω, (μ_Ω ω).toReal * L_b ω t k ≤ ε_bias)
    (hε_stat : ∀ t k, ∑' ω : Ω, (μ_Ω ω).toReal * L_s ω t k ≤ ε_stat) :
    ∑' ω : Ω, (μ_Ω ω).toReal * F ω ≤ C₀ + Real.sqrt (κ * ε_stat / (1 - γ) ^ 3) +
      Real.sqrt ε_bias / (1 - γ) + eps_loc / (1 - γ) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hK' : (0 : ℝ) < Fintype.card K' := Nat.cast_pos.mpr Fintype.card_pos
  have hsF := summable_pmf_mul_of_abs_le μ_Ω hF_bdd
  have hsLb : ∀ t k, Summable (fun ω : Ω ↦ (μ_Ω ω).toReal * Real.sqrt (L_b ω t k)) :=
    fun t k ↦ summable_pmf_mul_of_abs_le μ_Ω (B := Real.sqrt (max B_loss 0)) fun ω ↦
      (abs_of_nonneg (Real.sqrt_nonneg _)).symm ▸
        Real.sqrt_le_sqrt ((hLb_bdd ω t k).trans (le_max_left _ _))
  have hsLs : ∀ t k,
      Summable (fun ω : Ω ↦ (μ_Ω ω).toReal * Real.sqrt ((κ / (1 - γ)) * L_s ω t k)) :=
    fun t k ↦ summable_pmf_mul_of_abs_le μ_Ω (B := Real.sqrt ((κ / (1 - γ)) * max B_loss 0))
      fun ω ↦ (abs_of_nonneg (Real.sqrt_nonneg _)).symm ▸ Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left ((hLs_bdd ω t k).trans (le_max_left _ _)) (by positivity))
  set C₁ := C₀ + eps_loc / (1 - γ)
  set α : ℝ := 1 / ((T : ℝ) * (1 - γ) * (Fintype.card K' : ℝ))
  have hα : 0 ≤ α := by positivity
  have hsTerm : ∀ t k, Summable (fun ω : Ω ↦ α * ((μ_Ω ω).toReal * Real.sqrt (L_b ω t k) +
      (μ_Ω ω).toReal * Real.sqrt ((κ / (1 - γ)) * L_s ω t k))) :=
    fun t k ↦ ((hsLb t k).add (hsLs t k)).mul_left α
  have hrhs : (fun ω : Ω ↦ (μ_Ω ω).toReal *
      (C₀ + (1 / ((T : ℝ) * (1 - γ))) * ∑ t : Fin T, (eps_loc + (1 / (Fintype.card K' : ℝ)) *
        ∑ k : K', (Real.sqrt (L_b ω t k) + Real.sqrt ((κ / (1 - γ)) * L_s ω t k))))) =
      fun ω ↦ C₁ * (μ_Ω ω).toReal + ∑ t : Fin T, ∑ k : K', α * ((μ_Ω ω).toReal *
        Real.sqrt (L_b ω t k) + (μ_Ω ω).toReal * Real.sqrt ((κ / (1 - γ)) * L_s ω t k)) :=
    funext fun ω ↦ by
      conv_lhs =>
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
      have h1 : (μ_Ω ω).toReal * C₀ + (μ_Ω ω).toReal * (1 / ((T : ℝ) * (1 - γ)) *
          ((T : ℝ) * eps_loc)) = C₁ * (μ_Ω ω).toReal := by
        dsimp only [C₁]; field_simp [hT_pos.ne', h1γ.ne']
      have h2 : (μ_Ω ω).toReal * (1 / ((T : ℝ) * (1 - γ)) * (1 / (Fintype.card K' : ℝ) *
          (∑ t : Fin T, ∑ k : K', Real.sqrt (L_b ω t k) +
            ∑ t : Fin T, ∑ k : K', Real.sqrt ((κ / (1 - γ)) * L_s ω t k)))) =
          ∑ t : Fin T, ∑ k : K', α * ((μ_Ω ω).toReal * Real.sqrt (L_b ω t k) +
            (μ_Ω ω).toReal * Real.sqrt ((κ / (1 - γ)) * L_s ω t k)) := by
        simp_rw [mul_add, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [α]; field_simp [hT_pos.ne', h1γ.ne', hK'.ne']
      rw [mul_add, mul_add]; linarith
  have hsSum : Summable (fun ω : Ω ↦ ∑ t : Fin T, ∑ k : K', α * ((μ_Ω ω).toReal *
      Real.sqrt (L_b ω t k) + (μ_Ω ω).toReal * Real.sqrt ((κ / (1 - γ)) * L_s ω t k))) :=
    summable_sum fun t _ ↦ summable_sum fun k _ ↦ hsTerm t k
  have hsAll := ((hasSum_pmf_toReal_one μ_Ω).summable.mul_left C₁).add hsSum
  have h1 := hsF.tsum_le_tsum
    (fun ω ↦ mul_le_mul_of_nonneg_left (htraj ω) ENNReal.toReal_nonneg) (hrhs ▸ hsAll)
  rw [hrhs, Summable.tsum_add ((hasSum_pmf_toReal_one μ_Ω).summable.mul_left C₁) hsSum,
    tsum_mul_left, (hasSum_pmf_toReal_one μ_Ω).tsum_eq, mul_one,
    Summable.tsum_finsetSum fun t _ ↦ summable_sum fun k _ ↦ hsTerm t k] at h1
  have htk : ∀ t k, (∑' ω : Ω, (μ_Ω ω).toReal * Real.sqrt (L_b ω t k)) +
      ∑' ω : Ω, (μ_Ω ω).toReal * Real.sqrt ((κ / (1 - γ)) * L_s ω t k) ≤
      Real.sqrt ε_bias + Real.sqrt (κ * ε_stat / (1 - γ)) := fun t k ↦ by
    refine add_le_add ((tsum_pmf_mul_sqrt_le μ_Ω (fun ω ↦ hLb_nn ω t k)
      (fun ω ↦ hLb_bdd ω t k)).trans (Real.sqrt_le_sqrt (hε_bias t k))) ?_
    refine (tsum_pmf_mul_sqrt_le μ_Ω (fun ω ↦ mul_nonneg (by positivity) (hLs_nn ω t k))
      (fun ω ↦ mul_le_mul_of_nonneg_left (hLs_bdd ω t k) (by positivity))).trans ?_
    rw [show (∑' ω : Ω, (μ_Ω ω).toReal * ((κ / (1 - γ)) * L_s ω t k)) =
        (κ / (1 - γ)) * ∑' ω : Ω, (μ_Ω ω).toReal * L_s ω t k from by
      rw [← tsum_mul_left]; exact tsum_congr fun ω ↦ by ring]
    exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left (hε_stat t k) (by positivity)).trans_eq
      (by ring))
  have hswap : ∑ t : Fin T, ∑' ω : Ω, ∑ k : K', α * ((μ_Ω ω).toReal * Real.sqrt (L_b ω t k) +
      (μ_Ω ω).toReal * Real.sqrt ((κ / (1 - γ)) * L_s ω t k)) ≤
      Real.sqrt (κ * ε_stat / (1 - γ) ^ 3) + Real.sqrt ε_bias / (1 - γ) := by
    calc _ = ∑ t : Fin T, ∑ k : K', α * ((∑' ω : Ω, (μ_Ω ω).toReal * Real.sqrt (L_b ω t k)) +
            ∑' ω : Ω, (μ_Ω ω).toReal * Real.sqrt ((κ / (1 - γ)) * L_s ω t k)) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Summable.tsum_finsetSum fun k _ ↦ hsTerm t k]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [tsum_mul_left, (hsLb t k).tsum_add (hsLs t k)]
      _ ≤ ∑ _t : Fin T, ∑ _k : K', α * (Real.sqrt ε_bias + Real.sqrt (κ * ε_stat / (1 - γ))) :=
          Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (htk t k) hα
      _ = (1 / (1 - γ)) * Real.sqrt (κ * ε_stat / (1 - γ)) + Real.sqrt ε_bias / (1 - γ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [α]; field_simp [hT_pos.ne', h1γ.ne', hK'.ne']; ring
      _ = _ := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (1 - γ)), ← Real.sqrt_mul (by positivity)]
          congr 2; field_simp [h1γ.ne']
  linarith

end SharedHelpers

/-! ### Policy-Independent Uniform MDP Boundedness Estimates -/

section MDPBounds

/-- Uniform policy-independent bound on local rewards and `localValue` for any finite factored
multi-agent MDP. -/
lemma abs_localValue_le {K : Type*} [Fintype K] [DecidableEq K]
    {S : K → Type*} [∀ k, Fintype (S k)] {A : K → Type*} [∀ k, Fintype (A k)]
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k)) (r : ∀ k, S k → A k → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    let R_max : ℝ := ∑ k : K, ∑ s_k : S k, ∑ a_k : A k, |r k s_k a_k|
    0 ≤ R_max ∧ (∀ (k : K) (s_k : S k) (a_k : A k), |r k s_k a_k| ≤ R_max) ∧
      ∀ (π : ∀ k, GlobalState S → PMF (A k)) (k : K) (s : GlobalState S),
        |localValue P r hγ₀ hγ₁ π k s| ≤ R_max / (1 - γ) := by
  classical
  intro R_max
  have hR_nn : 0 ≤ R_max := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hr_le : ∀ (k : K) (s_k : S k) (a_k : A k), |r k s_k a_k| ≤ R_max := fun k s_k a_k ↦
    (Finset.single_le_sum (f := fun a' ↦ |r k s_k a'|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ a_k)).trans <|
    (Finset.single_le_sum (f := fun s' ↦ ∑ a', |r k s' a'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s_k)).trans
    (Finset.single_le_sum (f := fun j ↦ ∑ s', ∑ a', |r j s' a'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ k))
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  refine ⟨hR_nn, hr_le, fun π k s ↦ ?_⟩
  have hflow := ProbabilityTheory.sum_policyOccupancyFlow_mul_reward (globalTrans P)
    (fun s' a' ↦ r k (s' k) (a' k)) hγ₀ hγ₁ (fun s' ↦ if s' = s then (1 : ℝ) else 0)
    (globalPolicy π)
  have hrhs : ∑ s', (if s' = s then (1 : ℝ) else 0) * ProbabilityTheory.randPolicyValue
      (globalTrans P) (fun s'' a'' ↦ r k (s'' k) (a'' k)) hγ₀ hγ₁ (globalPolicy π) s' =
      localValue P r hγ₀ hγ₁ π k s := by simp [localValue_apply]
  rw [hrhs] at hflow; rw [← hflow]
  set occ := ProbabilityTheory.stateOccupancy (globalTrans P) hγ₀ hγ₁
    (fun s' ↦ if s' = s then (1 : ℝ) else 0) (globalPolicy π)
  have hocc_nn : ∀ s', 0 ≤ occ s' := ProbabilityTheory.stateOccupancy_nonneg (globalTrans P)
    hγ₀ hγ₁ (fun s' ↦ by split_ifs <;> norm_num) (globalPolicy π)
  have hsum_occ : ∑ s' : GlobalState S, occ s' = 1 / (1 - γ) := by
    have hf : ∑ s', (occ s' - γ * ∑ u, ∑ a, occ u * (globalPolicy π u a).toReal *
        (globalTrans P u a s').toReal) = ∑ s', if s' = s then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun s' _ ↦ ProbabilityTheory.stateOccupancy_flow_eq (globalTrans P)
        hγ₀ hγ₁ (fun u ↦ if u = s then (1 : ℝ) else 0) (globalPolicy π) s'
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hf
    have htr : ∑ s', ∑ u, ∑ a, occ u * (globalPolicy π u a).toReal *
        (globalTrans P u a s').toReal = ∑ u, occ u := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]; simp only [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
    have h1 : (∑ s' : GlobalState S, if s' = s then (1 : ℝ) else 0) = 1 := by simp
    rw [htr, h1] at hf; exact eq_div_of_mul_eq h1γ.ne' (by linarith)
  calc |∑ s', ∑ a', ProbabilityTheory.policyOccupancyFlow (globalTrans P) hγ₀ hγ₁
          (fun u ↦ if u = s then (1 : ℝ) else 0) (globalPolicy π) (s', a') * r k (s' k) (a' k)|
      ≤ ∑ s', ∑ a', occ s' * (globalPolicy π s' a').toReal * R_max := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a' _ ↦ ?_))
        rw [ProbabilityTheory.policyOccupancyFlow_apply, abs_mul,
          abs_of_nonneg (mul_nonneg (hocc_nn s') ENNReal.toReal_nonneg)]
        exact mul_le_mul_of_nonneg_left (hr_le k (s' k) (a' k))
          (mul_nonneg (hocc_nn s') ENNReal.toReal_nonneg)
    _ = R_max / (1 - γ) := by
        have hp : (∑ s', ∑ a', occ s' * (globalPolicy π s' a').toReal * R_max) =
            (∑ s', occ s') * R_max := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
        rw [hp, hsum_occ]; ring

/-- Uniform policy-independent bounds `M_V, M_A ≥ 0` on `expectedGlobalValue`, `globalAdvantage`,
and `localizedAdvantage` for any finite factored multi-agent MDP. -/
lemma abs_mdp_bounds {K : Type*} [Fintype K] [DecidableEq K]
    {S : K → Type*} [∀ k, Fintype (S k)] {A : K → Type*} [∀ k, Fintype (A k)]
    (G : SimpleGraph K) (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (rad : ℕ)
    (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A)) :
    ∃ M_V M_A : ℝ, 0 ≤ M_V ∧ 0 ≤ M_A ∧
      (∀ π μ, |expectedGlobalValue P r hγ₀ hγ₁ π μ| ≤ M_V) ∧
      (∀ π s a, |globalAdvantage P r hγ₀ hγ₁ π s a| ≤ M_A) ∧
      (∀ π k s a, |localizedAdvantage G P r hγ₀ hγ₁ π rad μ_ref ν_ref k s a| ≤ M_A) := by
  obtain ⟨hR_nn, hr_le, hV⟩ := abs_localValue_le P r hγ₀ hγ₁
  set R_max := ∑ k : K, ∑ s_k : S k, ∑ a_k : A k, |r k s_k a_k|
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hQ : ∀ π k s a, |localQ P r hγ₀ hγ₁ π k s a| ≤ R_max + γ * (R_max / (1 - γ)) :=
    fun π k s a ↦ by
      rw [localQ_eq_add_sum]
      calc |r k (s k) (a k) + γ * ∑ s', (globalTrans P s a s').toReal *
              localValue P r hγ₀ hγ₁ π k s'|
          ≤ |r k (s k) (a k)| + γ * ∑ s', (globalTrans P s a s').toReal *
              |localValue P r hγ₀ hγ₁ π k s'| := by
            refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
            rw [abs_mul, abs_of_nonneg hγ₀]
            exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun s' _ ↦ by
                rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])) hγ₀
        _ ≤ R_max + γ * ∑ s', (globalTrans P s a s').toReal * (R_max / (1 - γ)) :=
            add_le_add (hr_le k (s k) (a k))
              (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s' _ ↦
                mul_le_mul_of_nonneg_left (hV π k s') ENNReal.toReal_nonneg) hγ₀)
        _ = R_max + γ * (R_max / (1 - γ)) := by
            rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  set M_V := R_max / (1 - γ)
  set M_A := 2 * (R_max / (1 - γ)) + R_max
  have hle : γ * (R_max / (1 - γ)) ≤ M_V := mul_le_of_le_one_left (div_nonneg hR_nn h1γ.le) hγ₁.le
  refine ⟨M_V, M_A, by positivity, by positivity, fun π μ ↦ ?_, fun π s a ↦ ?_, fun π k s a ↦ ?_⟩
  · have havg : ∀ (f : K → ℝ), (∀ k, |f k| ≤ M_V) → |(1 / (Fintype.card K : ℝ)) * ∑ k, f k| ≤ M_V :=
      fun f hf ↦ by
        by_cases hK0 : Fintype.card K = 0
        · have : IsEmpty K := Fintype.card_eq_zero_iff.mp hK0
          rw [Finset.sum_eq_zero fun k _ ↦ isEmptyElim k, mul_zero, abs_zero]
          positivity
        have hK : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK0)
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hK)]
        calc _ ≤ (1 / (Fintype.card K : ℝ)) * ∑ k : K, |f k| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (1 / (Fintype.card K : ℝ)) * ∑ _k : K, M_V :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hf k) (by positivity)
          _ = M_V := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hK.ne']
    rw [expectedGlobalValue_def]
    simp_rw [globalValue_def]
    calc _ ≤ ∑ s, (μ s).toReal * M_V := (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun s _ ↦ by
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              exact mul_le_mul_of_nonneg_left (havg (fun k ↦ localValue P r hγ₀ hγ₁ π k s)
                fun k ↦ hV π k s) ENNReal.toReal_nonneg)
      _ = M_V := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  · have hloc : ∀ k, |localAdvantage P r hγ₀ hγ₁ π k s a| ≤ M_A := fun k ↦ by
      rw [localAdvantage_def]
      exact (abs_sub _ _).trans (by linarith [hQ π k s a, hV π k s])
    by_cases hK0 : Fintype.card K = 0
    · have : IsEmpty K := Fintype.card_eq_zero_iff.mp hK0
      simpa [globalAdvantage_def] using show 0 ≤ M_A by positivity
    have hK : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK0)
    rw [globalAdvantage_def, abs_mul, abs_of_pos (one_div_pos.mpr hK)]
    calc _ ≤ (1 / (Fintype.card K : ℝ)) * ∑ k : K, |localAdvantage P r hγ₀ hγ₁ π k s a| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (Fintype.card K : ℝ)) * ∑ _k : K, M_A :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hloc k) (by positivity)
      _ = M_A := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hK.ne']
  · have hlQ : |localizedQ G P r hγ₀ hγ₁ π rad ν_ref k s a| ≤ R_max + γ * M_V := by
      rw [localizedQ_def]
      calc _ ≤ ∑ sa', (ν_ref sa').toReal * (R_max + γ * M_V) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun sa' _ ↦ by
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              exact mul_le_mul_of_nonneg_left (hQ π k _ _) ENNReal.toReal_nonneg)
        _ = R_max + γ * M_V := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    have hlV : |localizedValue G P r hγ₀ hγ₁ π rad μ_ref k s| ≤ M_V := by
      rw [localizedValue_def]
      calc _ ≤ ∑ s', (μ_ref s').toReal * M_V := (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun s' _ ↦ by
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              exact mul_le_mul_of_nonneg_left (hV π k _) ENNReal.toReal_nonneg)
        _ = M_V := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    rw [localizedAdvantage_def]; exact (abs_sub _ _).trans (by linarith)

end MDPBounds

end Papers.arxiv_2109_11692
