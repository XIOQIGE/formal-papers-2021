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

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Papers.arxiv_2109_11692.Defs

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Statistical Error and Decentralized Geometric-Horizon Sampler

Formalizes Appendix F, Algorithm 2, and
Proposition 19 of Alfano and Rebeschini (2021), *Dimension-Free Rates for Natural Policy Gradient
in Multi-Agent Reinforcement Learning* (`arXiv:2109.11692v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_11692.nStepStateActionPMF`,
  `Papers.arxiv_2109_11692.tsum_geom_nStepStateActionPMF_eq_stateActionVisitation`,
  `Papers.arxiv_2109_11692.visitationSamplerPMF`: $h$-step trajectory distribution and exact
  geometric-horizon visitation law for Algorithm 2.
- `Papers.arxiv_2109_11692.tsum_geom_episode_length`,
  `Papers.arxiv_2109_11692.sampler_total_expected_length`,
  `Papers.arxiv_2109_11692.tsum_geom_sq_episode_length`: exact expected episode length
  $2 / (1 - \gamma)$ and second-moment horizon identities.
- `Papers.arxiv_2109_11692.rolloutTrajPMF`, `Papers.arxiv_2109_11692.alg2SamplerPMF`,
  `Papers.arxiv_2109_11692.tsum_geom_rollout_eq_localQ`,
  `Papers.arxiv_2109_11692.tsum_geom_rollout_eq_localValue`,
  `Papers.arxiv_2109_11692.tsum_phase2AdvantageEst_eq_localizedAdvantage`,
  `Papers.arxiv_2109_11692.tsum_alg2StochGrad_eq_gradient_localizedLoss`,
  `Papers.arxiv_2109_11692.tsum_alg2StochGrad_norm_sq_le`: unbiasedness and second-moment bound
  for Algorithm 2's Q, value, advantage, and stochastic-gradient estimators.
- `Papers.arxiv_2109_11692.spgdStep`, `Papers.arxiv_2109_11692.spgd_convergence_closedBall`,
  `Papers.arxiv_2109_11692.spgd_localizedLoss_stat_bound`: Hilbert-space stochastic projected
  gradient descent via `Optimization.metricProj` and Proposition 19.

## Source correspondence

Corresponds to `MARL_NPG.tex` (`arXiv:2109.11692v1`):
- Appendix F, Algorithm 2, and Proposition 19.

## Formalization Notes

In `Algorithm 2` (`\label{alg:sampler}`, `MARL_NPG.tex` lines 881–899 vs. line 429):
(i) lines 893 and 896 accumulate rewards only over `h' > h` rather than `h' \ge h`, omitting the
initial reward `r_k(s_k(h), a_k(h))`, biasing `\widehat{Q}_k` and `\widehat{V}_k`, and reducing
Phase 2's expected length to `\gamma / (1 - \gamma)`; (ii) lines 893 and 896 write "with
termination probability `\gamma`" instead of continuation probability `\gamma` (termination
probability `1 - \gamma`); and (iii) lines 893 and 896 drop the agent subscript `k` from
`r_k(s_k(h'), a_k(h'))`. In `Proposition 19` (lines 874–876), the proof states a uniform
pointwise bound `\|v_t\| \le \rho`, whereas geometric rollout lengths are unbounded when
`\gamma > 0`; the second-moment bound `\mathbb{E}[\|v_t\|^2] \le \rho^2` holds and suffices for
SPGD. See `Alg2Rollout.lean`, `Alg2UnbiasedMoment.lean`, and `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2109_11692

/-! ### Geometric-Horizon Distributions, Moments, and Abel Summation -/

section GeometricHorizonMoments

private lemma pmf_toReal_le_one {α : Type*} (p : PMF α) (x : α) : (p x).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one.symm ▸ PMF.coe_le_one p x)

/-- Geometric horizon distribution $P(H = n) = (1 - \gamma) \gamma^n$ on $\mathbb{N}$ for
$0 \le \gamma < 1$, governing continuation with probability $\gamma$ and termination with
probability $1 - \gamma$ in Algorithm 2. -/
def geomPMF {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : PMF ℕ :=
  ⟨fun n ↦ ENNReal.ofReal ((1 - γ) * γ ^ n), by
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
    have hsum_real : HasSum (fun n : ℕ ↦ (1 - γ) * γ ^ n) 1 := by
      have h := (hasSum_geometric_of_lt_one hγ₀ hγ₁).mul_left (1 - γ)
      rwa [mul_inv_cancel₀ h1γ.ne'] at h
    let f_nn : ℕ → ℝ≥0 := fun n ↦
      ⟨(1 - γ) * γ ^ n, mul_nonneg h1γ.le (pow_nonneg hγ₀ n)⟩
    have hsum_nn : HasSum f_nn 1 := NNReal.hasSum_coe.mp hsum_real
    have hsum_enn : HasSum (fun n ↦ (f_nn n : ℝ≥0∞)) 1 := ENNReal.hasSum_coe.mpr hsum_nn
    refine hsum_enn.congr_fun fun n ↦ ?_
    exact ENNReal.ofReal_eq_coe_nnreal (mul_nonneg h1γ.le (pow_nonneg hγ₀ n))⟩

/-- Point mass of `geomPMF hγ₀ hγ₁` in `ℝ≥0∞`. -/
@[simp, grind =]
lemma geomPMF_apply {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (n : ℕ) :
    geomPMF hγ₀ hγ₁ n = ENNReal.ofReal ((1 - γ) * γ ^ n) := by rfl

/-- Real-valued point mass `(1 - γ) * γ ^ n` of `geomPMF hγ₀ hγ₁`. -/
@[grind =]
lemma geomPMF_toReal_apply {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (n : ℕ) :
    (geomPMF hγ₀ hγ₁ n).toReal = (1 - γ) * γ ^ n := by
  rw [geomPMF_apply, ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hγ₁.le) (pow_nonneg hγ₀ n))]

/-- `HasSum` form of the expected length $\sum_{h=0}^\infty (h + 1)(1 - \gamma)\gamma^h =
\frac{1}{1 - \gamma}$ of a single geometric-horizon rollout phase. -/
lemma hasSum_geom_episode_length {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    HasSum (fun h : ℕ ↦ ((h : ℝ) + 1) * ((1 - γ) * γ ^ h)) (1 / (1 - γ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hnorm : ‖γ‖ < 1 := by
    rw [Real.norm_of_nonneg hγ₀]
    exact hγ₁
  have h0 := (hasSum_geometric_of_lt_one hγ₀ hγ₁).mul_left (1 - γ)
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left (1 - γ)
  have hcomb := h1.add h0
  have hval : (1 - γ) * (γ / (1 - γ) ^ 2) + (1 - γ) * (1 - γ)⁻¹ = 1 / (1 - γ) := by
    field_simp [h1γ.ne']
    ring
  rw [hval] at hcomb
  exact hcomb.congr_fun fun h ↦ by ring

/-- Summability of `h ↦ ((h : ℝ) + 1) * ((1 - γ) * γ ^ h)` for `0 ≤ γ < 1`. -/
lemma summable_geom_episode_length {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    Summable (fun h : ℕ ↦ ((h : ℝ) + 1) * ((1 - γ) * γ ^ h)) :=
  (hasSum_geom_episode_length hγ₀ hγ₁).summable

/-- Expected number of environment steps in a single geometric-horizon phase of Algorithm 2:
$\sum_{h=0}^\infty (h + 1)(1 - \gamma)\gamma^h = \frac{1}{1 - \gamma}$. -/
theorem tsum_geom_episode_length {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (∑' h : ℕ, ((h : ℝ) + 1) * ((1 - γ) * γ ^ h)) = 1 / (1 - γ) :=
  (hasSum_geom_episode_length hγ₀ hγ₁).tsum_eq

/-- Total expected episode length of Algorithm 2 across its two geometric-horizon phases
($d^\pi_\nu$ visitation loop plus Q/V rollout) equals $\frac{2}{1 - \gamma}$. -/
theorem sampler_total_expected_length {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (∑' h : ℕ, ((h : ℝ) + 1) * ((1 - γ) * γ ^ h)) +
      (∑' ℓ : ℕ, ((ℓ : ℝ) + 1) * ((1 - γ) * γ ^ ℓ)) = 2 / (1 - γ) := by
  rw [tsum_geom_episode_length hγ₀ hγ₁]
  ring

/-- Summability of `ℓ ↦ ((ℓ : ℝ) + 1) ^ 2 * ((1 - γ) * γ ^ ℓ)` for `0 ≤ γ < 1`. -/
lemma summable_geom_sq_episode_length {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    Summable (fun ℓ : ℕ ↦ ((ℓ : ℝ) + 1) ^ 2 * ((1 - γ) * γ ^ ℓ)) := by
  have hnorm : ‖γ‖ < 1 := by
    rw [Real.norm_of_nonneg hγ₀]
    exact hγ₁
  have hs2 : Summable (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 2 * γ ^ ℓ) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
  have hs1 : Summable (fun ℓ : ℕ ↦ (ℓ : ℝ) * γ ^ ℓ) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
  have hs0 : Summable (fun ℓ : ℕ ↦ γ ^ ℓ) :=
    (hasSum_geometric_of_lt_one hγ₀ hγ₁).summable
  have hM : Summable (fun ℓ : ℕ ↦ ((ℓ : ℝ) + 1) ^ 2 * γ ^ ℓ) := by
    refine ((hs2.add (hs1.mul_left 2)).add hs0).congr fun ℓ ↦ ?_
    ring
  exact (hM.mul_left (1 - γ)).congr fun ℓ ↦ by ring

/-- Exact second moment of a geometric-horizon rollout length:
$\sum_{\ell=0}^\infty (\ell + 1)^2 (1 - \gamma)\gamma^\ell = \frac{1 + \gamma}{(1 - \gamma)^2}$. -/
theorem tsum_geom_sq_episode_length {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (∑' ℓ : ℕ, ((ℓ : ℝ) + 1) ^ 2 * ((1 - γ) * γ ^ ℓ)) = (1 + γ) / (1 - γ) ^ 2 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hnorm : ‖γ‖ < 1 := by
    rw [Real.norm_of_nonneg hγ₀]
    exact hγ₁
  have hs2 : Summable (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 2 * γ ^ ℓ) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
  have hs1 : HasSum (fun ℓ : ℕ ↦ (ℓ : ℝ) * γ ^ ℓ) (γ / (1 - γ) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hs0 : HasSum (fun ℓ : ℕ ↦ γ ^ ℓ) (1 - γ)⁻¹ :=
    hasSum_geometric_of_lt_one hγ₀ hγ₁
  have hM_decomp : (∑' ℓ : ℕ, ((ℓ : ℝ) + 1) ^ 2 * γ ^ ℓ) =
      (∑' ℓ : ℕ, (ℓ : ℝ) ^ 2 * γ ^ ℓ) + 2 * (γ / (1 - γ) ^ 2) + (1 - γ)⁻¹ := by
    have hlin := ((hs2.hasSum.add (hs1.mul_left 2)).add hs0).tsum_eq
    rw [← hlin]
    exact tsum_congr fun ℓ ↦ by ring
  have hshift : (∑' ℓ : ℕ, (ℓ : ℝ) ^ 2 * γ ^ ℓ) =
      γ * (∑' ℓ : ℕ, ((ℓ : ℝ) + 1) ^ 2 * γ ^ ℓ) := by
    rw [hs2.tsum_eq_zero_add]
    have hz : ((0 : ℕ) : ℝ) ^ 2 * γ ^ 0 = 0 := by ring
    rw [hz, zero_add, ← tsum_mul_left]
    exact tsum_congr fun ℓ ↦ by rw [Nat.cast_add, Nat.cast_one, pow_succ']; ring
  have hlhs : (∑' ℓ : ℕ, ((ℓ : ℝ) + 1) ^ 2 * ((1 - γ) * γ ^ ℓ)) =
      (1 - γ) * (∑' ℓ : ℕ, ((ℓ : ℝ) + 1) ^ 2 * γ ^ ℓ) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun ℓ ↦ by ring
  rw [hlhs]
  have hdiff : (1 - γ) * (∑' ℓ : ℕ, ((ℓ : ℝ) + 1) ^ 2 * γ ^ ℓ) =
      2 * (γ / (1 - γ) ^ 2) + (1 - γ)⁻¹ := by
    linarith
  rw [hdiff]
  field_simp [h1γ.ne']
  ring

/-- Upper bound $\sum_{\ell=0}^\infty (\ell + 1)^2 (1 - \gamma)\gamma^\ell \le
\frac{2}{(1 - \gamma)^2}$ for $0 \le \gamma < 1$. -/
lemma tsum_geom_sq_episode_length_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (∑' ℓ : ℕ, ((ℓ : ℝ) + 1) ^ 2 * ((1 - γ) * γ ^ ℓ)) ≤ 2 / (1 - γ) ^ 2 := by
  rw [tsum_geom_sq_episode_length hγ₀ hγ₁]
  gcongr
  linarith

private lemma geom_range_partial_sum_eq (γ : ℝ) (c : ℕ → ℝ) (N : ℕ) :
    (∑ ℓ ∈ Finset.range N, (1 - γ) * γ ^ ℓ * ∑ m ∈ Finset.range (ℓ + 1), c m) =
      (∑ m ∈ Finset.range N, γ ^ m * c m) - γ ^ N * ∑ m ∈ Finset.range N, c m := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

/-- Geometric-horizon Abel identity: for any bounded sequence `c : ℕ → ℝ` and `0 ≤ γ < 1`,
averaging the undiscounted partial sum $\sum_{m=0}^\ell c_m$ against
$L \sim \mathrm{Geom}(1 - \gamma)$ recovers the discounted infinite series
$\sum_{m=0}^\infty \gamma^m c_m$. -/
theorem tsum_geom_range_sum_eq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {c : ℕ → ℝ} (hc_bdd : ∃ M : ℝ, ∀ m : ℕ, |c m| ≤ M) :
    (∑' ℓ : ℕ, (1 - γ) * γ ^ ℓ * ∑ m ∈ Finset.range (ℓ + 1), c m) =
      ∑' m : ℕ, γ ^ m * c m := by
  rcases hc_bdd with ⟨M₁, hM₁⟩
  let M : ℝ := max M₁ 0
  have hM : ∀ m : ℕ, |c m| ≤ M := fun m ↦ (hM₁ m).trans (le_max_left M₁ 0)
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ₁.le
  have hnorm : ‖γ‖ < 1 := by
    rw [Real.norm_of_nonneg hγ₀]
    exact hγ₁
  have hsum_rhs : Summable (fun m : ℕ ↦ γ ^ m * c m) := by
    refine Summable.of_norm_bounded ((hasSum_geometric_of_lt_one hγ₀ hγ₁).summable.mul_left M)
      fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ m), mul_comm]
    exact mul_le_mul_of_nonneg_right (hM m) (pow_nonneg hγ₀ m)
  have hrange_bound : ∀ k : ℕ, |∑ m ∈ Finset.range k, c m| ≤ (k : ℝ) * M := fun k ↦ by
    calc
      |∑ m ∈ Finset.range k, c m| ≤ ∑ m ∈ Finset.range k, |c m| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Finset.range k, M := Finset.sum_le_sum fun m _ ↦ hM m
      _ = (k : ℝ) * M := by simp
  have hsum_lhs : Summable (fun ℓ : ℕ ↦ (1 - γ) * γ ^ ℓ * ∑ m ∈ Finset.range (ℓ + 1), c m) := by
    refine Summable.of_norm_bounded ((summable_geom_episode_length hγ₀ hγ₁).mul_left M) fun ℓ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg h1γ (pow_nonneg hγ₀ ℓ))]
    have hb := hrange_bound (ℓ + 1)
    rw [Nat.cast_add, Nat.cast_one] at hb
    calc
      (1 - γ) * γ ^ ℓ * |∑ m ∈ Finset.range (ℓ + 1), c m|
        ≤ (1 - γ) * γ ^ ℓ * (((ℓ : ℝ) + 1) * M) :=
          mul_le_mul_of_nonneg_left hb (mul_nonneg h1γ (pow_nonneg hγ₀ ℓ))
      _ = M * (((ℓ : ℝ) + 1) * ((1 - γ) * γ ^ ℓ)) := by ring
  have hrem_zero : Filter.Tendsto (fun N : ℕ ↦ γ ^ N * ∑ m ∈ Finset.range N, c m)
      Filter.atTop (nhds 0) := by
    have hlim1 : Filter.Tendsto (fun N : ℕ ↦ M * ((N : ℝ) * γ ^ N)) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using
        ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.tendsto_atTop_zero.const_mul M)
    refine squeeze_zero_norm (fun N ↦ ?_) hlim1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ N)]
    calc
      γ ^ N * |∑ m ∈ Finset.range N, c m| ≤ γ ^ N * ((N : ℝ) * M) :=
        mul_le_mul_of_nonneg_left (hrange_bound N) (pow_nonneg hγ₀ N)
      _ = M * ((N : ℝ) * γ ^ N) := by ring
  have htend_rhs : Filter.Tendsto
      (fun N : ℕ ↦ (∑ m ∈ Finset.range N, γ ^ m * c m) - γ ^ N * ∑ m ∈ Finset.range N, c m)
      Filter.atTop (nhds (∑' m : ℕ, γ ^ m * c m)) := by
    simpa only [sub_zero] using hsum_rhs.hasSum.tendsto_sum_nat.sub hrem_zero
  have htend_lhs := hsum_lhs.hasSum.tendsto_sum_nat
  simp_rw [geom_range_partial_sum_eq] at htend_lhs
  exact tendsto_nhds_unique htend_lhs htend_rhs

end GeometricHorizonMoments

/-! ### Algorithm 2 Phase 1: $h$-Step Trajectory Distribution and Exact Visitation Law -/

section VisitationSampler

variable {K : Type*} [Fintype K] [DecidableEq K]
variable {S : K → Type*} [∀ k, Fintype (S k)]
variable {A : K → Type*} [∀ k, Fintype (A k)]

/-- One-step state-action transition distribution from `(s, a)` under global dynamics
`globalTrans P` and policy `globalPolicy π`: transitions to `s' ~ globalTrans P s a` and samples
`a' ~ globalPolicy π s'`. -/
def stepStateActionPMF (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (π : ∀ k, GlobalState S → PMF (A k))
    (sa : GlobalState S × GlobalAction A) : PMF (GlobalState S × GlobalAction A) :=
  PMF.ofFintype (fun sa' ↦ globalTrans P sa.1 sa.2 sa'.1 * globalPolicy π sa'.1 sa'.2) (by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ s' : GlobalState S,
        ∑ a' : GlobalAction A, globalTrans P sa.1 sa.2 s' * globalPolicy π s' a' =
          globalTrans P sa.1 sa.2 s' := fun s' ↦ by
      rw [← Finset.mul_sum,
        (tsum_fintype (L := .unconditional _) fun a' : GlobalAction A ↦ globalPolicy π s' a').symm,
        (globalPolicy π s').tsum_coe, mul_one]
    simp_rw [hrow]
    exact (tsum_fintype (L := .unconditional _)
      fun s' : GlobalState S ↦ globalTrans P sa.1 sa.2 s').symm.trans
        (globalTrans P sa.1 sa.2).tsum_coe)

/-- Point mass of `stepStateActionPMF P π sa` at `sa'`. -/
@[simp, grind =]
lemma stepStateActionPMF_apply (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (π : ∀ k, GlobalState S → PMF (A k))
    (sa sa' : GlobalState S × GlobalAction A) :
    stepStateActionPMF P π sa sa' =
      globalTrans P sa.1 sa.2 sa'.1 * globalPolicy π sa'.1 sa'.2 := by rfl

/-- Real-valued point mass of `stepStateActionPMF P π sa` at `sa'`. -/
lemma stepStateActionPMF_toReal_apply (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (π : ∀ k, GlobalState S → PMF (A k))
    (sa sa' : GlobalState S × GlobalAction A) :
    (stepStateActionPMF P π sa sa').toReal =
      (globalTrans P sa.1 sa.2 sa'.1).toReal * (globalPolicy π sa'.1 sa'.2).toReal := by
  rw [stepStateActionPMF_apply, ENNReal.toReal_mul]

/-- Equivalence between `stepStateActionPMF` and sequential `PMF.bind` / `PMF.map` sampling
`s' ~ globalTrans P sa.1 sa.2`, `a' ~ globalPolicy π s'`. -/
lemma stepStateActionPMF_eq_bind_map (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (π : ∀ k, GlobalState S → PMF (A k))
    (sa : GlobalState S × GlobalAction A) :
    stepStateActionPMF P π sa =
      (globalTrans P sa.1 sa.2).bind (fun s' ↦ (globalPolicy π s').map (fun a' ↦ (s', a'))) := by
  classical
  ext ⟨s', a'⟩
  rw [stepStateActionPMF_apply, PMF.bind_apply, tsum_fintype]
  rw [Finset.sum_eq_single s']
  · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single a']
    · simp
    · intro a'' _ ha''
      simp [ha''.symm]
    · intro ha'
      exact absurd (Finset.mem_univ a') ha'
  · intro s'' _ hs''
    rw [PMF.map_apply, tsum_fintype]
    convert mul_zero (globalTrans P sa.1 sa.2 s'')
    exact Finset.sum_eq_zero fun a'' _ ↦ by simp [hs''.symm]
  · intro hs'
    exact absurd (Finset.mem_univ s') hs'

/-- $h$-step state-action marginal distribution $(s(h), a(h))$ starting from $(s(0), a(0)) \sim \nu$
and evolving via $s(t + 1) \sim P(\cdot \mid s(t), a(t))$ and
$a(t + 1) \sim \pi(\cdot \mid s(t + 1))$ in Algorithm 2. -/
def nStepStateActionPMF (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (π : ∀ k, GlobalState S → PMF (A k))
    (ν : PMF (GlobalState S × GlobalAction A)) :
    ℕ → PMF (GlobalState S × GlobalAction A)
  | 0 => ν
  | h + 1 => (nStepStateActionPMF P π ν h).bind (stepStateActionPMF P π)

/-- Initial distribution `nStepStateActionPMF P π ν 0 = ν`. -/
@[simp, grind =]
lemma nStepStateActionPMF_zero (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (π : ∀ k, GlobalState S → PMF (A k))
    (ν : PMF (GlobalState S × GlobalAction A)) :
    nStepStateActionPMF P π ν 0 = ν := by rfl

/-- One-step recursion for `nStepStateActionPMF`. -/
@[simp, grind =]
lemma nStepStateActionPMF_succ (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (π : ∀ k, GlobalState S → PMF (A k))
    (ν : PMF (GlobalState S × GlobalAction A)) (h : ℕ) :
    nStepStateActionPMF P π ν (h + 1) =
      (nStepStateActionPMF P π ν h).bind (stepStateActionPMF P π) := by rfl

/-- Real-valued Chapman–Kolmogorov transition step for `nStepStateActionPMF`. -/
lemma nStepStateActionPMF_succ_toReal (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (π : ∀ k, GlobalState S → PMF (A k))
    (ν : PMF (GlobalState S × GlobalAction A)) (h : ℕ)
    (sa' : GlobalState S × GlobalAction A) :
    (nStepStateActionPMF P π ν (h + 1) sa').toReal =
      (∑ s : GlobalState S, ∑ a : GlobalAction A,
        (nStepStateActionPMF P π ν h (s, a)).toReal *
          (globalTrans P s a sa'.1).toReal) *
        (globalPolicy π sa'.1 sa'.2).toReal := by
  rw [nStepStateActionPMF_succ, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun sa _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  simp_rw [ENNReal.toReal_mul, stepStateActionPMF_toReal_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ ↦ (mul_assoc _ _ _).symm

/-- Linearity of `nStepStateActionPMF` with respect to `PMF.bind` in the initial distribution. -/
lemma nStepStateActionPMF_bind {α : Type*}
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (π : ∀ k, GlobalState S → PMF (A k))
    (μ : PMF α) (f : α → PMF (GlobalState S × GlobalAction A)) (h : ℕ) :
    nStepStateActionPMF P π (μ.bind f) h =
      μ.bind (fun x ↦ nStepStateActionPMF P π (f x) h) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [nStepStateActionPMF_succ, ih, PMF.bind_bind]
    rfl

/-- Markov shift identity `nStepStateActionPMF P π ν (h + 1) =
nStepStateActionPMF P π (ν.bind (stepStateActionPMF P π)) h`. -/
lemma nStepStateActionPMF_succ_eq_step_init
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (π : ∀ k, GlobalState S → PMF (A k))
    (ν : PMF (GlobalState S × GlobalAction A)) (h : ℕ) :
    nStepStateActionPMF P π ν (h + 1) =
      nStepStateActionPMF P π (ν.bind (stepStateActionPMF P π)) h := by
  induction h with
  | zero => rw [nStepStateActionPMF_succ, nStepStateActionPMF_zero, nStepStateActionPMF_zero]
  | succ h ih => rw [nStepStateActionPMF_succ, ih, ← nStepStateActionPMF_succ]

/-- **Algorithm 2 Exact Visitation Law** — Stopping the trajectory
$(s(h), a(h))$ at a geometric horizon $H \sim \mathrm{Geom}(1 - \gamma)$ produces the exact
discounted state-action visitation distribution `stateActionVisitation P hγ₀ hγ₁ π ν`:
$(1 - \gamma) \sum_{h=0}^\infty \gamma^h \mathbb{P}_\nu(s(h) = s, a(h) = a) = d^\pi_\nu(s, a)$. -/
theorem tsum_geom_nStepStateActionPMF_eq_stateActionVisitation
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k))
    (ν : PMF (GlobalState S × GlobalAction A))
    (sa : GlobalState S × GlobalAction A) :
    (∑' h : ℕ, (1 - γ) * γ ^ h * (nStepStateActionPMF P π ν h sa).toReal) =
      stateActionVisitation P hγ₀ hγ₁ π ν sa := by
  let pStep : ℕ → GlobalState S → ℝ := fun t s' ↦
    ∑ s : GlobalState S, ∑ a : GlobalAction A,
      (nStepStateActionPMF P π ν t (s, a)).toReal * (globalTrans P s a s').toReal
  let μ₁ : GlobalState S → ℝ := fun s' ↦
    ∑ s : GlobalState S, ∑ a : GlobalAction A,
      (ν (s, a)).toReal * (globalTrans P s a s').toReal
  have hp_nonneg : ∀ t s', 0 ≤ pStep t s' := fun t s' ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hp_le_one : ∀ t s', pStep t s' ≤ 1 := fun t s' ↦ by
    have hle : pStep t s' ≤
        ∑ s : GlobalState S, ∑ a : GlobalAction A,
          (nStepStateActionPMF P π ν t (s, a)).toReal :=
      Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
        mul_le_of_le_one_right ENNReal.toReal_nonneg
          (pmf_toReal_le_one (globalTrans P s a) s')
    exact hle.trans_eq
      ((Fintype.sum_prod_type _).symm.trans (PMF.sum_toReal_eq_one (nStepStateActionPMF P π ν t)))
  have hp_summable : ∀ s', Summable (fun t : ℕ ↦ γ ^ t * pStep t s') := fun s' ↦ by
    refine Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (pow_nonneg hγ₀ t) (hp_nonneg t s'))
      (fun t ↦ mul_le_of_le_one_right (pow_nonneg hγ₀ t) (hp_le_one t s'))
      (hasSum_geometric_of_lt_one hγ₀ hγ₁).summable
  let ρ : GlobalState S → ℝ := fun s' ↦ ∑' t : ℕ, γ ^ t * pStep t s'
  have hρ_fixed : ProbabilityTheory.occupancyAdjointOp (globalTrans P) γ μ₁
      (globalPolicy π) ρ = ρ := by
    ext s'
    rw [ProbabilityTheory.occupancyAdjointOp_apply]
    have hstep : ∀ t : ℕ, pStep (t + 1) s' =
        ∑ s : GlobalState S, ∑ a : GlobalAction A,
          pStep t s * (globalPolicy π s a).toReal * (globalTrans P s a s').toReal := fun t ↦ by
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      rw [nStepStateActionPMF_succ_toReal]
    have hinner : ∑ s : GlobalState S, ∑ a : GlobalAction A,
        ρ s * (globalPolicy π s a).toReal * (globalTrans P s a s').toReal =
        ∑' t : ℕ, γ ^ t * pStep (t + 1) s' := by
      have hterm_sum : ∀ s a,
          Summable (fun t : ℕ ↦ γ ^ t * pStep t s * (globalPolicy π s a).toReal *
            (globalTrans P s a s').toReal) := fun s a ↦
        ((hp_summable s).mul_right (globalPolicy π s a).toReal).mul_right
          (globalTrans P s a s').toReal
      have h1 : ∑ s : GlobalState S, ∑ a : GlobalAction A,
          ρ s * (globalPolicy π s a).toReal * (globalTrans P s a s').toReal =
          ∑ s : GlobalState S, ∑ a : GlobalAction A,
            ∑' t : ℕ, (γ ^ t * pStep t s * (globalPolicy π s a).toReal *
              (globalTrans P s a s').toReal) :=
        Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by
          dsimp only [ρ]
          rw [← tsum_mul_right, ← tsum_mul_right]
      rw [h1]
      have h2 : ∑ s : GlobalState S, ∑ a : GlobalAction A,
          ∑' t : ℕ, (γ ^ t * pStep t s * (globalPolicy π s a).toReal *
            (globalTrans P s a s').toReal) =
          ∑' t : ℕ, ∑ s : GlobalState S, ∑ a : GlobalAction A,
            (γ ^ t * pStep t s * (globalPolicy π s a).toReal *
              (globalTrans P s a s').toReal) := by
        conv_rhs => rw [Summable.tsum_finsetSum fun s _ ↦
          summable_sum fun a _ ↦ hterm_sum s a]
        exact Finset.sum_congr rfl fun s _ ↦
          (Summable.tsum_finsetSum fun a _ ↦ hterm_sum s a).symm
      rw [h2]
      refine tsum_congr fun t ↦ ?_
      rw [hstep t]
      symm
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hinner, ← tsum_mul_left]
    dsimp only [ρ]
    conv_rhs => rw [(hp_summable s').tsum_eq_zero_add]
    have hp0 : γ ^ 0 * pStep 0 s' = μ₁ s' := by
      simp [pStep, μ₁]
    rw [hp0]
    congr 1
    exact tsum_congr fun t ↦ by rw [pow_succ']; ring
  have hρ_eq : ρ = ProbabilityTheory.stateOccupancy (globalTrans P) hγ₀ hγ₁ μ₁ (globalPolicy π) :=
    ProbabilityTheory.stateOccupancy_unique (globalTrans P) hγ₀ hγ₁ μ₁ (globalPolicy π) hρ_fixed
  have hsa_summable :
      Summable (fun h : ℕ ↦ (1 - γ) * γ ^ h * (nStepStateActionPMF P π ν h sa).toReal) := by
    refine Summable.of_nonneg_of_le
      (fun h ↦ mul_nonneg (mul_nonneg (sub_nonneg.mpr hγ₁.le) (pow_nonneg hγ₀ h))
        ENNReal.toReal_nonneg)
      (fun h ↦ mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr hγ₁.le) (pow_nonneg hγ₀ h))
        (pmf_toReal_le_one _ sa))
      ((hasSum_geometric_of_lt_one hγ₀ hγ₁).summable.mul_left (1 - γ))
  rw [hsa_summable.tsum_eq_zero_add, stateActionVisitation_def, ← hρ_eq]
  simp only [pow_zero, mul_one, nStepStateActionPMF_zero]
  have htail : (∑' t : ℕ, (1 - γ) * γ ^ (t + 1) *
      (nStepStateActionPMF P π ν (t + 1) sa).toReal) =
      (1 - γ) * (γ * ρ sa.1 * (globalPolicy π sa.1 sa.2).toReal) := by
    have hcongr : (fun t : ℕ ↦ (1 - γ) * γ ^ (t + 1) *
        (nStepStateActionPMF P π ν (t + 1) sa).toReal) =
        fun t : ℕ ↦ ((1 - γ) * γ * (globalPolicy π sa.1 sa.2).toReal) *
          (γ ^ t * pStep t sa.1) := by
      ext t
      rw [nStepStateActionPMF_succ_toReal, pow_succ']
      dsimp only [pStep]
      ring
    rw [hcongr, tsum_mul_left]
    dsimp only [ρ]
    ring
  rw [htail]
  ring

/-- Discounted state-action visitation weights are pointwise nonnegative. -/
lemma stateActionVisitation_nonneg (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k))
    (ν : PMF (GlobalState S × GlobalAction A))
    (sa : GlobalState S × GlobalAction A) :
    0 ≤ stateActionVisitation P hγ₀ hγ₁ π ν sa := by
  exact (mul_nonneg (sub_nonneg.mpr hγ₁.le) ENNReal.toReal_nonneg).trans
    (one_sub_mul_le_stateActionVisitation P hγ₀ hγ₁ π ν sa)

/-- Discounted state-action visitation weights sum to $1$ over $\mathcal{S} \times \mathcal{A}$. -/
lemma sum_stateActionVisitation_eq_one (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k))
    (ν : PMF (GlobalState S × GlobalAction A)) :
    ∑ sa : GlobalState S × GlobalAction A, stateActionVisitation P hγ₀ hγ₁ π ν sa = 1 := by
  have hsum_sa : ∀ sa : GlobalState S × GlobalAction A,
      Summable (fun h : ℕ ↦ (1 - γ) * γ ^ h * (nStepStateActionPMF P π ν h sa).toReal) :=
    fun sa ↦ Summable.of_nonneg_of_le
      (fun h ↦ mul_nonneg (mul_nonneg (sub_nonneg.mpr hγ₁.le) (pow_nonneg hγ₀ h))
        ENNReal.toReal_nonneg)
      (fun h ↦ mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr hγ₁.le) (pow_nonneg hγ₀ h))
        (pmf_toReal_le_one _ sa))
      ((hasSum_geometric_of_lt_one hγ₀ hγ₁).summable.mul_left (1 - γ))
  simp_rw [← tsum_geom_nStepStateActionPMF_eq_stateActionVisitation P hγ₀ hγ₁ π ν]
  rw [← Summable.tsum_finsetSum fun sa _ ↦ hsum_sa sa]
  have hstep : ∀ h : ℕ,
      ∑ sa : GlobalState S × GlobalAction A,
        (1 - γ) * γ ^ h * (nStepStateActionPMF P π ν h sa).toReal = (1 - γ) * γ ^ h := fun h ↦ by
    rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  simp_rw [hstep]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hg := (hasSum_geometric_of_lt_one hγ₀ hγ₁).mul_left (1 - γ)
  rw [mul_inv_cancel₀ h1γ.ne'] at hg
  exact hg.tsum_eq

/-- Algorithm 2 Phase-1 state-action visitation sampler `PMF`: draws a geometric horizon
$H \sim \mathrm{Geom}(1 - \gamma)$ and outputs $(s(H), a(H)) \sim \mathrm{nStepStateActionPMF}$. -/
def visitationSamplerPMF (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k))
    (ν : PMF (GlobalState S × GlobalAction A)) :
    PMF (GlobalState S × GlobalAction A) :=
  (geomPMF hγ₀ hγ₁).bind (nStepStateActionPMF P π ν)

/-- Definitional unfolding of `visitationSamplerPMF`. -/
lemma visitationSamplerPMF_def (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k))
    (ν : PMF (GlobalState S × GlobalAction A)) :
    visitationSamplerPMF P hγ₀ hγ₁ π ν =
      (geomPMF hγ₀ hγ₁).bind (nStepStateActionPMF P π ν) := by rfl

/-- The output probability mass of `visitationSamplerPMF` at `sa` equals `stateActionVisitation`. -/
@[simp, grind =]
theorem visitationSamplerPMF_toReal_eq_stateActionVisitation
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k))
    (ν : PMF (GlobalState S × GlobalAction A))
    (sa : GlobalState S × GlobalAction A) :
    (visitationSamplerPMF P hγ₀ hγ₁ π ν sa).toReal =
      stateActionVisitation P hγ₀ hγ₁ π ν sa := by
  rw [visitationSamplerPMF_def, PMF.bind_apply,
    ENNReal.tsum_toReal_eq fun h ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  simp_rw [ENNReal.toReal_mul, geomPMF_toReal_apply]
  exact tsum_geom_nStepStateActionPMF_eq_stateActionVisitation P hγ₀ hγ₁ π ν sa

end VisitationSampler

end Papers.arxiv_2109_11692
