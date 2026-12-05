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

public import Papers.arxiv_2109_11692.Alg2Rollout
public import Papers.arxiv_2109_11692.RegretLemma

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Algorithm 2 Stochastic Gradient Unbiasedness and Second-Moment Bound

Formalizes the Phase-2 advantage and stochastic-gradient estimators of Algorithm 2, the exact
Hilbert-space gradient of `localizedLoss`, unbiasedness of the
localized stochastic gradient, and the second-moment bound of Proposition 19
(Section `\ref{app:stat}`) of Alfano and Rebeschini (2021), *Dimension-Free Rates for Natural Policy
Gradient in Multi-Agent Reinforcement Learning* (`arXiv:2109.11692v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_11692.phase2AdvantageEst`, `phase2AdvantageEst_apply`,
  `alg2StochGrad`, `alg2StochGrad_apply`: Phase-2 advantage and stochastic-gradient estimators.
- `Papers.arxiv_2109_11692.gradient_localizedLoss_eq`,
  `tsum_phase2AdvantageEst_eq_localizedAdvantage`, `localizedAdvantage_eq_cond_expectation`,
  `tsum_alg2StochGrad_eq_gradient_localizedLoss`: exact gradient formula and unbiasedness.
- `Papers.arxiv_2109_11692.summable_alg2StochGrad_branch_smul_and_norm`,
  `summable_alg2StochGrad_norm_sq`, `tsum_alg2StochGrad_norm_sq_le`: summability and second-moment
  bound $\mathbb{E}[\|v_k(w, z)\|^2] \le (8 B (B \|w\| + \frac{1}{1 - \gamma}))^2$.
- `Papers.arxiv_2109_11692.alg2_literal_wording_erratum_counterexample`,
  `Papers.arxiv_2109_11692.prop19_pointwise_norm_counterexample`: counterexamples refuting the
  literal `h' > h` / swapped-`\gamma` Algorithm 2 wording and the Proposition 19 pointwise
  `\|v_t\| \le \rho` claim (`README.md#formalization-notes`).

## Source correspondence

Corresponds to `MARL_NPG.tex` (`arXiv:2109.11692v1`):
- Appendix F (Section `\ref{app:stat}`, Proposition 19).

## Formalization Notes

In `Algorithm 2` (`\label{alg:sampler}`, `MARL_NPG.tex` lines 881–899 vs. line 429):
(i) lines 893 and 896 accumulate rewards only over `h' > h` rather than `h' \ge h` (omitting `t = 0`
reward `r_k(s_k(h), a_k(h))`, biasing `\widehat{Q}_k` and `\widehat{V}_k`, and shrinking Phase 2
expected length to `\gamma / (1 - \gamma)`); (ii) lines 893 and 896 say "with termination
probability `\gamma`" instead of continuation probability `\gamma` (termination probability
`1 - \gamma`); and (iii) lines 893 and 896 drop the agent subscript `k` on `r_k(s_k(h'), a_k(h'))`.
In `Proposition 19` (`MARL_NPG.tex` lines 874–876), the proof asserts a uniform pointwise bound
`\|v_t\| \le \rho`, whereas geometric rollout lengths are unbounded when `\gamma > 0`; this
module proves the exact second-moment bound `\mathbb{E}[\|v_t\|^2] \le \rho^2`
(`tsum_alg2StochGrad_norm_sq_le`) and formalizes counterexamples to both the literal
`h' > h`/swapped-`\gamma` wording and the pointwise norm claim (`README.md#formalization-notes`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2109_11692

section Alg2UnbiasedMoment

variable {K : Type*} [Fintype K] [DecidableEq K]
variable {S : K → Type*} [∀ k, Fintype (S k)]
variable {A : K → Type*} [∀ k, Fintype (A k)]

private lemma pmf_toReal_le_one {α : Type*} (p : PMF α) (x : α) : (p x).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one.symm ▸ PMF.coe_le_one p x)

private lemma uniformPMF_bool_toReal (b : Bool) :
    (ProbabilityTheory.uniformPMF Bool b).toReal = 1 / 2 := by
  rw [ProbabilityTheory.toReal_uniformPMF_apply, Fintype.card_bool]
  norm_num

/-- Phase-2 advantage estimator $\widehat{A}_k = \text{if sampleQ then } 2 \widehat{Q}_k
\text{ else } -2 \widehat{V}_k$ (where $\widehat{Q}_k$ or $\widehat{V}_k$ is the rollout sum
$\sum_{m : \mathrm{Fin}(\ell + 1)} r_k(s_k(m), a_k(m))$). -/
def phase2AdvantageEst (r_rew : ∀ k, S k → A k → ℝ) (k : K) (z : Alg2Sample S A) : ℝ :=
  let sum_r := ∑ m : Fin (z.2.2.1 + 1), r_rew k ((z.2.2.2 m).1 k) ((z.2.2.2 m).2 k)
  if z.2.1 then 2 * sum_r else -2 * sum_r

omit [Fintype K] [DecidableEq K] [∀ k, Fintype (S k)] [∀ k, Fintype (A k)] in
/-- Pointwise evaluation of `phase2AdvantageEst`. -/
@[simp, grind =]
lemma phase2AdvantageEst_apply (r_rew : ∀ k, S k → A k → ℝ) (k : K)
    (sa : GlobalState S × GlobalAction A) (sampleQ : Bool) (ℓ : ℕ)
    (traj : Fin (ℓ + 1) → GlobalState S × GlobalAction A) :
    phase2AdvantageEst r_rew k (sa, sampleQ, ⟨ℓ, traj⟩) =
      if sampleQ then 2 * ∑ m : Fin (ℓ + 1), r_rew k ((traj m).1 k) ((traj m).2 k)
      else -2 * ∑ m : Fin (ℓ + 1), r_rew k ((traj m).1 k) ((traj m).2 k) := by rfl

/-- Stochastic gradient vector $v_k(w, z) = 2 (\langle g_k(s, a_k), w \rangle - \widehat{A}_k)
g_k(s, a_k)$ produced from one sample $z = ((s, a), \text{sampleQ}, \langle \ell, \text{traj}
\rangle)$ of Algorithm 2. -/
def alg2StochGrad {d : ℕ} (r_rew : ∀ k, S k → A k → ℝ)
    (gradLogLocal : ∀ k, GlobalState S → A k → EuclideanSpace ℝ (Fin d))
    (k : K) (w : EuclideanSpace ℝ (Fin d)) (z : Alg2Sample S A) :
    EuclideanSpace ℝ (Fin d) :=
  let sa := z.1
  (2 * (inner ℝ (gradLogLocal k sa.1 (sa.2 k)) w - phase2AdvantageEst r_rew k z)) •
    gradLogLocal k sa.1 (sa.2 k)

omit [Fintype K] [DecidableEq K] [∀ k, Fintype (S k)] [∀ k, Fintype (A k)] in
/-- Pointwise evaluation of `alg2StochGrad`. -/
@[simp, grind =]
lemma alg2StochGrad_apply {d : ℕ} (r_rew : ∀ k, S k → A k → ℝ)
    (gradLogLocal : ∀ k, GlobalState S → A k → EuclideanSpace ℝ (Fin d))
    (k : K) (w : EuclideanSpace ℝ (Fin d)) (z : Alg2Sample S A) :
    alg2StochGrad r_rew gradLogLocal k w z =
      (2 * (inner ℝ (gradLogLocal k z.1.1 (z.1.2 k)) w - phase2AdvantageEst r_rew k z)) •
        gradLogLocal k z.1.1 (z.1.2 k) := by rfl

/-- Exact Hilbert-space gradient of `localizedLoss A_tilde gradLogLocal dist_sa k` at `w`. -/
theorem gradient_localizedLoss_eq {d : ℕ}
    (A_tilde : K → GlobalState S → GlobalAction A → ℝ)
    (gradLogLocal : ∀ k, GlobalState S → A k → EuclideanSpace ℝ (Fin d))
    (dist_sa : GlobalState S × GlobalAction A → ℝ) (k : K)
    (w : EuclideanSpace ℝ (Fin d)) :
    gradient (localizedLoss A_tilde gradLogLocal dist_sa k) w =
      ∑ s : GlobalState S, ∑ a : GlobalAction A,
        dist_sa (s, a) •
          ((2 * (inner ℝ (gradLogLocal k s (a k)) w - A_tilde k s a)) •
            gradLogLocal k s (a k)) := by
  have hterm (s : GlobalState S) (a : GlobalAction A) :
      HasGradientAt (fun w' : EuclideanSpace ℝ (Fin d) ↦
        dist_sa (s, a) * (A_tilde k s a - inner ℝ (gradLogLocal k s (a k)) w') ^ 2)
        (dist_sa (s, a) • ((2 * (inner ℝ (gradLogLocal k s (a k)) w - A_tilde k s a)) •
          gradLogLocal k s (a k))) w := by
    have hinner : HasFDerivAt (fun w' : EuclideanSpace ℝ (Fin d) ↦
        inner ℝ (gradLogLocal k s (a k)) w') (innerSL ℝ (gradLogLocal k s (a k))) w := by
      have hid := (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt (x := w)
      simpa using (innerSL ℝ (gradLogLocal k s (a k))).hasFDerivAt.comp w hid
    have hmul := ((hinner.const_sub (A_tilde k s a)).pow 2).const_mul (dist_sa (s, a))
    rw [hasGradientAt_iff_hasFDerivAt]; convert hmul using 1; ext v
    simp only [Nat.add_one_sub_one, pow_one, two_smul, smul_apply, neg_apply, innerSL_apply_apply,
      smul_eq_mul, InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
    ring
  have hsum : HasGradientAt (localizedLoss A_tilde gradLogLocal dist_sa k)
      (∑ s : GlobalState S, ∑ a : GlobalAction A,
        dist_sa (s, a) • ((2 * (inner ℝ (gradLogLocal k s (a k)) w - A_tilde k s a)) •
          gradLogLocal k s (a k))) w := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hfd := HasFDerivAt.sum fun s (_ : s ∈ Finset.univ) ↦
      HasFDerivAt.sum fun a (_ : a ∈ Finset.univ) ↦ (hterm s a).hasFDerivAt
    rwa [show (∑ s : GlobalState S, ∑ a : GlobalAction A, fun w' : EuclideanSpace ℝ (Fin d) ↦
        dist_sa (s, a) * (A_tilde k s a - inner ℝ (gradLogLocal k s (a k)) w') ^ 2) =
        localizedLoss A_tilde gradLogLocal dist_sa k from by ext w'; simp [localizedLoss_def],
      show (∑ s : GlobalState S, ∑ a : GlobalAction A, InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin d)) (dist_sa (s, a) • ((2 * (inner ℝ (gradLogLocal k s (a k)) w -
        A_tilde k s a)) • gradLogLocal k s (a k)))) = InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin d)) (∑ s : GlobalState S, ∑ a : GlobalAction A, dist_sa (s, a) •
        ((2 * (inner ℝ (gradLogLocal k s (a k)) w - A_tilde k s a)) • gradLogLocal k s (a k)))
        from by simp [map_sum]] at hfd
  exact hsum.gradient

private lemma abs_sum_traj_reward_le (r_rew : ∀ k, S k → A k → ℝ) (k : K)
    (ℓ : ℕ) (traj : Fin (ℓ + 1) → GlobalState S × GlobalAction A) :
    |∑ m : Fin (ℓ + 1), r_rew k ((traj m).1 k) ((traj m).2 k)| ≤
      ((ℓ : ℝ) + 1) * ∑ sa' : GlobalState S × GlobalAction A, |r_rew k (sa'.1 k) (sa'.2 k)| :=
  (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun m _ ↦ Finset.single_le_sum
      (f := fun sa' ↦ |r_rew k (sa'.1 k) (sa'.2 k)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (traj m))).trans_eq <| by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]

private lemma summable_localizedPhase2_branch
    (G : SimpleGraph K) (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (rad : ℕ)
    (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    (k : K) (sa : GlobalState S × GlobalAction A) (b : Bool) :
    Summable fun x : Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A) ↦
      (geomPMF hγ₀ hγ₁ x.1).toReal *
        localizedPhase2Kernel G P π rad μ_ref ν_ref k sa b x.1 x.2 *
        |phase2AdvantageEst r_rew k (sa, b, x)| := by
  let R_max : ℝ := ∑ sa' : GlobalState S × GlobalAction A, |r_rew k (sa'.1 k) (sa'.2 k)|
  have hR (ℓ : ℕ) (traj : Fin (ℓ + 1) → GlobalState S × GlobalAction A) :
      |phase2AdvantageEst r_rew k (sa, b, ⟨ℓ, traj⟩)| ≤ 2 * ((ℓ : ℝ) + 1) * R_max := by
    have h1 := abs_sum_traj_reward_le r_rew k ℓ traj
    cases b <;> simp only [phase2AdvantageEst_apply, Bool.false_eq_true, ↓reduceIte, abs_mul,
      abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)] <;> nlinarith
  have hnn (x : Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A)) :
      0 ≤ (geomPMF hγ₀ hγ₁ x.1).toReal *
        localizedPhase2Kernel G P π rad μ_ref ν_ref k sa b x.1 x.2 *
        |phase2AdvantageEst r_rew k (sa, b, x)| :=
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
      (localizedPhase2Kernel_nonneg G P π rad μ_ref ν_ref k sa b x.1 x.2)) (abs_nonneg _)
  rw [summable_sigma_of_nonneg hnn]
  refine ⟨fun ℓ ↦ (hasSum_fintype _).summable, ?_⟩
  refine Summable.of_nonneg_of_le (fun ℓ ↦ tsum_nonneg fun traj ↦ hnn ⟨ℓ, traj⟩) (fun ℓ ↦ ?_)
    ((summable_geom_episode_length hγ₀ hγ₁).mul_left (2 * R_max))
  rw [tsum_fintype]
  calc
    _ ≤ ∑ traj : Fin (ℓ + 1) → GlobalState S × GlobalAction A,
          ((geomPMF hγ₀ hγ₁ ℓ).toReal * (2 * ((ℓ : ℝ) + 1) * R_max)) *
            localizedPhase2Kernel G P π rad μ_ref ν_ref k sa b ℓ traj :=
        Finset.sum_le_sum fun traj _ ↦ (mul_le_mul_of_nonneg_left (hR ℓ traj) (mul_nonneg
          ENNReal.toReal_nonneg
          (localizedPhase2Kernel_nonneg G P π rad μ_ref ν_ref k sa b ℓ traj))).trans_eq (by ring)
    _ = 2 * R_max * (((ℓ : ℝ) + 1) * ((1 - γ) * γ ^ ℓ)) := by
        rw [← Finset.mul_sum, sum_localizedPhase2Kernel_eq_one, mul_one, geomPMF_toReal_apply]; ring

private lemma phase2_branch_cond_tsum
    (G : SimpleGraph K) (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (rad : ℕ)
    (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    (k : K) (sa : GlobalState S × GlobalAction A) (b : Bool) :
    (∑' x : Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A),
      (geomPMF hγ₀ hγ₁ x.1).toReal *
        localizedPhase2Kernel G P π rad μ_ref ν_ref k sa b x.1 x.2 *
        phase2AdvantageEst r_rew k (sa, b, x)) =
      if b then 2 * localizedQ G P r_rew hγ₀ hγ₁ π rad ν_ref k sa.1 sa.2
      else -2 * localizedValue G P r_rew hγ₀ hγ₁ π rad μ_ref k sa.1 := by
  have htsum : Summable fun x : Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A) ↦
      (geomPMF hγ₀ hγ₁ x.1).toReal *
        localizedPhase2Kernel G P π rad μ_ref ν_ref k sa b x.1 x.2 *
        phase2AdvantageEst r_rew k (sa, b, x) := by
    refine Summable.of_norm ((summable_localizedPhase2_branch G P r_rew hγ₀ hγ₁ π rad μ_ref ν_ref
      k sa b).congr fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg
      (localizedPhase2Kernel_nonneg G P π rad μ_ref ν_ref k sa b x.1 x.2))]
  rw [htsum.tsum_sigma' (fun ℓ ↦ (hasSum_fintype _).summable)]
  let R_max : ℝ := ∑ sa' : GlobalState S × GlobalAction A, |r_rew k (sa'.1 k) (sa'.2 k)|
  have htraj_le (ℓ : ℕ) (sa₀ : GlobalState S × GlobalAction A) :
      |∑ traj : Fin (ℓ + 1) → GlobalState S × GlobalAction A,
        (rolloutTrajPMF P π ℓ sa₀ traj).toReal *
          ∑ m : Fin (ℓ + 1), r_rew k ((traj m).1 k) ((traj m).2 k)| ≤ ((ℓ : ℝ) + 1) * R_max :=
    calc
      _ ≤ ∑ traj : Fin (ℓ + 1) → GlobalState S × GlobalAction A,
            (rolloutTrajPMF P π ℓ sa₀ traj).toReal * (((ℓ : ℝ) + 1) * R_max) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun traj _ ↦ by
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left (abs_sum_traj_reward_le r_rew k ℓ traj)
              ENNReal.toReal_nonneg)
      _ = ((ℓ : ℝ) + 1) * R_max := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
  · have hswap (ℓ : ℕ) :
        (∑' traj : Fin (ℓ + 1) → GlobalState S × GlobalAction A,
          (geomPMF hγ₀ hγ₁ ℓ).toReal *
            localizedPhase2Kernel G P π rad μ_ref ν_ref k sa false ℓ traj *
            phase2AdvantageEst r_rew k (sa, false, ⟨ℓ, traj⟩)) =
        -2 * ∑ s_ref : GlobalState S, ∑ a' : GlobalAction A, (μ_ref s_ref).toReal *
          (globalPolicy π (spliceConfig (ball G k rad) sa.1 s_ref) a').toReal *
          ((geomPMF hγ₀ hγ₁ ℓ).toReal * ∑ traj : Fin (ℓ + 1) → GlobalState S × GlobalAction A,
            (rolloutTrajPMF P π ℓ (spliceConfig (ball G k rad) sa.1 s_ref, a') traj).toReal *
              ∑ m : Fin (ℓ + 1), r_rew k ((traj m).1 k) ((traj m).2 k)) := by
      simp only [tsum_fintype, localizedPhase2Kernel_def, Bool.false_eq_true, ↓reduceIte,
        phase2AdvantageEst_apply]
      simp_rw [show ∀ traj : Fin (ℓ + 1) → GlobalState S × GlobalAction A,
          (geomPMF hγ₀ hγ₁ ℓ).toReal *
            (∑ s_ref : GlobalState S, (μ_ref s_ref).toReal * ∑ a' : GlobalAction A,
              (globalPolicy π (spliceConfig (ball G k rad) sa.1 s_ref) a').toReal *
                (rolloutTrajPMF P π ℓ
                  (spliceConfig (ball G k rad) sa.1 s_ref, a') traj).toReal) *
            (-2 * ∑ m : Fin (ℓ + 1), r_rew k ((traj m).1 k) ((traj m).2 k)) =
          ∑ s_ref : GlobalState S, ∑ a' : GlobalAction A, -2 * ((μ_ref s_ref).toReal *
            (globalPolicy π (spliceConfig (ball G k rad) sa.1 s_ref) a').toReal *
            ((geomPMF hγ₀ hγ₁ ℓ).toReal * ((rolloutTrajPMF P π ℓ
              (spliceConfig (ball G k rad) sa.1 s_ref, a') traj).toReal *
              ∑ m : Fin (ℓ + 1), r_rew k ((traj m).1 k) ((traj m).2 k)))) from fun traj ↦ by
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun s_ref _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ ↦ ?_
      simp only [Finset.mul_sum]
    simp_rw [hswap, tsum_mul_left]
    have hs (s_ref : GlobalState S) (a' : GlobalAction A) : Summable fun ℓ : ℕ ↦
        (μ_ref s_ref).toReal * (globalPolicy π (spliceConfig (ball G k rad) sa.1 s_ref) a').toReal *
        ((geomPMF hγ₀ hγ₁ ℓ).toReal * ∑ traj : Fin (ℓ + 1) → GlobalState S × GlobalAction A,
          (rolloutTrajPMF P π ℓ (spliceConfig (ball G k rad) sa.1 s_ref, a') traj).toReal *
            ∑ m : Fin (ℓ + 1), r_rew k ((traj m).1 k) ((traj m).2 k)) := by
      refine Summable.of_norm_bounded ((summable_geom_episode_length hγ₀ hγ₁).mul_left R_max)
        fun ℓ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
        abs_of_nonneg ENNReal.toReal_nonneg, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact (mul_le_mul (mul_le_mul (pmf_toReal_le_one μ_ref s_ref) (pmf_toReal_le_one _ a')
        ENNReal.toReal_nonneg zero_le_one) (mul_le_mul_of_nonneg_left (htraj_le ℓ _)
        ENNReal.toReal_nonneg) (by positivity) (by positivity)).trans_eq
        (by rw [geomPMF_toReal_apply]; ring)
    rw [Summable.tsum_finsetSum fun s_ref _ ↦ summable_sum fun a' _ ↦ hs s_ref a']
    congr 1; rw [localizedValue_def]
    refine Finset.sum_congr rfl fun s_ref _ ↦ ?_
    rw [Summable.tsum_finsetSum fun a' _ ↦ hs s_ref a']
    simp_rw [mul_assoc, tsum_mul_left, ← Finset.mul_sum, tsum_geom_rollout_eq_localValue]
  · have hswap (ℓ : ℕ) :
        (∑' traj : Fin (ℓ + 1) → GlobalState S × GlobalAction A,
          (geomPMF hγ₀ hγ₁ ℓ).toReal *
            localizedPhase2Kernel G P π rad μ_ref ν_ref k sa true ℓ traj *
            phase2AdvantageEst r_rew k (sa, true, ⟨ℓ, traj⟩)) =
        2 * ∑ sa_ref : GlobalState S × GlobalAction A, (ν_ref sa_ref).toReal *
          ((geomPMF hγ₀ hγ₁ ℓ).toReal * ∑ traj : Fin (ℓ + 1) → GlobalState S × GlobalAction A,
            (rolloutTrajPMF P π ℓ
              (spliceConfig (ball G k rad) sa.1 sa_ref.1,
               spliceConfig (ball G k rad) sa.2 sa_ref.2) traj).toReal *
              ∑ m : Fin (ℓ + 1), r_rew k ((traj m).1 k) ((traj m).2 k)) := by
      simp only [tsum_fintype, localizedPhase2Kernel_def, ↓reduceIte, phase2AdvantageEst_apply]
      simp_rw [show ∀ traj : Fin (ℓ + 1) → GlobalState S × GlobalAction A,
          (geomPMF hγ₀ hγ₁ ℓ).toReal *
            (∑ sa_ref : GlobalState S × GlobalAction A, (ν_ref sa_ref).toReal *
              (rolloutTrajPMF P π ℓ
                (spliceConfig (ball G k rad) sa.1 sa_ref.1,
                 spliceConfig (ball G k rad) sa.2 sa_ref.2) traj).toReal) *
            (2 * ∑ m : Fin (ℓ + 1), r_rew k ((traj m).1 k) ((traj m).2 k)) =
          ∑ sa_ref : GlobalState S × GlobalAction A,
            2 * ((ν_ref sa_ref).toReal * ((geomPMF hγ₀ hγ₁ ℓ).toReal *
              ((rolloutTrajPMF P π ℓ
                (spliceConfig (ball G k rad) sa.1 sa_ref.1,
                 spliceConfig (ball G k rad) sa.2 sa_ref.2) traj).toReal *
                ∑ m : Fin (ℓ + 1), r_rew k ((traj m).1 k) ((traj m).2 k)))) from fun traj ↦ by
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp only [Finset.mul_sum]
    simp_rw [hswap, tsum_mul_left]
    have hs (sa_ref : GlobalState S × GlobalAction A) : Summable fun ℓ : ℕ ↦
        (ν_ref sa_ref).toReal * ((geomPMF hγ₀ hγ₁ ℓ).toReal *
          ∑ traj : Fin (ℓ + 1) → GlobalState S × GlobalAction A,
            (rolloutTrajPMF P π ℓ
              (spliceConfig (ball G k rad) sa.1 sa_ref.1,
               spliceConfig (ball G k rad) sa.2 sa_ref.2) traj).toReal *
              ∑ m : Fin (ℓ + 1), r_rew k ((traj m).1 k) ((traj m).2 k)) := by
      refine Summable.of_norm_bounded ((summable_geom_episode_length hγ₀ hγ₁).mul_left R_max)
        fun ℓ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_mul,
        abs_of_nonneg ENNReal.toReal_nonneg]
      exact (mul_le_mul (pmf_toReal_le_one ν_ref sa_ref)
        (mul_le_mul_of_nonneg_left (htraj_le ℓ _) ENNReal.toReal_nonneg)
        (by positivity) zero_le_one).trans_eq (by rw [geomPMF_toReal_apply]; ring)
    rw [Summable.tsum_finsetSum fun sa_ref _ ↦ hs sa_ref]
    congr 1; rw [localizedQ_def]
    exact Finset.sum_congr rfl fun sa_ref _ ↦ by rw [tsum_mul_left, tsum_geom_rollout_eq_localQ]

private lemma summable_localizedPhase2_bool_sigma
    (G : SimpleGraph K) (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (rad : ℕ)
    (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    (k : K) (sa : GlobalState S × GlobalAction A) :
    Summable fun y : Bool × Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A) ↦
      ((ProbabilityTheory.uniformPMF Bool) y.1).toReal * (geomPMF hγ₀ hγ₁ y.2.1).toReal *
        localizedPhase2Kernel G P π rad μ_ref ν_ref k sa y.1 y.2.1 y.2.2 *
        phase2AdvantageEst r_rew k (sa, y) := by
  have hbranch (b : Bool) :
      Summable fun x : Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A) ↦
        ((ProbabilityTheory.uniformPMF Bool) b).toReal * (geomPMF hγ₀ hγ₁ x.1).toReal *
          localizedPhase2Kernel G P π rad μ_ref ν_ref k sa b x.1 x.2 *
          phase2AdvantageEst r_rew k (sa, b, x) := by
    refine Summable.of_norm (((summable_localizedPhase2_branch G P r_rew hγ₀ hγ₁ π rad μ_ref
      ν_ref k sa b).mul_left ((ProbabilityTheory.uniformPMF Bool) b).toReal).congr fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg) (localizedPhase2Kernel_nonneg G P π rad μ_ref ν_ref k sa b x.1 x.2))]
    ring
  exact (summable_boolProd (hbranch false) (hbranch true)).1

/-- Unbiasedness of the Phase-2 advantage estimator `phase2AdvantageEst` under
`localizedAlg2SamplerPMF` for `localizedAdvantage`. -/
theorem tsum_phase2AdvantageEst_eq_localizedAdvantage
    (G : SimpleGraph K) (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (rad : ℕ)
    (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    (k : K) (sa : GlobalState S × GlobalAction A) :
    (∑' y : Bool × Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A),
      ((ProbabilityTheory.uniformPMF Bool) y.1).toReal * (geomPMF hγ₀ hγ₁ y.2.1).toReal *
        (if y.1 then
          ∑ sa_ref : GlobalState S × GlobalAction A, (ν_ref sa_ref).toReal *
            (rolloutTrajPMF P π y.2.1
              (spliceConfig (ball G k rad) sa.1 sa_ref.1,
               spliceConfig (ball G k rad) sa.2 sa_ref.2) y.2.2).toReal
         else
          ∑ s_ref : GlobalState S, (μ_ref s_ref).toReal *
            ∑ a' : GlobalAction A,
              (globalPolicy π (spliceConfig (ball G k rad) sa.1 s_ref) a').toReal *
                (rolloutTrajPMF P π y.2.1
                  (spliceConfig (ball G k rad) sa.1 s_ref, a') y.2.2).toReal) *
        phase2AdvantageEst r_rew k (sa, y)) =
      localizedAdvantage G P r_rew hγ₀ hγ₁ π rad μ_ref ν_ref k sa.1 sa.2 := by
  have hprod := summable_localizedPhase2_bool_sigma G P r_rew hγ₀ hγ₁ π rad μ_ref ν_ref k sa
  simp_rw [← localizedPhase2Kernel_def]
  rw [hprod.tsum_prod, tsum_bool]
  have hbranch (b : Bool) :
      (∑' x : Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A),
        ((ProbabilityTheory.uniformPMF Bool) b).toReal * (geomPMF hγ₀ hγ₁ x.1).toReal *
          localizedPhase2Kernel G P π rad μ_ref ν_ref k sa b x.1 x.2 *
          phase2AdvantageEst r_rew k (sa, b, x)) =
      (1 / 2 : ℝ) * ∑' x : Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A),
        (geomPMF hγ₀ hγ₁ x.1).toReal *
          localizedPhase2Kernel G P π rad μ_ref ν_ref k sa b x.1 x.2 *
          phase2AdvantageEst r_rew k (sa, b, x) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun x ↦ by rw [uniformPMF_bool_toReal b]; ring
  rw [hbranch false, hbranch true, phase2_branch_cond_tsum, phase2_branch_cond_tsum]
  simp only [Bool.false_eq_true, ↓reduceIte, localizedAdvantage_def]; ring

/-- Conditional expectation decomposition of `localizedAdvantage` in terms of `localQ` and
`localValue` over the reference distributions `ν_ref` and `μ_ref` outside `ball G k rad`
(Appendix F, line 861). -/
lemma localizedAdvantage_eq_cond_expectation
    (G : SimpleGraph K) (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (rad : ℕ)
    (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    (k : K) (s : GlobalState S) (a : GlobalAction A) :
    localizedAdvantage G P r_rew hγ₀ hγ₁ π rad μ_ref ν_ref k s a =
      (∑ sa' : GlobalState S × GlobalAction A, (ν_ref sa').toReal *
        localQ P r_rew hγ₀ hγ₁ π k
          (spliceConfig (ball G k rad) s sa'.1)
          (spliceConfig (ball G k rad) a sa'.2)) -
      (∑ s' : GlobalState S, (μ_ref s').toReal *
        localValue P r_rew hγ₀ hγ₁ π k (spliceConfig (ball G k rad) s s')) := by
  rw [localizedAdvantage_def, localizedQ_def, localizedValue_def]

private lemma sum_localizedPhase2_traj_eq
    (G : SimpleGraph K) (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (rad : ℕ)
    (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    (k : K) (sa : GlobalState S × GlobalAction A) (b : Bool) (ℓ : ℕ) :
    (∑' traj : Fin (ℓ + 1) → GlobalState S × GlobalAction A,
      ((ProbabilityTheory.uniformPMF Bool) b).toReal * (geomPMF hγ₀ hγ₁ ℓ).toReal *
        localizedPhase2Kernel G P π rad μ_ref ν_ref k sa b ℓ traj) =
      (1 / 2 : ℝ) * (geomPMF hγ₀ hγ₁ ℓ).toReal := by
  rw [tsum_fintype, show (∑ traj : Fin (ℓ + 1) → GlobalState S × GlobalAction A,
      ((ProbabilityTheory.uniformPMF Bool) b).toReal * (geomPMF hγ₀ hγ₁ ℓ).toReal *
        localizedPhase2Kernel G P π rad μ_ref ν_ref k sa b ℓ traj) =
      (((ProbabilityTheory.uniformPMF Bool) b).toReal * (geomPMF hγ₀ hγ₁ ℓ).toReal) *
        ∑ traj : Fin (ℓ + 1) → GlobalState S × GlobalAction A,
          localizedPhase2Kernel G P π rad μ_ref ν_ref k sa b ℓ traj from (Finset.mul_sum ..).symm,
    sum_localizedPhase2Kernel_eq_one, mul_one, uniformPMF_bool_toReal]

private lemma tsum_localizedPhase2_prob_eq_one
    (G : SimpleGraph K) (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (rad : ℕ)
    (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    (k : K) (sa : GlobalState S × GlobalAction A) :
    (∑' y : Bool × Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A),
      ((ProbabilityTheory.uniformPMF Bool) y.1).toReal * (geomPMF hγ₀ hγ₁ y.2.1).toReal *
        localizedPhase2Kernel G P π rad μ_ref ν_ref k sa y.1 y.2.1 y.2.2) = 1 := by
  have hbranch (b : Bool) :
      Summable fun x : Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A) ↦
        ((ProbabilityTheory.uniformPMF Bool) b).toReal * (geomPMF hγ₀ hγ₁ x.1).toReal *
          localizedPhase2Kernel G P π rad μ_ref ν_ref k sa b x.1 x.2 := by
    have hnn (x : Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A)) :
        0 ≤ ((ProbabilityTheory.uniformPMF Bool) b).toReal * (geomPMF hγ₀ hγ₁ x.1).toReal *
          localizedPhase2Kernel G P π rad μ_ref ν_ref k sa b x.1 x.2 :=
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (localizedPhase2Kernel_nonneg G P π rad μ_ref ν_ref k sa b x.1 x.2)
    rw [summable_sigma_of_nonneg hnn]
    refine ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    refine ((hasSum_pmf_toReal (geomPMF hγ₀ hγ₁)).summable.mul_left (1 / 2 : ℝ)).congr fun ℓ ↦ ?_
    dsimp only; exact (sum_localizedPhase2_traj_eq G P hγ₀ hγ₁ π rad μ_ref ν_ref k sa b ℓ).symm
  let f : (Bool × Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A)) → ℝ := fun y ↦
    ((ProbabilityTheory.uniformPMF Bool) y.1).toReal * (geomPMF hγ₀ hγ₁ y.2.1).toReal *
      localizedPhase2Kernel G P π rad μ_ref ν_ref k sa y.1 y.2.1 y.2.2
  have hf := (summable_boolProd (f := f) (hbranch false) (hbranch true)).2
  have hb (b : Bool) : (∑' x : Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A),
      f (b, x)) = 1 / 2 := by
    dsimp only [f]
    rw [(hbranch b).tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable),
      tsum_congr (fun ℓ ↦ sum_localizedPhase2_traj_eq G P hγ₀ hγ₁ π rad μ_ref ν_ref k sa b ℓ),
      tsum_mul_left, tsum_pmf_toReal_eq_one, mul_one]
  change ∑' y, f y = 1
  rw [hf, hb false, hb true]; norm_num

/-- Conditional summability of the Phase-2 advantage term, the weighted `alg2StochGrad` vector,
and its norm given Phase-1 sample `sa`. -/
lemma summable_alg2StochGrad_branch_smul_and_norm {d : ℕ}
    (G : SimpleGraph K) (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (rad : ℕ)
    (ν : PMF (GlobalState S × GlobalAction A))
    (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    (gradLogLocal : ∀ k, GlobalState S → A k → EuclideanSpace ℝ (Fin d))
    (k : K) (w : EuclideanSpace ℝ (Fin d)) (sa : GlobalState S × GlobalAction A) :
    (Summable fun y : Bool × Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A) ↦
      (localizedAlg2SamplerPMF G P hγ₀ hγ₁ π rad ν μ_ref ν_ref k (sa, y)).toReal *
        (2 * phase2AdvantageEst r_rew k (sa, y))) ∧
    (Summable fun y : Bool × Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A) ↦
      (localizedAlg2SamplerPMF G P hγ₀ hγ₁ π rad ν μ_ref ν_ref k (sa, y)).toReal •
        alg2StochGrad r_rew gradLogLocal k w (sa, y)) ∧
    (Summable fun y : Bool × Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A) ↦
      ‖(localizedAlg2SamplerPMF G P hγ₀ hγ₁ π rad ν μ_ref ν_ref k (sa, y)).toReal •
        alg2StochGrad r_rew gradLogLocal k w (sa, y)‖) := by
  let μ := localizedAlg2SamplerPMF G P hγ₀ hγ₁ π rad ν μ_ref ν_ref k
  have hprob : Summable fun y : Bool × Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A) ↦
      (μ (sa, y)).toReal :=
    ((hasSum_pmf_toReal μ).summable).comp_injective (fun _ _ h ↦ (Prod.ext_iff.mp h).2)
  have hadv : Summable fun y : Bool × Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A) ↦
      (μ (sa, y)).toReal * (2 * phase2AdvantageEst r_rew k (sa, y)) := by
    refine ((summable_localizedPhase2_bool_sigma G P r_rew hγ₀ hγ₁ π rad μ_ref ν_ref k
      sa).mul_left (2 * stateActionVisitation P hγ₀ hγ₁ π ν sa)).congr fun ⟨b, ⟨ℓ, traj⟩⟩ ↦ ?_
    dsimp [μ]; rw [localizedAlg2SamplerPMF_toReal_apply]; ring
  have hsmul : Summable fun y : Bool × Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A) ↦
      (μ (sa, y)).toReal • alg2StochGrad r_rew gradLogLocal k w (sa, y) := by
    refine (((hprob.mul_right (2 * inner ℝ (gradLogLocal k sa.1 (sa.2 k)) w)).sub hadv).smul_const
      (gradLogLocal k sa.1 (sa.2 k))).congr fun y ↦ ?_
    rw [alg2StochGrad_apply, smul_smul]; congr 1; ring
  have hnorm : Summable fun y : Bool × Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A) ↦
      ‖(μ (sa, y)).toReal • alg2StochGrad r_rew gradLogLocal k w (sa, y)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun y ↦ ?_)
      (((hprob.mul_right (2 * |inner ℝ (gradLogLocal k sa.1 (sa.2 k)) w|)).add
        hadv.abs).mul_right ‖gradLogLocal k sa.1 (sa.2 k)‖)
    rw [alg2StochGrad_apply, smul_smul, norm_smul, Real.norm_eq_abs]
    have hab : |(μ (sa, y)).toReal *
        (2 * (inner ℝ (gradLogLocal k sa.1 (sa.2 k)) w - phase2AdvantageEst r_rew k (sa, y)))| ≤
        (μ (sa, y)).toReal * (2 * |inner ℝ (gradLogLocal k sa.1 (sa.2 k)) w|) +
        |(μ (sa, y)).toReal * (2 * phase2AdvantageEst r_rew k (sa, y))| := by
      rw [show (μ (sa, y)).toReal *
          (2 * (inner ℝ (gradLogLocal k sa.1 (sa.2 k)) w - phase2AdvantageEst r_rew k (sa, y))) =
          (μ (sa, y)).toReal * (2 * inner ℝ (gradLogLocal k sa.1 (sa.2 k)) w) -
          (μ (sa, y)).toReal * (2 * phase2AdvantageEst r_rew k (sa, y)) by ring]
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_mul,
        abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_right hab (norm_nonneg _)
  exact ⟨hadv, hsmul, hnorm⟩

/-- **Unbiasedness of Algorithm 2's stochastic gradient**: for every agent `k` and parameter
vector `w : EuclideanSpace ℝ (Fin d)`, the
expectation of `alg2StochGrad r_rew gradLogLocal k w z` under `z ~ localizedAlg2SamplerPMF ... k`
equals the exact Hilbert-space gradient of `localizedLoss ...` at `w`. -/
theorem tsum_alg2StochGrad_eq_gradient_localizedLoss {d : ℕ}
    (G : SimpleGraph K) (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (rad : ℕ)
    (ν : PMF (GlobalState S × GlobalAction A))
    (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    (gradLogLocal : ∀ k, GlobalState S → A k → EuclideanSpace ℝ (Fin d))
    (k : K) (w : EuclideanSpace ℝ (Fin d)) :
    (∑' z : Alg2Sample S A,
      (localizedAlg2SamplerPMF G P hγ₀ hγ₁ π rad ν μ_ref ν_ref k z).toReal •
        alg2StochGrad r_rew gradLogLocal k w z) =
      gradient (localizedLoss (localizedAdvantage G P r_rew hγ₀ hγ₁ π rad μ_ref ν_ref)
        gradLogLocal (stateActionVisitation P hγ₀ hγ₁ π ν) k) w := by
  let μ := localizedAlg2SamplerPMF G P hγ₀ hγ₁ π rad ν μ_ref ν_ref k
  have hbr (sa : GlobalState S × GlobalAction A) :=
    summable_alg2StochGrad_branch_smul_and_norm G P r_rew hγ₀ hγ₁ π rad ν μ_ref ν_ref
      gradLogLocal k w sa
  have hprod := tsum_fintype_prod
    (f := fun z : Alg2Sample S A ↦ (μ z).toReal • alg2StochGrad r_rew gradLogLocal k w z)
    (fun sa ↦ (hbr sa).2.1) (fun sa ↦ (hbr sa).2.2)
  change (∑' z : Alg2Sample S A, (μ z).toReal • alg2StochGrad r_rew gradLogLocal k w z) = _
  rw [hprod.2, Fintype.sum_prod_type, gradient_localizedLoss_eq]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  have hprob : Summable fun y : Bool × Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A) ↦
      (μ ((s, a), y)).toReal :=
    ((hasSum_pmf_toReal μ).summable).comp_injective (fun _ _ h ↦ (Prod.ext_iff.mp h).2)
  have hs1 := hprob.mul_right (2 * inner ℝ (gradLogLocal k s (a k)) w)
  have hs2 := (hbr (s, a)).1
  have hcoeff1 : (∑' y : Bool × Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A),
      (μ ((s, a), y)).toReal * (2 * inner ℝ (gradLogLocal k s (a k)) w)) =
      stateActionVisitation P hγ₀ hγ₁ π ν (s, a) * (2 * inner ℝ (gradLogLocal k s (a k)) w) := by
    rw [tsum_mul_right]; refine congrArg (· * _) ?_
    rw [show (fun y : Bool × Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A) ↦
        (μ ((s, a), y)).toReal) = fun y ↦ stateActionVisitation P hγ₀ hγ₁ π ν (s, a) *
        (((ProbabilityTheory.uniformPMF Bool) y.1).toReal * (geomPMF hγ₀ hγ₁ y.2.1).toReal *
          localizedPhase2Kernel G P π rad μ_ref ν_ref k (s, a) y.1 y.2.1 y.2.2) from
      funext fun ⟨b, ⟨ℓ, traj⟩⟩ ↦ by dsimp [μ]; rw [localizedAlg2SamplerPMF_toReal_apply]; ring,
      tsum_mul_left, tsum_localizedPhase2_prob_eq_one, mul_one]
  have hcoeff2 : (∑' y : Bool × Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A),
      (μ ((s, a), y)).toReal * (2 * phase2AdvantageEst r_rew k ((s, a), y))) =
      stateActionVisitation P hγ₀ hγ₁ π ν (s, a) *
        (2 * localizedAdvantage G P r_rew hγ₀ hγ₁ π rad μ_ref ν_ref k s a) := by
    rw [show (fun y : Bool × Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A) ↦
        (μ ((s, a), y)).toReal * (2 * phase2AdvantageEst r_rew k ((s, a), y))) =
        fun y ↦ (2 * stateActionVisitation P hγ₀ hγ₁ π ν (s, a)) *
        (((ProbabilityTheory.uniformPMF Bool) y.1).toReal * (geomPMF hγ₀ hγ₁ y.2.1).toReal *
          localizedPhase2Kernel G P π rad μ_ref ν_ref k (s, a) y.1 y.2.1 y.2.2 *
          phase2AdvantageEst r_rew k ((s, a), y)) from
      funext fun ⟨b, ⟨ℓ, traj⟩⟩ ↦ by dsimp [μ]; rw [localizedAlg2SamplerPMF_toReal_apply]; ring,
      tsum_mul_left]
    simp_rw [localizedPhase2Kernel_def]
    rw [tsum_phase2AdvantageEst_eq_localizedAdvantage G P r_rew hγ₀ hγ₁ π rad μ_ref ν_ref k (s, a)]
    ring
  rw [show (fun y : Bool × Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A) ↦
      (μ ((s, a), y)).toReal • alg2StochGrad r_rew gradLogLocal k w ((s, a), y)) =
      fun y ↦ ((μ ((s, a), y)).toReal * (2 * inner ℝ (gradLogLocal k s (a k)) w) -
        (μ ((s, a), y)).toReal * (2 * phase2AdvantageEst r_rew k ((s, a), y))) •
          gradLogLocal k s (a k) from
      funext fun y ↦ by rw [alg2StochGrad_apply, smul_smul]; congr 1; ring,
    (hs1.sub hs2).tsum_smul_const, hs1.tsum_sub hs2, hcoeff1, hcoeff2, smul_smul]
  congr 1; ring

/-- Summability and per-horizon second-moment upper bound for `alg2StochGrad`. -/
lemma summable_alg2StochGrad_norm_sq {d : ℕ}
    (G : SimpleGraph K) (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (rad : ℕ)
    (ν : PMF (GlobalState S × GlobalAction A))
    (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    (gradLogLocal : ∀ k, GlobalState S → A k → EuclideanSpace ℝ (Fin d))
    (k : K) {B : ℝ}
    (hr : ∀ s_k a_k, 0 ≤ r_rew k s_k a_k ∧ r_rew k s_k a_k ≤ 1)
    (hg : ∀ s a_k, ‖gradLogLocal k s a_k‖ ≤ B) (w : EuclideanSpace ℝ (Fin d)) :
    let U : ℕ → ℝ := fun ℓ ↦ 8 * B ^ 2 * (B ^ 2 * ‖w‖ ^ 2 + 4 * ((ℓ : ℝ) + 1) ^ 2)
    (Summable fun ℓ : ℕ ↦ (geomPMF hγ₀ hγ₁ ℓ).toReal * U ℓ) ∧
    (∀ sa b, Summable fun x : Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A) ↦
      (localizedAlg2SamplerPMF G P hγ₀ hγ₁ π rad ν μ_ref ν_ref k (sa, b, x)).toReal *
        ‖alg2StochGrad r_rew gradLogLocal k w (sa, b, x)‖ ^ 2) ∧
    (∀ sa, Summable fun y : Bool × Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A) ↦
      (localizedAlg2SamplerPMF G P hγ₀ hγ₁ π rad ν μ_ref ν_ref k (sa, y)).toReal *
        ‖alg2StochGrad r_rew gradLogLocal k w (sa, y)‖ ^ 2) ∧
    (Summable fun z : Alg2Sample S A ↦
      (localizedAlg2SamplerPMF G P hγ₀ hγ₁ π rad ν μ_ref ν_ref k z).toReal *
        ‖alg2StochGrad r_rew gradLogLocal k w z‖ ^ 2) ∧
    (∀ sa b ℓ traj, ‖alg2StochGrad r_rew gradLogLocal k w (sa, b, ⟨ℓ, traj⟩)‖ ^ 2 ≤ U ℓ) := by
  intro U
  have hv_le (sa : GlobalState S × GlobalAction A) (b : Bool) (ℓ : ℕ)
      (traj : Fin (ℓ + 1) → GlobalState S × GlobalAction A) :
      ‖alg2StochGrad r_rew gradLogLocal k w (sa, b, ⟨ℓ, traj⟩)‖ ^ 2 ≤ U ℓ := by
    have hsum_r : |∑ m : Fin (ℓ + 1), r_rew k ((traj m).1 k) ((traj m).2 k)| ≤ (ℓ : ℝ) + 1 :=
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ abs_le.mpr
        ⟨by linarith [(hr ((traj m).1 k) ((traj m).2 k)).1],
         (hr ((traj m).1 k) ((traj m).2 k)).2⟩)).trans_eq <| by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          Nat.cast_add, Nat.cast_one]
    have hA_sq : phase2AdvantageEst r_rew k (sa, b, ⟨ℓ, traj⟩) ^ 2 ≤ 4 * ((ℓ : ℝ) + 1) ^ 2 := by
      have habs : |phase2AdvantageEst r_rew k (sa, b, ⟨ℓ, traj⟩)| ≤ 2 * ((ℓ : ℝ) + 1) := by
        cases b <;> simp only [phase2AdvantageEst_apply, Bool.false_eq_true, ↓reduceIte,
          abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)] <;> nlinarith
      rw [← sq_abs]; nlinarith [abs_nonneg (phase2AdvantageEst r_rew k (sa, b, ⟨ℓ, traj⟩))]
    have hinner : |inner ℝ (gradLogLocal k sa.1 (sa.2 k)) w| ≤ B * ‖w‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hg sa.1 (sa.2 k))
        (norm_nonneg _))
    have hin_sq : (inner ℝ (gradLogLocal k sa.1 (sa.2 k)) w) ^ 2 ≤ B ^ 2 * ‖w‖ ^ 2 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hinner 2).trans_eq (by ring)
    have h4 : (2 * (inner ℝ (gradLogLocal k sa.1 (sa.2 k)) w -
        phase2AdvantageEst r_rew k (sa, b, ⟨ℓ, traj⟩))) ^ 2 ≤
        8 * (B ^ 2 * ‖w‖ ^ 2 + 4 * ((ℓ : ℝ) + 1) ^ 2) := by
      nlinarith [sq_nonneg (inner ℝ (gradLogLocal k sa.1 (sa.2 k)) w +
        phase2AdvantageEst r_rew k (sa, b, ⟨ℓ, traj⟩))]
    rw [alg2StochGrad_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hsq : ‖gradLogLocal k sa.1 (sa.2 k)‖ ^ 2 ≤ B ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hg sa.1 (sa.2 k)) 2
    exact (mul_le_mul h4 hsq (sq_nonneg _) (by positivity)).trans_eq (by dsimp [U]; ring)
  have hU_summ : Summable fun ℓ : ℕ ↦ (geomPMF hγ₀ hγ₁ ℓ).toReal * U ℓ := by
    refine (((hasSum_pmf_toReal (geomPMF hγ₀ hγ₁)).summable.mul_left (8 * B ^ 4 * ‖w‖ ^ 2)).add
      ((summable_geom_sq_episode_length hγ₀ hγ₁).mul_left (32 * B ^ 2))).congr fun ℓ ↦ ?_
    dsimp [U]; rw [geomPMF_toReal_apply]; ring
  have hbranch (sa : GlobalState S × GlobalAction A) (b : Bool) :
      Summable fun x : Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A) ↦
        (localizedAlg2SamplerPMF G P hγ₀ hγ₁ π rad ν μ_ref ν_ref k (sa, b, x)).toReal *
          ‖alg2StochGrad r_rew gradLogLocal k w (sa, b, x)‖ ^ 2 := by
    have hnn (x : Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A)) :
        0 ≤ (localizedAlg2SamplerPMF G P hγ₀ hγ₁ π rad ν μ_ref ν_ref k (sa, b, x)).toReal *
          ‖alg2StochGrad r_rew gradLogLocal k w (sa, b, x)‖ ^ 2 :=
      mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    rw [summable_sigma_of_nonneg hnn]
    refine ⟨fun _ ↦ (hasSum_fintype _).summable, Summable.of_nonneg_of_le
      (fun ℓ ↦ tsum_nonneg fun traj ↦ hnn ⟨ℓ, traj⟩) (fun ℓ ↦ ?_)
      (hU_summ.mul_left
        (stateActionVisitation P hγ₀ hγ₁ π ν sa * (ProbabilityTheory.uniformPMF Bool b).toReal))⟩
    rw [tsum_fintype]
    calc
      _ ≤ ∑ traj : Fin (ℓ + 1) → GlobalState S × GlobalAction A,
            (stateActionVisitation P hγ₀ hγ₁ π ν sa *
              (ProbabilityTheory.uniformPMF Bool b).toReal * (geomPMF hγ₀ hγ₁ ℓ).toReal * U ℓ) *
              localizedPhase2Kernel G P π rad μ_ref ν_ref k sa b ℓ traj :=
          Finset.sum_le_sum fun traj _ ↦ (mul_le_mul_of_nonneg_left (hv_le sa b ℓ traj)
            ENNReal.toReal_nonneg).trans_eq (by rw [localizedAlg2SamplerPMF_toReal_apply]; ring)
      _ = stateActionVisitation P hγ₀ hγ₁ π ν sa *
            (ProbabilityTheory.uniformPMF Bool b).toReal *
            ((geomPMF hγ₀ hγ₁ ℓ).toReal * U ℓ) := by
          rw [← Finset.mul_sum, sum_localizedPhase2Kernel_eq_one, mul_one]; ring
  have hphase2 (sa : GlobalState S × GlobalAction A) :
      Summable fun y : Bool × Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A) ↦
        (localizedAlg2SamplerPMF G P hγ₀ hγ₁ π rad ν μ_ref ν_ref k (sa, y)).toReal *
          ‖alg2StochGrad r_rew gradLogLocal k w (sa, y)‖ ^ 2 :=
    (summable_boolProd (hbranch sa false) (hbranch sa true)).1
  have hfull : Summable fun z : Alg2Sample S A ↦
      (localizedAlg2SamplerPMF G P hγ₀ hγ₁ π rad ν μ_ref ν_ref k z).toReal *
        ‖alg2StochGrad r_rew gradLogLocal k w z‖ ^ 2 :=
    (summable_prod_of_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)).mpr
      ⟨hphase2, (hasSum_fintype _).summable⟩
  exact ⟨hU_summ, hbranch, hphase2, hfull, hv_le⟩

/-- Second-moment bound for Algorithm 2's stochastic gradient (Section `\ref{app:stat}`,
Proposition 19): under `r_rew k s_k a_k ∈ [0, 1]` and `‖gradLogLocal k s a_k‖ ≤ B`,
$\mathbb{E}[\|v_k(w, z)\|^2] \le (8 B (B \|w\| + \frac{1}{1 - \gamma}))^2$. -/
theorem tsum_alg2StochGrad_norm_sq_le {d : ℕ}
    (G : SimpleGraph K) (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (rad : ℕ)
    (ν : PMF (GlobalState S × GlobalAction A))
    (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    (gradLogLocal : ∀ k, GlobalState S → A k → EuclideanSpace ℝ (Fin d))
    (k : K) {B : ℝ} (hB : 0 ≤ B)
    (hr : ∀ s_k a_k, 0 ≤ r_rew k s_k a_k ∧ r_rew k s_k a_k ≤ 1)
    (hg : ∀ s a_k, ‖gradLogLocal k s a_k‖ ≤ B) (w : EuclideanSpace ℝ (Fin d)) :
    (∑' z : Alg2Sample S A,
      (localizedAlg2SamplerPMF G P hγ₀ hγ₁ π rad ν μ_ref ν_ref k z).toReal *
        ‖alg2StochGrad r_rew gradLogLocal k w z‖ ^ 2) ≤
      (8 * B * (B * ‖w‖ + 1 / (1 - γ))) ^ 2 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  let U : ℕ → ℝ := fun ℓ ↦ 8 * B ^ 2 * (B ^ 2 * ‖w‖ ^ 2 + 4 * ((ℓ : ℝ) + 1) ^ 2)
  obtain ⟨hU_summ, hbranch, hphase2, hfull_sum, hv_le⟩ :=
    summable_alg2StochGrad_norm_sq G P r_rew hγ₀ hγ₁ π rad ν μ_ref ν_ref gradLogLocal k hr hg w
  have hU_tsum : (∑' ℓ : ℕ, (geomPMF hγ₀ hγ₁ ℓ).toReal * U ℓ) ≤
      (8 * B * (B * ‖w‖ + 1 / (1 - γ))) ^ 2 := by
    rw [show (∑' ℓ : ℕ, (geomPMF hγ₀ hγ₁ ℓ).toReal * U ℓ) =
        (∑' ℓ : ℕ, 8 * B ^ 4 * ‖w‖ ^ 2 * (geomPMF hγ₀ hγ₁ ℓ).toReal) +
        (∑' ℓ : ℕ, 32 * B ^ 2 * (((ℓ : ℝ) + 1) ^ 2 * ((1 - γ) * γ ^ ℓ))) from by
      rw [← Summable.tsum_add ((hasSum_pmf_toReal (geomPMF hγ₀ hγ₁)).summable.mul_left _)
        ((summable_geom_sq_episode_length hγ₀ hγ₁).mul_left _)]
      exact tsum_congr fun ℓ ↦ by dsimp [U]; rw [geomPMF_toReal_apply]; ring,
      tsum_mul_left, tsum_pmf_toReal_eq_one, mul_one, tsum_mul_left]
    have h2 : 32 * B ^ 2 * ∑' ℓ : ℕ, ((ℓ : ℝ) + 1) ^ 2 * ((1 - γ) * γ ^ ℓ) ≤
        64 * B ^ 2 / (1 - γ) ^ 2 :=
      (mul_le_mul_of_nonneg_left (tsum_geom_sq_episode_length_le hγ₀ hγ₁)
        (by positivity)).trans_eq (by ring)
    have h_pos : 0 ≤ 56 * B ^ 4 * ‖w‖ ^ 2 + 128 * B ^ 3 * ‖w‖ / (1 - γ) := by positivity
    nlinarith [show (8 * B * (B * ‖w‖ + 1 / (1 - γ))) ^ 2 -
      (8 * B ^ 4 * ‖w‖ ^ 2 + 64 * B ^ 2 / (1 - γ) ^ 2) =
      56 * B ^ 4 * ‖w‖ ^ 2 + 128 * B ^ 3 * ‖w‖ / (1 - γ) by field_simp [h1γ.ne']; ring]
  have hphase2_le (sa : GlobalState S × GlobalAction A) :
      (∑' y : Bool × Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A),
        (localizedAlg2SamplerPMF G P hγ₀ hγ₁ π rad ν μ_ref ν_ref k (sa, y)).toReal *
          ‖alg2StochGrad r_rew gradLogLocal k w (sa, y)‖ ^ 2) ≤
        stateActionVisitation P hγ₀ hγ₁ π ν sa * (8 * B * (B * ‖w‖ + 1 / (1 - γ))) ^ 2 := by
    rw [(hphase2 sa).tsum_prod, tsum_bool]
    have hb_le (b : Bool) :
        (∑' x : Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A),
          (localizedAlg2SamplerPMF G P hγ₀ hγ₁ π rad ν μ_ref ν_ref k (sa, b, x)).toReal *
            ‖alg2StochGrad r_rew gradLogLocal k w (sa, b, x)‖ ^ 2) ≤
          (1 / 2 : ℝ) * (stateActionVisitation P hγ₀ hγ₁ π ν sa *
            ∑' ℓ : ℕ, (geomPMF hγ₀ hγ₁ ℓ).toReal * U ℓ) := by
      rw [(hbranch sa b).tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
      have hℓ_le (ℓ : ℕ) :
          (∑' traj : Fin (ℓ + 1) → GlobalState S × GlobalAction A,
            (localizedAlg2SamplerPMF G P hγ₀ hγ₁ π rad ν μ_ref ν_ref k
              (sa, b, ⟨ℓ, traj⟩)).toReal *
              ‖alg2StochGrad r_rew gradLogLocal k w (sa, b, ⟨ℓ, traj⟩)‖ ^ 2) ≤
            ((1 / 2 : ℝ) * stateActionVisitation P hγ₀ hγ₁ π ν sa) *
              ((geomPMF hγ₀ hγ₁ ℓ).toReal * U ℓ) := by
        rw [tsum_fintype]
        refine (Finset.sum_le_sum fun traj _ ↦ (mul_le_mul_of_nonneg_left (hv_le sa b ℓ traj)
          ENNReal.toReal_nonneg).trans_eq (show _ = (((1 / 2 : ℝ) * stateActionVisitation P hγ₀ hγ₁
            π ν sa) * ((geomPMF hγ₀ hγ₁ ℓ).toReal * U ℓ)) * localizedPhase2Kernel G P π rad μ_ref
            ν_ref k sa b ℓ traj by
            rw [localizedAlg2SamplerPMF_toReal_apply, uniformPMF_bool_toReal b]
            ring)).trans_eq (by rw [← Finset.mul_sum, sum_localizedPhase2Kernel_eq_one, mul_one])
      refine ((hbranch sa b).sigma.tsum_le_tsum hℓ_le
        (hU_summ.mul_left ((1 / 2 : ℝ) * stateActionVisitation P hγ₀ hγ₁ π ν sa))).trans_eq ?_
      rw [tsum_mul_left]; ring
    have hfinal := mul_le_mul_of_nonneg_left hU_tsum (stateActionVisitation_nonneg P hγ₀ hγ₁ π ν sa)
    linarith [hb_le false, hb_le true]
  rw [hfull_sum.tsum_prod' hphase2, tsum_fintype]
  exact (Finset.sum_le_sum fun sa _ ↦ hphase2_le sa).trans_eq <| by
    rw [← Finset.sum_mul, sum_stateActionVisitation_eq_one, one_mul]

end Alg2UnbiasedMoment

/-! ### Algorithm 2 & Proposition 19 Errata Counterexamples -/

section Alg2ErrataCounterexamples

private abbrev err2S : Fin 1 → Type := fun _ ↦ Unit
private abbrev err2A : Fin 1 → Type := fun _ ↦ Fin 2

private def err2P : ∀ _ : Fin 1, GlobalState err2S → GlobalAction err2A → PMF Unit :=
  fun _ _ _ ↦ PMF.pure ()

private def err2R : ∀ _ : Fin 1, Unit → Fin 2 → ℝ := fun _ _ a ↦ if a = 0 then 1 else 0

private def err2Pi : ∀ _ : Fin 1, GlobalState err2S → PMF (Fin 2) := fun _ _ ↦ PMF.pure 0

private def err2S0 : GlobalState err2S := fun _ ↦ ()

private def err2A0 : GlobalAction err2A := fun _ ↦ 0

private def err2A1 : GlobalAction err2A := fun _ ↦ 1

private def err2MuRef : PMF (GlobalState err2S) := PMF.pure err2S0

private def err2NuRef : PMF (GlobalState err2S × GlobalAction err2A) :=
  PMF.pure (err2S0, err2A1)

private abbrev err2G : SimpleGraph (Fin 1) := ⊥

private def err2TrajDet (sa : GlobalState err2S × GlobalAction err2A) (ℓ : ℕ)
    (m : Fin (ℓ + 1)) : GlobalState err2S × GlobalAction err2A :=
  if m.1 = 0 then sa else (err2S0, err2A0)

private abbrev err2Phase2EstGt (z : Alg2Sample err2S err2A) : ℝ :=
  let sum_gt := ∑ m : Fin z.2.2.1,
    err2R 0 ((z.2.2.2 ⟨m.1 + 1, Nat.succ_lt_succ m.2⟩).1 0)
      ((z.2.2.2 ⟨m.1 + 1, Nat.succ_lt_succ m.2⟩).2 0)
  if z.2.1 then 2 * sum_gt else -2 * sum_gt

private lemma err2_pol_pure (s' : GlobalState err2S) :
    globalPolicy err2Pi s' = PMF.pure err2A0 := by
  ext a
  rw [globalPolicy_apply, Fin.prod_univ_one]
  by_cases ha : a = err2A0
  · subst ha; simp [err2Pi, err2A0]
  · have ha0 : a 0 ≠ 0 := fun h0 ↦ ha (funext fun k ↦ by
      obtain rfl : k = 0 := Subsingleton.elim k 0; exact h0)
    simp [err2Pi, PMF.pure_apply, ha, ha0]

private lemma err2_step_pure (sa' : GlobalState err2S × GlobalAction err2A) :
    stepStateActionPMF err2P err2Pi sa' = PMF.pure (err2S0, err2A0) := by
  rw [stepStateActionPMF_eq_bind_map]
  have htrans : globalTrans err2P sa'.1 sa'.2 = PMF.pure err2S0 := by
    ext s'
    have hs' : s' = err2S0 := funext fun _ ↦ Subsingleton.elim _ _
    subst hs'; simp [globalTrans_apply, err2P, err2S0]
  rw [htrans, PMF.pure_bind, err2_pol_pure err2S0, PMF.pure_map]

private lemma err2_roll_pure (ℓ : ℕ) (sa : GlobalState err2S × GlobalAction err2A) :
    rolloutTrajPMF err2P err2Pi ℓ sa = PMF.pure (err2TrajDet sa ℓ) := by
  induction ℓ with
  | zero =>
    rw [rolloutTrajPMF_zero]; congr 1; ext m : 1
    dsimp only [err2TrajDet]; simp
  | succ ℓ ih =>
    rw [rolloutTrajPMF_succ, ih, PMF.pure_bind, err2_step_pure, PMF.pure_map]
    congr 1; ext m : 1
    cases m using Fin.lastCases with
    | last => simp [err2TrajDet]
    | cast j => simp [err2TrajDet, Fin.snoc_castSucc]

private lemma err2_ker_det (b : Bool) (ℓ : ℕ)
    (traj : Fin (ℓ + 1) → GlobalState err2S × GlobalAction err2A) :
    localizedPhase2Kernel err2G err2P err2Pi 0 err2MuRef err2NuRef 0 (err2S0, err2A1) b ℓ traj =
      if traj = err2TrajDet (if b then (err2S0, err2A1) else (err2S0, err2A0)) ℓ
      then 1 else 0 := by
  have hball : ∀ x : GlobalState err2S,
      ProbabilityTheory.spliceConfig (ball err2G 0 0) err2S0 x = err2S0 :=
    fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _
  have hballA : ∀ x : GlobalAction err2A,
      ProbabilityTheory.spliceConfig (ball err2G 0 0) err2A1 x = err2A1 := fun x ↦ by
    ext k; obtain rfl : k = 0 := Subsingleton.elim k 0
    rw [ProbabilityTheory.spliceConfig_of_mem (self_mem_ball err2G 0 0)]
  cases b <;> simp only [localizedPhase2Kernel_def, Bool.false_eq_true, ↓reduceIte]
  · simp_rw [hball, err2_pol_pure err2S0]
    have hin : (∑ a' : GlobalAction err2A,
        (PMF.pure err2A0 a').toReal *
          (rolloutTrajPMF err2P err2Pi ℓ (err2S0, a') traj).toReal) =
        (rolloutTrajPMF err2P err2Pi ℓ (err2S0, err2A0) traj).toReal := by
      rw [Finset.sum_eq_single err2A0 (fun a' _ ha' ↦ by simp [PMF.pure_apply, ha'])
        (fun h ↦ absurd (Finset.mem_univ err2A0) h)]
      simp
    simp_rw [hin, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul, err2_roll_pure,
      PMF.pure_apply]
    by_cases htraj : traj = err2TrajDet (err2S0, err2A0) ℓ <;> simp [htraj]
  · simp_rw [hball, hballA, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul,
      err2_roll_pure, PMF.pure_apply]
    by_cases htraj : traj = err2TrajDet (err2S0, err2A1) ℓ <;> simp [htraj]

private lemma err2_gt_sum_eq (b : Bool) (ℓ : ℕ) :
    err2Phase2EstGt ((err2S0, err2A1), b,
        ⟨ℓ, err2TrajDet (if b then (err2S0, err2A1) else (err2S0, err2A0)) ℓ⟩) =
      if b then 2 * (ℓ : ℝ) else -2 * (ℓ : ℝ) := by
  dsimp only [err2Phase2EstGt]
  have hterm : ∀ m : Fin ℓ,
      err2R 0 ((err2TrajDet (if b then (err2S0, err2A1) else (err2S0, err2A0)) ℓ
        ⟨m.1 + 1, Nat.succ_lt_succ m.2⟩).1 0)
        ((err2TrajDet (if b then (err2S0, err2A1) else (err2S0, err2A0)) ℓ
          ⟨m.1 + 1, Nat.succ_lt_succ m.2⟩).2 0) = 1 := fun m ↦ by
    simp [err2TrajDet, Nat.add_eq_zero_iff, err2R, err2A0]
  have hs : ∑ m : Fin ℓ,
      err2R 0 ((err2TrajDet (if b then (err2S0, err2A1) else (err2S0, err2A0)) ℓ
        ⟨m.1 + 1, Nat.succ_lt_succ m.2⟩).1 0)
        ((err2TrajDet (if b then (err2S0, err2A1) else (err2S0, err2A0)) ℓ
          ⟨m.1 + 1, Nat.succ_lt_succ m.2⟩).2 0) = (ℓ : ℝ) := by
    simp [hterm]
  rw [hs]

private lemma err2_gt_len (hγ₀ : (0 : ℝ) ≤ 1 / 4) (hγ₁ : (1 / 4 : ℝ) < 1) :
    (∑' ℓ : ℕ, (geomPMF hγ₀ hγ₁ ℓ).toReal * (ℓ : ℝ)) = (1 / 4 : ℝ) / (1 - 1 / 4) := by
  have hs1 : Summable fun ℓ : ℕ ↦ (geomPMF hγ₀ hγ₁ ℓ).toReal * ((ℓ : ℝ) + 1) :=
    (summable_geom_episode_length hγ₀ hγ₁).congr fun ℓ ↦ by rw [geomPMF_toReal_apply]; ring
  have hs0 : Summable fun ℓ : ℕ ↦ (geomPMF hγ₀ hγ₁ ℓ).toReal :=
    (hasSum_pmf_toReal (geomPMF hγ₀ hγ₁)).summable
  have hsub := hs1.tsum_sub hs0
  have hdiff : (fun ℓ : ℕ ↦ (geomPMF hγ₀ hγ₁ ℓ).toReal * (ℓ : ℝ)) =
      fun ℓ : ℕ ↦ (geomPMF hγ₀ hγ₁ ℓ).toReal * ((ℓ : ℝ) + 1) -
        (geomPMF hγ₀ hγ₁ ℓ).toReal := funext fun ℓ ↦ by ring
  rw [hdiff, hsub]
  have hts1 : (∑' ℓ : ℕ, (geomPMF hγ₀ hγ₁ ℓ).toReal * ((ℓ : ℝ) + 1)) =
      1 / (1 - (1 / 4 : ℝ)) := by
    rw [show (fun ℓ : ℕ ↦ (geomPMF hγ₀ hγ₁ ℓ).toReal * ((ℓ : ℝ) + 1)) =
      fun ℓ : ℕ ↦ ((ℓ : ℝ) + 1) * ((1 - (1 / 4 : ℝ)) * (1 / 4 : ℝ) ^ ℓ) from funext fun ℓ ↦ by
        rw [geomPMF_toReal_apply]; ring]
    exact tsum_geom_episode_length hγ₀ hγ₁
  rw [hts1, tsum_pmf_toReal_eq_one]; norm_num

private lemma err2_branch_summ (hγ₀ : (0 : ℝ) ≤ 1 / 4) (hγ₁ : (1 / 4 : ℝ) < 1) (b : Bool) :
    Summable fun x : Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState err2S × GlobalAction err2A) ↦
      (ProbabilityTheory.uniformPMF Bool b).toReal * (geomPMF hγ₀ hγ₁ x.1).toReal *
        localizedPhase2Kernel err2G err2P err2Pi 0 err2MuRef err2NuRef 0 (err2S0, err2A1)
          b x.1 x.2 * err2Phase2EstGt ((err2S0, err2A1), b, x) := by
  have hnn (x : Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState err2S × GlobalAction err2A)) :
      0 ≤ (ProbabilityTheory.uniformPMF Bool b).toReal * (geomPMF hγ₀ hγ₁ x.1).toReal *
        localizedPhase2Kernel err2G err2P err2Pi 0 err2MuRef err2NuRef 0 (err2S0, err2A1)
          b x.1 x.2 * |err2Phase2EstGt ((err2S0, err2A1), b, x)| :=
    mul_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (localizedPhase2Kernel_nonneg err2G err2P err2Pi 0 err2MuRef err2NuRef 0
        (err2S0, err2A1) b x.1 x.2)) (abs_nonneg _)
  have habs : Summable fun x :
      Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState err2S × GlobalAction err2A) ↦
      (ProbabilityTheory.uniformPMF Bool b).toReal * (geomPMF hγ₀ hγ₁ x.1).toReal *
        localizedPhase2Kernel err2G err2P err2Pi 0 err2MuRef err2NuRef 0 (err2S0, err2A1)
          b x.1 x.2 * |err2Phase2EstGt ((err2S0, err2A1), b, x)| := by
    rw [summable_sigma_of_nonneg hnn]
    refine ⟨fun _ ↦ (hasSum_fintype _).summable, Summable.of_nonneg_of_le
      (fun ℓ ↦ tsum_nonneg fun traj ↦ hnn ⟨ℓ, traj⟩) (fun ℓ ↦ ?_)
      ((summable_geom_episode_length hγ₀ hγ₁).mul_left 2)⟩
    rw [tsum_fintype]
    have hterm (traj : Fin (ℓ + 1) → GlobalState err2S × GlobalAction err2A) :
        (ProbabilityTheory.uniformPMF Bool b).toReal * (geomPMF hγ₀ hγ₁ ℓ).toReal *
          localizedPhase2Kernel err2G err2P err2Pi 0 err2MuRef err2NuRef 0 (err2S0, err2A1)
            b ℓ traj * |err2Phase2EstGt ((err2S0, err2A1), b, ⟨ℓ, traj⟩)| ≤
          2 * ((ℓ : ℝ) + 1) * ((1 - (1 / 4 : ℝ)) * (1 / 4 : ℝ) ^ ℓ) *
            (if traj = err2TrajDet (if b then (err2S0, err2A1) else (err2S0, err2A0)) ℓ
             then 1 else 0) := by
      rw [err2_ker_det b ℓ traj]
      by_cases htraj : traj = err2TrajDet (if b then (err2S0, err2A1) else (err2S0, err2A0)) ℓ
      · subst htraj
        simp only [↓reduceIte, err2_gt_sum_eq b ℓ, uniformPMF_bool_toReal b, geomPMF_toReal_apply]
        have hpow : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ ℓ := by positivity
        cases b <;> norm_num <;> nlinarith
      · simp [htraj]
    refine (Finset.sum_le_sum fun traj _ ↦ hterm traj).trans ?_
    rw [← Finset.mul_sum, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, mul_one]
    ring_nf; rfl
  refine Summable.of_norm (habs.congr fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg) (localizedPhase2Kernel_nonneg _ _ _ _ _ _ _ _ _ _ _))]

private lemma err2_branch_val (hγ₀ : (0 : ℝ) ≤ 1 / 4) (hγ₁ : (1 / 4 : ℝ) < 1) (b : Bool) :
    (∑' x : Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState err2S × GlobalAction err2A),
      (ProbabilityTheory.uniformPMF Bool b).toReal * (geomPMF hγ₀ hγ₁ x.1).toReal *
        localizedPhase2Kernel err2G err2P err2Pi 0 err2MuRef err2NuRef 0 (err2S0, err2A1)
          b x.1 x.2 * err2Phase2EstGt ((err2S0, err2A1), b, x)) =
      if b then (1 / 4 : ℝ) / (1 - 1 / 4) else -((1 / 4 : ℝ) / (1 - 1 / 4)) := by
  rw [(err2_branch_summ hγ₀ hγ₁ b).tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
  have hℓ (ℓ : ℕ) : (∑' traj : Fin (ℓ + 1) → GlobalState err2S × GlobalAction err2A,
      (ProbabilityTheory.uniformPMF Bool b).toReal * (geomPMF hγ₀ hγ₁ ℓ).toReal *
        localizedPhase2Kernel err2G err2P err2Pi 0 err2MuRef err2NuRef 0 (err2S0, err2A1)
          b ℓ traj * err2Phase2EstGt ((err2S0, err2A1), b, ⟨ℓ, traj⟩)) =
      (if b then 1 else -1) * ((geomPMF hγ₀ hγ₁ ℓ).toReal * (ℓ : ℝ)) := by
    rw [tsum_fintype]
    simp_rw [err2_ker_det b ℓ]
    rw [Finset.sum_eq_single
      (err2TrajDet (if b then (err2S0, err2A1) else (err2S0, err2A0)) ℓ)
      (fun traj _ hne ↦ by simp [hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte, err2_gt_sum_eq b ℓ, uniformPMF_bool_toReal b]
    cases b <;> simp <;> ring
  simp_rw [hℓ, tsum_mul_left, err2_gt_len hγ₀ hγ₁]
  cases b <;> simp

private lemma err2_locAdv (hγ₀ : (0 : ℝ) ≤ 1 / 4) (hγ₁ : (1 / 4 : ℝ) < 1) :
    localizedAdvantage err2G err2P err2R hγ₀ hγ₁ err2Pi 0 err2MuRef err2NuRef 0
      err2S0 err2A1 = -1 := by
  have hlocV : localValue err2P err2R hγ₀ hγ₁ err2Pi 0 err2S0 = 4 / 3 := by
    have hfp : ProbabilityTheory.randPolicyBellmanOp (globalTrans err2P)
        (fun s' a' ↦ err2R 0 (s' 0) (a' 0)) (1 / 4) (globalPolicy err2Pi)
        (fun _ ↦ (4 / 3 : ℝ)) = fun _ ↦ 4 / 3 := by
      ext s'
      rw [randPolicyBellmanOp_apply, err2_pol_pure s']
      rw [Finset.sum_eq_single err2A0 (fun a' _ ha' ↦ by simp [PMF.pure_apply, ha'])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul, bellmanActionVal_def]
      simp_rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul, err2R, err2A0]
      norm_num
    rw [localValue_def]
    exact congr_fun (ProbabilityTheory.randPolicyValue_unique _ _ _ _ _ hfp).symm err2S0
  have hlocQ : localQ err2P err2R hγ₀ hγ₁ err2Pi 0 err2S0 err2A1 = 1 / 3 := by
    rw [localQ_eq_add_sum]
    have hv_eq : ∀ s' : GlobalState err2S,
        localValue err2P err2R hγ₀ hγ₁ err2Pi 0 s' = 4 / 3 := fun s' ↦ by
      have hs' : s' = err2S0 := funext fun _ ↦ Subsingleton.elim _ _
      rw [hs', hlocV]
    simp_rw [hv_eq, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    simp [err2R, err2A1]; norm_num
  rw [localizedAdvantage_def, localizedQ_def, localizedValue_def]
  have hq_sp : ∀ sa' : GlobalState err2S × GlobalAction err2A,
      localQ err2P err2R hγ₀ hγ₁ err2Pi 0
        (ProbabilityTheory.spliceConfig (ball err2G 0 0) err2S0 sa'.1)
        (ProbabilityTheory.spliceConfig (ball err2G 0 0) err2A1 sa'.2) = 1 / 3 := fun sa' ↦ by
    have hs' : ProbabilityTheory.spliceConfig (ball err2G 0 0) err2S0 sa'.1 = err2S0 :=
      funext fun _ ↦ Subsingleton.elim _ _
    have ha' : ProbabilityTheory.spliceConfig (ball err2G 0 0) err2A1 sa'.2 = err2A1 := by
      ext k; obtain rfl : k = 0 := Subsingleton.elim k 0
      rw [ProbabilityTheory.spliceConfig_of_mem (self_mem_ball err2G 0 0)]
    rw [hs', ha', hlocQ]
  have hv_sp : ∀ s' : GlobalState err2S,
      localValue err2P err2R hγ₀ hγ₁ err2Pi 0
        (ProbabilityTheory.spliceConfig (ball err2G 0 0) err2S0 s') = 4 / 3 := fun s' ↦ by
    have hs' : ProbabilityTheory.spliceConfig (ball err2G 0 0) err2S0 s' = err2S0 :=
      funext fun _ ↦ Subsingleton.elim _ _
    rw [hs', hlocV]
  simp_rw [hq_sp, hv_sp, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  norm_num

private lemma err2_swap_len (hγ₀ : (0 : ℝ) ≤ 1 / 4) (hγ₁ : (1 / 4 : ℝ) < 1)
    (hγ'_₀ : (0 : ℝ) ≤ 1 - (1 / 4 : ℝ)) (hγ'_₁ : 1 - (1 / 4 : ℝ) < 1) :
    (∑' hℓ : ℕ × ℕ,
      ((geomPMF hγ₀ hγ₁ hℓ.1).toReal * (geomPMF hγ'_₀ hγ'_₁ hℓ.2).toReal) *
        (((hℓ.1 : ℝ) + 1) + ((hℓ.2 : ℝ) + 1))) =
      1 / (1 - (1 / 4 : ℝ)) + 1 / (1 / 4 : ℝ) := by
  have hs1 : Summable fun h : ℕ ↦ (geomPMF hγ₀ hγ₁ h).toReal * ((h : ℝ) + 1) :=
    (summable_geom_episode_length hγ₀ hγ₁).congr fun h ↦ by rw [geomPMF_toReal_apply]; ring
  have hs1' : Summable fun ℓ : ℕ ↦ (geomPMF hγ'_₀ hγ'_₁ ℓ).toReal * ((ℓ : ℝ) + 1) :=
    (summable_geom_episode_length hγ'_₀ hγ'_₁).congr fun ℓ ↦ by rw [geomPMF_toReal_apply]; ring
  have hs0 : Summable fun h : ℕ ↦ (geomPMF hγ₀ hγ₁ h).toReal :=
    (hasSum_pmf_toReal (geomPMF hγ₀ hγ₁)).summable
  have hs0' : Summable fun ℓ : ℕ ↦ (geomPMF hγ'_₀ hγ'_₁ ℓ).toReal :=
    (hasSum_pmf_toReal (geomPMF hγ'_₀ hγ'_₁)).summable
  obtain ⟨hp1, hts1⟩ := summable_prod_mul (α := ℕ) (β := ℕ)
    (fun h ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_add_one_pos h).le)
    (fun _ ↦ ENNReal.toReal_nonneg) hs1 hs0'
  obtain ⟨hp2, hts2⟩ := summable_prod_mul (α := ℕ) (β := ℕ) (fun _ ↦ ENNReal.toReal_nonneg)
    (fun ℓ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_add_one_pos ℓ).le) hs0 hs1'
  rw [show (fun hℓ : ℕ × ℕ ↦
      ((geomPMF hγ₀ hγ₁ hℓ.1).toReal * (geomPMF hγ'_₀ hγ'_₁ hℓ.2).toReal) *
        (((hℓ.1 : ℝ) + 1) + ((hℓ.2 : ℝ) + 1))) = fun hℓ : ℕ × ℕ ↦
      (geomPMF hγ₀ hγ₁ hℓ.1).toReal * ((hℓ.1 : ℝ) + 1) * (geomPMF hγ'_₀ hγ'_₁ hℓ.2).toReal +
      (geomPMF hγ₀ hγ₁ hℓ.1).toReal * ((geomPMF hγ'_₀ hγ'_₁ hℓ.2).toReal *
        ((hℓ.2 : ℝ) + 1)) from funext fun _ ↦ by ring,
    hp1.tsum_add hp2, hts1, hts2, tsum_pmf_toReal_eq_one, tsum_pmf_toReal_eq_one, mul_one,
    one_mul]
  have ha1 : (∑' h : ℕ, (geomPMF hγ₀ hγ₁ h).toReal * ((h : ℝ) + 1)) =
      1 / (1 - (1 / 4 : ℝ)) := by
    rw [show (fun h : ℕ ↦ (geomPMF hγ₀ hγ₁ h).toReal * ((h : ℝ) + 1)) =
      fun h : ℕ ↦ ((h : ℝ) + 1) * ((1 - (1 / 4 : ℝ)) * (1 / 4 : ℝ) ^ h) from funext fun h ↦ by
        rw [geomPMF_toReal_apply]; ring]
    exact tsum_geom_episode_length hγ₀ hγ₁
  have ha2 : (∑' ℓ : ℕ, (geomPMF hγ'_₀ hγ'_₁ ℓ).toReal * ((ℓ : ℝ) + 1)) =
      1 / (1 - (1 - (1 / 4 : ℝ))) := by
    rw [show (fun ℓ : ℕ ↦ (geomPMF hγ'_₀ hγ'_₁ ℓ).toReal * ((ℓ : ℝ) + 1)) =
      fun ℓ : ℕ ↦ ((ℓ : ℝ) + 1) * ((1 - (1 - (1 / 4 : ℝ))) * (1 - (1 / 4 : ℝ)) ^ ℓ) from
      funext fun ℓ ↦ by rw [geomPMF_toReal_apply]; ring]
    exact tsum_geom_episode_length hγ'_₀ hγ'_₁
  rw [ha1, ha2]; norm_num

/-- **Algorithm 2 (`\label{alg:sampler}`, Appendix F) literal-wording counterexample**:
there exists a genuine finite $1$-agent MDP with $\gamma = 1/4$ and $r_k \in [0, 1]$ showing both:
(i) summing Phase 2 only over $h' > h$ (omitting index $0$ in `traj`) reduces the Phase 2
reward-count expectation to $\gamma / (1 - \gamma) < 1 / (1 - \gamma)$ and produces a biased
advantage estimate $0 \neq -1 = \widetilde{A}_0^\pi$; and
(ii) interpreting "with termination probability $\gamma$" literally (continuation probability
$1 - \gamma$) yields total expected length $\frac{1}{1 - \gamma} + \frac{1}{\gamma} \neq
\frac{2}{1 - \gamma}$. -/
theorem alg2_literal_wording_erratum_counterexample :
    ∃ (P : ∀ _ : Fin 1, GlobalState (fun _ : Fin 1 ↦ Unit) →
        GlobalAction (fun _ : Fin 1 ↦ Fin 2) → PMF Unit)
      (r_rew : ∀ _ : Fin 1, Unit → Fin 2 → ℝ)
      (π : ∀ _ : Fin 1, GlobalState (fun _ : Fin 1 ↦ Unit) → PMF (Fin 2))
      (s : GlobalState (fun _ : Fin 1 ↦ Unit))
      (a_one : GlobalAction (fun _ : Fin 1 ↦ Fin 2))
      (μ_ref : PMF (GlobalState (fun _ : Fin 1 ↦ Unit)))
      (ν_ref : PMF (GlobalState (fun _ : Fin 1 ↦ Unit) × GlobalAction (fun _ : Fin 1 ↦ Fin 2))),
      let γ : ℝ := 1 / 4
      let hγ₀ : (0 : ℝ) ≤ 1 / 4 := by norm_num
      let hγ₁ : (1 / 4 : ℝ) < 1 := by norm_num
      let hγ'_₀ : (0 : ℝ) ≤ 1 - γ := by norm_num
      let hγ'_₁ : 1 - γ < 1 := by norm_num
      let G : SimpleGraph (Fin 1) := ⊥
      let phase2EstGt :
          Alg2Sample (fun _ : Fin 1 ↦ Unit) (fun _ : Fin 1 ↦ Fin 2) → ℝ := fun z ↦
        let sum_gt := ∑ m : Fin z.2.2.1,
          r_rew 0 ((z.2.2.2 ⟨m.1 + 1, Nat.succ_lt_succ m.2⟩).1 0)
            ((z.2.2.2 ⟨m.1 + 1, Nat.succ_lt_succ m.2⟩).2 0)
        if z.2.1 then 2 * sum_gt else -2 * sum_gt
      (∀ k s_k a_k, 0 ≤ r_rew k s_k a_k ∧ r_rew k s_k a_k ≤ 1) ∧
      ((∑' ℓ : ℕ, (geomPMF hγ₀ hγ₁ ℓ).toReal * (ℓ : ℝ)) = γ / (1 - γ) ∧
        γ / (1 - γ) < 1 / (1 - γ)) ∧
      ((∑' y : Bool × Σ ℓ : ℕ,
          (Fin (ℓ + 1) → GlobalState (fun _ : Fin 1 ↦ Unit) × GlobalAction (fun _ : Fin 1 ↦ Fin 2)),
          (ProbabilityTheory.uniformPMF Bool y.1).toReal * (geomPMF hγ₀ hγ₁ y.2.1).toReal *
            localizedPhase2Kernel G P π 0 μ_ref ν_ref 0 (s, a_one) y.1 y.2.1 y.2.2 *
            phase2EstGt ((s, a_one), y)) = 0 ∧
        localizedAdvantage G P r_rew hγ₀ hγ₁ π 0 μ_ref ν_ref 0 s a_one = -1) ∧
      ((∑' hℓ : ℕ × ℕ,
          ((geomPMF hγ₀ hγ₁ hℓ.1).toReal * (geomPMF hγ'_₀ hγ'_₁ hℓ.2).toReal) *
            (((hℓ.1 : ℝ) + 1) + ((hℓ.2 : ℝ) + 1))) = 1 / (1 - γ) + 1 / γ ∧
        1 / (1 - γ) + 1 / γ ≠ 2 / (1 - γ)) := by
  refine ⟨err2P, err2R, err2Pi, err2S0, err2A1, err2MuRef, err2NuRef,
    fun k s_k a_k ↦ by dsimp only [err2R]; split_ifs <;> norm_num,
    ⟨err2_gt_len _ _, by norm_num⟩, ⟨?_, err2_locAdv _ _⟩, ⟨err2_swap_len _ _ _ _, by norm_num⟩⟩
  · dsimp only
    let f : (Bool × Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState err2S × GlobalAction err2A)) → ℝ :=
      fun y ↦ (ProbabilityTheory.uniformPMF Bool y.1).toReal *
        (geomPMF (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1) y.2.1).toReal *
        localizedPhase2Kernel err2G err2P err2Pi 0 err2MuRef err2NuRef 0 (err2S0, err2A1)
          y.1 y.2.1 y.2.2 *
        err2Phase2EstGt ((err2S0, err2A1), y)
    have hprod_summ := (summable_boolProd (f := f)
      (err2_branch_summ _ _ false) (err2_branch_summ _ _ true)).1
    have hts : (∑' y, f y) = 0 := by
      rw [hprod_summ.tsum_prod, tsum_bool, err2_branch_val _ _ false, err2_branch_val _ _ true]
      norm_num
    exact hts

/-- **Proposition 19 (Section `\ref{app:stat}`, Appendix F) pointwise norm counterexample**:
there exists a genuine finite MDP satisfying all hypotheses of Proposition 19 with $B = 1$, $W = 1$,
$\gamma = 1/2$, and an outcome $z$ in the support of `localizedAlg2SamplerPMF` for which
$\|v_k(w, z)\| = 28 > 24 = 8 B (B W + \frac{1}{1 - \gamma})$, refuting the loose pointwise bound
$\|v_t\| \le \rho$ on lines 874–876 while the second-moment bound `tsum_alg2StochGrad_norm_sq_le`
holds. -/
theorem prop19_pointwise_norm_counterexample :
    ∃ (G : SimpleGraph (Fin 1))
      (P : ∀ _ : Fin 1, GlobalState (fun _ : Fin 1 ↦ Unit) →
        GlobalAction (fun _ : Fin 1 ↦ Fin 1) → PMF Unit)
      (r_rew : ∀ _ : Fin 1, Unit → Fin 1 → ℝ) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
      (π : ∀ _ : Fin 1, GlobalState (fun _ : Fin 1 ↦ Unit) → PMF (Fin 1))
      (ν : PMF (GlobalState (fun _ : Fin 1 ↦ Unit) × GlobalAction (fun _ : Fin 1 ↦ Fin 1)))
      (μ_ref : PMF (GlobalState (fun _ : Fin 1 ↦ Unit)))
      (ν_ref : PMF (GlobalState (fun _ : Fin 1 ↦ Unit) × GlobalAction (fun _ : Fin 1 ↦ Fin 1)))
      (gradLogLocal : ∀ _ : Fin 1, GlobalState (fun _ : Fin 1 ↦ Unit) →
        Fin 1 → EuclideanSpace ℝ (Fin 1))
      (w : EuclideanSpace ℝ (Fin 1)) (B W : ℝ)
      (z : Alg2Sample (fun _ : Fin 1 ↦ Unit) (fun _ : Fin 1 ↦ Fin 1)),
      0 < B ∧ 0 < W ∧ (∀ k s_k a_k, 0 ≤ r_rew k s_k a_k ∧ r_rew k s_k a_k ≤ 1) ∧
      (∀ k s a_k, ‖gradLogLocal k s a_k‖ ≤ B) ∧ ‖w‖ ≤ W ∧
      localizedAlg2SamplerPMF G P hγ₀ hγ₁ π 0 ν μ_ref ν_ref 0 z ≠ 0 ∧
      8 * B * (B * W + 1 / (1 - γ)) < ‖alg2StochGrad r_rew gradLogLocal 0 w z‖ := by
  let G : SimpleGraph (Fin 1) := ⊥
  let S : Fin 1 → Type := fun _ ↦ Unit
  let A : Fin 1 → Type := fun _ ↦ Fin 1
  let P : ∀ _ : Fin 1, GlobalState S → GlobalAction A → PMF Unit := fun _ _ _ ↦ PMF.pure ()
  let r_rew : ∀ _ : Fin 1, Unit → Fin 1 → ℝ := fun _ _ _ ↦ 1
  let γ : ℝ := 1 / 2
  have hγ₀ : 0 ≤ γ := by norm_num
  have hγ₁ : γ < 1 := by norm_num
  let π : ∀ _ : Fin 1, GlobalState S → PMF (Fin 1) := fun _ _ ↦ PMF.pure 0
  let sa : GlobalState S × GlobalAction A := (fun _ ↦ (), fun _ ↦ 0)
  let ν : PMF (GlobalState S × GlobalAction A) := PMF.pure sa
  let μ_ref : PMF (GlobalState S) := PMF.pure sa.1
  let ν_ref : PMF (GlobalState S × GlobalAction A) := PMF.pure sa
  let gradLogLocal : ∀ _ : Fin 1, GlobalState S → Fin 1 → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)
  let w : EuclideanSpace ℝ (Fin 1) := 0
  let z : Alg2Sample S A := (sa, true, ⟨6, fun _ ↦ sa⟩)
  have hnorm_g : ∀ k s a_k, ‖gradLogLocal k s a_k‖ = 1 := fun k s a_k ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]; simp [gradLogLocal]
  have hvis_eq_one : visitationSamplerPMF P hγ₀ hγ₁ π ν sa = 1 := by
    have huniq : ∀ x : GlobalState S × GlobalAction A, x = sa := fun x ↦ Subsingleton.elim x sa
    rw [← (visitationSamplerPMF P hγ₀ hγ₁ π ν).tsum_coe, tsum_fintype]
    rw [Finset.sum_eq_single sa (fun x _ hx ↦ absurd (huniq x) hx)
      (fun h ↦ absurd (Finset.mem_univ sa) h)]
  have hroll_eq_one : ∀ x : GlobalState S × GlobalAction A,
      rolloutTrajPMF P π 6 x (fun _ ↦ sa) = 1 := fun x ↦ by
    have huniq : ∀ traj : Fin 7 → GlobalState S × GlobalAction A, traj = (fun _ ↦ sa) :=
      fun traj ↦ funext fun _ ↦ Subsingleton.elim _ _
    rw [← (rolloutTrajPMF P π 6 x).tsum_coe, tsum_fintype]
    rw [Finset.sum_eq_single (fun _ ↦ sa) (fun t _ ht ↦ absurd (huniq t) ht)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  have href_eq_one : ν_ref sa = 1 := by simp [ν_ref]
  have hsupp : localizedAlg2SamplerPMF G P hγ₀ hγ₁ π 0 ν μ_ref ν_ref 0 z ≠ 0 := by
    dsimp only [z]
    rw [localizedAlg2SamplerPMF_apply, hvis_eq_one]
    simp only [↓reduceIte]
    have hsum_ref : (∑ sa_ref : GlobalState S × GlobalAction A,
        ν_ref sa_ref * rolloutTrajPMF P π 6 (spliceConfig (ball G 0 0) sa.1 sa_ref.1,
          spliceConfig (ball G 0 0) sa.2 sa_ref.2) (fun _ ↦ sa)) = 1 := by
      rw [Finset.sum_eq_single sa (fun x _ hx ↦ by simp [ν_ref, hx])
        (fun h ↦ absurd (Finset.mem_univ sa) h), href_eq_one, hroll_eq_one, mul_one]
    rw [hsum_ref, mul_one, one_mul]
    refine mul_ne_zero ?_ ?_
    · rw [ProbabilityTheory.uniformPMF_apply, Fintype.card_bool]
      exact ENNReal.inv_ne_zero.mpr (by norm_num)
    · rw [geomPMF_apply]
      exact (ENNReal.ofReal_pos.mpr (by dsimp only [γ]; norm_num)).ne'
  have hgt : 8 * (1 : ℝ) * (1 * 1 + 1 / (1 - γ)) < ‖alg2StochGrad r_rew gradLogLocal 0 w z‖ := by
    dsimp only [z]
    rw [alg2StochGrad_apply, phase2AdvantageEst_apply]
    simp only [↓reduceIte]
    have hsum_r : ∑ m : Fin (6 + 1), r_rew 0 (sa.1 0) (sa.2 0) = 7 := by simp [r_rew]
    rw [hsum_r, show inner ℝ (gradLogLocal 0 (sa.1) (sa.2 0)) w = 0 by simp [w],
      norm_smul, hnorm_g 0 sa.1 (sa.2 0), mul_one, Real.norm_eq_abs]
    dsimp only [γ]; norm_num
  refine ⟨G, P, r_rew, γ, hγ₀, hγ₁, π, ν, μ_ref, ν_ref, gradLogLocal, w, 1, 1, z,
    zero_lt_one, zero_lt_one, fun _ _ _ ↦ by norm_num [r_rew],
    fun k s a_k ↦ (hnorm_g k s a_k).le, by simp [w], hsupp, hgt⟩

end Alg2ErrataCounterexamples

end Papers.arxiv_2109_11692
