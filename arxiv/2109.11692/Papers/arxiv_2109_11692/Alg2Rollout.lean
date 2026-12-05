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

public import PaperLib.Probability.Decision.OnlineRegret.Hedge
public import Papers.arxiv_2109_11692.SamplerStatisticalError

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Algorithm 2 Phase-2 Rollout Trajectory Distribution and Sample Space

Formalizes Phase 2 of Algorithm 2 of Alfano and Rebeschini (2021),
*Dimension-Free Rates for Natural Policy Gradient in Multi-Agent Reinforcement Learning*
(`arXiv:2109.11692v1`) under standard Lean axioms, building on `SamplerStatisticalError`.

## Main declarations

- `Papers.arxiv_2109_11692.rolloutTrajPMF`, `rolloutTrajPMF_zero`, `rolloutTrajPMF_succ`,
  `rolloutTrajPMF_map_eval`, `tsum_geom_rollout_eq_localQ`, `tsum_geom_rollout_eq_localValue`:
  finite-length rollout trajectory distribution and unbiasedness for `localQ` and `localValue`.
- `Papers.arxiv_2109_11692.Alg2Sample`, `alg2SamplerPMF`, `alg2SamplerPMF_apply`,
  `localizedAlg2SamplerPMF`, `localizedAlg2SamplerPMF_apply`, `alg2_expected_episode_length`:
  Algorithm 2 sample distributions and exact expected total episode length $2 / (1 - \gamma)$.

## Source correspondence

Corresponds to `MARL_NPG.tex` (`arXiv:2109.11692v1`):
- Section 4 (`2/(1 - \gamma)` expected episode length) and Appendix F.

## Formalization Notes

In `Algorithm 2` (`\label{alg:sampler}`, `MARL_NPG.tex` lines 881–899 vs. line 429):
(i) lines 893 and 896 accumulate rewards only over `h' > h` rather than `h' \ge h` (omitting `t = 0`
reward `r_k(s_k(h), a_k(h))`, biasing `\widehat{Q}_k` and `\widehat{V}_k`, and halving/shrinking
Phase 2 expected length to `\gamma / (1 - \gamma)`); (ii) lines 893 and 896 say "with termination
probability `\gamma`" instead of continuation probability `\gamma` (termination probability
`1 - \gamma`); and (iii) lines 893 and 896 omit agent subscript `k` on `r_k(s_k(h'), a_k(h'))`. See
`Alg2UnbiasedMoment.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2109_11692

/-! ### Generic PMF & Summability Helpers -/

private lemma pmf_toReal_le_one {α : Type*} (p : PMF α) (x : α) : (p x).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one.symm ▸ PMF.coe_le_one p x)

/-- Real-valued probability masses of a `PMF α` sum to `1` (`HasSum` form). -/
lemma hasSum_pmf_toReal {α : Type*} (p : PMF α) : HasSum (fun x ↦ (p x).toReal) 1 := by
  have h : ∑' x, p x ≠ ∞ := by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top
  have hs := ENNReal.hasSum_toReal h
  rwa [show (∑' x, (p x).toReal) = 1 by
    rw [← ENNReal.tsum_toReal_eq (fun x ↦ PMF.apply_ne_top p x), PMF.tsum_coe,
      ENNReal.toReal_one]] at hs

/-- Real-valued probability masses of a `PMF α` have `tsum` equal to `1`. -/
lemma tsum_pmf_toReal_eq_one {α : Type*} (p : PMF α) : ∑' x, (p x).toReal = 1 :=
  (hasSum_pmf_toReal p).tsum_eq

/-- Summability and product factorization for `tsum` of a nonnegative product `f p.1 * g p.2`
over `α × β`. -/
lemma summable_prod_mul {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) (hf : Summable f) (hg : Summable g) :
    Summable (fun p : α × β ↦ f p.1 * g p.2) ∧
      (∑' p : α × β, f p.1 * g p.2) = (∑' a, f a) * (∑' b, g b) := by
  have hprod : Summable fun p : α × β ↦ f p.1 * g p.2 := by
    rw [summable_prod_of_nonneg fun p ↦ mul_nonneg (hf0 p.1) (hg0 p.2)]
    exact ⟨fun a ↦ hg.mul_left (f a), by simpa only [tsum_mul_left] using hf.mul_right _⟩
  exact ⟨hprod, by rw [hprod.tsum_prod]; simp_rw [tsum_mul_left, tsum_mul_right]⟩

/-- Summability and `tsum` splitting over `Bool × β` into the `false` and `true` branches. -/
lemma summable_boolProd {β E : Type*} [NormedAddCommGroup E] {f : Bool × β → E}
    (hf : Summable fun b ↦ f (false, b)) (ht : Summable fun b ↦ f (true, b)) :
    Summable f ∧ (∑' p : Bool × β, f p) = (∑' b, f (false, b)) + ∑' b, f (true, b) := by
  let e := Equiv.boolProdEquivSum β
  have h1 : Summable ((f ∘ e.symm) ∘ Sum.inl) :=
    hf.congr fun b ↦ by simp [Function.comp_def, e, Equiv.boolProdEquivSum_symm_apply]
  have h2 : Summable ((f ∘ e.symm) ∘ Sum.inr) :=
    ht.congr fun b ↦ by simp [Function.comp_def, e, Equiv.boolProdEquivSum_symm_apply]
  have hsum : Summable f := (e.symm.summable_iff (f := f)).mp (Summable.sum (f ∘ e.symm) h1 h2)
  refine ⟨hsum, ?_⟩
  rw [← e.symm.tsum_eq f, show (fun x ↦ f (e.symm x)) = f ∘ e.symm from rfl, h1.tsum_sum h2]
  simp [e, Equiv.boolProdEquivSum_symm_apply]

/-- Summability and `tsum` reduction over `α × β` with `[Fintype α]` to a finite sum over `α`
of `tsum`s over `β`. -/
lemma tsum_fintype_prod {α β E : Type*} [Fintype α] [NormedAddCommGroup E] [CompleteSpace E]
    {f : α × β → E} (hf : ∀ a, Summable fun b ↦ f (a, b))
    (hfnorm : ∀ a, Summable fun b ↦ ‖f (a, b)‖) :
    Summable f ∧ (∑' p : α × β, f p) = ∑ a : α, ∑' b : β, f (a, b) := by
  have hf_sum : Summable f := Summable.of_norm <|
    (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨hfnorm, (hasSum_fintype _).summable⟩
  exact ⟨hf_sum, (hf_sum.tsum_prod' hf).trans (tsum_fintype _)⟩

/-! ### Algorithm 2 Phase-2 Rollout Trajectory and Unbiasedness -/

section Phase2Rollout

variable {K : Type*} [Fintype K] [DecidableEq K]
variable {S : K → Type*} [∀ k, Fintype (S k)]
variable {A : K → Type*} [∀ k, Fintype (A k)]

/-- Finite-length rollout trajectory PMF of length `ℓ + 1` starting at `(s, a)` at index `0` and
evolving via `stepStateActionPMF P π` along `Fin (ℓ + 1)`. -/
def rolloutTrajPMF (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (π : ∀ k, GlobalState S → PMF (A k)) :
    (ℓ : ℕ) → GlobalState S × GlobalAction A →
      PMF (Fin (ℓ + 1) → GlobalState S × GlobalAction A)
  | 0, sa => PMF.pure (fun _ ↦ sa)
  | ℓ + 1, sa =>
    (rolloutTrajPMF P π ℓ sa).bind fun traj ↦
      (stepStateActionPMF P π (traj (Fin.last ℓ))).map fun next ↦ Fin.snoc traj next

/-- Base case `ℓ = 0` for `rolloutTrajPMF`. -/
@[simp, grind =]
lemma rolloutTrajPMF_zero (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (π : ∀ k, GlobalState S → PMF (A k)) (sa : GlobalState S × GlobalAction A) :
    rolloutTrajPMF P π 0 sa = PMF.pure (fun _ ↦ sa) := by rfl

/-- Recursive step for `rolloutTrajPMF`. -/
@[simp, grind =]
lemma rolloutTrajPMF_succ (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (π : ∀ k, GlobalState S → PMF (A k)) (ℓ : ℕ) (sa : GlobalState S × GlobalAction A) :
    rolloutTrajPMF P π (ℓ + 1) sa =
      (rolloutTrajPMF P π ℓ sa).bind fun traj ↦
        (stepStateActionPMF P π (traj (Fin.last ℓ))).map fun next ↦ Fin.snoc traj next := by
  rfl

private lemma pmf_map_snoc_last (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (π : ∀ k, GlobalState S → PMF (A k)) (ℓ : ℕ) (sa : GlobalState S × GlobalAction A) :
    (rolloutTrajPMF P π ℓ sa).map (fun traj ↦ traj (Fin.last ℓ)) =
      nStepStateActionPMF P π (PMF.pure sa) ℓ := by
  induction ℓ with
  | zero => rw [rolloutTrajPMF_zero, nStepStateActionPMF_zero, PMF.pure_map]
  | succ ℓ ih =>
    rw [rolloutTrajPMF_succ, PMF.map_bind, nStepStateActionPMF_succ, ← ih, PMF.bind_map]
    refine congr_arg _ (funext fun traj ↦ ?_)
    rw [PMF.map_comp, show (fun traj' : Fin (ℓ + 2) → GlobalState S × GlobalAction A ↦
      traj' (Fin.last (ℓ + 1))) ∘ Fin.snoc (α := fun _ ↦ GlobalState S × GlobalAction A) traj =
      id from funext fun next ↦
        Fin.snoc_last (α := fun _ ↦ GlobalState S × GlobalAction A) next traj, PMF.map_id]; rfl

/-- The marginal distribution at step `m : Fin (ℓ + 1)` of `rolloutTrajPMF P π ℓ sa` equals
`nStepStateActionPMF P π (PMF.pure sa) m.1`. -/
theorem rolloutTrajPMF_map_eval (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (π : ∀ k, GlobalState S → PMF (A k)) (ℓ : ℕ) (sa : GlobalState S × GlobalAction A)
    (m : Fin (ℓ + 1)) :
    (rolloutTrajPMF P π ℓ sa).map (fun traj ↦ traj m) =
      nStepStateActionPMF P π (PMF.pure sa) m.1 := by
  induction ℓ with
  | zero =>
    rw [Fin.eq_zero m, rolloutTrajPMF_zero, PMF.pure_map]; simp [nStepStateActionPMF_zero]
  | succ ℓ ih =>
    cases m using Fin.lastCases with
    | last => simpa using pmf_map_snoc_last P π (ℓ + 1) sa
    | cast j =>
      rw [rolloutTrajPMF_succ, PMF.map_bind]
      have hconst : (fun traj : Fin (ℓ + 1) → GlobalState S × GlobalAction A ↦
          ((stepStateActionPMF P π (traj (Fin.last ℓ))).map
            (Fin.snoc (α := fun _ ↦ GlobalState S × GlobalAction A) traj)).map
            (fun traj' ↦ traj' j.castSucc)) = fun traj ↦ PMF.pure (traj j) := by
        funext traj
        rw [PMF.map_comp, show (fun traj' : Fin (ℓ + 2) → GlobalState S × GlobalAction A ↦
          traj' j.castSucc) ∘ Fin.snoc (α := fun _ ↦ GlobalState S × GlobalAction A) traj =
          fun _ ↦ traj j from funext fun next ↦
            Fin.snoc_castSucc (α := fun _ ↦ GlobalState S × GlobalAction A) next traj j]
        exact PMF.map_const _ (traj j)
      rw [hconst]
      exact (PMF.bind_pure_comp (fun traj ↦ traj j) (rolloutTrajPMF P π ℓ sa)).trans (ih j)

private lemma sum_pmf_map_toReal_mul {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (f : α → β) (g : β → ℝ) :
    ∑ b : β, ((μ.map f) b).toReal * g b = ∑ a : α, (μ a).toReal * g (f a) := by
  classical
  have hmap (b : β) : ((μ.map f) b).toReal = ∑ a : α, (if b = f a then (μ a).toReal else 0) := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun a _ ↦ by
      split_ifs <;> [exact PMF.apply_ne_top μ a; exact ENNReal.zero_ne_top]]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  simp_rw [hmap, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (f a) (fun b _ hb ↦ by simp [hb]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

private lemma rollout_step_reward_expectation
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) (π : ∀ k, GlobalState S → PMF (A k))
    (k : K) (ℓ : ℕ) (sa : GlobalState S × GlobalAction A) :
    ∑ traj : Fin (ℓ + 1) → GlobalState S × GlobalAction A,
        (rolloutTrajPMF P π ℓ sa traj).toReal *
          ∑ m : Fin (ℓ + 1), r_rew k ((traj m).1 k) ((traj m).2 k) =
      ∑ m ∈ Finset.range (ℓ + 1), ∑ sa' : GlobalState S × GlobalAction A,
        (nStepStateActionPMF P π (PMF.pure sa) m sa').toReal * r_rew k (sa'.1 k) (sa'.2 k) := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact (Finset.sum_congr rfl fun m _ ↦ by
    rw [← rolloutTrajPMF_map_eval P π ℓ sa m, sum_pmf_map_toReal_mul]).trans
    (Fin.sum_univ_eq_sum_range (fun m ↦ ∑ sa' : GlobalState S × GlobalAction A,
      (nStepStateActionPMF P π (PMF.pure sa) m sa').toReal * r_rew k (sa'.1 k) (sa'.2 k)) (ℓ + 1))

private lemma nStepStateActionPMF_pure_succ_eq_sum
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (π : ∀ k, GlobalState S → PMF (A k))
    (sa : GlobalState S × GlobalAction A) (m : ℕ) (f : GlobalState S × GlobalAction A → ℝ) :
    ∑ sa' : GlobalState S × GlobalAction A,
        (nStepStateActionPMF P π (PMF.pure sa) (m + 1) sa').toReal * f sa' =
      ∑ s' : GlobalState S, (globalTrans P sa.1 sa.2 s').toReal *
        ∑ a' : GlobalAction A, (globalPolicy π s' a').toReal *
          ∑ sa'' : GlobalState S × GlobalAction A,
            (nStepStateActionPMF P π (PMF.pure (s', a')) m sa'').toReal * f sa'' := by
  rw [nStepStateActionPMF_succ_eq_step_init, PMF.pure_bind, stepStateActionPMF_eq_bind_map,
    nStepStateActionPMF_bind]
  have hpt1 (sa' : GlobalState S × GlobalAction A) :
      (((globalTrans P sa.1 sa.2).bind fun s' ↦
        nStepStateActionPMF P π ((globalPolicy π s').map fun a' ↦ (s', a')) m) sa').toReal =
        ∑ s' : GlobalState S, (globalTrans P sa.1 sa.2 s').toReal *
          ((nStepStateActionPMF P π
            ((globalPolicy π s').map fun a' ↦ (s', a')) m) sa').toReal := by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
  rw [show (∑ sa' : GlobalState S × GlobalAction A, (((globalTrans P sa.1 sa.2).bind fun s' ↦
      nStepStateActionPMF P π ((globalPolicy π s').map fun a' ↦ (s', a')) m) sa').toReal *
      f sa') = ∑ s' : GlobalState S, (globalTrans P sa.1 sa.2 s').toReal *
      ∑ sa' : GlobalState S × GlobalAction A, ((nStepStateActionPMF P π
        ((globalPolicy π s').map fun a' ↦ (s', a')) m) sa').toReal * f sa' from by
    simp_rw [hpt1, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  refine Finset.sum_congr rfl fun s' _ ↦ congrArg _ ?_
  have hmap : (globalPolicy π s').map (fun a' ↦ (s', a')) =
      (globalPolicy π s').bind (fun a' ↦ PMF.pure (s', a')) :=
    (PMF.bind_pure_comp (fun a' ↦ (s', a')) (globalPolicy π s')).symm
  rw [hmap, nStepStateActionPMF_bind]
  have hpt2 (sa' : GlobalState S × GlobalAction A) :
      (((globalPolicy π s').bind
        fun a' ↦ nStepStateActionPMF P π (PMF.pure (s', a')) m) sa').toReal =
        ∑ a' : GlobalAction A, (globalPolicy π s' a').toReal *
          (nStepStateActionPMF P π (PMF.pure (s', a')) m sa').toReal := by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
  simp_rw [hpt2, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma abs_nStep_reward_le
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) (π : ∀ k, GlobalState S → PMF (A k))
    (k : K) (sa : GlobalState S × GlobalAction A) (m : ℕ) :
    |∑ sa' : GlobalState S × GlobalAction A,
        (nStepStateActionPMF P π (PMF.pure sa) m sa').toReal * r_rew k (sa'.1 k) (sa'.2 k)| ≤
      ∑ sa' : GlobalState S × GlobalAction A, |r_rew k (sa'.1 k) (sa'.2 k)| :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun sa' _ ↦ by
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_left (abs_nonneg _) (pmf_toReal_le_one _ sa')

private lemma summable_geom_nStep_expectation
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (k : K) (sa : GlobalState S × GlobalAction A) :
    Summable fun m : ℕ ↦ γ ^ m *
      ∑ sa' : GlobalState S × GlobalAction A,
        (nStepStateActionPMF P π (PMF.pure sa) m sa').toReal * r_rew k (sa'.1 k) (sa'.2 k) := by
  let M : ℝ := ∑ sa' : GlobalState S × GlobalAction A, |r_rew k (sa'.1 k) (sa'.2 k)|
  refine Summable.of_norm_bounded ((hasSum_geometric_of_lt_one hγ₀ hγ₁).summable.mul_left M)
    fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ m)]
  exact (mul_le_mul_of_nonneg_left (abs_nStep_reward_le P r_rew π k sa m)
    (pow_nonneg hγ₀ m)).trans_eq (mul_comm _ _)

/-- **Algorithm 2 Phase-2 Q-estimator unbiasedness**: averaging the undiscounted trajectory sum
$\sum_{m : \mathrm{Fin}(\ell + 1)} r_k(s_k(m), a_k(m))$ over $\ell \sim \mathrm{Geom}(1 - \gamma)$
and `traj ~ rolloutTrajPMF P π ℓ (s, a)` recovers `localQ P r_rew hγ₀ hγ₁ π k s a`. -/
theorem tsum_geom_rollout_eq_localQ
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (k : K)
    (s : GlobalState S) (a : GlobalAction A) :
    (∑' ℓ : ℕ, (geomPMF hγ₀ hγ₁ ℓ).toReal *
      ∑ traj : Fin (ℓ + 1) → GlobalState S × GlobalAction A,
        (rolloutTrajPMF P π ℓ (s, a) traj).toReal *
          ∑ m : Fin (ℓ + 1), r_rew k ((traj m).1 k) ((traj m).2 k)) =
      localQ P r_rew hγ₀ hγ₁ π k s a := by
  let q_est : GlobalState S × GlobalAction A → ℝ := fun sa ↦
    ∑' m : ℕ, γ ^ m * ∑ sa' : GlobalState S × GlobalAction A,
      (nStepStateActionPMF P π (PMF.pure sa) m sa').toReal * r_rew k (sa'.1 k) (sa'.2 k)
  let v_est : GlobalState S → ℝ := fun s' ↦
    ∑ a' : GlobalAction A, (globalPolicy π s' a').toReal * q_est (s', a')
  have hq_bellman (sa : GlobalState S × GlobalAction A) : q_est sa =
      r_rew k (sa.1 k) (sa.2 k) +
        γ * ∑ s' : GlobalState S, (globalTrans P sa.1 sa.2 s').toReal * v_est s' := by
    have hs := summable_geom_nStep_expectation P r_rew hγ₀ hγ₁ π k sa
    dsimp only [q_est]; rw [hs.tsum_eq_zero_add]
    have h0 : γ ^ 0 * ∑ sa' : GlobalState S × GlobalAction A,
        (nStepStateActionPMF P π (PMF.pure sa) 0 sa').toReal * r_rew k (sa'.1 k) (sa'.2 k) =
        r_rew k (sa.1 k) (sa.2 k) := by
      simp only [pow_zero, one_mul, nStepStateActionPMF_zero]
      rw [Finset.sum_eq_single sa (fun sa' _ hsa' ↦ by simp [PMF.pure_apply_of_ne sa sa' hsa'])
        (fun hsa ↦ absurd (Finset.mem_univ sa) hsa)]; simp
    rw [h0]; congr 1
    have hterm (m : ℕ) :
        γ ^ (m + 1) * ∑ sa' : GlobalState S × GlobalAction A,
          (nStepStateActionPMF P π (PMF.pure sa) (m + 1) sa').toReal *
            r_rew k (sa'.1 k) (sa'.2 k) =
        γ * ∑ s' : GlobalState S, (globalTrans P sa.1 sa.2 s').toReal *
          ∑ a' : GlobalAction A, (globalPolicy π s' a').toReal *
            (γ ^ m * ∑ sa'' : GlobalState S × GlobalAction A,
              (nStepStateActionPMF P π (PMF.pure (s', a')) m sa'').toReal *
                r_rew k (sa''.1 k) (sa''.2 k)) := by
      rw [nStepStateActionPMF_pure_succ_eq_sum, pow_succ', mul_assoc]; simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a' _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hterm, tsum_mul_left]; congr 1
    have hsum_sa (s' : GlobalState S) (a' : GlobalAction A) : Summable fun m : ℕ ↦
        (globalTrans P sa.1 sa.2 s').toReal * ((globalPolicy π s' a').toReal *
          (γ ^ m * ∑ sa'' : GlobalState S × GlobalAction A,
            (nStepStateActionPMF P π (PMF.pure (s', a')) m sa'').toReal *
              r_rew k (sa''.1 k) (sa''.2 k))) :=
      ((summable_geom_nStep_expectation P r_rew hγ₀ hγ₁ π k (s', a')).mul_left _).mul_left _
    have hpull (s' : GlobalState S) (m : ℕ) :
        (globalTrans P sa.1 sa.2 s').toReal * ∑ a' : GlobalAction A, (globalPolicy π s' a').toReal *
            (γ ^ m * ∑ sa'' : GlobalState S × GlobalAction A, (nStepStateActionPMF P π
              (PMF.pure (s', a')) m sa'').toReal * r_rew k (sa''.1 k) (sa''.2 k)) =
          ∑ a' : GlobalAction A, (globalTrans P sa.1 sa.2 s').toReal *
            ((globalPolicy π s' a').toReal * (γ ^ m * ∑ sa'' : GlobalState S × GlobalAction A,
              (nStepStateActionPMF P π (PMF.pure (s', a')) m sa'').toReal *
                r_rew k (sa''.1 k) (sa''.2 k))) := Finset.mul_sum ..
    simp_rw [hpull]
    rw [Summable.tsum_finsetSum fun s' _ ↦ summable_sum fun a' _ ↦ hsum_sa s' a']
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [Summable.tsum_finsetSum fun a' _ ↦ hsum_sa s' a']
    simp_rw [tsum_mul_left, ← Finset.mul_sum]; rfl
  have hv_fixed : ProbabilityTheory.randPolicyBellmanOp (globalTrans P)
      (fun s' a' ↦ r_rew k (s' k) (a' k)) γ (globalPolicy π) v_est = v_est := by
    ext s'; rw [randPolicyBellmanOp_apply]
    exact Finset.sum_congr rfl fun a' _ ↦
      congrArg _ (by rw [bellmanActionVal_def]; exact (hq_bellman (s', a')).symm)
  have hv_eq : v_est = localValue P r_rew hγ₀ hγ₁ π k := by
    rw [localValue_def]
    exact ProbabilityTheory.randPolicyValue_unique _ _ hγ₀ hγ₁ (globalPolicy π) hv_fixed
  rw [← show q_est (s, a) = localQ P r_rew hγ₀ hγ₁ π k s a by
    rw [localQ_eq_add_sum, hq_bellman (s, a), hv_eq]]
  simp_rw [geomPMF_toReal_apply, rollout_step_reward_expectation]
  exact tsum_geom_range_sum_eq hγ₀ hγ₁ ⟨_, abs_nStep_reward_le P r_rew π k (s, a)⟩

/-- **Algorithm 2 Phase-2 V-estimator unbiasedness**: resampling $a' \sim \mathrm{globalPolicy}\;
\pi\;s$ and averaging the geometric-horizon rollout sum over $\ell \sim \mathrm{geomPMF}$ and
`traj ~ rolloutTrajPMF P π ℓ (s, a')` recovers `localValue P r_rew hγ₀ hγ₁ π k s`. -/
theorem tsum_geom_rollout_eq_localValue
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (k : K) (s : GlobalState S) :
    (∑ a' : GlobalAction A, (globalPolicy π s a').toReal *
      ∑' ℓ : ℕ, (geomPMF hγ₀ hγ₁ ℓ).toReal *
        ∑ traj : Fin (ℓ + 1) → GlobalState S × GlobalAction A,
          (rolloutTrajPMF P π ℓ (s, a') traj).toReal *
            ∑ m : Fin (ℓ + 1), r_rew k ((traj m).1 k) ((traj m).2 k)) =
      localValue P r_rew hγ₀ hγ₁ π k s := by
  simp_rw [tsum_geom_rollout_eq_localQ]
  exact (localValue_eq_sum_localQ P r_rew hγ₀ hγ₁ π k s).symm

end Phase2Rollout

/-! ### Full Algorithm 2 Sample Space, Kernel, and Expected Episode Length -/

section Alg2Sampler

variable {K : Type*} [Fintype K] [DecidableEq K]
variable {S : K → Type*} [∀ k, Fintype (S k)]
variable {A : K → Type*} [∀ k, Fintype (A k)]

/-- Sample outcome type for Algorithm 2:
`(sa, sampleQ, ⟨L, traj⟩)` where `sa = (s(H), a(H))` is the Phase-1 visitation sample,
`sampleQ : Bool` selects Q-rollout (`true`) or V-rollout (`false`), `L : ℕ` is the Phase-2
geometric horizon, and `traj : Fin (L + 1) → GlobalState S × GlobalAction A` is the Phase-2
rollout trajectory. -/
abbrev Alg2Sample (S : K → Type*) (A : K → Type*) :=
  (GlobalState S × GlobalAction A) × Bool ×
    Σ ℓ : ℕ, (Fin (ℓ + 1) → GlobalState S × GlobalAction A)

private lemma four_bind_alg2Sample_apply {α : Type*} (p1 : PMF α) (p2 : PMF Bool) (p3 : PMF ℕ)
    (p4 : α → Bool → (ℓ : ℕ) → PMF (Fin (ℓ + 1) → α))
    (a : α) (b : Bool) (ℓ : ℕ) (t : Fin (ℓ + 1) → α) :
    (p1.bind fun a' ↦ p2.bind fun b' ↦ p3.bind fun ℓ' ↦
      (p4 a' b' ℓ').map fun t' ↦ ((a', b', (⟨ℓ', t'⟩ : Σ m : ℕ, Fin (m + 1) → α)) :
        α × Bool × Σ m : ℕ, Fin (m + 1) → α)) (a, b, ⟨ℓ, t⟩) =
      p1 a * p2 b * p3 ℓ * p4 a b ℓ t := by
  classical
  let q : α → Bool → (ℓ : ℕ) → PMF (α × Bool × Σ m : ℕ, Fin (m + 1) → α) :=
    fun a' b' ℓ' ↦ (p4 a' b' ℓ').map fun t' ↦ (a', b', ⟨ℓ', t'⟩)
  have hmap_ne (a' : α) (b' : Bool) (ℓ' : ℕ) (hne : ¬ (a' = a ∧ b' = b ∧ ℓ' = ℓ)) :
      q a' b' ℓ' (a, b, ⟨ℓ, t⟩) = 0 := by
    dsimp only [q]; rw [PMF.map_apply, tsum_eq_zero_iff]
    intro t'; split_ifs with heq
    · have h1 := Prod.ext_iff.mp heq; have h2 := Prod.ext_iff.mp h1.2
      exact absurd ⟨h1.1.symm, h2.1.symm, (Sigma.ext_iff.mp h2.2).1.symm⟩ hne
    · rfl
  have hmap_eq : q a b ℓ (a, b, ⟨ℓ, t⟩) = p4 a b ℓ t := by
    dsimp only [q]; rw [PMF.map_apply, tsum_eq_single t]
    · simp
    · intro t' ht'; split_ifs with heq
      · have hsnd : (⟨ℓ, t⟩ : Σ m : ℕ, Fin (m + 1) → α) = ⟨ℓ, t'⟩ :=
          congrArg (Prod.snd ∘ Prod.snd) heq
        exact absurd (eq_of_heq (Sigma.ext_iff.mp hsnd).2).symm ht'
      · rfl
  have h3 (a' : α) (b' : Bool) (hne : ¬ (a' = a ∧ b' = b)) :
      (p3.bind fun ℓ' ↦ q a' b' ℓ') (a, b, ⟨ℓ, t⟩) = 0 := by
    rw [PMF.bind_apply, tsum_eq_zero_iff]
    exact fun ℓ' ↦ by rw [hmap_ne a' b' ℓ' (fun h ↦ hne ⟨h.1, h.2.1⟩), mul_zero]
  have h2 (a' : α) (ha' : a' ≠ a) :
      (p2.bind fun b' ↦ p3.bind fun ℓ' ↦ q a' b' ℓ') (a, b, ⟨ℓ, t⟩) = 0 := by
    rw [PMF.bind_apply, tsum_eq_zero_iff]
    exact fun b' ↦ by rw [h3 a' b' (fun h ↦ ha' h.1), mul_zero]
  change (p1.bind fun a' ↦ p2.bind fun b' ↦ p3.bind fun ℓ' ↦ q a' b' ℓ') (a, b, ⟨ℓ, t⟩) = _
  rw [PMF.bind_apply, tsum_eq_single a (fun a' ha' ↦ by rw [h2 a' ha', mul_zero]),
    PMF.bind_apply, tsum_eq_single b (fun b' hb' ↦ by rw [h3 a b' (fun h ↦ hb' h.2), mul_zero]),
    PMF.bind_apply, tsum_eq_single ℓ (fun ℓ' hℓ' ↦ by
      rw [hmap_ne a b ℓ' (fun h ↦ hℓ' h.2.2), mul_zero]), hmap_eq, mul_assoc, mul_assoc]

/-- Full Algorithm 2 sample distribution without localization splicing:
Phase 1 samples `sa ~ visitationSamplerPMF`, then `sampleQ ~ ProbabilityTheory.uniformPMF Bool`,
then Phase 2 draws `L ~ geomPMF` and rolls out `traj ~ rolloutTrajPMF P π L (s, a)` (if
`sampleQ = true`) or resamples `a' ~ globalPolicy π s` and rolls out
`traj ~ rolloutTrajPMF P π L (s, a')` (if `sampleQ = false`). -/
def alg2SamplerPMF (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k))
    (ν : PMF (GlobalState S × GlobalAction A)) : PMF (Alg2Sample S A) :=
  (visitationSamplerPMF P hγ₀ hγ₁ π ν).bind fun sa ↦
    (ProbabilityTheory.uniformPMF Bool).bind fun sampleQ ↦
      (geomPMF hγ₀ hγ₁).bind fun ℓ ↦
        (if sampleQ then rolloutTrajPMF P π ℓ sa
         else (globalPolicy π sa.1).bind fun a' ↦ rolloutTrajPMF P π ℓ (sa.1, a')).map
          fun traj ↦ (sa, sampleQ, ⟨ℓ, traj⟩)

/-- Point mass of `alg2SamplerPMF` at `(sa, sampleQ, ⟨ℓ, traj⟩)`. -/
@[simp, grind =]
lemma alg2SamplerPMF_apply (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k))
    (ν : PMF (GlobalState S × GlobalAction A))
    (sa : GlobalState S × GlobalAction A) (sampleQ : Bool) (ℓ : ℕ)
    (traj : Fin (ℓ + 1) → GlobalState S × GlobalAction A) :
    alg2SamplerPMF P hγ₀ hγ₁ π ν (sa, sampleQ, ⟨ℓ, traj⟩) =
      visitationSamplerPMF P hγ₀ hγ₁ π ν sa *
        ProbabilityTheory.uniformPMF Bool sampleQ * geomPMF hγ₀ hγ₁ ℓ *
        (if sampleQ then rolloutTrajPMF P π ℓ sa traj
         else ∑ a' : GlobalAction A,
           globalPolicy π sa.1 a' * rolloutTrajPMF P π ℓ (sa.1, a') traj) := by
  have h := four_bind_alg2Sample_apply (visitationSamplerPMF P hγ₀ hγ₁ π ν)
    (ProbabilityTheory.uniformPMF Bool)
    (geomPMF hγ₀ hγ₁) (fun sa b ℓ ↦ if b then rolloutTrajPMF P π ℓ sa else
      (globalPolicy π sa.1).bind fun a' ↦ rolloutTrajPMF P π ℓ (sa.1, a')) sa sampleQ ℓ traj
  rw [alg2SamplerPMF]; refine h.trans ?_; congr 1; cases sampleQ <;> simp [PMF.bind_apply]

/-- Localized Phase-2 Algorithm 2 sample distribution (`\label{alg:sampler}` with reference
distribution `μ_ref`, `ν_ref` outside `ball G k rad` for agent `k`). Its marginal on `sa` is
`d^{(t)}` and its conditional advantage estimator is unbiased for `localizedAdvantage`. -/
def localizedAlg2SamplerPMF (G : SimpleGraph K)
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (rad : ℕ)
    (ν : PMF (GlobalState S × GlobalAction A))
    (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    (k : K) : PMF (Alg2Sample S A) :=
  (visitationSamplerPMF P hγ₀ hγ₁ π ν).bind fun sa ↦
    (ProbabilityTheory.uniformPMF Bool).bind fun sampleQ ↦
      (geomPMF hγ₀ hγ₁).bind fun ℓ ↦
        (if sampleQ then
          ν_ref.bind fun sa_ref ↦ rolloutTrajPMF P π ℓ
            (spliceConfig (ball G k rad) sa.1 sa_ref.1,
             spliceConfig (ball G k rad) sa.2 sa_ref.2)
         else
          μ_ref.bind fun s_ref ↦
            (globalPolicy π (spliceConfig (ball G k rad) sa.1 s_ref)).bind fun a' ↦
              rolloutTrajPMF P π ℓ (spliceConfig (ball G k rad) sa.1 s_ref, a')).map
          fun traj ↦ (sa, sampleQ, ⟨ℓ, traj⟩)

/-- Conditional Phase-2 trajectory probability kernel (in `ℝ`) given `(sa, sampleQ, ℓ)` for
`localizedAlg2SamplerPMF`. -/
def localizedPhase2Kernel (G : SimpleGraph K)
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (π : ∀ k, GlobalState S → PMF (A k)) (rad : ℕ)
    (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    (k : K) (sa : GlobalState S × GlobalAction A) (sampleQ : Bool) (ℓ : ℕ)
    (traj : Fin (ℓ + 1) → GlobalState S × GlobalAction A) : ℝ :=
  if sampleQ then
    ∑ sa_ref : GlobalState S × GlobalAction A, (ν_ref sa_ref).toReal *
      (rolloutTrajPMF P π ℓ
        (spliceConfig (ball G k rad) sa.1 sa_ref.1,
         spliceConfig (ball G k rad) sa.2 sa_ref.2) traj).toReal
  else
    ∑ s_ref : GlobalState S, (μ_ref s_ref).toReal *
      ∑ a' : GlobalAction A,
        (globalPolicy π (spliceConfig (ball G k rad) sa.1 s_ref) a').toReal *
          (rolloutTrajPMF P π ℓ
            (spliceConfig (ball G k rad) sa.1 s_ref, a') traj).toReal

/-- Definitional unfolding of `localizedPhase2Kernel`. -/
lemma localizedPhase2Kernel_def (G : SimpleGraph K)
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (π : ∀ k, GlobalState S → PMF (A k)) (rad : ℕ)
    (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    (k : K) (sa : GlobalState S × GlobalAction A) (sampleQ : Bool) (ℓ : ℕ)
    (traj : Fin (ℓ + 1) → GlobalState S × GlobalAction A) :
    localizedPhase2Kernel G P π rad μ_ref ν_ref k sa sampleQ ℓ traj =
      if sampleQ then
        ∑ sa_ref : GlobalState S × GlobalAction A, (ν_ref sa_ref).toReal *
          (rolloutTrajPMF P π ℓ
            (spliceConfig (ball G k rad) sa.1 sa_ref.1,
             spliceConfig (ball G k rad) sa.2 sa_ref.2) traj).toReal
      else
        ∑ s_ref : GlobalState S, (μ_ref s_ref).toReal *
          ∑ a' : GlobalAction A,
            (globalPolicy π (spliceConfig (ball G k rad) sa.1 s_ref) a').toReal *
              (rolloutTrajPMF P π ℓ
                (spliceConfig (ball G k rad) sa.1 s_ref, a') traj).toReal := by rfl

/-- Point mass of `localizedAlg2SamplerPMF` at `(sa, sampleQ, ⟨ℓ, traj⟩)`. -/
@[simp, grind =]
lemma localizedAlg2SamplerPMF_apply (G : SimpleGraph K)
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (rad : ℕ)
    (ν : PMF (GlobalState S × GlobalAction A))
    (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    (k : K) (sa : GlobalState S × GlobalAction A) (sampleQ : Bool) (ℓ : ℕ)
    (traj : Fin (ℓ + 1) → GlobalState S × GlobalAction A) :
    localizedAlg2SamplerPMF G P hγ₀ hγ₁ π rad ν μ_ref ν_ref k (sa, sampleQ, ⟨ℓ, traj⟩) =
      visitationSamplerPMF P hγ₀ hγ₁ π ν sa *
        ProbabilityTheory.uniformPMF Bool sampleQ * geomPMF hγ₀ hγ₁ ℓ *
        (if sampleQ then
          ∑ sa_ref : GlobalState S × GlobalAction A, ν_ref sa_ref *
            rolloutTrajPMF P π ℓ
              (spliceConfig (ball G k rad) sa.1 sa_ref.1,
               spliceConfig (ball G k rad) sa.2 sa_ref.2) traj
         else
          ∑ s_ref : GlobalState S, μ_ref s_ref *
            ∑ a' : GlobalAction A,
              globalPolicy π (spliceConfig (ball G k rad) sa.1 s_ref) a' *
                rolloutTrajPMF P π ℓ
                  (spliceConfig (ball G k rad) sa.1 s_ref, a') traj) := by
  have h := four_bind_alg2Sample_apply (visitationSamplerPMF P hγ₀ hγ₁ π ν)
    (ProbabilityTheory.uniformPMF Bool)
    (geomPMF hγ₀ hγ₁) (fun sa b ℓ ↦ if b then
      ν_ref.bind fun sa_ref ↦ rolloutTrajPMF P π ℓ
        (spliceConfig (ball G k rad) sa.1 sa_ref.1,
         spliceConfig (ball G k rad) sa.2 sa_ref.2)
    else μ_ref.bind fun s_ref ↦
      (globalPolicy π (spliceConfig (ball G k rad) sa.1 s_ref)).bind fun a' ↦
        rolloutTrajPMF P π ℓ (spliceConfig (ball G k rad) sa.1 s_ref, a'))
    sa sampleQ ℓ traj
  rw [localizedAlg2SamplerPMF]; refine h.trans ?_; congr 1; cases sampleQ <;> simp [PMF.bind_apply]

/-- Factorization of the real-valued probability mass of `localizedAlg2SamplerPMF` at
`(sa, sampleQ, ⟨ℓ, traj⟩)` into `stateActionVisitation`, `ProbabilityTheory.uniformPMF Bool`,
`geomPMF`, and `localizedPhase2Kernel`. -/
lemma localizedAlg2SamplerPMF_toReal_apply (G : SimpleGraph K)
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (rad : ℕ)
    (ν : PMF (GlobalState S × GlobalAction A))
    (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    (k : K) (sa : GlobalState S × GlobalAction A) (sampleQ : Bool) (ℓ : ℕ)
    (traj : Fin (ℓ + 1) → GlobalState S × GlobalAction A) :
    (localizedAlg2SamplerPMF G P hγ₀ hγ₁ π rad ν μ_ref ν_ref k
        (sa, sampleQ, ⟨ℓ, traj⟩)).toReal =
      stateActionVisitation P hγ₀ hγ₁ π ν sa *
        (ProbabilityTheory.uniformPMF Bool sampleQ).toReal *
        (geomPMF hγ₀ hγ₁ ℓ).toReal *
        localizedPhase2Kernel G P π rad μ_ref ν_ref k sa sampleQ ℓ traj := by
  rw [localizedAlg2SamplerPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    visitationSamplerPMF_toReal_eq_stateActionVisitation]
  congr 1
  cases sampleQ <;> simp only [localizedPhase2Kernel_def, Bool.false_eq_true, ↓reduceIte]
  · rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun _ _ ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul)
  · rw [ENNReal.toReal_sum fun _ _ ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul

/-- Nonnegativity of `localizedPhase2Kernel`. -/
lemma localizedPhase2Kernel_nonneg (G : SimpleGraph K)
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (π : ∀ k, GlobalState S → PMF (A k)) (rad : ℕ)
    (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    (k : K) (sa : GlobalState S × GlobalAction A) (b : Bool) (ℓ : ℕ)
    (traj : Fin (ℓ + 1) → GlobalState S × GlobalAction A) :
    0 ≤ localizedPhase2Kernel G P π rad μ_ref ν_ref k sa b ℓ traj := by
  cases b <;> simp only [localizedPhase2Kernel_def, ↓reduceIte, Bool.false_eq_true]
  · exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  · exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Normalization of `localizedPhase2Kernel` over trajectories of length `ℓ + 1`. -/
lemma sum_localizedPhase2Kernel_eq_one (G : SimpleGraph K)
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (π : ∀ k, GlobalState S → PMF (A k)) (rad : ℕ)
    (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    (k : K) (sa : GlobalState S × GlobalAction A) (b : Bool) (ℓ : ℕ) :
    ∑ traj : Fin (ℓ + 1) → GlobalState S × GlobalAction A,
        localizedPhase2Kernel G P π rad μ_ref ν_ref k sa b ℓ traj = 1 := by
  cases b <;> simp only [localizedPhase2Kernel_def, ↓reduceIte, Bool.false_eq_true]
  · rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
    have h1 (s_ref : GlobalState S) : (∑ traj : Fin (ℓ + 1) → GlobalState S × GlobalAction A,
        ∑ a' : GlobalAction A, (globalPolicy π (spliceConfig (ball G k rad) sa.1 s_ref)
          a').toReal * (rolloutTrajPMF P π ℓ (spliceConfig (ball G k rad) sa.1 s_ref,
          a') traj).toReal) = 1 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one, PMF.sum_toReal_eq_one]
    simp_rw [h1, mul_one, PMF.sum_toReal_eq_one]
  · rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one, PMF.sum_toReal_eq_one]

/-- Expected number of environment steps across both phases of Algorithm 2 (Section 4, line 429):
$(H + 1) + (L + 1) = \frac{2}{1 - \gamma}$. -/
theorem alg2_expected_episode_length {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (∑' hℓ : ℕ × ℕ,
      ((geomPMF hγ₀ hγ₁ hℓ.1).toReal * (geomPMF hγ₀ hγ₁ hℓ.2).toReal) *
        (((hℓ.1 : ℝ) + 1) + ((hℓ.2 : ℝ) + 1))) = 2 / (1 - γ) := by
  have hs1 : Summable fun h : ℕ ↦ (geomPMF hγ₀ hγ₁ h).toReal * ((h : ℝ) + 1) :=
    (summable_geom_episode_length hγ₀ hγ₁).congr fun h ↦ by rw [geomPMF_toReal_apply]; ring
  have hs0 : Summable fun ℓ : ℕ ↦ (geomPMF hγ₀ hγ₁ ℓ).toReal :=
    (hasSum_pmf_toReal (geomPMF hγ₀ hγ₁)).summable
  obtain ⟨hp1, hts1⟩ := summable_prod_mul (α := ℕ) (β := ℕ)
    (fun h ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_add_one_pos h).le)
    (fun _ ↦ ENNReal.toReal_nonneg) hs1 hs0
  obtain ⟨hp2, hts2⟩ := summable_prod_mul (α := ℕ) (β := ℕ) (fun _ ↦ ENNReal.toReal_nonneg)
    (fun ℓ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_add_one_pos ℓ).le) hs0 hs1
  rw [show (fun hℓ : ℕ × ℕ ↦ ((geomPMF hγ₀ hγ₁ hℓ.1).toReal * (geomPMF hγ₀ hγ₁ hℓ.2).toReal) *
      (((hℓ.1 : ℝ) + 1) + ((hℓ.2 : ℝ) + 1))) = fun hℓ : ℕ × ℕ ↦
      (geomPMF hγ₀ hγ₁ hℓ.1).toReal * ((hℓ.1 : ℝ) + 1) * (geomPMF hγ₀ hγ₁ hℓ.2).toReal +
      (geomPMF hγ₀ hγ₁ hℓ.1).toReal * ((geomPMF hγ₀ hγ₁ hℓ.2).toReal * ((hℓ.2 : ℝ) + 1)) from
      funext fun ⟨h, ℓ⟩ ↦ by ring,
    hp1.tsum_add hp2, hts1, hts2, tsum_pmf_toReal_eq_one, mul_one, one_mul]
  have heq : (∑' h : ℕ, (geomPMF hγ₀ hγ₁ h).toReal * ((h : ℝ) + 1)) =
      ∑' h : ℕ, ((h : ℝ) + 1) * ((1 - γ) * γ ^ h) :=
    tsum_congr fun h ↦ by rw [geomPMF_toReal_apply]; ring
  rw [heq]; exact sampler_total_expected_length hγ₀ hγ₁

end Alg2Sampler

end Papers.arxiv_2109_11692
