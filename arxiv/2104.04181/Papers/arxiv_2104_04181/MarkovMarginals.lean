module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanchun Liu, Daniel E. Quevedo, Karl H.
   Johansson, Branka Vucetic, Yonghui Li, "Stability Conditions for Remote State Estimation of
   Multiple Systems over Multiple Markov Fading Channels", arXiv:2104.04181 (v3),
   https://arxiv.org/abs/2104.04181. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04181.SpectralIndicators

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Closed-Loop Markov Chain Marginals and Time-Average MSE Utilities

Computes the finite-time marginal distributions of discrete-time Markov chains induced by
`Kernel.ofPMF` on `TauCeti.Probability.markovChainLaw`, proves single-sensor outcome
marginalization formulas for `closedLoopStepPMF`, and packages uniform upper and divergent lower
bounds for `avgMSE` (`Definition 1, Eq. (13)`).

## Main declarations

- `Papers.arxiv_2104_04181.iteratedPMF`,
  `Papers.arxiv_2104_04181.markovChainLaw_map_eval_ofPMF`: finite-time pushforward law of a
  `Kernel.ofPMF` chain on `TauCeti.Probability.markovChainLaw`.
- `Papers.arxiv_2104_04181.closedLoopDist`,
  `Papers.arxiv_2104_04181.closedLoopLaw_map_eval`: time-$t$ marginal PMF of the closed-loop
  AoI-and-channel Markov chain.
- `Papers.arxiv_2104_04181.jointOutcomePMF_marginal_bool`,
  `Papers.arxiv_2104_04181.lintegral_closedLoopStepPMF_sensor`: single-sensor outcome
  marginalization of the one-step closed-loop kernel.
- `Papers.arxiv_2104_04181.avgMSE_le_of_stepTraceMSE_le`,
  `Papers.arxiv_2104_04181.avgMSE_eq_top_of_tendsto_atTop`: upper-boundedness and divergence
  criteria for `avgMSE`.

## Source correspondence

- `Eq. (12)`, `Definition 1` (`Eq. (13)`): time-marginal and single-sensor transition
  computations supporting the proofs of Theorem 1 and the `v1` Section IV extensions.

## Source notes

None in this module (see `README.md#formalization-notes` for paper-level notes).
-/

public section

namespace Papers.arxiv_2104_04181

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

section MarkovChainPMFMarginals

/-- Time-`t` PMF obtained by iterating a Markov transition step `step : α → PMF α` from
initial distribution `μ₀`. -/
noncomputable def iteratedPMF {α : Type*} (step : α → PMF α) (μ₀ : PMF α) : ℕ → PMF α
  | 0 => μ₀
  | t + 1 => (iteratedPMF step μ₀ t).bind step

@[simp]
lemma iteratedPMF_zero {α : Type*} (step : α → PMF α) (μ₀ : PMF α) :
    iteratedPMF step μ₀ 0 = μ₀ := by rfl

@[simp]
lemma iteratedPMF_succ {α : Type*} (step : α → PMF α) (μ₀ : PMF α) (t : ℕ) :
    iteratedPMF step μ₀ (t + 1) = (iteratedPMF step μ₀ t).bind step := by rfl

/-- The time-`t` marginal measure of `markovChainLaw μ₀.toMeasure (Kernel.ofPMF step)` equals
`(iteratedPMF step μ₀ t).toMeasure`. -/
theorem markovChainLaw_map_eval_ofPMF {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (step : α → PMF α) (μ₀ : PMF α) (t : ℕ) :
    (TauCeti.Probability.markovChainLaw μ₀.toMeasure (Kernel.ofPMF step)).map
        (fun ω : ℕ → α ↦ ω t) =
      (iteratedPMF step μ₀ t).toMeasure := by
  induction t with
  | zero =>
    simp [iteratedPMF_zero]
  | succ t ih =>
    rw [TauCeti.Probability.markovChainLaw_map_eval_succ, ih, ← PMF.toMeasure_bind,
      iteratedPMF_succ]

/-- Lebesgue integral against a `PMF` on a countable measurable-singleton space as a `tsum`. -/
theorem lintegral_toMeasure_eq_tsum {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂p.toMeasure = ∑' x, p x * f x := by
  rw [lintegral_countable']
  refine tsum_congr fun x ↦ ?_
  rw [PMF.toMeasure_apply_singleton p x (measurableSet_singleton x), mul_comm]

/-- Lebesgue integral against a `PMF` on a finite measurable-singleton space as a finite sum. -/
theorem lintegral_toMeasure_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂p.toMeasure = ∑ x : α, p x * f x := by
  rw [lintegral_toMeasure_eq_tsum, tsum_fintype]

/-- Iterated expectation formula for `(p.bind q).toMeasure` on countable measurable-singleton
spaces. -/
theorem lintegral_toMeasure_bind {α β : Type*} [Countable β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (p : PMF α) (q : α → PMF β) (f : β → ℝ≥0∞) :
    ∫⁻ y, f y ∂(p.bind q).toMeasure = ∑' x, p x * ∫⁻ y, f y ∂(q x).toMeasure := by
  rw [lintegral_toMeasure_eq_tsum]
  calc ∑' y, (p.bind q) y * f y
      = ∑' y, (∑' x, p x * q x y) * f y := by simp only [PMF.bind_apply]
    _ = ∑' y, ∑' x, p x * (q x y * f y) := by
        refine tsum_congr fun y ↦ ?_
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun x ↦ mul_assoc _ _ _
    _ = ∑' x, ∑' y, p x * (q x y * f y) := tsum_comm
    _ = ∑' x, p x * ∑' y, q x y * f y := by
        refine tsum_congr fun x ↦ ?_
        exact ENNReal.tsum_mul_left
    _ = ∑' x, p x * ∫⁻ y, f y ∂(q x).toMeasure := by
        refine tsum_congr fun x ↦ ?_
        rw [lintegral_toMeasure_eq_tsum]

/-- Expectation of `f (ω t)` along `markovChainLaw μ₀.toMeasure (Kernel.ofPMF step)`. -/
theorem lintegral_markovChainLaw_eval_ofPMF {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (step : α → PMF α) (μ₀ : PMF α) (f : α → ℝ≥0∞) (t : ℕ) :
    ∫⁻ ω, f (ω t) ∂(TauCeti.Probability.markovChainLaw μ₀.toMeasure (Kernel.ofPMF step)) =
      ∫⁻ x, f x ∂(iteratedPMF step μ₀ t).toMeasure := by
  rw [← markovChainLaw_map_eval_ofPMF step μ₀ t,
    lintegral_map (measurable_of_countable f) (measurable_pi_apply t)]

/-- Distributivity of `iteratedPMF` over initial-distribution binding. -/
theorem iteratedPMF_bind {α : Type*} (step : α → PMF α) (p : PMF α) (q : α → PMF α) (k : ℕ) :
    iteratedPMF step (p.bind q) k = p.bind fun x ↦ iteratedPMF step (q x) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iteratedPMF_succ, ih, PMF.bind_bind]

/-- Chapman-Kolmogorov time-shift factorization for `iteratedPMF`. -/
theorem iteratedPMF_add {α : Type*} (step : α → PMF α) (μ₀ : PMF α) (t k : ℕ) :
    iteratedPMF step μ₀ (t + k) =
      (iteratedPMF step μ₀ t).bind fun x ↦ iteratedPMF step (PMF.pure x) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc]
    simp [iteratedPMF_succ, ih, PMF.bind_bind]

/-- Forward one-step Chapman-Kolmogorov decomposition from a point-mass initial state. -/
theorem iteratedPMF_succ_pure {α : Type*} (step : α → PMF α) (x : α) (k : ℕ) :
    iteratedPMF step (PMF.pure x) (k + 1) =
      (step x).bind fun y ↦ iteratedPMF step (PMF.pure y) k := by
  have h1 : iteratedPMF step (PMF.pure x) 1 = (PMF.pure x).bind step := rfl
  rw [show k + 1 = 1 + k by omega, iteratedPMF_add, h1, PMF.pure_bind]

end MarkovChainPMFMarginals

section ClosedLoopMarginals

/-- Marginal distribution of the closed-loop AoI-and-channel state at time `t`. -/
noncomputable def closedLoopDist {S : Type*} [Fintype S] [DecidableEq S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : Policy N M S) (μ₀ : PMF ((Fin N → ℕ) × S)) :
    ℕ → PMF ((Fin N → ℕ) × S) :=
  iteratedPMF (closedLoopStepPMF ch π) μ₀

lemma closedLoopDist_def {S : Type*} [Fintype S] [DecidableEq S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : Policy N M S) (μ₀ : PMF ((Fin N → ℕ) × S)) :
    closedLoopDist ch π μ₀ = iteratedPMF (closedLoopStepPMF ch π) μ₀ := by rfl

@[simp]
lemma closedLoopDist_zero {S : Type*} [Fintype S] [DecidableEq S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : Policy N M S) (μ₀ : PMF ((Fin N → ℕ) × S)) :
    closedLoopDist ch π μ₀ 0 = μ₀ := by rfl

@[simp]
lemma closedLoopDist_succ {S : Type*} [Fintype S] [DecidableEq S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : Policy N M S) (μ₀ : PMF ((Fin N → ℕ) × S)) (t : ℕ) :
    closedLoopDist ch π μ₀ (t + 1) =
      (closedLoopDist ch π μ₀ t).bind (closedLoopStepPMF ch π) := by rfl

/-- Chapman-Kolmogorov decomposition of `closedLoopDist` at time `t + k`. -/
theorem closedLoopDist_add {S : Type*} [Fintype S] [DecidableEq S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : Policy N M S) (μ₀ : PMF ((Fin N → ℕ) × S)) (t k : ℕ) :
    closedLoopDist ch π μ₀ (t + k) =
      (closedLoopDist ch π μ₀ t).bind fun st ↦ closedLoopDist ch π (PMF.pure st) k := by
  simpa only [closedLoopDist_def] using iteratedPMF_add (closedLoopStepPMF ch π) μ₀ t k

/-- Forward one-step decomposition of `closedLoopDist` from a deterministic state. -/
theorem closedLoopDist_succ_pure {S : Type*} [Fintype S] [DecidableEq S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : Policy N M S) (st : (Fin N → ℕ) × S) (k : ℕ) :
    closedLoopDist ch π (PMF.pure st) (k + 1) =
      (closedLoopStepPMF ch π st).bind fun st₁ ↦ closedLoopDist ch π (PMF.pure st₁) k := by
  simpa only [closedLoopDist_def] using iteratedPMF_succ_pure (closedLoopStepPMF ch π) st k

/-- Time-`t` marginal of `closedLoopLaw` equals `(closedLoopDist ch π μ₀ t).toMeasure`. -/
theorem closedLoopLaw_map_eval {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N M : ℕ} (ch : MarkovFadingChannel S M) (π : Policy N M S)
    (μ₀ : PMF ((Fin N → ℕ) × S)) (t : ℕ) :
    (closedLoopLaw ch π μ₀).map (fun ω ↦ ω t) = (closedLoopDist ch π μ₀ t).toMeasure := by
  rw [closedLoopDist_def]
  exact markovChainLaw_map_eval_ofPMF (closedLoopStepPMF ch π) μ₀ t

/-- Integral form of `stepTraceMSE` against `closedLoopDist`. -/
theorem stepTraceMSE_eq_lintegral_dist {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ} {l r : Type*} [Fintype l]
    (ch : MarkovFadingChannel S M) (π : Policy N M S) (μ₀ : PMF ((Fin N → ℕ) × S))
    (p : DiscreteLTI l r) (n : Fin N) (t : ℕ) :
    stepTraceMSE ch π μ₀ p n t =
      ∫⁻ st, ENNReal.ofReal (traceErr p (st.1 n)) ∂(closedLoopDist ch π μ₀ t).toMeasure := by
  rw [stepTraceMSE_def, closedLoopDist_def]
  exact lintegral_markovChainLaw_eval_ofPMF (closedLoopStepPMF ch π) μ₀
    (fun st ↦ ENNReal.ofReal (traceErr p (st.1 n))) t

/-- Single-coordinate marginal of `jointOutcomePMF` equals `sensorOutcomePMF`. -/
theorem jointOutcomePMF_marginal_bool {S : Type*} [Fintype S] [DecidableEq S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (s_cur : S) (a : AdmissibleAction N M)
    (n : Fin N) (b : Bool) :
    ∑ γ : Fin N → Bool, (if γ n = b then jointOutcomePMF ch s_cur a γ else 0) =
      sensorOutcomePMF ch s_cur (a.assign n) b := by
  let w : Fin N → Bool → ℝ≥0∞ := fun k c ↦
    if k = n then (if c = b then sensorOutcomePMF ch s_cur (a.assign k) c else 0)
    else sensorOutcomePMF ch s_cur (a.assign k) c
  have hprod_sum : (∏ k : Fin N, ∑ c : Bool, w k c) =
      ∑ γ : Fin N → Bool, ∏ k : Fin N, w k (γ k) := Fintype.prod_sum w
  have hlhs : ∏ k : Fin N, ∑ c : Bool, w k c = sensorOutcomePMF ch s_cur (a.assign n) b := by
    rw [Finset.prod_eq_single n]
    · simp [w]
    · intro k _ hkn
      have hsum : ∑ c : Bool, sensorOutcomePMF ch s_cur (a.assign k) c = 1 := by
        simpa [tsum_fintype] using (sensorOutcomePMF ch s_cur (a.assign k)).tsum_coe
      simpa [w, hkn] using hsum
    · simp
  have hrhs : (∑ γ : Fin N → Bool, ∏ k : Fin N, w k (γ k)) =
      ∑ γ : Fin N → Bool, (if γ n = b then jointOutcomePMF ch s_cur a γ else 0) := by
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    by_cases hγ : γ n = b
    · simp only [hγ, ↓reduceIte, jointOutcomePMF_apply]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      by_cases hk : k = n
      · subst hk; simp [w, hγ]
      · simp [w, hk]
    · simp only [hγ, ↓reduceIte]
      refine Finset.prod_eq_zero (Finset.mem_univ n) ?_
      simp [w, hγ]
  rw [← hrhs, ← hprod_sum, hlhs]

/-- One-step expectation of a single-sensor observable `g (φ' n) s'` under `closedLoopStepPMF`. -/
theorem lintegral_closedLoopStepPMF_sensor {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : Policy N M S) (st : (Fin N → ℕ) × S)
    (n : Fin N) (g : ℕ → S → ℝ≥0∞) :
    ∫⁻ st', g (st'.1 n) st'.2 ∂(closedLoopStepPMF ch π st).toMeasure =
      ∑ s_cur : S, ch.channelPMF st.2 s_cur *
        (sensorOutcomePMF ch s_cur ((π st.1 st.2).assign n) true * g 1 s_cur +
         sensorOutcomePMF ch s_cur ((π st.1 st.2).assign n) false * g (st.1 n + 1) s_cur) := by
  rw [closedLoopStepPMF_def, lintegral_toMeasure_bind, tsum_fintype]
  refine Finset.sum_congr rfl fun s_cur _ ↦ ?_
  congr 1
  let stepFun : (Fin N → Bool) → (Fin N → ℕ) × S :=
    fun γ ↦ (fun k ↦ if γ k then 1 else st.1 k + 1, s_cur)
  rw [← PMF.toMeasure_map stepFun _ (measurable_of_countable stepFun),
    lintegral_map (measurable_of_countable (fun x : (Fin N → ℕ) × S ↦ g (x.1 n) x.2))
      (measurable_of_countable stepFun),
    lintegral_toMeasure_eq_sum]
  have hsum_γ : (∑ γ : Fin N → Bool, jointOutcomePMF ch s_cur (π st.1 st.2) γ *
        g ((stepFun γ).1 n) (stepFun γ).2) =
      ∑ γ : Fin N → Bool, jointOutcomePMF ch s_cur (π st.1 st.2) γ *
        ((if γ n = true then g 1 s_cur else 0) +
         (if γ n = false then g (st.1 n + 1) s_cur else 0)) := by
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    cases hγ : γ n <;> simp [stepFun, hγ]
  rw [hsum_γ]
  have hsplit : (∑ γ : Fin N → Bool, jointOutcomePMF ch s_cur (π st.1 st.2) γ *
        ((if γ n = true then g 1 s_cur else 0) +
         (if γ n = false then g (st.1 n + 1) s_cur else 0))) =
      (∑ γ : Fin N → Bool,
        (if γ n = true then jointOutcomePMF ch s_cur (π st.1 st.2) γ else 0)) * g 1 s_cur +
      (∑ γ : Fin N → Bool,
        (if γ n = false then jointOutcomePMF ch s_cur (π st.1 st.2) γ else 0)) *
        g (st.1 n + 1) s_cur := by
    have hdistrib : ∀ γ : Fin N → Bool,
        jointOutcomePMF ch s_cur (π st.1 st.2) γ *
          ((if γ n = true then g 1 s_cur else 0) +
           (if γ n = false then g (st.1 n + 1) s_cur else 0)) =
        (if γ n = true then jointOutcomePMF ch s_cur (π st.1 st.2) γ else 0) * g 1 s_cur +
        (if γ n = false then jointOutcomePMF ch s_cur (π st.1 st.2) γ else 0) *
          g (st.1 n + 1) s_cur := by
      intro γ
      cases hγ : γ n <;> simp
    simp_rw [hdistrib, Finset.sum_add_distrib, Finset.sum_mul]
  rw [hsplit, jointOutcomePMF_marginal_bool, jointOutcomePMF_marginal_bool]

end ClosedLoopMarginals

section AvgMSEBounds

/-- If `stepTraceMSE` is uniformly bounded by a finite real `B` from `t₀` onward and finite at
every prior time step, then `avgMSE` is at most `ENNReal.ofReal B` and strictly below `⊤`. -/
theorem avgMSE_le_of_stepTraceMSE_le {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N M : ℕ} {l r : Type*} [Fintype l]
    (ch : MarkovFadingChannel S M) (π : Policy N M S) (μ₀ : PMF ((Fin N → ℕ) × S))
    (p : DiscreteLTI l r) (n : Fin N) (B : ℝ) (t₀ : ℕ)
    (hfin : ∀ t < t₀, stepTraceMSE ch π μ₀ p n t < ⊤)
    (hle : ∀ t, t₀ ≤ t → stepTraceMSE ch π μ₀ p n t ≤ ENNReal.ofReal B) :
    avgMSE ch π μ₀ p n ≤ ENNReal.ofReal B := by
  rw [avgMSE_def]
  let S₀ : ℝ≥0∞ := ∑ t ∈ Finset.range t₀, stepTraceMSE ch π μ₀ p n t
  have hS₀_ne_top : S₀ ≠ ⊤ := by
    dsimp only [S₀]
    exact ne_of_lt (ENNReal.sum_lt_top.mpr fun t ht ↦ hfin t (Finset.mem_range.mp ht))
  have hbound : ∀ T : ℕ, 1 ≤ T →
      (∑ t ∈ Finset.range T, stepTraceMSE ch π μ₀ p n t) / (T : ℝ≥0∞) ≤
        S₀ / (T : ℝ≥0∞) + ENNReal.ofReal B := by
    intro T hT
    have hsplit : ∑ t ∈ Finset.range T, stepTraceMSE ch π μ₀ p n t ≤
        S₀ + (T : ℝ≥0∞) * ENNReal.ofReal B := by
      calc ∑ t ∈ Finset.range T, stepTraceMSE ch π μ₀ p n t
          = ∑ t ∈ (Finset.range T).filter (· < t₀), stepTraceMSE ch π μ₀ p n t +
            ∑ t ∈ (Finset.range T).filter (t₀ ≤ ·), stepTraceMSE ch π μ₀ p n t := by
              simpa [not_lt] using (Finset.sum_filter_add_sum_filter_not (Finset.range T)
                (· < t₀) (stepTraceMSE ch π μ₀ p n)).symm
        _ ≤ S₀ + ∑ _t ∈ (Finset.range T).filter (t₀ ≤ ·), ENNReal.ofReal B := by
            refine add_le_add ?_ (Finset.sum_le_sum fun t ht ↦ hle t (Finset.mem_filter.mp ht).2)
            exact Finset.sum_le_sum_of_subset fun t ht ↦
              Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
        _ ≤ S₀ + ∑ _t ∈ Finset.range T, ENNReal.ofReal B := by
            gcongr
            exact Finset.filter_subset _ _
        _ = S₀ + (T : ℝ≥0∞) * ENNReal.ofReal B := by simp
    have hT0 : (T : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hTtop : (T : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top T
    calc (∑ t ∈ Finset.range T, stepTraceMSE ch π μ₀ p n t) / (T : ℝ≥0∞)
        ≤ (S₀ + (T : ℝ≥0∞) * ENNReal.ofReal B) / (T : ℝ≥0∞) := ENNReal.div_le_div_right hsplit _
      _ = S₀ / (T : ℝ≥0∞) + ((T : ℝ≥0∞) * ENNReal.ofReal B) / (T : ℝ≥0∞) := ENNReal.add_div
      _ = S₀ / (T : ℝ≥0∞) + ENNReal.ofReal B := by
          rw [mul_comm, ENNReal.mul_div_cancel_right hT0 hTtop]
  have hlim_rhs : Filter.Tendsto (fun T : ℕ ↦ S₀ / (T : ℝ≥0∞) + ENNReal.ofReal B)
      Filter.atTop (nhds (0 + ENNReal.ofReal B)) := by
    refine Filter.Tendsto.add ?_ tendsto_const_nhds
    have hdiv : Filter.Tendsto (fun T : ℕ ↦ S₀ * (T : ℝ≥0∞)⁻¹) Filter.atTop (nhds (S₀ * 0)) :=
      ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hS₀_ne_top)
    simpa [div_eq_mul_inv] using hdiv
  calc Filter.limsup
        (fun T : ℕ ↦ (∑ t ∈ Finset.range T, stepTraceMSE ch π μ₀ p n t) / (T : ℝ≥0∞))
        Filter.atTop
      ≤ Filter.limsup (fun T : ℕ ↦ S₀ / (T : ℝ≥0∞) + ENNReal.ofReal B) Filter.atTop :=
        Filter.limsup_le_limsup (Filter.eventually_atTop.mpr ⟨1, hbound⟩)
    _ = ENNReal.ofReal B := by simpa using hlim_rhs.limsup_eq

/-- If `stepTraceMSE` grows beyond every real threshold eventually, then `avgMSE` equals `⊤`. -/
theorem avgMSE_eq_top_of_tendsto_atTop {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N M : ℕ} {l r : Type*} [Fintype l]
    (ch : MarkovFadingChannel S M) (π : Policy N M S) (μ₀ : PMF ((Fin N → ℕ) × S))
    (p : DiscreteLTI l r) (n : Fin N)
    (hdiv : ∀ C : ℝ, ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → ENNReal.ofReal C ≤ stepTraceMSE ch π μ₀ p n t) :
    avgMSE ch π μ₀ p n = ⊤ := by
  rw [avgMSE_def, eq_top_iff]
  refine le_of_forall_lt fun a ha ↦ ?_
  obtain ⟨r, hr_lt⟩ := exists_gt (a.toReal)
  have har : a < ENNReal.ofReal (max r 0 + 1) := by
    have ha_ne_top : a ≠ ⊤ := ne_top_of_lt ha
    calc a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal ha_ne_top).symm
      _ < ENNReal.ofReal (max r 0 + 1) := by
          refine ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr ?_
          linarith [le_max_left r 0]
  let K : ℝ := 2 * (max r 0 + 1)
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  obtain ⟨t₀, ht₀⟩ := hdiv K
  have hev : ∀ᶠ T in Filter.atTop, ENNReal.ofReal (max r 0 + 1) ≤
      (∑ t ∈ Finset.range T, stepTraceMSE ch π μ₀ p n t) / (T : ℝ≥0∞) := by
    rw [Filter.eventually_atTop]
    refine ⟨2 * t₀ + 2, fun T hT ↦ ?_⟩
    have hT0 : (T : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hTtop : (T : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top T
    have hIco_sub : Finset.Ico t₀ T ⊆ Finset.range T := fun x hx ↦
      Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2
    have hsum_ge : ((T - t₀ : ℕ) : ℝ≥0∞) * ENNReal.ofReal K ≤
        ∑ t ∈ Finset.range T, stepTraceMSE ch π μ₀ p n t := by
      calc ((T - t₀ : ℕ) : ℝ≥0∞) * ENNReal.ofReal K
          = ∑ _t ∈ Finset.Ico t₀ T, ENNReal.ofReal K := by simp [Nat.card_Ico]
        _ ≤ ∑ t ∈ Finset.Ico t₀ T, stepTraceMSE ch π μ₀ p n t :=
            Finset.sum_le_sum fun t ht ↦ ht₀ t (Finset.mem_Ico.mp ht).1
        _ ≤ ∑ t ∈ Finset.range T, stepTraceMSE ch π μ₀ p n t :=
            Finset.sum_le_sum_of_subset hIco_sub
    have hhalf : (T : ℝ≥0∞) * ENNReal.ofReal (max r 0 + 1) ≤
        ((T - t₀ : ℕ) : ℝ≥0∞) * ENNReal.ofReal K := by
      have hreal : (T : ℝ) * (max r 0 + 1) ≤ ((T - t₀ : ℕ) : ℝ) * K := by
        have ht_ge : (t₀ : ℝ) ≤ (T : ℝ) / 2 := by
          have : (2 * t₀ : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 2 * t₀ ≤ T)
          linarith
        have hsub : ((T - t₀ : ℕ) : ℝ) = (T : ℝ) - (t₀ : ℝ) := by
          rw [Nat.cast_sub (by omega)]
        rw [hsub]
        dsimp only [K]
        nlinarith [le_max_right r 0]
      calc (T : ℝ≥0∞) * ENNReal.ofReal (max r 0 + 1)
          = ENNReal.ofReal ((T : ℝ) * (max r 0 + 1)) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg T), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (((T - t₀ : ℕ) : ℝ) * K) := ENNReal.ofReal_le_ofReal hreal
        _ = ((T - t₀ : ℕ) : ℝ≥0∞) * ENNReal.ofReal K := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    calc ENNReal.ofReal (max r 0 + 1)
        = ((T : ℝ≥0∞) * ENNReal.ofReal (max r 0 + 1)) / (T : ℝ≥0∞) := by
          rw [mul_comm, ENNReal.mul_div_cancel_right hT0 hTtop]
      _ ≤ (∑ t ∈ Finset.range T, stepTraceMSE ch π μ₀ p n t) / (T : ℝ≥0∞) :=
          ENNReal.div_le_div_right (hhalf.trans hsum_ge) _
  exact har.trans_le (Filter.le_limsup_of_frequently_le hev.frequently)

end AvgMSEBounds

attribute [nolint defsWithUnderscore] iteratedPMF closedLoopDist

end Papers.arxiv_2104_04181
