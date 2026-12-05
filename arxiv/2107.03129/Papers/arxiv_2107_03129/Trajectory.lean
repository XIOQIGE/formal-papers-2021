module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefania Bellavia, Natasa Krejic, Benedetta
   Morini, Simone Rebegoldi, "A stochastic first-order trust-region method with inexact
   restoration for finite-sum minimization", arXiv:2107.03129 (v3),
   https://arxiv.org/abs/2107.03129. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_03129.Defs

import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# SIRTR Execution Semantics and Constructive Trajectory Realization

Execution predicate `IsSIRTRTrajectory` for `Algorithm 3.1` of `arXiv:2107.03129v3`, basic
trajectory invariants (sample nonemptiness, cardinality bounds, Step-2 infeasibility slack,
and trust-region radius bounds), and constructive trajectory realization `mkSIRTRTrajectory`.

## Main declarations

* `Papers.arxiv_2107_03129.IsSIRTRTrajectory`: exact Step 0–5 execution semantics of
  `Algorithm 3.1` (``).
* `Papers.arxiv_2107_03129.IsSIRTRTrajectory.step2_slack`,
  `Papers.arxiv_2107_03129.IsSIRTRTrajectory.sample_card_le_nTilde`,
  `Papers.arxiv_2107_03129.IsSIRTRTrajectory.radius_pos_and_le_ΔMax`,
  `Papers.arxiv_2107_03129.IsSIRTRTrajectory.radius_le_mul_pow`,
  `Papers.arxiv_2107_03129.IsSIRTRTrajectory.radius_div_pow_le`:
  structural trajectory invariants for sample sizes, infeasibility slack, and trust-region radii.
* `Papers.arxiv_2107_03129.mkSIRTRTrajectory`,
  `Papers.arxiv_2107_03129.isSIRTRTrajectory_mkSIRTRTrajectory`: constructive realization of
  `Algorithm 3.1` from Step 1–3 selection policies.

## Source correspondence

From `SIRTR_arxiv_v3.tex` (`arXiv:2107.03129v3`):
* `Algorithm 3.1` (``, `L434–489`), Step 1–2 discussion (`L361–368`),
  and Step 3 gradient estimator `(3.6)` (``, `L375–378`).

## Formalization notes

None.
-/

namespace Papers.arxiv_2107_03129

public section

section Trajectory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Exact execution relation for a trajectory `tr` under Algorithm 3.1 (``). -/
@[expose] def IsSIRTRTrajectory {N : ℕ} (alg : SIRTRAlgorithm E N)
    (tr : SIRTRTrajectory E N) : Prop :=
  tr.x 0 = alg.x₀ ∧
  tr.sample 0 = alg.sample₀ ∧
  tr.theta 0 = alg.θ₀ ∧
  tr.radius 0 = alg.Δ₀ ∧
  (∀ k : ℕ,
    (if k = 0 then True else tr.succ (k - 1) = true) →
      (tr.sample k).card ≤ tr.nTilde k ∧
      tr.nTilde k ≤ N ∧
      alg.h (tr.nTilde k) ≤ alg.r * alg.h (tr.sample k).card) ∧
  (∀ k : ℕ, tr.succ k = false → tr.nTilde (k + 1) = tr.nTilde k) ∧
  (∀ k : ℕ,
    (tr.trialSample k).Nonempty ∧
    ((tr.sample k).card = N → (tr.trialSample k).card = N) ∧
    ((tr.sample k).card < N →
      alg.h (tr.trialSample k).card - alg.h (tr.nTilde k) ≤ alg.μ * (tr.radius k) ^ 2)) ∧
  (∀ k : ℕ,
    (tr.gradSample k).Nonempty ∧
    tr.grad k = gradient (subsampleObj alg.φ (tr.gradSample k)) (tr.x k)) ∧
  (∀ k : ℕ,
    tr.theta (k + 1) =
      nextTheta alg.η (tr.theta k)
        (subsampleObj alg.φ (tr.sample k) (tr.x k))
        (linearModel (subsampleObj alg.φ (tr.trialSample k) (tr.x k))
          (tr.grad k) (trStep (tr.radius k) (tr.grad k)))
        (alg.h (tr.sample k).card) (alg.h (tr.nTilde k))) ∧
  (∀ k : ℕ,
    (tr.succ k = true ↔
      alg.η * predRed alg.φ alg.h (tr.x k) (tr.sample k) (tr.trialSample k) (tr.nTilde k)
        (tr.grad k) (tr.radius k) (tr.theta (k + 1)) ≤
        aredRed alg.φ alg.h (tr.x k) (tr.x k + trStep (tr.radius k) (tr.grad k))
          (tr.sample k) (tr.trialSample k) (tr.theta (k + 1)) ∧
      alg.η₂ * tr.radius k ≤ ‖tr.grad k‖) ∧
    (tr.succ k = true →
      tr.x (k + 1) = tr.x k + trStep (tr.radius k) (tr.grad k) ∧
      tr.sample (k + 1) = tr.trialSample k ∧
      tr.radius (k + 1) = nextRadiusSucc alg.ΔMax alg.γ (tr.radius k)) ∧
    (tr.succ k = false →
      tr.x (k + 1) = tr.x k ∧
      tr.sample (k + 1) = tr.sample k ∧
      tr.radius (k + 1) = tr.radius k / alg.γ))

lemma isSIRTRTrajectory_def {N : ℕ} (alg : SIRTRAlgorithm E N) (tr : SIRTRTrajectory E N) :
    IsSIRTRTrajectory alg tr =
      (tr.x 0 = alg.x₀ ∧
      tr.sample 0 = alg.sample₀ ∧
      tr.theta 0 = alg.θ₀ ∧
      tr.radius 0 = alg.Δ₀ ∧
      (∀ k : ℕ,
        (if k = 0 then True else tr.succ (k - 1) = true) →
          (tr.sample k).card ≤ tr.nTilde k ∧
          tr.nTilde k ≤ N ∧
          alg.h (tr.nTilde k) ≤ alg.r * alg.h (tr.sample k).card) ∧
      (∀ k : ℕ, tr.succ k = false → tr.nTilde (k + 1) = tr.nTilde k) ∧
      (∀ k : ℕ,
        (tr.trialSample k).Nonempty ∧
        ((tr.sample k).card = N → (tr.trialSample k).card = N) ∧
        ((tr.sample k).card < N →
          alg.h (tr.trialSample k).card - alg.h (tr.nTilde k) ≤ alg.μ * (tr.radius k) ^ 2)) ∧
      (∀ k : ℕ,
        (tr.gradSample k).Nonempty ∧
        tr.grad k = gradient (subsampleObj alg.φ (tr.gradSample k)) (tr.x k)) ∧
      (∀ k : ℕ,
        tr.theta (k + 1) =
          nextTheta alg.η (tr.theta k)
            (subsampleObj alg.φ (tr.sample k) (tr.x k))
            (linearModel (subsampleObj alg.φ (tr.trialSample k) (tr.x k))
              (tr.grad k) (trStep (tr.radius k) (tr.grad k)))
            (alg.h (tr.sample k).card) (alg.h (tr.nTilde k))) ∧
      (∀ k : ℕ,
        (tr.succ k = true ↔
          alg.η * predRed alg.φ alg.h (tr.x k) (tr.sample k) (tr.trialSample k) (tr.nTilde k)
            (tr.grad k) (tr.radius k) (tr.theta (k + 1)) ≤
            aredRed alg.φ alg.h (tr.x k) (tr.x k + trStep (tr.radius k) (tr.grad k))
              (tr.sample k) (tr.trialSample k) (tr.theta (k + 1)) ∧
          alg.η₂ * tr.radius k ≤ ‖tr.grad k‖) ∧
        (tr.succ k = true →
          tr.x (k + 1) = tr.x k + trStep (tr.radius k) (tr.grad k) ∧
          tr.sample (k + 1) = tr.trialSample k ∧
          tr.radius (k + 1) = nextRadiusSucc alg.ΔMax alg.γ (tr.radius k)) ∧
        (tr.succ k = false →
          tr.x (k + 1) = tr.x k ∧
          tr.sample (k + 1) = tr.sample k ∧
          tr.radius (k + 1) = tr.radius k / alg.γ))) := rfl

namespace IsSIRTRTrajectory

variable {N : ℕ} {alg : SIRTRAlgorithm E N} {tr : SIRTRTrajectory E N}

lemma x_zero (htr : IsSIRTRTrajectory alg tr) : tr.x 0 = alg.x₀ := htr.1
lemma sample_zero (htr : IsSIRTRTrajectory alg tr) : tr.sample 0 = alg.sample₀ := htr.2.1
lemma theta_zero (htr : IsSIRTRTrajectory alg tr) : tr.theta 0 = alg.θ₀ := htr.2.2.1
lemma radius_zero (htr : IsSIRTRTrajectory alg tr) : tr.radius 0 = alg.Δ₀ := htr.2.2.2.1

lemma step1_succ (htr : IsSIRTRTrajectory alg tr) {k : ℕ}
    (hk : if k = 0 then True else tr.succ (k - 1) = true) :
    (tr.sample k).card ≤ tr.nTilde k ∧ tr.nTilde k ≤ N ∧
      alg.h (tr.nTilde k) ≤ alg.r * alg.h (tr.sample k).card :=
  htr.2.2.2.2.1 k hk

lemma step1_unsucc (htr : IsSIRTRTrajectory alg tr) {k : ℕ} (hk : tr.succ k = false) :
    tr.nTilde (k + 1) = tr.nTilde k :=
  htr.2.2.2.2.2.1 k hk

lemma trialSample_nonempty (htr : IsSIRTRTrajectory alg tr) (k : ℕ) :
    (tr.trialSample k).Nonempty := (htr.2.2.2.2.2.2.1 k).1

lemma trialSample_card_eq_of_sample_card_eq (htr : IsSIRTRTrajectory alg tr) {k : ℕ}
    (hN : (tr.sample k).card = N) : (tr.trialSample k).card = N :=
  (htr.2.2.2.2.2.2.1 k).2.1 hN

lemma step2_slack_of_lt (htr : IsSIRTRTrajectory alg tr) {k : ℕ}
    (hlt : (tr.sample k).card < N) :
    alg.h (tr.trialSample k).card - alg.h (tr.nTilde k) ≤ alg.μ * (tr.radius k) ^ 2 :=
  (htr.2.2.2.2.2.2.1 k).2.2 hlt

lemma gradSample_nonempty (htr : IsSIRTRTrajectory alg tr) (k : ℕ) :
    (tr.gradSample k).Nonempty := (htr.2.2.2.2.2.2.2.1 k).1

lemma grad_eq (htr : IsSIRTRTrajectory alg tr) (k : ℕ) :
    tr.grad k = gradient (subsampleObj alg.φ (tr.gradSample k)) (tr.x k) :=
  (htr.2.2.2.2.2.2.2.1 k).2

lemma theta_succ (htr : IsSIRTRTrajectory alg tr) (k : ℕ) :
    tr.theta (k + 1) =
      nextTheta alg.η (tr.theta k)
        (subsampleObj alg.φ (tr.sample k) (tr.x k))
        (linearModel (subsampleObj alg.φ (tr.trialSample k) (tr.x k))
          (tr.grad k) (trStep (tr.radius k) (tr.grad k)))
        (alg.h (tr.sample k).card) (alg.h (tr.nTilde k)) :=
  htr.2.2.2.2.2.2.2.2.1 k

lemma succ_iff (htr : IsSIRTRTrajectory alg tr) (k : ℕ) :
    tr.succ k = true ↔
      alg.η * predRed alg.φ alg.h (tr.x k) (tr.sample k) (tr.trialSample k) (tr.nTilde k)
        (tr.grad k) (tr.radius k) (tr.theta (k + 1)) ≤
        aredRed alg.φ alg.h (tr.x k) (tr.x k + trStep (tr.radius k) (tr.grad k))
          (tr.sample k) (tr.trialSample k) (tr.theta (k + 1)) ∧
      alg.η₂ * tr.radius k ≤ ‖tr.grad k‖ :=
  (htr.2.2.2.2.2.2.2.2.2 k).1

lemma step5_succ (htr : IsSIRTRTrajectory alg tr) {k : ℕ} (hs : tr.succ k = true) :
    tr.x (k + 1) = tr.x k + trStep (tr.radius k) (tr.grad k) ∧
      tr.sample (k + 1) = tr.trialSample k ∧
      tr.radius (k + 1) = nextRadiusSucc alg.ΔMax alg.γ (tr.radius k) :=
  (htr.2.2.2.2.2.2.2.2.2 k).2.1 hs

lemma step5_unsucc (htr : IsSIRTRTrajectory alg tr) {k : ℕ} (hu : tr.succ k = false) :
    tr.x (k + 1) = tr.x k ∧
      tr.sample (k + 1) = tr.sample k ∧
      tr.radius (k + 1) = tr.radius k / alg.γ :=
  (htr.2.2.2.2.2.2.2.2.2 k).2.2 hu

lemma sample_nonempty (htr : IsSIRTRTrajectory alg tr) (hw : alg.WellPosed) :
    ∀ k : ℕ, (tr.sample k).Nonempty := by
  intro k
  induction k with
  | zero => simpa [htr.sample_zero] using hw.sample₀_nonempty
  | succ k ih =>
    cases hs : tr.succ k
    · rw [(htr.step5_unsucc hs).2.1]; exact ih
    · rw [(htr.step5_succ hs).2.1]; exact htr.trialSample_nonempty k

lemma sample_card_pos (htr : IsSIRTRTrajectory alg tr) (hw : alg.WellPosed) (k : ℕ) :
    0 < (tr.sample k).card :=
  Finset.card_pos.2 (htr.sample_nonempty hw k)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma sample_card_le (tr : SIRTRTrajectory E N) (k : ℕ) : (tr.sample k).card ≤ N := by
  simpa using (Finset.card_le_univ (tr.sample k))

lemma trialSample_card_pos (htr : IsSIRTRTrajectory alg tr) (k : ℕ) :
    0 < (tr.trialSample k).card :=
  Finset.card_pos.2 (htr.trialSample_nonempty k)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma trialSample_card_le (tr : SIRTRTrajectory E N) (k : ℕ) : (tr.trialSample k).card ≤ N := by
  simpa using (Finset.card_le_univ (tr.trialSample k))

lemma gradSample_card_pos (htr : IsSIRTRTrajectory alg tr) (k : ℕ) :
    0 < (tr.gradSample k).card :=
  Finset.card_pos.2 (htr.gradSample_nonempty k)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma gradSample_card_le (tr : SIRTRTrajectory E N) (k : ℕ) : (tr.gradSample k).card ≤ N := by
  simpa using (Finset.card_le_univ (tr.gradSample k))

lemma sample_card_le_nTilde (htr : IsSIRTRTrajectory alg tr) :
    ∀ k : ℕ, (tr.sample k).card ≤ tr.nTilde k ∧ tr.nTilde k ≤ N := by
  intro k
  induction k with
  | zero =>
    have h1 := htr.step1_succ (k := 0) trivial
    exact ⟨h1.1, h1.2.1⟩
  | succ k ih =>
    cases hs : tr.succ k
    · rw [(htr.step5_unsucc hs).2.1, htr.step1_unsucc hs]
      exact ih
    · have h1 := htr.step1_succ (k := k + 1) hs
      exact ⟨h1.1, h1.2.1⟩

lemma step2_slack (htr : IsSIRTRTrajectory alg tr) (hw : alg.WellPosed) (k : ℕ) :
    alg.h (tr.trialSample k).card - alg.h (tr.nTilde k) ≤ alg.μ * (tr.radius k) ^ 2 := by
  rcases lt_or_eq_of_le (sample_card_le tr k) with hlt | hEq
  · exact htr.step2_slack_of_lt hlt
  · have hNt : (tr.trialSample k).card = N := htr.trialSample_card_eq_of_sample_card_eq hEq
    have hnT : tr.nTilde k = N := by
      have hle := htr.sample_card_le_nTilde k
      omega
    rw [hNt, hnT, sub_self]
    exact mul_nonneg hw.μ_pos.le (sq_nonneg _)

lemma radius_pos_and_le_ΔMax (htr : IsSIRTRTrajectory alg tr) (hw : alg.WellPosed) :
    ∀ k : ℕ, 0 < tr.radius k ∧ tr.radius k ≤ alg.ΔMax := by
  intro k
  induction k with
  | zero =>
    rw [htr.radius_zero]
    exact ⟨hw.Δ₀_pos, hw.Δ₀_lt_ΔMax.le⟩
  | succ k ih =>
    rcases ih with ⟨hk0, hkM⟩
    cases hs : tr.succ k
    · rw [(htr.step5_unsucc hs).2.2]
      exact ⟨div_pos hk0 hw.γ_pos, (div_le_self hk0.le hw.one_lt_γ.le).trans hkM⟩
    · rw [(htr.step5_succ hs).2.2, nextRadiusSucc_apply]
      exact ⟨lt_min (mul_pos hw.γ_pos hk0) hw.ΔMax_pos, min_le_right _ _⟩

lemma radius_pos (htr : IsSIRTRTrajectory alg tr) (hw : alg.WellPosed) (k : ℕ) :
    0 < tr.radius k := (htr.radius_pos_and_le_ΔMax hw k).1

lemma radius_le_ΔMax (htr : IsSIRTRTrajectory alg tr) (hw : alg.WellPosed) (k : ℕ) :
    tr.radius k ≤ alg.ΔMax := (htr.radius_pos_and_le_ΔMax hw k).2

lemma radius_le_mul_pow (htr : IsSIRTRTrajectory alg tr) (hw : alg.WellPosed) :
    ∀ k : ℕ, tr.radius k ≤ alg.Δ₀ * alg.γ ^ k := by
  intro k
  induction k with
  | zero =>
    rw [htr.radius_zero, pow_zero, mul_one]
  | succ k ih =>
    have hrad0 : 0 < tr.radius k := htr.radius_pos hw k
    cases hs : tr.succ k
    · rw [(htr.step5_unsucc hs).2.2]
      calc tr.radius k / alg.γ
          ≤ tr.radius k := div_le_self hrad0.le hw.one_lt_γ.le
        _ ≤ alg.Δ₀ * alg.γ ^ k := ih
        _ ≤ alg.Δ₀ * alg.γ ^ k * alg.γ :=
            le_mul_of_one_le_right (mul_nonneg hw.Δ₀_pos.le (pow_nonneg hw.γ_pos.le k))
              hw.one_lt_γ.le
        _ = alg.Δ₀ * alg.γ ^ (k + 1) := by rw [pow_succ, mul_assoc]
    · rw [(htr.step5_succ hs).2.2, nextRadiusSucc_apply]
      calc min (alg.γ * tr.radius k) alg.ΔMax
          ≤ alg.γ * tr.radius k := min_le_left _ _
        _ ≤ alg.γ * (alg.Δ₀ * alg.γ ^ k) := mul_le_mul_of_nonneg_left ih hw.γ_pos.le
        _ = alg.Δ₀ * alg.γ ^ (k + 1) := by rw [pow_succ]; ring

lemma radius_div_pow_le (htr : IsSIRTRTrajectory alg tr) (hw : alg.WellPosed) :
    ∀ k : ℕ, alg.Δ₀ / alg.γ ^ k ≤ tr.radius k := by
  intro k
  induction k with
  | zero =>
    rw [htr.radius_zero, pow_zero, div_one]
  | succ k ih =>
    have hrad0 : 0 < tr.radius k := htr.radius_pos hw k
    have hradM : tr.radius k ≤ alg.ΔMax := htr.radius_le_ΔMax hw k
    have hstep : tr.radius k / alg.γ ≤ tr.radius (k + 1) := by
      cases hs : tr.succ k
      · rw [(htr.step5_unsucc hs).2.2]
      · rw [(htr.step5_succ hs).2.2, nextRadiusSucc_apply]
        refine le_min ?_ ((div_le_self hrad0.le hw.one_lt_γ.le).trans hradM)
        calc tr.radius k / alg.γ
            ≤ tr.radius k := div_le_self hrad0.le hw.one_lt_γ.le
          _ ≤ alg.γ * tr.radius k := le_mul_of_one_le_left hrad0.le hw.one_lt_γ.le
    calc alg.Δ₀ / alg.γ ^ (k + 1)
        = (alg.Δ₀ / alg.γ ^ k) / alg.γ := by rw [pow_succ, div_div]
      _ ≤ tr.radius k / alg.γ := div_le_div_of_nonneg_right ih hw.γ_pos.le
      _ ≤ tr.radius (k + 1) := hstep

lemma inv_pow_mul_Δ₀_le_radius (htr : IsSIRTRTrajectory alg tr) (hw : alg.WellPosed) (k : ℕ) :
    (alg.γ⁻¹) ^ k * alg.Δ₀ ≤ tr.radius k := by
  rw [inv_pow, mul_comm, ← div_eq_mul_inv]
  exact htr.radius_div_pow_le hw k

end IsSIRTRTrajectory

private noncomputable def sirtrTrialSample {N : ℕ}
    (chooseTrial : ℕ → E → ℕ → ℝ → Finset (Fin N))
    (k : ℕ) (s : E × Finset (Fin N) × ℕ × ℝ × ℝ) : Finset (Fin N) :=
  if s.2.1.card = N then Finset.univ else chooseTrial k s.1 s.2.2.1 s.2.2.2.2

private noncomputable def sirtrStepCond {N : ℕ} (alg : SIRTRAlgorithm E N)
    (chooseTrial : ℕ → E → ℕ → ℝ → Finset (Fin N))
    (chooseGradSample : ℕ → E → Finset (Fin N) → ℝ → Finset (Fin N))
    (k : ℕ) (s : E × Finset (Fin N) × ℕ × ℝ × ℝ) : Prop :=
  let Δk := s.2.2.2.2
  let It := sirtrTrialSample chooseTrial k s
  let Ig := chooseGradSample k s.1 It Δk
  let gk := gradient (subsampleObj alg.φ Ig) s.1
  let θ1 := nextTheta alg.η s.2.2.2.1 (subsampleObj alg.φ s.2.1 s.1)
    (linearModel (subsampleObj alg.φ It s.1) gk (trStep Δk gk))
    (alg.h s.2.1.card) (alg.h s.2.2.1)
  alg.η * predRed alg.φ alg.h s.1 s.2.1 It s.2.2.1 gk Δk θ1 ≤
    aredRed alg.φ alg.h s.1 (s.1 + trStep Δk gk) s.2.1 It θ1 ∧
    alg.η₂ * Δk ≤ ‖gk‖

private noncomputable def sirtrStepState {N : ℕ} (alg : SIRTRAlgorithm E N)
    (chooseNtilde : ℕ → E → Finset (Fin N) → ℕ)
    (chooseTrial : ℕ → E → ℕ → ℝ → Finset (Fin N))
    (chooseGradSample : ℕ → E → Finset (Fin N) → ℝ → Finset (Fin N))
    (k : ℕ) (st : E × Finset (Fin N) × ℕ × ℝ × ℝ) :
    E × Finset (Fin N) × ℕ × ℝ × ℝ := by
  classical
  exact
    let Δk := st.2.2.2.2
    let It := sirtrTrialSample chooseTrial k st
    let Ig := chooseGradSample k st.1 It Δk
    let gk := gradient (subsampleObj alg.φ Ig) st.1
    let pk := trStep Δk gk
    let θk1 := nextTheta alg.η st.2.2.2.1 (subsampleObj alg.φ st.2.1 st.1)
      (linearModel (subsampleObj alg.φ It st.1) gk pk) (alg.h st.2.1.card) (alg.h st.2.2.1)
    if sirtrStepCond alg chooseTrial chooseGradSample k st then
      let x1 := st.1 + pk
      let nT1 := chooseNtilde (k + 1) x1 It
      let Δ1 := nextRadiusSucc alg.ΔMax alg.γ Δk
      (x1, It, nT1, θk1, Δ1)
    else
      (st.1, st.2.1, st.2.2.1, θk1, Δk / alg.γ)

private noncomputable def sirtrStateSeq {N : ℕ} (alg : SIRTRAlgorithm E N)
    (chooseNtilde : ℕ → E → Finset (Fin N) → ℕ)
    (chooseTrial : ℕ → E → ℕ → ℝ → Finset (Fin N))
    (chooseGradSample : ℕ → E → Finset (Fin N) → ℝ → Finset (Fin N)) :
    ℕ → E × Finset (Fin N) × ℕ × ℝ × ℝ
  | 0 => (alg.x₀, alg.sample₀, chooseNtilde 0 alg.x₀ alg.sample₀, alg.θ₀, alg.Δ₀)
  | k + 1 => sirtrStepState alg chooseNtilde chooseTrial chooseGradSample k
      (sirtrStateSeq alg chooseNtilde chooseTrial chooseGradSample k)

/-- Noncomputable constructive realization of the `v3` SIRTR algorithm from Step 1–3
selection policies `chooseNtilde`, `chooseTrial`, and `chooseGradSample`. -/
noncomputable def mkSIRTRTrajectory {N : ℕ} (alg : SIRTRAlgorithm E N)
    (chooseNtilde : ℕ → E → Finset (Fin N) → ℕ)
    (chooseTrial : ℕ → E → ℕ → ℝ → Finset (Fin N))
    (chooseGradSample : ℕ → E → Finset (Fin N) → ℝ → Finset (Fin N)) :
    SIRTRTrajectory E N := by
  classical
  let st := sirtrStateSeq alg chooseNtilde chooseTrial chooseGradSample
  let trial := fun k ↦ sirtrTrialSample chooseTrial k (st k)
  let gradS := fun k ↦ chooseGradSample k (st k).1 (trial k) (st k).2.2.2.2
  let gr := fun k ↦ gradient (subsampleObj alg.φ (gradS k)) (st k).1
  exact
    { x := fun k ↦ (st k).1
      sample := fun k ↦ (st k).2.1
      nTilde := fun k ↦ (st k).2.2.1
      trialSample := trial
      gradSample := gradS
      grad := gr
      radius := fun k ↦ (st k).2.2.2.2
      theta := fun k ↦ (st k).2.2.2.1
      succ := fun k ↦ decide (sirtrStepCond alg chooseTrial chooseGradSample k (st k)) }

private lemma sirtrStepState_theta_eq {N : ℕ} (alg : SIRTRAlgorithm E N)
    (chooseNtilde : ℕ → E → Finset (Fin N) → ℕ)
    (chooseTrial : ℕ → E → ℕ → ℝ → Finset (Fin N))
    (chooseGradSample : ℕ → E → Finset (Fin N) → ℝ → Finset (Fin N))
    (k : ℕ) (s : E × Finset (Fin N) × ℕ × ℝ × ℝ) :
    let Δk := s.2.2.2.2
    let It := sirtrTrialSample chooseTrial k s
    let Ig := chooseGradSample k s.1 It Δk
    let gk := gradient (subsampleObj alg.φ Ig) s.1
    (sirtrStepState alg chooseNtilde chooseTrial chooseGradSample k s).2.2.2.1 =
      nextTheta alg.η s.2.2.2.1 (subsampleObj alg.φ s.2.1 s.1)
        (linearModel (subsampleObj alg.φ It s.1) gk (trStep Δk gk))
        (alg.h s.2.1.card) (alg.h s.2.2.1) := by
  classical
  dsimp only [sirtrStepState]
  split_ifs <;> rfl

theorem isSIRTRTrajectory_mkSIRTRTrajectory {N : ℕ} (alg : SIRTRAlgorithm E N)
    (hw : alg.WellPosed)
    (chooseNtilde : ℕ → E → Finset (Fin N) → ℕ)
    (hNtilde : ∀ k x I, I.Nonempty →
      I.card ≤ chooseNtilde k x I ∧ chooseNtilde k x I ≤ N ∧
        alg.h (chooseNtilde k x I) ≤ alg.r * alg.h I.card)
    (chooseTrial : ℕ → E → ℕ → ℝ → Finset (Fin N))
    (hTrial_ne : ∀ k x nT δ, 1 ≤ nT → nT ≤ N → 0 < δ → (chooseTrial k x nT δ).Nonempty)
    (hTrial_slack : ∀ k x nT δ, 1 ≤ nT → nT ≤ N → 0 < δ →
      alg.h (chooseTrial k x nT δ).card - alg.h nT ≤ alg.μ * δ ^ 2)
    (chooseGradSample : ℕ → E → Finset (Fin N) → ℝ → Finset (Fin N))
    (hGrad_ne : ∀ k x It δ, It.Nonempty → 0 < δ → (chooseGradSample k x It δ).Nonempty) :
    IsSIRTRTrajectory alg
      (mkSIRTRTrajectory alg chooseNtilde chooseTrial chooseGradSample) := by
  classical
  set st := sirtrStateSeq alg chooseNtilde chooseTrial chooseGradSample
  set tr := mkSIRTRTrajectory alg chooseNtilde chooseTrial chooseGradSample
  have hinv : ∀ k : ℕ,
      (st k).2.1.Nonempty ∧
      0 < (st k).2.2.2.2 ∧
      (st k).2.2.1 ≤ N ∧
      (st k).2.1.card ≤ (st k).2.2.1 ∧
      alg.h (st k).2.2.1 ≤ alg.r * alg.h (st k).2.1.card := by
    intro k
    induction k with
    | zero =>
      have hnt := hNtilde 0 alg.x₀ alg.sample₀ hw.sample₀_nonempty
      exact ⟨hw.sample₀_nonempty, hw.Δ₀_pos, hnt.2.1, hnt.1, hnt.2.2⟩
    | succ k ih =>
      rcases ih with ⟨hIne, hΔpos, hnTN, hIlenT, hnThr⟩
      set s := st k
      have hnT_pos : 1 ≤ s.2.2.1 := lt_of_lt_of_le (Finset.card_pos.2 hIne) hIlenT
      set It := sirtrTrialSample chooseTrial k s
      have hIt_ne : It.Nonempty := by
        dsimp only [It, sirtrTrialSample]
        split_ifs
        · exact hIne.mono (Finset.subset_univ _)
        · exact hTrial_ne k s.1 s.2.2.1 s.2.2.2.2 hnT_pos hnTN hΔpos
      have hst1 : st (k + 1) =
          sirtrStepState alg chooseNtilde chooseTrial chooseGradSample k s := rfl
      rw [hst1]
      dsimp only [sirtrStepState]
      split_ifs with hsucc
      · have hnt := hNtilde (k + 1)
            (s.1 + trStep s.2.2.2.2
              (gradient (subsampleObj alg.φ (chooseGradSample k s.1 It s.2.2.2.2)) s.1))
            It hIt_ne
        have hΔ1 : 0 < nextRadiusSucc alg.ΔMax alg.γ s.2.2.2.2 := by
          rw [nextRadiusSucc_apply]
          exact lt_min (mul_pos hw.γ_pos hΔpos) hw.ΔMax_pos
        exact ⟨hIt_ne, hΔ1, hnt.2.1, hnt.1, hnt.2.2⟩
      · exact ⟨hIne, div_pos hΔpos hw.γ_pos, hnTN, hIlenT, hnThr⟩
  have hθ1 : ∀ k : ℕ, tr.theta (k + 1) =
      nextTheta alg.η (st k).2.2.2.1 (subsampleObj alg.φ (st k).2.1 (st k).1)
        (linearModel (subsampleObj alg.φ (tr.trialSample k) (st k).1)
          (tr.grad k) (trStep (tr.radius k) (tr.grad k)))
        (alg.h (st k).2.1.card) (alg.h (st k).2.2.1) :=
    fun k ↦ sirtrStepState_theta_eq alg chooseNtilde chooseTrial chooseGradSample k (st k)
  have hcond_iff : ∀ k : ℕ, sirtrStepCond alg chooseTrial chooseGradSample k (st k) ↔
      alg.η * predRed alg.φ alg.h (tr.x k) (tr.sample k) (tr.trialSample k) (tr.nTilde k)
        (tr.grad k) (tr.radius k) (tr.theta (k + 1)) ≤
        aredRed alg.φ alg.h (tr.x k) (tr.x k + trStep (tr.radius k) (tr.grad k))
          (tr.sample k) (tr.trialSample k) (tr.theta (k + 1)) ∧
      alg.η₂ * tr.radius k ≤ ‖tr.grad k‖ := by
    intro k
    have hθ1k := hθ1 k
    dsimp only [tr, mkSIRTRTrajectory] at hθ1k
    dsimp only [sirtrStepCond]
    rw [← hθ1k]
    rfl
  have htr_succ_eq : ∀ k : ℕ, tr.succ k = true ↔
      alg.η * predRed alg.φ alg.h (tr.x k) (tr.sample k) (tr.trialSample k) (tr.nTilde k)
        (tr.grad k) (tr.radius k) (tr.theta (k + 1)) ≤
        aredRed alg.φ alg.h (tr.x k) (tr.x k + trStep (tr.radius k) (tr.grad k))
          (tr.sample k) (tr.trialSample k) (tr.theta (k + 1)) ∧
      alg.η₂ * tr.radius k ≤ ‖tr.grad k‖ := by
    intro k
    change decide (sirtrStepCond alg chooseTrial chooseGradSample k (st k)) = true ↔ _
    rw [decide_eq_true_eq]
    exact hcond_iff k
  have htrial_ne : ∀ k : ℕ, (tr.trialSample k).Nonempty := by
    intro k
    rcases hinv k with ⟨hIne, hΔpos, hnTN, hIlenT, _⟩
    have hnT_pos : 1 ≤ (st k).2.2.1 := lt_of_lt_of_le (Finset.card_pos.2 hIne) hIlenT
    dsimp only [tr, mkSIRTRTrajectory, sirtrTrialSample]
    split_ifs
    · exact hIne.mono (Finset.subset_univ _)
    · exact hTrial_ne k (st k).1 (st k).2.2.1 (st k).2.2.2.2 hnT_pos hnTN hΔpos
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, hθ1, ?_⟩
  · intro k _
    rcases hinv k with ⟨_, _, hnTN, hIlenT, hnThr⟩
    exact ⟨hIlenT, hnTN, hnThr⟩
  · intro k hfalse
    have hns : ¬ sirtrStepCond alg chooseTrial chooseGradSample k (st k) := by
      intro hcond
      have : tr.succ k = true := decide_eq_true hcond
      exact absurd this (by rw [hfalse]; decide)
    change (sirtrStepState alg chooseNtilde chooseTrial chooseGradSample k (st k)).2.2.1 = _
    dsimp only [sirtrStepState]
    rw [ite_eq_right_iff.2 (fun h ↦ absurd h hns)]
    rfl
  · intro k
    rcases hinv k with ⟨hIne, hΔpos, hnTN, hIlenT, _⟩
    have hnT_pos : 1 ≤ (st k).2.2.1 := lt_of_lt_of_le (Finset.card_pos.2 hIne) hIlenT
    refine ⟨htrial_ne k, ?_, ?_⟩
    · intro hN
      dsimp only [tr, mkSIRTRTrajectory, sirtrTrialSample] at hN ⊢
      rw [ite_eq_left_iff.2 (fun h ↦ absurd hN h), Finset.card_univ, Fintype.card_fin]
    · intro hlt
      dsimp only [tr, mkSIRTRTrajectory, sirtrTrialSample] at hlt ⊢
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h (ne_of_lt hlt))]
      exact hTrial_slack k (st k).1 (st k).2.2.1 (st k).2.2.2.2 hnT_pos hnTN hΔpos
  · intro k
    rcases hinv k with ⟨_, hΔpos, _, _, _⟩
    exact ⟨hGrad_ne k (st k).1 (tr.trialSample k) (st k).2.2.2.2 (htrial_ne k) hΔpos, rfl⟩
  · intro k
    refine ⟨htr_succ_eq k, ?_, ?_⟩
    · intro htrue
      have hcond : sirtrStepCond alg chooseTrial chooseGradSample k (st k) := by
        change decide (sirtrStepCond alg chooseTrial chooseGradSample k (st k)) = true at htrue
        exact of_decide_eq_true htrue
      change (sirtrStepState alg chooseNtilde chooseTrial chooseGradSample k (st k)).1 = _ ∧
        (sirtrStepState alg chooseNtilde chooseTrial chooseGradSample k (st k)).2.1 = _ ∧
        (sirtrStepState alg chooseNtilde chooseTrial chooseGradSample k (st k)).2.2.2.2 = _
      dsimp only [sirtrStepState]
      rw [ite_eq_left_iff.2 (fun h ↦ absurd hcond h)]
      exact ⟨rfl, rfl, rfl⟩
    · intro hfalse
      have hns : ¬ sirtrStepCond alg chooseTrial chooseGradSample k (st k) := by
        intro hcond
        have : tr.succ k = true := decide_eq_true hcond
        exact absurd this (by rw [hfalse]; decide)
      change (sirtrStepState alg chooseNtilde chooseTrial chooseGradSample k (st k)).1 = _ ∧
        (sirtrStepState alg chooseNtilde chooseTrial chooseGradSample k (st k)).2.1 = _ ∧
        (sirtrStepState alg chooseNtilde chooseTrial chooseGradSample k (st k)).2.2.2.2 = _
      dsimp only [sirtrStepState]
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h hns)]
      exact ⟨rfl, rfl, rfl⟩

end Trajectory

end

end Papers.arxiv_2107_03129
