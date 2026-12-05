module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Koppel, Amrit Singh Bedi, Bhargav
   Ganguly, Vaneet Aggarwal, "Convergence Rates of Average-Reward Multi-agent Reinforcement
   Learning via Randomized Linear Programming", arXiv:2110.12929,
   https://arxiv.org/abs/2110.12929. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_12929.Algorithm

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# RMAPD One-Step Lemmas: KL Contraction, Dual Gradient Mean, and Mean-Square Bound

Formalization of the three foundational one-step lemmas for Algorithm 1 (RMAPD) from Koppel,
Bedi, Ganguly, and Aggarwal (`arXiv:2110.12929`): pathwise KL decrement (`Lemma 4`), conditional
expected dual gradient (`Lemma 5`), and weighted conditional second-moment bound (`Lemma 6`).

## Main declarations

* `Papers.arxiv_2110_12929.kl_decrement_deterministic`: pathwise KL decrement bound (`Lemma 4`).
* `Papers.arxiv_2110_12929.condExp_rmapdDualGrad`,
  `Papers.arxiv_2110_12929.occupancy_decrement`: unbiased conditional dual gradient identity
  (`Lemma 5`).
* `Papers.arxiv_2110_12929.mean_square_dual`: weighted conditional second-moment bound on
  `rmapdDualGrad` (`Lemma 6`).

## Source correspondence

* `appendix.tex` (``): `kl_decrement_deterministic`.
* `appendix.tex` (``): `condExp_rmapdDualGrad`,
  `occupancy_decrement`.
* `appendix.tex` (``): `mean_square_dual`.

## Formalization Notes

* `appendix.tex` (``, line 99) prints `overline{μ}^t` and `r_a`
  on the right-hand side instead of the agent-consensus occupancy `widetilde{μ}_i^t` and local
  reward `r^i_a` used in its proof (`appendix.tex` lines 149 and 686).
-/

@[expose] public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2110_12929

section StepLemmas

variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
  [Nonempty S] [∀ i, Fintype (A i)] [DecidableEq (JointAction A)] [∀ i, Nonempty (A i)]

/-- **Lemma 4 (`lemma:KL_divergence_contraction`)**: pathwise deterministic KL divergence
contraction inequality at each RMAPD step. -/
theorem kl_decrement_deterministic [Nonempty ι] {rStep : ι → S → JointAction A → S → ℝ}
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (hr : IsLocalStepRewards rStep) (tMix : ℕ) (α : ℝ) {β : ℝ} (hβ : 0 ≤ β) (t : ℕ)
    (ω : ℕ → AgentStep ι S A) {μstar : S × JointAction A → ℝ} (hμstar : μstar ∈ occupancySet τ) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
        InformationTheory.discreteKLDiv μstar (rmapdOccupancy rStep W τ tMix α β (t + 1) ω i) -
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
        InformationTheory.discreteKLDiv μstar (rmapdOccupancy rStep W τ tMix α β t ω i) ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ sa : S × JointAction A,
        (rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa - μstar sa) *
          rmapdDualGrad rStep W τ tMix α β t ω i sa +
      (2 * (Fintype.card ι : ℝ))⁻¹ * ∑ i : ι, ∑ sa : S × JointAction A,
        rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa *
          (rmapdDualGrad rStep W τ tMix α β t ω i sa) ^ 2 := by
  let μ := rmapdOccupancy rStep W τ tMix α β t ω
  let μnext := rmapdOccupancy rStep W τ tMix α β (t + 1) ω
  let μtilde := rmapdConsensusOccupancy rStep W τ tMix α β t ω
  let Δ := rmapdDualGrad rStep W τ tMix α β t ω
  let v := rmapdValue rStep W τ tMix α β t ω
  have hμ_pos (i : ι) (sa : S × JointAction A) : 0 < μ i sa :=
    rmapdOccupancy_pos hW hτ tMix α β t ω i sa
  have hμtilde_pos (i : ι) (sa : S × JointAction A) : 0 < μtilde i sa :=
    rmapdConsensusOccupancy_pos hW hτ tMix α β t ω i sa
  have hv_mem (i : ι) : v i ∈ valueBoundSet tMix :=
    rmapdValue_mem_valueBoundSet hW hτ tMix α β t ω i
  have hstep1 (i : ι) :
      InformationTheory.discreteKLDiv μstar (μnext i) -
          InformationTheory.discreteKLDiv μstar (μ i) ≤
        ∑ sa : S × JointAction A,
          (if μstar sa = 0 then 0 else μstar sa * Real.log (μ i sa / μtilde i sa)) +
        Real.log (mirrorNormalizer (μtilde i) (Δ i)) -
        ∑ sa : S × JointAction A, μstar sa * Δ i sa := by
    have hproj : InformationTheory.discreteKLDiv μstar (μnext i) ≤
        InformationTheory.discreteKLDiv μstar (mirrorAscentUnproj (μtilde i) (Δ i)) :=
      discreteKLDiv_projKLOccupancy_le hτ (fun sa ↦ mirrorAscentUnproj_pos (hμtilde_pos i) _ sa)
        (sum_mirrorAscentUnproj (hμtilde_pos i) _) hμstar
    have hZ_pos : 0 < mirrorNormalizer (μtilde i) (Δ i) := mirrorNormalizer_pos (hμtilde_pos i) _
    have hpt (sa : S × JointAction A) :
        (if μstar sa = 0 then 0
          else μstar sa * Real.log (μstar sa / mirrorAscentUnproj (μtilde i) (Δ i) sa)) -
        (if μstar sa = 0 then 0 else μstar sa * Real.log (μstar sa / μ i sa)) =
        (if μstar sa = 0 then 0 else μstar sa * Real.log (μ i sa / μtilde i sa)) +
          μstar sa * Real.log (mirrorNormalizer (μtilde i) (Δ i)) - μstar sa * Δ i sa := by
      by_cases h0 : μstar sa = 0
      · simp [h0]
      · have hμstar_pos : 0 < μstar sa := lt_of_le_of_ne (hμstar.1 sa) (Ne.symm h0)
        simp only [h0, ↓reduceIte, mirrorAscentUnproj_apply]
        have h1 : Real.log (μstar sa / (μtilde i sa * Real.exp (Δ i sa) /
            mirrorNormalizer (μtilde i) (Δ i))) =
            Real.log (μstar sa / μtilde i sa) + Real.log (mirrorNormalizer (μtilde i) (Δ i)) -
              Δ i sa := by
          rw [div_div_eq_mul_div, Real.log_div (mul_pos hμstar_pos hZ_pos).ne'
              (mul_pos (hμtilde_pos i sa) (Real.exp_pos _)).ne',
            Real.log_mul hμstar_pos.ne' hZ_pos.ne',
            Real.log_mul (hμtilde_pos i sa).ne' (Real.exp_pos _).ne', Real.log_exp,
            Real.log_div hμstar_pos.ne' (hμtilde_pos i sa).ne']
          ring
        have h2 : Real.log (μstar sa / μtilde i sa) - Real.log (μstar sa / μ i sa) =
            Real.log (μ i sa / μtilde i sa) := by
          rw [Real.log_div hμstar_pos.ne' (hμtilde_pos i sa).ne',
            Real.log_div hμstar_pos.ne' (hμ_pos i sa).ne',
            Real.log_div (hμ_pos i sa).ne' (hμtilde_pos i sa).ne']
          ring
        rw [h1, ← mul_sub, show (Real.log (μstar sa / μtilde i sa) +
            Real.log (mirrorNormalizer (μtilde i) (Δ i)) - Δ i sa) -
            Real.log (μstar sa / μ i sa) =
            (Real.log (μstar sa / μtilde i sa) - Real.log (μstar sa / μ i sa)) +
            Real.log (mirrorNormalizer (μtilde i) (Δ i)) - Δ i sa by ring, h2]
        ring
    have hdiff : InformationTheory.discreteKLDiv μstar (mirrorAscentUnproj (μtilde i) (Δ i)) -
        InformationTheory.discreteKLDiv μstar (μ i) =
        ∑ sa : S × JointAction A,
          (if μstar sa = 0 then 0 else μstar sa * Real.log (μ i sa / μtilde i sa)) +
        Real.log (mirrorNormalizer (μtilde i) (Δ i)) -
        ∑ sa : S × JointAction A, μstar sa * Δ i sa := by
      rw [InformationTheory.discreteKLDiv_def, InformationTheory.discreteKLDiv_def,
        ← Finset.sum_sub_distrib]
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        hμstar.2.1, one_mul]
    linarith
  have hT0 : ∑ i : ι, ∑ sa : S × JointAction A,
      (if μstar sa = 0 then 0 else μstar sa * Real.log (μ i sa / μtilde i sa)) ≤ 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_nonpos fun sa _ ↦ ?_
    by_cases h0 : μstar sa = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, ← Finset.mul_sum]
      refine mul_nonpos_of_nonneg_of_nonpos (hμstar.1 sa) ?_
      have hjen (i : ι) :
          ∑ j : ι, W t i j * Real.log (μ j sa) ≤ Real.log (μtilde i sa) := by
        have hexp := convexOn_exp.map_sum_le (t := Finset.univ)
          (w := fun j ↦ W t i j) (p := fun j ↦ Real.log (μ j sa))
          (fun _ _ ↦ nonneg_of_mem_doublyStochastic (hW.doublyStochastic t))
          (sum_row_of_mem_doublyStochastic (hW.doublyStochastic t) i)
          (fun _ _ ↦ Set.mem_univ _)
        simp only [smul_eq_mul, Real.exp_log (hμ_pos _ sa)] at hexp
        have hlog := Real.log_le_log (Real.exp_pos _) hexp
        rwa [Real.log_exp] at hlog
      have hlog_div (i : ι) :
          Real.log (μ i sa / μtilde i sa) = Real.log (μ i sa) - Real.log (μtilde i sa) :=
        Real.log_div (hμ_pos i sa).ne' (hμtilde_pos i sa).ne'
      have hsum_j : ∑ i : ι, ∑ j : ι, W t i j * Real.log (μ j sa) =
          ∑ j : ι, Real.log (μ j sa) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_mul,
          sum_col_of_mem_doublyStochastic (hW.doublyStochastic t) j, one_mul]
      have hle_sum : ∑ j : ι, Real.log (μ j sa) ≤ ∑ i : ι, Real.log (μtilde i sa) := by
        rw [← hsum_j]; exact Finset.sum_le_sum fun i _ ↦ hjen i
      calc ∑ i : ι, Real.log (μ i sa / μtilde i sa)
          = ∑ i : ι, Real.log (μ i sa) - ∑ i : ι, Real.log (μtilde i sa) := by
            simp_rw [hlog_div, Finset.sum_sub_distrib]
        _ ≤ 0 := sub_nonpos.mpr hle_sum
  have hlogZ (i : ι) :
      Real.log (mirrorNormalizer (μtilde i) (Δ i)) ≤
        ∑ sa : S × JointAction A, μtilde i sa * Δ i sa +
        2⁻¹ * ∑ sa : S × JointAction A, μtilde i sa * (Δ i sa) ^ 2 := by
    have hZ_pos : 0 < mirrorNormalizer (μtilde i) (Δ i) := mirrorNormalizer_pos (hμtilde_pos i) _
    have hZ_le : mirrorNormalizer (μtilde i) (Δ i) ≤
        1 + ∑ sa : S × JointAction A, μtilde i sa * Δ i sa +
          2⁻¹ * ∑ sa : S × JointAction A, μtilde i sa * (Δ i sa) ^ 2 := by
      have hμtilde_sum : ∑ sa : S × JointAction A, μtilde i sa = 1 :=
        (rmapdConsensusOccupancy_mem_occupancySet hW hτ tMix α β t ω i).2.1
      calc mirrorNormalizer (μtilde i) (Δ i)
          = ∑ sa : S × JointAction A, μtilde i sa * Real.exp (Δ i sa) := rfl
        _ ≤ ∑ sa : S × JointAction A,
              μtilde i sa * (1 + Δ i sa + (Δ i sa) ^ 2 / 2) :=
            Finset.sum_le_sum fun sa _ ↦ mul_le_mul_of_nonneg_left
              (Real.exp_le_one_add_add_sq_div_two_of_nonpos
                (dualGrad_nonpos hβ (fun sa' ↦ (hμtilde_pos i sa').le) (hv_mem i) hr
                  (ω (t + 1)) sa)) (hμtilde_pos i sa).le
        _ = 1 + ∑ sa : S × JointAction A, μtilde i sa * Δ i sa +
              2⁻¹ * ∑ sa : S × JointAction A, μtilde i sa * (Δ i sa) ^ 2 := by
            simp_rw [mul_add, Finset.sum_add_distrib, mul_one, hμtilde_sum, div_eq_mul_inv]
            rw [Finset.mul_sum]; congr 1
            refine Finset.sum_congr rfl fun sa _ ↦ ?_; ring
    exact (Real.log_le_sub_one_of_pos hZ_pos).trans (by linarith)
  have hsum_i : ∑ i : ι, (InformationTheory.discreteKLDiv μstar (μnext i) -
        InformationTheory.discreteKLDiv μstar (μ i)) ≤
      ∑ i : ι, ∑ sa : S × JointAction A, (μtilde i sa - μstar sa) * Δ i sa +
        2⁻¹ * ∑ i : ι, ∑ sa : S × JointAction A, μtilde i sa * (Δ i sa) ^ 2 := by
    calc ∑ i : ι, (InformationTheory.discreteKLDiv μstar (μnext i) -
            InformationTheory.discreteKLDiv μstar (μ i))
        ≤ ∑ i : ι, (∑ sa : S × JointAction A,
              (if μstar sa = 0 then 0 else μstar sa * Real.log (μ i sa / μtilde i sa)) +
            Real.log (mirrorNormalizer (μtilde i) (Δ i)) -
            ∑ sa : S × JointAction A, μstar sa * Δ i sa) :=
          Finset.sum_le_sum fun i _ ↦ hstep1 i
      _ = (∑ i : ι, ∑ sa : S × JointAction A,
              (if μstar sa = 0 then 0 else μstar sa * Real.log (μ i sa / μtilde i sa))) +
            ∑ i : ι, (Real.log (mirrorNormalizer (μtilde i) (Δ i)) -
              ∑ sa : S × JointAction A, μstar sa * Δ i sa) := by
          simp_rw [add_sub_assoc, Finset.sum_add_distrib]
      _ ≤ 0 + ∑ i : ι, (∑ sa : S × JointAction A, (μtilde i sa - μstar sa) * Δ i sa +
              2⁻¹ * ∑ sa : S × JointAction A, μtilde i sa * (Δ i sa) ^ 2) := by
          refine add_le_add hT0 (Finset.sum_le_sum fun i _ ↦ ?_)
          have hsub : ∑ sa : S × JointAction A, (μtilde i sa - μstar sa) * Δ i sa =
              ∑ sa : S × JointAction A, μtilde i sa * Δ i sa -
                ∑ sa : S × JointAction A, μstar sa * Δ i sa := by
            simp_rw [sub_mul, Finset.sum_sub_distrib]
          linarith [hlogZ i]
      _ = ∑ i : ι, ∑ sa : S × JointAction A, (μtilde i sa - μstar sa) * Δ i sa +
            2⁻¹ * ∑ i : ι, ∑ sa : S × JointAction A, μtilde i sa * (Δ i sa) ^ 2 := by
          rw [zero_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, InformationTheory.discreteKLDiv μstar (μnext i) -
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, InformationTheory.discreteKLDiv μstar (μ i)
      = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (InformationTheory.discreteKLDiv μstar (μnext i) -
          InformationTheory.discreteKLDiv μstar (μ i)) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
    _ ≤ (Fintype.card ι : ℝ)⁻¹ *
          (∑ i : ι, ∑ sa : S × JointAction A, (μtilde i sa - μstar sa) * Δ i sa +
            2⁻¹ * ∑ i : ι, ∑ sa : S × JointAction A, μtilde i sa * (Δ i sa) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_i (by positivity)
    _ = _ := by
        rw [mul_add, ← mul_assoc,
          show (Fintype.card ι : ℝ)⁻¹ * 2⁻¹ = (2 * (Fintype.card ι : ℝ))⁻¹ by ring]

/-- Conditional expectation of `rmapdDualGrad` given `Filtration.piLE t`:
`E[Δ_i^{t+1}(s, a) | F_t] = β * (∑ s', P s a s' v_i^t(s') - v_i^t(s) + r^i(s,a) - M)`. -/
theorem condExp_rmapdDualGrad [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] (P : S → JointAction A → S → ℝ)
    (hP : IsMDPTransitionKernel P) (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) (i : ι) (sa : S × JointAction A) :
    (rmapdLaw P hP rStep hW hτ tMix α β)[
        fun ω ↦ rmapdDualGrad rStep W τ tMix α β t ω i sa |
          Filtration.piLE (X := fun _ : ℕ ↦ AgentStep ι S A) t]
      =ᵐ[rmapdLaw P hP rStep hW hτ tMix α β]
      fun ω ↦ β * (∑ s' : S, P sa.1 sa.2 s' * rmapdValue rStep W τ tMix α β t ω i s' -
        rmapdValue rStep W τ tMix α β t ω i sa.1 + localReward P rStep i sa.1 sa.2 -
        shiftParam tMix) := by
  let g : ((_ : Iic t) → AgentStep ι S A) → S × JointAction A × S → ℝ := fun h u ↦
    let st := rmapdPrefixState rStep W τ tMix α β t h
    if sa = (u.1, u.2.1) then
      β * (st.2 i u.2.2 - st.2 i u.1 + rStep i u.1 u.2.1 u.2.2 - shiftParam tMix) /
        consensusVec (W t) st.1 i (u.1, u.2.1)
    else 0
  have heq : (fun ω ↦ rmapdDualGrad rStep W τ tMix α β t ω i sa) =
      fun (ω : ℕ → AgentStep ι S A) ↦
        g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω) (ω (t + 1) i) := by
    ext ω; rfl
  rw [heq]
  filter_upwards [condExp_rmapd_agent_step P hP rStep hW hτ tMix α β t i g] with ω hω
  rw [hω]
  let μtilde := rmapdConsensusOccupancy rStep W τ tMix α β t ω i
  let v := rmapdValue rStep W τ tMix α β t ω i
  have hμtilde_pos : 0 < μtilde sa := rmapdConsensusOccupancy_pos hW hτ tMix α β t ω i sa
  have hpt (s : S) (a : JointAction A) (s' : S) :
      rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) * P s a s' *
          g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω) (s, a, s') =
        if (s, a) = sa then
          β * (P s a s' * v s' - P s a s' * v s + P s a s' * rStep i s a s' -
            P s a s' * shiftParam tMix)
        else 0 := by
    dsimp only [g]
    by_cases hsa : (s, a) = sa
    · have hpos_sa : 0 < μtilde (s, a) := by simpa only [hsa] using hμtilde_pos
      rw [ite_eq_left hsa.symm, ite_eq_left hsa]
      change μtilde (s, a) * P s a s' *
          (β * (v s' - v s + rStep i s a s' - shiftParam tMix) / μtilde (s, a)) = _
      field_simp [hpos_sa.ne']
    · have hne : sa ≠ (s, a) := fun h ↦ hsa h.symm
      rw [ite_eq_right hne, ite_eq_right hsa, mul_zero]
  have hinner (s : S) (a : JointAction A) :
      (∑ s' : S, rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) * P s a s' *
          g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω) (s, a, s')) =
        if (s, a) = sa then
          β * (∑ s' : S, P s a s' * v s' - v s + localReward P rStep i s a - shiftParam tMix)
        else 0 := by
    simp_rw [hpt s a]
    by_cases hsa : (s, a) = sa
    · simp only [hsa, ↓reduceIte, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.sum_mul, hP.sum_eq_one, one_mul, localReward_apply]
    · simp [hsa]
  simp_rw [hinner]
  calc ∑ s : S, ∑ a : JointAction A, (if (s, a) = sa then
          β * (∑ s' : S, P s a s' * v s' - v s + localReward P rStep i s a - shiftParam tMix)
        else 0)
      = ∑ p : S × JointAction A, (if p = sa then
          β * (∑ s' : S, P sa.1 sa.2 s' * v s' - v sa.1 + localReward P rStep i sa.1 sa.2 -
            shiftParam tMix)
        else 0) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases hsa : (s, a) = sa
          · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hsa
            simp
          · rw [ite_eq_right hsa, ite_eq_right hsa]
    _ = β * (∑ s' : S, P sa.1 sa.2 s' * rmapdValue rStep W τ tMix α β t ω i s' -
          rmapdValue rStep W τ tMix α β t ω i sa.1 + localReward P rStep i sa.1 sa.2 -
          shiftParam tMix) := by
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl

/-- **Lemma 5 (`lemma:occupancy_decrement`)**: conditional expectation identity pairing
`(μ̃_i^t - μ*)` against `E[Δ_i^{t+1} | F_t]`, with `M` canceling via unit occupancy mass. -/
theorem occupancy_decrement [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] (P : S → JointAction A → S → ℝ)
    (hP : IsMDPTransitionKernel P) (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) {μstar : S × JointAction A → ℝ} (hμstar : μstar ∈ occupancySet τ) :
    (rmapdLaw P hP rStep hW hτ tMix α β)[fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
        ∑ sa : S × JointAction A, (rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa -
          μstar sa) * rmapdDualGrad rStep W τ tMix α β t ω i sa |
          Filtration.piLE (X := fun _ : ℕ ↦ AgentStep ι S A) t]
      =ᵐ[rmapdLaw P hP rStep hW hτ tMix α β]
      fun ω ↦ β * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
        (rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) - μstar (s, a)) *
          (∑ s' : S, P s a s' * rmapdValue rStep W τ tMix α β t ω i s' -
            rmapdValue rStep W τ tMix α β t ω i s + localReward P rStep i s a) := by
  let law := rmapdLaw P hP rStep hW hτ tMix α β
  let m := Filtration.piLE (X := fun _ : ℕ ↦ AgentStep ι S A) t
  have hterm_ae (i : ι) (sa : S × JointAction A) :
      law[fun ω ↦ (rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa - μstar sa) *
          rmapdDualGrad rStep W τ tMix α β t ω i sa | m] =ᵐ[law]
        fun ω ↦ (rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa - μstar sa) *
          (β * (∑ s' : S, P sa.1 sa.2 s' * rmapdValue rStep W τ tMix α β t ω i s' -
            rmapdValue rStep W τ tMix α β t ω i sa.1 + localReward P rStep i sa.1 sa.2 -
            shiftParam tMix)) := by
    let f : (ℕ → AgentStep ι S A) → ℝ :=
      fun ω ↦ rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa - μstar sa
    let g : (ℕ → AgentStep ι S A) → ℝ :=
      fun ω ↦ rmapdDualGrad rStep W τ tMix α β t ω i sa
    have hf_meas : StronglyMeasurable[m] f :=
      stronglyMeasurable_piLE_comp t fun h ↦
        consensusVec (W t) (rmapdPrefixState rStep W τ tMix α β t h).1 i sa - μstar sa
    have hg_int : Integrable g law := by
      let gs : ((_ : Iic t) → AgentStep ι S A) → AgentStep ι S A → ℝ := fun h z ↦
        dualGrad rStep tMix β (consensusVec (W t) (rmapdPrefixState rStep W τ tMix α β t h).1)
          (rmapdPrefixState rStep W τ tMix α β t h).2 z i sa
      change Integrable
        (fun ω ↦ gs (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω) (ω (t + 1))) law
      exact integrable_piLE_step t gs
    have hfg_int : Integrable (fun ω ↦ f ω * g ω) law := by
      let gs : ((_ : Iic t) → AgentStep ι S A) → AgentStep ι S A → ℝ := fun h z ↦
        (consensusVec (W t) (rmapdPrefixState rStep W τ tMix α β t h).1 i sa - μstar sa) *
        dualGrad rStep tMix β (consensusVec (W t) (rmapdPrefixState rStep W τ tMix α β t h).1)
          (rmapdPrefixState rStep W τ tMix α β t h).2 z i sa
      change Integrable
        (fun ω ↦ gs (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω) (ω (t + 1))) law
      exact integrable_piLE_step t gs
    have hpull := condExp_mul_of_stronglyMeasurable_left hf_meas hfg_int hg_int
    filter_upwards [hpull, condExp_rmapdDualGrad P hP rStep hW hτ tMix α β t i sa] with ω h1 h2
    have hfg_eq : (fun x ↦ f x * g x) = f * g := rfl
    rw [hfg_eq, h1, Pi.mul_apply, h2]
  have hsum_ae :
      law[fun ω ↦ ∑ i : ι, ∑ sa : S × JointAction A,
          (rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa - μstar sa) *
            rmapdDualGrad rStep W τ tMix α β t ω i sa | m] =ᵐ[law]
        fun ω ↦ ∑ i : ι, ∑ sa : S × JointAction A,
          (rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa - μstar sa) *
            (β * (∑ s' : S, P sa.1 sa.2 s' * rmapdValue rStep W τ tMix α β t ω i s' -
              rmapdValue rStep W τ tMix α β t ω i sa.1 + localReward P rStep i sa.1 sa.2 -
              shiftParam tMix)) := by
    have hcongr_sum (s : Finset ι) :
        law[fun ω ↦ ∑ i ∈ s, ∑ sa : S × JointAction A,
            (rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa - μstar sa) *
              rmapdDualGrad rStep W τ tMix α β t ω i sa | m] =ᵐ[law]
          ∑ i ∈ s, law[fun ω ↦ ∑ sa : S × JointAction A,
            (rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa - μstar sa) *
              rmapdDualGrad rStep W τ tMix α β t ω i sa | m] := by
      have hfn : (fun ω ↦ ∑ i ∈ s, ∑ sa : S × JointAction A,
            (rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa - μstar sa) *
              rmapdDualGrad rStep W τ tMix α β t ω i sa) =
          ∑ i ∈ s, fun ω ↦ ∑ sa : S × JointAction A,
            (rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa - μstar sa) *
              rmapdDualGrad rStep W τ tMix α β t ω i sa := by
        ext ω; simp only [Finset.sum_apply]
      rw [hfn]
      exact condExp_finsetSum (s := s) (μ := law) (fun i _ ↦ by
        let gs : ((_ : Iic t) → AgentStep ι S A) → AgentStep ι S A → ℝ := fun h z ↦
          ∑ sa : S × JointAction A,
            (consensusVec (W t) (rmapdPrefixState rStep W τ tMix α β t h).1 i sa - μstar sa) *
            dualGrad rStep tMix β (consensusVec (W t) (rmapdPrefixState rStep W τ tMix α β t h).1)
              (rmapdPrefixState rStep W τ tMix α β t h).2 z i sa
        exact integrable_piLE_step t gs) m
    have hcongr_sa (i : ι) :
        law[fun ω ↦ ∑ sa : S × JointAction A,
            (rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa - μstar sa) *
              rmapdDualGrad rStep W τ tMix α β t ω i sa | m] =ᵐ[law]
          ∑ sa : S × JointAction A,
            law[fun ω ↦ (rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa - μstar sa) *
              rmapdDualGrad rStep W τ tMix α β t ω i sa | m] := by
      have hfn : (fun ω ↦ ∑ sa : S × JointAction A,
            (rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa - μstar sa) *
              rmapdDualGrad rStep W τ tMix α β t ω i sa) =
          ∑ sa : S × JointAction A, fun ω ↦
            (rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa - μstar sa) *
              rmapdDualGrad rStep W τ tMix α β t ω i sa := by
        ext ω; simp only [Finset.sum_apply]
      rw [hfn]
      exact condExp_finsetSum (s := Finset.univ) (μ := law) (fun sa _ ↦ by
        let gs : ((_ : Iic t) → AgentStep ι S A) → AgentStep ι S A → ℝ := fun h z ↦
          (consensusVec (W t) (rmapdPrefixState rStep W τ tMix α β t h).1 i sa - μstar sa) *
          dualGrad rStep tMix β (consensusVec (W t) (rmapdPrefixState rStep W τ tMix α β t h).1)
            (rmapdPrefixState rStep W τ tMix α β t h).2 z i sa
        exact integrable_piLE_step t gs) m
    have h_all : ∀ᵐ ω ∂law, ∀ i sa,
        law[fun x ↦ (rmapdConsensusOccupancy rStep W τ tMix α β t x i sa - μstar sa) *
            rmapdDualGrad rStep W τ tMix α β t x i sa | m] ω =
          (rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa - μstar sa) *
            (β * (∑ s' : S, P sa.1 sa.2 s' * rmapdValue rStep W τ tMix α β t ω i s' -
              rmapdValue rStep W τ tMix α β t ω i sa.1 + localReward P rStep i sa.1 sa.2 -
              shiftParam tMix)) :=
      ae_all_iff.2 fun i ↦ ae_all_iff.2 fun sa ↦ hterm_ae i sa
    have h_sa_all : ∀ᵐ ω ∂law, ∀ i : ι,
        law[fun ω ↦ ∑ sa : S × JointAction A,
            (rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa - μstar sa) *
              rmapdDualGrad rStep W τ tMix α β t ω i sa | m] ω =
          ∑ sa : S × JointAction A,
            law[fun ω ↦ (rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa - μstar sa) *
              rmapdDualGrad rStep W τ tMix α β t ω i sa | m] ω :=
      ae_all_iff.2 fun i ↦ by filter_upwards [hcongr_sa i] with ω hω; simpa using hω
    filter_upwards [hcongr_sum Finset.univ, h_sa_all, h_all] with ω h1 h2 h3
    rw [h1]; simp only [Finset.sum_apply, h2, h3]
  have hsmul := condExp_smul ((Fintype.card ι : ℝ)⁻¹)
    (fun ω ↦ ∑ i : ι, ∑ sa : S × JointAction A,
      (rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa - μstar sa) *
        rmapdDualGrad rStep W τ tMix α β t ω i sa) m (μ := law)
  filter_upwards [hsmul, hsum_ae] with ω hsm hω
  have hsm_eq : (fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ sa : S × JointAction A,
      (rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa - μstar sa) *
        rmapdDualGrad rStep W τ tMix α β t ω i sa) =
      (Fintype.card ι : ℝ)⁻¹ • fun ω ↦ ∑ i : ι, ∑ sa : S × JointAction A,
        (rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa - μstar sa) *
          rmapdDualGrad rStep W τ tMix α β t ω i sa := rfl
  rw [hsm_eq, hsm, Pi.smul_apply, smul_eq_mul, hω]
  have hcancel (i : ι) :
      ∑ sa : S × JointAction A,
        (rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa - μstar sa) *
          (β * (∑ s' : S, P sa.1 sa.2 s' * rmapdValue rStep W τ tMix α β t ω i s' -
            rmapdValue rStep W τ tMix α β t ω i sa.1 + localReward P rStep i sa.1 sa.2 -
            shiftParam tMix)) =
        β * ∑ s : S, ∑ a : JointAction A,
          (rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) - μstar (s, a)) *
            (∑ s' : S, P s a s' * rmapdValue rStep W τ tMix α β t ω i s' -
              rmapdValue rStep W τ tMix α β t ω i s + localReward P rStep i s a) := by
    have hM0 : ∑ sa : S × JointAction A,
        (rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa - μstar sa) *
          (β * shiftParam tMix) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib,
        (rmapdConsensusOccupancy_mem_occupancySet hW hτ tMix α β t ω i).2.1, hμstar.2.1, sub_self,
        zero_mul]
    rw [← add_zero (∑ sa, _), ← hM0, ← Finset.sum_add_distrib, Fintype.sum_prod_type,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  simp_rw [hcancel, ← Finset.mul_sum]; ring

/-- **Lemma 6 (`lemma:mean_square_dual`)**: weighted conditional mean-square bound
`∑ s a, μ̃_i^t(s,a) * E[(Δ_i^{t+1}(s,a))^2 | F_t] ≤ 4 * (4 * tMix + 1)^2 * β^2 * |S| * |A|`. -/
theorem mean_square_dual [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] (P : S → JointAction A → S → ℝ)
    (hP : IsMDPTransitionKernel P) {rStep : ι → S → JointAction A → S → ℝ}
    (hr : IsLocalStepRewards rStep) {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ}
    (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ) (tMix : ℕ) (α : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (t : ℕ) (i : ι) :
    (rmapdLaw P hP rStep hW hτ tMix α β)[fun ω ↦ ∑ s : S, ∑ a : JointAction A,
        rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) *
          (rmapdDualGrad rStep W τ tMix α β t ω i (s, a)) ^ 2 |
          Filtration.piLE (X := fun _ : ℕ ↦ AgentStep ι S A) t]
      ≤ᵐ[rmapdLaw P hP rStep hW hτ tMix α β]
      fun _ ↦ 4 * (shiftParam tMix) ^ 2 * β ^ 2 * (Fintype.card S : ℝ) *
        (Fintype.card (JointAction A) : ℝ) := by
  let law := rmapdLaw P hP rStep hW hτ tMix α β
  let g : ((_ : Iic t) → AgentStep ι S A) → S × JointAction A × S → ℝ := fun h u ↦
    let st := rmapdPrefixState rStep W τ tMix α β t h
    let μtilde := consensusVec (W t) st.1
    ∑ s : S, ∑ a : JointAction A,
      μtilde i (s, a) * (dualGrad rStep tMix β μtilde st.2 (fun _ ↦ u) i (s, a)) ^ 2
  have heq : (fun ω ↦ ∑ s : S, ∑ a : JointAction A,
        rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) *
          (rmapdDualGrad rStep W τ tMix α β t ω i (s, a)) ^ 2) =
      fun (ω : ℕ → AgentStep ι S A) ↦
        g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω) (ω (t + 1) i) := by
    ext ω
    dsimp only [g]
    rw [rmapdDualGrad_def, rmapdConsensusOccupancy_def, rmapdOccupancy_def, rmapdValue_def]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [dualGrad_apply]
  rw [heq]
  filter_upwards [condExp_rmapd_agent_step P hP rStep hW hτ tMix α β t i g] with ω hω
  rw [hω]
  let μtilde := rmapdConsensusOccupancy rStep W τ tMix α β t ω i
  let v := rmapdValue rStep W τ tMix α β t ω
  have hμtilde_pos (sa : S × JointAction A) : 0 < μtilde sa :=
    rmapdConsensusOccupancy_pos hW hτ tMix α β t ω i sa
  have hv_mem : v i ∈ valueBoundSet tMix := rmapdValue_mem_valueBoundSet hW hτ tMix α β t ω i
  have hterm (s₀ : S) (a₀ : JointAction A) (s₁ : S) :
      μtilde (s₀, a₀) * P s₀ a₀ s₁ *
          g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω) (s₀, a₀, s₁) ≤
        4 * (shiftParam tMix) ^ 2 * β ^ 2 * P s₀ a₀ s₁ := by
    have hpt (s : S) (a : JointAction A) :
        μtilde (s, a) * (dualGrad rStep tMix β (rmapdConsensusOccupancy rStep W τ tMix α β t ω) v
            (fun _ ↦ (s₀, a₀, s₁)) i (s, a)) ^ 2 ≤
          if (s, a) = (s₀, a₀) then
            4 * (shiftParam tMix) ^ 2 * β ^ 2 / μtilde (s₀, a₀)
          else 0 := by
      have hsq := dualGrad_sq_le (rStep := rStep) (tMix := tMix) (β := β)
        (μtilde := rmapdConsensusOccupancy rStep W τ tMix α β t ω) (v := v) (i := i)
        hβ (fun sa ↦ rmapdConsensusOccupancy_pos hW hτ tMix α β t ω i sa)
        hv_mem hr (fun _ ↦ (s₀, a₀, s₁)) (s, a)
      split_ifs with hsa
      · simp only [hsa, ↓reduceIte] at hsq
        calc μtilde (s, a) * (dualGrad rStep tMix β _ v _ i (s, a)) ^ 2
            ≤ μtilde (s, a) * (2 * β * shiftParam tMix / μtilde (s₀, a₀)) ^ 2 := by
              rw [hsa]; exact mul_le_mul_of_nonneg_left hsq (hμtilde_pos _).le
          _ = 4 * (shiftParam tMix) ^ 2 * β ^ 2 / μtilde (s₀, a₀) := by
              rw [hsa]; field_simp [(hμtilde_pos _).ne']; ring
      · simp only [hsa, ↓reduceIte] at hsq
        exact (mul_le_mul_of_nonneg_left hsq (hμtilde_pos _).le).trans_eq (mul_zero _)
    have hsum_le : g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω) (s₀, a₀, s₁) ≤
        4 * (shiftParam tMix) ^ 2 * β ^ 2 / μtilde (s₀, a₀) := by
      calc g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω) (s₀, a₀, s₁)
          ≤ ∑ s : S, ∑ a : JointAction A,
              (if (s, a) = (s₀, a₀) then 4 * (shiftParam tMix) ^ 2 * β ^ 2 / μtilde (s₀, a₀)
                else 0) :=
            Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦ hpt s a
        _ = 4 * (shiftParam tMix) ^ 2 * β ^ 2 / μtilde (s₀, a₀) := by
            rw [← Fintype.sum_prod_type (f := fun sa : S × JointAction A ↦
              if sa = (s₀, a₀) then 4 * (shiftParam tMix) ^ 2 * β ^ 2 / μtilde (s₀, a₀) else 0)]
            simp
    calc μtilde (s₀, a₀) * P s₀ a₀ s₁ *
          g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω) (s₀, a₀, s₁)
        ≤ μtilde (s₀, a₀) * P s₀ a₀ s₁ *
            (4 * (shiftParam tMix) ^ 2 * β ^ 2 / μtilde (s₀, a₀)) :=
          mul_le_mul_of_nonneg_left hsum_le
            (mul_nonneg (hμtilde_pos _).le (hP.nonneg s₀ a₀ s₁))
      _ = 4 * (shiftParam tMix) ^ 2 * β ^ 2 * P s₀ a₀ s₁ := by
          field_simp [(hμtilde_pos _).ne']
  calc ∑ s₀ : S, ∑ a₀ : JointAction A, ∑ s₁ : S,
        μtilde (s₀, a₀) * P s₀ a₀ s₁ *
          g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω) (s₀, a₀, s₁)
      ≤ ∑ s₀ : S, ∑ a₀ : JointAction A, ∑ s₁ : S,
          4 * (shiftParam tMix) ^ 2 * β ^ 2 * P s₀ a₀ s₁ :=
        Finset.sum_le_sum fun s₀ _ ↦ Finset.sum_le_sum fun a₀ _ ↦ Finset.sum_le_sum fun s₁ _ ↦
          hterm s₀ a₀ s₁
    _ = ∑ s₀ : S, ∑ a₀ : JointAction A,
          4 * (shiftParam tMix) ^ 2 * β ^ 2 * ∑ s₁ : S, P s₀ a₀ s₁ := by
        simp_rw [← Finset.mul_sum]
    _ = ∑ s₀ : S, ∑ a₀ : JointAction A, 4 * (shiftParam tMix) ^ 2 * β ^ 2 := by
        simp_rw [hP.sum_eq_one, mul_one]
    _ = 4 * (shiftParam tMix) ^ 2 * β ^ 2 * (Fintype.card S : ℝ) *
          (Fintype.card (JointAction A) : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end StepLemmas

end Papers.arxiv_2110_12929
