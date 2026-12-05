module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristomenis Tsopelakos, Georgios Fellouris,
   "Sequential anomaly detection with sampling constraints", arXiv:2111.09989,
   https://arxiv.org/abs/2111.09989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09989.Models
public import Papers.arxiv_2111_09989.Optimization
public import Papers.arxiv_2111_09989.StoppingRules

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Equalizing Sampling Rule and Failure to Terminate (Section 6.2)

Formalizes Section 6.2 of Aristomenis Tsopelakos and Georgios Fellouris, *Sequential anomaly
detection under sampling constraints* (`arXiv:2111.09989`), under standard Lean axioms:

1. An elementary proof via the strong law of large numbers that an i.i.d. positive-drift random
   walk stays strictly positive for all time with positive probability (discharging the paper's
   citation to Resnick 1992, Proposition 7.2.1), together with independence from step-1 sampling.
2. The empirical-vs-target equalizing sampling rule predicate `IsEqualizingRule` (`\eqref{eqem}`,
   `\eqref{eqem2}`) and a concrete witness `equalizingRule` inhabiting `IsEqualizingRule` on any
   `AnomalySpace`.
3. Proposition 6.1 (both general and homogeneous-setup forms): when `K = 1`, `A` is a singleton,
   and `x_A + y_A < 1`, there is an event of positive `P_A`-probability on which the equalizing
   rule samples only the anomalous source forever, and when `l = 0, u = M`, the intersection,
   gap-intersection, and paper stopping rules fail to terminate for all positive thresholds.
4. The Section 6.2 exponential rate-change remark (`expRateProblem_equalizing_cond`,
   `expRateProblem_equalizing_nontermination`, and `expRateProblem_canonical_equalizing_witness`).

## Main declarations

* **Positive-drift random walk**: `posWalkEvent`, `posWalkEvent_def`, `mem_posWalkEvent_iff`,
  `measurableSet_posWalkEvent`, `prob_forall_pos_partialSum_pos`,
  `measure_posWalkEvent_inter_mem_step_one`, `pos_measure_posWalkEvent_inter_mem_step_one`.
* **Equalizing rule**: `equalizingScore`, `equalizingScore_def`,
  `equalizingScore_eq_abs_sub_cStar_of_homog`, `IsEqualizingRule`, `isEqualizingRule_def`,
  `equalizingRule`, `isEqualizingRule_equalizingRule`.
* **Proposition 6.1**: `one_lt_M_of_singleton_xOpt_add_yOpt_lt_one`,
  `equalizingRule_stays_on_singleton`, `intersectionStoppingRule_eq_top_of_const_sampling`,
  `giStoppingRule_eq_top_of_const_sampling`, `paperStoppingRule_eq_top_of_const_sampling`,
  `proposition_6_1_event`, `proposition_6_1`, `proposition_6_1_homogeneous`.
* **Exponential remark & non-vacuity**: `expRateProblem_equalizing_cond`,
  `expRateProblem_equalizing_nontermination`, `expRateProblem_canonical_equalizing_witness`.

## Source correspondence

* `arxiv.tex`:
  - Section 6.2 (lines 1060–1109): equations `\eqref{eqem}`, `\eqref{eqem2}`, `\eqref{event0}`,
    Proposition 6.1 (lines 1078–1097), and the Exponential Remark (lines 1100–1108).

## Formalization Notes

In the Section 6.2 Remark (`arxiv.tex`, line 1103,
`arXiv:2111.09989`), the displayed fraction for `\theta = I / J` has numerator and denominator
swapped; the true ratio is `(log λ + λ⁻¹ - 1) / (-log λ + λ - 1)` (as proved in
`Models.expRateProblem_klRatio`). Since `\theta > 0` for all `λ > 0, λ ≠ 1`, the equivalence
`x_A + y_A < 1 ↔ M > 2` and all conclusions of the Remark hold as stated.
-/

public section

namespace Papers.arxiv_2111_09989

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

attribute [local instance] AnomalyProblem.isProb_null AnomalyProblem.isProb_anom
/-! ### Positive-drift random walk and step-1 independence -/

section PositiveDriftWalk

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [mΩ : MeasurableSpace Ω]

private lemma exists_pos_measure_gt_of_integral_pos {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX_int : Integrable X μ) (hX_pos : 0 < ∫ ω, X ω ∂μ) :
    ∃ δ : ℝ, 0 < δ ∧ 0 < μ {ω | δ < X ω} := by
  by_contra h
  push Not at h
  have hzero : ∀ n : ℕ, μ {ω | (((n + 1 : ℕ) : ℝ))⁻¹ < X ω} = 0 := fun n ↦
    le_antisymm (h (((n + 1 : ℕ) : ℝ))⁻¹ (inv_pos.mpr (by positivity))) bot_le
  have hpos_eq : {ω | 0 < X ω} = ⋃ n : ℕ, {ω | (((n + 1 : ℕ) : ℝ))⁻¹ < X ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ (inv_pos.mpr (by positivity)).trans hn⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
    exact ⟨n, by simpa [one_div] using hn⟩
  have hnull : μ {ω | 0 < X ω} = 0 := by rw [hpos_eq]; exact measure_iUnion_null hzero
  have hae : ∀ᵐ ω ∂μ, X ω ≤ 0 := by
    rw [ae_iff]
    have hset : {ω | ¬ X ω ≤ 0} = {ω | 0 < X ω} := by ext ω; simp
    rw [hset]
    exact hnull
  have hle : ∫ ω, X ω ∂μ ≤ 0 := by
    calc ∫ ω, X ω ∂μ ≤ ∫ _ω, (0 : ℝ) ∂μ := integral_mono_ae hX_int (integrable_const 0) hae
      _ = 0 := by simp
  linarith

private lemma exists_bound_pos_measure_partialSum_gt {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} (hY_int : Integrable (Y 0) μ) (hY_indep : iIndepFun Y μ)
    (hY_ident : ∀ k, IdentDistrib (Y k) (Y 0) μ μ) (hY_pos : 0 < ∫ ω, Y 0 ω ∂μ) :
    ∃ B : ℕ, 0 < μ {ω | ∀ n : ℕ, -(B : ℝ) < ∑ k ∈ Finset.range (n + 1), Y k ω} := by
  have hslln := ProbabilityTheory.strong_law_ae_real Y hY_int
    (fun _ _ h ↦ hY_indep.indepFun h) hY_ident
  have hae_union : ∀ᵐ ω ∂μ,
      ω ∈ ⋃ B : ℕ, {ω' | ∀ n : ℕ, -(B : ℝ) < ∑ k ∈ Finset.range (n + 1), Y k ω'} := by
    filter_upwards [hslln] with ω hω
    have hev : ∀ᶠ n : ℕ in atTop, 0 < (∑ k ∈ Finset.range n, Y k ω) / (n : ℝ) :=
      hω.eventually (Ioi_mem_nhds hY_pos)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    let Mω : ℝ := ∑ n ∈ Finset.range N, |∑ k ∈ Finset.range (n + 1), Y k ω|
    obtain ⟨B, hB⟩ := exists_nat_gt Mω
    refine Set.mem_iUnion.mpr ⟨B, fun n ↦ ?_⟩
    by_cases hn : n < N
    · have hle : |∑ k ∈ Finset.range (n + 1), Y k ω| ≤ Mω := by
        dsimp only [Mω]
        exact Finset.single_le_sum
          (f := fun m ↦ |∑ k ∈ Finset.range (m + 1), Y k ω|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hn)
      have habs : |∑ k ∈ Finset.range (n + 1), Y k ω| < (B : ℝ) := hle.trans_lt hB
      linarith [(abs_lt.mp habs).1]
    · have hge : N ≤ n + 1 := by omega
      have hdiv : 0 < (∑ k ∈ Finset.range (n + 1), Y k ω) / ((n + 1 : ℕ) : ℝ) := hN (n + 1) hge
      have hpos_sum : 0 < ∑ k ∈ Finset.range (n + 1), Y k ω := by
        have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        exact (div_pos_iff_of_pos_right hn1).mp hdiv
      have hBnn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
      linarith
  have hcompl_zero :
      μ (⋃ B : ℕ, {ω' | ∀ n : ℕ, -(B : ℝ) < ∑ k ∈ Finset.range (n + 1), Y k ω'})ᶜ = 0 :=
    ae_iff.mp hae_union
  by_contra h
  push Not at h
  have hzero : ∀ B : ℕ,
      μ {ω' | ∀ n : ℕ, -(B : ℝ) < ∑ k ∈ Finset.range (n + 1), Y k ω'} = 0 := fun B ↦
    le_antisymm (h B) bot_le
  have hunion_zero :
      μ (⋃ B : ℕ, {ω' | ∀ n : ℕ, -(B : ℝ) < ∑ k ∈ Finset.range (n + 1), Y k ω'}) = 0 :=
    measure_iUnion_null hzero
  have huniv : μ (Set.univ : Set Ω) = 0 := by
    have hle := measure_union_le (μ := μ)
      (⋃ B : ℕ, {ω' | ∀ n : ℕ, -(B : ℝ) < ∑ k ∈ Finset.range (n + 1), Y k ω'})
      (⋃ B : ℕ, {ω' | ∀ n : ℕ, -(B : ℝ) < ∑ k ∈ Finset.range (n + 1), Y k ω'})ᶜ
    rw [Set.union_compl_self, hunion_zero, hcompl_zero, add_zero] at hle
    exact le_antisymm hle bot_le
  rw [measure_univ] at huniv
  exact one_ne_zero huniv

private lemma prob_forall_pos_partialSum_pos_iid {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ k, Measurable (Y k)) (hY_indep : iIndepFun Y μ)
    (hY_ident : ∀ k, IdentDistrib (Y k) (Y 0) μ μ) (hY_int : Integrable (Y 0) μ)
    (hY_pos : 0 < ∫ ω, Y 0 ω ∂μ) :
    0 < μ {ω | ∀ n : ℕ, 0 < ∑ k ∈ Finset.range (n + 1), Y k ω} := by
  obtain ⟨δ, hδ_pos, hδ_meas⟩ := exists_pos_measure_gt_of_integral_pos hY_int hY_pos
  obtain ⟨B, hB_meas⟩ := exists_bound_pos_measure_partialSum_gt hY_int hY_indep hY_ident hY_pos
  obtain ⟨m, hm⟩ := exists_nat_gt ((B : ℝ) / δ)
  have hmδ : (B : ℝ) < (m : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hm
  let E₁ : Set Ω := ⋂ k ∈ Finset.range m, {ω | δ < Y k ω}
  let E₂ : Set Ω := {ω | ∀ n : ℕ, -(B : ℝ) < ∑ k ∈ Finset.range (n + 1), Y (m + k) ω}
  have hsub : E₁ ∩ E₂ ⊆ {ω | ∀ n : ℕ, 0 < ∑ k ∈ Finset.range (n + 1), Y k ω} := by
    rintro ω ⟨hω₁, hω₂⟩ n
    simp only [E₁, Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq] at hω₁
    by_cases hn : n < m
    · have hsum : ∑ _k ∈ Finset.range (n + 1), δ < ∑ k ∈ Finset.range (n + 1), Y k ω :=
        Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ fun k hk ↦
          hω₁ k (by have := Finset.mem_range.mp hk; omega)
      have hpos_const : 0 < ∑ _k ∈ Finset.range (n + 1), δ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; positivity
      exact hpos_const.trans hsum
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hn)
      have hsplit : ∑ k ∈ Finset.range (m + r + 1), Y k ω =
          (∑ k ∈ Finset.range m, Y k ω) + ∑ k ∈ Finset.range (r + 1), Y (m + k) ω := by
        rw [Nat.add_assoc, Finset.sum_range_add]
      have hfirst : (m : ℝ) * δ ≤ ∑ k ∈ Finset.range m, Y k ω := by
        calc (m : ℝ) * δ = ∑ _k ∈ Finset.range m, δ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ k ∈ Finset.range m, Y k ω :=
              Finset.sum_le_sum fun k hk ↦ (hω₁ k (Finset.mem_range.mp hk)).le
      have hsecond : -(B : ℝ) < ∑ k ∈ Finset.range (r + 1), Y (m + k) ω := hω₂ r
      linarith
  have hE₁_m : MeasurableSet[TauCeti.Probability.blockSigma Y (Set.Iio m)] E₁ := by
    let _ : MeasurableSpace Ω := TauCeti.Probability.blockSigma Y (Set.Iio m)
    refine MeasurableSet.biInter (Finset.range m).countable_toSet fun k hk ↦ ?_
    have hk' : k ∈ Set.Iio m := Finset.mem_range.mp hk
    exact measurableSet_lt measurable_const
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Y) hk')
  have hE₂_m : MeasurableSet[TauCeti.Probability.blockSigma Y (Set.Ici m)] E₂ := by
    let _ : MeasurableSpace Ω := TauCeti.Probability.blockSigma Y (Set.Ici m)
    have hE₂_eq : E₂ = ⋂ n : ℕ, {ω | -(B : ℝ) < ∑ k ∈ Finset.range (n + 1), Y (m + k) ω} := by
      ext ω; simp [E₂]
    rw [hE₂_eq]
    refine MeasurableSet.iInter fun n ↦ measurableSet_lt measurable_const ?_
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := Y) (Nat.le_add_right m k)
  have hdisj : Disjoint (Set.Iio m) (Set.Ici m) := Set.Iio_disjoint_Ici le_rfl
  have hind := TauCeti.Probability.indep_blockSigma_of_disjoint hY_indep hY_meas hdisj
  have hinter_eq : μ (E₁ ∩ E₂) = μ E₁ * μ E₂ :=
    (Indep_iff _ _ _).mp hind E₁ E₂ hE₁_m hE₂_m
  have hE₁_pos : 0 < μ E₁ := by
    have hE₁_prod : μ E₁ = ∏ k ∈ Finset.range m, μ {ω | δ < Y k ω} :=
      hY_indep.meas_biInter fun k _ ↦
        ⟨Set.Ioi δ, measurableSet_Ioi, by ext ω; simp⟩
    have hE₁_const : ∏ k ∈ Finset.range m, μ {ω | δ < Y k ω} = (μ {ω | δ < Y 0 ω}) ^ m := by
      calc ∏ k ∈ Finset.range m, μ {ω | δ < Y k ω}
          = ∏ _k ∈ Finset.range m, μ {ω | δ < Y 0 ω} :=
            Finset.prod_congr rfl fun k _ ↦
              (hY_ident k).measure_mem_eq measurableSet_Ioi
        _ = (μ {ω | δ < Y 0 ω}) ^ m := by rw [Finset.prod_const, Finset.card_range]
    rw [hE₁_prod, hE₁_const]
    exact ENNReal.pow_pos hδ_meas m
  have hE₂_eq : μ E₂ = μ {ω | ∀ n : ℕ, -(B : ℝ) < ∑ k ∈ Finset.range (n + 1), Y k ω} := by
    let Sseq : Set (ℕ → ℝ) := {x | ∀ n : ℕ, -(B : ℝ) < ∑ k ∈ Finset.range (n + 1), x k}
    have hSseq_m : MeasurableSet Sseq := by
      have heq : Sseq = ⋂ n : ℕ, {x : ℕ → ℝ | -(B : ℝ) < ∑ k ∈ Finset.range (n + 1), x k} := by
        ext x; simp [Sseq]
      rw [heq]
      exact MeasurableSet.iInter fun n ↦ measurableSet_lt measurable_const
        (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k)
    have hmap_shift : μ.map (fun ω k ↦ Y (m + k) ω) = μ.map (fun ω k ↦ Y k ω) := by
      have hY_shift_indep : iIndepFun (fun k ↦ Y (m + k)) μ :=
        hY_indep.precomp (add_right_injective m)
      rw [hY_shift_indep.map_fun_eq_infinitePi_map (fun k ↦ hY_meas (m + k)),
        hY_indep.map_fun_eq_infinitePi_map hY_meas]
      congr 1 with k
      rw [(hY_ident (m + k)).map_eq, (hY_ident k).map_eq]
    have hm_shift : Measurable (fun ω k ↦ Y (m + k) ω) :=
      measurable_pi_iff.mpr fun k ↦ hY_meas (m + k)
    have hm_orig : Measurable (fun ω k ↦ Y k ω) :=
      measurable_pi_iff.mpr hY_meas
    change μ ((fun ω k ↦ Y (m + k) ω) ⁻¹' Sseq) = μ ((fun ω k ↦ Y k ω) ⁻¹' Sseq)
    rw [← Measure.map_apply hm_shift hSseq_m, ← Measure.map_apply hm_orig hSseq_m, hmap_shift]
  have hE₂_pos : 0 < μ E₂ := hE₂_eq.symm ▸ hB_meas
  have hprod_pos : 0 < μ (E₁ ∩ E₂) := by
    rw [hinter_eq]; exact ENNReal.mul_pos hE₁_pos.ne' hE₂_pos.ne'
  exact hprod_pos.trans_le (measure_mono hsub)

/-- The event `\Gamma` (`\eqref{event0}`) that the cumulative log-likelihood ratio random walk
of source `i` remains strictly positive at every time `n ≥ 1`. -/
def posWalkEvent (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω) (i : Fin prob.M) : Set Ω :=
  {ω | ∀ n : ℕ, 0 < ∑ m ∈ Finset.range (n + 1), prob.llrFun i (S.obs i (m + 1) ω)}

/-- Definitional unfolding of `posWalkEvent`. -/
theorem posWalkEvent_def (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω) (i : Fin prob.M) :
    posWalkEvent prob S i =
      {ω | ∀ n : ℕ, 0 < ∑ m ∈ Finset.range (n + 1), prob.llrFun i (S.obs i (m + 1) ω)} := by rfl

/-- Membership characterization for `posWalkEvent`. -/
@[simp]
theorem mem_posWalkEvent_iff (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω) (i : Fin prob.M)
    {ω : Ω} :
    ω ∈ posWalkEvent prob S i ↔
      ∀ n : ℕ, 0 < ∑ m ∈ Finset.range (n + 1), prob.llrFun i (S.obs i (m + 1) ω) := by rfl

/-- `posWalkEvent prob S i` is measurable. -/
theorem measurableSet_posWalkEvent (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (i : Fin prob.M) : MeasurableSet (posWalkEvent prob S i) := by
  have heq : posWalkEvent prob S i =
      ⋂ n : ℕ, {ω | 0 < ∑ m ∈ Finset.range (n + 1), prob.llrFun i (S.obs i (m + 1) ω)} := by
    ext ω; simp [posWalkEvent_def]
  rw [heq]
  exact MeasurableSet.iInter fun n ↦ measurableSet_lt measurable_const <|
    Finset.measurable_sum _ fun m _ ↦ (prob.measurable_llrFun i).comp (S.measurable_obs i (m + 1))

/-- Under any admissible `P_A` with `i ∈ A`, the positive-drift LLR random walk of source `i`
stays strictly positive for all time with strictly positive probability (`\eqref{event0}`). -/
theorem prob_forall_pos_partialSum_pos (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {i : Fin prob.M} (hi : i ∈ A) :
    0 < (S.meas A) (posWalkEvent prob S i) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  let Y : ℕ → Ω → ℝ := fun k ω ↦ prob.llrFun i (S.obs i (k + 1) ω)
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦
    (prob.measurable_llrFun i).comp (S.measurable_obs i (k + 1))
  have hY_indep : iIndepFun Y (S.meas A) := by
    let g : (Fin (prob.M + 1) → ℝ) × (Fin prob.M → 𝕊) → ℝ := fun p ↦ prob.llrFun i (p.2 i)
    have hg : Measurable g :=
      (prob.measurable_llrFun i).comp ((measurable_pi_apply i).comp measurable_snd)
    have hcomp := (S.indep_time A hA).comp (fun _ ↦ g) (fun _ ↦ hg)
    exact hcomp.precomp Nat.succ_injective
  have hY_law : ∀ k, (S.meas A).map (Y k) = (prob.anomMeasure i).map (prob.llrFun i) := fun k ↦ by
    change (S.meas A).map (prob.llrFun i ∘ S.obs i (k + 1)) = _
    rw [← Measure.map_map (prob.measurable_llrFun i) (S.measurable_obs i (k + 1)),
      S.law_obs A hA i (k + 1), ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
  have hY_ident : ∀ k, IdentDistrib (Y k) (Y 0) (S.meas A) (S.meas A) := fun k ↦
    ⟨(hY_meas k).aemeasurable, (hY_meas 0).aemeasurable, by rw [hY_law k, hY_law 0]⟩
  have hY_int : Integrable (Y 0) (S.meas A) := integrable_llrFun_obs prob S hA i 1
  have hY_pos : 0 < ∫ ω, Y 0 ω ∂(S.meas A) := by
    rw [show ∫ ω, Y 0 ω ∂(S.meas A) = prob.anomKL i from
      (integral_llrFun_obs prob S hA i 1).trans (llrDrift_of_mem prob hi)]
    exact prob.anomKL_pos i
  exact prob_forall_pos_partialSum_pos_iid hY_meas hY_indep hY_ident hY_int hY_pos

omit mΩ in
private lemma comap_pi_eq_iSup' {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (f : Ω → ∀ i, α i) : MeasurableSpace.comap f inferInstance =
      ⨆ i, MeasurableSpace.comap (fun ω ↦ f ω i) inferInstance := by
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp, Function.comp_def]

omit mΩ in
private lemma comap_prodMk_eq_sup' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : Ω → α) (g : Ω → β) : MeasurableSpace.comap (fun ω ↦ (f ω, g ω)) inferInstance =
      MeasurableSpace.comap f inferInstance ⊔ MeasurableSpace.comap g inferInstance := by
  change MeasurableSpace.comap (fun ω ↦ (f ω, g ω))
      (MeasurableSpace.comap Prod.fst inferInstance ⊔
        MeasurableSpace.comap Prod.snd inferInstance) = _
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]; rfl

omit mΩ in
private lemma generateFrom_inter_eq_sup' {m₁ m₂ : MeasurableSpace Ω} :
    m₁ ⊔ m₂ = MeasurableSpace.generateFrom
      {s | ∃ s₁ s₂, MeasurableSet[m₁] s₁ ∧ MeasurableSet[m₂] s₂ ∧ s = s₁ ∩ s₂} := by
  refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
  · exact fun s hs ↦ MeasurableSpace.measurableSet_generateFrom
      ⟨s, Set.univ, hs, MeasurableSet.univ, (Set.inter_univ s).symm⟩
  · exact fun s hs ↦ MeasurableSpace.measurableSet_generateFrom
      ⟨Set.univ, s, MeasurableSet.univ, hs, (Set.univ_inter s).symm⟩
  · rintro _ ⟨s₁, s₂, hs₁, hs₂, rfl⟩
    exact ((le_sup_left : m₁ ≤ m₁ ⊔ m₂) _ hs₁).inter ((le_sup_right : m₂ ≤ m₁ ⊔ m₂) _ hs₂)

private lemma indep_sup_left_of_indep_sup' {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {m₁ m₂ m₃ : MeasurableSpace Ω} (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hm₃ : m₃ ≤ mΩ)
    (h₁₂₃ : Indep m₁ (m₂ ⊔ m₃) μ) (h₂₃ : Indep m₂ m₃ μ) : Indep (m₁ ⊔ m₂) m₃ μ := by
  refine @IndepSets.indep Ω (m₁ ⊔ m₂) m₃ mΩ μ _ _ {u | MeasurableSet[m₃] u} (sup_le hm₁ hm₂) hm₃
    (by rintro _ ⟨s₁, s₂, hs₁, hs₂, rfl⟩ _ ⟨t₁, t₂, ht₁, ht₂, rfl⟩ _
        exact ⟨s₁ ∩ t₁, s₂ ∩ t₂, hs₁.inter ht₁, hs₂.inter ht₂, Set.inter_inter_inter_comm ..⟩)
    (fun _ hs _ ht _ ↦ hs.inter ht) generateFrom_inter_eq_sup'
    MeasurableSpace.generateFrom_measurableSet.symm ?_
  rw [IndepSets_iff]; rintro _ t ⟨s₁, s₂, hs₁, hs₂, rfl⟩ ht
  have h1 := (Indep_iff _ _ _).mp h₁₂₃ s₁ (s₂ ∩ t) hs₁
    (((le_sup_left : m₂ ≤ m₂ ⊔ m₃) _ hs₂).inter ((le_sup_right : m₃ ≤ m₂ ⊔ m₃) _ ht))
  have h2 := (Indep_iff _ _ _).mp h₂₃ s₂ t hs₂ ht
  have h3 := (Indep_iff _ _ _).mp h₁₂₃ s₁ s₂ hs₁ ((le_sup_left : m₂ ≤ m₂ ⊔ m₃) _ hs₂)
  rw [Set.inter_assoc, h1, h2, ← mul_assoc, ← h3]

/-- For any valid sampling rule `R`, the random-walk event `posWalkEvent prob S i` is independent
of the initial sampling event `{ω | i ∈ R 1 ω}` under every admissible `P_A`. -/
theorem measure_posWalkEvent_inter_mem_step_one (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) (i : Fin prob.M) :
    (S.meas A) (posWalkEvent prob S i ∩ {ω | i ∈ R 1 ω}) =
      (S.meas A) (posWalkEvent prob S i) * (S.meas A) {ω | i ∈ R 1 ω} := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  let step : ℕ → Ω → (Fin (prob.M + 1) → ℝ) × (Fin prob.M → 𝕊) :=
    fun m ω ↦ (fun k ↦ S.rand m k ω, fun j ↦ S.obs j m ω)
  have hstep_meas : ∀ m, Measurable (step m) := fun m ↦
    (measurable_pi_iff.mpr fun k ↦ S.measurable_rand m k).prodMk
      (measurable_pi_iff.mpr fun j ↦ S.measurable_obs j m)
  have hmZ0_le : samplingSigma prob S R 0 ≤ mΩ := samplingSigma_le prob S hR 0
  have hmZ1_le : MeasurableSpace.comap (fun ω k ↦ S.rand 1 k ω) inferInstance ≤ mΩ :=
    (measurable_pi_iff.mpr fun k ↦ S.measurable_rand 1 k).comap_le
  have hmX1_le : MeasurableSpace.comap (fun ω j ↦ S.obs j 1 ω) inferInstance ≤ mΩ :=
    (measurable_pi_iff.mpr fun j ↦ S.measurable_obs j 1).comap_le
  have hmFut_le : TauCeti.Probability.blockSigma step (Set.Ici 2) ≤ mΩ :=
    TauCeti.Probability.blockSigma_le (Set.Ici 2) (fun m _ ↦ hstep_meas m)
  have hmZ0_block : samplingSigma prob S R 0 ≤ TauCeti.Probability.blockSigma step {0} := by
    rw [samplingSigma_zero]
    exact iSup_le fun k ↦ ((measurable_pi_apply k).comp (measurable_fst.comp
      (TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := step) (Set.mem_singleton 0)))).comap_le
  have hm1_block :
      MeasurableSpace.comap (fun ω k ↦ S.rand 1 k ω) inferInstance ⊔
        MeasurableSpace.comap (fun ω j ↦ S.obs j 1 ω) inferInstance =
      TauCeti.Probability.blockSigma step {1} := by
    rw [← comap_prodMk_eq_sup', TauCeti.Probability.blockSigma_def]; simp [step]
  have hind_0_1 :
      Indep (samplingSigma prob S R 0)
        (MeasurableSpace.comap (fun ω k ↦ S.rand 1 k ω) inferInstance ⊔
          MeasurableSpace.comap (fun ω j ↦ S.obs j 1 ω) inferInstance) (S.meas A) := by
    rw [hm1_block]
    exact indep_of_indep_of_le_left
      (TauCeti.Probability.indep_blockSigma_of_disjoint (S.indep_time A hA) hstep_meas
        (Set.disjoint_singleton.mpr (by decide : (0 : ℕ) ≠ 1))) hmZ0_block
  have hind_Z1_X1 :
      Indep (MeasurableSpace.comap (fun ω k ↦ S.rand 1 k ω) inferInstance)
        (MeasurableSpace.comap (fun ω j ↦ S.obs j 1 ω) inferInstance) (S.meas A) :=
    (IndepFun_iff_Indep _ _ _).mp (S.indepFun_rand_obs hA 1)
  have hind_pre0_X1 :
      Indep (samplingSigma prob S R 0 ⊔
          MeasurableSpace.comap (fun ω k ↦ S.rand 1 k ω) inferInstance)
        (MeasurableSpace.comap (fun ω j ↦ S.obs j 1 ω) inferInstance) (S.meas A) :=
    indep_sup_left_of_indep_sup' hmZ0_le hmZ1_le hmX1_le hind_0_1 hind_Z1_X1
  have hm01_le :
      MeasurableSpace.comap (fun ω j ↦ S.obs j 1 ω) inferInstance ⊔
        (samplingSigma prob S R 0 ⊔
          MeasurableSpace.comap (fun ω k ↦ S.rand 1 k ω) inferInstance) ≤
      TauCeti.Probability.blockSigma step ({0, 1} : Set ℕ) := by
    refine sup_le ?_ (sup_le ?_ ?_)
    · exact le_sup_right.trans (hm1_block.trans_le
        (TauCeti.Probability.blockSigma_mono (by simp)))
    · exact hmZ0_block.trans (TauCeti.Probability.blockSigma_mono (by simp))
    · exact le_sup_left.trans (hm1_block.trans_le
        (TauCeti.Probability.blockSigma_mono (by simp)))
  have hdisj_fut : Disjoint (Set.Ici (2 : ℕ)) ({0, 1} : Set ℕ) :=
    Set.disjoint_left.mpr fun x hx h01 ↦ by
      simp only [Set.mem_Ici] at hx
      rcases h01 with rfl | rfl <;> omega
  have hind_fut_all :
      Indep (TauCeti.Probability.blockSigma step (Set.Ici 2))
        (MeasurableSpace.comap (fun ω j ↦ S.obs j 1 ω) inferInstance ⊔
          (samplingSigma prob S R 0 ⊔
            MeasurableSpace.comap (fun ω k ↦ S.rand 1 k ω) inferInstance)) (S.meas A) :=
    indep_of_indep_of_le_right
      (TauCeti.Probability.indep_blockSigma_of_disjoint (S.indep_time A hA) hstep_meas hdisj_fut)
      hm01_le
  have hind_obs_pre0 :
      Indep (TauCeti.Probability.blockSigma step (Set.Ici 2) ⊔
          MeasurableSpace.comap (fun ω j ↦ S.obs j 1 ω) inferInstance)
        (samplingSigma prob S R 0 ⊔
          MeasurableSpace.comap (fun ω k ↦ S.rand 1 k ω) inferInstance) (S.meas A) :=
    indep_sup_left_of_indep_sup' hmFut_le hmX1_le (sup_le hmZ0_le hmZ1_le)
      hind_fut_all hind_pre0_X1.symm
  have hpre0_eq :
      preObsSigma prob S R 0 =
        samplingSigma prob S R 0 ⊔
          MeasurableSpace.comap (fun ω k ↦ S.rand 1 k ω) inferInstance := by
    rw [preObsSigma_def, ← comap_pi_eq_iSup' (fun ω k ↦ S.rand 1 k ω)]
  have hmem_m :
      MeasurableSet[samplingSigma prob S R 0 ⊔
        MeasurableSpace.comap (fun ω k ↦ S.rand 1 k ω) inferInstance] {ω | i ∈ R 1 ω} :=
    hpre0_eq ▸ hR.measurableSet_mem 0 i
  have hwalk_m :
      MeasurableSet[TauCeti.Probability.blockSigma step (Set.Ici 2) ⊔
        MeasurableSpace.comap (fun ω j ↦ S.obs j 1 ω) inferInstance]
        (posWalkEvent prob S i) := by
    have hobs_m : ∀ m : ℕ,
        Measurable[TauCeti.Probability.blockSigma step (Set.Ici 2) ⊔
          MeasurableSpace.comap (fun ω j ↦ S.obs j 1 ω) inferInstance] (S.obs i (m + 1)) := by
      intro m
      cases m with
      | zero =>
        have h1 : Measurable[MeasurableSpace.comap (fun ω j ↦ S.obs j 1 ω) inferInstance]
            (fun ω j ↦ S.obs j 1 ω) := Measurable.of_comap_le le_rfl
        exact ((measurable_pi_apply i).comp h1).mono le_sup_right le_rfl
      | succ m =>
        have hstep_m : Measurable[TauCeti.Probability.blockSigma step (Set.Ici 2)] (step (m + 2)) :=
          TauCeti.Probability.measurable_blockSigma_of_mem (Z := step)
            (Set.mem_Ici.mpr (Nat.le_add_left 2 m))
        exact ((measurable_pi_apply i).comp (measurable_snd.comp hstep_m)).mono le_sup_left le_rfl
    have heq : posWalkEvent prob S i =
        ⋂ n : ℕ, {ω | 0 < ∑ m ∈ Finset.range (n + 1), prob.llrFun i (S.obs i (m + 1) ω)} := by
      ext ω; simp
    rw [heq]
    let _ : MeasurableSpace Ω :=
      TauCeti.Probability.blockSigma step (Set.Ici 2) ⊔
        MeasurableSpace.comap (fun ω j ↦ S.obs j 1 ω) inferInstance
    exact MeasurableSet.iInter fun n ↦ measurableSet_lt measurable_const <|
      Finset.measurable_sum _ fun m _ ↦ (prob.measurable_llrFun i).comp (hobs_m m)
  exact (Indep_iff _ _ _).mp hind_obs_pre0 _ _ hwalk_m hmem_m

/-- If `i ∈ A` and source `i` has positive initial sampling probability under `P_A`, then
`posWalkEvent prob S i ∩ {ω | i ∈ R 1 ω}` has strictly positive `P_A`-probability. -/
theorem pos_measure_posWalkEvent_inter_mem_step_one (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {i : Fin prob.M} (hi : i ∈ A)
    (hinit : 0 < (S.meas A) {ω | i ∈ R 1 ω}) :
    0 < (S.meas A) (posWalkEvent prob S i ∩ {ω | i ∈ R 1 ω}) := by
  rw [measure_posWalkEvent_inter_mem_step_one prob S hR hA i]
  exact ENNReal.mul_pos (prob_forall_pos_partialSum_pos prob S hA hi).ne' hinit.ne'

end PositiveDriftWalk

/-! ### Equalizing sampling rule (`\eqref{eqem}`–`\eqref{eqem2}`) -/

section EqualizingRuleDef

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

/-- Distance `|\pi_i^R(n) - x_{\Delta_n^R}|` (for `i ∈ \Delta_n^R`) or
`|\pi_i^R(n) - y_{\Delta_n^R}|` (for `i ∉ \Delta_n^R`) maximized by the equalizing rule
`\eqref{eqem}`. -/
noncomputable def equalizingScore (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (r K : ℝ) (n : ℕ) (ω : Ω) (i : Fin prob.M) : ℝ :=
  let D := paperDecisionRule prob S R n ω
  if i ∈ D then |sampleFreq R i n ω - xOpt prob.l prob.u prob.anomKL prob.nullKL D r K|
  else |sampleFreq R i n ω - yOpt prob.l prob.u prob.anomKL prob.nullKL D r K|

/-- Definitional unfolding of `equalizingScore`. -/
theorem equalizingScore_def (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (r K : ℝ) (n : ℕ) (ω : Ω) (i : Fin prob.M) :
    equalizingScore prob S R r K n ω i =
      let D := paperDecisionRule prob S R n ω
      if i ∈ D then |sampleFreq R i n ω - xOpt prob.l prob.u prob.anomKL prob.nullKL D r K|
      else |sampleFreq R i n ω - yOpt prob.l prob.u prob.anomKL prob.nullKL D r K| := by rfl

/-- In the homogeneous setup (`I_i = I`, `J_i = J`), `equalizingScore` is the absolute difference
between the empirical sampling frequency `\pi_i^R(n)` and the optimal target
`c_i^*(\Delta_n^R)`. -/
theorem equalizingScore_eq_abs_sub_cStar_of_homog (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) (R : ℕ → Ω → Finset (Fin prob.M)) {I J : ℝ}
    (hhom : ∀ i : Fin prob.M, prob.anomKL i = I ∧ prob.nullKL i = J) (r K : ℝ) (n : ℕ) (ω : Ω)
    (i : Fin prob.M) :
    equalizingScore prob S R r K n ω i =
      |sampleFreq R i n ω -
        cStar prob.l prob.u prob.anomKL prob.nullKL (paperDecisionRule prob S R n ω) r K i| := by
  have hI : prob.anomKL = fun _ ↦ I := funext fun j ↦ (hhom j).1
  have hJ : prob.nullKL = fun _ ↦ J := funext fun j ↦ (hhom j).2
  have hIpos : 0 < I := (hhom i).1 ▸ prob.anomKL_pos i
  have hJpos : 0 < J := (hhom i).2 ▸ prob.nullKL_pos i
  rw [equalizingScore_def, cStar_def]
  set D := paperDecisionRule prob S R n ω
  by_cases hi : i ∈ D
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, ite_eq_left_iff.mpr fun h ↦ absurd hi h, hI]
    rw [minAnomKL_const I ⟨i, hi⟩, mul_div_cancel_right₀ _ hIpos.ne']
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, ite_eq_right_iff.mpr fun h ↦ absurd h hi, hJ]
    rw [minNullKL_const J ⟨i, Finset.mem_compl.mpr hi⟩, mul_div_cancel_right₀ _ hJpos.ne']

/-- A single-source sampling rule `R` satisfies the equalizing-rule specification
`\eqref{eqem}`–`\eqref{eqem2}` for parameters `(r, K)` if `R` is a valid sampling rule selecting
exactly one source per step, maximizing `equalizingScore` for every `n ≥ 1`, and assigning
strictly positive initial sampling probability to every source under every admissible `P_A`. -/
def IsEqualizingRule (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (r K : ℝ) : Prop :=
  IsSamplingRule prob S R ∧
    (∀ n ω, (R (n + 1) ω).card = 1) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ ω k, k ∈ R (n + 1) ω →
      ∀ j : Fin prob.M, equalizingScore prob S R r K n ω j ≤ equalizingScore prob S R r K n ω k) ∧
    (∀ A ∈ prob.admissibleSets, ∀ i : Fin prob.M, 0 < (S.meas A) {ω | i ∈ R 1 ω})

/-- Definitional unfolding of `IsEqualizingRule`. -/
theorem isEqualizingRule_def (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (r K : ℝ) :
    IsEqualizingRule prob S R r K =
      (IsSamplingRule prob S R ∧
        (∀ n ω, (R (n + 1) ω).card = 1) ∧
        (∀ n : ℕ, 1 ≤ n → ∀ ω k, k ∈ R (n + 1) ω →
          ∀ j : Fin prob.M,
            equalizingScore prob S R r K n ω j ≤ equalizingScore prob S R r K n ω k) ∧
        (∀ A ∈ prob.admissibleSets, ∀ i : Fin prob.M,
          0 < (S.meas A) {ω | i ∈ R 1 ω})) := by rfl

private noncomputable def initUniformIdx (M : ℕ) (hM : 0 < M) (z : ℝ) : Fin M :=
  ⟨min (Nat.floor (z * (M : ℝ))) (M - 1), by omega⟩

private lemma measurable_natFloor_real : Measurable (Nat.floor : ℝ → ℕ) := by
  refine measurable_to_countable' fun k ↦ ?_
  cases k with
  | zero =>
    have heq : (Nat.floor : ℝ → ℕ) ⁻¹' {0} = Set.Iio 1 := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Iio, Nat.floor_eq_zero]
    rw [heq]; exact measurableSet_Iio
  | succ k =>
    have heq : (Nat.floor : ℝ → ℕ) ⁻¹' {k + 1} = Set.Ico ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
      refine ⟨fun hx ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
      · have hnn : 0 ≤ x := by
          by_contra hlt
          have h0 : Nat.floor x = 0 := Nat.floor_of_nonpos (not_le.mp hlt).le
          omega
        have h := (Nat.floor_eq_iff hnn).mp hx
        exact ⟨h.1, by have h2 := h.2; push_cast at h2 ⊢; linarith⟩
      · have hnn : 0 ≤ x := (Nat.cast_nonneg _).trans h1
        exact (Nat.floor_eq_iff hnn).mpr ⟨h1, by push_cast at h2 ⊢; linarith⟩
    rw [heq]; exact measurableSet_Ico

private lemma measurable_initUniformIdx (M : ℕ) (hM : 0 < M) :
    Measurable (initUniformIdx M hM) := by
  have h1 : Measurable fun z : ℝ ↦ Nat.floor (z * (M : ℝ)) :=
    measurable_natFloor_real.comp (measurable_id.mul_const (M : ℝ))
  have h2 : Measurable (fun n : ℕ ↦ (⟨min n (M - 1), by omega⟩ : Fin M)) :=
    Measurable.of_discrete
  exact h2.comp h1

private lemma initUniformIdx_eq_of_mem_Ioo {M : ℕ} (hM : 0 < M) (i : Fin M) {z : ℝ}
    (hz1 : (i.val : ℝ) / (M : ℝ) < z) (hz2 : z < ((i.val + 1 : ℕ) : ℝ) / (M : ℝ)) :
    initUniformIdx M hM z = i := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hlo : (i.val : ℝ) ≤ z * (M : ℝ) := ((div_lt_iff₀ hMpos).mp hz1).le
  have hhi : z * (M : ℝ) < ((i.val + 1 : ℕ) : ℝ) := (lt_div_iff₀ hMpos).mp hz2
  have hfl : Nat.floor (z * (M : ℝ)) = i.val :=
    (Nat.floor_eq_iff ((Nat.cast_nonneg i.val).trans hlo)).mpr ⟨hlo, by
      simpa [Nat.cast_add, Nat.cast_one] using hhi⟩
  ext
  simp only [initUniformIdx, hfl]
  exact min_eq_left (by omega)

/-- Concrete canonical equalizing sampling rule: chooses the initial source uniformly using the
step-`0` randomizer `Z_0(0)` and thereafter selects the first maximizer of `equalizingScore` via
`orderPerm`. -/
noncomputable def equalizingRule (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω) (r K : ℝ) :
    ℕ → Ω → Finset (Fin prob.M)
  | 0 => fun _ ↦ ∅
  | 1 => fun ω ↦ {initUniformIdx prob.M prob.pos_M (S.rand 0 0 ω)}
  | n + 2 =>
    let Rprev : ℕ → Ω → Finset (Fin prob.M) := fun m ↦
      if _ : m < n + 2 then equalizingRule prob S r K m else fun _ ↦ ∅
    fun ω ↦ {orderPerm (equalizingScore prob S Rprev r K (n + 1) ω) ⟨0, prob.pos_M⟩}

private lemma equalizingScore_congr_le {prob : AnomalyProblem 𝕊} {S : AnomalySpace prob Ω}
    {R₁ R₂ : ℕ → Ω → Finset (Fin prob.M)} {r K : ℝ} {n : ℕ} {ω : Ω}
    (h : ∀ m, 1 ≤ m → m ≤ n → R₁ m ω = R₂ m ω) :
    equalizingScore prob S R₁ r K n ω = equalizingScore prob S R₂ r K n ω := by
  have hllr : ∀ i, localLLR prob S R₁ i n ω = localLLR prob S R₂ i n ω := fun i ↦ by
    rw [localLLR_def, localLLR_def]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
    rw [h m hm1 hmn]
  have hdec : paperDecisionRule prob S R₁ n ω = paperDecisionRule prob S R₂ n ω := by
    rw [paperDecisionRule_def, paperDecisionRule_def]; simp_rw [hllr]
  have hfreq : ∀ i, sampleFreq R₁ i n ω = sampleFreq R₂ i n ω := fun i ↦ by
    rw [sampleFreq_def, sampleFreq_def, sampleCount_def, sampleCount_def]
    congr 2
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
    rw [h m hm1 hmn]
  ext i
  rw [equalizingScore_def, equalizingScore_def, hdec, hfreq i]

private lemma equalizingRule_succ_succ (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (r K : ℝ) (n : ℕ) (ω : Ω) :
    equalizingRule prob S r K (n + 2) ω =
      {orderPerm (equalizingScore prob S (equalizingRule prob S r K) r K (n + 1) ω)
        ⟨0, prob.pos_M⟩} := by
  rw [equalizingRule]
  dsimp only
  have hsc :
      equalizingScore prob S
          (fun m ↦ if _ : m < n + 2 then equalizingRule prob S r K m else fun _ ↦ ∅)
          r K (n + 1) ω =
        equalizingScore prob S (equalizingRule prob S r K) r K (n + 1) ω :=
    equalizingScore_congr_le (n := n + 1) fun m _ hmn ↦ by
      split_ifs with hlt
      · rfl
      · omega
  rw [hsc]

/-- `equalizingRule prob S r K` satisfies `IsEqualizingRule prob S _ r K` on any `AnomalySpace`,
establishing that `IsEqualizingRule` is always inhabited. -/
theorem isEqualizingRule_equalizingRule (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (r K : ℝ) : IsEqualizingRule prob S (equalizingRule prob S r K) r K := by
  let R := equalizingRule prob S r K
  have hmeas_upto : ∀ n : ℕ, ∀ k ≤ n, Measurable[preObsSigma prob S R k] (R (k + 1)) := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      have hrand : Measurable[samplingSigma prob S R 0] (S.rand 0 0) :=
        measurable_samplingSigma_rand prob S R le_rfl 0
      have hidx : Measurable[samplingSigma prob S R 0]
          (fun ω ↦ ({initUniformIdx prob.M prob.pos_M (S.rand 0 0 ω)} : Finset (Fin prob.M))) :=
        (Measurable.of_discrete (f := fun i : Fin prob.M ↦ ({i} : Finset (Fin prob.M)))).comp
          ((measurable_initUniformIdx prob.M prob.pos_M).comp hrand)
      have hR1 : R 1 = fun ω ↦ {initUniformIdx prob.M prob.pos_M (S.rand 0 0 ω)} := by
        dsimp only [R]; rw [equalizingRule]
      simpa only [Nat.zero_add, hR1] using
        hidx.mono (samplingSigma_le_preObsSigma prob S R 0) le_rfl
    | succ n ih =>
      intro k hk
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · exact ih k (Nat.lt_succ_iff.mp hlt)
      · have hR_m : ∀ m, 1 ≤ m → m ≤ n + 1 → Measurable[samplingSigma prob S R (n + 1)] (R m) := by
          intro m hm1 hmn
          obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm1
          have hm'_le : m' ≤ n := by omega
          exact (ih m' hm'_le).mono
            ((preObsSigma_le_samplingSigma_succ prob S R m').trans
              (samplingSigma_mono prob S R hmn)) le_rfl
        have hfreq_m : ∀ i : Fin prob.M,
            Measurable[samplingSigma prob S R (n + 1)] (sampleFreq R i (n + 1)) := fun i ↦ by
          have hcnt : Measurable[samplingSigma prob S R (n + 1)] (sampleCount R i (n + 1)) := by
            let _ : MeasurableSpace Ω := samplingSigma prob S R (n + 1)
            rw [show sampleCount R i (n + 1) = fun ω ↦ ∑ m ∈ Finset.Icc 1 (n + 1),
                if i ∈ R m ω then 1 else 0 from funext fun ω ↦ sampleCount_def R i (n + 1) ω]
            refine Finset.measurable_sum _ fun m hm ↦ ?_
            obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
            exact (Measurable.of_discrete (f := fun B : Finset (Fin prob.M) ↦
              if i ∈ B then (1 : ℕ) else 0)).comp (hR_m m hm1 hmn)
          let _ : MeasurableSpace Ω := samplingSigma prob S R (n + 1)
          rw [show sampleFreq R i (n + 1) = fun ω ↦ (sampleCount R i (n + 1) ω : ℝ) / (n + 1 : ℕ)
              from funext fun ω ↦ sampleFreq_def R i (n + 1) ω]
          exact ((Measurable.of_discrete (f := fun c : ℕ ↦ (c : ℝ))).comp hcnt).div_const _
        have hscore_m : ∀ i : Fin prob.M,
            Measurable[samplingSigma prob S R (n + 1)]
              (fun ω ↦ equalizingScore prob S R r K (n + 1) ω i) := fun i ↦ by
          let f : ℝ × Finset (Fin prob.M) → ℝ := fun p ↦
            if i ∈ p.2 then |p.1 - xOpt prob.l prob.u prob.anomKL prob.nullKL p.2 r K|
            else |p.1 - yOpt prob.l prob.u prob.anomKL prob.nullKL p.2 r K|
          have hf_m : Measurable f := by
            refine Measurable.ite ?_ ?_ ?_
            · exact measurable_snd (MeasurableSet.of_discrete (s := {D | i ∈ D}))
            · exact continuous_abs.measurable.comp (measurable_fst.sub
                ((Measurable.of_discrete (f := fun D ↦
                  xOpt prob.l prob.u prob.anomKL prob.nullKL D r K)).comp measurable_snd))
            · exact continuous_abs.measurable.comp (measurable_fst.sub
                ((Measurable.of_discrete (f := fun D ↦
                  yOpt prob.l prob.u prob.anomKL prob.nullKL D r K)).comp measurable_snd))
          have hpair : Measurable[samplingSigma prob S R (n + 1)]
              (fun ω ↦ (sampleFreq R i (n + 1) ω, paperDecisionRule prob S R (n + 1) ω)) :=
            (hfreq_m i).prodMk (measurable_paperDecisionRule prob S R (n + 1))
          have hcomp : (fun ω ↦ equalizingScore prob S R r K (n + 1) ω i) =
              f ∘ fun ω ↦ (sampleFreq R i (n + 1) ω, paperDecisionRule prob S R (n + 1) ω) :=
            funext fun ω ↦ equalizingScore_def prob S R r K (n + 1) ω i
          rw [hcomp]
          exact hf_m.comp hpair
        have hstep_m : Measurable[samplingSigma prob S R (n + 1)] (R (n + 2)) := by
          have hEq : R (n + 2) = fun ω ↦
              ({orderPerm (equalizingScore prob S R r K (n + 1) ω) ⟨0, prob.pos_M⟩} :
                Finset (Fin prob.M)) :=
            funext fun ω ↦ equalizingRule_succ_succ prob S r K n ω
          rw [hEq]
          exact (Measurable.of_discrete
            (f := fun i : Fin prob.M ↦ ({i} : Finset (Fin prob.M)))).comp
            (measurable_orderPerm_apply hscore_m ⟨0, prob.pos_M⟩)
        exact hstep_m.mono (samplingSigma_le_preObsSigma prob S R (n + 1)) le_rfl
  refine ⟨fun n ↦ hmeas_upto n n le_rfl, fun n ω ↦ ?_, fun n hn ω k hk j ↦ ?_, fun A hA i ↦ ?_⟩
  · cases n with
    | zero => simp [equalizingRule]
    | succ n =>
      rw [show equalizingRule prob S r K (n + 1 + 1) ω = _ from
        equalizingRule_succ_succ prob S r K n ω]
      simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show equalizingRule prob S r K (m + 1 + 1) ω = _ from
      equalizingRule_succ_succ prob S r K m ω, Finset.mem_singleton] at hk
    subst hk
    have hle : (⟨0, prob.pos_M⟩ : Fin prob.M) ≤
        (orderPerm (equalizingScore prob S R r K (m + 1) ω)).symm j :=
      Fin.zero_le _
    simpa [Function.comp_def] using
      orderPerm_antitone (equalizingScore prob S R r K (m + 1) ω) hle
  · have hMpos : (0 : ℝ) < (prob.M : ℝ) := by exact_mod_cast prob.pos_M
    let a : ℝ := (i.val : ℝ) / (prob.M : ℝ)
    let b : ℝ := ((i.val + 1 : ℕ) : ℝ) / (prob.M : ℝ)
    have hab : a < b := by
      have hlt : (i.val : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self i.val
      exact div_lt_div_of_pos_right hlt hMpos
    have ha0 : 0 ≤ a := by positivity
    have hb1 : b ≤ 1 := by
      rw [div_le_one hMpos]
      exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hsub : (S.rand 0 0) ⁻¹' Set.Ioo a b ⊆ {ω | i ∈ R 1 ω} := by
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_Ioo] at hω
      simp only [Set.mem_ofPred_eq, R, equalizingRule, Finset.mem_singleton]
      exact (initUniformIdx_eq_of_mem_Ioo prob.pos_M i hω.1 hω.2).symm
    have hvol : 0 < (S.meas A) ((S.rand 0 0) ⁻¹' Set.Ioo a b) := by
      rw [← Measure.map_apply (S.measurable_rand 0 0) measurableSet_Ioo,
        S.law_rand A hA 0 0, uniformUnitMeasure_def, Measure.restrict_apply measurableSet_Ioo]
      have hinter : Set.Ioo a b ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo a b :=
        Set.inter_eq_left.mpr fun x hx ↦ ⟨ha0.trans_lt hx.1, hx.2.trans_le hb1⟩
      rw [hinter, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    exact hvol.trans_le (measure_mono hsub)

end EqualizingRuleDef

/-! ### Proposition 6.1: Single-source lock-in and failure to terminate -/

section Proposition61

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

/-- If `A` is a singleton and `x_A + y_A < 1` at budget `K = 1`, then there are at least two
sources (`1 < prob.M`). -/
theorem one_lt_M_of_singleton_xOpt_add_yOpt_lt_one (prob : AnomalyProblem 𝕊)
    {A : Finset (Fin prob.M)} (hcard : A.card = 1) {r : ℝ}
    (hxy : xOpt prob.l prob.u prob.anomKL prob.nullKL A r 1 +
      yOpt prob.l prob.u prob.anomKL prob.nullKL A r 1 < 1) : 1 < prob.M := by
  by_contra hle
  have hM1 : prob.M = 1 := le_antisymm (not_lt.mp hle) prob.pos_M
  have hlu_lt : prob.l < prob.u := by
    rcases eq_or_lt_of_le prob.hl_le with hlu | hlt
    · obtain ⟨hl0, hlM⟩ := prob.hl_eq hlu; omega
    · exact hlt
  have huM : prob.u = prob.M := by have := prob.hu_le; omega
  have hAu : A.card = prob.u := by omega
  obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hcard
  have hKa : anomBudget prob.anomKL ({i₀} : Finset (Fin prob.M)) = 1 := by
    rw [anomBudget_def, Finset.sum_singleton,
      minAnomKL_of_nonempty _ _ (Finset.singleton_nonempty _),
      Finset.inf'_singleton, div_self (prob.anomKL_pos i₀).ne']
  have hx1 : xOpt prob.l prob.u prob.anomKL prob.nullKL {i₀} r 1 = 1 := by
    rw [xOpt_eq_of_card_eq_u_ge hlu_lt hAu (Or.inl huM), hKa, div_one, min_self]
  have hy0 : yOpt prob.l prob.u prob.anomKL prob.nullKL {i₀} r 1 = 0 :=
    yOpt_eq_of_card_eq_u_ge hlu_lt hAu (Or.inl huM)
  linarith

private lemma sum_Icc_eq_sum_range_succ {f : ℕ → ℝ} (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 (n + 1), f m = ∑ m ∈ Finset.range (n + 1), f (m + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 (n + 1)), Finset.sum_range_succ, ih]

/-- Core lock-in induction for Proposition 6.1(i): on `posWalkEvent prob S i₀ ∩ {ω | i₀ ∈ R 1 ω}`,
an equalizing rule with `K = 1` and `x_{i₀} + y_{i₀} < 1` samples exclusively source `i₀` at every
time `n ≥ 1`. -/
theorem equalizingRule_stays_on_singleton (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} {r : ℝ} (hr : 0 < r)
    (hR : IsEqualizingRule prob S R r 1) {i₀ : Fin prob.M}
    (hA : ({i₀} : Finset (Fin prob.M)) ∈ prob.admissibleSets)
    (hxy : xOpt prob.l prob.u prob.anomKL prob.nullKL {i₀} r 1 +
      yOpt prob.l prob.u prob.anomKL prob.nullKL {i₀} r 1 < 1)
    {ω : Ω} (hω : ω ∈ posWalkEvent prob S i₀ ∩ {ω | i₀ ∈ R 1 ω}) :
    ∀ n : ℕ, 1 ≤ n → R n ω = {i₀} := by
  rcases hω with ⟨hwalk, hinit⟩
  have hAcard : prob.l ≤ ({i₀} : Finset (Fin prob.M)).card ∧
      ({i₀} : Finset (Fin prob.M)).card ≤ prob.u :=
    (AnomalyProblem.mem_admissibleSets_iff prob {i₀}).mp hA
  have hx_mem := xOpt_mem_Icc prob.hl_le prob.hu_le prob.hl_eq hAcard prob.anomKL_pos
    prob.nullKL_pos hr zero_le_one
  have hy_mem := yOpt_mem_Icc prob.hl_le prob.hu_le prob.hl_eq hAcard prob.anomKL_pos
    prob.nullKL_pos hr zero_le_one
  have hstep : ∀ N : ℕ, ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 → R m ω = {i₀} := by
    intro N
    induction N with
    | zero =>
      intro m hm1 hmle
      have hm : m = 1 := by omega
      subst hm
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (hR.2.1 0 ω)
      rw [Nat.zero_add] at hk
      simp only [Set.mem_ofPred_eq, hk, Finset.mem_singleton] at hinit
      rw [hk, hinit]
    | succ N ih =>
      have hnext : R (N + 2) ω = {i₀} := by
        have hllr_i₀ : 0 < localLLR prob S R i₀ (N + 1) ω := by
          rw [localLLR_def]
          have hcongr : ∑ m ∈ Finset.Icc 1 (N + 1),
              (if i₀ ∈ R m ω then prob.llrFun i₀ (S.obs i₀ m ω) else 0) =
              ∑ m ∈ Finset.Icc 1 (N + 1), prob.llrFun i₀ (S.obs i₀ m ω) := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
            rw [ih m hm1 hmn, ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_singleton_self i₀) h)]
          rw [hcongr, sum_Icc_eq_sum_range_succ]
          exact hwalk N
        have hllr_ne : ∀ j : Fin prob.M, j ≠ i₀ → localLLR prob S R j (N + 1) ω = 0 := fun j hj ↦ by
          rw [localLLR_def]
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
          rw [ih m hm1 hmn, ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_singleton.mp h) hj]
        have hfilter : (Finset.univ.filter fun j : Fin prob.M ↦
            0 < localLLR prob S R j (N + 1) ω) = {i₀} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          refine ⟨fun hjpos ↦ by_contra fun hne ↦ ?_, fun hjeq ↦ hjeq ▸ hllr_i₀⟩
          rw [hllr_ne j hne] at hjpos
          exact lt_irrefl 0 hjpos
        have hposCount : posCount (fun j ↦ localLLR prob S R j (N + 1) ω) = 1 := by
          rw [posCount_def, hfilter, Finset.card_singleton]
        have hdec : paperDecisionRule prob S R (N + 1) ω = {i₀} := by
          rw [paperDecisionRule_def, clampedTopK_eq_filter_pos_of_mem _
            (by rw [hposCount]; simpa using hAcard.1)
            (by rw [hposCount]; simpa using hAcard.2), hfilter]
        have hfreq_i₀ : sampleFreq R i₀ (N + 1) ω = 1 := by
          rw [sampleFreq_def, sampleCount_def]
          have hcnt : ∑ m ∈ Finset.Icc 1 (N + 1), (if i₀ ∈ R m ω then (1 : ℕ) else 0) = N + 1 := by
            calc ∑ m ∈ Finset.Icc 1 (N + 1), (if i₀ ∈ R m ω then (1 : ℕ) else 0)
                = ∑ _m ∈ Finset.Icc 1 (N + 1), (1 : ℕ) := Finset.sum_congr rfl fun m hm ↦ by
                    obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
                    rw [ih m hm1 hmn,
                      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_singleton_self i₀) h]
              _ = N + 1 := by simp
          rw [hcnt, div_self (by positivity)]
        have hfreq_ne : ∀ j : Fin prob.M, j ≠ i₀ → sampleFreq R j (N + 1) ω = 0 := fun j hj ↦ by
          rw [sampleFreq_def, sampleCount_def]
          have hcnt : ∑ m ∈ Finset.Icc 1 (N + 1), (if j ∈ R m ω then (1 : ℕ) else 0) = 0 :=
            Finset.sum_eq_zero fun m hm ↦ by
              obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
              rw [ih m hm1 hmn, ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_singleton.mp h) hj]
          rw [hcnt, Nat.cast_zero, zero_div]
        have hscore_i₀ : equalizingScore prob S R r 1 (N + 1) ω i₀ =
            1 - xOpt prob.l prob.u prob.anomKL prob.nullKL {i₀} r 1 := by
          rw [equalizingScore_def, hdec,
            ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_singleton_self i₀) h,
            hfreq_i₀, abs_of_nonneg (sub_nonneg.mpr hx_mem.2)]
        have hscore_ne : ∀ j : Fin prob.M, j ≠ i₀ →
            equalizingScore prob S R r 1 (N + 1) ω j =
              yOpt prob.l prob.u prob.anomKL prob.nullKL {i₀} r 1 := fun j hj ↦ by
          rw [equalizingScore_def, hdec,
            ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_singleton.mp h) hj,
            hfreq_ne j hj, zero_sub, abs_neg, abs_of_nonneg hy_mem.1]
        obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (hR.2.1 (N + 1) ω)
        have hmax := hR.2.2.1 (N + 1) (Nat.le_add_left 1 N) ω k
          (hk ▸ Finset.mem_singleton_self k) i₀
        have hk_eq : k = i₀ := by
          by_contra hne
          rw [hscore_i₀, hscore_ne k hne] at hmax
          linarith
        rw [hk, hk_eq]
      intro m hm1 hmle
      rcases Nat.lt_or_eq_of_le hmle with hlt | rfl
      · exact ih m hm1 (Nat.lt_succ_iff.mp hlt)
      · exact hnext
  intro n hn
  exact hstep (n - 1) n hn (by omega)

/-- If `1 < prob.M` and `R` samples only source `i₀` for all `n ≥ 1`, then the intersection
stopping rule never terminates for any positive thresholds `a, b > 0`. -/
theorem intersectionStoppingRule_eq_top_of_const_sampling (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) {R : ℕ → Ω → Finset (Fin prob.M)} {i₀ : Fin prob.M}
    (hM : 1 < prob.M) {ω : Ω} (hconst : ∀ n : ℕ, 1 ≤ n → R n ω = {i₀}) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : intersectionStoppingRule prob S R a b ω = ⊤ := by
  have hex : ∃ j : Fin prob.M, j ≠ i₀ := by
    by_contra h
    push Not at h
    have hcard : Fintype.card (Fin prob.M) ≤ 1 := by
      have hsub : (Finset.univ : Finset (Fin prob.M)) ⊆ {i₀} := fun j _ ↦
        Finset.mem_singleton.mpr (h j)
      simpa using Finset.card_le_card hsub
    rw [Fintype.card_fin] at hcard
    omega
  obtain ⟨j, hj⟩ := hex
  rw [intersectionStoppingRule_def, firstHit_def]
  have hempty : {t : WithTop ℕ | ∃ n : ℕ, 1 ≤ n ∧ t = (n : WithTop ℕ) ∧
      intersectionStopCond prob S R a b n ω} = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨n, _, rfl, hcond⟩
    have hllr0 : localLLR prob S R j n ω = 0 := by
      rw [localLLR_def]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [hconst m (Finset.mem_Icc.mp hm).1,
        ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_singleton.mp h) hj]
    rw [intersectionStopCond_def] at hcond
    rcases hcond j with hle | hge <;> linarith
  rw [hempty, WithTop.sInf_empty]

/-- Under `l = 0, u = M` and `1 < prob.M`, constant single-source sampling prevents the
gap-intersection stopping rule from terminating for any `a, b > 0` and any `c, d`. -/
theorem giStoppingRule_eq_top_of_const_sampling (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) {R : ℕ → Ω → Finset (Fin prob.M)} (hl : prob.l = 0)
    (hu : prob.u = prob.M) (hM : 1 < prob.M) {i₀ : Fin prob.M} {ω : Ω}
    (hconst : ∀ n : ℕ, 1 ≤ n → R n ω = {i₀}) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c d : ℝ) :
    giStoppingRule prob S R a b c d ω = ⊤ := by
  rw [giStoppingRule_eq_intersectionStoppingRule prob S R hl hu]
  exact intersectionStoppingRule_eq_top_of_const_sampling prob S hM hconst ha hb

/-- Under `l = 0, u = M` and `1 < prob.M`, constant single-source sampling prevents
`paperStoppingRule` from terminating for any error tolerances `α, β ∈ (0, 1)`. -/
theorem paperStoppingRule_eq_top_of_const_sampling (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) {R : ℕ → Ω → Finset (Fin prob.M)} (hl : prob.l = 0)
    (hu : prob.u = prob.M) (hM : 1 < prob.M) {i₀ : Fin prob.M} {ω : Ω}
    (hconst : ∀ n : ℕ, 1 ≤ n → R n ω = {i₀}) {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) : paperStoppingRule prob S R α β ω = ⊤ := by
  have hlu : prob.l < prob.u := by omega
  rw [paperStoppingRule_of_lt prob S R hlu α β]
  exact giStoppingRule_eq_top_of_const_sampling prob S hl hu hM hconst
    (giThresholdA_pos prob.pos_M hβ0 hβ1) (giThresholdB_pos prob.pos_M hα0 hα1) _ _

/-- Explicit-event form of Proposition 6.1 on `E = posWalkEvent prob S i₀ ∩ {ω | i₀ ∈ R 1 ω}`. -/
theorem proposition_6_1_event (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} {r : ℝ} (hr : 0 < r)
    (hR : IsEqualizingRule prob S R r 1) {i₀ : Fin prob.M}
    (hA : ({i₀} : Finset (Fin prob.M)) ∈ prob.admissibleSets)
    (hxy : xOpt prob.l prob.u prob.anomKL prob.nullKL {i₀} r 1 +
      yOpt prob.l prob.u prob.anomKL prob.nullKL {i₀} r 1 < 1) :
    let E := posWalkEvent prob S i₀ ∩ {ω | i₀ ∈ R 1 ω}
    MeasurableSet E ∧ 0 < (S.meas {i₀}) E ∧
      ∀ ω ∈ E,
        (∀ n : ℕ, 1 ≤ n → R n ω = {i₀}) ∧
        (prob.l = 0 → prob.u = prob.M →
          (∀ a b : ℝ, 0 < a → 0 < b → intersectionStoppingRule prob S R a b ω = ⊤) ∧
          (∀ a b c d : ℝ, 0 < a → 0 < b → giStoppingRule prob S R a b c d ω = ⊤) ∧
          (∀ α β : ℝ, 0 < α → α < 1 → 0 < β → β < 1 →
            paperStoppingRule prob S R α β ω = ⊤)) := by
  intro E
  have hM : 1 < prob.M :=
    one_lt_M_of_singleton_xOpt_add_yOpt_lt_one prob (Finset.card_singleton i₀) hxy
  have hE_meas : MeasurableSet E :=
    (measurableSet_posWalkEvent prob S i₀).inter
      ((preObsSigma_le prob S hR.1 0) _ (hR.1.measurableSet_mem 0 i₀))
  have hE_pos : 0 < (S.meas {i₀}) E :=
    pos_measure_posWalkEvent_inter_mem_step_one prob S hR.1 hA
      (Finset.mem_singleton_self i₀) (hR.2.2.2 {i₀} hA i₀)
  refine ⟨hE_meas, hE_pos, fun ω hω ↦ ?_⟩
  have hconst := equalizingRule_stays_on_singleton prob S hr hR hA hxy hω
  exact ⟨hconst, fun hl hu ↦
    ⟨fun a b ha hb ↦ intersectionStoppingRule_eq_top_of_const_sampling prob S hM hconst ha hb,
     fun a b c d ha hb ↦ giStoppingRule_eq_top_of_const_sampling prob S hl hu hM hconst ha hb c d,
     fun α β hα0 hα1 hβ0 hβ1 ↦
       paperStoppingRule_eq_top_of_const_sampling prob S hl hu hM hconst hα0 hα1 hβ0 hβ1⟩⟩

/-- Proposition 6.1 (general form): for any singleton `A ∈ prob.admissibleSets` with
`x_A + y_A < 1` at `K = 1` and any equalizing sampling rule `R`, there is a measurable event `E`
of strictly positive `P_A`-probability on which (i) the same source `i₀` is sampled at every step
`n ≥ 1`, and (ii) whenever `l = 0` and `u = M`, the intersection, gap-intersection, and paper
stopping rules fail to terminate for all positive thresholds. -/
theorem proposition_6_1 (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} {r : ℝ} (hr : 0 < r)
    (hR : IsEqualizingRule prob S R r 1) {A : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) (hcard : A.card = 1)
    (hxy : xOpt prob.l prob.u prob.anomKL prob.nullKL A r 1 +
      yOpt prob.l prob.u prob.anomKL prob.nullKL A r 1 < 1) :
    ∃ E : Set Ω, MeasurableSet E ∧ 0 < (S.meas A) E ∧
      ∃ i₀ : Fin prob.M, A = {i₀} ∧
        ∀ ω ∈ E,
          (∀ n : ℕ, 1 ≤ n → R n ω = {i₀}) ∧
          (prob.l = 0 → prob.u = prob.M →
            (∀ a b : ℝ, 0 < a → 0 < b → intersectionStoppingRule prob S R a b ω = ⊤) ∧
            (∀ a b c d : ℝ, 0 < a → 0 < b → giStoppingRule prob S R a b c d ω = ⊤) ∧
            (∀ α β : ℝ, 0 < α → α < 1 → 0 < β → β < 1 →
              paperStoppingRule prob S R α β ω = ⊤)) := by
  obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hcard
  obtain ⟨hEm, hEp, hEprop⟩ := proposition_6_1_event prob S hr hR hA hxy
  exact ⟨posWalkEvent prob S i₀ ∩ {ω | i₀ ∈ R 1 ω}, hEm, hEp, i₀, rfl, hEprop⟩

/-- Proposition 6.1 (homogeneous setup of Subsection 5.7, `I_i = I`, `J_i = J` for all `i`):
specializes `proposition_6_1` to constant KL divergences, matching the paper's exact setting. -/
theorem proposition_6_1_homogeneous (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} {I J r : ℝ}
    (hhom : ∀ i : Fin prob.M, prob.anomKL i = I ∧ prob.nullKL i = J) (hr : 0 < r)
    (hR : IsEqualizingRule prob S R r 1) {A : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) (hcard : A.card = 1)
    (hxy : xOpt prob.l prob.u (fun _ ↦ I) (fun _ ↦ J) A r 1 +
      yOpt prob.l prob.u (fun _ ↦ I) (fun _ ↦ J) A r 1 < 1) :
    ∃ E : Set Ω, MeasurableSet E ∧ 0 < (S.meas A) E ∧
      ∃ i₀ : Fin prob.M, A = {i₀} ∧
        ∀ ω ∈ E,
          (∀ n : ℕ, 1 ≤ n → R n ω = {i₀}) ∧
          (prob.l = 0 → prob.u = prob.M →
            (∀ a b : ℝ, 0 < a → 0 < b → intersectionStoppingRule prob S R a b ω = ⊤) ∧
            (∀ a b c d : ℝ, 0 < a → 0 < b → giStoppingRule prob S R a b c d ω = ⊤) ∧
            (∀ α β : ℝ, 0 < α → α < 1 → 0 < β → β < 1 →
              paperStoppingRule prob S R α β ω = ⊤)) := by
  have hI : prob.anomKL = fun _ ↦ I := funext fun i ↦ (hhom i).1
  have hJ : prob.nullKL = fun _ ↦ J := funext fun i ↦ (hhom i).2
  rw [← hI, ← hJ] at hxy
  exact proposition_6_1 prob S hr hR hA hcard hxy

end Proposition61

/-! ### Section 6.2 Exponential Remark and Non-Vacuity Witness -/

section ExponentialRemark

/-- Section 6.2 Remark: in the unconstrained exponential rate-change model (`l = 0`, `u = M`,
`1 < M`, `f_{0i} = Exp(1)`, `f_{1i} = Exp(lam)` with `lam > 0, lam ≠ 1`) at `r = 1, K = 1` and
singleton `A`, evaluates `\theta = I / J`, `x_A`, `y_A`, and verifies `x_A + y_A < 1 ↔ 2 < M`. -/
theorem expRateProblem_equalizing_cond {M : ℕ} (hM : 1 < M) {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam_ne : lam ≠ 1)
    {A : Finset (Fin (expRateProblem (Nat.zero_le M) le_rfl (fun h ↦ by omega) lam
      hlam_pos hlam_ne).M)} (hcard : A.card = 1) :
    let prob := expRateProblem (Nat.zero_le M) le_rfl (fun h ↦ by omega) lam hlam_pos hlam_ne
    let θ := klRatio prob.anomKL prob.nullKL A
    A ∈ prob.admissibleSets ∧
      θ = (Real.log lam + lam⁻¹ - 1) / (-Real.log lam + lam - 1) ∧
      xOpt prob.l prob.u prob.anomKL prob.nullKL A 1 1 = 1 / (1 + ((M : ℝ) - 1) * θ) ∧
      yOpt prob.l prob.u prob.anomKL prob.nullKL A 1 1 =
        θ * xOpt prob.l prob.u prob.anomKL prob.nullKL A 1 1 ∧
      (xOpt prob.l prob.u prob.anomKL prob.nullKL A 1 1 +
        yOpt prob.l prob.u prob.anomKL prob.nullKL A 1 1 < 1 ↔ 2 < M) :=
  expRateProblem_singleton_params hM hlam_pos hlam_ne hcard

/-- Section 6.2 Remark instantiation of Proposition 6.1: for `M ≥ 3`, `lam > 0`, `lam ≠ 1`,
`r = 1`, `K = 1`, and any equalizing rule on the exponential rate-change model with a single
anomalous source, there is a positive-probability event on which only that source is ever sampled
and `intersectionStoppingRule`, `giStoppingRule`, and `paperStoppingRule` fail to terminate. -/
theorem expRateProblem_equalizing_nontermination {Ω : Type*} [MeasurableSpace Ω]
    {M : ℕ} (hM : 2 < M) {lam : ℝ} (hlam_pos : 0 < lam) (hlam_ne : lam ≠ 1)
    (S : AnomalySpace
      (expRateProblem (Nat.zero_le M) le_rfl (fun h ↦ by omega) lam hlam_pos hlam_ne) Ω)
    {R : ℕ → Ω → Finset (Fin (expRateProblem (Nat.zero_le M) le_rfl (fun h ↦ by omega) lam
      hlam_pos hlam_ne).M)}
    (hR : IsEqualizingRule
      (expRateProblem (Nat.zero_le M) le_rfl (fun h ↦ by omega) lam hlam_pos hlam_ne) S R 1 1)
    {A : Finset (Fin (expRateProblem (Nat.zero_le M) le_rfl (fun h ↦ by omega) lam
      hlam_pos hlam_ne).M)} (hcard : A.card = 1) :
    let prob := expRateProblem (Nat.zero_le M) le_rfl (fun h ↦ by omega) lam hlam_pos hlam_ne
    ∃ E : Set Ω, MeasurableSet E ∧ 0 < (S.meas A) E ∧
      ∃ i₀ : Fin prob.M, A = {i₀} ∧
        ∀ ω ∈ E,
          (∀ n : ℕ, 1 ≤ n → R n ω = {i₀}) ∧
          (∀ a b : ℝ, 0 < a → 0 < b → intersectionStoppingRule prob S R a b ω = ⊤) ∧
          (∀ a b c d : ℝ, 0 < a → 0 < b → giStoppingRule prob S R a b c d ω = ⊤) ∧
          (∀ α β : ℝ, 0 < α → α < 1 → 0 < β → β < 1 →
            paperStoppingRule prob S R α β ω = ⊤) := by
  intro prob
  have hM1 : 1 < M := by omega
  obtain ⟨hA, _, _, _, hiff⟩ := expRateProblem_equalizing_cond hM1 hlam_pos hlam_ne hcard
  have hxy : xOpt prob.l prob.u prob.anomKL prob.nullKL A 1 1 +
      yOpt prob.l prob.u prob.anomKL prob.nullKL A 1 1 < 1 := hiff.mpr hM
  obtain ⟨E, hEm, hEp, i₀, hi₀, hprop⟩ :=
    proposition_6_1 prob S one_pos hR hA hcard hxy
  exact ⟨E, hEm, hEp, i₀, hi₀, fun ω hω ↦
    ⟨(hprop ω hω).1, (hprop ω hω).2 rfl rfl⟩⟩

/-- Concrete non-vacuity witness on `canonicalSpace` for the Section 6.2 exponential rate-change
model (`M ≥ 3`, `lam > 0`, `lam ≠ 1`): explicitly constructs an equalizing sampling rule `R` and
exhibits a measurable event `E` of strictly positive `P_{{i₀}}`-probability on which `R` samples
only `i₀` forever and all intersection / paper stopping rules never terminate. -/
theorem expRateProblem_canonical_equalizing_witness {M : ℕ} (hM : 2 < M) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_ne : lam ≠ 1)
    (i₀ : Fin (expRateProblem (Nat.zero_le M) le_rfl (fun h ↦ by omega) lam
      hlam_pos hlam_ne).M) :
    let prob := expRateProblem (Nat.zero_le M) le_rfl (fun h ↦ by omega) lam hlam_pos hlam_ne
    let S := canonicalSpace prob
    ∃ R : ℕ → CanonicalOmega ℝ prob.M → Finset (Fin prob.M),
      IsEqualizingRule prob S R 1 1 ∧
      ∃ E : Set (CanonicalOmega ℝ prob.M), MeasurableSet E ∧ 0 < (S.meas {i₀}) E ∧
        ∀ ω ∈ E,
          (∀ n : ℕ, 1 ≤ n → R n ω = {i₀}) ∧
          (∀ a b : ℝ, 0 < a → 0 < b → intersectionStoppingRule prob S R a b ω = ⊤) ∧
          (∀ α β : ℝ, 0 < α → α < 1 → 0 < β → β < 1 →
            paperStoppingRule prob S R α β ω = ⊤) := by
  intro prob S
  let R := equalizingRule prob S 1 1
  have hR : IsEqualizingRule prob S R 1 1 := isEqualizingRule_equalizingRule prob S 1 1
  obtain ⟨E, hEm, hEp, j, hj, hprop⟩ :=
    expRateProblem_equalizing_nontermination hM hlam_pos hlam_ne S hR (Finset.card_singleton i₀)
  have hjeq : j = i₀ := (Finset.singleton_injective hj).symm
  exact ⟨R, hR, E, hEm, hEp, fun ω hω ↦
    ⟨fun n hn ↦ (hprop ω hω).1 n hn |>.trans (by rw [hjeq]),
     (hprop ω hω).2.1, (hprop ω hω).2.2.2⟩⟩

end ExponentialRemark

end Papers.arxiv_2111_09989
