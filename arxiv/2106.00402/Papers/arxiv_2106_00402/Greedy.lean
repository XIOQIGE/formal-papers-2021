module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Fryganiotis, Symeon Papavassiliou,
   Christos Pelekis, "A note on the network coloring game: A randomized distributed $(\Delta
   +1)$-coloring algorithm", arXiv:2106.00402, https://arxiv.org/abs/2106.00402. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2106_00402.OneStep
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy Strategy Analysis (Remark 1 and Theorem 1)

This module formalizes the analysis of the Greedy strategy from Section 1.3 of Fryganiotis,
Papavassiliou, and Pelekis (`arXiv:2106.00402`), proving both the triangle non-convergence
example for $k = \Delta + 1$ (Remark 1, lines 193–199) and Theorem 1 (``,
lines 211–221) unconditionally under standard Lean axioms.

## Main definitions

- `triangleGraph`, `triangleInitColoring`, `triangleAltColoring` — the triangle $K_3$ with
  $k = 3 = \Delta + 1$ and the alternating 2-cycle used in Remark 1.

## Main results

- `greedy_first_round_freeColors`, `greedy_second_round_given_good`,
  `greedy_two_step_happy_prob_ge`, `greedy_two_step_unhappy_contraction` — one-step and
  two-step contraction bounds for the Greedy strategy under $k \ge \Delta + 2$.
- `ae_greedyTauVertex_ne_top`, `ae_greedyTau_ne_top` — almost-sure finite termination of the
  Greedy strategy under $k \ge \Delta + 2$.
- `greedy_ccj_theorem` and `greedy_ccj_theorem_real` — Theorem 1 (``):
  $\mathbb{P}(\tau \le 1050 e^9 \log(n / \delta)) \ge 1 - \delta$ for every starting coloring
  and every $\delta > 0$.
- `greedy_triangle_never_converges` — Remark 1: on $K_3$ with $k = 3 = \Delta + 1$, the Greedy
  strategy from `triangleInitColoring` almost surely alternates forever and never reaches a
  Nash equilibrium.
-/

public section

namespace Papers.arxiv_2106_00402

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

section GreedyAnalysis

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Monotonicity of `happyNeighbors` under any valid Greedy transition step. -/
theorem happyNeighbors_subset_of_greedy_step {k : ℕ} (c c' : V → Fin k)
    (hstep : ∀ u : V, c' u ∈ greedyAvailColors G c u) (v : V) :
    happyNeighbors G c v ⊆ happyNeighbors G c' v := by
  intro u hu
  rw [mem_happyNeighbors] at hu ⊢
  exact ⟨hu.1, (isHappy_of_greedy_step G c c' hstep hu.2).1⟩

/-- Monotonicity of `happyNeighborColors` under any valid Greedy transition step. -/
theorem happyNeighborColors_subset_of_greedy_step {k : ℕ} (c c' : V → Fin k)
    (hstep : ∀ u : V, c' u ∈ greedyAvailColors G c u) (v : V) :
    happyNeighborColors G c v ⊆ happyNeighborColors G c' v := by
  intro i hi
  rw [mem_happyNeighborColors] at hi ⊢
  rcases hi with ⟨u, hu, rfl⟩
  have hmem := happyNeighbors_subset_of_greedy_step G c c' hstep v hu
  have hEq := (isHappy_of_greedy_step G c c' hstep ((mem_happyNeighbors G c v u).mp hu).2).2
  exact ⟨u, hmem, hEq⟩

/-- Upper bound `|freeColors G c' v| ≤ k - f_t(v)` after one valid Greedy step. -/
theorem card_freeColors_le_sub_happyNeighborColorCount_of_greedy_step {k : ℕ} (c c' : V → Fin k)
    (hstep : ∀ u : V, c' u ∈ greedyAvailColors G c u) (v : V) :
    (freeColors G c' v).card ≤ k - happyNeighborColorCount G c v := by
  have hsub : freeColors G c' v ⊆ Finset.univ \ happyNeighborColors G c v := by
    intro i hi
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun hF ↦ ?_⟩
    have hF' := happyNeighborColors_subset_of_greedy_step G c c' hstep v hF
    exact (mem_freeColors G c' v i).mp hi (happyNeighborColors_subset_neighborColors G c' v hF')
  calc
    (freeColors G c' v).card ≤ (Finset.univ \ happyNeighborColors G c v).card :=
      Finset.card_le_card hsub
    _ = k - happyNeighborColorCount G c v := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        happyNeighborColorCount_eq_card]

/-- One-step expectation lower bound for the Greedy strategy under `k ≥ Δ + 2`. -/
theorem expected_card_freeColors_ge_greedy [DecidableEq V] {k : ℕ} (hk : G.maxDegree + 2 ≤ k)
    (c : V → Fin k) (v : V) :
    ((k - happyNeighborColorCount G c v : ℕ) : ℝ) / 4 ≤
      ∑ c' : V → Fin k,
        (greedyStepPMF G k (by omega) c c').toReal * ((freeColors G c' v).card : ℝ) := by
  have hk1 : G.maxDegree + 1 ≤ k := by omega
  have hstep : greedyStepPMF G k hk1 c = Cslib.Probability.PMF.pi fun u ↦
      Cslib.Probability.PMF.uniformOfFinset (greedyAvailColors G c u)
        (greedyAvailColors_nonempty G hk1 c u) := by
    rw [greedyStepPMF_eq_pi]
    congr 1
    funext u
    exact greedyPlayerPMF_eq_uniformOfFinset G k hk1 c u
  rw [hstep]
  refine expected_card_freeColors_ge_of_avail G hk1 c v (greedyAvailColors G c)
    (greedyAvailColors_nonempty G hk1 c)
    (fun u hu ↦ greedyAvailColors_of_isHappy G c ((mem_happyNeighbors G c v u).mp hu).2) ?_
  intro u hu
  rw [greedyAvailColors_of_not_isHappy G c ((mem_unhappyNeighbors G c v u).mp hu).2]
  exact two_le_card_freeColors G hk c u

/-- One-step free-color lower bound for the Greedy strategy under `k ≥ Δ + 2`. -/
theorem greedy_first_round_freeColors {k : ℕ} (hk : G.maxDegree + 2 ≤ k) (c : V → Fin k) (v : V) :
    (1 / 16 : ℝ) ≤
      (greedyStepPMF G k (by omega) c).toMeasure.real
        {c' : V → Fin k |
          ((k - happyNeighborColorCount G c v : ℕ) : ℝ) / 5 ≤ ((freeColors G c' v).card : ℝ)} := by
  classical
  have hk1 : G.maxDegree + 1 ≤ k := by omega
  refine prob_freeColors_ge_fifth_of_exp G hk1 c v (greedyStepPMF G k hk1 c) ?_
    (expected_card_freeColors_ge_greedy G hk c v)
  intro c' hc'
  exact card_freeColors_le_sub_happyNeighborColorCount_of_greedy_step G c c'
    ((mem_support_greedyStepPMF_iff G k hk1 c c').mp hc') v

/-- On the good event `|freeColors G c v| ≥ (k - |H(v)|) / 5`, an unhappy player becomes happy in
one Greedy step with probability at least `1 / 1024 = (1 / 4)^5`. -/
theorem greedy_second_round_given_good {k : ℕ} (hk : G.maxDegree + 2 ≤ k) (c : V → Fin k)
    {v : V} (hv : ¬ isHappy G c v)
    (hgood : ((k - (happyNeighbors G c v).card : ℕ) : ℝ) / 5 ≤
      ((freeColors G c v).card : ℝ)) :
    (1 / 1024 : ℝ) ≤
      (greedyStepPMF G k (by omega) c).toMeasure.real {c' : V → Fin k | isHappy G c' v} := by
  classical
  have hk1 : G.maxDegree + 1 ≤ k := by omega
  let A := freeColors G c v
  let U := unhappyNeighbors G c v
  have hAv : greedyAvailColors G c v = A := greedyAvailColors_of_not_isHappy G c hv
  have hA_two : 2 ≤ A.card := two_le_card_freeColors G hk c v
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (by omega : 0 < A.card)
  let q (i : Fin k) (u : V) : ℝ := 1 - (greedyPlayerPMF G k hk1 c u i).toReal
  have hq_eq (i : Fin k) (u : V) :
      q i u = if i ∈ greedyAvailColors G c u then
        1 - 1 / ((greedyAvailColors G c u).card : ℝ) else 1 := by
    dsimp only [q]
    rw [greedyPlayerPMF_eq_uniformOfFinset, one_sub_uniformOfFinset_toReal]
  have hq_nonneg (i : Fin k) {u : V} (hu : u ∈ U) : 0 ≤ q i u := by
    rw [hq_eq]
    split_ifs
    · have hunh : ¬ isHappy G c u := ((mem_unhappyNeighbors G c v u).mp hu).2
      rw [greedyAvailColors_of_not_isHappy G c hunh]
      exact one_sub_inv_nonneg_of_two_le (two_le_card_freeColors G hk c u)
    · exact zero_le_one
  have hpi_eq :
      (greedyStepPMF G k hk1 c).toMeasure.real {c' : V → Fin k | isHappy G c' v} =
        (∑ i ∈ A, ∏ u ∈ U, q i u) / (A.card : ℝ) := by
    rw [greedyStepPMF_eq_pi, pmf_pi_prob_isHappy]
    have hsum : (∑ i : Fin k,
        (greedyPlayerPMF G k hk1 c v i).toReal * ∏ u ∈ G.neighborFinset v, q i u) =
        ∑ i ∈ A, (A.card : ℝ)⁻¹ * ∏ u ∈ G.neighborFinset v, q i u := by
      rw [← Finset.sum_subset (Finset.subset_univ A)]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [greedyPlayerPMF_eq_uniformOfFinset, uniformOfFinset_toReal_apply, hAv, ite_eq_left hi]
      · intro i _ hi
        rw [greedyPlayerPMF_eq_uniformOfFinset, uniformOfFinset_toReal_apply, hAv,
          ite_eq_right hi, zero_mul]
    rw [hsum, ← Finset.mul_sum, div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hpart : G.neighborFinset v = happyNeighbors G c v ∪ U := by
      ext u
      simp only [Finset.mem_union, mem_happyNeighbors, mem_unhappyNeighbors, U]
      tauto
    have hdisj : Disjoint (happyNeighbors G c v) U := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact ((mem_unhappyNeighbors G c v u).mp hu2).2 ((mem_happyNeighbors G c v u).mp hu1).2
    rw [hpart, Finset.prod_union hdisj]
    have hhappy_one : ∏ u ∈ happyNeighbors G c v, q i u = 1 := by
      refine Finset.prod_eq_one fun u hu ↦ ?_
      rw [hq_eq, greedyAvailColors_of_isHappy G c ((mem_happyNeighbors G c v u).mp hu).2]
      refine ite_eq_right fun hmem ↦ ?_
      rw [Finset.mem_singleton] at hmem
      have hiN : i ∈ neighborColors G c v :=
        (mem_neighborColors G c v i).mpr ⟨u, ((mem_happyNeighbors G c v u).mp hu).1, hmem.symm⟩
      exact (mem_freeColors G c v i).mp hi hiN
    rw [hhappy_one, one_mul]
  have hU_nonneg (i : Fin k) : 0 ≤ ∏ u ∈ U, q i u :=
    Finset.prod_nonneg fun u hu ↦ hq_nonneg i hu
  have hamgm :
      (∏ i ∈ A, ∏ u ∈ U, q i u) ^ ((A.card : ℝ)⁻¹) ≤
        (∑ i ∈ A, ∏ u ∈ U, q i u) / (A.card : ℝ) :=
    geom_mean_le_arith_mean_uniform A hA_ne (fun i ↦ ∏ u ∈ U, q i u) (fun i _ ↦ hU_nonneg i)
  have hU_bound : (1 / 4 : ℝ) ^ U.card ≤ ∏ i ∈ A, ∏ u ∈ U, q i u := by
    rw [Finset.prod_comm, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun u hu ↦ ?_
    have hunh : ¬ isHappy G c u := ((mem_unhappyNeighbors G c v u).mp hu).2
    have hm : 2 ≤ (greedyAvailColors G c u).card := by
      rw [greedyAvailColors_of_not_isHappy G c hunh]
      exact two_le_card_freeColors G hk c u
    have hsub : (A.filter (· ∈ greedyAvailColors G c u)).card ≤ (greedyAvailColors G c u).card :=
      Finset.card_le_card fun i hi ↦ (Finset.mem_filter.mp hi).2
    rw [Finset.prod_congr rfl fun i _ ↦ hq_eq i u]
    exact (one_sub_inv_pow_ge_quarter hm).trans
      (prod_indicator_ge_pow A (greedyAvailColors G c u)
        (one_sub_inv_nonneg_of_two_le hm) one_sub_inv_le_one hsub)
  have hU_ratio : (U.card : ℝ) / (A.card : ℝ) ≤ 5 := by
    rw [div_le_iff₀ hA_pos]
    have hU_le : U.card ≤ k - (happyNeighbors G c v).card := by
      have hsum := card_happyNeighbors_add_card_unhappyNeighbors G c v
      have hdeg := G.degree_le_maxDegree v
      dsimp only [U]
      omega
    have hU_le_r : (U.card : ℝ) ≤ ((k - (happyNeighbors G c v).card : ℕ) : ℝ) := by
      exact_mod_cast hU_le
    linarith
  rw [hpi_eq]
  calc
    (1 / 1024 : ℝ) = (1 / 4 : ℝ) ^ (5 : ℝ) := by norm_num
    _ ≤ (1 / 4 : ℝ) ^ ((U.card : ℝ) / (A.card : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hU_ratio
    _ = ((1 / 4 : ℝ) ^ (U.card : ℝ)) ^ ((A.card : ℝ)⁻¹) := by
        rw [div_eq_mul_inv (U.card : ℝ), Real.rpow_mul (by norm_num)]
    _ = ((1 / 4 : ℝ) ^ U.card) ^ ((A.card : ℝ)⁻¹) := by rw [Real.rpow_natCast]
    _ ≤ (∏ i ∈ A, ∏ u ∈ U, q i u) ^ ((A.card : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) hU_bound (by positivity)
    _ ≤ (∑ i ∈ A, ∏ u ∈ U, q i u) / (A.card : ℝ) := hamgm

/-- Two-step kernel happiness lower bound under the Greedy strategy with `k ≥ Δ + 2`:
starting from any configuration `c`, two Greedy steps make `v` happy with probability at least
`1 / 16384`. -/
theorem greedy_two_step_happy_prob_ge {k : ℕ} (hk : G.maxDegree + 2 ≤ k) (c : V → Fin k)
    (v : V) :
    (1 / 16384 : ℝ) ≤
      ((greedyStepPMF G k (by omega) c).bind (greedyStepPMF G k (by omega))).toMeasure.real
        {c'' : V → Fin k | isHappy G c'' v} := by
  classical
  have hk1 : G.maxDegree + 1 ≤ k := by omega
  rw [pmf_bind_toMeasure_real]
  let E : Set (V → Fin k) :=
    {c' | ((k - happyNeighborColorCount G c v : ℕ) : ℝ) / 5 ≤ ((freeColors G c' v).card : ℝ)}
  have hgood_step (c' : V → Fin k) (hc'_supp : c' ∈ (greedyStepPMF G k hk1 c).support)
      (hc' : c' ∈ E) :
      (1 / 1024 : ℝ) ≤
        (greedyStepPMF G k hk1 c').toMeasure.real {c'' : V → Fin k | isHappy G c'' v} := by
    by_cases hh : isHappy G c' v
    · have hprob1 :
          (greedyStepPMF G k hk1 c').toMeasure.real {c'' : V → Fin k | isHappy G c'' v} = 1 := by
        have hcompl :
            (greedyStepPMF G k hk1 c').toMeasure {c'' : V → Fin k | ¬ isHappy G c'' v} = 0 := by
          rw [PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete, Set.disjoint_left]
          intro c'' hc'' hnot
          exact hnot (isHappy_of_greedy_step G c' c''
            ((mem_support_greedyStepPMF_iff G k hk1 c' c'').mp hc'') hh).1
        have hset : {c'' : V → Fin k | isHappy G c'' v} =
            {c'' : V → Fin k | ¬ isHappy G c'' v}ᶜ := by
          ext c''
          simp
        rw [hset, measureReal_compl MeasurableSet.of_discrete, probReal_univ, Measure.real,
          hcompl, ENNReal.toReal_zero, sub_zero]
      rw [hprob1]
      norm_num
    · have hstep := (mem_support_greedyStepPMF_iff G k hk1 c c').mp hc'_supp
      have hf_le : happyNeighborColorCount G c v ≤ (happyNeighbors G c' v).card :=
        (happyNeighborColorCount_le_card_happyNeighbors G c v).trans
          (Finset.card_le_card (happyNeighbors_subset_of_greedy_step G c c' hstep v))
      have hk_sub : ((k - (happyNeighbors G c' v).card : ℕ) : ℝ) ≤
          ((k - happyNeighborColorCount G c v : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le_sub_left hf_le k
      have hgood' : ((k - (happyNeighbors G c' v).card : ℕ) : ℝ) / 5 ≤
          ((freeColors G c' v).card : ℝ) := by
        have hc'E : ((k - happyNeighborColorCount G c v : ℕ) : ℝ) / 5 ≤
            ((freeColors G c' v).card : ℝ) := hc'
        linarith
      exact greedy_second_round_given_good G hk c' hh hgood'
  have hsum_ge :
      (1 / 1024 : ℝ) * (greedyStepPMF G k hk1 c).toMeasure.real E ≤
        ∑ c' : V → Fin k, (greedyStepPMF G k hk1 c c').toReal *
          (greedyStepPMF G k hk1 c').toMeasure.real {c'' : V → Fin k | isHappy G c'' v} := by
    rw [pmf_toMeasure_real_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun c' _ ↦ ?_
    by_cases hpc' : greedyStepPMF G k hk1 c c' = 0
    · simp [hpc']
    · have hsupp : c' ∈ (greedyStepPMF G k hk1 c).support := (PMF.mem_support_iff _ _).mpr hpc'
      split_ifs with hE
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hgood_step c' hsupp hE) ENNReal.toReal_nonneg
      · rw [mul_zero]
        exact mul_nonneg ENNReal.toReal_nonneg measureReal_nonneg
  have hE_ge := greedy_first_round_freeColors G hk c v
  have hconst : (1 / 16384 : ℝ) = (1 / 1024 : ℝ) * (1 / 16) := by norm_num
  rw [hconst]
  exact (mul_le_mul_of_nonneg_left hE_ge (by norm_num)).trans hsum_ge

/-- Two-step unhappiness contraction under the Greedy strategy with `k ≥ Δ + 2`. -/
theorem greedy_two_step_unhappy_contraction {k : ℕ} (hk : G.maxDegree + 2 ≤ k) (c₀ : V → Fin k)
    (v : V) (m : ℕ) :
    (greedyLaw G k (by omega) c₀).real {ω | ¬ isHappy G (ω (m + 2)) v} ≤
      (1 - 1 / 16384 : ℝ) *
        (greedyLaw G k (by omega) c₀).real {ω | ¬ isHappy G (ω m) v} := by
  have hk1 : G.maxDegree + 1 ≤ k := by omega
  simp only [greedyLaw_eq_markovChainLaw, greedyKernel_eq_ofPMF]
  exact two_step_unhappy_contraction_of_kernel G (Measure.dirac c₀) (greedyStepPMF G k hk1)
    (fun c c' hc' u hu ↦
      (isHappy_of_greedy_step G c c' ((mem_support_greedyStepPMF_iff G k hk1 c c').mp hc') hu).1)
    (by norm_num) v (fun c _ ↦ greedy_two_step_happy_prob_ge G hk c v) m

/-- Geometric decay of per-vertex unhappiness at even rounds under the Greedy strategy. -/
theorem greedyLaw_unhappy_even_le {k : ℕ} (hk : G.maxDegree + 2 ≤ k) (c₀ : V → Fin k)
    (v : V) (m : ℕ) :
    (greedyLaw G k (by omega) c₀).real {ω | ¬ isHappy G (ω (2 * m)) v} ≤
      (1 - 1 / 16384 : ℝ) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact measureReal_le_one
  | succ m ih =>
    have hstep := greedy_two_step_unhappy_contraction G hk c₀ v (2 * m)
    have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2, pow_succ']
    exact hstep.trans (mul_le_mul_of_nonneg_left ih (by norm_num))

/-- Tail bound for `greedyTauVertex` at even rounds `2 * m`. -/
theorem greedyTauVertex_tail_even {k : ℕ} (hk : G.maxDegree + 2 ≤ k) (c₀ : V → Fin k)
    (v : V) (m : ℕ) :
    (greedyLaw G k (by omega) c₀).real {ω | ((2 * m : ℕ) : ℕ∞) < greedyTauVertex G k v ω} ≤
      (1 - 1 / 16384 : ℝ) ^ m := by
  refine (measureReal_mono ?_).trans (greedyLaw_unhappy_even_le G hk c₀ v m)
  intro ω hω
  simp only [Set.mem_ofPred_eq, natCast_lt_greedyTauVertex_iff] at hω ⊢
  exact hω (2 * m) le_rfl

/-- Almost surely under `greedyLaw` with `k ≥ Δ + 2`, every vertex becomes happy in finite time. -/
theorem ae_greedyTauVertex_ne_top {k : ℕ} (hk : G.maxDegree + 2 ≤ k) (c₀ : V → Fin k) (v : V) :
    ∀ᵐ ω ∂(greedyLaw G k (by omega) c₀), greedyTauVertex G k v ω ≠ ⊤ := by
  have hk1 : G.maxDegree + 1 ≤ k := by omega
  let P := greedyLaw G k hk1 c₀
  have hzero : P.real {ω | greedyTauVertex G k v ω = ⊤} = 0 := by
    have hle (m : ℕ) : P.real {ω | greedyTauVertex G k v ω = ⊤} ≤ (1 - 1 / 16384 : ℝ) ^ m := by
      refine (measureReal_mono ?_).trans (greedyTauVertex_tail_even G hk c₀ v m)
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [hω]
      exact ENat.natCast_lt_top (2 * m)
    have htend : Filter.Tendsto (fun m : ℕ ↦ (1 - 1 / 16384 : ℝ) ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact le_antisymm (ge_of_tendsto htend (Filter.Eventually.of_forall hle)) measureReal_nonneg
  have hnull : P {ω | greedyTauVertex G k v ω = ⊤} = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp hzero |>.resolve_right (measure_ne_top P _)
  exact ae_iff.mpr (by simpa using hnull)

/-- Almost surely under `greedyLaw` with `k ≥ Δ + 2`, the network coloring game reaches a Nash
equilibrium in finite time (`greedyTau ≠ ⊤`). -/
theorem ae_greedyTau_ne_top {k : ℕ} (hk : G.maxDegree + 2 ≤ k) (c₀ : V → Fin k) :
    ∀ᵐ ω ∂(greedyLaw G k (by omega) c₀), greedyTau G k ω ≠ ⊤ := by
  have hall : ∀ᵐ ω ∂(greedyLaw G k (by omega) c₀), ∀ v : V, greedyTauVertex G k v ω ≠ ⊤ :=
    ae_all_iff.mpr fun v ↦ ae_greedyTauVertex_ne_top G hk c₀ v
  filter_upwards [hall] with ω hω
  rw [greedyTau_eq_sup]
  intro htop
  have hfin : Finset.univ.sup (fun v ↦ greedyTauVertex G k v ω) < ⊤ :=
    (Finset.sup_lt_iff (bot_lt_top : (⊥ : ℕ∞) < ⊤)).mpr fun v _ ↦ lt_top_iff_ne_top.mpr (hω v)
  exact (ne_of_lt hfin) htop

private theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp1 : Real.exp 1 < 4 := (Real.exp_one_lt_d9).trans (by norm_num)
  have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) < 4 := by
    rw [← Real.exp_add]
    norm_num
    exact hexp1
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    nlinarith
  have hlog := Real.log_lt_log (Real.exp_pos _) hexp_half
  rwa [Real.log_exp] at hlog

private theorem pow_two_nine_le_exp_nine : (512 : ℝ) ≤ Real.exp 9 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  calc
    (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) := by norm_num
    _ ≤ (Real.exp 1) ^ (9 : ℕ) := pow_le_pow_left₀ (by norm_num) h2 9
    _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num

/-- **Theorem 1 (``, Chaudhuri–Chung-Graham–Jamall, Section 1.3, lines 211–221)**:
For every nonempty graph `G` on `n` vertices, `k ≥ Δ + 2`, arbitrary starting coloring `c₀`,
and `δ > 0`, the Greedy strategy reaches a Nash equilibrium within `1050 * e^9 * log(n / δ)`
rounds with probability at least `1 - δ`.
The event explicitly requires `greedyTau G k ω ≠ ⊤` so that `greedyTauReal` is never evaluated
on `⊤`. -/
theorem greedy_ccj_theorem [Nonempty V] {k : ℕ} (hk : G.maxDegree + 2 ≤ k) (c₀ : V → Fin k)
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤
      (greedyLaw G k (by omega) c₀).real
        {ω | greedyTau G k ω ≠ ⊤ ∧
          greedyTauReal G k ω ≤ 1050 * Real.exp 9 * Real.log ((Fintype.card V : ℝ) / δ)} := by
  have hk1 : G.maxDegree + 1 ≤ k := by omega
  let P := greedyLaw G k hk1 c₀
  let C : ℝ := 1050 * Real.exp 9
  let n : ℕ := Fintype.card V
  by_cases hδ1 : 1 ≤ δ
  · exact (by linarith : 1 - δ ≤ 0).trans measureReal_nonneg
  · push Not at hδ1
    have hn1 : 1 ≤ n := Fintype.card_pos
    by_cases hn_eq : n = 1
    · -- On a 1-vertex graph every vertex has empty neighborhood, so `greedyTau = 0`.
      have hC_pos : 0 < C := by positivity
      have hlog_pos : 0 < Real.log ((n : ℝ) / δ) := by
        rw [hn_eq, Nat.cast_one]
        exact Real.log_pos (one_lt_div hδ |>.mpr hδ1)
      have hall : ∀ ω : ℕ → (V → Fin k),
          greedyTau G k ω ≠ ⊤ ∧ greedyTauReal G k ω ≤ C * Real.log ((n : ℝ) / δ) := by
        intro ω
        have hzero : greedyTau G k ω = 0 := by
          rw [greedyTau_eq_sup]
          refine le_antisymm (Finset.sup_le fun v _ ↦ ?_) (bot_le : (0 : ℕ∞) ≤ _)
          refine (greedyTauVertex_le_natCast_iff G k v ω 0).mpr ⟨0, le_rfl, ?_⟩
          rw [isHappy_iff_neighborFinset]
          intro u hu
          have hne : u ≠ v := (SimpleGraph.mem_neighborFinset G v u).mp hu |>.ne'
          have hcard_le : 2 ≤ n := Fintype.one_lt_card_iff.mpr ⟨u, v, hne⟩
          omega
        refine ⟨by rw [hzero]; exact ENat.natCast_ne_top 0, ?_⟩
        rw [greedyTauReal_eq_toNat, hzero, ENat.toNat_zero, Nat.cast_zero]
        exact mul_nonneg hC_pos.le hlog_pos.le
      have huniv : {ω : ℕ → (V → Fin k) |
          greedyTau G k ω ≠ ⊤ ∧ greedyTauReal G k ω ≤ C * Real.log ((n : ℝ) / δ)} = Set.univ :=
        Set.eq_univ_of_forall hall
      change 1 - δ ≤ P.real _
      rw [huniv, probReal_univ]
      linarith
    · have hn2 : 2 ≤ n := by omega
      have h2_le_ratio : (2 : ℝ) ≤ (n : ℝ) / δ := by
        rw [le_div_iff₀ hδ]
        have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        nlinarith
      have hlog_gt : (1 / 2 : ℝ) < Real.log ((n : ℝ) / δ) :=
        half_lt_log_two.trans_le (Real.log_le_log (by norm_num) h2_le_ratio)
      have hC_ge : (537600 : ℝ) ≤ C := by
        have h := pow_two_nine_le_exp_nine
        dsimp only [C]
        linarith
      let x : ℝ := (C / 2) * Real.log ((n : ℝ) / δ)
      let m : ℕ := Nat.floor x
      have hx_nonneg : 0 ≤ x := by
        dsimp only [x]
        exact mul_nonneg (by linarith) (by linarith)
      have hm_le : (m : ℝ) ≤ x := Nat.floor_le hx_nonneg
      have hx_lt_m1 : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2m_le : ((2 * m : ℕ) : ℝ) ≤ C * Real.log ((n : ℝ) / δ) := by
        push_cast
        dsimp only [x] at hm_le
        linarith
      have hm_ge : 16384 * Real.log ((n : ℝ) / δ) ≤ (m : ℝ) := by
        have h1 : 16384 * Real.log ((n : ℝ) / δ) + 1 ≤ x := by
          dsimp only [x]
          nlinarith
        linarith
      -- Union bound on `{ω | (2 * m : ℕ∞) < greedyTau G k ω}`.
      have htail_le : P.real {ω | ((2 * m : ℕ) : ℕ∞) < greedyTau G k ω} ≤ δ := by
        have hsub : {ω : ℕ → (V → Fin k) | ((2 * m : ℕ) : ℕ∞) < greedyTau G k ω} ⊆
            ⋃ v ∈ (Finset.univ : Finset V),
              {ω : ℕ → (V → Fin k) | ((2 * m : ℕ) : ℕ∞) < greedyTauVertex G k v ω} := by
          intro ω hω
          simp only [Set.mem_ofPred_eq, greedyTau_eq_sup, Set.mem_iUnion, Finset.mem_univ,
            exists_prop] at hω ⊢
          by_contra hall
          push Not at hall
          have hle : Finset.univ.sup (fun v ↦ greedyTauVertex G k v ω) ≤ ((2 * m : ℕ) : ℕ∞) :=
            Finset.sup_le fun v _ ↦ hall v trivial
          exact not_lt_of_ge hle hω
        have hunion :
            P.real {ω | ((2 * m : ℕ) : ℕ∞) < greedyTau G k ω} ≤
              ∑ v : V, P.real {ω | ((2 * m : ℕ) : ℕ∞) < greedyTauVertex G k v ω} :=
          (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_biUnion_finset_le _ _)
        have hsum_le :
            ∑ v : V, P.real {ω | ((2 * m : ℕ) : ℕ∞) < greedyTauVertex G k v ω} ≤
              (n : ℝ) * (1 - 1 / 16384 : ℝ) ^ m := by
          calc
            ∑ v : V, P.real {ω | ((2 * m : ℕ) : ℕ∞) < greedyTauVertex G k v ω}
              ≤ ∑ _v : V, (1 - 1 / 16384 : ℝ) ^ m :=
                Finset.sum_le_sum fun v _ ↦ greedyTauVertex_tail_even G hk c₀ v m
            _ = (n : ℝ) * (1 - 1 / 16384 : ℝ) ^ m := by
                simp [n]
        have hpow_le : (1 - 1 / 16384 : ℝ) ^ m ≤ Real.exp (-((m : ℝ) / 16384)) := by
          have hbase : (1 - 1 / 16384 : ℝ) ≤ Real.exp (-(1 / 16384 : ℝ)) := by
            have := Real.add_one_le_exp (-(1 / 16384 : ℝ))
            linarith
          calc
            (1 - 1 / 16384 : ℝ) ^ m ≤ (Real.exp (-(1 / 16384 : ℝ))) ^ m :=
              pow_le_pow_left₀ (by norm_num) hbase m
            _ = Real.exp ((m : ℝ) * -(1 / 16384 : ℝ)) := (Real.exp_nat_mul _ m).symm
            _ = Real.exp (-((m : ℝ) / 16384)) := by ring_nf
        have hexp_le : Real.exp (-((m : ℝ) / 16384)) ≤ δ / (n : ℝ) := by
          have hneg : -((m : ℝ) / 16384) ≤ -Real.log ((n : ℝ) / δ) := by linarith
          calc
            Real.exp (-((m : ℝ) / 16384)) ≤ Real.exp (-Real.log ((n : ℝ) / δ)) :=
              Real.exp_le_exp.mpr hneg
            _ = (Real.exp (Real.log ((n : ℝ) / δ)))⁻¹ := Real.exp_neg _
            _ = ((n : ℝ) / δ)⁻¹ := by
                rw [Real.exp_log (div_pos (by exact_mod_cast (by omega : 0 < n)) hδ)]
            _ = δ / (n : ℝ) := inv_div _ _
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        calc
          P.real {ω | ((2 * m : ℕ) : ℕ∞) < greedyTau G k ω}
            ≤ (n : ℝ) * (1 - 1 / 16384 : ℝ) ^ m := hunion.trans hsum_le
          _ ≤ (n : ℝ) * Real.exp (-((m : ℝ) / 16384)) :=
              mul_le_mul_of_nonneg_left hpow_le hn_pos.le
          _ ≤ (n : ℝ) * (δ / (n : ℝ)) := mul_le_mul_of_nonneg_left hexp_le hn_pos.le
          _ = δ := mul_div_cancel₀ δ hn_pos.ne'
      have hmeas_lt :
          MeasurableSet {ω : ℕ → (V → Fin k) | ((2 * m : ℕ) : ℕ∞) < greedyTau G k ω} := by
        have hpre : {ω : ℕ → (V → Fin k) | ((2 * m : ℕ) : ℕ∞) < greedyTau G k ω} =
            greedyTau G k ⁻¹' {x : ℕ∞ | ((2 * m : ℕ) : ℕ∞) < x} := rfl
        rw [hpre]
        exact (measurable_greedyTau G k) MeasurableSet.of_discrete
      have hcompl_ge : 1 - δ ≤ P.real {ω | greedyTau G k ω ≤ ((2 * m : ℕ) : ℕ∞)} := by
        have hset : {ω : ℕ → (V → Fin k) | greedyTau G k ω ≤ ((2 * m : ℕ) : ℕ∞)} =
            {ω : ℕ → (V → Fin k) | ((2 * m : ℕ) : ℕ∞) < greedyTau G k ω}ᶜ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
        rw [hset, measureReal_compl hmeas_lt, probReal_univ]
        linarith
      refine hcompl_ge.trans (measureReal_mono ?_)
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hne : greedyTau G k ω ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hω
      refine ⟨hne, ?_⟩
      rw [greedyTauReal_eq_toNat]
      have htoNat : (greedyTau G k ω).toNat ≤ 2 * m := by
        have hcoe : (((greedyTau G k ω).toNat : ℕ) : ℕ∞) ≤ ((2 * m : ℕ) : ℕ∞) := by
          rwa [ENat.natCast_toNat hne]
        exact_mod_cast hcoe
      have hreal : ((greedyTau G k ω).toNat : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
        exact_mod_cast htoNat
      exact hreal.trans h2m_le

/-- Real-valued corollary of Theorem 1 (``). -/
theorem greedy_ccj_theorem_real [Nonempty V] {k : ℕ} (hk : G.maxDegree + 2 ≤ k) (c₀ : V → Fin k)
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤
      (greedyLaw G k (by omega) c₀).real
        {ω | greedyTauReal G k ω ≤ 1050 * Real.exp 9 * Real.log ((Fintype.card V : ℝ) / δ)} :=
  (greedy_ccj_theorem G hk c₀ hδ).trans (measureReal_mono fun _ h ↦ h.2)

end GreedyAnalysis

section Remark1Triangle

/-- The triangle graph $K_3$ on `Fin 3` used in Remark 1 (lines 197–199). -/
abbrev triangleGraph : SimpleGraph (Fin 3) := ⊤

/-- Initial coloring `(0, 1, 1)` on $K_3$ with $k = 3 = \Delta + 1$ colors. -/
abbrev triangleInitColoring : Fin 3 → Fin 3 :=
  fun i ↦ if i = 0 then 0 else 1

/-- Alternating coloring `(0, 2, 2)` on $K_3$ with $k = 3 = \Delta + 1$ colors. -/
abbrev triangleAltColoring : Fin 3 → Fin 3 :=
  fun i ↦ if i = 0 then 0 else 2

/-- The triangle graph $K_3$ has maximum degree `2`. -/
theorem triangleGraph_maxDegree : triangleGraph.maxDegree = 2 := by
  decide

private theorem triangle_happy_init_0 : isHappy triangleGraph triangleInitColoring 0 := by
  rw [isHappy_iff_neighborFinset]
  intro u hu
  rw [SimpleGraph.mem_neighborFinset] at hu
  fin_cases u <;> simp [triangleGraph, triangleInitColoring] at hu ⊢

private theorem triangle_not_happy_init_1 : ¬ isHappy triangleGraph triangleInitColoring 1 := by
  rw [isHappy_iff_neighborFinset]
  intro h
  have h2 : (2 : Fin 3) ∈ triangleGraph.neighborFinset 1 := by
    rw [SimpleGraph.mem_neighborFinset]; decide
  exact h 2 h2 (by decide)

private theorem triangle_not_happy_init_2 : ¬ isHappy triangleGraph triangleInitColoring 2 := by
  rw [isHappy_iff_neighborFinset]
  intro h
  have h1 : (1 : Fin 3) ∈ triangleGraph.neighborFinset 2 := by
    rw [SimpleGraph.mem_neighborFinset]; decide
  exact h 1 h1 (by decide)

private theorem triangle_happy_alt_0 : isHappy triangleGraph triangleAltColoring 0 := by
  rw [isHappy_iff_neighborFinset]
  intro u hu
  rw [SimpleGraph.mem_neighborFinset] at hu
  fin_cases u <;> simp [triangleGraph, triangleAltColoring] at hu ⊢

private theorem triangle_not_happy_alt_1 : ¬ isHappy triangleGraph triangleAltColoring 1 := by
  rw [isHappy_iff_neighborFinset]
  intro h
  have h2 : (2 : Fin 3) ∈ triangleGraph.neighborFinset 1 := by
    rw [SimpleGraph.mem_neighborFinset]; decide
  exact h 2 h2 (by decide)

private theorem triangle_not_happy_alt_2 : ¬ isHappy triangleGraph triangleAltColoring 2 := by
  rw [isHappy_iff_neighborFinset]
  intro h
  have h1 : (1 : Fin 3) ∈ triangleGraph.neighborFinset 2 := by
    rw [SimpleGraph.mem_neighborFinset]; decide
  exact h 1 h1 (by decide)

private theorem triangle_step_from_init (c' : Fin 3 → Fin 3)
    (hstep : ∀ v : Fin 3, c' v ∈ greedyAvailColors triangleGraph triangleInitColoring v) :
    c' = triangleAltColoring := by
  funext v
  fin_cases v
  · have hv := hstep 0
    rw [greedyAvailColors_of_isHappy triangleGraph triangleInitColoring triangle_happy_init_0,
      Finset.mem_singleton] at hv
    exact hv
  · have hv := hstep 1
    rw [greedyAvailColors_of_not_isHappy triangleGraph triangleInitColoring
      triangle_not_happy_init_1, mem_freeColors, mem_neighborColors] at hv
    change c' 1 = 2
    by_contra hne
    apply hv
    generalize c' 1 = x at hne ⊢
    fin_cases x
    · exact ⟨0, by rw [SimpleGraph.mem_neighborFinset]; decide, rfl⟩
    · exact ⟨2, by rw [SimpleGraph.mem_neighborFinset]; decide, rfl⟩
    · exact absurd rfl hne
  · have hv := hstep 2
    rw [greedyAvailColors_of_not_isHappy triangleGraph triangleInitColoring
      triangle_not_happy_init_2, mem_freeColors, mem_neighborColors] at hv
    change c' 2 = 2
    by_contra hne
    apply hv
    generalize c' 2 = x at hne ⊢
    fin_cases x
    · exact ⟨0, by rw [SimpleGraph.mem_neighborFinset]; decide, rfl⟩
    · exact ⟨1, by rw [SimpleGraph.mem_neighborFinset]; decide, rfl⟩
    · exact absurd rfl hne

private theorem triangle_step_from_alt (c' : Fin 3 → Fin 3)
    (hstep : ∀ v : Fin 3, c' v ∈ greedyAvailColors triangleGraph triangleAltColoring v) :
    c' = triangleInitColoring := by
  funext v
  fin_cases v
  · have hv := hstep 0
    rw [greedyAvailColors_of_isHappy triangleGraph triangleAltColoring triangle_happy_alt_0,
      Finset.mem_singleton] at hv
    exact hv
  · have hv := hstep 1
    rw [greedyAvailColors_of_not_isHappy triangleGraph triangleAltColoring
      triangle_not_happy_alt_1, mem_freeColors, mem_neighborColors] at hv
    change c' 1 = 1
    by_contra hne
    apply hv
    generalize c' 1 = x at hne ⊢
    fin_cases x
    · exact ⟨0, by rw [SimpleGraph.mem_neighborFinset]; decide, rfl⟩
    · exact absurd rfl hne
    · exact ⟨2, by rw [SimpleGraph.mem_neighborFinset]; decide, rfl⟩
  · have hv := hstep 2
    rw [greedyAvailColors_of_not_isHappy triangleGraph triangleAltColoring
      triangle_not_happy_alt_2, mem_freeColors, mem_neighborColors] at hv
    change c' 2 = 1
    by_contra hne
    apply hv
    generalize c' 2 = x at hne ⊢
    fin_cases x
    · exact ⟨0, by rw [SimpleGraph.mem_neighborFinset]; decide, rfl⟩
    · exact absurd rfl hne
    · exact ⟨1, by rw [SimpleGraph.mem_neighborFinset]; decide, rfl⟩

/-- **Remark 1 (Section 1.3, lines 197–199)**:
The assumption $k \ge \Delta + 2$ is crucial for the Greedy strategy. On the triangle graph $K_3$
with $k = 3 = \Delta + 1$ colors starting from `triangleInitColoring`, the Greedy strategy almost
surely oscillates between `(0, 1, 1)` and `(0, 2, 2)`, never reaches a Nash equilibrium, and has
`greedyTau = ⊤`. -/
theorem greedy_triangle_never_converges :
    let hk : triangleGraph.maxDegree + 1 ≤ 3 := by rw [triangleGraph_maxDegree]
    ∀ᵐ ω ∂(greedyLaw triangleGraph 3 hk triangleInitColoring),
      (∀ m : ℕ, ω m = if m % 2 = 0 then triangleInitColoring else triangleAltColoring) ∧
      (∀ m : ℕ, ¬ isNashEquilibrium triangleGraph (ω m)) ∧
      greedyTau triangleGraph 3 ω = ⊤ := by
  intro hk
  let P := greedyLaw triangleGraph 3 hk triangleInitColoring
  have hae0 : ∀ᵐ ω ∂P, ω 0 = triangleInitColoring := by
    have hnull : P {ω | ω 0 ≠ triangleInitColoring} = 0 := by
      have hpre : {ω : ℕ → (Fin 3 → Fin 3) | ω 0 ≠ triangleInitColoring} =
          (fun ω ↦ ω 0) ⁻¹' {c | c ≠ triangleInitColoring} := rfl
      rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete]
      have hmap : P.map (fun ω ↦ ω 0) = Measure.dirac triangleInitColoring := by
        dsimp only [P]
        rw [greedyLaw_eq_markovChainLaw]
        exact TauCeti.Probability.markovChainLaw_map_eval_zero _ _
      rw [hmap, Measure.dirac_apply' _ MeasurableSet.of_discrete]
      simp
    exact ae_iff.mpr (by simpa using hnull)
  filter_upwards [hae0, ae_greedy_step_mem_support triangleGraph 3 hk triangleInitColoring] with
    ω hω0 hstep
  have hcycle : ∀ m : ℕ, ω m = if m % 2 = 0 then triangleInitColoring else triangleAltColoring := by
    intro m
    induction m with
    | zero => simpa using hω0
    | succ m ih =>
      by_cases hm : m % 2 = 0
      · have hsucc : ¬ (m + 1) % 2 = 0 := by omega
        rw [ite_eq_right hsucc]
        rw [ite_eq_left hm] at ih
        have hst := hstep m
        rw [ih] at hst
        exact triangle_step_from_init (ω (m + 1)) hst
      · have hsucc : (m + 1) % 2 = 0 := by omega
        rw [ite_eq_left hsucc]
        rw [ite_eq_right hm] at ih
        have hst := hstep m
        rw [ih] at hst
        exact triangle_step_from_alt (ω (m + 1)) hst
  have hunhappy : ∀ m : ℕ, ¬ isHappy triangleGraph (ω m) 1 := by
    intro m
    rw [hcycle m]
    split_ifs
    · exact triangle_not_happy_init_1
    · exact triangle_not_happy_alt_1
  refine ⟨hcycle, fun m hne ↦ hunhappy m ((isHappy_iff_adj triangleGraph (ω m) 1).mpr
    fun u hu ↦ ((isNashEquilibrium_iff_proper triangleGraph (ω m)).mp hne hu).symm), ?_⟩
  rw [greedyTau_eq_sup, eq_top_iff]
  have h1 : greedyTauVertex triangleGraph 3 1 ω = ⊤ :=
    (greedyTauVertex_eq_top_iff triangleGraph 3 1 ω).mpr hunhappy
  rw [← h1]
  exact Finset.le_sup (f := fun v ↦ greedyTauVertex triangleGraph 3 v ω)
    (Finset.mem_univ (1 : Fin 3))

end Remark1Triangle

end Papers.arxiv_2106_00402
