module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jackson Morris, Fang Song, "Simple vertex
   coloring algorithms", arXiv:2102.07089, https://arxiv.org/abs/2102.07089. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2102_07089.Greedy

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Algorithm 1 (`(1 + ε)Δ-Color`) and Lemma 3 (`arXiv:2102.07089` §3.1)

This module formalizes Algorithm 1 and Lemma 3 (`lemma:lemma 3`) from Section 3.1 of
Morris–Song (`arXiv:2102.07089`):

1. **Algorithm 1 (`(1 + ε)Δ-Color`)**: a genuine Las Vegas `RandomizedQueryAlg` over the product
   probability space `ColorCoins n L = Fin n → ℕ → Fin L` making only pair queries `M[u, v]` and
   breaking immediately on the first conflicting neighbor in `χ(c)`.
2. **Lemma 3 (`lemma:lemma 3`)**: the expected number of queries `𝔼[Q_t]` made while coloring
   vertex `v_t` satisfies `𝔼[Q_t] ≤ t / (L - Δ) ≤ √(n / ε)` whenever `L ≥ (1 + ε) Δ` and
   `Δ ≥ √(n / ε)`.
3. **Total expected queries**: `𝔼[Q(G)] ≤ (n (n - 1) / 2) / (L - Δ)`.

## Main definitions

* `Papers.arxiv_2102_07089.ColorCoins` and `Papers.arxiv_2102_07089.colorCoinsMeasure`:
  independent uniform color trial sequences for each vertex.
* `Papers.arxiv_2102_07089.algo1Strategy` and `Papers.arxiv_2102_07089.algo1Alg`:
  Algorithm 1 as a `RandomizedQueryAlg`.

## Main results

* `Papers.arxiv_2102_07089.algo1_isLasVegasColoring`: zero-error a.s.-halting correctness of
  Algorithm 1.
* `Papers.arxiv_2102_07089.lemma3_vertex_expected_queries_le` and
  `Papers.arxiv_2102_07089.lemma3_vertex_expected_queries_sqrt`: Lemma 3 (`lemma:lemma 3`).
* `Papers.arxiv_2102_07089.algo1_expected_queries_le`: total expected query bound.
-/

public section

namespace Papers.arxiv_2102_07089

open Finset MeasureTheory

/-! ### Part A: Sample Space and Product Probability Measure -/

/-- Coin space for Algorithm 1: an infinite sequence of color trials in `Fin L` per vertex. -/
public abbrev ColorCoins (n L : ℕ) : Type :=
  Fin n → ℕ → Fin L

/-- Uniform probability measure on `Fin L` (`L > 0`). -/
noncomputable def uniformFinMeasure {L : ℕ} (hL : 0 < L) : Measure (Fin L) :=
  let _ : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  (Cslib.Probability.PMF.uniformOfFintype (Fin L)).toMeasure

private instance instIsProbUniformFin {L : ℕ} (hL : 0 < L) :
    IsProbabilityMeasure (uniformFinMeasure hL) := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  unfold uniformFinMeasure
  infer_instance

private theorem uniformFinMeasure_apply_finset {L : ℕ} (hL : 0 < L) (s : Finset (Fin L)) :
    uniformFinMeasure hL (s : Set (Fin L)) = (s.card : ENNReal) / (L : ENNReal) := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  unfold uniformFinMeasure
  rw [PMF.toMeasure_apply_finset]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, sum_const,
    nsmul_eq_mul, div_eq_mul_inv]

/-- Infinite product measure of i.i.d. uniform trials on `ℕ → Fin L`. -/
noncomputable def trialMeasure {L : ℕ} (hL : 0 < L) : Measure (ℕ → Fin L) :=
  Measure.infinitePi fun _ : ℕ => uniformFinMeasure hL

private instance instIsProbTrialMeasure {L : ℕ} (hL : 0 < L) :
    IsProbabilityMeasure (trialMeasure hL) := by
  unfold trialMeasure
  infer_instance

/-- Full product probability measure on `ColorCoins n L = Fin n → ℕ → Fin L`. -/
noncomputable def colorCoinsMeasure (n : ℕ) {L : ℕ} (hL : 0 < L) : Measure (ColorCoins n L) :=
  Measure.pi fun _ : Fin n => trialMeasure hL

/-- `colorCoinsMeasure n hL` is a probability measure. -/
theorem isProbabilityMeasure_colorCoinsMeasure (n : ℕ) {L : ℕ} (hL : 0 < L) :
    IsProbabilityMeasure (colorCoinsMeasure n hL) := by
  unfold colorCoinsMeasure
  infer_instance

private instance instIsProbColorCoins {n L : ℕ} (hL : 0 < L) :
    IsProbabilityMeasure (colorCoinsMeasure n hL) :=
  isProbabilityMeasure_colorCoinsMeasure n hL

/-! ### Part B: Algorithm 1 State-Machine Strategy and Simulation -/

/-- Extract the sequence of Boolean answers to pair queries from a `QueryHistory`. -/
private def pairAnswers {n : ℕ} (hist : QueryHistory n) : List Bool :=
  hist.filterMap fun st =>
    match st with
    | ⟨.pair _ _, b⟩ => some b
    | ⟨.neighbor _ _, _⟩ => none

private theorem pairAnswers_append_pair {n : ℕ} (hist : QueryHistory n) (u v : Fin n) (b : Bool) :
    pairAnswers (hist ++ [⟨.pair u v, b⟩]) = pairAnswers hist ++ [b] := by
  simp [pairAnswers, List.filterMap_append]

/-- Replay Algorithm 1 (`main.tex:451–463`) from the list of prior pair-query answers:
for `v = 0, ..., n - 1`, try `c = ω v k` (`k = 0, 1, ...`), scanning prior vertices `u < v` with
`col u = c` and querying `M[u, v]`, breaking immediately to trial `k + 1` upon `true`. -/
private def algo1Replay {n L : ℕ} (ω : ColorCoins n L)
    (answers : List Bool) (v : ℕ) (col : Fin n → Fin L) (k : ℕ) (u : ℕ) :
    (Fin n → Fin L) ⊕ GraphQuery n :=
  if hv : v < n then
    let c := ω ⟨v, hv⟩ k
    if hu : u < v then
      if col ⟨u, by omega⟩ = c then
        match answers with
        | [] => .inr (.pair ⟨u, by omega⟩ ⟨v, hv⟩)
        | true :: rest => algo1Replay ω rest v col (k + 1) 0
        | false :: rest => algo1Replay ω rest v col k (u + 1)
      else
        algo1Replay ω answers v col k (u + 1)
    else
      algo1Replay ω answers (v + 1) (Function.update col ⟨v, hv⟩ c) 0 0
  else
    .inl col
termination_by (answers.length, n - v, v - u)

/-- Deterministic query strategy for Algorithm 1 given coin sequence `ω : ColorCoins n L`. -/
def algo1Strategy {n L : ℕ} (hL : 0 < L) (ω : ColorCoins n L) :
    QueryStrategy n (Fin n → Fin L) := fun hist =>
  algo1Replay ω (pairAnswers hist) 0 (fun _ => ⟨0, hL⟩) 0 0

/-- `algo1Replay` depends only on `ω i j` for `j ≤ k + answers.length`. -/
private theorem algo1Replay_congr {n L : ℕ} {ω₁ ω₂ : ColorCoins n L}
    (answers : List Bool) (v : ℕ) (col : Fin n → Fin L) (k u : ℕ)
    (hω : ∀ (i : Fin n) (j : ℕ), j ≤ k + answers.length → ω₁ i j = ω₂ i j) :
    algo1Replay ω₁ answers v col k u = algo1Replay ω₂ answers v col k u := by
  unfold algo1Replay
  by_cases hv : v < n
  · simp only [hv, ↓reduceDIte]
    have hc : ω₁ ⟨v, hv⟩ k = ω₂ ⟨v, hv⟩ k := hω ⟨v, hv⟩ k (by omega)
    rw [hc]
    by_cases hu : u < v
    · simp only [hu, ↓reduceDIte]
      by_cases hcol : col ⟨u, by omega⟩ = ω₂ ⟨v, hv⟩ k
      · simp only [hcol, ↓reduceIte]
        cases answers with
        | nil => rfl
        | cons b rest =>
          cases b
          · exact algo1Replay_congr rest v col k (u + 1) fun i j hj => hω i j (by simp; omega)
          · exact algo1Replay_congr rest v col (k + 1) 0 fun i j hj => hω i j (by simp; omega)
      · simp only [hcol, ↓reduceIte]
        exact algo1Replay_congr answers v col k (u + 1) hω
    · simp only [hu, ↓reduceDIte]
      exact algo1Replay_congr answers (v + 1) (Function.update col ⟨v, hv⟩ (ω₂ ⟨v, hv⟩ k)) 0 0
        fun i j hj => hω i j (by omega)
  · simp only [hv, ↓reduceDIte]
termination_by (answers.length, n - v, v - u)

private theorem pairAnswers_length_le {n : ℕ} (hist : QueryHistory n) :
    (pairAnswers hist).length ≤ hist.length :=
  List.length_filterMap_le _ hist

private theorem algo1Strategy_congr {n L : ℕ} (hL : 0 < L) {ω₁ ω₂ : ColorCoins n L}
    (hist : QueryHistory n) (hω : ∀ (i : Fin n) (j : ℕ), j ≤ hist.length → ω₁ i j = ω₂ i j) :
    algo1Strategy hL ω₁ hist = algo1Strategy hL ω₂ hist :=
  algo1Replay_congr (pairAnswers hist) 0 (fun _ => ⟨0, hL⟩) 0 0 fun i j hj =>
    hω i j (hj.trans (by simpa using pairAnswers_length_le hist))

private theorem runStepsFrom_algo1_congr {n L : ℕ} (hL : 0 < L)
    {G : SimpleGraph (Fin n)} (O : GraphOracle G) {ω₁ ω₂ : ColorCoins n L} :
    ∀ (fuel : ℕ) (hist : QueryHistory n),
      (∀ (i : Fin n) (j : ℕ), j ≤ hist.length + fuel → ω₁ i j = ω₂ i j) →
      runStepsFrom (algo1Strategy hL ω₁) O fuel hist =
        runStepsFrom (algo1Strategy hL ω₂) O fuel hist
  | 0, hist, hω => by
    have hS := algo1Strategy_congr hL hist fun i j hj => hω i j (by omega)
    cases h1 : algo1Strategy hL ω₁ hist with
    | inl a =>
      rw [runStepsFrom_of_inl _ O 0 hist h1, runStepsFrom_of_inl _ O 0 hist (hS ▸ h1)]
    | inr q =>
      rw [runStepsFrom_zero_of_inr _ O hist h1, runStepsFrom_zero_of_inr _ O hist (hS ▸ h1)]
  | fuel + 1, hist, hω => by
    have hS := algo1Strategy_congr hL hist fun i j hj => hω i j (by omega)
    cases h1 : algo1Strategy hL ω₁ hist with
    | inl a =>
      rw [runStepsFrom_of_inl _ O (fuel + 1) hist h1,
        runStepsFrom_of_inl _ O (fuel + 1) hist (hS ▸ h1)]
    | inr q =>
      rw [runStepsFrom_succ_of_inr _ O fuel hist h1,
        runStepsFrom_succ_of_inr _ O fuel hist (hS ▸ h1)]
      exact runStepsFrom_algo1_congr hL O fuel (hist ++ [⟨q, O.answer q⟩]) fun i j hj =>
        hω i j (by simp only [List.length_append, List.length_singleton] at hj; omega)

/-- Algorithm 1 (`(1 + ε)Δ-Color`, `main.tex:451–463`) packaged as a `RandomizedQueryAlg`. -/
noncomputable def algo1Alg (n : ℕ) {L : ℕ} (hL : 0 < L) :
    RandomizedQueryAlg (ColorCoins n L) n (Fin n → Fin L) where
  μ := colorCoinsMeasure n hL
  isProb := inferInstance
  strat := algo1Strategy hL
  measurable_runSteps := by
    intro G O fuel E
    let proj : ColorCoins n L → (Fin n → Fin (fuel + 1) → Fin L) :=
      fun ω i j => ω i j.val
    let embed : (Fin n → Fin (fuel + 1) → Fin L) → ColorCoins n L :=
      fun f i j => if hj : j < fuel + 1 then f i ⟨j, hj⟩ else ⟨0, hL⟩
    have hproj_meas : Measurable proj := by
      refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
      exact (measurable_pi_apply j.val).comp (measurable_pi_apply i)
    have hfac : (fun ω => runSteps (algo1Strategy hL ω) O fuel) =
        (fun f => runSteps (algo1Strategy hL (embed f)) O fuel) ∘ proj := by
      funext ω
      simp only [Function.comp_apply, runSteps_eq_runStepsFrom]
      refine runStepsFrom_algo1_congr hL O fuel [] fun i j hj => ?_
      have hj' : j < fuel + 1 := by simp only [List.length_nil, zero_add] at hj; omega
      simp only [embed, proj, hj', ↓reduceDIte]
    rw [hfac, Set.preimage_comp]
    exact hproj_meas MeasurableSet.of_discrete

/-- The measure of `algo1Alg n hL` is `colorCoinsMeasure n hL`. -/
theorem algo1Alg_μ (n : ℕ) {L : ℕ} (hL : 0 < L) :
    (algo1Alg n hL).μ = colorCoinsMeasure n hL := by rfl

/-- The strategy map of `algo1Alg n hL` is `algo1Strategy hL`. -/
theorem algo1Alg_strat (n : ℕ) {L : ℕ} (hL : 0 < L) :
    (algo1Alg n hL).strat = algo1Strategy hL := by rfl

/-! ### Part C: Correctness and Exact Per-Vertex Query Accounting -/

/-- Whether color `c` has no conflicting earlier neighbor `u < v` under partial coloring `col`. -/
public abbrev isValidColorAt {n L : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Fin L)
    (v : Fin n) (c : Fin L) : Prop :=
  ∀ u : Fin n, u.val < v.val → col u = c → ¬ G.Adj u v

/-- Number of pair queries made during one trial of color `c` at vertex `v` scanning `[u, v)`. -/
private def trialCostFrom {n L : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (col : Fin n → Fin L) (v : Fin n) (c : Fin L) (u : ℕ) : ℕ :=
  if hu : u < v.val then
    if col ⟨u, by omega⟩ = c then
      if G.Adj ⟨u, by omega⟩ v then 1
      else 1 + trialCostFrom G col v c (u + 1)
    else
      trialCostFrom G col v c (u + 1)
  else 0
termination_by v.val - u

/-- Number of earlier vertices `u < v` currently assigned color `c` (`|χ_v(c)|`). -/
def colorClassSize {n L : ℕ} (col : Fin n → Fin L) (v : Fin n) (c : Fin L) : ℕ :=
  (univ.filter fun u : Fin n => u.val < v.val ∧ col u = c).card

private theorem trialCostFrom_le {n L : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (col : Fin n → Fin L) (v : Fin n) (c : Fin L) (u : ℕ) :
    trialCostFrom G col v c u ≤
      (univ.filter fun w : Fin n => u ≤ w.val ∧ w.val < v.val ∧ col w = c).card := by
  unfold trialCostFrom
  split_ifs with hu hcol hadj
  · exact Finset.card_pos.mpr ⟨⟨u, by omega⟩, mem_filter.mpr ⟨mem_univ _, le_rfl, hu, hcol⟩⟩
  · have hih := trialCostFrom_le G col v c (u + 1)
    have hsplit : (univ.filter fun w : Fin n => u ≤ w.val ∧ w.val < v.val ∧ col w = c) =
        insert ⟨u, by omega⟩
          (univ.filter fun w : Fin n => u + 1 ≤ w.val ∧ w.val < v.val ∧ col w = c) := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩
        by_cases heq : w.val = u
        · exact Or.inl heq
        · exact Or.inr ⟨by omega, h2, h3⟩
      · rintro (heq | ⟨h1, h2, h3⟩)
        · have hw : w = ⟨u, by omega⟩ := Fin.ext heq
          rw [hw]; exact ⟨le_rfl, hu, congrArg Fin.val hcol⟩
        · exact ⟨by omega, h2, h3⟩
    rw [hsplit, card_insert_of_notMem (by simp [Fin.ext_iff])]
    omega
  · have hih := trialCostFrom_le G col v c (u + 1)
    have hsub : (univ.filter fun w : Fin n => u + 1 ≤ w.val ∧ w.val < v.val ∧ col w = c) ⊆
        (univ.filter fun w : Fin n => u ≤ w.val ∧ w.val < v.val ∧ col w = c) := by
      intro w hw; simp only [mem_filter, mem_univ, true_and] at hw ⊢; exact ⟨by omega, hw.2⟩
    exact hih.trans (card_le_card hsub)
  · exact Nat.zero_le _
termination_by v.val - u

private theorem trialCostFrom_zero_le {n L : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (col : Fin n → Fin L) (v : Fin n) (c : Fin L) :
    trialCostFrom G col v c 0 ≤ colorClassSize col v c := by
  simpa [colorClassSize] using trialCostFrom_le G col v c 0

/-- Single-trial simulation of `algo1Strategy` starting at `(v, col, k, u)`. -/
private theorem algo1_trial_sim {n L : ℕ} (hL : 0 < L) (ω : ColorCoins n L)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (O : GraphOracle G)
    (v : Fin n) (col : Fin n → Fin L) (k u : ℕ) (hist : QueryHistory n) (rem : ℕ)
    (hstate : ∀ extra : List Bool,
      algo1Replay ω (pairAnswers hist ++ extra) 0 (fun _ => ⟨0, hL⟩) 0 0 =
        algo1Replay ω extra v.val col k u) :
    ∃ hist' : QueryHistory n,
      hist'.length = hist.length + trialCostFrom G col v (ω v k) u ∧
      runStepsFrom (algo1Strategy hL ω) O (trialCostFrom G col v (ω v k) u + rem) hist =
        runStepsFrom (algo1Strategy hL ω) O rem hist' ∧
      if (∀ w : Fin n, u ≤ w.val → w.val < v.val → col w = ω v k → ¬ G.Adj w v) then
        ∀ extra : List Bool,
          algo1Replay ω (pairAnswers hist' ++ extra) 0 (fun _ => ⟨0, hL⟩) 0 0 =
            algo1Replay ω extra (v.val + 1) (Function.update col v (ω v k)) 0 0
      else
        ∀ extra : List Bool,
          algo1Replay ω (pairAnswers hist' ++ extra) 0 (fun _ => ⟨0, hL⟩) 0 0 =
            algo1Replay ω extra v.val col (k + 1) 0 := by
  have hv_eta : (⟨v.val, v.isLt⟩ : Fin n) = v := Fin.eta v v.isLt
  by_cases hu : u < v.val
  · by_cases hcol : col ⟨u, by omega⟩ = ω v k
    · by_cases hadj : G.Adj ⟨u, by omega⟩ v
      · have hcost : trialCostFrom G col v (ω v k) u = 1 := by
          unfold trialCostFrom; simp [hu, hcol, hadj]
        have hq : algo1Strategy hL ω hist = .inr (.pair ⟨u, by omega⟩ v) := by
          have h0 := hstate []
          simp only [List.append_nil] at h0
          unfold algo1Strategy; rw [h0]; unfold algo1Replay
          simp only [v.isLt, hu, hv_eta, ↓reduceDIte, hcol, ↓reduceIte]
        have hans : O.answer (.pair ⟨u, by omega⟩ v) = true :=
          (O.answer_pair_eq_true_iff ⟨u, by omega⟩ v).mpr hadj
        let hist' := hist ++ [⟨.pair ⟨u, by omega⟩ v, O.answer (.pair ⟨u, by omega⟩ v)⟩]
        have hnot_all : ¬ ∀ w : Fin n, u ≤ w.val → w.val < v.val → col w = ω v k → ¬ G.Adj w v :=
          fun hall => hall ⟨u, by omega⟩ le_rfl hu hcol hadj
        refine ⟨hist', by simp [hist', hcost], ?_, ?_⟩
        · rw [hcost, Nat.add_comm 1 rem, runStepsFrom_succ_of_inr _ O rem hist hq]
        · split_ifs
          intro extra
          rw [show pairAnswers hist' ++ extra = pairAnswers hist ++ (true :: extra) by
            simp [hist', hans, pairAnswers_append_pair]]
          rw [hstate (true :: extra)]
          conv_lhs => unfold algo1Replay
          simp only [v.isLt, hu, hv_eta, ↓reduceDIte, hcol, ↓reduceIte]
      · have hcost : trialCostFrom G col v (ω v k) u =
            1 + trialCostFrom G col v (ω v k) (u + 1) := by
          conv_lhs => unfold trialCostFrom
          simp only [hu, ↓reduceDIte, hcol, hadj, ↓reduceIte]
        have hq : algo1Strategy hL ω hist = .inr (.pair ⟨u, by omega⟩ v) := by
          have h0 := hstate []
          simp only [List.append_nil] at h0
          unfold algo1Strategy; rw [h0]; unfold algo1Replay
          simp only [v.isLt, hu, hv_eta, ↓reduceDIte, hcol, ↓reduceIte]
        have hans : O.answer (.pair ⟨u, by omega⟩ v) = false := by
          cases h : O.answer (.pair ⟨u, by omega⟩ v)
          · rfl
          · exact False.elim (hadj ((O.answer_pair_eq_true_iff ⟨u, by omega⟩ v).mp h))
        let hist1 := hist ++ [⟨.pair ⟨u, by omega⟩ v, O.answer (.pair ⟨u, by omega⟩ v)⟩]
        have hstate1 : ∀ extra : List Bool,
            algo1Replay ω (pairAnswers hist1 ++ extra) 0 (fun _ => ⟨0, hL⟩) 0 0 =
              algo1Replay ω extra v.val col k (u + 1) := by
          intro extra
          rw [show pairAnswers hist1 ++ extra = pairAnswers hist ++ (false :: extra) by
            simp [hist1, hans, pairAnswers_append_pair]]
          rw [hstate (false :: extra)]
          conv_lhs => unfold algo1Replay
          simp only [v.isLt, hu, hv_eta, ↓reduceDIte, hcol, ↓reduceIte]
        obtain ⟨hist', hlen', hrun', hpost'⟩ :=
          algo1_trial_sim hL ω O v col k (u + 1) hist1 rem hstate1
        have hiff : (∀ w : Fin n, u ≤ w.val → w.val < v.val → col w = ω v k → ¬ G.Adj w v) ↔
            (∀ w : Fin n, u + 1 ≤ w.val → w.val < v.val → col w = ω v k → ¬ G.Adj w v) := by
          constructor
          · intro h w h1 h2 hc; exact h w (by omega) h2 hc
          · intro h w h1 h2 hc
            by_cases hwu : w.val = u
            · have : w = ⟨u, by omega⟩ := Fin.ext hwu
              rw [this]; exact hadj
            · exact h w (by omega) h2 hc
        refine ⟨hist', ?_, ?_, ?_⟩
        · rw [hcost]; simp only [hist1, List.length_append, List.length_singleton] at hlen'; omega
        · rw [hcost]
          have hstep : 1 + trialCostFrom G col v (ω v k) (u + 1) + rem =
              (trialCostFrom G col v (ω v k) (u + 1) + rem) + 1 := by omega
          rw [hstep, runStepsFrom_succ_of_inr _ O _ hist hq]
          exact hrun'
        · simpa only [hiff] using hpost'
    · have hcost : trialCostFrom G col v (ω v k) u = trialCostFrom G col v (ω v k) (u + 1) := by
        conv_lhs => unfold trialCostFrom
        simp only [hu, ↓reduceDIte, hcol, ↓reduceIte]
      have hstate1 : ∀ extra : List Bool,
          algo1Replay ω (pairAnswers hist ++ extra) 0 (fun _ => ⟨0, hL⟩) 0 0 =
            algo1Replay ω extra v.val col k (u + 1) := by
        intro extra
        rw [hstate extra]
        conv_lhs => unfold algo1Replay
        simp only [v.isLt, hu, hv_eta, ↓reduceDIte, hcol, ↓reduceIte]
      obtain ⟨hist', hlen', hrun', hpost'⟩ :=
        algo1_trial_sim hL ω O v col k (u + 1) hist rem hstate1
      have hiff : (∀ w : Fin n, u ≤ w.val → w.val < v.val → col w = ω v k → ¬ G.Adj w v) ↔
          (∀ w : Fin n, u + 1 ≤ w.val → w.val < v.val → col w = ω v k → ¬ G.Adj w v) := by
        constructor
        · intro h w h1 h2 hc; exact h w (by omega) h2 hc
        · intro h w h1 h2 hc
          by_cases hwu : w.val = u
          · have : w = ⟨u, by omega⟩ := Fin.ext hwu
            rw [this] at hc; exact False.elim (hcol hc)
          · exact h w (by omega) h2 hc
      rw [hcost]
      exact ⟨hist', hlen', hrun', by simpa only [hiff] using hpost'⟩
  · have hcost : trialCostFrom G col v (ω v k) u = 0 := by
      unfold trialCostFrom; simp [hu]
    have hall : ∀ w : Fin n, u ≤ w.val → w.val < v.val → col w = ω v k → ¬ G.Adj w v :=
      fun _ h1 h2 _ => by omega
    rw [hcost]
    refine ⟨hist, by omega, by simp, ?_⟩
    split_ifs
    intro extra
    rw [hstate extra]
    conv_lhs => unfold algo1Replay
    simp only [v.isLt, hu, hv_eta, ↓reduceDIte]
termination_by v.val - u

/-- Helper for zero-query prefix validity when `algo1Replay ω []` terminates with `.inl out`. -/
private theorem algo1Replay_nil_valid {n L : ℕ} (ω : ColorCoins n L)
    {G : SimpleGraph (Fin n)} (out : Fin n → Fin L)
    (v : ℕ) (col : Fin n → Fin L) (k u : ℕ)
    (hpr : ∀ (a b : Fin n), a.val < v → b.val < v → G.Adj a b → col a ≠ col b)
    (hch : ∀ (hv : v < n) (w : Fin n), w.val < u → w.val < v →
      col w = ω ⟨v, hv⟩ k → ¬ G.Adj w ⟨v, hv⟩)
    (heq : algo1Replay ω [] v col k u = .inl out) :
    IsValidColoring G out := by
  unfold algo1Replay at heq
  by_cases hv : v < n
  · simp only [hv, ↓reduceDIte] at heq
    by_cases hu : u < v
    · simp only [hu, ↓reduceDIte] at heq
      by_cases hcol : col ⟨u, by omega⟩ = ω ⟨v, hv⟩ k
      · simp only [hcol, ↓reduceIte] at heq; cases heq
      · simp only [hcol, ↓reduceIte] at heq
        exact algo1Replay_nil_valid ω out v col k (u + 1) hpr
          (fun hv' w hw1 hw2 hwc => by
            by_cases hwu : w.val = u
            · have : w = ⟨u, by omega⟩ := Fin.ext hwu
              rw [this] at hwc; exact False.elim (hcol hwc)
            · exact hch hv' w (by omega) hw2 hwc) heq
    · simp only [hu, ↓reduceDIte] at heq
      refine algo1Replay_nil_valid ω out (v + 1) (Function.update col ⟨v, hv⟩ (ω ⟨v, hv⟩ k)) 0 0
        (fun a b ha hb hadj => ?_) (fun _ _ h0 _ _ => by omega) heq
      by_cases hav : a = ⟨v, hv⟩
      · by_cases hbv : b = ⟨v, hv⟩
        · subst hav hbv; exact False.elim (G.loopless.irrefl _ hadj)
        · subst hav
          have hblt : b.val < v := by have : b.val ≠ v := fun heq => hbv (Fin.ext heq); omega
          rw [Function.update_self, Function.update_of_ne hbv]
          intro heqc
          exact hch hv b (by omega) hblt heqc.symm hadj.symm
      · by_cases hbv : b = ⟨v, hv⟩
        · subst hbv
          have halt : a.val < v := by have : a.val ≠ v := fun heq => hav (Fin.ext heq); omega
          rw [Function.update_self, Function.update_of_ne hav]
          intro heqc
          exact hch hv a (by omega) halt heqc hadj
        · have halt : a.val < v := by have : a.val ≠ v := fun heq => hav (Fin.ext heq); omega
          have hblt : b.val < v := by have : b.val ≠ v := fun heq => hbv (Fin.ext heq); omega
          rw [Function.update_of_ne hav, Function.update_of_ne hbv]
          exact hpr a b halt hblt hadj
  · simp only [hv, ↓reduceDIte] at heq
    cases heq
    exact isValidColoring_iff.mpr fun a b hadj => hpr a b (by omega) (by omega) hadj
termination_by (n - v, v - u)

/-- Helper advancing zero-query transitions in `algo1_valid_of_runStepsFrom`. -/
private theorem algo1_valid_step_aux {n L : ℕ} (hL : 0 < L) (ω : ColorCoins n L)
    {G : SimpleGraph (Fin n)} (O : GraphOracle G) (fuel : ℕ) (hist : QueryHistory n)
    (out : Fin n → Fin L) (q : ℕ)
    (ih : ∀ (hist' : QueryHistory n) (v' : ℕ) (col' : Fin n → Fin L) (k' u' : ℕ),
      (∀ (a b : Fin n), a.val < v' → b.val < v' → G.Adj a b → col' a ≠ col' b) →
      (∀ (hv : v' < n) (w : Fin n), w.val < u' → w.val < v' →
        col' w = ω ⟨v', hv⟩ k' → ¬ G.Adj w ⟨v', hv⟩) →
      (∀ extra : List Bool,
        algo1Replay ω (pairAnswers hist' ++ extra) 0 (fun _ => ⟨0, hL⟩) 0 0 =
          algo1Replay ω extra v' col' k' u') →
      runStepsFrom (algo1Strategy hL ω) O fuel hist' = some (out, q) →
      IsValidColoring G out)
    (v : ℕ) (col : Fin n → Fin L) (k u : ℕ)
    (hpr : ∀ (a b : Fin n), a.val < v → b.val < v → G.Adj a b → col a ≠ col b)
    (hch : ∀ (hv : v < n) (w : Fin n), w.val < u → w.val < v →
      col w = ω ⟨v, hv⟩ k → ¬ G.Adj w ⟨v, hv⟩)
    (hst : ∀ extra : List Bool,
      algo1Replay ω (pairAnswers hist ++ extra) 0 (fun _ => ⟨0, hL⟩) 0 0 =
        algo1Replay ω extra v col k u)
    (hrun : runStepsFrom (algo1Strategy hL ω) O (fuel + 1) hist = some (out, q)) :
    IsValidColoring G out := by
  by_cases hv : v < n
  · by_cases hu : u < v
    · have hun : u < n := by omega
      by_cases hcol : col ⟨u, hun⟩ = ω ⟨v, hv⟩ k
      · have hS : algo1Strategy hL ω hist = .inr (.pair ⟨u, hun⟩ ⟨v, hv⟩) := by
          have h0 := hst []; simp only [List.append_nil] at h0
          unfold algo1Strategy; rw [h0]; unfold algo1Replay
          simp only [hv, hu, ↓reduceDIte, hcol, ↓reduceIte]
        rw [runStepsFrom_succ_of_inr _ O fuel hist hS] at hrun
        cases hb : O.answer (.pair ⟨u, hun⟩ ⟨v, hv⟩) with
        | true =>
          refine ih (hist ++ [⟨.pair ⟨u, hun⟩ ⟨v, hv⟩, true⟩]) v col (k + 1) 0
            hpr (fun _ _ h0 _ _ => by omega) (fun extra => ?_) (by rwa [hb] at hrun)
          rw [pairAnswers_append_pair, List.append_assoc, List.singleton_append, hst]
          conv_lhs => unfold algo1Replay
          simp only [hv, hu, ↓reduceDIte, hcol, ↓reduceIte]
        | false =>
          have hnadj : ¬ G.Adj ⟨u, hun⟩ ⟨v, hv⟩ := fun hadj => by
            have := (O.answer_pair_eq_true_iff ⟨u, hun⟩ ⟨v, hv⟩).mpr hadj
            rw [hb] at this; cases this
          refine ih (hist ++ [⟨.pair ⟨u, hun⟩ ⟨v, hv⟩, false⟩]) v col k (u + 1)
            hpr (fun hv' w hw1 hw2 hwc => ?_) (fun extra => ?_) (by rwa [hb] at hrun)
          · by_cases hwu : w.val = u
            · have : w = ⟨u, hun⟩ := Fin.ext hwu
              rw [this]; exact hnadj
            · exact hch hv' w (by omega) hw2 hwc
          · rw [pairAnswers_append_pair, List.append_assoc, List.singleton_append, hst]
            conv_lhs => unfold algo1Replay
            simp only [hv, hu, ↓reduceDIte, hcol, ↓reduceIte]
      · exact algo1_valid_step_aux hL ω O fuel hist out q ih v col k (u + 1) hpr
          (fun hv' w hw1 hw2 hwc => by
            by_cases hwu : w.val = u
            · have : w = ⟨u, by omega⟩ := Fin.ext hwu
              rw [this] at hwc; exact False.elim (hcol hwc)
            · exact hch hv' w (by omega) hw2 hwc)
          (fun extra => by
            rw [hst extra]; conv_lhs => unfold algo1Replay
            simp only [hv, hu, ↓reduceDIte, hcol, ↓reduceIte]) hrun
    · refine algo1_valid_step_aux hL ω O fuel hist out q ih (v + 1)
        (Function.update col ⟨v, hv⟩ (ω ⟨v, hv⟩ k)) 0 0
        (fun a b ha hb hadj => ?_) (fun _ _ h0 _ _ => by omega)
        (fun extra => by
          rw [hst extra]; conv_lhs => unfold algo1Replay
          simp only [hv, hu, ↓reduceDIte]) hrun
      by_cases hav : a = ⟨v, hv⟩
      · by_cases hbv : b = ⟨v, hv⟩
        · subst hav hbv; exact False.elim (G.loopless.irrefl _ hadj)
        · subst hav
          have hblt : b.val < v := by have : b.val ≠ v := fun heq => hbv (Fin.ext heq); omega
          rw [Function.update_self, Function.update_of_ne hbv]
          intro heqc
          exact hch hv b (by omega) hblt heqc.symm hadj.symm
      · by_cases hbv : b = ⟨v, hv⟩
        · subst hbv
          have halt : a.val < v := by have : a.val ≠ v := fun heq => hav (Fin.ext heq); omega
          rw [Function.update_self, Function.update_of_ne hav]
          intro heqc
          exact hch hv a (by omega) halt heqc hadj
        · have halt : a.val < v := by have : a.val ≠ v := fun heq => hav (Fin.ext heq); omega
          have hblt : b.val < v := by have : b.val ≠ v := fun heq => hbv (Fin.ext heq); omega
          rw [Function.update_of_ne hav, Function.update_of_ne hbv]
          exact hpr a b halt hblt hadj
  · have hS : algo1Strategy hL ω hist = .inl col := by
      have h0 := hst []; simp only [List.append_nil] at h0
      unfold algo1Strategy; rw [h0]; unfold algo1Replay; simp [hv]
    rw [runStepsFrom_of_inl _ O (fuel + 1) hist hS] at hrun
    have hc : col = out := (Prod.mk.inj (Option.some.inj hrun)).1
    subst hc
    exact isValidColoring_iff.mpr fun a b hadj => hpr a b (by omega) (by omega) hadj
termination_by (n - v, v - u)

/-- Direct correctness invariant on `runStepsFrom` for `algo1Strategy`. -/
private theorem algo1_valid_of_runStepsFrom {n L : ℕ} (hL : 0 < L) (ω : ColorCoins n L)
    {G : SimpleGraph (Fin n)} (O : GraphOracle G) :
    ∀ (fuel : ℕ) (hist : QueryHistory n) (v : ℕ) (col : Fin n → Fin L) (k u : ℕ)
      (out : Fin n → Fin L) (q : ℕ),
      (∀ (a b : Fin n), a.val < v → b.val < v → G.Adj a b → col a ≠ col b) →
      (∀ (hv : v < n) (w : Fin n), w.val < u → w.val < v →
        col w = ω ⟨v, hv⟩ k → ¬ G.Adj w ⟨v, hv⟩) →
      (∀ extra : List Bool,
        algo1Replay ω (pairAnswers hist ++ extra) 0 (fun _ => ⟨0, hL⟩) 0 0 =
          algo1Replay ω extra v col k u) →
      runStepsFrom (algo1Strategy hL ω) O fuel hist = some (out, q) →
      IsValidColoring G out
  | 0, hist, v, col, k, u, out, q, hpref, hchk, hstate, hrun => by
    cases hS : algo1Strategy hL ω hist with
    | inl a =>
      rw [runStepsFrom_of_inl _ O 0 hist hS] at hrun
      have ha : a = out := (Prod.mk.inj (Option.some.inj hrun)).1
      subst ha
      have h0 := hstate []
      simp only [List.append_nil] at h0
      unfold algo1Strategy at hS
      rw [h0] at hS
      exact algo1Replay_nil_valid ω a v col k u hpref hchk hS
    | inr qr =>
      rw [runStepsFrom_zero_of_inr _ O hist hS] at hrun
      cases hrun
  | fuel + 1, hist, v, col, k, u, out, q, hpref, hchk, hstate, hrun =>
    algo1_valid_step_aux hL ω O fuel hist out q
      (fun hist' v' col' k' u' h1 h2 h3 h4 =>
        algo1_valid_of_runStepsFrom hL ω O fuel hist' v' col' k' u' out q h1 h2 h3 h4)
      v col k u hpref hchk hstate hrun

/-- Every halting execution of `algo1Strategy` returns a valid `L`-coloring of `G`. -/
theorem algo1_valid_of_halts {n L : ℕ} (hL : 0 < L) (ω : ColorCoins n L)
    {G : SimpleGraph (Fin n)} (O : GraphOracle G)
    (hH : (algo1Strategy hL ω).Halts O) :
    IsValidColoring G ((algo1Strategy hL ω).output O hH) := by
  classical
  have hspec := Nat.find_spec hH
  obtain ⟨⟨out, q⟩, hrun⟩ := Option.isSome_iff_exists.mp hspec
  obtain ⟨_, hout, _⟩ := (algo1Strategy hL ω).halts_output_queryCount_of_runSteps O hrun
  rw [hout]
  rw [runSteps_eq_runStepsFrom] at hrun
  exact algo1_valid_of_runStepsFrom hL ω O (Nat.find hH) [] 0 (fun _ => ⟨0, hL⟩) 0 0 out q
    (fun _ _ ha => by omega) (fun _ _ h0 => by omega) (fun _ => rfl) hrun

/-! ### Part D: Sequential Prefix Coloring and Per-Vertex Query Random Variables -/

/-- Canonical sequential prefix coloring produced by Algorithm 1 on coins `ω` before vertex `t`
using `Nat.find` for the first valid trial at each vertex (assigning `⟨0, hL⟩` if a vertex never
finds a valid color). Notice `algo1PrefixCol G hL ω t` depends only on `ω i` for `i.val < t`. -/
noncomputable def algo1PrefixCol {n L : ℕ} (G : SimpleGraph (Fin n)) (hL : 0 < L)
    (ω : ColorCoins n L) : ℕ → (Fin n → Fin L)
  | 0 => fun _ => ⟨0, hL⟩
  | t + 1 => by
    classical
    let prev := algo1PrefixCol G hL ω t
    exact if ht : t < n then
      if hex : ∃ k : ℕ, isValidColorAt G prev ⟨t, ht⟩ (ω ⟨t, ht⟩ k) then
        Function.update prev ⟨t, ht⟩ (ω ⟨t, ht⟩ (Nat.find hex))
      else prev
    else prev

/-- Step equation for `algo1PrefixCol` at `t + 1`. -/
private theorem algo1PrefixCol_succ_eq {n L : ℕ} (G : SimpleGraph (Fin n)) (hL : 0 < L)
    (ω : ColorCoins n L) (t : ℕ) :
    algo1PrefixCol G hL ω (t + 1) = (by
      classical
      exact if ht' : t < n then
        if hex' : ∃ k : ℕ,
            isValidColorAt G (algo1PrefixCol G hL ω t) ⟨t, ht'⟩ (ω ⟨t, ht'⟩ k) then
          Function.update (algo1PrefixCol G hL ω t) ⟨t, ht'⟩ (ω ⟨t, ht'⟩ (Nat.find hex'))
        else algo1PrefixCol G hL ω t
      else algo1PrefixCol G hL ω t) := rfl

/-- `algo1PrefixCol` at `t + 1` when `t < n` and a valid color exists for `⟨t, ht⟩`. -/
private theorem algo1PrefixCol_succ_of_valid {n L : ℕ} (G : SimpleGraph (Fin n)) (hL : 0 < L)
    (ω : ColorCoins n L) {t : ℕ} (ht : t < n)
    (hex : ∃ k : ℕ, isValidColorAt G (algo1PrefixCol G hL ω t) ⟨t, ht⟩ (ω ⟨t, ht⟩ k)) :
    algo1PrefixCol G hL ω (t + 1) =
      Function.update (algo1PrefixCol G hL ω t) ⟨t, ht⟩
        (ω ⟨t, ht⟩ (by classical exact Nat.find hex)) := by
  rw [algo1PrefixCol_succ_eq]
  split_ifs; rfl

/-- `algo1PrefixCol` at `t + 1` when `t < n` and no valid color exists for `⟨t, ht⟩`. -/
private theorem algo1PrefixCol_succ_of_not_valid {n L : ℕ} (G : SimpleGraph (Fin n)) (hL : 0 < L)
    (ω : ColorCoins n L) {t : ℕ} (ht : t < n)
    (hnot : ¬ ∃ k : ℕ, isValidColorAt G (algo1PrefixCol G hL ω t) ⟨t, ht⟩ (ω ⟨t, ht⟩ k)) :
    algo1PrefixCol G hL ω (t + 1) = algo1PrefixCol G hL ω t := by
  rw [algo1PrefixCol_succ_eq]
  split_ifs; rfl

/-- `algo1PrefixCol` at `t + 1` when `¬ t < n`. -/
private theorem algo1PrefixCol_succ_of_ge {n L : ℕ} (G : SimpleGraph (Fin n)) (hL : 0 < L)
    (ω : ColorCoins n L) {t : ℕ} (ht : ¬ t < n) :
    algo1PrefixCol G hL ω (t + 1) = algo1PrefixCol G hL ω t := by
  rw [algo1PrefixCol_succ_eq]
  split_ifs; rfl

/-- `algo1PrefixCol G hL ω t` depends only on coordinates `ω i` with `i.val < t`. -/
private theorem algo1PrefixCol_congr {n L : ℕ} (G : SimpleGraph (Fin n)) (hL : 0 < L)
    {ω₁ ω₂ : ColorCoins n L} :
    ∀ (t : ℕ), (∀ (i : Fin n), i.val < t → ω₁ i = ω₂ i) →
      algo1PrefixCol G hL ω₁ t = algo1PrefixCol G hL ω₂ t
  | 0, _ => rfl
  | t + 1, hω => by
    classical
    have hprev := algo1PrefixCol_congr G hL t fun i hi => hω i (by omega)
    unfold algo1PrefixCol
    split_ifs with ht
    · have hwt : ω₁ ⟨t, ht⟩ = ω₂ ⟨t, ht⟩ := hω ⟨t, ht⟩ (by simp)
      simp only [hprev, hwt]
    · exact hprev

/-- Event that vertex `v` eventually draws a valid color given `algo1PrefixCol`. -/
def algo1VertexHitsValid {n L : ℕ} (G : SimpleGraph (Fin n)) (hL : 0 < L)
    (ω : ColorCoins n L) (v : Fin n) : Prop :=
  ∃ k : ℕ, isValidColorAt G (algo1PrefixCol G hL ω v.val) v (ω v k)

/-- Per-vertex query upper-bound random variable `Q̄_v(ω)` in `ℝ≥0∞`:
`∑' k, if (∀ j < k, ¬ valid(ω v j)) then |χ_v(ω v k)| else 0`. -/
noncomputable def algo1VertexQueryBound {n L : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hL : 0 < L) (ω : ColorCoins n L) (v : Fin n) : ENNReal :=
  let col := algo1PrefixCol G hL ω v.val
  ∑' k : ℕ, if (∀ j < k, ¬ isValidColorAt G col v (ω v j)) then
    (colorClassSize col v (ω v k) : ENNReal) else 0

/-- Exact per-vertex query count `Q_v(ω)` made by Algorithm 1 at vertex `v` in `ℝ≥0∞`. -/
noncomputable def algo1VertexQueries {n L : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hL : 0 < L) (ω : ColorCoins n L) (v : Fin n) : ENNReal :=
  let col := algo1PrefixCol G hL ω v.val
  ∑' k : ℕ, if (∀ j < k, ¬ isValidColorAt G col v (ω v j)) then
    (trialCostFrom G col v (ω v k) 0 : ENNReal) else 0

private theorem algo1VertexQueries_le_bound {n L : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hL : 0 < L) (ω : ColorCoins n L) (v : Fin n) :
    algo1VertexQueries G hL ω v ≤ algo1VertexQueryBound G hL ω v := by
  unfold algo1VertexQueries algo1VertexQueryBound
  refine tsum_le_tsum fun k => ?_
  split_ifs
  · exact_mod_cast trialCostFrom_zero_le G (algo1PrefixCol G hL ω v.val) v (ω v k)
  · exact le_rfl

/-- Multi-trial simulation at vertex `v` when `algo1VertexHitsValid G hL ω v` holds. -/
private theorem algo1_vertex_sim {n L : ℕ} (hL : 0 < L) (ω : ColorCoins n L)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (O : GraphOracle G)
    (v : Fin n) (hvalid : algo1VertexHitsValid G hL ω v) :
    let col := algo1PrefixCol G hL ω v.val
    let kStar := by classical exact Nat.find hvalid
    let qv := ∑ j ∈ range (kStar + 1), trialCostFrom G col v (ω v j) 0
    ∀ (hist : QueryHistory n) (rem : ℕ),
      (∀ extra : List Bool,
        algo1Replay ω (pairAnswers hist ++ extra) 0 (fun _ => ⟨0, hL⟩) 0 0 =
          algo1Replay ω extra v.val col 0 0) →
      ∃ hist' : QueryHistory n,
        hist'.length = hist.length + qv ∧
        runStepsFrom (algo1Strategy hL ω) O (qv + rem) hist =
          runStepsFrom (algo1Strategy hL ω) O rem hist' ∧
        ∀ extra : List Bool,
          algo1Replay ω (pairAnswers hist' ++ extra) 0 (fun _ => ⟨0, hL⟩) 0 0 =
            algo1Replay ω extra (v.val + 1) (algo1PrefixCol G hL ω (v.val + 1)) 0 0 := by
  classical
  dsimp only
  set col := algo1PrefixCol G hL ω v.val
  set kStar := Nat.find hvalid
  have hkStar_valid : isValidColorAt G col v (ω v kStar) := Nat.find_spec hvalid
  have hkStar_min : ∀ j < kStar, ¬ isValidColorAt G col v (ω v j) := fun j hj =>
    Nat.find_min hvalid hj
  have hcol_succ : algo1PrefixCol G hL ω (v.val + 1) = Function.update col v (ω v kStar) := by
    have hv_eta : (⟨v.val, v.isLt⟩ : Fin n) = v := Fin.eta v v.isLt
    have hex' : ∃ k : ℕ, isValidColorAt G (algo1PrefixCol G hL ω v.val) ⟨v.val, v.isLt⟩
        (ω ⟨v.val, v.isLt⟩ k) := by
      rw [hv_eta]; exact hvalid
    rw [algo1PrefixCol_succ_of_valid G hL ω v.isLt hex']
    simp only [hv_eta]
    congr 2
    have hfind_eq : ∀ (p : ℕ → Prop) (d₁ d₂ : DecidablePred p)
        (h₁ : ∃ k, p k) (h₂ : ∃ k, p k), @Nat.find p d₁ h₁ = @Nat.find p d₂ h₂ :=
      fun p d₁ d₂ h₁ h₂ => le_antisymm
        (@Nat.find_min' p d₁ h₁ (@Nat.find p d₂ h₂) (@Nat.find_spec p d₂ h₂))
        (@Nat.find_min' p d₂ h₂ (@Nat.find p d₁ h₁) (@Nat.find_spec p d₁ h₁))
    exact hfind_eq _ _ _ _ _
  have hfail_loop : ∀ (m : ℕ), m ≤ kStar →
      ∀ (hist : QueryHistory n) (rem : ℕ),
        (∀ extra : List Bool,
          algo1Replay ω (pairAnswers hist ++ extra) 0 (fun _ => ⟨0, hL⟩) 0 0 =
            algo1Replay ω extra v.val col 0 0) →
        ∃ hist1 : QueryHistory n,
          hist1.length = hist.length + ∑ j ∈ range m, trialCostFrom G col v (ω v j) 0 ∧
          runStepsFrom (algo1Strategy hL ω) O
            ((∑ j ∈ range m, trialCostFrom G col v (ω v j) 0) + rem) hist =
            runStepsFrom (algo1Strategy hL ω) O rem hist1 ∧
          ∀ extra : List Bool,
            algo1Replay ω (pairAnswers hist1 ++ extra) 0 (fun _ => ⟨0, hL⟩) 0 0 =
              algo1Replay ω extra v.val col m 0 := by
    intro m
    induction m with
    | zero => intro _ hist rem hst; exact ⟨hist, by simp, by simp, hst⟩
    | succ m ih =>
      intro hm hist rem hst
      obtain ⟨hist1, hlen1, hrun1, hst1⟩ :=
        ih (by omega) hist (trialCostFrom G col v (ω v m) 0 + rem) hst
      obtain ⟨hist2, hlen2, hrun2, hpost2⟩ :=
        algo1_trial_sim hL ω O v col m 0 hist1 rem hst1
      have hnot : ¬ ∀ w : Fin n, 0 ≤ w.val → w.val < v.val → col w = ω v m → ¬ G.Adj w v := by
        intro h; exact hkStar_min m (by omega) fun w hw hc => h w (Nat.zero_le _) hw hc
      split_ifs at hpost2
      refine ⟨hist2, ?_, ?_, hpost2⟩
      · rw [sum_range_succ]; omega
      · rw [sum_range_succ, Nat.add_assoc]; exact hrun1.trans hrun2
  intro hist rem hst
  obtain ⟨hist1, hlen1, hrun1, hst1⟩ :=
    hfail_loop kStar le_rfl hist (trialCostFrom G col v (ω v kStar) 0 + rem) hst
  obtain ⟨hist2, hlen2, hrun2, hpost2⟩ :=
    algo1_trial_sim hL ω O v col kStar 0 hist1 rem hst1
  have hok : ∀ w : Fin n, 0 ≤ w.val → w.val < v.val → col w = ω v kStar → ¬ G.Adj w v :=
    fun w _ hw hc => hkStar_valid w hw hc
  split_ifs at hpost2
  refine ⟨hist2, ?_, ?_, ?_⟩
  · change hist2.length = hist.length + ∑ j ∈ range (kStar + 1), trialCostFrom G col v (ω v j) 0
    rw [sum_range_succ]; omega
  · rw [sum_range_succ, Nat.add_assoc]; exact hrun1.trans hrun2
  · rw [hcol_succ]; exact hpost2

/-- Whole-graph simulation of `algo1Strategy` whenever every vertex hits a valid color: it halts
with `queryCount = ∑ v : Fin n, algo1VertexQueries G hL ω v`. -/
private theorem algo1_halts_and_queryCount_of_all_valid {n L : ℕ} (hL : 0 < L)
    (ω : ColorCoins n L) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (O : GraphOracle G)
    (hall : ∀ v : Fin n, algo1VertexHitsValid G hL ω v) :
    (algo1Strategy hL ω).Halts O ∧
    (algo1Strategy hL ω).queryCount O = ∑ v : Fin n, algo1VertexQueries G hL ω v := by
  classical
  let qv (v : Fin n) : ℕ :=
    ∑ j ∈ range (Nat.find (hall v) + 1), trialCostFrom G (algo1PrefixCol G hL ω v.val) v (ω v j) 0
  have hqv_eq : ∀ v : Fin n, (qv v : ENNReal) = algo1VertexQueries G hL ω v := by
    intro v
    set kStar := Nat.find (hall v)
    unfold algo1VertexQueries
    rw [tsum_eq_sum (s := range (kStar + 1))]
    · rw [Nat.cast_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      have h1 : ∀ j < k, ¬ isValidColorAt G (algo1PrefixCol G hL ω v.val) v (ω v j) :=
        fun j hj => Nat.find_min (hall v) (by omega)
      split_ifs; rfl
    · intro k hk
      rw [mem_range] at hk
      have h1 : ¬ ∀ j < k, ¬ isValidColorAt G (algo1PrefixCol G hL ω v.val) v (ω v j) :=
        fun h => h kStar (by omega) (Nat.find_spec (hall v))
      split_ifs; rfl
  have hloop : ∀ (t : ℕ), t ≤ n →
      ∀ (rem : ℕ),
        ∃ hist : QueryHistory n,
          hist.length = ∑ v ∈ univ.filter (fun v : Fin n => v.val < t), qv v ∧
          runStepsFrom (algo1Strategy hL ω) O
            ((∑ v ∈ univ.filter (fun v : Fin n => v.val < t), qv v) + rem) [] =
            runStepsFrom (algo1Strategy hL ω) O rem hist ∧
          ∀ extra : List Bool,
            algo1Replay ω (pairAnswers hist ++ extra) 0 (fun _ => ⟨0, hL⟩) 0 0 =
              algo1Replay ω extra t (algo1PrefixCol G hL ω t) 0 0 := by
    intro t
    induction t with
    | zero =>
      intro _ rem
      refine ⟨[], by simp, by simp, fun _ => rfl⟩
    | succ t ih =>
      intro ht rem
      have htltn : t < n := by omega
      let vt : Fin n := ⟨t, htltn⟩
      have hsplit : (univ.filter fun v : Fin n => v.val < t + 1) =
          insert vt (univ.filter fun v : Fin n => v.val < t) := by
        ext v
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, vt]
        omega
      have hnotmem : vt ∉ (univ.filter fun v : Fin n => v.val < t) := by
        simp [vt]
      have hsum_eq : ∑ v ∈ univ.filter (fun v : Fin n => v.val < t + 1), qv v =
          (∑ v ∈ univ.filter (fun v : Fin n => v.val < t), qv v) + qv vt := by
        rw [hsplit, sum_insert hnotmem, Nat.add_comm]
      obtain ⟨hist1, hlen1, hrun1, hst1⟩ := ih (by omega) (qv vt + rem)
      obtain ⟨hist2, hlen2, hrun2, hst2⟩ :=
        algo1_vertex_sim hL ω O vt (hall vt) hist1 rem hst1
      have hqv_vt : ∑ j ∈ range (Nat.find (hall vt) + 1),
          trialCostFrom G (algo1PrefixCol G hL ω vt.val) vt (ω vt j) 0 = qv vt := rfl
      rw [hqv_vt] at hlen2 hrun2
      refine ⟨hist2, ?_, ?_, hst2⟩
      · rw [hsum_eq]; omega
      · rw [hsum_eq, Nat.add_assoc]; exact hrun1.trans hrun2
  obtain ⟨hist, hlen, hrun, hst⟩ := hloop n le_rfl 0
  have hflt_univ : (univ.filter fun v : Fin n => v.val < n) = univ := by
    ext v; simp
  rw [hflt_univ] at hlen hrun
  rw [Nat.add_zero] at hrun
  have hdone : algo1Strategy hL ω hist = .inl (algo1PrefixCol G hL ω n) := by
    have h0 := hst []
    simp only [List.append_nil] at h0
    unfold algo1Strategy
    rw [h0]
    unfold algo1Replay
    simp
  rw [runStepsFrom_of_inl _ O 0 hist hdone, hlen] at hrun
  have hrun' : runSteps (algo1Strategy hL ω) O (∑ v : Fin n, qv v) =
      some (algo1PrefixCol G hL ω n, ∑ v : Fin n, qv v) := by
    rwa [runSteps_eq_runStepsFrom]
  obtain ⟨hH, _, hqc⟩ :=
    (algo1Strategy hL ω).halts_output_queryCount_of_runSteps O hrun'
  refine ⟨hH, ?_⟩
  rw [hqc, Nat.cast_sum]
  exact sum_congr rfl fun v _ => hqv_eq v

/-! ### Part E: Measure-Theoretic Bounds (Lemma 3 and Almost-Sure Halting) -/

/-- For any fixed partial coloring `col` and vertex `v`, the number of valid colors is at least
`L - G.maxDegree`. -/
private theorem card_validColors_ge {n L : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (col : Fin n → Fin L) (v : Fin n) :
    L - G.maxDegree ≤ (univ.filter fun c : Fin L => isValidColorAt G col v c).card := by
  let valid := univ.filter fun c : Fin L => isValidColorAt G col v c
  let invalid := univ.filter fun c : Fin L => ¬ isValidColorAt G col v c
  have hsub : invalid ⊆ (G.neighborFinset v).image col := by
    intro c hc
    rw [mem_filter] at hc
    have hne : ¬ ∀ u : Fin n, u.val < v.val → col u = c → ¬ G.Adj u v := hc.2
    push Not at hne
    obtain ⟨u, _, hcu, hadj⟩ := hne
    exact mem_image.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj.symm, hcu⟩
  have hinv_le : invalid.card ≤ G.maxDegree :=
    (card_le_card hsub).trans (card_image_le.trans (by
      rw [G.card_neighborFinset_eq_degree]; exact G.degree_le_maxDegree v))
  have htot : valid.card + invalid.card = L := by
    have hunion : valid ∪ invalid = univ := by
      ext c; simp only [valid, invalid, mem_union, mem_filter, mem_univ, true_and, iff_true]; tauto
    have hdisj : Disjoint valid invalid := disjoint_left.mpr fun c h1 h2 =>
      (mem_filter.mp h2).2 (mem_filter.mp h1).2
    rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
  change L - G.maxDegree ≤ valid.card
  omega

/-- Sum of color class sizes over all colors `c : Fin L` equals `v.val`. -/
private theorem sum_colorClassSize {n L : ℕ} (col : Fin n → Fin L) (v : Fin n) :
    ∑ c : Fin L, colorClassSize col v c = v.val := by
  have hfib := Finset.card_eq_sum_card_fiberwise (f := col)
    (s := univ.filter fun u : Fin n => u.val < v.val) (t := (univ : Finset (Fin L)))
    (fun _ _ => mem_univ _)
  have hcard : (univ.filter fun u : Fin n => u.val < v.val).card = v.val := by
    have hbij : (univ.filter fun u : Fin n => u.val < v.val).card =
        (univ : Finset (Fin v.val)).card :=
      Finset.card_bij (fun u hu => ⟨u.val, (mem_filter.mp hu).2⟩)
        (fun _ _ => mem_univ _)
        (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin v.val → ℕ) h))
        (fun b _ => ⟨⟨b.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, b.isLt⟩, rfl⟩)
    rw [hbij, card_univ, Fintype.card_fin]
  rw [← hcard, hfib]
  refine sum_congr rfl fun c _ => ?_
  simp only [colorClassSize, filter_filter]

/-- Single-vertex integral over `trialMeasure hL` for any fixed partial coloring `col`:
expected query bound is at most `v / (L - Δ)`. -/
private theorem lintegral_trial_vertexQueryBound_le {n L : ℕ} (hL : 0 < L)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hΔ : G.maxDegree < L)
    (col : Fin n → Fin L) (v : Fin n) :
    ∫⁻ τ, (∑' k : ℕ, if (∀ j < k, ¬ isValidColorAt G col v (τ j)) then
        (colorClassSize col v (τ k) : ENNReal) else 0) ∂(trialMeasure hL) ≤
      (v.val : ENNReal) / ((L - G.maxDegree : ℕ) : ENNReal) := by
  let validS : Finset (Fin L) := univ.filter fun c : Fin L => isValidColorAt G col v c
  let invalidS : Finset (Fin L) := univ.filter fun c : Fin L => ¬ isValidColorAt G col v c
  have hvalid_ge : L - G.maxDegree ≤ validS.card := card_validColors_ge G col v
  have htot : validS.card + invalidS.card = L := by
    have hunion : validS ∪ invalidS = univ := by
      ext c
      simp only [validS, invalidS, mem_union, mem_filter, mem_univ, true_and, iff_true]
      tauto
    have hdisj : Disjoint validS invalidS := disjoint_left.mpr fun c h1 h2 =>
      (mem_filter.mp h2).2 (mem_filter.mp h1).2
    rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
  have hvalid_pos : 0 < validS.card := by omega
  let cyl (k : ℕ) (c : Fin L) : Set (ℕ → Fin L) :=
    Set.pi (range (k + 1)) fun j => if j < k then (invalidS : Set (Fin L)) else {c}
  have hcyl_meas : ∀ k c, MeasurableSet (cyl k c) := fun k c =>
    MeasurableSet.pi (Finset.countable_toSet (range (k + 1))) fun _ _ => MeasurableSet.of_discrete
  have hterm_eq : ∀ (k : ℕ) (τ : ℕ → Fin L),
      (if (∀ j < k, ¬ isValidColorAt G col v (τ j)) then
        (colorClassSize col v (τ k) : ENNReal) else 0) =
      ∑ c : Fin L, (colorClassSize col v c : ENNReal) * (cyl k c).indicator 1 τ := by
    intro k τ
    by_cases hall : ∀ j < k, ¬ isValidColorAt G col v (τ j)
    · split_ifs
      rw [Finset.sum_eq_single (τ k)]
      · have hmem : τ ∈ cyl k (τ k) := by
          intro j hj
          rw [mem_coe, mem_range] at hj
          by_cases hjk : j < k
          · simp only [hjk, ↓reduceIte, mem_coe, invalidS, mem_filter, mem_univ, true_and]
            exact hall j hjk
          · have hjeq : j = k := by omega
            subst hjeq; simp
        simp [hmem]
      · intro c _ hcne
        have hnot : τ ∉ cyl k c := fun h => by
          have hk := h k (by simp)
          simp only [lt_self_iff_false, ↓reduceIte, Set.mem_singleton_iff] at hk
          exact hcne hk.symm
        simp [hnot]
      · intro h; exact False.elim (h (mem_univ _))
    · split_ifs
      symm
      refine Finset.sum_eq_zero fun c _ => ?_
      have hnot : τ ∉ cyl k c := fun h => hall fun j hj => by
        have hmem := h j (by simp; omega)
        simp only [hj, ↓reduceIte, mem_coe, invalidS, mem_filter, mem_univ, true_and] at hmem
        exact hmem
      simp [hnot]
  have hterm_meas : ∀ k : ℕ, Measurable fun τ : ℕ → Fin L =>
      if (∀ j < k, ¬ isValidColorAt G col v (τ j)) then
        (colorClassSize col v (τ k) : ENNReal) else 0 := by
    intro k
    have hfun : (fun τ : ℕ → Fin L => if (∀ j < k, ¬ isValidColorAt G col v (τ j)) then
        (colorClassSize col v (τ k) : ENNReal) else 0) =
        fun τ => ∑ c : Fin L, (colorClassSize col v c : ENNReal) * (cyl k c).indicator 1 τ :=
      funext (hterm_eq k)
    rw [hfun]
    exact Finset.measurable_sum univ fun c _ =>
      measurable_const.mul (measurable_const.indicator (hcyl_meas k c))
  have hcyl_vol : ∀ (k : ℕ) (c : Fin L),
      trialMeasure hL (cyl k c) =
        ((invalidS.card : ENNReal) / (L : ENNReal)) ^ k * ((L : ENNReal)⁻¹) := by
    intro k c
    unfold trialMeasure cyl
    rw [Measure.infinitePi_pi (fun _ => uniformFinMeasure hL) fun _ _ => MeasurableSet.of_discrete]
    rw [Finset.prod_range_succ]
    have hpref : ∏ j ∈ range k, uniformFinMeasure hL
        (if j < k then (invalidS : Set (Fin L)) else {c}) =
        ((invalidS.card : ENNReal) / (L : ENNReal)) ^ k := by
      have hcongr : ∏ j ∈ range k, uniformFinMeasure hL
          (if j < k then (invalidS : Set (Fin L)) else {c}) =
          ∏ _j ∈ range k, ((invalidS.card : ENNReal) / (L : ENNReal)) := by
        refine prod_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        simp only [hj, ↓reduceIte]
        exact uniformFinMeasure_apply_finset hL invalidS
      rw [hcongr, prod_const, card_range]
    have hlast : uniformFinMeasure hL (if k < k then (invalidS : Set (Fin L)) else {c}) =
        (L : ENNReal)⁻¹ := by
      simp only [lt_self_iff_false, ↓reduceIte]
      have hsing : ({c} : Set (Fin L)) = (({c} : Finset (Fin L)) : Set (Fin L)) := by simp
      rw [hsing, uniformFinMeasure_apply_finset hL {c}]
      simp [div_eq_mul_inv]
    rw [hpref, hlast]
  have hterm_int : ∀ k : ℕ,
      ∫⁻ τ, (if (∀ j < k, ¬ isValidColorAt G col v (τ j)) then
        (colorClassSize col v (τ k) : ENNReal) else 0) ∂(trialMeasure hL) =
      ((invalidS.card : ENNReal) / (L : ENNReal)) ^ k * ((v.val : ENNReal) / (L : ENNReal)) := by
    intro k
    simp_rw [hterm_eq k]
    rw [lintegral_finsetSum univ
      (f := fun c τ => (colorClassSize col v c : ENNReal) * (cyl k c).indicator 1 τ)
      fun c _ => measurable_const.mul (measurable_const.indicator (hcyl_meas k c))]
    have hterm_c : ∀ c : Fin L,
        ∫⁻ τ, (colorClassSize col v c : ENNReal) * (cyl k c).indicator 1 τ ∂(trialMeasure hL) =
        (colorClassSize col v c : ENNReal) *
          (((invalidS.card : ENNReal) / (L : ENNReal)) ^ k * (L : ENNReal)⁻¹) := by
      intro c
      rw [lintegral_const_mul _ (measurable_one.indicator (hcyl_meas k c)),
        lintegral_indicator_one (hcyl_meas k c), hcyl_vol]
    simp_rw [hterm_c, ← Finset.sum_mul]
    have hsum_c : (∑ c : Fin L, (colorClassSize col v c : ENNReal)) = (v.val : ENNReal) := by
      exact_mod_cast sum_colorClassSize col v
    rw [hsum_c, mul_left_comm, ← div_eq_mul_inv]
  rw [lintegral_tsum fun k => (hterm_meas k).aemeasurable]
  simp_rw [hterm_int]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  have hLne0 : (L : ENNReal) ≠ 0 := by exact_mod_cast hL.ne'
  have hLtop : (L : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top L
  have hsub_eq : (1 : ENNReal) - (invalidS.card : ENNReal) / (L : ENNReal) =
      (validS.card : ENNReal) / (L : ENNReal) := by
    have hone : (1 : ENNReal) = (L : ENNReal) / (L : ENNReal) :=
      (ENNReal.div_self hLne0 hLtop).symm
    rw [hone, ← ENNReal.sub_div fun _ _ => hLne0]
    congr 1
    have : (L : ENNReal) - (invalidS.card : ENNReal) = ((L - invalidS.card : ℕ) : ENNReal) :=
      ENNReal.sub_eq_of_eq_add (ENNReal.natCast_ne_top _)
        (by exact_mod_cast (show L = L - invalidS.card + invalidS.card by omega))
    rw [this, show L - invalidS.card = validS.card by omega]
  rw [hsub_eq, ENNReal.inv_div (Or.inl hLtop) (Or.inl hLne0)]
  have hsimp : (L : ENNReal) / (validS.card : ENNReal) * ((v.val : ENNReal) / (L : ENNReal)) =
      (v.val : ENNReal) / (validS.card : ENNReal) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_left_comm (validS.card : ENNReal)⁻¹,
      mul_comm ((validS.card : ENNReal)⁻¹) ((L : ENNReal)⁻¹),
      ← mul_assoc (L : ENNReal), mul_comm (L : ENNReal) (v.val : ENNReal),
      mul_assoc (v.val : ENNReal), ← mul_assoc (L : ENNReal),
      ENNReal.mul_inv_cancel hLne0 hLtop, one_mul, ← div_eq_mul_inv]
  rw [hsimp]
  have hge_cast : ((L - G.maxDegree : ℕ) : ENNReal) ≤ (validS.card : ENNReal) := by
    exact_mod_cast hvalid_ge
  exact ENNReal.div_le_div_left hge_cast (v.val : ENNReal)

/-- For any fixed partial coloring `col`, a vertex misses all valid colors on `ℕ → Fin L` with
`trialMeasure`-probability `0` whenever `G.maxDegree < L`. -/
private theorem trialMeasure_all_invalid_eq_zero {n L : ℕ} (hL : 0 < L)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hΔ : G.maxDegree < L)
    (col : Fin n → Fin L) (v : Fin n) :
    trialMeasure hL {τ : ℕ → Fin L | ∀ k : ℕ, ¬ isValidColorAt G col v (τ k)} = 0 := by
  let invalidS : Finset (Fin L) := univ.filter fun c : Fin L => ¬ isValidColorAt G col v c
  have hvalid_ge :
      L - G.maxDegree ≤ (univ.filter fun c : Fin L => isValidColorAt G col v c).card :=
    card_validColors_ge G col v
  have hinv_lt : invalidS.card < L := by
    have htot :
        (univ.filter fun c : Fin L => isValidColorAt G col v c).card + invalidS.card = L := by
      have hunion : (univ.filter fun c : Fin L => isValidColorAt G col v c) ∪ invalidS = univ := by
        ext c; simp only [invalidS, mem_union, mem_filter, mem_univ, true_and, iff_true]; tauto
      have hdisj : Disjoint (univ.filter fun c : Fin L => isValidColorAt G col v c) invalidS :=
        disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
      rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
    omega
  set r : ENNReal := (invalidS.card : ENNReal) / (L : ENNReal)
  have hr_lt : r < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (by exact_mod_cast hL.ne')) (Or.inl (ENNReal.natCast_ne_top L)),
      one_mul]
    exact_mod_cast hinv_lt
  have hle_pow : ∀ k : ℕ,
      trialMeasure hL {τ : ℕ → Fin L | ∀ j : ℕ, ¬ isValidColorAt G col v (τ j)} ≤ r ^ k := by
    intro k
    have hsub : {τ : ℕ → Fin L | ∀ j : ℕ, ¬ isValidColorAt G col v (τ j)} ⊆
        Set.pi (range k) (fun _ => (invalidS : Set (Fin L))) := by
      intro τ hτ j _
      simp only [mem_coe, invalidS, mem_filter, mem_univ, true_and]
      exact hτ j
    calc trialMeasure hL {τ | ∀ j, ¬ isValidColorAt G col v (τ j)}
        ≤ trialMeasure hL (Set.pi (range k) (fun _ => (invalidS : Set (Fin L)))) :=
          measure_mono hsub
      _ = ∏ _j ∈ range k, uniformFinMeasure hL (invalidS : Set (Fin L)) := by
          unfold trialMeasure
          exact Measure.infinitePi_pi (fun _ => uniformFinMeasure hL)
            fun _ _ => MeasurableSet.of_discrete
      _ = r ^ k := by
          simp_rw [uniformFinMeasure_apply_finset hL invalidS, prod_const, card_range]
          rfl
  have htend : Filter.Tendsto (fun k : ℕ => r ^ k) Filter.atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr_lt
  exact le_antisymm (ge_of_tendsto htend (Filter.Eventually.of_forall hle_pow)) zero_le

/-- Splitting `colorCoinsMeasure n hL` at coordinate `v : Fin n` bounds any integral over `ω`
by iterating the inner integral over `ω v` against `trialMeasure hL`. -/
private theorem lintegral_colorCoins_split_le {n L : ℕ} (hL : 0 < L) (v : Fin n)
    (f : ColorCoins n L → ENNReal) (C : ENNReal)
    (hbound : ∀ ω : ColorCoins n L,
      ∫⁻ τ, f (Function.update ω v τ) ∂(trialMeasure hL) ≤ C) :
    ∫⁻ ω, f ω ∂(colorCoinsMeasure n hL) ≤ C := by
  cases n with
  | zero => exact Fin.elim0 v
  | succ m =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℕ → Fin L) v
    have hmp : MeasurePreserving e (colorCoinsMeasure (m + 1) hL)
        ((trialMeasure hL).prod (Measure.pi fun _ : Fin m => trialMeasure hL)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => trialMeasure hL) v
    have heq : ∫⁻ ω, f ω ∂(colorCoinsMeasure (m + 1) hL) =
        ∫⁻ z, f (e.symm z)
          ∂((trialMeasure hL).prod (Measure.pi fun _ : Fin m => trialMeasure hL)) := by
      have h1 := hmp.lintegral_map_equiv (fun z => f (e.symm z)) e
      simpa using h1.symm
    rw [heq, ← lintegral_prod_swap]
    calc ∫⁻ z, f (e.symm z.swap)
            ∂((Measure.pi fun _ : Fin m => trialMeasure hL).prod (trialMeasure hL))
        ≤ ∫⁻ y, ∫⁻ τ, f (e.symm (τ, y)) ∂(trialMeasure hL)
            ∂(Measure.pi fun _ : Fin m => trialMeasure hL) := lintegral_prod_le _
      _ ≤ ∫⁻ _y, C ∂(Measure.pi fun _ : Fin m => trialMeasure hL) := by
          refine lintegral_mono fun y => ?_
          let ω₀ : ColorCoins (m + 1) L := e.symm (fun _ => ⟨0, hL⟩, y)
          have hupd : ∀ τ : ℕ → Fin L, e.symm (τ, y) = Function.update ω₀ v τ := by
            intro τ
            ext i
            by_cases hi : i = v
            · subst hi; simp [e, ω₀]
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
              simp [e, ω₀, hi]
          simp_rw [hupd]
          exact hbound ω₀
      _ = C := by
          have : IsProbabilityMeasure (Measure.pi fun _ : Fin m => trialMeasure hL) := inferInstance
          simp [lintegral_const, measure_univ]

/-- **Lemma 3 (`lemma:lemma 3`, exact `ENNReal` form)**: for every graph `G` with `G.maxDegree < L`
and every vertex `v : Fin n`, the expected number of queries made by Algorithm 1 while coloring `v`
is at most `v.val / (L - G.maxDegree)`. -/
theorem lemma3_vertex_expected_queries_le {n L : ℕ} (hL : 0 < L)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hΔ : G.maxDegree < L) (v : Fin n) :
    ∫⁻ ω, algo1VertexQueries G hL ω v ∂(colorCoinsMeasure n hL) ≤
      (v.val : ENNReal) / ((L - G.maxDegree : ℕ) : ENNReal) := by
  calc ∫⁻ ω, algo1VertexQueries G hL ω v ∂(colorCoinsMeasure n hL)
      ≤ ∫⁻ ω, algo1VertexQueryBound G hL ω v ∂(colorCoinsMeasure n hL) :=
        lintegral_mono fun ω => algo1VertexQueries_le_bound G hL ω v
    _ ≤ (v.val : ENNReal) / ((L - G.maxDegree : ℕ) : ENNReal) := by
        refine lintegral_colorCoins_split_le hL v _ _ fun ω => ?_
        have hcol_eq : ∀ τ : ℕ → Fin L,
            algo1PrefixCol G hL (Function.update ω v τ) v.val = algo1PrefixCol G hL ω v.val :=
          fun τ => algo1PrefixCol_congr G hL v.val fun i hi =>
            Function.update_of_ne (fun h => by subst h; omega) τ ω
        have hfun : (fun τ => algo1VertexQueryBound G hL (Function.update ω v τ) v) =
            fun τ => ∑' k : ℕ,
              if (∀ j < k, ¬ isValidColorAt G (algo1PrefixCol G hL ω v.val) v (τ j)) then
                (colorClassSize (algo1PrefixCol G hL ω v.val) v (τ k) : ENNReal) else 0 := by
          ext τ
          simp only [algo1VertexQueryBound, hcol_eq τ, Function.update_self]
        rw [hfun]
        exact lintegral_trial_vertexQueryBound_le hL G hΔ (algo1PrefixCol G hL ω v.val) v

/-- **Lemma 3 (`lemma:lemma 3`, paper statement, `main.tex:475–494`)**: when `0 < ε`,
`L - G.maxDegree ≥ ε * G.maxDegree` (i.e. `L ≥ (1 + ε) Δ`), and `G.maxDegree ≥ √(n / ε)`,
every vertex `v : Fin n` has expected query cost at most `√(n / ε)`. -/
theorem lemma3_vertex_expected_queries_sqrt {n L : ℕ} (hL : 0 < L)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hΔ : G.maxDegree < L)
    (ε : ℝ) (hε : 0 < ε)
    (hL_eps : ε * (G.maxDegree : ℝ) ≤ ((L - G.maxDegree : ℕ) : ℝ))
    (hΔ_large : Real.sqrt ((n : ℝ) / ε) ≤ (G.maxDegree : ℝ)) (v : Fin n) :
    ∫⁻ ω, algo1VertexQueries G hL ω v ∂(colorCoinsMeasure n hL) ≤
      ENNReal.ofReal (Real.sqrt ((n : ℝ) / ε)) := by
  have hbase := lemma3_vertex_expected_queries_le hL G hΔ v
  refine hbase.trans ?_
  have hLD_pos : (0 : ℝ) < ((L - G.maxDegree : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hΔ
  have hreal : (v.val : ℝ) / ((L - G.maxDegree : ℕ) : ℝ) ≤ Real.sqrt ((n : ℝ) / ε) := by
    have hv_le : (v.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt v.isLt
    by_cases hn0 : n = 0
    · exact Fin.elim0 (hn0 ▸ v)
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hsq_pos : 0 < Real.sqrt ((n : ℝ) / ε) := Real.sqrt_pos.mpr (div_pos hn_pos hε)
      have hΔ_pos : (0 : ℝ) < (G.maxDegree : ℝ) := lt_of_lt_of_le hsq_pos hΔ_large
      rw [div_le_iff₀ hLD_pos]
      have h1 : (n : ℝ) = ε * (Real.sqrt ((n : ℝ) / ε) * Real.sqrt ((n : ℝ) / ε)) := by
        rw [Real.mul_self_sqrt (by positivity), mul_div_cancel₀ _ hε.ne']
      calc (v.val : ℝ) ≤ (n : ℝ) := hv_le
        _ = Real.sqrt ((n : ℝ) / ε) * (ε * Real.sqrt ((n : ℝ) / ε)) := by linarith
        _ ≤ Real.sqrt ((n : ℝ) / ε) * (ε * (G.maxDegree : ℝ)) := by gcongr
        _ ≤ Real.sqrt ((n : ℝ) / ε) * ((L - G.maxDegree : ℕ) : ℝ) := by gcongr
  have hcast : (v.val : ENNReal) / ((L - G.maxDegree : ℕ) : ENNReal) =
      ENNReal.ofReal ((v.val : ℝ) / ((L - G.maxDegree : ℕ) : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos hLD_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [hcast]
  exact ENNReal.ofReal_le_ofReal hreal

/-- `algo1PrefixCol G hL · t` is measurable into the finite discrete space `Fin n → Fin L`. -/
private theorem measurable_algo1PrefixCol {n L : ℕ} (G : SimpleGraph (Fin n)) (hL : 0 < L) :
    ∀ t : ℕ, Measurable (fun ω : ColorCoins n L => algo1PrefixCol G hL ω t)
  | 0 => measurable_const
  | t + 1 => by
    classical
    have hprev := measurable_algo1PrefixCol G hL t
    intro s _
    rw [show (fun ω => algo1PrefixCol G hL ω (t + 1)) ⁻¹' s =
        ⋃ c ∈ s, (fun ω => algo1PrefixCol G hL ω (t + 1)) ⁻¹' {c} by ext ω; simp]
    refine MeasurableSet.biUnion s.to_countable fun c _ => ?_
    by_cases ht : t < n
    · let vt : Fin n := ⟨t, ht⟩
      have hval_meas : ∀ k : ℕ,
          MeasurableSet {ω : ColorCoins n L |
            isValidColorAt G (algo1PrefixCol G hL ω t) vt (ω vt k)} := fun k => by
        have hp : Measurable fun ω : ColorCoins n L => (algo1PrefixCol G hL ω t, ω vt k) :=
          hprev.prodMk ((measurable_pi_apply k).comp (measurable_pi_apply vt))
        exact hp (t := {p : (Fin n → Fin L) × Fin L | isValidColorAt G p.1 vt p.2})
          MeasurableSet.of_discrete
      have heq_set : (fun ω : ColorCoins n L => algo1PrefixCol G hL ω (t + 1)) ⁻¹' {c} =
          (⋃ k : ℕ,
            ({ω | isValidColorAt G (algo1PrefixCol G hL ω t) vt (ω vt k)} ∩
              (⋂ j ∈ (range k : Set ℕ),
                {ω | ¬ isValidColorAt G (algo1PrefixCol G hL ω t) vt (ω vt j)}) ∩
              {ω | Function.update (algo1PrefixCol G hL ω t) vt (ω vt k) = c})) ∪
          ((⋂ k : ℕ, {ω | ¬ isValidColorAt G (algo1PrefixCol G hL ω t) vt (ω vt k)}) ∩
            {ω | algo1PrefixCol G hL ω t = c}) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
          Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, mem_coe, mem_range]
        by_cases hex : ∃ k : ℕ, isValidColorAt G (algo1PrefixCol G hL ω t) vt (ω vt k)
        · rw [algo1PrefixCol_succ_of_valid G hL ω ht hex]
          constructor
          · intro hupd
            refine Or.inl ⟨Nat.find hex, ⟨Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩,
              hupd⟩
          · rintro (⟨k, ⟨hk, hmin⟩, hupd⟩ | ⟨hall, _⟩)
            · have hk_eq : Nat.find hex = k := le_antisymm (Nat.find_min' hex hk) (by
                by_contra hlt
                exact hmin (Nat.find hex) (by omega) (Nat.find_spec hex))
              simpa [hk_eq] using hupd
            · obtain ⟨k, hk⟩ := hex; exact False.elim (hall k hk)
        · rw [algo1PrefixCol_succ_of_not_valid G hL ω ht hex]
          have hall : ∀ k, ¬ isValidColorAt G (algo1PrefixCol G hL ω t) vt (ω vt k) :=
            fun k hk => hex ⟨k, hk⟩
          constructor
          · intro heq; exact Or.inr ⟨hall, heq⟩
          · rintro (⟨k, ⟨hk, _⟩, _⟩ | ⟨_, heq⟩)
            · exact False.elim (hall k hk)
            · exact heq
      rw [heq_set]
      refine MeasurableSet.union (MeasurableSet.iUnion fun k => ?_) ?_
      · refine ((hval_meas k).inter (MeasurableSet.biInter (Finset.countable_toSet (range k))
          fun j _ => (hval_meas j).compl)).inter ?_
        have hupd_meas : Measurable fun p : (Fin n → Fin L) × Fin L =>
            Function.update p.1 vt p.2 := fun _ _ => MeasurableSet.of_discrete
        have hp : Measurable fun ω : ColorCoins n L =>
            Function.update (algo1PrefixCol G hL ω t) vt (ω vt k) :=
          hupd_meas.comp (hprev.prodMk ((measurable_pi_apply k).comp (measurable_pi_apply vt)))
        exact hp (MeasurableSet.singleton c)
      · exact (MeasurableSet.iInter fun k => (hval_meas k).compl).inter
          (hprev (MeasurableSet.singleton c))
    · have hfun : (fun ω : ColorCoins n L => algo1PrefixCol G hL ω (t + 1)) =
          fun ω => algo1PrefixCol G hL ω t :=
        funext fun ω => algo1PrefixCol_succ_of_ge G hL ω ht
      rw [hfun]
      exact hprev (MeasurableSet.singleton c)

/-- Almost-surely every vertex finds a valid color when `G.maxDegree < L`. -/
private theorem ae_all_vertices_hit_valid {n L : ℕ} (hL : 0 < L)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hΔ : G.maxDegree < L) :
    ∀ᵐ ω ∂(colorCoinsMeasure n hL), ∀ v : Fin n, algo1VertexHitsValid G hL ω v := by
  have hsingle : ∀ v : Fin n,
      colorCoinsMeasure n hL {ω | ¬ algo1VertexHitsValid G hL ω v} = 0 := by
    intro v
    have hmeas_bad : MeasurableSet {ω : ColorCoins n L | ¬ algo1VertexHitsValid G hL ω v} := by
      have heq : {ω : ColorCoins n L | ¬ algo1VertexHitsValid G hL ω v} =
          ⋂ k : ℕ, {ω | ¬ isValidColorAt G (algo1PrefixCol G hL ω v.val) v (ω v k)} := by
        ext ω; simp [algo1VertexHitsValid]
      rw [heq]
      refine MeasurableSet.iInter fun k => ?_
      have hp : Measurable fun ω : ColorCoins n L => (algo1PrefixCol G hL ω v.val, ω v k) :=
        (measurable_algo1PrefixCol G hL v.val).prodMk
          ((measurable_pi_apply k).comp (measurable_pi_apply v))
      exact hp (t := {p : (Fin n → Fin L) × Fin L | ¬ isValidColorAt G p.1 v p.2})
        MeasurableSet.of_discrete
    have hle : colorCoinsMeasure n hL {ω | ¬ algo1VertexHitsValid G hL ω v} ≤ 0 := by
      rw [← lintegral_indicator_one hmeas_bad]
      refine lintegral_colorCoins_split_le hL v _ 0 fun ω => ?_
      have hcol_eq : ∀ τ : ℕ → Fin L,
          algo1PrefixCol G hL (Function.update ω v τ) v.val = algo1PrefixCol G hL ω v.val :=
        fun τ => algo1PrefixCol_congr G hL v.val fun i hi =>
          Function.update_of_ne (fun h => by subst h; omega) τ ω
      have hind : (fun τ : ℕ → Fin L =>
          ({ω' : ColorCoins n L | ¬ algo1VertexHitsValid G hL ω' v}).indicator
            (1 : ColorCoins n L → ENNReal) (Function.update ω v τ)) =
          ({τ : ℕ → Fin L |
            ∀ k, ¬ isValidColorAt G (algo1PrefixCol G hL ω v.val) v (τ k)}).indicator
            (1 : (ℕ → Fin L) → ENNReal) := by
        ext τ
        by_cases h : ∀ k, ¬ isValidColorAt G (algo1PrefixCol G hL ω v.val) v (τ k)
        · have h1 : Function.update ω v τ ∈
              {ω' : ColorCoins n L | ¬ algo1VertexHitsValid G hL ω' v} := by
            rintro ⟨k, hk⟩
            rw [hcol_eq τ, Function.update_self] at hk
            exact h k hk
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h]
          rfl
        · have h1 : Function.update ω v τ ∉
              {ω' : ColorCoins n L | ¬ algo1VertexHitsValid G hL ω' v} := by
            simp only [Set.mem_ofPred_eq, not_not, algo1VertexHitsValid, hcol_eq τ,
              Function.update_self]
            by_contra hnot; exact h (fun k hk => hnot ⟨k, hk⟩)
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h]
      have hmeas_τ : MeasurableSet
          {τ : ℕ → Fin L | ∀ k, ¬ isValidColorAt G (algo1PrefixCol G hL ω v.val) v (τ k)} := by
        have : {τ : ℕ → Fin L | ∀ k, ¬ isValidColorAt G (algo1PrefixCol G hL ω v.val) v (τ k)} =
            ⋂ k : ℕ, {τ | ¬ isValidColorAt G (algo1PrefixCol G hL ω v.val) v (τ k)} := by
          ext τ; simp
        rw [this]
        exact MeasurableSet.iInter fun k =>
          (show MeasurableSet
            ((fun τ : ℕ → Fin L => τ k) ⁻¹'
              {c : Fin L | ¬ isValidColorAt G (algo1PrefixCol G hL ω v.val) v c}) from
            measurable_pi_apply k MeasurableSet.of_discrete)
      rw [hind, lintegral_indicator_one hmeas_τ,
        trialMeasure_all_invalid_eq_zero hL G hΔ (algo1PrefixCol G hL ω v.val) v]
    exact le_antisymm hle zero_le
  rw [ae_iff]
  have hsub : {ω : ColorCoins n L | ¬ ∀ v : Fin n, algo1VertexHitsValid G hL ω v} ⊆
      ⋃ v : Fin n, {ω | ¬ algo1VertexHitsValid G hL ω v} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_forall] at hω
    simpa using hω
  exact le_antisymm ((measure_mono hsub).trans ((measure_iUnion_le _).trans (by
    simp [hsingle]))) zero_le

/-- **Algorithm 1 Las Vegas correctness**: for every `G` with `G.maxDegree < L` and every oracle
`O : GraphOracle G`, `algo1Alg n hL` halts almost surely and every halting run outputs a valid
`L`-coloring of `G`. -/
theorem algo1_isLasVegasColoring {n L : ℕ} (hL : 0 < L)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (O : GraphOracle G) (hΔ : G.maxDegree < L) :
    (algo1Alg n hL).IsLasVegasColoring G O := by
  refine RandomizedQueryAlg.isLasVegasColoring_mk ?_ (fun ω hH => algo1_valid_of_halts hL ω O hH)
  filter_upwards [ae_all_vertices_hit_valid hL G hΔ] with ω hω
  exact (algo1_halts_and_queryCount_of_all_valid hL ω O hω).1

/-- Measurability of the per-vertex query bound `algo1VertexQueryBound`. -/
private theorem measurable_algo1VertexQueryBound {n L : ℕ} (hL : 0 < L)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    Measurable fun ω : ColorCoins n L => algo1VertexQueryBound G hL ω v := by
  have hcoord : ∀ j : ℕ, Measurable fun ω : ColorCoins n L => ω v j := fun j =>
    (measurable_pi_apply j).comp (measurable_pi_apply v)
  have hpair : ∀ j : ℕ, Measurable fun ω : ColorCoins n L =>
      (algo1PrefixCol G hL ω v.val, ω v j) := fun j =>
    (measurable_algo1PrefixCol G hL v.val).prodMk (hcoord j)
  have hterm_m : ∀ k : ℕ, Measurable fun ω : ColorCoins n L =>
      if (∀ j < k, ¬ isValidColorAt G (algo1PrefixCol G hL ω v.val) v (ω v j)) then
        (colorClassSize (algo1PrefixCol G hL ω v.val) v (ω v k) : ENNReal) else 0 := by
    intro k
    have hpred : MeasurableSet {ω : ColorCoins n L |
        ∀ j < k, ¬ isValidColorAt G (algo1PrefixCol G hL ω v.val) v (ω v j)} := by
      have : {ω : ColorCoins n L |
          ∀ j < k, ¬ isValidColorAt G (algo1PrefixCol G hL ω v.val) v (ω v j)} =
          ⋂ j ∈ (range k : Set ℕ),
            {ω | ¬ isValidColorAt G (algo1PrefixCol G hL ω v.val) v (ω v j)} := by
        ext ω; simp
      rw [this]
      refine MeasurableSet.biInter (Finset.countable_toSet (range k)) fun j _ => ?_
      exact (hpair j)
        (show MeasurableSet {p : (Fin n → Fin L) × Fin L | ¬ isValidColorAt G p.1 v p.2} from
          MeasurableSet.of_discrete)
    have hval : Measurable fun ω : ColorCoins n L =>
        (colorClassSize (algo1PrefixCol G hL ω v.val) v (ω v k) : ENNReal) :=
      fun s _ => (hpair k)
        (show MeasurableSet
          ((fun p : (Fin n → Fin L) × Fin L => (colorClassSize p.1 v p.2 : ENNReal)) ⁻¹' s) from
          MeasurableSet.of_discrete)
    exact hval.ite hpred measurable_const
  have hsup : (fun ω : ColorCoins n L => algo1VertexQueryBound G hL ω v) =
      fun ω => ⨆ N : ℕ, ∑ k ∈ range N,
        if (∀ j < k, ¬ isValidColorAt G (algo1PrefixCol G hL ω v.val) v (ω v j)) then
          (colorClassSize (algo1PrefixCol G hL ω v.val) v (ω v k) : ENNReal) else 0 := by
    funext ω
    unfold algo1VertexQueryBound
    exact ENNReal.tsum_eq_iSup_nat
  rw [hsup]
  exact Measurable.iSup fun N => Finset.measurable_sum (range N) fun k _ => hterm_m k

/-- **Algorithm 1 total expected query bound**: for every `G` with `G.maxDegree < L`,
`(algo1Alg n hL).expectedQueries O ≤ (n * (n - 1) / 2) / (L - G.maxDegree)`. -/
theorem algo1_expected_queries_le {n L : ℕ} (hL : 0 < L)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (O : GraphOracle G) (hΔ : G.maxDegree < L) :
    (algo1Alg n hL).expectedQueries O ≤
      ((n * (n - 1) / 2 : ℕ) : ENNReal) / ((L - G.maxDegree : ℕ) : ENNReal) := by
  have hae : ∀ᵐ ω ∂(colorCoinsMeasure n hL),
      (algo1Strategy hL ω).queryCount O ≤ ∑ v : Fin n, algo1VertexQueryBound G hL ω v := by
    filter_upwards [ae_all_vertices_hit_valid hL G hΔ] with ω hω
    rw [(algo1_halts_and_queryCount_of_all_valid hL ω O hω).2]
    exact sum_le_sum fun v _ => algo1VertexQueries_le_bound G hL ω v
  calc (algo1Alg n hL).expectedQueries O
      ≤ ∫⁻ ω, ∑ v : Fin n, algo1VertexQueryBound G hL ω v ∂(colorCoinsMeasure n hL) :=
        (algo1Alg n hL).expectedQueries_le_of_ae O hae
    _ = ∑ v : Fin n, ∫⁻ ω, algo1VertexQueryBound G hL ω v ∂(colorCoinsMeasure n hL) :=
        lintegral_finsetSum univ fun v _ => measurable_algo1VertexQueryBound hL G v
    _ ≤ ∑ v : Fin n, (v.val : ENNReal) / ((L - G.maxDegree : ℕ) : ENNReal) := by
        refine sum_le_sum fun v _ => ?_
        refine lintegral_colorCoins_split_le hL v _ _ fun ω => ?_
        have hcol_eq : ∀ τ : ℕ → Fin L,
            algo1PrefixCol G hL (Function.update ω v τ) v.val = algo1PrefixCol G hL ω v.val :=
          fun τ => algo1PrefixCol_congr G hL v.val fun i hi =>
            Function.update_of_ne (fun h => by subst h; omega) τ ω
        have hfun : (fun τ => algo1VertexQueryBound G hL (Function.update ω v τ) v) =
            fun τ => ∑' k : ℕ,
              if (∀ j < k, ¬ isValidColorAt G (algo1PrefixCol G hL ω v.val) v (τ j)) then
                (colorClassSize (algo1PrefixCol G hL ω v.val) v (τ k) : ENNReal) else 0 := by
          ext τ
          simp only [algo1VertexQueryBound, hcol_eq τ, Function.update_self]
        rw [hfun]
        exact lintegral_trial_vertexQueryBound_le hL G hΔ (algo1PrefixCol G hL ω v.val) v
    _ = (∑ v : Fin n, (v.val : ENNReal)) / ((L - G.maxDegree : ℕ) : ENNReal) := by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    _ = ((n * (n - 1) / 2 : ℕ) : ENNReal) / ((L - G.maxDegree : ℕ) : ENNReal) := by
        congr 1
        have hsum_nat : ∑ v : Fin n, v.val = n * (n - 1) / 2 := by
          rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id]
        exact_mod_cast hsum_nat

end Papers.arxiv_2102_07089
