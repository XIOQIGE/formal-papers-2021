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

public import Papers.arxiv_2102_07089.Algorithm1

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 2 and Monte Carlo Conversion (`arXiv:2102.07089` §3.1)

This module formalizes Theorem 2 (`theorem:theorem 2`, `main.tex:431–501`) and the high-probability
Monte Carlo conversion (`main.tex:507`, Table 1) of Morris–Song (`arXiv:2102.07089`):

1. **Sequential composition (`seqOracleCompStrategy`)**: runs a finite `Cslib.OracleComp` (such as
   `findDegreesComp`) followed by an adaptive `QueryStrategy`.
2. **Theorem 2 (known-degree variant, `theorem2_knownDeg`)**: for every `ε > 0`, dispatching between
   `greedyColorWithDegsComp` (for `Δ < ⌈√(n / ε)⌉`) and `algo1Alg` (for `Δ ≥ ⌈√(n / ε)⌉`) yields a
   Las Vegas `(1 + ε)Δ`-coloring algorithm with expected queries at most `n * (√(n / ε) + 1)`.
3. **Theorem 2 (unknown-degree variant, `theorem2`)**: first computes all vertex degrees via binary
   search `findDegreesComp` (`≤ n * (Nat.log 2 n + 1)` neighbor queries) and then dispatches,
   achieving expected queries at most `4 * ε^{-1/2} * n * √n` for `0 < ε ≤ 1`.
4. **Monte Carlo conversion (`repeatTruncatedAlg`, `theorem2_monteCarlo`)**: repeating a truncated
   Las Vegas algorithm `r = k * (Nat.log 2 n + 1)` times with budget `B = ⌈8 * n * √(n / ε)⌉` gives
   a `(r * B)`-query-bounded algorithm with failure probability at most `1 / n^k`.

## Main definitions

* `Papers.arxiv_2102_07089.seqOracleCompStrategy`: sequential composition of a finite
  `OracleComp` with a `QueryStrategy`.
* `Papers.arxiv_2102_07089.theorem2KnownDegAlg` and `Papers.arxiv_2102_07089.theorem2Alg`:
  the combined Las Vegas algorithms for Theorem 2.
* `Papers.arxiv_2102_07089.repeatTruncatedStrategy` and
  `Papers.arxiv_2102_07089.repeatTruncatedAlg`: `r`-repetition Monte Carlo conversion.

## Main results

* `Papers.arxiv_2102_07089.theorem2_knownDeg` and `Papers.arxiv_2102_07089.theorem2`:
  Theorem 2 (`theorem:theorem 2`).
* `Papers.arxiv_2102_07089.repeatTruncatedAlg_isQueryBounded`,
  `Papers.arxiv_2102_07089.repeatTruncatedAlg_failureProb_le`, and
  `Papers.arxiv_2102_07089.theorem2_monteCarlo`: high-probability Monte Carlo conversion.
-/

public section

namespace Papers.arxiv_2102_07089

open Finset MeasureTheory

private instance instProbCoinsLocal {n L : ℕ} (hL : 0 < L) :
    IsProbabilityMeasure (colorCoinsMeasure n hL) :=
  isProbabilityMeasure_colorCoinsMeasure n hL

/-! ### Part A: Sequential Composition and Theorem 2 (`theorem:theorem 2`) -/

/-- Run a finite `Cslib.OracleComp (graphOracleSpec n) α` first, then continue with an adaptive
`QueryStrategy n β` depending on its output. -/
def seqOracleCompStrategy {n : ℕ} {α β : Type*}
    (p : Cslib.OracleComp (graphOracleSpec n) α) (f : α → QueryStrategy n β) :
    QueryStrategy n β := fun hist =>
  match p, hist with
  | .pure a, rest => f a rest
  | .liftBind q _, [] => .inr q
  | .liftBind q cont, ⟨q', ans⟩ :: rest =>
      if hq : q' = q then
        seqOracleCompStrategy (cont (hq ▸ ans)) f rest
      else .inr q

/-- Shift-invariance of `runStepsFrom` when strategy `S` behaves like `S'` after a fixed prefix
`hist`. -/
private theorem runStepsFrom_shift {n : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (O : GraphOracle G) (S S' : QueryStrategy n α) (hist : QueryHistory n)
    (hS : ∀ tail : QueryHistory n, S (hist ++ tail) = S' tail) :
    ∀ (m : ℕ) (tail : QueryHistory n),
      runStepsFrom S O m (hist ++ tail) =
        (runStepsFrom S' O m tail).map fun r => (r.1, hist.length + r.2)
  | 0, tail => by
    have h0 := hS tail
    cases hfa : S' tail with
    | inl b =>
      rw [runStepsFrom_of_inl _ O 0 _ (h0.trans hfa), runStepsFrom_of_inl _ O 0 _ hfa]
      simp [List.length_append]
    | inr q =>
      rw [runStepsFrom_zero_of_inr _ O _ (h0.trans hfa), runStepsFrom_zero_of_inr _ O _ hfa]
      rfl
  | m + 1, tail => by
    have h0 := hS tail
    cases hfa : S' tail with
    | inl b =>
      rw [runStepsFrom_of_inl _ O (m + 1) _ (h0.trans hfa),
        runStepsFrom_of_inl _ O (m + 1) _ hfa]
      simp [List.length_append]
    | inr q =>
      rw [runStepsFrom_succ_of_inr _ O m _ (h0.trans hfa),
        runStepsFrom_succ_of_inr _ O m _ hfa, List.append_assoc]
      exact runStepsFrom_shift O S S' hist hS m (tail ++ [⟨q, O.answer q⟩])

private theorem runStepsFrom_seqOracleCompStrategy_aux {n : ℕ} {α β : Type*}
    {G : SimpleGraph (Fin n)} (O : GraphOracle G) :
    ∀ (p : Cslib.OracleComp (graphOracleSpec n) α) (f : α → QueryStrategy n β)
      (S : QueryStrategy n β) (fuel : ℕ) (hist : QueryHistory n),
      (∀ tail : QueryHistory n, S (hist ++ tail) = seqOracleCompStrategy p f tail) →
      runStepsFrom S O fuel hist =
        if fuel < costOfOracleComp O p then none
        else (runSteps (f (evalOfOracleComp O p)) O (fuel - costOfOracleComp O p)).map
          fun r => (r.1, hist.length + costOfOracleComp O p + r.2)
  | .pure a, f, S, fuel, hist, hS => by
    have h0 : costOfOracleComp O (.pure a) = 0 := costOfOracleComp_pure O a
    have he : evalOfOracleComp O (.pure a) = a := evalOfOracleComp_pure O a
    rw [h0, he]
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
    simpa [runSteps_eq_runStepsFrom] using runStepsFrom_shift O S (f a) hist hS fuel []
  | .liftBind q cont, f, S, fuel, hist, hS => by
    have hq : S hist = .inr q := by
      simpa [seqOracleCompStrategy] using hS []
    have hcost : costOfOracleComp O (.liftBind q cont) =
        1 + costOfOracleComp O (cont (O.answer q)) :=
      costOfOracleComp_liftBind O q cont
    have heval : evalOfOracleComp O (.liftBind q cont) =
        evalOfOracleComp O (cont (O.answer q)) :=
      evalOfOracleComp_liftBind O q cont
    cases fuel with
    | zero =>
      rw [hcost, Nat.add_comm 1]
      simp only [Nat.zero_lt_succ, ↓reduceIte]
      exact runStepsFrom_zero_of_inr S O hist hq
    | succ fuel =>
      rw [runStepsFrom_succ_of_inr S O fuel hist hq]
      have hnext : ∀ tail : QueryHistory n,
          S ((hist ++ [⟨q, O.answer q⟩]) ++ tail) =
            seqOracleCompStrategy (cont (O.answer q)) f tail := by
        intro tail
        rw [List.append_assoc, List.singleton_append, hS]
        simp [seqOracleCompStrategy]
      have hrec := runStepsFrom_seqOracleCompStrategy_aux O (cont (O.answer q)) f S fuel
        (hist ++ [⟨q, O.answer q⟩]) hnext
      rw [hrec, hcost, heval]
      simp only [Nat.add_comm 1, Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub,
        List.length_append, List.length_singleton]
      split_ifs
      · rfl
      · cases runSteps (f (evalOfOracleComp O (cont (O.answer q)))) O
            (fuel - costOfOracleComp O (cont (O.answer q))) with
        | none => rfl
        | some r => simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]; omega

private theorem runSteps_seqOracleCompStrategy {n : ℕ} {α β : Type*}
    {G : SimpleGraph (Fin n)} (O : GraphOracle G)
    (p : Cslib.OracleComp (graphOracleSpec n) α) (f : α → QueryStrategy n β) (fuel : ℕ) :
    runSteps (seqOracleCompStrategy p f) O fuel =
      if fuel < costOfOracleComp O p then none
      else (runSteps (f (evalOfOracleComp O p)) O (fuel - costOfOracleComp O p)).map
        fun r => (r.1, costOfOracleComp O p + r.2) := by
  simpa [runSteps_eq_runStepsFrom] using
    runStepsFrom_seqOracleCompStrategy_aux O p f (seqOracleCompStrategy p f) fuel []
      (fun _ => rfl)

/-- **Combined Las Vegas algorithm for Theorem 2 (known-degree variant, §2 L355 & §3.1)**:
given vertex degrees `degs` (with `Δ = max degs`) and threshold `τ`, runs greedy `(Δ + 1)`-coloring
if `Δ < τ` and Algorithm 1 otherwise. -/
noncomputable def theorem2KnownDegAlg {n L : ℕ} (hL : 0 < L)
    (degs : Fin n → ℕ) (threshold : ℕ) :
    RandomizedQueryAlg (ColorCoins n L) n (Fin n → Fin L) :=
  if univ.sup degs < threshold then
    { μ := colorCoinsMeasure n hL
      isProb := inferInstance
      strat := fun _ => strategyOfOracleComp (greedyColorWithDegsComp hL degs)
      measurable_runSteps := fun {_} O fuel E => by
        by_cases h : runSteps (strategyOfOracleComp (greedyColorWithDegsComp hL degs)) O fuel ∈ E
        · simp [h]
        · simp [h] }
  else
    algo1Alg n hL

/-- **Combined Las Vegas algorithm for Theorem 2 (unknown-degree variant, `main.tex:434–501`)**:
first computes all vertex degrees and `Δ = G.maxDegree` via binary search (`findDegreesComp n`,
`≤ n * (Nat.log 2 n + 1)` neighbor queries), then runs `greedyColorWithDegsComp` if `Δ < threshold`
and `algo1Strategy` otherwise. -/
noncomputable def theorem2Alg (n : ℕ) {L : ℕ} (hL : 0 < L) (threshold : ℕ) :
    RandomizedQueryAlg (ColorCoins n L) n (Fin n → Fin L) where
  μ := colorCoinsMeasure n hL
  isProb := inferInstance
  strat := fun ω =>
    seqOracleCompStrategy (findDegreesComp n) fun degs =>
      if univ.sup degs < threshold then
        strategyOfOracleComp (greedyColorWithDegsComp hL degs)
      else
        algo1Strategy hL ω
  measurable_runSteps := by
    intro G O fuel E
    let c₀ := costOfOracleComp O (findDegreesComp n)
    let degs₀ := evalOfOracleComp O (findDegreesComp n)
    have hfun : (fun ω : ColorCoins n L =>
        runSteps (seqOracleCompStrategy (findDegreesComp n) fun degs =>
          if univ.sup degs < threshold then
            strategyOfOracleComp (greedyColorWithDegsComp hL degs)
          else algo1Strategy hL ω) O fuel) =
        if fuel < c₀ then fun _ => none
        else if univ.sup degs₀ < threshold then
          fun _ => (runSteps (strategyOfOracleComp (greedyColorWithDegsComp hL degs₀)) O
            (fuel - c₀)).map fun r => (r.1, c₀ + r.2)
        else
          (Option.map fun r => (r.1, c₀ + r.2)) ∘
            (fun ω => runSteps (algo1Strategy hL ω) O (fuel - c₀)) := by
      funext ω
      rw [runSteps_seqOracleCompStrategy O (findDegreesComp n)]
      split_ifs <;> rfl
    rw [hfun]
    split_ifs
    · by_cases h : (none : Option ((Fin n → Fin L) × ℕ)) ∈ E <;> simp [h]
    · by_cases h : ((runSteps (strategyOfOracleComp (greedyColorWithDegsComp hL degs₀)) O
          (fuel - c₀)).map fun r => (r.1, c₀ + r.2)) ∈ E <;> simp [h]
    · rw [Set.preimage_comp]
      have hstrat := algo1Alg_strat n hL
      have hm := (algo1Alg n hL).measurable_runSteps O (fuel - c₀)
        ((Option.map fun r : (Fin n → Fin L) × ℕ => (r.1, c₀ + r.2)) ⁻¹' E)
      rwa [hstrat] at hm

/-- **Theorem 2 (`theorem:theorem 2`, known-degree variant, all `ε > 0`)**:
when vertex degrees are known (`§2`), for EVERY `ε > 0` and any `n`-vertex graph `G` with
`G.maxDegree < L` and `ε * G.maxDegree ≤ L - G.maxDegree` (i.e. `L ≥ (1 + ε) Δ`), setting
`threshold = ⌈√(n / ε)⌉` yields a Las Vegas `L`-coloring algorithm with expected query complexity
at most `n * (√(n / ε) + 1)`. -/
theorem theorem2_knownDeg {n L : ℕ} (hL : 0 < L)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (O : GraphOracle G)
    (hΔ : G.maxDegree < L) (ε : ℝ) (hε : 0 < ε)
    (hL_eps : ε * (G.maxDegree : ℝ) ≤ ((L - G.maxDegree : ℕ) : ℝ)) :
    let threshold := Nat.ceil (Real.sqrt ((n : ℝ) / ε))
    let A := theorem2KnownDegAlg hL (fun v => G.degree v) threshold
    A.IsLasVegasColoring G O ∧
    A.expectedQueries O ≤ ENNReal.ofReal ((n : ℝ) * (Real.sqrt ((n : ℝ) / ε) + 1)) := by
  dsimp only
  set threshold := Nat.ceil (Real.sqrt ((n : ℝ) / ε))
  have hsup : univ.sup (fun v : Fin n => G.degree v) = G.maxDegree := by
    apply le_antisymm
    · exact Finset.sup_le fun v _ => G.degree_le_maxDegree v
    · exact G.maxDegree_le_of_forall_degree_le _ fun v =>
        Finset.le_sup (f := fun v : Fin n => G.degree v) (mem_univ v)
  by_cases hsmall : G.maxDegree < threshold
  · have hA_strat : ∀ ω, (theorem2KnownDegAlg hL (fun v => G.degree v) threshold).strat ω =
        strategyOfOracleComp (greedyColorWithDegsComp hL (fun v => G.degree v)) := fun _ => by
      unfold theorem2KnownDegAlg; simp [hsup, hsmall]
    have hA_μ : (theorem2KnownDegAlg hL (fun v => G.degree v) threshold).μ =
        colorCoinsMeasure n hL := by
      unfold theorem2KnownDegAlg; simp [hsup, hsmall]
    have hrun := runSteps_strategyOfOracleComp O (greedyColorWithDegsComp hL (fun v => G.degree v))
    have hval := isValidColoring_greedyColorWithDegsComp hL O hΔ
    have hcost := costOfOracleComp_greedyColorWithDegsComp_le hL O hΔ
    have hΔ_le : (G.maxDegree : ℝ) ≤ Real.sqrt ((n : ℝ) / ε) + 1 := by
      have h1 : (G.maxDegree : ℝ) + 1 ≤ (threshold : ℝ) := by exact_mod_cast hsmall
      have h2 : (threshold : ℝ) < Real.sqrt ((n : ℝ) / ε) + 1 :=
        Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
      linarith
    constructor
    · refine RandomizedQueryAlg.isLasVegasColoring_mk ?_ ?_
      · refine Filter.Eventually.of_forall fun ω => ?_
        rw [hA_strat ω]
        exact ((strategyOfOracleComp _).halts_output_queryCount_of_runSteps O hrun).1
      · intro ω hH
        have hH' : (strategyOfOracleComp
            (greedyColorWithDegsComp hL (fun v => G.degree v))).Halts O :=
          hA_strat ω ▸ hH
        have hout_eq :
            ((theorem2KnownDegAlg hL (fun v => G.degree v) threshold).strat ω).output O hH =
            (strategyOfOracleComp
              (greedyColorWithDegsComp hL (fun v => G.degree v))).output O hH' := by
          generalize_proofs; simp [hA_strat ω]
        rw [hout_eq]
        obtain ⟨_, hout, _⟩ := (strategyOfOracleComp _).halts_output_queryCount_of_runSteps O hrun
        simpa [hout] using hval
    · have hq : ∀ ω : ColorCoins n L,
          ((theorem2KnownDegAlg hL (fun v => G.degree v) threshold).strat ω).queryCount O ≤
            ENNReal.ofReal ((n : ℝ) * (Real.sqrt ((n : ℝ) / ε) + 1)) := fun ω => by
        rw [hA_strat ω]
        obtain ⟨_, _, hqc⟩ := (strategyOfOracleComp _).halts_output_queryCount_of_runSteps O hrun
        rw [hqc, ← ENNReal.ofReal_natCast]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcostR :
            (costOfOracleComp O (greedyColorWithDegsComp hL fun v => G.degree v) : ℝ) ≤
              (n : ℝ) * (G.maxDegree : ℝ) := by
          exact_mod_cast hcost
        exact hcostR.trans (mul_le_mul_of_nonneg_left hΔ_le (Nat.cast_nonneg n))
      calc (theorem2KnownDegAlg hL (fun v => G.degree v) threshold).expectedQueries O
          ≤ ∫⁻ _ω, ENNReal.ofReal ((n : ℝ) * (Real.sqrt ((n : ℝ) / ε) + 1))
              ∂(theorem2KnownDegAlg hL (fun v => G.degree v) threshold).μ :=
            RandomizedQueryAlg.expectedQueries_le_of_ae _ O (Filter.Eventually.of_forall hq)
        _ = ENNReal.ofReal ((n : ℝ) * (Real.sqrt ((n : ℝ) / ε) + 1)) := by
            rw [hA_μ]; simp [lintegral_const, measure_univ]
  · have hA : theorem2KnownDegAlg hL (fun v => G.degree v) threshold = algo1Alg n hL := by
      unfold theorem2KnownDegAlg; simp [hsup, hsmall]
    rw [hA]
    refine ⟨algo1_isLasVegasColoring hL G O hΔ, ?_⟩
    have hΔ_ge : Real.sqrt ((n : ℝ) / ε) ≤ (G.maxDegree : ℝ) := by
      have h1 : threshold ≤ G.maxDegree := Nat.le_of_not_lt hsmall
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hsum_le := algo1_expected_queries_le hL G O hΔ
    refine hsum_le.trans ?_
    have hLD_pos : (0 : ℝ) < ((L - G.maxDegree : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hΔ
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hLD_pos]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hhalf : ((n * (n - 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
        have h1 : n * (n - 1) / 2 ≤ n * n :=
          (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
        exact_mod_cast h1
      rw [div_le_iff₀ hLD_pos]
      have h1 : (n : ℝ) = ε * (Real.sqrt ((n : ℝ) / ε) * Real.sqrt ((n : ℝ) / ε)) := by
        rw [Real.mul_self_sqrt (by positivity), mul_div_cancel₀ _ hε.ne']
      calc ((n * (n - 1) / 2 : ℕ) : ℝ)
          ≤ (n : ℝ) * (n : ℝ) := hhalf
        _ = (n : ℝ) * (Real.sqrt ((n : ℝ) / ε) * (ε * Real.sqrt ((n : ℝ) / ε))) := by
            have h2 : (n : ℝ) * (n : ℝ) =
                (n : ℝ) * (ε * (Real.sqrt ((n : ℝ) / ε) * Real.sqrt ((n : ℝ) / ε))) := by
              congr 1
            rw [h2]; ring
        _ ≤ (n : ℝ) * (Real.sqrt ((n : ℝ) / ε) * (ε * (G.maxDegree : ℝ))) := by gcongr
        _ ≤ (n : ℝ) * (Real.sqrt ((n : ℝ) / ε) * ((L - G.maxDegree : ℕ) : ℝ)) := by gcongr
        _ ≤ (n : ℝ) * ((Real.sqrt ((n : ℝ) / ε) + 1) * ((L - G.maxDegree : ℕ) : ℝ)) := by
            gcongr; linarith
        _ = (n : ℝ) * (Real.sqrt ((n : ℝ) / ε) + 1) * ((L - G.maxDegree : ℕ) : ℝ) := by ring

/-- **Theorem 2 (`theorem:theorem 2`, `main.tex:431–501`, unknown degrees)**:
without prior knowledge of `Δ` or vertex degrees, `theorem2Alg n hL ⌈√(n / ε)⌉` first searches
all vertex degrees in `≤ n * (Nat.log 2 n + 1)` neighbor queries, then dispatches between greedy
`(Δ + 1)`-coloring and Algorithm 1. It is a Las Vegas `L`-coloring algorithm for every `G` with
`G.maxDegree < L`, and whenever `0 < ε ≤ 1` and `ε * G.maxDegree ≤ L - G.maxDegree` (`n ≥ 1`), its
expected query complexity is at most `4 * ε^{-1/2} * n * √n`. -/
theorem theorem2 {n L : ℕ} (hn : 1 ≤ n) (hL : 0 < L)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (O : GraphOracle G)
    (hΔ : G.maxDegree < L) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hL_eps : ε * (G.maxDegree : ℝ) ≤ ((L - G.maxDegree : ℕ) : ℝ)) :
    let threshold := Nat.ceil (Real.sqrt ((n : ℝ) / ε))
    let A := theorem2Alg n hL threshold
    A.IsLasVegasColoring G O ∧
    A.expectedQueries O ≤ ENNReal.ofReal (4 * (n : ℝ) * Real.sqrt ((n : ℝ) / ε)) := by
  dsimp only
  set threshold := Nat.ceil (Real.sqrt ((n : ℝ) / ε))
  set c₀ := costOfOracleComp O (findDegreesComp n)
  have hc₀_le : c₀ ≤ n * (Nat.log 2 n + 1) := costOfOracleComp_findDegreesComp_le O
  have hdegs : evalOfOracleComp O (findDegreesComp n) = fun v => G.degree v :=
    evalOfOracleComp_findDegreesComp O
  have hsup : univ.sup (fun v : Fin n => G.degree v) = G.maxDegree := by
    apply le_antisymm
    · exact Finset.sup_le fun v _ => G.degree_le_maxDegree v
    · exact G.maxDegree_le_of_forall_degree_le _ fun v =>
        Finset.le_sup (f := fun v : Fin n => G.degree v) (mem_univ v)
  let phase2 (ω : ColorCoins n L) : QueryStrategy n (Fin n → Fin L) :=
    if G.maxDegree < threshold then
      strategyOfOracleComp (greedyColorWithDegsComp hL (fun v => G.degree v))
    else algo1Strategy hL ω
  have hrun_eq : ∀ (ω : ColorCoins n L) (fuel : ℕ),
      runSteps ((theorem2Alg n hL threshold).strat ω) O fuel =
        if fuel < c₀ then none
        else (runSteps (phase2 ω) O (fuel - c₀)).map fun r => (r.1, c₀ + r.2) := by
    intro ω fuel
    change runSteps (seqOracleCompStrategy (findDegreesComp n) _) O fuel = _
    rw [runSteps_seqOracleCompStrategy O (findDegreesComp n), hdegs, hsup]
  have hphase_bridge : ∀ (ω : ColorCoins n L) (hH : (phase2 ω).Halts O),
      ∃ hH' : ((theorem2Alg n hL threshold).strat ω).Halts O,
        ((theorem2Alg n hL threshold).strat ω).output O hH' = (phase2 ω).output O hH ∧
        ((theorem2Alg n hL threshold).strat ω).queryCount O =
          (c₀ : ENNReal) + (phase2 ω).queryCount O := by
    classical
    intro ω hH
    have hspec := Nat.find_spec hH
    obtain ⟨⟨out, q⟩, hrun⟩ := Option.isSome_iff_exists.mp hspec
    obtain ⟨_, hout, hqc⟩ := (phase2 ω).halts_output_queryCount_of_runSteps O hrun
    have hrun' : runSteps ((theorem2Alg n hL threshold).strat ω) O (c₀ + Nat.find hH) =
        some (out, c₀ + q) := by
      rw [hrun_eq]
      have hnot : ¬ c₀ + Nat.find hH < c₀ := by omega
      simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left, hrun, Option.map_some]
    obtain ⟨hH', hout', hqc'⟩ :=
      ((theorem2Alg n hL threshold).strat ω).halts_output_queryCount_of_runSteps O hrun'
    exact ⟨hH', hout'.trans hout.symm, by rw [hqc', hqc, Nat.cast_add]⟩
  have hvalid_any : ∀ (ω : ColorCoins n L) (hH' : ((theorem2Alg n hL threshold).strat ω).Halts O),
      IsValidColoring G (((theorem2Alg n hL threshold).strat ω).output O hH') := by
    classical
    intro ω hH'
    have hspec := Nat.find_spec hH'
    obtain ⟨⟨out, q⟩, hrun'⟩ := Option.isSome_iff_exists.mp hspec
    obtain ⟨_, hout', _⟩ :=
      ((theorem2Alg n hL threshold).strat ω).halts_output_queryCount_of_runSteps O hrun'
    rw [hrun_eq] at hrun'
    by_cases hlt : Nat.find hH' < c₀
    · simp [hlt] at hrun'
    · simp only [hlt, ↓reduceIte] at hrun'
      cases h2 : runSteps (phase2 ω) O (Nat.find hH' - c₀) with
      | none => simp [h2] at hrun'
      | some r =>
        rw [h2] at hrun'
        have hr1 : r.1 = out := (Prod.mk.inj (Option.some.inj hrun')).1
        rw [hout', ← hr1]
        obtain ⟨hH2, hout2, _⟩ := (phase2 ω).halts_output_queryCount_of_runSteps O h2
        rw [← hout2]
        by_cases hsm : G.maxDegree < threshold
        · have hph : phase2 ω =
              strategyOfOracleComp (greedyColorWithDegsComp hL (fun v => G.degree v)) := by
            simp [phase2, hsm]
          have hr_g := runSteps_strategyOfOracleComp O
            (greedyColorWithDegsComp hL (fun v => G.degree v))
          obtain ⟨hHg, houtg, _⟩ := (strategyOfOracleComp
            (greedyColorWithDegsComp hL (fun v => G.degree v))).halts_output_queryCount_of_runSteps
            O hr_g
          have heq_out : (phase2 ω).output O hH2 =
              evalOfOracleComp O (greedyColorWithDegsComp hL (fun v => G.degree v)) := by
            have hH2' : (strategyOfOracleComp
                (greedyColorWithDegsComp hL (fun v => G.degree v))).Halts O := hph ▸ hH2
            have : (phase2 ω).output O hH2 =
                (strategyOfOracleComp
                  (greedyColorWithDegsComp hL (fun v => G.degree v))).output O hH2' := by
              generalize_proofs; simp [hph]
            exact this.trans houtg
          rw [heq_out]
          exact isValidColoring_greedyColorWithDegsComp hL O hΔ
        · have hph : phase2 ω = algo1Strategy hL ω := by simp [phase2, hsm]
          have hH2' : (algo1Strategy hL ω).Halts O := hph ▸ hH2
          have heq_out : (phase2 ω).output O hH2 = (algo1Strategy hL ω).output O hH2' := by
            generalize_proofs; simp [hph]
          rw [heq_out]
          exact algo1_valid_of_halts hL ω O hH2'
  have hkd := theorem2_knownDeg hL G O hΔ ε hε hL_eps
  have hphase_eq : ∀ ω : ColorCoins n L,
      phase2 ω = (theorem2KnownDegAlg hL (fun v => G.degree v) threshold).strat ω := by
    intro ω
    unfold theorem2KnownDegAlg
    by_cases hsm : G.maxDegree < threshold
    · simp [phase2, hsup, hsm]
    · simp [phase2, hsup, hsm, algo1Alg_strat]
  have hμ : (theorem2KnownDegAlg hL (fun v => G.degree v) threshold).μ =
      colorCoinsMeasure n hL := by
    unfold theorem2KnownDegAlg
    by_cases hsm : G.maxDegree < threshold
    · simp [hsup, hsm]
    · simp [hsup, hsm, algo1Alg_μ]
  have hae_halts2 : ∀ᵐ ω ∂(colorCoinsMeasure n hL), (phase2 ω).Halts O := by
    have h1 := hkd.1.1
    rw [hμ] at h1
    filter_upwards [h1] with ω hω
    rwa [hphase_eq ω]
  constructor
  · refine RandomizedQueryAlg.isLasVegasColoring_mk ?_ hvalid_any
    filter_upwards [hae_halts2] with ω hω
    exact (hphase_bridge ω hω).1
  · have hae_qc : ∀ᵐ ω ∂(colorCoinsMeasure n hL),
        ((theorem2Alg n hL threshold).strat ω).queryCount O ≤
          (c₀ : ENNReal) +
            ((theorem2KnownDegAlg hL (fun v => G.degree v) threshold).strat ω).queryCount O := by
      filter_upwards [hae_halts2] with ω hω
      obtain ⟨_, _, hqc⟩ := hphase_bridge ω hω
      rw [hqc, hphase_eq ω]
    have htot_le : (theorem2Alg n hL threshold).expectedQueries O ≤
        (c₀ : ENNReal) + ENNReal.ofReal ((n : ℝ) * (Real.sqrt ((n : ℝ) / ε) + 1)) := by
      calc (theorem2Alg n hL threshold).expectedQueries O
          ≤ ∫⁻ ω, ((c₀ : ENNReal) +
              ((theorem2KnownDegAlg hL (fun v => G.degree v) threshold).strat ω).queryCount O)
              ∂(colorCoinsMeasure n hL) :=
            (theorem2Alg n hL threshold).expectedQueries_le_of_ae O hae_qc
        _ = (∫⁻ _ω, (c₀ : ENNReal) ∂(colorCoinsMeasure n hL)) +
              ∫⁻ ω, ((theorem2KnownDegAlg hL (fun v => G.degree v) threshold).strat ω).queryCount O
                ∂(colorCoinsMeasure n hL) :=
            lintegral_add_left measurable_const _
        _ = (c₀ : ENNReal) +
              (theorem2KnownDegAlg hL (fun v => G.degree v) threshold).expectedQueries O := by
            rw [lintegral_const, measure_univ, mul_one, ← hμ,
              RandomizedQueryAlg.expectedQueries_eq]
        _ ≤ (c₀ : ENNReal) + ENNReal.ofReal ((n : ℝ) * (Real.sqrt ((n : ℝ) / ε) + 1)) :=
            add_le_add_right hkd.2 _
    refine htot_le.trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (Nat.cast_nonneg _) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlog_le_sqrt : (Nat.log 2 n + 1 : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have hpow : ∀ k : ℕ, (k + 1) ^ 2 ≤ 4 * 2 ^ k := by
        intro k
        induction k with
        | zero => decide
        | succ k ih =>
          have h2k : 2 * k + 3 ≤ 4 * 2 ^ k := by
            cases k with
            | zero => decide
            | succ k' =>
              have hlin : k' + 2 ≤ 2 ^ (k' + 1) := by
                clear ih
                induction k' with
                | zero => decide
                | succ m ihm => simp [pow_succ]; omega
              nlinarith
          calc (k + 1 + 1) ^ 2 = (k + 1) ^ 2 + (2 * k + 3) := by ring
            _ ≤ 4 * 2 ^ k + 4 * 2 ^ k := Nat.add_le_add ih h2k
            _ = 4 * 2 ^ (k + 1) := by rw [pow_succ]; ring
      have hsq : ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * Real.sqrt (n : ℝ)) ^ 2 := by
        have h2pow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
        have hnat : (Nat.log 2 n + 1) ^ 2 ≤ 4 * n :=
          (hpow (Nat.log 2 n)).trans (Nat.mul_le_mul_left 4 h2pow)
        have hreal : ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (n : ℝ) := by exact_mod_cast hnat
        calc ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (n : ℝ) := hreal
          _ = (2 * Real.sqrt (n : ℝ)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
      have hle := le_of_sq_le_sq hsq (by positivity)
      exact_mod_cast hle
    have hsqrt_mono : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) / ε) := by
      refine Real.sqrt_le_sqrt ?_
      rw [le_div_iff₀ hε]
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
    have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) / ε) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
      exact h1.trans hsqrt_mono
    have hc₀R : (c₀ : ℝ) ≤ (n : ℝ) * (Nat.log 2 n + 1 : ℝ) := by exact_mod_cast hc₀_le
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]

/-! ### Part B: High-Probability Monte Carlo Conversion (`main.tex:507`, Table 1) -/

/-- `r`-repetition truncated strategy: runs `S 0, ..., S (r - 1)` for up to `B` queries each,
returning the first halting output or `fallback` after at most `r * B` queries. -/
def repeatTruncatedStrategy {n : ℕ} {α : Type*} (B : ℕ) (fallback : α) :
    ∀ (r : ℕ), (Fin r → QueryStrategy n α) → QueryStrategy n α
  | 0, _ => fun _ => .inl fallback
  | r + 1, S => fun hist =>
    if hist.length < B then
      S 0 hist
    else
      match S 0 (hist.take B) with
      | .inl a => .inl a
      | .inr _ => repeatTruncatedStrategy B fallback r (fun i => S i.succ) (hist.drop B)

/-- Pure functional characterization of `runSteps (repeatTruncatedStrategy B fallback r S) O fuel`
in terms of the individual runs `runSteps (S i) O m`. -/
private def combineRuns {α : Type*} (B : ℕ) (fallback : α) :
    ∀ (r : ℕ), (Fin r → ℕ → Option (α × ℕ)) → ℕ → Option (α × ℕ)
  | 0, _, _ => some (fallback, 0)
  | r + 1, f, fuel =>
    if fuel < B then f 0 fuel
    else match f 0 B with
      | some res => some res
      | none => (combineRuns B fallback r (fun i => f i.succ) (fuel - B)).map
          fun res => (res.1, B + res.2)

private theorem runStepsFrom_repeat_lt {n r : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (O : GraphOracle G) (B : ℕ) (fallback : α) (S : Fin (r + 1) → QueryStrategy n α) :
    ∀ (m : ℕ) (hist : QueryHistory n), hist.length + m < B →
      runStepsFrom (repeatTruncatedStrategy B fallback (r + 1) S) O m hist =
        runStepsFrom (S 0) O m hist
  | 0, hist, hlt => by
    have hlen : hist.length < B := by omega
    have hS : repeatTruncatedStrategy B fallback (r + 1) S hist = S 0 hist := by
      simp [repeatTruncatedStrategy, hlen]
    cases h0 : S 0 hist with
    | inl a =>
      rw [runStepsFrom_of_inl _ O 0 hist (hS.trans h0), runStepsFrom_of_inl _ O 0 hist h0]
    | inr q =>
      rw [runStepsFrom_zero_of_inr _ O hist (hS.trans h0), runStepsFrom_zero_of_inr _ O hist h0]
  | m + 1, hist, hlt => by
    have hlen : hist.length < B := by omega
    have hS : repeatTruncatedStrategy B fallback (r + 1) S hist = S 0 hist := by
      simp [repeatTruncatedStrategy, hlen]
    cases h0 : S 0 hist with
    | inl a =>
      rw [runStepsFrom_of_inl _ O (m + 1) hist (hS.trans h0),
        runStepsFrom_of_inl _ O (m + 1) hist h0]
    | inr q =>
      rw [runStepsFrom_succ_of_inr _ O m hist (hS.trans h0),
        runStepsFrom_succ_of_inr _ O m hist h0]
      exact runStepsFrom_repeat_lt O B fallback S m (hist ++ [⟨q, O.answer q⟩]) (by simp; omega)

private theorem runStepsFrom_repeat_first {n r : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (O : GraphOracle G) (B : ℕ) (fallback : α) (S : Fin (r + 1) → QueryStrategy n α) :
    ∀ (m : ℕ) (hist : QueryHistory n) (rem : ℕ), hist.length + m = B →
      match runStepsFrom (S 0) O m hist with
      | some res => runStepsFrom (repeatTruncatedStrategy B fallback (r + 1) S) O (m + rem) hist =
          some res
      | none =>
        ∃ hist' : QueryHistory n, hist'.length = B ∧ (∃ q, S 0 hist' = .inr q) ∧
          runStepsFrom (repeatTruncatedStrategy B fallback (r + 1) S) O (m + rem) hist =
            runStepsFrom (repeatTruncatedStrategy B fallback (r + 1) S) O rem hist'
  | 0, hist, rem, heq => by
    have hlen : hist.length = B := by omega
    cases h0 : S 0 hist with
    | inl a =>
      rw [runStepsFrom_of_inl _ O 0 hist h0]
      have hS : repeatTruncatedStrategy B fallback (r + 1) S hist = .inl a := by
        unfold repeatTruncatedStrategy
        have hnot : ¬ hist.length < B := by omega
        simp only [hnot, ↓reduceIte, List.take_of_length_le hlen.le, h0]
      simpa using runStepsFrom_of_inl _ O rem hist hS
    | inr q =>
      rw [runStepsFrom_zero_of_inr _ O hist h0]
      exact ⟨hist, hlen, ⟨q, h0⟩, by simp⟩
  | m + 1, hist, rem, heq => by
    have hlen : hist.length < B := by omega
    have hS : repeatTruncatedStrategy B fallback (r + 1) S hist = S 0 hist := by
      simp [repeatTruncatedStrategy, hlen]
    cases h0 : S 0 hist with
    | inl a =>
      rw [runStepsFrom_of_inl _ O (m + 1) hist h0]
      exact runStepsFrom_of_inl _ O (m + 1 + rem) hist (hS.trans h0)
    | inr q =>
      rw [runStepsFrom_succ_of_inr _ O m hist h0]
      have hadd : m + 1 + rem = (m + rem) + 1 := by omega
      rw [hadd, runStepsFrom_succ_of_inr _ O (m + rem) hist (hS.trans h0)]
      exact runStepsFrom_repeat_first O B fallback S m (hist ++ [⟨q, O.answer q⟩]) rem
        (by simp; omega)

private theorem runSteps_repeatTruncatedStrategy {n : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (O : GraphOracle G) (B : ℕ) (fallback : α) :
    ∀ (r : ℕ) (S : Fin r → QueryStrategy n α) (fuel : ℕ),
      runSteps (repeatTruncatedStrategy B fallback r S) O fuel =
        combineRuns B fallback r (fun i m => runSteps (S i) O m) fuel
  | 0, S, fuel => by
    rw [runSteps_eq_runStepsFrom,
      runStepsFrom_of_inl (repeatTruncatedStrategy B fallback 0 S) O fuel [] rfl]
    rfl
  | r + 1, S, fuel => by
    unfold combineRuns
    by_cases hlt : fuel < B
    · simp only [hlt, ↓reduceIte, runSteps_eq_runStepsFrom]
      exact runStepsFrom_repeat_lt O B fallback S fuel [] (by simpa using hlt)
    · simp only [hlt, ↓reduceIte]
      have hge : B ≤ fuel := Nat.le_of_not_lt hlt
      have hfirst := runStepsFrom_repeat_first O B fallback S B [] (fuel - B) (by simp)
      rw [show B + (fuel - B) = fuel by omega, ← runSteps_eq_runStepsFrom,
        ← runSteps_eq_runStepsFrom] at hfirst
      cases h0 : runSteps (S 0) O B with
      | some res => simpa [h0] using hfirst
      | none =>
        rw [h0] at hfirst
        obtain ⟨hist', hlen', ⟨q, hq⟩, hrun'⟩ := hfirst
        rw [hrun']
        have hshift : ∀ tail : QueryHistory n,
            repeatTruncatedStrategy B fallback (r + 1) S (hist' ++ tail) =
              repeatTruncatedStrategy B fallback r (fun i => S i.succ) tail := by
          intro tail
          have hnot : ¬ (hist' ++ tail).length < B := by simp [hlen']
          have htake : (hist' ++ tail).take B = hist' := by
            rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
          have hdrop : (hist' ++ tail).drop B = tail := by
            rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
              List.nil_append]
          conv_lhs => unfold repeatTruncatedStrategy
          simp only [hnot, ↓reduceIte, htake, hq, hdrop]
        have hsh := runStepsFrom_shift O (repeatTruncatedStrategy B fallback (r + 1) S)
          (repeatTruncatedStrategy B fallback r (fun i => S i.succ)) hist' hshift (fuel - B) []
        rw [List.append_nil, hlen', ← runSteps_eq_runStepsFrom,
          runSteps_repeatTruncatedStrategy O B fallback r (fun i => S i.succ) (fuel - B)] at hsh
        exact hsh

/-- `r`-repetition Monte Carlo amplification of a `RandomizedQueryAlg` truncated at budget `B`
(`main.tex:507`, Table 1). -/
noncomputable def repeatTruncatedAlg {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {α : Type*}
    (A : RandomizedQueryAlg Ω n α) (B r : ℕ) (fallback : α) :
    RandomizedQueryAlg (Fin r → Ω) n α where
  μ := Measure.pi fun _ : Fin r => A.μ
  isProb := by have := A.isProb; infer_instance
  strat := fun ω => repeatTruncatedStrategy B fallback r fun i => A.strat (ω i)
  measurable_runSteps := by
    intro G O fuel E
    have hmeas_comb : ∀ (k : ℕ) (m : ℕ) (F : Set (Option (α × ℕ))),
        MeasurableSet ((fun ω : Fin k → Ω =>
          combineRuns B fallback k (fun i t => runSteps (A.strat (ω i)) O t) m) ⁻¹' F) := by
      intro k
      induction k with
      | zero =>
        intro m F
        by_cases h : some (fallback, 0) ∈ F <;> simp [combineRuns, h]
      | succ k ih =>
        intro m F
        unfold combineRuns
        by_cases hlt : m < B
        · simp only [hlt, ↓reduceIte]
          have hcomp : (fun ω : Fin (k + 1) → Ω => runSteps (A.strat (ω 0)) O m) =
              (fun x => runSteps (A.strat x) O m) ∘ (fun ω => ω 0) := rfl
          rw [hcomp, Set.preimage_comp]
          exact measurable_pi_apply 0 (A.measurable_runSteps O m F)
        · simp only [hlt, ↓reduceIte]
          let G0 : Set (Fin (k + 1) → Ω) :=
            (fun ω => ω 0) ⁻¹' ((fun x => runSteps (A.strat x) O B) ⁻¹' {r | r.isSome})
          have hG0 : MeasurableSet G0 :=
            measurable_pi_apply 0 (A.measurable_runSteps O B _)
          let S_hit : Set (Fin (k + 1) → Ω) :=
            G0 ∩ ((fun ω => ω 0) ⁻¹' ((fun x => runSteps (A.strat x) O B) ⁻¹' F))
          let S_miss : Set (Fin (k + 1) → Ω) :=
            G0ᶜ ∩ ((fun ω : Fin (k + 1) → Ω => fun i : Fin k => ω i.succ) ⁻¹'
              ((fun ω' : Fin k → Ω =>
                combineRuns B fallback k (fun i t => runSteps (A.strat (ω' i)) O t) (m - B)) ⁻¹'
                  ((Option.map fun res : α × ℕ => (res.1, B + res.2)) ⁻¹' F)))
          have heq : (fun ω : Fin (k + 1) → Ω =>
              match runSteps (A.strat (ω 0)) O B with
              | some res => some res
              | none => (combineRuns B fallback k (fun i t => runSteps (A.strat (ω i.succ)) O t)
                  (m - B)).map fun res => (res.1, B + res.2)) ⁻¹' F = S_hit ∪ S_miss := by
            ext ω
            simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
              G0, S_hit, S_miss, Set.mem_ofPred_eq]
            cases h0 : runSteps (A.strat (ω 0)) O B with
            | none => simp
            | some res => simp
          rw [heq]
          refine MeasurableSet.union
            (hG0.inter (measurable_pi_apply 0 (A.measurable_runSteps O B F)))
            (hG0.compl.inter ?_)
          have htail : Measurable (fun ω : Fin (k + 1) → Ω => fun i : Fin k => ω i.succ) :=
            Measurable.of_eval fun i => measurable_pi_apply i.succ
          exact htail (ih (m - B) _)
    have hfun : (fun ω : Fin r → Ω =>
        runSteps (repeatTruncatedStrategy B fallback r fun i => A.strat (ω i)) O fuel) =
        fun ω => combineRuns B fallback r (fun i t => runSteps (A.strat (ω i)) O t) fuel := by
      funext ω
      exact runSteps_repeatTruncatedStrategy O B fallback r _ fuel
    rw [hfun]
    exact hmeas_comb r fuel E

/-- `repeatTruncatedAlg A B r fallback` is `(r * B)`-query-bounded. -/
theorem repeatTruncatedAlg_isQueryBounded {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {α : Type*}
    (A : RandomizedQueryAlg Ω n α) (B r : ℕ) (fallback : α) :
    (repeatTruncatedAlg A B r fallback).IsQueryBounded (r * B) := by
  intro G O ω
  change (runSteps (repeatTruncatedStrategy B fallback r fun i => A.strat (ω i)) O (r * B)).isSome
  rw [runSteps_repeatTruncatedStrategy]
  have hcomb : ∀ (k : ℕ) (f : Fin k → ℕ → Option (α × ℕ)),
      (combineRuns B fallback k f (k * B)).isSome := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro f
      unfold combineRuns
      have hnot : ¬ (k + 1) * B < B := by nlinarith
      simp only [hnot, ↓reduceIte]
      cases f 0 B with
      | some res => rfl
      | none =>
        have hsub : (k + 1) * B - B = k * B := by
          rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]
        rw [hsub]
        simpa [Option.isSome_map] using ih (fun i => f i.succ)
  exact hcomb r _

/-- Failure probability of `repeatTruncatedAlg A B r fallback` for any Las Vegas coloring algorithm
`A`: at most `(A.expectedQueries O / B) ^ r`. -/
theorem repeatTruncatedAlg_failureProb_le {Ω : Type*} [MeasurableSpace Ω] {n L : ℕ}
    (A : RandomizedQueryAlg Ω n (Fin n → Fin L)) (B r : ℕ) (hB : 0 < B)
    (fallback : Fin n → Fin L) {G : SimpleGraph (Fin n)} (O : GraphOracle G)
    (hLV : A.IsLasVegasColoring G O) :
    (repeatTruncatedAlg A B r fallback).failureProb (r * B) O ≤
      (A.expectedQueries O / (B : ENNReal)) ^ r := by
  have hcomb_valid : ∀ (k : ℕ) (S : Fin k → QueryStrategy n (Fin n → Fin L)),
      (∀ i (hH : (S i).Halts O), IsValidColoring G ((S i).output O hH)) →
      (∃ i : Fin k, (runSteps (S i) O B).isSome) →
      ∃ c q, combineRuns B fallback k (fun i m => runSteps (S i) O m) (k * B) = some (c, q) ∧
        IsValidColoring G c := by
    intro k
    induction k with
    | zero => intro _ _ ⟨i, _⟩; exact Fin.elim0 i
    | succ k ih =>
      intro S hval hex
      unfold combineRuns
      have hnot : ¬ (k + 1) * B < B := by nlinarith
      simp only [hnot, ↓reduceIte]
      cases h0 : runSteps (S 0) O B with
      | some res =>
        rcases res with ⟨c, q⟩
        obtain ⟨hH, hout, _⟩ := (S 0).halts_output_queryCount_of_runSteps O h0
        exact ⟨c, q, rfl, hout ▸ hval 0 hH⟩
      | none =>
        have hex' : ∃ i : Fin k, (runSteps (S i.succ) O B).isSome := by
          obtain ⟨i, hi⟩ := hex
          refine Fin.cases ?_ (fun j hj => ⟨j, hj⟩) i hi
          simp [h0]
        have hsub : (k + 1) * B - B = k * B := by
          rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]
        rw [hsub]
        obtain ⟨c, q, hres, hvc⟩ := ih (fun i => S i.succ) (fun i => hval i.succ) hex'
        exact ⟨c, B + q, by simp [hres], hvc⟩
  let failSingle : Set Ω := {x | ¬ (runSteps (A.strat x) O B).isSome}
  have hsub : {ω : Fin r → Ω | ¬ ∃ (c : Fin n → Fin L) (q : ℕ),
      runSteps ((repeatTruncatedAlg A B r fallback).strat ω) O (r * B) = some (c, q) ∧
      IsValidColoring G c} ⊆ Set.univ.pi (fun _ : Fin r => failSingle) := by
    intro ω hfail i _ hisSome
    apply hfail
    change ∃ c q, runSteps (repeatTruncatedStrategy B fallback r fun j => A.strat (ω j)) O (r * B) =
      some (c, q) ∧ IsValidColoring G c
    rw [runSteps_repeatTruncatedStrategy]
    exact hcomb_valid r (fun j => A.strat (ω j)) (fun j hH => hLV.2 (ω j) hH) ⟨i, hisSome⟩
  have hsingle_le : A.μ failSingle ≤ A.expectedQueries O / (B : ENNReal) := by
    have hsub1 : failSingle ⊆ {x | (B : ENNReal) ≤ (A.strat x).queryCount O} := by
      intro x hx
      by_contra hlt
      have hle : (A.strat x).queryCount O ≤ (B : ENNReal) := le_of_lt (lt_of_not_ge hlt)
      obtain ⟨_, _, _, hrun, _⟩ := (A.strat x).runSteps_eq_some_of_queryCount_le O hle
      exact hx (by simp [hrun])
    have hBne0 : (B : ENNReal) ≠ 0 := by exact_mod_cast hB.ne'
    have hBtop : (B : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top B
    rw [RandomizedQueryAlg.expectedQueries_eq]
    exact (measure_mono hsub1).trans
      (meas_ge_le_lintegral_div (A.measurable_queryCount O).aemeasurable hBne0 hBtop)
  have hmeas_fail : MeasurableSet {ω : Fin r → Ω | ¬ ∃ (c : Fin n → Fin L) (q : ℕ),
      runSteps ((repeatTruncatedAlg A B r fallback).strat ω) O (r * B) = some (c, q) ∧
      IsValidColoring G c} :=
    (repeatTruncatedAlg A B r fallback).measurable_runSteps O (r * B)
      {res | ¬ ∃ (c : Fin n → Fin L) (q : ℕ), res = some (c, q) ∧ IsValidColoring G c}
  have hpi : (repeatTruncatedAlg A B r fallback).failureProb (r * B) O =
      (Measure.pi fun _ : Fin r => A.μ) {ω : Fin r → Ω | ¬ ∃ (c : Fin n → Fin L) (q : ℕ),
        runSteps ((repeatTruncatedAlg A B r fallback).strat ω) O (r * B) = some (c, q) ∧
        IsValidColoring G c} := by
    rw [RandomizedQueryAlg.failureProb_eq_lintegral, lintegral_indicator_one hmeas_fail]
    rfl
  rw [hpi]
  have := A.isProb
  calc (Measure.pi fun _ : Fin r => A.μ) _
      ≤ (Measure.pi fun _ : Fin r => A.μ) (Set.univ.pi fun _ : Fin r => failSingle) :=
        measure_mono hsub
    _ = ∏ _i : Fin r, A.μ failSingle := Measure.pi_pi _ _
    _ = (A.μ failSingle) ^ r := by simp
    _ ≤ (A.expectedQueries O / (B : ENNReal)) ^ r := pow_le_pow_left' hsingle_le r

/-- **Monte Carlo conversion of Theorem 2 (`main.tex:507`, Table 1)**:
for `n ≥ 1`, `0 < ε ≤ 1`, and any `k : ℕ`, repeating the truncated Theorem 2 algorithm
`r = k * (Nat.log 2 n + 1)` times with per-run budget `B = ⌈8 * n * √(n / ε)⌉` yields a
`(r * B)`-query-bounded algorithm (`O(k ε^{-1/2} n √n log n)` worst-case queries) that outputs a
valid `L`-coloring with failure probability at most `1 / n^k`. -/
theorem theorem2_monteCarlo {n L : ℕ} (hn : 1 ≤ n) (hL : 0 < L) (k : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (O : GraphOracle G)
    (hΔ : G.maxDegree < L) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hL_eps : ε * (G.maxDegree : ℝ) ≤ ((L - G.maxDegree : ℕ) : ℝ)) :
    let threshold := Nat.ceil (Real.sqrt ((n : ℝ) / ε))
    let B := Nat.ceil (8 * (n : ℝ) * Real.sqrt ((n : ℝ) / ε))
    let r := k * (Nat.log 2 n + 1)
    let M := repeatTruncatedAlg (theorem2Alg n hL threshold) B r (fun _ => ⟨0, hL⟩)
    M.IsQueryBounded (r * B) ∧
    M.failureProb (r * B) O ≤ ((n ^ k : ℕ) : ENNReal)⁻¹ := by
  dsimp only
  set threshold := Nat.ceil (Real.sqrt ((n : ℝ) / ε))
  set B := Nat.ceil (8 * (n : ℝ) * Real.sqrt ((n : ℝ) / ε))
  set r := k * (Nat.log 2 n + 1)
  have hthm2 := theorem2 hn hL G O hΔ ε hε hε1 hL_eps
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsq_pos : 0 < Real.sqrt ((n : ℝ) / ε) := Real.sqrt_pos.mpr (div_pos hn_pos hε)
  have hB_pos : 0 < B := Nat.ceil_pos.mpr (by positivity)
  refine ⟨repeatTruncatedAlg_isQueryBounded _ B r _, ?_⟩
  have hfail := repeatTruncatedAlg_failureProb_le (theorem2Alg n hL threshold) B r hB_pos
    (fun _ => ⟨0, hL⟩) O hthm2.1
  have hhalf :
      (theorem2Alg n hL threshold).expectedQueries O / (B : ENNReal) ≤ (2 : ENNReal)⁻¹ := by
    have hE_le : (theorem2Alg n hL threshold).expectedQueries O ≤
        ENNReal.ofReal (4 * (n : ℝ) * Real.sqrt ((n : ℝ) / ε)) := hthm2.2
    have h2E_le_B :
        ENNReal.ofReal (4 * (n : ℝ) * Real.sqrt ((n : ℝ) / ε)) * 2 ≤ (B : ENNReal) := by
      rw [← ENNReal.ofReal_natCast, show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hceil : 8 * (n : ℝ) * Real.sqrt ((n : ℝ) / ε) ≤ (B : ℝ) := Nat.le_ceil _
      linarith
    have hBne0 : (B : ENNReal) ≠ 0 := by exact_mod_cast hB_pos.ne'
    have hBtop : (B : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top B
    rw [ENNReal.div_le_iff_le_mul (Or.inl hBne0) (Or.inl hBtop)]
    calc (theorem2Alg n hL threshold).expectedQueries O
        ≤ ENNReal.ofReal (4 * (n : ℝ) * Real.sqrt ((n : ℝ) / ε)) := hE_le
      _ = ENNReal.ofReal (4 * (n : ℝ) * Real.sqrt ((n : ℝ) / ε)) * 2 * (2 : ENNReal)⁻¹ := by
          conv_rhs => rw [mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
      _ ≤ (B : ENNReal) * (2 : ENNReal)⁻¹ := mul_le_mul_of_nonneg_right h2E_le_B zero_le
      _ = (2 : ENNReal)⁻¹ * (B : ENNReal) := mul_comm _ _
  have hpow2 : n ^ k ≤ 2 ^ r := by
    have h1 : n ≤ 2 ^ (Nat.log 2 n + 1) := le_of_lt (Nat.lt_pow_succ_log_self (by decide) n)
    calc n ^ k ≤ (2 ^ (Nat.log 2 n + 1)) ^ k := Nat.pow_le_pow_left h1 k
      _ = 2 ^ ((Nat.log 2 n + 1) * k) := (pow_mul 2 _ k).symm
      _ = 2 ^ r := by rw [Nat.mul_comm]
  calc (repeatTruncatedAlg (theorem2Alg n hL threshold) B r
        (fun _ => ⟨0, hL⟩)).failureProb (r * B) O
      ≤ ((theorem2Alg n hL threshold).expectedQueries O / (B : ENNReal)) ^ r := hfail
    _ ≤ ((2 : ENNReal)⁻¹) ^ r := pow_le_pow_left' hhalf r
    _ = ((2 ^ r : ℕ) : ENNReal)⁻¹ := by
        rw [← ENNReal.inv_pow]; norm_cast
    _ ≤ ((n ^ k : ℕ) : ENNReal)⁻¹ := by
        refine ENNReal.inv_le_inv.mpr ?_
        exact_mod_cast hpow2

end Papers.arxiv_2102_07089
