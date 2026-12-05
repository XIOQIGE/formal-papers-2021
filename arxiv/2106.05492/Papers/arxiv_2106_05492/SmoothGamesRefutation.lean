module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Zhao, Alexander R. Trott, Caiming
   Xiong, Stephan Zheng, "Learning to Play General-Sum Games Against Multiple Boundedly Rational
   Agents", arXiv:2106.05492, https://arxiv.org/abs/2106.05492. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.Congestion.Affine
public import CslibFrontier.GameTheory.Congestion.Weighted
public import CslibFrontier.GameTheory.Congestion.WeightedAffine
public import CslibFrontier.GameTheory.Strategic.Smooth
public import Papers.arxiv_2106_05492.BlackwellApproachability
public import Papers.arxiv_2106_05492.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Smooth Games, Robust Price of Anarchy, and Refutations (Section 4.2 & Appendix A.2)

This module formalizes **Definition A.1** (`def:poa`, `main.tex:1413-1421`) by reusing
`Cslib.GameTheory.CostGame.IsSmooth` and `Cslib.GameTheory.WeightedCongestionGame` from
`CslibFrontier`, and establishes public, unconditional, standard-Lean-axioms refutations of the
irreparably false claims in Section 4.2 and Appendix A.2 of `arXiv:2106.05492`:

* **Lemma 2 (`lemma:halfspace`, `main.tex:984-988`, proof at `main.tex:1412-1501`)**:
  1. The literal statement (`y ≤ ρ * max_{CCE} ν̄` for an upper bound `ρ ≥ 1` on the robust price
     of anarchy of `G` and `G̃`) is unconditionally false on a non-degenerate `2`-player linear
     congestion game (`twoEdgeCongestionGame`) with nonnegative linear objective `ν(a) = 1_{a_0}`:
     no distribution `σ ∈ P(A)` satisfies `β · v(σ) ≤ ε` (`lemma_halfspace_literal_false`).
  2. Even after correcting `y ≤ ρ * max` to `y ≤ (1 / ρ) * max` and restricting to `ν ≥ 0`, the
     proof's constructed auxiliary cost-minimization game `halfspaceAuxGame` (`main.tex:1450-1454`)
     fails to be `(λ, μ)`-smooth for *any* `λ > 0` and *any* `μ ∈ ℝ`
     (`lemma_halfspace_auxiliary_game_not_smooth`), and admits a strict pure Nash equilibrium
     (hence a CCE and fixed point of no-regret dynamics) violating `β · v(σ) ≤ ε` for every
     `y > 0` and `ε < y / 21` (`lemma_halfspace_auxiliary_oracle_false`).
* **Theorem 1 (`thm:mainthm`, `main.tex:992-999`, proof at `main.tex:1503-1508`)**:
  Strictly depends on refuted Lemma 2 (positive claim omitted as a downstream consequence), and is
  additionally false as stated without a nonnegativity hypothesis on `ν` (including the paper's
  motivating choice `ν = -u_0` at `main.tex:943, 1066`, proved by `thm_mainthm_literal_false`).
* **Corollary 1 (`corollary:strongp`, `main.tex:1005-1012`)**:
  Strictly depends on refuted Theorem 1 (positive claim omitted as a downstream consequence), and is
  unconditionally false as stated "for any linear function `ν`" on `twoEdgeCongestionGame` with
  `ν = -socialCost` (`corollary_strongp_literal_false`).
* **Corollary 2 (`corollary:inp`, `main.tex:1015-1018`)**:
  Strictly depends on refuted Theorem 1 (positive claim omitted as a downstream consequence);
  moreover, for negative objectives the
  hypothesis `(1 / ρ) max_{CCE} ν̄ > min_{CCE} ν̄` can hold while `DecisionProblemGamma` is false
  (`corollary_inp_negative_objective_counterexample`), whereas for nonnegative max and `ρ ≥ 1` the
  hypothesis already forces the decision question `Γ` to be identically true
  (`corollary_inp_nonneg_promise_always_yes`).

## Main definitions

* `Papers.«arxiv-2106.05492».IsSmoothCostGame`: alias of `Cslib.GameTheory.CostGame.IsSmooth`
  (Definition A.1, `def:poa`).
* `Papers.«arxiv-2106.05492».twoEdgeCongestionGame`,
  `Papers.«arxiv-2106.05492».twoEdgeUtilityGame`: non-degenerate `2`-player, `2`-action weighted
  congestion game with linear latencies `ℓ_e(x) = x` and unit weights `w_i = 1`.
* `Papers.«arxiv-2106.05492».indicatorObj`, `Papers.«arxiv-2106.05492».tildeGame`: nonnegative
  linear objective `ν(a) = 1_{a_0 = true}` and shifted cost-minimization game `G̃`.
* `Papers.«arxiv-2106.05492».halfspaceAuxGame`: the auxiliary cost-minimization game of Lemma 2's
  proof (`main.tex:1450-1454`).

## Main results

* `Papers.«arxiv-2106.05492».standing_hypotheses_nonvacuous`: non-vacuity witness jointly
  inhabiting all standing hypotheses on `twoEdgeCongestionGame` and `indicatorObj`.
* `Papers.«arxiv-2106.05492».lemma_halfspace_literal_false`: disproof of Lemma 2's literal
  statement.
* `Papers.«arxiv-2106.05492».lemma_halfspace_auxiliary_game_not_smooth`,
  `Papers.«arxiv-2106.05492».lemma_halfspace_auxiliary_oracle_false`: disproof of Lemma 2's
  smoothness reduction and no-regret halfspace oracle construction.
* `Papers.«arxiv-2106.05492».thm_mainthm_literal_false`: disproof of Theorem 1's literal statement
  for negative objectives.
* `Papers.«arxiv-2106.05492».corollary_strongp_literal_false`: disproof of Corollary 1's literal
  statement on `twoEdgeCongestionGame` with `ν = -socialCost`.
* `Papers.«arxiv-2106.05492».corollary_inp_negative_objective_counterexample`,
  `Papers.«arxiv-2106.05492».corollary_inp_nonneg_promise_always_yes`: analysis of Corollary 2's
  promise condition.
-/

public section

namespace Papers.arxiv_2106_05492

open Cslib.GameTheory Finset Function

/-! ### Definition A.1 (`def:poa`) and upstream smooth / weighted congestion game recalls -/

/-- **Definition A.1 (`def:poa`, `main.tex:1413-1420`)**: a cost-minimization game is
`(λ, μ)`-smooth (`Cslib.GameTheory.CostGame.IsSmooth`). -/
public abbrev IsSmoothCostGame {ι : Type*} {A : ι → Type*} [DecidableEq ι] [Fintype ι]
    (G : CostGame ι A) (lam μ : ℝ) : Prop :=
  G.IsSmooth lam μ

/-- Robust price-of-anarchy ratio `λ / (1 - μ)` (`main.tex:1421`, Roughgarden 2015). -/
@[expose] noncomputable def robustPoARatio (lam μ : ℝ) : ℝ :=
  lam / (1 - μ)

/-- **Roughgarden's robust PoA for CCE** (recall of `CostGame.IsSmooth.expected_socialCost_le`):
in a `(λ, μ)`-smooth game with `μ < 1`, every CCE has expected social cost at most
`robustPoARatio lam μ` times the social cost of any profile `s'`. -/
theorem smooth_cce_expected_socialCost_le {ι : Type*} {A : ι → Type*} [DecidableEq ι] [Fintype ι]
    {G : CostGame ι A} {lam μ : ℝ} (hG : IsSmoothCostGame G lam μ) (hμ : μ < 1)
    {σ : Convexity.StdSimplex ℝ (∀ i, A i)} (hσ : G.IsCoarseCorrelatedEquilibrium σ)
    (s' : ∀ i, A i) :
    expectedPayoff σ G.socialCost ≤ robustPoARatio lam μ * G.socialCost s' := by
  rw [expectedPayoff_eq_sum]
  exact hG.expected_socialCost_le hμ hσ s'

/-- Recall of `WeightedCongestionGame.isSmooth_of_hasAffineLatencies`: weighted atomic congestion
games with nonnegative weights and nonnegative affine latencies are
`((5 + √5) / 4, (√5 - 1) / 4)`-smooth. -/
theorem weightedAffineCongestion_isSmooth {ι : Type*} {A : ι → Type*} {E : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq E] [Finite E]
    (W : WeightedCongestionGame ι A E) (haff : W.HasAffineLatencies) (hw : ∀ i, 0 ≤ W.weight i) :
    IsSmoothCostGame W.toCostGame ((5 + Real.sqrt 5) / 4) ((Real.sqrt 5 - 1) / 4) :=
  W.isSmooth_of_hasAffineLatencies haff hw

/-- Recall of `WeightedCongestionGame.expected_socialCost_le`: the robust price of anarchy of
weighted affine congestion games is at most `(3 + √5) / 2 ≈ 2.618`. -/
theorem weightedAffineCongestion_cce_poa {ι : Type*} {A : ι → Type*} {E : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq E] [Finite E]
    (W : WeightedCongestionGame ι A E) (haff : W.HasAffineLatencies) (hw : ∀ i, 0 ≤ W.weight i)
    {σ : Convexity.StdSimplex ℝ (∀ i, A i)} (hσ : W.toCostGame.IsCoarseCorrelatedEquilibrium σ)
    (s' : ∀ i, A i) :
    expectedPayoff σ W.toCostGame.socialCost ≤
      (3 + Real.sqrt 5) / 2 * W.toCostGame.socialCost s' := by
  rw [expectedPayoff_eq_sum]
  exact W.expected_socialCost_le haff hw hσ s'

/-- Numerical comparison explaining Corollary 1's constant `0.38`:
`0.38 < 1 / ((3 + √5) / 2) = (3 - √5) / 2 ≈ 0.381966`. -/
theorem point38_lt_inv_golden_poa : (38 / 100 : ℝ) < 1 / ((3 + Real.sqrt 5) / 2) := by
  have hs5 : Real.sqrt 5 < 224 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpos : 0 < (3 + Real.sqrt 5) / 2 := by positivity
  rw [lt_div_iff₀ hpos]
  nlinarith

/-! ### Non-degenerate 2-player linear congestion game and objective `ν` -/

/-- A non-degenerate `2`-player, `2`-action weighted atomic congestion game on `2` edges with
unit player weights `w_i = 1` and strictly linear latencies `ℓ_e(x) = x`: each player chooses
edge `false` or edge `true`, paying load `1` when alone and load `2` when sharing an edge. -/
@[expose] def twoEdgeCongestionGame : WeightedCongestionGame (Fin 2) (fun _ ↦ Bool) Bool where
  resources _ b := {b}
  weight _ := 1
  latency _ x := x

/-- The corresponding `2`-player general-sum utility game `u_i = -cost_i`. -/
@[expose] def twoEdgeUtilityGame : GeneralSumGame (Fin 2) (fun _ ↦ Bool) where
  utility i s := -twoEdgeCongestionGame.toCostGame.cost i s

/-- Embedding `twoEdgeUtilityGame` into `CostGame` recovers `twoEdgeCongestionGame.toCostGame`. -/
theorem twoEdgeUtilityGame_toCostGame :
    twoEdgeUtilityGame.toCostGame = twoEdgeCongestionGame.toCostGame :=
  twoEdgeUtilityGame.toCostGame_eq_of_cost_eq fun _ _ ↦ by simp [twoEdgeUtilityGame]

/-- `twoEdgeCongestionGame` has nonnegative affine (strictly linear) latencies `ℓ_e(x) = 1 * x + 0`.
-/
theorem twoEdgeCongestionGame_hasAffineLatencies : twoEdgeCongestionGame.HasAffineLatencies :=
  ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ zero_le_one, fun _ ↦ le_rfl, fun _ x ↦ by
    simp [twoEdgeCongestionGame]⟩

/-- Explicit cost evaluation for `twoEdgeCongestionGame`: player `i` pays `2` iff both players
choose the same edge, and `1` otherwise. -/
theorem twoEdgeCongestionGame_cost_eq (i : Fin 2) (s : Fin 2 → Bool) :
    twoEdgeCongestionGame.toCostGame.cost i s = if s 0 = s 1 then 2 else 1 := by
  fin_cases i
  · simp only [WeightedCongestionGame.toCostGame_cost, WeightedCongestionGame.unitCost,
      WeightedCongestionGame.load, twoEdgeCongestionGame, one_mul, Finset.sum_singleton,
      Fin.sum_univ_two, Finset.sum_filter, Finset.mem_singleton]
    cases h0 : s 0 <;> cases h1 : s 1 <;> simp [h0] <;> norm_num
  · simp only [WeightedCongestionGame.toCostGame_cost, WeightedCongestionGame.unitCost,
      WeightedCongestionGame.load, twoEdgeCongestionGame, one_mul, Finset.sum_singleton,
      Fin.sum_univ_two, Finset.sum_filter, Finset.mem_singleton]
    cases h0 : s 0 <;> cases h1 : s 1 <;> simp [h1] <;> norm_num

/-- Explicit social cost of `twoEdgeCongestionGame`: `4` when players collide, `2` when separated.
-/
theorem twoEdgeCongestionGame_socialCost_eq (s : Fin 2 → Bool) :
    twoEdgeCongestionGame.toCostGame.socialCost s = if s 0 = s 1 then 4 else 2 := by
  simp only [CostGame.socialCost, Fin.sum_univ_two, twoEdgeCongestionGame_cost_eq]
  split_ifs <;> norm_num

/-- `twoEdgeCongestionGame` is `(5/3, 1/3)`-smooth (robust PoA `≤ 5/2`). -/
theorem twoEdgeCongestionGame_isSmooth_five_thirds :
    IsSmoothCostGame twoEdgeCongestionGame.toCostGame (5 / 3) (1 / 3) := by
  have h1 : (twoEdgeCongestionGame.toUniformCongestionGame 1).toCostGame =
      twoEdgeCongestionGame.toCostGame :=
    twoEdgeCongestionGame.toCostGame_toUniformCongestionGame 1 fun _ ↦ rfl
  rw [← h1]
  refine (twoEdgeCongestionGame.toUniformCongestionGame 1).isSmooth_of_hasAffineLatencies ?_
  exact ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ zero_le_one, fun _ ↦ le_rfl, fun _ k ↦ by
    simp [WeightedCongestionGame.toUniformCongestionGame, twoEdgeCongestionGame]⟩

/-- `twoEdgeCongestionGame` is `((5 + √5) / 4, (√5 - 1) / 4)`-smooth as a weighted affine
congestion game (robust PoA `≤ (3 + √5) / 2`). -/
theorem twoEdgeCongestionGame_isSmooth_golden :
    IsSmoothCostGame twoEdgeCongestionGame.toCostGame
      ((5 + Real.sqrt 5) / 4) ((Real.sqrt 5 - 1) / 4) :=
  twoEdgeCongestionGame.isSmooth_of_hasAffineLatencies
    twoEdgeCongestionGame_hasAffineLatencies fun _ ↦ zero_le_one

/-- Both separated profiles `![false, true]` and `![true, false]` are pure Nash equilibria (and
hence CCEs) of `twoEdgeUtilityGame`. -/
theorem twoEdgeUtilityGame_separated_isPureNash :
    twoEdgeUtilityGame.toCostGame.IsPureNash ![false, true] ∧
    twoEdgeUtilityGame.toCostGame.IsPureNash ![true, false] := by
  rw [twoEdgeUtilityGame_toCostGame]
  constructor
  · intro i a
    rw [twoEdgeCongestionGame_cost_eq, twoEdgeCongestionGame_cost_eq]
    fin_cases i <;> cases a <;> simp [update]
  · intro i a
    rw [twoEdgeCongestionGame_cost_eq, twoEdgeCongestionGame_cost_eq]
    fin_cases i <;> cases a <;> simp [update]

/-- Both separated point masses are coarse correlated equilibria of `twoEdgeUtilityGame`. -/
theorem twoEdgeUtilityGame_separated_isCCE :
    IsCCE twoEdgeUtilityGame (Convexity.StdSimplex.single ![false, true]) ∧
    IsCCE twoEdgeUtilityGame (Convexity.StdSimplex.single ![true, false]) :=
  ⟨twoEdgeUtilityGame_separated_isPureNash.1.isCoarseCorrelatedEquilibrium,
   twoEdgeUtilityGame_separated_isPureNash.2.isCoarseCorrelatedEquilibrium⟩

/-- Nonnegative linear objective `ν(a) = 1_{a_0 = true} ∈ {0, 1}`. -/
@[expose] def indicatorObj (s : Fin 2 → Bool) : ℝ :=
  if s 0 then 1 else 0

/-- The shifted cost-minimization game `G̃` (`main.tex:981`) where every player shares cost
`shift - ν(s)` (representing utility `ν(s)` shifted to nonnegative costs when `ν ≤ shift`). -/
@[expose] def tildeGame {ι : Type*} {A : ι → Type*} (ν : (∀ i, A i) → ℝ) (shift : ℝ) :
    CostGame ι A where
  cost _ s := shift - ν s

/-- `tildeGame indicatorObj 1` is `(1/2, 1/2)`-smooth, giving exact robust PoA
`robustPoARatio (1/2) (1/2) = 1`. -/
theorem tildeGame_indicatorObj_isSmooth :
    IsSmoothCostGame (tildeGame indicatorObj 1) (1 / 2) (1 / 2) ∧
    robustPoARatio (1 / 2) (1 / 2) = 1 := by
  refine ⟨fun s s' ↦ ?_, by norm_num [robustPoARatio]⟩
  simp only [CostGame.socialCost, tildeGame, Fin.sum_univ_two, indicatorObj, update_self,
    update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
  cases s 0 <;> cases s' 0 <;> norm_num

/-- Bounds and CCE attainment for `indicatorObj` on `twoEdgeUtilityGame`:
`0 ≤ ν̄(σ) ≤ 1` for all `σ`, with CCEs attaining both `0` and `1`. -/
theorem indicatorObj_cce_range :
    (∀ σ : Convexity.StdSimplex ℝ (Fin 2 → Bool),
      0 ≤ expectedPayoff σ indicatorObj ∧ expectedPayoff σ indicatorObj ≤ 1) ∧
    expectedPayoff (Convexity.StdSimplex.single ![false, true]) indicatorObj = 0 ∧
    expectedPayoff (Convexity.StdSimplex.single ![true, false]) indicatorObj = 1 := by
  refine ⟨fun σ ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · calc (0 : ℝ) = expectedPayoff σ (fun _ ↦ 0) := (expectedPayoff_const σ 0).symm
      _ ≤ expectedPayoff σ indicatorObj := expectedPayoff_mono σ fun s ↦ by
          dsimp only [indicatorObj]; cases s 0 <;> norm_num
  · calc expectedPayoff σ indicatorObj ≤ expectedPayoff σ (fun _ ↦ 1) :=
          expectedPayoff_mono σ fun s ↦ by
            dsimp only [indicatorObj]; cases s 0 <;> norm_num
      _ = 1 := expectedPayoff_const σ 1
  · simp [indicatorObj]
  · simp [indicatorObj]

/-! ### Standing-hypothesis non-vacuity witness -/

/-- **Standing-hypothesis non-vacuity witness**: `twoEdgeCongestionGame` / `twoEdgeUtilityGame`
together with `indicatorObj` simultaneously satisfy all standing hypotheses of Section 3 and
Section 4.2 (finite non-degenerate `2`-player, `2`-action weighted linear congestion game,
`(5/3, 1/3)`- and golden-smoothness of `G`, `(1/2, 1/2)`-smoothness of `G̃` with PoA `1`,
nonnegative bounded `ν ∈ [0, 1]`, distinct CCE objective values `0` and `1`, and exact halfspace
satisfiability at `y = 1`). -/
theorem standing_hypotheses_nonvacuous :
    twoEdgeCongestionGame.HasAffineLatencies ∧
    IsSmoothCostGame twoEdgeCongestionGame.toCostGame (5 / 3) (1 / 3) ∧
    IsSmoothCostGame (tildeGame indicatorObj 1) (1 / 2) (1 / 2) ∧
    IsCCE twoEdgeUtilityGame (Convexity.StdSimplex.single ![false, true]) ∧
    IsCCE twoEdgeUtilityGame (Convexity.StdSimplex.single ![true, false]) ∧
    expectedPayoff (Convexity.StdSimplex.single ![false, true]) indicatorObj = 0 ∧
    expectedPayoff (Convexity.StdSimplex.single ![true, false]) indicatorObj = 1 ∧
    ∀ β : BlackwellCoord (Fin 2) (fun _ ↦ Bool) → ℝ, (∀ l, 0 ≤ β l) →
      ∑ l, β l * blackwellVec twoEdgeUtilityGame indicatorObj 1
        (Convexity.StdSimplex.single ![true, false]) l ≤ 0 :=
  ⟨twoEdgeCongestionGame_hasAffineLatencies,
   twoEdgeCongestionGame_isSmooth_five_thirds,
   tildeGame_indicatorObj_isSmooth.1,
   twoEdgeUtilityGame_separated_isCCE.1,
   twoEdgeUtilityGame_separated_isCCE.2,
   indicatorObj_cce_range.2.1,
   indicatorObj_cce_range.2.2,
   fun _ hβ ↦ halfspace_satisfiable_of_isCCE twoEdgeUtilityGame_separated_isCCE.2
     indicatorObj_cce_range.2.2.ge hβ⟩

/-! ### Auxiliary cost-minimization game of Lemma 2's proof (`main.tex:1450-1454`) -/

/-- The auxiliary `n`-player cost-minimization game constructed in the proof of Lemma 2
(`main.tex:1452`):
`c_i(a) = -(β_{m+1} / n) ν(a) - ‖β_i‖₁ u_i(a) + ∑_{a'_i} β(i, a'_i) u_i(a'_i, a_{-i})`,
written without dividing by `‖β_i‖₁` so it is well-defined even when `‖β_i‖₁ = 0`. -/
@[expose] noncomputable def halfspaceAuxGame {ι : Type*} {A : ι → Type*} [DecidableEq ι]
    [Fintype ι] [∀ i, Fintype (A i)] (G : GeneralSumGame ι A) (ν : (∀ i, A i) → ℝ)
    (β : BlackwellCoord ι A → ℝ) : CostGame ι A where
  cost i s :=
    -(β (Sum.inr ()) / (Fintype.card ι : ℝ)) * ν s -
      (∑ aᵢ : A i, β (Sum.inl ⟨i, aᵢ⟩)) * G.utility i s +
      ∑ aᵢ : A i, β (Sum.inl ⟨i, aᵢ⟩) * G.utility i (update s i aᵢ)

/-- The social cost of `halfspaceAuxGame` on a pure profile `s` equals `halfspaceSocialCost` at
the point mass `single s` (confirming `∑_i c_i = C` at `main.tex:1463`). -/
theorem halfspaceAuxGame_socialCost_eq {ι : Type*} {A : ι → Type*} [DecidableEq ι] [Fintype ι]
    [Nonempty ι] [∀ i, Fintype (A i)] (G : GeneralSumGame ι A) (ν : (∀ i, A i) → ℝ)
    (β : BlackwellCoord ι A → ℝ) (s : ∀ i, A i) :
    (halfspaceAuxGame G ν β).socialCost s =
      halfspaceSocialCost G ν β (Convexity.StdSimplex.single s) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [halfspaceSocialCost_single]
  simp only [CostGame.socialCost, halfspaceAuxGame]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have h1 : (Fintype.card ι : ℝ) * (-(β (Sum.inr ()) / (Fintype.card ι : ℝ)) * ν s) =
      -β (Sum.inr ()) * ν s := by
    field_simp [hn]
  rw [h1, Finset.sum_sub_distrib]
  ring

/-! ### Refutation 1: Lemma 2 (`lemma:halfspace`, `main.tex:984-988`) -/

/-- **Refutation of Lemma 2's literal statement (`lemma:halfspace`, `main.tex:984-988`)**:
On `twoEdgeUtilityGame` (`G` `(5/3, 1/3)`-smooth, robust PoA `≤ 5/2`) and `indicatorObj` (`G̃`
`(1/2, 1/2)`-smooth, robust PoA `= 1 ≤ 5/2`), let `ρ = 5/2` and `y = 5/2 = ρ * max_{CCE} ν̄`.
For the normalized nonnegative vector `β = (0, 0, 0, 0, 1) ∈ ℝ₊^{1 + 4}` and tolerance `ε = 1`,
*every* joint distribution `σ ∈ P(A)` violates `β · v(σ) ≤ ε` (in fact `β · v(σ) ≥ 3/2 > 1`). -/
theorem lemma_halfspace_literal_false :
    let ρ : ℝ := 5 / 2
    let y : ℝ := 5 / 2
    let ε : ℝ := 1
    let β : BlackwellCoord (Fin 2) (fun _ ↦ Bool) → ℝ := fun l ↦
      match l with
      | Sum.inl _ => 0
      | Sum.inr () => 1
    IsSmoothCostGame twoEdgeCongestionGame.toCostGame (5 / 3) (1 / 3) ∧
    robustPoARatio (5 / 3) (1 / 3) ≤ ρ ∧
    IsSmoothCostGame (tildeGame indicatorObj 1) (1 / 2) (1 / 2) ∧
    robustPoARatio (1 / 2) (1 / 2) ≤ ρ ∧
    (∀ l, 0 ≤ β l) ∧ (∑ l, β l = 1) ∧
    (∃ σStar, IsCCE twoEdgeUtilityGame σStar ∧ y ≤ ρ * expectedPayoff σStar indicatorObj) ∧
    0 < ε ∧
    ∀ σ : Convexity.StdSimplex ℝ (Fin 2 → Bool),
      ε < ∑ l, β l * blackwellVec twoEdgeUtilityGame indicatorObj y σ l := by
  intro ρ y ε β
  refine ⟨twoEdgeCongestionGame_isSmooth_five_thirds, by norm_num [robustPoARatio, ρ],
    tildeGame_indicatorObj_isSmooth.1, by norm_num [robustPoARatio, ρ], ?_, ?_, ?_,
    by norm_num [ε], ?_⟩
  · intro l
    rcases l with ⟨i, a⟩ | u
    · dsimp only [β]; norm_num
    · cases u; dsimp only [β]; norm_num
  · rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    simp [β]
  · refine ⟨Convexity.StdSimplex.single ![true, false], twoEdgeUtilityGame_separated_isCCE.2, ?_⟩
    rw [indicatorObj_cce_range.2.2]
    norm_num [ρ, y]
  · intro σ
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    have hsum : ∑ x : Fin 2, ∑ a : Bool,
        β (Sum.inl ⟨x, a⟩) *
          blackwellVec twoEdgeUtilityGame indicatorObj y σ (Sum.inl ⟨x, a⟩) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [β]
    rw [hsum, zero_add]
    have hunit : ∑ u : Unit,
        β (Sum.inr u) * blackwellVec twoEdgeUtilityGame indicatorObj y σ (Sum.inr u) =
        y - expectedPayoff σ indicatorObj := by
      simp [β, blackwellVec_inr]
    rw [hunit]
    dsimp only [y, ε]
    linarith [(indicatorObj_cce_range.1 σ).2]

/-- Normalized nonnegative weight vector `β_counter` on `BlackwellCoord (Fin 2) (fun _ ↦ Bool)`
putting weight `10 / 21` on `(0, false)`, `10 / 21` on `(1, true)`, and `1 / 21` on the objective
coordinate `Sum.inr ()` (total `ℓ₁` norm `1`). -/
@[expose] noncomputable def counterexampleBeta : BlackwellCoord (Fin 2) (fun _ ↦ Bool) → ℝ
  | Sum.inl ⟨0, false⟩ => 10 / 21
  | Sum.inl ⟨1, true⟩ => 10 / 21
  | Sum.inr () => 1 / 21
  | _ => 0

/-- Every entry of `counterexampleBeta` is nonnegative. -/
theorem counterexampleBeta_nonneg (l : BlackwellCoord (Fin 2) (fun _ ↦ Bool)) :
    0 ≤ counterexampleBeta l := by
  rcases l with ⟨i, b⟩ | u
  · fin_cases i <;> cases b <;> dsimp [counterexampleBeta] <;> norm_num
  · cases u; dsimp [counterexampleBeta]; norm_num

/-- The `ℓ₁` norm of `counterexampleBeta` equals `1`. -/
theorem counterexampleBeta_sum_eq_one :
    ∑ l : BlackwellCoord (Fin 2) (fun _ ↦ Bool), counterexampleBeta l = 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [Fin.sum_univ_two, Fintype.sum_bool, Fintype.sum_unique, counterexampleBeta]
  norm_num

private lemma auxGame_cost_eval (i : Fin 2) (s : Fin 2 → Bool) :
    (halfspaceAuxGame twoEdgeUtilityGame indicatorObj counterexampleBeta).cost i s =
      -(1 / 42 : ℝ) * (if s 0 then 1 else 0) +
        (10 / 21 : ℝ) * (if s 0 = s 1 then 2 else 1) -
        (10 / 21 : ℝ) *
          (if i = 0 then (if false = s 1 then 2 else 1) else (if s 0 = true then 2 else 1)) := by
  fin_cases i
  · change (halfspaceAuxGame twoEdgeUtilityGame indicatorObj counterexampleBeta).cost 0 s = _
    simp only [halfspaceAuxGame, Fintype.card_fin, Nat.cast_ofNat, Fintype.sum_bool,
      counterexampleBeta, twoEdgeUtilityGame, twoEdgeCongestionGame_cost_eq, indicatorObj]
    rw [update_self, update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    cases h0 : s 0 <;> cases h1 : s 1 <;> simp [h1] <;> norm_num
  · change (halfspaceAuxGame twoEdgeUtilityGame indicatorObj counterexampleBeta).cost 1 s = _
    simp only [halfspaceAuxGame, Fintype.card_fin, Nat.cast_ofNat, Fintype.sum_bool,
      counterexampleBeta, twoEdgeUtilityGame, twoEdgeCongestionGame_cost_eq, indicatorObj]
    rw [update_self, update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
    cases h0 : s 0 <;> cases h1 : s 1 <;> simp [h0] <;> norm_num

/-- **Refutation of Lemma 2's smoothness reduction (`main.tex:1481-1500`)**:
Even on the smooth linear congestion game `twoEdgeUtilityGame` (`ρ_G ≤ 5/2`) and nonnegative
objective `indicatorObj` (`ρ_{G̃} = 1`), the auxiliary game `halfspaceAuxGame` constructed in the
proof of Lemma 2 (`main.tex:1452`) at the normalized nonnegative weight vector `counterexampleBeta`
is **not** `(λ, μ)`-smooth for *any* `λ > 0` and *any* `μ ∈ ℝ`!
At `s = ![false, true]` and `s' = ![true, false]`, `∑_i c_i(s'_i, s_{-i}) = 39 / 42 > 0`, while
`socialCost s = 0` and `socialCost s' = -1 < 0`. -/
theorem lemma_halfspace_auxiliary_game_not_smooth :
    ∀ lam μ : ℝ, 0 < lam →
      ¬ IsSmoothCostGame (halfspaceAuxGame twoEdgeUtilityGame indicatorObj counterexampleBeta)
          lam μ := by
  intro lam μ hlam hsmooth
  have h := hsmooth ![false, true] ![true, false]
  have hlhs : ∑ i : Fin 2,
      (halfspaceAuxGame twoEdgeUtilityGame indicatorObj counterexampleBeta).cost i
        (update ![false, true] i (![true, false] i)) = 39 / 42 := by
    rw [Fin.sum_univ_two, auxGame_cost_eval, auxGame_cost_eval]
    norm_num [update]
  have hs : (halfspaceAuxGame twoEdgeUtilityGame indicatorObj counterexampleBeta).socialCost
      ![false, true] = 0 := by
    rw [CostGame.socialCost, Fin.sum_univ_two, auxGame_cost_eval, auxGame_cost_eval]
    norm_num
  have hs' : (halfspaceAuxGame twoEdgeUtilityGame indicatorObj counterexampleBeta).socialCost
      ![true, false] = -1 := by
    rw [CostGame.socialCost, Fin.sum_univ_two, auxGame_cost_eval, auxGame_cost_eval]
    norm_num
  rw [hlhs, hs, hs'] at h
  linarith

/-- **Refutation of Lemma 2's no-regret halfspace oracle (`main.tex:1450-1500`)**:
Even after correcting `y ≤ ρ * max` to `y ≤ (1 / ρ) * max` and restricting to `ν ≥ 0`, the profile
`![false, true]` is a **pure Nash equilibrium** (hence a **coarse correlated equilibrium**, and a
stationary fixed point of no-regret dynamics) of `halfspaceAuxGame` at `counterexampleBeta`, yet
for *every* `y > 0` (including `y = (1 / (5/2)) * max_{CCE} ν̄ = 2 / 5`) it yields
`β · v(![false, true]) = y / 21 > 0`. -/
theorem lemma_halfspace_auxiliary_oracle_false :
    let auxG := halfspaceAuxGame twoEdgeUtilityGame indicatorObj counterexampleBeta
    auxG.IsPureNash ![false, true] ∧
    auxG.IsCoarseCorrelatedEquilibrium (Convexity.StdSimplex.single ![false, true]) ∧
    ∀ y : ℝ,
      ∑ l, counterexampleBeta l *
        blackwellVec twoEdgeUtilityGame indicatorObj y
          (Convexity.StdSimplex.single ![false, true]) l = y / 21 := by
  intro auxG
  have hpne : auxG.IsPureNash ![false, true] := by
    intro i a
    fin_cases i <;> cases a <;>
      simp only [auxG, auxGame_cost_eval, update] <;> norm_num
  refine ⟨hpne, hpne.isCoarseCorrelatedEquilibrium, fun y ↦ ?_⟩
  rw [halfspace_dot_eq_cost_add, ← halfspaceAuxGame_socialCost_eq]
  have hs : auxG.socialCost ![false, true] = 0 := by
    rw [CostGame.socialCost, Fin.sum_univ_two, auxGame_cost_eval, auxGame_cost_eval]
    norm_num
  dsimp only [auxG] at hs
  rw [hs, zero_add]
  simp only [counterexampleBeta]
  ring

/-! ### Refutations 2–4: Theorem 1, Corollary 1, and Corollary 2 (`main.tex:992-1018`) -/

/-- **Refutation of Theorem 1's literal statement (`thm:mainthm`, `main.tex:992-999`)**:
Without a nonnegativity hypothesis on `ν` (recall `main.tex:943, 1066` explicitly set `ν = -u_0`),
on `twoEdgeUtilityGame` (`ρ = 5/2 > 1`) with `ν ≡ -1` (whose `tildeGame ν 0` has constant cost `1`
and robust PoA `1 ≤ 5/2`) and `ε = 1/4`, *no* distribution `σ ∈ P(A)` satisfies
`ν̄(σ) ≥ (1 / ρ) * max_{CCE} ν̄ - ε`. (In addition, Theorem 1's proof at `main.tex:1506` strictly
depends on refuted Lemma 2.) -/
theorem thm_mainthm_literal_false :
    let ν : (Fin 2 → Bool) → ℝ := fun _ ↦ -1
    let ρ : ℝ := 5 / 2
    let ε : ℝ := 1 / 4
    IsSmoothCostGame twoEdgeCongestionGame.toCostGame (5 / 3) (1 / 3) ∧
    robustPoARatio (5 / 3) (1 / 3) ≤ ρ ∧
    IsSmoothCostGame (tildeGame ν 0) 1 0 ∧
    robustPoARatio 1 0 ≤ ρ ∧
    (∃ σStar, IsCCE twoEdgeUtilityGame σStar ∧ expectedPayoff σStar ν = -1) ∧
    0 < ε ∧
    ∀ σ : Convexity.StdSimplex ℝ (Fin 2 → Bool),
      expectedPayoff σ ν < (1 / ρ) * (-1) - ε := by
  intro ν ρ ε
  refine ⟨twoEdgeCongestionGame_isSmooth_five_thirds, by norm_num [robustPoARatio, ρ],
    fun s s' ↦ by simp [CostGame.socialCost, tildeGame, ν],
    by norm_num [robustPoARatio, ρ],
    ⟨Convexity.StdSimplex.single ![false, true], twoEdgeUtilityGame_separated_isCCE.1, by simp [ν]⟩,
    by norm_num [ε], fun σ ↦ ?_⟩
  rw [show expectedPayoff σ ν = -1 from expectedPayoff_const σ (-1)]
  norm_num [ρ, ε]

/-- **Refutation of Corollary 1's literal statement (`corollary:strongp`,
`main.tex:1005-1012`)**:
On the weighted linear congestion game `twoEdgeCongestionGame` (positive weights `1`, linear
latencies `ℓ_e(x) = x`, `((5 + √5) / 4, (√5 - 1) / 4)`-smooth), taking the linear objective
`ν = -socialCost` (total utility of the congestion game): `max_{σ ∈ CCE} ν̄(σ) = -2` (attained at
the pure Nash equilibrium `![false, true]`), yet for `ε = 1/4` and *every* `σ ∈ P(A)`,
`ν̄(σ) ≤ -2 < -1.01 = 0.38 * (-2) - ε`. -/
theorem corollary_strongp_literal_false :
    let ν : (Fin 2 → Bool) → ℝ := fun s ↦ -twoEdgeCongestionGame.toCostGame.socialCost s
    let ε : ℝ := 1 / 4
    twoEdgeCongestionGame.HasAffineLatencies ∧
    (∀ i, 0 < twoEdgeCongestionGame.weight i) ∧
    (∃ σStar, IsCCE twoEdgeUtilityGame σStar ∧ expectedPayoff σStar ν = -2) ∧
    (∀ σ : Convexity.StdSimplex ℝ (Fin 2 → Bool), expectedPayoff σ ν ≤ -2) ∧
    0 < ε ∧
    ∀ σ : Convexity.StdSimplex ℝ (Fin 2 → Bool),
      expectedPayoff σ ν < (38 / 100 : ℝ) * (-2) - ε := by
  intro ν ε
  have hle2 : ∀ s : Fin 2 → Bool, ν s ≤ -2 := fun s ↦ by
    dsimp only [ν]
    rw [twoEdgeCongestionGame_socialCost_eq]
    split_ifs <;> norm_num
  have hmax : ∀ σ : Convexity.StdSimplex ℝ (Fin 2 → Bool), expectedPayoff σ ν ≤ -2 := fun σ ↦ by
    calc expectedPayoff σ ν ≤ expectedPayoff σ (fun _ ↦ -2) := expectedPayoff_mono σ hle2
      _ = -2 := expectedPayoff_const σ (-2)
  refine ⟨twoEdgeCongestionGame_hasAffineLatencies, fun _ ↦ by norm_num [twoEdgeCongestionGame],
    ⟨Convexity.StdSimplex.single ![false, true], twoEdgeUtilityGame_separated_isCCE.1, ?_⟩,
    hmax, by norm_num [ε], fun σ ↦ ?_⟩
  · simp [ν, twoEdgeCongestionGame_socialCost_eq]
  · linarith [hmax σ]

/-- **Negative-objective edge case in Corollary 2 (`corollary:inp`, `main.tex:1015-1018`)**:
For `ν ≡ -1` on `twoEdgeUtilityGame` with `ρ = 5/2 > 1`, the hypothesis
`(1 / ρ) * max_{CCE} ν̄ > min_{CCE} ν̄` holds (`-2/5 > -1`), yet `DecisionProblemGamma` is **false**
(every CCE achieves the identical objective value `-1`). -/
theorem corollary_inp_negative_objective_counterexample :
    let ν : (Fin 2 → Bool) → ℝ := fun _ ↦ -1
    let ρ : ℝ := 5 / 2
    IsSmoothCostGame twoEdgeCongestionGame.toCostGame (5 / 3) (1 / 3) ∧
    robustPoARatio (5 / 3) (1 / 3) ≤ ρ ∧
    (∀ σ, IsCCE twoEdgeUtilityGame σ → expectedPayoff σ ν = -1) ∧
    (-1 : ℝ) < (1 / ρ) * (-1) ∧
    ¬ DecisionProblemGamma twoEdgeUtilityGame ν := by
  intro ν ρ
  refine ⟨twoEdgeCongestionGame_isSmooth_five_thirds, by norm_num [robustPoARatio, ρ],
    fun σ _ ↦ expectedPayoff_const σ (-1), by norm_num [ρ], ?_⟩
  rintro ⟨σ, σ', _, _, hlt⟩
  rw [expectedPayoff_const σ (-1), expectedPayoff_const σ' (-1)] at hlt
  exact lt_irrefl _ hlt

/-- **Promise-class triviality of the literal decision phrasing of Corollary 2 (`main.tex:945-949`,
`1015-1018`)**: whenever `ρ ≥ 1` and a CCE `σMax` has nonnegative expected objective
`0 ≤ ν̄(σMax)` satisfying `(1 / ρ) * ν̄(σMax) > ν̄(σMin)` for some CCE `σMin`, we automatically have
`ν̄(σMax) > ν̄(σMin)`, so the decision problem `DecisionProblemGamma` (Equation (7)) is
identically true on that promise class (while the intended *search* problem of computing a
non-minimal CCE strictly depends on refuted Theorem 1). -/
theorem corollary_inp_nonneg_promise_always_yes {ι : Type*} {A : ι → Type*} [DecidableEq ι]
    {G : GeneralSumGame ι A} {ν : (∀ i, A i) → ℝ} {ρ : ℝ} (hρ : 1 ≤ ρ)
    {σMax σMin : Convexity.StdSimplex ℝ (∀ i, A i)} (hMax : IsCCE G σMax) (hMin : IsCCE G σMin)
    (hnn : 0 ≤ expectedPayoff σMax ν)
    (hgap : expectedPayoff σMin ν < (1 / ρ) * expectedPayoff σMax ν) :
    DecisionProblemGamma G ν := by
  have hinv : 1 / ρ ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hρ
  have hle : (1 / ρ) * expectedPayoff σMax ν ≤ expectedPayoff σMax ν := by
    calc (1 / ρ) * expectedPayoff σMax ν ≤ 1 * expectedPayoff σMax ν :=
          mul_le_mul_of_nonneg_right hinv hnn
      _ = expectedPayoff σMax ν := one_mul _
  exact ⟨σMax, σMin, hMax, hMin, hgap.trans_le hle⟩

end Papers.arxiv_2106_05492
