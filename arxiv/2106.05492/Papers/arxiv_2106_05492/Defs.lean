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

public import CslibFrontier.GameTheory.MixedStrategy
public import CslibFrontier.GameTheory.Strategic.Basic
public import CslibFrontier.GameTheory.Strategic.Mixed
public import CslibFrontier.GameTheory.Strategic.Nash
public import CslibFrontier.GameTheory.Strategic.NoRegret
public import CslibFrontier.GameTheory.Strategic.RegretMatching
public import CslibFrontier.GameTheory.Strategic.Smooth
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Learning Robust Policies Against Boundedly Rational Agents

This module formalizes the game-theoretic framework of Eric Zhao, Alexander R. Trott, Caiming
Xiong, and Stephan Zheng, *"Learning to Play General-Sum Games Against Multiple Boundedly Rational
Agents"* (`arXiv:2106.05492`, Sections 3, 4.1–4.3, 5.1, and Appendix A), built directly on the
canonical `Cslib.GameTheory` normal-form game carriers (`CostGame`, `IsMixedStrategy`,
`IsMixedNash`, `IsCoarseCorrelatedEquilibrium`, `IsApproxCoarseCorrelatedEquilibrium`, `IsSmooth`,
and `Convexity.StdSimplex`).

## Main definitions

* `Papers.«arxiv-2106.05492».GeneralSumGame`: an `N`-follower utility-maximization game, embedded
  into `Cslib.GameTheory.CostGame` via `cost i a = -utility i a`.
* `Papers.«arxiv-2106.05492».LeaderFollowerGame`: an `(N + 1)`-agent general-sum Stackelberg game
  (Section 3) with ego/leader agent `0` and follower subgames induced by a leader mixed strategy.
* `Papers.«arxiv-2106.05492».expectedPayoff`, `Papers.«arxiv-2106.05492».expectedUtility`,
  `Papers.«arxiv-2106.05492».deviationUtility`, `Papers.«arxiv-2106.05492».regret`: expected
  payoffs and unilateral-deviation regrets over joint distributions in `Convexity.StdSimplex`.
* `Papers.«arxiv-2106.05492».IsDominantStrategy`, `Papers.«arxiv-2106.05492».IsMNE`,
  `Papers.«arxiv-2106.05492».IsCCE`, `Papers.«arxiv-2106.05492».IsEpsCCE`: the candidate
  uncertainty sets from Section 4.1 (Equations (3)–(6)) and Section 4.3 (Equation (11)),
  reusing `Cslib.GameTheory.CostGame` equilibria.
* `Papers.«arxiv-2106.05492».blackwellVec`, `Papers.«arxiv-2106.05492».relaxedBlackwellVec`:
  the Blackwell approachability vector `v(x)` of Equation (8) (`eq:v`) and its `ε`-CCE relaxation
  from Algorithm 2.
* `Papers.«arxiv-2106.05492».IsSubjectiveRationalityCCE`,
  `Papers.«arxiv-2106.05492».IsProceduralRationalityCCE`,
  `Papers.«arxiv-2106.05492».IsNonMyopicCCE`,
  `Papers.«arxiv-2106.05492».IsBoundedlyRationalCCE`: behavioral uncertainty sets from
  Section 4.3.
* `Papers.«arxiv-2106.05492».StackelbergGame`, `Papers.«arxiv-2106.05492».followerBestResponse`,
  `Papers.«arxiv-2106.05492».samuelsonGame`: single-follower Stackelberg games and Samuelson's
  game from Appendix A.4.
* `Papers.«arxiv-2106.05492».DecisionProblemGamma`: the non-minimal CCE decision problem `Γ`
  from Section 4.1 (Equation (7)).

## Main results

* `Papers.«arxiv-2106.05492».isCCE_iff_forall_deviationUtility_le`,
  `Papers.«arxiv-2106.05492».isEpsCCE_iff_forall_deviationUtility_le`: utility-form
  characterizations of CCE and `ε`-CCE.
* `Papers.«arxiv-2106.05492».isDominantStrategy_implies_isMNE`,
  `Papers.«arxiv-2106.05492».isMNE_implies_isCCE`,
  `Papers.«arxiv-2106.05492».isCCE_implies_isEpsCCE`,
  `Papers.«arxiv-2106.05492».exists_isCCE`: inclusion hierarchy of candidate uncertainty sets and
  unconditional existence of CCE via Nash's theorem (`CostGame.exists_isMixedNash`).
-/

public section

namespace Papers.arxiv_2106_05492

open Cslib.GameTheory Finset Function

/-! ### General-sum games and expected utilities (Section 3) -/

/-- A general-sum `n`-agent game in utility-maximization form (Section 3 of `arXiv:2106.05492`),
with follower index type `ι`, action sets `A i`, and utility functions `utility i : (∀ i, A i) → ℝ`.
-/
@[ext]
structure GeneralSumGame (ι : Type*) (A : ι → Type*) where
  /-- Utility `u_i(a)` of agent `i` under joint action profile `a`. -/
  utility : ι → (∀ i, A i) → ℝ

namespace GeneralSumGame

variable {ι : Type*} {A : ι → Type*} (G : GeneralSumGame ι A)

/-- Canonical embedding of a utility-maximization game into `Cslib.GameTheory.CostGame` via
`cost i a = -utility i a`. -/
@[expose] def toCostGame : CostGame ι A where
  cost i a := -G.utility i a

@[simp]
theorem toCostGame_cost (i : ι) (a : ∀ i, A i) :
    G.toCostGame.cost i a = -G.utility i a := rfl

/-- Equality criterion between `G.toCostGame` and a `CostGame` with matching pointwise costs. -/
theorem toCostGame_eq_of_cost_eq {C : CostGame ι A} (h : ∀ i a, -G.utility i a = C.cost i a) :
    G.toCostGame = C := by
  cases C with
  | mk cost =>
    unfold toCostGame
    congr 1
    funext i a
    exact h i a

end GeneralSumGame

/-- Expected value `E_{a ∼ σ}[f a]` of a real-valued payoff function `f` under a finitely supported
joint distribution `σ ∈ Convexity.StdSimplex ℝ X`. -/
def expectedPayoff {X : Type*} (σ : Convexity.StdSimplex ℝ X) (f : X → ℝ) : ℝ :=
  σ.weights.sum fun a w ↦ w * f a

/-- Unfolding formula for `expectedPayoff` as a `Finsupp.sum`. -/
theorem expectedPayoff_eq_sum {X : Type*} (σ : Convexity.StdSimplex ℝ X) (f : X → ℝ) :
    expectedPayoff σ f = σ.weights.sum fun a w ↦ w * f a := by
  rw [expectedPayoff]

/-- Expected payoff at a point-mass distribution equals the payoff at that point. -/
@[simp]
theorem expectedPayoff_single {X : Type*} (a : X) (f : X → ℝ) :
    expectedPayoff (Convexity.StdSimplex.single a) f = f a := by
  simp [expectedPayoff]

/-- Expected value of a constant payoff equals that constant. -/
@[simp]
theorem expectedPayoff_const {X : Type*} (σ : Convexity.StdSimplex ℝ X) (c : ℝ) :
    expectedPayoff σ (fun _ ↦ c) = c := by
  rw [expectedPayoff, Finsupp.sum]
  rw [← Finset.sum_mul]
  have htot : ∑ x ∈ σ.weights.support, σ.weights x = 1 := σ.total
  rw [htot, one_mul]

/-- Negation pulls out of `expectedPayoff`. -/
theorem expectedPayoff_neg {X : Type*} (σ : Convexity.StdSimplex ℝ X) (f : X → ℝ) :
    expectedPayoff σ (fun a ↦ -f a) = -expectedPayoff σ f := by
  simp only [expectedPayoff, mul_neg, Finsupp.sum]
  rw [Finset.sum_neg_distrib]

/-- Additivity of `expectedPayoff`. -/
theorem expectedPayoff_add {X : Type*} (σ : Convexity.StdSimplex ℝ X) (f g : X → ℝ) :
    expectedPayoff σ (fun a ↦ f a + g a) = expectedPayoff σ f + expectedPayoff σ g := by
  simp only [expectedPayoff, mul_add, Finsupp.sum]
  rw [Finset.sum_add_distrib]

/-- Subtraction distributes through `expectedPayoff`. -/
theorem expectedPayoff_sub {X : Type*} (σ : Convexity.StdSimplex ℝ X) (f g : X → ℝ) :
    expectedPayoff σ (fun a ↦ f a - g a) = expectedPayoff σ f - expectedPayoff σ g := by
  simp only [expectedPayoff, mul_sub, Finsupp.sum]
  rw [Finset.sum_sub_distrib]

/-- Scalar multiplication pulls out of `expectedPayoff`. -/
theorem expectedPayoff_const_mul {X : Type*} (σ : Convexity.StdSimplex ℝ X) (c : ℝ) (f : X → ℝ) :
    expectedPayoff σ (fun a ↦ c * f a) = c * expectedPayoff σ f := by
  simp only [expectedPayoff, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ by ring

/-- Monotonicity of `expectedPayoff`. -/
theorem expectedPayoff_mono {X : Type*} (σ : Convexity.StdSimplex ℝ X) {f g : X → ℝ}
    (h : ∀ a, f a ≤ g a) : expectedPayoff σ f ≤ expectedPayoff σ g := by
  simp only [expectedPayoff, Finsupp.sum]
  exact Finset.sum_le_sum fun a _ ↦
    mul_le_mul_of_nonneg_left (h a) (Convexity.StdSimplex.weights_nonneg a)

/-- Pointwise absolute payoff bounds transfer to `expectedPayoff`. -/
theorem abs_expectedPayoff_le {X : Type*} (σ : Convexity.StdSimplex ℝ X) {f : X → ℝ} {B : ℝ}
    (hB : ∀ a, |f a| ≤ B) : |expectedPayoff σ f| ≤ B := by
  have h1 : expectedPayoff σ f ≤ B := by
    calc expectedPayoff σ f ≤ expectedPayoff σ (fun _ ↦ B) :=
          expectedPayoff_mono σ fun a ↦ le_trans (le_abs_self _) (hB a)
      _ = B := expectedPayoff_const σ B
  have h2 : -B ≤ expectedPayoff σ f := by
    calc -B = expectedPayoff σ (fun _ ↦ -B) := (expectedPayoff_const σ (-B)).symm
      _ ≤ expectedPayoff σ f :=
          expectedPayoff_mono σ fun a ↦ neg_le_of_abs_le (hB a)
  exact abs_le.mpr ⟨h2, h1⟩

/-- Linearity of `expectedPayoff` under `Cslib.GameTheory.timeAverage`. -/
theorem expectedPayoff_timeAverage {X : Type*} (σ : ℕ → Convexity.StdSimplex ℝ X) {T : ℕ}
    (hT : 0 < T) (f : X → ℝ) :
    expectedPayoff (timeAverage σ T hT) f =
      (∑ t ∈ range T, expectedPayoff (σ t) f) / T :=
  timeAverage_sum σ hT f

/-- Expectation of `f` under a product distribution `productDist`. -/
theorem expectedPayoff_productDist {ι : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] {p : ∀ i, A i → ℝ} (hnn : ∀ i a, 0 ≤ p i a)
    (hsum : ∀ i, ∑ a, p i a = 1) (f : (∀ i, A i) → ℝ) :
    expectedPayoff (productDist hnn hsum) f = ∑ s, productWeight p s * f s :=
  productDist_sum hnn hsum f

/-- Expected utility `ū_i(x)` of agent `i` under joint distribution `σ` (Section 3). -/
def expectedUtility {ι : Type*} {A : ι → Type*} (G : GeneralSumGame ι A)
    (σ : Convexity.StdSimplex ℝ (∀ i, A i)) (i : ι) : ℝ :=
  expectedPayoff σ (G.utility i)

/-- Expected utility `ū_i(a_i, x_{-i})` of agent `i` when unilaterally deviating to pure action
`a_i` while the remaining agents follow `σ` (Section 3). -/
def deviationUtility {ι : Type*} {A : ι → Type*} [DecidableEq ι] (G : GeneralSumGame ι A)
    (σ : Convexity.StdSimplex ℝ (∀ i, A i)) (i : ι) (aᵢ : A i) : ℝ :=
  expectedPayoff σ fun a ↦ G.utility i (update a i aᵢ)

/-- Unfolding of `expectedUtility` as `expectedPayoff`. -/
theorem expectedUtility_eq_expectedPayoff {ι : Type*} {A : ι → Type*} (G : GeneralSumGame ι A)
    (σ : Convexity.StdSimplex ℝ (∀ i, A i)) (i : ι) :
    expectedUtility G σ i = expectedPayoff σ (G.utility i) := by
  rw [expectedUtility]

/-- Unfolding of `deviationUtility` as `expectedPayoff`. -/
theorem deviationUtility_eq_expectedPayoff {ι : Type*} {A : ι → Type*} [DecidableEq ι]
    (G : GeneralSumGame ι A) (σ : Convexity.StdSimplex ℝ (∀ i, A i)) (i : ι) (aᵢ : A i) :
    deviationUtility G σ i aᵢ = expectedPayoff σ fun a ↦ G.utility i (update a i aᵢ) := by
  rw [deviationUtility]

/-- Expected utility equals negated expected cost in `G.toCostGame`. -/
theorem expectedUtility_eq_neg_cost {ι : Type*} {A : ι → Type*} (G : GeneralSumGame ι A)
    (σ : Convexity.StdSimplex ℝ (∀ i, A i)) (i : ι) :
    expectedUtility G σ i = -σ.weights.sum (fun a w ↦ w * G.toCostGame.cost i a) := by
  simp only [expectedUtility, GeneralSumGame.toCostGame_cost, ← expectedPayoff_eq_sum,
    expectedPayoff_neg, neg_neg]

/-- Deviation utility equals negated deviation cost in `G.toCostGame`. -/
theorem deviationUtility_eq_neg_cost {ι : Type*} {A : ι → Type*} [DecidableEq ι]
    (G : GeneralSumGame ι A) (σ : Convexity.StdSimplex ℝ (∀ i, A i)) (i : ι) (aᵢ : A i) :
    deviationUtility G σ i aᵢ =
      -σ.weights.sum (fun a w ↦ w * G.toCostGame.cost i (update a i aᵢ)) := by
  simp only [deviationUtility, GeneralSumGame.toCostGame_cost, ← expectedPayoff_eq_sum,
    expectedPayoff_neg, neg_neg]

/-- Time-average linearity of `expectedUtility`. -/
theorem expectedUtility_timeAverage {ι : Type*} {A : ι → Type*} (G : GeneralSumGame ι A)
    (σ : ℕ → Convexity.StdSimplex ℝ (∀ i, A i)) {T : ℕ} (hT : 0 < T) (i : ι) :
    expectedUtility G (timeAverage σ T hT) i =
      (∑ t ∈ range T, expectedUtility G (σ t) i) / T :=
  expectedPayoff_timeAverage σ hT (G.utility i)

/-- Time-average linearity of `deviationUtility`. -/
theorem deviationUtility_timeAverage {ι : Type*} {A : ι → Type*} [DecidableEq ι]
    (G : GeneralSumGame ι A) (σ : ℕ → Convexity.StdSimplex ℝ (∀ i, A i)) {T : ℕ} (hT : 0 < T)
    (i : ι) (aᵢ : A i) :
    deviationUtility G (timeAverage σ T hT) i aᵢ =
      (∑ t ∈ range T, deviationUtility G (σ t) i aᵢ) / T :=
  expectedPayoff_timeAverage σ hT fun a ↦ G.utility i (update a i aᵢ)

/-- Unilateral regret `ū_i(a_i, x_{-i}) - ū_i(x)` of agent `i` for deviating to pure action `a_i`
under joint distribution `σ`. -/
def actionRegret {ι : Type*} {A : ι → Type*} [DecidableEq ι] (G : GeneralSumGame ι A)
    (σ : Convexity.StdSimplex ℝ (∀ i, A i)) (i : ι) (aᵢ : A i) : ℝ :=
  deviationUtility G σ i aᵢ - expectedUtility G σ i

/-- Unfolding of `actionRegret` as `deviationUtility - expectedUtility`. -/
theorem actionRegret_eq_sub {ι : Type*} {A : ι → Type*} [DecidableEq ι] (G : GeneralSumGame ι A)
    (σ : Convexity.StdSimplex ℝ (∀ i, A i)) (i : ι) (aᵢ : A i) :
    actionRegret G σ i aᵢ = deviationUtility G σ i aᵢ - expectedUtility G σ i := by
  rw [actionRegret]

/-- `actionRegret` expressed as the expected payoff difference. -/
theorem actionRegret_eq_expectedPayoff {ι : Type*} {A : ι → Type*} [DecidableEq ι]
    (G : GeneralSumGame ι A) (σ : Convexity.StdSimplex ℝ (∀ i, A i)) (i : ι) (aᵢ : A i) :
    actionRegret G σ i aᵢ = expectedPayoff σ fun a ↦ G.utility i (update a i aᵢ) - G.utility i a :=
  (expectedPayoff_sub σ _ _).symm

/-- Maximum unilateral regret `Reg_i(x) = max_{a_i ∈ A_i} ū_i(a_i, x_{-i}) - ū_i(x)` of agent `i`
(Equation (14), `eq:lagdual`). -/
noncomputable def maxRegret {ι : Type*} {A : ι → Type*} [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : GeneralSumGame ι A)
    (σ : Convexity.StdSimplex ℝ (∀ i, A i)) (i : ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun aᵢ ↦ actionRegret G σ i aᵢ

/-- Every action regret is bounded above by `maxRegret`. -/
theorem actionRegret_le_maxRegret {ι : Type*} {A : ι → Type*} [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : GeneralSumGame ι A)
    (σ : Convexity.StdSimplex ℝ (∀ i, A i)) (i : ι) (aᵢ : A i) :
    actionRegret G σ i aᵢ ≤ maxRegret G σ i :=
  Finset.le_sup' (fun a ↦ actionRegret G σ i a) (Finset.mem_univ aᵢ)

/-- Characterization of an upper bound on `maxRegret`. -/
theorem maxRegret_le_iff {ι : Type*} {A : ι → Type*} [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {G : GeneralSumGame ι A}
    {σ : Convexity.StdSimplex ℝ (∀ i, A i)} {i : ι} {r : ℝ} :
    maxRegret G σ i ≤ r ↔ ∀ aᵢ : A i, actionRegret G σ i aᵢ ≤ r := by
  simp [maxRegret]

/-! ### Candidate uncertainty sets: dominant strategies, MNE, CCE, and ε-CCE (Section 4.1 & 4.3) -/

/-- A product mixed-strategy profile `p` is a **dominant strategy profile** (Equation (3),
`eq:stack_br`) if for every agent `i`, every opponent mixed profile `q` (with `q j` a mixed strategy
for all `j`), and every pure action `aᵢ`, agent `i`'s expected utility under `p i` against `q_{-i}`
is at least that under `aᵢ` against `q_{-i}`. -/
def IsDominantStrategy {ι : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] (G : GeneralSumGame ι A) (p : ∀ i, A i → ℝ) : Prop :=
  (∀ i, IsMixedStrategy (p i)) ∧
    ∀ i (q : ∀ j, A j → ℝ), (∀ j, IsMixedStrategy (q j)) →
      ∀ aᵢ : A i,
        G.toCostGame.expectedCost (update q i (p i)) i ≤ G.toCostGame.deviationCost q i aᵢ

/-- Mixed Nash equilibria (Equation (5), `eq:mne_def`), directly reusing
`Cslib.GameTheory.CostGame.IsMixedNash`. -/
@[expose] def IsMNE {ι : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] (G : GeneralSumGame ι A) (p : ∀ i, A i → ℝ) : Prop :=
  G.toCostGame.IsMixedNash p

/-- Coarse correlated equilibria (Equation (6), `eq:cce_def`), directly reusing
`Cslib.GameTheory.CostGame.IsCoarseCorrelatedEquilibrium`. -/
@[expose] def IsCCE {ι : Type*} {A : ι → Type*} [DecidableEq ι] (G : GeneralSumGame ι A)
    (σ : Convexity.StdSimplex ℝ (∀ i, A i)) : Prop :=
  G.toCostGame.IsCoarseCorrelatedEquilibrium σ

/-- `ε`-approximate coarse correlated equilibria (Equation (11), `eq:eps_cce_def`), directly reusing
`Cslib.GameTheory.CostGame.IsApproxCoarseCorrelatedEquilibrium`. -/
@[expose] def IsEpsCCE {ι : Type*} {A : ι → Type*} [DecidableEq ι] (G : GeneralSumGame ι A)
    (ε : ι → ℝ) (σ : Convexity.StdSimplex ℝ (∀ i, A i)) : Prop :=
  G.toCostGame.IsApproxCoarseCorrelatedEquilibrium ε σ

/-- Utility-form characterization of CCE (Equation (6)): `ū_i(x) ≥ ū_i(ã_i, x_{-i})` for all
`i` and `ã_i`. -/
theorem isCCE_iff_forall_deviationUtility_le {ι : Type*} {A : ι → Type*} [DecidableEq ι]
    {G : GeneralSumGame ι A} {σ : Convexity.StdSimplex ℝ (∀ i, A i)} :
    IsCCE G σ ↔ ∀ i (aᵢ : A i), deviationUtility G σ i aᵢ ≤ expectedUtility G σ i := by
  constructor
  · intro h i aᵢ
    have hi := h i aᵢ
    rw [expectedUtility_eq_neg_cost, deviationUtility_eq_neg_cost]
    linarith
  · intro h i aᵢ
    have hi := h i aᵢ
    rw [expectedUtility_eq_neg_cost, deviationUtility_eq_neg_cost] at hi
    linarith

/-- Utility-form characterization of `ε`-CCE (Equation (11)): `ū_i(x) + ε_i ≥ ū_i(ã_i, x_{-i})`
for all `i` and `ã_i`. -/
theorem isEpsCCE_iff_forall_deviationUtility_le {ι : Type*} {A : ι → Type*} [DecidableEq ι]
    {G : GeneralSumGame ι A} {ε : ι → ℝ} {σ : Convexity.StdSimplex ℝ (∀ i, A i)} :
    IsEpsCCE G ε σ ↔
      ∀ i (aᵢ : A i), deviationUtility G σ i aᵢ ≤ expectedUtility G σ i + ε i := by
  constructor
  · intro h i aᵢ
    have hi := h i aᵢ
    rw [expectedUtility_eq_neg_cost, deviationUtility_eq_neg_cost]
    linarith
  · intro h i aᵢ
    have hi := h i aᵢ
    rw [expectedUtility_eq_neg_cost, deviationUtility_eq_neg_cost] at hi
    linarith

/-- Regret-form characterization of `ε`-CCE: `maxRegret G σ i ≤ ε i` for all `i`. -/
theorem isEpsCCE_iff_forall_maxRegret_le {ι : Type*} {A : ι → Type*} [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {G : GeneralSumGame ι A} {ε : ι → ℝ}
    {σ : Convexity.StdSimplex ℝ (∀ i, A i)} :
    IsEpsCCE G ε σ ↔ ∀ i, maxRegret G σ i ≤ ε i := by
  rw [isEpsCCE_iff_forall_deviationUtility_le]
  refine forall_congr' fun i ↦ ?_
  rw [maxRegret_le_iff]
  refine forall_congr' fun aᵢ ↦ ?_
  simp only [actionRegret]
  constructor <;> intro h <;> linarith

/-- Every dominant strategy profile is a mixed Nash equilibrium. -/
theorem isDominantStrategy_implies_isMNE {ι : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] {G : GeneralSumGame ι A} {p : ∀ i, A i → ℝ}
    (hp : IsDominantStrategy G p) : IsMNE G p := by
  refine ⟨hp.1, fun i aᵢ ↦ ?_⟩
  have hdom := hp.2 i p hp.1 aᵢ
  simpa only [update_eq_self] using hdom

/-- The product distribution of every mixed Nash equilibrium is a coarse correlated equilibrium. -/
theorem isMNE_implies_isCCE {ι : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] {G : GeneralSumGame ι A} {p : ∀ i, A i → ℝ} (hp : IsMNE G p) :
    IsCCE G (productDist (fun i ↦ (hp.1 i).nonneg) (fun i ↦ (hp.1 i).sum_eq_one)) :=
  hp.isCoarseCorrelatedEquilibrium

/-- Every exact CCE is an `ε`-CCE for any nonnegative tolerance vector `ε`. -/
theorem isCCE_implies_isEpsCCE {ι : Type*} {A : ι → Type*} [DecidableEq ι]
    {G : GeneralSumGame ι A} {ε : ι → ℝ} (hε : ∀ i, 0 ≤ ε i)
    {σ : Convexity.StdSimplex ℝ (∀ i, A i)} (hσ : IsCCE G σ) :
    IsEpsCCE G ε σ :=
  fun i aᵢ ↦ le_trans (hσ i aᵢ) (le_add_of_nonneg_right (hε i))

/-- Monotonicity of `ε`-CCE with respect to the slack vector `ε`. -/
theorem isEpsCCE_mono {ι : Type*} {A : ι → Type*} [DecidableEq ι] {G : GeneralSumGame ι A}
    {ε₁ ε₂ : ι → ℝ} (hε : ∀ i, ε₁ i ≤ ε₂ i) {σ : Convexity.StdSimplex ℝ (∀ i, A i)}
    (hσ : IsEpsCCE G ε₁ σ) : IsEpsCCE G ε₂ σ :=
  fun i aᵢ ↦ by linarith [hσ i aᵢ, hε i]

/-- Every finite general-sum game with nonempty action sets admits a coarse correlated equilibrium
(via Nash's theorem `CostGame.exists_isMixedNash`). -/
theorem exists_isCCE {ι : Type*} {A : ι → Type*} [Finite ι] [DecidableEq ι]
    [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] (G : GeneralSumGame ι A) :
    ∃ σ : Convexity.StdSimplex ℝ (∀ i, A i), IsCCE G σ := by
  have := Fintype.ofFinite ι
  have := fun i ↦ Fintype.ofFinite (A i)
  obtain ⟨p, hp⟩ := G.toCostGame.exists_isMixedNash
  exact ⟨productDist (fun i ↦ (hp.1 i).nonneg) (fun i ↦ (hp.1 i).sum_eq_one),
    hp.isCoarseCorrelatedEquilibrium⟩

/-! ### Leader-follower (N + 1)-agent games and uncertainty sets (Section 3 & 4.1) -/

/-- An `(N + 1)`-agent general-sum Stackelberg game (Section 3 of `arXiv:2106.05492`), consisting
of an ego/leader agent `0` with action set `A₀` and follower agents `i : ι` with action sets `A i`.
-/
@[ext]
structure LeaderFollowerGame (A₀ : Type*) (ι : Type*) (A : ι → Type*) where
  /-- Ego agent (agent `0`) utility `u_0(a_0, a)`. -/
  leaderUtility : A₀ → (∀ i, A i) → ℝ
  /-- Follower `i` utility `u_i(a_0, a)`. -/
  followerUtility : ι → A₀ → (∀ i, A i) → ℝ

namespace LeaderFollowerGame

variable {A₀ : Type*} {ι : Type*} {A : ι → Type*} [Fintype A₀]
  (G : LeaderFollowerGame A₀ ι A)

/-- Induced `N`-agent follower subgame when the leader commits to mixed strategy `x₀ : A₀ → ℝ`. -/
def inducedSubgame (x₀ : A₀ → ℝ) : GeneralSumGame ι A where
  utility i a := ∑ a₀, x₀ a₀ * G.followerUtility i a₀ a

/-- Induced ego-agent expected utility function `a ↦ E_{a₀ ∼ x₀}[u_0(a₀, a)]`. -/
def inducedLeaderUtility (x₀ : A₀ → ℝ) (a : ∀ i, A i) : ℝ :=
  ∑ a₀, x₀ a₀ * G.leaderUtility a₀ a

/-- Expected ego-agent utility `ū_0(x₀, σ)` under leader mixed strategy `x₀` and follower joint
distribution `σ` (Section 3). -/
def leaderExpectedUtility (x₀ : A₀ → ℝ) (σ : Convexity.StdSimplex ℝ (∀ i, A i)) : ℝ :=
  expectedPayoff σ (G.inducedLeaderUtility x₀)

/-- `ε`-CCE uncertainty set `X_ε(x₀)` of follower behaviors in response to leader strategy `x₀`
(Equation (12), `eq:ecce_uncertainty`). -/
def epsCceUncertaintySet [DecidableEq ι] (ε : ι → ℝ) (x₀ : A₀ → ℝ) :
    Set (Convexity.StdSimplex ℝ (∀ i, A i)) :=
  {σ | IsEpsCCE (G.inducedSubgame x₀) ε σ}

end LeaderFollowerGame

/-! ### Blackwell approachability vector `v(x)` (Equation (8), `eq:v`) -/

/-- Coordinate index type `(Σ i, A i) ⊕ Unit` of the `(m + 1)`-dimensional Blackwell vector `v(x)`
from Equation (8) (`eq:v`), where `m = ∑ i, |A_i|`. -/
abbrev BlackwellCoord (ι : Type*) (A : ι → Type*) := (Σ i, A i) ⊕ Unit

/-- The Blackwell vector `v(x) ∈ ℝ^{m + 1}` of Equation (8) (`eq:v`, `main.tex:964-974`):
its first `m` entries are the unilateral action regrets `ū_i(a_i, x_{-i}) - ū_i(x)` and its final
entry is `y - ν̄(x)`. -/
def blackwellVec {ι : Type*} {A : ι → Type*} [DecidableEq ι] (G : GeneralSumGame ι A)
    (ν : (∀ i, A i) → ℝ) (y : ℝ) (σ : Convexity.StdSimplex ℝ (∀ i, A i)) :
    BlackwellCoord ι A → ℝ
  | Sum.inl ⟨i, aᵢ⟩ => actionRegret G σ i aᵢ
  | Sum.inr () => y - expectedPayoff σ ν

/-- Relaxed Blackwell vector `v_{ε₀}(x)` for Algorithm 2 (`alg:theoryinner`, `main.tex:1782-1793`),
shifting each agent `i`'s regret coordinates by `-ε₀ i`. -/
def relaxedBlackwellVec {ι : Type*} {A : ι → Type*} [DecidableEq ι] (G : GeneralSumGame ι A)
    (ν : (∀ i, A i) → ℝ) (ε₀ : ι → ℝ) (y : ℝ) (σ : Convexity.StdSimplex ℝ (∀ i, A i)) :
    BlackwellCoord ι A → ℝ
  | Sum.inl ⟨i, aᵢ⟩ => actionRegret G σ i aᵢ - ε₀ i
  | Sum.inr () => y - expectedPayoff σ ν

/-- Action-regret coordinate of `blackwellVec`. -/
@[simp]
theorem blackwellVec_inl {ι : Type*} {A : ι → Type*} [DecidableEq ι] (G : GeneralSumGame ι A)
    (ν : (∀ i, A i) → ℝ) (y : ℝ) (σ : Convexity.StdSimplex ℝ (∀ i, A i)) (i : ι) (aᵢ : A i) :
    blackwellVec G ν y σ (Sum.inl ⟨i, aᵢ⟩) = actionRegret G σ i aᵢ := by
  rw [blackwellVec]

/-- Objective coordinate of `blackwellVec`. -/
@[simp]
theorem blackwellVec_inr {ι : Type*} {A : ι → Type*} [DecidableEq ι] (G : GeneralSumGame ι A)
    (ν : (∀ i, A i) → ℝ) (y : ℝ) (σ : Convexity.StdSimplex ℝ (∀ i, A i)) :
    blackwellVec G ν y σ (Sum.inr ()) = y - expectedPayoff σ ν := by
  rw [blackwellVec]

/-- Action-regret coordinate of `relaxedBlackwellVec`. -/
@[simp]
theorem relaxedBlackwellVec_inl {ι : Type*} {A : ι → Type*} [DecidableEq ι]
    (G : GeneralSumGame ι A) (ν : (∀ i, A i) → ℝ) (ε₀ : ι → ℝ) (y : ℝ)
    (σ : Convexity.StdSimplex ℝ (∀ i, A i)) (i : ι) (aᵢ : A i) :
    relaxedBlackwellVec G ν ε₀ y σ (Sum.inl ⟨i, aᵢ⟩) = actionRegret G σ i aᵢ - ε₀ i := by
  rw [relaxedBlackwellVec]

/-- Objective coordinate of `relaxedBlackwellVec`. -/
@[simp]
theorem relaxedBlackwellVec_inr {ι : Type*} {A : ι → Type*} [DecidableEq ι]
    (G : GeneralSumGame ι A) (ν : (∀ i, A i) → ℝ) (ε₀ : ι → ℝ) (y : ℝ)
    (σ : Convexity.StdSimplex ℝ (∀ i, A i)) :
    relaxedBlackwellVec G ν ε₀ y σ (Sum.inr ()) = y - expectedPayoff σ ν := by
  rw [relaxedBlackwellVec]

/-- Coordinatewise `v(x) ≤ ε` is equivalent to `x` being an `ε`-CCE with `ν̄(x) ≥ y - ε`
(Lemma 1 proof, `main.tex:1343`). -/
theorem blackwellVec_le_iff {ι : Type*} {A : ι → Type*} [DecidableEq ι] {G : GeneralSumGame ι A}
    {ν : (∀ i, A i) → ℝ} {y ε : ℝ} {σ : Convexity.StdSimplex ℝ (∀ i, A i)} :
    (∀ l, blackwellVec G ν y σ l ≤ ε) ↔
      IsEpsCCE G (fun _ ↦ ε) σ ∧ y - ε ≤ expectedPayoff σ ν := by
  rw [isEpsCCE_iff_forall_deviationUtility_le]
  constructor
  · intro h
    refine ⟨fun i aᵢ ↦ ?_, ?_⟩
    · have hi := h (Sum.inl ⟨i, aᵢ⟩)
      rw [blackwellVec_inl, actionRegret] at hi
      linarith
    · have hy := h (Sum.inr ())
      rw [blackwellVec_inr] at hy
      linarith
  · rintro ⟨hcce, hy⟩ l
    rcases l with ⟨i, aᵢ⟩ | ⟨⟩
    · rw [blackwellVec_inl, actionRegret]
      linarith [hcce i aᵢ]
    · rw [blackwellVec_inr]
      linarith

/-- Coordinatewise `v_{ε₀}(x) ≤ ε` is equivalent to `x` being an `(ε₀ + ε)`-CCE with
`ν̄(x) ≥ y - ε` (Section 4.4 / Algorithm 2). -/
theorem relaxedBlackwellVec_le_iff {ι : Type*} {A : ι → Type*} [DecidableEq ι]
    {G : GeneralSumGame ι A} {ν : (∀ i, A i) → ℝ} {ε₀ : ι → ℝ} {y ε : ℝ}
    {σ : Convexity.StdSimplex ℝ (∀ i, A i)} :
    (∀ l, relaxedBlackwellVec G ν ε₀ y σ l ≤ ε) ↔
      IsEpsCCE G (fun i ↦ ε₀ i + ε) σ ∧ y - ε ≤ expectedPayoff σ ν := by
  rw [isEpsCCE_iff_forall_deviationUtility_le]
  constructor
  · intro h
    refine ⟨fun i aᵢ ↦ ?_, ?_⟩
    · have hi := h (Sum.inl ⟨i, aᵢ⟩)
      rw [relaxedBlackwellVec_inl, actionRegret] at hi
      linarith
    · have hy := h (Sum.inr ())
      rw [relaxedBlackwellVec_inr] at hy
      linarith
  · rintro ⟨hcce, hy⟩ l
    rcases l with ⟨i, aᵢ⟩ | ⟨⟩
    · rw [relaxedBlackwellVec_inl, actionRegret]
      linarith [hcce i aᵢ]
    · rw [relaxedBlackwellVec_inr]
      linarith

/-! ### Bounded rationality behavioral models (Section 4.3, `main.tex:1023-1055`) -/

/-- **Subjective rationality** (Section 4.3, item 1): joint distribution `σ` is a CCE under some
perturbed follower utility profile `ũ` satisfying `|u_i(a) - ũ_i(a)| ≤ γ_s` for all `i, a`. -/
@[expose] def IsSubjectiveRationalityCCE {ι : Type*} {A : ι → Type*} [DecidableEq ι]
    (G : GeneralSumGame ι A) (γs : ℝ) (σ : Convexity.StdSimplex ℝ (∀ i, A i)) : Prop :=
  ∃ G' : GeneralSumGame ι A,
    (∀ i a, |G.utility i a - G'.utility i a| ≤ γs) ∧ IsCCE G' σ

/-- **Procedural rationality** (Section 4.3, item 2): joint distribution `σ` is a `γ_p`-CCE, i.e.,
no agent can gain more than `γ_p` by unilaterally deviating. -/
@[expose] def IsProceduralRationalityCCE {ι : Type*} {A : ι → Type*} [DecidableEq ι]
    (G : GeneralSumGame ι A) (γp : ℝ) (σ : Convexity.StdSimplex ℝ (∀ i, A i)) : Prop :=
  IsEpsCCE G (fun _ ↦ γp) σ

/-- **Non-myopic / partial-commitment agents** (Section 4.3, item 3, and Appendix A.4,
`main.tex:1557-1559`): under discount factor `γ_m ∈ [0, 1)`, for every agent `i` and unilateral
deviation `aᵢ`, there exist bounded future payoff streams `futureStay` and `futureDev` (each
bounded pointwise by `B i`) such that agent `i` prefers staying at `σ` over deviating to `aᵢ` when
evaluating current utility plus `∑'_{t ≥ 1} γ_m^t * future(t)`. -/
@[expose] def IsNonMyopicCCE {ι : Type*} {A : ι → Type*} [DecidableEq ι]
    (G : GeneralSumGame ι A) (B : ι → ℝ) (γm : ℝ)
    (σ : Convexity.StdSimplex ℝ (∀ i, A i)) : Prop :=
  ∀ i (aᵢ : A i), ∃ futureStay futureDev : ℕ → ℝ,
    (∀ t, |futureStay t| ≤ B i) ∧
    (∀ t, |futureDev t| ≤ B i) ∧
    deviationUtility G σ i aᵢ + ∑' t : ℕ, γm ^ (t + 1) * futureDev t ≤
      expectedUtility G σ i + ∑' t : ℕ, γm ^ (t + 1) * futureStay t

/-- **Combined bounded rationality** (Section 4.3, Proposition 1): agents simultaneously violating
assumptions 1–3 with subjective utility perturbation `γ_s`, procedural suboptimality `γ_p`, and
non-myopic discount factor `γ_m` (whose future payoff streams under the perceived utility `ũ_i` are
bounded by `B i + γ_s`). -/
@[expose] def IsBoundedlyRationalCCE {ι : Type*} {A : ι → Type*} [DecidableEq ι]
    (G : GeneralSumGame ι A) (B : ι → ℝ) (γs γp γm : ℝ)
    (σ : Convexity.StdSimplex ℝ (∀ i, A i)) : Prop :=
  ∃ G' : GeneralSumGame ι A,
    (∀ i a, |G.utility i a - G'.utility i a| ≤ γs) ∧
    ∀ i (aᵢ : A i), ∃ futureStay futureDev : ℕ → ℝ,
      (∀ t, |futureStay t| ≤ B i + γs) ∧
      (∀ t, |futureDev t| ≤ B i + γs) ∧
      deviationUtility G' σ i aᵢ + ∑' t : ℕ, γm ^ (t + 1) * futureDev t ≤
        expectedUtility G' σ i + ∑' t : ℕ, γm ^ (t + 1) * futureStay t + γp

/-! ### Decision problem `Γ` (Section 4.1, Equation (7)) and Stackelberg games (Appendix A.4) -/

/-- The decision problem `Γ` (Equation (7), `eq:decproblem`, `main.tex:945-949`): does the game `G`
admit a CCE `σ` whose expected objective `ν̄(σ)` strictly exceeds the minimum CCE objective
(i.e., strictly exceeds `ν̄(σ')` for some CCE `σ'`)? -/
@[expose] def DecisionProblemGamma {ι : Type*} {A : ι → Type*} [DecidableEq ι]
    (G : GeneralSumGame ι A) (ν : (∀ i, A i) → ℝ) : Prop :=
  ∃ σ σ' : Convexity.StdSimplex ℝ (∀ i, A i),
    IsCCE G σ ∧ IsCCE G σ' ∧ expectedPayoff σ' ν < expectedPayoff σ ν

/-- A single-follower Stackelberg game (`N = 1`, Appendix A.4, `main.tex:1514-1524`). -/
@[ext]
structure StackelbergGame (A₀ A₁ : Type*) where
  /-- Leader (agent `0`) utility `u_0(a_0, a_1)`. -/
  leaderUtility : A₀ → A₁ → ℝ
  /-- Follower (agent `1`) utility `u_1(a_0, a_1)`. -/
  followerUtility : A₀ → A₁ → ℝ

namespace StackelbergGame

variable {A₀ A₁ : Type*} [Fintype A₀] (G : StackelbergGame A₀ A₁)

/-- Expected leader utility `ū_0(x_0, a_1)` against follower pure action `a_1`. -/
@[expose] def leaderPayoff (x₀ : A₀ → ℝ) (a₁ : A₁) : ℝ :=
  ∑ a₀, x₀ a₀ * G.leaderUtility a₀ a₁

/-- Expected follower utility `ū_1(x_0, a_1)` for playing `a_1` against leader strategy `x_0`. -/
@[expose] def followerPayoff (x₀ : A₀ → ℝ) (a₁ : A₁) : ℝ :=
  ∑ a₀, x₀ a₀ * G.followerUtility a₀ a₁

/-- Sum formula for `leaderPayoff`. -/
theorem leaderPayoff_eq_sum (x₀ : A₀ → ℝ) (a₁ : A₁) :
    G.leaderPayoff x₀ a₁ = ∑ a₀, x₀ a₀ * G.leaderUtility a₀ a₁ := rfl

/-- Sum formula for `followerPayoff`. -/
theorem followerPayoff_eq_sum (x₀ : A₀ → ℝ) (a₁ : A₁) :
    G.followerPayoff x₀ a₁ = ∑ a₀, x₀ a₀ * G.followerUtility a₀ a₁ := rfl

/-- Leader expected payoff at a pure leader strategy `Pi.single a₀ 1`. -/
theorem leaderPayoff_single [DecidableEq A₀] (a₀ : A₀) (a₁ : A₁) :
    G.leaderPayoff (Pi.single a₀ 1) a₁ = G.leaderUtility a₀ a₁ := by
  simp [leaderPayoff, Pi.single_apply]

/-- Follower expected payoff at a pure leader strategy `Pi.single a₀ 1`. -/
theorem followerPayoff_single [DecidableEq A₀] (a₀ : A₀) (a₁ : A₁) :
    G.followerPayoff (Pi.single a₀ 1) a₁ = G.followerUtility a₀ a₁ := by
  simp [followerPayoff, Pi.single_apply]

/-- Follower pure best-response set `BR(x_0) = argmax_{a_1 ∈ A_1} E_{a_0 ∼ x_0}[u_1(a_0, a_1)]`
(`main.tex:1516`). -/
@[expose] def IsFollowerBestResponse (x₀ : A₀ → ℝ) (a₁ : A₁) : Prop :=
  ∀ a₁' : A₁, G.followerPayoff x₀ a₁' ≤ G.followerPayoff x₀ a₁

/-- Follower `ε`-best-response set `BR_ε(x_0)` (`main.tex:1543`). -/
@[expose] def IsFollowerEpsBestResponse (ε : ℝ) (x₀ : A₀ → ℝ) (a₁ : A₁) : Prop :=
  ∀ a₁' : A₁, G.followerPayoff x₀ a₁' ≤ G.followerPayoff x₀ a₁ + ε

end StackelbergGame

/-- Samuelson's `2 × 2` game from Appendix A.4 (`main.tex:1530-1538`):
row actions `false = T`, `true = B`; column actions `false = L`, `true = R`.
Payoff matrix: `(T, L) = (100, 100)`, `(T, R) = (50, 99)`, `(B, L) = (99, 100)`,
`(B, R) = (99, 99)`. -/
@[expose] def samuelsonGame : StackelbergGame Bool Bool where
  leaderUtility
    | false, false => 100
    | false, true => 50
    | true, false => 99
    | true, true => 99
  followerUtility
    | false, false => 100
    | false, true => 99
    | true, false => 100
    | true, true => 99

/-- Leader payoff table of `samuelsonGame`. -/
theorem samuelsonGame_leaderUtility :
    samuelsonGame.leaderUtility false false = 100 ∧
    samuelsonGame.leaderUtility false true = 50 ∧
    samuelsonGame.leaderUtility true false = 99 ∧
    samuelsonGame.leaderUtility true true = 99 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Follower payoff table of `samuelsonGame`. -/
theorem samuelsonGame_followerUtility :
    samuelsonGame.followerUtility false false = 100 ∧
    samuelsonGame.followerUtility false true = 99 ∧
    samuelsonGame.followerUtility true false = 100 ∧
    samuelsonGame.followerUtility true true = 99 :=
  ⟨rfl, rfl, rfl, rfl⟩

end Papers.arxiv_2106_05492
