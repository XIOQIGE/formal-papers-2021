module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Badin de Montjoye, "A Recursive
   Algorithm for Solving Simple Stochastic Games", arXiv:2110.01030,
   https://arxiv.org/abs/2110.01030. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.MarkovChain.HittingTime
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Simple Stochastic Games: Core Definitions

Core definitions for Xavier Badin de Montjoye, *A Recursive Algorithm for Solving Simple
Stochastic Games* (`arXiv:2110.01030`), Section 2 and Section 3.1.

## Main definitions

* `Papers.arxiv_2110_01030.VertexKind`: partition of vertices into max, min, random, and sink
  vertices.
* `Papers.arxiv_2110_01030.SSG`: a finite Simple Stochastic Game (Definition, `main.tex:119-126`).
* `Papers.arxiv_2110_01030.SSG.IsBinary`, `Papers.arxiv_2110_01030.SSG.HasDegreeLe`:
  binary and degree-`d` SSGs (Definition, `main.tex:128-130`).
* `Papers.arxiv_2110_01030.MaxStrategy`, `Papers.arxiv_2110_01030.MinStrategy`:
  positional strategies for players MAX and MIN (Definition, `main.tex:192-196`).
* `Papers.arxiv_2110_01030.SSG.inducedChain`: the discrete Markov chain induced by a strategy
  pair `(σ, τ)`, reusing `Cslib.Probability.MarkovChain`.
* `Papers.arxiv_2110_01030.SSG.reachSinkProb`, `Papers.arxiv_2110_01030.SSG.strategyValue`:
  sink absorption probability and expected payoff `v_{σ,τ}` (Definition, `main.tex:200-204`).
* `Papers.arxiv_2110_01030.SSG.IsBestResponseMin`,
  `Papers.arxiv_2110_01030.SSG.IsBestResponseMax`, `Papers.arxiv_2110_01030.SSG.IsOptimalPair`,
  `Papers.arxiv_2110_01030.SSG.IsOptimalMax`: best responses and optimal strategies.
* `Papers.arxiv_2110_01030.SSG.fixVertices`: subgame `G_{|T[σ]}` obtained by fixing MAX
  vertices in `T` to play according to `σ` (Definition, `main.tex:279-281`).
-/

public section

namespace Papers.arxiv_2110_01030

open Finset
open scoped ENNReal

/-- The four kinds of vertices partitioning a Simple Stochastic Game: MAX, MIN, random, and
sink vertices (`main.tex:120`). -/
inductive VertexKind : Type
  | max
  | min
  | random
  | sink
  deriving DecidableEq, Repr

/-- A Simple Stochastic Game (SSG) on a vertex type `V` (`main.tex:119-126`).
Every MAX and MIN vertex has outdegree at least `2`, every random vertex carries a rational
probability distribution supported on its out-neighbourhood (forcing outdegree at least `1`),
and every sink vertex carries a rational value in `[0, 1]`. -/
@[ext]
structure SSG (V : Type*) where
  /-- Partition of vertices into MAX, MIN, random, and sink vertices. -/
  kind : V → VertexKind
  /-- Out-neighbourhood of each vertex in the directed graph. -/
  outNbrs : V → Finset V
  /-- Every MAX vertex has outdegree at least `2`. -/
  two_le_card_max : ∀ x, kind x = .max → 2 ≤ (outNbrs x).card
  /-- Every MIN vertex has outdegree at least `2`. -/
  two_le_card_min : ∀ x, kind x = .min → 2 ≤ (outNbrs x).card
  /-- Rational transition probabilities at random vertices. -/
  prob : V → V → ℚ
  /-- Transition probabilities are nonnegative. -/
  prob_nonneg : ∀ x y, 0 ≤ prob x y
  /-- Transition probabilities at a random vertex vanish outside its out-neighbourhood. -/
  prob_eq_zero_of_not_mem : ∀ x, kind x = .random → ∀ y, y ∉ outNbrs x → prob x y = 0
  /-- Transition probabilities at each random vertex sum to `1` over its out-neighbourhood. -/
  sum_prob_random : ∀ x, kind x = .random → ∑ y ∈ outNbrs x, prob x y = 1
  /-- Rational payoff value at each sink vertex. -/
  sinkVal : V → ℚ
  /-- Sink values are nonnegative. -/
  sinkVal_nonneg : ∀ x, kind x = .sink → 0 ≤ sinkVal x
  /-- Sink values are at most `1`. -/
  sinkVal_le_one : ∀ x, kind x = .sink → sinkVal x ≤ 1

namespace SSG

variable {V : Type*} (G : SSG V)

/-- Every MAX vertex has a nonempty out-neighbourhood. -/
theorem outNbrs_nonempty_of_max {x : V} (hx : G.kind x = .max) : (G.outNbrs x).Nonempty :=
  Finset.card_pos.mp (lt_of_lt_of_le (by decide) (G.two_le_card_max x hx))

/-- Every MIN vertex has a nonempty out-neighbourhood. -/
theorem outNbrs_nonempty_of_min {x : V} (hx : G.kind x = .min) : (G.outNbrs x).Nonempty :=
  Finset.card_pos.mp (lt_of_lt_of_le (by decide) (G.two_le_card_min x hx))

/-- Every random vertex has outdegree at least `1` (`main.tex:123`). -/
theorem one_le_card_random {x : V} (hx : G.kind x = .random) : 1 ≤ (G.outNbrs x).card := by
  by_contra h
  have hemp : G.outNbrs x = ∅ := Finset.card_eq_zero.mp (by omega)
  have hsum := G.sum_prob_random x hx
  simp [hemp] at hsum

/-- Every random vertex has a nonempty out-neighbourhood. -/
theorem outNbrs_nonempty_of_random {x : V} (hx : G.kind x = .random) : (G.outNbrs x).Nonempty :=
  Finset.card_pos.mp (lt_of_lt_of_le (by decide) (G.one_le_card_random hx))

/-- An SSG is *binary* if every MAX vertex has outdegree exactly `2` (`main.tex:128-130`). -/
@[expose] def IsBinary : Prop :=
  ∀ x, G.kind x = .max → (G.outNbrs x).card = 2

/-- An SSG is of *degree `d`* if every MAX vertex has outdegree at most `d`
(`main.tex:128-130`). -/
@[expose] def HasDegreeLe (d : ℕ) : Prop :=
  ∀ x, G.kind x = .max → (G.outNbrs x).card ≤ d

/-- Every binary SSG has degree at most `2`. -/
theorem IsBinary.hasDegreeLe_two (hbin : G.IsBinary) : G.HasDegreeLe 2 :=
  fun x hx => le_of_eq (hbin x hx)

section Finsets

variable [Fintype V]

/-- The set `V_MAX` of MAX vertices of `G`. -/
def maxVertices : Finset V :=
  Finset.univ.filter fun x => G.kind x = .max

/-- The set `V_MIN` of MIN vertices of `G`. -/
def minVertices : Finset V :=
  Finset.univ.filter fun x => G.kind x = .min

/-- The set `V_R` of random vertices of `G`. -/
def randomVertices : Finset V :=
  Finset.univ.filter fun x => G.kind x = .random

/-- The set `V_S` of sink vertices of `G`. -/
def sinkVertices : Finset V :=
  Finset.univ.filter fun x => G.kind x = .sink

/-- The number `n = |V_MAX|` of MAX vertices of `G` (`main.tex:132`). -/
def numMaxVertices : ℕ :=
  G.maxVertices.card

theorem numMaxVertices_eq_card : G.numMaxVertices = G.maxVertices.card := by
  rfl

@[simp]
theorem mem_maxVertices {x : V} : x ∈ G.maxVertices ↔ G.kind x = .max := by
  simp [maxVertices]

@[simp]
theorem mem_minVertices {x : V} : x ∈ G.minVertices ↔ G.kind x = .min := by
  simp [minVertices]

@[simp]
theorem mem_randomVertices {x : V} : x ∈ G.randomVertices ↔ G.kind x = .random := by
  simp [randomVertices]

@[simp]
theorem mem_sinkVertices {x : V} : x ∈ G.sinkVertices ↔ G.kind x = .sink := by
  simp [sinkVertices]

/-- If `G` has at least one MAX vertex and degree at most `d`, then `2 ≤ d`. -/
theorem two_le_of_hasDegreeLe {d : ℕ} (hd : G.HasDegreeLe d) (hne : 0 < G.numMaxVertices) :
    2 ≤ d := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hne
  exact (G.two_le_card_max x (G.mem_maxVertices.mp hx)).trans
    (hd x (G.mem_maxVertices.mp hx))

end Finsets

end SSG

/-- A positional MAX strategy on an SSG `G` (`main.tex:192-196`). -/
@[ext]
structure MaxStrategy {V : Type*} (G : SSG V) where
  /-- Vertex selected by MAX at each MAX vertex. -/
  choose : ∀ x, G.kind x = .max → V
  /-- The selected vertex lies in the out-neighbourhood of `x`. -/
  mem_outNbrs : ∀ x (hx : G.kind x = .max), choose x hx ∈ G.outNbrs x

/-- A positional MIN strategy on an SSG `G` (`main.tex:192-196`). -/
@[ext]
structure MinStrategy {V : Type*} (G : SSG V) where
  /-- Vertex selected by MIN at each MIN vertex. -/
  choose : ∀ x, G.kind x = .min → V
  /-- The selected vertex lies in the out-neighbourhood of `x`. -/
  mem_outNbrs : ∀ x (hx : G.kind x = .min), choose x hx ∈ G.outNbrs x

namespace MaxStrategy

variable {V : Type*} {G : SSG V}

/-- Every SSG admits at least one positional MAX strategy. -/
noncomputable instance : Nonempty (MaxStrategy G) := by
  classical
  refine ⟨⟨fun x hx => (G.outNbrs_nonempty_of_max hx).choose, fun x hx => ?_⟩⟩
  exact (G.outNbrs_nonempty_of_max hx).choose_spec

/-- Equivalence between `MaxStrategy G` and dependent functions from MAX vertices to their
out-neighbourhoods. -/
def equivPi (G : SSG V) :
    MaxStrategy G ≃ ∀ x : {x : V // G.kind x = .max}, {y : V // y ∈ G.outNbrs x.1} where
  toFun σ x := ⟨σ.choose x.1 x.2, σ.mem_outNbrs x.1 x.2⟩
  invFun f := ⟨fun x hx => (f ⟨x, hx⟩).1, fun x hx => (f ⟨x, hx⟩).2⟩
  left_inv σ := by ext x hx; rfl
  right_inv f := by funext x; rfl

noncomputable instance [Fintype V] : Fintype (MaxStrategy G) := by
  classical
  exact Fintype.ofEquiv _ (equivPi G).symm

instance [Fintype V] [DecidableEq V] : DecidableEq (MaxStrategy G) :=
  fun σ₁ σ₂ => decidable_of_iff (equivPi G σ₁ = equivPi G σ₂) (equivPi G).injective.eq_iff

/-- The number of positional MAX strategies equals the product of outdegrees of MAX vertices. -/
theorem card_eq_prod_outDegree [Fintype V] :
    Fintype.card (MaxStrategy G) = ∏ x ∈ G.maxVertices, (G.outNbrs x).card := by
  classical
  rw [Fintype.card_congr (equivPi G), Fintype.card_pi]
  simp only [Fintype.card_coe]
  rw [← Finset.prod_attach G.maxVertices]
  refine Finset.prod_bij
    (fun (x : {x : V // G.kind x = .max}) _ => ⟨x.1, G.mem_maxVertices.mpr x.2⟩)
    (fun _ _ => Finset.mem_attach _ _)
    (fun _ _ _ _ h => Subtype.ext (congrArg (fun z : {x : V // x ∈ G.maxVertices} => z.1) h))
    (fun b _ => ⟨⟨b.1, G.mem_maxVertices.mp b.2⟩, Finset.mem_univ _, by ext; rfl⟩)
    (fun _ _ => rfl)

/-- If `G` has `0` MAX vertices, there is a unique positional MAX strategy. -/
theorem card_eq_one_of_numMaxVertices_eq_zero [Fintype V] (h0 : G.numMaxVertices = 0) :
    Fintype.card (MaxStrategy G) = 1 := by
  rw [card_eq_prod_outDegree, Finset.card_eq_zero.mp h0, Finset.prod_empty]

/-- If `G` has degree at most `d`, there are at most `d ^ |V_MAX|` MAX strategies. -/
theorem card_le_pow [Fintype V] {d : ℕ} (hd : G.HasDegreeLe d) :
    Fintype.card (MaxStrategy G) ≤ d ^ G.numMaxVertices := by
  rw [card_eq_prod_outDegree, SSG.numMaxVertices, ← Finset.prod_const]
  exact Finset.prod_le_prod fun x hx => hd x (G.mem_maxVertices.mp hx)

/-- If `G` has `1` MAX vertex and degree at most `d`, there are at most `d` MAX strategies. -/
theorem card_le_of_numMaxVertices_eq_one [Fintype V] {d : ℕ} (hd : G.HasDegreeLe d)
    (h1 : G.numMaxVertices = 1) : Fintype.card (MaxStrategy G) ≤ d := by
  simpa [h1] using card_le_pow (G := G) hd

end MaxStrategy

namespace MinStrategy

variable {V : Type*} {G : SSG V}

/-- Every SSG admits at least one positional MIN strategy. -/
noncomputable instance : Nonempty (MinStrategy G) := by
  classical
  refine ⟨⟨fun x hx => (G.outNbrs_nonempty_of_min hx).choose, fun x hx => ?_⟩⟩
  exact (G.outNbrs_nonempty_of_min hx).choose_spec

/-- Equivalence between `MinStrategy G` and dependent functions from MIN vertices to their
out-neighbourhoods. -/
def equivPi (G : SSG V) :
    MinStrategy G ≃ ∀ x : {x : V // G.kind x = .min}, {y : V // y ∈ G.outNbrs x.1} where
  toFun τ x := ⟨τ.choose x.1 x.2, τ.mem_outNbrs x.1 x.2⟩
  invFun f := ⟨fun x hx => (f ⟨x, hx⟩).1, fun x hx => (f ⟨x, hx⟩).2⟩
  left_inv τ := by ext x hx; rfl
  right_inv f := by funext x; rfl

noncomputable instance [Fintype V] : Fintype (MinStrategy G) := by
  classical
  exact Fintype.ofEquiv _ (equivPi G).symm

instance [Fintype V] [DecidableEq V] : DecidableEq (MinStrategy G) :=
  fun τ₁ τ₂ => decidable_of_iff (equivPi G τ₁ = equivPi G τ₂) (equivPi G).injective.eq_iff

end MinStrategy

namespace SSG

section InducedMarkovChain

variable {V : Type*} [Fintype V] (G : SSG V)

/-- Rational transition probability cast to `ℝ≥0∞`. -/
noncomputable def probENNReal (x y : V) : ℝ≥0∞ :=
  ENNReal.ofReal (G.prob x y : ℝ)

omit [Fintype V] in
/-- Real value of `probENNReal x y`. -/
theorem probENNReal_toReal (x y : V) : (G.probENNReal x y).toReal = (G.prob x y : ℝ) := by
  rw [probENNReal, ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (G.prob_nonneg x y))]

omit [Fintype V] in
/-- `probENNReal x y` is nonzero iff `0 < prob x y`. -/
theorem probENNReal_ne_zero_iff (x y : V) : G.probENNReal x y ≠ 0 ↔ 0 < (G.prob x y : ℝ) := by
  rw [probENNReal, ne_eq, ENNReal.ofReal_eq_zero, not_le]

/-- At a random vertex `x`, the probabilities `probENNReal x y` sum to `1` over all `y : V`. -/
theorem sum_probENNReal_random {x : V} (hx : G.kind x = .random) :
    ∑ y : V, G.probENNReal x y = 1 := by
  have hzero : ∀ y ∈ (Finset.univ : Finset V), y ∉ G.outNbrs x → G.probENNReal x y = 0 := by
    intro y _ hy
    simp [probENNReal, G.prob_eq_zero_of_not_mem x hx y hy]
  rw [← Finset.sum_subset (Finset.subset_univ (G.outNbrs x)) hzero]
  simp only [probENNReal]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => Rat.cast_nonneg.mpr (G.prob_nonneg x y))]
  have hsum : ∑ y ∈ G.outNbrs x, (G.prob x y : ℝ) = 1 := by
    exact_mod_cast G.sum_prob_random x hx
  rw [hsum, ENNReal.ofReal_one]

/-- The `PMF V` of the random transition from a random vertex `x`. -/
noncomputable def randomPMF {x : V} (hx : G.kind x = .random) : PMF V :=
  PMF.ofFintype (fun y => G.probENNReal x y) (G.sum_probENNReal_random hx)

@[simp]
theorem randomPMF_apply {x : V} (hx : G.kind x = .random) (y : V) :
    G.randomPMF hx y = G.probENNReal x y := by
  simp [randomPMF]

/-- The discrete-time Markov chain on `V` induced by a pair of positional strategies `(σ, τ)`
(`main.tex:188,200-204`), using `Cslib.Probability.MarkovChain`. Sink vertices are absorbing. -/
noncomputable def inducedChain (σ : MaxStrategy G) (τ : MinStrategy G) :
    Cslib.Probability.MarkovChain V where
  step x :=
    match h : G.kind x with
    | .max => PMF.pure (σ.choose x h)
    | .min => PMF.pure (τ.choose x h)
    | .random => G.randomPMF h
    | .sink => PMF.pure x

theorem inducedChain_max (σ : MaxStrategy G) (τ : MinStrategy G) {x : V} (hx : G.kind x = .max) :
    G.inducedChain σ τ x = PMF.pure (σ.choose x hx) := by
  change (match h : G.kind x with
    | .max => PMF.pure (σ.choose x h)
    | .min => PMF.pure (τ.choose x h)
    | .random => G.randomPMF h
    | .sink => PMF.pure x) = _
  split
  · rfl
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)

theorem inducedChain_min (σ : MaxStrategy G) (τ : MinStrategy G) {x : V} (hx : G.kind x = .min) :
    G.inducedChain σ τ x = PMF.pure (τ.choose x hx) := by
  change (match h : G.kind x with
    | .max => PMF.pure (σ.choose x h)
    | .min => PMF.pure (τ.choose x h)
    | .random => G.randomPMF h
    | .sink => PMF.pure x) = _
  split
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rfl
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)

theorem inducedChain_random (σ : MaxStrategy G) (τ : MinStrategy G) {x : V}
    (hx : G.kind x = .random) :
    G.inducedChain σ τ x = G.randomPMF hx := by
  change (match h : G.kind x with
    | .max => PMF.pure (σ.choose x h)
    | .min => PMF.pure (τ.choose x h)
    | .random => G.randomPMF h
    | .sink => PMF.pure x) = _
  split
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rfl
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)

theorem inducedChain_sink (σ : MaxStrategy G) (τ : MinStrategy G) {x : V}
    (hx : G.kind x = .sink) :
    G.inducedChain σ τ x = PMF.pure x := by
  change (match h : G.kind x with
    | .max => PMF.pure (σ.choose x h)
    | .min => PMF.pure (τ.choose x h)
    | .random => G.randomPMF h
    | .sink => PMF.pure x) = _
  split
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rfl

/-- The probability `ℙ_{σ,τ}(x₀ ⟶ s)` that the game started at `x₀` reaches sink `s`
(`main.tex:202-203`), expressed via `Cslib.Probability.MarkovChain.firstHit`. -/
noncomputable def reachSinkProb [DecidableEq V] (σ : MaxStrategy G) (τ : MinStrategy G)
    (x₀ s : V) : ℝ≥0∞ :=
  ∑' t, Cslib.Probability.MarkovChain.firstHit (G.inducedChain σ τ) s t x₀

/-- Series expansion of `reachSinkProb` via `firstHit`. -/
theorem reachSinkProb_eq_tsum [DecidableEq V] (σ : MaxStrategy G) (τ : MinStrategy G)
    (x₀ s : V) :
    G.reachSinkProb σ τ x₀ s =
      ∑' t, Cslib.Probability.MarkovChain.firstHit (G.inducedChain σ τ) s t x₀ := by
  rfl

/-- The value vector `v_{σ,τ}` of a strategy pair `(σ, τ)` (`main.tex:200-204`):
`v_{σ,τ}(x₀) = ∑_{s ∈ V_S} ℙ_{σ,τ}(x₀ ⟶ s) · Val(s)`. -/
noncomputable def strategyValue [DecidableEq V] (σ : MaxStrategy G) (τ : MinStrategy G)
    (x₀ : V) : ℝ :=
  ∑ s ∈ G.sinkVertices, (G.reachSinkProb σ τ x₀ s).toReal * (G.sinkVal s : ℝ)

/-- Sum expansion of `strategyValue` over sink vertices. -/
theorem strategyValue_eq_sum [DecidableEq V] (σ : MaxStrategy G) (τ : MinStrategy G)
    (x₀ : V) :
    G.strategyValue σ τ x₀ =
      ∑ s ∈ G.sinkVertices, (G.reachSinkProb σ τ x₀ s).toReal * (G.sinkVal s : ℝ) := by
  rfl

/-- `τ` is a best response for MIN to MAX strategy `σ` iff `v_{σ,τ} ≤ v_{σ,τ'}` for all `τ'`
(`main.tex:210`). -/
@[expose] def IsBestResponseMin [DecidableEq V] (σ : MaxStrategy G) (τ : MinStrategy G) : Prop :=
  ∀ τ' : MinStrategy G, G.strategyValue σ τ ≤ G.strategyValue σ τ'

/-- `σ` is a best response for MAX to MIN strategy `τ` iff `v_{σ',τ} ≤ v_{σ,τ}` for all `σ'`
(`main.tex:216`). -/
@[expose] def IsBestResponseMax [DecidableEq V] (σ : MaxStrategy G) (τ : MinStrategy G) : Prop :=
  ∀ σ' : MaxStrategy G, G.strategyValue σ' τ ≤ G.strategyValue σ τ

/-- `(σ, τ)` is a pair of optimal strategies iff `σ` and `τ` are best responses to each other
(`main.tex:224`). -/
@[expose] def IsOptimalPair [DecidableEq V] (σ : MaxStrategy G) (τ : MinStrategy G) : Prop :=
  G.IsBestResponseMin σ τ ∧ G.IsBestResponseMax σ τ

/-- A MAX strategy `σ` is optimal if it forms an optimal pair with some MIN strategy `τ`
(`main.tex:224-227`). -/
@[expose] def IsOptimalMax [DecidableEq V] (σ : MaxStrategy G) : Prop :=
  ∃ τ : MinStrategy G, G.IsOptimalPair σ τ

end InducedMarkovChain

section Subgame

variable {V : Type*} [DecidableEq V] (G : SSG V)

/-- The subgame `G_{|T[σ]}` obtained from `G` by converting every MAX vertex `x ∈ T` into a
random vertex transitioning deterministically to `σ(x)` (`main.tex:279-281`). -/
def fixVertices (T : Finset V) (σ : MaxStrategy G) : SSG V where
  kind x := if x ∈ T ∧ G.kind x = .max then .random else G.kind x
  outNbrs x := if h : x ∈ T ∧ G.kind x = .max then {σ.choose x h.2} else G.outNbrs x
  two_le_card_max x hx := by
    by_cases h : x ∈ T ∧ G.kind x = .max
    · simp [h] at hx
    · simp only [h, ↓reduceIte] at hx ⊢
      exact G.two_le_card_max x hx
  two_le_card_min x hx := by
    by_cases h : x ∈ T ∧ G.kind x = .max
    · simp [h] at hx
    · simp only [h, ↓reduceIte] at hx ⊢
      exact G.two_le_card_min x hx
  prob x y :=
    if h : x ∈ T ∧ G.kind x = .max then (if y = σ.choose x h.2 then 1 else 0) else G.prob x y
  prob_nonneg x y := by
    split_ifs
    · norm_num
    · norm_num
    · exact G.prob_nonneg x y
  prob_eq_zero_of_not_mem x hx y hy := by
    by_cases h : x ∈ T ∧ G.kind x = .max
    · rw [dite_eq_left h] at hy ⊢
      simp only [Finset.mem_singleton] at hy
      exact ite_eq_right hy
    · rw [ite_eq_right h] at hx
      rw [dite_eq_right h] at hy ⊢
      exact G.prob_eq_zero_of_not_mem x hx y hy
  sum_prob_random x hx := by
    by_cases h : x ∈ T ∧ G.kind x = .max
    · rw [dite_eq_left h]
      simp [dite_eq_left h]
    · rw [ite_eq_right h] at hx
      rw [dite_eq_right h]
      have hsub : ∀ y ∈ G.outNbrs x,
          (if h' : x ∈ T ∧ G.kind x = .max then (if y = σ.choose x h'.2 then (1 : ℚ) else 0)
            else G.prob x y) = G.prob x y := fun y _ => dite_eq_right h
      rw [Finset.sum_congr rfl hsub]
      exact G.sum_prob_random x hx
  sinkVal := G.sinkVal
  sinkVal_nonneg x hx := by
    by_cases h : x ∈ T ∧ G.kind x = .max
    · simp [h] at hx
    · simp only [h, ↓reduceIte] at hx
      exact G.sinkVal_nonneg x hx
  sinkVal_le_one x hx := by
    by_cases h : x ∈ T ∧ G.kind x = .max
    · simp [h] at hx
    · simp only [h, ↓reduceIte] at hx
      exact G.sinkVal_le_one x hx

theorem fixVertices_kind_eq_max_iff (T : Finset V) (σ : MaxStrategy G) (x : V) :
    (G.fixVertices T σ).kind x = .max ↔ x ∉ T ∧ G.kind x = .max := by
  simp only [fixVertices]
  by_cases h : x ∈ T ∧ G.kind x = .max
  · simp [h]
  · simp only [h, ↓reduceIte]
    constructor
    · intro hx
      exact ⟨fun hxT => h ⟨hxT, hx⟩, hx⟩
    · exact And.right

theorem fixVertices_kind_eq_min_iff (T : Finset V) (σ : MaxStrategy G) (x : V) :
    (G.fixVertices T σ).kind x = .min ↔ G.kind x = .min := by
  simp only [fixVertices]
  by_cases h : x ∈ T ∧ G.kind x = .max
  · simp [h]
  · simp [h]

theorem fixVertices_kind_eq_sink_iff (T : Finset V) (σ : MaxStrategy G) (x : V) :
    (G.fixVertices T σ).kind x = .sink ↔ G.kind x = .sink := by
  simp only [fixVertices]
  by_cases h : x ∈ T ∧ G.kind x = .max
  · simp [h]
  · simp [h]

theorem fixVertices_outNbrs_of_max (T : Finset V) (σ : MaxStrategy G) {x : V}
    (hx : (G.fixVertices T σ).kind x = .max) :
    (G.fixVertices T σ).outNbrs x = G.outNbrs x := by
  have hx' := (G.fixVertices_kind_eq_max_iff T σ x).mp hx
  simp [fixVertices, hx'.1]

theorem fixVertices_outNbrs_of_min (T : Finset V) (σ : MaxStrategy G) {x : V}
    (hx : G.kind x = .min) :
    (G.fixVertices T σ).outNbrs x = G.outNbrs x := by
  have hnot : ¬ (x ∈ T ∧ G.kind x = .max) := by simp [hx]
  simp [fixVertices, hnot]

/-- Fixing vertices preserves being binary. -/
theorem IsBinary.fixVertices (hbin : G.IsBinary) (T : Finset V) (σ : MaxStrategy G) :
    (G.fixVertices T σ).IsBinary := by
  intro x hx
  rw [G.fixVertices_outNbrs_of_max T σ hx]
  exact hbin x ((G.fixVertices_kind_eq_max_iff T σ x).mp hx).2

/-- Fixing vertices preserves having degree at most `d`. -/
theorem HasDegreeLe.fixVertices {d : ℕ} (hd : G.HasDegreeLe d) (T : Finset V)
    (σ : MaxStrategy G) : (G.fixVertices T σ).HasDegreeLe d := by
  intro x hx
  rw [G.fixVertices_outNbrs_of_max T σ hx]
  exact hd x ((G.fixVertices_kind_eq_max_iff T σ x).mp hx).2

/-- The MAX vertices of `G_{|T[σ]}` are `V_MAX \ T`. -/
theorem fixVertices_maxVertices [Fintype V] (T : Finset V) (σ : MaxStrategy G) :
    (G.fixVertices T σ).maxVertices = G.maxVertices \ T := by
  ext x
  simp [SSG.mem_maxVertices, G.fixVertices_kind_eq_max_iff, and_comm]

/-- Number of MAX vertices of `G_{|T[σ]}` when `T ⊆ V_MAX`. -/
theorem fixVertices_numMaxVertices [Fintype V] {T : Finset V} (hT : T ⊆ G.maxVertices)
    (σ : MaxStrategy G) :
    (G.fixVertices T σ).numMaxVertices = G.numMaxVertices - T.card := by
  rw [SSG.numMaxVertices, G.fixVertices_maxVertices, Finset.card_sdiff_of_subset hT,
    SSG.numMaxVertices]

/-- Fixing vertices does not change the set of sink vertices. -/
theorem fixVertices_sinkVertices [Fintype V] (T : Finset V) (σ : MaxStrategy G) :
    (G.fixVertices T σ).sinkVertices = G.sinkVertices := by
  ext x
  simp [SSG.mem_sinkVertices, G.fixVertices_kind_eq_sink_iff]

/-- Two MAX strategies agree on a subset `T` of vertices (`∀ x ∈ T, σ₁(x) = σ₂(x)`). -/
@[expose] def AgreesOn (T : Finset V) (σ₁ σ₂ : MaxStrategy G) : Prop :=
  ∀ x ∈ T, ∀ (hx : G.kind x = .max), σ₁.choose x hx = σ₂.choose x hx

theorem fixVertices_congr {T : Finset V} {σ₁ σ₂ : MaxStrategy G}
    (h : G.AgreesOn T σ₁ σ₂) : G.fixVertices T σ₁ = G.fixVertices T σ₂ := by
  ext x y
  · rfl
  · simp only [fixVertices]
    by_cases h1 : x ∈ T ∧ G.kind x = .max
    · rw [dite_eq_left h1, dite_eq_left h1, h x h1.1 h1.2]
    · rw [dite_eq_right h1, dite_eq_right h1]
  · simp only [fixVertices]
    by_cases h1 : x ∈ T ∧ G.kind x = .max
    · rw [dite_eq_left h1, dite_eq_left h1, h x h1.1 h1.2]
    · rw [dite_eq_right h1, dite_eq_right h1]
  · rfl

/-- Restrict a MAX strategy `σ'` of `G` to the subgame `G_{|T[σ]}`. -/
def restrictMaxStrategy (T : Finset V) (σ σ' : MaxStrategy G) :
    MaxStrategy (G.fixVertices T σ) where
  choose x hx := σ'.choose x ((G.fixVertices_kind_eq_max_iff T σ x).mp hx).2
  mem_outNbrs x hx := by
    rw [G.fixVertices_outNbrs_of_max T σ hx]
    exact σ'.mem_outNbrs x ((G.fixVertices_kind_eq_max_iff T σ x).mp hx).2

theorem restrictMaxStrategy_choose (T : Finset V) (σ σ' : MaxStrategy G) {x : V}
    (hx : (G.fixVertices T σ).kind x = .max) :
    (G.restrictMaxStrategy T σ σ').choose x hx =
      σ'.choose x ((G.fixVertices_kind_eq_max_iff T σ x).mp hx).2 := by
  rfl

/-- Extend a MAX strategy `σ'` of `G_{|T[σ]}` back to `G` by playing `σ` on `T`
(`main.tex:374`). -/
def extendMaxStrategy (T : Finset V) (σ : MaxStrategy G)
    (σ' : MaxStrategy (G.fixVertices T σ)) : MaxStrategy G where
  choose x hx :=
    if hxT : x ∈ T then σ.choose x hx
    else σ'.choose x ((G.fixVertices_kind_eq_max_iff T σ x).mpr ⟨hxT, hx⟩)
  mem_outNbrs x hx := by
    by_cases hxT : x ∈ T
    · simp only [hxT, ↓reduceDIte]
      exact σ.mem_outNbrs x hx
    · simp only [hxT, ↓reduceDIte]
      have hx' : (G.fixVertices T σ).kind x = .max :=
        (G.fixVertices_kind_eq_max_iff T σ x).mpr ⟨hxT, hx⟩
      rw [← G.fixVertices_outNbrs_of_max T σ hx']
      exact σ'.mem_outNbrs x hx'

/-- An extended strategy agrees with `σ` on `T`. -/
theorem extendMaxStrategy_agreesOn (T : Finset V) (σ : MaxStrategy G)
    (σ' : MaxStrategy (G.fixVertices T σ)) :
    G.AgreesOn T (G.extendMaxStrategy T σ σ') σ := by
  intro x hxT hx
  simp [extendMaxStrategy, hxT]

theorem extendMaxStrategy_choose_of_mem (T : Finset V) (σ : MaxStrategy G)
    (σ' : MaxStrategy (G.fixVertices T σ)) {x : V} (hxT : x ∈ T) (hx : G.kind x = .max) :
    (G.extendMaxStrategy T σ σ').choose x hx = σ.choose x hx := by
  simp [extendMaxStrategy, hxT]

theorem extendMaxStrategy_choose_of_not_mem (T : Finset V) (σ : MaxStrategy G)
    (σ' : MaxStrategy (G.fixVertices T σ)) {x : V} (hxT : x ∉ T) (hx : G.kind x = .max) :
    (G.extendMaxStrategy T σ σ').choose x hx =
      σ'.choose x ((G.fixVertices_kind_eq_max_iff T σ x).mpr ⟨hxT, hx⟩) := by
  simp [extendMaxStrategy, hxT]

theorem restrict_extendMaxStrategy (T : Finset V) (σ : MaxStrategy G)
    (σ' : MaxStrategy (G.fixVertices T σ)) :
    G.restrictMaxStrategy T σ (G.extendMaxStrategy T σ σ') = σ' := by
  ext x hx
  have hx' := (G.fixVertices_kind_eq_max_iff T σ x).mp hx
  simp [restrictMaxStrategy, extendMaxStrategy, hx'.1]

theorem extend_restrictMaxStrategy {T : Finset V} {σ σ' : MaxStrategy G}
    (h : G.AgreesOn T σ' σ) :
    G.extendMaxStrategy T σ (G.restrictMaxStrategy T σ σ') = σ' := by
  ext x hx
  by_cases hxT : x ∈ T
  · simp [extendMaxStrategy, hxT, h x hxT hx]
  · simp [extendMaxStrategy, restrictMaxStrategy, hxT]

/-- Convert a MIN strategy of `G` to a MIN strategy of `G_{|T[σ]}`. -/
def toSubgameMinStrategy (T : Finset V) (σ : MaxStrategy G) (τ : MinStrategy G) :
    MinStrategy (G.fixVertices T σ) where
  choose x hx := τ.choose x ((G.fixVertices_kind_eq_min_iff T σ x).mp hx)
  mem_outNbrs x hx := by
    have hx' := (G.fixVertices_kind_eq_min_iff T σ x).mp hx
    rw [G.fixVertices_outNbrs_of_min T σ hx']
    exact τ.mem_outNbrs x hx'

/-- Convert a MIN strategy of `G_{|T[σ]}` back to a MIN strategy of `G`. -/
def ofSubgameMinStrategy (T : Finset V) (σ : MaxStrategy G)
    (τ : MinStrategy (G.fixVertices T σ)) : MinStrategy G where
  choose x hx := τ.choose x ((G.fixVertices_kind_eq_min_iff T σ x).mpr hx)
  mem_outNbrs x hx := by
    rw [← G.fixVertices_outNbrs_of_min T σ hx]
    exact τ.mem_outNbrs x ((G.fixVertices_kind_eq_min_iff T σ x).mpr hx)

theorem ofSubgame_toSubgameMinStrategy (T : Finset V) (σ : MaxStrategy G) (τ : MinStrategy G) :
    G.ofSubgameMinStrategy T σ (G.toSubgameMinStrategy T σ τ) = τ := by
  ext x hx; rfl

theorem toSubgame_ofSubgameMinStrategy (T : Finset V) (σ : MaxStrategy G)
    (τ : MinStrategy (G.fixVertices T σ)) :
    G.toSubgameMinStrategy T σ (G.ofSubgameMinStrategy T σ τ) = τ := by
  ext x hx; rfl

/-- The induced Markov chain of `(σ', τ)` in `G` is identical to that of the restricted strategies
in `G_{|T[σ]}` whenever `σ'` agrees with `σ` on `T` (`main.tex:374`). -/
theorem inducedChain_fixVertices [Fintype V] {T : Finset V} {σ σ' : MaxStrategy G}
    (hagree : G.AgreesOn T σ' σ) (τ : MinStrategy G) :
    (G.fixVertices T σ).inducedChain (G.restrictMaxStrategy T σ σ')
      (G.toSubgameMinStrategy T σ τ) = G.inducedChain σ' τ := by
  ext1 x
  cases hkind : G.kind x with
  | max =>
    by_cases hxT : x ∈ T
    · have hrand : (G.fixVertices T σ).kind x = .random := by
        simp [fixVertices, hxT, hkind]
      rw [(G.fixVertices T σ).inducedChain_random _ _ hrand, G.inducedChain_max σ' τ hkind]
      ext y
      rw [randomPMF_apply, probENNReal]
      simp only [fixVertices, hxT, hkind, and_self, ↓reduceDIte]
      by_cases hy : y = σ.choose x hkind
      · subst hy
        rw [hagree x hxT hkind]
        simp
      · have hy' : y ≠ σ'.choose x hkind := by rwa [hagree x hxT hkind]
        simp [hy, hy']
    · have hmax : (G.fixVertices T σ).kind x = .max :=
        (G.fixVertices_kind_eq_max_iff T σ x).mpr ⟨hxT, hkind⟩
      rw [(G.fixVertices T σ).inducedChain_max _ _ hmax, G.inducedChain_max σ' τ hkind]
      rfl
  | min =>
    have hmin : (G.fixVertices T σ).kind x = .min :=
      (G.fixVertices_kind_eq_min_iff T σ x).mpr hkind
    rw [(G.fixVertices T σ).inducedChain_min _ _ hmin, G.inducedChain_min σ' τ hkind]
    rfl
  | random =>
    have hrand : (G.fixVertices T σ).kind x = .random := by
      simp [fixVertices, hkind]
    rw [(G.fixVertices T σ).inducedChain_random _ _ hrand, G.inducedChain_random σ' τ hkind]
    ext y
    simp [randomPMF_apply, probENNReal, fixVertices, hkind]
  | sink =>
    have hsink : (G.fixVertices T σ).kind x = .sink :=
      (G.fixVertices_kind_eq_sink_iff T σ x).mpr hkind
    rw [(G.fixVertices T σ).inducedChain_sink _ _ hsink, G.inducedChain_sink σ' τ hkind]

/-- Value vectors coincide in `G` and `G_{|T[σ]}` for any strategy agreeing with `σ` on `T`
(`main.tex:374`). -/
theorem strategyValue_fixVertices [Fintype V] {T : Finset V} {σ σ' : MaxStrategy G}
    (hagree : G.AgreesOn T σ' σ) (τ : MinStrategy G) :
    (G.fixVertices T σ).strategyValue (G.restrictMaxStrategy T σ σ')
      (G.toSubgameMinStrategy T σ τ) = G.strategyValue σ' τ := by
  funext x
  simp only [strategyValue, reachSinkProb, G.fixVertices_sinkVertices,
    G.inducedChain_fixVertices hagree τ]
  rfl

end Subgame

end SSG

end Papers.arxiv_2110_01030
