module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "A Simple
   Algorithm for Graph Reconstruction", arXiv:2112.04549, https://arxiv.org/abs/2112.04549, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2021.68. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import CslibFrontier.Algorithms.Lean.Query.FreeM.Tabulate
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import PaperLib.Combinatorics.SimpleGraph.MetricDimension
public import TauCeti.Combinatorics.Enumerative.PerfectMatching
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Query Models, and Preliminary Analysis

Formalizes the query models (distance, all-distances, betweenness, and parallel distance rounds),
the `SIMPLE` reconstruction algorithm, the distinguishing relation `D(a, b)`, the candidate edge
set `\hat E`, the low-distinguisher pair set `B`,
the configuration-model carrier `Config n Δ`, connected `Δ`-regular graphs, resolving sets
(`\label{def:resolving}` via `SimpleGraph.IsMetricGenerator` and `SimpleGraph.metricDim`), and
Section 2 results of Mathieu and Zhou
(`arXiv:2112.04549`).

Throughout the paper (see `main.tex:516`, where `n^{-7 / 2^{(log log n) + 2}} = 2^{-7/4}`), `log`
denotes the base-2 logarithm `Real.logb 2`.

## Main definitions

* `DistanceQuery`, `AllDistancesQuery`, `BetweennessQuery`, `ParallelDistAlgo`: query-model
  carriers over `Cslib.FreeM` and cheat-proof round-based parallel distance queries.
* `Distinguishes`, `distinguishers`, `candidateEdges`, `badPairs`: distinguishing relation
  `D(a, b)`, candidate set `\hat E`, and low-distinguisher pair set `B`.
* `simpleAlgo`, `simpleParallelAlgo`: Algorithm 1 (`SIMPLE`) in sequential `FreeM` and 2-round
  parallel form.
* `Config`, `Config.toSimpleGraph`, `Config.IsSimple`, `ConnectedRegularGraph`: configuration-model
  and uniform connected `Δ`-regular graph carriers built on `TauCeti.PerfectMatching`.
* `IsResolvingSet`, `metricDimension`: bridges to `SimpleGraph.IsMetricGenerator` and
  `SimpleGraph.metricDim`.

## Main results

* `edgeFinset_subset_candidateEdges`: `E ⊆ \hat E`.
* `simpleAlgo_eval_eq`, `simpleAlgo_countQueries_eq`, `simpleParallelAlgo_spec`: correctness,
  query count `n * s + |\hat E|`, and 2-round parallelization.
* `expect_candidateEdges_sdiff_le` and `expect_candidateEdges_sdiff_le_add_littleO`: `E_S[|\hat
  E \ E|] ≤ |B| + o(1)`.
-/

public section

open Finset Filter Asymptotics
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2112_04549

/-! ### Base-2 logarithm and asymptotic notation -/

/-- Base-2 logarithm `log₂ x`, matching the convention in `arXiv:2112.04549` (`main.tex:516`). -/
noncomputable def log2 (x : ℝ) : ℝ :=
  Real.logb 2 x

theorem log2_eq_logb (x : ℝ) : log2 x = Real.logb 2 x := by
  rfl

theorem log2_eq_div_log (x : ℝ) : log2 x = Real.log x / Real.log 2 := by
  rfl

theorem log2_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ log2 x := by
  exact Real.logb_nonneg (by norm_num) hx

theorem log2_pos {x : ℝ} (hx : 1 < x) : 0 < log2 x := by
  exact Real.logb_pos (by norm_num) hx

theorem log2_le_log2 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y := by
  exact Real.logb_le_logb_of_le (by norm_num) hx hxy

theorem log2_two_rpow (y : ℝ) : log2 ((2 : ℝ) ^ y) = y := by
  exact Real.logb_rpow (by norm_num) (by norm_num)

theorem log2_rpow {x : ℝ} (hx : 0 < x) (y : ℝ) : log2 (x ^ y) = y * log2 x := by
  exact Real.logb_rpow_eq_mul_logb_of_pos hx

/-- `IsTildeO h g` asserts `h(n) = O(g(n) · polylog g(n))` as `n → ∞` (footnote 1 of
`arXiv:2112.04549`). -/
def IsTildeO (h g : ℕ → ℝ) : Prop :=
  ∃ k : ℕ, h =O[atTop] fun n ↦ g n * (log2 (g n)) ^ k

theorem isTildeO_iff {h g : ℕ → ℝ} :
    IsTildeO h g ↔ ∃ k : ℕ, h =O[atTop] fun n ↦ g n * (log2 (g n)) ^ k := by
  rfl

/-- `IsPolylog f` asserts `f(n) = O((log₂ n)^k)` for some `k : ℕ`. -/
def IsPolylog (f : ℕ → ℝ) : Prop :=
  ∃ k : ℕ, f =O[atTop] fun n ↦ (log2 n) ^ k

theorem isPolylog_iff {f : ℕ → ℝ} :
    IsPolylog f ↔ ∃ k : ℕ, f =O[atTop] fun n ↦ (log2 n) ^ k := by
  rfl

/-- `IsOmegaLog s` asserts `s(n) = ω(log₂ n)`, i.e., `s(n) / log₂ n → ∞`. -/
def IsOmegaLog (s : ℕ → ℕ) : Prop :=
  Tendsto (fun n ↦ (s n : ℝ) / log2 n) atTop atTop

theorem isOmegaLog_iff {s : ℕ → ℕ} :
    IsOmegaLog s ↔ Tendsto (fun n ↦ (s n : ℝ) / log2 n) atTop atTop := by
  rfl

/-! ### Query models (`Cslib.FreeM` and round-based parallel queries) -/

/-- Distance query functor: `.dist a b` queries the shortest-path distance `δ(a, b) : ℕ`. -/
inductive DistanceQuery (V : Type) : Type → Type where
  | dist (a b : V) : DistanceQuery V ℕ

/-- Lift a distance query into `Cslib.FreeM`. -/
@[expose] def DistanceQuery.ask {V : Type} (a b : V) : Cslib.FreeM (DistanceQuery V) ℕ :=
  Cslib.FreeM.lift (.dist a b)

/-- Interpret a simple graph `G` as a distance oracle returning `G.dist a b`. -/
@[expose] noncomputable def DistanceQuery.oracleOf {V : Type} (G : SimpleGraph V) :
    {ι : Type} → DistanceQuery V ι → ι
  | _, .dist a b => G.dist a b

@[simp]
theorem DistanceQuery.eval_ask {V : Type} (oracle : {ι : Type} → DistanceQuery V ι → ι) (a b : V) :
    (DistanceQuery.ask a b).eval oracle = oracle (.dist a b) :=
  rfl

@[simp]
theorem DistanceQuery.countQueries_ask {V : Type} (oracle : {ι : Type} → DistanceQuery V ι → ι)
    (a b : V) :
    (DistanceQuery.ask a b).countQueries oracle = 1 :=
  Cslib.FreeM.countQueries_lift oracle (.dist a b)

@[simp]
theorem DistanceQuery.oracleOf_dist {V : Type} (G : SimpleGraph V) (a b : V) :
    DistanceQuery.oracleOf G (.dist a b) = G.dist a b :=
  rfl

/-- All-distances query functor: `.allDist u` returns the entire distance vector `v ↦ δ(u, v)`. -/
inductive AllDistancesQuery (V : Type) : Type → Type where
  | allDist (u : V) : AllDistancesQuery V (V → ℕ)

/-- Lift an all-distances query into `Cslib.FreeM`. -/
@[expose] def AllDistancesQuery.ask {V : Type} (u : V) :
    Cslib.FreeM (AllDistancesQuery V) (V → ℕ) :=
  Cslib.FreeM.lift (.allDist u)

/-- Interpret a simple graph `G` as an all-distances oracle returning `G.dist u`. -/
@[expose] noncomputable def AllDistancesQuery.oracleOf {V : Type} (G : SimpleGraph V) :
    {ι : Type} → AllDistancesQuery V ι → ι
  | _, .allDist u => G.dist u

@[simp]
theorem AllDistancesQuery.eval_ask {V : Type} (oracle : {ι : Type} → AllDistancesQuery V ι → ι)
    (u : V) :
    (AllDistancesQuery.ask u).eval oracle = oracle (.allDist u) :=
  rfl

@[simp]
theorem AllDistancesQuery.countQueries_ask {V : Type}
    (oracle : {ι : Type} → AllDistancesQuery V ι → ι) (u : V) :
    (AllDistancesQuery.ask u).countQueries oracle = 1 :=
  Cslib.FreeM.countQueries_lift oracle (.allDist u)

@[simp]
theorem AllDistancesQuery.oracleOf_allDist {V : Type} (G : SimpleGraph V) (u : V) :
    AllDistancesQuery.oracleOf G (.allDist u) = G.dist u :=
  rfl

/-- Betweenness query functor: `.between u w v` asks whether `w` lies on a shortest path
between `u` and `v`. -/
inductive BetweennessQuery (V : Type) : Type → Type where
  | between (u w v : V) : BetweennessQuery V Bool

/-- Lift a betweenness query into `Cslib.FreeM`. -/
@[expose] def BetweennessQuery.ask {V : Type} (u w v : V) :
    Cslib.FreeM (BetweennessQuery V) Bool :=
  Cslib.FreeM.lift (.between u w v)

/-- Interpret a simple graph `G` as a betweenness oracle returning
`decide (G.dist u w + G.dist w v = G.dist u v)`. -/
@[expose] noncomputable def BetweennessQuery.oracleOf {V : Type} (G : SimpleGraph V) :
    {ι : Type} → BetweennessQuery V ι → ι
  | _, .between u w v => @decide (G.dist u w + G.dist w v = G.dist u v) (Classical.propDecidable _)

@[simp]
theorem BetweennessQuery.eval_ask {V : Type} (oracle : {ι : Type} → BetweennessQuery V ι → ι)
    (u w v : V) :
    (BetweennessQuery.ask u w v).eval oracle = oracle (.between u w v) :=
  rfl

@[simp]
theorem BetweennessQuery.countQueries_ask {V : Type}
    (oracle : {ι : Type} → BetweennessQuery V ι → ι) (u w v : V) :
    (BetweennessQuery.ask u w v).countQueries oracle = 1 :=
  Cslib.FreeM.countQueries_lift oracle (.between u w v)

@[simp]
theorem BetweennessQuery.oracleOf_between {V : Type} (G : SimpleGraph V) (u w v : V) :
    BetweennessQuery.oracleOf G (.between u w v) =
      @decide (G.dist u w + G.dist w v = G.dist u v) (Classical.propDecidable _) :=
  rfl

/-- A round-based parallel distance-query algorithm: each `.round qs cont` submits a batch `qs`
of vertex pairs simultaneously in one round and feeds only the corresponding list of oracle
answers to `cont`. -/
inductive ParallelDistAlgo (V α : Type) where
  | done (a : α) : ParallelDistAlgo V α
  | round (queries : List (V × V)) (cont : List ℕ → ParallelDistAlgo V α) :
      ParallelDistAlgo V α

/-- Output of a parallel distance-query algorithm against distance oracle `d`. -/
def ParallelDistAlgo.eval {V α : Type} (d : V → V → ℕ) : ParallelDistAlgo V α → α
  | .done a => a
  | .round qs cont => ParallelDistAlgo.eval d (cont (qs.map fun p ↦ d p.1 p.2))

/-- Number of parallel rounds executed against distance oracle `d`. -/
def ParallelDistAlgo.rounds {V α : Type} (d : V → V → ℕ) : ParallelDistAlgo V α → ℕ
  | .done _ => 0
  | .round qs cont => 1 + ParallelDistAlgo.rounds d (cont (qs.map fun p ↦ d p.1 p.2))

/-- Total number of distance queries issued across all rounds against distance oracle `d`. -/
def ParallelDistAlgo.totalQueries {V α : Type} (d : V → V → ℕ) : ParallelDistAlgo V α → ℕ
  | .done _ => 0
  | .round qs cont => qs.length + ParallelDistAlgo.totalQueries d (cont (qs.map fun p ↦ d p.1 p.2))

@[simp]
theorem ParallelDistAlgo.eval_done {V α : Type} (d : V → V → ℕ) (a : α) :
    (ParallelDistAlgo.done a).eval d = a := by
  rfl

@[simp]
theorem ParallelDistAlgo.eval_round {V α : Type} (d : V → V → ℕ) (qs : List (V × V))
    (cont : List ℕ → ParallelDistAlgo V α) :
    (ParallelDistAlgo.round qs cont).eval d = (cont (qs.map fun p ↦ d p.1 p.2)).eval d := by
  rfl

@[simp]
theorem ParallelDistAlgo.rounds_done {V α : Type} (d : V → V → ℕ) (a : α) :
    (ParallelDistAlgo.done a).rounds d = 0 := by
  rfl

@[simp]
theorem ParallelDistAlgo.rounds_round {V α : Type} (d : V → V → ℕ) (qs : List (V × V))
    (cont : List ℕ → ParallelDistAlgo V α) :
    (ParallelDistAlgo.round qs cont).rounds d =
      1 + (cont (qs.map fun p ↦ d p.1 p.2)).rounds d := by
  rfl

@[simp]
theorem ParallelDistAlgo.totalQueries_done {V α : Type} (d : V → V → ℕ) (a : α) :
    (ParallelDistAlgo.done a).totalQueries d = 0 := by
  rfl

@[simp]
theorem ParallelDistAlgo.totalQueries_round {V α : Type} (d : V → V → ℕ) (qs : List (V × V))
    (cont : List ℕ → ParallelDistAlgo V α) :
    (ParallelDistAlgo.round qs cont).totalQueries d =
      qs.length + (cont (qs.map fun p ↦ d p.1 p.2)).totalQueries d := by
  rfl

/-! ### Distinguishing relation, candidate edges, and bad pairs (`Section 2`) -/

section GraphDefs

variable {V : Type*}

/-- Vertex `u` *distinguishes* `a` and `b` in `G` if
`G.edist u a + 1 < G.edist u b` or `G.edist u b + 1 < G.edist u a`.
On connected graphs this is equivalent to `|δ(u, a) - δ(u, b)| > 1`; on disconnected graphs
it additionally satisfies the conventions of `main.tex:368` and `main.tex:438` (vertices outside
both components do not distinguish, while a vertex connected to exactly one of `a, b` does). -/
def Distinguishes (G : SimpleGraph V) (u a b : V) : Prop :=
  G.edist u a + 1 < G.edist u b ∨ G.edist u b + 1 < G.edist u a

theorem distinguishes_iff (G : SimpleGraph V) (u a b : V) :
    Distinguishes G u a b ↔ G.edist u a + 1 < G.edist u b ∨ G.edist u b + 1 < G.edist u a := by
  rfl

theorem distinguishes_comm (G : SimpleGraph V) (u a b : V) :
    Distinguishes G u a b ↔ Distinguishes G u b a :=
  or_comm

theorem distinguishes_symm {G : SimpleGraph V} {u a b : V} (h : Distinguishes G u a b) :
    Distinguishes G u b a :=
  (distinguishes_comm G u a b).mp h

theorem not_distinguishes_self (G : SimpleGraph V) (u a : V) :
    ¬ Distinguishes G u a a := by
  rintro (h | h) <;> exact absurd (lt_of_le_of_lt le_self_add h) (lt_irrefl _)

/-- On a connected graph, `Distinguishes G u a b` holds iff one distance exceeds the other by at
least `2`. -/
theorem distinguishes_iff_dist_add_two_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    (u a b : V) :
    Distinguishes G u a b ↔ G.dist u a + 2 ≤ G.dist u b ∨ G.dist u b + 2 ≤ G.dist u a := by
  unfold Distinguishes
  rw [← (hconn u a).coe_dist_eq_edist, ← (hconn u b).coe_dist_eq_edist]
  norm_cast

/-- On a connected graph, `Distinguishes G u a b` is equivalent to `|δ(u, a) - δ(u, b)| > 1`. -/
theorem distinguishes_iff_dist_of_connected {G : SimpleGraph V} (hconn : G.Connected) (u a b : V) :
    Distinguishes G u a b ↔ 1 < Int.natAbs ((G.dist u a : ℤ) - (G.dist u b : ℤ)) := by
  rw [distinguishes_iff_dist_add_two_of_connected hconn]
  have hab : (G.dist u a : ℤ) - (G.dist u b : ℤ) =
      ((G.dist u a : ℤ) - (G.dist u b : ℤ)) := rfl
  rcases le_total (G.dist u a) (G.dist u b) with hle | hle
  · have hsub : Int.natAbs ((G.dist u a : ℤ) - (G.dist u b : ℤ)) = G.dist u b - G.dist u a := by
      have : (G.dist u a : ℤ) - (G.dist u b : ℤ) = -((G.dist u b - G.dist u a : ℕ) : ℤ) := by
        omega
      rw [this, Int.natAbs_neg, Int.natAbs_natCast]
    rw [hsub]
    omega
  · have hsub : Int.natAbs ((G.dist u a : ℤ) - (G.dist u b : ℤ)) = G.dist u a - G.dist u b := by
      have : (G.dist u a : ℤ) - (G.dist u b : ℤ) = ((G.dist u a - G.dist u b : ℕ) : ℤ) := by
        omega
      rw [this, Int.natAbs_natCast]
    rw [hsub]
    omega

/-- Adjacent vertices are never distinguished by any vertex `u`. -/
theorem not_distinguishes_of_adj {G : SimpleGraph V} {a b : V} (hab : G.Adj a b) (u : V) :
    ¬ Distinguishes G u a b := by
  rintro (h | h)
  · have hle : G.edist u b ≤ G.edist u a + 1 := by
      rw [SimpleGraph.edist_comm (u := u), SimpleGraph.edist_comm (u := u) (v := a)]
      exact hab.symm.edist_le_edist_add_one u
    exact not_lt_of_ge hle h
  · have hle : G.edist u a ≤ G.edist u b + 1 := by
      rw [SimpleGraph.edist_comm (u := u), SimpleGraph.edist_comm (u := u) (v := b)]
      exact hab.edist_le_edist_add_one u
    exact not_lt_of_ge hle h

/-- If `G.edist a b ≥ 2`, then `a` distinguishes `a` and `b`. -/
theorem distinguishes_self_left_of_two_le_edist {G : SimpleGraph V} {a b : V}
    (h : 2 ≤ G.edist a b) : Distinguishes G a a b := by
  left
  rw [SimpleGraph.edist_self, zero_add]
  exact lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) h

/-- The set `D(a, b)` of vertices distinguishing `a` and `b`. -/
noncomputable def distinguishers [Fintype V] (G : SimpleGraph V) (a b : V) : Finset V := by
  classical
  exact Finset.univ.filter fun u ↦ Distinguishes G u a b

theorem mem_distinguishers [Fintype V] {G : SimpleGraph V} {u a b : V} :
    u ∈ distinguishers G a b ↔ Distinguishes G u a b := by
  classical
  simp [distinguishers]

theorem distinguishers_comm [Fintype V] (G : SimpleGraph V) (a b : V) :
    distinguishers G a b = distinguishers G b a := by
  ext u
  simp [mem_distinguishers, distinguishes_comm]

/-- Non-diagonal unordered pairs `{a, b} ⊆ V` with `a ≠ b`. -/
noncomputable def vertexPairs (V : Type*) [Fintype V] : Finset (Sym2 V) := by
  classical
  exact Finset.univ.filter fun e ↦ ¬ e.IsDiag

theorem mem_vertexPairs [Fintype V] {e : Sym2 V} :
    e ∈ vertexPairs V ↔ ¬ e.IsDiag := by
  classical
  simp [vertexPairs]

theorem card_vertexPairs [Fintype V] :
    (vertexPairs V).card = (Fintype.card V).choose 2 := by
  classical
  let mkSym : V × V → Sym2 V := fun p ↦ s(p.1, p.2)
  have h : (vertexPairs V).card = ((Finset.univ : Finset V).offDiag.image mkSym).card := by
    congr 1
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_vertexPairs, Sym2.mk_isDiag_iff, Finset.mem_image,
        Finset.mem_offDiag, Finset.mem_univ, true_and, Prod.exists, mkSym, Sym2.eq,
        Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
      exact ⟨fun hne ↦ ⟨a, b, hne, Or.inl ⟨rfl, rfl⟩⟩,
        fun ⟨x, y, hxy, h⟩ ↦ h.elim (fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ hxy)
          (fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ hxy.symm)⟩
  rw [h]
  have h2 : 2 * ((Finset.univ : Finset V).offDiag.image mkSym).card =
      (Finset.univ : Finset V).offDiag.card := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const, Finset.card_eq_sum_ones,
      ← Finset.sum_fiberwise_of_maps_to (g := mkSym)
        (fun p hp ↦ Finset.mem_image_of_mem _ hp)]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hfib : (Finset.univ : Finset V).offDiag.filter (fun q : V × V ↦ mkSym q = mkSym p) =
        {(p.1, p.2), (p.2, p.1)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and, mkSym,
        Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.elim (fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ hpne)
        (fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ hpne.symm), h⟩⟩
    rw [Finset.sum_const, smul_eq_mul, mul_one, hfib, Finset.card_pair]
    intro heq
    exact hpne (Prod.mk.inj heq).1
  rw [Finset.offDiag_card, Finset.card_univ] at h2
  have hchoose := Nat.choose_two_right (Fintype.card V)
  have hmul : 2 * (Fintype.card V).choose 2 = Fintype.card V * (Fintype.card V - 1) := by
    rw [hchoose, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
  have hsq : Fintype.card V * Fintype.card V - Fintype.card V =
      Fintype.card V * (Fintype.card V - 1) := by
    cases hcard : Fintype.card V with
    | zero => simp
    | succ k => simp [Nat.mul_succ]
  omega

/-- Candidate edge set `\hat E` built from sample `S : Fin s → V`: all vertex pairs `{a, b}`
not distinguished by any vertex `S i`. -/
noncomputable def candidateEdges [Fintype V] (G : SimpleGraph V) {s : ℕ} (S : Fin s → V) :
    Finset (Sym2 V) := by
  classical
  exact (vertexPairs V).filter fun e ↦
    Sym2.lift ⟨fun a b ↦ ∀ i : Fin s, ¬ Distinguishes G (S i) a b,
      fun a b ↦ propext (forall_congr' fun i ↦ not_congr (distinguishes_comm G (S i) a b))⟩ e

theorem mem_candidateEdges_mk [Fintype V] {G : SimpleGraph V} {s : ℕ} {S : Fin s → V}
    {a b : V} :
    s(a, b) ∈ candidateEdges G S ↔ a ≠ b ∧ ∀ i : Fin s, ¬ Distinguishes G (S i) a b := by
  classical
  simp [candidateEdges, mem_vertexPairs]

/-- **Fact 1**: every true edge of `G` belongs to the candidate edge set
`\hat E`. -/
theorem edgeFinset_subset_candidateEdges [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : ℕ} (S : Fin s → V) :
    G.edgeFinset ⊆ candidateEdges G S := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    rw [mem_candidateEdges_mk]
    exact ⟨he.ne, fun i ↦ not_distinguishes_of_adj he (S i)⟩

/-- Pair `{a, b}` has `δ(a, b) ≥ 2` and `|D(a, b)| ≤ τ`. -/
def IsBadPairWith [Fintype V] (G : SimpleGraph V) (τ : ℝ) (e : Sym2 V) : Prop :=
  ¬ e.IsDiag ∧
    Sym2.lift ⟨fun a b ↦ 2 ≤ G.edist a b ∧ ((distinguishers G a b).card : ℝ) ≤ τ,
      fun a b ↦ propext (by dsimp only; rw [SimpleGraph.edist_comm, distinguishers_comm])⟩ e

/-- The set `B` of vertex pairs `{a, b}` with `δ(a, b) ≥ 2` and `|D(a, b)| ≤ 3 n (log₂ n) / s`. -/
noncomputable def badPairs [Fintype V] (G : SimpleGraph V) (s : ℕ) : Finset (Sym2 V) := by
  classical
  exact (vertexPairs V).filter fun e ↦
    IsBadPairWith G (3 * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ)) e

theorem mem_badPairs_mk [Fintype V] {G : SimpleGraph V} {s : ℕ} {a b : V} :
    s(a, b) ∈ badPairs G s ↔
      a ≠ b ∧ 2 ≤ G.edist a b ∧
        ((distinguishers G a b).card : ℝ) ≤
          3 * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ) := by
  classical
  dsimp only [badPairs]
  rw [Finset.mem_filter, mem_vertexPairs, IsBadPairWith, Sym2.mk_isDiag_iff, Sym2.lift_mk]
  exact ⟨fun ⟨hne, _, h⟩ ↦ ⟨hne, h⟩, fun ⟨hne, h⟩ ↦ ⟨hne, hne, h⟩⟩

/-- Resolving set, delegating directly to
`SimpleGraph.IsMetricGenerator` in `PaperLib.Combinatorics.SimpleGraph.MetricDimension`. -/
abbrev IsResolvingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsMetricGenerator S

/-- Metric dimension, delegating directly to
`SimpleGraph.metricDim` in `PaperLib.Combinatorics.SimpleGraph.MetricDimension`. -/
noncomputable abbrev metricDimension (G : SimpleGraph V) : ℕ :=
  G.metricDim

end GraphDefs

/-! ### Algorithm 1 (`SIMPLE`) in sequential `FreeM` and 2-round parallel form -/

section SimpleAlgorithm

/-- Ordered list of all pairs `(a, b) : Fin n × Fin n` with `a < b`. -/
def orderedPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun a ↦
    ((List.finRange n).filter fun b ↦ a < b).map fun b ↦ (a, b)

private theorem nodup_orderedPairs (n : ℕ) : (orderedPairs n).Nodup := by
  unfold orderedPairs
  rw [List.nodup_flatMap]
  refine ⟨fun a _ ↦ ?_, ?_⟩
  · exact ((List.nodup_finRange n).filter _).map fun _ _ h ↦ (Prod.mk.inj h).2
  · exact (List.nodup_finRange n).imp_of_mem fun {a₁ a₂} _ _ hne p hp₁ hp₂ ↦ by
      simp only [List.mem_map, List.mem_filter] at hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := hp₁
      obtain ⟨_, _, heq⟩ := hp₂
      exact hne (Prod.mk.inj heq).1.symm

private theorem mem_orderedPairs {n : ℕ} {p : Fin n × Fin n} :
    p ∈ orderedPairs n ↔ p.1 < p.2 := by
  rcases p with ⟨a, b⟩
  simp [orderedPairs]

/-- Candidate pair list computed purely from the stage-1 distance table `d : Fin s → Fin n → ℕ`. -/
def candidatePairList (n s : ℕ) (d : Fin s → Fin n → ℕ) : List (Fin n × Fin n) :=
  (orderedPairs n).filter fun p ↦
    decide (∀ i : Fin s, Int.natAbs ((d i p.1 : ℤ) - (d i p.2 : ℤ)) ≤ 1)

theorem nodup_candidatePairList (n s : ℕ) (d : Fin s → Fin n → ℕ) :
    (candidatePairList n s d).Nodup :=
  (nodup_orderedPairs n).filter _

theorem mem_candidatePairList {n s : ℕ} {d : Fin s → Fin n → ℕ} {a b : Fin n} :
    (a, b) ∈ candidatePairList n s d ↔
      a < b ∧ ∀ i : Fin s, Int.natAbs ((d i a : ℤ) - (d i b : ℤ)) ≤ 1 := by
  simp [candidatePairList, mem_orderedPairs]

/-- Convert a list of `(a, b)` pairs with `a < b` into a `Finset (Sym2 (Fin n))`. -/
def pairsToSym2Finset {n : ℕ} (l : List (Fin n × Fin n)) : Finset (Sym2 (Fin n)) :=
  (l.map fun p ↦ s(p.1, p.2)).toFinset

theorem mem_pairsToSym2Finset {n : ℕ} {l : List (Fin n × Fin n)} {e : Sym2 (Fin n)} :
    e ∈ pairsToSym2Finset l ↔ ∃ p ∈ l, s(p.1, p.2) = e := by
  simp [pairsToSym2Finset]

private theorem sym2_injOn_lt {n : ℕ} {p q : Fin n × Fin n} (hp : p.1 < p.2) (hq : q.1 < q.2)
    (heq : s(p.1, p.2) = s(q.1, q.2)) : p = q := by
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · exfalso
    rw [h1, h2] at hp
    exact lt_asymm hp hq

private theorem natAbs_sub_comm_le_one (x y : ℕ) :
    Int.natAbs ((x : ℤ) - (y : ℤ)) ≤ 1 ↔ Int.natAbs ((y : ℤ) - (x : ℤ)) ≤ 1 := by
  rw [← Int.natAbs_neg ((x : ℤ) - (y : ℤ)), neg_sub]

theorem pairsToSym2Finset_candidatePairList_eq {n s : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (S : Fin s → Fin n) :
    pairsToSym2Finset (candidatePairList n s fun i v ↦ G.dist (S i) v) = candidateEdges G S := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [pairsToSym2Finset, List.mem_toFinset, List.mem_map, Prod.exists,
      mem_candidateEdges_mk, distinguishes_iff_dist_of_connected hconn, not_lt]
    constructor
    · rintro ⟨x, y, hxy, heq⟩
      obtain ⟨hlt, hdist⟩ := mem_candidatePairList.mp hxy
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hlt.ne, hdist⟩
      · exact ⟨hlt.ne', fun i ↦ (natAbs_sub_comm_le_one _ _).mp (hdist i)⟩
    · rintro ⟨hne, hdist⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨a, b, mem_candidatePairList.mpr ⟨hlt, hdist⟩, rfl⟩
      · exact ⟨b, a, mem_candidatePairList.mpr ⟨hgt, fun i ↦
          (natAbs_sub_comm_le_one _ _).mp (hdist i)⟩, Sym2.eq_swap⟩

theorem card_candidatePairList_eq_card_candidateEdges {n s : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (S : Fin s → Fin n) :
    (candidatePairList n s fun i v ↦ G.dist (S i) v).length =
      (candidateEdges G S).card := by
  let l := candidatePairList n s fun i v ↦ G.dist (S i) v
  have hnodup : (l.map fun p ↦ s(p.1, p.2)).Nodup := by
    refine (nodup_candidatePairList n s _).map_on fun p hp q hq heq ↦ ?_
    exact sym2_injOn_lt (mem_candidatePairList.mp hp).1 (mem_candidatePairList.mp hq).1 heq
  rw [← pairsToSym2Finset_candidatePairList_eq hconn S, pairsToSym2Finset,
    List.toFinset_card_of_nodup hnodup, List.length_map]

/-- **Algorithm 1 (`SIMPLE`)** in the sequential distance query model
`Cslib.FreeM (DistanceQuery (Fin n))`, parameterized by the sampled vertices `S : Fin s → Fin n`.
Stage 1 queries `(S i, v)` for every `i : Fin s` and `v : Fin n` (`n * s` queries).
Stage 2 queries `(a, b)` for every `{a, b} ∈ \hat E` (`|\hat E|` queries) and returns all pairs
at distance `1`. -/
def simpleAlgo (n s : ℕ) (S : Fin s → Fin n) :
    Cslib.FreeM (DistanceQuery (Fin n)) (Finset (Sym2 (Fin n))) := do
  let d ← Cslib.FreeM.tabulate s fun i ↦
    Cslib.FreeM.tabulate n fun v ↦ DistanceQuery.ask (S i) v
  let cand := candidatePairList n s d
  let dists ← cand.mapM fun p ↦ DistanceQuery.ask p.1 p.2
  return pairsToSym2Finset
    ((cand.zip dists).filterMap fun pd ↦ if pd.2 = 1 then some pd.1 else none)

theorem filterMap_zip_map {α β : Type*} (l : List α) (f : α → β) (p : β → Bool) :
    ((l.zip (l.map f)).filterMap fun x ↦ if p x.2 then some x.1 else none) =
      l.filter fun a ↦ p (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.filterMap_cons, List.filter_cons]
    cases hp : p (f a) <;> simp [ih]

/-- **Lemma 1, Part 1**: for every connected graph `G` on `Fin n` and every
sample `S : Fin s → Fin n`, `simpleAlgo` reconstructs `G.edgeFinset` exactly. -/
theorem simpleAlgo_eval_eq {n s : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (S : Fin s → Fin n) :
    (simpleAlgo n s S).eval (DistanceQuery.oracleOf G) = G.edgeFinset := by
  simp only [simpleAlgo, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_tabulate,
    DistanceQuery.eval_ask, DistanceQuery.oracleOf_dist, Cslib.FreeM.eval_mapM,
    Cslib.FreeM.eval_pure]
  have hfm :
      (((candidatePairList n s fun i v ↦ G.dist (S i) v).zip
        ((candidatePairList n s fun i v ↦ G.dist (S i) v).map fun p ↦ G.dist p.1 p.2)).filterMap
          fun pd ↦ if pd.2 = 1 then some pd.1 else none) =
        (candidatePairList n s fun i v ↦ G.dist (S i) v).filter fun p ↦
          decide (G.dist p.1 p.2 = 1) := by
    simpa using filterMap_zip_map (candidatePairList n s fun i v ↦ G.dist (S i) v)
      (fun p ↦ G.dist p.1 p.2) (fun d ↦ decide (d = 1))
  rw [hfm]
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [pairsToSym2Finset, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq, Prod.exists, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      mem_candidatePairList]
    constructor
    · rintro ⟨x, y, ⟨_, hdist1⟩, heq⟩
      have hadj : G.Adj x y := SimpleGraph.dist_eq_one_iff_adj.mp hdist1
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    · intro hadj
      have hnd : ∀ i : Fin s, Int.natAbs ((G.dist (S i) a : ℤ) - (G.dist (S i) b : ℤ)) ≤ 1 := by
        intro i
        have h := not_distinguishes_of_adj hadj (S i)
        rw [distinguishes_iff_dist_of_connected hconn] at h
        omega
      rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
      · exact ⟨a, b, ⟨⟨hlt, hnd⟩, SimpleGraph.dist_eq_one_iff_adj.mpr hadj⟩, rfl⟩
      · exact ⟨b, a, ⟨⟨hgt, fun i ↦ (natAbs_sub_comm_le_one _ _).mp (hnd i)⟩,
          SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm⟩, Sym2.eq_swap⟩

/-- **Lemma 1, Part 2**: the number of distance queries used by `simpleAlgo`
equals `n * s + |\hat E|`. -/
theorem simpleAlgo_countQueries_eq {n s : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (S : Fin s → Fin n) :
    (simpleAlgo n s S).countQueries (DistanceQuery.oracleOf G) =
      n * s + (candidateEdges G S).card := by
  simp only [simpleAlgo, Cslib.FreeM.countQueries_eq_cost_one, Cslib.FreeM.cost_bind,
    Cslib.FreeM.eval_tabulate, Cslib.FreeM.cost_tabulate, Cslib.FreeM.cost_mapM,
    Cslib.FreeM.cost_pure, add_zero, DistanceQuery.eval_ask, DistanceQuery.oracleOf_dist]
  have h1 : ∀ i : Fin s, ∀ v : Fin n,
      (DistanceQuery.ask (S i) v).cost (DistanceQuery.oracleOf G) (fun _ ↦ 1) = 1 :=
    fun i v ↦ Cslib.FreeM.countQueries_lift _ _
  have h2 : ∀ p : Fin n × Fin n,
      (DistanceQuery.ask p.1 p.2).cost (DistanceQuery.oracleOf G) (fun _ ↦ 1) = 1 :=
    fun p ↦ Cslib.FreeM.countQueries_lift _ _
  simp only [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    List.map_const', List.sum_replicate]
  rw [mul_comm, card_candidatePairList_eq_card_candidateEdges hconn S]

/-- **Algorithm 1 (`SIMPLE`) in the 2-round parallel distance query model**:
Round 1 queries all pairs `(S i, v)` in parallel; Round 2 queries all pairs in `\hat E` in
parallel. -/
def simpleParallelAlgo (n s : ℕ) (S : Fin s → Fin n) :
    ParallelDistAlgo (Fin n) (Finset (Sym2 (Fin n))) :=
  let stage1 := (List.finRange s).flatMap fun i ↦ (List.finRange n).map fun v ↦ (S i, v)
  .round stage1 fun ans1 ↦
    let d : Fin s → Fin n → ℕ := fun i v ↦ ans1.getD (i.1 * n + v.1) 0
    let cand := candidatePairList n s d
    .round cand fun ans2 ↦
      .done (pairsToSym2Finset
        ((cand.zip ans2).filterMap fun pd ↦ if pd.2 = 1 then some pd.1 else none))

theorem getD_stage1_map {n s : ℕ} (S : Fin s → Fin n) (f : Fin n → Fin n → ℕ)
    (i : Fin s) (v : Fin n) :
    (((List.finRange s).flatMap fun j ↦ (List.finRange n).map fun u ↦ (S j, u)).map
      fun p ↦ f p.1 p.2).getD (i.1 * n + v.1) 0 = f (S i) v := by
  have hmap : (((List.finRange s).flatMap fun j ↦ (List.finRange n).map fun u ↦ (S j, u)).map
      fun p ↦ f p.1 p.2) =
      (List.finRange s).flatMap fun j ↦ (List.finRange n).map fun u ↦ f (S j) u := by
    rw [List.map_flatMap]
    congr 1
    funext j
    rw [List.map_map]
    rfl
  rw [hmap]
  have hget : ∀ (k : ℕ) (l : List (Fin s)) (hk : k < l.length) (v : Fin n),
      (l.flatMap fun j ↦ (List.finRange n).map fun u ↦ f (S j) u).getD (k * n + v.1) 0 =
        f (S l[k]) v := by
    intro k
    induction k with
    | zero =>
      intro l hk v
      cases l with
      | nil => simp at hk
      | cons a l =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [v.2])]
        simp [v.2]
    | succ k ih =>
      intro l hk v
      cases l with
      | nil => simp at hk
      | cons a l =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        have hlt : n ≤ (k + 1) * n + v.1 := by
          calc n = 1 * n := (one_mul n).symm
            _ ≤ (k + 1) * n := Nat.mul_le_mul_right n (Nat.succ_le_succ (Nat.zero_le k))
            _ ≤ (k + 1) * n + v.1 := Nat.le_add_right _ _
        have hlen_a : ((List.finRange n).map fun u ↦ f (S a) u).length = n := by simp
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen_a]
        have hsub : (k + 1) * n + v.1 - n = k * n + v.1 := by
          rw [Nat.add_mul, one_mul]
          omega
        rw [hsub, ← List.getD_eq_getElem?_getD]
        exact ih l (by simpa using hk) v
  have h := hget i.1 (List.finRange s) (by simp [i.2]) v
  simpa using h

/-- **Lemma 1, Part 3**: `simpleParallelAlgo` reconstructs `G.edgeFinset`
in exactly `2` parallel rounds using `n * s + |\hat E|` total distance queries. -/
theorem simpleParallelAlgo_spec {n s : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (S : Fin s → Fin n) :
    (simpleParallelAlgo n s S).eval G.dist = G.edgeFinset ∧
      (simpleParallelAlgo n s S).rounds G.dist = 2 ∧
      (simpleParallelAlgo n s S).totalQueries G.dist = n * s + (candidateEdges G S).card := by
  have hd : (fun (i : Fin s) (v : Fin n) ↦
      (((List.finRange s).flatMap fun j ↦ (List.finRange n).map fun u ↦ (S j, u)).map
        fun p ↦ G.dist p.1 p.2).getD (i.1 * n + v.1) 0) =
      fun i v ↦ G.dist (S i) v := by
    funext i v
    exact getD_stage1_map S G.dist i v
  refine ⟨?_, ?_, ?_⟩
  · simp only [simpleParallelAlgo, ParallelDistAlgo.eval]
    rw [hd]
    have hfm :
        (((candidatePairList n s fun i v ↦ G.dist (S i) v).zip
          ((candidatePairList n s fun i v ↦ G.dist (S i) v).map fun p ↦ G.dist p.1 p.2)).filterMap
            fun pd ↦ if pd.2 = 1 then some pd.1 else none) =
          (candidatePairList n s fun i v ↦ G.dist (S i) v).filter fun p ↦
            decide (G.dist p.1 p.2 = 1) := by
      simpa using filterMap_zip_map (candidatePairList n s fun i v ↦ G.dist (S i) v)
        (fun p ↦ G.dist p.1 p.2) (fun d ↦ decide (d = 1))
    rw [hfm]
    have hsame := simpleAlgo_eval_eq hconn S
    simp only [simpleAlgo, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_tabulate,
      DistanceQuery.eval_ask, DistanceQuery.oracleOf_dist, Cslib.FreeM.eval_mapM,
      Cslib.FreeM.eval_pure] at hsame
    rw [← hsame, ← hfm]
  · simp [simpleParallelAlgo, ParallelDistAlgo.rounds]
  · simp only [simpleParallelAlgo, ParallelDistAlgo.totalQueries, add_zero]
    rw [hd, card_candidatePairList_eq_card_candidateEdges hconn S]
    have hlen : ((List.finRange s).flatMap fun i ↦ (List.finRange n).map fun v ↦ (S i, v)).length =
        n * s := by
      rw [List.length_flatMap]
      simp [List.map_const', mul_comm]
    rw [hlen]

/-! ### Lemma 2: Expectation of `|\hat E \ E|` -/

/-- Exact probability under i.i.d. uniform `S : Fin s → V` that a pair `{a, b}` avoids `D(a, b)`. -/
theorem prob_candidateEdges_eq {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (s : ℕ) {a b : V} (hab : a ≠ b) :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin s → V)).toOuterMeasure
      {S | s(a, b) ∈ candidateEdges G S}).toReal =
        (1 - ((distinguishers G a b).card : ℝ) / (Fintype.card V : ℝ)) ^ s := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  let A : Finset V := (distinguishers G a b)ᶜ
  have hfilt : (Finset.univ.filter fun S : Fin s → V ↦ s(a, b) ∈ candidateEdges G S) =
      Fintype.piFinset fun _ : Fin s ↦ A := by
    ext S
    simp [A, mem_candidateEdges_mk, hab, mem_distinguishers]
  simp only [Set.mem_ofPred_eq]
  rw [hfilt, Fintype.card_piFinset, Fintype.card_fun, Fintype.card_fin]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
  rw [← div_pow]
  congr 1
  have hcardA : (A.card : ℝ) = (Fintype.card V : ℝ) - ((distinguishers G a b).card : ℝ) := by
    have h := Finset.card_compl (distinguishers G a b)
    have hle : (distinguishers G a b).card ≤ Fintype.card V := Finset.card_le_univ _
    have hcast : ((A.card : ℕ) : ℝ) = ((Fintype.card V - (distinguishers G a b).card : ℕ) : ℝ) := by
      rw [h]
    rw [hcast, Nat.cast_sub hle]
  have hpos : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hcardA, sub_div, div_self hpos]

/-- Quantitative form of **Lemma 2**: for any connected graph `G` on `n ≥ 1`
vertices and any integer `s ≥ 1`,
`E_S[|\hat E \ E|] ≤ |B| + (n.choose 2) * exp(-3 * log n / log 2)`. -/
theorem expect_candidateEdges_sdiff_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) {s : ℕ} (hs : 1 ≤ s) :
    (∑ S : Fin s → V, ((Cslib.Probability.PMF.uniformOfFintype (Fin s → V) S).toReal *
      ((candidateEdges G S \ G.edgeFinset).card : ℝ))) ≤
      ((badPairs G s).card : ℝ) +
        ((Fintype.card V).choose 2 : ℝ) *
          Real.exp (-3 * Real.log (Fintype.card V) / Real.log 2) := by
  classical
  set n := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hpt : ∀ S : Fin s → V,
      ((candidateEdges G S \ G.edgeFinset).card : ℝ) ≤
        ((badPairs G s).card : ℝ) +
          (((candidateEdges G S \ G.edgeFinset) \ badPairs G s).card : ℝ) := by
    intro S
    have hsub : candidateEdges G S \ G.edgeFinset ⊆
        badPairs G s ∪ ((candidateEdges G S \ G.edgeFinset) \ badPairs G s) := by
      intro e he
      by_cases hb : e ∈ badPairs G s
      · exact Finset.mem_union_left _ hb
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he, hb⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hsum_le :
      (∑ S : Fin s → V, ((Cslib.Probability.PMF.uniformOfFintype (Fin s → V) S).toReal *
        ((candidateEdges G S \ G.edgeFinset).card : ℝ))) ≤
      ((badPairs G s).card : ℝ) +
        (∑ S : Fin s → V, ((Cslib.Probability.PMF.uniformOfFintype (Fin s → V) S).toReal *
          (((candidateEdges G S \ G.edgeFinset) \ badPairs G s).card : ℝ))) := by
    simpa [one_mul] using Cslib.Probability.PMF.sum_le_affine
      (Cslib.Probability.PMF.uniformOfFintype (Fin s → V)) (a := ((badPairs G s).card : ℝ)) (b := 1)
      (fun S ↦ by simpa only [one_mul] using hpt S)
  refine hsum_le.trans (add_le_add le_rfl ?_)
  have hexp :
      (∑ S : Fin s → V, ((Cslib.Probability.PMF.uniformOfFintype (Fin s → V) S).toReal *
        (((candidateEdges G S \ G.edgeFinset) \ badPairs G s).card : ℝ))) =
      ∑ e ∈ vertexPairs V \ badPairs G s,
        ((Cslib.Probability.PMF.uniformOfFintype (Fin s → V)).toOuterMeasure
          {S | e ∈ candidateEdges G S \ G.edgeFinset}).toReal := by
    have hcard_sum : ∀ S : Fin s → V,
        (((candidateEdges G S \ G.edgeFinset) \ badPairs G s).card : ℝ) =
          ∑ e ∈ vertexPairs V \ badPairs G s,
            if e ∈ candidateEdges G S \ G.edgeFinset then (1 : ℝ) else 0 := by
      intro S
      rw [Finset.sum_boole, Nat.cast_inj]
      congr 1
      ext e
      simp only [Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hcand, hne⟩, hnb⟩
        have hvp : e ∈ vertexPairs V := (Finset.mem_filter.mp hcand).1
        exact ⟨⟨hvp, hnb⟩, hcand, hne⟩
      · rintro ⟨⟨_, hnb⟩, hcand, hne⟩
        exact ⟨⟨hcand, hne⟩, hnb⟩
    simp_rw [hcard_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Set.mem_ofPred_eq]
    rw [← Finset.mul_sum, Finset.sum_boole, div_eq_mul_inv, mul_comm]
  rw [hexp]
  have hpair : ∀ e ∈ vertexPairs V \ badPairs G s,
      ((Cslib.Probability.PMF.uniformOfFintype (Fin s → V)).toOuterMeasure
        {S | e ∈ candidateEdges G S \ G.edgeFinset}).toReal ≤
        Real.exp (-3 * Real.log (n : ℝ) / Real.log 2) := by
    intro e he
    obtain ⟨hvp, hnb⟩ := Finset.mem_sdiff.mp he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa [mem_vertexPairs] using hvp
      by_cases hadj : G.Adj a b
      · have hmem : s(a, b) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
        rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
        have hemp : (Finset.univ.filter fun S : Fin s → V ↦
            S ∈ {S | s(a, b) ∈ candidateEdges G S \ G.edgeFinset}) = ∅ := by
          ext S
          simp [hmem]
        rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
        exact (Real.exp_pos _).le
      · have hdist2 : 2 ≤ G.edist a b := by
          rw [← (hconn a b).coe_dist_eq_edist]
          have hne0 : G.dist a b ≠ 0 := by
            intro h0
            exact hab ((hconn a b).dist_eq_zero_iff.mp h0)
          have hne1 : G.dist a b ≠ 1 := by
            intro h1
            exact hadj (SimpleGraph.dist_eq_one_iff_adj.mp h1)
          exact_mod_cast (by omega : 2 ≤ G.dist a b)
        have hD_gt : 3 * (n : ℝ) * log2 (n : ℝ) / (s : ℝ) <
            ((distinguishers G a b).card : ℝ) := by
          rw [mem_badPairs_mk] at hnb
          push Not at hnb
          exact hnb hab hdist2
        have hmono :
            ((Cslib.Probability.PMF.uniformOfFintype (Fin s → V)).toOuterMeasure
              {S | s(a, b) ∈ candidateEdges G S \ G.edgeFinset}).toReal ≤
            ((Cslib.Probability.PMF.uniformOfFintype (Fin s → V)).toOuterMeasure
              {S | s(a, b) ∈ candidateEdges G S}).toReal := by
          rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
            Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
          gcongr
          intro S hS
          exact (Finset.mem_sdiff.mp hS).1
        rw [prob_candidateEdges_eq G s hab] at hmono
        refine hmono.trans ?_
        have hp_le1 : ((distinguishers G a b).card : ℝ) / (n : ℝ) ≤ 1 := by
          rw [div_le_one hn_pos]
          exact_mod_cast Finset.card_le_univ _
        have hnonneg : 0 ≤ 1 - ((distinguishers G a b).card : ℝ) / (n : ℝ) := sub_nonneg.mpr hp_le1
        have h1 : 1 - ((distinguishers G a b).card : ℝ) / (n : ℝ) ≤
            Real.exp (-(((distinguishers G a b).card : ℝ) / (n : ℝ))) := by
          linarith [Real.add_one_le_exp (-(((distinguishers G a b).card : ℝ) / (n : ℝ)))]
        calc (1 - ((distinguishers G a b).card : ℝ) / (n : ℝ)) ^ s
            ≤ (Real.exp (-(((distinguishers G a b).card : ℝ) / (n : ℝ)))) ^ s :=
              pow_le_pow_left₀ hnonneg h1 s
          _ = Real.exp ((s : ℝ) * (-(((distinguishers G a b).card : ℝ) / (n : ℝ)))) := by
              rw [← Real.exp_nat_mul]
          _ ≤ Real.exp (-3 * Real.log (n : ℝ) / Real.log 2) := by
              apply Real.exp_le_exp.mpr
              have hdiv : 3 * log2 (n : ℝ) / (s : ℝ) <
                  ((distinguishers G a b).card : ℝ) / (n : ℝ) := by
                have hlt := div_lt_div_of_pos_right hD_gt hn_pos
                have heq : 3 * (n : ℝ) * log2 (n : ℝ) / (s : ℝ) / (n : ℝ) =
                    3 * log2 (n : ℝ) / (s : ℝ) := by
                  field_simp
                rwa [heq] at hlt
              have hmul := mul_lt_mul_of_pos_left hdiv hs_pos
              have hsimp : (s : ℝ) * (3 * log2 (n : ℝ) / (s : ℝ)) =
                  3 * Real.log (n : ℝ) / Real.log 2 := by
                unfold log2 Real.logb
                field_simp
              rw [mul_neg, neg_mul, neg_div]
              linarith
  calc ∑ e ∈ vertexPairs V \ badPairs G s,
        ((Cslib.Probability.PMF.uniformOfFintype (Fin s → V)).toOuterMeasure
          {S | e ∈ candidateEdges G S \ G.edgeFinset}).toReal
      ≤ ∑ _e ∈ vertexPairs V \ badPairs G s,
          Real.exp (-3 * Real.log (n : ℝ) / Real.log 2) := Finset.sum_le_sum hpair
    _ = ((vertexPairs V \ badPairs G s).card : ℝ) *
          Real.exp (-3 * Real.log (n : ℝ) / Real.log 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Fintype.card V).choose 2 : ℝ) *
          Real.exp (-3 * Real.log (n : ℝ) / Real.log 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rw [← card_vertexPairs]
        exact_mod_cast Finset.card_le_card Finset.sdiff_subset

/-- The error term in `expect_candidateEdges_sdiff_le` is bounded by `1 / (2 * n)` for `n ≥ 2`
and tends to `0` as `n → ∞`. -/
theorem choose_two_mul_exp_neg_three_log2_le {n : ℕ} (hn : 2 ≤ n) :
    ((n.choose 2 : ℕ) : ℝ) * Real.exp (-3 * Real.log (n : ℝ) / Real.log 2) ≤ 1 / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h := Real.log_two_lt_d9
    linarith
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hexp_le : Real.exp (-3 * Real.log (n : ℝ) / Real.log 2) ≤ ((n : ℝ) ^ 3)⁻¹ := by
    have h1 : -3 * Real.log (n : ℝ) / Real.log 2 ≤ -3 * Real.log (n : ℝ) := by
      have hdiv : 3 * Real.log (n : ℝ) ≤ 3 * Real.log (n : ℝ) / Real.log 2 := by
        rw [le_div_iff₀ hlog2_pos]
        nlinarith
      rw [neg_mul, neg_div]
      linarith
    calc Real.exp (-3 * Real.log (n : ℝ) / Real.log 2)
        ≤ Real.exp (-3 * Real.log (n : ℝ)) := Real.exp_le_exp.mpr h1
      _ = (Real.exp (3 * Real.log (n : ℝ)))⁻¹ := by rw [neg_mul, Real.exp_neg]
      _ = ((n : ℝ) ^ 3)⁻¹ := by
          rw [show (3 : ℝ) * Real.log (n : ℝ) = ((3 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
            Real.exp_nat_mul, Real.exp_log hn_pos]
  have hchoose_le : ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    have hmul : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    have hle : 2 * n.choose 2 ≤ n * n := by
      rw [hmul]
      exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
    have hle' : (2 : ℝ) * ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      have := (Nat.cast_le (α := ℝ)).mpr hle
      push_cast at this
      linarith [sq (n : ℝ)]
    linarith
  calc ((n.choose 2 : ℕ) : ℝ) * Real.exp (-3 * Real.log (n : ℝ) / Real.log 2)
      ≤ ((n : ℝ) ^ 2 / 2) * ((n : ℝ) ^ 3)⁻¹ :=
        mul_le_mul hchoose_le hexp_le (Real.exp_pos _).le (by positivity)
    _ = 1 / (2 * (n : ℝ)) := by field_simp

/-- **Lemma 2 (`\label{lem:B}`, asymptotic form)**: for any sequence of connected graphs `G n` on
`Fin n` and integer parameters `s n = ω(log n)`, there is a uniform error sequence `ε n → 0`
such that `E_S[|\hat E \ E|] ≤ |B| + ε n` for all sufficiently large `n`. -/
theorem expect_candidateEdges_sdiff_le_add_littleO (s : ℕ → ℕ) (hs : IsOmegaLog s) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ [Nonempty (Fin n)] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.Connected →
        (∑ S : Fin (s n) → Fin n,
          ((Cslib.Probability.PMF.uniformOfFintype (Fin (s n) → Fin n) S).toReal *
            ((candidateEdges G S \ G.edgeFinset).card : ℝ))) ≤
          ((badPairs G (s n)).card : ℝ) + ε n := by
  refine ⟨fun n ↦ 1 / (2 * (n : ℝ)), ?_, ?_⟩
  · have htend : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ))⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).inv_tendsto_atTop
    simpa [one_div] using htend
  · have hs_pos : ∀ᶠ n in atTop, 1 ≤ s n := by
      have hgt : ∀ᶠ n in atTop, (1 : ℝ) ≤ (s n : ℝ) / log2 n :=
        hs.eventually (eventually_ge_atTop 1)
      filter_upwards [hgt, eventually_ge_atTop 2] with n hgn _
      by_contra h0
      have hs0 : s n = 0 := by omega
      rw [hs0, Nat.cast_zero, zero_div] at hgn
      linarith
    filter_upwards [eventually_ge_atTop 2, hs_pos] with n hn hsn _ G _ hconn
    have h := expect_candidateEdges_sdiff_le G hconn hsn
    simp only [Fintype.card_fin] at h
    exact h.trans (add_le_add le_rfl (choose_two_mul_exp_neg_three_log2_le hn))

end SimpleAlgorithm

/-! ### Configuration model and connected `Δ`-regular graphs (`Section 3.1`) -/

section ConfigDefs

/-- A `Δ`-regular configuration on `n` vertices is a perfect matching of the `Δ * n` half-edges
`Fin n × Fin Δ`, built directly on `TauCeti.PerfectMatching`. -/
@[expose] def Config (n Δ : ℕ) : Type :=
  TauCeti.PerfectMatching (Fin n × Fin Δ)

instance instFintypeConfig (n Δ : ℕ) : Fintype (Config n Δ) :=
  inferInstanceAs (Fintype (TauCeti.PerfectMatching (Fin n × Fin Δ)))

instance instDecidableEqConfig (n Δ : ℕ) : DecidableEq (Config n Δ) :=
  inferInstanceAs (DecidableEq (TauCeti.PerfectMatching (Fin n × Fin Δ)))

/-- The underlying simple graph of a configuration `C : Config n Δ`: two distinct vertices are
adjacent iff some half-edge of one is matched to a half-edge of the other. -/
def Config.toSimpleGraph {n Δ : ℕ} (C : Config n Δ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∃ i : Fin Δ, (C.val (u, i)).1 = v
  symm := ⟨by
    rintro u v ⟨hne, i, hi⟩
    refine ⟨hne.symm, (C.val (u, i)).2, ?_⟩
    have heq : (v, (C.val (u, i)).2) = C.val (u, i) := Prod.ext hi.symm rfl
    rw [heq, C.apply_apply]⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelConfigAdj {n Δ : ℕ} (C : Config n Δ) :
    DecidableRel C.toSimpleGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ∃ i : Fin Δ, (C.val (u, i)).1 = v))

/-- Semantic adjacency characterization for `Config.toSimpleGraph`. -/
theorem Config.toSimpleGraph_adj_iff {n Δ : ℕ} (C : Config n Δ) {u v : Fin n} :
    C.toSimpleGraph.Adj u v ↔ u ≠ v ∧ ∃ i : Fin Δ, (C.val (u, i)).1 = v := by
  rfl

/-- A configuration `C : Config n Δ` is *simple* if it has no self-loops and no parallel edges. -/
def Config.IsSimple {n Δ : ℕ} (C : Config n Δ) : Prop :=
  (∀ p : Fin n × Fin Δ, (C.val p).1 ≠ p.1) ∧
    (∀ u : Fin n, ∀ i j : Fin Δ, (C.val (u, i)).1 = (C.val (u, j)).1 → i = j)

/-- Semantic characterization of `Config.IsSimple`. -/
theorem Config.isSimple_iff {n Δ : ℕ} (C : Config n Δ) :
    C.IsSimple ↔
      (∀ p : Fin n × Fin Δ, (C.val p).1 ≠ p.1) ∧
        (∀ u : Fin n, ∀ i j : Fin Δ, (C.val (u, i)).1 = (C.val (u, j)).1 → i = j) := by
  rfl

instance instDecidableConfigIsSimple {n Δ : ℕ} (C : Config n Δ) :
    Decidable C.IsSimple :=
  inferInstanceAs (Decidable ((∀ p : Fin n × Fin Δ, (C.val p).1 ≠ p.1) ∧
    (∀ u : Fin n, ∀ i j : Fin Δ, (C.val (u, i)).1 = (C.val (u, j)).1 → i = j)))

/-- A connected `Δ`-regular simple graph on `Fin n`. -/
@[ext] structure ConnectedRegularGraph (n Δ : ℕ) where
  /-- The underlying simple graph on `Fin n`. -/
  graph : SimpleGraph (Fin n)
  /-- Connectivity of the graph. -/
  connected : graph.Connected
  /-- Every vertex has exactly `Δ` neighbors. -/
  regular : ∀ v : Fin n, (graph.neighborSet v).ncard = Δ

/-- Equivalence between `ConnectedRegularGraph n Δ` and the corresponding subtype of
`SimpleGraph (Fin n)`. -/
def ConnectedRegularGraph.equivSubtype (n Δ : ℕ) :
    ConnectedRegularGraph n Δ ≃
      { G : SimpleGraph (Fin n) // G.Connected ∧ ∀ v : Fin n, (G.neighborSet v).ncard = Δ } where
  toFun G := ⟨G.graph, G.connected, G.regular⟩
  invFun G := ⟨G.1, G.2.1, G.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeConnectedRegularGraph (n Δ : ℕ) :
    Fintype (ConnectedRegularGraph n Δ) := by
  classical
  exact Fintype.ofEquiv _ (ConnectedRegularGraph.equivSubtype n Δ).symm

noncomputable instance instDecidableEqConnectedRegularGraph (n Δ : ℕ) :
    DecidableEq (ConnectedRegularGraph n Δ) := by
  classical
  exact (ConnectedRegularGraph.equivSubtype n Δ).injective.decidableEq

/-- `ConnectedRegularGraph.regular` matches Mathlib's `SimpleGraph.IsRegularOfDegree` whenever
adjacency is decidable. -/
theorem ConnectedRegularGraph.isRegularOfDegree {n Δ : ℕ} (G : ConnectedRegularGraph n Δ)
    [DecidableRel G.graph.Adj] : G.graph.IsRegularOfDegree Δ := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
    SimpleGraph.coe_neighborFinset]
  exact G.regular v

/-- A connected `Δ`-regular graph on `Fin n` has `Δ * n / 2` edges (`2 * |E| = Δ * n`). -/
theorem ConnectedRegularGraph.two_mul_card_edgeFinset {n Δ : ℕ} (G : ConnectedRegularGraph n Δ)
    [DecidableRel G.graph.Adj] : 2 * G.graph.edgeFinset.card = Δ * n := by
  have h := G.graph.sum_degrees_eq_twice_card_edges
  have hreg := G.isRegularOfDegree
  simp only [hreg.degree_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  rw [mul_comm] at h
  exact h.symm

theorem ConnectedRegularGraph.card_edgeFinset {n Δ : ℕ} (G : ConnectedRegularGraph n Δ)
    [DecidableRel G.graph.Adj] : G.graph.edgeFinset.card = Δ * n / 2 := by
  have h := G.two_mul_card_edgeFinset
  omega

/-- Classical finite edge set of a `ConnectedRegularGraph n Δ`, avoiding `[DecidableRel]` binders
in probability statements. -/
noncomputable def ConnectedRegularGraph.edges {n Δ : ℕ} (G : ConnectedRegularGraph n Δ) :
    Finset (Sym2 (Fin n)) := by
  classical
  exact G.graph.edgeFinset

theorem ConnectedRegularGraph.edges_eq_edgeFinset {n Δ : ℕ} (G : ConnectedRegularGraph n Δ)
    [DecidableRel G.graph.Adj] : G.edges = G.graph.edgeFinset := by
  classical
  ext e
  simp [ConnectedRegularGraph.edges, SimpleGraph.mem_edgeFinset]

end ConfigDefs

end Papers.arxiv_2112_04549
