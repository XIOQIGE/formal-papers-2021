module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Papadimitriou, Binghui Peng,
   "Public Goods Games in Directed Networks", arXiv:2106.00718,
   https://arxiv.org/abs/2106.00718. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import CslibFrontier.Foundations.Analysis.Brouwer.Simplex
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Public Goods Games in Directed Networks — Core Models & Equilibrium Existence

Formalizes the game-theoretic models from Section 2, the odd-cycle
non-existence example from Section 3, threshold games from
Section 4.1, and Brouwer
fixed-point equilibrium existence for threshold games and divisible summation public goods games
from *Public Goods Games in Directed Networks* (`arXiv:2106.00718`) by Christos Papadimitriou and
Binghui Peng.

## Main definitions

* `Papers.arxiv_2106_00718.inNeighbors`, `closedInNeighbors`: strict incoming neighborhood $N_i$
  and closed incoming neighborhood $N(i) = \{i\} \cup N_i$ in a directed network `Digraph V`.
* `Papers.arxiv_2106_00718.indivisibleUtility`, `IsPureNash`, `HasPureNash`: general indivisible
  public goods game with symmetric social composition function `X : ℕ → ℝ` and cost `p : ℝ`.
* `Papers.arxiv_2106_00718.NoTies`, `IsFlat`, `IsSteep`, `IsAlternating`: utility-function
  classes for the pure Nash equilibrium dichotomy (Section 3).
* `Papers.arxiv_2106_00718.maxComposition`, `maxMixedUtility`, `IsApproxMaxWSNE`,
  `IsApproxMaxMixedNash`: indivisible best-shot (max) game and approximate mixed equilibria.
* `Papers.arxiv_2106_00718.IsThresholdEq`, `IsApproxThresholdEq`,
  `IsWellSupportedApproxThresholdEq`: threshold game equilibria (Definitions 4.2 & 4.3).
* `Papers.arxiv_2106_00718.divisibleSumBestResponse`, `IsDivisibleSumPureNash`,
  `IsApproxDivisibleSumPureNE`: divisible summation public goods game (Section 5.1).

## Main results

* `Papers.arxiv_2106_00718.oddCycle_not_hasPureNash`: directed odd cycles admit no pure Nash
  equilibrium under max utility with `0 < p < 1` (Figure 1).
* `Papers.arxiv_2106_00718.exists_isThresholdEq`: every finite threshold game with `0 < t < 1`
  admits an exact equilibrium (via Brouwer's fixed-point theorem).
* `Papers.arxiv_2106_00718.exists_isDivisibleSumPureNash`: every finite directed divisible
  summation public goods game admits an exact pure Nash equilibrium (via Brouwer's theorem).
-/

public section

namespace Papers.arxiv_2106_00718

open scoped BigOperators

/-! ### Directed Network Neighborhoods -/

section Neighborhoods

variable {V : Type*}

/-- A directed graph is loopless if no vertex has a self-loop. -/
@[expose] def IsLoopless (G : Digraph V) : Prop :=
  ∀ v : V, ¬ G.Adj v v

/-- Strict incoming neighbors $N_i = \{j \neq i \mid (j, i) \in E\}$ of vertex `i`. -/
@[expose] def inNeighbors [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (i : V) :
    Finset V :=
  Finset.univ.filter fun j ↦ j ≠ i ∧ G.Adj j i

/-- Closed incoming neighborhood $N(i) = \{i\} \cup N_i$ of vertex `i`. -/
@[expose] def closedInNeighbors [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (i : V) : Finset V :=
  insert i (inNeighbors G i)

@[simp]
theorem mem_inNeighbors [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    {i j : V} : j ∈ inNeighbors G i ↔ j ≠ i ∧ G.Adj j i := by
  simp [inNeighbors]

theorem not_mem_inNeighbors_self [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (i : V) : i ∉ inNeighbors G i := by
  simp [inNeighbors]

@[simp]
theorem mem_closedInNeighbors [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    {i j : V} : j ∈ closedInNeighbors G i ↔ j = i ∨ G.Adj j i := by
  simp only [closedInNeighbors, Finset.mem_insert, mem_inNeighbors]
  tauto

theorem mem_inNeighbors_of_loopless [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : IsLoopless G) {i j : V} :
    j ∈ inNeighbors G i ↔ G.Adj j i := by
  simp only [mem_inNeighbors, and_iff_right_iff_imp]
  rintro h rfl
  exact hG j h

end Neighborhoods

/-! ### Section 2: Indivisible Public Goods Games -/

section Indivisible

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of strict incoming neighbors of `i` that produce the good under binary profile `s`. -/
@[expose] def inNeighborCount (G : Digraph V) [DecidableRel G.Adj] (s : V → Bool) (i : V) : ℕ :=
  ((inNeighbors G i).filter fun j ↦ s j = true).card

/-- Total number of players in $N(i)$ producing the good under binary profile `s`. -/
@[expose] def closedNeighborCount (G : Digraph V) [DecidableRel G.Adj] (s : V → Bool) (i : V) : ℕ :=
  inNeighborCount G s i + if s i then 1 else 0

/-- Utility $U_i(\mathbf{s}) = X(\sum_{j \in N(i)} s_j) - p \cdot s_i$ in an indivisible
public goods game with symmetric social composition function `X : ℕ → ℝ` and cost `p : ℝ`. -/
@[expose] def indivisibleUtility (G : Digraph V) [DecidableRel G.Adj] (X : ℕ → ℝ) (p : ℝ)
    (s : V → Bool) (i : V) : ℝ :=
  X (closedNeighborCount G s i) - if s i then p else 0

theorem inNeighborCount_eq_card (G : Digraph V) [DecidableRel G.Adj] (s : V → Bool) (i : V) :
    inNeighborCount G s i = ((inNeighbors G i).filter fun j ↦ s j = true).card := rfl

theorem closedNeighborCount_of_false (G : Digraph V) [DecidableRel G.Adj] {s : V → Bool} {i : V}
    (h : s i = false) : closedNeighborCount G s i = inNeighborCount G s i := by
  simp [closedNeighborCount, h]

theorem closedNeighborCount_of_true (G : Digraph V) [DecidableRel G.Adj] {s : V → Bool} {i : V}
    (h : s i = true) : closedNeighborCount G s i = inNeighborCount G s i + 1 := by
  simp [closedNeighborCount, h]

theorem indivisibleUtility_of_false (G : Digraph V) [DecidableRel G.Adj] (X : ℕ → ℝ) (p : ℝ)
    {s : V → Bool} {i : V} (h : s i = false) :
    indivisibleUtility G X p s i = X (inNeighborCount G s i) := by
  simp [indivisibleUtility, closedNeighborCount, h]

theorem indivisibleUtility_of_true (G : Digraph V) [DecidableRel G.Adj] (X : ℕ → ℝ) (p : ℝ)
    {s : V → Bool} {i : V} (h : s i = true) :
    indivisibleUtility G X p s i = X (inNeighborCount G s i + 1) - p := by
  simp [indivisibleUtility, closedNeighborCount, h]

theorem inNeighborCount_update_self (G : Digraph V) [DecidableRel G.Adj] (s : V → Bool)
    (i : V) (b : Bool) :
    inNeighborCount G (Function.update s i b) i = inNeighborCount G s i := by
  unfold inNeighborCount
  congr 1
  ext j
  simp only [Finset.mem_filter, mem_inNeighbors]
  constructor <;> rintro ⟨⟨hne, hadj⟩, hs⟩
  · exact ⟨⟨hne, hadj⟩, by rwa [Function.update_of_ne hne] at hs⟩
  · exact ⟨⟨hne, hadj⟩, by rwa [Function.update_of_ne hne]⟩

theorem indivisibleUtility_update_false (G : Digraph V) [DecidableRel G.Adj] (X : ℕ → ℝ) (p : ℝ)
    (s : V → Bool) (i : V) :
    indivisibleUtility G X p (Function.update s i false) i = X (inNeighborCount G s i) := by
  simp [indivisibleUtility, closedNeighborCount, inNeighborCount_update_self]

theorem indivisibleUtility_update_true (G : Digraph V) [DecidableRel G.Adj] (X : ℕ → ℝ) (p : ℝ)
    (s : V → Bool) (i : V) :
    indivisibleUtility G X p (Function.update s i true) i = X (inNeighborCount G s i + 1) - p := by
  simp [indivisibleUtility, closedNeighborCount, inNeighborCount_update_self]

/-- Pure Nash equilibrium for an indivisible public goods game `(G, X, p)`. -/
@[expose] def IsPureNash (G : Digraph V) [DecidableRel G.Adj] (X : ℕ → ℝ) (p : ℝ)
    (s : V → Bool) : Prop :=
  ∀ i : V, ∀ b : Bool,
    indivisibleUtility G X p (Function.update s i b) i ≤ indivisibleUtility G X p s i

/-- Existence of a pure Nash equilibrium in `(G, X, p)`. -/
@[expose] def HasPureNash (G : Digraph V) [DecidableRel G.Adj] (X : ℕ → ℝ) (p : ℝ) : Prop :=
  ∃ s : V → Bool, IsPureNash G X p s

theorem hasPureNash_iff (G : Digraph V) [DecidableRel G.Adj] (X : ℕ → ℝ) (p : ℝ) :
    HasPureNash G X p ↔ ∃ s : V → Bool, IsPureNash G X p s := Iff.rfl

/-- Local best-response characterization of pure Nash equilibria in indivisible games. -/
theorem isPureNash_iff (G : Digraph V) [DecidableRel G.Adj] (X : ℕ → ℝ) (p : ℝ) (s : V → Bool) :
    IsPureNash G X p s ↔
      ∀ i : V,
        (s i = true → X (inNeighborCount G s i) ≤ X (inNeighborCount G s i + 1) - p) ∧
        (s i = false → X (inNeighborCount G s i + 1) - p ≤ X (inNeighborCount G s i)) := by
  constructor
  · intro h i
    constructor
    · intro hsi
      have h0 := h i false
      rw [indivisibleUtility_update_false] at h0
      simpa [indivisibleUtility, closedNeighborCount, hsi] using h0
    · intro hsi
      have h1 := h i true
      rw [indivisibleUtility_update_true] at h1
      simpa [indivisibleUtility, closedNeighborCount, hsi] using h1
  · intro h i b
    rcases h i with ⟨ht, hf⟩
    cases hs : s i <;> cases b
    · rw [indivisibleUtility_update_false]
      simp [indivisibleUtility, closedNeighborCount, hs]
    · rw [indivisibleUtility_update_true]
      simpa [indivisibleUtility, closedNeighborCount, hs] using hf hs
    · rw [indivisibleUtility_update_false]
      simpa [indivisibleUtility, closedNeighborCount, hs] using ht hs
    · rw [indivisibleUtility_update_true]
      simp [indivisibleUtility, closedNeighborCount, hs]

/-- A general utility function `(X, p)` avoids ties between contributing and free-riding
(Section 2, `main.tex:339`). -/
@[expose] def NoTies (X : ℕ → ℝ) (p : ℝ) : Prop :=
  ∀ k : ℕ, X (k + 1) ≠ X k + p

/-- Under `NoTies`, pure Nash equilibria are characterized by a unique best response per node. -/
theorem isPureNash_iff_of_noTies (G : Digraph V) [DecidableRel G.Adj] {X : ℕ → ℝ} {p : ℝ}
    (hnt : NoTies X p) (s : V → Bool) :
    IsPureNash G X p s ↔
      ∀ i : V, s i = true ↔ X (inNeighborCount G s i) + p < X (inNeighborCount G s i + 1) := by
  rw [isPureNash_iff]
  refine forall_congr' fun i ↦ ?_
  have hne := hnt (inNeighborCount G s i)
  cases hs : s i
  · simp only [Bool.false_eq_true, false_implies, true_implies, true_and, false_iff, not_lt]
    constructor <;> intro h <;> linarith
  · simp only [true_implies, Bool.true_eq_false, false_implies, and_true, true_iff]
    constructor
    · intro h
      have hle : X (inNeighborCount G s i) + p ≤ X (inNeighborCount G s i + 1) := by linarith
      exact lt_of_le_of_ne hle hne.symm
    · intro h; linarith

/-- Utility function `X` is *flat* if $X(1) \le p$ (Section 3, `main.tex:559`). -/
@[expose] def IsFlat (X : ℕ → ℝ) (p : ℝ) : Prop :=
  X 1 ≤ p

/-- Utility function `X` is *steep* if $\forall k, X(k+1) \ge X(k) + p$
(Section 3, `main.tex:559`). -/
@[expose] def IsSteep (X : ℕ → ℝ) (p : ℝ) : Prop :=
  ∀ k : ℕ, X k + p ≤ X (k + 1)

/-- Utility function `X` is *alternating* if $X(k+1) > X(k) + p$ for even $k$ and
$X(k+1) < X(k) + p$ for odd $k$ (Section 3, `main.tex:566`). -/
@[expose] def IsAlternating (X : ℕ → ℝ) (p : ℝ) : Prop :=
  ∀ k : ℕ, (Even k → X k + p < X (k + 1)) ∧ (Odd k → X (k + 1) < X k + p)

theorem isFlat_iff {X : ℕ → ℝ} {p : ℝ} : IsFlat X p ↔ X 1 ≤ p := Iff.rfl

theorem isSteep_iff {X : ℕ → ℝ} {p : ℝ} : IsSteep X p ↔ ∀ k : ℕ, X k + p ≤ X (k + 1) := Iff.rfl

/-- The all-zero profile is a pure Nash equilibrium for any flat utility function with `X 0 = 0`. -/
theorem isPureNash_const_false_of_isFlat (G : Digraph V) [DecidableRel G.Adj] {X : ℕ → ℝ} {p : ℝ}
    (h0 : X 0 = 0) (hflat : IsFlat X p) : IsPureNash G X p (fun _ ↦ false) := by
  rw [isPureNash_iff]
  intro i
  have hcnt : inNeighborCount G (fun _ ↦ false) i = 0 := by simp [inNeighborCount]
  refine ⟨by simp, fun _ ↦ ?_⟩
  rw [hcnt, h0, zero_add]
  unfold IsFlat at hflat
  linarith

/-- The all-ones profile is a pure Nash equilibrium for any steep utility function. -/
theorem isPureNash_const_true_of_isSteep (G : Digraph V) [DecidableRel G.Adj] {X : ℕ → ℝ} {p : ℝ}
    (hsteep : IsSteep X p) : IsPureNash G X p (fun _ ↦ true) := by
  rw [isPureNash_iff]
  intro i
  refine ⟨fun _ ↦ ?_, by simp⟩
  linarith [hsteep (inNeighborCount G (fun _ ↦ true) i)]

/-- Best-shot (max / OR) social composition function: `0` when count is `0`, and `1` otherwise. -/
@[expose] def maxComposition (k : ℕ) : ℝ :=
  if k = 0 then 0 else 1

@[simp]
theorem maxComposition_zero : maxComposition 0 = 0 := by
  simp [maxComposition]

@[simp]
theorem maxComposition_succ (k : ℕ) : maxComposition (k + 1) = 1 := by
  simp [maxComposition]

theorem maxComposition_of_ne_zero {k : ℕ} (hk : k ≠ 0) : maxComposition k = 1 := by
  simp [maxComposition, hk]

theorem maxComposition_of_pos {k : ℕ} (hk : 0 < k) : maxComposition k = 1 :=
  maxComposition_of_ne_zero hk.ne'

theorem monotone_maxComposition : Monotone maxComposition := by
  intro a b hab
  unfold maxComposition
  split_ifs with ha hb hb
  · exact le_rfl
  · norm_num
  · omega
  · exact le_rfl

theorem noTies_maxComposition {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    NoTies maxComposition p := by
  intro k
  cases k with
  | zero => simp [maxComposition]; linarith
  | succ k => simp [maxComposition]; linarith

/-- Under max composition with `0 < p < 1`, a player produces iff no strict in-neighbor does. -/
theorem isPureNash_maxComposition_iff (G : Digraph V) [DecidableRel G.Adj] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (s : V → Bool) :
    IsPureNash G maxComposition p s ↔
      ∀ i : V, s i = true ↔ ∀ j ∈ inNeighbors G i, s j = false := by
  rw [isPureNash_iff_of_noTies G (noTies_maxComposition hp0 hp1)]
  refine forall_congr' fun i ↦ ?_
  have hzero : inNeighborCount G s i = 0 ↔ ∀ j ∈ inNeighbors G i, s j = false := by
    simp only [inNeighborCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
      Bool.not_eq_true]
  cases hc : inNeighborCount G s i with
  | zero =>
    have hall : ∀ j ∈ inNeighbors G i, s j = false := hzero.mp hc
    simp only [zero_add, maxComposition_zero, maxComposition_succ, hp1, iff_true_intro hall]
  | succ k =>
    have hnot : ¬ ∀ j ∈ inNeighbors G i, s j = false := by
      intro h; have := hzero.mpr h; omega
    have hnotlt : ¬ (maxComposition (k + 1) + p < maxComposition (k + 1 + 1)) := by
      simp only [maxComposition_succ, not_lt]; linarith
    simp only [iff_false_intro hnotlt, iff_false_intro hnot]

/-! ### Figure 1: Directed Odd Cycles Have No Pure Nash Equilibrium -/

/-- The directed cycle on `Fin n` with edges `i → (i + 1) mod n`. -/
def directedCycle (n : ℕ) : Digraph (Fin n) where
  Adj i j := (i.val + 1) % n = j.val

instance instDecidableRelDirectedCycle (n : ℕ) : DecidableRel (directedCycle n).Adj :=
  fun i j ↦ inferInstanceAs (Decidable ((i.val + 1) % n = j.val))

theorem isLoopless_directedCycle {n : ℕ} (hn : 2 ≤ n) : IsLoopless (directedCycle n) := by
  intro i h
  change (i.val + 1) % n = i.val at h
  by_cases hlt : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · have hi : i.val + 1 = n := by omega
    rw [hi, Nat.mod_self] at h
    omega

/-- **Figure 1 (`main.tex:429-458`)**: Any directed odd cycle of length `2k + 3` admits no pure Nash
equilibrium in the indivisible max public goods game with `0 < p < 1`. -/
theorem oddCycle_not_hasPureNash (k : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ HasPureNash (directedCycle (2 * k + 3)) maxComposition p := by
  set n := 2 * k + 3
  have hn2 : 2 ≤ n := by omega
  rintro ⟨s, hs⟩
  rw [isPureNash_maxComposition_iff _ hp0 hp1] at hs
  have hstep : ∀ i : Fin n, s ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = !s i := by
    intro i
    let j : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hmem : i ∈ inNeighbors (directedCycle n) j := by
      rw [mem_inNeighbors_of_loopless (isLoopless_directedCycle hn2)]
      rfl
    have huniq : ∀ u ∈ inNeighbors (directedCycle n) j, u = i := by
      intro u hu
      rw [mem_inNeighbors_of_loopless (isLoopless_directedCycle hn2)] at hu
      change (u.val + 1) % n = (i.val + 1) % n at hu
      ext
      by_cases hu1 : u.val + 1 < n <;> by_cases hi1 : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hu1, Nat.mod_eq_of_lt hi1] at hu; omega
      · have hi' : i.val + 1 = n := by omega
        rw [Nat.mod_eq_of_lt hu1, hi', Nat.mod_self] at hu; omega
      · have hu' : u.val + 1 = n := by omega
        rw [hu', Nat.mod_self, Nat.mod_eq_of_lt hi1] at hu; omega
      · omega
    have hj := hs j
    cases hsi : s i
    · have htrue : s j = true := hj.mpr fun u hu ↦ by rw [huniq u hu]; exact hsi
      simpa [j, hsi] using htrue
    · have hfalse : s j = false := by
        cases hsj : s j
        · rfl
        · exfalso
          have := hj.mp hsj i hmem
          rw [hsi] at this
          exact Bool.noConfusion this
      simpa [j, hsi] using hfalse
  have hiter : ∀ m : ℕ, s ⟨m % n, Nat.mod_lt _ (by omega)⟩ =
      (if m % 2 = 0 then s ⟨0, by omega⟩ else !s ⟨0, by omega⟩) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hmod : (m + 1) % n = (m % n + 1) % n := (Nat.mod_add_mod m n 1).symm
      have h1 := hstep ⟨m % n, Nat.mod_lt _ (by omega)⟩
      have heq : (⟨(m + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
          ⟨(m % n + 1) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod
      rw [heq, h1, ih]
      by_cases hm : m % 2 = 0
      · have hm1 : (m + 1) % 2 ≠ 0 := by omega
        simp [hm, hm1]
      · have hm1 : (m + 1) % 2 = 0 := by omega
        simp [hm, hm1]
  have hwrap := hiter n
  have hmodn : n % n = 0 := Nat.mod_self n
  have hodd : n % 2 ≠ 0 := by omega
  simp only [hmodn, hodd, ↓reduceIte] at hwrap
  cases h0 : s ⟨0, by omega⟩ <;> simp at hwrap

/-! ### Mixed Equilibria for Indivisible Max Public Goods Games -/

/-- Expected utility of player `i` in the indivisible max public goods game (`U = 1`, cost `p`)
when player `i` plays `a ∈ {0, 1}` and opponents play probabilities `s : V → ℝ`. -/
@[expose] def maxPureExpectedUtility (G : Digraph V) [DecidableRel G.Adj] (p : ℝ) (s : V → ℝ)
    (i : V) (a : Bool) : ℝ :=
  if a then 1 - p else 1 - ∏ j ∈ inNeighbors G i, (1 - s j)

/-- Expected utility of player `i` under mixed profile `s : V → ℝ` (where `s i` is the probability
that player `i` produces the good). -/
@[expose] def maxMixedUtility (G : Digraph V) [DecidableRel G.Adj] (p : ℝ) (s : V → ℝ) (i : V) :
    ℝ :=
  s i * maxPureExpectedUtility G p s i true + (1 - s i) * maxPureExpectedUtility G p s i false

@[simp]
theorem maxPureExpectedUtility_true (G : Digraph V) [DecidableRel G.Adj] (p : ℝ) (s : V → ℝ)
    (i : V) : maxPureExpectedUtility G p s i true = 1 - p := by
  simp [maxPureExpectedUtility]

@[simp]
theorem maxPureExpectedUtility_false (G : Digraph V) [DecidableRel G.Adj] (p : ℝ) (s : V → ℝ)
    (i : V) : maxPureExpectedUtility G p s i false = 1 - ∏ j ∈ inNeighbors G i, (1 - s j) := by
  simp [maxPureExpectedUtility]

theorem maxMixedUtility_eq_linear_comb (G : Digraph V) [DecidableRel G.Adj] (p : ℝ) (s : V → ℝ)
    (i : V) :
    maxMixedUtility G p s i =
      s i * maxPureExpectedUtility G p s i true +
        (1 - s i) * maxPureExpectedUtility G p s i false := rfl

theorem maxPureExpectedUtility_true_sub_false (G : Digraph V) [DecidableRel G.Adj] (p : ℝ)
    (s : V → ℝ) (i : V) :
    maxPureExpectedUtility G p s i true - maxPureExpectedUtility G p s i false =
      (∏ j ∈ inNeighbors G i, (1 - s j)) - p := by
  simp [maxPureExpectedUtility]

/-- **$\varepsilon$-approximately well-supported Nash equilibrium ($\varepsilon$-WSNE)** of the
indivisible max public goods game (`main.tex:412-416`, eq. (3)). -/
@[expose] def IsApproxMaxWSNE (G : Digraph V) [DecidableRel G.Adj] (p ε : ℝ) (s : V → ℝ) : Prop :=
  (∀ i : V, 0 ≤ s i ∧ s i ≤ 1) ∧
    ∀ i : V,
      (0 < s i → maxPureExpectedUtility G p s i false - ε ≤ maxPureExpectedUtility G p s i true) ∧
      (s i < 1 → maxPureExpectedUtility G p s i true - ε ≤ maxPureExpectedUtility G p s i false)

/-- **Expected-utility $\varepsilon$-approximate mixed Nash equilibrium** of the indivisible max
public goods game (additive regret $\le \varepsilon$). -/
@[expose] def IsApproxMaxMixedNash (G : Digraph V) [DecidableRel G.Adj] (p ε : ℝ)
    (s : V → ℝ) : Prop :=
  (∀ i : V, 0 ≤ s i ∧ s i ≤ 1) ∧
    ∀ i : V, ∀ a : Bool, maxPureExpectedUtility G p s i a - ε ≤ maxMixedUtility G p s i

theorem IsApproxMaxWSNE.isApproxMaxMixedNash {G : Digraph V} [DecidableRel G.Adj] {p ε : ℝ}
    {s : V → ℝ} (h : IsApproxMaxWSNE G p ε s) (hε : 0 ≤ ε) :
    IsApproxMaxMixedNash G p ε s := by
  refine ⟨h.1, fun i a ↦ ?_⟩
  rcases h.1 i with ⟨hs0, hs1⟩
  rcases h.2 i with ⟨hpos, hlt⟩
  unfold maxMixedUtility
  cases a
  · by_cases h0 : s i = 0
    · rw [h0]; linarith
    · have hgt : 0 < s i := lt_of_le_of_ne hs0 (Ne.symm h0)
      have h1 := hpos hgt
      have hmul : s i * (maxPureExpectedUtility G p s i false - ε) ≤
          s i * maxPureExpectedUtility G p s i true := mul_le_mul_of_nonneg_left h1 hs0
      nlinarith
  · by_cases h1 : s i = 1
    · rw [h1]; linarith
    · have hlt1 : s i < 1 := lt_of_le_of_ne hs1 h1
      have h2 := hlt hlt1
      have hmul : (1 - s i) * (maxPureExpectedUtility G p s i true - ε) ≤
          (1 - s i) * maxPureExpectedUtility G p s i false :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      nlinarith

theorem IsApproxMaxWSNE.mono {G : Digraph V} [DecidableRel G.Adj] {p ε₁ ε₂ : ℝ} {s : V → ℝ}
    (h : IsApproxMaxWSNE G p ε₁ s) (hε : ε₁ ≤ ε₂) : IsApproxMaxWSNE G p ε₂ s :=
  ⟨h.1, fun i ↦ ⟨fun hpos ↦ by linarith [(h.2 i).1 hpos], fun hlt ↦ by linarith [(h.2 i).2 hlt]⟩⟩

theorem IsApproxMaxMixedNash.mono {G : Digraph V} [DecidableRel G.Adj] {p ε₁ ε₂ : ℝ} {s : V → ℝ}
    (h : IsApproxMaxMixedNash G p ε₁ s) (hε : ε₁ ≤ ε₂) : IsApproxMaxMixedNash G p ε₂ s :=
  ⟨h.1, fun i a ↦ by linarith [h.2 i a]⟩

/-- Exact mixed Nash equilibrium coincides with `0`-WSNE. -/
@[expose] def IsMaxMixedNash (G : Digraph V) [DecidableRel G.Adj] (p : ℝ) (s : V → ℝ) : Prop :=
  IsApproxMaxWSNE G p 0 s

theorem isMaxMixedNash_iff (G : Digraph V) [DecidableRel G.Adj] (p : ℝ) (s : V → ℝ) :
    IsMaxMixedNash G p s ↔ IsApproxMaxWSNE G p 0 s := Iff.rfl

theorem isApproxMaxWSNE_iff (G : Digraph V) [DecidableRel G.Adj] (p ε : ℝ) (s : V → ℝ) :
    IsApproxMaxWSNE G p ε s ↔
      (∀ i : V, 0 ≤ s i ∧ s i ≤ 1) ∧
        ∀ i : V,
          (0 < s i →
            maxPureExpectedUtility G p s i false - ε ≤ maxPureExpectedUtility G p s i true) ∧
          (s i < 1 →
            maxPureExpectedUtility G p s i true - ε ≤ maxPureExpectedUtility G p s i false) :=
  Iff.rfl

end Indivisible

/-! ### Definitions 4.2 & 4.3: Threshold Games and Brouwer Existence -/

section ThresholdGames

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sum of strict incoming neighbors' strategies in a threshold game. -/
@[expose] def inNeighborSum (G : Digraph V) [DecidableRel G.Adj] (x : V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ inNeighbors G i, x j

theorem inNeighborSum_eq_sum (G : Digraph V) [DecidableRel G.Adj] (x : V → ℝ) (i : V) :
    inNeighborSum G x i = ∑ j ∈ inNeighbors G i, x j := rfl

theorem inNeighborSum_congr {G : Digraph V} [DecidableRel G.Adj] {x y : V → ℝ} {i : V}
    (h : ∀ j ∈ inNeighbors G i, x j = y j) : inNeighborSum G x i = inNeighborSum G y i :=
  Finset.sum_congr rfl h

theorem inNeighborSum_nonneg {G : Digraph V} [DecidableRel G.Adj] {x : V → ℝ}
    (hx : ∀ j, 0 ≤ x j) (i : V) : 0 ≤ inNeighborSum G x i :=
  Finset.sum_nonneg fun j _ ↦ hx j

theorem inNeighborSum_sub (G : Digraph V) [DecidableRel G.Adj] (x y : V → ℝ) (i : V) :
    inNeighborSum G x i - inNeighborSum G y i = ∑ j ∈ inNeighbors G i, (x j - y j) := by
  simp [inNeighborSum, Finset.sum_sub_distrib]

/-- **Definition 4.2 (`\label{def:threshold-game}`, `main.tex:643-655`)**: Exact equilibrium of a
threshold game $\mathcal{G}(V, E, t)$ with $0 < t < 1$. -/
@[expose] def IsThresholdEq (G : Digraph V) [DecidableRel G.Adj] (t : ℝ) (x : V → ℝ) : Prop :=
  (∀ i : V, 0 ≤ x i ∧ x i ≤ 1) ∧
    ∀ i : V,
      (t < inNeighborSum G x i → x i = 0) ∧
      (inNeighborSum G x i < t → x i = 1)

/-- **Definition 4.3 (`\label{def:approx-threshold-game}`, `main.tex:658-669`)**: $\varepsilon$-
approximate equilibrium of a threshold game $\mathcal{G}(V, E, t)$. -/
@[expose] def IsApproxThresholdEq (G : Digraph V) [DecidableRel G.Adj] (t ε : ℝ)
    (x : V → ℝ) : Prop :=
  (∀ i : V, 0 ≤ x i ∧ x i ≤ 1) ∧
    ∀ i : V,
      (t + ε < inNeighborSum G x i → x i ≤ ε) ∧
      (inNeighborSum G x i < t - ε → 1 - ε ≤ x i)

/-- **Well-supported $\varepsilon$-approximate equilibrium** of a threshold game, where players
outside the indifference band `[t - ε, t + ε]` play exact `0` or `1` (as satisfied by Lemma 4.4(1)
and Lemma 6.3). -/
@[expose] def IsWellSupportedApproxThresholdEq (G : Digraph V) [DecidableRel G.Adj] (t ε : ℝ)
    (x : V → ℝ) : Prop :=
  (∀ i : V, 0 ≤ x i ∧ x i ≤ 1) ∧
    ∀ i : V,
      (t + ε < inNeighborSum G x i → x i = 0) ∧
      (inNeighborSum G x i < t - ε → x i = 1)

theorem IsWellSupportedApproxThresholdEq.isApproxThresholdEq {G : Digraph V} [DecidableRel G.Adj]
    {t ε : ℝ} {x : V → ℝ} (h : IsWellSupportedApproxThresholdEq G t ε x) (hε : 0 ≤ ε) :
    IsApproxThresholdEq G t ε x :=
  ⟨h.1, fun i ↦ ⟨fun hgt ↦ by rw [(h.2 i).1 hgt]; exact hε,
    fun hlt ↦ by rw [(h.2 i).2 hlt]; linarith⟩⟩

theorem IsThresholdEq.isWellSupportedApproxThresholdEq {G : Digraph V} [DecidableRel G.Adj]
    {t ε : ℝ} {x : V → ℝ} (h : IsThresholdEq G t x) (hε : 0 ≤ ε) :
    IsWellSupportedApproxThresholdEq G t ε x :=
  ⟨h.1, fun i ↦ ⟨fun hgt ↦ (h.2 i).1 (by linarith), fun hlt ↦ (h.2 i).2 (by linarith)⟩⟩

theorem IsApproxThresholdEq.mono {G : Digraph V} [DecidableRel G.Adj] {t ε₁ ε₂ : ℝ} {x : V → ℝ}
    (h : IsApproxThresholdEq G t ε₁ x) (hε : ε₁ ≤ ε₂) : IsApproxThresholdEq G t ε₂ x :=
  ⟨h.1, fun i ↦ ⟨fun hgt ↦ ((h.2 i).1 (by linarith)).trans hε,
    fun hlt ↦ by linarith [(h.2 i).2 (by linarith)]⟩⟩

private noncomputable def thresholdStepMap (G : Digraph V) [DecidableRel G.Adj] (t : ℝ) (k : ℕ)
    (x : V → ℝ) (i : V) : ℝ :=
  max 0 (min 1 ((1 / 2 : ℝ) + (k : ℝ) * (t - inNeighborSum G x i)))

private theorem continuous_thresholdStepMap (G : Digraph V) [DecidableRel G.Adj] (t : ℝ) (k : ℕ) :
    Continuous (thresholdStepMap G t k) := by
  refine continuous_pi fun i ↦ ?_
  have hsum : Continuous fun x : V → ℝ ↦ inNeighborSum G x i := by
    unfold inNeighborSum
    exact continuous_finsetSum _ fun j _ ↦ continuous_apply j
  exact continuous_const.max (continuous_const.min (continuous_const.add
    (continuous_const.mul (continuous_const.sub hsum))))

/-- Every finite threshold game $\mathcal{G}(V, E, t)$ admits an exact equilibrium in `[0, 1]^V`
(proved unconditionally via Brouwer's fixed-point theorem on the cube and compactness). -/
theorem exists_isThresholdEq (G : Digraph V) [DecidableRel G.Adj] (t : ℝ) :
    ∃ x : V → ℝ, IsThresholdEq G t x := by
  have hC_eq : Set.Icc (0 : V → ℝ) 1 = Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1) := by
    ext x; simp [Pi.le_def]
  have hC_compact : IsCompact (Set.Icc (0 : V → ℝ) 1) := by
    rw [hC_eq]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hfix : ∀ k : ℕ, ∃ x ∈ Set.Icc (0 : V → ℝ) 1, thresholdStepMap G t k x = x := by
    intro k
    have hmaps : Set.MapsTo (thresholdStepMap G t k) (Set.Icc 0 1) (Set.Icc 0 1) := by
      intro x _
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · exact le_max_left _ _
      · exact max_le (by norm_num) (min_le_left _ _)
    exact Cslib.Brouwer.exists_isFixedPt_cube_of_finite hmaps
      (continuous_thresholdStepMap G t k).continuousOn
  choose seq hseqC hseqFix using hfix
  obtain ⟨xStar, hxStarC, φ, hφMono, hφLim⟩ := hC_compact.tendsto_subseq hseqC
  refine ⟨xStar, fun i ↦ ⟨hxStarC.1 i, hxStarC.2 i⟩, fun i ↦ ?_⟩
  have hcoord : ∀ j : V, Filter.Tendsto (fun m ↦ seq (φ m) j) Filter.atTop (nhds (xStar j)) :=
    fun j ↦ (continuous_apply j).continuousAt.tendsto.comp hφLim
  have hsumLim : Filter.Tendsto (fun m ↦ inNeighborSum G (seq (φ m)) i) Filter.atTop
      (nhds (inNeighborSum G xStar i)) := by
    unfold inNeighborSum
    exact tendsto_finsetSum _ fun j _ ↦ hcoord j
  constructor
  · intro hgt
    let η : ℝ := (inNeighborSum G xStar i - t) / 2
    have hη : 0 < η := by dsimp only [η]; linarith
    have hev1 : ∀ᶠ m in Filter.atTop, t + η < inNeighborSum G (seq (φ m)) i :=
      hsumLim.eventually (Ioi_mem_nhds (by dsimp only [η]; linarith))
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / (2 * η))
    have hev2 : ∀ᶠ m in Filter.atTop, K ≤ φ m :=
      hφMono.tendsto_atTop.eventually (Filter.eventually_ge_atTop K)
    have hevZero : ∀ᶠ m in Filter.atTop, seq (φ m) i = 0 := by
      filter_upwards [hev1, hev2] with m hm1 hm2
      have hfixm := congrFun (hseqFix (φ m)) i
      dsimp only [thresholdStepMap] at hfixm
      have hK_le : (K : ℝ) ≤ (φ m : ℝ) := Nat.cast_le.mpr hm2
      have hmul : (1 / 2 : ℝ) < (φ m : ℝ) * η := by
        have h1 : 1 / (2 * η) < (φ m : ℝ) := lt_of_lt_of_le hK hK_le
        have h2 : 1 < (φ m : ℝ) * (2 * η) := (div_lt_iff₀ (by linarith)).mp h1
        linarith
      have hneg : (1 / 2 : ℝ) + (φ m : ℝ) * (t - inNeighborSum G (seq (φ m)) i) ≤ 0 := by
        have : t - inNeighborSum G (seq (φ m)) i < -η := by linarith
        have hφ0 : (0 : ℝ) ≤ (φ m : ℝ) := Nat.cast_nonneg _
        nlinarith
      rw [← hfixm]
      exact max_eq_left ((min_le_right _ _).trans hneg)
    exact tendsto_nhds_unique (hcoord i)
      (tendsto_const_nhds.congr' (hevZero.mono fun _ h ↦ h.symm))
  · intro hlt
    let η : ℝ := (t - inNeighborSum G xStar i) / 2
    have hη : 0 < η := by dsimp only [η]; linarith
    have hev1 : ∀ᶠ m in Filter.atTop, inNeighborSum G (seq (φ m)) i < t - η :=
      hsumLim.eventually (Iio_mem_nhds (by dsimp only [η]; linarith))
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / (2 * η))
    have hev2 : ∀ᶠ m in Filter.atTop, K ≤ φ m :=
      hφMono.tendsto_atTop.eventually (Filter.eventually_ge_atTop K)
    have hevOne : ∀ᶠ m in Filter.atTop, seq (φ m) i = 1 := by
      filter_upwards [hev1, hev2] with m hm1 hm2
      have hfixm := congrFun (hseqFix (φ m)) i
      dsimp only [thresholdStepMap] at hfixm
      have hK_le : (K : ℝ) ≤ (φ m : ℝ) := Nat.cast_le.mpr hm2
      have hmul : (1 / 2 : ℝ) < (φ m : ℝ) * η := by
        have h1 : 1 / (2 * η) < (φ m : ℝ) := lt_of_lt_of_le hK hK_le
        have h2 : 1 < (φ m : ℝ) * (2 * η) := (div_lt_iff₀ (by linarith)).mp h1
        linarith
      have hge : (1 : ℝ) ≤ (1 / 2 : ℝ) + (φ m : ℝ) * (t - inNeighborSum G (seq (φ m)) i) := by
        have : η < t - inNeighborSum G (seq (φ m)) i := by linarith
        have hφ0 : (0 : ℝ) ≤ (φ m : ℝ) := Nat.cast_nonneg _
        nlinarith
      rw [← hfixm, min_eq_left hge, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
    exact tendsto_nhds_unique (hcoord i)
      (tendsto_const_nhds.congr' (hevOne.mono fun _ h ↦ h.symm))

end ThresholdGames

/-! ### Section 5: Divisible Public Goods Games & Brouwer Existence -/

section Divisible

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Normalized best-response function $b_i(s_{-i}) = \max\{1 - \sum_{j \in N_i} s_j, 0\}$ for a
divisible summation public goods game with marginal-benefit threshold $\alpha = 1$ (Section 5.1,
`main.tex:755-773`). -/
@[expose] def divisibleSumBestResponse (G : Digraph V) [DecidableRel G.Adj] (s : V → ℝ) (i : V) :
    ℝ :=
  max (1 - inNeighborSum G s i) 0

theorem divisibleSumBestResponse_eq_max (G : Digraph V) [DecidableRel G.Adj] (s : V → ℝ) (i : V) :
    divisibleSumBestResponse G s i = max (1 - inNeighborSum G s i) 0 := rfl

theorem abs_divisibleSumBestResponse_sub_le (G : Digraph V) [DecidableRel G.Adj]
    (s t : V → ℝ) (i : V) :
    |divisibleSumBestResponse G s i - divisibleSumBestResponse G t i| ≤
      |inNeighborSum G s i - inNeighborSum G t i| := by
  unfold divisibleSumBestResponse
  rcases le_total (1 - inNeighborSum G s i) 0 with hs | hs <;>
    rcases le_total (1 - inNeighborSum G t i) 0 with ht | ht
  · rw [max_eq_right hs, max_eq_right ht, sub_self, abs_zero]; exact abs_nonneg _
  · rw [max_eq_right hs, max_eq_left ht, abs_of_nonpos (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hs, max_eq_right ht, abs_of_nonneg (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left hs, max_eq_left ht,
      show (1 - inNeighborSum G s i) - (1 - inNeighborSum G t i) =
        -(inNeighborSum G s i - inNeighborSum G t i) by ring, abs_neg]

theorem divisibleSumBestResponse_nonneg (G : Digraph V) [DecidableRel G.Adj] (s : V → ℝ) (i : V) :
    0 ≤ divisibleSumBestResponse G s i :=
  le_max_right _ _

theorem divisibleSumBestResponse_le_one (G : Digraph V) [DecidableRel G.Adj] {s : V → ℝ}
    (hs : ∀ j, 0 ≤ s j) (i : V) :
    divisibleSumBestResponse G s i ≤ 1 := by
  unfold divisibleSumBestResponse inNeighborSum
  have hsum : 0 ≤ ∑ j ∈ inNeighbors G i, s j := Finset.sum_nonneg fun j _ ↦ hs j
  exact max_le (by linarith) (by norm_num)

/-- Exact pure Nash equilibrium of the normalized divisible summation public goods game. -/
@[expose] def IsDivisibleSumPureNash (G : Digraph V) [DecidableRel G.Adj] (s : V → ℝ) : Prop :=
  (∀ i : V, 0 ≤ s i) ∧ ∀ i : V, s i = divisibleSumBestResponse G s i

/-- **$\varepsilon$-approximate pure Nash equilibrium** of the divisible summation public goods
game: $s_i \ge 0$ and $|s_i - b_i(s_{-i})| \le \varepsilon$ (`main.tex:772`). -/
@[expose] def IsApproxDivisibleSumPureNE (G : Digraph V) [DecidableRel G.Adj] (ε : ℝ)
    (s : V → ℝ) : Prop :=
  (∀ i : V, 0 ≤ s i) ∧ ∀ i : V, |s i - divisibleSumBestResponse G s i| ≤ ε

theorem IsDivisibleSumPureNash.isApproxDivisibleSumPureNE {G : Digraph V} [DecidableRel G.Adj]
    {s : V → ℝ} (h : IsDivisibleSumPureNash G s) {ε : ℝ} (hε : 0 ≤ ε) :
    IsApproxDivisibleSumPureNE G ε s :=
  ⟨h.1, fun i ↦ by rw [h.2 i, sub_self, abs_zero]; exact hε⟩

theorem IsDivisibleSumPureNash.le_one {G : Digraph V} [DecidableRel G.Adj] {s : V → ℝ}
    (h : IsDivisibleSumPureNash G s) (i : V) : s i ≤ 1 := by
  rw [h.2 i]
  exact divisibleSumBestResponse_le_one G h.1 i

/-- **Existence of pure Nash equilibria for divisible summation games in directed networks**
(Section 5.1, `main.tex:769`, footnote 3): proved unconditionally via Brouwer's fixed-point
theorem on `[0, 1]^V`. -/
theorem exists_isDivisibleSumPureNash (G : Digraph V) [DecidableRel G.Adj] :
    ∃ s : V → ℝ, IsDivisibleSumPureNash G s := by
  let step : (V → ℝ) → (V → ℝ) := fun x i ↦ divisibleSumBestResponse G x i
  have hcont : Continuous step := by
    refine continuous_pi fun i ↦ ?_
    have hsum : Continuous fun x : V → ℝ ↦ inNeighborSum G x i := by
      unfold inNeighborSum
      exact continuous_finsetSum _ fun j _ ↦ continuous_apply j
    exact (continuous_const.sub hsum).max continuous_const
  have hmaps : Set.MapsTo step (Set.Icc 0 1) (Set.Icc 0 1) := by
    intro x hx
    exact ⟨fun i ↦ divisibleSumBestResponse_nonneg G x i,
      fun i ↦ divisibleSumBestResponse_le_one G hx.1 i⟩
  obtain ⟨x, hxC, hfx⟩ := Cslib.Brouwer.exists_isFixedPt_cube_of_finite hmaps hcont.continuousOn
  exact ⟨x, hxC.1, fun i ↦ (congrFun hfx i).symm⟩

end Divisible

/-! ### Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Non-degenerate 3-vertex directed path `0 → 1 → 2` witness: satisfies looplessness and admits a
strictly nontrivial pure Nash equilibrium `(true, false, true)` under max utility with `p = 1/2`. -/
theorem witness_path3_maxPureNash :
    let G : Digraph (Fin 3) := { Adj := fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) }
    let _ : DecidableRel G.Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))
    IsLoopless G ∧ HasPureNash G maxComposition (1 / 2) := by
  intro G _
  refine ⟨?_, ⟨fun i ↦ i ≠ 1, ?_⟩⟩
  · intro i hi; fin_cases i <;> simp [G] at hi
  · rw [isPureNash_maxComposition_iff G (by norm_num) (by norm_num)]
    intro i
    fin_cases i <;> simp [inNeighbors, G]

end Papers.arxiv_2106_00718
