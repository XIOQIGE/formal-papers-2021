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

public import Papers.arxiv_2112_04549.Defs
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reconstruction of General Bounded-Degree Graphs (Section 6, Proof of Theorem 6)

Formalizes Section 6 of Mathieu and Zhou (`arXiv:2112.04549`), proving that `SIMPLE` reconstructs
any connected graph of bounded degree `Δ = O(polylog n)` in `Õ(n^{5/3})` expected distance queries
and `2` parallel rounds using `s = ⌈n^{2/3}⌉`.

## Main definitions

* `badAt`: the set `B(a) = {b ∈ V | {a, b} ∈ B}` of vertices having few distinguishers with `a`.
* `spParent`, `spAncestor`, `spMidpoint`: shortest-path tree rooted at `a` and midpoint vertices
  `δ(a, m) = ⌊δ(a, b) / 2⌋`.
* `badAtMidpoint`, `midpoints`: the partition `B(a) = ⋃_{m ∈ M(a)} B(a, m)`.

## Main results

* `card_badAtMidpoint_even_le` (`\label{lem:simple-1}`, even-distance case):
  `|B_even(a, m)| ≤ 3 Δ n (log₂ n) / s`.
* `card_badAtMidpoint_le` (`\label{lem:simple-1}`, general even+odd case):
  `|B(a, m)| ≤ 3 Δ² n (log₂ n) / s`.
* `card_midpoints_le`: `|M(a)| ≤ 3 Δ n (log₂ n) / s`.
* `card_badAt_le`: `|B(a)| ≤ 9 Δ³ n² (log₂ n)² / s²`.
* `simpleAlgo_boundedDegree_queryComplexity`: `SIMPLE` with `s = ⌈n^{2/3}⌉`
  uses `Õ(n^{5/3})` expected distance queries and `2` parallel rounds on connected graphs of
  degree `Δ = O(polylog n)`.
-/

public section

open Finset Filter Asymptotics
open scoped BigOperators Topology

namespace Papers.arxiv_2112_04549

section ShortestPathTree

variable {V : Type*}

/-- Parent map of a shortest-path tree rooted at `a` in a connected graph `G`:
`spParent G hconn a a = a`, and for `b ≠ a`, `G.Adj (spParent b) b` with
`G.dist a (spParent b) + 1 = G.dist a b`. -/
noncomputable def spParent (G : SimpleGraph V) (hconn : G.Connected) (a : V) (b : V) : V := by
  classical
  exact if hba : b = a then a
  else
    have hpos : 0 < G.dist a b :=
      Nat.pos_of_ne_zero fun h0 ↦ hba ((hconn a b).dist_eq_zero_iff.mp h0).symm
    have hed : G.edist a b = ((G.dist a b - 1 : ℕ) : ℕ∞) + 1 := by
      rw [← (hconn a b).coe_dist_eq_edist]
      exact_mod_cast (Nat.sub_add_cancel hpos).symm
    (SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one hed).choose

theorem spParent_root (G : SimpleGraph V) (hconn : G.Connected) (a : V) :
    spParent G hconn a a = a := by
  classical
  simp [spParent]

theorem spParent_adj {G : SimpleGraph V} (hconn : G.Connected) (a : V) {b : V} (hba : b ≠ a) :
    G.Adj (spParent G hconn a b) b := by
  classical
  unfold spParent
  rw [dite_eq_right hba]
  have hpos : 0 < G.dist a b :=
    Nat.pos_of_ne_zero fun h0 ↦ hba ((hconn a b).dist_eq_zero_iff.mp h0).symm
  have hed : G.edist a b = ((G.dist a b - 1 : ℕ) : ℕ∞) + 1 := by
    rw [← (hconn a b).coe_dist_eq_edist]
    exact_mod_cast (Nat.sub_add_cancel hpos).symm
  exact (SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one hed).choose_spec.1

theorem dist_spParent {G : SimpleGraph V} (hconn : G.Connected) (a : V) {b : V} (hba : b ≠ a) :
    G.dist a (spParent G hconn a b) = G.dist a b - 1 := by
  classical
  unfold spParent
  rw [dite_eq_right hba]
  have hpos : 0 < G.dist a b :=
    Nat.pos_of_ne_zero fun h0 ↦ hba ((hconn a b).dist_eq_zero_iff.mp h0).symm
  have hed : G.edist a b = ((G.dist a b - 1 : ℕ) : ℕ∞) + 1 := by
    rw [← (hconn a b).coe_dist_eq_edist]
    exact_mod_cast (Nat.sub_add_cancel hpos).symm
  have hspec := (SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one hed).choose_spec.2
  rw [← (hconn a _).coe_dist_eq_edist] at hspec
  exact Nat.cast_injective hspec

/-- The `k`-th ancestor of `b` along the shortest-path tree rooted at `a`. -/
noncomputable def spAncestor (G : SimpleGraph V) (hconn : G.Connected) (a b : V) (k : ℕ) : V :=
  (spParent G hconn a)^[k] b

theorem spAncestor_zero (G : SimpleGraph V) (hconn : G.Connected) (a b : V) :
    spAncestor G hconn a b 0 = b := by
  rfl

theorem spAncestor_succ (G : SimpleGraph V) (hconn : G.Connected) (a b : V) (k : ℕ) :
    spAncestor G hconn a b (k + 1) = spParent G hconn a (spAncestor G hconn a b k) := by
  exact Function.iterate_succ_apply' _ k b

/-- For `k ≤ δ(a, b)`, the `k`-th ancestor lies on a shortest `a`-to-`b` path at distance
`δ(a, b) - k` from `a` and `k` from `b`. -/
theorem dist_spAncestor {G : SimpleGraph V} (hconn : G.Connected) (a b : V) {k : ℕ}
    (hk : k ≤ G.dist a b) :
    G.dist a (spAncestor G hconn a b k) = G.dist a b - k ∧
      G.dist (spAncestor G hconn a b k) b = k := by
  induction k with
  | zero =>
    simp [spAncestor_zero]
  | succ k ih =>
    obtain ⟨hda, hdb⟩ := ih (Nat.le_of_succ_le hk)
    set x := spAncestor G hconn a b k
    have hxa : x ≠ a := by
      intro hx
      rw [hx, SimpleGraph.dist_self] at hda
      omega
    have hadj : G.Adj (spParent G hconn a x) x := spParent_adj hconn a hxa
    have hda' : G.dist a (spParent G hconn a x) = G.dist a b - (k + 1) := by
      rw [dist_spParent hconn a hxa, hda]
      omega
    have hle : G.dist (spParent G hconn a x) b ≤ k + 1 := by
      calc G.dist (spParent G hconn a x) b
          ≤ G.dist (spParent G hconn a x) x + G.dist x b := hconn.dist_triangle
        _ = 1 + k := by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj, hdb]
        _ = k + 1 := Nat.add_comm 1 k
    have hge : k + 1 ≤ G.dist (spParent G hconn a x) b := by
      have htri := hconn.dist_triangle (u := a) (v := spParent G hconn a x) (w := b)
      omega
    rw [spAncestor_succ]
    exact ⟨hda', le_antisymm hle hge⟩

/-- Midpoint vertex `m` of the shortest `a`-to-`b` path in the shortest-path tree rooted at `a`,
defined so that `δ(a, m) = ⌊δ(a, b) / 2⌋` (`main.tex:989`). -/
noncomputable def spMidpoint (G : SimpleGraph V) (hconn : G.Connected) (a b : V) : V :=
  spAncestor G hconn a b (G.dist a b - G.dist a b / 2)

theorem dist_spMidpoint_left {G : SimpleGraph V} (hconn : G.Connected) (a b : V) :
    G.dist a (spMidpoint G hconn a b) = G.dist a b / 2 := by
  have h := (dist_spAncestor hconn a b (Nat.sub_le (G.dist a b) (G.dist a b / 2))).1
  have hle : G.dist a b / 2 ≤ G.dist a b := Nat.div_le_self _ 2
  unfold spMidpoint
  omega

theorem dist_spMidpoint_right {G : SimpleGraph V} (hconn : G.Connected) (a b : V) :
    G.dist (spMidpoint G hconn a b) b = G.dist a b - G.dist a b / 2 :=
  (dist_spAncestor hconn a b (Nat.sub_le (G.dist a b) (G.dist a b / 2))).2

end ShortestPathTree

/-! ### Section 6 Sets `B(a)`, `B(a, m)`, `M(a)` and Lemmas 12–14 -/

section BoundedDegreeLemmas

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set `B(a) = {b ∈ V | {a, b} ∈ B}` (`main.tex:852`). -/
noncomputable def badAt (G : SimpleGraph V) (s : ℕ) (a : V) : Finset V := by
  classical
  exact Finset.univ.filter fun b ↦ s(a, b) ∈ badPairs G s

theorem mem_badAt {G : SimpleGraph V} {s : ℕ} {a b : V} :
    b ∈ badAt G s a ↔ s(a, b) ∈ badPairs G s := by
  classical
  simp [badAt]

theorem card_badPairs_le_sum_card_badAt (G : SimpleGraph V) (s : ℕ) :
    (badPairs G s).card ≤ ∑ a : V, (badAt G s a).card := by
  classical
  have hsub : badPairs G s ⊆ Finset.univ.biUnion fun a : V ↦
      (badAt G s a).image fun b ↦ s(a, b) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a,
        Finset.mem_image.mpr ⟨b, mem_badAt.mpr he, rfl⟩⟩
  calc (badPairs G s).card
      ≤ (Finset.univ.biUnion fun a : V ↦ (badAt G s a).image fun b ↦ s(a, b)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ a : V, ((badAt G s a).image fun b ↦ s(a, b)).card := Finset.card_biUnion_le
    _ ≤ ∑ a : V, (badAt G s a).card :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le

/-- Vertices `b ∈ B(a)` whose shortest `a`-to-`b` path has midpoint `m` (`main.tex:889`). -/
noncomputable def badAtMidpoint (G : SimpleGraph V) (hconn : G.Connected) (s : ℕ) (a m : V) :
    Finset V := by
  classical
  exact (badAt G s a).filter fun b ↦ spMidpoint G hconn a b = m

/-- Even-distance subset of `B(a, m)` (`δ(a, b)` even, `main.tex:885`). -/
noncomputable def badAtMidpointEven (G : SimpleGraph V) (hconn : G.Connected) (s : ℕ) (a m : V) :
    Finset V := by
  classical
  exact (badAtMidpoint G hconn s a m).filter fun b ↦ Even (G.dist a b)

/-- Odd-distance subset of `B(a, m)`. -/
noncomputable def badAtMidpointOdd (G : SimpleGraph V) (hconn : G.Connected) (s : ℕ) (a m : V) :
    Finset V := by
  classical
  exact (badAtMidpoint G hconn s a m).filter fun b ↦ Odd (G.dist a b)

/-- Set `M(a) = {m ∈ V | B(a, m) ≠ ∅}` of active midpoints (`main.tex:891`). -/
noncomputable def midpoints (G : SimpleGraph V) (hconn : G.Connected) (s : ℕ) (a : V) :
    Finset V := by
  classical
  exact Finset.univ.filter fun m ↦ (badAtMidpoint G hconn s a m).Nonempty

theorem mem_badAtMidpoint {G : SimpleGraph V} {hconn : G.Connected} {s : ℕ} {a m b : V} :
    b ∈ badAtMidpoint G hconn s a m ↔ b ∈ badAt G s a ∧ spMidpoint G hconn a b = m := by
  classical
  simp [badAtMidpoint]

theorem mem_midpoints {G : SimpleGraph V} {hconn : G.Connected} {s : ℕ} {a m : V} :
    m ∈ midpoints G hconn s a ↔ (badAtMidpoint G hconn s a m).Nonempty := by
  classical
  simp [midpoints]

/-- Equation : `B(a) = ⋃_{m ∈ M(a)} B(a, m)`. -/
theorem badAt_eq_biUnion_badAtMidpoint (G : SimpleGraph V) (hconn : G.Connected) (s : ℕ) (a : V) :
    badAt G s a = (midpoints G hconn s a).biUnion fun m ↦ badAtMidpoint G hconn s a m := by
  ext b
  simp only [Finset.mem_biUnion, mem_midpoints, mem_badAtMidpoint]
  constructor
  · intro hb
    exact ⟨spMidpoint G hconn a b, ⟨b, mem_badAtMidpoint.mpr ⟨hb, rfl⟩⟩, hb, rfl⟩
  · rintro ⟨_, _, hb, _⟩
    exact hb

/-- Every `b ∈ B(a)` has `2 ≤ G.dist a b`. -/
private theorem two_le_dist_of_mem_badAt {G : SimpleGraph V} (hconn : G.Connected)
    {s : ℕ} {a b : V} (hb : b ∈ badAt G s a) : 2 ≤ G.dist a b := by
  have hmem := (mem_badPairs_mk.mp (mem_badAt.mp hb)).2.1
  rw [← (hconn a b).coe_dist_eq_edist] at hmem
  exact_mod_cast hmem

/-- Every `b ∈ B(a)` satisfies `|D(a, b)| ≤ 3 n (log₂ n) / s`. -/
private theorem card_distinguishers_le_of_mem_badAt {G : SimpleGraph V}
    {s : ℕ} {a b : V} (hb : b ∈ badAt G s a) :
    ((distinguishers G a b).card : ℝ) ≤
      3 * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ) :=
  (mem_badPairs_mk.mp (mem_badAt.mp hb)).2.2

/-- Every active midpoint `m ∈ M(a)` satisfies `1 ≤ G.dist a m` (hence `m ≠ a`). -/
private theorem one_le_dist_of_mem_midpoints {G : SimpleGraph V} (hconn : G.Connected)
    {s : ℕ} {a m : V} (hm : m ∈ midpoints G hconn s a) : 1 ≤ G.dist a m := by
  obtain ⟨b, hb⟩ := mem_midpoints.mp hm
  obtain ⟨hba, hmid⟩ := mem_badAtMidpoint.mp hb
  have hd2 := two_le_dist_of_mem_badAt hconn hba
  rw [← hmid, dist_spMidpoint_left hconn a b]
  omega

/-- Key distinguishing lemma for `B_even(a, m)`: if `b₀, b₁ ∈ B_even(a, m)`
share the same `1`-step descendant `m'` after `m`, then `b₁ ∈ D(a, b₀)`. -/
private theorem mem_distinguishers_of_same_step1 {G : SimpleGraph V} (hconn : G.Connected)
    {s : ℕ} {a m m' b₀ b₁ : V}
    (hb₀ : b₀ ∈ badAtMidpointEven G hconn s a m)
    (hb₁ : b₁ ∈ badAtMidpointEven G hconn s a m)
    (hm'₀ : spAncestor G hconn a b₀ (G.dist a b₀ - (G.dist a b₀ / 2 + 1)) = m')
    (hm'₁ : spAncestor G hconn a b₁ (G.dist a b₁ - (G.dist a b₁ / 2 + 1)) = m') :
    b₁ ∈ distinguishers G a b₀ := by
  classical
  have hb₀' := Finset.mem_filter.mp hb₀
  have hb₁' := Finset.mem_filter.mp hb₁
  obtain ⟨hba₀, hmid₀⟩ := mem_badAtMidpoint.mp hb₀'.1
  obtain ⟨hba₁, hmid₁⟩ := mem_badAtMidpoint.mp hb₁'.1
  have h2₀ := two_le_dist_of_mem_badAt hconn hba₀
  have h2₁ := two_le_dist_of_mem_badAt hconn hba₁
  have hl₀ : G.dist a b₀ / 2 = G.dist a m := by rw [← hmid₀, dist_spMidpoint_left hconn a b₀]
  have hl₁ : G.dist a b₁ / 2 = G.dist a m := by rw [← hmid₁, dist_spMidpoint_left hconn a b₁]
  obtain ⟨k₀, hk₀⟩ := hb₀'.2
  obtain ⟨k₁, hk₁⟩ := hb₁'.2
  have hd₀ : G.dist a b₀ = 2 * G.dist a m := by omega
  have hd₁ : G.dist a b₁ = 2 * G.dist a m := by omega
  have hle₀ : G.dist a b₀ - (G.dist a b₀ / 2 + 1) ≤ G.dist a b₀ := Nat.sub_le _ _
  have hle₁ : G.dist a b₁ - (G.dist a b₁ / 2 + 1) ≤ G.dist a b₁ := Nat.sub_le _ _
  have ⟨_, hdm'b₀⟩ := dist_spAncestor hconn a b₀ hle₀
  have ⟨_, hdm'b₁⟩ := dist_spAncestor hconn a b₁ hle₁
  rw [hm'₀] at hdm'b₀
  rw [hm'₁] at hdm'b₁
  have htri : G.dist b₁ b₀ ≤ G.dist b₁ m' + G.dist m' b₀ := hconn.dist_triangle
  rw [SimpleGraph.dist_comm (u := b₁) (v := m'), hdm'b₁, hdm'b₀] at htri
  rw [mem_distinguishers, distinguishes_iff_dist_add_two_of_connected hconn]
  right
  rw [SimpleGraph.dist_comm (u := b₁) (v := a)]
  omega

/-- Key distinguishing lemma for `B_odd(a, m)` (`main.tex:992`): if `b₀, b₁ ∈ B_odd(a, m)` share
the same `2`-step descendant `m₂` after `m`, then `b₁ ∈ D(a, b₀)`. -/
private theorem mem_distinguishers_of_same_step2 {G : SimpleGraph V} (hconn : G.Connected)
    {s : ℕ} {a m m₂ b₀ b₁ : V}
    (hb₀ : b₀ ∈ badAtMidpointOdd G hconn s a m)
    (hb₁ : b₁ ∈ badAtMidpointOdd G hconn s a m)
    (hm₂₀ : spAncestor G hconn a b₀ (G.dist a b₀ - (G.dist a b₀ / 2 + 2)) = m₂)
    (hm₂₁ : spAncestor G hconn a b₁ (G.dist a b₁ - (G.dist a b₁ / 2 + 2)) = m₂) :
    b₁ ∈ distinguishers G a b₀ := by
  classical
  have hb₀' := Finset.mem_filter.mp hb₀
  have hb₁' := Finset.mem_filter.mp hb₁
  obtain ⟨hba₀, hmid₀⟩ := mem_badAtMidpoint.mp hb₀'.1
  obtain ⟨hba₁, hmid₁⟩ := mem_badAtMidpoint.mp hb₁'.1
  have h2₀ := two_le_dist_of_mem_badAt hconn hba₀
  have h2₁ := two_le_dist_of_mem_badAt hconn hba₁
  have hl₀ : G.dist a b₀ / 2 = G.dist a m := by rw [← hmid₀, dist_spMidpoint_left hconn a b₀]
  have hl₁ : G.dist a b₁ / 2 = G.dist a m := by rw [← hmid₁, dist_spMidpoint_left hconn a b₁]
  obtain ⟨k₀, hk₀⟩ := hb₀'.2
  obtain ⟨k₁, hk₁⟩ := hb₁'.2
  have hd₀ : G.dist a b₀ = 2 * G.dist a m + 1 := by omega
  have hd₁ : G.dist a b₁ = 2 * G.dist a m + 1 := by omega
  have hle₀ : G.dist a b₀ - (G.dist a b₀ / 2 + 2) ≤ G.dist a b₀ := Nat.sub_le _ _
  have hle₁ : G.dist a b₁ - (G.dist a b₁ / 2 + 2) ≤ G.dist a b₁ := Nat.sub_le _ _
  have ⟨_, hdm₂b₀⟩ := dist_spAncestor hconn a b₀ hle₀
  have ⟨_, hdm₂b₁⟩ := dist_spAncestor hconn a b₁ hle₁
  rw [hm₂₀] at hdm₂b₀
  rw [hm₂₁] at hdm₂b₁
  have htri : G.dist b₁ b₀ ≤ G.dist b₁ m₂ + G.dist m₂ b₀ := hconn.dist_triangle
  rw [SimpleGraph.dist_comm (u := b₁) (v := m₂), hdm₂b₁, hdm₂b₀] at htri
  rw [mem_distinguishers, distinguishes_iff_dist_add_two_of_connected hconn]
  right
  rw [SimpleGraph.dist_comm (u := b₁) (v := a)]
  omega

/-- Fiber bound: if `A` maps via `f` into a finite set `C` and every nonempty fiber `f⁻¹(c) ∩ A`
has cardinality `≤ τ` (with `0 ≤ τ`), then `|A| ≤ |C| * τ`. -/
private theorem card_le_mul_of_mapsTo_fibers {α β : Type*} [DecidableEq β]
    {A : Finset α} {C : Finset β} (f : α → β) {τ : ℝ}
    (hmap : ∀ x ∈ A, f x ∈ C)
    (hfib : ∀ c ∈ C, ((A.filter fun x ↦ f x = c).card : ℝ) ≤ τ) :
    (A.card : ℝ) ≤ (C.card : ℝ) * τ := by
  have hsum : (A.card : ℝ) = ∑ c ∈ C, ((A.filter fun x ↦ f x = c).card : ℝ) := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise hmap)
  rw [hsum]
  calc ∑ c ∈ C, ((A.filter fun x ↦ f x = c).card : ℝ)
      ≤ ∑ _c ∈ C, τ := Finset.sum_le_sum hfib
    _ = (C.card : ℝ) * τ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Sharp **Lemma 13 (`\label{lem:simple-1}`, even-distance case)**:
for any `m ∈ M(a)`, `|B_even(a, m)| ≤ (Δ - 1) * (3 n log₂ n / s) ≤ 3 Δ n (log₂ n) / s`. -/
theorem card_badAtMidpointEven_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {Δ s : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (a m : V) :
    ((badAtMidpointEven G hconn s a m).card : ℝ) ≤
      ((Δ - 1 : ℕ) : ℝ) * (3 * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ)) := by
  classical
  by_cases hemp : (badAtMidpointEven G hconn s a m).Nonempty
  · obtain ⟨b_ex, hb_ex⟩ := hemp
    have hm_mem : m ∈ midpoints G hconn s a :=
      mem_midpoints.mpr ⟨b_ex, (Finset.mem_filter.mp hb_ex).1⟩
    have hm_dist : 1 ≤ G.dist a m := one_le_dist_of_mem_midpoints hconn hm_mem
    have hma : m ≠ a := by
      intro h; rw [h, SimpleGraph.dist_self] at hm_dist; omega
    let C : Finset V := (G.neighborFinset m).erase (spParent G hconn a m)
    have hC_card : C.card ≤ Δ - 1 := by
      have hp_mem : spParent G hconn a m ∈ G.neighborFinset m :=
        (G.mem_neighborFinset m _).mpr (spParent_adj hconn a hma).symm
      rw [Finset.card_erase_of_mem hp_mem, G.card_neighborFinset_eq_degree]
      exact Nat.sub_le_sub_right (hdeg m) 1
    let step1 : V → V := fun b ↦ spAncestor G hconn a b (G.dist a b - (G.dist a b / 2 + 1))
    have hmap : ∀ b ∈ badAtMidpointEven G hconn s a m, step1 b ∈ C := by
      intro b hb
      have hb' := Finset.mem_filter.mp hb
      obtain ⟨hba, hmid⟩ := mem_badAtMidpoint.mp hb'.1
      have hd2 := two_le_dist_of_mem_badAt hconn hba
      have hl : G.dist a b / 2 = G.dist a m := by rw [← hmid, dist_spMidpoint_left hconn a b]
      have hsub_eq : G.dist a b - G.dist a b / 2 =
          (G.dist a b - (G.dist a b / 2 + 1)) + 1 := by omega
      have hpar : spParent G hconn a (step1 b) = m := by
        rw [← hmid, spMidpoint, hsub_eq, spAncestor_succ]
      have hdist_step1 : G.dist a (step1 b) = G.dist a m + 1 := by
        have h := (dist_spAncestor hconn a b (Nat.sub_le (G.dist a b) (G.dist a b / 2 + 1))).1
        dsimp only [step1]
        omega
      have hne_a : step1 b ≠ a := by
        intro h; rw [h, SimpleGraph.dist_self] at hdist_step1; omega
      have hadj : G.Adj m (step1 b) := by
        rw [← hpar]; exact spParent_adj hconn a hne_a
      have hne_p : step1 b ≠ spParent G hconn a m := by
        intro h
        have hp := dist_spParent hconn a hma
        rw [h] at hdist_step1
        omega
      exact Finset.mem_erase.mpr ⟨hne_p, (G.mem_neighborFinset m _).mpr hadj⟩
    have hfib : ∀ c ∈ C, (((badAtMidpointEven G hconn s a m).filter fun b ↦ step1 b = c).card : ℝ) ≤
        3 * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ) := by
      intro c _
      by_cases hf : ((badAtMidpointEven G hconn s a m).filter fun b ↦ step1 b = c).Nonempty
      · obtain ⟨b₀, hb₀⟩ := hf
        have hb₀_mem := (Finset.mem_filter.mp hb₀).1
        have hb₀_eq := (Finset.mem_filter.mp hb₀).2
        have hsub : ((badAtMidpointEven G hconn s a m).filter fun b ↦ step1 b = c) ⊆
            distinguishers G a b₀ := by
          intro b₁ hb₁
          have hb₁_mem := (Finset.mem_filter.mp hb₁).1
          have hb₁_eq := (Finset.mem_filter.mp hb₁).2
          exact mem_distinguishers_of_same_step1 hconn hb₀_mem hb₁_mem hb₀_eq hb₁_eq
        have hle1 : (((badAtMidpointEven G hconn s a m).filter fun b ↦ step1 b = c).card : ℝ) ≤
            ((distinguishers G a b₀).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        exact hle1.trans (card_distinguishers_le_of_mem_badAt
          (mem_badAtMidpoint.mp (Finset.mem_filter.mp hb₀_mem).1).1)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hf, Finset.card_empty, Nat.cast_zero]
        have h0 := card_distinguishers_le_of_mem_badAt
          (mem_badAtMidpoint.mp (Finset.mem_filter.mp hb_ex).1).1
        exact (Nat.cast_nonneg _).trans h0
    have hτ_nonneg : 0 ≤ 3 * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ) :=
      (Nat.cast_nonneg _).trans (card_distinguishers_le_of_mem_badAt
        (mem_badAtMidpoint.mp (Finset.mem_filter.mp hb_ex).1).1)
    calc ((badAtMidpointEven G hconn s a m).card : ℝ)
        ≤ (C.card : ℝ) * (3 * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ)) :=
          card_le_mul_of_mapsTo_fibers step1 hmap hfib
      _ ≤ ((Δ - 1 : ℕ) : ℝ) * (3 * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hC_card) hτ_nonneg
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, Nat.cast_zero]
    by_cases hn : 1 ≤ Fintype.card V
    · have hlog : 0 ≤ log2 (Fintype.card V) := log2_nonneg (by exact_mod_cast hn)
      positivity
    · have h0 : Fintype.card V = 0 := by omega
      simp [h0]

/-- **Lemma 13 (`\label{lem:simple-1}`, even-distance paper bound)**:
`|B_even(a, m)| ≤ 3 Δ n (log₂ n) / s`. -/
theorem card_badAtMidpoint_even_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {Δ s : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (a m : V) :
    ((badAtMidpointEven G hconn s a m).card : ℝ) ≤
      3 * (Δ : ℝ) * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ) := by
  have h1 := card_badAtMidpointEven_le (s := s) hconn hdeg a m
  have hn : 1 ≤ Fintype.card V := by
    have : Nonempty V := hconn.nonempty
    exact Fintype.card_pos
  have hτ : 0 ≤ 3 * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ) := by
    have hlog : 0 ≤ log2 (Fintype.card V) := log2_nonneg (by exact_mod_cast hn)
    positivity
  have hsub : ((Δ - 1 : ℕ) : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast Nat.sub_le Δ 1
  calc ((badAtMidpointEven G hconn s a m).card : ℝ)
      ≤ ((Δ - 1 : ℕ) : ℝ) * (3 * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ)) := h1
    _ ≤ (Δ : ℝ) * (3 * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ)) :=
        mul_le_mul_of_nonneg_right hsub hτ
    _ = 3 * (Δ : ℝ) * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ) := by ring

/-- Odd-distance counterpart of **Lemma 13 (`main.tex:992`)**:
`|B_odd(a, m)| ≤ (Δ - 1)² * (3 n log₂ n / s)`. -/
theorem card_badAtMidpointOdd_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {Δ s : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (a m : V) :
    ((badAtMidpointOdd G hconn s a m).card : ℝ) ≤
      (((Δ - 1) ^ 2 : ℕ) : ℝ) * (3 * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ)) := by
  classical
  by_cases hemp : (badAtMidpointOdd G hconn s a m).Nonempty
  · obtain ⟨b_ex, hb_ex⟩ := hemp
    have hm_mem : m ∈ midpoints G hconn s a :=
      mem_midpoints.mpr ⟨b_ex, (Finset.mem_filter.mp hb_ex).1⟩
    have hm_dist : 1 ≤ G.dist a m := one_le_dist_of_mem_midpoints hconn hm_mem
    have hma : m ≠ a := by
      intro h; rw [h, SimpleGraph.dist_self] at hm_dist; omega
    let C₁ : Finset V := (G.neighborFinset m).erase (spParent G hconn a m)
    let C₂ : Finset V := C₁.biUnion fun m₁ ↦ (G.neighborFinset m₁).erase m
    have hC₁_card : C₁.card ≤ Δ - 1 := by
      have hp_mem : spParent G hconn a m ∈ G.neighborFinset m :=
        (G.mem_neighborFinset m _).mpr (spParent_adj hconn a hma).symm
      rw [Finset.card_erase_of_mem hp_mem, G.card_neighborFinset_eq_degree]
      exact Nat.sub_le_sub_right (hdeg m) 1
    have hC₂_card : C₂.card ≤ (Δ - 1) ^ 2 := by
      calc C₂.card
          ≤ ∑ m₁ ∈ C₁, ((G.neighborFinset m₁).erase m).card := Finset.card_biUnion_le
        _ ≤ ∑ _m₁ ∈ C₁, (Δ - 1) := by
            refine Finset.sum_le_sum fun m₁ hm₁ ↦ ?_
            have hadj : G.Adj m m₁ :=
              (G.mem_neighborFinset m m₁).mp (Finset.mem_of_mem_erase hm₁)
            have hm_mem' : m ∈ G.neighborFinset m₁ :=
              (G.mem_neighborFinset m₁ m).mpr hadj.symm
            rw [Finset.card_erase_of_mem hm_mem', G.card_neighborFinset_eq_degree]
            exact Nat.sub_le_sub_right (hdeg m₁) 1
        _ = C₁.card * (Δ - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (Δ - 1) * (Δ - 1) := Nat.mul_le_mul_right (Δ - 1) hC₁_card
        _ = (Δ - 1) ^ 2 := (sq (Δ - 1)).symm
    let step2 : V → V := fun b ↦ spAncestor G hconn a b (G.dist a b - (G.dist a b / 2 + 2))
    let step1 : V → V := fun b ↦ spAncestor G hconn a b (G.dist a b - (G.dist a b / 2 + 1))
    have hmap : ∀ b ∈ badAtMidpointOdd G hconn s a m, step2 b ∈ C₂ := by
      intro b hb
      have hb' := Finset.mem_filter.mp hb
      obtain ⟨hba, hmid⟩ := mem_badAtMidpoint.mp hb'.1
      have hd2 := two_le_dist_of_mem_badAt hconn hba
      obtain ⟨k, hk⟩ := hb'.2
      have hd3 : 3 ≤ G.dist a b := by omega
      have hl : G.dist a b / 2 = G.dist a m := by rw [← hmid, dist_spMidpoint_left hconn a b]
      have hsub1 : G.dist a b - G.dist a b / 2 = (G.dist a b - (G.dist a b / 2 + 1)) + 1 := by omega
      have hsub2 : G.dist a b - (G.dist a b / 2 + 1) =
          (G.dist a b - (G.dist a b / 2 + 2)) + 1 := by omega
      have hpar1 : spParent G hconn a (step1 b) = m := by
        rw [← hmid, spMidpoint, hsub1, spAncestor_succ]
      have hpar2 : spParent G hconn a (step2 b) = step1 b := by
        dsimp only [step1, step2]
        rw [hsub2, spAncestor_succ]
      have hdist1 : G.dist a (step1 b) = G.dist a m + 1 := by
        have h := (dist_spAncestor hconn a b (Nat.sub_le (G.dist a b) (G.dist a b / 2 + 1))).1
        dsimp only [step1]; omega
      have hdist2 : G.dist a (step2 b) = G.dist a m + 2 := by
        have h := (dist_spAncestor hconn a b (Nat.sub_le (G.dist a b) (G.dist a b / 2 + 2))).1
        dsimp only [step2]; omega
      have hne1 : step1 b ≠ a := by intro h; rw [h, SimpleGraph.dist_self] at hdist1; omega
      have hne2 : step2 b ≠ a := by intro h; rw [h, SimpleGraph.dist_self] at hdist2; omega
      have hadj1 : G.Adj m (step1 b) := by rw [← hpar1]; exact spParent_adj hconn a hne1
      have hadj2 : G.Adj (step1 b) (step2 b) := by rw [← hpar2]; exact spParent_adj hconn a hne2
      have hmem1 : step1 b ∈ C₁ := by
        refine Finset.mem_erase.mpr ⟨?_, (G.mem_neighborFinset m _).mpr hadj1⟩
        intro h
        have hp := dist_spParent hconn a hma
        rw [h] at hdist1
        omega
      have hmem2 : step2 b ∈ (G.neighborFinset (step1 b)).erase m := by
        refine Finset.mem_erase.mpr ⟨?_, (G.mem_neighborFinset _ _).mpr hadj2⟩
        intro h; rw [h] at hdist2; omega
      exact Finset.mem_biUnion.mpr ⟨step1 b, hmem1, hmem2⟩
    have hfib : ∀ c ∈ C₂, (((badAtMidpointOdd G hconn s a m).filter fun b ↦ step2 b = c).card : ℝ) ≤
        3 * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ) := by
      intro c _
      by_cases hf : ((badAtMidpointOdd G hconn s a m).filter fun b ↦ step2 b = c).Nonempty
      · obtain ⟨b₀, hb₀⟩ := hf
        have hb₀_mem := (Finset.mem_filter.mp hb₀).1
        have hb₀_eq := (Finset.mem_filter.mp hb₀).2
        have hsub : ((badAtMidpointOdd G hconn s a m).filter fun b ↦ step2 b = c) ⊆
            distinguishers G a b₀ := by
          intro b₁ hb₁
          have hb₁_mem := (Finset.mem_filter.mp hb₁).1
          have hb₁_eq := (Finset.mem_filter.mp hb₁).2
          exact mem_distinguishers_of_same_step2 hconn hb₀_mem hb₁_mem hb₀_eq hb₁_eq
        have hle1 : (((badAtMidpointOdd G hconn s a m).filter fun b ↦ step2 b = c).card : ℝ) ≤
            ((distinguishers G a b₀).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        exact hle1.trans (card_distinguishers_le_of_mem_badAt
          (mem_badAtMidpoint.mp (Finset.mem_filter.mp hb₀_mem).1).1)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hf, Finset.card_empty, Nat.cast_zero]
        exact (Nat.cast_nonneg _).trans (card_distinguishers_le_of_mem_badAt
          (mem_badAtMidpoint.mp (Finset.mem_filter.mp hb_ex).1).1)
    have hτ_nonneg : 0 ≤ 3 * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ) :=
      (Nat.cast_nonneg _).trans (card_distinguishers_le_of_mem_badAt
        (mem_badAtMidpoint.mp (Finset.mem_filter.mp hb_ex).1).1)
    calc ((badAtMidpointOdd G hconn s a m).card : ℝ)
        ≤ (C₂.card : ℝ) * (3 * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ)) :=
          card_le_mul_of_mapsTo_fibers step2 hmap hfib
      _ ≤ (((Δ - 1) ^ 2 : ℕ) : ℝ) *
            (3 * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hC₂_card) hτ_nonneg
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, Nat.cast_zero]
    have hn : 1 ≤ Fintype.card V := by
      have : Nonempty V := hconn.nonempty
      exact Fintype.card_pos
    have hlog : 0 ≤ log2 (Fintype.card V) := log2_nonneg (by exact_mod_cast hn)
    positivity

/-- **Lemma 13 (`\label{lem:simple-1}`, general even+odd case, `main.tex:992-994`)**:
for every `m ∈ V`, `|B(a, m)| ≤ 3 Δ² n (log₂ n) / s`. -/
theorem card_badAtMidpoint_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {Δ s : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (a m : V) :
    ((badAtMidpoint G hconn s a m).card : ℝ) ≤
      3 * (Δ : ℝ) ^ 2 * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ) := by
  classical
  have hsub : badAtMidpoint G hconn s a m ⊆
      badAtMidpointEven G hconn s a m ∪ badAtMidpointOdd G hconn s a m := by
    intro b hb
    rcases Nat.even_or_odd (G.dist a b) with he | ho
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, he⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, ho⟩)
  have hcard_le : ((badAtMidpoint G hconn s a m).card : ℝ) ≤
      ((badAtMidpointEven G hconn s a m).card : ℝ) +
        ((badAtMidpointOdd G hconn s a m).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have heven := card_badAtMidpointEven_le (s := s) hconn hdeg a m
  have hodd := card_badAtMidpointOdd_le (s := s) hconn hdeg a m
  have hn : 1 ≤ Fintype.card V := by
    have : Nonempty V := hconn.nonempty
    exact Fintype.card_pos
  have hτ : 0 ≤ 3 * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ) := by
    have hlog : 0 ≤ log2 (Fintype.card V) := log2_nonneg (by exact_mod_cast hn)
    positivity
  have hΔ : (((Δ - 1) + (Δ - 1) ^ 2 : ℕ) : ℝ) ≤ (Δ : ℝ) ^ 2 := by
    have hnat : (Δ - 1) + (Δ - 1) ^ 2 ≤ Δ ^ 2 := by
      cases Δ with
      | zero => simp
      | succ d =>
        simp only [Nat.add_sub_cancel]
        nlinarith
    exact_mod_cast hnat
  calc ((badAtMidpoint G hconn s a m).card : ℝ)
      ≤ ((badAtMidpointEven G hconn s a m).card : ℝ) +
          ((badAtMidpointOdd G hconn s a m).card : ℝ) := hcard_le
    _ ≤ ((Δ - 1 : ℕ) : ℝ) * (3 * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ)) +
          (((Δ - 1) ^ 2 : ℕ) : ℝ) *
            (3 * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ)) :=
        add_le_add heven hodd
    _ = (((Δ - 1) + (Δ - 1) ^ 2 : ℕ) : ℝ) *
          (3 * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ)) := by
        push_cast; ring
    _ ≤ (Δ : ℝ) ^ 2 * (3 * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ)) :=
        mul_le_mul_of_nonneg_right hΔ hτ
    _ = 3 * (Δ : ℝ) ^ 2 * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ) := by ring

/-- **Lemma 14**: `|M(a)| ≤ 3 Δ n (log₂ n) / s`.
Works uniformly for both even and odd distances (`main.tex:991`). -/
theorem card_midpoints_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {Δ s : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (a : V) :
    ((midpoints G hconn s a).card : ℝ) ≤
      3 * (Δ : ℝ) * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ) := by
  classical
  by_cases hemp : (badAt G s a).Nonempty
  · obtain ⟨b_star, hb_star, hmax⟩ :=
      Finset.exists_max_image (badAt G s a) (fun b ↦ G.dist a b) hemp
    let X : Finset V := (midpoints G hconn s a).image (spParent G hconn a)
    have hM_le : (midpoints G hconn s a).card ≤ Δ * X.card := by
      have hsub : midpoints G hconn s a ⊆ X.biUnion fun x ↦ G.neighborFinset x := by
        intro m hm
        have hmd := one_le_dist_of_mem_midpoints hconn hm
        have hma : m ≠ a := by intro h; rw [h, SimpleGraph.dist_self] at hmd; omega
        exact Finset.mem_biUnion.mpr ⟨spParent G hconn a m,
          Finset.mem_image_of_mem _ hm,
          (G.mem_neighborFinset _ _).mpr (spParent_adj hconn a hma)⟩
      calc (midpoints G hconn s a).card
          ≤ (X.biUnion fun x ↦ G.neighborFinset x).card := Finset.card_le_card hsub
        _ ≤ ∑ x ∈ X, (G.neighborFinset x).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ X, Δ := Finset.sum_le_sum fun x _ ↦ by
            rw [G.card_neighborFinset_eq_degree]; exact hdeg x
        _ = Δ * X.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hX_sub : X ⊆ distinguishers G a b_star := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb⟩ := mem_midpoints.mp hm
      obtain ⟨hba, hmid⟩ := mem_badAtMidpoint.mp hb
      have hmd := one_le_dist_of_mem_midpoints hconn hm
      have hma : m ≠ a := by intro h; rw [h, SimpleGraph.dist_self] at hmd; omega
      have hle_b : G.dist a b ≤ G.dist a b_star := hmax b hba
      have hdm : G.dist a m ≤ G.dist a b_star / 2 := by
        rw [← hmid, dist_spMidpoint_left hconn a b]
        exact Nat.div_le_div_right hle_b
      have hdx : G.dist a (spParent G hconn a m) = G.dist a m - 1 := dist_spParent hconn a hma
      have htri : G.dist a b_star ≤
          G.dist a (spParent G hconn a m) + G.dist (spParent G hconn a m) b_star :=
        hconn.dist_triangle
      rw [mem_distinguishers, distinguishes_iff_dist_add_two_of_connected hconn]
      left
      rw [SimpleGraph.dist_comm (u := spParent G hconn a m) (v := a)]
      omega
    have hX_le : (X.card : ℝ) ≤
        3 * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ) :=
      (by exact_mod_cast Finset.card_le_card hX_sub : (X.card : ℝ) ≤
        ((distinguishers G a b_star).card : ℝ)).trans
        (card_distinguishers_le_of_mem_badAt hb_star)
    calc ((midpoints G hconn s a).card : ℝ)
        ≤ (Δ : ℝ) * (X.card : ℝ) := by exact_mod_cast hM_le
      _ ≤ (Δ : ℝ) * (3 * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ)) :=
          mul_le_mul_of_nonneg_left hX_le (Nat.cast_nonneg Δ)
      _ = 3 * (Δ : ℝ) * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ) := by ring
  · have hM_empty : midpoints G hconn s a = ∅ := by
      ext m
      simp only [mem_midpoints, Finset.notMem_empty, iff_false, Finset.not_nonempty_iff_eq_empty]
      ext b
      simp only [mem_badAtMidpoint, Finset.notMem_empty, iff_false, not_and]
      intro hb
      exact absurd ⟨b, hb⟩ hemp
    rw [hM_empty, Finset.card_empty, Nat.cast_zero]
    have hn : 1 ≤ Fintype.card V := by
      have : Nonempty V := hconn.nonempty
      exact Fintype.card_pos
    have hlog : 0 ≤ log2 (Fintype.card V) := log2_nonneg (by exact_mod_cast hn)
    positivity

/-- **Lemma 12**: for any connected graph of bounded degree `Δ` and any vertex
`a ∈ V`, `|B(a)| ≤ 9 Δ³ n² (log₂ n)² / s²`. -/
theorem card_badAt_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {Δ s : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) (a : V) :
    ((badAt G s a).card : ℝ) ≤
      9 * (Δ : ℝ) ^ 3 * (Fintype.card V : ℝ) ^ 2 * (log2 (Fintype.card V)) ^ 2 / (s : ℝ) ^ 2 := by
  have h1 : ((badAt G s a).card : ℝ) ≤
      ∑ m ∈ midpoints G hconn s a, ((badAtMidpoint G hconn s a m).card : ℝ) := by
    rw [badAt_eq_biUnion_badAtMidpoint G hconn s a]
    exact_mod_cast Finset.card_biUnion_le
  have h2 : ∑ m ∈ midpoints G hconn s a, ((badAtMidpoint G hconn s a m).card : ℝ) ≤
      ((midpoints G hconn s a).card : ℝ) *
        (3 * (Δ : ℝ) ^ 2 * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ)) := by
    calc ∑ m ∈ midpoints G hconn s a, ((badAtMidpoint G hconn s a m).card : ℝ)
        ≤ ∑ _m ∈ midpoints G hconn s a,
            (3 * (Δ : ℝ) ^ 2 * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ)) :=
          Finset.sum_le_sum fun m _ ↦ card_badAtMidpoint_le hconn hdeg a m
      _ = ((midpoints G hconn s a).card : ℝ) *
            (3 * (Δ : ℝ) ^ 2 * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hn : 1 ≤ Fintype.card V := by
    have : Nonempty V := hconn.nonempty
    exact Fintype.card_pos
  have hlog : 0 ≤ log2 (Fintype.card V) := log2_nonneg (by exact_mod_cast hn)
  have hnonneg : 0 ≤ 3 * (Δ : ℝ) ^ 2 * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ) := by
    positivity
  calc ((badAt G s a).card : ℝ)
      ≤ ((midpoints G hconn s a).card : ℝ) *
          (3 * (Δ : ℝ) ^ 2 * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ)) :=
        h1.trans h2
    _ ≤ (3 * (Δ : ℝ) * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ)) *
          (3 * (Δ : ℝ) ^ 2 * (Fintype.card V : ℝ) * log2 (Fintype.card V) / (s : ℝ)) :=
        mul_le_mul_of_nonneg_right (card_midpoints_le hconn hdeg a) hnonneg
    _ = 9 * (Δ : ℝ) ^ 3 * (Fintype.card V : ℝ) ^ 2 * (log2 (Fintype.card V)) ^ 2 / (s : ℝ) ^ 2 := by
        ring

end BoundedDegreeLemmas

section BoundedDegreeTheorem

/-- Bound on `|B|` for any connected graph of max degree `≤ Δ`:
`|B| ≤ 9 Δ³ n³ (log₂ n)² / s²`. -/
theorem card_badPairs_le {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {Δ s : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) :
    ((badPairs G s).card : ℝ) ≤
      9 * (Δ : ℝ) ^ 3 * (Fintype.card V : ℝ) ^ 3 * (log2 (Fintype.card V)) ^ 2 / (s : ℝ) ^ 2 := by
  classical
  calc ((badPairs G s).card : ℝ)
      ≤ ∑ a : V, ((badAt G s a).card : ℝ) := by
        exact_mod_cast card_badPairs_le_sum_card_badAt G s
    _ ≤ ∑ _a : V, (9 * (Δ : ℝ) ^ 3 * (Fintype.card V : ℝ) ^ 2 *
          (log2 (Fintype.card V)) ^ 2 / (s : ℝ) ^ 2) :=
        Finset.sum_le_sum fun a _ ↦ card_badAt_le hconn hdeg a
    _ = (Fintype.card V : ℝ) * (9 * (Δ : ℝ) ^ 3 * (Fintype.card V : ℝ) ^ 2 *
          (log2 (Fintype.card V)) ^ 2 / (s : ℝ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = 9 * (Δ : ℝ) ^ 3 * (Fintype.card V : ℝ) ^ 3 * (log2 (Fintype.card V)) ^ 2 / (s : ℝ) ^ 2 := by
        ring

/-- Expected query complexity bound for `SIMPLE(V, s)` on any connected graph of max degree `≤ Δ`
on `n ≥ 2` vertices with `1 ≤ s`. -/
theorem simpleAlgo_expected_queries_boundedDegree_le {n Δ s : ℕ} [NeZero n] (hn : 2 ≤ n)
    (hs : 1 ≤ s) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ v : Fin n, G.degree v ≤ Δ) :
    (∑ S : Fin s → Fin n,
      ((Cslib.Probability.PMF.uniformOfFintype (Fin s → Fin n) S).toReal *
        ((simpleAlgo n s S).countQueries (DistanceQuery.oracleOf G) : ℝ))) ≤
      (n : ℝ) * (s : ℝ) + (Δ : ℝ) * (n : ℝ) +
        9 * (Δ : ℝ) ^ 3 * (n : ℝ) ^ 3 * (log2 n) ^ 2 / (s : ℝ) ^ 2 + 1 / (2 * (n : ℝ)) := by
  have hedge_le : (G.edgeFinset.card : ℝ) ≤ (Δ : ℝ) * (n : ℝ) := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hle : ∑ v : Fin n, G.degree v ≤ Δ * n := by
      calc ∑ v : Fin n, G.degree v
          ≤ ∑ _v : Fin n, Δ := Finset.sum_le_sum fun v _ ↦ hdeg v
        _ = Δ * n := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            mul_comm]
    have h2 : G.edgeFinset.card ≤ Δ * n := by omega
    exact_mod_cast h2
  have hpt : ∀ S : Fin s → Fin n,
      ((simpleAlgo n s S).countQueries (DistanceQuery.oracleOf G) : ℝ) =
        ((n : ℝ) * (s : ℝ) + (G.edgeFinset.card : ℝ)) +
          1 * ((candidateEdges G S \ G.edgeFinset).card : ℝ) := by
    intro S
    rw [simpleAlgo_countQueries_eq hconn S]
    have hsub := edgeFinset_subset_candidateEdges G S
    have hsplit : (candidateEdges G S).card =
        G.edgeFinset.card + (candidateEdges G S \ G.edgeFinset).card := by
      have := Finset.card_sdiff_add_card_eq_card hsub
      omega
    rw [hsplit]
    push_cast
    ring
  have haff :
      (∑ S : Fin s → Fin n,
        ((Cslib.Probability.PMF.uniformOfFintype (Fin s → Fin n) S).toReal *
          ((simpleAlgo n s S).countQueries (DistanceQuery.oracleOf G) : ℝ))) =
      ((n : ℝ) * (s : ℝ) + (G.edgeFinset.card : ℝ)) +
        (∑ S : Fin s → Fin n,
          ((Cslib.Probability.PMF.uniformOfFintype (Fin s → Fin n) S).toReal *
            ((candidateEdges G S \ G.edgeFinset).card : ℝ))) := by
    have h := Cslib.Probability.PMF.sum_affine
      (Cslib.Probability.PMF.uniformOfFintype (Fin s → Fin n))
      ((n : ℝ) * (s : ℝ) + (G.edgeFinset.card : ℝ)) 1
      (fun S ↦ ((candidateEdges G S \ G.edgeFinset).card : ℝ))
    simp only [one_mul] at h
    convert h using 2 with S
    rw [hpt S, one_mul]
  rw [haff]
  have hB := expect_candidateEdges_sdiff_le G hconn hs
  simp only [Fintype.card_fin] at hB
  have hBa := card_badPairs_le (s := s) hconn hdeg
  simp only [Fintype.card_fin] at hBa
  have herr := choose_two_mul_exp_neg_three_log2_le hn
  linarith

/-- **Theorem 6**: on any sequence of connected graphs `G n` on `Fin n`
with bounded degree `Δ n = O(polylog n)` and parameter `s(n) = ⌈n^{2/3}⌉`,
1. `SIMPLE` reconstructs `G n` exactly for every sample `S`,
2. `SIMPLE` parallelizes in `2` rounds (`simpleParallelAlgo`), and
3. the expected number of distance queries of `SIMPLE` is `Õ(n^{5/3})`. -/
theorem simpleAlgo_boundedDegree_queryComplexity
    (Δ : ℕ → ℕ) (hΔ : IsPolylog fun n ↦ (Δ n : ℝ))
    (G : ∀ n, SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj]
    (hconn : ∀ᶠ n in atTop, (G n).Connected)
    (hdeg : ∀ᶠ n in atTop, ∀ v : Fin n, (G n).degree v ≤ Δ n) :
    let s : ℕ → ℕ := fun n ↦ Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / 3))
    (∀ᶠ n in atTop, ∀ S : Fin (s n) → Fin n,
      (simpleAlgo n (s n) S).eval (DistanceQuery.oracleOf (G n)) = (G n).edgeFinset ∧
        (simpleParallelAlgo n (s n) S).eval (G n).dist = (G n).edgeFinset ∧
        (simpleParallelAlgo n (s n) S).rounds (G n).dist = 2) ∧
    IsTildeO
      (fun n ↦
        if hn : 1 ≤ n then
          have : NeZero n := ⟨by omega⟩
          ∑ S : Fin (s n) → Fin n,
            ((Cslib.Probability.PMF.uniformOfFintype (Fin (s n) → Fin n) S).toReal *
              ((simpleAlgo n (s n) S).countQueries (DistanceQuery.oracleOf (G n)) : ℝ))
        else 0)
      (fun n ↦ (n : ℝ) ^ ((5 : ℝ) / 3)) := by
  intro s
  refine ⟨?_, ?_⟩
  · filter_upwards [hconn] with n hcn S
    have hp := simpleParallelAlgo_spec hcn S
    exact ⟨simpleAlgo_eval_eq hcn S, hp.1, hp.2.1⟩
  · rw [isPolylog_iff] at hΔ
    rw [isTildeO_iff]
    obtain ⟨k, hk⟩ := hΔ
    rw [isBigO_iff] at hk
    obtain ⟨C, hC⟩ := hk
    refine ⟨3 * k + 2, ?_⟩
    rw [isBigO_iff]
    let C₁ : ℝ := max C 1
    have hC₁_pos : 0 < C₁ := lt_of_lt_of_le (by norm_num) (le_max_right C 1)
    refine ⟨(2 + C₁ + 9 * C₁ ^ 3 + 1) * ((3 : ℝ) / 5) ^ (3 * k + 2), ?_⟩
    filter_upwards [eventually_ge_atTop 4, hconn, hdeg, hC] with n hn hcn hdn hΔn
    have hn1 : 1 ≤ n := by omega
    have hn2 : 2 ≤ n := by omega
    have : NeZero n := ⟨by omega⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_ge : (2 : ℝ) ≤ log2 n := by
      have h4 : (2 : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) := by norm_num; exact_mod_cast hn
      calc (2 : ℝ) = log2 ((2 : ℝ) ^ (2 : ℝ)) := (log2_two_rpow 2).symm
        _ ≤ log2 (n : ℝ) := log2_le_log2 (by positivity) h4
    have hlog_pos : 0 < log2 n := by linarith
    have hlog_one : 1 ≤ log2 n := by linarith
    have hs_ge : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (s n : ℝ) := Nat.le_ceil _
    have hs_pos_r : 0 < (s n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hs_ge
    have hs1 : 1 ≤ s n := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) :=
        Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
      exact_mod_cast h1.trans hs_ge
    have hs_le : (s n : ℝ) ≤ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
      have hlt := Nat.ceil_lt_add_one (Real.rpow_nonneg hn_pos.le ((2 : ℝ) / 3))
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) :=
        Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
      linarith
    have hΔ_le : (Δ n : ℝ) ≤ C₁ * (log2 n) ^ k := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (pow_nonneg hlog_pos.le k)] at hΔn
      exact hΔn.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (pow_nonneg hlog_pos.le k))
    have hΔ_pow : (Δ n : ℝ) ≤ C₁ * (log2 n) ^ (3 * k + 2) := by
      refine hΔ_le.trans (mul_le_mul_of_nonneg_left ?_ hC₁_pos.le)
      exact pow_le_pow_right₀ hlog_one (by omega)
    have hΔ3_le : (Δ n : ℝ) ^ 3 * (log2 n) ^ 2 ≤ C₁ ^ 3 * (log2 n) ^ (3 * k + 2) := by
      have h3 : (Δ n : ℝ) ^ 3 ≤ (C₁ * (log2 n) ^ k) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hΔ_le 3
      calc (Δ n : ℝ) ^ 3 * (log2 n) ^ 2
          ≤ (C₁ * (log2 n) ^ k) ^ 3 * (log2 n) ^ 2 :=
            mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
        _ = C₁ ^ 3 * (log2 n) ^ (3 * k + 2) := by ring
    have hq := simpleAlgo_expected_queries_boundedDegree_le hn2 hs1 (G n) hcn hdn
    simp only [hn1, ↓reduceDIte]
    have hnonneg_lhs : 0 ≤ ∑ S : Fin (s n) → Fin n,
        ((Cslib.Probability.PMF.uniformOfFintype (Fin (s n) → Fin n) S).toReal *
          ((simpleAlgo n (s n) S).countQueries (DistanceQuery.oracleOf (G n)) : ℝ)) :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg_lhs]
    have hpow_add : (n : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) = (n : ℝ) ^ ((5 : ℝ) / 3) := by
      rw [show (5 : ℝ) / 3 = 1 + 2 / 3 by norm_num, Real.rpow_add hn_pos, Real.rpow_one]
    have hpow_div : (n : ℝ) ^ 3 / ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 = (n : ℝ) ^ ((5 : ℝ) / 3) := by
      rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_natCast ((n : ℝ) ^ ((2 : ℝ) / 3)) 2,
        ← Real.rpow_mul hn_pos.le, ← Real.rpow_sub hn_pos]
      norm_num
    have hn_le_n53 : (n : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 3) := by
      conv_lhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num)
    have hone_le_n53 : (1 : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 3) :=
      Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
    have hpow_log_ge1 : (1 : ℝ) ≤ (log2 n) ^ (3 * k + 2) := one_le_pow₀ hlog_one
    have ht1 : (n : ℝ) * (s n : ℝ) ≤ 2 * (n : ℝ) ^ ((5 : ℝ) / 3) * (log2 n) ^ (3 * k + 2) := by
      calc (n : ℝ) * (s n : ℝ)
          ≤ (n : ℝ) * (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left hs_le hn_pos.le
        _ = 2 * ((n : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3)) := by ring
        _ = 2 * (n : ℝ) ^ ((5 : ℝ) / 3) := by rw [hpow_add]
        _ ≤ 2 * (n : ℝ) ^ ((5 : ℝ) / 3) * (log2 n) ^ (3 * k + 2) :=
            le_mul_of_one_le_right (by positivity) hpow_log_ge1
    have ht2 : (Δ n : ℝ) * (n : ℝ) ≤ C₁ * (n : ℝ) ^ ((5 : ℝ) / 3) * (log2 n) ^ (3 * k + 2) := by
      calc (Δ n : ℝ) * (n : ℝ)
          ≤ (C₁ * (log2 n) ^ (3 * k + 2)) * (n : ℝ) ^ ((5 : ℝ) / 3) :=
            mul_le_mul hΔ_pow hn_le_n53 hn_pos.le (by positivity)
        _ = C₁ * (n : ℝ) ^ ((5 : ℝ) / 3) * (log2 n) ^ (3 * k + 2) := by ring
    have ht3 : 9 * (Δ n : ℝ) ^ 3 * (n : ℝ) ^ 3 * (log2 n) ^ 2 / (s n : ℝ) ^ 2 ≤
        9 * C₁ ^ 3 * (n : ℝ) ^ ((5 : ℝ) / 3) * (log2 n) ^ (3 * k + 2) := by
      have hs2_ge : ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 ≤ (s n : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _) hs_ge 2
      have hdiv_le : (n : ℝ) ^ 3 / (s n : ℝ) ^ 2 ≤ (n : ℝ) ^ ((5 : ℝ) / 3) := by
        rw [← hpow_div]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hs2_ge
      calc 9 * (Δ n : ℝ) ^ 3 * (n : ℝ) ^ 3 * (log2 n) ^ 2 / (s n : ℝ) ^ 2
          = 9 * ((Δ n : ℝ) ^ 3 * (log2 n) ^ 2) * ((n : ℝ) ^ 3 / (s n : ℝ) ^ 2) := by ring
        _ ≤ 9 * (C₁ ^ 3 * (log2 n) ^ (3 * k + 2)) * (n : ℝ) ^ ((5 : ℝ) / 3) := by
            gcongr
        _ = 9 * C₁ ^ 3 * (n : ℝ) ^ ((5 : ℝ) / 3) * (log2 n) ^ (3 * k + 2) := by ring
    have ht4 : 1 / (2 * (n : ℝ)) ≤ 1 * (n : ℝ) ^ ((5 : ℝ) / 3) * (log2 n) ^ (3 * k + 2) := by
      have hle1 : 1 / (2 * (n : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      calc 1 / (2 * (n : ℝ)) ≤ 1 := hle1
        _ ≤ 1 * (n : ℝ) ^ ((5 : ℝ) / 3) * (log2 n) ^ (3 * k + 2) := by nlinarith
    have hlog53 : log2 ((n : ℝ) ^ ((5 : ℝ) / 3)) = ((5 : ℝ) / 3) * log2 n :=
      log2_rpow hn_pos _
    have hrhs_nonneg :
        0 ≤ (n : ℝ) ^ ((5 : ℝ) / 3) * (log2 ((n : ℝ) ^ ((5 : ℝ) / 3))) ^ (3 * k + 2) := by
      rw [hlog53]
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hrhs_nonneg, hlog53, mul_pow]
    have hcancel :
        ((3 : ℝ) / 5) ^ (3 * k + 2) * (((5 : ℝ) / 3) ^ (3 * k + 2) * (log2 n) ^ (3 * k + 2)) =
          (log2 n) ^ (3 * k + 2) := by
      rw [← mul_assoc, ← mul_pow]
      norm_num
    calc ∑ S : Fin (s n) → Fin n,
          ((Cslib.Probability.PMF.uniformOfFintype (Fin (s n) → Fin n) S).toReal *
            ((simpleAlgo n (s n) S).countQueries (DistanceQuery.oracleOf (G n)) : ℝ))
        ≤ (2 + C₁ + 9 * C₁ ^ 3 + 1) * (n : ℝ) ^ ((5 : ℝ) / 3) * (log2 n) ^ (3 * k + 2) := by
          linarith
      _ = (2 + C₁ + 9 * C₁ ^ 3 + 1) * ((3 : ℝ) / 5) ^ (3 * k + 2) *
            ((n : ℝ) ^ ((5 : ℝ) / 3) * (((5 : ℝ) / 3) ^ (3 * k + 2) * (log2 n) ^ (3 * k + 2))) := by
          calc (2 + C₁ + 9 * C₁ ^ 3 + 1) * (n : ℝ) ^ ((5 : ℝ) / 3) * (log2 n) ^ (3 * k + 2)
              = (2 + C₁ + 9 * C₁ ^ 3 + 1) * (n : ℝ) ^ ((5 : ℝ) / 3) *
                  (((3 : ℝ) / 5) ^ (3 * k + 2) *
                    (((5 : ℝ) / 3) ^ (3 * k + 2) * (log2 n) ^ (3 * k + 2))) := by
                rw [hcancel]
            _ = _ := by ring

end BoundedDegreeTheorem

end Papers.arxiv_2112_04549
