module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, Sonwabile Mafunda, "On
   the difference between proximity and other distance parameters in triangle-free graphs and
   $C_4$-free graphs", arXiv:2106.02500 (v1), https://arxiv.org/abs/2106.02500. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02500.Defs

import PaperLib.Combinatorics.VertexSpan.Metric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2106_02500.IntroductionBounds
import Papers.arxiv_2106_02500.IntroductionRadiusAH

/-!
# Introduction Extremal Families and Sharpness of Minimum-Degree Bounds

This module formalizes the remaining extremal and sharpness constructions from Section 1 of
Dankelmann and Mafunda, *On the difference between proximity and other distance parameters in
triangle-free graphs and $C_4$-free graphs* (`arXiv:2106.02500v1`), under standard Lean axioms:

1. The odd cycle augmented with two crossed chords on four consecutive vertices
   (`cycleWithCrossedChords`), achieving exact equality in the Aouchiche–Hansen upper bound on
   $\mathrm{rad}(G) - \pi(G)$ for odd $n \ge 5$.
2. The $3k$-block sequential sum of cliques (`extremalCliqueChainGraph`), establishing
   additive-constant sharpness of the three Dankelmann minimum-degree upper bounds on
   $\rho(G) - \pi(G)$, $\mathrm{diam}(G) - \pi(G)$, and $\mathrm{rad}(G) - \pi(G)$.

## Main declarations

* Odd cycle with two crossed chords: `cycleWithCrossedChords`, `cycleWithCrossedChords_def`,
  `cycleWithCrossedChords_adj`, `instDecidableRelCycleWithCrossedChordsAdj`,
  `cycleWithCrossedChords_connected`, `radius_sub_proximity_cycleWithCrossedChords_odd`.
* Sequential clique-chain family and Dankelmann bound sharpness: `cliqueChainBlockSize`,
  `cliqueChainBlockSize_def`, `one_le_cliqueChainBlockSize`, `extremalCliqueChainGraph`,
  `extremalCliqueChainGraph_def`, `extremalCliqueChainGraph_adj`,
  `instDecidableRelExtremalCliqueChainGraphAdj`, `extremalCliqueChainGraph_connected`,
  `card_extremalCliqueChainGraph`, `extremalCliqueChainGraph_minDegree`,
  `extremalCliqueChainGraph_diam`, `extremalCliqueChainGraph_graphRadius`,
  `proximity_extremalCliqueChainGraph_le`,
  `remoteness_sub_proximity_extremalCliqueChainGraph_sharpness`,
  `diam_sub_proximity_extremalCliqueChainGraph_sharpness`,
  `radius_sub_proximity_extremalCliqueChainGraph_sharpness`,
  `extremalCliqueChainGraph_dankelmann_sandwich`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.02500v1`), Section 1:
* `` (line 154, odd cycle with two crossed edges on four successive vertices):
  `cycleWithCrossedChords`, `radius_sub_proximity_cycleWithCrossedChords_odd`.
* `` (lines 170–174, additive-constant sharpness):
  `remoteness_sub_proximity_extremalCliqueChainGraph_sharpness`.
* `` (lines 176–180, additive-constant sharpness):
  `diam_sub_proximity_extremalCliqueChainGraph_sharpness`.
* `` (lines 182–186, additive-constant sharpness):
  `radius_sub_proximity_extremalCliqueChainGraph_sharpness`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2106_02500

/-! ### 1. Odd Cycle with Two Crossed Chords -/

section CycleWithCrossedChords

/-- Cycle graph on `Fin n` augmented with the two crossed chords `{0, 2}` and `{1, 3}` on four
consecutive vertices `0, 1, 2, 3` (when `4 ≤ n`). -/
def cycleWithCrossedChords (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (SimpleGraph.cycleGraph n).Adj u v ∨
    (4 ≤ n ∧ ((u.val = 0 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0) ∨
      (u.val = 1 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 1)))
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | ⟨hn, h02 | h20 | h13 | h31⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hn, Or.inr (Or.inl ⟨h02.2, h02.1⟩)⟩
    · exact Or.inr ⟨hn, Or.inl ⟨h20.2, h20.1⟩⟩
    · exact Or.inr ⟨hn, Or.inr (Or.inr (Or.inr ⟨h13.2, h13.1⟩))⟩
    · exact Or.inr ⟨hn, Or.inr (Or.inr (Or.inl ⟨h31.2, h31.1⟩))⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | ⟨_, h02 | h20 | h13 | h31⟩
    · exact (SimpleGraph.cycleGraph n).loopless.irrefl u h
    all_goals omega⟩

/-- Definitional expansion of `cycleWithCrossedChords`. -/
theorem cycleWithCrossedChords_def (n : ℕ) :
    cycleWithCrossedChords n =
      { Adj := fun u v ↦ (SimpleGraph.cycleGraph n).Adj u v ∨
          (4 ≤ n ∧ ((u.val = 0 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0) ∨
            (u.val = 1 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 1)))
        symm := ⟨fun _ _ h ↦ by
          rcases h with h | ⟨hn, h02 | h20 | h13 | h31⟩
          · exact Or.inl h.symm
          · exact Or.inr ⟨hn, Or.inr (Or.inl ⟨h02.2, h02.1⟩)⟩
          · exact Or.inr ⟨hn, Or.inl ⟨h20.2, h20.1⟩⟩
          · exact Or.inr ⟨hn, Or.inr (Or.inr (Or.inr ⟨h13.2, h13.1⟩))⟩
          · exact Or.inr ⟨hn, Or.inr (Or.inr (Or.inl ⟨h31.2, h31.1⟩))⟩⟩
        loopless := ⟨fun u h ↦ by
          rcases h with h | ⟨_, h02 | h20 | h13 | h31⟩
          · exact (SimpleGraph.cycleGraph n).loopless.irrefl u h
          all_goals omega⟩ } := by rfl

/-- Adjacency characterization of `cycleWithCrossedChords`. -/
@[simp, grind =] theorem cycleWithCrossedChords_adj (n : ℕ) (u v : Fin n) :
    (cycleWithCrossedChords n).Adj u v ↔
      (SimpleGraph.cycleGraph n).Adj u v ∨
        (4 ≤ n ∧ ((u.val = 0 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0) ∨
          (u.val = 1 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 1))) := by rfl

/-- Computable decidability of adjacency in `cycleWithCrossedChords n`. -/
instance instDecidableRelCycleWithCrossedChordsAdj (n : ℕ) :
    DecidableRel (cycleWithCrossedChords n).Adj := fun u v ↦
  decidable_of_iff _ (cycleWithCrossedChords_adj n u v).symm

/-- For $n \ge 3$, `cycleWithCrossedChords n` is connected. -/
theorem cycleWithCrossedChords_connected {n : ℕ} (hn : 3 ≤ n) :
    (cycleWithCrossedChords n).Connected := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact SimpleGraph.connected_cycleGraph_add_one.mono fun _ _ h ↦
    (cycleWithCrossedChords_adj (m + 1) _ _).mpr (Or.inl h)

private lemma fin_sub_val_eq_one_crossed {n : ℕ} (_hn : 3 ≤ n) {a b : Fin n}
    (h : (a - b).val = 1) : a.val = b.val + 1 ∨ (a.val = 0 ∧ b.val = n - 1) := by
  rcases lt_or_ge a.val b.val with hlt | hle
  · rw [Fin.coe_sub_iff_lt.mpr hlt] at h; have := a.isLt; have := b.isLt; omega
  · rw [Fin.sub_val_of_le hle] at h; omega

private def cycPot (m u w : ℕ) : ℕ :=
  min (if u ≤ w then w - u else w + m - u) (if w ≤ u then u - w else u + m - w)

private lemma cycPot_step (k u a b : ℕ) (hk : 2 ≤ k) (hu : u < 2 * k)
    (ha : a < 2 * k) (hb : b < 2 * k)
    (hstep : a = b ∨ a = b + 1 ∨ b = a + 1 ∨ (a = 0 ∧ b = 2 * k - 1) ∨
      (b = 0 ∧ a = 2 * k - 1)) :
    cycPot (2 * k) u b ≤ cycPot (2 * k) u a + 1 := by
  rcases hstep with rfl | rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    dsimp only [cycPot] <;> split_ifs <;> omega

private def collapseCrossed (k : ℕ) (i : Fin (2 * k + 1)) : ℕ :=
  if i.val ≤ 1 then i.val else i.val - 1

private lemma collapseCrossed_lt {k : ℕ} (hk : 2 ≤ k) (i : Fin (2 * k + 1)) :
    collapseCrossed k i < 2 * k := by
  dsimp only [collapseCrossed]; have := i.isLt; split_ifs <;> omega

private lemma collapseCrossed_step {k : ℕ} (hk : 2 ≤ k) {a b : Fin (2 * k + 1)}
    (hadj : (cycleWithCrossedChords (2 * k + 1)).Adj a b) :
    collapseCrossed k a = collapseCrossed k b ∨
      collapseCrossed k a = collapseCrossed k b + 1 ∨
      collapseCrossed k b = collapseCrossed k a + 1 ∨
      (collapseCrossed k a = 0 ∧ collapseCrossed k b = 2 * k - 1) ∨
      (collapseCrossed k b = 0 ∧ collapseCrossed k a = 2 * k - 1) := by
  have ha := a.isLt; have hb := b.isLt
  rw [cycleWithCrossedChords_adj] at hadj
  rcases hadj with hcyc | ⟨_, hch⟩
  · rcases SimpleGraph.cycleGraph_adj'.mp hcyc with h | h
    · rcases fin_sub_val_eq_one_crossed (by omega) h with hab | ⟨ha0, hbN⟩
      · dsimp only [collapseCrossed]; split_ifs <;> omega
      · dsimp only [collapseCrossed]; split_ifs <;> omega
    · rcases fin_sub_val_eq_one_crossed (by omega) h with hba | ⟨hb0, haN⟩
      · dsimp only [collapseCrossed]; split_ifs <;> omega
      · dsimp only [collapseCrossed]; split_ifs <;> omega
  · rcases hch with ⟨ha0, hb2⟩ | ⟨ha2, hb0⟩ | ⟨ha1, hb3⟩ | ⟨ha3, hb1⟩ <;>
      (dsimp only [collapseCrossed]; split_ifs <;> omega)

private lemma cycleWithCrossedChords_exists_dist_ge {k : ℕ} (hk : 2 ≤ k)
    (x : Fin (2 * k + 1)) :
    ∃ y : Fin (2 * k + 1), k ≤ (cycleWithCrossedChords (2 * k + 1)).dist x y := by
  let G := cycleWithCrossedChords (2 * k + 1)
  have hconn : G.Connected := cycleWithCrossedChords_connected (by omega)
  let u : ℕ := collapseCrossed k x
  have hu : u < 2 * k := collapseCrossed_lt hk x
  let pot (z : Fin (2 * k + 1)) : ℕ := cycPot (2 * k) u (collapseCrossed k z)
  have hwalk : ∀ p q (w : G.Walk p q), pot q ≤ pot p + w.length := fun p q w ↦ by
    induction w with
    | nil => omega
    | @cons a b c hadj _ ih =>
      have hst := cycPot_step k u (collapseCrossed k a) (collapseCrossed k b) hk hu
        (collapseCrossed_lt hk a) (collapseCrossed_lt hk b) (collapseCrossed_step hk hadj)
      simp only [SimpleGraph.Walk.length_cons]; dsimp only [pot] at ih ⊢; omega
  let w : ℕ := if u < k then u + k else u - k
  have hw : w < 2 * k := by dsimp only [w]; split_ifs <;> omega
  let y : Fin (2 * k + 1) := ⟨if w ≤ 1 then w else w + 1, by split_ifs <;> omega⟩
  have hcy : collapseCrossed k y = w := by
    dsimp only [collapseCrossed, y]; split_ifs <;> omega
  have hpotx : pot x = 0 := by dsimp only [pot, cycPot, u]; split_ifs <;> omega
  have hpoty : pot y = k := by
    dsimp only [pot]; rw [hcy]; dsimp only [cycPot, w]; split_ifs <;> omega
  obtain ⟨q, hq⟩ := (hconn x y).exists_walk_length_eq_dist
  have hres := hwalk x y q
  rw [hpotx, hpoty, zero_add, hq] at hres
  exact ⟨y, hres⟩

private lemma cycleGraph_adj_add_one_crossed {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (SimpleGraph.cycleGraph n).Adj v (v + ⟨1 % n, Nat.mod_lt 1 (by omega)⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [SimpleGraph.cycleGraph_adj]; right
  have h1 : (⟨1 % (m + 2), Nat.mod_lt 1 (by omega)⟩ : Fin (m + 2)) = 1 := by
    apply Fin.ext; simp [Nat.mod_eq_of_lt (by omega : 1 < m + 2)]
  rw [h1]; exact add_sub_cancel_left v 1

private lemma walk_cycleGraph_add_crossed {n : ℕ} (hn : 3 ≤ n) (x : Fin n) :
    ∀ d : ℕ, ∃ q : (SimpleGraph.cycleGraph n).Walk x (x + ⟨d % n, Nat.mod_lt _ (by omega)⟩),
      q.length = d
  | 0 => by
    have : NeZero n := ⟨by omega⟩
    have h0 : x = x + ⟨0 % n, Nat.mod_lt 0 (by omega)⟩ := by simp
    exact ⟨SimpleGraph.Walk.nil.copy rfl h0, by simp⟩
  | d + 1 => by
    have : NeZero n := ⟨by omega⟩
    obtain ⟨q, hq⟩ := walk_cycleGraph_add_crossed hn x d
    let y : Fin n := x + ⟨d % n, Nat.mod_lt _ (by omega)⟩
    have hadj := cycleGraph_adj_add_one_crossed hn y
    have hsum : y + ⟨1 % n, Nat.mod_lt 1 (by omega)⟩ =
        x + ⟨(d + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
      dsimp [y]; apply Fin.ext; simp only [Fin.val_add]
      rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_add_mod, Nat.add_assoc]
      have h1 : (d % n + 1) % n = (d + 1) % n := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_mod x.val, h1, Nat.mod_add_mod]
    exact ⟨(q.concat hadj).copy rfl hsum, by simp [hq]⟩

private lemma two_mul_sum_range (m : ℕ) : 2 * ∑ x ∈ Finset.range m, x = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases m <;> [simp; (simp; ring)]

/-- Equality in `radius_sub_proximity_le_aouchiche_hansen` is achieved by the odd cycle with two
crossed chords `cycleWithCrossedChords n` for odd $n \ge 5$. -/
theorem radius_sub_proximity_cycleWithCrossedChords_odd {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) :
    (graphRadius (cycleWithCrossedChords n) : ℝ) - proximity (cycleWithCrossedChords n) =
      ((n : ℝ) - 1) / 4 - 1 / ((n : ℝ) - 1) := by
  obtain ⟨k, rfl⟩ := hodd
  have hk : 2 ≤ k := by omega
  let G := cycleWithCrossedChords (2 * k + 1)
  have hconn : G.Connected := cycleWithCrossedChords_connected (by omega)
  have hle := radius_sub_proximity_le_aouchiche_hansen G (by omega) hconn
    (Fintype.card_fin (2 * k + 1))
  split_ifs at hle with hodd'
  case neg => exact absurd ⟨k, rfl⟩ hodd'
  have hrad : k ≤ graphRadius G := by
    rw [le_graphRadius_iff_of_connected hconn]
    intro u
    obtain ⟨y, hy⟩ := cycleWithCrossedChords_exists_dist_ge hk u
    calc (k : ℕ∞) ≤ (G.dist u y : ℕ∞) := Nat.cast_le.mpr hy
      _ = G.edist u y := (hconn u y).coe_dist_eq_edist
      _ ≤ G.eccent u := G.edist_le_eccent
  let u₀ : Fin (2 * k + 1) := ⟨1, by omega⟩
  let ub (j : ℕ) : ℕ :=
    if j = 1 then 0 else if j ≤ 2 then 1 else if j ≤ k + 2 then j - 2 else 2 * k + 2 - j
  have hdist_le : ∀ j : Fin (2 * k + 1), G.dist u₀ j ≤ ub j.val := by
    intro j
    rcases eq_or_ne j.val 1 with hj1 | hj1
    · have hj_eq : j = u₀ := Fin.ext hj1
      rw [hj_eq, G.dist_self]; dsimp only [ub]; simp
    · rcases eq_or_ne j.val 0 with hj0 | hj0
      · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        have hadj : G.Adj u₀ j := by
          rw [hj_eq, cycleWithCrossedChords_adj]; left
          rw [SimpleGraph.cycleGraph_adj']; left
          rw [Fin.sub_val_of_le (Fin.le_def.mpr (by dsimp [u₀]; omega))]; rfl
        have h1 := G.dist_le (SimpleGraph.Walk.cons hadj .nil)
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil, zero_add] at h1
        dsimp only [ub]; split_ifs <;> omega
      · rcases eq_or_ne j.val 2 with hj2 | hj2
        · have hj_eq : j = ⟨2, by omega⟩ := Fin.ext hj2
          have hadj : G.Adj u₀ j := by
            rw [hj_eq, cycleWithCrossedChords_adj]; left
            rw [SimpleGraph.cycleGraph_adj']; right
            rw [Fin.sub_val_of_le (Fin.le_def.mpr (by dsimp [u₀]; omega))]; rfl
          have h1 := G.dist_le (SimpleGraph.Walk.cons hadj .nil)
          simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil, zero_add] at h1
          dsimp only [ub]; split_ifs <;> omega
        · by_cases hjk : j.val ≤ k + 2
          · have h13 : G.Adj u₀ ⟨3, by omega⟩ :=
              (cycleWithCrossedChords_adj _ _ _).mpr
                (Or.inr ⟨by omega, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)
            obtain ⟨q, hq⟩ :=
              walk_cycleGraph_add_crossed (n := 2 * k + 1) (by omega) ⟨3, by omega⟩ (j.val - 3)
            have hsum : (⟨3, by omega⟩ : Fin (2 * k + 1)) +
                ⟨(j.val - 3) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ = j := by
              apply Fin.ext; rw [Fin.val_add]; dsimp
              rw [Nat.mod_eq_of_lt (by omega : j.val - 3 < 2 * k + 1),
                Nat.mod_eq_of_lt (by omega : 3 + (j.val - 3) < 2 * k + 1)]; omega
            let q' : G.Walk u₀ j := SimpleGraph.Walk.cons h13
              ((q.map ⟨id, fun h ↦ (cycleWithCrossedChords_adj _ _ _).mpr (Or.inl h)⟩).copy rfl
                hsum)
            have hle1 := G.dist_le q'
            have hlen : q'.length = j.val - 2 := by
              simp only [q', SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_copy,
                SimpleGraph.Walk.length_map, hq]
              omega
            rw [hlen] at hle1; dsimp only [ub]; split_ifs <;> omega
          · obtain ⟨q, hq⟩ :=
              walk_cycleGraph_add_crossed (n := 2 * k + 1) (by omega) j (2 * k + 2 - j.val)
            have hsum : j + ⟨(2 * k + 2 - j.val) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ =
                u₀ := by
              apply Fin.ext; rw [Fin.val_add]; dsimp [u₀]
              rw [Nat.mod_eq_of_lt (by omega : 2 * k + 2 - j.val < 2 * k + 1)]
              have := j.isLt
              rw [show j.val + (2 * k + 2 - j.val) = (2 * k + 1) + 1 by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 1)]
            let q' : G.Walk j u₀ :=
              (q.map ⟨id, fun h ↦ (cycleWithCrossedChords_adj _ _ _).mpr (Or.inl h)⟩).copy rfl hsum
            rw [G.dist_comm]; have hle1 := G.dist_le q'
            have hlen : q'.length = 2 * k + 2 - j.val := by
              simp only [q', SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map, hq]
            rw [hlen] at hle1; dsimp only [ub]; split_ifs <;> omega
  have htr : G.transmission u₀ ≤ k ^ 2 + 1 := by
    rw [SimpleGraph.transmission_def]
    refine (Finset.sum_le_sum fun j _ ↦ hdist_le j).trans ?_
    rw [Fin.sum_univ_eq_sum_range ub (2 * k + 1),
      ← Finset.sum_range_add_sum_Ico _ (by omega : k + 3 ≤ 2 * k + 1),
      ← Finset.sum_range_add_sum_Ico _ (by omega : 3 ≤ k + 3)]
    have hub0 : ub 0 = 1 := by dsimp only [ub]; split_ifs <;> omega
    have hub1 : ub 1 = 0 := by dsimp only [ub]; split_ifs <;> omega
    have hub2 : ub 2 = 1 := by dsimp only [ub]; split_ifs <;> omega
    have hs1 : ∑ j ∈ Finset.range 3, ub j = 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hub0, hub1, hub2]
    have hs2 : ∑ j ∈ Finset.Ico 3 (k + 3), ub j = ∑ x ∈ Finset.range k, (x + 1) := by
      rw [Finset.sum_Ico_eq_sum_range, show k + 3 - 3 = k by omega]
      exact Finset.sum_congr rfl fun x hx ↦ by
        rw [Finset.mem_range] at hx; dsimp only [ub]; split_ifs <;> omega
    have hs3 : ∑ j ∈ Finset.Ico (k + 3) (2 * k + 1), ub j =
        ∑ x ∈ Finset.range (k - 2), (x + 2) := by
      rw [Finset.sum_Ico_eq_sum_range, show 2 * k + 1 - (k + 3) = k - 2 by omega,
        ← Finset.sum_range_reflect (fun x ↦ x + 2) (k - 2)]
      exact Finset.sum_congr rfl fun x hx ↦ by
        rw [Finset.mem_range] at hx; dsimp only [ub]; split_ifs <;> omega
    rw [hs1, hs2, hs3]
    apply le_of_eq
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      Nat.mul_add, two_mul_sum_range]
    rcases eq_or_lt_of_le hk with rfl | hk3
    · norm_num
    · zify [hk, show 1 ≤ k by omega, show 1 ≤ k - 2 by omega]; ring
  have hden : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) - 1 := by
    have : (5 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast hn
    linarith
  have hge : (((2 * k + 1 : ℕ) : ℝ) - 1) / 4 - 1 / (((2 * k + 1 : ℕ) : ℝ) - 1) ≤
      (graphRadius G : ℝ) - proximity G := by
    have hrad_r : (k : ℝ) ≤ graphRadius G := by exact_mod_cast hrad
    have hprox_r : proximity G ≤ avgDist G u₀ := proximity_le_avgDist G u₀
    have htr_r : (G.transmission u₀ : ℝ) ≤ (k : ℝ) ^ 2 + 1 := by exact_mod_cast htr
    have havg_le : avgDist G u₀ ≤ ((k : ℝ) ^ 2 + 1) / (((2 * k + 1 : ℕ) : ℝ) - 1) := by
      rw [avgDist_def, Fintype.card_fin]
      exact div_le_div_of_nonneg_right htr_r hden.le
    have hident : (((2 * k + 1 : ℕ) : ℝ) - 1) / 4 - 1 / (((2 * k + 1 : ℕ) : ℝ) - 1) =
        (k : ℝ) - ((k : ℝ) ^ 2 + 1) / (((2 * k + 1 : ℕ) : ℝ) - 1) := by
      have hk_ne : (2 : ℝ) * k ≠ 0 := by positivity
      push_cast; field_simp; ring
    linarith
  exact le_antisymm hle hge

end CycleWithCrossedChords

/-! ### 2. Metric and Degree Toolkit for Sequential Sums of Cliques -/

section SeqSumTopToolkit

private lemma seqSumTop_adj {m : ℕ} {b : Fin m → ℕ} (x y : Σ i : Fin m, Fin (b i)) :
    (seqSumGraph fun i ↦ (⊤ : SimpleGraph (Fin (b i)))).Adj x y ↔
      x ≠ y ∧ Int.natAbs ((x.1.val : ℤ) - (y.1.val : ℤ)) ≤ 1 := by
  rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
  rw [seqSumGraph_adj]
  by_cases hij : i = j
  · subst hij; simp
  · have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    have hne : (⟨i, u⟩ : Σ l : Fin m, Fin (b l)) ≠ ⟨j, v⟩ := fun h ↦ hij (congrArg Sigma.fst h)
    dsimp only
    refine ⟨?_, fun ⟨_, h⟩ ↦ Or.inr (by omega)⟩
    rintro (⟨h, _⟩ | h)
    · exact absurd h hij
    · exact ⟨hne, by omega⟩

private lemma seqSumTop_degree {m : ℕ} {b : Fin m → ℕ} (x : Σ i : Fin m, Fin (b i)) :
    (seqSumGraph fun i ↦ (⊤ : SimpleGraph (Fin (b i)))).degree x =
      (b x.1 - 1) + (if h0 : 0 < x.1.val then b ⟨x.1.val - 1, by omega⟩ else 0) +
        (if h1 : x.1.val + 1 < m then b ⟨x.1.val + 1, h1⟩ else 0) := by
  classical
  let G := seqSumGraph fun i ↦ (⊤ : SimpleGraph (Fin (b i)))
  rw [← G.card_neighborFinset_eq_degree]
  rcases x with ⟨i, u⟩
  let Ssame : Finset (Σ j : Fin m, Fin (b j)) :=
    (Finset.univ.erase u).map ⟨fun v ↦ ⟨i, v⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2⟩
  let Sadj : Finset (Σ j : Fin m, Fin (b j)) :=
    (Finset.univ.filter fun j : Fin m ↦ i.val + 1 = j.val ∨ j.val + 1 = i.val).sigma
      fun _ ↦ Finset.univ
  have hdisj_sa : Disjoint Ssame Sadj := Finset.disjoint_left.mpr fun y hys hya ↦ by
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hys
    change (⟨i, v⟩ : Σ j : Fin m, Fin (b j)) ∈ Sadj at hya
    simp [Sadj] at hya
  have hnb : G.neighborFinset ⟨i, u⟩ = Ssame ∪ Sadj := by
    ext ⟨j, v⟩
    simp only [SimpleGraph.mem_neighborFinset, G, seqSumGraph_adj, Finset.mem_union, Ssame, Sadj,
      Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_sigma,
      Finset.mem_filter, true_and]
    by_cases hij : i = j
    · subst hij
      simp only [exists_prop, true_and, SimpleGraph.top_adj]
      constructor
      · rintro (huv | h1 | h2)
        · exact Or.inl ⟨v, huv.symm, rfl⟩
        · omega
        · omega
      · rintro (⟨w, hwu, hw⟩ | h1 | h2)
        · have hvw : w = v := eq_of_heq (Sigma.mk.inj hw).2
          subst hvw; exact Or.inl hwu.symm
        · omega
        · omega
    · constructor
      · rintro (⟨h, _⟩ | h)
        · exact absurd h hij
        · exact Or.inr h
      · rintro (⟨w, _, hw⟩ | h)
        · exact absurd (congrArg Sigma.fst hw) hij
        · exact Or.inr h
  rw [hnb, Finset.card_union_of_disjoint hdisj_sa]
  have hcsame : #Ssame = b i - 1 := by simp [Ssame]
  rw [hcsame, Finset.card_sigma]; simp only [Finset.card_univ, Fintype.card_fin]
  let S1 : Finset (Fin m) := if h0 : 0 < i.val then {⟨i.val - 1, by omega⟩} else ∅
  let S2 : Finset (Fin m) := if h1 : i.val + 1 < m then {⟨i.val + 1, h1⟩} else ∅
  have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
    dsimp only [S1, S2] at hj1 hj2; split_ifs at hj1 hj2 with h0 h1 <;>
      simp only [Finset.mem_singleton, Finset.notMem_empty] at hj1 hj2
    have hv := congrArg Fin.val (hj1.symm.trans hj2); dsimp only at hv; omega
  have hfilt : (Finset.univ.filter fun j : Fin m ↦ i.val + 1 = j.val ∨ j.val + 1 = i.val) =
      S1 ∪ S2 := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S1, S2]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with hsucc | hpred
      · have h1 : i.val + 1 < m := by omega
        exact Or.inr (by simp [h1, Fin.ext_iff, hsucc.symm])
      · have h0 : 0 < i.val := by omega
        exact Or.inl (by simp [h0, Fin.ext_iff]; omega)
    · rcases h with hj1 | hj2
      · split_ifs at hj1 with h0 <;> simp only [Finset.mem_singleton, Finset.notMem_empty] at hj1
        subst hj1; right; dsimp only; omega
      · split_ifs at hj2 with h1 <;> simp only [Finset.mem_singleton, Finset.notMem_empty] at hj2
        subst hj2; left; rfl
  rw [hfilt, Finset.sum_union hdisj, Nat.add_assoc]
  congr 1; congr 1 <;> [dsimp only [S1]; dsimp only [S2]] <;> split_ifs <;> simp

private lemma seqSumTop_walk_of_lt {m : ℕ} {b : Fin m → ℕ} (hb : ∀ i, 1 ≤ b i) :
    ∀ (d : ℕ) (_hd : 1 ≤ d) (i j : Fin m) (_hij : j.val = i.val + d) (u : Fin (b i))
      (v : Fin (b j)),
      ∃ q : (seqSumGraph fun l ↦ (⊤ : SimpleGraph (Fin (b l)))).Walk ⟨i, u⟩ ⟨j, v⟩, q.length = d
  | 0, hd, _, _, _, _, _ => absurd hd (by omega)
  | 1, _, i, j, hij, u, v =>
    ⟨SimpleGraph.Walk.cons
      (seqSumGraph_adj_succ (fun l ↦ (⊤ : SimpleGraph (Fin (b l)))) hij.symm u v) .nil, rfl⟩
  | d + 2, _, i, j, hij, u, v => by
    let mid : Fin m := ⟨i.val + (d + 1), by omega⟩
    obtain ⟨q, hq⟩ := seqSumTop_walk_of_lt hb (d + 1) (by omega) i mid rfl u ⟨0, hb mid⟩
    exact ⟨q.concat (seqSumGraph_adj_succ (fun l ↦ (⊤ : SimpleGraph (Fin (b l))))
      (by dsimp only [mid]; omega) ⟨0, hb mid⟩ v), by simp [hq]⟩

private lemma seqSumTop_connected {m : ℕ} {b : Fin m → ℕ} (hm : 1 ≤ m) (hb : ∀ i, 1 ≤ b i) :
    (seqSumGraph fun i ↦ (⊤ : SimpleGraph (Fin (b i)))).Connected := by
  refine SimpleGraph.connected_iff _ |>.mpr ⟨fun x y ↦ ?_, ⟨⟨⟨0, hm⟩, ⟨0, hb _⟩⟩⟩⟩
  rcases lt_trichotomy x.1.val y.1.val with hlt | heq | hgt
  · exact (seqSumTop_walk_of_lt hb (y.1.val - x.1.val) (by omega) x.1 y.1 (by omega)
      x.2 y.2).choose.reachable
  · rcases eq_or_ne x y with rfl | hne
    · exact SimpleGraph.Reachable.refl x
    · exact ((seqSumTop_adj x y).mpr ⟨hne, by omega⟩).reachable
  · exact (seqSumTop_walk_of_lt hb (x.1.val - y.1.val) (by omega) y.1 x.1 (by omega)
      y.2 x.2).choose.reachable.symm

private lemma seqSumTop_walk_natAbs_le {m : ℕ} {b : Fin m → ℕ} {x y : Σ i : Fin m, Fin (b i)}
    (p : (seqSumGraph fun i ↦ (⊤ : SimpleGraph (Fin (b i)))).Walk x y) :
    Int.natAbs ((x.1.val : ℤ) - (y.1.val : ℤ)) ≤ p.length := by
  induction p with
  | nil => simp
  | cons hadj _ ih => rw [seqSumTop_adj] at hadj; rw [SimpleGraph.Walk.length_cons]; omega

private lemma seqSumTop_dist {m : ℕ} {b : Fin m → ℕ} (hm : 1 ≤ m) (hb : ∀ i, 1 ≤ b i)
    (x y : Σ i : Fin m, Fin (b i)) :
    (seqSumGraph fun i ↦ (⊤ : SimpleGraph (Fin (b i)))).dist x y =
      if x = y then 0 else if x.1 = y.1 then 1 else Int.natAbs ((x.1.val : ℤ) - (y.1.val : ℤ)) := by
  have hconn := seqSumTop_connected hm hb
  split_ifs with hxy hfst
  · subst hxy; exact SimpleGraph.dist_self
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr
      ((seqSumTop_adj x y).mpr ⟨hxy, by rw [hfst]; simp⟩)
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y
    have hlow := hp ▸ seqSumTop_walk_natAbs_le p
    rcases lt_or_gt_of_ne (fun h : x.1.val = y.1.val ↦ hfst (Fin.ext h)) with hlt | hgt
    · obtain ⟨q, hq⟩ := seqSumTop_walk_of_lt hb (y.1.val - x.1.val) (by omega)
        x.1 y.1 (by omega) x.2 y.2
      exact le_antisymm ((SimpleGraph.dist_le q).trans_eq (by rw [hq]; omega)) hlow
    · obtain ⟨q, hq⟩ := seqSumTop_walk_of_lt hb (x.1.val - y.1.val) (by omega)
        y.1 x.1 (by omega) y.2 x.2
      exact le_antisymm ((SimpleGraph.dist_le q.reverse).trans_eq (by simp [hq]; omega)) hlow

private lemma seqSumTop_transmission {m : ℕ} {b : Fin m → ℕ} (hm : 1 ≤ m) (hb : ∀ i, 1 ≤ b i)
    (x : Σ i : Fin m, Fin (b i)) :
    (seqSumGraph fun i ↦ (⊤ : SimpleGraph (Fin (b i)))).transmission x =
      (b x.1 - 1) + ∑ j : Fin m, b j * Int.natAbs ((x.1.val : ℤ) - (j.val : ℤ)) := by
  classical
  rw [(seqSumGraph fun i ↦ (⊤ : SimpleGraph (Fin (b i)))).transmission_def]
  have huniv : (Finset.univ : Finset (Σ j : Fin m, Fin (b j))) =
      Finset.univ.sigma fun _ ↦ Finset.univ := rfl
  rw [huniv, Finset.sum_sigma]; rcases x with ⟨i, u⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (s := Finset.univ) (a := i)
      (f := fun j : Fin m ↦ b j * Int.natAbs ((i.val : ℤ) - (j.val : ℤ))) (Finset.mem_univ i)]
  simp only [sub_self, Int.natAbs_zero, mul_zero, zero_add]; congr 1
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), SimpleGraph.dist_self, zero_add]
    have hsame : ∀ v ∈ Finset.univ.erase u,
        (seqSumGraph fun l ↦ (⊤ : SimpleGraph (Fin (b l)))).dist ⟨i, u⟩ ⟨i, v⟩ = 1 := fun v hv ↦ by
      have hne : (⟨i, u⟩ : Σ j : Fin m, Fin (b j)) ≠ ⟨i, v⟩ := fun h ↦
        (Finset.ne_of_mem_erase hv) (eq_of_heq (Sigma.mk.inj h).2).symm
      rw [seqSumTop_dist hm hb]; simp [hne]
    rw [Finset.sum_congr rfl hsame, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hdiff : ∀ v : Fin (b j),
        (seqSumGraph fun l ↦ (⊤ : SimpleGraph (Fin (b l)))).dist ⟨i, u⟩ ⟨j, v⟩ =
          Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) := fun v ↦ by
      have hne : (⟨i, u⟩ : Σ l : Fin m, Fin (b l)) ≠ ⟨j, v⟩ := fun h ↦ hji (congrArg Sigma.fst h)
      rw [seqSumTop_dist hm hb]; simp [hne, hji]
    simp [hdiff]

end SeqSumTopToolkit

/-! ### 3. 3-Block Clique-Chain Extremal Family and Sharpness of Dankelmann Bounds -/

section ExtremalCliqueChain

/-- Block sizes of the $3k$-block sequential sum of cliques with boosted end-group middle cliques
of size $\delta$ and interior middle cliques of size $\delta - 1$. -/
def cliqueChainBlockSize (δ k : ℕ) (i : Fin (3 * k)) : ℕ :=
  if i.val % 3 = 1 then (if i.val = 1 ∨ i.val = 3 * k - 2 then δ else δ - 1) else 1

/-- Definitional expansion of `cliqueChainBlockSize`. -/
theorem cliqueChainBlockSize_def (δ k : ℕ) (i : Fin (3 * k)) :
    cliqueChainBlockSize δ k i =
      if i.val % 3 = 1 then (if i.val = 1 ∨ i.val = 3 * k - 2 then δ else δ - 1) else 1 := by rfl

/-- For $\delta \ge 2$, every block of `cliqueChainBlockSize δ k` is nonempty. -/
theorem one_le_cliqueChainBlockSize {δ k : ℕ} (hδ : 2 ≤ δ) (i : Fin (3 * k)) :
    1 ≤ cliqueChainBlockSize δ k i := by
  rw [cliqueChainBlockSize_def]; split_ifs <;> omega

/-- The $3k$-block extremal sequential sum of cliques $K_{b_0} + K_{b_1} + \cdots + K_{b_{3k-1}}$
for the Dankelmann minimum-degree proximity-difference bounds. -/
def extremalCliqueChainGraph (δ k : ℕ) :
    SimpleGraph (Σ i : Fin (3 * k), Fin (cliqueChainBlockSize δ k i)) :=
  seqSumGraph fun i : Fin (3 * k) ↦ (⊤ : SimpleGraph (Fin (cliqueChainBlockSize δ k i)))

/-- Definitional expansion of `extremalCliqueChainGraph`. -/
theorem extremalCliqueChainGraph_def (δ k : ℕ) :
    extremalCliqueChainGraph δ k =
      seqSumGraph fun i : Fin (3 * k) ↦
        (⊤ : SimpleGraph (Fin (cliqueChainBlockSize δ k i))) := by rfl

/-- Componentwise adjacency characterization of `extremalCliqueChainGraph`. -/
@[simp] theorem extremalCliqueChainGraph_adj (δ k : ℕ) (i j : Fin (3 * k))
    (u : Fin (cliqueChainBlockSize δ k i)) (v : Fin (cliqueChainBlockSize δ k j)) :
    (extremalCliqueChainGraph δ k).Adj ⟨i, u⟩ ⟨j, v⟩ ↔
      (∃ h : i = j, u ≠ h ▸ v) ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  rw [extremalCliqueChainGraph_def, seqSumGraph_adj]; simp

/-- Computable decidability of adjacency in `extremalCliqueChainGraph δ k`. -/
instance instDecidableRelExtremalCliqueChainGraphAdj (δ k : ℕ) :
    DecidableRel (extremalCliqueChainGraph δ k).Adj := fun x y ↦
  decidable_of_iff ((seqSumGraph fun i : Fin (3 * k) ↦
    (⊤ : SimpleGraph (Fin (cliqueChainBlockSize δ k i)))).Adj x y)
    (by rw [extremalCliqueChainGraph_def])

private def periodicCliqueBlock (δ r : ℕ) : ℕ := if r % 3 = 1 then δ - 1 else 1

private lemma sum_periodicCliqueBlock (δ : ℕ) (hδ : 1 ≤ δ) :
    ∀ k : ℕ, ∑ r ∈ Finset.range (3 * k), periodicCliqueBlock δ r = k * (δ + 1)
  | 0 => by simp
  | k + 1 => by
    rw [show 3 * (k + 1) = 3 * k + 3 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, sum_periodicCliqueBlock δ hδ k]
    have h0 : periodicCliqueBlock δ (3 * k) = 1 := by
      unfold periodicCliqueBlock; split_ifs <;> omega
    have h1 : periodicCliqueBlock δ (3 * k + 1) = δ - 1 := by
      unfold periodicCliqueBlock; split_ifs <;> omega
    have h2 : periodicCliqueBlock δ (3 * k + 2) = 1 := by
      unfold periodicCliqueBlock; split_ifs <;> omega
    rw [h0, h1, h2]; zify [hδ]; ring

private def rev3Fin {m : ℕ} (i : Fin m) : Fin m := ⟨m - 1 - i.val, by omega⟩

private lemma rev3Fin_involutive {m : ℕ} (i : Fin m) : rev3Fin (rev3Fin i) = i := by
  apply Fin.ext; dsimp only [rev3Fin]; omega

private lemma cliqueChainBlockSize_rev {δ k : ℕ} (_hk : 1 ≤ k) (j : Fin (3 * k)) :
    cliqueChainBlockSize δ k (rev3Fin j) = cliqueChainBlockSize δ k j := by
  have hj := j.isLt
  rw [cliqueChainBlockSize_def, cliqueChainBlockSize_def]
  split_ifs <;> first | rfl | (dsimp only [rev3Fin] at *; omega)

/-- For $\delta \ge 2$ and $k \ge 2$, `extremalCliqueChainGraph δ k` is connected. -/
theorem extremalCliqueChainGraph_connected {δ k : ℕ} (hδ : 2 ≤ δ) (hk : 2 ≤ k) :
    (extremalCliqueChainGraph δ k).Connected := by
  rw [extremalCliqueChainGraph_def]
  exact seqSumTop_connected (by omega) (one_le_cliqueChainBlockSize hδ)

/-- For $\delta \ge 2$ and $k \ge 2$, `extremalCliqueChainGraph δ k` has order
$k(\delta + 1) + 2$. -/
theorem card_extremalCliqueChainGraph {δ k : ℕ} (hδ : 2 ≤ δ) (hk : 2 ≤ k) :
    Fintype.card (Σ i : Fin (3 * k), Fin (cliqueChainBlockSize δ k i)) = k * (δ + 1) + 2 := by
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
  have hdecomp : ∀ i : Fin (3 * k), cliqueChainBlockSize δ k i =
      periodicCliqueBlock δ i.val + (if i.val = 1 then 1 else 0) +
        (if i.val = 3 * k - 2 then 1 else 0) := fun i ↦ by
    have := i.isLt; rw [cliqueChainBlockSize_def]; unfold periodicCliqueBlock; split_ifs <;> omega
  simp_rw [hdecomp, Finset.sum_add_distrib]
  have hper : ∑ i : Fin (3 * k), periodicCliqueBlock δ i.val = k * (δ + 1) := by
    rw [Fin.sum_univ_eq_sum_range (periodicCliqueBlock δ) (3 * k)]
    exact sum_periodicCliqueBlock δ (by omega) k
  have h1 : (∑ i : Fin (3 * k), if i.val = 1 then 1 else 0) = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ if r = 1 then 1 else 0) (3 * k)]
    simp [Finset.mem_range, show 1 < 3 * k by omega]
  have h2 : (∑ i : Fin (3 * k), if i.val = 3 * k - 2 then 1 else 0) = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ if r = 3 * k - 2 then 1 else 0) (3 * k)]
    simp [Finset.mem_range, show 3 * k - 2 < 3 * k by omega]
  omega

private lemma extremalCliqueChainGraph_degree_eq {δ k : ℕ}
    (x : Σ i : Fin (3 * k), Fin (cliqueChainBlockSize δ k i)) :
    (extremalCliqueChainGraph δ k).degree x =
      (cliqueChainBlockSize δ k x.1 - 1) +
        (if h0 : 0 < x.1.val then cliqueChainBlockSize δ k ⟨x.1.val - 1, by omega⟩ else 0) +
        (if h1 : x.1.val + 1 < 3 * k then cliqueChainBlockSize δ k ⟨x.1.val + 1, h1⟩ else 0) := by
  rw [← (extremalCliqueChainGraph δ k).card_neighborFinset_eq_degree,
    ← seqSumTop_degree x, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1

/-- For $\delta \ge 2$ and $k \ge 2$, `extremalCliqueChainGraph δ k` has minimum degree
$\delta$. -/
theorem extremalCliqueChainGraph_minDegree {δ k : ℕ} (hδ : 2 ≤ δ) (hk : 2 ≤ k) :
    (extremalCliqueChainGraph δ k).minDegree = δ := by
  let v₀ : Σ i : Fin (3 * k), Fin (cliqueChainBlockSize δ k i) :=
    ⟨⟨0, by omega⟩, ⟨0, one_le_cliqueChainBlockSize hδ _⟩⟩
  have : Nonempty (Σ i : Fin (3 * k), Fin (cliqueChainBlockSize δ k i)) := ⟨v₀⟩
  have hv₀ : (extremalCliqueChainGraph δ k).degree v₀ = δ := by
    rw [extremalCliqueChainGraph_degree_eq]; dsimp only [v₀]
    have h1 : 0 + 1 < 3 * k := by omega
    simp only [lt_self_iff_false, ↓reduceDIte, h1, add_zero]
    rw [cliqueChainBlockSize_def, cliqueChainBlockSize_def]; simp
  refine le_antisymm (((extremalCliqueChainGraph δ k).minDegree_le_degree v₀).trans_eq hv₀) ?_
  refine (extremalCliqueChainGraph δ k).le_minDegree_of_forall_le_degree δ fun ⟨i, u⟩ ↦ ?_
  rw [extremalCliqueChainGraph_degree_eq]; dsimp only
  have hi := i.isLt
  by_cases h0 : 0 < i.val
  · by_cases h1 : i.val + 1 < 3 * k
    · simp only [h0, h1, ↓reduceDIte]
      rw [cliqueChainBlockSize_def, cliqueChainBlockSize_def, cliqueChainBlockSize_def]
      dsimp only; split_ifs <;> omega
    · simp only [h0, h1, ↓reduceDIte, add_zero]
      rw [cliqueChainBlockSize_def, cliqueChainBlockSize_def]
      dsimp only; split_ifs <;> omega
  · have h1 : i.val + 1 < 3 * k := by omega
    have hi0 : i.val = 0 := by omega
    simp only [h0, h1, ↓reduceDIte, add_zero]
    rw [cliqueChainBlockSize_def, cliqueChainBlockSize_def]
    dsimp only; simp [hi0]

private lemma extremalCliqueChainGraph_dist_of_ne_val {δ k : ℕ} (hδ : 2 ≤ δ) (hk : 2 ≤ k)
    {x y : Σ i : Fin (3 * k), Fin (cliqueChainBlockSize δ k i)} (hne : x.1.val ≠ y.1.val) :
    (extremalCliqueChainGraph δ k).dist x y = Int.natAbs ((x.1.val : ℤ) - (y.1.val : ℤ)) := by
  have hfst : x.1 ≠ y.1 := fun h ↦ hne (congrArg Fin.val h)
  have hxy : x ≠ y := fun h ↦ hfst (congrArg Sigma.fst h)
  rw [extremalCliqueChainGraph_def, seqSumTop_dist (by omega) (one_le_cliqueChainBlockSize hδ)]
  simp [hxy, hfst]

/-- For $\delta \ge 2$ and $k \ge 2$, `extremalCliqueChainGraph δ k` has diameter $3k - 1$. -/
theorem extremalCliqueChainGraph_diam {δ k : ℕ} (hδ : 2 ≤ δ) (hk : 2 ≤ k) :
    (extremalCliqueChainGraph δ k).diam = 3 * k - 1 := by
  have hconn := extremalCliqueChainGraph_connected hδ hk
  refine le_antisymm
    (ENat.toNat_le_of_le_natCast (SimpleGraph.ediam_le_iff.mpr fun x y ↦ ?_)) ?_
  · rw [← (hconn x y).coe_dist_eq_edist, Nat.cast_le, extremalCliqueChainGraph_def,
      seqSumTop_dist (by omega) (one_le_cliqueChainBlockSize hδ)]
    split_ifs <;> [omega; omega; (have := x.1.isLt; have := y.1.isLt; omega)]
  · let v₀ : Σ i : Fin (3 * k), Fin (cliqueChainBlockSize δ k i) :=
      ⟨⟨0, by omega⟩, ⟨0, one_le_cliqueChainBlockSize hδ _⟩⟩
    let vEnd : Σ i : Fin (3 * k), Fin (cliqueChainBlockSize δ k i) :=
      ⟨⟨3 * k - 1, by omega⟩, ⟨0, one_le_cliqueChainBlockSize hδ _⟩⟩
    have hv : (extremalCliqueChainGraph δ k).dist v₀ vEnd = 3 * k - 1 := by
      rw [extremalCliqueChainGraph_dist_of_ne_val hδ hk (by dsimp only [v₀, vEnd]; omega)]
      dsimp only [v₀, vEnd]; omega
    exact hv ▸ (extremalCliqueChainGraph δ k).dist_le_diam hconn.ediam_ne_top

/-- For $\delta \ge 2$ and even $k \ge 2$, `extremalCliqueChainGraph δ k` has radius
$3(k / 2)$. -/
theorem extremalCliqueChainGraph_graphRadius {δ k : ℕ} (hδ : 2 ≤ δ) (hk : 2 ≤ k)
    (heven : Even k) :
    graphRadius (extremalCliqueChainGraph δ k) = 3 * (k / 2) := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 1 ≤ m := by omega
  have hdiv : (m + m) / 2 = m := by omega
  rw [hdiv]
  have hconn := extremalCliqueChainGraph_connected hδ hk
  let u₀ : Σ i : Fin (3 * (m + m)), Fin (cliqueChainBlockSize δ (m + m) i) :=
    ⟨⟨3 * m - 1, by omega⟩, ⟨0, one_le_cliqueChainBlockSize hδ _⟩⟩
  refine le_antisymm (graphRadius_le_of_forall_dist_le hconn (u := u₀) fun y ↦ ?_) ?_
  · rw [extremalCliqueChainGraph_def,
      seqSumTop_dist (by omega) (one_le_cliqueChainBlockSize hδ)]
    split_ifs <;> [omega; omega; (dsimp only [u₀]; have := y.1.isLt; omega)]
  · rw [le_graphRadius_iff_of_connected hconn]; intro x
    by_cases hx : x.1.val < 3 * m
    · let vEnd : Σ i : Fin (3 * (m + m)), Fin (cliqueChainBlockSize δ (m + m) i) :=
        ⟨⟨3 * (m + m) - 1, by omega⟩, ⟨0, one_le_cliqueChainBlockSize hδ _⟩⟩
      have hd : 3 * m ≤ (extremalCliqueChainGraph δ (m + m)).dist x vEnd := by
        rw [extremalCliqueChainGraph_dist_of_ne_val hδ hk (by dsimp only [vEnd]; omega)]
        dsimp only [vEnd]; omega
      exact (Nat.cast_le.mpr hd).trans
        ((hconn x vEnd).coe_dist_eq_edist.trans_le
          (extremalCliqueChainGraph δ (m + m)).edist_le_eccent)
    · let v₀ : Σ i : Fin (3 * (m + m)), Fin (cliqueChainBlockSize δ (m + m) i) :=
        ⟨⟨0, by omega⟩, ⟨0, one_le_cliqueChainBlockSize hδ _⟩⟩
      have hd : 3 * m ≤ (extremalCliqueChainGraph δ (m + m)).dist x v₀ := by
        rw [extremalCliqueChainGraph_dist_of_ne_val hδ hk (by dsimp only [v₀]; omega)]
        dsimp only [v₀]; omega
      exact (Nat.cast_le.mpr hd).trans
        ((hconn x v₀).coe_dist_eq_edist.trans_le
          (extremalCliqueChainGraph δ (m + m)).edist_le_eccent)

private lemma sum_cliqueChainBlockSize_univ {δ k : ℕ} (hδ : 2 ≤ δ) (hk : 2 ≤ k) :
    ∑ j : Fin (3 * k), cliqueChainBlockSize δ k j = k * (δ + 1) + 2 := by
  simpa [Fintype.card_sigma] using card_extremalCliqueChainGraph hδ hk

private lemma two_mul_transmission_zero_extremalCliqueChainGraph {δ k : ℕ} (hδ : 2 ≤ δ)
    (hk : 2 ≤ k) :
    2 * (extremalCliqueChainGraph δ k).transmission
        ⟨⟨0, by omega⟩, ⟨0, one_le_cliqueChainBlockSize hδ _⟩⟩ =
      (3 * k - 1) * (k * (δ + 1) + 2) := by
  rw [extremalCliqueChainGraph_def,
    seqSumTop_transmission (by omega) (one_le_cliqueChainBlockSize hδ)]
  dsimp only
  have hb0 : cliqueChainBlockSize δ k ⟨0, by omega⟩ = 1 := by
    rw [cliqueChainBlockSize_def]; simp
  rw [hb0, Nat.sub_self, zero_add]
  have h0 : ∑ j : Fin (3 * k),
        cliqueChainBlockSize δ k j * Int.natAbs (((0 : ℕ) : ℤ) - (j.val : ℤ)) =
      ∑ j : Fin (3 * k), cliqueChainBlockSize δ k j * j.val :=
    Finset.sum_congr rfl fun j _ ↦ by congr 1; omega
  have hrefl : ∑ j : Fin (3 * k), cliqueChainBlockSize δ k j * j.val =
      ∑ j : Fin (3 * k), cliqueChainBlockSize δ k j * (3 * k - 1 - j.val) :=
    Finset.sum_bij' (fun j _ ↦ rev3Fin j) (fun j _ ↦ rev3Fin j)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      (fun j _ ↦ rev3Fin_involutive j) (fun j _ ↦ rev3Fin_involutive j) fun j _ ↦ by
        rw [cliqueChainBlockSize_rev (by omega) j]; congr 1
        dsimp only [rev3Fin]; have := j.isLt; omega
  rw [h0, two_mul, ← sum_cliqueChainBlockSize_univ hδ hk, Nat.mul_comm (3 * k - 1),
    Finset.sum_mul]
  nth_rw 2 [hrefl]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← Nat.mul_add]; congr 1; have := j.isLt; omega

private lemma transmission_center_extremalCliqueChainGraph {δ m : ℕ} (hδ : 2 ≤ δ) (hm : 1 ≤ m) :
    (extremalCliqueChainGraph δ (m + m)).transmission
        ⟨⟨3 * m, by omega⟩, ⟨0, one_le_cliqueChainBlockSize hδ _⟩⟩ =
      3 * (δ + 1) * m ^ 2 + 6 * m - 3 := by
  rw [extremalCliqueChainGraph_def,
    seqSumTop_transmission (by omega) (one_le_cliqueChainBlockSize hδ)]
  dsimp only
  have hbm : cliqueChainBlockSize δ (m + m) ⟨3 * m, by omega⟩ = 1 := by
    rw [cliqueChainBlockSize_def]; dsimp only; split_ifs <;> omega
  rw [hbm, Nat.sub_self, zero_add,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin (3 * (m + m)) ↦ j.val < 3 * m)]
  have hL : ∑ j ∈ Finset.univ.filter (fun j : Fin (3 * (m + m)) ↦ j.val < 3 * m),
        cliqueChainBlockSize δ (m + m) j * Int.natAbs (((3 * m : ℕ) : ℤ) - (j.val : ℤ)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (3 * (m + m)) ↦ j.val < 3 * m),
        cliqueChainBlockSize δ (m + m) j * (3 * m - j.val) :=
    Finset.sum_congr rfl fun j hj ↦ by have := (Finset.mem_filter.mp hj).2; congr 1; omega
  have hR : ∑ j ∈ Finset.univ.filter (fun j : Fin (3 * (m + m)) ↦ ¬ j.val < 3 * m),
        cliqueChainBlockSize δ (m + m) j * Int.natAbs (((3 * m : ℕ) : ℤ) - (j.val : ℤ)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (3 * (m + m)) ↦ j.val < 3 * m),
        cliqueChainBlockSize δ (m + m) j * (3 * m - 1 - j.val) :=
    Finset.sum_bij' (fun j _ ↦ rev3Fin j) (fun j _ ↦ rev3Fin j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by have := (Finset.mem_filter.mp hj).2; dsimp only [rev3Fin]; have := j.isLt; omega⟩)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by have := (Finset.mem_filter.mp hj).2; dsimp only [rev3Fin]; have := j.isLt; omega⟩)
      (fun j _ ↦ rev3Fin_involutive j) (fun j _ ↦ rev3Fin_involutive j) fun j hj ↦ by
        rw [cliqueChainBlockSize_rev (by omega) j]; congr 1
        dsimp only [rev3Fin]; have := (Finset.mem_filter.mp hj).2; have := j.isLt; omega
  rw [hL, hR, ← Finset.sum_add_distrib]
  have hcomb : ∑ j ∈ Finset.univ.filter (fun j : Fin (3 * (m + m)) ↦ j.val < 3 * m),
        (cliqueChainBlockSize δ (m + m) j * (3 * m - j.val) +
          cliqueChainBlockSize δ (m + m) j * (3 * m - 1 - j.val)) =
      ∑ r ∈ Finset.range (3 * m),
        (periodicCliqueBlock δ r + (if r = 1 then 1 else 0)) * (6 * m - 1 - 2 * r) := by
    have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin (3 * (m + m)) ↦ j.val < 3 * m),
          (cliqueChainBlockSize δ (m + m) j * (3 * m - j.val) +
            cliqueChainBlockSize δ (m + m) j * (3 * m - 1 - j.val)) =
        ∑ i : Fin (3 * m),
          cliqueChainBlockSize δ (m + m) ⟨i.val, by omega⟩ * (6 * m - 1 - 2 * i.val) :=
      Finset.sum_bij' (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
        (fun i _ ↦ ⟨i.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl) fun j hj ↦ by
          dsimp only; have := (Finset.mem_filter.mp hj).2; rw [← Nat.mul_add]; congr 1; omega
    have hcongr : ∑ i : Fin (3 * m),
          cliqueChainBlockSize δ (m + m) ⟨i.val, by omega⟩ * (6 * m - 1 - 2 * i.val) =
        ∑ i : Fin (3 * m),
          (periodicCliqueBlock δ i.val + (if i.val = 1 then 1 else 0)) *
            (6 * m - 1 - 2 * i.val) :=
      Finset.sum_congr rfl fun i _ ↦ by
        have := i.isLt; congr 1; rw [cliqueChainBlockSize_def]; unfold periodicCliqueBlock
        dsimp only; split_ifs <;> omega
    rw [hbij, hcongr, Fin.sum_univ_eq_sum_range
      (fun r ↦ (periodicCliqueBlock δ r + (if r = 1 then 1 else 0)) * (6 * m - 1 - 2 * r))]
  have hadd : ∑ r ∈ Finset.range (3 * m),
      (periodicCliqueBlock δ r + (if r = 1 then 1 else 0)) * (6 * m - 1 - 2 * r) =
      (∑ r ∈ Finset.range (3 * m), periodicCliqueBlock δ r * (6 * m - 1 - 2 * r)) +
        (6 * m - 3) := by
    simp_rw [Nat.add_mul]; rw [Finset.sum_add_distrib]; congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 1 < 3 * m))]
    have hrest : ∑ x ∈ (Finset.range (3 * m)).erase 1,
        (if x = 1 then 1 else 0) * (6 * m - 1 - 2 * x) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by simp [Finset.ne_of_mem_erase hx]
    rw [hrest, add_zero]; simp only [↓reduceIte, one_mul]; omega
  have hper_weighted : ∀ (N p : ℕ), p ≤ N →
      ∑ r ∈ Finset.range (3 * p), periodicCliqueBlock δ r * (6 * N - 1 - 2 * r) =
        3 * (δ + 1) * p * (2 * N - p) := fun N p hpN ↦ by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [show 3 * (p + 1) = 3 * p + 3 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ih (by omega)]
      have h0 : periodicCliqueBlock δ (3 * p) = 1 := by
        unfold periodicCliqueBlock; split_ifs <;> omega
      have h1 : periodicCliqueBlock δ (3 * p + 1) = δ - 1 := by
        unfold periodicCliqueBlock; split_ifs <;> omega
      have h2 : periodicCliqueBlock δ (3 * p + 2) = 1 := by
        unfold periodicCliqueBlock; split_ifs <;> omega
      rw [h0, h1, h2]
      zify [show 1 ≤ δ by omega, show 2 * (3 * p) ≤ 6 * N - 1 by omega,
        show 2 * (3 * p + 1) ≤ 6 * N - 1 by omega, show 2 * (3 * p + 2) ≤ 6 * N - 1 by omega,
        show 1 ≤ 6 * N by omega, show p ≤ 2 * N by omega, show p + 1 ≤ 2 * N by omega]
      ring
  rw [hcomb, hadd, hper_weighted m m le_rfl, show 2 * m - m = m by omega]
  zify [show 3 ≤ 6 * m by omega, show 3 ≤ 3 * (δ + 1) * m ^ 2 + 6 * m by nlinarith]; ring

/-- Sharp proximity upper bound on `extremalCliqueChainGraph δ k` ($\delta \ge 2$, $k \ge 2$ even,
$n = k(\delta + 1) + 2$). -/
theorem proximity_extremalCliqueChainGraph_le {δ k n : ℕ} (hδ : 2 ≤ δ) (hk : 2 ≤ k)
    (heven : Even k) (hn : n = k * (δ + 1) + 2) :
    proximity (extremalCliqueChainGraph δ k) ≤ 3 * ((n : ℝ) + 1) / (4 * ((δ : ℝ) + 1)) := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 1 ≤ m := by omega
  let u_c : Σ i : Fin (3 * (m + m)), Fin (cliqueChainBlockSize δ (m + m) i) :=
    ⟨⟨3 * m, by omega⟩, ⟨0, one_le_cliqueChainBlockSize hδ _⟩⟩
  refine (proximity_le_avgDist _ u_c).trans ?_
  rw [avgDist_def, card_extremalCliqueChainGraph hδ hk, ← hn,
    transmission_center_extremalCliqueChainGraph hδ hm]
  have hn_ge : 8 ≤ n := by nlinarith
  have hden1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    linarith
  have hden2 : (0 : ℝ) < 4 * ((δ : ℝ) + 1) := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have htr_cast : ((3 * (δ + 1) * m ^ 2 + 6 * m - 3 : ℕ) : ℝ) =
      3 * ((δ : ℝ) + 1) * (m : ℝ) ^ 2 + 6 * (m : ℝ) - 3 := by
    rw [Nat.cast_sub (by nlinarith : 3 ≤ 3 * (δ + 1) * m ^ 2 + 6 * m)]; push_cast; ring
  have hn_cast : (n : ℝ) = 2 * (m : ℝ) * ((δ : ℝ) + 1) + 2 := by
    have : n = (m + m) * (δ + 1) + 2 := hn
    have hc : (n : ℝ) = (((m + m) * (δ + 1) + 2 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hc; linarith
  rw [htr_cast, hn_cast]
  have hδ_r : (2 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  nlinarith

/-- Additive-constant sharpness of `remoteness_sub_proximity_le_dankelmann` on
`extremalCliqueChainGraph δ k` ($\delta \ge 2$, $k \ge 2$ even, $n = k(\delta + 1) + 2$), with a
universal constant gap bound independent of $n$ and $\delta$. -/
theorem remoteness_sub_proximity_extremalCliqueChainGraph_sharpness {δ k n : ℕ} (hδ : 2 ≤ δ)
    (hk : 2 ≤ k) (heven : Even k) (hn : n = k * (δ + 1) + 2) :
    (3 * (n : ℝ) / (4 * ((δ : ℝ) + 1)) + 3) -
        (remoteness (extremalCliqueChainGraph δ k) -
          proximity (extremalCliqueChainGraph δ k)) ≤ 19 / 4 := by
  let G := extremalCliqueChainGraph δ k
  let v₀ : Σ i : Fin (3 * k), Fin (cliqueChainBlockSize δ k i) :=
    ⟨⟨0, by omega⟩, ⟨0, one_le_cliqueChainBlockSize hδ _⟩⟩
  have hrem : (3 * (k : ℝ) - 1) / 2 ≤ remoteness G := by
    refine le_trans ?_ (avgDist_le_remoteness G v₀)
    rw [avgDist_def, card_extremalCliqueChainGraph hδ hk, ← hn]
    have hn_ge : 8 ≤ n := by nlinarith
    have hden : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
      linarith
    rw [le_div_iff₀ hden]
    have htr0 : 2 * (G.transmission v₀ : ℝ) = (3 * (k : ℝ) - 1) * (n : ℝ) := by
      have hnat := two_mul_transmission_zero_extremalCliqueChainGraph hδ hk
      rw [← hn] at hnat
      have hcast : ((2 * G.transmission v₀ : ℕ) : ℝ) = (((3 * k - 1) * n : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_ofNat] at hcast
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 3 * k)] at hcast
      push_cast at hcast; exact hcast
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hprox := proximity_extremalCliqueChainGraph_le hδ hk heven hn
  have hδ_r : (2 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hn_r : (n : ℝ) = (k : ℝ) * ((δ : ℝ) + 1) + 2 := by
    have hc : (n : ℝ) = ((k * (δ + 1) + 2 : ℕ) : ℝ) := by exact_mod_cast hn
    push_cast at hc; exact hc
  have hid : (3 * (n : ℝ) / (4 * ((δ : ℝ) + 1)) + 3) -
      ((3 * (k : ℝ) - 1) / 2 - 3 * ((n : ℝ) + 1) / (4 * ((δ : ℝ) + 1))) =
      7 / 2 + 15 / (4 * ((δ : ℝ) + 1)) := by
    rw [hn_r]; have : (δ : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  have h15 : 15 / (4 * ((δ : ℝ) + 1)) ≤ 5 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  linarith

/-- Additive-constant sharpness (for fixed minimum degree $\delta$) of
`diam_sub_proximity_le_dankelmann` on `extremalCliqueChainGraph δ k` ($\delta \ge 2$, $k \ge 6$
even, $n = k(\delta + 1) + 2 \ge 20$). -/
theorem diam_sub_proximity_extremalCliqueChainGraph_sharpness {δ k n : ℕ} (hδ : 2 ≤ δ)
    (hk : 6 ≤ k) (heven : Even k) (hn : n = k * (δ + 1) + 2) :
    (9 / (4 * ((δ : ℝ) + 1)) * (n : ℝ) + (3 / 4 : ℝ) * (δ : ℝ)) -
        (((extremalCliqueChainGraph δ k).diam : ℝ) -
          proximity (extremalCliqueChainGraph δ k)) ≤
      (3 / 4 : ℝ) * (δ : ℝ) + 13 / 4 := by
  have hk2 : 2 ≤ k := by omega
  rw [extremalCliqueChainGraph_diam hδ hk2, Nat.cast_sub (by omega : 1 ≤ 3 * k)]; push_cast
  have hprox := proximity_extremalCliqueChainGraph_le hδ hk2 heven hn
  have hδ_r : (2 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hn_r : (n : ℝ) = (k : ℝ) * ((δ : ℝ) + 1) + 2 := by
    have hc : (n : ℝ) = ((k * (δ + 1) + 2 : ℕ) : ℝ) := by exact_mod_cast hn
    push_cast at hc; exact hc
  have hid : (9 / (4 * ((δ : ℝ) + 1)) * (n : ℝ) + (3 / 4 : ℝ) * (δ : ℝ)) -
      ((3 * (k : ℝ) - 1) - 3 * ((n : ℝ) + 1) / (4 * ((δ : ℝ) + 1))) =
      (3 / 4 : ℝ) * (δ : ℝ) + 1 + 27 / (4 * ((δ : ℝ) + 1)) := by
    rw [hn_r]; have : (δ : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  have h27 : 27 / (4 * ((δ : ℝ) + 1)) ≤ 9 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  linarith

/-- Additive-constant sharpness of `radius_sub_proximity_le_dankelmann` on
`extremalCliqueChainGraph δ k` ($\delta \ge 2$, $k \ge 6$ even, $n = k(\delta + 1) + 2$), with a
universal constant gap bound independent of $n$ and $\delta$. -/
theorem radius_sub_proximity_extremalCliqueChainGraph_sharpness {δ k n : ℕ} (hδ : 2 ≤ δ)
    (hk : 6 ≤ k) (heven : Even k) (hn : n = k * (δ + 1) + 2) :
    (3 / (4 * ((δ : ℝ) + 1)) * (n : ℝ) + (8 * (δ : ℝ) + 5) / (4 * ((δ : ℝ) + 1))) -
        ((graphRadius (extremalCliqueChainGraph δ k) : ℝ) -
          proximity (extremalCliqueChainGraph δ k)) ≤ 3 := by
  have hk2 : 2 ≤ k := by omega
  rw [extremalCliqueChainGraph_graphRadius hδ hk2 heven]
  obtain ⟨m, rfl⟩ := heven
  have hdiv : (m + m) / 2 = m := by omega
  rw [hdiv]; push_cast
  have hprox := proximity_extremalCliqueChainGraph_le hδ hk2 ⟨m, rfl⟩ hn
  have hδ_r : (2 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hn_r : (n : ℝ) = 2 * (m : ℝ) * ((δ : ℝ) + 1) + 2 := by
    have hc : (n : ℝ) = (((m + m) * (δ + 1) + 2 : ℕ) : ℝ) := by exact_mod_cast hn
    push_cast at hc; linarith
  have hid : (3 / (4 * ((δ : ℝ) + 1)) * (n : ℝ) + (8 * (δ : ℝ) + 5) / (4 * ((δ : ℝ) + 1))) -
      (3 * (m : ℝ) - 3 * ((n : ℝ) + 1) / (4 * ((δ : ℝ) + 1))) =
      2 + 3 / ((δ : ℝ) + 1) := by
    rw [hn_r]; have : (δ : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  have h3 : 3 / ((δ : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  linarith

/-- Joint two-sided sandwich verification on `extremalCliqueChainGraph δ k` ($\delta \ge 2$,
$k \ge 6$ even, $n = k(\delta + 1) + 2$): all standing hypotheses of the three Dankelmann
minimum-degree bounds (`20 ≤ n` and `δ < n / 4 - 1`) hold simultaneously, sandwiching all three
differences within explicit additive gaps. -/
theorem extremalCliqueChainGraph_dankelmann_sandwich {δ k n : ℕ} (hδ : 2 ≤ δ) (hk : 6 ≤ k)
    (heven : Even k) (hn : n = k * (δ + 1) + 2) :
    let G := extremalCliqueChainGraph δ k
    20 ≤ n ∧ ((δ : ℝ) < (n : ℝ) / 4 - 1) ∧
      (remoteness G - proximity G ≤ 3 * (n : ℝ) / (4 * ((δ : ℝ) + 1)) + 3 ∧
        (3 * (n : ℝ) / (4 * ((δ : ℝ) + 1)) + 3) - (remoteness G - proximity G) ≤ 19 / 4) ∧
      ((G.diam : ℝ) - proximity G ≤
          9 / (4 * ((δ : ℝ) + 1)) * (n : ℝ) + (3 / 4 : ℝ) * (δ : ℝ) ∧
        (9 / (4 * ((δ : ℝ) + 1)) * (n : ℝ) + (3 / 4 : ℝ) * (δ : ℝ)) -
          ((G.diam : ℝ) - proximity G) ≤ (3 / 4 : ℝ) * (δ : ℝ) + 13 / 4) ∧
      ((graphRadius G : ℝ) - proximity G ≤
          3 / (4 * ((δ : ℝ) + 1)) * (n : ℝ) + (8 * (δ : ℝ) + 5) / (4 * ((δ : ℝ) + 1)) ∧
        (3 / (4 * ((δ : ℝ) + 1)) * (n : ℝ) + (8 * (δ : ℝ) + 5) / (4 * ((δ : ℝ) + 1))) -
          ((graphRadius G : ℝ) - proximity G) ≤ 3) := by
  have hk2 : 2 ≤ k := by omega
  have hn20 : 20 ≤ n := by nlinarith
  have hδ_lt : (δ : ℝ) < (n : ℝ) / 4 - 1 := by
    have hn_ge : 6 * δ + 8 ≤ n := by nlinarith
    have hn_r : (6 : ℝ) * δ + 8 ≤ (n : ℝ) := by exact_mod_cast hn_ge
    have hδ_r : (2 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
    linarith
  have hconn := extremalCliqueChainGraph_connected hδ hk2
  have hcard : Fintype.card (Σ i : Fin (3 * k), Fin (cliqueChainBlockSize δ k i)) = n :=
    (card_extremalCliqueChainGraph hδ hk2).trans hn.symm
  have hmin := extremalCliqueChainGraph_minDegree hδ hk2
  exact ⟨hn20, hδ_lt,
    ⟨remoteness_sub_proximity_le_dankelmann _ hδ hconn hcard hmin,
      remoteness_sub_proximity_extremalCliqueChainGraph_sharpness hδ hk2 heven hn⟩,
    ⟨diam_sub_proximity_le_dankelmann _ hn20 hδ hconn hcard hmin,
      diam_sub_proximity_extremalCliqueChainGraph_sharpness hδ hk heven hn⟩,
    ⟨radius_sub_proximity_le_dankelmann _ hδ_lt hconn hcard hmin,
      radius_sub_proximity_extremalCliqueChainGraph_sharpness hδ hk heven hn⟩⟩

end ExtremalCliqueChain

end Papers.arxiv_2106_02500
