module

/- Source paper attribution (adapted work):
   Title: Mean-field models of dynamics on networks via moment closure: an automated procedure.
   Authors/Creators: Bert Wuyts and Jan Sieber (2021-11-15).
   Source: arXiv:2111.07643 (https://arxiv.org/abs/2111.07643), DOI 10.1103/PhysRevE.106.054312.
   Copyright © 2021 Bert Wuyts and Jan Sieber.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   and https://creativecommons.org/licenses/by/4.0/legalcode.
   Warranty disclaimer: distributed without warranties per Section 5 of CC BY 4.0.
   Modification notice: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement notice: this adapted work does not imply endorsement by the authors. -/

public import Papers.arxiv_2111_07643.Motifs
public import Papers.arxiv_2111_07643.MotifConservation
public import Papers.arxiv_2111_07643.MotifCounterexamples
public import Papers.arxiv_2111_07643.MomentIndicators
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equation Counts, Graph Enumeration, Square-Lattice Subgraphs, and Conservation Rank

Formalization of Table `\ref{tab:Number-of-equations}` (`n_ch`, `n_g`, `n_eq`, `n_4`, `n_{4c}`),
Appendix `\ref{sec:Conservation-equations}`, and Section `\ref{sec:mf35}` of Bert Wuyts and
Jan Sieber, *"Mean-field models of dynamics on networks via moment closure: an automated
procedure"* (`arXiv:2111.07643`), proved under standard Lean axioms:
* `cumChainEqCount` (`[2, 5, 11, 21, 41]`), `cumChainEqCount_five_two_ne_36` (`41 ≠ 36`).
* `connGraph1`–`connGraph5`, `numConnectedGraphTypes` (`[1, 1, 2, 6, 21]`),
  `cumConnectedGraphTypes` (`[1, 2, 4, 10, 31]`).
* `motifClassCount`, `orderMotifEqCount` (`[2, 3, 10, 50, 354]`), `cumMotifEqCount` (`[2..419]`).
* `squareLattice`, `squareLattice_twoColorable`, `squareLattice_commonNeighbors_le_two`,
  `isSquareLatticeSubgraph`, `orderSquareLatticeEqCount` (`[2..78]`), `cumSquareLatticeEqCount`.
* `conservationMatrix`, `conservationMatrix_faithful`, `blockRemainingVars`,
  `orderSquareLatticeReduced` (`[1..24]`), `cumSquareLatticeReduced` (`[1, 2, 4, 14, 38]`),
  `cumSquareLatticeReduced_five_ne_37` (`38 ≠ 37`).
-/

@[expose] public section

namespace Papers.arxiv_2111_07643

section ChainEquationCounts
/-- Cumulative number of undirected chain motifs of orders `1..k` with `n` states (`n_ch`). -/
noncomputable def cumChainEqCount (k n : ℕ) : ℕ := ∑ m ∈ Finset.Icc 1 k, undirectedChainCount m n
/-- Definitional expansion of `cumChainEqCount`. -/
theorem cumChainEqCount_def (k n : ℕ) :
    cumChainEqCount k n = ∑ m ∈ Finset.Icc 1 k, undirectedChainCount m n := rfl

private lemma chainCount_two_of_eq {m v : ℕ}
    (h : 2 ^ m + 2 ^ ((m + 1) / 2) = 2 * v) : undirectedChainCount m 2 = v := by
  have hb := undirectedChainCount_eq_burnside m 2; omega
/-- Per-order undirected chain counts for `n = 2` and `m = 1..5`: `(2, 3, 6, 10, 20)`. -/
theorem undirectedChainCount_two_orders :
    undirectedChainCount 1 2 = 2 ∧ undirectedChainCount 2 2 = 3 ∧
      undirectedChainCount 3 2 = 6 ∧ undirectedChainCount 4 2 = 10 ∧
      undirectedChainCount 5 2 = 20 :=
  ⟨chainCount_two_of_eq (by decide), chainCount_two_of_eq (by decide),
   chainCount_two_of_eq (by decide), chainCount_two_of_eq (by decide),
   chainCount_two_of_eq (by decide)⟩

private lemma cum_1_five (f : ℕ → ℕ) {v1 v2 v3 v4 v5 : ℕ}
    (h : f 1 = v1 ∧ f 2 = v2 ∧ f 3 = v3 ∧ f 4 = v4 ∧ f 5 = v5) :
    ∑ m ∈ Finset.Icc 1 1, f m = v1 ∧ ∑ m ∈ Finset.Icc 1 2, f m = v1 + v2 ∧
      ∑ m ∈ Finset.Icc 1 3, f m = v1 + v2 + v3 ∧ ∑ m ∈ Finset.Icc 1 4, f m = v1 + v2 + v3 + v4 ∧
      ∑ m ∈ Finset.Icc 1 5, f m = v1 + v2 + v3 + v4 + v5 := by
  have st : ∀ k a b, 1 ≤ k → ∑ m ∈ Finset.Icc 1 k, f m = a → f (k + 1) = b →
      ∑ m ∈ Finset.Icc 1 (k + 1), f m = a + b :=
    fun k a b hk ha hb ↦ by rw [Finset.sum_Icc_succ_top (by omega), ha, hb]
  have s1 : ∑ m ∈ Finset.Icc 1 1, f m = v1 := by simp [h.1]
  have s2 := st 1 _ _ (by decide) s1 h.2.1; have s3 := st 2 _ _ (by decide) s2 h.2.2.1
  have s4 := st 3 _ _ (by decide) s3 h.2.2.2.1
  exact ⟨s1, s2, s3, s4, st 4 _ _ (by decide) s4 h.2.2.2.2⟩
/-- Exact cumulative undirected chain counts `n_ch` for `k = 1..5`, `n = 2`:
`(2, 5, 11, 21, 41)`. -/
theorem cumChainEqCount_two_values :
    cumChainEqCount 1 2 = 2 ∧ cumChainEqCount 2 2 = 5 ∧ cumChainEqCount 3 2 = 11 ∧
      cumChainEqCount 4 2 = 21 ∧ cumChainEqCount 5 2 = 41 := by
  simpa only [cumChainEqCount_def] using
    cum_1_five (fun m ↦ undirectedChainCount m 2) undirectedChainCount_two_orders
/-- Erratum witness for Table `\ref{tab:Number-of-equations}` at `k = 5, n = 2`: the paper's
formula `2 + ∑_{m=2}^5 \binom{m+1}{2}` evaluates to `36` because `\binom{6}{2} = 15` undercounts
the `20` undirected 5-chains, whereas `cumChainEqCount 5 2 = 41`. -/
theorem cumChainEqCount_five_two_ne_36 :
    cumChainEqCount 5 2 = 41 ∧
      2 + ∑ m ∈ Finset.Icc 2 5, Nat.choose (m + 2 - 1) 2 = 36 ∧
      cumChainEqCount 5 2 ≠ 36 := by
  have h41 := cumChainEqCount_two_values.2.2.2.2
  exact ⟨h41, by decide, by omega⟩

end ChainEquationCounts
section ConnectedGraphTypes
/-- Bit index for an unordered pair `{u, v}` with `u ≠ v` in upper-triangular encoding. -/
def pairBit (u v : ℕ) : ℕ := if u < v then v * (v - 1) / 2 + u else u * (u - 1) / 2 + v

private lemma pairBit_comm (u v : ℕ) : pairBit u v = pairBit v u := by
  rcases Nat.lt_trichotomy u v with h | rfl | h <;>
    first | rfl | simp [pairBit, h, Nat.not_lt.mpr h.le]
/-- Boolean adjacency predicate decoded from bitmask `code : ℕ`. -/
def maskAdj {m : ℕ} (code : ℕ) (u v : Fin m) : Bool :=
  u != v && ((code >>> pairBit u.1 v.1) &&& 1 == 1)
/-- Simple graph on `Fin m` encoded by upper-triangular bitmask `code : ℕ`. -/
def maskGraph (m code : ℕ) : SimpleGraph (Fin m) where
  Adj u v := maskAdj code u v = true
  symm := ⟨fun _ _ h ↦ by simp only [maskAdj, pairBit_comm, bne_comm] at h ⊢; exact h⟩
  loopless := ⟨fun _ h ↦ by simp [maskAdj] at h⟩

instance instDecidableRelMaskGraphAdj (m code : ℕ) : DecidableRel (maskGraph m code).Adj :=
  fun u v ↦ decidable_of_iff (maskAdj code u v = true) Iff.rfl

private lemma maskGraph_adj {m code : ℕ} {u v : Fin m} :
    (maskGraph m code).Adj u v ↔ maskAdj code u v = true := Iff.rfl
private def reachStep {m : ℕ} (a : Fin m → Fin m → Bool) (S : Fin m → Bool) (v : Fin m) : Bool :=
  S v || (List.finRange m).any fun u ↦ S u && a u v
private def reachIter {m : ℕ} (a : Fin m → Fin m → Bool) : ℕ → (Fin m → Bool) → Fin m → Bool
  | 0, S => S
  | k + 1, S => reachIter a k (reachStep a S)
private def isConnBool {m : ℕ} [NeZero m] (a : Fin m → Fin m → Bool) : Bool :=
  (List.finRange m).all fun v ↦ reachIter a m (fun u ↦ u == 0) v
private lemma reachIter_mono {m : ℕ} (a : Fin m → Fin m → Bool) :
    ∀ (k : ℕ) (S : Fin m → Bool) {u : Fin m}, S u = true → reachIter a k S u = true
  | 0, _, _, hu => hu
  | k + 1, S, _, hu => reachIter_mono a k _ (by simp [reachStep, hu])
private lemma reachIter_of_walk {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    ∀ {u v : Fin m} (w : G.Walk u v) (k : ℕ) (S : Fin m → Bool),
      S u = true → w.length ≤ k → reachIter (fun x y ↦ decide (G.Adj x y)) k S v = true
  | _, _, .nil, k, S, hu, _ => reachIter_mono _ k S hu
  | _, _, .cons _ _, 0, _, _, hk => by simp at hk
  | u, _, .cons h q, k' + 1, S, hu, hk => reachIter_of_walk G q k' _ (by
      simp only [reachStep, Bool.or_eq_true, List.any_eq_true, List.mem_finRange,
        Bool.and_eq_true, decide_eq_true_eq, true_and]; exact .inr ⟨u, hu, h⟩) (by simpa using hk)
private lemma reachIter_sound {m : ℕ} [NeZero m] (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    ∀ (k : ℕ) (S : Fin m → Bool), (∀ v : Fin m, S v = true → G.Reachable 0 v) →
      ∀ v : Fin m, reachIter (fun x y ↦ decide (G.Adj x y)) k S v = true → G.Reachable 0 v
  | 0, _, hS, v, hv => hS v hv
  | k + 1, S, hS, v, hv => reachIter_sound G k _ (fun w hw ↦ by
      simp only [reachStep, Bool.or_eq_true, List.any_eq_true, List.mem_finRange,
        Bool.and_eq_true, decide_eq_true_eq, true_and] at hw
      exact hw.elim (hS w) fun ⟨u, hu, h⟩ ↦ (hS u hu).trans h.reachable) v hv
private lemma connected_iff_isConnBool {m : ℕ} [NeZero m] (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] : G.Connected ↔ isConnBool (fun u v ↦ decide (G.Adj u v)) = true := by
  simp only [isConnBool, List.all_eq_true, List.mem_finRange, true_implies]; constructor
  · intro hc v; obtain ⟨p⟩ := hc 0 v; let q := p.toPath
    have := q.2.support_nodup.length_le_card; have := SimpleGraph.Walk.length_support q.1
    simp only [Fintype.card_fin] at *
    exact reachIter_of_walk G q.1 m (fun u ↦ u == 0) (beq_self_eq_true _) (by omega)
  · intro hb; have h0 : ∀ v : Fin m, G.Reachable 0 v := fun v ↦ reachIter_sound G m _
      (fun w hw ↦ by obtain rfl : w = 0 := (by simpa using hw); exact .refl 0) v (hb v)
    exact SimpleGraph.Connected.mk fun u v ↦ (h0 u).symm.trans (h0 v)
private lemma decide_maskGraph_adj (m code : ℕ) :
    (fun u v : Fin m ↦ decide ((maskGraph m code).Adj u v)) = maskAdj (m := m) code :=
  funext fun u ↦ funext fun v ↦ by simp [maskGraph_adj]
private lemma maskGraph_connected_of_bool {m : ℕ} [NeZero m] (code : ℕ)
    (h : isConnBool (maskAdj (m := m) code) = true) : (maskGraph m code).Connected :=
  (connected_iff_isConnBool _).mpr ((decide_maskGraph_adj m code).symm ▸ h)
private def boolDeg {m : ℕ} (a : Fin m → Fin m → Bool) (v : Fin m) : ℕ :=
  ((List.finRange m).filter (a v)).length
private def boolTriCount {m : ℕ} (a : Fin m → Fin m → Bool) : ℕ :=
  ((List.finRange m).map fun u ↦ ((List.finRange m).map fun v ↦
    ((List.finRange m).filter fun w ↦ a u v && a v w && a u w).length).sum).sum
private def degTriKey {m : ℕ} (a : Fin m → Fin m → Bool) : ℕ :=
  ((List.finRange m).map fun v ↦ (m + 1) ^ boolDeg a v).sum * 1000 + boolTriCount a
private lemma list_sum_map_finRange {M : Type*} [AddCommMonoid M] {m : ℕ} (f : Fin m → M) :
    ((List.finRange m).map f).sum = ∑ i : Fin m, f i := by rw [← Fin.sum_univ_def]
private lemma list_filter_finRange_length {m : ℕ} (p : Fin m → Bool) :
    ((List.finRange m).filter p).length = ∑ i : Fin m, if p i = true then 1 else 0 := by
  rw [← list_sum_map_finRange]; induction List.finRange m with
  | nil => simp | cons x _ ih => by_cases hx : p x = true <;> simp [hx, ih]; omega
private lemma boolDeg_eq_degree {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (v : Fin m) : boolDeg (fun x y ↦ decide (G.Adj x y)) v = G.degree v := by
  rw [boolDeg, list_filter_finRange_length, ← SimpleGraph.card_neighborFinset_eq_degree,
    Finset.card_eq_sum_ones, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext w; simp [SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl
private lemma degTriKey_congr {m : ℕ} (G H : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    degTriKey (fun x y ↦ decide (G.Adj x y)) = degTriKey (fun x y ↦ decide (H.Adj x y)) := by
  have hd (K : SimpleGraph (Fin m)) [DecidableRel K.Adj] :
      degTriKey (fun x y ↦ decide (K.Adj x y)) = (∑ v : Fin m, (m + 1) ^ K.degree v) * 1000 +
        ∑ u : Fin m, ∑ v : Fin m, ∑ w : Fin m,
          if K.Adj u v ∧ K.Adj v w ∧ K.Adj u w then 1 else 0 := by
    simp only [degTriKey, boolTriCount, list_sum_map_finRange, list_filter_finRange_length,
      boolDeg_eq_degree, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  rw [hd G, hd H]; refine congrArg₂ (· * 1000 + ·) ?_ ?_
  · rw [← Equiv.sum_comp e.toEquiv (fun v ↦ (m + 1) ^ H.degree v)]
    exact Finset.sum_congr rfl fun v _ ↦ by simp only [RelIso.coe_fn_toEquiv, e.degree_eq]
  · symm; rw [← Equiv.sum_comp e.toEquiv]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Equiv.sum_comp e.toEquiv]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Equiv.sum_comp e.toEquiv]
    exact Finset.sum_congr rfl fun w _ ↦ by simp only [RelIso.coe_fn_toEquiv, e.map_rel_iff]
private lemma nonIso_of_strictMono_degTriKey {m n : ℕ} (g : Fin (n + 1) → ℕ)
    (hs : ∀ i : Fin n, degTriKey (maskAdj (m := m) (g i.castSucc)) <
      degTriKey (maskAdj (m := m) (g i.succ))) :
    ∀ i j : Fin (n + 1), i ≠ j → IsEmpty (maskGraph m (g i) ≃g maskGraph m (g j)) :=
  have hm : StrictMono (fun k : Fin (n + 1) ↦ degTriKey (maskAdj (m := m) (g k))) :=
    Fin.strictMono_iff_lt_succ.mpr hs
  fun i j hij ↦ ⟨fun e ↦ hij (hm.injective <| by
    simpa only [decide_maskGraph_adj] using degTriKey_congr _ _ e)⟩
private def unpackPerm (m pcode : ℕ) [NeZero m] (i : Fin m) : Fin m :=
  ⟨((pcode >>> (3 * i.1)) &&& 7) % m, Nat.mod_lt _ (NeZero.pos m)⟩
private def isPermFn {m : ℕ} (f : Fin m → Fin m) : Bool :=
  (List.finRange m).all fun i ↦ (List.finRange m).any fun j ↦ f j == i
private def isGraphIsoFn {m : ℕ} (a₁ a₂ : Fin m → Fin m → Bool) (f : Fin m → Fin m) : Bool :=
  isPermFn f && (List.finRange m).all fun u ↦ (List.finRange m).all fun v ↦ a₁ u v == a₂ (f u) (f v)
private noncomputable def isoOfIsGraphIsoFn {m : ℕ} (G₁ G₂ : SimpleGraph (Fin m))
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (f : Fin m → Fin m)
    (h : isGraphIsoFn (fun x y ↦ decide (G₁.Adj x y)) (fun x y ↦ decide (G₂.Adj x y)) f = true) :
    G₁ ≃g G₂ where
  toEquiv := Equiv.ofBijective f <| (Fintype.bijective_iff_surjective_and_card f).mpr ⟨fun i ↦ by
    simp_all [isGraphIsoFn, isPermFn], rfl⟩
  map_rel_iff' := by
    simp only [isGraphIsoFn, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      beq_iff_eq] at h
    intro u v; simpa [Equiv.ofBijective_apply] using (h.2 u v).symm
/-- Canonical connected graph bitmasks for `m = 1` (`K₁`). -/
def conn1Code : Fin 1 → ℕ := ![0]
/-- Canonical connected graph bitmasks for `m = 2` (`K₂`). -/
def conn2Code : Fin 1 → ℕ := ![1]
/-- Canonical connected graph bitmasks for `m = 3` (`P₃, K₃`). -/
def conn3Code : Fin 2 → ℕ := ![5, 7]
/-- Canonical connected graph bitmasks for `m = 4` (`P₄, C₄, K_{1,3}, paw, diamond, K₄`). -/
def conn4Code : Fin 6 → ℕ := ![37, 45, 11, 39, 47, 63]
/-- Canonical connected graph bitmasks for `m = 5` (21 graphs sorted by `degTriKey`). -/
def conn5Code : Fin 21 → ℕ := ![549, 613, 523, 557, 117, 87, 222, 237, 119, 254, 75, 79, 235, 95,
  239, 127, 507, 223, 255, 511, 1023]
/-- Canonical representative of the unique connected graph on `Fin 1` (`K₁`). -/
abbrev connGraph1 (i : Fin 1) : SimpleGraph (Fin 1) := maskGraph 1 (conn1Code i)
/-- Canonical representative of the unique connected graph on `Fin 2` (`K₂`). -/
abbrev connGraph2 (i : Fin 1) : SimpleGraph (Fin 2) := maskGraph 2 (conn2Code i)
/-- Canonical representatives of the 2 connected graphs on `Fin 3` (`P₃, K₃`). -/
abbrev connGraph3 (i : Fin 2) : SimpleGraph (Fin 3) := maskGraph 3 (conn3Code i)
/-- Canonical representatives of the 6 connected graphs on `Fin 4`. -/
abbrev connGraph4 (i : Fin 6) : SimpleGraph (Fin 4) := maskGraph 4 (conn4Code i)
/-- Canonical representatives of the 21 connected graphs on `Fin 5`. -/
abbrev connGraph5 (i : Fin 21) : SimpleGraph (Fin 5) := maskGraph 5 (conn5Code i)
/-- Every canonical graph in `connGraph1`–`connGraph5` is connected. -/
theorem connGraph_connected :
    (∀ i, (connGraph1 i).Connected) ∧ (∀ i, (connGraph2 i).Connected) ∧
      (∀ i, (connGraph3 i).Connected) ∧ (∀ i, (connGraph4 i).Connected) ∧
      (∀ i, (connGraph5 i).Connected) :=
  let mk {m : ℕ} [NeZero m] (c : ℕ) (h) := maskGraph_connected_of_bool (m := m) c h
  ⟨fun i ↦ mk _ (by revert i; decide), fun i ↦ mk _ (by revert i; decide),
   fun i ↦ mk _ (by revert i; decide), fun i ↦ mk _ (by revert i; decide),
   fun i ↦ mk _ (by revert i; decide)⟩
/-- All canonical representatives at each order `m = 1..5` are pairwise non-isomorphic. -/
theorem connGraph_pairwise_nonIso :
    (∀ i j : Fin 1, i ≠ j → IsEmpty (connGraph1 i ≃g connGraph1 j)) ∧
      (∀ i j : Fin 1, i ≠ j → IsEmpty (connGraph2 i ≃g connGraph2 j)) ∧
      (∀ i j : Fin 2, i ≠ j → IsEmpty (connGraph3 i ≃g connGraph3 j)) ∧
      (∀ i j : Fin 6, i ≠ j → IsEmpty (connGraph4 i ≃g connGraph4 j)) ∧
      (∀ i j : Fin 21, i ≠ j → IsEmpty (connGraph5 i ≃g connGraph5 j)) :=
  let mk {m n : ℕ} (f : Fin (n + 1) → ℕ) (h) := nonIso_of_strictMono_degTriKey (m := m) f h
  ⟨fun i j h ↦ absurd (Subsingleton.elim i j) h, fun i j h ↦ absurd (Subsingleton.elim i j) h,
   mk conn3Code (by decide), mk conn4Code (by decide), mk conn5Code (by decide)⟩

private def conn3Lookup : List (ℕ × ℕ) :=
  [(0, 0), (0, 0), (0, 0), (0, 129), (0, 0), (0, 136), (0, 80), (1, 136)]
private def conn4Lookup : List (ℕ × ℕ) :=
  [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(2,1672),(0,0),(0,209),
   (0,153),(3,1602),(0,0),(0,0),(0,0),(0,1553),(0,0),(2,1665),(0,1616),(3,1616),(0,0),(0,0),
   (0,1049),(3,706),(0,720),(3,720),(1,1616),(4,1616),(0,0),(0,0),(0,0),(0,1665),(0,0),(0,1672),
   (2,1553),(3,1672),(0,0),(0,1217),(0,0),(3,538),(0,664),(1,1672),(3,664),(4,1672),(0,0),(0,1224),
   (0,1112),(1,1224),(0,0),(3,531),(3,643),(4,1665),(2,209),(3,1224),(3,1112),(4,1224),(3,1091),
   (4,1217),(4,1049),(5,1672)]
private def conn5Lookup : List (List (ℕ × ℕ)) := [
  [(0,0),(0,2257),(2,10433),(4,14346),(2,8732),(3,10433),(5,10251),(8,10251),(0,18056),(1,18056),
   (3,8732),(7,5316),(4,13380),(7,6170),(8,9796),(14,2131)],
  [(0,0),(3,17475),(3,17048),(7,18056),(3,17601),(6,18000),(7,17930),(9,14416),(3,18056),
   (7,17048),(6,17090),(9,13058),(7,16922),(9,13408),(9,12932),(16,2201)],
  [(0,0),(10,18056),(2,17496),(11,10440),(2,17608),(11,10328),(3,6275),(13,6352),(2,18056),
   (11,8984),(3,5379),(13,5904),(3,5155),(13,5792),(6,6352),(17,6352)],
  [(0,0),(5,18000),(5,17986),(8,14353),(11,17937),(13,14353),(13,14346),(15,14353),(4,16474),
   (7,13408),(7,13380),(9,6170),(12,13345),(14,9761),(14,6163),(18,6170)],
  [(0,0),(13,18000),(8,18049),(14,18056),(13,17937),(17,18000),(14,14353),(18,14416),(8,16537),
   (14,17048),(9,17090),(16,17608),(14,13345),(18,13408),(16,10265),(19,10328)],
  [(0,0),(15,18056),(15,18049),(18,18056),(15,17937),(18,18000),(18,17986),(19,18056),(15,16593),
   (18,17104),(18,17090),(19,17608),(18,16922),(19,17496),(19,17475),(20,18056)]]
private def boolsCode : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * boolsCode bs
private lemma boolsCode_lt (bs : List Bool) : boolsCode bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [boolsCode] | cons b _ _ => cases b <;> simp [boolsCode, pow_succ'] <;> omega
private def maskOfAdj3 (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj] : Fin 8 :=
  ⟨boolsCode [decide (G.Adj 0 1), decide (G.Adj 0 2), decide (G.Adj 1 2)], boolsCode_lt _⟩
private def maskOfAdj4 (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] : Fin 64 :=
  ⟨boolsCode [decide (G.Adj 0 1), decide (G.Adj 0 2), decide (G.Adj 1 2),
    decide (G.Adj 0 3), decide (G.Adj 1 3), decide (G.Adj 2 3)], boolsCode_lt _⟩
private lemma maskAdj_bool3Code : ∀ b0 b1 b2 : Bool, let c := boolsCode [b0, b1, b2]
    maskAdj (m := 3) c 0 1 = b0 ∧ maskAdj (m := 3) c 0 2 = b1 ∧ maskAdj (m := 3) c 1 2 = b2 :=
  by decide
private lemma maskAdj_bool6Code : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    let c := boolsCode [b0, b1, b2, b3, b4, b5]
    maskAdj (m := 4) c 0 1 = b0 ∧ maskAdj (m := 4) c 0 2 = b1 ∧ maskAdj (m := 4) c 1 2 = b2 ∧
    maskAdj (m := 4) c 0 3 = b3 ∧ maskAdj (m := 4) c 1 3 = b4 ∧ maskAdj (m := 4) c 2 3 = b5 := by
  decide
private lemma maskGraph_eq_of_lt {m c : ℕ} {G : SimpleGraph (Fin m)}
    (h : ∀ u v : Fin m, u < v → ((maskGraph m c).Adj u v ↔ G.Adj u v)) : maskGraph m c = G := by
  ext u v; rcases lt_trichotomy u v with huv | rfl | huv <;> first | exact h u v huv | simp |
    (rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := G)]; exact h v u huv)
private lemma maskOfAdj3_eq (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj] :
    maskGraph 3 (maskOfAdj3 G).1 = G := maskGraph_eq_of_lt fun u v huv ↦ by
  have hb := maskAdj_bool3Code (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 1 2))
  fin_cases u <;> fin_cases v <;> simp_all [maskGraph_adj, maskOfAdj3]
private lemma maskOfAdj4_eq (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] :
    maskGraph 4 (maskOfAdj4 G).1 = G := maskGraph_eq_of_lt fun u v huv ↦ by
  have hb := maskAdj_bool6Code (decide (G.Adj 0 1)) (decide (G.Adj 0 2))
    (decide (G.Adj 1 2)) (decide (G.Adj 0 3)) (decide (G.Adj 1 3)) (decide (G.Adj 2 3))
  fin_cases u <;> fin_cases v <;> simp_all [maskGraph_adj, maskOfAdj4]
private lemma isoOfMaskCert {m cm : ℕ} [NeZero m] [NeZero cm] (code : ℕ) (codes : Fin cm → ℕ)
    (p : ℕ × ℕ) (hlt : p.1 < cm) (hiso : isGraphIsoFn (maskAdj (m := m) code)
      (maskAdj (m := m) (codes ⟨p.1 % cm, Nat.mod_lt _ (NeZero.pos cm)⟩))
      (unpackPerm m p.2) = true) :
    ∃ i : Fin cm, Nonempty (maskGraph m code ≃g maskGraph m (codes i)) :=
  ⟨⟨p.1, hlt⟩, ⟨isoOfIsGraphIsoFn _ _ (unpackPerm m p.2) (by
    have hi : (⟨p.1 % cm, Nat.mod_lt _ (NeZero.pos cm)⟩ : Fin cm) = ⟨p.1, hlt⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hlt)
    rw [decide_maskGraph_adj, decide_maskGraph_adj, ← hi]; exact hiso)⟩⟩
private lemma complete_via_lookup {m cm k : ℕ} [NeZero m] [NeZero cm] (G : SimpleGraph (Fin m))
    (hG : G.Connected) (codes : Fin cm → ℕ) (tbl : List (ℕ × ℕ)) (c : Fin k)
    (heq : maskGraph m c.1 = G) (hchk : ∀ x : Fin k, isConnBool (maskAdj (m := m) x.1) = true →
      let p := tbl.getD x.1 (0, 0); p.1 < cm ∧ isGraphIsoFn (maskAdj (m := m) x.1)
        (maskAdj (m := m) (codes ⟨p.1 % cm, Nat.mod_lt _ (NeZero.pos cm)⟩))
        (unpackPerm m p.2) = true) : ∃ i : Fin cm, Nonempty (G ≃g maskGraph m (codes i)) := by
  rcases hchk c (by rw [← decide_maskGraph_adj, ← connected_iff_isConnBool, heq]; exact hG) with
    ⟨hlt, hiso⟩
  rw [← heq]; exact isoOfMaskCert c.1 codes (tbl.getD c.1 (0, 0)) hlt hiso
/-- Completeness of `connGraph1`–`connGraph4` for connected simple graphs of orders `1..4`. -/
theorem connGraph_le4_complete :
    (∀ G : SimpleGraph (Fin 1), G.Connected → ∃ i, Nonempty (G ≃g connGraph1 i)) ∧
      (∀ G : SimpleGraph (Fin 2), G.Connected → ∃ i, Nonempty (G ≃g connGraph2 i)) ∧
      (∀ G : SimpleGraph (Fin 3), G.Connected → ∃ i, Nonempty (G ≃g connGraph3 i)) ∧
      (∀ G : SimpleGraph (Fin 4), G.Connected → ∃ i, Nonempty (G ≃g connGraph4 i)) := by
  refine ⟨fun G _ ↦ ⟨0, ⟨⟨Equiv.refl _, fun {u v} ↦ by rw [Subsingleton.elim u v]; simp⟩⟩⟩,
    fun G hG ↦ ?_, fun G hG ↦ ?_, fun G hG ↦ ?_⟩
  · refine ⟨0, ⟨⟨Equiv.refl _, fun {u v} ↦ ?_⟩⟩⟩
    have h01 : G.Adj 0 1 := by
      obtain ⟨w⟩ := hG 0 1; cases w with
      | @cons _ y _ hadj _ => have : y = 1 := by have := hadj.ne'; omega
                              subst this; exact hadj
    fin_cases u <;> fin_cases v <;>
      simp [connGraph2, maskGraph_adj, maskAdj, pairBit, conn2Code, h01, h01.symm]
  · let _ := Classical.decRel G.Adj
    exact complete_via_lookup G hG conn3Code conn3Lookup
      (maskOfAdj3 G) (maskOfAdj3_eq G) (by decide)
  · let _ := Classical.decRel G.Adj
    exact complete_via_lookup G hG conn4Code conn4Lookup
      (maskOfAdj4 G) (maskOfAdj4_eq G) (by decide)

private lemma reachable_comap_of_walk_not_mem {m : ℕ} (G : SimpleGraph (Fin (m + 1)))
    (v : Fin (m + 1)) : ∀ {a b : Fin (m + 1)} (w : G.Walk a b), v ∉ w.support →
      ∀ (a' b' : Fin m), v.succAbove a' = a → v.succAbove b' = b →
        (G.comap v.succAbove).Reachable a' b'
  | _, _, .nil, _, a', b', ha, hb => Fin.succAbove_right_injective (ha.trans hb.symm) ▸ .refl a'
  | _, _, .cons (v := y) hadj q, hm, a', b', ha, hb => by
    obtain ⟨y', hy'⟩ := Fin.exists_succAbove_eq (fun h ↦ hm (by subst h; simp) : y ≠ v)
    have h' : (G.comap v.succAbove).Adj a' y' := by rwa [SimpleGraph.comap_adj, ha, hy']
    exact h'.reachable.trans
      (reachable_comap_of_walk_not_mem G v q (fun h ↦ hm (by simp [h])) y' b' hy' hb)
private lemma exists_connected_comap_of_connected {m : ℕ} (hm : 1 ≤ m)
    (G : SimpleGraph (Fin (m + 1))) (hconn : G.Connected) :
    ∃ v : Fin (m + 1), (G.comap v.succAbove).Connected := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨v, -, hvmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (m + 1)))
    (G.dist 0) Finset.univ_nonempty
  have hv0 : v ≠ 0 := fun hv ↦ by
    have := (hconn 0 ⟨1, by omega⟩).pos_dist_of_ne (by simp [Fin.ext_iff])
    have := hvmax ⟨1, by omega⟩ (Finset.mem_univ _); subst hv; rw [SimpleGraph.dist_self] at this
    omega
  obtain ⟨r₀, hr₀⟩ := Fin.exists_succAbove_eq hv0.symm
  refine ⟨v, SimpleGraph.Connected.mk fun r₁ r₂ ↦ ?_⟩
  have hr (r : Fin m) : (G.comap v.succAbove).Reachable r₀ r := by
    obtain ⟨p, _⟩ := hconn.exists_walk_length_eq_dist 0 (v.succAbove r)
    refine reachable_comap_of_walk_not_mem G v p (fun hmem ↦ ?_) r₀ r hr₀ rfl
    have := (p.take_spec hmem ▸ SimpleGraph.Walk.length_append (p.takeUntil v hmem)
      (p.dropUntil v hmem)).symm
    have : 0 < (p.dropUntil v hmem).length := Nat.pos_of_ne_zero fun h0 ↦
      (v.succAbove_ne r).symm ((p.dropUntil v hmem).eq_of_length_eq_zero h0)
    have := SimpleGraph.dist_le (p.takeUntil v hmem)
    have := hvmax (v.succAbove r) (Finset.mem_univ _); omega
  exact (hr r₁).symm.trans (hr r₂)
private def finset4Mask (S : Finset (Fin 4)) : Fin 16 :=
  ⟨boolsCode [decide ((0 : Fin 4) ∈ S), decide ((1 : Fin 4) ∈ S),
    decide ((2 : Fin 4) ∈ S), decide ((3 : Fin 4) ∈ S)], boolsCode_lt _⟩
private lemma pairBit_lt_six : ∀ i j : Fin 4, i ≠ j → pairBit i.1 j.1 < 6 := by decide
private lemma conn4Code_lt_64 : ∀ i : Fin 6, conn4Code i < 64 := by decide
private lemma bit_add_mul_64 (c4 s : ℕ) (k : Fin 6) :
    ((c4 + s * 64) >>> k.1) &&& 1 = (c4 >>> k.1) &&& 1 := by
  simp only [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; fin_cases k <;> simp <;> omega
private lemma extendGraphLast_mask4_bit (c4 : ℕ) (hc4 : c4 < 64) (S : Finset (Fin 4))
    (r : Fin 4) : (((c4 + (finset4Mask S).1 * 64) >>> (6 + r.1)) &&& 1 == 1) = decide (r ∈ S) := by
  have hbits : ∀ b0 b1 b2 b3 : Bool, ∀ r : Fin 4,
      ((boolsCode [b0, b1, b2, b3] >>> r.1) &&& 1 == 1) = (![b0, b1, b2, b3] r) := by decide
  rw [Nat.shiftRight_add, show (c4 + (finset4Mask S).1 * 64) >>> 6 = (finset4Mask S).1 by
    rw [Nat.shiftRight_eq_div_pow]; omega]
  have hr := hbits (decide ((0 : Fin 4) ∈ S)) (decide ((1 : Fin 4) ∈ S))
    (decide ((2 : Fin 4) ∈ S)) (decide ((3 : Fin 4) ∈ S)) r
  fin_cases r <;> simpa [finset4Mask] using hr
private lemma extendGraphLast_mask4_eq (c4 : ℕ) (hc4 : c4 < 64) (S : Finset (Fin 4)) :
    extendGraphLast (maskGraph 4 c4) S = maskGraph 5 (c4 + (finset4Mask S).1 * 64) :=
  (maskGraph_eq_of_lt fun u v huv ↦ by
    induction u using Fin.lastCases <;> induction v using Fin.lastCases
    · exact absurd huv (by decide)
    · exact absurd huv (Fin.not_lt.mpr (Fin.castSucc_lt_last _).le)
    · rename_i i
      have hbit : pairBit i.1 4 = 6 + i.1 := by
        dsimp [pairBit]; rw [ite_eq_left_iff.mpr (by have := i.isLt; omega)]
      rw [maskGraph_adj, maskAdj, extendGraphLast_adj_castSucc_last]
      simp only [Fin.val_castSucc, Fin.val_last, hbit, Bool.and_eq_true, bne_iff_ne, ne_eq,
        extendGraphLast_mask4_bit c4 hc4 S i]
      simp [show i.castSucc ≠ 4 from Fin.ne_of_lt (Fin.castSucc_lt_last i)]
    · rename_i i j; have hij : i ≠ j := Fin.ne_of_lt huv
      simp only [extendGraphLast_adj_castSucc, maskGraph_adj, maskAdj, Bool.and_eq_true, bne_iff_ne,
        ne_eq, Fin.castSucc_inj, show pairBit i.castSucc.1 j.castSucc.1 = pairBit i.1 j.1 from rfl,
        bit_add_mul_64 c4 (finset4Mask S).1 ⟨pairBit i.1 j.1, pairBit_lt_six i j hij⟩, hij,
        not_false_eq_true, true_and]).symm
/-- Completeness of `connGraph5` for all connected simple graphs on `Fin 5`. -/
theorem connGraph5_complete (G : SimpleGraph (Fin 5)) (hG : G.Connected) :
    ∃ i : Fin 21, Nonempty (G ≃g connGraph5 i) := by
  classical
  obtain ⟨v, hv⟩ := exists_connected_comap_of_connected (by decide) G hG
  obtain ⟨i4, ⟨e4⟩⟩ := connGraph_le4_complete.2.2.2 (G.comap v.succAbove) hv
  let S : Finset (Fin 4) := Finset.univ.filter fun r ↦ G.Adj v (v.succAbove (e4.symm r))
  have hS_ne : S.Nonempty := by
    have ⟨w, hw⟩ : ∃ w : Fin 5, w ≠ v := if h : v = 0 then ⟨1, by simp [h]⟩ else ⟨0, Ne.symm h⟩
    obtain ⟨p⟩ := hG v w; rcases p with _ | ⟨hadj, _⟩; · exact absurd rfl hw
    obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hadj.ne'
    exact ⟨e4 r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hr] using hadj⟩⟩
  let pre (x : Fin 5) (hx : x ≠ v) : Fin 4 := Classical.choose (Fin.exists_succAbove_eq hx)
  have hpre (x : Fin 5) (hx : x ≠ v) : v.succAbove (pre x hx) = x :=
    Classical.choose_spec (Fin.exists_succAbove_eq hx)
  let fFun (x : Fin 5) : Fin 5 := if hx : x = v then Fin.last 4 else (e4 (pre x hx)).castSucc
  have hf_bij : Function.Bijective fFun := (Fintype.bijective_iff_surjective_and_card fFun).mpr
    ⟨fun y ↦ y.lastCases ⟨v, by simp [fFun]⟩ fun j ↦ ⟨v.succAbove (e4.symm j), by
      have hne := v.succAbove_ne (e4.symm j); simp only [fFun, hne, ↓reduceDIte]
      rw [Fin.succAbove_right_injective (hpre _ hne)]; simp⟩, rfl⟩
  have eExt : G ≃g extendGraphLast (connGraph4 i4) S :=
    { toEquiv := Equiv.ofBijective fFun hf_bij
      map_rel_iff' := fun {x y} ↦ by
        change (extendGraphLast (connGraph4 i4) S).Adj (fFun x) (fFun y) ↔ G.Adj x y
        by_cases hx : x = v <;> by_cases hy : y = v
        · subst hx hy; simp [fFun]
        · subst hx; simp only [fFun, hy, ↓reduceDIte, extendGraphLast_adj_last_castSucc]
          simp [S, hpre y hy]
        · subst hy; simp only [fFun, hx, ↓reduceDIte, extendGraphLast_adj_castSucc_last]
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, e4.symm_apply_apply,
            hpre x hx]; exact G.adj_comm y x
        · simp [fFun, hx, hy, extendGraphLast_adj_castSucc, e4.map_rel_iff, hpre x hx, hpre y hy] }
  have hS_mask_ne : finset4Mask S ≠ 0 := by
    rcases hS_ne with ⟨r, _⟩; intro h0; have hv0 : (finset4Mask S).1 = 0 := congrArg Fin.val h0
    simp only [finset4Mask, boolsCode] at hv0; fin_cases r <;> simp_all
  have hchk : ∀ i4 : Fin 6, ∀ s : Fin 16, s ≠ 0 →
      let q := (conn5Lookup.getD i4.1 []).getD s.1 (0, 0)
      q.1 < 21 ∧ isGraphIsoFn (maskAdj (m := 5) (conn4Code i4 + s.1 * 64))
        (maskAdj (m := 5) (conn5Code ⟨q.1 % 21, Nat.mod_lt _ (by decide)⟩))
        (unpackPerm 5 q.2) = true := by intro i4; fin_cases i4 <;> decide
  rcases hchk i4 (finset4Mask S) hS_mask_ne with ⟨hlt, hiso⟩
  obtain ⟨j, ⟨e2⟩⟩ := isoOfMaskCert (m := 5) (cm := 21) (conn4Code i4 + (finset4Mask S).1 * 64)
    conn5Code ((conn5Lookup.getD i4.1 []).getD (finset4Mask S).1 (0, 0)) hlt hiso
  rw [← extendGraphLast_mask4_eq (conn4Code i4) (conn4Code_lt_64 i4) S] at e2
  exact ⟨j, ⟨eExt.trans e2⟩⟩
/-- Isomorphism equivalence relation on `SimpleGraph (Fin m)`. -/
def graphIsoSetoid (m : ℕ) : Setoid (SimpleGraph (Fin m)) where
  r G H := Nonempty (G ≃g H)
  iseqv := ⟨fun _ ↦ ⟨SimpleGraph.Iso.refl⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩
/-- Connectedness predicate lifted to `Quotient (graphIsoSetoid m)`. -/
def isConnectedClass {m : ℕ} : Quotient (graphIsoSetoid m) → Prop :=
  Quotient.lift (·.Connected) fun _ _ ⟨e⟩ ↦ propext e.connected_iff
/-- Number of isomorphism classes of connected simple graphs on `Fin m` (`n_g` increment). -/
noncomputable def numConnectedGraphTypes (m : ℕ) : ℕ :=
  Nat.card {q : Quotient (graphIsoSetoid m) // isConnectedClass q}
/-- Cumulative number of connected graph types of orders `1..k` (`n_g` column). -/
noncomputable def cumConnectedGraphTypes (k : ℕ) : ℕ :=
  ∑ m ∈ Finset.Icc 1 k, numConnectedGraphTypes m

private noncomputable def connectedGraphEquiv {m c : ℕ} (g : Fin c → SimpleGraph (Fin m))
    (hc : ∀ i, (g i).Connected) (hd : ∀ i j, i ≠ j → IsEmpty (g i ≃g g j))
    (hl : ∀ G : SimpleGraph (Fin m), G.Connected → ∃ i, Nonempty (G ≃g g i)) :
    Fin c ≃ {q : Quotient (graphIsoSetoid m) // isConnectedClass q} :=
  Equiv.ofBijective (fun i ↦ ⟨Quotient.mk (graphIsoSetoid m) (g i), hc i⟩)
    ⟨fun i j h ↦ by_contra fun hij ↦
       (hd i j hij).false (Quotient.exact (congrArg Subtype.val h)).some,
     fun ⟨q, hq⟩ ↦ by obtain ⟨G, rfl⟩ := Quotient.exists_rep q; obtain ⟨i, hGi⟩ := hl G hq
                      exact ⟨i, Subtype.ext (Quotient.sound ⟨hGi.some.symm⟩)⟩⟩
private lemma numConnected_eq {m c : ℕ} (g : Fin c → SimpleGraph (Fin m))
    (hc : ∀ i, (g i).Connected) (hd : ∀ i j, i ≠ j → IsEmpty (g i ≃g g j))
    (hl : ∀ G : SimpleGraph (Fin m), G.Connected → ∃ i, Nonempty (G ≃g g i)) :
    numConnectedGraphTypes m = c := by
  simpa [numConnectedGraphTypes] using (Nat.card_congr (connectedGraphEquiv g hc hd hl)).symm
/-- Exact per-order counts of connected graph isomorphism types for `m = 1..5`: `(1, 1, 2, 6, 21)`.
-/
theorem numConnectedGraphTypes_values :
    numConnectedGraphTypes 1 = 1 ∧ numConnectedGraphTypes 2 = 1 ∧ numConnectedGraphTypes 3 = 2 ∧
      numConnectedGraphTypes 4 = 6 ∧ numConnectedGraphTypes 5 = 21 := by
  rcases connGraph_connected with ⟨hc1, hc2, hc3, hc4, hc5⟩
  rcases connGraph_pairwise_nonIso with ⟨hd1, hd2, hd3, hd4, hd5⟩
  rcases connGraph_le4_complete with ⟨hl1, hl2, hl3, hl4⟩
  exact ⟨numConnected_eq connGraph1 hc1 hd1 hl1, numConnected_eq connGraph2 hc2 hd2 hl2,
    numConnected_eq connGraph3 hc3 hd3 hl3, numConnected_eq connGraph4 hc4 hd4 hl4,
    numConnected_eq connGraph5 hc5 hd5 connGraph5_complete⟩
/-- Cumulative connected graph counts `n_g` for `k = 1..5`: `(1, 2, 4, 10, 31)`. -/
theorem cumConnectedGraphTypes_values :
    cumConnectedGraphTypes 1 = 1 ∧ cumConnectedGraphTypes 2 = 2 ∧ cumConnectedGraphTypes 3 = 4 ∧
      cumConnectedGraphTypes 4 = 10 ∧ cumConnectedGraphTypes 5 = 31 :=
  cum_1_five numConnectedGraphTypes numConnectedGraphTypes_values

end ConnectedGraphTypes
section MotifEquivalenceClasses
/-- Motif isomorphism equivalence relation on labelings `Fin m → Fin n` over fixed graph `a`. -/
def motifIsoSetoid {m : ℕ} (a : SimpleGraph (Fin m)) (n : ℕ) : Setoid (Fin m → Fin n) where
  r x y := Nonempty (⟨a, x⟩ ≃ₘ ⟨a, y⟩)
  iseqv := ⟨fun _ ↦ ⟨Motif.Iso.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩
/-- Equivalence between `Motif.Iso` of labelings on `a` and belonging to the same
`(a ≃g a)`-orbit. -/
theorem nonempty_motifIso_iff_exists_aut {m n : ℕ} (a : SimpleGraph (Fin m))
    (x y : Fin m → Fin n) :
    Nonempty (⟨a, x⟩ ≃ₘ ⟨a, y⟩) ↔ ∃ π : a ≃g a, ∀ p : Fin m, y (π p) = x p :=
  ⟨fun ⟨e⟩ ↦ ⟨e.graphIso, e.map_x⟩, fun ⟨π, hπ⟩ ↦ ⟨⟨π, hπ⟩⟩⟩

private def motifQuotEquiv {m n : ℕ} {a b : SimpleGraph (Fin m)} (e : a ≃g b) :
    Quotient (motifIsoSetoid a n) ≃ Quotient (motifIsoSetoid b n) where
  toFun := Quotient.map (· ∘ e.symm) fun _ _ ⟨h⟩ ↦
    ⟨⟨(e.symm.trans h.graphIso).trans e, fun p ↦ by simpa using h.map_x (e.symm p)⟩⟩
  invFun := Quotient.map (· ∘ e) fun _ _ ⟨h⟩ ↦
    ⟨⟨(e.trans h.graphIso).trans e.symm, fun p ↦ by simpa using h.map_x (e p)⟩⟩
  left_inv := Quotient.ind fun _ ↦ congrArg (Quotient.mk _) (by ext p; simp)
  right_inv := Quotient.ind fun _ ↦ congrArg (Quotient.mk _) (by ext p; simp)
/-- Number of `Motif.Iso` equivalence classes (`(a ≃g a)`-orbits) of `n`-state labelings on `a`. -/
noncomputable def motifClassCount {m : ℕ} (a : SimpleGraph (Fin m)) (n : ℕ) : ℕ :=
  Nat.card (Quotient (motifIsoSetoid a n))
/-- Isomorphic graphs have identical numbers of motif equivalence classes. -/
theorem motifClassCount_congr {m n : ℕ} {a b : SimpleGraph (Fin m)} (e : a ≃g b) :
    motifClassCount a n = motifClassCount b n := Nat.card_congr (motifQuotEquiv e)

private def vecOfCode (m : ℕ) (c : Fin (2 ^ m)) (i : Fin m) : Fin 2 :=
  ⟨(c.1 >>> i.1) &&& 1, by have : (c.1 >>> i.1) &&& 1 ≤ 1 := Nat.and_le_right; omega⟩
private def codeOfVec : (m : ℕ) → (Fin m → Fin 2) → Fin (2 ^ m)
  | 0, _ => 0
  | m + 1, x => ⟨(x 0).1 + 2 * (codeOfVec m (fun i ↦ x i.succ)).1, by
      have := (codeOfVec m (fun i ↦ x i.succ)).isLt; have := (x 0).isLt; rw [pow_succ']; omega⟩
private lemma vecOfCode_codeOfVec : ∀ (m : ℕ) (x : Fin m → Fin 2), vecOfCode m (codeOfVec m x) = x
  | 0, _ => funext fun i ↦ i.elim0
  | m + 1, x => by
    ext i; induction i using Fin.cases with
    | zero => simp [vecOfCode, codeOfVec, Nat.and_one_is_mod, Nat.mod_eq_of_lt (x 0).isLt]
    | succ j =>
      have ih := congrArg (fun f : Fin m → Fin 2 ↦ (f j).1) (vecOfCode_codeOfVec m (x ·.succ))
      simp only [vecOfCode, codeOfVec, Fin.val_succ, Nat.shiftRight_eq_div_pow] at ih ⊢
      rw [show 2 ^ (j.1 + 1) = 2 * 2 ^ j.1 by rw [Nat.pow_succ'], ← Nat.div_div_eq_div_mul]
      have := (x 0).isLt
      rwa [show ((x 0).1 + 2 * (codeOfVec m (x ·.succ)).1) / 2 =
        (codeOfVec m (x ·.succ)).1 by omega]
private lemma codeOfVec_vecOfCode : ∀ (m : ℕ) (c : Fin (2 ^ m)), codeOfVec m (vecOfCode m c) = c
  | 0, c => Fin.ext (by have := c.isLt; omega)
  | m + 1, c => Fin.ext <| by
    have hc : c.1 < 2 * 2 ^ m := by simpa [Nat.pow_succ'] using c.isLt
    have hlt : c.1 / 2 < 2 ^ m := by omega
    have hlo : (vecOfCode (m + 1) c 0).1 = c.1 % 2 := by simp [vecOfCode, Nat.and_one_is_mod]
    have htail : (fun i : Fin m ↦ vecOfCode (m + 1) c i.succ) = vecOfCode m ⟨c.1 / 2, hlt⟩ := by
      ext i; simp [vecOfCode, Nat.shiftRight_eq_div_pow, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
    have ih := congrArg Fin.val (codeOfVec_vecOfCode m ⟨c.1 / 2, hlt⟩)
    simp only [codeOfVec, htail, ih, hlo]; omega
private def vecOfCodeEquiv (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → Fin 2) :=
  ⟨vecOfCode m, codeOfVec m, codeOfVec_vecOfCode m, vecOfCode_codeOfVec m⟩
private noncomputable def vKey {m : ℕ} (M : Motif m 2) (v : Fin m) : ℕ :=
  let _ := Classical.decRel M.a.Adj; (M.x v).1 + 2 * (M.a.degree v * (m + 1) + M.cDegree v 1)
private lemma vKey_eq {m : ℕ} (M : Motif m 2) [DecidableRel M.a.Adj] (v : Fin m) :
    vKey M v = (M.x v).1 + 2 * (M.a.degree v * (m + 1) + M.cDegree v 1) := by
  have h (f₁ f₂ : Fintype (M.a.neighborSet v)) :
      @SimpleGraph.degree _ M.a v f₁ = @SimpleGraph.degree _ M.a v f₂ :=
    Subsingleton.elim f₁ f₂ ▸ rfl
  simp only [vKey]; rw [h]
private noncomputable def motifKey {m : ℕ} (M : Motif m 2) : ℕ := ∑ v : Fin m, (m + 1) ^ vKey M v
private lemma motifKey_congr {m : ℕ} {M N : Motif m 2} (e : M ≃ₘ N) : motifKey M = motifKey N := by
  classical
  simp only [motifKey]; rw [← Equiv.sum_comp e.graphIso.toEquiv (fun w ↦ (m + 1) ^ vKey N w)]
  refine Finset.sum_congr rfl fun v _ ↦ congrArg ((m + 1) ^ ·) ?_
  have hcdeg : N.cDegree (e.graphIso v) 1 = M.cDegree v 1 := by
    rw [Motif.cDegree_def, Motif.cDegree_def, ← Equiv.sum_comp e.graphIso.toEquiv]
    exact Finset.sum_congr rfl fun w _ ↦ by simp [e.graphIso.map_rel_iff, e.map_x]
  dsimp only [RelIso.coe_fn_toEquiv]
  rw [vKey_eq, vKey_eq, e.map_x v, e.graphIso.degree_eq v, hcdeg]
private def boolCDeg1 {m : ℕ} (a : Fin m → Fin m → Bool) (x : Fin m → Fin 2) (v : Fin m) : ℕ :=
  ((List.finRange m).filter fun w ↦ a v w && (x w == 1)).length
private def boolMotifKey {m : ℕ} (a : Fin m → Fin m → Bool) (x : Fin m → Fin 2) : ℕ :=
  ((List.finRange m).map fun v ↦
    (m + 1) ^ ((x v).1 + 2 * (boolDeg a v * (m + 1) + boolCDeg1 a x v))).sum
private lemma boolMotifKey_eq {m : ℕ} (a : SimpleGraph (Fin m)) [DecidableRel a.Adj]
    (x : Fin m → Fin 2) : boolMotifKey (fun u v ↦ decide (a.Adj u v)) x = motifKey ⟨a, x⟩ := by
  rw [boolMotifKey, list_sum_map_finRange, motifKey]
  refine Finset.sum_congr rfl fun v _ ↦ congrArg ((m + 1) ^ ·) ?_
  simp [vKey_eq, boolDeg_eq_degree, boolCDeg1, list_filter_finRange_length, Motif.cDegree_def]
private def isMotifIsoFn {m : ℕ} (a : Fin m → Fin m → Bool) (x y : Fin m → Fin 2)
    (f : Fin m → Fin m) : Bool :=
  isGraphIsoFn a a f && (List.finRange m).all fun p ↦ y (f p) == x p
private lemma nonempty_motifIso_of_isMotifIsoFn {m : ℕ} (a : SimpleGraph (Fin m))
    [DecidableRel a.Adj] (x y : Fin m → Fin 2) (f : Fin m → Fin m)
    (h : isMotifIsoFn (fun u v ↦ decide (a.Adj u v)) x y f = true) :
    Nonempty (⟨a, x⟩ ≃ₘ ⟨a, y⟩) := by
  simp only [isMotifIsoFn, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq] at h
  exact ⟨⟨isoOfIsGraphIsoFn a a f h.1, fun p ↦ by simpa [isoOfIsGraphIsoFn] using h.2 p⟩⟩
private structure OrbitSpec where
  code : ℕ
  c : ℕ
  reps : List ℕ
  perms : List ℕ
  toRepHex : ℕ
  toPermIdxHex : ℕ
private def getField5 (hex i : ℕ) : ℕ := (hex >>> (5 * i)) &&& 31
private def orbitRepVec (m : ℕ) (spec : OrbitSpec) (i : Fin spec.c) : Fin m → Fin 2 :=
  vecOfCode m ⟨(spec.reps.getD i.1 0) % (2 ^ m), Nat.mod_lt _ (by positivity)⟩
private def orbitClsIdx (spec : OrbitSpec) (hc_pos : 0 < spec.c) (xc : ℕ) : Fin spec.c :=
  ⟨(getField5 spec.toRepHex xc) % spec.c, Nat.mod_lt _ hc_pos⟩
private def checkOrbitSpec (m : ℕ) [NeZero m] (spec : OrbitSpec) : Bool :=
  if hc : 0 < spec.c then
    ((List.finRange (2 ^ m)).all fun xc ↦ isMotifIsoFn (maskAdj (m := m) spec.code)
      (vecOfCode m xc) (orbitRepVec m spec (orbitClsIdx spec hc xc.1))
      (unpackPerm m (spec.perms.getD (getField5 spec.toPermIdxHex xc.1) 0))) &&
    ((List.finRange spec.c).map fun i ↦
      boolMotifKey (maskAdj (m := m) spec.code) (orbitRepVec m spec i)).Nodup
  else false
private noncomputable def orbitEquiv_of_cert (m : ℕ) [NeZero m] (spec : OrbitSpec)
    (hchk : checkOrbitSpec m spec = true) :
    Fin spec.c ≃ Quotient (motifIsoSetoid (maskGraph m spec.code) 2) :=
  let hc : 0 < spec.c := by by_contra h0; simp [checkOrbitSpec, h0] at hchk
  Equiv.ofBijective (fun i ↦ Quotient.mk (motifIsoSetoid (maskGraph m spec.code) 2)
      (orbitRepVec m spec i)) <| by
    have hp := hchk; simp only [checkOrbitSpec, hc, ↓reduceDIte, Bool.and_eq_true,
      List.all_eq_true, List.mem_finRange, true_implies] at hp
    refine ⟨fun i j heq ↦ (List.nodup_map_iff_inj_on (List.nodup_finRange spec.c)).mp
      (of_decide_eq_true hp.2) i (List.mem_finRange i) j (List.mem_finRange j) ?_, fun q ↦ ?_⟩
    · have hk := motifKey_congr (Quotient.exact heq).some
      simp only [← boolMotifKey_eq] at hk; exact hk
    · obtain ⟨x, rfl⟩ := Quotient.exists_rep q; let xc := codeOfVec m x
      have h1 := hp.1 xc; rw [← decide_maskGraph_adj m spec.code] at h1
      have hiso := nonempty_motifIso_of_isMotifIsoFn _ _ _ _ h1; rw [vecOfCode_codeOfVec] at hiso
      exact ⟨orbitClsIdx spec hc xc.1, Quotient.sound ⟨hiso.some.symm⟩⟩
private lemma orbitEquiv_of_cert_vecOfCode (m : ℕ) [NeZero m] (spec : OrbitSpec)
    (hchk : checkOrbitSpec m spec = true) (hc_pos : 0 < spec.c) (xc : Fin (2 ^ m)) :
    Quotient.mk (motifIsoSetoid (maskGraph m spec.code) 2) (vecOfCode m xc) =
      orbitEquiv_of_cert m spec hchk (orbitClsIdx spec hc_pos xc.1) := by
  have h1 := hchk; simp only [checkOrbitSpec, hc_pos, ↓reduceDIte, Bool.and_eq_true,
    List.all_eq_true, List.mem_finRange, true_implies] at h1
  have hperm := h1.1 xc; rw [← decide_maskGraph_adj m spec.code] at hperm
  exact Quotient.sound (nonempty_motifIso_of_isMotifIsoFn _ _ _ _ hperm)

private def orbitSpecs1 : List OrbitSpec := [⟨0, 2, [0, 1], [0], 0x20, 0x0⟩]
private def orbitSpecs2 : List OrbitSpec := [⟨1, 3, [0, 2, 3], [8, 1], 0x10420, 0x20⟩]
private def orbitSpecs3 : List OrbitSpec := [
  ⟨5, 6, [0, 4, 5, 2, 6, 7], [136, 10], 0x2904120c20, 0x8020⟩,
  ⟨7, 4, [0, 4, 6, 7], [136, 66, 80, 17, 129], 0x1884110420, 0x8018820⟩]
private def orbitSpecs4 : List OrbitSpec := [
  ⟨37, 10, [0,8,4,12,9,10,13,6,14,15], [1672, 83], 0x4a0c33148141ca218820, 0x80000802008420⟩,
  ⟨45, 6, [0,8,10,12,14,15], [1672,1091,664,538,1217,209,1546],
    0x290832086120c4118420, 0x80300c02888418820⟩,
  ⟨11, 8, [0,8,12,14,1,9,13,15], [1672,1112,1224,720,1616],
    0x38cc2308a1308a128480, 0x2100018c4208400⟩,
  ⟨39, 12, [0,2,3,8,10,11,4,6,7,12,14,15], [1672,1665],
    0x5a9492908341ce610420, 0x20000200002000020⟩,
  ⟨47, 9, [0,8,10,4,12,14,5,13,15], [1672,1546,664,538], 0x414e428881390c320460, 0x80201080018820⟩,
  ⟨63, 5, [0,8,12,14,15], [1672,1091,1112,538,1224,706,720,209,1602,1616,1553,1665],
    0x20c62188411884110420, 0x16052500398a418820⟩]
private def orbitSpecs5 : List OrbitSpec := [
  ⟨549, 20, [0,4,16,20,8,24,12,28,17,21,18,22,25,29,10,26,14,30,27,31], [18056, 668],
    0x9c5a793d856ad23629028c1667b9443986129040, 0x80000800008020080200842008420⟩,
  ⟨613, 8, [0,16,24,20,26,28,30,31], [18056,13380,5344,8739,9985,4378,2257,14346,16467],
    0x398c5310a23108328c413148220c612886110420, 0x80380e0289004210030884188e6288a418820⟩,
  ⟨523, 24, [0,4,16,8,24,6,20,12,28,1,5,7,22,14,30,17,21,23,9,13,25,15,29,31], [18056, 18000],
    0xbbac8b22848b206819e2ab66799e435954150520, 0x8400000000840000000084000000008400⟩,
  ⟨557, 24, [0,4,5,2,6,7,16,20,21,18,22,23,8,24,10,26,12,13,14,15,28,29,30,31], [18056, 17930],
    0xbdab4b3e8d5a907524e69ca3093a0c2904120c20, 0x8020000000802000000080200000008020⟩,
  ⟨117, 24, [0,8,12,2,10,14,16,24,18,28,26,30,1,17,9,13,25,3,11,15,19,29,27,31], [18056, 17608],
    0xbaea9b2a07b2a07a21a6995e2911c1911c188d80, 0x84210000000000000000842100000⟩,
  ⟨87, 20, [0,4,16,20,2,6,10,14,24,28,18,22,26,30,3,7,19,23,27,31], [18056, 14465],
    0x9b5a9931888ace3828c289d6381942794a171080, 0x2000020000200002008021080210002000020⟩,
  ⟨222, 12, [0,16,24,28,2,3,18,26,30,19,27,31],
    [18056,18049,13576,13569,14472,14465,10440,10433,17608,17601],
    0x5a10351ce251ce2498c151ce2498c1498c129080, 0x20000204212800020318e6210a41086200020⟩,
  ⟨237, 20, [0,16,8,2,18,12,24,10,28,26,6,3,19,22,14,30,11,27,15,31], [18056, 17601],
    0x9bde88a5a68b52661081939c581d42828e258c60, 0x2000020080210002000020000200802100020⟩,
  ⟨119, 24, [0,8,4,12,6,14,16,24,20,28,22,30,1,17,9,25,5,13,7,15,21,29,23,31], [18056, 18000],
    0xbaea9aa5e7b2a88a21a69962388dc19120280980, 0x8400000000840000000084000000008400⟩,
  ⟨254, 18, [0,8,12,16,24,28,2,3,10,14,18,26,30,11,19,15,27,31], [18056,18049,17608,17601],
    0x8b18582d6482d64729437a5226a1016a101398c0, 0x2000020108620002000020000201086200020⟩,
  ⟨75, 10, [0,16,24,28,30,1,17,25,29,31],
    [18056,13408,13576,8984,14472,10328,10440,6352,17496,17608,17104,18000],
    0x4910340ce240ce2388c140ce2388c1388c1304a0, 0x5ac00529294200039cc62948418c4208400⟩,
  ⟨79, 18, [0,4,6,16,20,22,24,28,30,1,5,7,17,21,23,25,29,31], [18056,18000,14472,14416],
    0x8a20781de6715a469183715a4691835894150520, 0x840000000084001084218c420000008400⟩,
  ⟨235, 12, [0,16,12,24,28,1,17,13,30,25,29,31], [18056,5792,13072,8984,14416,10328,17608],
    0x5a1445112351123388c1510e248cc148cc1304a0, 0x21000108c621000084002948418c4208400⟩,
  ⟨95, 24, [0,8,12,2,10,14,16,24,28,18,26,30,1,9,13,3,11,15,17,25,29,19,27,31], [18056, 17608],
    0xbae88b2a67b2a67aa646895c2811a1811a178d80, 0x84210000000000000000842100000⟩,
  ⟨239, 20, [0,16,4,12,24,20,28,1,6,17,22,5,13,25,30,21,29,7,23,31], [18056, 14416],
    0x9ba06819a4929e560d2192983795218a162588e0, 0x8400000000840008400084210000008400⟩,
  ⟨127, 16, [0,8,12,14,16,24,28,30,1,9,13,15,17,25,29,31], [18056,17496,17608,17104,18000],
    0x79dc6719a5719a56958458d42509215092148500, 0x2100018c4208400000002100018c4208400⟩,
  ⟨507, 12, [0,16,24,1,20,17,28,25,21,30,29,31], [18056,8928,8984,14472,14416,5400,18000],
    0x5a546518e251904410a151904410a1388a128460, 0x31800108003180029463210631084208400⟩,
  ⟨223, 12, [0,16,24,28,2,18,26,30,3,19,27,31],
    [18056,18049,13576,13569,14472,14465,10440,10433,17608,17601],
    0x59ce3518c2518c2494a1518c2494a1494a141080, 0x20000204212800020318e6210a41086200020⟩,
  ⟨255, 18, [0,8,12,16,24,28,2,10,14,18,26,30,3,11,15,19,27,31], [18056,18049,17608,17601],
    0x8ad6582944829447a5237210269ce169ce1618c0, 0x2000020108620002000020000201086200020⟩,
  ⟨511, 12, [0,16,24,4,20,28,6,22,30,7,23,31],
    [18056,17986,18000,17937,18049,14472,14402,14416,14353,14465],
    0x5a105414a251ce43908151ce439081498c330c60, 0x801882000080188202952541cc50008018820⟩,
  ⟨1023, 6, [0,16,24,28,30,31], [18056,13380,13408,8739,13576,8963,8984,4378,14472,10307,10328,
    6170,10440,6338,6352,2257,17475,17496,16922,17608,17090,17104,16593,17986,18000,17937,18049],
    0x2908320c6220c621884120c62188411884110420, 0x340ce2e0b5693946007b9ac5a928398a418820⟩]
private def emptyOrbitSpec : OrbitSpec := ⟨0, 1, [], [], 0, 0⟩
private lemma orbitSpecs_le4_ok :
    (∀ i : Fin 1, checkOrbitSpec 1 (orbitSpecs1.getD i.1 emptyOrbitSpec) = true) ∧
    (∀ i : Fin 1, checkOrbitSpec 2 (orbitSpecs2.getD i.1 emptyOrbitSpec) = true) ∧
    (∀ i : Fin 2, checkOrbitSpec 3 (orbitSpecs3.getD i.1 emptyOrbitSpec) = true) ∧
    (∀ i : Fin 6, checkOrbitSpec 4 (orbitSpecs4.getD i.1 emptyOrbitSpec) = true) :=
  ⟨by decide, by decide, by decide, by decide⟩
private lemma orbitSpecs5_ok (i : Fin 21) :
    checkOrbitSpec 5 (orbitSpecs5.getD i.1 emptyOrbitSpec) = true :=
  have h : ∀ k : Fin 3, ∀ j : Fin 7,
      checkOrbitSpec 5 (orbitSpecs5.getD (7 * k.1 + j.1) emptyOrbitSpec) = true :=
    fun k ↦ by fin_cases k <;> decide
  (show 7 * (i.1 / 7) + i.1 % 7 = i.1 by omega) ▸ h ⟨i.1 / 7, by omega⟩ ⟨i.1 % 7, by omega⟩
private lemma connGraph_code_eqs :
    (∀ i : Fin 1, conn1Code i = (orbitSpecs1.getD i.1 emptyOrbitSpec).code) ∧
    (∀ i : Fin 1, conn2Code i = (orbitSpecs2.getD i.1 emptyOrbitSpec).code) ∧
    (∀ i : Fin 2, conn3Code i = (orbitSpecs3.getD i.1 emptyOrbitSpec).code) ∧
    (∀ i : Fin 6, conn4Code i = (orbitSpecs4.getD i.1 emptyOrbitSpec).code) ∧
    (∀ i : Fin 21, conn5Code i = (orbitSpecs5.getD i.1 emptyOrbitSpec).code) :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩
private lemma connGraph_orbitCount {m cm : ℕ} [NeZero m] (codes : Fin cm → ℕ)
    (specs : List OrbitSpec) (hc : ∀ i : Fin cm, codes i = (specs.getD i.1 emptyOrbitSpec).code)
    (ho : ∀ i : Fin cm, checkOrbitSpec m (specs.getD i.1 emptyOrbitSpec) = true) (i : Fin cm) :
    motifClassCount (maskGraph m (codes i)) 2 = (specs.getD i.1 emptyOrbitSpec).c := by
  rw [hc i]; exact (Nat.card_congr (orbitEquiv_of_cert m _ (ho i)).symm).trans (Nat.card_fin _)
/-- Per-order total number of motif equivalence classes for `n = 2` across all connected
`m`-vertex graphs. -/
noncomputable def orderMotifEqCount (m : ℕ) : ℕ :=
  let _ := Fintype.ofFinite {q : Quotient (graphIsoSetoid m) // isConnectedClass q}
  ∑ q : {q : Quotient (graphIsoSetoid m) // isConnectedClass q},
    Quotient.lift (s := graphIsoSetoid m) (fun a ↦ motifClassCount a 2)
      (fun _ _ ⟨e⟩ ↦ motifClassCount_congr e) q.1
/-- Cumulative number of motif equivalence classes `n_eq` up to order `k` (`n = 2`). -/
noncomputable def cumMotifEqCount (k : ℕ) : ℕ := ∑ m ∈ Finset.Icc 1 k, orderMotifEqCount m

private lemma sum_connectedClass_eq {m c : ℕ} (f : SimpleGraph (Fin m) → ℕ)
    (hf : ∀ {a b : SimpleGraph (Fin m)}, (a ≃g b) → f a = f b)
    (g : Fin c → SimpleGraph (Fin m)) (hc : ∀ i, (g i).Connected)
    (hd : ∀ i j, i ≠ j → IsEmpty (g i ≃g g j))
    (hl : ∀ G : SimpleGraph (Fin m), G.Connected → ∃ i, Nonempty (G ≃g g i)) :
    (let _ := Fintype.ofFinite {q : Quotient (graphIsoSetoid m) // isConnectedClass q}
     ∑ q : {q : Quotient (graphIsoSetoid m) // isConnectedClass q},
       Quotient.lift (s := graphIsoSetoid m) f (fun _ _ ⟨e⟩ ↦ hf e) q.1) =
      ∑ i : Fin c, f (g i) := by
  classical
  let _ := Fintype.ofFinite {q : Quotient (graphIsoSetoid m) // isConnectedClass q}
  rw [← Equiv.sum_comp (connectedGraphEquiv g hc hd hl)]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
private lemma orderMotifEq_of_specs {m cm : ℕ} [NeZero m] (codes : Fin cm → ℕ)
    (specs : List OrbitSpec) (hc : ∀ i, (maskGraph m (codes i)).Connected)
    (hd : ∀ i j, i ≠ j → IsEmpty (maskGraph m (codes i) ≃g maskGraph m (codes j)))
    (hl : ∀ G : SimpleGraph (Fin m), G.Connected → ∃ i, Nonempty (G ≃g maskGraph m (codes i)))
    (hcode : ∀ i : Fin cm, codes i = (specs.getD i.1 emptyOrbitSpec).code)
    (hok : ∀ i : Fin cm, checkOrbitSpec m (specs.getD i.1 emptyOrbitSpec) = true) :
    orderMotifEqCount m = ∑ i : Fin cm, (specs.getD i.1 emptyOrbitSpec).c := by
  rw [orderMotifEqCount, sum_connectedClass_eq (fun a ↦ motifClassCount a 2)
    (fun e ↦ motifClassCount_congr e) (fun i ↦ maskGraph m (codes i)) hc hd hl]
  exact Finset.sum_congr rfl fun i _ ↦ connGraph_orbitCount codes specs hcode hok i
/-- Exact per-order motif counts for `m = 1..5`, `n = 2`: `(2, 3, 10, 50, 354)`. -/
theorem orderMotifEqCount_values :
    orderMotifEqCount 1 = 2 ∧ orderMotifEqCount 2 = 3 ∧ orderMotifEqCount 3 = 10 ∧
      orderMotifEqCount 4 = 50 ∧ orderMotifEqCount 5 = 354 :=
  have ⟨hc1, hc2, hc3, hc4, hc5⟩ := connGraph_connected
  have ⟨hd1, hd2, hd3, hd4, hd5⟩ := connGraph_pairwise_nonIso
  have ⟨hl1, hl2, hl3, hl4⟩ := connGraph_le4_complete
  have ⟨ho1, ho2, ho3, ho4⟩ := orbitSpecs_le4_ok
  have ⟨ce1, ce2, ce3, ce4, ce5⟩ := connGraph_code_eqs
  let go {m cm} := @orderMotifEq_of_specs m cm
  ⟨(go conn1Code orbitSpecs1 hc1 hd1 hl1 ce1 ho1).trans (by decide),
   (go conn2Code orbitSpecs2 hc2 hd2 hl2 ce2 ho2).trans (by decide),
   (go conn3Code orbitSpecs3 hc3 hd3 hl3 ce3 ho3).trans (by decide),
   (go conn4Code orbitSpecs4 hc4 hd4 hl4 ce4 ho4).trans (by decide),
   (go conn5Code orbitSpecs5 hc5 hd5 connGraph5_complete ce5 orbitSpecs5_ok).trans (by decide)⟩
/-- Exact cumulative motif equation counts `n_eq` for `k = 1..5`, `n = 2`: `(2, 5, 15, 65, 419)`. -/
theorem cumMotifEqCount_values :
    cumMotifEqCount 1 = 2 ∧ cumMotifEqCount 2 = 5 ∧ cumMotifEqCount 3 = 15 ∧
      cumMotifEqCount 4 = 65 ∧ cumMotifEqCount 5 = 419 :=
  cum_1_five orderMotifEqCount orderMotifEqCount_values

end MotifEquivalenceClasses
section SquareLatticeSubgraphs
/-- Periodic `L × L` square-lattice graph `C_L □ C_L`. -/
abbrev squareLattice (L : ℕ) : SimpleGraph (Fin L × Fin L) :=
  SimpleGraph.cycleGraph L □ SimpleGraph.cycleGraph L

private lemma cycleGraph_adj_mod2 (n : ℕ) (he : Even (n + 2)) {a b : Fin (n + 2)}
    (h : (SimpleGraph.cycleGraph (n + 2)).Adj a b) : a.1 % 2 ≠ b.1 % 2 := by
  rcases he with ⟨k, hk⟩
  have h1 (x : Fin (n + 2)) : (1 + x).1 % 2 ≠ x.1 % 2 := by
    rw [Fin.val_add, Fin.val_one, Nat.mod_mod_of_dvd _ ⟨k, by omega⟩]; omega
  rw [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add, sub_eq_iff_eq_add] at h
  rcases h with rfl | rfl <;> [exact h1 b; exact (h1 a).symm]
/-- Every even-size periodic square lattice `C_L □ C_L` is 2-colorable (bipartite). -/
theorem squareLattice_twoColorable (L : ℕ) (hEven : Even L) : (squareLattice L).Colorable 2 := by
  match L with
  | 0 => exact SimpleGraph.Colorable.of_isEmpty 2
  | 1 => exact absurd hEven (by decide)
  | n + 2 =>
    refine ⟨SimpleGraph.Coloring.mk
      (fun p ↦ ⟨(p.1.1 + p.2.1) % 2, Nat.mod_lt _ (by decide)⟩) fun {p q} hpq heq ↦ ?_⟩
    simp only [squareLattice, SimpleGraph.boxProd_adj] at hpq
    have hmod : (p.1.1 + p.2.1) % 2 = (q.1.1 + q.2.1) % 2 := congrArg Fin.val heq
    rcases hpq with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · have := cycleGraph_adj_mod2 n hEven h1; rw [h2] at hmod; omega
    · have := cycleGraph_adj_mod2 n hEven h2; rw [h1] at hmod; omega
/-- In any periodic square lattice `C_L □ C_L`, any two distinct vertices have at most `2` common
neighbors. -/
theorem squareLattice_commonNeighbors_le_two (L : ℕ) {u v : Fin L × Fin L} (huv : u ≠ v) :
    ((squareLattice L).neighborFinset u ∩ (squareLattice L).neighborFinset v).card ≤ 2 := by
  match L with
  | 0 => exact u.1.elim0
  | 1 => exact absurd (Subsingleton.elim u v) huv
  | n + 2 =>
    let G := SimpleGraph.cycleGraph (n + 2)
    have hcyc (x y : Fin (n + 2)) (h : G.Adj x y) : y = x - 1 ∨ y = x + 1 := by
      have : y ∈ G.neighborSet x := h; rwa [SimpleGraph.cycleGraph_neighborSet] at this
    suffices ∃ a b : Fin (n + 2) × Fin (n + 2), (squareLattice (n + 2)).neighborFinset u ∩
        (squareLattice (n + 2)).neighborFinset v ⊆ {a, b} by
      rcases this with ⟨a, b, hs⟩; exact (Finset.card_le_card hs).trans Finset.card_le_two
    have hmem {w : Fin (n + 2) × Fin (n + 2)} (hw : w ∈ (squareLattice (n + 2)).neighborFinset u ∩
        (squareLattice (n + 2)).neighborFinset v) :
        ((G.Adj u.1 w.1 ∧ u.2 = w.2) ∨ (G.Adj u.2 w.2 ∧ u.1 = w.1)) ∧
        ((G.Adj v.1 w.1 ∧ v.2 = w.2) ∨ (G.Adj v.2 w.2 ∧ v.1 = w.1)) := by
      simpa [squareLattice, SimpleGraph.boxProd_adj] using hw
    by_cases h1 : u.1 = v.1
    · refine ⟨(u.1, u.2 - 1), (u.1, u.2 + 1), fun w hw ↦ ?_⟩
      rcases hmem hw with ⟨⟨h1u, e1⟩ | ⟨h2u, e1⟩, ⟨_, e2⟩ | ⟨_, e2⟩⟩
      · exact absurd (e1.trans e2.symm) fun h ↦ huv (Prod.ext h1 h)
      · exact absurd (h1.trans e2) h1u.ne
      all_goals (rcases hcyc _ _ h2u with h | h <;> simp [Prod.ext_iff, e1, h])
    · by_cases h2 : u.2 = v.2
      · refine ⟨(u.1 - 1, u.2), (u.1 + 1, u.2), fun w hw ↦ ?_⟩
        rcases hmem hw with ⟨⟨h1u, e1⟩ | ⟨h2u, e1⟩, ⟨_, e2⟩ | ⟨_, e2⟩⟩
        · rcases hcyc _ _ h1u with h | h <;> simp [Prod.ext_iff, e1, h]
        · rcases hcyc _ _ h1u with h | h <;> simp [Prod.ext_iff, e1, h]
        · exact absurd (h2.trans e2) h2u.ne
        · exact absurd (e1.trans e2.symm) h1
      · refine ⟨(v.1, u.2), (u.1, v.2), fun w hw ↦ ?_⟩
        rcases hmem hw with ⟨⟨_, e1⟩ | ⟨_, e1⟩, ⟨_, e2⟩ | ⟨_, e2⟩⟩ <;> simp_all [Prod.ext_iff]
/-- Predicate that graph `a` on `Fin m` occurs as an induced subgraph of some even periodic
square lattice `C_L □ C_L` (`2 ≤ L`). -/
def isSquareLatticeSubgraph {m : ℕ} (a : SimpleGraph (Fin m)) : Prop :=
  ∃ L : ℕ, 2 ≤ L ∧ Even L ∧ ∃ ι : Fin m ↪ Fin L × Fin L, graphOccursAt (squareLattice L) a ι
/-- Square-lattice occurrence is invariant under graph isomorphism. -/
theorem isSquareLatticeSubgraph_congr {m : ℕ} {a b : SimpleGraph (Fin m)} (e : a ≃g b) :
    isSquareLatticeSubgraph a ↔ isSquareLatticeSubgraph b :=
  let fwd {x y : SimpleGraph (Fin m)} (e' : x ≃g y) :
      isSquareLatticeSubgraph x → isSquareLatticeSubgraph y := fun ⟨L, hL, he, ι, hι⟩ ↦
    ⟨L, hL, he, e'.symm.toEquiv.toEmbedding.trans ι, (graphOccursAt_iff _ _ _).mpr fun p q ↦
      ((graphOccursAt_iff _ _ _).mp hι (e'.symm p) (e'.symm q)).trans e'.symm.map_rel_iff⟩
  ⟨fwd e, fwd e.symm⟩
/-- Square-lattice occurrence lifted to `Quotient (graphIsoSetoid m)`. -/
def isSquareLatticeClass {m : ℕ} : Quotient (graphIsoSetoid m) → Prop :=
  Quotient.lift isSquareLatticeSubgraph fun _ _ ⟨e⟩ ↦ propext (isSquareLatticeSubgraph_congr e)

private def hasTwoColoringBool {m : ℕ} (a : Fin m → Fin m → Bool) : Bool :=
  (List.finRange (2 ^ m)).any fun col ↦ (List.finRange m).all fun u ↦ (List.finRange m).all fun v ↦
    !a u v || (vecOfCode m col u != vecOfCode m col v)
private lemma not_squareLattice_of_not_twoColorable {m : ℕ} (code : ℕ)
    (h : hasTwoColoringBool (maskAdj (m := m) code) = false) :
    ¬ isSquareLatticeSubgraph (maskGraph m code) := by
  rintro ⟨L, _, hEven, ι, hι⟩; obtain ⟨C⟩ := squareLattice_twoColorable L hEven
  have ht : hasTwoColoringBool (maskAdj (m := m) code) = true := by
    simp only [hasTwoColoringBool, List.any_eq_true, List.mem_finRange, true_and, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne]
    refine ⟨codeOfVec m (fun p ↦ C (ι p)), fun u _ v _ ↦ ?_⟩
    by_cases hadj : maskAdj (m := m) code u v = true
    · right; rw [vecOfCode_codeOfVec]
      exact C.valid (((graphOccursAt_iff _ _ ι).mp hι u v).mpr hadj)
    · exact Or.inl (Bool.eq_false_iff.mpr hadj)
  exact Bool.false_ne_true (h ▸ ht)
private lemma not_squareLattice_of_cn_gt_two {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    {u v : Fin m} (huv : u ≠ v) (hgt : 2 < (G.neighborFinset u ∩ G.neighborFinset v).card) :
    ¬ isSquareLatticeSubgraph G := by
  rintro ⟨L, _, _, ι, hι⟩
  have hle : (G.neighborFinset u ∩ G.neighborFinset v).card ≤
      ((squareLattice L).neighborFinset (ι u) ∩ (squareLattice L).neighborFinset (ι v)).card := by
    refine Finset.card_le_card_of_injOn ι (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ ι.injective h)
    rcases Finset.mem_inter.mp hw with ⟨hu, hv⟩; rw [SimpleGraph.mem_neighborFinset] at hu hv
    exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
      (((graphOccursAt_iff _ _ ι).mp hι u w).mpr hu), (SimpleGraph.mem_neighborFinset _ _ _).mpr
      (((graphOccursAt_iff _ _ ι).mp hι v w).mpr hv)⟩
  have := squareLattice_commonNeighbors_le_two L (ι.injective.ne huv); omega
private lemma cycleGraph_adj_of_lt_five (L : ℕ) (hL : 6 ≤ L) {a b : ℕ} (ha : a < 5) (hb : b < 5) :
    (SimpleGraph.cycleGraph L).Adj ⟨a, by omega⟩ ⟨b, by omega⟩ ↔ a + 1 = b ∨ b + 1 = a := by
  have hs {x y : ℕ} (hx : x < 5) (hy : y < 5) :
      ((⟨x, by omega⟩ - ⟨y, by omega⟩ : Fin L)).1 = 1 ↔ y + 1 = x := by
    by_cases hyx : y ≤ x
    · rw [Fin.sub_val_of_le (show (⟨y, by omega⟩ : Fin L) ≤ ⟨x, by omega⟩ from hyx)]; dsimp; omega
    · rw [Fin.coe_sub_iff_lt.mpr (Nat.lt_of_not_le hyx)]; dsimp; omega
  rw [SimpleGraph.cycleGraph_adj', hs ha hb, hs hb ha, or_comm]
private def gridAdj {m : ℕ} (coords : List (ℕ × ℕ)) (u v : Fin m) : Bool :=
  let a := coords.getD u.1 (0, 0); let b := coords.getD v.1 (0, 0)
  ((a.1 + 1 == b.1 || b.1 + 1 == a.1) && (a.2 == b.2)) ||
  ((a.2 + 1 == b.2 || b.2 + 1 == a.2) && (a.1 == b.1))
private def checkGridCoords (m code : ℕ) (coords : List (ℕ × ℕ)) : Bool :=
  ((List.finRange m).all fun i ↦
    (coords.getD i.1 (0, 0)).1 < 5 && (coords.getD i.1 (0, 0)).2 < 5) &&
  decide ((List.finRange m).map fun i ↦ coords.getD i.1 (0, 0)).Nodup &&
  (List.finRange m).all fun u ↦ (List.finRange m).all fun v ↦
    gridAdj coords u v == maskAdj (m := m) code u v
private lemma embed_squareLattice_of_grid (m code : ℕ) (coords : List (ℕ × ℕ))
    (h : checkGridCoords m code coords = true) :
    ∀ L : ℕ, 6 ≤ L → ∃ ι : Fin m ↪ Fin L × Fin L,
      graphOccursAt (squareLattice L) (maskGraph m code) ι := fun L hL ↦ by
  simp only [checkGridCoords, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  have hlt (i : Fin m) := h.1.1 i (List.mem_finRange i)
  let f1 (i : Fin m) : Fin L := ⟨(coords.getD i.1 (0, 0)).1, by have := (hlt i).1; omega⟩
  let f2 (i : Fin m) : Fin L := ⟨(coords.getD i.1 (0, 0)).2, by have := (hlt i).2; omega⟩
  let f (i : Fin m) : Fin L × Fin L := (f1 i, f2 i)
  refine ⟨⟨f, fun i j hij ↦ (List.nodup_map_iff_inj_on (List.nodup_finRange m)).mp h.1.2 i
    (List.mem_finRange i) j (List.mem_finRange j)
    (Prod.ext (congrArg (fun p ↦ p.1.1) hij) (congrArg (fun p ↦ p.2.1) hij))⟩,
    (graphOccursAt_iff _ _ _).mpr fun u v ↦ ?_⟩
  have hbox : (squareLattice L).Adj (f u) (f v) ↔
      ((SimpleGraph.cycleGraph L).Adj (f1 u) (f1 v) ∧ (f2 u).1 = (f2 v).1) ∨
      ((SimpleGraph.cycleGraph L).Adj (f2 u) (f2 v) ∧ (f1 u).1 = (f1 v).1) := by
    simp [squareLattice, SimpleGraph.boxProd_adj, Fin.ext_iff, f]
  change (squareLattice L).Adj (f u) (f v) ↔ (maskGraph m code).Adj u v
  rw [hbox, cycleGraph_adj_of_lt_five L hL (hlt u).1 (hlt v).1,
    cycleGraph_adj_of_lt_five L hL (hlt u).2 (hlt v).2, maskGraph_adj,
    ← h.2 u (List.mem_finRange u) v (List.mem_finRange v)]
  simp [gridAdj, f1, f2, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
/-- Explicit induced embeddings of the `10` retained square-lattice graph types (`K₁`, `K₂`,
`P₃`, `P₄`, `C₄`, `K_{1,3}`, `P₅`, chair, banner, `K_{1,4}`) into `squareLattice L` for all
`L ≥ 6`. -/
theorem retained_embed_forall_ge_six : ∀ L : ℕ, 6 ≤ L →
    (∃ ι, graphOccursAt (squareLattice L) (connGraph1 0) ι) ∧
    (∃ ι, graphOccursAt (squareLattice L) (connGraph2 0) ι) ∧
    (∃ ι, graphOccursAt (squareLattice L) (connGraph3 0) ι) ∧
    (∃ ι, graphOccursAt (squareLattice L) (connGraph4 0) ι) ∧
    (∃ ι, graphOccursAt (squareLattice L) (connGraph4 1) ι) ∧
    (∃ ι, graphOccursAt (squareLattice L) (connGraph4 2) ι) ∧
    (∃ ι, graphOccursAt (squareLattice L) (connGraph5 0) ι) ∧
    (∃ ι, graphOccursAt (squareLattice L) (connGraph5 2) ι) ∧
    (∃ ι, graphOccursAt (squareLattice L) (connGraph5 3) ι) ∧
    (∃ ι, graphOccursAt (squareLattice L) (connGraph5 10) ι) := fun L hL ↦
  let e {m} c xs (h : checkGridCoords m c xs = true) := embed_squareLattice_of_grid m c xs h L hL
  ⟨e 0 [(0, 0)] (by decide), e 1 [(0, 0), (1, 0)] (by decide),
   e 5 [(0, 0), (1, 0), (2, 0)] (by decide), e 37 [(0, 0), (1, 0), (2, 0), (3, 0)] (by decide),
   e 45 [(0, 0), (1, 0), (1, 1), (0, 1)] (by decide),
   e 11 [(1, 1), (0, 1), (2, 1), (1, 0)] (by decide),
   e 549 [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)] (by decide),
   e 523 [(1, 1), (0, 1), (1, 0), (2, 1), (3, 1)] (by decide),
   e 557 [(0, 0), (1, 0), (1, 1), (0, 1), (0, 2)] (by decide),
   e 75 [(1, 1), (0, 1), (2, 1), (1, 0), (1, 2)] (by decide)⟩

private lemma excluded5_not_sl (i : Fin 21) (hi : i ∉ ({0, 2, 3, 10} : Finset (Fin 21))) :
    ¬ isSquareLatticeSubgraph (connGraph5 i) := by
  by_cases h6 : i = 6
  · subst h6; exact not_squareLattice_of_cn_gt_two (maskGraph 5 222) (u := 0) (v := 1)
      (by decide) (by decide)
  have hfin (xs : List (Fin 21))
      (h : xs.all (fun k ↦ !hasTwoColoringBool (maskAdj (m := 5) (conn5Code k))) = true)
      (hm : i ∈ xs) : ¬ isSquareLatticeSubgraph (connGraph5 i) := by
    simp only [List.all_eq_true, Bool.not_eq_true'] at h
    exact not_squareLattice_of_not_twoColorable (m := 5) _ (h i hm)
  have hsplit : ∀ j : Fin 21, j ∉ ({0, 2, 3, 6, 10} : Finset (Fin 21)) →
      j ∈ ([1, 4, 5, 7, 8, 9, 11, 12] : List (Fin 21)) ∨
        j ∈ ([13, 14, 15, 16, 17, 18, 19, 20] : List (Fin 21)) := by decide
  rcases hsplit i (by simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢; tauto) with
    h | h <;> [exact hfin _ (by decide) h; exact hfin _ (by decide) h]
/-- Sum of an isomorphism-invariant function over square-lattice graph classes on `Fin m`. -/
noncomputable def slClassSum (m : ℕ) (f : SimpleGraph (Fin m) → ℕ)
    (hf : ∀ {a b : SimpleGraph (Fin m)}, (a ≃g b) → f a = f b) : ℕ :=
  let _ := Fintype.ofFinite {q : Quotient (graphIsoSetoid m) // isConnectedClass q}
  let _ := Classical.decPred fun q : {q : Quotient (graphIsoSetoid m) // isConnectedClass q} ↦
    isSquareLatticeClass q.1
  ∑ q ∈ Finset.univ.filter (fun q : {q : Quotient (graphIsoSetoid m) // isConnectedClass q} ↦
      isSquareLatticeClass q.1),
    Quotient.lift (s := graphIsoSetoid m) f (fun _ _ ⟨e⟩ ↦ hf e) q.1
/-- Per-order count of square-lattice motif equations (`n_4` increment, `n = 2`). -/
noncomputable def orderSquareLatticeEqCount (m : ℕ) : ℕ :=
  slClassSum m (fun a ↦ motifClassCount a 2) (fun e ↦ motifClassCount_congr e)
/-- Cumulative count of square-lattice motif equations `n_4` up to order `k` (`n = 2`). -/
noncomputable def cumSquareLatticeEqCount (k : ℕ) : ℕ :=
  ∑ m ∈ Finset.Icc 1 k, orderSquareLatticeEqCount m

private lemma ite_of_pos {P : Prop} [Decidable P] {α : Type*} {x y : α} (h : P) :
    (if P then x else y) = x := ite_eq_left_iff.mpr fun hn ↦ absurd h hn
private lemma ite_of_neg {P : Prop} [Decidable P] {α : Type*} {x y : α} (h : ¬ P) :
    (if P then x else y) = y := ite_eq_right_iff.mpr fun hp ↦ absurd hp h
private lemma sum_squareLatticeClass_eq {m c : ℕ} (f : SimpleGraph (Fin m) → ℕ)
    (hf : ∀ {a b : SimpleGraph (Fin m)}, (a ≃g b) → f a = f b) (g : Fin c → SimpleGraph (Fin m))
    (hc : ∀ i, (g i).Connected) (hd : ∀ i j, i ≠ j → IsEmpty (g i ≃g g j))
    (hl : ∀ G : SimpleGraph (Fin m), G.Connected → ∃ i, Nonempty (G ≃g g i)) :
    slClassSum m f hf = ∑ i : Fin c, (let _ := Classical.dec (isSquareLatticeSubgraph (g i))
      if isSquareLatticeSubgraph (g i) then f (g i) else 0) := by
  classical
  let _ := Fintype.ofFinite {q : Quotient (graphIsoSetoid m) // isConnectedClass q}
  rw [slClassSum, Finset.sum_filter]
  convert sum_connectedClass_eq (fun a ↦ if isSquareLatticeSubgraph a then f a else 0)
    (fun e ↦ by rw [isSquareLatticeSubgraph_congr e, hf e]) g hc hd hl using 1
  exact Finset.sum_congr rfl fun ⟨q, _⟩ _ ↦ by obtain ⟨a, rfl⟩ := Quotient.exists_rep q; rfl
private lemma eval_sl_sums (f : ∀ {m : ℕ}, SimpleGraph (Fin m) → ℕ)
    (hf : ∀ {m} {a b : SimpleGraph (Fin m)}, (a ≃g b) → f a = f b)
    {v1 v2 v3 v40 v41 v42 v50 v52 v53 v510 : ℕ}
    (h1 : f (connGraph1 0) = v1) (h2 : f (connGraph2 0) = v2) (h3 : f (connGraph3 0) = v3)
    (h40 : f (connGraph4 0) = v40) (h41 : f (connGraph4 1) = v41) (h42 : f (connGraph4 2) = v42)
    (h50 : f (connGraph5 0) = v50) (h52 : f (connGraph5 2) = v52)
    (h53 : f (connGraph5 3) = v53) (h510 : f (connGraph5 10) = v510) :
    slClassSum 1 (@f 1) hf = v1 ∧ slClassSum 2 (@f 2) hf = v2 ∧ slClassSum 3 (@f 3) hf = v3 ∧
      slClassSum 4 (@f 4) hf = v40 + v41 + v42 ∧
      slClassSum 5 (@f 5) hf = v50 + v52 + v53 + v510 := by
  classical
  rcases connGraph_connected with ⟨hc1, hc2, hc3, hc4, hc5⟩
  rcases connGraph_pairwise_nonIso with ⟨hd1, hd2, hd3, hd4, hd5⟩
  rcases connGraph_le4_complete with ⟨hl1, hl2, hl3, hl4⟩
  rcases retained_embed_forall_ge_six 6 (le_refl 6) with
    ⟨r1, r2, r3, r40, r41, r42, r50, r52, r53, r510⟩
  have mk {m : ℕ} {a : SimpleGraph (Fin m)} (ex : ∃ ι, graphOccursAt (squareLattice 6) a ι) :
      isSquareLatticeSubgraph a := ⟨6, by decide, by decide, ex⟩
  let nt {m : ℕ} (code c : ℕ) (hc : code = c) h :=
    hc ▸ not_squareLattice_of_not_twoColorable (m := m) c h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [sum_squareLatticeClass_eq _ hf _ hc1 hd1 hl1, Fin.sum_univ_one, ite_of_pos (mk r1), h1]
  · rw [sum_squareLatticeClass_eq _ hf _ hc2 hd2 hl2, Fin.sum_univ_one, ite_of_pos (mk r2), h2]
  · rw [sum_squareLatticeClass_eq _ hf _ hc3 hd3 hl3, Fin.sum_univ_two, ite_of_pos (mk r3),
      ite_of_neg (nt (conn3Code 1) 7 (by decide) (by decide)), h3]; omega
  · rw [sum_squareLatticeClass_eq _ hf _ hc4 hd4 hl4, Fin.sum_univ_six, ite_of_pos (mk r40),
      ite_of_pos (mk r41), ite_of_pos (mk r42),
      ite_of_neg (nt (conn4Code 3) 39 (by decide) (by decide)),
      ite_of_neg (nt (conn4Code 4) 47 (by decide) (by decide)),
      ite_of_neg (nt (conn4Code 5) 63 (by decide) (by decide)), h40, h41, h42]; omega
  · rw [sum_squareLatticeClass_eq _ hf _ hc5 hd5 connGraph5_complete,
      ← Finset.sum_subset (s₁ := ({0, 2, 3, 10} : Finset (Fin 21))) (Finset.subset_univ _)]
    · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
        Finset.sum_insert, Finset.sum_singleton, ite_of_pos (mk r50), ite_of_pos (mk r52),
        ite_of_pos (mk r53), ite_of_pos (mk r510), h50, h52, h53, h510]; omega
    · intro i _ hi; exact ite_of_neg (excluded5_not_sl i hi)
/-- Exact per-order square-lattice motif counts for `m = 1..5`, `n = 2`: `(2, 3, 6, 24, 78)`. -/
theorem orderSquareLatticeEqCount_values :
    orderSquareLatticeEqCount 1 = 2 ∧ orderSquareLatticeEqCount 2 = 3 ∧
      orderSquareLatticeEqCount 3 = 6 ∧ orderSquareLatticeEqCount 4 = 24 ∧
      orderSquareLatticeEqCount 5 = 78 :=
  have ⟨ho1, ho2, ho3, ho4⟩ := orbitSpecs_le4_ok
  have ⟨ce1, ce2, ce3, ce4, ce5⟩ := connGraph_code_eqs
  let c4 := connGraph_orbitCount conn4Code orbitSpecs4 ce4 ho4
  let c5 := connGraph_orbitCount conn5Code orbitSpecs5 ce5 orbitSpecs5_ok
  eval_sl_sums (fun a ↦ motifClassCount a 2) (fun e ↦ motifClassCount_congr e)
    (connGraph_orbitCount conn1Code orbitSpecs1 ce1 ho1 0)
    (connGraph_orbitCount conn2Code orbitSpecs2 ce2 ho2 0)
    (connGraph_orbitCount conn3Code orbitSpecs3 ce3 ho3 0) (c4 0) (c4 1) (c4 2) (c5 0) (c5 2)
    (c5 3) (c5 10)
/-- Exact cumulative square-lattice motif counts `n_4` for `k = 1..5`: `(2, 5, 11, 35, 113)`. -/
theorem cumSquareLatticeEqCount_values :
    cumSquareLatticeEqCount 1 = 2 ∧ cumSquareLatticeEqCount 2 = 5 ∧ cumSquareLatticeEqCount 3 = 11 ∧
      cumSquareLatticeEqCount 4 = 35 ∧ cumSquareLatticeEqCount 5 = 113 :=
  cum_1_five orderSquareLatticeEqCount orderSquareLatticeEqCount_values

end SquareLatticeSubgraphs
section ConservationEquationReduction
open Matrix
/-- Stub (leaf) predicate on vertex `p` of graph `a`: degree equal to `1`. -/
def isStub {m : ℕ} (a : SimpleGraph (Fin m)) (p : Fin m) : Prop :=
  let _ := Classical.decRel a.Adj; a.degree p = 1
/-- Definitional characterization of `isStub`. -/
theorem isStub_iff {m : ℕ} (a : SimpleGraph (Fin m)) [DecidableRel a.Adj] (p : Fin m) :
    isStub a p ↔ a.degree p = 1 := by
  simp only [isStub]; constructor <;> (intro h; convert h)
/-- Integer conservation equation matrix `M_a` for graph `a` (`n = 2` species): row `Sum.inl ()`
encodes label-sum conservation `\eqref{eq:alginv1}`, and each row `Sum.inr (p, xc)` encodes
ordered stub conservation `\eqref{eq:alginv2}` for stub `p` and context labeling `xc`. -/
noncomputable def conservationMatrix {m : ℕ} (a : SimpleGraph (Fin m)) :
    Matrix (Unit ⊕ ({p : Fin m // isStub a p} × (Fin m → Fin 2)))
      (Quotient (motifIsoSetoid a 2)) ℤ :=
  let _ := Classical.decEq (Quotient (motifIsoSetoid a 2))
  Matrix.of fun r q ↦ match r with
    | Sum.inl () => ((Finset.univ.filter fun x : Fin m → Fin 2 ↦
        Quotient.mk (motifIsoSetoid a 2) x = q).card : ℤ)
    | Sum.inr (p, xc) => ((Finset.univ.filter fun k : Fin 2 ↦
        Quotient.mk (motifIsoSetoid a 2) (Function.update xc p.1 k) = q).card : ℤ)
/-- Expected normalized motif count vector `⟨[[x^a]]⟩` indexed by `Motif.Iso` classes. -/
noncomputable def expectedNormMotif {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (G : SimpleGraph V) (P : (V → Fin 2) → ℝ) (a : SimpleGraph (Fin m)) :
    Quotient (motifIsoSetoid a 2) → ℝ :=
  Quotient.lift (fun x ↦ ∑ X : V → Fin 2, P X * normMotifCount G X ⟨a, x⟩) fun _ _ ⟨e⟩ ↦
    Finset.sum_congr rfl fun X _ ↦ congrArg (P X * ·) (by
      simp only [normMotifCount_def]; rw [motifCount_congr G X e])

private abbrev MotifQuot2 {m : ℕ} (a : SimpleGraph (Fin m)) := Quotient (motifIsoSetoid a 2)
private lemma sum_filter_card_mul {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [CommRing R] (g : α → β) (v : β → R) :
    ∑ q : β, ((Finset.univ.filter fun x : α ↦ g x = q).card : R) * v q = ∑ x : α, v (g x) := by
  simp_rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [Finset.sum_eq_single (g x) (fun _ _ hne ↦ by simp [hne.symm]) (by simp)]; simp
private lemma conservationMatrix_inl_mulVec {m : ℕ} {R : Type*} [CommRing R]
    (a : SimpleGraph (Fin m)) [Fintype (MotifQuot2 a)] (v : MotifQuot2 a → R) :
    ((conservationMatrix a).map (Int.castRingHom R) *ᵥ v) (Sum.inl ()) =
      ∑ x : Fin m → Fin 2, v (Quotient.mk (motifIsoSetoid a 2) x) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast, Int.cast_natCast,
    conservationMatrix, Matrix.of_apply]
  convert sum_filter_card_mul (Quotient.mk (motifIsoSetoid a 2)) v
private lemma conservationMatrix_inr_mulVec {m : ℕ} {R : Type*} [CommRing R]
    (a : SimpleGraph (Fin m)) [Fintype (MotifQuot2 a)]
    (p : {p : Fin m // isStub a p}) (xc : Fin m → Fin 2) (v : MotifQuot2 a → R) :
    ((conservationMatrix a).map (Int.castRingHom R) *ᵥ v) (Sum.inr (p, xc)) =
      ∑ k : Fin 2, v (Quotient.mk (motifIsoSetoid a 2) (Function.update xc p.1 k)) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast, Int.cast_natCast,
    conservationMatrix, Matrix.of_apply]
  convert sum_filter_card_mul (fun k : Fin 2 ↦
    Quotient.mk (motifIsoSetoid a 2) (Function.update xc p.1 k)) v
/-- Faithfulness of `conservationMatrix a` with respect to the paper's conservation laws
`\eqref{eq:alginv1}` and `\eqref{eq:alginv2}`: under probability normalization and spatial
homogeneity, `conservationMatrix a *ᵥ expectedNormMotif G P a` evaluates to `1` on row
`Sum.inl ()` and to the deleted `(m)`-motif expectation on each stub row `Sum.inr (p, xc)`. -/
theorem conservationMatrix_faithful {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (G : SimpleGraph V) (P : (V → Fin 2) → ℝ) (a : SimpleGraph (Fin (m + 1)))
    (hprob : ∑ X : V → Fin 2, P X = 1) (ha_pos : 0 < unlabeledCount G a)
    (h_hom_M : ∀ (M : Motif (m + 1) 2) (ℓ : Fin (m + 1)), M.a = a → isStub a ℓ →
      ∀ (k : Fin 2) (ι : Fin (m + 1) ↪ V), graphOccursAt G a ι →
        (∑ X : V → Fin 2, if ∀ q, X (ι q) = (M.replaceLabel ℓ k).x q then P X else 0) =
          ∑ X : V → Fin 2, P X * normMotifCount G X (M.replaceLabel ℓ k))
    (h_hom_del : ∀ (M : Motif (m + 1) 2) (ℓ : Fin (m + 1)), M.a = a → isStub a ℓ →
      ∀ ι' : Fin m ↪ V, graphOccursAt G (M.deleteNode ℓ).a ι' →
        (∑ X : V → Fin 2, if ∀ q, X (ι' q) = (M.deleteNode ℓ).x q then P X else 0) =
          ∑ X : V → Fin 2, P X * normMotifCount G X (M.deleteNode ℓ)) :
    let _ := Fintype.ofFinite (Quotient (motifIsoSetoid a 2))
    let v := expectedNormMotif G P a; let M := (conservationMatrix a).map (Int.castRingHom ℝ)
    (M *ᵥ v) (Sum.inl ()) = 1 ∧
      ∀ (p : {p : Fin (m + 1) // isStub a p}) (xc : Fin (m + 1) → Fin 2),
        (M *ᵥ v) (Sum.inr (p, xc)) = ∑ X : V → Fin 2,
          P X * normMotifCount G X ((⟨a, xc⟩ : Motif (m + 1) 2).deleteNode p.1) := by
  let _ := Fintype.ofFinite (MotifQuot2 a)
  refine ⟨?_, fun p xc ↦ ?_⟩
  · rw [conservationMatrix_inl_mulVec]; simp only [expectedNormMotif, Quotient.lift_mk]
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, sum_normMotifCount_eq_one G _ a ha_pos,
      mul_one, hprob]
  · rw [conservationMatrix_inr_mulVec]; simp only [expectedNormMotif, Quotient.lift_mk]
    exact sum_normMotifCount_replaceLabel_of_spatialHom G P ⟨a, xc⟩ p.1 ha_pos
      (h_hom_M ⟨a, xc⟩ p.1 rfl p.2) (h_hom_del ⟨a, xc⟩ p.1 rfl p.2)
/-- If two network-distribution pairs satisfy spatial homogeneity and agree on all lower-order
deleted motif expectations, the difference of their `m`-motif expectations lies in the kernel of
`conservationMatrix a`. -/
theorem expectedNormMotif_sub_mem_ker {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {m : ℕ} (G₁ : SimpleGraph V₁) (P₁ : (V₁ → Fin 2) → ℝ)
    (G₂ : SimpleGraph V₂) (P₂ : (V₂ → Fin 2) → ℝ) (a : SimpleGraph (Fin (m + 1)))
    (hp₁ : ∑ X : V₁ → Fin 2, P₁ X = 1) (ha₁ : 0 < unlabeledCount G₁ a)
    (hm₁ : ∀ (M : Motif (m + 1) 2) (ℓ : Fin (m + 1)), M.a = a → isStub a ℓ →
      ∀ (k : Fin 2) (ι : Fin (m + 1) ↪ V₁), graphOccursAt G₁ a ι →
        (∑ X : V₁ → Fin 2, if ∀ q, X (ι q) = (M.replaceLabel ℓ k).x q then P₁ X else 0) =
          ∑ X : V₁ → Fin 2, P₁ X * normMotifCount G₁ X (M.replaceLabel ℓ k))
    (hd₁ : ∀ (M : Motif (m + 1) 2) (ℓ : Fin (m + 1)), M.a = a → isStub a ℓ →
      ∀ ι' : Fin m ↪ V₁, graphOccursAt G₁ (M.deleteNode ℓ).a ι' →
        (∑ X : V₁ → Fin 2, if ∀ q, X (ι' q) = (M.deleteNode ℓ).x q then P₁ X else 0) =
          ∑ X : V₁ → Fin 2, P₁ X * normMotifCount G₁ X (M.deleteNode ℓ))
    (hp₂ : ∑ X : V₂ → Fin 2, P₂ X = 1) (ha₂ : 0 < unlabeledCount G₂ a)
    (hm₂ : ∀ (M : Motif (m + 1) 2) (ℓ : Fin (m + 1)), M.a = a → isStub a ℓ →
      ∀ (k : Fin 2) (ι : Fin (m + 1) ↪ V₂), graphOccursAt G₂ a ι →
        (∑ X : V₂ → Fin 2, if ∀ q, X (ι q) = (M.replaceLabel ℓ k).x q then P₂ X else 0) =
          ∑ X : V₂ → Fin 2, P₂ X * normMotifCount G₂ X (M.replaceLabel ℓ k))
    (hd₂ : ∀ (M : Motif (m + 1) 2) (ℓ : Fin (m + 1)), M.a = a → isStub a ℓ →
      ∀ ι' : Fin m ↪ V₂, graphOccursAt G₂ (M.deleteNode ℓ).a ι' →
        (∑ X : V₂ → Fin 2, if ∀ q, X (ι' q) = (M.deleteNode ℓ).x q then P₂ X else 0) =
          ∑ X : V₂ → Fin 2, P₂ X * normMotifCount G₂ X (M.deleteNode ℓ))
    (hdel : ∀ (p : {p : Fin (m + 1) // isStub a p}) (xc : Fin (m + 1) → Fin 2),
      (∑ X : V₁ → Fin 2, P₁ X * normMotifCount G₁ X ((⟨a, xc⟩ : Motif (m + 1) 2).deleteNode p.1)) =
      ∑ X : V₂ → Fin 2, P₂ X * normMotifCount G₂ X ((⟨a, xc⟩ : Motif (m + 1) 2).deleteNode p.1)) :
    let _ := Fintype.ofFinite (Quotient (motifIsoSetoid a 2))
    expectedNormMotif G₁ P₁ a - expectedNormMotif G₂ P₂ a ∈
      LinearMap.ker ((conservationMatrix a).map (Int.castRingHom ℝ)).mulVecLin := by
  let _ := Fintype.ofFinite (MotifQuot2 a)
  have hf₁ := conservationMatrix_faithful G₁ P₁ a hp₁ ha₁ hm₁ hd₁
  have hf₂ := conservationMatrix_faithful G₂ P₂ a hp₂ ha₂ hm₂ hd₂
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub]; ext (_ | ⟨p, xc⟩)
  · dsimp only [Pi.sub_apply, Pi.zero_apply]; rw [hf₁.1, hf₂.1, sub_self]
  · dsimp only [Pi.sub_apply, Pi.zero_apply]; rw [hf₁.2 p xc, hf₂.2 p xc, hdel p xc, sub_self]
/-- Remaining variables in the conservation-reduced system for connected graph `a` (`n = 2`),
defined as `motifClassCount a 2 - rank (conservationMatrix a)`. -/
noncomputable def blockRemainingVars {m : ℕ} (a : SimpleGraph (Fin m)) : ℕ :=
  let _ := Fintype.ofFinite (Quotient (motifIsoSetoid a 2))
  motifClassCount a 2 - ((conservationMatrix a).map (Int.castRingHom ℚ)).rank
/-- Rank-nullity identity for `conservationMatrix a` over `ℚ`. -/
theorem rank_add_blockRemainingVars {m : ℕ} (a : SimpleGraph (Fin m)) :
    let _ := Fintype.ofFinite (Quotient (motifIsoSetoid a 2))
    let M := (conservationMatrix a).map (Int.castRingHom ℚ)
    M.rank + blockRemainingVars a = motifClassCount a 2 ∧
      blockRemainingVars a = Module.finrank ℚ (LinearMap.ker M.mulVecLin) := by
  let _ := Fintype.ofFinite (MotifQuot2 a); dsimp only [blockRemainingVars]
  set M := (conservationMatrix a).map (Int.castRingHom ℚ)
  have hc : Fintype.card (MotifQuot2 a) = motifClassCount a 2 :=
    (Nat.card_eq_fintype_card (α := MotifQuot2 a)).symm
  have hrn := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, hc] at hrn
  have hle : M.rank ≤ motifClassCount a 2 := by simpa [hc] using M.rank_le_card_width
  change M.rank + Module.finrank ℚ (LinearMap.ker M.mulVecLin) = motifClassCount a 2 at hrn; omega

private lemma finset_card_filter_congr {α : Type*} [Fintype α] (φ : α ≃ α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ x, q (φ x) ↔ p x) :
    (Finset.univ.filter q).card = (Finset.univ.filter p).card :=
  Finset.card_bij (fun y _ ↦ φ.symm y) (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (h (φ.symm y)).mp (by simpa using (Finset.mem_filter.mp hy).2)⟩)
    (fun _ _ _ _ he ↦ φ.symm.injective he) fun x hx ↦ ⟨φ x, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (h x).mpr (Finset.mem_filter.mp hx).2⟩, φ.symm_apply_apply x⟩
/-- Isomorphic graphs have equal numbers of conservation-reduced variables. -/
theorem blockRemainingVars_congr {m : ℕ} {a b : SimpleGraph (Fin m)} (e : a ≃g b) :
    blockRemainingVars a = blockRemainingVars b := by
  let _ := Fintype.ofFinite (MotifQuot2 a); let _ := Fintype.ofFinite (MotifQuot2 b)
  let _ := Classical.decEq (MotifQuot2 a); let _ := Classical.decEq (MotifQuot2 b)
  let _ := Classical.decRel a.Adj; let _ := Classical.decRel b.Adj
  let eV : (Fin m → Fin 2) ≃ (Fin m → Fin 2) :=
    ⟨(· ∘ e.symm), (· ∘ e), fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
  let eQ := motifQuotEquiv (n := 2) e
  let mkS {x y : SimpleGraph (Fin m)} [DecidableRel x.Adj] [DecidableRel y.Adj] (e' : x ≃g y)
      (p : {p : Fin m // isStub x p}) : {p : Fin m // isStub y p} :=
    ⟨e' p.1, (isStub_iff y _).mpr ((e'.degree_eq p.1).symm ▸ (isStub_iff x _).mp p.2)⟩
  let eStub : {p : Fin m // isStub a p} ≃ {p : Fin m // isStub b p} :=
    ⟨mkS e, mkS e.symm, fun p ↦ Subtype.ext (e.symm_apply_apply p.1),
      fun p ↦ Subtype.ext (e.apply_symm_apply p.1)⟩
  have hsub : ((conservationMatrix b).map (Int.castRingHom ℚ)).submatrix
      (Equiv.sumCongr (Equiv.refl Unit) (eStub.prodCongr eV)) eQ =
      (conservationMatrix a).map (Int.castRingHom ℚ) := by
    ext r q; rcases r with ⟨⟩ | ⟨p, xc⟩
    · simp only [Matrix.submatrix_apply, Matrix.map_apply, conservationMatrix, Matrix.of_apply,
        Equiv.sumCongr_apply, Equiv.coe_refl, Sum.map_inl, eq_intCast, Int.cast_natCast]
      exact congrArg (Nat.cast : ℕ → ℚ) <| finset_card_filter_congr eV _ _ fun x ↦ by
        change eQ (Quotient.mk (motifIsoSetoid a 2) x) = eQ q ↔ _; exact eQ.injective.eq_iff
    · have hupd (k : Fin 2) : Function.update (eV xc) (eStub p).1 k =
          eV (Function.update xc p.1 k) :=
        funext fun z ↦ by by_cases hz : z = e p.1 <;> simp [eStub, mkS, eV, hz, e.symm_apply_eq]
      simp only [Matrix.submatrix_apply, Matrix.map_apply, conservationMatrix, Matrix.of_apply,
        Equiv.sumCongr_apply, Equiv.prodCongr_apply, Sum.map_inr, Prod.map_apply, eq_intCast,
        Int.cast_natCast]
      exact congrArg (Nat.cast : ℕ → ℚ) <| finset_card_filter_congr (Equiv.refl _) _ _ fun k ↦ by
        simp only [Equiv.refl_apply, hupd k]
        change eQ (Quotient.mk (motifIsoSetoid a 2) (Function.update xc p.1 k)) = eQ q ↔ _
        exact eQ.injective.eq_iff
  have hrank : ((conservationMatrix a).map (Int.castRingHom ℚ)).rank =
      ((conservationMatrix b).map (Int.castRingHom ℚ)).rank := by rw [← hsub, Matrix.rank_submatrix]
  simp only [blockRemainingVars]; convert congrArg₂ (· - ·) (motifClassCount_congr e) hrank

private lemma blockRemainingVars_of_noStub {m : ℕ} (a : SimpleGraph (Fin m))
    (hnone : IsEmpty {p : Fin m // isStub a p}) :
    blockRemainingVars a = motifClassCount a 2 - 1 := by
  let _ := Fintype.ofFinite (MotifQuot2 a)
  let _ := Classical.decEq (MotifQuot2 a); let _ := Classical.decPred (isStub a)
  let M := (conservationMatrix a).map (Int.castRingHom ℚ)
  have hle : M.rank ≤ 1 :=
    (by simp : Fintype.card (Unit ⊕ ({p : Fin m // isStub a p} × (Fin m → Fin 2))) = 1) ▸
      M.rank_le_card_height
  have hdet : (M.submatrix (fun _ : Fin 1 ↦ Sum.inl ())
      (fun _ : Fin 1 ↦ Quotient.mk (motifIsoSetoid a 2) (fun _ ↦ 0))).det ≠ 0 := by
    rw [Matrix.det_fin_one]; simp only [M, Matrix.submatrix_apply, Matrix.map_apply,
      conservationMatrix, Matrix.of_apply, eq_intCast, Int.cast_natCast, Nat.cast_ne_zero,
      Finset.card_ne_zero]
    exact ⟨fun _ ↦ 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hge : 1 ≤ M.rank :=
    (Fintype.card_fin 1 ▸ Matrix.rank_of_det_ne_zero hdet) ▸ Matrix.rank_submatrix_le M _ _
  change motifClassCount a 2 - M.rank = motifClassCount a 2 - 1; rw [le_antisymm hle hge]

private structure StubCert where
  c : ℕ
  rk : ℕ
  r : ℕ
  pivRows : List ℕ
  pivCols : List ℕ
  freeCols : List ℕ
  groups : List ℕ
private def stubP (m : ℕ) [NeZero m] (rc : ℕ) : Fin m :=
  ⟨(rc &&& 7) % m, Nat.mod_lt _ (NeZero.pos m)⟩
private def stubXc (m rc : ℕ) : Fin (2 ^ m) := ⟨(rc >>> 3) % (2 ^ m), Nat.mod_lt _ (by positivity)⟩
private def bitWeight (n : ℕ) : ℕ := ((List.finRange 5).map fun i ↦ (n >>> i.1) &&& 1).sum
private def updateCode (m : ℕ) (xc : Fin (2 ^ m)) (p : Fin m) (k : Fin 2) :
    Fin (2 ^ m) := codeOfVec m (Function.update (vecOfCode m xc) p k)
private def stubCertKernel (m : ℕ) (spec : OrbitSpec) (cert : StubCert) (q j : ℕ) : ℤ :=
  if cert.groups.getD q 0 == j then
    if (bitWeight ((spec.reps.getD q 0) % (2 ^ m)) +
      bitWeight ((spec.reps.getD (cert.freeCols.getD j 0) 0) % (2 ^ m))) % 2 == 0 then 1 else -1
  else 0
private def checkStubCert (m : ℕ) [NeZero m] (spec : OrbitSpec) (cert : StubCert) : Bool :=
  if hc : 0 < spec.c then
    cert.c == spec.c && cert.rk + cert.r == cert.c && cert.pivRows.length == cert.rk &&
    cert.pivCols.length == cert.rk && cert.freeCols.length == cert.r &&
    cert.groups.length == cert.c && ((List.finRange cert.rk).all fun i ↦
      boolDeg (maskAdj (m := m) spec.code) (stubP m (cert.pivRows.getD i.1 0)) == 1 &&
      cert.pivCols.getD i.1 0 < spec.c) &&
    ((List.finRange cert.r).all fun i ↦ cert.freeCols.getD i.1 0 < spec.c) &&
    ((List.finRange cert.rk).all fun i ↦ (List.finRange cert.rk).all fun j ↦
      let rc := cert.pivRows.getD i.1 0; let pc := cert.pivCols.getD j.1 0
      let q0 := (orbitClsIdx spec hc (updateCode m (stubXc m rc) (stubP m rc) 0).1).1
      let q1 := (orbitClsIdx spec hc (updateCode m (stubXc m rc) (stubP m rc) 1).1).1
      if j.1 < i.1 then q0 != pc && q1 != pc else if j.1 == i.1 then q0 == pc || q1 == pc
      else true) &&
    ((List.finRange cert.r).all fun i ↦ (List.finRange cert.r).all fun j ↦
      stubCertKernel m spec cert (cert.freeCols.getD i.1 0) j.1 == (if i == j then 1 else 0)) &&
    ((List.finRange cert.r).all fun j ↦ ((List.finRange (2 ^ m)).map fun xc ↦
      stubCertKernel m spec cert (orbitClsIdx spec hc xc.1).1 j.1).sum == 0) &&
    ((List.finRange m).all fun p ↦ boolDeg (maskAdj (m := m) spec.code) p != 1 ||
      (List.finRange (2 ^ m)).all fun xc ↦ (List.finRange cert.r).all fun j ↦
        stubCertKernel m spec cert (orbitClsIdx spec hc (updateCode m xc p 0).1).1 j.1 +
        stubCertKernel m spec cert (orbitClsIdx spec hc (updateCode m xc p 1).1).1 j.1 == 0)
  else false
private lemma blockRemainingVars_of_stubCert (m : ℕ) [NeZero m] (spec : OrbitSpec)
    (cert : StubCert) (hs : checkOrbitSpec m spec = true) (hc0 : checkStubCert m spec cert = true) :
    blockRemainingVars (maskGraph m spec.code) = cert.r := by
  classical
  have hc : 0 < spec.c := by by_contra h0; simp [checkOrbitSpec, h0] at hs
  simp only [checkStubCert, hc, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_finRange, true_implies, and_assoc] at hc0
  rcases hc0 with ⟨_, hsum, _, _, _, _, hpiv, hfree, htri, hkid, hkls, hkstub⟩
  let a := maskGraph m spec.code; let _ := Fintype.ofFinite (MotifQuot2 a)
  let e := orbitEquiv_of_cert m spec hs; let M_Q := (conservationMatrix a).map (Int.castRingHom ℚ)
  let rc (i : Fin cert.rk) := cert.pivRows.getD i.1 0
  let P := M_Q.submatrix
    (fun i : Fin cert.rk ↦ Sum.inr (⟨stubP m (rc i), (isStub_iff a _).mpr <| by
      rw [← boolDeg_eq_degree, decide_maskGraph_adj]; exact (hpiv i).1⟩,
      vecOfCode m (stubXc m (rc i))))
    (fun j : Fin cert.rk ↦ e ⟨cert.pivCols.getD j.1 0, of_decide_eq_true (hpiv j).2⟩)
  have hP (i j : Fin cert.rk) : P i j = ((Finset.univ.filter fun k : Fin 2 ↦
      (orbitClsIdx spec hc (updateCode m (stubXc m (rc i)) (stubP m (rc i)) k).1).1 =
        cert.pivCols.getD j.1 0).card : ℚ) := by
    simp only [P, M_Q, Matrix.submatrix_apply, Matrix.map_apply, conservationMatrix,
      Matrix.of_apply, eq_intCast, Int.cast_natCast]; congr 2; ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show Function.update (vecOfCode m (stubXc m (rc i))) (stubP m (rc i)) k =
      vecOfCode m (updateCode m (stubXc m (rc i)) (stubP m (rc i)) k) from
        (vecOfCode_codeOfVec _ _).symm, orbitEquiv_of_cert_vecOfCode m spec hs hc,
      e.apply_eq_iff_eq, Fin.ext_iff]
  have hPut : P.IsUpperTriangular := fun i j hji ↦ by
    have ht := htri i j; simp only [show j.1 < i.1 from hji, ↓reduceIte, Bool.and_eq_true,
      bne_iff_ne] at ht
    rw [hP, Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k _ ↦ by
      fin_cases k <;> [exact ht.1; exact ht.2])]; simp
  have hPdiag (i : Fin cert.rk) : P.diag i ≠ 0 := by
    have ht := htri i i; simp only [lt_irrefl, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at ht
    rw [Matrix.diag_apply, hP, Nat.cast_ne_zero, Finset.card_ne_zero]
    exact ht.elim (fun h0 ↦ ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩)
      fun h1 ↦ ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
  have hrk_le : cert.rk ≤ M_Q.rank := (Fintype.card_fin cert.rk ▸ Matrix.rank_of_det_ne_zero
    (hPut.det_ne_zero_iff.mpr hPdiag)) ▸ Matrix.rank_submatrix_le M_Q _ _
  let K_Q : Matrix (MotifQuot2 a) (Fin cert.r) ℚ :=
    Matrix.of fun q j ↦ (stubCertKernel m spec cert (e.symm q).1 j.1 : ℚ)
  have hr_le : cert.r ≤ K_Q.rank := by
    let fCol (i : Fin cert.r) := e ⟨cert.freeCols.getD i.1 0, of_decide_eq_true (hfree i)⟩
    have hId : K_Q.submatrix fCol id = 1 := by
      ext i j; simp only [Matrix.submatrix_apply, id_eq, K_Q, Matrix.of_apply, fCol,
        e.symm_apply_apply, hkid i j]; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    have h1 := Matrix.rank_submatrix_le K_Q fCol id
    rwa [hId, Matrix.rank_one, Fintype.card_fin] at h1
  have hmulQ : M_Q * K_Q = 0 := by
    ext row j; change ((M_Q *ᵥ fun q ↦ K_Q q j) row) = 0; rcases row with ⟨⟩ | ⟨p, xc⟩
    · rw [conservationMatrix_inl_mulVec (R := ℚ) a, ← Equiv.sum_comp (vecOfCodeEquiv m)]
      convert (show (∑ c : Fin (2 ^ m), (stubCertKernel m spec cert
          (orbitClsIdx spec hc c.1).1 j.1 : ℚ)) = 0 from by
          exact_mod_cast (list_sum_map_finRange (M := ℤ) _ ▸ hkls j)) using 2 with c _
      dsimp only [K_Q, Matrix.of_apply, vecOfCodeEquiv, Equiv.coe_fn_mk]
      rw [orbitEquiv_of_cert_vecOfCode m spec hs hc, e.symm_apply_apply]
    · rw [conservationMatrix_inr_mulVec (R := ℚ) a p xc, Fin.sum_univ_two]
      have hdeg : boolDeg (maskAdj (m := m) spec.code) p.1 = 1 := by
        rw [← decide_maskGraph_adj, boolDeg_eq_degree, ← isStub_iff]; exact p.2
      have hk := hkstub p.1
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, hdeg, not_true_eq_false, false_or,
        List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at hk
      have hupd (k : Fin 2) : Function.update xc p.1 k =
          vecOfCode m (updateCode m (codeOfVec m xc) p.1 k) := by
        simp only [updateCode, vecOfCode_codeOfVec]
      dsimp only [K_Q, Matrix.of_apply]
      rw [hupd 0, hupd 1, orbitEquiv_of_cert_vecOfCode m spec hs hc,
        orbitEquiv_of_cert_vecOfCode m spec hs hc, e.symm_apply_apply, e.symm_apply_apply]
      exact_mod_cast hk (codeOfVec m xc) j
  have hle_c := Matrix.rank_add_rank_le_card_of_mul_eq_zero hmulQ
  have hcard_q : Fintype.card (MotifQuot2 a) = spec.c :=
    (Fintype.card_congr e.symm).trans (Fintype.card_fin spec.c)
  rw [hcard_q] at hle_c; change motifClassCount a 2 - M_Q.rank = cert.r
  rw [motifClassCount, Nat.card_eq_fintype_card, hcard_q]; omega

private def stubCerts : List StubCert := [
  ⟨3, 2, 1, [16, 0], [2, 1], [0], [0, 0, 0]⟩,
  ⟨6, 4, 2, [32, 0, 48, 16], [2, 1, 5, 4], [0, 3], [0, 0, 0, 1, 1, 1]⟩,
  ⟨10, 7, 3, [64, 0, 80, 96, 16, 112, 48], [4, 1, 5, 6, 3, 9, 8], [0, 2, 7], [0,0,1,1,0,1,1,2,2,2]⟩,
  ⟨8, 6, 2, [97, 33, 1, 105, 41, 9], [3, 2, 1, 7, 6, 5], [0, 4], [0, 0, 0, 0, 1, 1, 1, 1]⟩,
  ⟨20, 14, 6, [128, 0, 160, 32, 144, 192, 16, 176, 224, 48, 208, 80, 240, 112],
    [8, 2, 9, 3, 10, 12, 5, 11, 13, 7, 18, 15, 19, 17], [0, 1, 4, 6, 14, 16],
    [0, 1, 0, 1, 2, 2, 3, 3, 0, 1, 2, 3, 2, 3, 4, 4, 5, 5, 4, 5]⟩,
  ⟨24, 20, 4, [129, 161, 52, 33, 1, 193, 225, 116, 97, 65, 137, 169, 60, 41, 9, 201, 233,
    124, 105, 73], [2, 6, 12, 5, 1, 4, 8, 14, 13, 7, 15, 16, 17, 11, 10, 20, 22, 23, 21, 19],
    [0, 3, 9, 18], [0, 0, 0, 1, 1, 0, 0, 1, 1, 2, 2, 2, 0, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3]⟩,
  ⟨24, 12, 12, [4, 12, 44, 20, 28, 60, 68, 84, 76, 108, 92, 124],
    [6, 7, 8, 9, 10, 11, 13, 15, 20, 21, 22, 23], [0, 1, 2, 3, 4, 5, 12, 14, 16, 17, 18, 19],
    [0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 9, 10, 11, 8, 9, 10, 11]⟩,
  ⟨10, 8, 2, [225, 97, 33, 1, 233, 105, 41, 9], [4, 3, 2, 1, 9, 8, 7, 6], [0, 5],
    [0,0,0,0,0,1,1,1,1,1]⟩]
/-- Per-order conservation-reduced square-lattice count (`n_{4c}` increment, `n = 2`). -/
noncomputable def orderSquareLatticeReduced (m : ℕ) : ℕ :=
  slClassSum m blockRemainingVars (fun e ↦ blockRemainingVars_congr e)
/-- Cumulative conservation-reduced square-lattice count `n_{4c}` up to order `k` (`n = 2`). -/
noncomputable def cumSquareLatticeReduced (k : ℕ) : ℕ :=
  ∑ m ∈ Finset.Icc 1 k, orderSquareLatticeReduced m

private lemma rem_of_noStub {m cm : ℕ} [NeZero m] (codes : Fin cm → ℕ) (specs : List OrbitSpec)
    (hc : ∀ i : Fin cm, codes i = (specs.getD i.1 emptyOrbitSpec).code)
    (ho : ∀ i : Fin cm, checkOrbitSpec m (specs.getD i.1 emptyOrbitSpec) = true) (i : Fin cm)
    (hns : (List.finRange m).all (fun p ↦ boolDeg (maskAdj (m := m) (codes i)) p != 1) = true) :
    blockRemainingVars (maskGraph m (codes i)) = (specs.getD i.1 emptyOrbitSpec).c - 1 := by
  have he : IsEmpty {p : Fin m // isStub (maskGraph m (codes i)) p} := ⟨fun ⟨p, hp⟩ ↦ by
    rw [isStub_iff, ← boolDeg_eq_degree, decide_maskGraph_adj] at hp
    exact (by simpa using hns : ∀ x, boolDeg (maskAdj (m := m) (codes i)) x ≠ 1) p hp⟩
  rw [blockRemainingVars_of_noStub _ he, connGraph_orbitCount codes specs hc ho i]
private lemma rem_of_stubCert {m cm : ℕ} [NeZero m] (codes : Fin cm → ℕ) (specs : List OrbitSpec)
    (hc : ∀ i : Fin cm, codes i = (specs.getD i.1 emptyOrbitSpec).code)
    (ho : ∀ i : Fin cm, checkOrbitSpec m (specs.getD i.1 emptyOrbitSpec) = true) (i : Fin cm)
    (k : ℕ) (hk : checkStubCert m (specs.getD i.1 emptyOrbitSpec)
      (stubCerts.getD k ⟨0, 0, 0, [], [], [], []⟩) = true) :
    blockRemainingVars (maskGraph m (codes i)) = (stubCerts.getD k ⟨0, 0, 0, [], [], [], []⟩).r :=
  hc i ▸ blockRemainingVars_of_stubCert m _ _ (ho i) hk
/-- Exact per-order conservation-reduced square-lattice variable counts for `m = 1..5`, `n = 2`:
`(1, 1, 2, 10, 24)`. -/
theorem orderSquareLatticeReduced_values :
    orderSquareLatticeReduced 1 = 1 ∧ orderSquareLatticeReduced 2 = 1 ∧
      orderSquareLatticeReduced 3 = 2 ∧ orderSquareLatticeReduced 4 = 10 ∧
      orderSquareLatticeReduced 5 = 24 :=
  have ⟨ho1, ho2, ho3, ho4⟩ := orbitSpecs_le4_ok
  have ⟨ce1, ce2, ce3, ce4, ce5⟩ := connGraph_code_eqs
  let r4 := rem_of_stubCert conn4Code orbitSpecs4 ce4 ho4
  let r5 := rem_of_stubCert conn5Code orbitSpecs5 ce5 orbitSpecs5_ok
  eval_sl_sums blockRemainingVars (fun e ↦ blockRemainingVars_congr e)
    (rem_of_noStub conn1Code orbitSpecs1 ce1 ho1 0 (by decide))
    (rem_of_stubCert conn2Code orbitSpecs2 ce2 ho2 0 0 (by decide))
    (rem_of_stubCert conn3Code orbitSpecs3 ce3 ho3 0 1 (by decide))
    (r4 0 2 (by decide)) (rem_of_noStub conn4Code orbitSpecs4 ce4 ho4 1 (by decide))
    (r4 2 3 (by decide)) (r5 0 4 (by decide)) (r5 2 5 (by decide))
    (r5 3 6 (by decide)) (r5 10 7 (by decide))
/-- Exact cumulative conservation-reduced square-lattice equation counts `n_{4c}` for `k = 1..5`,
`n = 2`: `(1, 2, 4, 14, 38)`. -/
theorem cumSquareLatticeReduced_values :
    cumSquareLatticeReduced 1 = 1 ∧ cumSquareLatticeReduced 2 = 2 ∧
      cumSquareLatticeReduced 3 = 4 ∧ cumSquareLatticeReduced 4 = 14 ∧
      cumSquareLatticeReduced 5 = 38 :=
  cum_1_five orderSquareLatticeReduced orderSquareLatticeReduced_values
/-- Erratum witness reconciling Table `\ref{tab:Number-of-equations}` (`n_{4c} = 38` at `k = 5`)
with Section `\ref{sec:mf35}` prose (`37`): exact conservation-equation rank across all four
square-lattice 5-vertex subgraphs (`P₅: 6`, `chair: 4`, `banner: 12`, `K_{1,4}: 2`) leaves `24`
order-5 variables and `cumSquareLatticeReduced 5 = 38 ≠ 37`. -/
theorem cumSquareLatticeReduced_five_ne_37 :
    cumSquareLatticeReduced 5 = 38 ∧ cumSquareLatticeReduced 5 ≠ 37 :=
  ⟨cumSquareLatticeReduced_values.2.2.2.2, by rw [cumSquareLatticeReduced_values.2.2.2.2]; decide⟩

end ConservationEquationReduction
end Papers.arxiv_2111_07643
