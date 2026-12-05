module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svein Høgemo, Benjamin Bergougnoux, Ulrik
   Brandes, Christophe Paul, Jan Arne Telle, "On Dasgupta's hierarchical clustering objective
   and its relation to other graph parameters", arXiv:2105.12093,
   https://arxiv.org/abs/2105.12093. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12093.Defs
public import Papers.arxiv_2105_12093.TreeStructure
public import Papers.arxiv_2105_12093.TreeEdgeSides
public import Papers.arxiv_2105_12093.BalancedCut
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced-Cut Approximation Lower Bound on Broomstick Caterpillars

This module formalizes Theorem `thm:ApproxLowBound` (`main.tex:694-710`) of `arXiv:2105.12093`
under standard Lean axioms.

## Main definitions

* `broomGraph p s`: the broomstick graph on `p + s` vertices consisting of a path on `p` vertices
  attached to the center of a star on `s` vertices.
* `broomstick k`: the `k`-th broomstick caterpillar `B_k = broomGraph (2 ^ k) (3 * 2 ^ (k - 2))`
  on `7 * 2 ^ (k - 2)` vertices (`k ≥ 3`).

## Main results

* `broomstick_isCaterpillar`: for every `k ≥ 3`, `broomstick k` is a caterpillar.
* `dcValue_broomstick_le`, `dcValue_broomstick_ge`: exact upper and lower bounds on
  `DC-value(B_k)` (`(9/32) * 2^(2k) ≤ DC-value(B_k) ≤ W^* ≤ 2^(2k)`).
* `dcCost_balanced_broomstick`: every balanced clustering tree `T̂` of `B_k` has exact cost
  `W' = W^* + (3/8) * 2^k`.
* `broomstick_approx_lower_bound`, `balanced_approx_lower_bound`: Theorem (`thm:ApproxLowBound`,
  `main.tex:694-710`), establishing `DC-cost(B_k, T̂) / DC-value(B_k) ≥ 1 + (3/16) / √DC-value(B_k)`
  for all `k ≥ 3` and every balanced clustering tree `T̂` of `B_k`.
-/

namespace Papers.arxiv_2105_12093

public section

open SimpleGraph

/-! ### Helper Cardinality and Star Balanced Cost -/

/-- `Fintype.card` of a coerced `Finset` equals `Finset.card`. -/
private lemma card_coe_finset {V : Type*} (S : Finset V) :
    Fintype.card (S : Set V) = S.card := by
  classical
  simp

/-- Helper: `Nat.card G.edgeSet = G.edgeFinset.card`. -/
private lemma natCard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Nat.card G.edgeSet = G.edgeFinset.card := by
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]

/-- Every star graph is a tree. -/
private lemma isTree_starGraph {V : Type*} [Finite V] (c : V) :
    (SimpleGraph.starGraph c).IsTree := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hconn : (SimpleGraph.starGraph c).Connected := by
    refine { preconnected := fun u v => ?_, nonempty := ⟨c⟩ }
    have huc : (SimpleGraph.starGraph c).Reachable u c := by
      by_cases h : u = c
      · subst h; exact Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by simp [SimpleGraph.starGraph_adj, h])
    have hcv : (SimpleGraph.starGraph c).Reachable c v := by
      by_cases h : v = c
      · subst h; exact Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by simp [SimpleGraph.starGraph_adj, Ne.symm h])
    exact huc.trans hcv
  refine ⟨hconn, ?_⟩
  have hedge : (SimpleGraph.starGraph c).edgeFinset =
      (Finset.univ.erase c).image (fun v => s(c, v)) := by
    ext e
    cases e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.starGraph_adj,
        Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, Sym2.eq_iff]
      constructor
      · rintro ⟨hne, rfl | rfl⟩
        · exact ⟨b, hne.symm, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨a, hne, Or.inr ⟨rfl, rfl⟩⟩
      · rintro ⟨v, hvc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨hvc.symm, Or.inl rfl⟩
        · exact ⟨hvc, Or.inr rfl⟩
  have hinj : Set.InjOn (fun v => s(c, v)) (Finset.univ.erase c : Set V) := by
    intro u hu v hv heq
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hu hv
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h.symm hv
  rw [natCard_edgeSet_eq_card_edgeFinset, Nat.card_eq_fintype_card, hedge,
    Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ c),
    Finset.card_univ]
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨c⟩
  omega

/-- For any star `starGraph c` and any leaf `x ≠ c`, the two sides of `s(c, x)` are
`univ \ {x}` and `{x}`. -/
private lemma edgeSide_starGraph {V : Type*} [Fintype V] [DecidableEq V] (c x : V) (hxc : x ≠ c) :
    edgeSide (SimpleGraph.starGraph c) c x = Finset.univ.erase x ∧
      edgeSide (SimpleGraph.starGraph c) x c = {x} := by
  classical
  have hTree := isTree_starGraph c
  have hcx : (SimpleGraph.starGraph c).Adj c x := by
    simp [SimpleGraph.starGraph_adj, hxc.symm]
  have hdisj : Disjoint (Finset.univ.erase x) {x} := by simp
  have hcov : Finset.univ.erase x ∪ {x} = Finset.univ := by
    ext v; simp
  have hconnA : ((SimpleGraph.starGraph c).induce (Finset.univ.erase x : Set V)).Connected := by
    have hcA : c ∈ (Finset.univ.erase x : Set V) := by simp [hxc.symm]
    refine { preconnected := fun a b => ?_, nonempty := ⟨⟨c, hcA⟩⟩ }
    have hac : ((SimpleGraph.starGraph c).induce _).Reachable a ⟨c, hcA⟩ := by
      by_cases h : a.1 = c
      · have : a = ⟨c, hcA⟩ := Subtype.ext h; rw [this]
      · exact SimpleGraph.Adj.reachable (by simp [SimpleGraph.starGraph_adj, h])
    have hcb : ((SimpleGraph.starGraph c).induce _).Reachable ⟨c, hcA⟩ b := by
      by_cases h : b.1 = c
      · have : b = ⟨c, hcA⟩ := Subtype.ext h; rw [this]
      · exact SimpleGraph.Adj.reachable (by simp [SimpleGraph.starGraph_adj, Ne.symm h])
    exact hac.trans hcb
  have hconnB : ((SimpleGraph.starGraph c).induce (({x} : Finset V) : Set V)).Connected := by
    refine { preconnected := fun a b => ?_, nonempty := ⟨⟨x, by simp⟩⟩ }
    have ha : a.1 = x := by simpa using a.2
    have hb : b.1 = x := by simpa using b.2
    have : a = b := Subtype.ext (ha.trans hb.symm)
    rw [this]
  have h := edgeSide_eq_of_connected_partition hTree hdisj hcov hconnA hconnB
    (by simp [hxc.symm]) (Finset.mem_singleton_self x) hcx
  exact ⟨h.1.symm, h.2.symm⟩

/-- Arithmetic helper: `n + ((n - 1) * n / 2 - 1) = n * (n + 1) / 2 - 1` for `n ≥ 2`. -/
private lemma star_cost_step {n : ℕ} (hn : 2 ≤ n) :
    n + ((n - 1) * n / 2 - 1) = n * (n + 1) / 2 - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hsub : 2 + m - 1 = m + 1 := by omega
  rw [hsub]
  have hev1 : Even ((m + 1) * (2 + m)) := by
    have : (m + 1) * (2 + m) = (m + 1) * (m + 1 + 1) := by ring
    rw [this]; exact Nat.even_mul_succ_self (m + 1)
  have h1 : 2 * ((m + 1) * (2 + m) / 2) = (m + 1) * (2 + m) :=
    Nat.two_mul_div_two_of_even hev1
  have h2 : 2 * ((2 + m) * (2 + m + 1) / 2) = (2 + m) * (2 + m + 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (2 + m))
  have h3 : (m + 1) * (2 + m) + 2 * (2 + m) = (2 + m) * (2 + m + 1) := by ring
  have h4 : 2 ≤ (m + 1) * (2 + m) := by nlinarith
  omega

/-- Strong-induction worker: every balanced clustering tree of an `n`-vertex star has exact cost
`n * (n + 1) / 2 - 1`. -/
private lemma dcCost_balanced_of_isStar_aux (n : ℕ) :
    ∀ {V : Type*} [Fintype V] {G : SimpleGraph V},
      Fintype.card V = n → IsStar G →
      ∀ {T : BinTree V}, IsBalancedClusteringTree G T →
        dcCost G T = n * (n + 1) / 2 - 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hstar T hbal
    classical
    obtain ⟨c, rfl⟩ := isStar_iff.mp hstar
    have hTree := isTree_starGraph c
    cases T with
    | leaf v =>
      have hct := (isBalancedClusteringTree_iff.mp hbal).1
      have hn1 : n = 1 := by
        rw [← hcard, ← Finset.card_univ, ← hct.leafSet_eq_univ]
        simp
      subst hn1; simp
    | node L R =>
      obtain ⟨u, v, huv, _, _, _, TL, TR, hbalL, hbalR, hcost⟩ :=
        balanced_root_decomp hTree hbal
      rw [SimpleGraph.starGraph_adj] at huv
      have hstep : ∀ (x : V) (hxc : x ≠ c)
          (T1 : BinTree (edgeSide (SimpleGraph.starGraph c) c x : Set V))
          (T2 : BinTree (edgeSide (SimpleGraph.starGraph c) x c : Set V)),
          IsBalancedClusteringTree ((SimpleGraph.starGraph c).induce
            (edgeSide (SimpleGraph.starGraph c) c x : Set V)) T1 →
          IsBalancedClusteringTree ((SimpleGraph.starGraph c).induce
            (edgeSide (SimpleGraph.starGraph c) x c : Set V)) T2 →
          dcCost ((SimpleGraph.starGraph c).induce
            (edgeSide (SimpleGraph.starGraph c) c x : Set V)) T1 +
          dcCost ((SimpleGraph.starGraph c).induce
            (edgeSide (SimpleGraph.starGraph c) x c : Set V)) T2 =
            (n - 1) * n / 2 - 1 := by
        intro x hxc T1 T2 hT1 hT2
        obtain ⟨hsideC, hsideX⟩ := edgeSide_starGraph c x hxc
        have hn2 : 2 ≤ n := by
          rw [← hcard]
          exact Fintype.one_lt_card_iff.mpr ⟨c, x, hxc.symm⟩
        have hcardC : Fintype.card (edgeSide (SimpleGraph.starGraph c) c x : Set V) = n - 1 := by
          rw [card_coe_finset, hsideC, Finset.card_erase_of_mem (Finset.mem_univ x),
            Finset.card_univ, hcard]
        have hcardX : Fintype.card (edgeSide (SimpleGraph.starGraph c) x c : Set V) = 1 := by
          rw [card_coe_finset, hsideX, Finset.card_singleton]
        have hstarC : IsStar ((SimpleGraph.starGraph c).induce
            (edgeSide (SimpleGraph.starGraph c) c x : Set V)) := by
          rw [isStar_iff]
          refine ⟨⟨c, by rw [Finset.mem_coe, hsideC]; simp [hxc.symm]⟩, ?_⟩
          ext a b
          simp only [induce_adj, SimpleGraph.starGraph_adj, ne_eq, Subtype.ext_iff]
        have hstarX : IsStar ((SimpleGraph.starGraph c).induce
            (edgeSide (SimpleGraph.starGraph c) x c : Set V)) := by
          rw [isStar_iff]
          refine ⟨⟨x, by rw [Finset.mem_coe, hsideX]; exact Finset.mem_singleton_self x⟩, ?_⟩
          ext a b
          let va : V := a.1; have ha : va ∈ edgeSide (SimpleGraph.starGraph c) x c := a.2
          rw [hsideX, Finset.mem_singleton] at ha
          let vb : V := b.1; have hb : vb ∈ edgeSide (SimpleGraph.starGraph c) x c := b.2
          rw [hsideX, Finset.mem_singleton] at hb
          simp only [induce_adj, SimpleGraph.starGraph_adj, ne_eq, Subtype.ext_iff]
          change (¬ va = vb ∧ (va = c ∨ vb = c)) ↔ (¬ va = vb ∧ (va = x ∨ vb = x))
          rw [ha, hb]; simp
        have h1 := ih (n - 1) (by omega) hcardC hstarC hT1
        have h2 := ih 1 (by omega) hcardX hstarX hT2
        have hsub : (n - 1) * (n - 1 + 1) / 2 - 1 = (n - 1) * n / 2 - 1 := by
          have : n - 1 + 1 = n := by omega
          rw [this]
        omega
      rcases huv with ⟨hne', rfl | rfl⟩
      · have h2 := hstep v hne'.symm TL TR hbalL hbalR
        have hn2 : 2 ≤ n := by
          rw [← hcard]; exact Fintype.one_lt_card_iff.mpr ⟨u, v, hne'⟩
        have hst := star_cost_step hn2
        omega
      · have h2 := hstep u hne' TR TL hbalR hbalL
        have hn2 : 2 ≤ n := by
          rw [← hcard]; exact Fintype.one_lt_card_iff.mpr ⟨u, v, hne'⟩
        have hst := star_cost_step hn2
        omega

/-- Every balanced clustering tree of a star on `n` vertices has exact cost
`n * (n + 1) / 2 - 1`. -/
theorem dcCost_balanced_of_isStar {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hstar : IsStar G) {T : BinTree V} (hbal : IsBalancedClusteringTree G T) :
    dcCost G T = Fintype.card V * (Fintype.card V + 1) / 2 - 1 :=
  dcCost_balanced_of_isStar_aux (Fintype.card V) rfl hstar hbal

/-! ### Path Graphs: Tree Structure and Exact Balanced Cost -/

/-- The path graph `pathGraph m` is a tree for every `m ≥ 1`. -/
theorem pathGraph_isTree {m : ℕ} (hm : 1 ≤ m) : (SimpleGraph.pathGraph m).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hreach0 : ∀ i : Fin m, (SimpleGraph.pathGraph m).Reachable ⟨0, by omega⟩ i := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact Reachable.refl _
    | succ k ih =>
      have hadj : (SimpleGraph.pathGraph m).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
        simp [SimpleGraph.pathGraph_adj]
      exact (ih (by omega)).trans hadj.reachable
  have hconn : (SimpleGraph.pathGraph m).Connected :=
    { preconnected := fun u v => (hreach0 u).symm.trans (hreach0 v)
      nonempty := ⟨⟨0, by omega⟩⟩ }
  refine ⟨hconn, ?_⟩
  let f : Fin (m - 1) → Sym2 (Fin m) := fun t => s(⟨t.1, by omega⟩, ⟨t.1 + 1, by omega⟩)
  have hedge : (SimpleGraph.pathGraph m).edgeFinset = Finset.univ.image f := by
    ext e
    cases e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj,
        Finset.mem_image, Finset.mem_univ, true_and, f, Sym2.eq_iff, Fin.ext_iff]
      constructor
      · rintro (h | h)
        · exact ⟨⟨a.1, by omega⟩, Or.inl ⟨rfl, h⟩⟩
        · exact ⟨⟨b.1, by omega⟩, Or.inr ⟨rfl, h⟩⟩
      · rintro ⟨t, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega
  have hinj : Function.Injective f := by
    intro t1 t2 heq
    simp only [f, Sym2.eq_iff, Fin.ext_iff] at heq
    apply Fin.ext; omega
  rw [natCard_edgeSet_eq_card_edgeFinset, Nat.card_eq_fintype_card, hedge,
    Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  omega

/-- Edge sides for an edge `⟨i, _⟩ - ⟨i + 1, _⟩` of `pathGraph m`. -/
private lemma edgeSide_pathGraph {m i : ℕ} (hi : i + 1 < m) :
    edgeSide (SimpleGraph.pathGraph m) ⟨i, by omega⟩ ⟨i + 1, hi⟩ =
        Finset.univ.filter (fun x : Fin m => x.1 ≤ i) ∧
      edgeSide (SimpleGraph.pathGraph m) ⟨i + 1, hi⟩ ⟨i, by omega⟩ =
        Finset.univ.filter (fun x : Fin m => i + 1 ≤ x.1) := by
  classical
  set A : Finset (Fin m) := Finset.univ.filter (fun x : Fin m => x.1 ≤ i)
  set B : Finset (Fin m) := Finset.univ.filter (fun x : Fin m => i + 1 ≤ x.1)
  have hTree := pathGraph_isTree (m := m) (by omega)
  have hadj : (SimpleGraph.pathGraph m).Adj ⟨i, by omega⟩ ⟨i + 1, hi⟩ := by
    simp [SimpleGraph.pathGraph_adj]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB; omega
  have hcov : A ∪ B = Finset.univ := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  let φA : (SimpleGraph.pathGraph m).induce (A : Set (Fin m)) ≃g SimpleGraph.pathGraph (i + 1) :=
    { toFun := fun x => ⟨x.1.1, by
        have hx : x.1 ∈ A := x.2
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx; omega⟩
      invFun := fun y => ⟨⟨y.1, by omega⟩, by
        simp only [Finset.mem_coe, A, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩
      left_inv := fun _ => Subtype.ext (Fin.ext rfl)
      right_inv := fun _ => Fin.ext rfl
      map_rel_iff' := by intro a b; simp [SimpleGraph.pathGraph_adj] }
  let φB : (SimpleGraph.pathGraph m).induce (B : Set (Fin m)) ≃g
      SimpleGraph.pathGraph (m - (i + 1)) :=
    { toFun := fun x => ⟨x.1.1 - (i + 1), by
        have hx : x.1 ∈ B := x.2
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx; omega⟩
      invFun := fun y => ⟨⟨y.1 + (i + 1), by omega⟩, by
        simp only [Finset.mem_coe, B, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩
      left_inv := fun x => by
        apply Subtype.ext; apply Fin.ext
        have hx : x.1 ∈ B := x.2
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx; dsimp; omega
      right_inv := fun y => by apply Fin.ext; dsimp; omega
      map_rel_iff' := by
        intro a b
        have ha : a.1 ∈ B := a.2
        have hb : b.1 ∈ B := b.2
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        simp only [induce_adj, SimpleGraph.pathGraph_adj, Equiv.coe_fn_mk]
        omega }
  have hconnA : ((SimpleGraph.pathGraph m).induce (A : Set (Fin m))).Connected :=
    (φA.symm.isTree_iff.mp (pathGraph_isTree (by omega))).connected
  have hconnB : ((SimpleGraph.pathGraph m).induce (B : Set (Fin m))).Connected :=
    (φB.symm.isTree_iff.mp (pathGraph_isTree (by omega))).connected
  have h := edgeSide_eq_of_connected_partition hTree hdisj hcov hconnA hconnB
    (by simp [A]) (by simp [B]) hadj
  exact ⟨h.1.symm, h.2.symm⟩

/-- Isomorphism of the left side of edge `i - (i+1)` in `pathGraph m` with `pathGraph (i + 1)`. -/
private def pathLeftIso {m i : ℕ} (hi : i + 1 < m) :
    (SimpleGraph.pathGraph m).induce
      (edgeSide (SimpleGraph.pathGraph m) ⟨i, by omega⟩ ⟨i + 1, hi⟩ : Set (Fin m)) ≃g
      SimpleGraph.pathGraph (i + 1) :=
  { toFun := fun x => ⟨x.1.1, by
      let v : Fin m := x.1
      have hv : v ∈ edgeSide (SimpleGraph.pathGraph m) ⟨i, by omega⟩ ⟨i + 1, hi⟩ := x.2
      rw [(edgeSide_pathGraph hi).1, Finset.mem_filter] at hv
      omega⟩
    invFun := fun y => ⟨⟨y.1, by omega⟩, by
      rw [Finset.mem_coe, (edgeSide_pathGraph hi).1, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
    left_inv := fun _ => Subtype.ext (Fin.ext rfl)
    right_inv := fun _ => Fin.ext rfl
    map_rel_iff' := by intro a b; simp [SimpleGraph.pathGraph_adj] }

/-- Isomorphism of the right side of edge `i - (i+1)` in `pathGraph m` with
`pathGraph (m - (i + 1))`. -/
private def pathRightIso {m i : ℕ} (hi : i + 1 < m) :
    (SimpleGraph.pathGraph m).induce
      (edgeSide (SimpleGraph.pathGraph m) ⟨i + 1, hi⟩ ⟨i, by omega⟩ : Set (Fin m)) ≃g
      SimpleGraph.pathGraph (m - (i + 1)) :=
  { toFun := fun x => ⟨x.1.1 - (i + 1), by
      let v : Fin m := x.1
      have hv : v ∈ edgeSide (SimpleGraph.pathGraph m) ⟨i + 1, hi⟩ ⟨i, by omega⟩ := x.2
      rw [(edgeSide_pathGraph hi).2, Finset.mem_filter] at hv
      omega⟩
    invFun := fun y => ⟨⟨y.1 + (i + 1), by omega⟩, by
      rw [Finset.mem_coe, (edgeSide_pathGraph hi).2, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
    left_inv := fun x => by
      apply Subtype.ext; apply Fin.ext
      let v : Fin m := x.1
      have hv : v ∈ edgeSide (SimpleGraph.pathGraph m) ⟨i + 1, hi⟩ ⟨i, by omega⟩ := x.2
      rw [(edgeSide_pathGraph hi).2, Finset.mem_filter] at hv
      dsimp; omega
    right_inv := fun y => by apply Fin.ext; dsimp; omega
    map_rel_iff' := by
      intro a b
      let va : Fin m := a.1
      have ha : va ∈ edgeSide (SimpleGraph.pathGraph m) ⟨i + 1, hi⟩ ⟨i, by omega⟩ := a.2
      rw [(edgeSide_pathGraph hi).2, Finset.mem_filter] at ha
      let vb : Fin m := b.1
      have hb : vb ∈ edgeSide (SimpleGraph.pathGraph m) ⟨i + 1, hi⟩ ⟨i, by omega⟩ := b.2
      rw [(edgeSide_pathGraph hi).2, Finset.mem_filter] at hb
      simp only [induce_adj, SimpleGraph.pathGraph_adj, Equiv.coe_fn_mk]
      change (va.1 - (i + 1) + 1 = vb.1 - (i + 1) ∨ vb.1 - (i + 1) + 1 = va.1 - (i + 1)) ↔
        (va.1 + 1 = vb.1 ∨ vb.1 + 1 = va.1)
      omega }

/-- Cardinality of the left and right sides of edge `i - (i + 1)` in `pathGraph m`. -/
private lemma card_edgeSide_pathGraph {m i : ℕ} (hi : i + 1 < m) :
    (edgeSide (SimpleGraph.pathGraph m) ⟨i, by omega⟩ ⟨i + 1, hi⟩).card = i + 1 ∧
      (edgeSide (SimpleGraph.pathGraph m) ⟨i + 1, hi⟩ ⟨i, by omega⟩).card = m - (i + 1) := by
  constructor
  · have h := Fintype.card_congr (pathLeftIso hi).toEquiv
    simpa only [card_coe_finset, Fintype.card_fin] using h
  · have h := Fintype.card_congr (pathRightIso hi).toEquiv
    simpa only [card_coe_finset, Fintype.card_fin] using h

/-- Recursive cost of any balanced clustering tree on the path graph `P_m`. -/
private def balPathCost (m : ℕ) : ℕ :=
  if m ≤ 1 then 0 else m + balPathCost (m / 2) + balPathCost (m - m / 2)

private lemma balPathCost_le_one {m : ℕ} (hm : m ≤ 1) : balPathCost m = 0 := by
  unfold balPathCost; simp [hm]

private lemma balPathCost_ge_two {m : ℕ} (hm : 2 ≤ m) :
    balPathCost m = m + balPathCost (m / 2) + balPathCost (m - m / 2) := by
  conv_lhs => unfold balPathCost
  have : ¬ m ≤ 1 := by omega
  simp [this]

/-- Exact balanced clustering cost of `P_{2^j}` is `j * 2^j`. -/
private lemma balPathCost_two_pow (j : ℕ) : balPathCost (2 ^ j) = j * 2 ^ j := by
  induction j with
  | zero => simp [balPathCost_le_one]
  | succ j ih =>
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    have hge : 2 ≤ 2 ^ (j + 1) := by have : 1 ≤ 2 ^ j := Nat.one_le_two_pow; omega
    rw [balPathCost_ge_two hge]
    have hdiv : 2 ^ (j + 1) / 2 = 2 ^ j := by omega
    have hsub : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by omega
    rw [hdiv, hsub, ih, hpow]
    ring

/-- Exact balanced clustering cost of `P_{7 * 2^j}` is `(7 * j + 20) * 2^j`. -/
private lemma balPathCost_seven_mul_two_pow (j : ℕ) :
    balPathCost (7 * 2 ^ j) = (7 * j + 20) * 2 ^ j := by
  induction j with
  | zero =>
    have h1 : balPathCost 1 = 0 := balPathCost_le_one (by omega)
    have h2 : balPathCost 2 = 2 := by rw [balPathCost_ge_two (by omega)]; simp [h1]
    have h3 : balPathCost 3 = 5 := by rw [balPathCost_ge_two (by omega)]; simp [h1, h2]
    have h4 : balPathCost 4 = 8 := by rw [balPathCost_ge_two (by omega)]; simp [h2]
    have h7 : balPathCost 7 = 20 := by rw [balPathCost_ge_two (by omega)]; simp [h3, h4]
    simpa using h7
  | succ j ih =>
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    have hge : 2 ≤ 7 * 2 ^ (j + 1) := by have : 1 ≤ 2 ^ j := Nat.one_le_two_pow; omega
    rw [balPathCost_ge_two hge]
    have hdiv : 7 * 2 ^ (j + 1) / 2 = 7 * 2 ^ j := by omega
    have hsub : 7 * 2 ^ (j + 1) - 7 * 2 ^ j = 7 * 2 ^ j := by omega
    rw [hdiv, hsub, ih, hpow]
    ring

/-- Every balanced clustering tree of `pathGraph m` (`m ≥ 1`) has exact cost `balPathCost m`. -/
private lemma dcCost_balanced_pathGraph (m : ℕ) :
    1 ≤ m → ∀ {T : BinTree (Fin m)},
      IsBalancedClusteringTree (SimpleGraph.pathGraph m) T →
        dcCost (SimpleGraph.pathGraph m) T = balPathCost m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm T hbal
    classical
    cases T with
    | leaf v =>
      have hct := (isBalancedClusteringTree_iff.mp hbal).1
      have hm1 : m = 1 := by
        have hc := congrArg Finset.card hct.leafSet_eq_univ
        simpa [BinTree.leafSet_leaf] using hc.symm
      subst hm1; simp [balPathCost_le_one]
    | node L R =>
      have hTree := pathGraph_isTree hm
      obtain ⟨u, v, huv, hbal_uv, _, _, TL, TR, hbalL, hbalR, hcost⟩ :=
        balanced_root_decomp hTree hbal
      have hm2 : 2 ≤ m := by
        have hlt : 1 < m := by
          simpa using Fintype.one_lt_card_iff.mpr ⟨u, v, huv.ne⟩
        omega
      have hstep : ∀ (i : ℕ) (hi : i + 1 < m)
          (hbal_ab : IsBalancedEdge (SimpleGraph.pathGraph m) s(⟨i, by omega⟩, ⟨i + 1, hi⟩))
          (Ta : BinTree (edgeSide (SimpleGraph.pathGraph m)
            ⟨i, by omega⟩ ⟨i + 1, hi⟩ : Set (Fin m)))
          (Tb : BinTree (edgeSide (SimpleGraph.pathGraph m)
            ⟨i + 1, hi⟩ ⟨i, by omega⟩ : Set (Fin m))),
          IsBalancedClusteringTree ((SimpleGraph.pathGraph m).induce
            (edgeSide (SimpleGraph.pathGraph m) ⟨i, by omega⟩ ⟨i + 1, hi⟩ : Set (Fin m))) Ta →
          IsBalancedClusteringTree ((SimpleGraph.pathGraph m).induce
            (edgeSide (SimpleGraph.pathGraph m) ⟨i + 1, hi⟩ ⟨i, by omega⟩ : Set (Fin m))) Tb →
          dcCost ((SimpleGraph.pathGraph m).induce
            (edgeSide (SimpleGraph.pathGraph m) ⟨i, by omega⟩ ⟨i + 1, hi⟩ : Set (Fin m))) Ta +
          dcCost ((SimpleGraph.pathGraph m).induce
            (edgeSide (SimpleGraph.pathGraph m) ⟨i + 1, hi⟩ ⟨i, by omega⟩ : Set (Fin m))) Tb =
            balPathCost (m / 2) + balPathCost (m - m / 2) := by
        intro i hi hbal_ab Ta Tb hTa hTb
        have hmid_lt : (m / 2 - 1) + 1 < m := by omega
        have hmid_adj : (SimpleGraph.pathGraph m).Adj ⟨m / 2 - 1, by omega⟩ ⟨m / 2, by omega⟩ := by
          simp only [SimpleGraph.pathGraph_adj]; omega
        have hle := (isBalancedEdge_iff.mp hbal_ab).2
          s(⟨m / 2 - 1, by omega⟩, ⟨m / 2, by omega⟩) hmid_adj
        rw [cutMaxCompSize_eq_max_edgeSide hTree, cutMaxCompSize_eq_max_edgeSide hTree] at hle
        have hcards := card_edgeSide_pathGraph hi
        have hmid_cards := card_edgeSide_pathGraph hmid_lt
        have hmid_eq : (⟨(m / 2 - 1) + 1, hmid_lt⟩ : Fin m) = ⟨m / 2, by omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hmid_eq] at hmid_cards
        rw [hcards.1, hcards.2, hmid_cards.1, hmid_cards.2] at hle
        have hc_cases : i + 1 = m / 2 ∨ i + 1 = m - m / 2 := by omega
        have hTa' := (isBalancedClusteringTree_iso (pathLeftIso hi)).mpr hTa
        have hTb' := (isBalancedClusteringTree_iso (pathRightIso hi)).mpr hTb
        have hcostA := ih (i + 1) (by omega) (by omega) hTa'
        have hcostB := ih (m - (i + 1)) (by omega) (by omega) hTb'
        rw [dcCost_map_iso] at hcostA hcostB
        rw [hcostA, hcostB]
        rcases hc_cases with hc | hc
        · rw [hc]
        · have hsub : m - (i + 1) = m / 2 := by omega
          rw [hsub, hc, add_comm]
      rw [SimpleGraph.pathGraph_adj] at huv
      rw [hcost, Fintype.card_fin, balPathCost_ge_two hm2]
      rcases huv with h1 | h1
      · cases u with
        | mk ui hui =>
          have hi : ui + 1 < m := h1 ▸ v.2
          have hv_eq : v = ⟨ui + 1, hi⟩ := Fin.ext h1.symm
          subst hv_eq
          have hs := hstep ui hi hbal_uv TL TR hbalL hbalR; omega
      · cases v with
        | mk vi hvi =>
          have hi : vi + 1 < m := h1 ▸ u.2
          have hu_eq : u = ⟨vi + 1, hi⟩ := Fin.ext h1.symm
          subst hu_eq
          have hs := hstep vi hi (by rwa [Sym2.eq_swap]) TR TL hbalR hbalL; omega

/-- Optimal Dasgupta cost of `pathGraph (2 ^ k)` is at most `k * 2 ^ k`. -/
private lemma dcValue_pathGraph_two_pow_le (k : ℕ) :
    dcValue (SimpleGraph.pathGraph (2 ^ k)) ≤ k * 2 ^ k := by
  have hTree := pathGraph_isTree (m := 2 ^ k) Nat.one_le_two_pow
  obtain ⟨T, hbal⟩ := exists_isBalancedClusteringTree_of_isTree hTree
  calc dcValue (SimpleGraph.pathGraph (2 ^ k))
      ≤ dcCost (SimpleGraph.pathGraph (2 ^ k)) T :=
        dcValue_le (isBalancedClusteringTree_iff.mp hbal).1
    _ = balPathCost (2 ^ k) := dcCost_balanced_pathGraph (2 ^ k) Nat.one_le_two_pow hbal
    _ = k * 2 ^ k := balPathCost_two_pow k

/-! ### Generalized Broomstick Graphs `broomGraph p s` and `broomstick k` -/

/-- The broomstick graph `broomGraph p s` on `p + s` vertices: a path on `0, …, p - 1` joined
by `(p - 1, p)` to a star centered at `p` with leaves `p + 1, …, p + s - 1`. -/
def broomGraph (p s : ℕ) : SimpleGraph (Fin (p + s)) where
  Adj i j :=
    ((i.1 + 1 = j.1 ∧ j.1 ≤ p) ∨ (j.1 + 1 = i.1 ∧ i.1 ≤ p)) ∨
      ((i.1 = p ∧ p < j.1) ∨ (j.1 = p ∧ p < i.1))
  symm := ⟨fun _ _ h => by
    rcases h with (h | h) | (h | h)
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun _ h => by
    rcases h with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega⟩

/-- Adjacency characterization for `broomGraph`. -/
theorem broomGraph_adj {p s : ℕ} {i j : Fin (p + s)} :
    (broomGraph p s).Adj i j ↔
      ((i.1 + 1 = j.1 ∧ j.1 ≤ p) ∨ (j.1 + 1 = i.1 ∧ i.1 ≤ p)) ∨
        ((i.1 = p ∧ p < j.1) ∨ (j.1 = p ∧ p < i.1)) := Iff.rfl

/-- `broomGraph 0 s` (`s ≥ 1`) is a star centered at `0`. -/
private lemma broomGraph_zero_isStar {s : ℕ} (hs : 1 ≤ s) : IsStar (broomGraph 0 s) := by
  rw [isStar_iff]
  refine ⟨⟨0, by omega⟩, ?_⟩
  ext i j
  simp only [broomGraph_adj, SimpleGraph.starGraph_adj, Fin.ext_iff]
  omega

/-- `broomGraph 1 s` (`s ≥ 1`) is a star centered at `1`. -/
private lemma broomGraph_one_isStar {s : ℕ} (hs : 1 ≤ s) : IsStar (broomGraph 1 s) := by
  rw [isStar_iff]
  refine ⟨⟨1, by omega⟩, ?_⟩
  ext i j
  simp only [broomGraph_adj, SimpleGraph.starGraph_adj, Fin.ext_iff]
  omega

/-- `broomGraph p s` is a tree for every `s ≥ 1`. -/
theorem broomGraph_isTree {p s : ℕ} (hs : 1 ≤ s) : (broomGraph p s).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hreachP : ∀ i : Fin (p + s), (broomGraph p s).Reachable i ⟨p, by omega⟩ := by
    intro i
    by_cases hle : i.1 ≤ p
    · suffices ∀ d : ℕ, ∀ j : Fin (p + s), j.1 ≤ p → p - j.1 = d →
          (broomGraph p s).Reachable j ⟨p, by omega⟩ from this (p - i.1) i hle rfl
      intro d
      induction d with
      | zero =>
        intro j hj h0
        have heq : j = ⟨p, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]
      | succ d ih =>
        intro j hj hd
        have hadj : (broomGraph p s).Adj j ⟨j.1 + 1, by omega⟩ := by
          rw [broomGraph_adj]; left; left; dsimp; omega
        exact hadj.reachable.trans (ih ⟨j.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega))
    · have hadj : (broomGraph p s).Adj i ⟨p, by omega⟩ := by
        rw [broomGraph_adj]; right; right; dsimp; omega
      exact hadj.reachable
  have hconn : (broomGraph p s).Connected :=
    { preconnected := fun u v => (hreachP u).trans (hreachP v).symm
      nonempty := ⟨⟨p, by omega⟩⟩ }
  refine ⟨hconn, ?_⟩
  let f : Fin (p + s) → Sym2 (Fin (p + s)) := fun x =>
    if h : x.1 < p then s(x, ⟨x.1 + 1, by omega⟩) else s(⟨p, by omega⟩, x)
  have hedge : (broomGraph p s).edgeFinset = (Finset.univ.erase ⟨p, by omega⟩).image f := by
    ext e
    cases e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, broomGraph_adj,
        Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩))
        · refine ⟨a, by simp [Fin.ext_iff]; omega, ?_⟩
          simp only [f, show a.1 < p by omega, ↓reduceDIte, Sym2.eq_iff]
          exact Or.inl ⟨trivial, Fin.ext h1⟩
        · refine ⟨b, by simp [Fin.ext_iff]; omega, ?_⟩
          simp only [f, show b.1 < p by omega, ↓reduceDIte, Sym2.eq_iff]
          exact Or.inr ⟨trivial, Fin.ext h1⟩
        · refine ⟨b, by simp [Fin.ext_iff]; omega, ?_⟩
          simp only [f, show ¬ b.1 < p by omega, ↓reduceDIte, Sym2.eq_iff]
          exact Or.inl ⟨Fin.ext h1.symm, trivial⟩
        · refine ⟨a, by simp [Fin.ext_iff]; omega, ?_⟩
          simp only [f, show ¬ a.1 < p by omega, ↓reduceDIte, Sym2.eq_iff]
          exact Or.inr ⟨Fin.ext h1.symm, trivial⟩
      · rintro ⟨x, hx, hfx⟩
        have hxp : x.1 ≠ p := fun h => hx (Fin.ext h)
        by_cases hlt : x.1 < p
        · simp only [f, hlt, ↓reduceDIte, Sym2.eq_iff, Fin.ext_iff] at hfx
          rcases hfx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        · simp only [f, hlt, ↓reduceDIte, Sym2.eq_iff, Fin.ext_iff] at hfx
          rcases hfx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hinj :
      Set.InjOn f (Finset.univ.erase (⟨p, by omega⟩ : Fin (p + s)) : Set (Fin (p + s))) := by
    intro x hx y hy heq
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hx hy
    have hxp : x.1 ≠ p := fun h => hx (Fin.ext h)
    have hyp : y.1 ≠ p := fun h => hy (Fin.ext h)
    by_cases h1 : x.1 < p <;> by_cases h2 : y.1 < p
    · simp only [f, h1, h2, ↓reduceDIte, Sym2.eq_iff, Fin.ext_iff] at heq
      apply Fin.ext; omega
    · simp only [f, h1, h2, ↓reduceDIte, Sym2.eq_iff, Fin.ext_iff] at heq
      apply Fin.ext; omega
    · simp only [f, h1, h2, ↓reduceDIte, Sym2.eq_iff, Fin.ext_iff] at heq
      apply Fin.ext; omega
    · simp only [f, h1, h2, ↓reduceDIte, Sym2.eq_iff, Fin.ext_iff] at heq
      apply Fin.ext; omega
  rw [natCard_edgeSet_eq_card_edgeFinset, Nat.card_eq_fintype_card, hedge,
    Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
  omega

/-- Edge sides for a path/bridge edge `⟨i, _⟩ - ⟨i + 1, _⟩` (`i < p`) in `broomGraph p s`. -/
private lemma edgeSide_broomGraph_path {p s i : ℕ} (hs : 1 ≤ s) (hi : i < p) :
    edgeSide (broomGraph p s) ⟨i, by omega⟩ ⟨i + 1, by omega⟩ =
        Finset.univ.filter (fun x : Fin (p + s) => x.1 ≤ i) ∧
      edgeSide (broomGraph p s) ⟨i + 1, by omega⟩ ⟨i, by omega⟩ =
        Finset.univ.filter (fun x : Fin (p + s) => i + 1 ≤ x.1) := by
  classical
  set A : Finset (Fin (p + s)) := Finset.univ.filter (fun x : Fin (p + s) => x.1 ≤ i)
  set B : Finset (Fin (p + s)) := Finset.univ.filter (fun x : Fin (p + s) => i + 1 ≤ x.1)
  have hTree := broomGraph_isTree (p := p) hs
  have hadj : (broomGraph p s).Adj ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := by
    rw [broomGraph_adj]; dsimp; omega
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB; omega
  have hcov : A ∪ B = Finset.univ := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  let φA : (broomGraph p s).induce (A : Set (Fin (p + s))) ≃g SimpleGraph.pathGraph (i + 1) :=
    { toFun := fun x => ⟨x.1.1, by
        have hx : x.1 ∈ A := x.2
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx; omega⟩
      invFun := fun y => ⟨⟨y.1, by omega⟩, by
        simp only [Finset.mem_coe, A, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩
      left_inv := fun _ => Subtype.ext (Fin.ext rfl)
      right_inv := fun _ => Fin.ext rfl
      map_rel_iff' := by
        intro a b
        have ha : a.1 ∈ A := a.2; have hb : b.1 ∈ A := b.2
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        simp only [induce_adj, broomGraph_adj, SimpleGraph.pathGraph_adj, Equiv.coe_fn_mk]
        omega }
  let φB : (broomGraph p s).induce (B : Set (Fin (p + s))) ≃g broomGraph (p - (i + 1)) s :=
    { toFun := fun x => ⟨x.1.1 - (i + 1), by
        have hx : x.1 ∈ B := x.2
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx; omega⟩
      invFun := fun y => ⟨⟨y.1 + (i + 1), by omega⟩, by
        simp only [Finset.mem_coe, B, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩
      left_inv := fun x => by
        apply Subtype.ext; apply Fin.ext
        have hx : x.1 ∈ B := x.2
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx; dsimp; omega
      right_inv := fun y => by apply Fin.ext; dsimp; omega
      map_rel_iff' := by
        intro a b
        have ha : a.1 ∈ B := a.2; have hb : b.1 ∈ B := b.2
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        simp only [induce_adj, broomGraph_adj, Equiv.coe_fn_mk]
        omega }
  have hconnA : ((broomGraph p s).induce (A : Set (Fin (p + s)))).Connected :=
    (φA.symm.isTree_iff.mp (pathGraph_isTree (by omega))).connected
  have hconnB : ((broomGraph p s).induce (B : Set (Fin (p + s)))).Connected :=
    (φB.symm.isTree_iff.mp (broomGraph_isTree hs)).connected
  have h := edgeSide_eq_of_connected_partition hTree hdisj hcov hconnA hconnB
    (by simp [A]) (by simp [B]) hadj
  exact ⟨h.1.symm, h.2.symm⟩

/-- Left induced isomorphism for a path/bridge edge `i - (i + 1)` in `broomGraph p s`. -/
private def broomPathLeftIso {p s i : ℕ} (hs : 1 ≤ s) (hi : i < p) :
    (broomGraph p s).induce
      (edgeSide (broomGraph p s) ⟨i, by omega⟩ ⟨i + 1, by omega⟩ : Set (Fin (p + s))) ≃g
      SimpleGraph.pathGraph (i + 1) :=
  { toFun := fun x => ⟨x.1.1, by
      let v : Fin (p + s) := x.1
      have hv : v ∈ edgeSide (broomGraph p s) ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := x.2
      rw [(edgeSide_broomGraph_path hs hi).1, Finset.mem_filter] at hv
      omega⟩
    invFun := fun y => ⟨⟨y.1, by omega⟩, by
      rw [Finset.mem_coe, (edgeSide_broomGraph_path hs hi).1, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
    left_inv := fun _ => Subtype.ext (Fin.ext rfl)
    right_inv := fun _ => Fin.ext rfl
    map_rel_iff' := by
      intro a b
      let va : Fin (p + s) := a.1
      have ha : va ∈ edgeSide (broomGraph p s) ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := a.2
      rw [(edgeSide_broomGraph_path hs hi).1, Finset.mem_filter] at ha
      let vb : Fin (p + s) := b.1
      have hb : vb ∈ edgeSide (broomGraph p s) ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := b.2
      rw [(edgeSide_broomGraph_path hs hi).1, Finset.mem_filter] at hb
      simp only [induce_adj, broomGraph_adj, SimpleGraph.pathGraph_adj, Equiv.coe_fn_mk]
      change (va.1 + 1 = vb.1 ∨ vb.1 + 1 = va.1) ↔
        (((va.1 + 1 = vb.1 ∧ vb.1 ≤ p) ∨ (vb.1 + 1 = va.1 ∧ va.1 ≤ p)) ∨
          ((va.1 = p ∧ p < vb.1) ∨ (vb.1 = p ∧ p < va.1)))
      omega }

/-- Right induced isomorphism for a path/bridge edge `i - (i + 1)` in `broomGraph p s`. -/
private def broomPathRightIso {p s i : ℕ} (hs : 1 ≤ s) (hi : i < p) :
    (broomGraph p s).induce
      (edgeSide (broomGraph p s) ⟨i + 1, by omega⟩ ⟨i, by omega⟩ : Set (Fin (p + s))) ≃g
      broomGraph (p - (i + 1)) s :=
  { toFun := fun x => ⟨x.1.1 - (i + 1), by
      let v : Fin (p + s) := x.1
      have hv : v ∈ edgeSide (broomGraph p s) ⟨i + 1, by omega⟩ ⟨i, by omega⟩ := x.2
      rw [(edgeSide_broomGraph_path hs hi).2, Finset.mem_filter] at hv
      omega⟩
    invFun := fun y => ⟨⟨y.1 + (i + 1), by omega⟩, by
      rw [Finset.mem_coe, (edgeSide_broomGraph_path hs hi).2, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
    left_inv := fun x => by
      apply Subtype.ext; apply Fin.ext
      let v : Fin (p + s) := x.1
      have hv : v ∈ edgeSide (broomGraph p s) ⟨i + 1, by omega⟩ ⟨i, by omega⟩ := x.2
      rw [(edgeSide_broomGraph_path hs hi).2, Finset.mem_filter] at hv
      dsimp; omega
    right_inv := fun y => by apply Fin.ext; dsimp; omega
    map_rel_iff' := by
      intro a b
      let va : Fin (p + s) := a.1
      have ha : va ∈ edgeSide (broomGraph p s) ⟨i + 1, by omega⟩ ⟨i, by omega⟩ := a.2
      rw [(edgeSide_broomGraph_path hs hi).2, Finset.mem_filter] at ha
      let vb : Fin (p + s) := b.1
      have hb : vb ∈ edgeSide (broomGraph p s) ⟨i + 1, by omega⟩ ⟨i, by omega⟩ := b.2
      rw [(edgeSide_broomGraph_path hs hi).2, Finset.mem_filter] at hb
      simp only [induce_adj, broomGraph_adj, Equiv.coe_fn_mk]
      change (((va.1 - (i + 1) + 1 = vb.1 - (i + 1) ∧ vb.1 - (i + 1) ≤ p - (i + 1)) ∨
          (vb.1 - (i + 1) + 1 = va.1 - (i + 1) ∧ va.1 - (i + 1) ≤ p - (i + 1))) ∨
          ((va.1 - (i + 1) = p - (i + 1) ∧ p - (i + 1) < vb.1 - (i + 1)) ∨
          (vb.1 - (i + 1) = p - (i + 1) ∧ p - (i + 1) < va.1 - (i + 1)))) ↔
        (((va.1 + 1 = vb.1 ∧ vb.1 ≤ p) ∨ (vb.1 + 1 = va.1 ∧ va.1 ≤ p)) ∨
          ((va.1 = p ∧ p < vb.1) ∨ (vb.1 = p ∧ p < va.1)))
      omega }

/-- Cardinalities of the two sides of a path/bridge edge `i - (i + 1)` in `broomGraph p s`. -/
private lemma card_edgeSide_broomGraph_path {p s i : ℕ} (hs : 1 ≤ s) (hi : i < p) :
    (edgeSide (broomGraph p s) ⟨i, by omega⟩ ⟨i + 1, by omega⟩).card = i + 1 ∧
      (edgeSide (broomGraph p s) ⟨i + 1, by omega⟩ ⟨i, by omega⟩).card = p + s - (i + 1) := by
  constructor
  · have h := Fintype.card_congr (broomPathLeftIso hs hi).toEquiv
    simpa only [card_coe_finset, Fintype.card_fin] using h
  · have h := Fintype.card_congr (broomPathRightIso hs hi).toEquiv
    simp only [card_coe_finset, Fintype.card_fin] at h
    omega

/-- Edge sides for a star-leaf edge `⟨p, _⟩ - ⟨j, _⟩` (`p < j < p + s`) in `broomGraph p s`. -/
private lemma edgeSide_broomGraph_leaf {p s j : ℕ} (hj1 : p < j) (hj2 : j < p + s) :
    edgeSide (broomGraph p s) ⟨p, by omega⟩ ⟨j, hj2⟩ = Finset.univ.erase ⟨j, hj2⟩ ∧
      edgeSide (broomGraph p s) ⟨j, hj2⟩ ⟨p, by omega⟩ = {⟨j, hj2⟩} := by
  classical
  have hs : 1 ≤ s := by omega
  have hTree := broomGraph_isTree (p := p) hs
  have hadj : (broomGraph p s).Adj ⟨p, by omega⟩ ⟨j, hj2⟩ := by
    rw [broomGraph_adj]; dsimp; omega
  let A : Finset (Fin (p + s)) := Finset.univ.erase ⟨j, hj2⟩
  let B : Finset (Fin (p + s)) := {⟨j, hj2⟩}
  have hdisj : Disjoint A B := by simp [A, B]
  have hcov : A ∪ B = Finset.univ := by ext x; simp [A, B]
  have hpA : (⟨p, by omega⟩ : Fin (p + s)) ∈ A := by simp [A, Fin.ext_iff]; omega
  have hconnA : ((broomGraph p s).induce (A : Set (Fin (p + s)))).Connected := by
    have hreachP : ∀ x : (A : Set (Fin (p + s))),
        ((broomGraph p s).induce (A : Set (Fin (p + s)))).Reachable x ⟨⟨p, by omega⟩, hpA⟩ := by
      intro x
      by_cases hle : x.1.1 ≤ p
      · suffices ∀ d : ℕ, ∀ y : (A : Set (Fin (p + s))), y.1.1 ≤ p → p - y.1.1 = d →
            ((broomGraph p s).induce (A : Set (Fin (p + s)))).Reachable y
              ⟨⟨p, by omega⟩, hpA⟩ from this (p - x.1.1) x hle rfl
        intro d
        induction d with
        | zero =>
          intro y hy h0
          have heq : y = ⟨⟨p, by omega⟩, hpA⟩ := Subtype.ext (Fin.ext (by dsimp; omega))
          rw [heq]
        | succ d ih =>
          intro y hy hd
          have hy'A : (⟨y.1.1 + 1, by omega⟩ : Fin (p + s)) ∈ A := by
            simp [A, Fin.ext_iff]; omega
          have hstep : ((broomGraph p s).induce (A : Set (Fin (p + s)))).Adj y
              ⟨⟨y.1.1 + 1, by omega⟩, hy'A⟩ := by
            change (broomGraph p s).Adj y.1 ⟨y.1.1 + 1, by omega⟩
            rw [broomGraph_adj]; dsimp; omega
          exact hstep.reachable.trans
            (ih ⟨⟨y.1.1 + 1, by omega⟩, hy'A⟩ (by dsimp; omega) (by dsimp; omega))
      · have hstep : ((broomGraph p s).induce (A : Set (Fin (p + s)))).Adj x
            ⟨⟨p, by omega⟩, hpA⟩ := by
          change (broomGraph p s).Adj x.1 ⟨p, by omega⟩
          rw [broomGraph_adj]; dsimp; omega
        exact hstep.reachable
    exact { preconnected := fun a b => (hreachP a).trans (hreachP b).symm
            nonempty := ⟨⟨⟨p, by omega⟩, hpA⟩⟩ }
  have hconnB : ((broomGraph p s).induce (B : Set (Fin (p + s)))).Connected := by
    refine { preconnected := fun a b => ?_, nonempty := ⟨⟨⟨j, hj2⟩, Finset.mem_singleton_self _⟩⟩ }
    have ha : a.1 = ⟨j, hj2⟩ := Finset.mem_singleton.mp a.2
    have hb : b.1 = ⟨j, hj2⟩ := Finset.mem_singleton.mp b.2
    have heq : a = b := Subtype.ext (ha.trans hb.symm)
    rw [heq]
  have h := edgeSide_eq_of_connected_partition hTree hdisj hcov hconnA hconnB hpA
    (Finset.mem_singleton_self _) hadj
  exact ⟨h.1.symm, h.2.symm⟩

/-- `cutMaxCompSize` of any star-leaf edge `⟨p, _⟩ - ⟨j, _⟩` in `broomGraph p s` is `p + s - 1`. -/
private lemma cutMaxCompSize_broomGraph_leaf {p s j : ℕ} (hj1 : p < j) (hj2 : j < p + s) :
    cutMaxCompSize (broomGraph p s) s(⟨p, by omega⟩, ⟨j, hj2⟩) = p + s - 1 := by
  have hs : 1 ≤ s := by omega
  rw [cutMaxCompSize_eq_max_edgeSide (broomGraph_isTree hs),
    (edgeSide_broomGraph_leaf hj1 hj2).1, (edgeSide_broomGraph_leaf hj1 hj2).2,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_singleton]
  omega

/-- Cast isomorphism `pathGraph a ≃g pathGraph b` along an equality `a = b`. -/
private def pathGraphCastIso {a b : ℕ} (h : a = b) :
    SimpleGraph.pathGraph a ≃g SimpleGraph.pathGraph b :=
  { toFun := fun x => ⟨x.1, by omega⟩
    invFun := fun y => ⟨y.1, by omega⟩
    left_inv := fun _ => Fin.ext rfl
    right_inv := fun _ => Fin.ext rfl
    map_rel_iff' := by intro x y; simp [SimpleGraph.pathGraph_adj] }

/-- Cast isomorphism `broomGraph p₁ s₁ ≃g broomGraph p₂ s₂` along `p₁ = p₂` and `s₁ = s₂`. -/
private def broomGraphCastIso {p₁ s₁ p₂ s₂ : ℕ} (hp : p₁ = p₂) (hs : s₁ = s₂) :
    broomGraph p₁ s₁ ≃g broomGraph p₂ s₂ :=
  { toFun := fun x => ⟨x.1, by omega⟩
    invFun := fun y => ⟨y.1, by omega⟩
    left_inv := fun _ => Fin.ext rfl
    right_inv := fun _ => Fin.ext rfl
    map_rel_iff' := by
      intro x y
      simp only [broomGraph_adj, hp, Equiv.coe_fn_mk] }

/-- Exact balanced clustering cost of `broomGraph m (6 * m)` for `m = 2 ^ j`. -/
private lemma dcCost_balanced_rightHalf {j : ℕ} {T : BinTree (Fin (2 ^ j + 6 * 2 ^ j))}
    (hbal : IsBalancedClusteringTree (broomGraph (2 ^ j) (6 * 2 ^ j)) T) :
    dcCost (broomGraph (2 ^ j) (6 * 2 ^ j)) T =
      j * 2 ^ j + 18 * (2 ^ j) ^ 2 + 10 * 2 ^ j - 1 := by
  by_cases hj0 : j = 0
  · subst hj0
    have hstar : IsStar (broomGraph 1 6) := broomGraph_one_isStar (by omega)
    have hcost := dcCost_balanced_of_isStar hstar hbal
    simpa using hcost
  · let m := 2 ^ j
    have hm_pos : 1 ≤ m := Nat.one_le_two_pow
    have hm2 : 2 ≤ m := by
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have : 1 ≤ 2 ^ j' := Nat.one_le_two_pow
      simp only [m, pow_succ]; omega
    have hTree := broomGraph_isTree (p := m) (s := 6 * m) (by omega)
    cases T with
    | leaf v =>
      have hct := (isBalancedClusteringTree_iff.mp hbal).1
      have hc := congrArg Finset.card hct.leafSet_eq_univ
      simp only [BinTree.leafSet_leaf, Finset.card_singleton, Finset.card_univ,
        Fintype.card_fin] at hc
      omega
    | node L R =>
      let u0 : Fin (m + 6 * m) := ⟨m - 1, by omega⟩
      let v0 : Fin (m + 6 * m) := ⟨m, by omega⟩
      obtain ⟨u, v, huv, hbal_uv, _, _, TL, TR, hbalL, hbalR, hcost⟩ :=
        balanced_root_decomp hTree hbal
      have hbridge_adj : (broomGraph m (6 * m)).Adj u0 v0 := by
        rw [broomGraph_adj]; dsimp [u0, v0]; omega
      have hbridge_cut : cutMaxCompSize (broomGraph m (6 * m)) s(u0, v0) = 6 * m := by
        rw [cutMaxCompSize_eq_max_edgeSide hTree]
        have hc := card_edgeSide_broomGraph_path (p := m) (s := 6 * m) (i := m - 1)
          (by omega) (by omega)
        have hmeq : (⟨m - 1 + 1, by omega⟩ : Fin (m + 6 * m)) = v0 :=
          Fin.ext (by dsimp [v0]; omega)
        rw [hmeq] at hc
        change max (edgeSide (broomGraph m (6 * m)) ⟨m - 1, _⟩ v0).card
          (edgeSide (broomGraph m (6 * m)) v0 ⟨m - 1, _⟩).card = 6 * m
        rw [hc.1, hc.2]; omega
      have hle := (isBalancedEdge_iff.mp hbal_uv).2 s(u0, v0) hbridge_adj
      rw [hbridge_cut] at hle
      have huniq : s(u, v) = s(u0, v0) := by
        have hadj := broomGraph_adj.mp huv
        rcases hadj with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have heq_e : s(u, v) = s(⟨u.1, by omega⟩, ⟨u.1 + 1, by omega⟩) := by
            congr 1; exact Fin.ext (by dsimp; omega)
          have hcut_uv : cutMaxCompSize (broomGraph m (6 * m)) s(u, v) =
              max (u.1 + 1) (m + 6 * m - (u.1 + 1)) := by
            rw [heq_e, cutMaxCompSize_eq_max_edgeSide hTree]
            have hc := card_edgeSide_broomGraph_path (p := m) (s := 6 * m) (i := u.1)
              (by omega) (by omega)
            rw [hc.1, hc.2]
          rw [hcut_uv] at hle
          congr 1 <;> apply Fin.ext <;> dsimp [u0, v0] <;> omega
        · have heq_e : s(u, v) = s(⟨v.1, by omega⟩, ⟨v.1 + 1, by omega⟩) := by
            rw [Sym2.eq_swap]; congr 1; exact Fin.ext (by dsimp; omega)
          have hcut_uv : cutMaxCompSize (broomGraph m (6 * m)) s(u, v) =
              max (v.1 + 1) (m + 6 * m - (v.1 + 1)) := by
            rw [heq_e, cutMaxCompSize_eq_max_edgeSide hTree]
            have hc := card_edgeSide_broomGraph_path (p := m) (s := 6 * m) (i := v.1)
              (by omega) (by omega)
            rw [hc.1, hc.2]
          rw [hcut_uv] at hle
          rw [Sym2.eq_swap]; congr 1 <;> apply Fin.ext <;> dsimp [u0, v0] <;> omega
        · have heq_e : s(u, v) = s(⟨m, by omega⟩, ⟨v.1, v.2⟩) := by
            congr 1; exact Fin.ext (by dsimp; omega)
          rw [heq_e, cutMaxCompSize_broomGraph_leaf h2 v.2] at hle
          omega
        · have heq_e : s(u, v) = s(⟨m, by omega⟩, ⟨u.1, u.2⟩) := by
            rw [Sym2.eq_swap]; congr 1; exact Fin.ext (by dsimp; omega)
          rw [heq_e, cutMaxCompSize_broomGraph_leaf h2 u.2] at hle
          omega
      have hpair : ∀ (T1 : BinTree (edgeSide (broomGraph m (6 * m)) u0 v0 : Set (Fin (m + 6 * m))))
          (T2 : BinTree (edgeSide (broomGraph m (6 * m)) v0 u0 : Set (Fin (m + 6 * m)))),
          IsBalancedClusteringTree ((broomGraph m (6 * m)).induce
            (edgeSide (broomGraph m (6 * m)) u0 v0 : Set _)) T1 →
          IsBalancedClusteringTree ((broomGraph m (6 * m)).induce
            (edgeSide (broomGraph m (6 * m)) v0 u0 : Set _)) T2 →
          dcCost ((broomGraph m (6 * m)).induce
            (edgeSide (broomGraph m (6 * m)) u0 v0 : Set _)) T1 +
          dcCost ((broomGraph m (6 * m)).induce
            (edgeSide (broomGraph m (6 * m)) v0 u0 : Set _)) T2 =
            j * m + 18 * m ^ 2 + 3 * m - 1 := by
        intro T1 T2 hT1 hT2
        have hmeq : (⟨m - 1 + 1, by omega⟩ : Fin (m + 6 * m)) = v0 :=
          Fin.ext (by dsimp [v0]; omega)
        let φL0 := broomPathLeftIso (p := m) (s := 6 * m) (i := m - 1) (by omega) (by omega)
        let φR0 := broomPathRightIso (p := m) (s := 6 * m) (i := m - 1) (by omega) (by omega)
        have hL_iso0 : (broomGraph m (6 * m)).induce
            (edgeSide (broomGraph m (6 * m)) u0 v0 : Set _) ≃g
            SimpleGraph.pathGraph (m - 1 + 1) := by
          change (broomGraph m (6 * m)).induce
            (edgeSide (broomGraph m (6 * m)) ⟨m - 1, _⟩ v0 : Set _) ≃g _
          rw [← hmeq]; exact φL0
        have hL_iso : (broomGraph m (6 * m)).induce
            (edgeSide (broomGraph m (6 * m)) u0 v0 : Set _) ≃g
            SimpleGraph.pathGraph m :=
          hL_iso0.trans (pathGraphCastIso (by omega))
        have hR_iso0 : (broomGraph m (6 * m)).induce
            (edgeSide (broomGraph m (6 * m)) v0 u0 : Set _) ≃g
            broomGraph (m - (m - 1 + 1)) (6 * m) := by
          change (broomGraph m (6 * m)).induce
            (edgeSide (broomGraph m (6 * m)) v0 ⟨m - 1, _⟩ : Set _) ≃g _
          rw [← hmeq]; exact φR0
        have hR_iso : (broomGraph m (6 * m)).induce
            (edgeSide (broomGraph m (6 * m)) v0 u0 : Set _) ≃g
            broomGraph 0 (6 * m) :=
          hR_iso0.trans (broomGraphCastIso (by omega) rfl)
        have h1 := dcCost_balanced_pathGraph m hm_pos
          ((isBalancedClusteringTree_iso hL_iso).mpr hT1)
        rw [dcCost_map_iso, balPathCost_two_pow] at h1
        change dcCost _ T1 = j * m at h1
        have h2 := dcCost_balanced_of_isStar (broomGraph_zero_isStar (s := 6 * m) (by omega))
          ((isBalancedClusteringTree_iso hR_iso).mpr hT2)
        rw [dcCost_map_iso, Fintype.card_fin] at h2
        have hstar_val : (0 + 6 * m) * (0 + 6 * m + 1) / 2 = 18 * m ^ 2 + 3 * m := by
          have : (0 + 6 * m) * (0 + 6 * m + 1) = 2 * (18 * m ^ 2 + 3 * m) := by ring
          rw [this, Nat.mul_div_right _ (by omega)]
        rw [hstar_val] at h2
        have hpos : 1 ≤ 18 * m ^ 2 + 3 * m := by nlinarith
        omega
      rw [Sym2.eq_iff] at huniq
      rw [hcost, Fintype.card_fin]
      change m + 6 * m + _ + _ = j * m + 18 * m ^ 2 + 10 * m - 1
      have hpos : 1 ≤ j * m + 18 * m ^ 2 + 3 * m := by nlinarith
      rcases huniq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hp := hpair TL TR hbalL hbalR; omega
      · have hp := hpair TR TL hbalR hbalL; omega

/-- The `k`-th broomstick graph `B_k` (`main.tex:698`): a path on `2^k` vertices joined to a star
on `3 * 2^(k - 2)` vertices (`7 * 2^(k - 2)` vertices for `k ≥ 2`). -/
def broomstick (k : ℕ) : SimpleGraph (Fin (2 ^ k + 3 * 2 ^ (k - 2))) :=
  broomGraph (2 ^ k) (3 * 2 ^ (k - 2))

/-- For every `k`, `broomstick k` is a tree. -/
theorem broomstick_isTree (k : ℕ) : (broomstick k).IsTree :=
  broomGraph_isTree (by have : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow; omega)

/-- For `k ≥ 3`, `broomstick k` is a caterpillar (a tree whose spine-tree is a path). -/
theorem broomstick_isCaterpillar {k : ℕ} (hk : 3 ≤ k) : IsCaterpillar (broomstick k) := by
  classical
  rw [isCaterpillar_iff]
  refine ⟨broomstick_isTree k, ?_⟩
  have hp8 : 8 ≤ 2 ^ k := by
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    simpa using this
  have hs6 : 6 ≤ 3 * 2 ^ (k - 2) := by
    have : 2 ^ 1 ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hspine_mem : ∀ x : Fin (2 ^ k + 3 * 2 ^ (k - 2)),
      x ∈ spineVertices (broomstick k) ↔ 1 ≤ x.1 ∧ x.1 ≤ 2 ^ k := by
    intro x
    rw [mem_spineVertices_iff, mem_treeLeaves_iff]
    constructor
    · intro hdeg
      by_contra hnot
      have hcases : x.1 = 0 ∨ 2 ^ k < x.1 := by omega
      apply hdeg
      rcases hcases with hx0 | hxp
      · have hnf : (broomstick k).neighborFinset x = {⟨1, by omega⟩} := by
          ext y
          rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, broomstick, broomGraph_adj,
            Fin.ext_iff]
          dsimp; omega
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_singleton]
      · have hnf : (broomstick k).neighborFinset x = {⟨2 ^ k, by omega⟩} := by
          ext y
          rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, broomstick, broomGraph_adj,
            Fin.ext_iff]
          dsimp; omega
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_singleton]
    · rintro ⟨hx1, hxp⟩
      have hge2 : 2 ≤ (broomstick k).degree x := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        by_cases hlt : x.1 < 2 ^ k
        · have hsub : ({⟨x.1 - 1, by omega⟩, ⟨x.1 + 1, by omega⟩} :
              Finset (Fin (2 ^ k + 3 * 2 ^ (k - 2)))) ⊆ (broomstick k).neighborFinset x := by
            intro y hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rw [SimpleGraph.mem_neighborFinset, broomstick, broomGraph_adj]
            rcases hy with rfl | rfl <;> dsimp <;> omega
          have hpair : ({⟨x.1 - 1, by omega⟩, ⟨x.1 + 1, by omega⟩} :
              Finset (Fin (2 ^ k + 3 * 2 ^ (k - 2)))).card = 2 := by
            rw [Finset.card_pair]; intro h; have := congrArg Fin.val h; dsimp at this; omega
          linarith [Finset.card_le_card hsub]
        · have hxp' : x.1 = 2 ^ k := by omega
          have hsub : ({⟨2 ^ k - 1, by omega⟩, ⟨2 ^ k + 1, by omega⟩} :
              Finset (Fin (2 ^ k + 3 * 2 ^ (k - 2)))) ⊆ (broomstick k).neighborFinset x := by
            intro y hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rw [SimpleGraph.mem_neighborFinset, broomstick, broomGraph_adj]
            rcases hy with rfl | rfl <;> dsimp <;> omega
          have hpair : ({⟨2 ^ k - 1, by omega⟩, ⟨2 ^ k + 1, by omega⟩} :
              Finset (Fin (2 ^ k + 3 * 2 ^ (k - 2)))).card = 2 := by
            rw [Finset.card_pair]; intro h; have := congrArg Fin.val h; dsimp at this; omega
          linarith [Finset.card_le_card hsub]
      omega
  let φ : spineTree (broomstick k) ≃g SimpleGraph.pathGraph (2 ^ k) :=
    { toFun := fun x => ⟨x.1.1 - 1, by
        have hx := (hspine_mem x.1).mp x.2; omega⟩
      invFun := fun y => ⟨⟨y.1 + 1, by omega⟩, (hspine_mem _).mpr (by dsimp; omega)⟩
      left_inv := fun x => by
        apply Subtype.ext; apply Fin.ext
        have hx := (hspine_mem x.1).mp x.2; dsimp; omega
      right_inv := fun y => Fin.ext (Nat.add_sub_cancel y.1 1)
      map_rel_iff' := by
        intro a b
        have ha := (hspine_mem a.1).mp a.2
        have hb := (hspine_mem b.1).mp b.2
        change (SimpleGraph.pathGraph (2 ^ k)).Adj ⟨a.1.1 - 1, _⟩ ⟨b.1.1 - 1, _⟩ ↔
          (spineTree (broomstick k)).Adj a b
        rw [SimpleGraph.pathGraph_adj, spineTree_adj]
        unfold broomstick
        rw [broomGraph_adj]
        dsimp; omega }
  have hcard : Fintype.card {v // v ∈ spineVertices (broomstick k)} = 2 ^ k := by
    simpa [Fintype.card_fin] using Fintype.card_congr φ.toEquiv
  rw [isPathGraph_iff, hcard]
  exact ⟨φ⟩

/-- Helper relating `2^k` and `3 * 2^(k - 2)` to `m = 2^(k - 3)` for `k ≥ 3`. -/
private lemma broomstick_dims {k : ℕ} (hk : 3 ≤ k) :
    2 ^ k = 8 * 2 ^ (k - 3) ∧ 3 * 2 ^ (k - 2) = 6 * 2 ^ (k - 3) := by
  have h1 : k = (k - 3) + 3 := by omega
  have h2 : k - 2 = (k - 3) + 1 := by omega
  constructor
  · calc 2 ^ k = 2 ^ ((k - 3) + 3) := by rw [← h1]
      _ = 2 ^ (k - 3) * 2 ^ 3 := pow_add 2 (k - 3) 3
      _ = 8 * 2 ^ (k - 3) := by ring
  · calc 3 * 2 ^ (k - 2) = 3 * 2 ^ ((k - 3) + 1) := by rw [← h2]
      _ = 3 * (2 ^ (k - 3) * 2) := by rw [pow_succ]
      _ = 6 * 2 ^ (k - 3) := by ring

/-- Upper bound `DC-value(B_k) ≤ W^*` (`main.tex:699`) in exact integer form
with `m = 2^(k - 3)`. -/
theorem dcValue_broomstick_le {k : ℕ} (hk : 3 ≤ k) :
    dcValue (broomstick k) ≤
      8 * k * 2 ^ (k - 3) + 18 * (2 ^ (k - 3)) ^ 2 + 17 * 2 ^ (k - 3) - 1 := by
  obtain ⟨hp, hs⟩ := broomstick_dims hk
  set m := 2 ^ (k - 3)
  have hm_pos : 1 ≤ m := Nat.one_le_two_pow
  have hTree := broomstick_isTree k
  have hp_pos : 1 ≤ 2 ^ k := by omega
  have hs_pos : 1 ≤ 3 * 2 ^ (k - 2) := by omega
  have hbridge : (broomstick k).Adj ⟨2 ^ k - 1, by omega⟩ ⟨2 ^ k, by omega⟩ := by
    rw [broomstick, broomGraph_adj]; dsimp; omega
  have hle := dcValue_le_add_edgeSide hTree hbridge
  have hpeq : (⟨2 ^ k - 1 + 1, by omega⟩ : Fin (2 ^ k + 3 * 2 ^ (k - 2))) = ⟨2 ^ k, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  let φL0 := broomPathLeftIso (p := 2 ^ k) (s := 3 * 2 ^ (k - 2)) (i := 2 ^ k - 1)
    hs_pos (by omega)
  let φR0 := broomPathRightIso (p := 2 ^ k) (s := 3 * 2 ^ (k - 2)) (i := 2 ^ k - 1)
    hs_pos (by omega)
  have hL_iso0 : (broomstick k).induce
      (edgeSide (broomstick k) ⟨2 ^ k - 1, by omega⟩ ⟨2 ^ k, by omega⟩ : Set _) ≃g
      SimpleGraph.pathGraph (2 ^ k - 1 + 1) := by
    rw [← hpeq]; exact φL0
  have hL_iso : (broomstick k).induce
      (edgeSide (broomstick k) ⟨2 ^ k - 1, by omega⟩ ⟨2 ^ k, by omega⟩ : Set _) ≃g
      SimpleGraph.pathGraph (2 ^ k) :=
    hL_iso0.trans (pathGraphCastIso (by omega))
  have hR_iso0 : (broomstick k).induce
      (edgeSide (broomstick k) ⟨2 ^ k, by omega⟩ ⟨2 ^ k - 1, by omega⟩ : Set _) ≃g
      broomGraph (2 ^ k - (2 ^ k - 1 + 1)) (3 * 2 ^ (k - 2)) := by
    rw [← hpeq]; exact φR0
  have hR_iso : (broomstick k).induce
      (edgeSide (broomstick k) ⟨2 ^ k, by omega⟩ ⟨2 ^ k - 1, by omega⟩ : Set _) ≃g
      broomGraph 0 (3 * 2 ^ (k - 2)) :=
    hR_iso0.trans (broomGraphCastIso (by omega) rfl)
  rw [dcValue_iso hL_iso, dcValue_iso hR_iso, Fintype.card_fin] at hle
  have hpath := dcValue_pathGraph_two_pow_le k
  have hstar := dcValue_of_isStar (broomGraph_zero_isStar (s := 3 * 2 ^ (k - 2)) hs_pos)
  rw [Fintype.card_fin] at hstar
  have hstar_val : (0 + 3 * 2 ^ (k - 2)) * (0 + 3 * 2 ^ (k - 2) + 1) / 2 =
      18 * m ^ 2 + 3 * m := by
    rw [hs]
    have : (0 + 6 * m) * (0 + 6 * m + 1) = 2 * (18 * m ^ 2 + 3 * m) := by ring
    rw [this, Nat.mul_div_right _ (by omega)]
  rw [hstar_val] at hstar
  have hkm : k * 2 ^ k = 8 * k * m := by rw [hp]; ring
  have hpos : 1 ≤ 18 * m ^ 2 + 3 * m := by nlinarith
  omega

/-- Lower bound `18 * m^2 + 3 * m - 1 ≤ DC-value(B_k)` (`main.tex:700`) via the induced star. -/
theorem dcValue_broomstick_ge {k : ℕ} (hk : 3 ≤ k) :
    18 * (2 ^ (k - 3)) ^ 2 + 3 * 2 ^ (k - 3) - 1 ≤ dcValue (broomstick k) := by
  obtain ⟨hp, hs⟩ := broomstick_dims hk
  set m := 2 ^ (k - 3)
  have hm_pos : 1 ≤ m := Nat.one_le_two_pow
  have hs_pos : 1 ≤ 3 * 2 ^ (k - 2) := by omega
  set S : Finset (Fin (2 ^ k + 3 * 2 ^ (k - 2))) :=
    Finset.univ.filter (fun x => 2 ^ k ≤ x.1)
  have hS_ne : S.Nonempty := ⟨⟨2 ^ k, by omega⟩, by simp [S]⟩
  have hsub := dcValue_induce_le_dcValue (broomstick_isTree k) hS_ne
  let φS : (broomstick k).induce (S : Set (Fin (2 ^ k + 3 * 2 ^ (k - 2)))) ≃g
      broomGraph 0 (3 * 2 ^ (k - 2)) :=
    { toFun := fun x => ⟨x.1.1 - 2 ^ k, by
        have hx := x.2
        simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        omega⟩
      invFun := fun y => ⟨⟨y.1 + 2 ^ k, by omega⟩, by
        simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩
      left_inv := fun x => by
        apply Subtype.ext; apply Fin.ext
        have hx := x.2
        simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        dsimp; omega
      right_inv := fun y => by apply Fin.ext; dsimp; omega
      map_rel_iff' := by
        intro a b
        have ha := a.2; have hb := b.2
        simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        simp only [induce_adj, broomstick, broomGraph_adj, Equiv.coe_fn_mk]
        omega }
  rw [dcValue_iso φS, dcValue_of_isStar (broomGraph_zero_isStar hs_pos), Fintype.card_fin] at hsub
  have hstar_val : (0 + 3 * 2 ^ (k - 2)) * (0 + 3 * 2 ^ (k - 2) + 1) / 2 =
      18 * m ^ 2 + 3 * m := by
    rw [hs]
    have : (0 + 6 * m) * (0 + 6 * m + 1) = 2 * (18 * m ^ 2 + 3 * m) := by ring
    rw [this, Nat.mul_div_right _ (by omega)]
  rwa [hstar_val] at hsub

/-- Exact cost `W' = 8 * k * m + 18 * m^2 + 20 * m - 1` (`main.tex:703`) of every balanced
clustering tree of `broomstick k` (`k ≥ 3`). -/
theorem dcCost_balanced_broomstick {k : ℕ} (hk : 3 ≤ k)
    {T : BinTree (Fin (2 ^ k + 3 * 2 ^ (k - 2)))}
    (hbal : IsBalancedClusteringTree (broomstick k) T) :
    dcCost (broomstick k) T =
      8 * k * 2 ^ (k - 3) + 18 * (2 ^ (k - 3)) ^ 2 + 20 * 2 ^ (k - 3) - 1 := by
  obtain ⟨hp, hs⟩ := broomstick_dims hk
  set m := 2 ^ (k - 3)
  have hm_pos : 1 ≤ m := Nat.one_le_two_pow
  have hTree := broomstick_isTree k
  cases T with
  | leaf v =>
    have hct := (isBalancedClusteringTree_iff.mp hbal).1
    have hc := congrArg Finset.card hct.leafSet_eq_univ
    simp only [BinTree.leafSet_leaf, Finset.card_singleton, Finset.card_univ,
      Fintype.card_fin] at hc
    omega
  | node L R =>
    let u0 : Fin (2 ^ k + 3 * 2 ^ (k - 2)) := ⟨7 * m - 1, by omega⟩
    let v0 : Fin (2 ^ k + 3 * 2 ^ (k - 2)) := ⟨7 * m, by omega⟩
    obtain ⟨u, v, huv, hbal_uv, _, _, TL, TR, hbalL, hbalR, hcost⟩ :=
      balanced_root_decomp hTree hbal
    have hmid_adj : (broomstick k).Adj u0 v0 := by
      rw [broomstick, broomGraph_adj]; dsimp [u0, v0]; omega
    have hmid_cut : cutMaxCompSize (broomstick k) s(u0, v0) = 7 * m := by
      rw [cutMaxCompSize_eq_max_edgeSide hTree]
      have hc := card_edgeSide_broomGraph_path (p := 2 ^ k) (s := 3 * 2 ^ (k - 2))
        (i := 7 * m - 1) (by omega) (by omega)
      have h7eq : (⟨7 * m - 1 + 1, by omega⟩ : Fin (2 ^ k + 3 * 2 ^ (k - 2))) = v0 :=
        Fin.ext (by dsimp [v0]; omega)
      rw [h7eq] at hc
      change max (edgeSide (broomGraph (2 ^ k) (3 * 2 ^ (k - 2))) ⟨7 * m - 1, _⟩ v0).card
        (edgeSide (broomGraph (2 ^ k) (3 * 2 ^ (k - 2))) v0 ⟨7 * m - 1, _⟩).card = 7 * m
      rw [hc.1, hc.2]; omega
    have hle := (isBalancedEdge_iff.mp hbal_uv).2 s(u0, v0) hmid_adj
    rw [hmid_cut] at hle
    have huniq : s(u, v) = s(u0, v0) := by
      have hadj := broomGraph_adj.mp huv
      rcases hadj with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have heq_e : s(u, v) = s(⟨u.1, by omega⟩, ⟨u.1 + 1, by omega⟩) := by
          congr 1; exact Fin.ext (by dsimp; omega)
        have hcut_uv : cutMaxCompSize (broomstick k) s(u, v) =
            max (u.1 + 1) (2 ^ k + 3 * 2 ^ (k - 2) - (u.1 + 1)) := by
          rw [heq_e, cutMaxCompSize_eq_max_edgeSide hTree]
          have hc := card_edgeSide_broomGraph_path (p := 2 ^ k) (s := 3 * 2 ^ (k - 2))
            (i := u.1) (by omega) (by omega)
          change max (edgeSide (broomGraph (2 ^ k) (3 * 2 ^ (k - 2))) _ _).card
            (edgeSide (broomGraph (2 ^ k) (3 * 2 ^ (k - 2))) _ _).card = _
          rw [hc.1, hc.2]
        rw [hcut_uv] at hle
        congr 1 <;> apply Fin.ext <;> dsimp [u0, v0] <;> omega
      · have heq_e : s(u, v) = s(⟨v.1, by omega⟩, ⟨v.1 + 1, by omega⟩) := by
          rw [Sym2.eq_swap]; congr 1; exact Fin.ext (by dsimp; omega)
        have hcut_uv : cutMaxCompSize (broomstick k) s(u, v) =
            max (v.1 + 1) (2 ^ k + 3 * 2 ^ (k - 2) - (v.1 + 1)) := by
          rw [heq_e, cutMaxCompSize_eq_max_edgeSide hTree]
          have hc := card_edgeSide_broomGraph_path (p := 2 ^ k) (s := 3 * 2 ^ (k - 2))
            (i := v.1) (by omega) (by omega)
          change max (edgeSide (broomGraph (2 ^ k) (3 * 2 ^ (k - 2))) _ _).card
            (edgeSide (broomGraph (2 ^ k) (3 * 2 ^ (k - 2))) _ _).card = _
          rw [hc.1, hc.2]
        rw [hcut_uv] at hle
        rw [Sym2.eq_swap]; congr 1 <;> apply Fin.ext <;> dsimp [u0, v0] <;> omega
      · have heq_e : s(u, v) = s(⟨2 ^ k, by omega⟩, ⟨v.1, v.2⟩) := by
          congr 1; exact Fin.ext (by dsimp; omega)
        rw [heq_e] at hle
        have hleaf := cutMaxCompSize_broomGraph_leaf (p := 2 ^ k) (s := 3 * 2 ^ (k - 2)) h2 v.2
        change cutMaxCompSize (broomGraph (2 ^ k) (3 * 2 ^ (k - 2))) _ ≤ 7 * m at hle
        rw [hleaf] at hle; omega
      · have heq_e : s(u, v) = s(⟨2 ^ k, by omega⟩, ⟨u.1, u.2⟩) := by
          rw [Sym2.eq_swap]; congr 1; exact Fin.ext (by dsimp; omega)
        rw [heq_e] at hle
        have hleaf := cutMaxCompSize_broomGraph_leaf (p := 2 ^ k) (s := 3 * 2 ^ (k - 2)) h2 u.2
        change cutMaxCompSize (broomGraph (2 ^ k) (3 * 2 ^ (k - 2))) _ ≤ 7 * m at hle
        rw [hleaf] at hle; omega
    have hpair : ∀ (T1 : BinTree (edgeSide (broomstick k) u0 v0 :
          Set (Fin (2 ^ k + 3 * 2 ^ (k - 2)))))
        (T2 : BinTree (edgeSide (broomstick k) v0 u0 :
          Set (Fin (2 ^ k + 3 * 2 ^ (k - 2))))),
        IsBalancedClusteringTree ((broomstick k).induce
          (edgeSide (broomstick k) u0 v0 : Set (Fin (2 ^ k + 3 * 2 ^ (k - 2))))) T1 →
        IsBalancedClusteringTree ((broomstick k).induce
          (edgeSide (broomstick k) v0 u0 : Set (Fin (2 ^ k + 3 * 2 ^ (k - 2))))) T2 →
        dcCost ((broomstick k).induce
          (edgeSide (broomstick k) u0 v0 : Set (Fin (2 ^ k + 3 * 2 ^ (k - 2))))) T1 +
        dcCost ((broomstick k).induce
          (edgeSide (broomstick k) v0 u0 : Set (Fin (2 ^ k + 3 * 2 ^ (k - 2))))) T2 =
          8 * k * m + 18 * m ^ 2 + 6 * m - 1 := by
      intro T1 T2 hT1 hT2
      have h7eq : (⟨7 * m - 1 + 1, by omega⟩ : Fin (2 ^ k + 3 * 2 ^ (k - 2))) = v0 :=
        Fin.ext (by dsimp [v0]; omega)
      let φL0 := broomPathLeftIso (p := 2 ^ k) (s := 3 * 2 ^ (k - 2))
        (i := 7 * m - 1) (by omega) (by omega)
      let φR0 := broomPathRightIso (p := 2 ^ k) (s := 3 * 2 ^ (k - 2))
        (i := 7 * m - 1) (by omega) (by omega)
      have hL_iso0 : (broomstick k).induce
          (edgeSide (broomstick k) u0 v0 : Set _) ≃g
          SimpleGraph.pathGraph (7 * m - 1 + 1) := by
        change (broomstick k).induce (edgeSide (broomstick k) ⟨7 * m - 1, _⟩ v0 : Set _) ≃g _
        rw [← h7eq]; exact φL0
      have hL_iso : (broomstick k).induce
          (edgeSide (broomstick k) u0 v0 : Set _) ≃g
          SimpleGraph.pathGraph (7 * m) :=
        hL_iso0.trans (pathGraphCastIso (by omega))
      have hR_iso0 : (broomstick k).induce
          (edgeSide (broomstick k) v0 u0 : Set _) ≃g
          broomGraph (2 ^ k - (7 * m - 1 + 1)) (3 * 2 ^ (k - 2)) := by
        change (broomstick k).induce (edgeSide (broomstick k) v0 ⟨7 * m - 1, _⟩ : Set _) ≃g _
        rw [← h7eq]; exact φR0
      have hR_iso : (broomstick k).induce
          (edgeSide (broomstick k) v0 u0 : Set _) ≃g
          broomGraph m (6 * m) :=
        hR_iso0.trans (broomGraphCastIso (by omega) (by omega))
      have h1 := dcCost_balanced_pathGraph (7 * m) (by omega)
        ((isBalancedClusteringTree_iso hL_iso).mpr hT1)
      rw [dcCost_map_iso, balPathCost_seven_mul_two_pow] at h1
      change dcCost _ T1 = (7 * (k - 3) + 20) * m at h1
      have h2 := dcCost_balanced_rightHalf (j := k - 3)
        ((isBalancedClusteringTree_iso hR_iso).mpr hT2)
      rw [dcCost_map_iso] at h2
      change dcCost _ T2 = (k - 3) * m + 18 * m ^ 2 + 10 * m - 1 at h2
      have hsum_k : (7 * (k - 3) + 20) * m + ((k - 3) * m + 18 * m ^ 2 + 10 * m - 1) =
          8 * k * m + 18 * m ^ 2 + 6 * m - 1 := by
        have hk3 : k = (k - 3) + 3 := by omega
        have hpos : 1 ≤ 18 * m ^ 2 + 10 * m := by nlinarith
        have hlin : (7 * (k - 3) + 20) * m + ((k - 3) * m + 18 * m ^ 2 + 10 * m) =
            8 * k * m + 18 * m ^ 2 + 6 * m := by
          conv_rhs => rw [hk3]
          ring
        omega
      omega
    rw [Sym2.eq_iff] at huniq
    rw [hcost, Fintype.card_fin]
    have hpos : 1 ≤ 8 * k * m + 18 * m ^ 2 + 6 * m := by nlinarith
    rcases huniq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hp' := hpair TL TR hbalL hbalR; omega
    · have hp' := hpair TR TL hbalR hbalL; omega

/-- Helper arithmetic bound `8 * k + 17 ≤ 46 * 2 ^ (k - 3)` for `k ≥ 3`. -/
private lemma eight_k_add_seventeen_le (k : ℕ) (hk : 3 ≤ k) :
    8 * k + 17 ≤ 46 * 2 ^ (k - 3) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hsub : 3 + j - 3 = j := by omega
  rw [hsub]
  induction j with
  | zero => norm_num
  | succ j ih =>
    have hpow : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    rw [pow_succ]; omega

/-- Explicit lower bound for `broomstick k` (`k ≥ 3`): `B_k` is a caterpillar with
`DC-value(B_k) ≥ 2^k`, admits a balanced clustering tree, and every balanced clustering tree `T`
satisfies `DC-cost(B_k, T) / DC-value(B_k) ≥ 1 + (3/16) / √DC-value(B_k)`. -/
theorem broomstick_approx_lower_bound {k : ℕ} (hk : 3 ≤ k) :
    IsCaterpillar (broomstick k) ∧
      2 ^ k ≤ dcValue (broomstick k) ∧
      (∃ T : BinTree (Fin (2 ^ k + 3 * 2 ^ (k - 2))),
        IsBalancedClusteringTree (broomstick k) T) ∧
      ∀ T : BinTree (Fin (2 ^ k + 3 * 2 ^ (k - 2))),
        IsBalancedClusteringTree (broomstick k) T →
          1 + (3 / 16 : ℝ) / Real.sqrt (dcValue (broomstick k) : ℝ) ≤
            (dcCost (broomstick k) T : ℝ) / (dcValue (broomstick k) : ℝ) := by
  obtain ⟨hp, hs⟩ := broomstick_dims hk
  set m := 2 ^ (k - 3)
  have hm_pos : 1 ≤ m := Nat.one_le_two_pow
  have hge := dcValue_broomstick_ge hk
  have hle := dcValue_broomstick_le hk
  change 18 * m ^ 2 + 3 * m - 1 ≤ dcValue (broomstick k) at hge
  change dcValue (broomstick k) ≤ 8 * k * m + 18 * m ^ 2 + 17 * m - 1 at hle
  have hD_ge_16 : 16 * m ^ 2 ≤ dcValue (broomstick k) := by
    have h1 : 1 ≤ 3 * m := by omega
    have h2 : 16 * m ^ 2 ≤ 18 * m ^ 2 := by nlinarith
    omega
  have hD_le_64 : dcValue (broomstick k) ≤ 64 * m ^ 2 := by
    have haux := eight_k_add_seventeen_le k hk
    have hmul : (8 * k + 17) * m ≤ 46 * m ^ 2 := by
      calc (8 * k + 17) * m ≤ (46 * m) * m := Nat.mul_le_mul_right m haux
        _ = 46 * m ^ 2 := by ring
    have hpos : 1 ≤ 8 * k * m + 18 * m ^ 2 + 17 * m := by nlinarith
    have hlin : 8 * k * m + 18 * m ^ 2 + 17 * m = (8 * k + 17) * m + 18 * m ^ 2 := by ring
    omega
  refine ⟨broomstick_isCaterpillar hk, by nlinarith,
    exists_isBalancedClusteringTree_of_isTree (broomstick_isTree k), fun T hbal => ?_⟩
  have hbal_cost := dcCost_balanced_broomstick hk hbal
  change dcCost (broomstick k) T = 8 * k * m + 18 * m ^ 2 + 20 * m - 1 at hbal_cost
  have hW_ge : dcValue (broomstick k) + 3 * m ≤ dcCost (broomstick k) T := by
    have hpos : 1 ≤ 8 * k * m + 18 * m ^ 2 + 17 * m := by nlinarith
    omega
  set D : ℝ := (dcValue (broomstick k) : ℝ)
  set W : ℝ := (dcCost (broomstick k) T : ℝ)
  set M : ℝ := (m : ℝ)
  have hM_pos : 0 < M := by positivity
  have hD_ge_R : 16 * M ^ 2 ≤ D := by
    have : ((16 * m ^ 2 : ℕ) : ℝ) ≤ (dcValue (broomstick k) : ℝ) := by exact_mod_cast hD_ge_16
    push_cast at this; exact this
  have hD_le_R : D ≤ 64 * M ^ 2 := by
    have : (dcValue (broomstick k) : ℝ) ≤ ((64 * m ^ 2 : ℕ) : ℝ) := by exact_mod_cast hD_le_64
    push_cast at this; exact this
  have hW_ge_R : D + 3 * M ≤ W := by
    have : ((dcValue (broomstick k) + 3 * m : ℕ) : ℝ) ≤ (dcCost (broomstick k) T : ℝ) := by
      exact_mod_cast hW_ge
    push_cast at this; exact this
  have hD_pos : 0 < D := by nlinarith
  have hsqrt_ge : 4 * M ≤ Real.sqrt D :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
  have hkey : (3 / 16 : ℝ) / Real.sqrt D ≤ 3 * M / D := by
    rw [div_le_div_iff₀ hsqrt_pos hD_pos]
    nlinarith
  have hstep1 : 1 + 3 * M / D ≤ W / D := by
    rw [one_add_div hD_pos.ne']
    exact div_le_div_of_nonneg_right hW_ge_R hD_pos.le
  linarith

/-- **Theorem `thm:ApproxLowBound`** (`main.tex:694-710`): there exists a constant `c > 0`
(specifically `c = 3 / 16`) such that for every `k ≥ 3`, the broomstick graph `B_k` is a
caterpillar with `DC-value(B_k) ≥ 2^k` and every balanced clustering tree `T̂_k` of `B_k`
satisfies `DC-cost(B_k, T̂_k) / DC-value(B_k) ≥ 1 + c / √DC-value(B_k)`. -/
theorem balanced_approx_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ k : ℕ, 3 ≤ k →
        IsCaterpillar (broomstick k) ∧
          2 ^ k ≤ dcValue (broomstick k) ∧
          ∀ T : BinTree (Fin (2 ^ k + 3 * 2 ^ (k - 2))),
            IsBalancedClusteringTree (broomstick k) T →
              1 + c / Real.sqrt (dcValue (broomstick k) : ℝ) ≤
                (dcCost (broomstick k) T : ℝ) / (dcValue (broomstick k) : ℝ) :=
  ⟨3 / 16, by norm_num, fun _ hk =>
    let ⟨hcat, hge, _, hratio⟩ := broomstick_approx_lower_bound hk
    ⟨hcat, hge, hratio⟩⟩

end

end Papers.arxiv_2105_12093
