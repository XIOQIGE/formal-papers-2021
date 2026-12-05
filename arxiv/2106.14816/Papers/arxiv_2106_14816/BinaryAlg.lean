module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Bhaskar Ray Chaudhury,
   Kurt Mehlhorn, Golnoosh Shahkarami, Quentin Vermande, "Nash Social Welfare for 2-value
   Instances", arXiv:2106.14816, https://arxiv.org/abs/2106.14816. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14816.GreedyAndExamples
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 (`BinaryMaxNSW`) and Theorem 8 (`binaryNSW`)

Formalizes Phase 1 of Section 4 (`main.tex:582-636`): Algorithm 1 (`\label{alg1}`, `BinaryMaxNSW`),
layered-BFS soundness/completeness, and Theorem 8 (`\label{binaryNSW}`, equivalence of heavy-only
Maximum Nash Welfare and leximax allocations).

## Main definitions

* `HeavyEdgeStep`, `HeavyReachIn`, `HeavyReach`: directed residual reachability along heavy
  alternating paths in a heavy-only allocation.
* `initMaxHeavy`, `moveGood`, `applyAugChain`, `bfsRun`, `findAugStep`, `binaryMaxNSW`:
  computable Algorithm 1 (`\label{alg1}`, `main.tex:588-606`).

## Main results

* `binaryMaxNSW_spec`: Algorithm 1 produces a heavy-only allocation allocating all heavy-eligible
  goods with no heavy augmenting path from `s` to `t` with `|A_s| + 2 ≤ |A_t|`.
* `isHeavyMaxNashWelfare_of_no_aug` and `isLeximaxHeavy_of_no_aug`: any heavy-only allocation
  allocating all heavy-eligible goods with no augmenting path is both MNW-optimal and leximax.
* `theorem_8_binaryNSW` (`\label{binaryNSW}`, `main.tex:614-616`): Algorithm 1 outputs a
  heavy-only MNW-optimal and leximax allocation; `IsHeavyMaxNashWelfare ↔ IsLeximaxHeavy`, and
  the optimal heavy profile is unique.
-/

public section

namespace Papers.arxiv_2106_14816

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Phase 1: Algorithm 1 (`BinaryMaxNSW`) and Theorem 8 (`binaryNSW`) -/

section BinaryMaxNSW

variable {n m : ℕ} {R : Type*} [CommRing R] [LinearOrder R]

/-- A single residual step `u → v` in the heavy alternating graph of `A`: agent `v` holds a good
`g` that agent `u` values heavily (`W.weight u g = p`). -/
def HeavyEdgeStep (W : AdditiveValuation n m R) (p : R) (A : BundleAllocation n m)
    (u v : Fin n) : Prop :=
  ∃ g : Fin m, g ∈ A.bundle v ∧ W.weight u g = p

/-- Reachability from agent `s` to agent `t` in exactly `d` heavy residual steps. -/
inductive HeavyReachIn (W : AdditiveValuation n m R) (p : R) (A : BundleAllocation n m)
    (s : Fin n) : ℕ → Fin n → Prop
  | zero : HeavyReachIn W p A s 0 s
  | step {d : ℕ} {u v : Fin n} :
      HeavyReachIn W p A s d u → HeavyEdgeStep W p A u v → HeavyReachIn W p A s (d + 1) v

/-- Reachability from agent `s` to agent `t` along a heavy alternating chain in `A`. -/
def HeavyReach (W : AdditiveValuation n m R) (p : R) (A : BundleAllocation n m)
    (s t : Fin n) : Prop :=
  ∃ d : ℕ, HeavyReachIn W p A s d t

theorem heavyEdgeStep_iff {W : AdditiveValuation n m R} {p : R} {A : BundleAllocation n m}
    {u v : Fin n} :
    HeavyEdgeStep W p A u v ↔ ∃ g : Fin m, g ∈ A.bundle v ∧ W.weight u g = p := Iff.rfl

theorem heavyReach_iff {W : AdditiveValuation n m R} {p : R} {A : BundleAllocation n m}
    {s t : Fin n} :
    HeavyReach W p A s t ↔ ∃ d : ℕ, HeavyReachIn W p A s d t := Iff.rfl

private theorem heavyReachIn_trans {W : AdditiveValuation n m R} {p : R} {A : BundleAllocation n m}
    {a b c : Fin n} {d₁ d₂ : ℕ}
    (h₁ : HeavyReachIn W p A a d₁ b) (h₂ : HeavyReachIn W p A b d₂ c) :
    HeavyReachIn W p A a (d₁ + d₂) c := by
  induction h₂ with
  | zero => simpa using h₁
  | step _ hstep ih => exact HeavyReachIn.step ih hstep

private theorem heavyReachIn_split {W : AdditiveValuation n m R} {p : R} {A : BundleAllocation n m}
    {s t : Fin n} {d : ℕ} (h : HeavyReachIn W p A s d t) :
    ∃ f : Fin (d + 1) → Fin n,
      f ⟨0, Nat.zero_lt_succ d⟩ = s ∧
      f ⟨d, Nat.lt_succ_self d⟩ = t ∧
      (∀ r : Fin (d + 1), HeavyReachIn W p A s r.1 (f r)) ∧
      (∀ r : Fin (d + 1), HeavyReachIn W p A (f r) (d - r.1) t) := by
  induction h with
  | zero =>
    refine ⟨fun _ => s, rfl, rfl, fun r => ?_, fun r => ?_⟩
    · have : r.1 = 0 := by omega
      rw [this]; exact HeavyReachIn.zero
    · have : 0 - r.1 = 0 := by omega
      rw [this]; exact HeavyReachIn.zero
  | @step d u v hsu huv ih =>
    obtain ⟨f, hf0, hfd, hleft, hright⟩ := ih
    let f' : Fin (d + 2) → Fin n := fun r =>
      if hr : r.1 ≤ d then f ⟨r.1, Nat.lt_succ_of_le hr⟩ else v
    refine ⟨f', ?_, ?_, fun r => ?_, fun r => ?_⟩
    · simp only [f', Nat.zero_le, ↓reduceDIte]; exact hf0
    · simp only [f', show ¬ (d + 1 ≤ d) by omega, ↓reduceDIte]
    · by_cases hr : r.1 ≤ d
      · simp only [f', hr, ↓reduceDIte]
        exact hleft ⟨r.1, Nat.lt_succ_of_le hr⟩
      · have hrEq : r.1 = d + 1 := by omega
        dsimp only [f']
        rw [dite_eq_right hr, hrEq]
        exact HeavyReachIn.step hsu huv
    · by_cases hr : r.1 ≤ d
      · simp only [f', hr, ↓reduceDIte]
        have hsub : d + 1 - r.1 = (d - r.1) + 1 := by omega
        rw [hsub]
        exact HeavyReachIn.step (hright ⟨r.1, Nat.lt_succ_of_le hr⟩) huv
      · have hrEq : r.1 = d + 1 := by omega
        dsimp only [f']
        rw [dite_eq_right hr, hrEq, Nat.sub_self]
        exact HeavyReachIn.zero

/-- Any heavy alternating reachability admits a simple path of length `< n`. -/
theorem heavyReach_lt_card {W : AdditiveValuation n m R} {p : R} {A : BundleAllocation n m}
    {s t : Fin n} (hr : HeavyReach W p A s t) :
    ∃ d < n, HeavyReachIn W p A s d t := by
  classical
  let d := Nat.find hr
  have hd : HeavyReachIn W p A s d t := Nat.find_spec hr
  have hmin : ∀ d' < d, ¬ HeavyReachIn W p A s d' t := fun d' hlt => Nat.find_min hr hlt
  refine ⟨d, ?_, hd⟩
  by_contra hge
  have hlt_card : Fintype.card (Fin n) < Fintype.card (Fin (d + 1)) := by
    simp only [Fintype.card_fin]; omega
  obtain ⟨f, _, _, hleft, hright⟩ := heavyReachIn_split hd
  obtain ⟨r₁, r₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt_card
  have horder : r₁.1 < r₂.1 ∨ r₂.1 < r₁.1 := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h <;> [exact Or.inl h; exact Or.inr h]
  rcases horder with hlt | hlt
  · have hshort : HeavyReachIn W p A s (r₁.1 + (d - r₂.1)) t :=
      heavyReachIn_trans (hleft r₁) (hfeq ▸ hright r₂)
    exact hmin (r₁.1 + (d - r₂.1)) (by omega) hshort
  · have hshort : HeavyReachIn W p A s (r₂.1 + (d - r₁.1)) t :=
      heavyReachIn_trans (hleft r₂) (hfeq.symm ▸ hright r₁)
    exact hmin (r₂.1 + (d - r₁.1)) (by omega) hshort

/-- Extracting a heavy residual reachability chain `j → i` from an even alternating path in `A ⊕ B`
starting at `i` with an `A \ B` edge and ending at `j` when `B` is heavy-only. -/
theorem heavyReach_of_twoAllocAltPath {W : AdditiveValuation n m R} {p : R}
    {A B : BundleAllocation n m} (hBH : IsHeavyOnly W p B)
    {vs : List (Fin n ⊕ Fin m)} {i j : Fin n}
    (hpath : IsTwoAllocAltPath A B vs)
    (heven : (walkEdges vs).length % 2 = 0)
    (hhead : vs.head? = some (Sum.inl i))
    (hlast : vs.getLast? = some (Sum.inl j))
    (hfirst : ∃ e, (walkEdges vs).head? = some e ∧ e ∈ allocEdges A \ allocEdges B) :
    HeavyReach W p A j i := by
  obtain ⟨hbip, hsub, halt⟩ := isTwoAllocAltPath_iff.1 hpath
  obtain ⟨hwalk, _, hlen2⟩ := isBipartitePath_iff.1 hbip
  have hwe_len : (walkEdges vs).length + 1 = vs.length := walkEdges_length_of_walk hwalk
  have hvs_ne : vs ≠ [] := fun h => by simp [h] at hlen2
  have hvs0 : vs[0]'(by omega) = Sum.inl i := by
    have := List.head?_eq_some_iff.1 hhead
    obtain ⟨t, ht⟩ := this
    simp [ht]
  have hvslast : vs[vs.length - 1]'(by omega) = Sum.inl j := by
    rw [List.getLast?_eq_getLast_of_ne_nil hvs_ne, Option.some.injEq] at hlast
    rw [← List.getLast_eq_getElem hvs_ne]; exact hlast
  have hwe_pos : 0 < (walkEdges vs).length := by omega
  have he0_AB : (walkEdges vs)[0]'hwe_pos ∈ allocEdges A \ allocEdges B := by
    obtain ⟨e, he, hAB⟩ := hfirst
    have h1 : (walkEdges vs)[0]'hwe_pos = e := by
      have hne : walkEdges vs ≠ [] := List.ne_nil_of_length_pos hwe_pos
      rw [List.head?_eq_some_head hne, Option.some.injEq] at he
      simpa [List.head_eq_getElem_zero] using he
    exact h1 ▸ hAB
  have hagent_at (r : ℕ) (hr : 2 * r < vs.length) :
      ∃ a : Fin n, vs[2 * r]'hr = Sum.inl a := by
    have h0 := isAgent_getElem_of_walk hwalk (k := 2 * r) hr
    rw [hvs0, ite_eq_left (show (2 * r) % 2 = 0 by omega)] at h0
    cases hv : vs[2 * r]'hr with
    | inl a => exact ⟨a, rfl⟩
    | inr g =>
      rw [hv] at h0
      exact absurd h0.symm ((bipEdge_isSome_iff (Sum.inl i) (Sum.inr g)).1 (by simp))
  have hgood_at (r : ℕ) (hr : 2 * r + 1 < vs.length) :
      ∃ g : Fin m, vs[2 * r + 1]'hr = Sum.inr g := by
    have h0 := isAgent_getElem_of_walk hwalk (k := 2 * r + 1) hr
    rw [hvs0, ite_eq_right (show ¬ ((2 * r + 1) % 2 = 0) by omega)] at h0
    cases hv : vs[2 * r + 1]'hr with
    | inl a =>
      rw [hv] at h0
      have heq : isAgent (m := m) (Sum.inl a) = isAgent (m := m) (Sum.inl i) := by
        by_contra hne
        have := (bipEdge_isSome_iff (Sum.inl a) (Sum.inl i)).2 hne
        simp at this
      rw [heq] at h0
      cases hb : isAgent (m := m) (Sum.inl i) <;> simp [hb] at h0
    | inr g => exact ⟨g, rfl⟩
  have hstep_at (r : ℕ) (hr : 2 * r + 2 < vs.length) :
      ∀ a b : Fin n, vs[2 * r]'(by omega) = Sum.inl a →
        vs[2 * r + 2]'hr = Sum.inl b → HeavyEdgeStep W p A b a := by
    intro a b ha hb
    obtain ⟨g, hg⟩ := hgood_at r (by omega)
    have he1_eq : (walkEdges vs)[2 * r]'(by omega) = (a, g) := by
      have h := walkEdges_getElem_of_walk hwalk (k := 2 * r) (by omega)
      rw [ha, hg, bipEdge_inl_inr] at h
      exact Option.some.inj h.symm
    have he2_eq : (walkEdges vs)[2 * r + 1]'(by omega) = (b, g) := by
      have h := walkEdges_getElem_of_walk hwalk (k := 2 * r + 1) (by omega)
      have hb' : vs[2 * r + 1 + 1]'(by omega) = Sum.inl b := hb
      rw [hg, hb', bipEdge_inr_inl] at h
      exact Option.some.inj h.symm
    have hp1 := edgesAlternate_parity halt (k := 2 * r) (by omega)
    have hp2 := edgesAlternate_parity halt (k := 2 * r + 1) (by omega)
    rw [ite_eq_left (show (2 * r) % 2 = 0 by omega)] at hp1
    rw [ite_eq_right (show ¬ ((2 * r + 1) % 2 = 0) by omega)] at hp2
    have he1_inA : (a, g) ∈ allocEdges A := by
      rw [← he1_eq]; exact (Finset.mem_sdiff.1 (hp1.2 he0_AB)).1
    have he2_nAB : (b, g) ∉ allocEdges A \ allocEdges B := by
      rw [← he2_eq]; exact fun h => hp2.1 h he0_AB
    have he2_sd : (b, g) ∈ symmDiffEdges A B :=
      he2_eq ▸ hsub _ (List.getElem_mem _)
    have he2_inB : (b, g) ∈ allocEdges B := by
      rcases mem_symmDiffEdges_sdiff.1 he2_sd with h | h
      · exact absurd h he2_nAB
      · exact (Finset.mem_sdiff.1 h).1
    exact ⟨g, mem_allocEdges.1 he1_inA, isHeavyOnly_iff.1 hBH b g (mem_allocEdges.1 he2_inB)⟩
  set k := (walkEdges vs).length / 2
  have hk_len : 2 * k + 1 = vs.length := by omega
  have hind : ∀ (r : ℕ) (hr : r ≤ k) (a : Fin n), vs[2 * r]'(by omega) = Sum.inl a →
      HeavyReachIn W p A a r i := by
    intro r
    induction r with
    | zero =>
      intro _ a ha
      have : a = i := Sum.inl.inj (ha.symm.trans hvs0)
      subst this; exact HeavyReachIn.zero
    | succ r ih =>
      intro hr a ha
      obtain ⟨b, hb⟩ := hagent_at r (by omega)
      have hst : HeavyEdgeStep W p A a b := hstep_at r (by omega) b a hb ha
      have h1 : HeavyReachIn W p A a 1 b := HeavyReachIn.step HeavyReachIn.zero hst
      have h2 := heavyReachIn_trans h1 (ih (by omega) b hb)
      rwa [Nat.add_comm] at h2
  refine ⟨k, hind k le_rfl j ?_⟩
  have hidx : 2 * k = vs.length - 1 := by omega
  simpa [hidx] using hvslast

/-- First agent valuing good `g` heavily (`W.weight i g = p`), if any. -/
def firstHeavyAgent [DecidableEq R] (W : AdditiveValuation n m R) (p : R) (g : Fin m) :
    Option (Fin n) :=
  (List.finRange n).find? fun i => decide (W.weight i g = p)

/-- Maximum-cardinality initial heavy-only allocation assigning each heavy-eligible good to its
first heavy agent (line 2 of Algorithm 1, `main.tex:596`). -/
def initMaxHeavy [DecidableEq R] (W : AdditiveValuation n m R) (p : R) : BundleAllocation n m where
  bundle i := Finset.univ.filter fun g => firstHeavyAgent W p g = some i
  pairwiseDisjoint i j hij := by
    refine Finset.disjoint_left.2 fun g hi hj => hij ?_
    have h1 := (Finset.mem_filter.1 hi).2
    have h2 := (Finset.mem_filter.1 hj).2
    exact Option.some.inj (h1.symm.trans h2)

theorem isHeavyOnly_initMaxHeavy [DecidableEq R] (W : AdditiveValuation n m R) (p : R) :
    IsHeavyOnly W p (initMaxHeavy W p) := by
  rw [isHeavyOnly_iff]
  intro i g hg
  have hfind : firstHeavyAgent W p g = some i := (Finset.mem_filter.1 hg).2
  have hdec := List.find?_some hfind
  exact of_decide_eq_true hdec

theorem mem_allocatedGoods_initMaxHeavy [DecidableEq R] {W : AdditiveValuation n m R} {p : R}
    {g : Fin m} :
    g ∈ (initMaxHeavy W p).allocatedGoods ↔ ∃ i : Fin n, W.weight i g = p := by
  constructor
  · intro hg
    obtain ⟨i, hi⟩ := BundleAllocation.mem_allocatedGoods.1 hg
    exact ⟨i, isHeavyOnly_iff.1 (isHeavyOnly_initMaxHeavy W p) i g hi⟩
  · rintro ⟨i, hi⟩
    have hne : firstHeavyAgent W p g ≠ none := by
      intro hnone
      have h1 := List.find?_eq_none.1 hnone i (List.mem_finRange i)
      exact h1 (decide_eq_true hi)
    cases hfind : firstHeavyAgent W p g with
    | none => exact absurd hfind hne
    | some j =>
      exact BundleAllocation.mem_allocatedGoods.2
        ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hfind⟩⟩

/-- Move good `g` from agent `v` to agent `u` if `g ∈ A.bundle v`, else leave `A` unchanged. -/
def moveGood (A : BundleAllocation n m) (v u : Fin n) (g : Fin m) : BundleAllocation n m :=
  if h : g ∈ A.bundle v then A.transferGood v u g h else A

/-- Apply a sequence of `(u, g, v)` moves (moving `g` from `v` to `u`). -/
def applyAugChain (A : BundleAllocation n m) :
    List (Fin n × Fin m × Fin n) → BundleAllocation n m
  | [] => A
  | (u, g, v) :: rest => applyAugChain (moveGood A v u g) rest

/-- State of layered BFS from a source agent: `(dist, pred)`. -/
abbrev BFSState (n m : ℕ) := (Fin n → Option ℕ) × (Fin n → Option (Fin n × Fin m))

/-- Initial BFS state starting at source `s`. -/
def bfsInit (s : Fin n) : BFSState n m :=
  (fun v => if v = s then some 0 else none, fun _ => none)

/-- One BFS relaxation layer at distance `d`. -/
def bfsLayer [DecidableEq R] (W : AdditiveValuation n m R) (p : R) (A : BundleAllocation n m)
    (d : ℕ) (st : BFSState n m) : BFSState n m :=
  let findParent (v : Fin n) : Option (Fin n × Fin m) :=
    (List.finRange n).findSome? fun u =>
      if st.1 u = some d then
        ((List.finRange m).find? fun g => decide (g ∈ A.bundle v ∧ W.weight u g = p)).map
          fun g => (u, g)
      else none
  (fun v =>
      match st.1 v with
      | some dv => some dv
      | none => if (findParent v).isSome then some (d + 1) else none,
    fun v =>
      match st.1 v with
      | some _ => st.2 v
      | none => findParent v)

/-- Run `k` layers `0, 1, ..., k - 1` of BFS. -/
def bfsLayers [DecidableEq R] (W : AdditiveValuation n m R) (p : R) (A : BundleAllocation n m) :
    ℕ → BFSState n m → BFSState n m
  | 0, st => st
  | k + 1, st => bfsLayer W p A k (bfsLayers W p A k st)

/-- Full `n`-layer BFS from source `s`. -/
def bfsRun [DecidableEq R] (W : AdditiveValuation n m R) (p : R) (A : BundleAllocation n m)
    (s : Fin n) : BFSState n m :=
  bfsLayers W p A n (bfsInit s)

/-- Reconstruct a chain of `(u, g, v)` moves backwards from `v` for `d` steps. -/
def reconstructChain (pred : Fin n → Option (Fin n × Fin m)) (v : Fin n) :
    ℕ → List (Fin n × Fin m × Fin n)
  | 0 => []
  | d + 1 =>
    match pred v with
    | some (u, g) => (u, g, v) :: reconstructChain pred u d
    | none => []

/-- Find an augmenting heavy alternating path from some source `s` to some target `t` with
`|A_s| + 2 ≤ |A_t|` and return the augmented allocation. -/
def findAugStep [DecidableEq R] (W : AdditiveValuation n m R) (p : R) (A : BundleAllocation n m) :
    Option (BundleAllocation n m) :=
  (List.finRange n).findSome? fun s =>
    let st := bfsRun W p A s
    (List.finRange n).findSome? fun t =>
      match st.1 t with
      | some d =>
        if (A.bundle s).card + 2 ≤ (A.bundle t).card then
          some (applyAugChain A (reconstructChain st.2 t d))
        else none
      | none => none

/-- Single iteration of the Algorithm 1 while-loop. -/
def binaryMaxNSWStep [DecidableEq R] (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) : BundleAllocation n m :=
  match findAugStep W p A with
  | some A' => A'
  | none => A

/-- **Algorithm 1 (`BinaryMaxNSW`, `main.tex:588-606`)**: starting from a maximum-cardinality
heavy-only allocation `initMaxHeavy W p`, iteratively augments heavy alternating paths improving
degree balance (`|A_s| + 2 ≤ |A_t|`) for `m * m` steps. -/
def binaryMaxNSW [DecidableEq R] (W : AdditiveValuation n m R) (p : R) : BundleAllocation n m :=
  (binaryMaxNSWStep W p)^[m * m] (initMaxHeavy W p)

/-- Sum of squared bundle sizes `∑_i |A_i|^2` (Lyapunov potential for Algorithm 1). -/
private def degSqPotential (A : BundleAllocation n m) : ℕ :=
  ∑ i : Fin n, (A.bundle i).card ^ 2

private structure BFSValidUpTo (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) (s : Fin n) (k : ℕ) (st : BFSState n m) : Prop where
  dist_src : st.1 s = some 0
  zero_eq : ∀ v, st.1 v = some 0 → v = s
  pred_spec : ∀ v d, st.1 v = some (d + 1) → d + 1 ≤ k →
    ∃ u g, st.2 v = some (u, g) ∧ st.1 u = some d ∧ g ∈ A.bundle v ∧ W.weight u g = p

private structure BFSValid (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) (s : Fin n) (k : ℕ) (st : BFSState n m) : Prop where
  upTo : BFSValidUpTo W p A s k st
  dist_le : ∀ v d, st.1 v = some d → d ≤ k

private theorem bfsInit_valid (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) (s : Fin n) :
    BFSValid W p A s 0 (bfsInit s) := by
  refine ⟨⟨by simp [bfsInit], fun v hv => ?_, fun v d hv hle => by omega⟩, fun v d hv => ?_⟩
  · simp only [bfsInit] at hv
    by_cases hvs : v = s
    · exact hvs
    · simp [hvs] at hv
  · simp only [bfsInit] at hv
    split_ifs at hv
    cases hv; omega

private theorem bfsLayer_preserves_some [DecidableEq R] {W : AdditiveValuation n m R} {p : R}
    {A : BundleAllocation n m} {d : ℕ} {st : BFSState n m} {v : Fin n} {dv : ℕ}
    (hv : st.1 v = some dv) :
    (bfsLayer W p A d st).1 v = some dv ∧ (bfsLayer W p A d st).2 v = st.2 v := by
  simp [bfsLayer, hv]

private theorem bfsLayer_valid [DecidableEq R] {W : AdditiveValuation n m R} {p : R}
    {A : BundleAllocation n m} {s : Fin n} {k : ℕ} {st : BFSState n m}
    (hv : BFSValid W p A s k st) :
    BFSValid W p A s (k + 1) (bfsLayer W p A k st) := by
  have hsrc : (bfsLayer W p A k st).1 s = some 0 :=
    (bfsLayer_preserves_some hv.upTo.dist_src).1
  refine ⟨⟨hsrc, fun v hv0 => ?_, fun v d hvd _ => ?_⟩, fun v d hvd => ?_⟩
  · cases hst : st.1 v with
    | some dv =>
      rw [(bfsLayer_preserves_some hst).1] at hv0
      cases hv0
      exact hv.upTo.zero_eq v hst
    | none =>
      simp only [bfsLayer, hst] at hv0
      split_ifs at hv0; cases hv0
  · cases hst : st.1 v with
    | some dv =>
      obtain ⟨h1, h2⟩ := bfsLayer_preserves_some (W := W) (p := p) (A := A) (d := k) hst
      rw [h1] at hvd
      cases hvd
      obtain ⟨u, g, hp, hu, hgA, hgw⟩ := hv.upTo.pred_spec v d hst (hv.dist_le v (d + 1) hst)
      exact ⟨u, g, h2 ▸ hp, (bfsLayer_preserves_some hu).1, hgA, hgw⟩
    | none =>
      simp only [bfsLayer, hst] at hvd
      split_ifs at hvd with hsome
      cases hvd
      obtain ⟨⟨u, g⟩, hfp⟩ := Option.isSome_iff_exists.1 hsome
      obtain ⟨u', _, hu'⟩ := List.exists_of_findSome?_eq_some hfp
      split_ifs at hu' with hu'd
      rw [Option.map_eq_some_iff] at hu'
      obtain ⟨g', hg'find, hg'eq⟩ := hu'
      cases hg'eq
      have hg'dec := List.find?_some hg'find
      have hg'p : g ∈ A.bundle v ∧ W.weight u g = p := of_decide_eq_true hg'dec
      refine ⟨u, g, ?_, (bfsLayer_preserves_some hu'd).1, hg'p.1, hg'p.2⟩
      simp only [bfsLayer, hst]
      exact hfp
  · cases hst : st.1 v with
    | some dv =>
      rw [(bfsLayer_preserves_some hst).1] at hvd
      have hdveq : dv = d := Option.some.inj hvd
      exact (hv.dist_le v d (hdveq ▸ hst)).trans (Nat.le_succ k)
    | none =>
      simp only [bfsLayer, hst] at hvd
      split_ifs at hvd; cases hvd
      exact le_rfl

private theorem bfsLayers_valid [DecidableEq R] (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) (s : Fin n) (k : ℕ) :
    BFSValid W p A s k (bfsLayers W p A k (bfsInit s)) := by
  induction k with
  | zero => exact bfsInit_valid W p A s
  | succ k ih => exact bfsLayer_valid ih

private theorem bfsLayers_mono_some [DecidableEq R] {W : AdditiveValuation n m R} {p : R}
    {A : BundleAllocation n m} {s : Fin n} {v : Fin n} {d k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (h1 : (bfsLayers W p A k₁ (bfsInit s)).1 v = some d) :
    (bfsLayers W p A k₂ (bfsInit s)).1 v = some d := by
  induction hle with
  | refl => exact h1
  | step _ ih => exact (bfsLayer_preserves_some ih).1

private theorem bfsLayers_exact_layer [DecidableEq R] {W : AdditiveValuation n m R} {p : R}
    {A : BundleAllocation n m} {s : Fin n} :
    ∀ (k : ℕ) (v : Fin n) (d : ℕ),
      (bfsLayers W p A k (bfsInit s)).1 v = some d →
      (bfsLayers W p A d (bfsInit s)).1 v = some d := by
  intro k
  induction k with
  | zero =>
    intro v d hv
    have hd0 : d = 0 := Nat.le_zero.1 ((bfsLayers_valid W p A s 0).dist_le v d hv)
    subst hd0; exact hv
  | succ k ih =>
    intro v d hv
    cases hprev : (bfsLayers W p A k (bfsInit s)).1 v with
    | some dv =>
      rw [bfsLayers, (bfsLayer_preserves_some hprev).1] at hv
      have hdveq : dv = d := Option.some.inj hv
      exact ih v d (hdveq ▸ hprev)
    | none =>
      have hv' : (bfsLayer W p A k (bfsLayers W p A k (bfsInit s))).1 v = some d := hv
      simp only [bfsLayer, hprev] at hv'
      split_ifs at hv' with hsome
      cases hv'
      exact hv

private theorem bfsLayers_complete [DecidableEq R] {W : AdditiveValuation n m R} {p : R}
    {A : BundleAllocation n m} {s : Fin n} {d : ℕ} {t : Fin n}
    (hr : HeavyReachIn W p A s d t) :
    ∀ k, d ≤ k → ∃ d' ≤ d, (bfsLayers W p A k (bfsInit s)).1 t = some d' := by
  induction hr with
  | zero =>
    intro k _
    exact ⟨0, le_rfl, (bfsLayers_valid W p A s k).upTo.dist_src⟩
  | @step d u v hsu huv ih =>
    intro k hdk
    obtain ⟨d', hd'le, hu_d⟩ := ih d le_rfl
    have hu_exact : (bfsLayers W p A d' (bfsInit s)).1 u = some d' :=
      bfsLayers_exact_layer d u d' hu_d
    cases hv_prev : (bfsLayers W p A d' (bfsInit s)).1 v with
    | some dv =>
      have hdv_le : dv ≤ d' := (bfsLayers_valid W p A s d').dist_le v dv hv_prev
      exact ⟨dv, by omega, bfsLayers_mono_some (by omega) hv_prev⟩
    | none =>
      obtain ⟨g, hgA, hgw⟩ := huv
      have hfp_ne : ((List.finRange n).findSome? fun u' =>
          if (bfsLayers W p A d' (bfsInit s)).1 u' = some d' then
            ((List.finRange m).find? fun g' =>
              decide (g' ∈ A.bundle v ∧ W.weight u' g' = p)).map fun g' => (u', g')
          else none) ≠ none := by
        intro hnone
        have hu_none := List.findSome?_eq_none_iff.1 hnone u (List.mem_finRange u)
        rw [ite_eq_left hu_exact, Option.map_eq_none_iff] at hu_none
        have hg_none := List.find?_eq_none.1 hu_none g (List.mem_finRange g)
        exact hg_none (decide_eq_true ⟨hgA, hgw⟩)
      have hsome : ((List.finRange n).findSome? fun u' =>
          if (bfsLayers W p A d' (bfsInit s)).1 u' = some d' then
            ((List.finRange m).find? fun g' =>
              decide (g' ∈ A.bundle v ∧ W.weight u' g' = p)).map fun g' => (u', g')
          else none).isSome = true :=
        Option.isSome_iff_ne_none.2 hfp_ne
      have hv_next : (bfsLayers W p A (d' + 1) (bfsInit s)).1 v = some (d' + 1) := by
        simp only [bfsLayers, bfsLayer, hv_prev, hsome, ↓reduceIte]
      exact ⟨d' + 1, by omega, bfsLayers_mono_some (by omega) hv_next⟩

private theorem applyAugChain_reconstruct {W : AdditiveValuation n m R} {p : R}
    {s : Fin n} {st : BFSState n m} :
    ∀ (d : ℕ) (A : BundleAllocation n m) (t : Fin n),
      0 < d →
      BFSValidUpTo W p A s d st →
      st.1 t = some d →
      let A' := applyAugChain A (reconstructChain st.2 t d)
      A'.allocatedGoods = A.allocatedGoods ∧
      (IsHeavyOnly W p A → IsHeavyOnly W p A') ∧
      s ≠ t ∧
      (A'.bundle s).card = (A.bundle s).card + 1 ∧
      (A'.bundle t).card + 1 = (A.bundle t).card ∧
      (∀ w : Fin n, w ≠ s → w ≠ t → (A'.bundle w).card = (A.bundle w).card) := by
  intro d
  induction d with
  | zero => intro _ _ hd; omega
  | succ d ih =>
    intro A t _ hval ht
    obtain ⟨u, g, hpred, hu, hgA, hgw⟩ := hval.pred_spec t d ht le_rfl
    have htu : t ≠ u := fun hEq => by
      subst hEq; rw [ht] at hu; cases hu
    have hst : s ≠ t := fun hEq => by
      subst hEq; rw [hval.dist_src] at ht; cases ht
    let A1 := moveGood A t u g
    have hA1_eq : A1 = A.transferGood t u g hgA := dite_eq_left hgA
    have hA1_goods : A1.allocatedGoods = A.allocatedGoods := by
      rw [hA1_eq]; ext x
      simp only [BundleAllocation.mem_allocatedGoods]
      constructor
      · rintro ⟨k, hk⟩
        by_cases hku : k = u
        · subst k
          rw [BundleAllocation.transferGood_bundle_target, Finset.mem_insert] at hk
          rcases hk with rfl | hxu
          · exact ⟨t, hgA⟩
          · exact ⟨u, hxu⟩
        · by_cases hkt : k = t
          · subst k
            rw [BundleAllocation.transferGood_bundle_source A g hgA htu, Finset.mem_sdiff] at hk
            exact ⟨t, hk.1⟩
          · rw [BundleAllocation.transferGood_bundle_other A g hgA hku hkt] at hk
            exact ⟨k, hk⟩
      · rintro ⟨k, hk⟩
        by_cases hxg : x = g
        · subst x; exact ⟨u, by simp⟩
        · by_cases hku : k = u
          · subst k; exact ⟨u, by simp [hk]⟩
          · by_cases hkt : k = t
            · subst k
              refine ⟨t, ?_⟩
              rw [BundleAllocation.transferGood_bundle_source A g hgA htu]
              exact Finset.mem_sdiff.2 ⟨hk, Finset.notMem_singleton.2 hxg⟩
            · refine ⟨k, ?_⟩
              rw [BundleAllocation.transferGood_bundle_other A g hgA hku hkt]
              exact hk
    have hA1_heavy : IsHeavyOnly W p A → IsHeavyOnly W p A1 := by
      intro hH
      rw [hA1_eq, isHeavyOnly_iff]
      intro k x hx
      by_cases hku : k = u
      · subst k
        rw [BundleAllocation.transferGood_bundle_target, Finset.mem_insert] at hx
        rcases hx with rfl | hxu
        · exact hgw
        · exact isHeavyOnly_iff.1 hH u x hxu
      · by_cases hkt : k = t
        · subst k
          rw [BundleAllocation.transferGood_bundle_source A g hgA htu, Finset.mem_sdiff] at hx
          exact isHeavyOnly_iff.1 hH t x hx.1
        · rw [BundleAllocation.transferGood_bundle_other A g hgA hku hkt] at hx
          exact isHeavyOnly_iff.1 hH k x hx
    have hgu_not : g ∉ A.bundle u := fun h => htu (A.eq_of_mem_bundle hgA h)
    have hA1_u : (A1.bundle u).card = (A.bundle u).card + 1 := by
      rw [hA1_eq, BundleAllocation.transferGood_bundle_target, Finset.card_insert_of_notMem hgu_not]
    have hA1_t : (A1.bundle t).card + 1 = (A.bundle t).card := by
      rw [hA1_eq, BundleAllocation.transferGood_bundle_source A g hgA htu,
        Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hgA), Finset.card_singleton]
      have := Finset.card_pos.2 ⟨g, hgA⟩; omega
    have hA1_other : ∀ w : Fin n, w ≠ u → w ≠ t → (A1.bundle w).card = (A.bundle w).card :=
      fun w hwu hwt => by rw [hA1_eq, BundleAllocation.transferGood_bundle_other A g hgA hwu hwt]
    have hchain : applyAugChain A (reconstructChain st.2 t (d + 1)) =
        applyAugChain A1 (reconstructChain st.2 u d) := by
      simp only [reconstructChain, hpred, applyAugChain, A1]
    cases d with
    | zero =>
      have hus : u = s := hval.zero_eq u hu
      subst u
      have hch0 : applyAugChain A (reconstructChain st.2 t 1) = A1 := by
        simp only [reconstructChain, hpred, applyAugChain, A1]
      rw [hch0]
      exact ⟨hA1_goods, hA1_heavy, hst, hA1_u, hA1_t, hA1_other⟩
    | succ d' =>
      have hsu : s ≠ u := fun hEq => by
        subst hEq; rw [hval.dist_src] at hu; cases hu
      have hval1 : BFSValidUpTo W p A1 s (d' + 1) st := by
        refine ⟨hval.dist_src, hval.zero_eq, fun v r hv hle => ?_⟩
        obtain ⟨u', g', hp', hu', hg'A, hg'w⟩ := hval.pred_spec v r hv (by omega)
        have hvt : v ≠ t := fun hEq => by
          subst hEq; rw [ht] at hv; cases hv; omega
        have hg'A1 : g' ∈ A1.bundle v := by
          rw [hA1_eq]
          by_cases hvu : v = u
          · subst v; rw [BundleAllocation.transferGood_bundle_target]
            exact Finset.mem_insert_of_mem hg'A
          · rw [BundleAllocation.transferGood_bundle_other A g hgA hvu hvt]
            exact hg'A
        exact ⟨u', g', hp', hu', hg'A1, hg'w⟩
      obtain ⟨h2_goods, h2_heavy, _, h2_s, h2_u, h2_other⟩ := ih A1 u (Nat.succ_pos d') hval1 hu
      rw [hchain]
      refine ⟨h2_goods.trans hA1_goods, fun hH => h2_heavy (hA1_heavy hH), hst, ?_, ?_, ?_⟩
      · rw [h2_s, hA1_other s hsu hst]
      · rw [h2_other t hst.symm htu, hA1_t]
      · intro w hws hwt
        by_cases hwu : w = u
        · subst w; omega
        · rw [h2_other w hws hwu, hA1_other w hwu hwt]

private theorem degSqPotential_le_sq_card (A : BundleAllocation n m) :
    degSqPotential A ≤ m * m := by
  have hsum : ∑ i : Fin n, (A.bundle i).card ≤ m := by
    rw [← card_allocatedGoods_eq_sum_card]
    simpa using Finset.card_le_univ A.allocatedGoods
  have hsq : degSqPotential A ≤ (∑ i : Fin n, (A.bundle i).card) ^ 2 := by
    rw [degSqPotential, sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [sq, Finset.mul_sum]
    exact Finset.single_le_sum (f := fun j : Fin n => (A.bundle i).card * (A.bundle j).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  calc degSqPotential A ≤ (∑ i : Fin n, (A.bundle i).card) ^ 2 := hsq
    _ = (∑ i : Fin n, (A.bundle i).card) * (∑ i : Fin n, (A.bundle i).card) := sq _
    _ ≤ m * m := Nat.mul_le_mul hsum hsum

private theorem findAugStep_some_spec [DecidableEq R] {W : AdditiveValuation n m R} {p : R}
    {A A' : BundleAllocation n m} (hstep : findAugStep W p A = some A') :
    A'.allocatedGoods = A.allocatedGoods ∧
      (IsHeavyOnly W p A → IsHeavyOnly W p A') ∧
      degSqPotential A' + 2 ≤ degSqPotential A := by
  obtain ⟨s, _, hs⟩ := List.exists_of_findSome?_eq_some hstep
  obtain ⟨t, _, ht⟩ := List.exists_of_findSome?_eq_some hs
  cases hd : (bfsRun W p A s).1 t with
  | none => simp [hd] at ht
  | some d =>
    simp only [hd] at ht
    split_ifs at ht with hgap
    cases ht
    have hval := bfsLayers_valid W p A s n
    have hd_le : d ≤ n := hval.dist_le t d hd
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      subst hd0
      have hts : t = s := hval.upTo.zero_eq t hd
      subst hts; omega
    have hval_d : BFSValidUpTo W p A s d (bfsRun W p A s) :=
      ⟨hval.upTo.dist_src, hval.upTo.zero_eq, fun v r hv hle =>
        hval.upTo.pred_spec v r hv (hle.trans hd_le)⟩
    obtain ⟨hgoods, hheavy, hst, hs_card, ht_card, hother⟩ :=
      applyAugChain_reconstruct d A t hd_pos hval_d hd
    refine ⟨hgoods, hheavy, ?_⟩
    let S : Finset (Fin n) := Finset.univ
    have ht_er : t ∈ S.erase s := Finset.mem_erase.2 ⟨hst.symm, Finset.mem_univ t⟩
    have hexp (X : BundleAllocation n m) :
        degSqPotential X = (X.bundle s).card ^ 2 + (X.bundle t).card ^ 2 +
          ∑ w ∈ (S.erase s).erase t, (X.bundle w).card ^ 2 := by
      rw [degSqPotential, ← Finset.add_sum_erase S _ (Finset.mem_univ s),
        ← Finset.add_sum_erase (S.erase s) _ ht_er, add_assoc]
    have hrest : ∑ w ∈ (S.erase s).erase t,
          ((applyAugChain A (reconstructChain (bfsRun W p A s).2 t d)).bundle w).card ^ 2 =
        ∑ w ∈ (S.erase s).erase t, (A.bundle w).card ^ 2 := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have hwt : w ≠ t := (Finset.mem_erase.1 hw).1
      have hws : w ≠ s := (Finset.mem_erase.1 (Finset.mem_erase.1 hw).2).1
      rw [hother w hws hwt]
    rw [hexp _, hexp A, hrest]
    set a := (A.bundle s).card
    set b := (A.bundle t).card
    set a' := ((applyAugChain A (reconstructChain (bfsRun W p A s).2 t d)).bundle s).card
    set b' := ((applyAugChain A (reconstructChain (bfsRun W p A s).2 t d)).bundle t).card
    have hsq_drop : a' ^ 2 + b' ^ 2 + 2 ≤ a ^ 2 + b ^ 2 := by
      have ha' : a' = a + 1 := hs_card
      have hb : b = b' + 1 := ht_card.symm
      rw [ha', hb]
      nlinarith
    omega

private theorem findAugStep_none_spec [DecidableEq R] {W : AdditiveValuation n m R} {p : R}
    {A : BundleAllocation n m} (hnone : findAugStep W p A = none) :
    ∀ s t : Fin n, HeavyReach W p A s t → (A.bundle t).card ≤ (A.bundle s).card + 1 := by
  intro s t hr
  obtain ⟨d, hdn, hrd⟩ := heavyReach_lt_card hr
  obtain ⟨d', _, ht⟩ := bfsLayers_complete hrd n hdn.le
  have hs_none := List.findSome?_eq_none_iff.1 hnone s (List.mem_finRange s)
  have ht_none := List.findSome?_eq_none_iff.1 hs_none t (List.mem_finRange t)
  simp only [bfsRun, ht] at ht_none
  by_contra hlt
  have hgap : (A.bundle s).card + 2 ≤ (A.bundle t).card := by omega
  simp [hgap] at ht_none

/-- Specification of Algorithm 1 (`binaryMaxNSW`): the output is heavy-only, allocates every
heavy-eligible good, and admits no heavy augmenting path from `s` to `t` with `|A_s| + 2 ≤ |A_t|`.
-/
theorem binaryMaxNSW_spec [DecidableEq R] (W : AdditiveValuation n m R) (p : R) :
    IsHeavyOnly W p (binaryMaxNSW W p) ∧
      (∀ g : Fin m, (∃ i : Fin n, W.weight i g = p) → g ∈ (binaryMaxNSW W p).allocatedGoods) ∧
      (∀ s t : Fin n, HeavyReach W p (binaryMaxNSW W p) s t →
        ((binaryMaxNSW W p).bundle t).card ≤ ((binaryMaxNSW W p).bundle s).card + 1) := by
  have hstep_inv : ∀ k : ℕ,
      let A := (binaryMaxNSWStep W p)^[k] (initMaxHeavy W p)
      IsHeavyOnly W p A ∧
      A.allocatedGoods = (initMaxHeavy W p).allocatedGoods ∧
      (findAugStep W p A = none ∨
        degSqPotential A + 2 * k ≤ degSqPotential (initMaxHeavy W p)) := by
    intro k
    induction k with
    | zero =>
      exact ⟨isHeavyOnly_initMaxHeavy W p, rfl, Or.inr (by simp)⟩
    | succ k ih =>
      obtain ⟨hH, hgoods, hpot⟩ := ih
      simp only [Function.iterate_succ_apply']
      cases hfa : findAugStep W p ((binaryMaxNSWStep W p)^[k] (initMaxHeavy W p)) with
      | none =>
        have hEq : binaryMaxNSWStep W p ((binaryMaxNSWStep W p)^[k] (initMaxHeavy W p)) =
            (binaryMaxNSWStep W p)^[k] (initMaxHeavy W p) := by
          simp [binaryMaxNSWStep, hfa]
        rw [hEq]
        exact ⟨hH, hgoods, Or.inl hfa⟩
      | some A' =>
        have hEq : binaryMaxNSWStep W p ((binaryMaxNSWStep W p)^[k] (initMaxHeavy W p)) = A' := by
          simp [binaryMaxNSWStep, hfa]
        rw [hEq]
        obtain ⟨hA'g, hA'H, hdrop⟩ := findAugStep_some_spec hfa
        refine ⟨hA'H hH, hA'g.trans hgoods, Or.inr ?_⟩
        rcases hpot with hnone | hle
        · rw [hfa] at hnone; cases hnone
        · omega
  obtain ⟨hH, hgoods, hpot⟩ := hstep_inv (m * m)
  have hnone : findAugStep W p (binaryMaxNSW W p) = none := by
    rcases hpot with h | hle
    · exact h
    · cases hfa : findAugStep W p (binaryMaxNSW W p) with
      | none => rfl
      | some A' =>
        obtain ⟨_, _, hdrop⟩ := findAugStep_some_spec hfa
        have hbound := degSqPotential_le_sq_card (initMaxHeavy W p)
        change degSqPotential (binaryMaxNSW W p) + 2 * (m * m) ≤ _ at hle
        omega
  refine ⟨hH, fun g hg => ?_, findAugStep_none_spec hnone⟩
  rw [binaryMaxNSW, hgoods]
  exact mem_allocatedGoods_initMaxHeavy.2 hg

private theorem allocatedGoods_of_isHeavyMaxNashWelfare [DecidableEq R]
    {W : AdditiveValuation n m R} {p : R} {O : BundleAllocation n m}
    (hO : IsHeavyMaxNashWelfare W p O) :
    ∀ g : Fin m, (∃ i : Fin n, W.weight i g = p) → g ∈ O.allocatedGoods := by
  obtain ⟨hOH, hpos, hprod⟩ := isHeavyMaxNashWelfare_iff.1 hO
  intro g ⟨i, hi⟩
  by_contra hg
  let O' := O.giveGood i g hg
  have hO'H : IsHeavyOnly W p O' := by
    rw [isHeavyOnly_iff]; intro k x hx
    by_cases hki : k = i
    · subst k; rw [BundleAllocation.giveGood_bundle_self, Finset.mem_insert] at hx
      exact hx.elim (fun h => h ▸ hi) (isHeavyOnly_iff.1 hOH i x)
    · rw [BundleAllocation.giveGood_bundle_of_ne O g hg hki] at hx
      exact isHeavyOnly_iff.1 hOH k x hx
  have hval_k (k : Fin n) :
      (binaryValuation W p).bundleVal k (O.bundle k) ≤
        (binaryValuation W p).bundleVal k (O'.bundle k) := by
    rw [bundleVal_binaryValuation, bundleVal_binaryValuation,
      heavyDegree_of_isHeavyOnly hOH, heavyDegree_of_isHeavyOnly hO'H]
    by_cases hki : k = i
    · subst k
      have hgi : g ∉ O.bundle i := fun h => hg (BundleAllocation.mem_allocatedGoods.2 ⟨i, h⟩)
      rw [BundleAllocation.giveGood_bundle_self, Finset.card_insert_of_notMem hgi]; omega
    · rw [BundleAllocation.giveGood_bundle_of_ne O g hg hki]
  have hval_i : (binaryValuation W p).bundleVal i (O.bundle i) <
      (binaryValuation W p).bundleVal i (O'.bundle i) := by
    rw [bundleVal_binaryValuation, bundleVal_binaryValuation,
      heavyDegree_of_isHeavyOnly hOH, heavyDegree_of_isHeavyOnly hO'H]
    have hgi : g ∉ O.bundle i := fun h => hg (BundleAllocation.mem_allocatedGoods.2 ⟨i, h⟩)
    rw [BundleAllocation.giveGood_bundle_self, Finset.card_insert_of_notMem hgi]; omega
  have hlt := ltMNW_of_perm_le_of_exists_lt (Equiv.refl (Fin n)) hval_k hval_i
  rcases ltMNW_iff.1 hlt with hc | ⟨heq, hp⟩
  · exact not_lt_of_ge (hpos O' hO'H) hc
  · exact not_lt_of_ge (hprod O' hO'H heq.symm) hp

private theorem allocatedGoods_of_isLeximaxHeavy [DecidableEq R] {W : AdditiveValuation n m R}
    {p : R} {L : BundleAllocation n m} (hL : IsLeximaxHeavy W p L) :
    ∀ g : Fin m, (∃ i : Fin n, W.weight i g = p) → g ∈ L.allocatedGoods := by
  obtain ⟨hLH, hlex⟩ := isLeximaxHeavy_iff.1 hL
  intro g ⟨i, hi⟩
  by_contra hg
  let L' := L.giveGood i g hg
  have hL'H : IsHeavyOnly W p L' := by
    rw [isHeavyOnly_iff]; intro k x hx
    by_cases hki : k = i
    · subst k; rw [BundleAllocation.giveGood_bundle_self, Finset.mem_insert] at hx
      exact hx.elim (fun h => h ▸ hi) (isHeavyOnly_iff.1 hLH i x)
    · rw [BundleAllocation.giveGood_bundle_of_ne L g hg hki] at hx
      exact isHeavyOnly_iff.1 hLH k x hx
  have hle : ∀ k : Fin n, heavyDegree W p L k ≤ heavyDegree W p L' k := fun k => by
    rw [heavyDegree_of_isHeavyOnly hLH, heavyDegree_of_isHeavyOnly hL'H]
    by_cases hki : k = i
    · subst k
      have hgi : g ∉ L.bundle i := fun h => hg (BundleAllocation.mem_allocatedGoods.2 ⟨i, h⟩)
      rw [BundleAllocation.giveGood_bundle_self, Finset.card_insert_of_notMem hgi]; omega
    · rw [BundleAllocation.giveGood_bundle_of_ne L g hg hki]
  have hlt : heavyDegree W p L i < heavyDegree W p L' i := by
    rw [heavyDegree_of_isHeavyOnly hLH, heavyDegree_of_isHeavyOnly hL'H]
    have hgi : g ∉ L.bundle i := fun h => hg (BundleAllocation.mem_allocatedGoods.2 ⟨i, h⟩)
    rw [BundleAllocation.giveGood_bundle_self, Finset.card_insert_of_notMem hgi]; omega
  have hgt : LexGt (heavyProfile W p L') (heavyProfile W p L) := by
    rw [heavyProfile_eq_sortedVec, heavyProfile_eq_sortedVec]
    exact lexGt_sortedVec_of_le_of_lt hle ⟨i, hlt⟩
  exact hlex L' hL'H hgt

private theorem exists_isHeavyMaxNashWelfare [DecidableEq R] (W : AdditiveValuation n m R) (p : R) :
    ∃ O : BundleAllocation n m, IsHeavyMaxNashWelfare W p O := by
  classical
  have _ : Finite (BundleAllocation n m) := finite_bundleAllocation n m
  have _ : Fintype (BundleAllocation n m) := Fintype.ofFinite _
  let S := Finset.univ.filter fun B : BundleAllocation n m => IsHeavyOnly W p B
  have hSne : S.Nonempty := ⟨BundleAllocation.empty,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, isHeavyOnly_empty W p⟩⟩
  obtain ⟨B₀, hB₀, hmax_pos⟩ :=
    Finset.exists_max_image S (fun B => ((binaryValuation W p).posAgents B).card) hSne
  let S' := S.filter fun B =>
    ((binaryValuation W p).posAgents B).card = ((binaryValuation W p).posAgents B₀).card
  have hS'ne : S'.Nonempty := ⟨B₀, Finset.mem_filter.2 ⟨hB₀, rfl⟩⟩
  obtain ⟨O, hO, hmax_prod⟩ :=
    Finset.exists_max_image S' (fun B => (binaryValuation W p).nashProduct B) hS'ne
  obtain ⟨hOS, hOpos⟩ := Finset.mem_filter.1 hO
  refine ⟨O, isHeavyMaxNashWelfare_iff.2 ⟨(Finset.mem_filter.1 hOS).2, fun B hB => ?_,
    fun B hB hBpos => ?_⟩⟩
  · rw [hOpos]; exact hmax_pos B (Finset.mem_filter.2 ⟨Finset.mem_univ _, hB⟩)
  · exact hmax_prod B (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hB⟩,
      hBpos.trans hOpos⟩)

private theorem leMNW_binary_of_transfer [DecidableEq R] {W : AdditiveValuation n m R} {p : R}
    {O O' : BundleAllocation n m} (hOH : IsHeavyOnly W p O) (hO'H : IsHeavyOnly W p O')
    {i j : Fin n} (hij : i ≠ j)
    (hOi : (O'.bundle i).card = (O.bundle i).card + 1)
    (hOj : (O'.bundle j).card + 1 = (O.bundle j).card)
    (hOk : ∀ k, k ≠ i → k ≠ j → (O'.bundle k).card = (O.bundle k).card)
    (hle : (O.bundle i).card + 1 ≤ (O.bundle j).card) :
    LeMNW (binaryValuation W p) O O' := by
  have hval (X : BundleAllocation n m) (hX : IsHeavyOnly W p X) (k : Fin n) :
      (binaryValuation W p).bundleVal k (X.bundle k) = ((X.bundle k).card : ℤ) := by
    rw [bundleVal_binaryValuation, heavyDegree_of_isHeavyOnly hX]
  by_cases hdiff1 : (O.bundle i).card + 1 = (O.bundle j).card
  · refine leMNW_of_perm_le (Equiv.swap i j) fun k => ?_
    rw [hval O hOH, hval O' hO'H]
    by_cases hki : k = i
    · subst k; simp only [Equiv.swap_apply_left]; omega
    · by_cases hkj : k = j
      · subst k; simp only [Equiv.swap_apply_right]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj, hOk k hki hkj]
  · refine (ltMNW_of_pair_improve hij (fun k hki hkj => ?_) ?_ ?_ ?_).le
    · rw [hval O hOH, hval O' hO'H, hOk k hki hkj]
    · rw [hval O' hO'H]; omega
    · rw [hval O' hO'H]; omega
    · rw [hval O hOH i, hval O hOH j, hval O' hO'H i, hval O' hO'H j]
      by_cases hi0 : (O.bundle i).card = 0
      · exact Or.inl (by simp [hi0])
      · right; right
        have hOiZ : ((O'.bundle i).card : ℤ) = ((O.bundle i).card : ℤ) + 1 := by exact_mod_cast hOi
        have hOjZ : ((O'.bundle j).card : ℤ) + 1 = ((O.bundle j).card : ℤ) := by exact_mod_cast hOj
        have hgapZ : ((O.bundle i).card : ℤ) + 2 ≤ ((O.bundle j).card : ℤ) := by omega
        nlinarith

/-- Any heavy-only allocation allocating all heavy-eligible goods with no augmenting heavy reach
is `IsHeavyMaxNashWelfare`. -/
theorem isHeavyMaxNashWelfare_of_no_aug [DecidableEq R] {W : AdditiveValuation n m R} {p : R}
    {A : BundleAllocation n m} (hAH : IsHeavyOnly W p A)
    (hAall : ∀ g : Fin m, (∃ i : Fin n, W.weight i g = p) → g ∈ A.allocatedGoods)
    (hnoaug : ∀ s t : Fin n, HeavyReach W p A s t → (A.bundle t).card ≤ (A.bundle s).card + 1) :
    IsHeavyMaxNashWelfare W p A := by
  classical
  have _ : Finite (BundleAllocation n m) := finite_bundleAllocation n m
  have _ : Fintype (BundleAllocation n m) := Fintype.ofFinite _
  let S := Finset.univ.filter fun O : BundleAllocation n m => IsHeavyMaxNashWelfare W p O
  have hSne : S.Nonempty := by
    obtain ⟨O₀, hO₀⟩ := exists_isHeavyMaxNashWelfare W p
    exact ⟨O₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hO₀⟩⟩
  obtain ⟨O, hOmem, hmin⟩ := Finset.exists_min_image S (fun O => allocDist A O) hSne
  have hO : IsHeavyMaxNashWelfare W p O := (Finset.mem_filter.1 hOmem).2
  have hOH : IsHeavyOnly W p O := (isHeavyMaxNashWelfare_iff.1 hO).1
  suffices hEq : A = O by rwa [hEq]
  by_contra hne
  have hgoods : A.allocatedGoods = O.allocatedGoods := by
    ext g; constructor
    · intro hg
      obtain ⟨i, hi⟩ := BundleAllocation.mem_allocatedGoods.1 hg
      exact allocatedGoods_of_isHeavyMaxNashWelfare hO g ⟨i, isHeavyOnly_iff.1 hAH i g hi⟩
    · intro hg
      obtain ⟨i, hi⟩ := BundleAllocation.mem_allocatedGoods.1 hg
      exact hAall g ⟨i, isHeavyOnly_iff.1 hOH i g hi⟩
  rcases altDecomp_same_goods (W := W) (p := p) hne hgoods with hcyc | hpath
  · obtain ⟨_, _, O', hH', _, hdeg', hdist'⟩ := hcyc
    have hO'H : IsHeavyOnly W p O' := hH' hAH hOH
    have hle : LeMNW (binaryValuation W p) O O' := leMNW_of_perm_le (Equiv.refl (Fin n)) fun k => by
      rw [bundleVal_binaryValuation, bundleVal_binaryValuation,
        heavyDegree_of_isHeavyOnly hOH, heavyDegree_of_isHeavyOnly hO'H, hdeg' k]
      exact le_rfl
    have hO'opt : IsHeavyMaxNashWelfare W p O' := by
      obtain ⟨_, hpos, hprod⟩ := isHeavyMaxNashWelfare_iff.1 hO
      refine isHeavyMaxNashWelfare_iff.2 ⟨hO'H, fun B hB => ?_, fun B hB hBpos => ?_⟩
      · rcases leMNW_iff.1 hle with hlt | ⟨heq, _⟩
        · exact (hpos B hB).trans hlt.le
        · exact heq ▸ hpos B hB
      · rcases leMNW_iff.1 hle with hlt | ⟨heq, hple⟩
        · exact absurd (hpos O' hO'H) (not_le_of_gt hlt)
        · exact (hprod B hB (hBpos.trans heq.symm)).trans hple
    have := hmin O' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hO'opt⟩)
    omega
  · obtain ⟨vs, i, j, hp, hev, hhead, hlast, hfirst, hij, hlt_i, hlt_j,
      _, O', hH', _, _, _, _, _, hBi, hBj, hBk, _, hdist'⟩ := hpath
    have hO'H : IsHeavyOnly W p O' := (hH' hAH hOH).2
    have hnot_le : ¬ (O.bundle i).card + 1 ≤ (O.bundle j).card := by
      intro hle_ij
      have hle := leMNW_binary_of_transfer hOH hO'H hij hBi hBj hBk hle_ij
      have hO'opt : IsHeavyMaxNashWelfare W p O' := by
        obtain ⟨_, hpos, hprod⟩ := isHeavyMaxNashWelfare_iff.1 hO
        refine isHeavyMaxNashWelfare_iff.2 ⟨hO'H, fun B hB => ?_, fun B hB hBpos => ?_⟩
        · rcases leMNW_iff.1 hle with hlt | ⟨heq, _⟩
          · exact (hpos B hB).trans hlt.le
          · exact heq ▸ hpos B hB
        · rcases leMNW_iff.1 hle with hlt | ⟨heq, hple⟩
          · exact absurd (hpos O' hO'H) (not_le_of_gt hlt)
          · exact (hprod B hB (hBpos.trans heq.symm)).trans hple
      have := hmin O' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hO'opt⟩)
      omega
    have hreach : HeavyReach W p A j i :=
      heavyReach_of_twoAllocAltPath hOH hp hev hhead hlast hfirst
    have := hnoaug j i hreach
    omega

/-- Any heavy-only allocation allocating all heavy-eligible goods with no augmenting heavy reach
is `IsLeximaxHeavy`. -/
theorem isLeximaxHeavy_of_no_aug [DecidableEq R] {W : AdditiveValuation n m R} {p : R}
    {A : BundleAllocation n m} (hAH : IsHeavyOnly W p A)
    (hAall : ∀ g : Fin m, (∃ i : Fin n, W.weight i g = p) → g ∈ A.allocatedGoods)
    (hnoaug : ∀ s t : Fin n, HeavyReach W p A s t → (A.bundle t).card ≤ (A.bundle s).card + 1) :
    IsLeximaxHeavy W p A := by
  classical
  have _ : Finite (BundleAllocation n m) := finite_bundleAllocation n m
  have _ : Fintype (BundleAllocation n m) := Fintype.ofFinite _
  let S := Finset.univ.filter fun L : BundleAllocation n m => IsLeximaxHeavy W p L
  have hSne : S.Nonempty := by
    obtain ⟨L₀, hL₀⟩ := exists_isLeximaxHeavy W p
    exact ⟨L₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hL₀⟩⟩
  obtain ⟨L, hLmem, hmin⟩ := Finset.exists_min_image S (fun L => allocDist A L) hSne
  have hL : IsLeximaxHeavy W p L := (Finset.mem_filter.1 hLmem).2
  have hLH : IsHeavyOnly W p L := (isLeximaxHeavy_iff.1 hL).1
  suffices hEq : A = L by rwa [hEq]
  by_contra hne
  have hgoods : A.allocatedGoods = L.allocatedGoods := by
    ext g; constructor
    · intro hg
      obtain ⟨i, hi⟩ := BundleAllocation.mem_allocatedGoods.1 hg
      exact allocatedGoods_of_isLeximaxHeavy hL g ⟨i, isHeavyOnly_iff.1 hAH i g hi⟩
    · intro hg
      obtain ⟨i, hi⟩ := BundleAllocation.mem_allocatedGoods.1 hg
      exact hAall g ⟨i, isHeavyOnly_iff.1 hLH i g hi⟩
  rcases altDecomp_same_goods (W := W) (p := p) hne hgoods with hcyc | hpath
  · obtain ⟨_, _, L', hH', _, hdeg', hdist'⟩ := hcyc
    have hL'H : IsHeavyOnly W p L' := hH' hAH hLH
    have hprof : heavyProfile W p L' = heavyProfile W p L := by
      rw [heavyProfile_eq_sortedVec, heavyProfile_eq_sortedVec]
      congr 1; funext k
      rw [heavyDegree_of_isHeavyOnly hL'H, heavyDegree_of_isHeavyOnly hLH, hdeg' k]
    have hL'lex : IsLeximaxHeavy W p L' :=
      isLeximaxHeavy_iff.2 ⟨hL'H, fun B hB => hprof ▸ (isLeximaxHeavy_iff.1 hL).2 B hB⟩
    have := hmin L' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hL'lex⟩)
    omega
  · obtain ⟨vs, i, j, hp, hev, hhead, hlast, hfirst, hij, hlt_i, hlt_j,
      _, L', hH', _, _, _, _, _, hBi, hBj, hBk, _, hdist'⟩ := hpath
    have hL'H : IsHeavyOnly W p L' := (hH' hAH hLH).2
    have hnot_le : ¬ (L.bundle i).card + 1 ≤ (L.bundle j).card := by
      intro hle_ij
      by_cases hdiff1 : (L.bundle i).card + 1 = (L.bundle j).card
      · have hprof : heavyProfile W p L' = heavyProfile W p L := by
          rw [heavyProfile_eq_sortedVec, heavyProfile_eq_sortedVec]
          have h1 : heavyDegree W p L' = fun k => (L'.bundle k).card :=
            funext (heavyDegree_of_isHeavyOnly hL'H)
          have h2 : heavyDegree W p L = fun k => (L.bundle k).card :=
            funext (heavyDegree_of_isHeavyOnly hLH)
          rw [h1, h2]
          exact sortedVec_eq_of_transfer_diff_one hij hBi hBj hBk hdiff1.symm
        have hL'lex : IsLeximaxHeavy W p L' :=
          isLeximaxHeavy_iff.2 ⟨hL'H, fun B hB => hprof ▸ (isLeximaxHeavy_iff.1 hL).2 B hB⟩
        have := hmin L' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hL'lex⟩)
        omega
      · have hgt : LexGt (heavyProfile W p L') (heavyProfile W p L) := by
          rw [heavyProfile_eq_sortedVec, heavyProfile_eq_sortedVec]
          have h1 : heavyDegree W p L' = fun k => (L'.bundle k).card :=
            funext (heavyDegree_of_isHeavyOnly hL'H)
          have h2 : heavyDegree W p L = fun k => (L.bundle k).card :=
            funext (heavyDegree_of_isHeavyOnly hLH)
          rw [h1, h2]
          exact lexGt_sortedVec_of_transfer hij hBi hBj hBk (by omega)
        exact (isLeximaxHeavy_iff.1 hL).2 L' hL'H hgt
    have hreach : HeavyReach W p A j i :=
      heavyReach_of_twoAllocAltPath hLH hp hev hhead hlast hfirst
    have := hnoaug j i hreach
    omega

private theorem no_aug_of_isHeavyMaxNashWelfare [DecidableEq R] {W : AdditiveValuation n m R}
    {p : R} {O : BundleAllocation n m} (hO : IsHeavyMaxNashWelfare W p O) :
    ∀ s t : Fin n, HeavyReach W p O s t → (O.bundle t).card ≤ (O.bundle s).card + 1 := by
  have hOH : IsHeavyOnly W p O := (isHeavyMaxNashWelfare_iff.1 hO).1
  intro s t hr
  by_contra hlt
  have hgap : (O.bundle s).card + 2 ≤ (O.bundle t).card := by omega
  obtain ⟨d, hdn, hrd⟩ := heavyReach_lt_card hr
  obtain ⟨d', _, ht⟩ := bfsLayers_complete hrd n hdn.le
  have hval := bfsLayers_valid W p O s n
  have hd'_le : d' ≤ n := hval.dist_le t d' ht
  have hd'_pos : 0 < d' := by
    by_contra h0
    have hd0 : d' = 0 := by omega
    subst hd0
    have hts : t = s := hval.upTo.zero_eq t ht
    subst hts; omega
  have hval_d : BFSValidUpTo W p O s d' (bfsRun W p O s) :=
    ⟨hval.upTo.dist_src, hval.upTo.zero_eq, fun v r hv hle =>
      hval.upTo.pred_spec v r hv (hle.trans hd'_le)⟩
  obtain ⟨_, hheavy, hst, hs_c, ht_c, hother⟩ :=
    applyAugChain_reconstruct d' O t hd'_pos hval_d ht
  let O' := applyAugChain O (reconstructChain (bfsRun W p O s).2 t d')
  have hO'H : IsHeavyOnly W p O' := hheavy hOH
  have hval_b (X : BundleAllocation n m) (hX : IsHeavyOnly W p X) (k : Fin n) :
      (binaryValuation W p).bundleVal k (X.bundle k) = ((X.bundle k).card : ℤ) := by
    rw [bundleVal_binaryValuation, heavyDegree_of_isHeavyOnly hX]
  have hs_c' : (O'.bundle s).card = (O.bundle s).card + 1 := hs_c
  have ht_c' : (O'.bundle t).card + 1 = (O.bundle t).card := ht_c
  have hstrict : LtMNW (binaryValuation W p) O O' := by
    refine ltMNW_of_pair_improve hst (fun k hks hkt => ?_) ?_ ?_ ?_
    · rw [hval_b O hOH, hval_b O' hO'H, hother k hks hkt]
    · rw [hval_b O' hO'H]; omega
    · rw [hval_b O' hO'H]; omega
    · rw [hval_b O hOH s, hval_b O hOH t, hval_b O' hO'H s, hval_b O' hO'H t]
      by_cases hs0 : (O.bundle s).card = 0
      · exact Or.inl (by simp [hs0])
      · right; right
        have hsZ : ((O'.bundle s).card : ℤ) = ((O.bundle s).card : ℤ) + 1 := by exact_mod_cast hs_c'
        have htZ : ((O'.bundle t).card : ℤ) + 1 = ((O.bundle t).card : ℤ) := by exact_mod_cast ht_c'
        have hgapZ : ((O.bundle s).card : ℤ) + 2 ≤ ((O.bundle t).card : ℤ) := by exact_mod_cast hgap
        nlinarith
  obtain ⟨_, hpos, hprod⟩ := isHeavyMaxNashWelfare_iff.1 hO
  rcases ltMNW_iff.1 hstrict with hc | ⟨heq, hp⟩
  · exact not_lt_of_ge (hpos O' hO'H) hc
  · exact not_lt_of_ge (hprod O' hO'H heq.symm) hp

private theorem no_aug_of_isLeximaxHeavy [DecidableEq R] {W : AdditiveValuation n m R} {p : R}
    {L : BundleAllocation n m} (hL : IsLeximaxHeavy W p L) :
    ∀ s t : Fin n, HeavyReach W p L s t → (L.bundle t).card ≤ (L.bundle s).card + 1 := by
  have hLH : IsHeavyOnly W p L := (isLeximaxHeavy_iff.1 hL).1
  intro s t hr
  by_contra hlt
  have hgap : (L.bundle s).card + 2 ≤ (L.bundle t).card := by omega
  obtain ⟨d, hdn, hrd⟩ := heavyReach_lt_card hr
  obtain ⟨d', _, ht⟩ := bfsLayers_complete hrd n hdn.le
  have hval := bfsLayers_valid W p L s n
  have hd'_le : d' ≤ n := hval.dist_le t d' ht
  have hd'_pos : 0 < d' := by
    by_contra h0
    have hd0 : d' = 0 := by omega
    subst hd0
    have hts : t = s := hval.upTo.zero_eq t ht
    subst hts; omega
  have hval_d : BFSValidUpTo W p L s d' (bfsRun W p L s) :=
    ⟨hval.upTo.dist_src, hval.upTo.zero_eq, fun v r hv hle =>
      hval.upTo.pred_spec v r hv (hle.trans hd'_le)⟩
  obtain ⟨_, hheavy, hst, hs_c, ht_c, hother⟩ :=
    applyAugChain_reconstruct d' L t hd'_pos hval_d ht
  let L' := applyAugChain L (reconstructChain (bfsRun W p L s).2 t d')
  have hL'H : IsHeavyOnly W p L' := hheavy hLH
  have hgt : LexGt (heavyProfile W p L') (heavyProfile W p L) := by
    rw [heavyProfile_eq_sortedVec, heavyProfile_eq_sortedVec]
    have h1 : heavyDegree W p L' = fun k => (L'.bundle k).card :=
      funext (heavyDegree_of_isHeavyOnly hL'H)
    have h2 : heavyDegree W p L = fun k => (L.bundle k).card :=
      funext (heavyDegree_of_isHeavyOnly hLH)
    rw [h1, h2]
    exact lexGt_sortedVec_of_transfer hst hs_c ht_c hother hgap
  exact (isLeximaxHeavy_iff.1 hL).2 L' hL'H hgt

/-- **Theorem 8** (`\label{binaryNSW}`, `main.tex:614-616`): Having an instance with only heavy
edges as input, Algorithm 1 (`binaryMaxNSW`) outputs an allocation maximizing heavy-only Nash
social welfare (`IsHeavyMaxNashWelfare`) and leximax (`IsLeximaxHeavy`). Moreover, for every
allocation `O`, `IsHeavyMaxNashWelfare W p O ↔ IsLeximaxHeavy W p O`, so the heavy degree profile
of every optimal heavy-only allocation is unique. -/
theorem theorem_8_binaryNSW [DecidableEq R] (W : AdditiveValuation n m R) (p : R) :
    IsHeavyMaxNashWelfare W p (binaryMaxNSW W p) ∧
      IsLeximaxHeavy W p (binaryMaxNSW W p) ∧
      (∀ O : BundleAllocation n m, IsHeavyMaxNashWelfare W p O ↔ IsLeximaxHeavy W p O) ∧
      (∀ O₁ O₂ : BundleAllocation n m,
        IsHeavyMaxNashWelfare W p O₁ → IsHeavyMaxNashWelfare W p O₂ →
        heavyProfile W p O₁ = heavyProfile W p O₂) := by
  obtain ⟨hH, hall, hnoaug⟩ := binaryMaxNSW_spec W p
  have hmnw : IsHeavyMaxNashWelfare W p (binaryMaxNSW W p) :=
    isHeavyMaxNashWelfare_of_no_aug hH hall hnoaug
  have hlex : IsLeximaxHeavy W p (binaryMaxNSW W p) :=
    isLeximaxHeavy_of_no_aug hH hall hnoaug
  have hiff : ∀ O : BundleAllocation n m, IsHeavyMaxNashWelfare W p O ↔ IsLeximaxHeavy W p O := by
    intro O
    constructor
    · intro hO
      exact isLeximaxHeavy_of_no_aug (isHeavyMaxNashWelfare_iff.1 hO).1
        (allocatedGoods_of_isHeavyMaxNashWelfare hO) (no_aug_of_isHeavyMaxNashWelfare hO)
    · intro hL
      exact isHeavyMaxNashWelfare_of_no_aug (isLeximaxHeavy_iff.1 hL).1
        (allocatedGoods_of_isLeximaxHeavy hL) (no_aug_of_isLeximaxHeavy hL)
  refine ⟨hmnw, hlex, hiff, fun O₁ O₂ h1 h2 =>
    heavyProfile_eq_of_isLeximaxHeavy ((hiff O₁).1 h1) ((hiff O₂).1 h2)⟩

theorem isLeximaxHeavyOfCard_of_isLeximaxHeavy [DecidableEq R] {W : AdditiveValuation n m R}
    {p : R} {A : BundleAllocation n m} (hA : IsLeximaxHeavy W p A) :
    IsLeximaxHeavyOfCard W p A := by
  obtain ⟨hH, hlex⟩ := isLeximaxHeavy_iff.1 hA
  exact isLeximaxHeavyOfCard_iff.2 ⟨hH, fun B hB _ => hlex B hB⟩

end BinaryMaxNSW

end Papers.arxiv_2106_14816
