module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Gharib, Fatemeh Afghah, "How UAVs'
   Highly Dynamic 3D Movement Improves Network Security?", arXiv:2105.02608,
   https://arxiv.org/abs/2105.02608. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Data.ENat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Key-Connectivity Graphs, Key-Paths, Intermediate DE Steps, and Routed Path Lengths

This module formalizes the physical communication graph, key-connectivity graph, key-paths,
intermediate decryption-encryption (DE) step count, and the key-path vs. overall physical
path-length inequality from Sections 3.1 and 4.3 (`main.tex:139, 155-157, 240, 298`) of
`arXiv:2105.02608`.

## Main definitions

* `Papers.arxiv_2105_02608.commGraph`: Euclidean communication-range graph in `ℝ^d` (`d = 2` for
  MANET/VANET, `d = 3` for FANET).
* `Papers.arxiv_2105_02608.activeKeyGraph`: symmetric unexpired public-key adjacency graph at
  snapshot time `t`.
* `Papers.arxiv_2105_02608.intermediateDESteps`: number of intermediate DE steps along a
  key-path (`p.length - 1`).
* `Papers.arxiv_2105_02608.expandKeyWalk`: overall physical walk obtained by realizing each hop
  of a key-path via a physical walk.
* `Papers.arxiv_2105_02608.routedMinEdist` / `routedMinLength`: sum of shortest physical hop
  distances along a key-path.

## Main results

* `Papers.arxiv_2105_02608.length_le_expandKeyWalk_length`: every physical realization of a
  key-path has overall path length at least the key-path length (`main.tex:298`).
* `Papers.arxiv_2105_02608.length_le_routedMinEdist` and `length_le_routedMinLength`: the
  minimum routed overall path length is always `≥` the key-path length, with equality iff every
  key-hop is already a direct physical link (`routedMinLength_eq_length_iff`).
* `Papers.arxiv_2105_02608.dist_le_routedMinLength`: the shortest physical path length is at
  most the routed overall path length (`main.tex:298`).
* `Papers.arxiv_2105_02608.keyPaths_witness_3d`: concrete 4-node 3D UAV network witness.
-/

public section

namespace Papers.arxiv_2105_02608

/-- The physical communication graph of nodes positioned in `ℝ^d` (`d = 2` for MANET/VANET,
`d = 3` for FANET): two distinct nodes are adjacent iff their Euclidean distance is at most `r`
(`main.tex:161`). -/
def commGraph {V : Type*} {d : ℕ} (pos : V → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    SimpleGraph V where
  Adj u v := u ≠ v ∧ dist (pos u) (pos v) ≤ r
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem commGraph_adj_iff {V : Type*} {d : ℕ} (pos : V → EuclideanSpace ℝ (Fin d)) (r : ℝ)
    {u v : V} : (commGraph pos r).Adj u v ↔ u ≠ v ∧ dist (pos u) (pos v) ≤ r :=
  Iff.rfl

/-- Increasing the communication range `r` weakly enlarges the physical communication graph. -/
theorem commGraph_mono {V : Type*} {d : ℕ} (pos : V → EuclideanSpace ℝ (Fin d)) {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) : commGraph pos r₁ ≤ commGraph pos r₂ :=
  fun _ _ h ↦ ⟨h.1, h.2.trans hr⟩

/-- The active key-connectivity graph at snapshot time `t`: two distinct nodes are adjacent iff
both hold unexpired public keys for each other at time `t` (`main.tex:155`). -/
def activeKeyGraph {V T : Type*} (hasValidKey : V → V → T → Prop) (t : T) : SimpleGraph V where
  Adj u v := u ≠ v ∧ hasValidKey u v t ∧ hasValidKey v u t
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem activeKeyGraph_adj_iff {V T : Type*} (hasValidKey : V → V → T → Prop) (t : T) {u v : V} :
    (activeKeyGraph hasValidKey t).Adj u v ↔
      u ≠ v ∧ hasValidKey u v t ∧ hasValidKey v u t :=
  Iff.rfl

/-- Monotonicity of active key-connectivity graphs when valid key availability expands (e.g., for
larger key-expiration horizons or later cumulative meeting times, `main.tex:155, 240`). -/
theorem activeKeyGraph_mono {V T : Type*} {hasValidKey₁ hasValidKey₂ : V → V → T → Prop}
    {t₁ t₂ : T} (h : ∀ u v, hasValidKey₁ u v t₁ → hasValidKey₂ u v t₂) :
    activeKeyGraph hasValidKey₁ t₁ ≤ activeKeyGraph hasValidKey₂ t₂ :=
  fun _ _ hadj ↦ ⟨hadj.1, h _ _ hadj.2.1, h _ _ hadj.2.2⟩

/-- Number of intermediate decryption-encryption (DE) steps along a key-path `p`, equal to the
number of intermediate relay nodes (`p.length - 1`, `main.tex:155-157, 249`). -/
def intermediateDESteps {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) : ℕ :=
  p.length - 1

@[simp]
theorem intermediateDESteps_nil {V : Type*} {G : SimpleGraph V} (u : V) :
    intermediateDESteps (SimpleGraph.Walk.nil (G := G) (u := u)) = 0 := by
  simp [intermediateDESteps]

/-- A direct single-hop key-path between nodes that share keys requires `0` intermediate DE
steps (`main.tex:155`). -/
@[simp]
theorem intermediateDESteps_single {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    intermediateDESteps (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil) = 0 := by
  simp [intermediateDESteps]

/-- For any nonempty key-path `p`, the number of intermediate DE steps equals the number of
strictly internal vertices `p.support.length - 2`. -/
theorem intermediateDESteps_eq_support_length_sub_two {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : intermediateDESteps p = p.support.length - 2 := by
  simp only [intermediateDESteps, SimpleGraph.Walk.length_support]
  omega

/-- Overall physical walk obtained by routing each hop `(a, b)` of a key-path `p` along a physical
walk `hopWalk h : phys.Walk a b` (`main.tex:139, 298`). -/
def expandKeyWalk {V : Type*} {phys key : SimpleGraph V}
    (hopWalk : ∀ {a b : V}, key.Adj a b → phys.Walk a b) :
    ∀ {u v : V}, key.Walk u v → phys.Walk u v
  | _, _, .nil => .nil
  | _, _, .cons h rest => (hopWalk h).append (expandKeyWalk hopWalk rest)

/-- Sum of shortest physical extended distances (`ℕ∞`) over all hops of a key-path `p`. -/
noncomputable def routedMinEdist {V : Type*} (phys key : SimpleGraph V) :
    ∀ {u v : V}, key.Walk u v → ℕ∞
  | _, _, .nil => 0
  | a, _, .cons (v := b) _ rest => phys.edist a b + routedMinEdist phys key rest

/-- Sum of shortest physical finite distances (`ℕ`) over all hops of a key-path `p`. -/
noncomputable def routedMinLength {V : Type*} (phys key : SimpleGraph V) :
    ∀ {u v : V}, key.Walk u v → ℕ
  | _, _, .nil => 0
  | a, _, .cons (v := b) _ rest => phys.dist a b + routedMinLength phys key rest

/-- Predicate asserting that every hop `(a, b)` along a key-path `p` is connected in the physical
communication graph `phys`. -/
def HopsPhysReachable {V : Type*} (phys key : SimpleGraph V) :
    ∀ {u v : V}, key.Walk u v → Prop
  | _, _, .nil => True
  | a, _, .cons (v := b) _ rest => phys.Reachable a b ∧ HopsPhysReachable phys key rest

theorem hopsPhysReachable_of_connected {V : Type*} {phys key : SimpleGraph V}
    (hconn : phys.Connected) {u v : V} (p : key.Walk u v) :
    HopsPhysReachable phys key p := by
  induction p with
  | nil => trivial
  | cons _ _ ih => exact ⟨hconn _ _, ih⟩

private lemma walk_length_pos_of_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    (q : G.Walk u v) (hne : u ≠ v) : 1 ≤ q.length := by
  cases q with
  | nil => exact absurd rfl hne
  | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)

/-- **Overall path length ≥ key-path length** (`main.tex:298`): replacing each hop of a key-path
`p` by any physical walk produces an overall physical walk whose length is at least `p.length`. -/
theorem length_le_expandKeyWalk_length {V : Type*} {phys key : SimpleGraph V}
    (hopWalk : ∀ {a b : V}, key.Adj a b → phys.Walk a b) {u v : V} (p : key.Walk u v) :
    p.length ≤ (expandKeyWalk hopWalk p).length := by
  induction p with
  | nil => simp [expandKeyWalk]
  | cons h rest ih =>
    simp only [expandKeyWalk, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
    have h1 : 1 ≤ (hopWalk h).length := walk_length_pos_of_ne (hopWalk h) (key.ne_of_adj h)
    omega

/-- Any physical routing realization of a key-path from `u` to `v` is at least as long as the
shortest physical path between `u` and `v` (`main.tex:298`). -/
theorem dist_le_expandKeyWalk_length {V : Type*} {phys key : SimpleGraph V}
    (hopWalk : ∀ {a b : V}, key.Adj a b → phys.Walk a b) {u v : V} (p : key.Walk u v) :
    phys.dist u v ≤ (expandKeyWalk hopWalk p).length :=
  phys.dist_le (expandKeyWalk hopWalk p)

/-- **Unconditional extended-distance inequality (`main.tex:298`)**: for any key-path `p`, the
sum of shortest physical hop distances (`ℕ∞`) is always at least `p.length`. -/
theorem length_le_routedMinEdist {V : Type*} (phys key : SimpleGraph V) {u v : V}
    (p : key.Walk u v) : (p.length : ℕ∞) ≤ routedMinEdist phys key p := by
  induction p with
  | nil => simp [routedMinEdist]
  | @cons a b c h rest ih =>
    simp only [routedMinEdist, SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    have hne : a ≠ b := key.ne_of_adj h
    have h1 : (1 : ℕ∞) ≤ phys.edist a b := by
      have h0 : phys.edist a b ≠ 0 := by
        intro hz
        exact hne ((SimpleGraph.edist_eq_zero_iff).mp hz)
      exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr h0)
    rw [add_comm]
    exact add_le_add h1 ih

/-- The extended shortest physical distance between endpoints never exceeds the routed extended
distance along any key-path (`main.tex:298`). -/
theorem edist_le_routedMinEdist {V : Type*} (phys key : SimpleGraph V) {u v : V}
    (p : key.Walk u v) : phys.edist u v ≤ routedMinEdist phys key p := by
  induction p with
  | nil => simp [routedMinEdist]
  | @cons a b c _ rest ih =>
    simp only [routedMinEdist]
    exact (phys.edist_triangle (u := a) (v := b) (w := c)).trans (add_le_add_right ih _)

/-- **Overall path length ≥ key-path length in `ℕ` (`main.tex:298`)**: whenever every hop of a
key-path `p` is physically reachable, the minimum routed physical path length is at least
`p.length`. -/
theorem length_le_routedMinLength {V : Type*} {phys key : SimpleGraph V} {u v : V}
    (p : key.Walk u v) (hr : HopsPhysReachable phys key p) :
    p.length ≤ routedMinLength phys key p := by
  induction p with
  | nil => simp [routedMinLength]
  | @cons a b c h rest ih =>
    simp only [routedMinLength, SimpleGraph.Walk.length_cons]
    have h1 : 1 ≤ phys.dist a b := hr.1.pos_dist_of_ne (key.ne_of_adj h)
    have hrest : rest.length ≤ routedMinLength phys key rest := ih hr.2
    omega

/-- Under physical reachability of all hops, the minimum routed overall path length equals the
key-path length if and only if every hop of the key-path is already a direct physical link. -/
theorem routedMinLength_eq_length_iff {V : Type*} {phys key : SimpleGraph V} {u v : V}
    (p : key.Walk u v) (hr : HopsPhysReachable phys key p) :
    routedMinLength phys key p = p.length ↔ ∀ d ∈ p.darts, phys.Adj d.fst d.snd := by
  induction p with
  | nil => simp [routedMinLength]
  | @cons a b c h rest ih =>
    simp only [routedMinLength, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.darts_cons,
      List.mem_cons, forall_eq_or_imp]
    have h1 : 1 ≤ phys.dist a b := hr.1.pos_dist_of_ne (key.ne_of_adj h)
    have hrest : rest.length ≤ routedMinLength phys key rest :=
      length_le_routedMinLength rest hr.2
    constructor
    · intro heq
      have hdist1 : phys.dist a b = 1 := by omega
      have hrest_eq : routedMinLength phys key rest = rest.length := by omega
      exact ⟨(SimpleGraph.dist_eq_one_iff_adj (G := phys)).mp hdist1, (ih hr.2).mp hrest_eq⟩
    · rintro ⟨hadj, hrest_adj⟩
      have hdist1 : phys.dist a b = 1 :=
        (SimpleGraph.dist_eq_one_iff_adj (G := phys)).mpr hadj
      have hrest_eq : routedMinLength phys key rest = rest.length := (ih hr.2).mpr hrest_adj
      omega

/-- The shortest physical distance between endpoints never exceeds the minimum routed physical path
length along any key-path whose hops are physically reachable (`main.tex:298`). -/
theorem dist_le_routedMinLength {V : Type*} {phys key : SimpleGraph V} {u v : V}
    (p : key.Walk u v) (hr : HopsPhysReachable phys key p) :
    phys.dist u v ≤ routedMinLength phys key p := by
  induction p with
  | nil => simp [routedMinLength]
  | @cons a b c _ rest ih =>
    simp only [routedMinLength]
    have htri : phys.dist a c ≤ phys.dist a b + phys.dist b c :=
      hr.1.dist_triangle_left c
    exact htri.trans (Nat.add_le_add_left (ih hr.2) _)

/-- Full key-connectivity (`SimpleGraph.Connected`) is monotone under adding valid key links
(e.g., increasing the key expiration time `T`, `main.tex:240`). -/
theorem connected_of_le {V : Type*} {key₁ key₂ : SimpleGraph V} (hle : key₁ ≤ key₂)
    (hconn : key₁.Connected) : key₂.Connected :=
  hconn.mono hle

/-- Shortest key-path lengths (hence minimum intermediate DE steps) weakly decrease as valid key
links are added (`main.tex:155, 240`). -/
theorem keyDist_le_of_le {V : Type*} {key₁ key₂ : SimpleGraph V} (hle : key₁ ≤ key₂)
    {u v : V} (hr : key₁.Reachable u v) : key₂.dist u v ≤ key₁.dist u v :=
  hr.dist_anti hle

/-- Concrete non-degenerate 4-UAV 3D network witness (`EuclideanSpace ℝ (Fin 3)`): four UAVs at
`(0,0,0), (1,0,0), (2,0,0), (3,0,0)` with communication range `r = 1` form a 3-hop physical line;
a 2-hop key-path `0 → 2 → 3` has `1` intermediate DE step (`length = 2`) while its physical
routing has length `3 > 2`. -/
theorem keyPaths_witness_3d :
    ∃ (pos : Fin 4 → EuclideanSpace ℝ (Fin 3)) (key : SimpleGraph (Fin 4))
      (p : key.Walk 0 3),
      intermediateDESteps p = 1 ∧
      p.length = 2 ∧
      HopsPhysReachable (commGraph pos 1) key p ∧
      p.length < routedMinLength (commGraph pos 1) key p ∧
      routedMinLength (commGraph pos 1) key p = 3 := by
  let pos : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun i ↦
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![(i : ℝ), 0, 0]
  let phys := commGraph pos 1
  let key : SimpleGraph (Fin 4) :=
    { Adj := fun i j ↦ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
      symm := ⟨by intro i j h; tauto⟩
      loopless := ⟨by
        intro i h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩ }
  have hdist : ∀ i j : Fin 4, dist (pos i) (pos j) = |(i : ℝ) - (j : ℝ)| := by
    intro i j
    rw [EuclideanSpace.dist_eq]
    simp [pos, Fin.sum_univ_three, Real.dist_eq, Real.sqrt_sq_eq_abs]
  have h01 : phys.Adj 0 1 := by
    rw [commGraph_adj_iff, hdist]; refine ⟨by decide, ?_⟩; norm_num
  have h12 : phys.Adj 1 2 := by
    rw [commGraph_adj_iff, hdist]; refine ⟨by decide, ?_⟩; norm_num
  have h23 : phys.Adj 2 3 := by
    rw [commGraph_adj_iff, hdist]; refine ⟨by decide, ?_⟩; norm_num
  have hnot02 : ¬phys.Adj 0 2 := by
    rw [commGraph_adj_iff, hdist]; intro h; norm_num at h
  have hreach02 : phys.Reachable 0 2 := ⟨.cons h01 (.cons h12 .nil)⟩
  have hreach23 : phys.Reachable 2 3 := ⟨.cons h23 .nil⟩
  have hd02_le : phys.dist 0 2 ≤ 2 := phys.dist_le (.cons h01 (.cons h12 .nil))
  have hd02_gt : 1 < phys.dist 0 2 := hreach02.one_lt_dist_of_ne_of_not_adj (by decide) hnot02
  have hd02 : phys.dist 0 2 = 2 := by omega
  have hd23 : phys.dist 2 3 = 1 := (SimpleGraph.dist_eq_one_iff_adj (G := phys)).mpr h23
  let p : key.Walk 0 3 := .cons (v := 2) (by simp [key]) (.cons (by simp [key]) .nil)
  refine ⟨pos, key, p, by simp [intermediateDESteps, p], rfl, ⟨hreach02, hreach23, trivial⟩, ?_, ?_⟩
  · simp [routedMinLength, p, phys, hd02, hd23]
  · simp [routedMinLength, p, phys, hd02, hd23]

end Papers.arxiv_2105_02608
