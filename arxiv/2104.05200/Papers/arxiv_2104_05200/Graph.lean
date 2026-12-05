module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valeriu Motroi, Stefan Ciobaca, "A Note on
   the Performance of Algorithms for Solving Linear Diophantine Equations in the Naturals",
   arXiv:2104.05200, https://arxiv.org/abs/2104.05200. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Quiver.Path
public import Papers.arxiv_2104_05200.Completion

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# The Labelled Defect Digraph and Graph Algorithm

This module formalizes Section 2.3 (`sec:GrAlg`) of Valeriu Motroi and Stefan Ciobaca, *"A Note
on the Performance of Algorithms for Solving Linear Diophantine Equations in the Naturals"*
(`arXiv:2104.05200`, `main.tex:293-313`), following Clausen and Fortenbacher (1989):

- The labelled defect digraph of Equation (3) is modeled directly via Mathlib's `Quiver` and
  `Quiver.Path`:
  - Vertices (`DefectNode w`): integers `d ∈ [-max(b), max(a)]` (`main.tex:299-300`).
  - Labelled directed edges (`DefectEdge w u v`): transitions `d →_{w_i} d + w_i` for `i : Fin n`
    (`main.tex:301`).
- Every walk `p : Quiver.Path u v` induces a coordinate multiplicity vector `walkCount p` whose
  defect telescopes to `v.val - u.val` and whose `L^1`-norm equals `p.length`.
- Every walk from `0` to `0` defines a natural solution (`isWeightSolution_walkCount_cycle`,
  `main.tex:304-305`), and conversely every minimal solution of any weight vector `w : Fin n → ℤ`
  is realized by a nonempty walk from `0` to `0` (`exists_cycle_of_isMinimalSolution`).
- Exact graph-theoretic minimality characterization (`not_isMinimalSolution_walkCount_iff`,
  `main.tex:307-311`): a nonempty walk from `0` to `0` corresponds to a non-minimal solution iff
  there exists a strictly shorter nonempty walk from `0` to `0` bounded coordinatewise by it.
- Executable Graph Algorithm (`graphAlg`) traversing the defect digraph directly by vertex
  transitions without recomputing `defect`, proved sound, complete, and duplicate-free
  (`graphAlg_mem_iff`, `graphAlg_nodup`).

## Main definitions

- `Papers.arxiv_2104_05200.DefectNode`: vertices `{d ∈ ℤ | -max(b) ≤ d ≤ max(a)}`.
- `Papers.arxiv_2104_05200.DefectEdge`: labelled directed edges `d →_{w_i} d + w_i`.
- `Papers.arxiv_2104_05200.instQuiverDefectNode`: `Quiver` instance on `DefectNode w`.
- `Papers.arxiv_2104_05200.walkCount`: edge-multiplicity vector of a `Quiver.Path`.
- `Papers.arxiv_2104_05200.graphAlg`: executable Clausen-Fortenbacher graph algorithm.

## Main results

- `Papers.arxiv_2104_05200.defect_walkCount`: defect telescoping along any walk.
- `Papers.arxiv_2104_05200.sum_walkCount`: `L^1`-norm of `walkCount p` equals `p.length`.
- `Papers.arxiv_2104_05200.isWeightSolution_walkCount_cycle`: walks from `0` to `0` yield
  solutions.
- `Papers.arxiv_2104_05200.exists_cycle_of_isMinimalSolution`: every minimal solution is
  realized by a nonempty walk from `0` to `0` in the defect digraph.
- `Papers.arxiv_2104_05200.not_isMinimalSolution_walkCount_iff`: exact graph-walk
  characterization of non-minimality (`main.tex:307-311`).
- `Papers.arxiv_2104_05200.graphAlg_mem_iff`, `Papers.arxiv_2104_05200.graphAlg_nodup`:
  soundness, completeness, and duplicate-freeness of `graphAlg`.
-/

public section

namespace Papers.arxiv_2104_05200

section DefectDigraph

variable {n : ℕ}

/-- A vertex of the Clausen-Fortenbacher defect digraph (`main.tex:299-300`): an integer defect
`d ∈ [-max(b), max(a)]`. -/
@[ext]
structure DefectNode (w : Fin n → ℤ) where
  /-- Integer defect value of the node. -/
  val : ℤ
  /-- Lower bound `-max(b) ≤ val`. -/
  lower : -(maxNegWeight w : ℤ) ≤ val
  /-- Upper bound `val ≤ max(a)`. -/
  upper : val ≤ (maxPosWeight w : ℤ)

/-- The zero-defect vertex `0 ∈ [-max(b), max(a)]`. -/
def DefectNode.zero (w : Fin n → ℤ) : DefectNode w where
  val := 0
  lower := by omega
  upper := by omega

/-- Default inhabited instance on `DefectNode w` given by the zero node. -/
instance instInhabitedDefectNode (w : Fin n → ℤ) : Inhabited (DefectNode w) :=
  ⟨DefectNode.zero w⟩

@[simp]
theorem DefectNode.zero_val (w : Fin n → ℤ) : (DefectNode.zero w).val = 0 := by
  rfl

/-- A labelled directed edge `u →_{w_i} v` in the defect digraph (`main.tex:301`). -/
@[ext]
structure DefectEdge (w : Fin n → ℤ) (u v : DefectNode w) where
  /-- Coordinate label `i : Fin n` (corresponding to edge weight `w i`). -/
  idx : Fin n
  /-- Transition law `u.val + w idx = v.val`. -/
  step : u.val + w idx = v.val

/-- `Quiver` instance equipping `DefectNode w` with labelled directed edges `DefectEdge w`. -/
instance instQuiverDefectNode (w : Fin n → ℤ) : Quiver (DefectNode w) where
  Hom u v := DefectEdge w u v

/-- The coordinate multiplicity (Parikh) vector of a walk `p : Quiver.Path u v` in the defect
digraph (`main.tex:304-311`). -/
def walkCount {w : Fin n → ℤ} :
    ∀ {u v : DefectNode w}, Quiver.Path u v → (Fin n → ℕ)
  | _, _, Quiver.Path.nil => 0
  | _, _, Quiver.Path.cons p e => incAt (walkCount p) e.idx

@[simp]
theorem walkCount_nil {w : Fin n → ℤ} (u : DefectNode w) :
    walkCount (Quiver.Path.nil : Quiver.Path u u) = 0 := by
  simp [walkCount]

@[simp]
theorem walkCount_cons {w : Fin n → ℤ} {u v z : DefectNode w}
    (p : Quiver.Path u v) (e : v ⟶ z) :
    walkCount (p.cons e) = incAt (walkCount p) e.idx := by
  simp [walkCount]

/-- Additivity of `walkCount` under walk concatenation. -/
theorem walkCount_comp {w : Fin n → ℤ} {u v z : DefectNode w}
    (p : Quiver.Path u v) (q : Quiver.Path v z) :
    walkCount (p.comp q) = walkCount p + walkCount q := by
  induction q with
  | nil => simp [Quiver.Path.comp]
  | cons q e ih =>
    simp only [Quiver.Path.comp, walkCount_cons, ih]
    ext i
    by_cases hi : i = e.idx
    · subst hi
      simp only [Pi.add_apply, incAt_apply_self]
      omega
    · simp only [Pi.add_apply, incAt_apply_ne _ hi]

/-- The `L^1`-norm of `walkCount p` equals the length of the walk `p`. -/
theorem sum_walkCount {w : Fin n → ℤ} {u v : DefectNode w} (p : Quiver.Path u v) :
    (∑ i : Fin n, walkCount p i) = p.length := by
  induction p with
  | nil => simp [Quiver.Path.length]
  | cons p e ih =>
    rw [walkCount_cons, sum_incAt, ih]
    rfl

/-- Defect telescoping lemma: for any walk `p : u ⟶* v`, `defect w (walkCount p) = v.val - u.val`.
-/
theorem defect_walkCount {w : Fin n → ℤ} {u v : DefectNode w} (p : Quiver.Path u v) :
    defect w (walkCount p) = v.val - u.val := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [walkCount_cons, defect_incAt, ih]
    have hstep : _ + w e.idx = _ := e.step
    omega

/-- Any walk of positive length has nonzero multiplicity vector. -/
theorem walkCount_ne_zero_of_length_pos {w : Fin n → ℤ} {u v : DefectNode w}
    (p : Quiver.Path u v) (hlen : 0 < p.length) : walkCount p ≠ 0 := by
  intro h0
  have hs := sum_walkCount p
  rw [h0] at hs
  simp at hs
  omega

/-- Every walk from `0` to `0` in the defect digraph defines a solution of Equation (3)
(`main.tex:304-305`). -/
theorem isWeightSolution_walkCount_cycle {w : Fin n → ℤ}
    (p : Quiver.Path (DefectNode.zero w) (DefectNode.zero w)) :
    IsWeightSolution w (walkCount p) := by
  rw [isWeightSolution_iff, defect_walkCount, sub_self]

/-- Every nonempty walk from `0` to `0` in the defect digraph defines a nonzero solution of
Equation (3) (`main.tex:304-305`). -/
theorem isNonzeroSolution_walkCount_cycle {w : Fin n → ℤ}
    (p : Quiver.Path (DefectNode.zero w) (DefectNode.zero w)) (hlen : 0 < p.length) :
    IsNonzeroSolution w (walkCount p) :=
  IsNonzeroSolution.mk (isWeightSolution_walkCount_cycle p)
    (walkCount_ne_zero_of_length_pos p hlen)

private def pathCastEnd {w : Fin n → ℤ} {u v v' : DefectNode w}
    (h : v = v') (p : Quiver.Path u v) : Quiver.Path u v' :=
  h ▸ p

private theorem pathCastEnd_spec {w : Fin n → ℤ} {u v v' : DefectNode w}
    (h : v = v') (p : Quiver.Path u v) :
    (pathCastEnd h p).length = p.length ∧ walkCount (pathCastEnd h p) = walkCount p := by
  subst h
  exact ⟨rfl, rfl⟩

/-- Converting a `SignedChain w x` of a solution `x` into a `Quiver.Path` from `0` to `0`
in `DefectNode w`. -/
private theorem exists_walk_from_signedChain {w : Fin n → ℤ} {x : Fin n → ℕ}
    (hsol : IsWeightSolution w x) (c : SignedChain w x) :
    ∃ p : Quiver.Path (DefectNode.zero w) (DefectNode.zero w),
      p.length = c.len ∧ walkCount p = x := by
  have hnode : ∀ k : ℕ, (hk : k ≤ c.len) →
      -(maxNegWeight w : ℤ) ≤ defect w (c.vec ⟨k, Nat.lt_succ_of_le hk⟩) ∧
        defect w (c.vec ⟨k, Nat.lt_succ_of_le hk⟩) ≤ (maxPosWeight w : ℤ) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      have h0 : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (c.len + 1)) = 0 := rfl
      rw [h0, c.start_eq, defect_zero]
      omega
    · by_cases hkl : k = c.len
      · subst hkl
        have hdef0 : defect w (c.vec ⟨c.len, Nat.lt_succ_of_le hk⟩) = 0 := by
          rw [c.end_eq]
          exact (isWeightSolution_iff w x).mp hsol
        omega
      · have hlt : k < c.len := Nat.lt_of_le_of_ne hk hkl
        have hb := c.defect_bounds ⟨k, hlt⟩ (Nat.pos_of_ne_zero hk0)
        change -(maxNegWeight w : ℤ) ≤ defect w (c.vec (⟨k, hlt⟩ : Fin c.len).castSucc) ∧
          defect w (c.vec (⟨k, hlt⟩ : Fin c.len).castSucc) ≤ (maxPosWeight w : ℤ)
        omega
  let nodeAt : (k : ℕ) → (hk : k ≤ c.len) → DefectNode w := fun k hk ↦
    ⟨defect w (c.vec ⟨k, Nat.lt_succ_of_le hk⟩), (hnode k hk).1, (hnode k hk).2⟩
  have hbuild : ∀ k : ℕ, (hk : k ≤ c.len) →
      ∃ p : Quiver.Path (DefectNode.zero w) (nodeAt k hk),
        p.length = k ∧ walkCount p = c.vec ⟨k, Nat.lt_succ_of_le hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hEq : DefectNode.zero w = nodeAt 0 hk := by
        ext
        change (0 : ℤ) = defect w (c.vec 0)
        rw [c.start_eq, defect_zero]
      have ht := pathCastEnd_spec hEq (Quiver.Path.nil :
        Quiver.Path (DefectNode.zero w) (DefectNode.zero w))
      exact ⟨pathCastEnd hEq Quiver.Path.nil, ht.1,
        ht.2.trans ((walkCount_nil _).trans c.start_eq.symm)⟩
    | succ k ih =>
      intro hk
      have hk' : k < c.len := hk
      rcases ih (Nat.le_of_lt hk') with ⟨p, hlen, hcnt⟩
      have hstep_vec : c.vec ⟨k + 1, Nat.lt_succ_of_le hk⟩ =
          incAt (c.vec ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk')⟩) (c.idx ⟨k, hk'⟩) :=
        c.step_eq ⟨k, hk'⟩
      let e : nodeAt k (Nat.le_of_lt hk') ⟶ nodeAt (k + 1) hk :=
        ⟨c.idx ⟨k, hk'⟩, by
          change defect w (c.vec ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk')⟩) +
              w (c.idx ⟨k, hk'⟩) = defect w (c.vec ⟨k + 1, Nat.lt_succ_of_le hk⟩)
          rw [hstep_vec, defect_incAt]⟩
      refine ⟨p.cons e, ?_, ?_⟩
      · change p.length + 1 = k + 1
        omega
      · rw [walkCount_cons, hcnt]
        exact hstep_vec.symm
  rcases hbuild c.len le_rfl with ⟨p, hlen, hcnt⟩
  have hEndEq : nodeAt c.len le_rfl = DefectNode.zero w := by
    ext
    change defect w (c.vec ⟨c.len, Nat.lt_succ_self c.len⟩) = 0
    rw [c.end_eq]
    exact (isWeightSolution_iff w x).mp hsol
  have ht := pathCastEnd_spec hEndEq p
  exact ⟨pathCastEnd hEndEq p, ht.1.trans hlen, ht.2.trans (hcnt.trans c.end_eq)⟩

/-- Completeness of the defect digraph representation (`main.tex:304-311`): for every integer
weight vector `w : Fin n → ℤ` (with no nonzero-weight restriction) and every minimal solution
`s`, there exists a nonempty walk from `0` to `0` in `DefectNode w` whose edge-multiplicity
vector equals `s`. -/
theorem exists_cycle_of_isMinimalSolution {w : Fin n → ℤ} {s : Fin n → ℕ}
    (hs : IsMinimalSolution w s) :
    ∃ p : Quiver.Path (DefectNode.zero w) (DefectNode.zero w),
      0 < p.length ∧ walkCount p = s := by
  by_cases hzero : ∃ i : Fin n, w i = 0 ∧ 0 < s i
  · rcases hzero with ⟨i, hwi, hsi⟩
    have hs_eq : s = Pi.single i 1 := eq_single_of_isMinimalSolution_of_weight_zero hs hwi hsi
    let e : DefectNode.zero w ⟶ DefectNode.zero w := ⟨i, by simp [hwi]⟩
    refine ⟨Quiver.Path.nil.cons e, Nat.succ_pos 0, ?_⟩
    rw [walkCount_cons, walkCount_nil, incAt_zero, ← hs_eq]
  · push Not at hzero
    have hsupp : ∀ i, s i ≠ 0 → w i ≠ 0 := fun i hsi hwi ↦
      Nat.ne_of_gt (Nat.pos_of_ne_zero hsi) (Nat.le_zero.mp (hzero i hwi))
    rcases exists_signedChain hs hsupp with ⟨c⟩
    rcases exists_walk_from_signedChain hs.isSolution c with ⟨p, hlen, hcnt⟩
    exact ⟨p, hlen ▸ c.len_pos, hcnt⟩

/-- Exact graph-theoretic characterization of non-minimality (`main.tex:307-311`):
for every weight vector `w : Fin n → ℤ` and every nonempty walk `p` from `0` to `0` in the
defect digraph, `walkCount p` is non-minimal if and only if there exists a strictly shorter
nonempty walk `q` from `0` to `0` bounded coordinatewise by `walkCount p`. -/
theorem not_isMinimalSolution_walkCount_iff {w : Fin n → ℤ}
    (p : Quiver.Path (DefectNode.zero w) (DefectNode.zero w)) (hlen : 0 < p.length) :
    ¬IsMinimalSolution w (walkCount p) ↔
      ∃ q : Quiver.Path (DefectNode.zero w) (DefectNode.zero w),
        0 < q.length ∧ q.length < p.length ∧ walkCount q ≤ walkCount p := by
  constructor
  · intro hnotmin
    have hp_nz : IsNonzeroSolution w (walkCount p) :=
      isNonzeroSolution_walkCount_cycle p hlen
    rcases exists_minimal_le_of_isNonzeroSolution hp_nz with ⟨m, hm, hmp⟩
    have hne : m ≠ walkCount p := fun hEq ↦ hnotmin (hEq ▸ hm)
    rcases exists_cycle_of_isMinimalSolution hm with ⟨q, hq_pos, hq_cnt⟩
    refine ⟨q, hq_pos, ?_, hq_cnt.symm ▸ hmp⟩
    rw [← sum_walkCount q, ← sum_walkCount p, hq_cnt]
    have hex : ∃ i : Fin n, m i < walkCount p i := by
      by_contra hall
      push Not at hall
      exact hne (funext fun i ↦ le_antisymm (hmp i) (hall i))
    rcases hex with ⟨i, hi⟩
    exact Finset.sum_lt_sum (fun j _ ↦ hmp j) ⟨i, Finset.mem_univ i, hi⟩
  · rintro ⟨q, hq_pos, hq_lt, hqp⟩ hmin
    have hq_nz : IsNonzeroSolution w (walkCount q) :=
      isNonzeroSolution_walkCount_cycle q hq_pos
    have hEq : walkCount q = walkCount p := hmin.eq_of_le hq_nz hqp
    have hsum_eq : q.length = p.length := by
      rw [← sum_walkCount q, ← sum_walkCount p, hEq]
    omega

end DefectDigraph

section ExecutableGraphAlgorithm

variable {n : ℕ}

/-- A state in the executable Clausen-Fortenbacher graph traversal: a defect digraph node `node`
paired with the edge-multiplicity vector `vec` of the current walk from `0` to `node`. -/
@[ext]
structure GraphState (w : Fin n → ℤ) where
  /-- Current vertex in the defect digraph. -/
  node : DefectNode w
  /-- Multiplicity vector of the walk from `0` to `node`. -/
  vec : Fin n → ℕ

/-- Outgoing edge transition in `DefectNode w` along coordinate `i` when the sign of `u.val`
opposes `w i`, avoiding defect recomputation (`main.tex:296-304`). -/
def defectStepNode (w : Fin n → ℤ) (u : DefectNode w) (i : Fin n)
    (hdir : (u.val < 0 ∧ 0 < w i) ∨ (0 < u.val ∧ w i < 0)) : DefectNode w where
  val := u.val + w i
  lower := by
    have hu_lo := u.lower
    have hw_lo := neg_maxNegWeight_le_weight w i
    rcases hdir with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  upper := by
    have hu_hi := u.upper
    have hw_hi := weight_le_maxPosWeight w i
    rcases hdir with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- Outgoing Guckenbiehl-Herold edge expansion directly on a `GraphState w`, transitioning
purely via `u.val + w i` without calling `defect`. -/
def graphExpandAux (w : Fin n → ℤ) (st : GraphState w) :
    (k : ℕ) → k ≤ n → List (GraphState w)
  | 0, _ => []
  | k + 1, hk =>
    let i : Fin n := ⟨k, hk⟩
    if hdir : (st.node.val < 0 ∧ 0 < w i) ∨ (0 < st.node.val ∧ w i < 0) then
      let st' : GraphState w := ⟨defectStepNode w st.node i hdir, incAt st.vec i⟩
      if st.vec i > 0 then [st']
      else st' :: graphExpandAux w st k (Nat.le_of_lt hk)
    else
      graphExpandAux w st k (Nat.le_of_lt hk)

/-- All outgoing graph-traversal successor states from `st`. -/
def graphExpand (w : Fin n → ℤ) (st : GraphState w) : List (GraphState w) :=
  graphExpandAux w st n le_rfl

/-- One breadth-first graph-traversal round, recognizing solutions directly by `st.node.val = 0`
without recomputing `defect`. -/
def graphRound (w : Fin n → ℤ) (sols : List (Fin n → ℕ)) (frontier : List (GraphState w)) :
    List (Fin n → ℕ) × List (GraphState w) :=
  let allNext : List (GraphState w) := frontier.flatMap (graphExpand w)
  let newSols : List (Fin n → ℕ) :=
    (allNext.filter fun st ↦ decide (st.node.val = 0)).map GraphState.vec
  let newFrontier : List (GraphState w) := allNext.filter fun st ↦
    decide (st.node.val ≠ 0) && !sols.any fun s ↦ decide (s ≤ st.vec)
  (sols ++ newSols, newFrontier)

/-- Breadth-first graph-traversal loop running up to `fuel` rounds. -/
def graphLoop (w : Fin n → ℤ) :
    ℕ → List (Fin n → ℕ) → List (GraphState w) → List (Fin n → ℕ)
  | 0, sols, _ => sols
  | fuel + 1, sols, frontier =>
    if frontier.isEmpty then sols
    else
      let (sols', frontier') := graphRound w sols frontier
      graphLoop w fuel sols' frontier'

/-- Initial graph states corresponding to outgoing positive-weight edges from `DefectNode.zero w`.
-/
def graphInitStates (w : Fin n → ℤ) : List (GraphState w) :=
  ((List.finRange n).filter fun i ↦ decide (0 < w i)).map fun i ↦
    ⟨⟨w i, neg_maxNegWeight_le_weight w i, weight_le_maxPosWeight w i⟩, Pi.single i 1⟩

/-- Executable Clausen-Fortenbacher Graph Algorithm (`main.tex:293-313`): traverses the defect
digraph from `DefectNode.zero w` using vertex transitions `u.val + w i` and checks solutions
by `node.val = 0`. -/
def graphAlg (w : Fin n → ℤ) : List (Fin n → ℕ) :=
  graphLoop w (maxNegWeight w + maxPosWeight w) [] (graphInitStates w)

private theorem graphExpandAux_spec (w : Fin n → ℤ) (st : GraphState w)
    (hinv : st.node.val = defect w st.vec) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (∀ st' ∈ graphExpandAux w st k hk, st'.node.val = defect w st'.vec) ∧
        (graphExpandAux w st k hk).map GraphState.vec = ghExpandAux w st.vec k hk
  | 0, hk => by
    rw [ghExpandAux_zero w st.vec hk]
    simp [graphExpandAux]
  | k + 1, hk => by
    rw [graphExpandAux, ghExpandAux_succ]
    dsimp only
    set i : Fin n := ⟨k, hk⟩
    have ih := graphExpandAux_spec w st hinv k (Nat.le_of_lt hk)
    by_cases hdir : (st.node.val < 0 ∧ 0 < w i) ∨ (0 < st.node.val ∧ w i < 0)
    · have hdir' : (defect w st.vec < 0 ∧ 0 < w i) ∨ (0 < defect w st.vec ∧ w i < 0) :=
        hinv ▸ hdir
      simp only [hdir, hdir', ↓reduceDIte, ↓reduceIte]
      have hst'_inv : (defectStepNode w st.node i hdir).val = defect w (incAt st.vec i) := by
        change st.node.val + w i = defect w (incAt st.vec i)
        rw [hinv, defect_incAt]
      by_cases hp0 : st.vec i > 0
      · simp only [hp0, ↓reduceIte]
        refine ⟨fun st' hmem ↦ ?_, by simp⟩
        rw [List.mem_singleton.mp hmem]
        exact hst'_inv
      · simp only [hp0, ↓reduceIte]
        refine ⟨fun st' hmem ↦ ?_, by simp [ih.2]⟩
        rcases List.mem_cons.mp hmem with rfl | htail
        · exact hst'_inv
        · exact ih.1 st' htail
    · have hdir' : ¬((defect w st.vec < 0 ∧ 0 < w i) ∨ (0 < defect w st.vec ∧ w i < 0)) :=
        hinv ▸ hdir
      simp only [hdir, hdir', ↓reduceDIte, ↓reduceIte]
      exact ih

private theorem graphLoop_eq_compLoop (w : Fin n → ℤ) :
    ∀ (fuel : ℕ) (sols : List (Fin n → ℕ)) (frontier : List (GraphState w)),
      (∀ st ∈ frontier, st.node.val = defect w st.vec) →
      graphLoop w fuel sols frontier = compLoop w fuel sols (frontier.map GraphState.vec) := by
  intro fuel
  induction fuel with
  | zero =>
    intro sols frontier _
    rw [graphLoop, compLoop_zero]
  | succ fuel ih =>
    intro sols frontier hinv
    rw [graphLoop, compLoop_succ]
    dsimp only
    have hemp_iff : (frontier.map GraphState.vec).isEmpty = frontier.isEmpty := List.isEmpty_map
    rw [hemp_iff]
    split_ifs with hemp
    · rfl
    · dsimp only [graphRound]
      have hall_inv : ∀ st' ∈ frontier.flatMap (graphExpand w),
          st'.node.val = defect w st'.vec := by
        intro st' hmem
        rcases List.mem_flatMap.mp hmem with ⟨st, hst, hst'⟩
        exact (graphExpandAux_spec w st (hinv st hst) n le_rfl).1 st' hst'
      have hall_map : (frontier.flatMap (graphExpand w)).map GraphState.vec =
          (frontier.map GraphState.vec).flatMap (ghExpand w) := by
        rw [List.map_flatMap, List.flatMap_map]
        refine List.flatMap_congr fun st hst ↦ ?_
        rw [graphExpand, ghExpand_eq_aux]
        exact (graphExpandAux_spec w st (hinv st hst) n le_rfl).2
      have hsols_eq :
          ((frontier.flatMap (graphExpand w)).filter fun st ↦
            decide (st.node.val = 0)).map GraphState.vec =
          ((frontier.map GraphState.vec).flatMap (ghExpand w)).filter fun q ↦
            decide (defect w q = 0) := by
        rw [← hall_map, List.filter_map]
        congr 1
        refine List.filter_congr fun st hst ↦ ?_
        simp only [Function.comp_apply]
        rw [hall_inv st hst]
      have hfront_map :
          ((frontier.flatMap (graphExpand w)).filter fun st ↦
            decide (st.node.val ≠ 0) && !sols.any fun s ↦ decide (s ≤ st.vec)).map GraphState.vec =
          ((frontier.map GraphState.vec).flatMap (ghExpand w)).filter fun q ↦
            decide (defect w q ≠ 0) && !sols.any fun s ↦ decide (s ≤ q) := by
        rw [← hall_map, List.filter_map]
        congr 1
        refine List.filter_congr fun st hst ↦ ?_
        simp only [Function.comp_apply]
        rw [hall_inv st hst]
      rw [ih (sols ++ _) _ (fun st' hmem ↦ hall_inv st' (List.mem_filter.mp hmem).1),
        hsols_eq, hfront_map]

/-- Exact simulation theorem: the Clausen-Fortenbacher graph algorithm `graphAlg` outputs the
exact same solution list as the repaired Guckenbiehl-Herold completion procedure `compAlg`. -/
theorem graphAlg_eq_compAlg (w : Fin n → ℤ) : graphAlg w = compAlg w := by
  rw [graphAlg, compAlg_eq_compLoop]
  have hinv : ∀ st ∈ graphInitStates w, st.node.val = defect w st.vec := by
    intro st hmem
    rcases List.mem_map.mp hmem with ⟨i, _, rfl⟩
    simp [defect_single]
  have hmap : (graphInitStates w).map GraphState.vec =
      ((List.finRange n).filter fun i ↦ decide (0 < w i)).map fun i ↦ Pi.single i 1 := by
    simp [graphInitStates, List.map_map]
  rw [graphLoop_eq_compLoop w (maxNegWeight w + maxPosWeight w) [] (graphInitStates w) hinv, hmap]

/-- Soundness and completeness of the Clausen-Fortenbacher graph algorithm `graphAlg`
(`main.tex:293-313`): for every weight vector with nonzero weights,
`s ∈ graphAlg w ↔ IsMinimalSolution w s`. -/
theorem graphAlg_mem_iff {w : Fin n → ℤ} (hwnz : ∀ i : Fin n, w i ≠ 0) (s : Fin n → ℕ) :
    s ∈ graphAlg w ↔ IsMinimalSolution w s := by
  rw [graphAlg_eq_compAlg]
  exact compAlg_mem_iff hwnz s

/-- Duplicate-freeness of `graphAlg`. -/
theorem graphAlg_nodup {w : Fin n → ℤ} (hwnz : ∀ i : Fin n, w i ≠ 0) :
    (graphAlg w).Nodup := by
  rw [graphAlg_eq_compAlg]
  exact compAlg_nodup hwnz

end ExecutableGraphAlgorithm

end Papers.arxiv_2104_05200
