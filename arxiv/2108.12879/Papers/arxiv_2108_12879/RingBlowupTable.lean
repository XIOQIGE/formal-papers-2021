module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Mingji Xia,
   "Parameterizing the Permanent: Hardness for $K_8$-minor-free graphs", arXiv:2108.12879,
   https://arxiv.org/abs/2108.12879. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import Papers.arxiv_2108_12879.Defs
public import Papers.arxiv_2108_12879.GridLayout

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FinCases

/-!
# Table Serialization for the Ring-Blowup Reduction (Lemma 9 Helper)

This module decouples table-level serialization and `ComputableInPolyTime` verification from the
geometric layout of Lemma 9 (`lem: ringblow`):

1. `edgeListRaw`: polynomial-time enumeration of the undirected edges `(u, v)` (`u < v`) of an
   `UnweightedGraph`, together with its `Fin A.length`-indexed view `edgeListFin`.
2. `buildSignedTable`: given a vertex count `V_sub`, an edge list `subEdges : List (ℕ × ℕ)`, and
   a crossing list `crossings : List ((ℕ × ℕ) × (ℕ × ℕ))`, builds the
   `(V_sub + 6 * crossings.length)`-vertex `SignedGraph` table implementing
   `(replaceCrossingsGraph H C, replaceCrossingsWeight C)`.
3. Weight-preserving graph isomorphism `buildSignedTable_iso_replaceCrossings`, exact preservation
   of `perfMatchSignedTable`, lifting of `IsSignedRingBlowup`, and `ComputableInPolyTime`
   certificates for `edgeListRaw` and `buildSignedTable`.
-/

public section

namespace Papers.arxiv_2108_12879

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Polynomial-Time Edge Enumeration -/

/-- Canonical list of undirected edges `(u, v)` with `u < v < A.length` of an `UnweightedGraph`. -/
@[expose]
def edgeListRaw (A : UnweightedGraph) : List (ℕ × ℕ) :=
  (List.range A.length).flatMap fun u ↦
    ((List.range A.length).filter fun v ↦
      u < v && ((A.getD u []).getD v false || (A.getD v []).getD u false)).map fun v ↦ (u, v)

theorem edgeListRaw_eq (A : UnweightedGraph) :
    edgeListRaw A = (List.range A.length).flatMap fun u ↦
      ((List.range A.length).filter fun v ↦
        u < v && ((A.getD u []).getD v false || (A.getD v []).getD u false)).map fun v ↦
        (u, v) := rfl

theorem mem_edgeListRaw_iff (A : UnweightedGraph) (p : ℕ × ℕ) :
    p ∈ edgeListRaw A ↔
      p.1 < A.length ∧ p.2 < A.length ∧ p.1 < p.2 ∧
      ((A.getD p.1 []).getD p.2 false = true ∨ (A.getD p.2 []).getD p.1 false = true) := by
  unfold edgeListRaw
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, v, ⟨hv, hlt, hadj⟩, rfl⟩
    exact ⟨hu, hv, hlt, hadj⟩
  · rintro ⟨h1, h2, hlt, hadj⟩
    exact ⟨p.1, h1, p.2, ⟨h2, hlt, hadj⟩, rfl⟩

theorem edgeListRaw_nodup (A : UnweightedGraph) : (edgeListRaw A).Nodup := by
  unfold edgeListRaw
  rw [List.nodup_flatMap]
  refine ⟨fun u _ ↦ ?_, ?_⟩
  · refine ((List.nodup_range).filter _).map ?_
    intro a b h; exact congrArg Prod.snd h
  · refine List.nodup_range.imp fun {u v} huv ↦ ?_
    change List.Disjoint _ _
    rw [List.disjoint_left]
    intro p hp1 hp2
    simp only [List.mem_map] at hp1 hp2
    obtain ⟨a, _, rfl⟩ := hp1
    obtain ⟨b, _, hEq⟩ := hp2
    exact huv (congrArg Prod.fst hEq).symm

theorem edgeListRaw_length_le (A : UnweightedGraph) :
    (edgeListRaw A).length ≤ A.length * A.length := by
  unfold edgeListRaw
  rw [List.length_flatMap]
  have hle : ∀ u ∈ List.range A.length,
      (((List.range A.length).filter fun v ↦
        u < v && ((A.getD u []).getD v false || (A.getD v []).getD u false)).map
        fun v ↦ (u, v)).length ≤ A.length := fun u _ ↦ by
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  calc ((List.range A.length).map fun u ↦ _).sum
      ≤ ((List.range A.length).map fun _ ↦ A.length).sum := by
          apply List.sum_le_sum
          intro u hu
          exact hle u hu
    _ = A.length * A.length := by simp [List.sum_replicate, smul_eq_mul]

/-- `Fin A.length`-typed edge list corresponding to `edgeListRaw A`. -/
@[expose]
def edgeListFin (A : UnweightedGraph) : List (Fin A.length × Fin A.length) :=
  (edgeListRaw A).attach.map fun ⟨p, hp⟩ ↦
    (⟨p.1, ((mem_edgeListRaw_iff A p).mp hp).1⟩, ⟨p.2, ((mem_edgeListRaw_iff A p).mp hp).2.1⟩)

@[simp]
theorem edgeListFin_length (A : UnweightedGraph) :
    (edgeListFin A).length = (edgeListRaw A).length := by
  simp [edgeListFin]

theorem edgeListFin_getElem_fst (A : UnweightedGraph) (r : Fin (edgeListFin A).length) :
    ((edgeListFin A)[r]).1.1 = ((edgeListRaw A)[r.1]'(by simpa using r.2)).1 := by
  change ((edgeListFin A)[r.1]'r.2).1.1 = _
  simp [edgeListFin]

theorem edgeListFin_getElem_snd (A : UnweightedGraph) (r : Fin (edgeListFin A).length) :
    ((edgeListFin A)[r]).2.1 = ((edgeListRaw A)[r.1]'(by simpa using r.2)).2 := by
  change ((edgeListFin A)[r.1]'r.2).2.1 = _
  simp [edgeListFin]

theorem edgeListFin_lt (A : UnweightedGraph) (r : Fin (edgeListFin A).length) :
    ((edgeListFin A)[r]).1.1 < ((edgeListFin A)[r]).2.1 := by
  rw [edgeListFin_getElem_fst, edgeListFin_getElem_snd]
  have hmem : (edgeListRaw A)[r.1]'(by simpa using r.2) ∈ edgeListRaw A := List.getElem_mem _
  exact ((mem_edgeListRaw_iff A _).mp hmem).2.2.1

theorem edgeListFin_ne (A : UnweightedGraph) (r : Fin (edgeListFin A).length) :
    ((edgeListFin A)[r]).1 ≠ ((edgeListFin A)[r]).2 := fun h ↦ by
  have := edgeListFin_lt A r
  rw [h] at this
  exact lt_irrefl _ this

theorem edgeListFin_uniq (A : UnweightedGraph) (r₁ r₂ : Fin (edgeListFin A).length)
    (h : s(((edgeListFin A)[r₁]).1, ((edgeListFin A)[r₁]).2) =
         s(((edgeListFin A)[r₂]).1, ((edgeListFin A)[r₂]).2)) : r₁ = r₂ := by
  have hlt1 := edgeListFin_lt A r₁
  have hlt2 := edgeListFin_lt A r₂
  have hpair : ((edgeListFin A)[r₁]).1 = ((edgeListFin A)[r₂]).1 ∧
      ((edgeListFin A)[r₁]).2 = ((edgeListFin A)[r₂]).2 := by
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
    · exfalso
      have h1' : ((edgeListFin A)[r₁]).1.1 = ((edgeListFin A)[r₂]).2.1 := congrArg Fin.val h1
      have h2' : ((edgeListFin A)[r₁]).2.1 = ((edgeListFin A)[r₂]).1.1 := congrArg Fin.val h2
      omega
  have hraw : (edgeListRaw A)[r₁.1]'(by simpa using r₁.2) =
      (edgeListRaw A)[r₂.1]'(by simpa using r₂.2) := by
    apply Prod.ext
    · rw [← edgeListFin_getElem_fst, ← edgeListFin_getElem_fst, hpair.1]
    · rw [← edgeListFin_getElem_snd, ← edgeListFin_getElem_snd, hpair.2]
  exact Fin.ext ((List.Nodup.getElem_inj_iff (edgeListRaw_nodup A)).mp hraw)

theorem edgeListFin_cov (A : UnweightedGraph) (e : Sym2 (Fin A.length)) :
    e ∈ (toSimpleGraph A).edgeSet ↔
      ∃ r : Fin (edgeListFin A).length, e = s(((edgeListFin A)[r]).1, ((edgeListFin A)[r]).2) := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, toSimpleGraph_adj]
    constructor
    · rintro ⟨hne, hadj⟩
      have hget : ∀ i : Fin A.length, A.getD i.1 [] = A[i] := fun i ↦
        List.getD_eq_getElem A [] i.2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have hmem : (u.1, v.1) ∈ edgeListRaw A :=
          (mem_edgeListRaw_iff A (u.1, v.1)).mpr
            ⟨u.2, v.2, hlt, by simpa [hget u, hget v] using hadj⟩
        obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hmem
        let r : Fin (edgeListFin A).length := ⟨k, by simpa using hk⟩
        refine ⟨r, ?_⟩
        have h1 : ((edgeListFin A)[r]).1 = u :=
          Fin.ext (by rw [edgeListFin_getElem_fst]; exact congrArg Prod.fst heq)
        have h2 : ((edgeListFin A)[r]).2 = v :=
          Fin.ext (by rw [edgeListFin_getElem_snd]; exact congrArg Prod.snd heq)
        rw [h1, h2]
      · have hmem : (v.1, u.1) ∈ edgeListRaw A :=
          (mem_edgeListRaw_iff A (v.1, u.1)).mpr
            ⟨v.2, u.2, hlt, by simpa [hget u, hget v] using hadj.symm⟩
        obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hmem
        let r : Fin (edgeListFin A).length := ⟨k, by simpa using hk⟩
        refine ⟨r, ?_⟩
        have h1 : ((edgeListFin A)[r]).1 = v :=
          Fin.ext (by rw [edgeListFin_getElem_fst]; exact congrArg Prod.fst heq)
        have h2 : ((edgeListFin A)[r]).2 = u :=
          Fin.ext (by rw [edgeListFin_getElem_snd]; exact congrArg Prod.snd heq)
        rw [h1, h2, Sym2.eq_swap]
    · rintro ⟨r, heq⟩
      have hmem : (edgeListRaw A)[r.1]'(by simpa using r.2) ∈ edgeListRaw A := List.getElem_mem _
      have hspec := (mem_edgeListRaw_iff A _).mp hmem
      have hget : ∀ i : Fin A.length, A.getD i.1 [] = A[i] := fun i ↦
        List.getD_eq_getElem A [] i.2
      have hadj_r : (toSimpleGraph A).Adj ((edgeListFin A)[r]).1 ((edgeListFin A)[r]).2 := by
        refine ⟨edgeListFin_ne A r, ?_⟩
        have h1 := edgeListFin_getElem_fst A r
        have h2 := edgeListFin_getElem_snd A r
        have hspec' := hspec.2.2.2
        rw [← h1, ← h2, hget, hget] at hspec'
        exact hspec'
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj_r
      · exact hadj_r.symm

theorem computableInPolyTime_edgeListRaw :
    ComputableInPolyTime edgeListRaw encUnweightedGraph (encList (encPair encUnary encUnary)) := by
  unfold edgeListRaw
  refine flatMapWithInput (range.comp (by fun_prop)) ?_
  refine mapWithInput (filterWithInput (range.comp (by fun_prop)) ?_) (by fun_prop)
  fun_prop

/-! ### 2. Signed Adjacency Table for Simultaneous Disjoint Sign-Crossing Replacement -/

/-- Boolean unordered-pair equality `(a, b) = (c, d)` or `(a, b) = (d, c)`. -/
@[expose]
def pairUnorderedEq (a b c d : ℕ) : Bool :=
  (a == c && b == d) || (a == d && b == c)

theorem pairUnorderedEq_eq (a b c d : ℕ) :
    pairUnorderedEq a b c d = ((a == c && b == d) || (a == d && b == c)) := rfl

theorem pairUnorderedEq_comm (a b c d : ℕ) :
    pairUnorderedEq a b c d = pairUnorderedEq b a c d := by
  unfold pairUnorderedEq
  rw [Bool.or_comm, Bool.and_comm (a == d), Bool.and_comm (a == c)]

theorem pairUnorderedEq_iff_sym2 {n : ℕ} (a b c d : Fin n) :
    pairUnorderedEq a.1 b.1 c.1 d.1 = true ↔ s(a, b) = s(c, d) := by
  simp [pairUnorderedEq, Fin.ext_iff]

/-- Boolean check whether `{a, b}` appears in `subEdges`. -/
@[expose]
def hasSubEdge (subEdges : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  !(subEdges.filter fun e ↦ pairUnorderedEq a b e.1 e.2).isEmpty

theorem hasSubEdge_comm (subEdges : List (ℕ × ℕ)) (a b : ℕ) :
    hasSubEdge subEdges a b = hasSubEdge subEdges b a := by
  unfold hasSubEdge
  congr 2
  refine List.filter_congr fun e _ ↦ pairUnorderedEq_comm a b e.1 e.2

theorem hasSubEdge_eq_true_iff (subEdges : List (ℕ × ℕ)) (a b : ℕ) :
    hasSubEdge subEdges a b = true ↔ ∃ e ∈ subEdges, pairUnorderedEq a b e.1 e.2 = true := by
  unfold hasSubEdge
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.isEmpty_iff, List.filter_eq_nil_iff]
  push Not
  rfl

/-- Boolean check whether `{a, b}` is one of the two edges of any crossing in `crossings`. -/
@[expose]
def isCrossedEdge (crossings : List ((ℕ × ℕ) × (ℕ × ℕ))) (a b : ℕ) : Bool :=
  !(crossings.filter fun c ↦
    pairUnorderedEq a b c.1.1 c.1.2 || pairUnorderedEq a b c.2.1 c.2.2).isEmpty

theorem isCrossedEdge_comm (crossings : List ((ℕ × ℕ) × (ℕ × ℕ))) (a b : ℕ) :
    isCrossedEdge crossings a b = isCrossedEdge crossings b a := by
  unfold isCrossedEdge
  congr 2
  refine List.filter_congr fun c _ ↦ by
    rw [pairUnorderedEq_comm a b c.1.1 c.1.2, pairUnorderedEq_comm a b c.2.1 c.2.2]

theorem isCrossedEdge_eq_true_iff (crossings : List ((ℕ × ℕ) × (ℕ × ℕ))) (a b : ℕ) :
    isCrossedEdge crossings a b = true ↔
      ∃ c ∈ crossings, pairUnorderedEq a b c.1.1 c.1.2 = true ∨
        pairUnorderedEq a b c.2.1 c.2.2 = true := by
  unfold isCrossedEdge
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.isEmpty_iff, List.filter_eq_nil_iff]
  push Not
  simp only [Bool.or_eq_true]

/-- Boolean adjacency predicate of the 6-vertex `signCrossingGadget`. -/
@[expose]
def signCrossingAdjBool (p q : ℕ) : Bool :=
  pairUnorderedEq p q 0 4 || pairUnorderedEq p q 4 1 ||
  pairUnorderedEq p q 1 2 || pairUnorderedEq p q 2 5 ||
  pairUnorderedEq p q 5 3 || pairUnorderedEq p q 3 0 ||
  pairUnorderedEq p q 4 5

theorem signCrossingAdjBool_comm (p q : ℕ) :
    signCrossingAdjBool p q = signCrossingAdjBool q p := by
  unfold signCrossingAdjBool
  rw [pairUnorderedEq_comm p q 0 4, pairUnorderedEq_comm p q 4 1, pairUnorderedEq_comm p q 1 2,
    pairUnorderedEq_comm p q 2 5, pairUnorderedEq_comm p q 5 3, pairUnorderedEq_comm p q 3 0,
    pairUnorderedEq_comm p q 4 5]

theorem signCrossingAdjBool_iff (p q : Fin 6) :
    signCrossingAdjBool p.1 q.1 = true ↔ signCrossingGadget.Adj p q := by
  fin_cases p <;> fin_cases q <;> decide

/-- Entry `(x, y)` of the signed adjacency table for simultaneous sign-crossing replacement. -/
@[expose]
def buildSignedEntry (V_sub : ℕ) (subEdges : List (ℕ × ℕ))
    (crossings : List ((ℕ × ℕ) × (ℕ × ℕ))) (x y : ℕ) : ℤ :=
  if x == y then 0
  else if x < V_sub && y < V_sub then
    if hasSubEdge subEdges x y && !(isCrossedEdge crossings x y) then 1 else 0
  else if x < V_sub then
    let idx := (y - V_sub) / 6
    let p := (y - V_sub) % 6
    let c := crossings.getD idx ((0, 0), (0, 0))
    if idx < crossings.length &&
       ((p == 0 && x == c.1.1) || (p == 1 && x == c.2.1) ||
        (p == 2 && x == c.1.2) || (p == 3 && x == c.2.2)) then 1 else 0
  else if y < V_sub then
    let idx := (x - V_sub) / 6
    let p := (x - V_sub) % 6
    let c := crossings.getD idx ((0, 0), (0, 0))
    if idx < crossings.length &&
       ((p == 0 && y == c.1.1) || (p == 1 && y == c.2.1) ||
        (p == 2 && y == c.1.2) || (p == 3 && y == c.2.2)) then 1 else 0
  else
    let i := (x - V_sub) / 6
    let p := (x - V_sub) % 6
    let j := (y - V_sub) / 6
    let q := (y - V_sub) % 6
    if i == j && i < crossings.length && signCrossingAdjBool p q then
      if pairUnorderedEq p q 4 5 then -1 else 1
    else 0

theorem buildSignedEntry_self (V_sub : ℕ) (subEdges : List (ℕ × ℕ))
    (crossings : List ((ℕ × ℕ) × (ℕ × ℕ))) (x : ℕ) :
    buildSignedEntry V_sub subEdges crossings x x = 0 := by
  simp [buildSignedEntry]

theorem buildSignedEntry_symm (V_sub : ℕ) (subEdges : List (ℕ × ℕ))
    (crossings : List ((ℕ × ℕ) × (ℕ × ℕ))) (x y : ℕ) :
    buildSignedEntry V_sub subEdges crossings x y =
      buildSignedEntry V_sub subEdges crossings y x := by
  unfold buildSignedEntry
  by_cases hxy : x = y
  · subst hxy; simp
  · have hyx : y ≠ x := Ne.symm hxy
    simp only [beq_iff_eq, hxy, hyx, ↓reduceIte]
    by_cases hx : x < V_sub <;> by_cases hy : y < V_sub
    · simp only [hx, hy, decide_true, Bool.and_self, ↓reduceIte,
        hasSubEdge_comm subEdges x y, isCrossedEdge_comm crossings x y]
    · simp [hx, hy]
    · simp [hx, hy]
    · simp only [hx, hy, decide_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
        signCrossingAdjBool_comm ((x - V_sub) % 6) ((y - V_sub) % 6),
        pairUnorderedEq_comm ((x - V_sub) % 6) ((y - V_sub) % 6) 4 5]
      by_cases hij : (x - V_sub) / 6 = (y - V_sub) / 6
      · rw [hij]
      · have hji : (y - V_sub) / 6 ≠ (x - V_sub) / 6 := Ne.symm hij
        simp only [beq_eq_false_iff_ne.mpr hij, beq_eq_false_iff_ne.mpr hji, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]

theorem buildSignedEntry_values (V_sub : ℕ) (subEdges : List (ℕ × ℕ))
    (crossings : List ((ℕ × ℕ) × (ℕ × ℕ))) (x y : ℕ) :
    buildSignedEntry V_sub subEdges crossings x y = 0 ∨
    buildSignedEntry V_sub subEdges crossings x y = 1 ∨
    buildSignedEntry V_sub subEdges crossings x y = -1 := by
  unfold buildSignedEntry
  dsimp only
  split_ifs <;> simp

/-- Dense `SignedGraph` table of size `V_sub + 6 * crossings.length` implementing simultaneous
disjoint sign-crossing replacement. -/
@[expose]
def buildSignedTable (V_sub : ℕ) (subEdges : List (ℕ × ℕ))
    (crossings : List ((ℕ × ℕ) × (ℕ × ℕ))) : SignedGraph :=
  let N := V_sub + 6 * crossings.length
  (List.range N).map fun x ↦
    (List.range N).map fun y ↦
      buildSignedEntry V_sub subEdges crossings x y

@[simp]
theorem buildSignedTable_length (V_sub : ℕ) (subEdges : List (ℕ × ℕ))
    (crossings : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    (buildSignedTable V_sub subEdges crossings).length = V_sub + 6 * crossings.length := by
  simp [buildSignedTable]

theorem signedEntry_buildSignedTable (V_sub : ℕ) (subEdges : List (ℕ × ℕ))
    (crossings : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (x y : Fin (buildSignedTable V_sub subEdges crossings).length) :
    signedEntry (buildSignedTable V_sub subEdges crossings) x y =
      buildSignedEntry V_sub subEdges crossings x.1 y.1 := by
  have hget : ∀ a b : Fin (buildSignedTable V_sub subEdges crossings).length,
      (buildSignedTable V_sub subEdges crossings)[a].getD b.1 0 =
        buildSignedEntry V_sub subEdges crossings a.1 b.1 := by
    intro a b
    have hb : b.1 < V_sub + 6 * crossings.length := by
      rw [← buildSignedTable_length V_sub subEdges crossings]; exact b.2
    change (buildSignedTable V_sub subEdges crossings)[a.1].getD b.1 0 = _
    unfold buildSignedTable
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hb, Option.map_some, Option.getD_some]
  rw [signedEntry_eq]
  by_cases hxy : x = y
  · subst hxy; simp [buildSignedEntry_self]
  · simp only [hxy, ↓reduceIte]
    split_ifs
    · exact hget x y
    · rw [hget y x, buildSignedEntry_symm]

/-- Vertex bijection `Fin V_sub ⊕ Fin k × Fin 6 ≃ Fin (V_sub + 6 * k)`. -/
@[expose]
def signedTableVertEquiv (V_sub k : ℕ) : Fin V_sub ⊕ Fin k × Fin 6 ≃ Fin (V_sub + 6 * k) where
  toFun
    | Sum.inl a => ⟨a.1, by omega⟩
    | Sum.inr (i, p) => ⟨V_sub + 6 * i.1 + p.1, by have := i.2; have := p.2; omega⟩
  invFun x :=
    if h : x.1 < V_sub then
      Sum.inl ⟨x.1, h⟩
    else
      Sum.inr (⟨(x.1 - V_sub) / 6, by have := x.2; omega⟩, ⟨(x.1 - V_sub) % 6, by omega⟩)
  left_inv x := by
    rcases x with a | ⟨i, p⟩
    · simp [a.2]
    · have hge : ¬ (V_sub + 6 * i.1 + p.1 < V_sub) := by omega
      have hsub : V_sub + 6 * i.1 + p.1 - V_sub = 6 * i.1 + p.1 := by omega
      have hdiv : (6 * i.1 + p.1) / 6 = i.1 := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt p.2, add_zero]
      have hmod : (6 * i.1 + p.1) % 6 = p.1 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2]
      simp [hge, hsub, hdiv, hmod]
  right_inv x := by
    by_cases h : x.1 < V_sub
    · simp [h]
    · simp only [h, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      omega

private theorem buildSignedEntry_inl_inl {V_sub : ℕ}
    {subEdges : List (ℕ × ℕ)} {crossings : List ((ℕ × ℕ) × (ℕ × ℕ))}
    {H : SimpleGraph (Fin V_sub)}
    {C : List ((Fin V_sub × Fin V_sub) × (Fin V_sub × Fin V_sub))}
    (hH : ∀ a b : Fin V_sub, H.Adj a b ↔ a ≠ b ∧ hasSubEdge subEdges a.1 b.1 = true)
    (hcrossed : ∀ a b : Fin V_sub,
      isCrossedEdge crossings a.1 b.1 = true ↔
        ∃ c ∈ C, s(a, b) = s(c.1.1, c.1.2) ∨ s(a, b) = s(c.2.1, c.2.2))
    (a b : Fin V_sub) :
    ((replaceCrossingsGraph H C).Adj (Sum.inl a) (Sum.inl b) ↔
      a ≠ b ∧ buildSignedEntry V_sub subEdges crossings a.1 b.1 ≠ 0) ∧
    ((replaceCrossingsGraph H C).Adj (Sum.inl a) (Sum.inl b) →
      buildSignedEntry V_sub subEdges crossings a.1 b.1 =
        replaceCrossingsWeight C s(Sum.inl a, Sum.inl b)) := by
  have hval : buildSignedEntry V_sub subEdges crossings a.1 b.1 =
      if a = b then 0
      else if hasSubEdge subEdges a.1 b.1 && !(isCrossedEdge crossings a.1 b.1) then 1
      else 0 := by
    unfold buildSignedEntry
    by_cases hab : a = b
    · subst hab; simp
    · have hab' : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
      simp [hab, hab', a.2, b.2]
  have hadj_iff : (replaceCrossingsGraph H C).Adj (Sum.inl a) (Sum.inl b) ↔
      a ≠ b ∧ hasSubEdge subEdges a.1 b.1 = true ∧ isCrossedEdge crossings a.1 b.1 = false := by
    change (H.Adj a b ∧ ∀ c ∈ C, s(a, b) ≠ s(c.1.1, c.1.2) ∧ s(a, b) ≠ s(c.2.1, c.2.2)) ↔ _
    rw [hH a b]
    have hnot : (∀ c ∈ C, s(a, b) ≠ s(c.1.1, c.1.2) ∧ s(a, b) ≠ s(c.2.1, c.2.2)) ↔
        isCrossedEdge crossings a.1 b.1 = false := by
      rw [Bool.eq_false_iff, ne_eq, hcrossed a b]
      push Not
      rfl
    rw [hnot, and_assoc]
  rw [hval, hadj_iff]
  constructor
  · by_cases hab : a = b
    · simp [hab]
    · simp only [hab, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
      cases hasSubEdge subEdges a.1 b.1 <;> cases isCrossedEdge crossings a.1 b.1 <;> simp
  · rintro ⟨hne, h1, h2⟩
    simp [hne, h1, h2, replaceCrossingsWeight_inl_inl]

private theorem buildSignedEntry_inl_inr {V_sub : ℕ}
    {subEdges : List (ℕ × ℕ)} {crossings : List ((ℕ × ℕ) × (ℕ × ℕ))}
    {H : SimpleGraph (Fin V_sub)}
    {C : List ((Fin V_sub × Fin V_sub) × (Fin V_sub × Fin V_sub))}
    (hClen : C.length = crossings.length)
    (hC : ∀ (i : Fin C.length),
      let ci := C[i]
      let ri := crossings[i.1]'(by omega)
      ci.1.1.1 = ri.1.1 ∧ ci.1.2.1 = ri.1.2 ∧ ci.2.1.1 = ri.2.1 ∧ ci.2.2.1 = ri.2.2)
    (a : Fin V_sub) (j : Fin C.length) (q : Fin 6) :
    ((replaceCrossingsGraph H C).Adj (Sum.inl a) (Sum.inr (j, q)) ↔
      buildSignedEntry V_sub subEdges crossings a.1 (V_sub + 6 * j.1 + q.1) ≠ 0) ∧
    ((replaceCrossingsGraph H C).Adj (Sum.inl a) (Sum.inr (j, q)) →
      buildSignedEntry V_sub subEdges crossings a.1 (V_sub + 6 * j.1 + q.1) =
        replaceCrossingsWeight C s(Sum.inl a, Sum.inr (j, q))) := by
  have hne_val : a.1 ≠ V_sub + 6 * j.1 + q.1 := by have := a.2; omega
  have hge : ¬ (V_sub + 6 * j.1 + q.1 < V_sub) := by omega
  have hsub : V_sub + 6 * j.1 + q.1 - V_sub = 6 * j.1 + q.1 := by omega
  have hdiv : (6 * j.1 + q.1) / 6 = j.1 := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt q.2, add_zero]
  have hmod : (6 * j.1 + q.1) % 6 = q.1 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt q.2]
  have hjlt : j.1 < crossings.length := by omega
  have hgetD : crossings.getD j.1 ((0, 0), (0, 0)) = crossings[j.1]'hjlt :=
    List.getD_eq_getElem crossings _ hjlt
  have hc := hC j
  dsimp only at hc
  let cond : Bool :=
    (q.1 == 0 && a.1 == (crossings[j.1]'hjlt).1.1) ||
    (q.1 == 1 && a.1 == (crossings[j.1]'hjlt).2.1) ||
    (q.1 == 2 && a.1 == (crossings[j.1]'hjlt).1.2) ||
    (q.1 == 3 && a.1 == (crossings[j.1]'hjlt).2.2)
  have hcond : cond = true ↔ (replaceCrossingsGraph H C).Adj (Sum.inl a) (Sum.inr (j, q)) := by
    change cond = true ↔ (a = C[j].1.1 ∧ q = 0) ∨ (a = C[j].2.1 ∧ q = 1) ∨
      (a = C[j].1.2 ∧ q = 2) ∨ (a = C[j].2.2 ∧ q = 3)
    simp only [cond, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Fin.ext_iff,
      ← hc.1, ← hc.2.1, ← hc.2.2.1, ← hc.2.2.2]
    tauto
  have hval : buildSignedEntry V_sub subEdges crossings a.1 (V_sub + 6 * j.1 + q.1) =
      if cond then 1 else 0 := by
    unfold buildSignedEntry
    dsimp only [cond]
    simp only [beq_iff_eq, hne_val, ↓reduceIte, a.2, hge, decide_true, decide_false,
      Bool.and_false, Bool.false_eq_true, hsub, hdiv, hmod, hjlt, Bool.true_and, hgetD]
  rw [hval]
  constructor
  · rw [← hcond]; cases cond <;> simp
  · intro hadj; rw [hcond.mpr hadj]; simp [replaceCrossingsWeight_inl_inr]

private theorem buildSignedEntry_inr_inr {V_sub : ℕ}
    {subEdges : List (ℕ × ℕ)} {crossings : List ((ℕ × ℕ) × (ℕ × ℕ))}
    {H : SimpleGraph (Fin V_sub)}
    {C : List ((Fin V_sub × Fin V_sub) × (Fin V_sub × Fin V_sub))}
    (hClen : C.length = crossings.length)
    (i j : Fin C.length) (p q : Fin 6) :
    ((replaceCrossingsGraph H C).Adj (Sum.inr (i, p)) (Sum.inr (j, q)) ↔
      (i, p) ≠ (j, q) ∧
      buildSignedEntry V_sub subEdges crossings
        (V_sub + 6 * i.1 + p.1) (V_sub + 6 * j.1 + q.1) ≠ 0) ∧
    ((replaceCrossingsGraph H C).Adj (Sum.inr (i, p)) (Sum.inr (j, q)) →
      buildSignedEntry V_sub subEdges crossings
        (V_sub + 6 * i.1 + p.1) (V_sub + 6 * j.1 + q.1) =
        replaceCrossingsWeight C s(Sum.inr (i, p), Sum.inr (j, q))) := by
  have hge1 : ¬ (V_sub + 6 * i.1 + p.1 < V_sub) := by omega
  have hge2 : ¬ (V_sub + 6 * j.1 + q.1 < V_sub) := by omega
  have hsub1 : V_sub + 6 * i.1 + p.1 - V_sub = 6 * i.1 + p.1 := by omega
  have hsub2 : V_sub + 6 * j.1 + q.1 - V_sub = 6 * j.1 + q.1 := by omega
  have hdiv1 : (6 * i.1 + p.1) / 6 = i.1 := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt p.2, add_zero]
  have hmod1 : (6 * i.1 + p.1) % 6 = p.1 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2]
  have hdiv2 : (6 * j.1 + q.1) / 6 = j.1 := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt q.2, add_zero]
  have hmod2 : (6 * j.1 + q.1) % 6 = q.1 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt q.2]
  have hilt : i.1 < crossings.length := by omega
  have hval : buildSignedEntry V_sub subEdges crossings
        (V_sub + 6 * i.1 + p.1) (V_sub + 6 * j.1 + q.1) =
      if (i, p) = (j, q) then 0
      else if i = j ∧ signCrossingGadget.Adj p q then
        if s(p, q) = s((4 : Fin 6), (5 : Fin 6)) then -1 else 1
      else 0 := by
    unfold buildSignedEntry
    by_cases heq : (i, p) = (j, q)
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp
    · have hne_val : V_sub + 6 * i.1 + p.1 ≠ V_sub + 6 * j.1 + q.1 := by
        intro h
        have hi : i.1 = j.1 := by have := p.2; have := q.2; omega
        have hp : p.1 = q.1 := by have := p.2; have := q.2; omega
        exact heq (Prod.ext (Fin.ext hi) (Fin.ext hp))
      simp only [heq, hne_val, beq_iff_eq, ↓reduceIte, hge1, hge2, decide_false,
        Bool.and_self, hsub1, hsub2, hdiv1, hmod1, hdiv2, hmod2, hilt, decide_true, Bool.and_true]
      by_cases hij : i = j
      · subst hij
        simp only [true_and]
        by_cases hadj : signCrossingGadget.Adj p q
        · have hbool := (signCrossingAdjBool_iff p q).mpr hadj
          simp only [hadj, hbool, ↓reduceIte]
          by_cases h45 : s(p, q) = s((4 : Fin 6), (5 : Fin 6))
          · have hpq : pairUnorderedEq p.1 q.1 4 5 = true := by
              simpa using (pairUnorderedEq_iff_sym2 p q 4 5).mpr h45
            simp [h45, hpq]
          · have hpq : pairUnorderedEq p.1 q.1 4 5 = false := by
              cases h : pairUnorderedEq p.1 q.1 4 5
              · rfl
              · exact (h45 ((pairUnorderedEq_iff_sym2 p q 4 5).mp h)).elim
            simp [h45, hpq]
        · have hbool : signCrossingAdjBool p.1 q.1 = false := by
            cases h : signCrossingAdjBool p.1 q.1
            · rfl
            · exact (hadj ((signCrossingAdjBool_iff p q).mp h)).elim
          simp [hadj, hbool]
      · have hij' : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
        simp [hij, hij']
  rw [hval]
  change (i = j ∧ signCrossingGadget.Adj p q ↔ _) ∧ _
  constructor
  · by_cases heq : (i, p) = (j, q)
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp
    · simp only [heq, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
      by_cases hadj : i = j ∧ signCrossingGadget.Adj p q
      · simp only [hadj.1, hadj.2, and_self, ↓reduceIte, true_iff]
        split_ifs <;> decide
      · simp [hadj]
  · rintro ⟨rfl, hadj⟩
    have hne_pq : (i, p) ≠ (i, q) := fun h ↦
      signCrossingGadget.loopless.irrefl p ((Prod.mk.inj h).2 ▸ hadj)
    simp [hne_pq, hadj, replaceCrossingsWeight_inr_inr, signCrossingWeight_eq]

/-- Weight-preserving graph isomorphism between
`(replaceCrossingsGraph H C, replaceCrossingsWeight C)`
and `(signedToSimpleGraph (buildSignedTable V_sub subEdges crossings), signedWeight ...)`. -/
theorem buildSignedTable_iso_replaceCrossings {V_sub : ℕ}
    {subEdges : List (ℕ × ℕ)} {crossings : List ((ℕ × ℕ) × (ℕ × ℕ))}
    {H : SimpleGraph (Fin V_sub)}
    {C : List ((Fin V_sub × Fin V_sub) × (Fin V_sub × Fin V_sub))}
    (hH : ∀ a b : Fin V_sub, H.Adj a b ↔ a ≠ b ∧ hasSubEdge subEdges a.1 b.1 = true)
    (hClen : C.length = crossings.length)
    (hC : ∀ (i : Fin C.length),
      let ci := C[i]
      let ri := crossings[i.1]'(by omega)
      ci.1.1.1 = ri.1.1 ∧ ci.1.2.1 = ri.1.2 ∧ ci.2.1.1 = ri.2.1 ∧ ci.2.2.1 = ri.2.2) :
    ∃ iso : replaceCrossingsGraph H C ≃g
        signedToSimpleGraph (buildSignedTable V_sub subEdges crossings),
      ∀ x y, (replaceCrossingsGraph H C).Adj x y →
        signedEntry (buildSignedTable V_sub subEdges crossings) (iso x) (iso y) =
          replaceCrossingsWeight C s(x, y) := by
  let T := buildSignedTable V_sub subEdges crossings
  let eFin : Fin (V_sub + 6 * crossings.length) ≃ Fin T.length :=
    finCongr (buildSignedTable_length V_sub subEdges crossings).symm
  let eC : (Fin V_sub ⊕ Fin C.length × Fin 6) ≃ (Fin V_sub ⊕ Fin crossings.length × Fin 6) :=
    Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr (finCongr hClen) (Equiv.refl _))
  let e : (Fin V_sub ⊕ Fin C.length × Fin 6) ≃ Fin T.length :=
    eC.trans ((signedTableVertEquiv V_sub crossings.length).trans eFin)
  have hcrossed_iff : ∀ a b : Fin V_sub,
      isCrossedEdge crossings a.1 b.1 = true ↔
        ∃ c ∈ C, s(a, b) = s(c.1.1, c.1.2) ∨ s(a, b) = s(c.2.1, c.2.2) := by
    intro a b
    rw [isCrossedEdge_eq_true_iff]
    constructor
    · rintro ⟨r, hr, hor⟩
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hr
      let iC : Fin C.length := ⟨idx, by omega⟩
      refine ⟨C[iC], List.getElem_mem _, ?_⟩
      have hc := hC iC
      dsimp only at hc
      rcases hor with h1 | h2
      · left; rw [← pairUnorderedEq_iff_sym2]; rwa [hc.1, hc.2.1]
      · right; rw [← pairUnorderedEq_iff_sym2]; rwa [hc.2.2.1, hc.2.2.2]
    · rintro ⟨c, hc, hor⟩
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
      refine ⟨crossings[idx]'(by omega), List.getElem_mem _, ?_⟩
      have hspec := hC ⟨idx, hidx⟩
      dsimp only at hspec
      rcases hor with h1 | h2
      · left; rw [← hspec.1, ← hspec.2.1]; exact (pairUnorderedEq_iff_sym2 _ _ _ _).mpr h1
      · right; rw [← hspec.2.2.1, ← hspec.2.2.2]; exact (pairUnorderedEq_iff_sym2 _ _ _ _).mpr h2
  have hentry : ∀ x y : Fin V_sub ⊕ Fin C.length × Fin 6,
      ((replaceCrossingsGraph H C).Adj x y ↔
        e x ≠ e y ∧ signedEntry T (e x) (e y) ≠ 0) ∧
      ((replaceCrossingsGraph H C).Adj x y →
        signedEntry T (e x) (e y) = replaceCrossingsWeight C s(x, y)) := by
    intro x y
    rw [signedEntry_buildSignedTable]
    rcases x with a | ⟨i, p⟩ <;> rcases y with b | ⟨j, q⟩
    · have h := buildSignedEntry_inl_inl hH hcrossed_iff a b
      have hne_iff : e (Sum.inl a) ≠ e (Sum.inl b) ↔ a ≠ b :=
        e.injective.ne_iff.trans Sum.inl_injective.ne_iff
      exact ⟨by rw [hne_iff]; exact h.1, h.2⟩
    · have h := buildSignedEntry_inl_inr (H := H) (subEdges := subEdges) hClen hC a j q
      have hne : e (Sum.inl a) ≠ e (Sum.inr (j, q)) := e.injective.ne (by simp)
      exact ⟨by simp only [hne, ne_eq, not_false_eq_true, true_and]; exact h.1, h.2⟩
    · have h := buildSignedEntry_inl_inr (H := H) (subEdges := subEdges) hClen hC b i p
      have hne : e (Sum.inr (i, p)) ≠ e (Sum.inl b) := e.injective.ne (by simp)
      have hsymm : buildSignedEntry V_sub subEdges crossings (V_sub + 6 * i.1 + p.1) b.1 =
          buildSignedEntry V_sub subEdges crossings b.1 (V_sub + 6 * i.1 + p.1) :=
        buildSignedEntry_symm V_sub subEdges crossings _ _
      refine ⟨?_, ?_⟩
      · simp only [hne, ne_eq, not_false_eq_true, true_and]
        change (replaceCrossingsGraph H C).Adj (Sum.inr (i, p)) (Sum.inl b) ↔
          buildSignedEntry V_sub subEdges crossings (V_sub + 6 * i.1 + p.1) b.1 ≠ 0
        rw [adj_comm, hsymm]; exact h.1
      · intro hadj
        change buildSignedEntry V_sub subEdges crossings (V_sub + 6 * i.1 + p.1) b.1 =
          replaceCrossingsWeight C s(Sum.inr (i, p), Sum.inl b)
        rw [hsymm, Sym2.eq_swap]; exact h.2 hadj.symm
    · have h := buildSignedEntry_inr_inr (H := H) (subEdges := subEdges) (C := C) hClen i j p q
      have hne_iff : e (Sum.inr (i, p)) ≠ e (Sum.inr (j, q)) ↔ (i, p) ≠ (j, q) :=
        e.injective.ne_iff.trans Sum.inr_injective.ne_iff
      exact ⟨by rw [hne_iff]; exact h.1, h.2⟩
  refine ⟨⟨e, fun {x y} ↦ (hentry x y).1.symm⟩, fun x y h ↦ (hentry x y).2 h⟩

theorem perfMatchSignedTable_buildSignedTable {V_sub : ℕ}
    {subEdges : List (ℕ × ℕ)} {crossings : List ((ℕ × ℕ) × (ℕ × ℕ))}
    {H : SimpleGraph (Fin V_sub)}
    {C : List ((Fin V_sub × Fin V_sub) × (Fin V_sub × Fin V_sub))}
    (hH : ∀ a b : Fin V_sub, H.Adj a b ↔ a ≠ b ∧ hasSubEdge subEdges a.1 b.1 = true)
    (hClen : C.length = crossings.length)
    (hC : ∀ (i : Fin C.length),
      let ci := C[i]
      let ri := crossings[i.1]'(by omega)
      ci.1.1.1 = ri.1.1 ∧ ci.1.2.1 = ri.1.2 ∧ ci.2.1.1 = ri.2.1 ∧ ci.2.2.1 = ri.2.2) :
    perfMatchSignedTable (buildSignedTable V_sub subEdges crossings) =
      perfMatchWeightedInt (replaceCrossingsGraph H C) (replaceCrossingsWeight C) := by
  obtain ⟨iso, hw⟩ := buildSignedTable_iso_replaceCrossings hH hClen hC
  exact (perfMatchWeighted_iso iso fun x y hxy ↦ by
    rw [signedWeight_mk]; exact hw x y hxy).symm

theorem isSignedRingBlowup_buildSignedTable {V_sub : ℕ}
    {subEdges : List (ℕ × ℕ)} {crossings : List ((ℕ × ℕ) × (ℕ × ℕ))}
    {H : SimpleGraph (Fin V_sub)}
    {C : List ((Fin V_sub × Fin V_sub) × (Fin V_sub × Fin V_sub))}
    (hH : ∀ a b : Fin V_sub, H.Adj a b ↔ a ≠ b ∧ hasSubEdge subEdges a.1 b.1 = true)
    (hClen : C.length = crossings.length)
    (hC : ∀ (i : Fin C.length),
      let ci := C[i]
      let ri := crossings[i.1]'(by omega)
      ci.1.1.1 = ri.1.1 ∧ ci.1.2.1 = ri.1.2 ∧ ci.2.1.1 = ri.2.1 ∧ ci.2.2.1 = ri.2.2)
    {W : Type} [Finite W] {Q_hat : SimpleGraph W} {B : List W}
    (hplane : IsOuterPlaneGraph Q_hat B)
    (f : (replaceCrossingsGraph H C).Copy (blowupGraph Q_hat {w | w ∈ B}))
    (hneg : ∀ (i : Fin C.length),
      ¬ IsBlowupVert (f (Sum.inr (i, 4))) ∧ ¬ IsBlowupVert (f (Sum.inr (i, 5)))) :
    IsSignedRingBlowup (buildSignedTable V_sub subEdges crossings) := by
  obtain ⟨iso, hw⟩ := buildSignedTable_iso_replaceCrossings hH hClen hC
  refine ⟨fun i j ↦ ?_, W, inferInstance, Q_hat, B, f.comp iso.symm.toCopy, hplane,
    fun i j hij ↦ ?_⟩
  · rw [signedEntry_buildSignedTable]
    exact buildSignedEntry_values V_sub subEdges crossings i.1 j.1
  · have hadjT : (signedToSimpleGraph (buildSignedTable V_sub subEdges crossings)).Adj i j := by
      refine ⟨fun h ↦ by
        subst h; rw [signedEntry_buildSignedTable, buildSignedEntry_self] at hij; omega,
        by omega⟩
    have hadjR : (replaceCrossingsGraph H C).Adj (iso.symm i) (iso.symm j) :=
      iso.symm.map_rel_iff.mpr hadjT
    have hw_eq := hw (iso.symm i) (iso.symm j) hadjR
    rw [iso.apply_symm_apply, iso.apply_symm_apply, hij] at hw_eq
    obtain ⟨idx, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ :=
      (replaceCrossingsWeight_eq_neg_one_iff C (iso.symm i) (iso.symm j)).mp hw_eq.symm
    · change ¬ IsBlowupVert (f (iso.symm i)) ∧ ¬ IsBlowupVert (f (iso.symm j))
      rw [h1, h2]; exact hneg idx
    · change ¬ IsBlowupVert (f (iso.symm i)) ∧ ¬ IsBlowupVert (f (iso.symm j))
      rw [h1, h2]; exact ⟨(hneg idx).2, (hneg idx).1⟩

/-! ### 3. Polynomial-Time Certificate for `buildSignedTable` -/

private abbrev BuildTableInput : Type :=
  (ℕ × List (ℕ × ℕ)) × List ((ℕ × ℕ) × (ℕ × ℕ))

private abbrev BuildEntryArg : Type :=
  (BuildTableInput × ℕ) × ℕ

private abbrev encCrossingList : List ((ℕ × ℕ) × (ℕ × ℕ)) ↪ List Bool :=
  encList (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))

private abbrev encBuildTableInput : BuildTableInput ↪ List Bool :=
  encPair (encPair encUnary (encList (encPair encUnary encUnary))) encCrossingList

private theorem computableInPolyTime_hasSubEdge :
    ComputableInPolyTime (fun p : (List (ℕ × ℕ) × ℕ) × ℕ ↦ hasSubEdge p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encPair encUnary encUnary)) encUnary) encUnary) encBool := by
  unfold hasSubEdge pairUnorderedEq
  refine bool_not.comp
    ((listIsEmpty (encA := encPair encUnary encUnary)
      (encL := encList (encPair encUnary encUnary))).comp ?_)
  refine filterWithInput (by fun_prop) (by fun_prop)

private theorem computableInPolyTime_isCrossedEdge :
    ComputableInPolyTime
      (fun p : (List ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ ↦ isCrossedEdge p.1.1 p.1.2 p.2)
      (encPair (encPair encCrossingList encUnary) encUnary) encBool := by
  unfold isCrossedEdge pairUnorderedEq
  refine bool_not.comp
    ((listIsEmpty (encA := encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
      (encL := encCrossingList)).comp ?_)
  refine filterWithInput (by fun_prop) (by fun_prop)

private theorem computableInPolyTime_iteBool {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {c : α → Bool} {yes no : α → β}
    (hc : ComputableInPolyTime c encA encBool)
    (hy : ComputableInPolyTime yes encA encB)
    (hn : ComputableInPolyTime no encA encB) :
    ComputableInPolyTime (fun a ↦ if c a = true then yes a else no a) encA encB :=
  ite_decide (by simpa [Bool.decide_eq_true] using hc) hy hn

private theorem computableInPolyTime_buildSignedEntry :
    ComputableInPolyTime
      (fun p : BuildEntryArg ↦
        buildSignedEntry p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair encBuildTableInput encUnary) encUnary) encIntBin := by
  let enc := encPair (encPair encBuildTableInput encUnary) encUnary
  have hV : ComputableInPolyTime (fun p : BuildEntryArg ↦ p.1.1.1.1) enc encUnary := by fun_prop
  have hE : ComputableInPolyTime (fun p : BuildEntryArg ↦ p.1.1.1.2) enc
      (encList (encPair encUnary encUnary)) := by fun_prop
  have hC : ComputableInPolyTime (fun p : BuildEntryArg ↦ p.1.1.2) enc encCrossingList := by
    fun_prop
  have hClen : ComputableInPolyTime (fun p : BuildEntryArg ↦ p.1.1.2.length) enc encUnary := by
    fun_prop
  have hx : ComputableInPolyTime (fun p : BuildEntryArg ↦ p.1.2) enc encUnary := by fun_prop
  have hy : ComputableInPolyTime (fun p : BuildEntryArg ↦ p.2) enc encUnary := by fun_prop
  have hsub : ComputableInPolyTime (fun p : BuildEntryArg ↦ hasSubEdge p.1.1.1.2 p.1.2 p.2)
      enc encBool :=
    computableInPolyTime_hasSubEdge.comp ((hE.prod hx).prod hy)
  have hcr : ComputableInPolyTime (fun p : BuildEntryArg ↦ isCrossedEdge p.1.1.2 p.1.2 p.2)
      enc encBool :=
    computableInPolyTime_isCrossedEdge.comp ((hC.prod hx).prod hy)
  have hxy_eq : ComputableInPolyTime (fun p : BuildEntryArg ↦ p.1.2 == p.2) enc encBool :=
    unary_beq' hx hy
  have hxV : ComputableInPolyTime (fun p : BuildEntryArg ↦ decide (p.1.2 < p.1.1.1.1))
      enc encBool := unary_lt' hx hV
  have hyV : ComputableInPolyTime (fun p : BuildEntryArg ↦ decide (p.2 < p.1.1.1.1))
      enc encBool := unary_lt' hy hV
  have hbr1 : ComputableInPolyTime
      (fun p : BuildEntryArg ↦
        if (hasSubEdge p.1.1.1.2 p.1.2 p.2 && !isCrossedEdge p.1.1.2 p.1.2 p.2) = true
        then (1 : ℤ) else 0) enc encIntBin :=
    computableInPolyTime_iteBool (bool_and' hsub (bool_not.comp hcr)) (const (1 : ℤ))
      (const (0 : ℤ))
  have hidx_y : ComputableInPolyTime (fun p : BuildEntryArg ↦ (p.2 - p.1.1.1.1) / 6)
      enc encUnary := unary_div' (unary_sub' hy hV) (const 6)
  have hp_y : ComputableInPolyTime (fun p : BuildEntryArg ↦ (p.2 - p.1.1.1.1) % 6)
      enc encUnary := unary_mod' (unary_sub' hy hV) (const 6)
  have hcy : ComputableInPolyTime
      (fun p : BuildEntryArg ↦ p.1.1.2.getD ((p.2 - p.1.1.1.1) / 6) ((0, 0), (0, 0))) enc
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) :=
    listGetDWithInput hC hidx_y ((0, 0), (0, 0))
  have hbr2 : ComputableInPolyTime
      (fun p : BuildEntryArg ↦
        let idx := (p.2 - p.1.1.1.1) / 6
        let q := (p.2 - p.1.1.1.1) % 6
        let c := p.1.1.2.getD idx ((0, 0), (0, 0))
        if (decide (idx < p.1.1.2.length) &&
            ((q == 0 && p.1.2 == c.1.1) || (q == 1 && p.1.2 == c.2.1) ||
             (q == 2 && p.1.2 == c.1.2) || (q == 3 && p.1.2 == c.2.2))) = true
        then (1 : ℤ) else 0) enc encIntBin := by
    have h11 : ComputableInPolyTime (fun p : BuildEntryArg ↦
        (p.1.1.2.getD ((p.2 - p.1.1.1.1) / 6) ((0, 0), (0, 0))).1.1) enc encUnary :=
      (fst _ _).comp ((fst _ _).comp hcy)
    have h12 : ComputableInPolyTime (fun p : BuildEntryArg ↦
        (p.1.1.2.getD ((p.2 - p.1.1.1.1) / 6) ((0, 0), (0, 0))).1.2) enc encUnary :=
      (snd _ _).comp ((fst _ _).comp hcy)
    have h21 : ComputableInPolyTime (fun p : BuildEntryArg ↦
        (p.1.1.2.getD ((p.2 - p.1.1.1.1) / 6) ((0, 0), (0, 0))).2.1) enc encUnary :=
      (fst _ _).comp ((snd _ _).comp hcy)
    have h22 : ComputableInPolyTime (fun p : BuildEntryArg ↦
        (p.1.1.2.getD ((p.2 - p.1.1.1.1) / 6) ((0, 0), (0, 0))).2.2) enc encUnary :=
      (snd _ _).comp ((snd _ _).comp hcy)
    exact computableInPolyTime_iteBool
      (bool_and' (unary_lt' hidx_y hClen)
        (bool_or' (bool_or' (bool_or'
          (bool_and' (unary_beq' hp_y (const 0)) (unary_beq' hx h11))
          (bool_and' (unary_beq' hp_y (const 1)) (unary_beq' hx h21)))
          (bool_and' (unary_beq' hp_y (const 2)) (unary_beq' hx h12)))
          (bool_and' (unary_beq' hp_y (const 3)) (unary_beq' hx h22))))
      (const (1 : ℤ)) (const (0 : ℤ))
  have hidx_x : ComputableInPolyTime (fun p : BuildEntryArg ↦ (p.1.2 - p.1.1.1.1) / 6)
      enc encUnary := unary_div' (unary_sub' hx hV) (const 6)
  have hp_x : ComputableInPolyTime (fun p : BuildEntryArg ↦ (p.1.2 - p.1.1.1.1) % 6)
      enc encUnary := unary_mod' (unary_sub' hx hV) (const 6)
  have hcx : ComputableInPolyTime
      (fun p : BuildEntryArg ↦ p.1.1.2.getD ((p.1.2 - p.1.1.1.1) / 6) ((0, 0), (0, 0))) enc
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) :=
    listGetDWithInput hC hidx_x ((0, 0), (0, 0))
  have hbr3 : ComputableInPolyTime
      (fun p : BuildEntryArg ↦
        let idx := (p.1.2 - p.1.1.1.1) / 6
        let q := (p.1.2 - p.1.1.1.1) % 6
        let c := p.1.1.2.getD idx ((0, 0), (0, 0))
        if (decide (idx < p.1.1.2.length) &&
            ((q == 0 && p.2 == c.1.1) || (q == 1 && p.2 == c.2.1) ||
             (q == 2 && p.2 == c.1.2) || (q == 3 && p.2 == c.2.2))) = true
        then (1 : ℤ) else 0) enc encIntBin := by
    have h11 : ComputableInPolyTime (fun p : BuildEntryArg ↦
        (p.1.1.2.getD ((p.1.2 - p.1.1.1.1) / 6) ((0, 0), (0, 0))).1.1) enc encUnary :=
      (fst _ _).comp ((fst _ _).comp hcx)
    have h12 : ComputableInPolyTime (fun p : BuildEntryArg ↦
        (p.1.1.2.getD ((p.1.2 - p.1.1.1.1) / 6) ((0, 0), (0, 0))).1.2) enc encUnary :=
      (snd _ _).comp ((fst _ _).comp hcx)
    have h21 : ComputableInPolyTime (fun p : BuildEntryArg ↦
        (p.1.1.2.getD ((p.1.2 - p.1.1.1.1) / 6) ((0, 0), (0, 0))).2.1) enc encUnary :=
      (fst _ _).comp ((snd _ _).comp hcx)
    have h22 : ComputableInPolyTime (fun p : BuildEntryArg ↦
        (p.1.1.2.getD ((p.1.2 - p.1.1.1.1) / 6) ((0, 0), (0, 0))).2.2) enc encUnary :=
      (snd _ _).comp ((snd _ _).comp hcx)
    exact computableInPolyTime_iteBool
      (bool_and' (unary_lt' hidx_x hClen)
        (bool_or' (bool_or' (bool_or'
          (bool_and' (unary_beq' hp_x (const 0)) (unary_beq' hy h11))
          (bool_and' (unary_beq' hp_x (const 1)) (unary_beq' hy h21)))
          (bool_and' (unary_beq' hp_x (const 2)) (unary_beq' hy h12)))
          (bool_and' (unary_beq' hp_x (const 3)) (unary_beq' hy h22))))
      (const (1 : ℤ)) (const (0 : ℤ))
  have hpue : ∀ a b : ℕ, ComputableInPolyTime
      (fun p : BuildEntryArg ↦ pairUnorderedEq ((p.1.2 - p.1.1.1.1) % 6) ((p.2 - p.1.1.1.1) % 6)
        a b)
      enc encBool := fun a b ↦ by
    unfold pairUnorderedEq
    exact bool_or'
      (bool_and' (unary_beq' hp_x (const a)) (unary_beq' hp_y (const b)))
      (bool_and' (unary_beq' hp_x (const b)) (unary_beq' hp_y (const a)))
  have hscAdj : ComputableInPolyTime
      (fun p : BuildEntryArg ↦
        signCrossingAdjBool ((p.1.2 - p.1.1.1.1) % 6) ((p.2 - p.1.1.1.1) % 6))
      enc encBool := by
    unfold signCrossingAdjBool
    exact bool_or' (bool_or' (bool_or' (bool_or' (bool_or' (bool_or'
      (hpue 0 4) (hpue 4 1)) (hpue 1 2)) (hpue 2 5)) (hpue 5 3)) (hpue 3 0)) (hpue 4 5)
  have hbr4 : ComputableInPolyTime
      (fun p : BuildEntryArg ↦
        let i := (p.1.2 - p.1.1.1.1) / 6
        let q1 := (p.1.2 - p.1.1.1.1) % 6
        let j := (p.2 - p.1.1.1.1) / 6
        let q2 := (p.2 - p.1.1.1.1) % 6
        if ((i == j && decide (i < p.1.1.2.length)) && signCrossingAdjBool q1 q2) = true then
          if pairUnorderedEq q1 q2 4 5 = true then (-1 : ℤ) else 1
        else 0) enc encIntBin :=
    computableInPolyTime_iteBool
      (bool_and' (bool_and' (unary_beq' hidx_x hidx_y) (unary_lt' hidx_x hClen)) hscAdj)
      (computableInPolyTime_iteBool (hpue 4 5) (const (-1 : ℤ)) (const (1 : ℤ)))
      (const (0 : ℤ))
  unfold buildSignedEntry
  exact computableInPolyTime_iteBool hxy_eq (const (0 : ℤ))
    (computableInPolyTime_iteBool (bool_and' hxV hyV) hbr1
      (ite_decide hxV hbr2 (ite_decide hyV hbr3 hbr4)))

theorem computableInPolyTime_buildSignedTable :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × List ((ℕ × ℕ) × (ℕ × ℕ)) ↦
        buildSignedTable p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encPair encUnary encUnary)))
        (encList (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))))
      encSignedGraph := by
  change ComputableInPolyTime
      (fun p : BuildTableInput ↦ buildSignedTable p.1.1 p.1.2 p.2)
      encBuildTableInput encIntTable
  unfold buildSignedTable
  refine mapWithInput (range.comp (by fun_prop)) ?_
  refine mapWithInput (range.comp (by fun_prop)) ?_
  exact computableInPolyTime_buildSignedEntry

end Papers.arxiv_2108_12879
