module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, "The
   Harmless Set Problem", arXiv:2111.06267, https://arxiv.org/abs/2111.06267. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06267.PlanarReductions

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Section 7 (Separators): Connected Components & Vertex-Capacitated Min-Cut on `Fin n`

This module provides the polynomial-time graph connectivity and minimum vertex separator
subroutines used in Section 7 to build bounded-width tree decompositions:

* `splitComps`: decomposes an induced subgraph `G[mask]` into its connected component masks
  using `bfsDistFrom`.
* `minVertexSep`: finds a vertex separator `Y ⊆ W \ S` of size `≤ b` between disjoint sets
  `s1, s2 ⊆ W` in `G[W]` (or certifies none exists) via at most `b + 1` augmenting paths on
  the vertex-split network of `2 * n` vertices.
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-! ### Part 1: Connected Component Decomposition on `Fin n` -/

section ConnectedComponents

/-- Boolean reachability mask from `s` in `G[mask]`. -/
@[expose] def compReachMask (n : ℕ) (adj : List (List Bool)) (mask : List Bool) (s : ℕ) :
    List Bool :=
  let ds := bfsDistFrom n adj mask s
  (List.range n).map fun t ↦ mask.getD t false && decide (ds.getD t (n + 1) ≤ n)

/-- Decompose `G[mask]` into a list of pairwise-disjoint connected-component masks of length `n`. -/
@[expose] def splitComps (n : ℕ) (adj : List (List Bool)) (mask : List Bool) : List (List Bool) :=
  let res := (List.range n).foldl (fun (acc : List Bool × List (List Bool)) v ↦
    if mask.getD v false && !acc.1.getD v false then
      let c := compReachMask n adj mask v
      let seen' := (List.range n).map fun i ↦ acc.1.getD i false || c.getD i false
      (seen', c :: acc.2)
    else acc) (List.replicate n false, [])
  res.2.reverse

lemma compReachMask_length (n : ℕ) (adj : List (List Bool)) (mask : List Bool) (s : ℕ) :
    (compReachMask n adj mask s).length = n := by
  simp [compReachMask]

theorem compReachMask_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : List (List Bool)) (hadj : ∀ i j : Fin n, adjAt adj i.val j.val = decide (G.Adj i j))
    (mask : List Bool) (s : {i : Fin n // mask.getD i.val false = true})
    (t : Fin n) :
    (compReachMask n adj mask s.1.val).getD t.val false = true ↔
      ∃ ht : mask.getD t.val false = true,
        (G.induce {i : Fin n | mask.getD i.val false = true}).Reachable s ⟨t, ht⟩ := by
  simp only [compReachMask, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range t.isLt, Option.map_some, Option.getD_some, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨ht, hle⟩
    exact ⟨ht, (bfsDistFrom_spec G adj hadj mask s ⟨t, ht⟩).1.mp hle⟩
  · rintro ⟨ht, hreach⟩
    exact ⟨ht, (bfsDistFrom_spec G adj hadj mask s ⟨t, ht⟩).1.mpr hreach⟩

theorem splitComps_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : List (List Bool)) (hadj : ∀ i j : Fin n, adjAt adj i.val j.val = decide (G.Adj i j))
    (mask : List Bool) :
    (∀ c ∈ splitComps n adj mask,
      c.length = n ∧
      (∃ v : Fin n, c.getD v.val false = true) ∧
      (∀ v : Fin n, c.getD v.val false = true → mask.getD v.val false = true) ∧
      (∀ u v : Fin n, c.getD u.val false = true → mask.getD v.val false = true → G.Adj u v →
        c.getD v.val false = true)) ∧
    (∀ v : Fin n, mask.getD v.val false = true →
      ∃ c ∈ splitComps n adj mask, c.getD v.val false = true) ∧
    (splitComps n adj mask).length ≤ n := by
  classical
  let f : List Bool × List (List Bool) → ℕ → List Bool × List (List Bool) := fun acc v ↦
    if mask.getD v false && !acc.1.getD v false then
      let c := compReachMask n adj mask v
      let seen' := (List.range n).map fun i ↦ acc.1.getD i false || c.getD i false
      (seen', c :: acc.2)
    else acc
  let Inv : List ℕ → List Bool × List (List Bool) → Prop := fun consumed acc ↦
    acc.1.length = n ∧
    acc.2.length ≤ consumed.length ∧
    (∀ i : Fin n, i.val ∈ consumed → mask.getD i.val false = true →
      acc.1.getD i.val false = true) ∧
    (∀ i : Fin n, acc.1.getD i.val false = true →
      ∃ c ∈ acc.2, c.getD i.val false = true) ∧
    (∀ c ∈ acc.2,
      c.length = n ∧
      (∃ v : Fin n, c.getD v.val false = true) ∧
      (∀ v : Fin n, c.getD v.val false = true → mask.getD v.val false = true) ∧
      (∀ u v : Fin n, c.getD u.val false = true → mask.getD v.val false = true → G.Adj u v →
        c.getD v.val false = true))
  have hbase : Inv [] (List.replicate n false, []) := by
    refine ⟨List.length_replicate, le_rfl, fun _ h _ ↦ by simp at h, fun i hi ↦ ?_,
      fun _ h ↦ by simp at h⟩
    simp [List.getD_eq_getElem?_getD, i.isLt] at hi
  have hpres : ∀ (consumed : List ℕ) (acc : List Bool × List (List Bool)) (v : ℕ),
      consumed ++ [v] <+: List.range n → Inv consumed acc → Inv (consumed ++ [v]) (f acc v) := by
    intro consumed acc v hpref hinv
    have hv_lt : v < n := by
      have hm : v ∈ List.range n := hpref.subset (by simp)
      exact List.mem_range.mp hm
    let v' : Fin n := ⟨v, hv_lt⟩
    dsimp only [f]
    by_cases hcond : (mask.getD v false && !acc.1.getD v false) = true
    · simp only [hcond, ↓reduceIte]
      have hv_mask : mask.getD v false = true := (Bool.and_eq_true _ _).mp hcond |>.1
      let vs' : {i : Fin n // mask.getD i.val false = true} := ⟨v', hv_mask⟩
      let c := compReachMask n adj mask v
      have hc_self : c.getD v false = true := (compReachMask_iff G adj hadj mask vs' v').mpr
        ⟨hv_mask, Reachable.refl vs'⟩
      have hc_sub : ∀ w : Fin n, c.getD w.val false = true → mask.getD w.val false = true :=
        fun w hw ↦ ((compReachMask_iff G adj hadj mask vs' w).mp hw).1
      have hc_closed : ∀ x y : Fin n, c.getD x.val false = true →
          mask.getD y.val false = true → G.Adj x y → c.getD y.val false = true := by
        intro x y hx hy hxy
        obtain ⟨hx_m, hrx⟩ := (compReachMask_iff G adj hadj mask vs' x).mp hx
        have hxy' : (G.induce {i : Fin n | mask.getD i.val false = true}).Adj ⟨x, hx_m⟩ ⟨y, hy⟩ :=
          hxy
        exact (compReachMask_iff G adj hadj mask vs' y).mpr ⟨hy, hrx.trans hxy'.reachable⟩
      have hseen_get : ∀ i : Fin n,
          ((List.range n).map fun j ↦ acc.1.getD j false || c.getD j false).getD i.val false =
            (acc.1.getD i.val false || c.getD i.val false) := by
        intro i
        simp [List.getD_eq_getElem?_getD, i.isLt]
      refine ⟨by simp, by simp [hinv.2.1], ?_, ?_, ?_⟩
      · intro i hi hm
        rw [hseen_get i, Bool.or_eq_true]
        rw [List.mem_append, List.mem_singleton] at hi
        rcases hi with hic | hiveq
        · exact Or.inl (hinv.2.2.1 i hic hm)
        · right; have : i = v' := Fin.ext hiveq; subst this; exact hc_self
      · intro i hi
        rw [hseen_get i, Bool.or_eq_true] at hi
        rcases hi with hi_old | hi_c
        · obtain ⟨c', hc', hci⟩ := hinv.2.2.2.1 i hi_old
          exact ⟨c', List.mem_cons_of_mem _ hc', hci⟩
        · exact ⟨c, List.mem_cons_self, hi_c⟩
      · intro c' hc'
        rw [List.mem_cons] at hc'
        rcases hc' with rfl | hc'_old
        · exact ⟨compReachMask_length _ _ _ _, ⟨v', hc_self⟩, hc_sub, hc_closed⟩
        · exact hinv.2.2.2.2 c' hc'_old
    · have hf : (mask.getD v false && !acc.1.getD v false) = false :=
        Bool.eq_false_of_not_eq_true hcond
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hinv.1, hinv.2.1.trans (by simp), ?_, hinv.2.2.2.1, hinv.2.2.2.2⟩
      intro i hi hm
      rw [List.mem_append, List.mem_singleton] at hi
      rcases hi with hic | hiveq
      · exact hinv.2.2.1 i hic hm
      · have hiv : i.val = v := hiveq
        rw [hiv]
        by_contra hnot
        have hfalse : acc.1.getD v false = false := Bool.eq_false_of_not_eq_true hnot
        rw [hiv] at hm
        rw [hm, hfalse] at hf
        simp at hf
  have hfold : ∀ l (acc : List Bool × List (List Bool)) (pre : List ℕ),
      pre ++ l <+: List.range n → Inv pre acc → Inv (pre ++ l) (l.foldl f acc) := by
    intro l
    induction l with
    | nil => intro acc pre _ hi; simpa using hi
    | cons a t ih =>
      intro acc pre hpref hi
      have hp1 : (pre ++ [a]) ++ t <+: List.range n := by simpa [List.append_assoc] using hpref
      have hp2 : pre ++ [a] <+: List.range n := (List.prefix_append _ _).trans hp1
      simpa [List.foldl_cons,
        List.append_assoc] using ih (f acc a) (pre ++ [a]) hp1 (hpres pre acc a hp2 hi)
  have hfin := hfold (List.range n) (List.replicate n false, []) [] (by simp) hbase
  simp only [List.nil_append] at hfin
  refine ⟨fun c hc ↦ hfin.2.2.2.2 c (List.mem_reverse.mp hc), fun v hv ↦ ?_, ?_⟩
  · have hmem := hfin.2.2.1 v (List.mem_range.mpr v.isLt) hv
    obtain ⟨c, hc, hcv⟩ := hfin.2.2.2.1 v hmem
    exact ⟨c, List.mem_reverse.mpr hc, hcv⟩
  · dsimp only [splitComps]
    simpa [f] using hfin.2.1

end ConnectedComponents

/-! ### Part 2: Parity Helpers and Vertex-Capacitated Min-Cut (`minVertexSep`) -/

section MinVertexSep

private lemma getD_map_range {α : Type*} (f : ℕ → α) (m k : ℕ) (d : α) (hk : k < m) :
    ((List.range m).map f).getD k d = f k := by
  simp [List.getD_eq_getElem?_getD, hk]

/-- Remainder modulo 2 using a unary fold. -/
@[expose] def natMod2 (x : ℕ) : ℕ :=
  (List.range x).foldl (fun a _ ↦ 1 - a) 0

/-- Floor division by 2 using a unary fold. -/
@[expose] def natDiv2 (x : ℕ) : ℕ :=
  ((List.range x).foldl (fun p _ ↦ (1 - p.1, p.2 + p.1)) (0, 0)).2

lemma natMod2_and_natDiv2 (x : ℕ) : natMod2 x = x % 2 ∧ natDiv2 x = x / 2 := by
  have h : ∀ k : ℕ,
      (List.range k).foldl (fun p _ ↦ (1 - p.1, p.2 + p.1)) (0, 0) = (k % 2, k / 2) ∧
      (List.range k).foldl (fun a _ ↦ 1 - a) 0 = k % 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih.1, ih.2]
      rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
      · have hmod0 : (2 * q) % 2 = 0 := by omega
        have hmod1 : (2 * q + 1) % 2 = 1 := by omega
        have hdiv0 : (2 * q) / 2 = q := Nat.mul_div_right q (by decide)
        have hdiv1 : (2 * q + 1) / 2 = q := by rw [Nat.mul_add_div (by decide : 0 < 2)]; simp
        simp [hmod0, hmod1, hdiv0, hdiv1]
      · have hmod1 : (2 * q + 1) % 2 = 1 := by omega
        have hmod2 : (2 * q + 1 + 1) % 2 = 0 := by omega
        have hdiv1 : (2 * q + 1) / 2 = q := by rw [Nat.mul_add_div (by decide : 0 < 2)]; simp
        have hdiv2 : (2 * q + 1 + 1) / 2 = q + 1 := by
          rw [show 2 * q + 1 + 1 = 2 * (q + 1) by omega, Nat.mul_div_right _ (by decide)]
        simp [hmod1, hmod2, hdiv1, hdiv2]
  exact ⟨(h x).2, congrArg Prod.snd (h x).1⟩

/-- Entry `(r, c)` of an `ℕ` matrix (`0` if out of bounds). -/
@[expose] def matAt (m : List (List ℕ)) (r c : ℕ) : ℕ :=
  (m.getD r []).getD c 0

/-- Update entry `(r, c)` of an `m × m` `ℕ` matrix. -/
@[expose] def setNatMat (m : ℕ) (mat : List (List ℕ)) (r c val : ℕ) : List (List ℕ) :=
  (List.range m).map fun x ↦ (List.range m).map fun y ↦
    if (x == r) && (y == c) then val else matAt mat x y

lemma matAt_setNatMat {m : ℕ} (mat : List (List ℕ)) {r c x y : ℕ}
    (hx : x < m) (hy : y < m) (val : ℕ) :
    matAt (setNatMat m mat r c val) x y =
      if (x == r) && (y == c) then val else matAt mat x y := by
  simp [matAt, setNatMat, List.getD_eq_getElem?_getD, hx, hy]

/-- Forward arc predicate in the vertex-split network (`2*i` = `in(i)`, `2*i+1` = `out(i)`). -/
@[expose] def IsForwardArc (n : ℕ) (adj : List (List Bool)) (wMask s1 s2 : List Bool)
    (x y : ℕ) : Prop :=
  (∃ i < n, x = 2 * i ∧ y = 2 * i + 1 ∧ wMask.getD i false = true ∧
    s1.getD i false = false ∧ s2.getD i false = false) ∨
  (∃ u v : ℕ, u < n ∧ v < n ∧ u ≠ v ∧ x = 2 * u + 1 ∧ y = 2 * v ∧
    wMask.getD u false = true ∧ wMask.getD v false = true ∧
    s2.getD u false = false ∧ s1.getD v false = false ∧ adjAt adj u v = true)

/-- Direct-edge check between `s1` and `s2` within `wMask`. -/
@[expose] def hasEdgeBetween (n : ℕ) (adj : List (List Bool)) (wMask s1 s2 : List Bool) : Bool :=
  (List.range n).any fun u ↦ wMask.getD u false && s1.getD u false &&
    (List.range n).any fun v ↦ wMask.getD v false && s2.getD v false && adjAt adj u v

/-- Residual adjacency on `2 * n` split vertices (`2*i` = `in(i)`, `2*i+1` = `out(i)`). -/
@[expose] def resAdjBool (adj : List (List Bool)) (wMask sMask s1 s2 : List Bool)
    (flow : List (List ℕ)) (x y : ℕ) : Bool :=
  let mx := natMod2 x; let dx := natDiv2 x
  let my := natMod2 y; let dy := natDiv2 y
  decide (0 < matAt flow y x) ||
    (decide (mx = 0) && decide (my = 1) && decide (dx = dy) &&
      wMask.getD dx false && !s1.getD dx false && !s2.getD dx false &&
      (sMask.getD dx false || decide (matAt flow x y = 0))) ||
    (decide (mx = 1) && decide (my = 0) && !decide (dx = dy) &&
      wMask.getD dx false && wMask.getD dy false &&
      !s2.getD dx false && !s1.getD dy false && adjAt adj dx dy)

/-- Residual BFS relaxation step producing `(dist, par)` on `2 * n` vertices (`dist = 2*n` means
unvisited; `par = 2*n+1` means start node `out(u)` for `u ∈ s1`). -/
@[expose] def resBFSStep (n : ℕ) (adj : List (List Bool)) (wMask sMask s1 s2 : List Bool)
    (flow : List (List ℕ)) (st : List ℕ × List ℕ) (round : ℕ) : List ℕ × List ℕ :=
  let dist := st.1
  let par := st.2
  let findParent (y : ℕ) : ℕ :=
    (List.range (2 * n)).foldl (fun best x ↦
      if best < 2 * n then best
      else if (dist.getD x (2 * n) < 2 * n) && resAdjBool adj wMask sMask s1 s2 flow x y
        then x else best) (2 * n)
  let dist' := (List.range (2 * n)).map fun y ↦
    if dist.getD y (2 * n) < 2 * n then dist.getD y (2 * n)
    else if findParent y < 2 * n then round + 1 else 2 * n
  let par' := (List.range (2 * n)).map fun y ↦
    if dist.getD y (2 * n) < 2 * n then par.getD y (2 * n)
    else findParent y
  (dist', par')

/-- Full `2 * n`-round residual BFS returning `(dist, par)` of length `2 * n`. -/
@[expose] def resBFS (n : ℕ) (adj : List (List Bool)) (wMask sMask s1 s2 : List Bool)
    (flow : List (List ℕ)) : List ℕ × List ℕ :=
  let dist0 := (List.range (2 * n)).map fun y ↦
    if (natMod2 y == 1) && s1.getD (natDiv2 y) false then 0 else 2 * n
  let par0 := (List.range (2 * n)).map fun y ↦
    if (natMod2 y == 1) && s1.getD (natDiv2 y) false then 2 * n + 1 else 2 * n
  (List.range (2 * n)).foldl (resBFSStep n adj wMask sMask s1 s2 flow) (dist0, par0)

/-- Trace back from reached sink `t ∈ s2` (`cur = 2 * t`) up to `2 * n` steps and augment `flow`. -/
@[expose] def augmentAlongParent (n : ℕ) (par : List ℕ) (startY : ℕ)
    (flow : List (List ℕ)) : List (List ℕ) :=
  let res := (List.range (2 * n)).foldl (fun (acc : ℕ × List (List ℕ)) _ ↦
    let y := acc.1
    let fl := acc.2
    if y < 2 * n then
      let x := par.getD y (2 * n)
      if x < 2 * n then
        let fl' := if 0 < matAt fl y x then setNatMat (2 * n) fl y x (matAt fl y x - 1)
          else setNatMat (2 * n) fl x y (matAt fl x y + 1)
        (x, fl')
      else (2 * n, fl)
    else acc) (startY, flow)
  res.2

/-- One round of vertex-capacitated augmenting path search. -/
@[expose] def sepAugStep (n : ℕ) (adj : List (List Bool)) (wMask sMask s1 s2 : List Bool)
    (st : (Bool × List Bool) × List (List ℕ)) (_round : ℕ) :
    (Bool × List Bool) × List (List ℕ) :=
  if st.1.1 then st
  else
    let bfs := resBFS n adj wMask sMask s1 s2 st.2
    let dist := bfs.1
    let par := bfs.2
    let sinkOpt := (List.range n).foldl (fun acc t ↦
      if acc < n then acc
      else if s2.getD t false && (dist.getD (2 * t) (2 * n) < 2 * n) then t else acc) n
    if sinkOpt < n then
      let flow' := augmentAlongParent n par (2 * sinkOpt) st.2
      ((false, st.1.2), flow')
    else
      let sepMask := (List.range n).map fun i ↦
        wMask.getD i false && !sMask.getD i false &&
          decide (dist.getD (2 * i) (2 * n) < 2 * n) &&
          decide (dist.getD (2 * i + 1) (2 * n) = 2 * n)
      ((true, sepMask), st.2)

/-- Find a vertex separator `Y ⊆ wMask \ sMask` between `s1` and `s2` of size `≤ b`, returning
`(true, sepMask)` if found and `(false, _)` if no such separator exists. -/
@[expose] def minVertexSep (n : ℕ) (adj : List (List Bool)) (wMask sMask s1 s2 : List Bool)
    (b : ℕ) : Bool × List Bool :=
  if hasEdgeBetween n adj wMask s1 s2 then (false, List.replicate n false)
  else
    let flow0 := List.replicate (2 * n) (List.replicate (2 * n) 0)
    let res := (List.range (b + 1)).foldl (sepAugStep n adj wMask sMask s1 s2)
      ((false, List.replicate n false), flow0)
    res.1

end MinVertexSep

/-! ### Part 3: Soundness and Completeness of `minVertexSep` -/

section MinVertexSepCorrectness

/-- Flow conservation and unit vertex-capacity validity predicate for `flow` of value `val`
between `s1` and `s2` in the split network. -/
@[expose] def ValidFlow (n : ℕ) (adj : List (List Bool)) (wMask sMask s1 s2 : List Bool)
    (flow : List (List ℕ)) (val : ℕ) : Prop :=
  flow.length = 2 * n ∧ (∀ r ∈ flow, r.length = 2 * n) ∧
  (∀ x y : ℕ, 0 < matAt flow x y → x < 2 * n ∧ y < 2 * n ∧ IsForwardArc n adj wMask s1 s2 x y) ∧
  (∀ i < n, sMask.getD i false = false → matAt flow (2 * i) (2 * i + 1) ≤ 1) ∧
  (∀ x y : ℕ, matAt flow x y ≤ val) ∧
  (∀ x < 2 * n,
    let inF : ℤ := ∑ y ∈ Finset.range (2 * n), (matAt flow y x : ℤ)
    let outF : ℤ := ∑ y ∈ Finset.range (2 * n), (matAt flow x y : ℤ)
    if natMod2 x = 1 ∧ s1.getD (natDiv2 x) false = true then inF = 0
    else if natMod2 x = 0 ∧ s2.getD (natDiv2 x) false = true then outF = 0
    else outF = inF) ∧
  (∑ i ∈ Finset.range n, if s1.getD i false then
    (∑ y ∈ Finset.range (2 * n), (matAt flow (2 * i + 1) y : ℤ)) -
    (∑ y ∈ Finset.range (2 * n), (matAt flow y (2 * i + 1) : ℤ)) else 0) = val

lemma cut_flow_balance (n : ℕ) (adj : List (List Bool)) (wMask sMask s1 s2 : List Bool)
    (flow : List (List ℕ)) (val : ℕ) (hflow : ValidFlow n adj wMask sMask s1 s2 flow val)
    (C : Finset ℕ) (hC_sub : C ⊆ Finset.range (2 * n))
    (hC_s1 : ∀ i < n, s1.getD i false = true → 2 * i + 1 ∈ C)
    (hC_s2 : ∀ i < n, s2.getD i false = true → 2 * i ∉ C) :
    (val : ℤ) =
      (∑ x ∈ C, ∑ y ∈ Finset.range (2 * n) \ C, (matAt flow x y : ℤ)) -
      (∑ y ∈ Finset.range (2 * n) \ C, ∑ x ∈ C, (matAt flow y x : ℤ)) := by
  have hcons := hflow.2.2.2.2.2.1
  have hval := hflow.2.2.2.2.2.2
  have hsum_net : ∑ x ∈ C,
      ((∑ y ∈ Finset.range (2 * n), (matAt flow x y : ℤ)) -
       (∑ y ∈ Finset.range (2 * n), (matAt flow y x : ℤ))) = val := by
    rw [← hval]
    have hsplit_C : ∑ x ∈ C,
        ((∑ y ∈ Finset.range (2 * n), (matAt flow x y : ℤ)) -
         (∑ y ∈ Finset.range (2 * n), (matAt flow y x : ℤ))) =
        ∑ i ∈ Finset.range n, if s1.getD i false then
          (∑ y ∈ Finset.range (2 * n), (matAt flow (2 * i + 1) y : ℤ)) -
          (∑ y ∈ Finset.range (2 * n), (matAt flow y (2 * i + 1) : ℤ)) else 0 := by
      have hmap : ∑ i ∈ Finset.range n, (if s1.getD i false then
            (∑ y ∈ Finset.range (2 * n), (matAt flow (2 * i + 1) y : ℤ)) -
            (∑ y ∈ Finset.range (2 * n), (matAt flow y (2 * i + 1) : ℤ))
          else 0) =
          ∑ x ∈ (Finset.range n).filter (fun i ↦ s1.getD i false) |>.image (fun i ↦ 2 * i + 1),
            ((∑ y ∈ Finset.range (2 * n), (matAt flow x y : ℤ)) -
             (∑ y ∈ Finset.range (2 * n), (matAt flow y x : ℤ))) := by
        rw [Finset.sum_image (fun a _ b _ h ↦ by omega), Finset.sum_filter]
      rw [hmap]
      refine (Finset.sum_subset (fun x hx ↦ ?_) (fun x hx hnot ↦ ?_)).symm
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_filter, Finset.mem_range] at hi
        exact hC_s1 i hi.1 hi.2
      · have hx2n : x ∈ Finset.range (2 * n) := hC_sub hx
        rw [Finset.mem_range] at hx2n
        have hcx := hcons x hx2n
        dsimp only at hcx
        have hns1 : ¬ (natMod2 x = 1 ∧ s1.getD (natDiv2 x) false = true) := by
          rintro ⟨hm, hs⟩
          apply hnot
          rw [Finset.mem_image]
          refine ⟨natDiv2 x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hs⟩, ?_⟩
          · have := natMod2_and_natDiv2 x; omega
          · have := natMod2_and_natDiv2 x; omega
        have hns2 : ¬ (natMod2 x = 0 ∧ s2.getD (natDiv2 x) false = true) := by
          rintro ⟨hm, hs⟩
          have hd : natDiv2 x < n := by have := natMod2_and_natDiv2 x; omega
          have hx_eq : x = 2 * natDiv2 x := by have := natMod2_and_natDiv2 x; omega
          exact hC_s2 (natDiv2 x) hd hs (hx_eq ▸ hx)
        simp only [hns1, ↓reduceIte, hns2] at hcx
        omega
    exact hsplit_C
  rw [← hsum_net]
  have hsplit_out : ∀ x ∈ C,
      (∑ y ∈ Finset.range (2 * n), (matAt flow x y : ℤ)) =
      (∑ y ∈ C, (matAt flow x y : ℤ)) +
      (∑ y ∈ Finset.range (2 * n) \ C, (matAt flow x y : ℤ)) := fun x _ ↦ by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hC_sub]
  have hsplit_in : ∀ x ∈ C,
      (∑ y ∈ Finset.range (2 * n), (matAt flow y x : ℤ)) =
      (∑ y ∈ C, (matAt flow y x : ℤ)) +
      (∑ y ∈ Finset.range (2 * n) \ C, (matAt flow y x : ℤ)) := fun x _ ↦ by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hC_sub]
  simp_rw [Finset.sum_sub_distrib]
  have hswap : (∑ x ∈ C, ∑ y ∈ Finset.range (2 * n), (matAt flow x y : ℤ)) =
      (∑ x ∈ C, ∑ y ∈ C, (matAt flow x y : ℤ)) +
      (∑ x ∈ C, ∑ y ∈ Finset.range (2 * n) \ C, (matAt flow x y : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hsplit_out
  have hswap2 : (∑ x ∈ C, ∑ y ∈ Finset.range (2 * n), (matAt flow y x : ℤ)) =
      (∑ x ∈ C, ∑ y ∈ C, (matAt flow y x : ℤ)) +
      (∑ x ∈ C, ∑ y ∈ Finset.range (2 * n) \ C, (matAt flow y x : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hsplit_in
  have hcancel : (∑ x ∈ C, ∑ y ∈ C, (matAt flow y x : ℤ)) =
      ∑ x ∈ C, ∑ y ∈ C, (matAt flow x y : ℤ) :=
    Finset.sum_comm
  rw [hswap, hswap2, hcancel, Finset.sum_comm (s := C) (t := Finset.range (2 * n) \ C)
    (f := fun x y ↦ (matAt flow y x : ℤ))]
  omega

lemma foldl_findParent_spec (m : ℕ) (P : ℕ → Bool) :
    let res := (List.range m).foldl (fun best x ↦
      if best < m then best else if P x then x else best) m
    res ≤ m ∧
    (res < m → P res = true) ∧
    (res = m → ∀ x < m, P x = false) := by
  have h : ∀ l : List ℕ, (∀ x ∈ l, x < m) →
      let res := l.foldl (fun best x ↦ if best < m then best else if P x then x else best) m
      res ≤ m ∧ (res < m → P res = true) ∧ (res = m → ∀ x ∈ l, P x = false) := by
    intro l hl
    suffices hs : ∀ init : ℕ, init ≤ m → (init < m → P init = true) →
        let res := l.foldl (fun best x ↦ if best < m then best else if P x then x else best) init
        res ≤ m ∧ (res < m → P res = true) ∧ (res = m → init = m ∧ ∀ x ∈ l, P x = false) from by
      have hh := hs m le_rfl (fun hlt ↦ by omega)
      exact ⟨hh.1, hh.2.1, fun heq ↦ (hh.2.2 heq).2⟩
    induction l with
    | nil => intro init hi hpi; exact ⟨hi, hpi, fun heq ↦ ⟨heq, fun _ h ↦ by simp at h⟩⟩
    | cons a t ih =>
      intro init hi hpi
      have ha_lt : a < m := hl a List.mem_cons_self
      have ht_lt : ∀ x ∈ t, x < m := fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
      by_cases hlt : init < m
      · have ih' := ih ht_lt init hi hpi
        simp only [List.foldl_cons, hlt, ↓reduceIte]
        exact ⟨ih'.1, ih'.2.1, fun heq ↦ ⟨(ih'.2.2 heq).1, fun x hx ↦ by
          have : init = m := (ih'.2.2 heq).1; omega⟩⟩
      · have heq_init : init = m := by omega
        subst init
        simp only [List.foldl_cons, lt_self_iff_false, ↓reduceIte]
        by_cases hPa : P a = true
        · simp only [hPa, ↓reduceIte]
          have ih' := ih ht_lt a (le_of_lt ha_lt) (fun _ ↦ hPa)
          exact ⟨ih'.1, ih'.2.1, fun heq ↦ by have := (ih'.2.2 heq).1; omega⟩
        · have hPaf : P a = false := Bool.eq_false_of_not_eq_true hPa
          simp only [hPaf, Bool.false_eq_true, ↓reduceIte]
          have ih' := ih ht_lt m le_rfl (fun h ↦ by omega)
          refine ⟨ih'.1, ih'.2.1, fun heq ↦ ⟨trivial, ?_⟩⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hPaf
          · exact (ih'.2.2 heq).2 x hx
  have hh := h (List.range m) (fun x hx ↦ List.mem_range.mp hx)
  exact ⟨hh.1, hh.2.1, fun heq x hx ↦ hh.2.2 heq x (List.mem_range.mpr hx)⟩

lemma resBFS_spec (n : ℕ) (adj : List (List Bool)) (wMask sMask s1 s2 : List Bool)
    (flow : List (List ℕ)) :
    let bfs := resBFS n adj wMask sMask s1 s2 flow
    bfs.1.length = 2 * n ∧ bfs.2.length = 2 * n ∧
    (∀ y < 2 * n, bfs.1.getD y (2 * n) ≤ 2 * n) ∧
    (∀ y < 2 * n, bfs.1.getD y (2 * n) < 2 * n →
      (bfs.1.getD y (2 * n) = 0 ∧ natMod2 y = 1 ∧ s1.getD (natDiv2 y) false = true ∧
        bfs.2.getD y (2 * n) = 2 * n + 1) ∨
      (0 < bfs.1.getD y (2 * n) ∧ bfs.2.getD y (2 * n) < 2 * n ∧
        bfs.1.getD (bfs.2.getD y (2 * n)) (2 * n) < bfs.1.getD y (2 * n) ∧
        resAdjBool adj wMask sMask s1 s2 flow (bfs.2.getD y (2 * n)) y = true)) ∧
    (∀ x y : ℕ, x < 2 * n → y < 2 * n → bfs.1.getD x (2 * n) < 2 * n →
      resAdjBool adj wMask sMask s1 s2 flow x y = true → bfs.1.getD y (2 * n) < 2 * n) := by
  classical
  let step := resBFSStep n adj wMask sMask s1 s2 flow
  let dist0 := (List.range (2 * n)).map fun y ↦
    if (natMod2 y == 1) && s1.getD (natDiv2 y) false then 0 else 2 * n
  let par0 := (List.range (2 * n)).map fun y ↦
    if (natMod2 y == 1) && s1.getD (natDiv2 y) false then 2 * n + 1 else 2 * n
  let Inv : ℕ → List ℕ × List ℕ → Prop := fun m st ↦
    st.1.length = 2 * n ∧ st.2.length = 2 * n ∧
    (∀ y < 2 * n, st.1.getD y (2 * n) ≤ 2 * n) ∧
    (∀ y < 2 * n, st.1.getD y (2 * n) < 2 * n → st.1.getD y (2 * n) ≤ m) ∧
    (∀ y < 2 * n, st.1.getD y (2 * n) < 2 * n →
      (st.1.getD y (2 * n) = 0 ∧ natMod2 y = 1 ∧ s1.getD (natDiv2 y) false = true ∧
        st.2.getD y (2 * n) = 2 * n + 1) ∨
      (0 < st.1.getD y (2 * n) ∧ st.2.getD y (2 * n) < 2 * n ∧
        st.1.getD (st.2.getD y (2 * n)) (2 * n) < st.1.getD y (2 * n) ∧
        resAdjBool adj wMask sMask s1 s2 flow (st.2.getD y (2 * n)) y = true))
  have hbase : Inv 0 (dist0, par0) := by
    refine ⟨by simp [dist0], by simp [par0], fun y hy ↦ ?_, fun y hy hlt ↦ ?_, fun y hy hlt ↦ ?_⟩
    · dsimp only [dist0]; rw [getD_map_range _ _ _ _ hy]; split_ifs <;> omega
    · dsimp only [dist0] at hlt ⊢; rw [getD_map_range _ _ _ _ hy] at hlt ⊢
      split_ifs at hlt ⊢ <;> omega
    · left
      dsimp only [dist0, par0] at hlt ⊢
      rw [getD_map_range _ _ _ _ hy] at hlt ⊢
      rw [getD_map_range _ _ _ _ hy]
      split_ifs at hlt with h
      · simp only [h, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨trivial, h.1, h.2, trivial⟩
      · omega
  have hpres : ∀ (m : ℕ) (st : List ℕ × List ℕ), m < 2 * n → Inv m st →
    Inv (m + 1) (step st m) := by
    intro m st hm hinv
    refine ⟨by simp [step, resBFSStep], by simp [step, resBFSStep], fun y hy ↦ ?_,
        fun y hy hlt ↦ ?_, fun y hy hlt ↦ ?_⟩
    · dsimp only [step, resBFSStep]; rw [getD_map_range _ _ _ _ hy]; split_ifs <;> omega
    · dsimp only [step, resBFSStep] at hlt ⊢
      rw [getD_map_range _ _ _ _ hy] at hlt ⊢
      split_ifs at hlt ⊢ with h1 h2
      · exact (hinv.2.2.2.1 y hy h1).trans (Nat.le_succ m)
      · omega
      · omega
    · dsimp only [step, resBFSStep] at hlt ⊢
      rw [getD_map_range _ _ _ _ hy] at hlt ⊢
      rw [getD_map_range _ _ _ _ hy]
      split_ifs at hlt with h1 h2
      · simp only [h1, ↓reduceIte]
        rcases hinv.2.2.2.2 y hy h1 with h0 | ⟨hp1, hp2, hp3, hp4⟩
        · exact Or.inl h0
        · right
          refine ⟨hp1, hp2, ?_, hp4⟩
          have hp2_lt : st.1.getD (st.2.getD y (2 * n)) (2 * n) < 2 * n := hp3.trans h1
          rw [getD_map_range _ _ _ _ hp2]
          simp only [hp2_lt, ↓reduceIte]
          exact hp3
      · simp only [h1, h2, ↓reduceIte]
        right
        have hfp_y := foldl_findParent_spec (2 * n)
          (fun x ↦ decide (st.1.getD x (2 * n) < 2 * n) &&
            resAdjBool adj wMask sMask s1 s2 flow x y)
        have hcond : (decide (st.1.getD _ (2 * n) < 2 * n) && _) = true := hfp_y.2.1 h2
        rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hx_le := hinv.2.2.2.1 _ h2 hcond.1
        refine ⟨by omega, trivial, ?_, hcond.2⟩
        rw [getD_map_range _ _ _ _ h2]
        simp only [hcond.1, ↓reduceIte]
        omega
      · omega
  have hfold_iter : ∀ (l : List ℕ) (st : List ℕ × List ℕ) (k : ℕ),
      l = (List.range (k + l.length)).drop k → k + l.length ≤ 2 * n →
      Inv k st → Inv (k + l.length) (l.foldl step st) := by
    intro l
    induction l with
    | nil => intro st k _ _ hi; simpa using hi
    | cons a t ih =>
      intro st k hl hk hi
      have ha : a = k := by
        have hhead := congrArg List.head? hl
        have hlt : k < k + (a :: t).length := by simp
        rw [List.head?_drop, List.getElem?_range hlt] at hhead
        exact Option.some.inj hhead
      subst a
      have hdrop : t = (List.range ((k + 1) + t.length)).drop (k + 1) := by
        have htail := congrArg List.tail hl
        have h1 : k + (k :: t).length = (k + 1) + t.length := by simp; omega
        rw [h1] at htail
        simpa [List.tail_drop] using htail
      have ih' := ih (step st k) (k + 1) hdrop (by simp at hk; omega)
        (hpres k st (by simp at hk; omega) hi)
      simpa [List.foldl_cons, Nat.add_assoc, Nat.add_comm 1 _] using ih'
  have hfin := hfold_iter (List.range (2 * n)) (dist0, par0) 0 (by simp) (by simp) hbase
  simp only [List.length_range, zero_add] at hfin
  have hres_eq : resBFS n adj wMask sMask s1 s2 flow =
    (List.range (2 * n)).foldl step (dist0, par0) :=
    rfl
  rw [hres_eq]
  refine ⟨hfin.1, hfin.2.1, hfin.2.2.1, hfin.2.2.2.2, fun x y hx hy hdx hadj ↦ ?_⟩
  by_contra hnot
  have hdy : ((List.range (2 * n)).foldl step (dist0, par0)).1.getD y (2 * n) = 2 * n := by
    have := hfin.2.2.1 y hy; omega
  have hdec : ∀ m ≤ 2 * n,
      let st := (List.range m).foldl step (dist0, par0)
      (Finset.filter (fun z ↦ st.1.getD z (2 * n) < 2 * n) (Finset.range (2 * n))).card ≥
        min (m + 1) (2 * n) ∨
      ∀ a b : ℕ, a < 2 * n → b < 2 * n → st.1.getD a (2 * n) < 2 * n →
        resAdjBool adj wMask sMask s1 s2 flow a b = true → st.1.getD b (2 * n) < 2 * n := by
    intro m hm
    induction m with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, zero_add]
      by_cases hne : (Finset.filter (fun z ↦ dist0.getD z (2 * n) < 2 * n)
          (Finset.range (2 * n))).Nonempty
      · exact Or.inl ((min_le_left _ _).trans (Finset.card_pos.mpr hne))
      · right
        intro a b ha hb hda _
        exfalso; apply hne
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, hda⟩⟩
    | succ m ih =>
      have ihm := ih (by omega)
      have hfold_s : (List.range (m + 1)).foldl step (dist0, par0) =
          step ((List.range m).foldl step (dist0, par0)) m := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hfold_s]
      let st := (List.range m).foldl step (dist0, par0)
      have hinv_m : Inv m st := by
        have := hfold_iter (List.range m) (dist0, par0) 0 (by simp) (by simp; omega) hbase
        simpa using this
      have hsub : Finset.filter (fun z ↦ st.1.getD z (2 * n) < 2 * n) (Finset.range (2 * n)) ⊆
          Finset.filter (fun z ↦ (step st m).1.getD z (2 * n) < 2 * n) (Finset.range (2 * n)) := by
        intro z hz
        rw [Finset.mem_filter, Finset.mem_range] at hz ⊢
        refine ⟨hz.1, ?_⟩
        dsimp only [step, resBFSStep]
        rw [getD_map_range _ _ _ _ hz.1]
        simp only [hz.2, ↓reduceIte]
      rcases ihm with hcard | hclosed
      · change (Finset.filter (fun z ↦ st.1.getD z (2 * n) < 2 * n)
            (Finset.range (2 * n))).card ≥ min (m + 1) (2 * n) at hcard
        by_cases hm_top : m + 1 = 2 * n
        · right
          intro a b ha hb _ _
          have hall : Finset.filter (fun z ↦ st.1.getD z (2 * n) < 2 * n)
              (Finset.range (2 * n)) = Finset.range (2 * n) := by
            apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
            rw [Finset.card_range]
            omega
          have hb_m : st.1.getD b (2 * n) < 2 * n := by
            have hmem : b ∈ Finset.filter (fun z ↦ st.1.getD z (2 * n) < 2 * n)
                (Finset.range (2 * n)) := by rw [hall]; exact Finset.mem_range.mpr hb
            exact (Finset.mem_filter.mp hmem).2
          have hmem' := hsub (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb, hb_m⟩)
          exact (Finset.mem_filter.mp hmem').2
        · by_cases heq : Finset.filter (fun z ↦ st.1.getD z (2 * n) < 2 * n)
              (Finset.range (2 * n)) =
              Finset.filter (fun z ↦ (step st m).1.getD z (2 * n) < 2 * n)
                (Finset.range (2 * n))
          · right
            intro a b ha hb hda hab
            have ha_m : st.1.getD a (2 * n) < 2 * n := by
              have hm_mem : a ∈ Finset.filter (fun z ↦ (step st m).1.getD z (2 * n) < 2 * n)
                  (Finset.range (2 * n)) := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, hda⟩
              rw [← heq, Finset.mem_filter] at hm_mem
              exact hm_mem.2
            have hfp_b := foldl_findParent_spec (2 * n)
              (fun x ↦ decide (st.1.getD x (2 * n) < 2 * n) &&
                resAdjBool adj wMask sMask s1 s2 flow x b)
            by_contra hb_not
            have hstep_le : (step st m).1.getD b (2 * n) ≤ 2 * n :=
              (hpres m st (by omega) hinv_m).2.2.1 b hb
            change ¬ (step st m).1.getD b (2 * n) < 2 * n at hb_not
            have hstep_b : (step st m).1.getD b (2 * n) = 2 * n := by omega
            have hb_m : ¬ st.1.getD b (2 * n) < 2 * n := fun h ↦ by
              have hm_mem : b ∈ Finset.filter (fun z ↦ st.1.getD z (2 * n) < 2 * n)
                  (Finset.range (2 * n)) := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb, h⟩
              have := (Finset.mem_filter.mp (hsub hm_mem)).2
              omega
            have hres_lt : ((List.range (2 * n)).foldl (fun best x ↦
                if best < 2 * n then best else
                  if decide (st.1.getD x (2 * n) < 2 * n) &&
                      resAdjBool adj wMask sMask s1 s2 flow x b
                  then x else best) (2 * n)) < 2 * n := by
              by_contra hge
              have hf := hfp_b.2.2 (by have := hfp_b.1; omega) a ha
              simp only [hab, Bool.and_true, decide_eq_false_iff_not, not_lt] at hf
              omega
            dsimp only [step, resBFSStep] at hstep_b
            rw [getD_map_range _ _ _ _ hb] at hstep_b
            simp only [hb_m, hres_lt, ↓reduceIte] at hstep_b
            omega
          · left
            have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩)
            have hle_tot : (Finset.filter (fun z ↦ (step st m).1.getD z (2 * n) < 2 * n)
                (Finset.range (2 * n))).card ≤ 2 * n := by
              simpa using Finset.card_filter_le (Finset.range (2 * n)) _
            change (Finset.filter (fun z ↦ (step st m).1.getD z (2 * n) < 2 * n)
              (Finset.range (2 * n))).card ≥ min (m + 1 + 1) (2 * n)
            omega
      · right
        intro a b ha hb hda hab
        have hstep_b_eq : ∀ z < 2 * n, (step st m).1.getD z (2 * n) < 2 * n ↔
            st.1.getD z (2 * n) < 2 * n := fun z hz ↦ by
          constructor
          · intro hlt
            dsimp only [step, resBFSStep] at hlt
            rw [getD_map_range _ _ _ _ hz] at hlt
            split_ifs at hlt with hz1 hz2
            · exact hz1
            · have hfp_z := foldl_findParent_spec (2 * n)
                (fun x ↦ decide (st.1.getD x (2 * n) < 2 * n) &&
                  resAdjBool adj wMask sMask s1 s2 flow x z)
              have hcond := hfp_z.2.1 hz2
              rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
              exact hclosed _ z hz2 hz hcond.1 hcond.2
            · omega
          · intro hz1
            dsimp only [step, resBFSStep]
            rw [getD_map_range _ _ _ _ hz]
            simp only [hz1, ↓reduceIte]
        rw [hstep_b_eq b hb]
        exact hclosed a b ha hb ((hstep_b_eq a ha).mp hda) hab
  rcases hdec (2 * n) le_rfl with hcard | hclosed
  · have hle_tot : (Finset.filter (fun z ↦ ((List.range (2 * n)).foldl step (dist0, par0)).1.getD z
        (2 * n) < 2 * n) (Finset.range (2 * n))).card ≤ 2 * n := by
      simpa using Finset.card_filter_le (Finset.range (2 * n)) _
    have heq_univ : Finset.filter (fun z ↦ ((List.range (2 * n)).foldl step (dist0, par0)).1.getD z
        (2 * n) < 2 * n) (Finset.range (2 * n)) = Finset.range (2 * n) := by
      apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      have : (Finset.range (2 * n)).card = 2 * n := Finset.card_range _
      omega
    have hy_mem : y ∈ Finset.filter (fun z ↦ ((List.range (2 * n)).foldl step (dist0,
      par0)).1.getD z
        (2 * n) < 2 * n) (Finset.range (2 * n)) := by
      rw [heq_univ]; exact Finset.mem_range.mpr hy
    have := (Finset.mem_filter.mp hy_mem).2
    omega
  · exact hnot (hclosed x y hx hy hdx hadj)

lemma resBFS_dist_s1_zero (n : ℕ) (adj : List (List Bool)) (wMask sMask s1 s2 : List Bool)
    (flow : List (List ℕ)) {i : ℕ} (hi : i < n) (hs1 : s1.getD i false = true) :
    (resBFS n adj wMask sMask s1 s2 flow).1.getD (2 * i + 1) (2 * n) = 0 := by
  let step := resBFSStep n adj wMask sMask s1 s2 flow
  let dist0 := (List.range (2 * n)).map fun y ↦
    if (natMod2 y == 1) && s1.getD (natDiv2 y) false then 0 else 2 * n
  let par0 := (List.range (2 * n)).map fun y ↦
    if (natMod2 y == 1) && s1.getD (natDiv2 y) false then 2 * n + 1 else 2 * n
  have h0 : dist0.getD (2 * i + 1) (2 * n) = 0 := by
    have hlt : 2 * i + 1 < 2 * n := by omega
    have hm1 : natMod2 (2 * i + 1) = 1 := by have := natMod2_and_natDiv2 (2 * i + 1); omega
    have hm2 : natDiv2 (2 * i + 1) = i := by have := natMod2_and_natDiv2 (2 * i + 1); omega
    dsimp only [dist0]
    rw [getD_map_range _ _ _ _ hlt, hm1, hm2, hs1]
    simp
  have hpres : ∀ (l : List ℕ) (st : List ℕ × List ℕ), st.1.getD (2 * i + 1) (2 * n) = 0 →
      (l.foldl step st).1.getD (2 * i + 1) (2 * n) = 0 := by
    intro l
    induction l with
    | nil => intro st h; exact h
    | cons a t ih =>
      intro st h
      refine ih (step st a) ?_
      have hlt : 2 * i + 1 < 2 * n := by omega
      have hlt2 : st.1.getD (2 * i + 1) (2 * n) < 2 * n := by omega
      dsimp only [step, resBFSStep]
      rw [getD_map_range _ _ _ _ hlt]
      simp only [hlt2, ↓reduceIte]
      exact h
  exact hpres (List.range (2 * n)) (dist0, par0) h0

lemma isForwardArc_not_s1_target {n : ℕ} {adj : List (List Bool)}
    {wMask s1 s2 : List Bool} {x y : ℕ} (hf : IsForwardArc n adj wMask s1 s2 x y)
    {i : ℕ} (hi : i < n) (hs1 : s1.getD i false = true) : y ≠ 2 * i + 1 := by
  rcases hf with ⟨j, _, _, rfl, _, hs1j, _⟩ | ⟨u, v, _, _, _, _, rfl, _, _, _, hs1v, _⟩
  · intro heq; obtain rfl : j = i := by omega
    rw [hs1] at hs1j; cases hs1j
  · omega

lemma isForwardArc_not_s2_source {n : ℕ} {adj : List (List Bool)}
    {wMask s1 s2 : List Bool} {x y : ℕ} (hf : IsForwardArc n adj wMask s1 s2 x y)
    {j : ℕ} (hj : j < n) (hs2 : s2.getD j false = true) : x ≠ 2 * j := by
  rcases hf with ⟨i, _, rfl, _, _, _, hs2i⟩ | ⟨u, v, _, _, _, rfl, _, _, _, _, _, _⟩
  · intro heq; obtain rfl : i = j := by omega
    rw [hs2] at hs2i; cases hs2i
  · omega

lemma resAdjBool_forward_or_backward {n : ℕ} {adj : List (List Bool)}
    {wMask sMask s1 s2 : List Bool} {flow : List (List ℕ)} {x y : ℕ}
    (hx : x < 2 * n) (hy : y < 2 * n)
    (hres : resAdjBool adj wMask sMask s1 s2 flow x y = true) :
    0 < matAt flow y x ∨
      (matAt flow y x = 0 ∧ IsForwardArc n adj wMask s1 s2 x y ∧
        (∀ i < n, x = 2 * i → y = 2 * i + 1 → sMask.getD i false = false →
          matAt flow x y = 0)) := by
  by_cases hrev : 0 < matAt flow y x
  · exact Or.inl hrev
  · right
    have hrev0 : matAt flow y x = 0 := Nat.eq_zero_of_not_pos hrev
    have hmx := natMod2_and_natDiv2 x
    have hmy := natMod2_and_natDiv2 y
    simp only [resAdjBool, hrev, decide_false, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_true'] at hres
    rcases hres with ⟨⟨⟨⟨⟨⟨hm0, hm1⟩, hdx⟩, hw⟩, hs1⟩, hs2⟩, hsm⟩ |
        ⟨⟨⟨⟨⟨⟨⟨hm1, hm0⟩, hdx⟩, hwu⟩, hwv⟩, hs2⟩, hs1⟩, hadj⟩
    · have hid : natDiv2 x < n := by omega
      have hxeq : x = 2 * natDiv2 x := by omega
      have hyeq : y = 2 * natDiv2 x + 1 := by omega
      refine ⟨hrev0, Or.inl ⟨natDiv2 x, hid, hxeq, hyeq, hw, hs1, hs2⟩, ?_⟩
      intro i hi hxi hyi hsi
      have hieq : natDiv2 x = i := by omega
      rw [hieq, hsi] at hsm
      simpa using hsm
    · have hdx' : natDiv2 x ≠ natDiv2 y := by simpa using hdx
      refine ⟨hrev0, Or.inr ⟨natDiv2 x, natDiv2 y, by omega, by omega, hdx',
        by omega, by omega, hwu, hwv, hs2, hs1, hadj⟩, fun i _ hxi _ _ ↦ by omega⟩

lemma setNatMat_length {m : ℕ} (mat : List (List ℕ)) (r c val : ℕ) :
    (setNatMat m mat r c val).length = m ∧
      ∀ row ∈ setNatMat m mat r c val, row.length = m := by
  refine ⟨by simp [setNatMat], fun row hrow ↦ ?_⟩
  simp only [setNatMat, List.mem_map, List.mem_range] at hrow
  obtain ⟨_, _, rfl⟩ := hrow
  simp

private lemma matAt_eq_zero_of_out {m : ℕ} {mat : List (List ℕ)}
    (hlen : mat.length = m) (hrow : ∀ r ∈ mat, r.length = m)
    {a b : ℕ} (hout : ¬ (a < m ∧ b < m)) :
    matAt mat a b = 0 := by
  simp only [matAt, List.getD_eq_getElem?_getD]
  by_cases ha : a < m
  · have hb : ¬ b < m := fun h ↦ hout ⟨ha, h⟩
    have ha_len : a < mat.length := hlen ▸ ha
    have hrow_len : mat[a].length = m := hrow mat[a] (List.getElem_mem ha_len)
    rw [List.getElem?_eq_getElem ha_len, Option.getD_some,
      List.getElem?_eq_none (by rw [hrow_len]; omega)]
    rfl
  · have hnone : mat[a]? = none := List.getElem?_eq_none (by rw [hlen]; omega)
    rw [hnone]
    simp

private lemma netFlow_setNatMat_add {m : ℕ} (mat : List (List ℕ)) {a b : ℕ}
    (ha : a < m) (hb : b < m) (hab : a ≠ b) (z : ℕ) (hz : z < m) :
    ((∑ y ∈ Finset.range m, (matAt (setNatMat m mat a b (matAt mat a b + 1)) z y : ℤ)) -
     (∑ y ∈ Finset.range m, (matAt (setNatMat m mat a b (matAt mat a b + 1)) y z : ℤ))) -
    ((∑ y ∈ Finset.range m, (matAt mat z y : ℤ)) -
     (∑ y ∈ Finset.range m, (matAt mat y z : ℤ))) =
      (if z = a then (1 : ℤ) else 0) - (if z = b then 1 else 0) := by
  have hout : (∑ y ∈ Finset.range m, (matAt (setNatMat m mat a b (matAt mat a b + 1)) z y : ℤ)) =
      (∑ y ∈ Finset.range m, (matAt mat z y : ℤ)) + (if z = a then (1 : ℤ) else 0) := by
    have hsplit : ∀ y ∈ Finset.range m,
        (matAt (setNatMat m mat a b (matAt mat a b + 1)) z y : ℤ) =
        (matAt mat z y : ℤ) + (if z = a ∧ y = b then (1 : ℤ) else 0) := fun y hy ↦ by
      rw [Finset.mem_range] at hy
      rw [matAt_setNatMat mat hz hy]
      by_cases hza : z = a <;> by_cases hyb : y = b <;> simp [hza, hyb]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    by_cases hza : z = a
    · subst hza; simp [hb]
    · simp [hza]
  have hin : (∑ y ∈ Finset.range m, (matAt (setNatMat m mat a b (matAt mat a b + 1)) y z : ℤ)) =
      (∑ y ∈ Finset.range m, (matAt mat y z : ℤ)) + (if z = b then (1 : ℤ) else 0) := by
    have hsplit : ∀ y ∈ Finset.range m,
        (matAt (setNatMat m mat a b (matAt mat a b + 1)) y z : ℤ) =
        (matAt mat y z : ℤ) + (if y = a ∧ z = b then (1 : ℤ) else 0) := fun y hy ↦ by
      rw [Finset.mem_range] at hy
      rw [matAt_setNatMat mat hy hz]
      by_cases hya : y = a <;> by_cases hzb : z = b <;> simp [hya, hzb]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    by_cases hzb : z = b
    · subst hzb; simp [ha]
    · simp [hzb]
  rw [hout, hin]
  omega

private lemma netFlow_setNatMat_sub {m : ℕ} (mat : List (List ℕ)) {a b : ℕ}
    (ha : a < m) (hb : b < m) (hpos : 0 < matAt mat a b) (z : ℕ) (hz : z < m) :
    ((∑ y ∈ Finset.range m, (matAt (setNatMat m mat a b (matAt mat a b - 1)) z y : ℤ)) -
     (∑ y ∈ Finset.range m, (matAt (setNatMat m mat a b (matAt mat a b - 1)) y z : ℤ))) -
    ((∑ y ∈ Finset.range m, (matAt mat z y : ℤ)) -
     (∑ y ∈ Finset.range m, (matAt mat y z : ℤ))) =
      (if z = b then (1 : ℤ) else 0) - (if z = a then 1 else 0) := by
  have hout : (∑ y ∈ Finset.range m, (matAt (setNatMat m mat a b (matAt mat a b - 1)) z y : ℤ)) =
      (∑ y ∈ Finset.range m, (matAt mat z y : ℤ)) - (if z = a then (1 : ℤ) else 0) := by
    have hsplit : ∀ y ∈ Finset.range m,
        (matAt (setNatMat m mat a b (matAt mat a b - 1)) z y : ℤ) =
        (matAt mat z y : ℤ) - (if z = a ∧ y = b then (1 : ℤ) else 0) := fun y hy ↦ by
      rw [Finset.mem_range] at hy
      rw [matAt_setNatMat mat hz hy]
      by_cases hza : z = a <;> by_cases hyb : y = b <;> simp [hza, hyb]
      subst hza; subst hyb; omega
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
    congr 1
    by_cases hza : z = a
    · subst hza; simp [hb]
    · simp [hza]
  have hin : (∑ y ∈ Finset.range m, (matAt (setNatMat m mat a b (matAt mat a b - 1)) y z : ℤ)) =
      (∑ y ∈ Finset.range m, (matAt mat y z : ℤ)) - (if z = b then (1 : ℤ) else 0) := by
    have hsplit : ∀ y ∈ Finset.range m,
        (matAt (setNatMat m mat a b (matAt mat a b - 1)) y z : ℤ) =
        (matAt mat y z : ℤ) - (if y = a ∧ z = b then (1 : ℤ) else 0) := fun y hy ↦ by
      rw [Finset.mem_range] at hy
      rw [matAt_setNatMat mat hy hz]
      by_cases hya : y = a <;> by_cases hzb : z = b <;> simp [hya, hzb]
      subst hya; subst hzb; omega
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
    congr 1
    by_cases hzb : z = b
    · subst hzb; simp [ha]
    · simp [hzb]
  rw [hout, hin]
  omega

lemma augmentAlongParent_spec (n : ℕ) (adj : List (List Bool))
    (wMask sMask s1 s2 : List Bool) (flow : List (List ℕ)) (val : ℕ)
    (hflow : ValidFlow n adj wMask sMask s1 s2 flow val)
    {t : ℕ} (ht : t < n) (hs2_t : s2.getD t false = true)
    (hreach : (resBFS n adj wMask sMask s1 s2 flow).1.getD (2 * t) (2 * n) < 2 * n) :
    ValidFlow n adj wMask sMask s1 s2
      (augmentAlongParent n (resBFS n adj wMask sMask s1 s2 flow).2 (2 * t) flow) (val + 1) := by
  let bfs := resBFS n adj wMask sMask s1 s2 flow
  let dist := bfs.1
  let par := bfs.2
  have hbfs := resBFS_spec n adj wMask sMask s1 s2 flow
  let step : ℕ × List (List ℕ) → ℕ → ℕ × List (List ℕ) := fun acc _ ↦
    let y := acc.1
    let fl := acc.2
    if y < 2 * n then
      let x := par.getD y (2 * n)
      if x < 2 * n then
        let fl' := if 0 < matAt fl y x then setNatMat (2 * n) fl y x (matAt fl y x - 1)
          else setNatMat (2 * n) fl x y (matAt fl x y + 1)
        (x, fl')
      else (2 * n, fl)
    else acc
  let Inv : ℕ → ℕ × List (List ℕ) → Prop := fun m acc ↦
    let cur := acc.1; let fl := acc.2
    fl.length = 2 * n ∧ (∀ r ∈ fl, r.length = 2 * n) ∧
    (∀ x y : ℕ, 0 < matAt fl x y → x < 2 * n ∧ y < 2 * n ∧ IsForwardArc n adj wMask s1 s2 x y) ∧
    (∀ i < n, sMask.getD i false = false → matAt fl (2 * i) (2 * i + 1) ≤ 1) ∧
    (∀ x y : ℕ, matAt fl x y ≤ val + 1) ∧
    ((cur = 2 * n ∧ ValidFlow n adj wMask sMask s1 s2 fl (val + 1)) ∨
     (cur < 2 * n ∧ dist.getD cur (2 * n) < 2 * n ∧ dist.getD cur (2 * n) + m < 2 * n ∧
      (∀ x y : ℕ, dist.getD x (2 * n) ≤ dist.getD cur (2 * n) →
        dist.getD y (2 * n) ≤ dist.getD cur (2 * n) → matAt fl x y = matAt flow x y) ∧
      (∀ i < n, s1.getD i false = true →
        (∑ y ∈ Finset.range (2 * n), (matAt fl y (2 * i + 1) : ℤ)) = 0) ∧
      (∀ j < n, s2.getD j false = true →
        (∑ y ∈ Finset.range (2 * n), (matAt fl (2 * j) y : ℤ)) = 0) ∧
      (∀ z < 2 * n,
        ((∑ y ∈ Finset.range (2 * n), (matAt fl z y : ℤ)) -
         (∑ y ∈ Finset.range (2 * n), (matAt fl y z : ℤ))) -
        ((∑ y ∈ Finset.range (2 * n), (matAt flow z y : ℤ)) -
         (∑ y ∈ Finset.range (2 * n), (matAt flow y z : ℤ))) =
          (if z = cur then (1 : ℤ) else 0) - (if z = 2 * t then 1 else 0))))
  have hbase : Inv 0 (2 * t, flow) := by
    refine ⟨hflow.1, hflow.2.1, hflow.2.2.1, hflow.2.2.2.1,
      fun x y ↦ (hflow.2.2.2.2.1 x y).trans (Nat.le_succ _), Or.inr ?_⟩
    refine ⟨by omega, hreach, by omega, fun _ _ _ _ ↦ rfl, fun i hi hs1 ↦ ?_,
      fun j hj hs2 ↦ ?_, fun z _ ↦ by simp⟩
    · have hc := hflow.2.2.2.2.2.1 (2 * i + 1) (by omega)
      have hm : natMod2 (2 * i + 1) = 1 ∧ natDiv2 (2 * i + 1) = i := by
        have := natMod2_and_natDiv2 (2 * i + 1); omega
      dsimp only at hc
      simp only [hm.1, hm.2, hs1, and_self, ↓reduceIte] at hc
      exact hc
    · have hc := hflow.2.2.2.2.2.1 (2 * j) (by omega)
      have hm : natMod2 (2 * j) = 0 ∧ natDiv2 (2 * j) = j := by
        have := natMod2_and_natDiv2 (2 * j); omega
      have hne : ¬ (0 = 1 ∧ s1.getD j false = true) := by omega
      dsimp only at hc
      simp only [hm.1, hm.2, hs2, hne, ↓reduceIte, and_self] at hc
      exact hc
  have hpres : ∀ (m : ℕ) (acc : ℕ × List (List ℕ)) (u : ℕ), Inv m acc →
    Inv (m + 1) (step acc u) := by
    rintro m ⟨cur, fl⟩ u ⟨hlen, hrow, hsup, hcap, hle, hdisj⟩
    dsimp only [step]
    rcases hdisj with ⟨rfl, hvalid⟩ |
        ⟨hcur_lt, hd_lt, hm_lt, hsame, hs1_in, hs2_out, hnet⟩
    · simp only [lt_self_iff_false, ↓reduceIte]
      exact ⟨hlen, hrow, hsup, hcap, hle, Or.inl ⟨rfl, hvalid⟩⟩
    · simp only [hcur_lt, ↓reduceIte]
      dsimp only at hlen hrow hsup hcap hle hcur_lt hd_lt hm_lt hsame hs1_in hs2_out hnet
      rcases hbfs.2.2.2.1 cur hcur_lt hd_lt with
          ⟨hdist0, hmod, hs1_cur, hpar⟩ | ⟨hdist_pos, hx_lt, hdx_lt, hres⟩
      · have hnot : ¬ par.getD cur (2 * n) < 2 * n := by dsimp only [par]; rw [hpar]; omega
        simp only [hnot, ↓reduceIte]
        refine ⟨hlen, hrow, hsup, hcap, hle, Or.inl ⟨rfl, ?_⟩⟩
        refine ⟨hlen, hrow, hsup, hcap, fun x y ↦ hle x y, fun z hz ↦ ?_, ?_⟩
        · by_cases hs1z : natMod2 z = 1 ∧ s1.getD (natDiv2 z) false = true
          · simp only [hs1z, and_self, ↓reduceIte]
            have hdiv : natDiv2 z < n := by have := natMod2_and_natDiv2 z; omega
            have hzeq : z = 2 * natDiv2 z + 1 := by have := natMod2_and_natDiv2 z; omega
            rw [hzeq]; exact hs1_in (natDiv2 z) hdiv hs1z.2
          · by_cases hs2z : natMod2 z = 0 ∧ s2.getD (natDiv2 z) false = true
            · simp only [↓reduceIte, hs2z, and_self]
              have hdiv : natDiv2 z < n := by have := natMod2_and_natDiv2 z; omega
              have hzeq : z = 2 * natDiv2 z := by have := natMod2_and_natDiv2 z; omega
              rw [hzeq]; exact hs2_out (natDiv2 z) hdiv hs2z.2
            · simp only [hs1z, ↓reduceIte, hs2z]
              have hz_ne_cur : z ≠ cur := fun heq ↦ hs1z (heq ▸ ⟨hmod, hs1_cur⟩)
              have hz_ne_t : z ≠ 2 * t := fun heq ↦ hs2z (by
                have hm : natMod2 (2 * t) = 0 ∧ natDiv2 (2 * t) = t := by
                  have := natMod2_and_natDiv2 (2 * t); omega
                exact ⟨heq ▸ hm.1, heq ▸ hm.2.symm ▸ hs2_t⟩)
              have hnz := hnet z hz
              simp only [hz_ne_cur, hz_ne_t, ↓reduceIte, sub_zero] at hnz
              have hc_flow := hflow.2.2.2.2.2.1 z hz
              dsimp only at hc_flow
              simp only [hs1z, ↓reduceIte, hs2z] at hc_flow
              omega
        · have hcur_div : natDiv2 cur < n := by have := natMod2_and_natDiv2 cur; omega
          have hcur_eq : cur = 2 * natDiv2 cur + 1 := by have := natMod2_and_natDiv2 cur; omega
          have hsum_diff : (∑ i ∈ Finset.range n, (if s1.getD i false then
                ((∑ y ∈ Finset.range (2 * n), (matAt fl (2 * i + 1) y : ℤ)) -
                 (∑ y ∈ Finset.range (2 * n), (matAt fl y (2 * i + 1) : ℤ))) else 0)) -
              (∑ i ∈ Finset.range n, (if s1.getD i false then
                ((∑ y ∈ Finset.range (2 * n), (matAt flow (2 * i + 1) y : ℤ)) -
                 (∑ y ∈ Finset.range (2 * n), (matAt flow y (2 * i + 1) : ℤ))) else 0)) = 1 := by
            rw [← Finset.sum_sub_distrib]
            have hterm : ∀ i ∈ Finset.range n,
                ((if s1.getD i false then
                    ((∑ y ∈ Finset.range (2 * n), (matAt fl (2 * i + 1) y : ℤ)) -
                     (∑ y ∈ Finset.range (2 * n), (matAt fl y (2 * i + 1) : ℤ))) else 0) -
                 (if s1.getD i false then
                    ((∑ y ∈ Finset.range (2 * n), (matAt flow (2 * i + 1) y : ℤ)) -
                     (∑ y ∈ Finset.range (2 * n), (matAt flow y (2 * i + 1) : ℤ))) else 0)) =
                (if i = natDiv2 cur then (1 : ℤ) else 0) := fun i hi ↦ by
              rw [Finset.mem_range] at hi
              have hnz := hnet (2 * i + 1) (by omega)
              have hne_t : 2 * i + 1 ≠ 2 * t := by omega
              simp only [hne_t, ↓reduceIte, sub_zero] at hnz
              by_cases his : s1.getD i false = true
              · simp only [his, ↓reduceIte]
                by_cases hieq : i = natDiv2 cur
                · simp only [hieq, ↓reduceIte]
                  rw [hieq] at hnz
                  rw [← hcur_eq] at hnz ⊢
                  simp only [↓reduceIte] at hnz
                  exact hnz
                · have hne_c : 2 * i + 1 ≠ cur := by omega
                  simp only [hieq, ↓reduceIte]
                  simp only [hne_c, ↓reduceIte] at hnz
                  exact hnz
              · have hs1f : s1.getD i false = false := Bool.eq_false_of_not_eq_true his
                have hieq : i ≠ natDiv2 cur := fun h ↦ by rw [h, hs1_cur] at hs1f; contradiction
                simp only [hs1f, Bool.false_eq_true, ↓reduceIte, sub_self, hieq]
            rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
            simp [Finset.mem_range.mpr hcur_div]
          have hval_old := hflow.2.2.2.2.2.2
          dsimp only
          omega
      · let x := par.getD cur (2 * n)
        simp only [show par.getD cur (2 * n) < 2 * n from hx_lt, ↓reduceIte]
        have hx_lt' : x < 2 * n := hx_lt
        have hdx_lt' : dist.getD x (2 * n) < dist.getD cur (2 * n) := hdx_lt
        have hdx_le : dist.getD x (2 * n) ≤ dist.getD cur (2 * n) := le_of_lt hdx_lt'
        have hdx_2n : dist.getD x (2 * n) < 2 * n := hdx_lt'.trans hd_lt
        have hxm : dist.getD x (2 * n) + (m + 1) < 2 * n := by omega
        have hidx_lt : ∀ z : ℕ, dist.getD z (2 * n) < 2 * n → z < 2 * n := fun z hz ↦ by
          by_contra hge
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by rw [hbfs.1]; omega), Option.getD_none] at hz
          omega
        have hsame_cx : matAt fl cur x = matAt flow cur x := hsame cur x le_rfl hdx_le
        have hsame_xc : matAt fl x cur = matAt flow x cur := hsame x cur hdx_le le_rfl
        by_cases hrev : 0 < matAt fl cur x
        · have hrev' : 0 < matAt fl cur x := hrev
          change 0 < matAt fl cur (par.getD cur (2 * n)) at hrev
          simp only [hrev, ↓reduceIte]
          let fl' := setNatMat (2 * n) fl cur x (matAt fl cur x - 1)
          have hlen' := setNatMat_length (m := 2 * n) fl cur x (matAt fl cur x - 1)
          change Inv (m + 1) (x, fl')
          dsimp only [Inv]
          refine ⟨hlen'.1, hlen'.2, fun a b hab ↦ ?_, fun i hi hsi ↦ ?_, fun a b ↦ ?_,
            Or.inr ⟨hx_lt', hdx_2n, hxm, fun a b ha hb ↦ ?_, fun i hi hsi ↦ ?_,
              fun j hj hsj ↦ ?_, fun z hz ↦ ?_⟩⟩
          · by_cases hlt : a < 2 * n ∧ b < 2 * n
            · rw [matAt_setNatMat fl hlt.1 hlt.2] at hab
              split_ifs at hab with heq
              · simp only [Bool.and_eq_true, beq_iff_eq] at heq
                exact heq.1 ▸ heq.2 ▸ hsup cur x hrev'
              · exact hsup a b hab
            · rw [matAt_eq_zero_of_out hlen'.1 hlen'.2 hlt] at hab
              omega
          · rw [matAt_setNatMat fl (by omega) (by omega)]
            split_ifs with heq
            · simp only [Bool.and_eq_true, beq_iff_eq] at heq
              rw [← heq.2, ← heq.1]
              exact (hcap i hi hsi).trans' (Nat.sub_le _ _)
            · exact hcap i hi hsi
          · by_cases hlt : a < 2 * n ∧ b < 2 * n
            · rw [matAt_setNatMat fl hlt.1 hlt.2]
              split_ifs
              · exact (Nat.sub_le _ _).trans (hle cur x)
              · exact hle a b
            · rw [matAt_eq_zero_of_out hlen'.1 hlen'.2 hlt]
              omega
          · have ha2n : a < 2 * n := hidx_lt a (ha.trans_lt hdx_2n)
            have hb2n : b < 2 * n := hidx_lt b (hb.trans_lt hdx_2n)
            rw [matAt_setNatMat fl ha2n hb2n]
            split_ifs with heq
            · simp only [Bool.and_eq_true, beq_iff_eq] at heq
              exfalso; rw [heq.1] at ha; omega
            · exact hsame a b (ha.trans hdx_le) (hb.trans hdx_le)
          · have hne : x ≠ 2 * i + 1 := fun heq ↦ by
              have hzero := hs1_in i hi hsi
              have hmem : cur ∈ Finset.range (2 * n) := Finset.mem_range.mpr hcur_lt
              have hle_sum : (matAt fl cur (2 * i + 1) : ℤ) ≤
                  ∑ y ∈ Finset.range (2 * n), (matAt fl y (2 * i + 1) : ℤ) :=
                Finset.single_le_sum
                  (fun y _ ↦ (Nat.cast_nonneg (matAt fl y (2 * i + 1)) : (0 : ℤ) ≤ _)) hmem
              rw [← heq] at hle_sum hzero
              omega
            have hterm : ∀ y ∈ Finset.range (2 * n),
                (matAt fl' y (2 * i + 1) : ℤ) = (matAt fl y (2 * i + 1) : ℤ) := fun y hy ↦ by
              rw [Finset.mem_range] at hy
              rw [matAt_setNatMat fl hy (by omega)]
              split_ifs with heq
              · simp only [Bool.and_eq_true, beq_iff_eq] at heq
                exfalso; exact hne heq.2.symm
              · rfl
            rw [Finset.sum_congr rfl hterm]
            exact hs1_in i hi hsi
          · have hsum_le : ∑ y ∈ Finset.range (2 * n), (matAt fl' (2 * j) y : ℤ) ≤
                ∑ y ∈ Finset.range (2 * n), (matAt fl (2 * j) y : ℤ) :=
              Finset.sum_le_sum fun y hy ↦ by
                rw [Finset.mem_range] at hy
                dsimp only [fl']
                rw [matAt_setNatMat fl (by omega) hy]
                split_ifs with heq
                · simp only [Bool.and_eq_true, beq_iff_eq] at heq
                  rw [heq.1, heq.2]; omega
                · exact le_rfl
            have hnn : (0 : ℤ) ≤ ∑ y ∈ Finset.range (2 * n), (matAt fl' (2 * j) y : ℤ) :=
              Finset.sum_nonneg fun _ _ ↦ by positivity
            have h0 := hs2_out j hj hsj
            omega
          · have hdiff := netFlow_setNatMat_sub fl hcur_lt hx_lt' hrev' z hz
            dsimp only [fl']
            have hnz := hnet z hz
            by_cases hzx : z = x <;> by_cases hzc : z = cur <;> by_cases hzt : z = 2 * t <;>
              simp only [hzx, hzc, hzt, ↓reduceIte] at hdiff hnz ⊢ <;> linarith
        · change ¬ 0 < matAt fl cur (par.getD cur (2 * n)) at hrev
          simp only [hrev, ↓reduceIte]
          have hrev0 : matAt flow cur x = 0 := by
            rw [← hsame_cx]; exact Nat.eq_zero_of_not_pos hrev
          rcases resAdjBool_forward_or_backward hx_lt hcur_lt hres with hpos | ⟨_, hfwd, hcap_check⟩
          · change 0 < matAt flow cur x at hpos; omega
          · have hne_xc : x ≠ cur := by
              intro h; rw [h] at hdx_lt'; exact lt_irrefl _ hdx_lt'
            let fl' := setNatMat (2 * n) fl x cur (matAt fl x cur + 1)
            have hlen' := setNatMat_length (m := 2 * n) fl x cur (matAt fl x cur + 1)
            change Inv (m + 1) (x, fl')
            dsimp only [Inv]
            refine ⟨hlen'.1, hlen'.2, fun a b hab ↦ ?_, fun i hi hsi ↦ ?_, fun a b ↦ ?_,
              Or.inr ⟨hx_lt', hdx_2n, hxm, fun a b ha hb ↦ ?_,
                fun i hi hsi ↦ ?_, fun j hj hsj ↦ ?_, fun z hz ↦ ?_⟩⟩
            · by_cases hlt : a < 2 * n ∧ b < 2 * n
              · rw [matAt_setNatMat fl hlt.1 hlt.2] at hab
                split_ifs at hab with heq
                · simp only [Bool.and_eq_true, beq_iff_eq] at heq
                  exact ⟨heq.1 ▸ hx_lt', heq.2 ▸ hcur_lt, heq.1 ▸ heq.2 ▸ hfwd⟩
                · exact hsup a b hab
              · rw [matAt_eq_zero_of_out hlen'.1 hlen'.2 hlt] at hab
                omega
            · rw [matAt_setNatMat fl (by omega) (by omega)]
              split_ifs with heq
              · simp only [Bool.and_eq_true, beq_iff_eq] at heq
                have h0 := hcap_check i hi heq.1.symm heq.2.symm hsi
                rw [hsame_xc, h0]
              · exact hcap i hi hsi
            · by_cases hlt : a < 2 * n ∧ b < 2 * n
              · rw [matAt_setNatMat fl hlt.1 hlt.2]
                split_ifs with heq
                · simp only [Bool.and_eq_true, beq_iff_eq] at heq
                  rw [hsame_xc]
                  exact Nat.succ_le_of_lt (Nat.lt_succ_of_le (hflow.2.2.2.2.1 x cur))
                · exact hle a b
              · rw [matAt_eq_zero_of_out hlen'.1 hlen'.2 hlt]
                omega
            · have ha2n : a < 2 * n := hidx_lt a (ha.trans_lt hdx_2n)
              have hb2n : b < 2 * n := hidx_lt b (hb.trans_lt hdx_2n)
              rw [matAt_setNatMat fl ha2n hb2n]
              split_ifs with heq
              · simp only [Bool.and_eq_true, beq_iff_eq] at heq
                exfalso; rw [heq.2] at hb; omega
              · exact hsame a b (ha.trans hdx_le) (hb.trans hdx_le)
            · have hne : cur ≠ 2 * i + 1 := isForwardArc_not_s1_target hfwd hi hsi
              have hterm : ∀ y ∈ Finset.range (2 * n),
                  (matAt fl' y (2 * i + 1) : ℤ) = (matAt fl y (2 * i + 1) : ℤ) := fun y hy ↦ by
                rw [Finset.mem_range] at hy
                rw [matAt_setNatMat fl hy (by omega)]
                split_ifs with heq
                · simp only [Bool.and_eq_true, beq_iff_eq] at heq
                  exfalso; exact hne heq.2.symm
                · rfl
              rw [Finset.sum_congr rfl hterm]
              exact hs1_in i hi hsi
            · have hne : x ≠ 2 * j := isForwardArc_not_s2_source hfwd hj hsj
              have hterm : ∀ y ∈ Finset.range (2 * n),
                  (matAt fl' (2 * j) y : ℤ) = (matAt fl (2 * j) y : ℤ) := fun y hy ↦ by
                rw [Finset.mem_range] at hy
                rw [matAt_setNatMat fl (by omega) hy]
                split_ifs with heq
                · simp only [Bool.and_eq_true, beq_iff_eq] at heq
                  exfalso; exact hne heq.1.symm
                · rfl
              rw [Finset.sum_congr rfl hterm]
              exact hs2_out j hj hsj
            · have hdiff := netFlow_setNatMat_add fl hx_lt' hcur_lt hne_xc z hz
              dsimp only [fl']
              have hnz := hnet z hz
              by_cases hzx : z = x <;> by_cases hzc : z = cur <;> by_cases hzt : z = 2 * t <;>
                simp only [hzx, hzc, hzt, ↓reduceIte] at hdiff hnz ⊢ <;> linarith
  have hfold : ∀ (l : List ℕ) (m : ℕ) (acc : ℕ × List (List ℕ)),
      Inv m acc → Inv (m + l.length) (l.foldl step acc) := by
    intro l
    induction l with
    | nil => intro m acc hi; simpa using hi
    | cons a t ih =>
      intro m acc hi
      simpa [List.foldl_cons, Nat.add_assoc, Nat.add_comm 1 _] using
        ih (m + 1) (step acc a) (hpres m acc a hi)
  have hfin := hfold (List.range (2 * n)) 0 (2 * t, flow) hbase
  simp only [List.length_range, zero_add] at hfin
  rcases hfin.2.2.2.2.2 with ⟨_, hv⟩ | ⟨_, _, hm_lt, _⟩
  · exact hv
  · omega


end MinVertexSepCorrectness

section EquationLemmas

/-- Equation lemma for `compReachMask`. -/
theorem compReachMask_def (n : ℕ) (adj : List (List Bool)) (mask : List Bool) (s : ℕ) :
    compReachMask n adj mask s =
      let ds := bfsDistFrom n adj mask s
      (List.range n).map fun t ↦ mask.getD t false && decide (ds.getD t (n + 1) ≤ n) := rfl

/-- Equation lemma for `splitComps`. -/
theorem splitComps_def (n : ℕ) (adj : List (List Bool)) (mask : List Bool) :
    splitComps n adj mask =
      let res := (List.range n).foldl (fun (acc : List Bool × List (List Bool)) v ↦
        if mask.getD v false && !acc.1.getD v false then
          let c := compReachMask n adj mask v
          let seen' := (List.range n).map fun i ↦ acc.1.getD i false || c.getD i false
          (seen', c :: acc.2)
        else acc) (List.replicate n false, [])
      res.2.reverse := rfl

/-- Equation lemma for `matAt`. -/
theorem matAt_def (m : List (List ℕ)) (r c : ℕ) :
    matAt m r c = (m.getD r []).getD c 0 := rfl

/-- Equation lemma for `setNatMat`. -/
theorem setNatMat_def (m : ℕ) (mat : List (List ℕ)) (r c val : ℕ) :
    setNatMat m mat r c val =
      (List.range m).map fun x ↦ (List.range m).map fun y ↦
        if (x == r) && (y == c) then val else matAt mat x y := rfl

/-- Equation lemma for `hasEdgeBetween`. -/
theorem hasEdgeBetween_def (n : ℕ) (adj : List (List Bool)) (wMask s1 s2 : List Bool) :
    hasEdgeBetween n adj wMask s1 s2 =
      (List.range n).any fun u ↦ wMask.getD u false && s1.getD u false &&
        (List.range n).any fun v ↦ wMask.getD v false && s2.getD v false && adjAt adj u v := rfl

/-- Equation lemma for `resAdjBool`. -/
theorem resAdjBool_def (adj : List (List Bool)) (wMask sMask s1 s2 : List Bool)
    (flow : List (List ℕ)) (x y : ℕ) :
    resAdjBool adj wMask sMask s1 s2 flow x y =
      let mx := natMod2 x; let dx := natDiv2 x
      let my := natMod2 y; let dy := natDiv2 y
      decide (0 < matAt flow y x) ||
        (decide (mx = 0) && decide (my = 1) && decide (dx = dy) &&
          wMask.getD dx false && !s1.getD dx false && !s2.getD dx false &&
          (sMask.getD dx false || decide (matAt flow x y = 0))) ||
        (decide (mx = 1) && decide (my = 0) && !decide (dx = dy) &&
          wMask.getD dx false && wMask.getD dy false &&
          !s2.getD dx false && !s1.getD dy false && adjAt adj dx dy) := rfl

/-- Equation lemma for `resBFSStep`. -/
theorem resBFSStep_def (n : ℕ) (adj : List (List Bool)) (wMask sMask s1 s2 : List Bool)
    (flow : List (List ℕ)) (st : List ℕ × List ℕ) (round : ℕ) :
    resBFSStep n adj wMask sMask s1 s2 flow st round =
      let dist := st.1
      let par := st.2
      let findParent (y : ℕ) : ℕ :=
        (List.range (2 * n)).foldl (fun best x ↦
          if best < 2 * n then best
          else if (dist.getD x (2 * n) < 2 * n) && resAdjBool adj wMask sMask s1 s2 flow x y
            then x else best) (2 * n)
      let dist' := (List.range (2 * n)).map fun y ↦
        if dist.getD y (2 * n) < 2 * n then dist.getD y (2 * n)
        else if findParent y < 2 * n then round + 1 else 2 * n
      let par' := (List.range (2 * n)).map fun y ↦
        if dist.getD y (2 * n) < 2 * n then par.getD y (2 * n)
        else findParent y
      (dist', par') := rfl

/-- Equation lemma for `augmentAlongParent`. -/
theorem augmentAlongParent_def (n : ℕ) (par : List ℕ) (startY : ℕ)
    (flow : List (List ℕ)) :
    augmentAlongParent n par startY flow =
      let res := (List.range (2 * n)).foldl (fun (acc : ℕ × List (List ℕ)) _ ↦
        let y := acc.1
        let fl := acc.2
        if y < 2 * n then
          let x := par.getD y (2 * n)
          if x < 2 * n then
            let fl' := if 0 < matAt fl y x then setNatMat (2 * n) fl y x (matAt fl y x - 1)
              else setNatMat (2 * n) fl x y (matAt fl x y + 1)
            (x, fl')
          else (2 * n, fl)
        else acc) (startY, flow)
      res.2 := rfl

/-- Equation lemma for `sepAugStep`. -/
theorem sepAugStep_def (n : ℕ) (adj : List (List Bool)) (wMask sMask s1 s2 : List Bool)
    (st : (Bool × List Bool) × List (List ℕ)) (rnd : ℕ) :
    sepAugStep n adj wMask sMask s1 s2 st rnd =
      if st.1.1 then st
      else
        let bfs := resBFS n adj wMask sMask s1 s2 st.2
        let dist := bfs.1
        let par := bfs.2
        let sinkOpt := (List.range n).foldl (fun acc t ↦
          if acc < n then acc
          else if s2.getD t false && (dist.getD (2 * t) (2 * n) < 2 * n) then t else acc) n
        if sinkOpt < n then
          let flow' := augmentAlongParent n par (2 * sinkOpt) st.2
          ((false, st.1.2), flow')
        else
          let sepMask := (List.range n).map fun i ↦
            wMask.getD i false && !sMask.getD i false &&
              decide (dist.getD (2 * i) (2 * n) < 2 * n) &&
              decide (dist.getD (2 * i + 1) (2 * n) = 2 * n)
          ((true, sepMask), st.2) := rfl

/-- Equation lemma for `minVertexSep`. -/
theorem minVertexSep_def (n : ℕ) (adj : List (List Bool)) (wMask sMask s1 s2 : List Bool)
    (b : ℕ) :
    minVertexSep n adj wMask sMask s1 s2 b =
      if hasEdgeBetween n adj wMask s1 s2 then (false, List.replicate n false)
      else
        let flow0 := List.replicate (2 * n) (List.replicate (2 * n) 0)
        let res := (List.range (b + 1)).foldl (sepAugStep n adj wMask sMask s1 s2)
          ((false, List.replicate n false), flow0)
        res.1 := rfl

/-- Equation lemma for `ValidFlow`. -/
theorem ValidFlow_def (n : ℕ) (adj : List (List Bool)) (wMask sMask s1 s2 : List Bool)
    (flow : List (List ℕ)) (val : ℕ) :
    ValidFlow n adj wMask sMask s1 s2 flow val =
      (flow.length = 2 * n ∧ (∀ r ∈ flow, r.length = 2 * n) ∧
      (∀ x y : ℕ, 0 < matAt flow x y →
        x < 2 * n ∧ y < 2 * n ∧ IsForwardArc n adj wMask s1 s2 x y) ∧
      (∀ i < n, sMask.getD i false = false → matAt flow (2 * i) (2 * i + 1) ≤ 1) ∧
      (∀ x y : ℕ, matAt flow x y ≤ val) ∧
      (∀ x < 2 * n,
        let inF : ℤ := ∑ y ∈ Finset.range (2 * n), (matAt flow y x : ℤ)
        let outF : ℤ := ∑ y ∈ Finset.range (2 * n), (matAt flow x y : ℤ)
        if natMod2 x = 1 ∧ s1.getD (natDiv2 x) false = true then inF = 0
        else if natMod2 x = 0 ∧ s2.getD (natDiv2 x) false = true then outF = 0
        else outF = inF) ∧
      (∑ i ∈ Finset.range n, if s1.getD i false then
        (∑ y ∈ Finset.range (2 * n), (matAt flow (2 * i + 1) y : ℤ)) -
        (∑ y ∈ Finset.range (2 * n), (matAt flow y (2 * i + 1) : ℤ)) else 0) = val) := rfl

end EquationLemmas

end Papers.arxiv_2111_06267
