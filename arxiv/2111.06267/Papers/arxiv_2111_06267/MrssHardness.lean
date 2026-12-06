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

public import Papers.arxiv_2111_06267.Defs
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique
public import CslibFrontier.Computability.Complexity.Problems.Clique
import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Multidimensional Relaxed Subset Sum (MRSS) and its Unary W[1]-Hardness (Section 5)

This module formalizes the **Multidimensional Relaxed Subset Sum (MRSS)** problem
(`main.tex:1256–1267`) with all integers encoded in unary and proves unconditionally under
standard Lean axioms that `MRSS` is `W[1]`-hard parameterized by `k + k'` (`MRSS_wHard`), via an
explicit polynomial-time FPT-reduction `cliqueToMRSS` from `Cslib.Complexity.Clique`
(`Clique_wHard`).

## Main definitions

* `MRSSInstance`, `encMRSSInstance`: an MRSS instance `(k', target, vecs)` with unary integers.
* `MRSS`: decision problem asking for a subcollection `I` of at most `k'` vectors whose sum is
  componentwise at least `target` (with uniform vector dimension `target.length`).
* `cliqueToMRSS`: polynomial-time FPT-reduction from `Clique` to `MRSS`.

## Main results

* `cliqueToMRSS_mem_iff`: `x ∈ Clique ↔ cliqueToMRSS x ∈ MRSS`.
* `cliqueToMRSS_param_le`: parameter bound `(cliqueToMRSS x).target.length + (cliqueToMRSS x).k'
  ≤ 6 * x.m ^ 2 + 2 * x.m`.
* `computableInPolyTime_cliqueToMRSS`: polynomial-time computability under `encMRSSInstance`.
* `MRSS_wHard`: `WHard 1 encMRSSInstance (fun x => x.target.length + x.k') MRSS`.
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph BigOperators Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-! ### Part 1: MRSS Problem Definition and Encoding -/

section ProblemDef

/-- An instance of **Multidimensional Relaxed Subset Sum (MRSS)** (Section 5, `main.tex:1258`):
cardinality budget `k'`, `k`-dimensional target vector `target`, and family `vecs` of
`k`-dimensional non-negative integer vectors. -/
@[ext]
structure MRSSInstance where
  /-- Maximum number of chosen vectors (`k'`). -/
  k' : ℕ
  /-- Target vector (`t ∈ ℕ^k`). -/
  target : List ℕ
  /-- Input collection of vectors (`S`). -/
  vecs : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- All-unary encoding of `MRSSInstance` (`main.tex:1267`). -/
enc_structure encMRSSInstance : MRSSInstance where
  k' : encUnary,
  target : (encList encUnary),
  vecs : (encList (encList encUnary))

attribute [local fun_prop] encMRSSInstance_k'_polyTime
  encMRSSInstance_target_polyTime
  encMRSSInstance_vecs_polyTime
  encMRSSInstance_mk_polyTime

/-- The **Multidimensional Relaxed Subset Sum** decision problem: all vectors in `x.vecs` have
dimension `x.target.length`, and there exists `I : Finset (Fin x.vecs.length)` of cardinality at
most `x.k'` whose coordinatewise sum dominates `x.target`. -/
@[expose] def MRSS : Set MRSSInstance :=
  {x | (∀ s ∈ x.vecs, s.length = x.target.length) ∧
    ∃ I : Finset (Fin x.vecs.length), I.card ≤ x.k' ∧
      ∀ c < x.target.length, x.target.getD c 0 ≤ ∑ i ∈ I, (x.vecs.getD i.val []).getD c 0}

/-- Trivial YES-instance of `MRSS`. -/
@[expose] def mrssYesInstance : MRSSInstance := ⟨0, [], []⟩

/-- Trivial NO-instance of `MRSS`. -/
@[expose] def mrssNoInstance : MRSSInstance := ⟨0, [1], []⟩

theorem mrssYesInstance_mem : mrssYesInstance ∈ MRSS := by
  refine ⟨fun s hs => ?_, ⟨∅, ?_, fun c hc => ?_⟩⟩
  · simp [mrssYesInstance] at hs
  · exact Nat.zero_le _
  · simp [mrssYesInstance] at hc

theorem mrssNoInstance_not_mem : mrssNoInstance ∉ MRSS := by
  rintro ⟨_, I, _, hcov⟩
  have h0 := hcov 0 (by simp [mrssNoInstance])
  simp [mrssNoInstance] at h0

/-- Non-vacuity witness for `MRSS`: `(k'=1, t=[2,2], vecs=[[1,3],[2,2]])` is YES, while lowering
`[2,2]` to `[2,1]` makes it NO. -/
theorem mrss_nonvacuity_witness :
    ({ k' := 1, target := [2, 2], vecs := [[1, 3], [2, 2]] } : MRSSInstance) ∈ MRSS ∧
    ({ k' := 1, target := [2, 2], vecs := [[1, 3], [2, 1]] } : MRSSInstance) ∉ MRSS := by
  constructor
  · refine ⟨?_, ?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · rfl
      · rcases List.mem_singleton.mp hs with rfl; rfl
    · refine ⟨({(1 : Fin 2)} : Finset (Fin 2)), by decide, fun c hc => ?_⟩
      simp only [List.length_cons, List.length_nil] at hc
      interval_cases c <;> simp
  · rintro ⟨_, I, hcard, hcov⟩
    have h0 := hcov 0 (by decide)
    have h1 := hcov 1 (by decide)
    dsimp only at hcard h0 h1
    rcases Finset.eq_empty_or_nonempty I with rfl | ⟨a, ha⟩
    · simp at h0
    · have ha' : I ⊆ {a} := fun x hx =>
        Finset.mem_singleton.mpr ((Finset.card_le_one_iff.mp hcard) hx ha)
      have hIeq : I = {a} := Finset.Subset.antisymm ha' (Finset.singleton_subset_iff.mpr ha)
      rw [hIeq, Finset.sum_singleton] at h0 h1
      fin_cases a <;> simp at h0 h1

end ProblemDef

/-! ### Part 2: `Clique → MRSS` Reduction Construction and Vector Lemmas -/

section ReductionDef

/-- Ordered index pairs `(i, j)` with `0 ≤ i < j < m`. -/
@[expose] def mrssPairs (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun i =>
    ((List.range m).filter fun j => decide (i < j)).map fun j => (i, j)

/-- Target vector of length `m + 5 * P`: `1` on the `m + P` selection coordinates and `N` on the
`4 * P` consistency coordinates. -/
@[expose] def mrssTarget (m N P : ℕ) : List ℕ :=
  (List.range (m + P)).map (fun _ => 1) ++ (List.range (4 * P)).map (fun _ => N)

/-- Vertex-selection vector for clique slot `i` choosing distinct-vertex index `v < N`. -/
@[expose] def mrssSlotVec (N m : ℕ) (ps : List (ℕ × ℕ)) (i v : ℕ) : List ℕ :=
  let p1 := (List.range m).map fun c => if decide (c = i) then 1 else 0
  let p2 := (List.range ps.length).map fun _ => 0
  let p3 := ps.flatMap fun pq =>
    [if decide (i = pq.1) then v else 0,
     if decide (i = pq.1) then N - v else 0,
     if decide (i = pq.2) then v else 0,
     if decide (i = pq.2) then N - v else 0]
  p1 ++ p2 ++ p3

/-- Edge-selection vector for pair index `pIdx` choosing ordered edge `(a, b)`. -/
@[expose] def mrssEdgeVec (N m : ℕ) (ps : List (ℕ × ℕ)) (pIdx a b : ℕ) : List ℕ :=
  let p1 := (List.range m).map fun _ => 0
  let p2 := (List.range ps.length).map fun q => if decide (q = pIdx) then 1 else 0
  let p3 := (List.range ps.length).flatMap fun q =>
    if decide (q = pIdx) then [N - a, a, N - b, b] else [0, 0, 0, 0]
  p1 ++ p2 ++ p3

/-- Collection of all slot and edge vectors in `cliqueToMRSSMain`. -/
@[expose] def mrssVecs (G : Cslib.Complexity.Graph) (m : ℕ) : List (List ℕ) :=
  let dv := G.distinctVertices
  let N := dv.length
  let ps := mrssPairs m
  let sv := (List.range m).flatMap fun i =>
    (List.range N).map fun v => mrssSlotVec N m ps i v
  let ev := (List.range ps.length).flatMap fun pIdx =>
    (List.range N).flatMap fun a =>
      ((List.range N).filter fun b =>
        decide (a ≠ b) && G.adjBool (dv.getD a 0) (dv.getD b 0)).map
        fun b => mrssEdgeVec N m ps pIdx a b
  sv ++ ev

/-- Main `MRSSInstance` constructed from graph `G` and clique size `m ≥ 2`. -/
@[expose] def cliqueToMRSSMain (G : Cslib.Complexity.Graph) (m : ℕ) : MRSSInstance :=
  let ps := mrssPairs m
  ⟨m + ps.length, mrssTarget m G.distinctVertices.length ps.length, mrssVecs G m⟩

/-- Full FPT-reduction from `Clique` to `MRSS`. -/
@[expose] def cliqueToMRSS (x : CliqueInstance) : MRSSInstance :=
  let N₀ := x.graph.distinctVertices.length
  let m := min (N₀ + 2) x.m
  if decide (m = 0) then mrssYesInstance
  else if decide (N₀ < m) then mrssNoInstance
  else if decide (m = 1) then mrssYesInstance
  else cliqueToMRSSMain x.graph m

private lemma getD_append_lt {α : Type*} {l₁ l₂ : List α} {i : ℕ} (hi : i < l₁.length)
    (d : α) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_append_ge {α : Type*} {l₁ l₂ : List α} {i : ℕ} (hi : l₁.length ≤ i)
    (d : α) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

lemma mrssPairs_length_le (m : ℕ) : (mrssPairs m).length ≤ m * m := by
  unfold mrssPairs
  rw [List.length_flatMap]
  have hle : ∀ i ∈ List.range m,
      (((List.range m).filter fun j => decide (i < j)).map fun j => (i, j)).length ≤ m := by
    intro i _
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by rw [List.length_range])
  calc (List.sum ((List.range m).map fun i =>
        (((List.range m).filter fun j => decide (i < j)).map fun j => (i, j)).length))
      ≤ ((List.range m).map fun i =>
        (((List.range m).filter fun j => decide (i < j)).map fun j => (i, j)).length).length •
          m := List.sum_le_length_nsmul _ _ fun x hx => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
          exact hle i hi
    _ = m * m := by simp [List.length_map, List.length_range]

lemma mem_mrssPairs_iff {m a b : ℕ} :
    (a, b) ∈ mrssPairs m ↔ a < m ∧ b < m ∧ a < b := by
  unfold mrssPairs
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, j, ⟨hj, hij⟩, rfl, rfl⟩; exact ⟨hi, hj, hij⟩
  · rintro ⟨ha, hb, hab⟩; exact ⟨a, ha, b, ⟨hb, hab⟩, rfl, rfl⟩

lemma mem_mrssPairs_getD {m pIdx : ℕ} (hp : pIdx < (mrssPairs m).length) :
    let pq := (mrssPairs m).getD pIdx (0, 0)
    pq.1 < m ∧ pq.2 < m ∧ pq.1 < pq.2 := by
  have hmem : (mrssPairs m)[pIdx] ∈ mrssPairs m := List.getElem_mem hp
  rw [mem_mrssPairs_iff] at hmem
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp] using hmem

lemma mrssTarget_length (m N P : ℕ) : (mrssTarget m N P).length = m + P + 4 * P := by
  simp [mrssTarget, List.length_append, List.length_range]

lemma mrssTarget_getD_sel {m N P c : ℕ} (hc : c < m + P) :
    (mrssTarget m N P).getD c 0 = 1 := by
  unfold mrssTarget
  have hl : ((List.range (m + P)).map (fun _ => 1)).length = m + P := by
    simp only [List.length_map, List.length_range]
  rw [getD_append_lt (by rw [hl]; exact hc)]
  simp [List.getD_eq_getElem?_getD, hc]

lemma mrssTarget_getD_cons {m N P k : ℕ} (hk : k < 4 * P) :
    (mrssTarget m N P).getD (m + P + k) 0 = N := by
  unfold mrssTarget
  have hl : ((List.range (m + P)).map (fun _ => 1)).length = m + P := by simp
  rw [getD_append_ge (by rw [hl]; omega), hl, Nat.add_sub_cancel_left]
  simp [List.getD_eq_getElem?_getD, hk]

private lemma getD_flatMap_four {α : Type*} (l : List α) (f : α → List ℕ)
    (h4 : ∀ a ∈ l, (f a).length = 4) (k off : ℕ) (hk : k < l.length) (hoff : off < 4) :
    (l.flatMap f).getD (4 * k + off) 0 = (f l[k]).getD off 0 := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    rw [List.flatMap_cons]
    have hx4 : (f x).length = 4 := h4 x (by simp)
    cases k with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      rw [getD_append_lt (by omega)]
    | succ k' =>
      have hk' : k' < xs.length := by simpa using hk
      have hidx : (f x).length ≤ 4 * (k' + 1) + off := by omega
      rw [getD_append_ge hidx, hx4]
      have hsub : 4 * (k' + 1) + off - 4 = 4 * k' + off := by omega
      rw [hsub]
      exact ih (fun a ha => h4 a (by simp [ha])) k' hk'

lemma mrssSlotVec_length (N m : ℕ) (ps : List (ℕ × ℕ)) (i v : ℕ) :
    (mrssSlotVec N m ps i v).length = m + ps.length + 4 * ps.length := by
  unfold mrssSlotVec
  simp only [List.length_append, List.length_map, List.length_range, List.length_flatMap]
  have h4 : (ps.map fun pq =>
      [if decide (i = pq.1) then v else 0,
       if decide (i = pq.1) then N - v else 0,
       if decide (i = pq.2) then v else 0,
       if decide (i = pq.2) then N - v else 0].length).sum = 4 * ps.length := by
    have heq : (ps.map fun pq =>
        [if decide (i = pq.1) then v else 0,
         if decide (i = pq.1) then N - v else 0,
         if decide (i = pq.2) then v else 0,
         if decide (i = pq.2) then N - v else 0].length) =
        List.replicate ps.length 4 :=
      List.ext_getElem (by simp) fun n hn _ => by simp
    rw [heq, List.sum_replicate, smul_eq_mul, mul_comm]
  rw [h4]

lemma mrssEdgeVec_length (N m : ℕ) (ps : List (ℕ × ℕ)) (pIdx a b : ℕ) :
    (mrssEdgeVec N m ps pIdx a b).length = m + ps.length + 4 * ps.length := by
  unfold mrssEdgeVec
  simp only [List.length_append, List.length_map, List.length_range, List.length_flatMap]
  have h4 : ((List.range ps.length).map fun q =>
      (if decide (q = pIdx) then [N - a, a, N - b, b] else [0, 0, 0, 0]).length).sum =
      4 * ps.length := by
    have heq : ((List.range ps.length).map fun q =>
        (if decide (q = pIdx) then [N - a, a, N - b, b] else [0, 0, 0, 0]).length) =
        List.replicate ps.length 4 :=
      List.ext_getElem (by simp) fun n hn _ => by
        simp only [List.getElem_map, List.getElem_replicate]
        split_ifs <;> rfl
    rw [heq, List.sum_replicate, smul_eq_mul, mul_comm]
  rw [h4]

lemma mrssSlotVec_getD_sel {N m : ℕ} {ps : List (ℕ × ℕ)} {i v c : ℕ}
    (hi : i < m) (hc : c < m + ps.length) :
    (mrssSlotVec N m ps i v).getD c 0 = if c = i then 1 else 0 := by
  unfold mrssSlotVec
  have hl1 : ((List.range m).map fun c => if decide (c = i) then 1 else 0).length = m := by
    simp only [List.length_map, List.length_range]
  have hlen12 : ((List.range m).map (fun c => if decide (c = i) then 1 else 0) ++
      (List.range ps.length).map (fun _ => 0)).length = m + ps.length := by
    simp only [List.length_append, List.length_map, List.length_range]
  rw [getD_append_lt (by rw [hlen12]; exact hc)]
  by_cases hcm : c < m
  · rw [getD_append_lt (by rw [hl1]; exact hcm)]
    simp [List.getD_eq_getElem?_getD, hcm]
  · have hge : m ≤ c := Nat.le_of_not_lt hcm
    rw [getD_append_ge (by rw [hl1]; exact hge), hl1]
    have hsub : c - m < ps.length := by omega
    have hne : c ≠ i := by omega
    simp [List.getD_eq_getElem?_getD, hsub, hne]

lemma mrssSlotVec_getD_cons {N m : ℕ} {ps : List (ℕ × ℕ)} {i v pIdx off : ℕ}
    (hp : pIdx < ps.length) (hoff : off < 4) :
    let pq := ps.getD pIdx (0, 0)
    (mrssSlotVec N m ps i v).getD (m + ps.length + (4 * pIdx + off)) 0 =
      if off = 0 then (if i = pq.1 then v else 0)
      else if off = 1 then (if i = pq.1 then N - v else 0)
      else if off = 2 then (if i = pq.2 then v else 0)
      else (if i = pq.2 then N - v else 0) := by
  unfold mrssSlotVec
  have hlen12 : ((List.range m).map (fun c => if decide (c = i) then 1 else 0) ++
      (List.range ps.length).map (fun _ => 0)).length = m + ps.length := by
    simp
  rw [getD_append_ge (by rw [hlen12]; omega), hlen12, Nat.add_sub_cancel_left]
  rw [getD_flatMap_four ps _ (fun pq _ => by simp) pIdx off hp hoff]
  have hpq : ps[pIdx] = ps.getD pIdx (0, 0) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
  rw [hpq]
  interval_cases off <;> simp

lemma mrssEdgeVec_getD_sel {N m : ℕ} {ps : List (ℕ × ℕ)} {pIdx a b c : ℕ}
    (_hp : pIdx < ps.length) (hc : c < m + ps.length) :
    (mrssEdgeVec N m ps pIdx a b).getD c 0 = if c = m + pIdx then 1 else 0 := by
  unfold mrssEdgeVec
  have hl1 : ((List.range m).map fun _ : ℕ => (0 : ℕ)).length = m := by
    simp only [List.length_map, List.length_range]
  have hlen12 : ((List.range m).map (fun _ => 0) ++
      (List.range ps.length).map (fun q => if decide (q = pIdx) then 1 else 0)).length =
      m + ps.length := by simp only [List.length_append, List.length_map, List.length_range]
  rw [getD_append_lt (by rw [hlen12]; exact hc)]
  by_cases hcm : c < m
  · rw [getD_append_lt (by rw [hl1]; exact hcm)]
    have hne : c ≠ m + pIdx := by omega
    simp [List.getD_eq_getElem?_getD, hcm, hne]
  · have hge : m ≤ c := Nat.le_of_not_lt hcm
    rw [getD_append_ge (by rw [hl1]; exact hge), hl1]
    have hsub : c - m < ps.length := by omega
    simp [List.getD_eq_getElem?_getD, hsub]
    split_ifs with h1 h2 <;> try rfl
    · omega
    · omega

lemma mrssEdgeVec_getD_cons {N m : ℕ} {ps : List (ℕ × ℕ)} {pIdx a b q off : ℕ}
    (hq : q < ps.length) (hoff : off < 4) :
    (mrssEdgeVec N m ps pIdx a b).getD (m + ps.length + (4 * q + off)) 0 =
      if q = pIdx then
        (if off = 0 then N - a else if off = 1 then a else if off = 2 then N - b else b)
      else 0 := by
  unfold mrssEdgeVec
  have hlen12 : ((List.range m).map (fun _ => 0) ++
      (List.range ps.length).map (fun q => if decide (q = pIdx) then 1 else 0)).length =
      m + ps.length := by simp
  rw [getD_append_ge (by rw [hlen12]; omega), hlen12, Nat.add_sub_cancel_left]
  rw [getD_flatMap_four (List.range ps.length) _
    (fun q _ => by split_ifs <;> rfl)
    q off (by rw [List.length_range]; exact hq) hoff]
  simp only [List.getElem_range]
  by_cases hqp : q = pIdx
  · subst hqp; simp only [ite_true]; interval_cases off <;> simp
  · simp only [decide_eq_true_eq, List.getD_eq_getElem?_getD, hqp, ↓reduceIte]
    interval_cases off <;> rfl

end ReductionDef

/-! ### Part 3: Combinatorial Correctness of `cliqueToMRSS` -/

section Correctness

private lemma mem_mrssVecs_iff {G : Cslib.Complexity.Graph} {m : ℕ} {vec : List ℕ} :
    vec ∈ mrssVecs G m ↔
      (∃ i v, i < m ∧ v < G.distinctVertices.length ∧
        vec = mrssSlotVec G.distinctVertices.length m (mrssPairs m) i v) ∨
      (∃ pIdx a b, pIdx < (mrssPairs m).length ∧
        a < G.distinctVertices.length ∧ b < G.distinctVertices.length ∧
        a ≠ b ∧ G.toSimpleGraph.Adj (G.distinctVertices.getD a 0)
          (G.distinctVertices.getD b 0) ∧
        vec = mrssEdgeVec G.distinctVertices.length m (mrssPairs m) pIdx a b) := by
  unfold mrssVecs
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (⟨i, hi, v, hv, rfl⟩ | ⟨pIdx, hp, a, ha, b, ⟨hb, hne, hadj⟩, rfl⟩)
    · exact Or.inl ⟨i, v, hi, hv, rfl⟩
    · exact Or.inr ⟨pIdx, a, b, hp, ha, hb, hne,
        (Graph.adjBool_eq_true_iff _ _ _).mp hadj, rfl⟩
  · rintro (⟨i, v, hi, hv, rfl⟩ | ⟨pIdx, a, b, hp, ha, hb, hne, hadj, rfl⟩)
    · exact Or.inl ⟨i, hi, v, hv, rfl⟩
    · exact Or.inr ⟨pIdx, hp, a, ha, b, ⟨hb, hne,
        (Graph.adjBool_eq_true_iff _ _ _).mpr hadj⟩, rfl⟩

private lemma mrssVecs_length_eq {G : Cslib.Complexity.Graph} {m : ℕ} {vec : List ℕ}
    (hmem : vec ∈ mrssVecs G m) :
    vec.length = (mrssTarget m G.distinctVertices.length (mrssPairs m).length).length := by
  rw [mrssTarget_length]
  rcases mem_mrssVecs_iff.mp hmem with ⟨i, v, _, _, rfl⟩ | ⟨pIdx, a, b, _, _, _, _, _, rfl⟩
  · exact mrssSlotVec_length _ _ _ _ _
  · exact mrssEdgeVec_length _ _ _ _ _ _

theorem cliqueToMRSSMain_mem_iff {G : Cslib.Complexity.Graph} {m : ℕ} :
    cliqueToMRSSMain G m ∈ MRSS ↔ (⟨G, m⟩ : CliqueInstance) ∈ Clique := by
  classical
  let dv := G.distinctVertices
  let N := dv.length
  let ps := mrssPairs m
  let P := ps.length
  have hlen_ok : ∀ s ∈ (cliqueToMRSSMain G m).vecs,
      s.length = (cliqueToMRSSMain G m).target.length := fun s hs => mrssVecs_length_eq hs
  constructor
  · rintro ⟨_, I, hIcard, hIcov⟩
    dsimp only [cliqueToMRSSMain] at I hIcard hIcov
    have hsum_sel : ∑ i ∈ I, ∑ c ∈ Finset.range (m + P),
        ((mrssVecs G m).getD i.val []).getD c 0 = I.card := by
      trans ∑ i ∈ I, 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hi_mem : (mrssVecs G m).getD i.val [] ∈ mrssVecs G m := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt,
            Option.getD_some, List.getElem_mem]
        rcases mem_mrssVecs_iff.mp hi_mem with
          ⟨slot, v, hslot, _, hveq⟩ | ⟨pIdx, a, b, hp, _, _, _, _, hveq⟩
        · rw [hveq]
          trans (∑ c ∈ Finset.range (m + P), if c = slot then 1 else 0)
          · refine Finset.sum_congr rfl fun c hc => ?_
            exact mrssSlotVec_getD_sel hslot (Finset.mem_range.mp hc)
          · have hmem_slot : slot ∈ Finset.range (m + P) :=
              Finset.mem_range.mpr (Nat.lt_add_right P hslot)
            simp [hmem_slot]
        · rw [hveq]
          trans (∑ c ∈ Finset.range (m + P), if c = m + pIdx then 1 else 0)
          · refine Finset.sum_congr rfl fun c hc => ?_
            exact mrssEdgeVec_getD_sel hp (Finset.mem_range.mp hc)
          · have hp' : pIdx < P := hp
            have hmem_p : m + pIdx ∈ Finset.range (m + P) :=
              Finset.mem_range.mpr (by omega)
            simp [hmem_p]
      · simp
    have hcov_sel : ∀ c ∈ Finset.range (m + P),
        1 ≤ ∑ i ∈ I, ((mrssVecs G m).getD i.val []).getD c 0 := by
      intro c hc
      have hct : c < (mrssTarget m N P).length := by
        rw [mrssTarget_length]
        exact (Finset.mem_range.mp hc).trans_le (Nat.le_add_right _ _)
      have h1 := hIcov c hct
      rwa [mrssTarget_getD_sel (Finset.mem_range.mp hc)] at h1
    have hle_sum : ∑ c ∈ Finset.range (m + P),
        ∑ i ∈ I, ((mrssVecs G m).getD i.val []).getD c 0 ≤ m + P := by
      rw [Finset.sum_comm, hsum_sel]
      exact hIcard
    have heq_sel : ∀ c ∈ Finset.range (m + P),
        ∑ i ∈ I, ((mrssVecs G m).getD i.val []).getD c 0 = 1 := by
      intro c hc
      by_contra hne
      have hgt : 2 ≤ ∑ i ∈ I, ((mrssVecs G m).getD i.val []).getD c 0 := by
        have := hcov_sel c hc; omega
      have hge := Finset.sum_le_sum (s := Finset.range (m + P))
        (f := fun d => if d = c then 2 else 1)
        (g := fun d => ∑ i ∈ I, ((mrssVecs G m).getD i.val []).getD d 0) fun d hd => by
          split_ifs with hdc
          · subst hdc; exact hgt
          · exact hcov_sel d hd
      have hsum_f : ∑ d ∈ Finset.range (m + P), (if d = c then 2 else 1) = m + P + 1 := by
        have hsplit : (fun d => if d = c then 2 else 1) =
            fun d => 1 + if d = c then 1 else 0 := by funext d; split_ifs <;> omega
        rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
          mul_one, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h => absurd hc h)]
      omega
    have hex_uniq : ∀ c < m + P, ∃ idx ∈ I,
        0 < ((mrssVecs G m).getD idx.val []).getD c 0 ∧
        ∀ j ∈ I, j ≠ idx → ((mrssVecs G m).getD j.val []).getD c 0 = 0 := by
      intro c hc
      have hs1 := heq_sel c (Finset.mem_range.mpr hc)
      obtain ⟨idx, hidx, hpos⟩ : ∃ idx ∈ I, 0 < ((mrssVecs G m).getD idx.val []).getD c 0 := by
        by_contra hnone
        push Not at hnone
        have hz : ∀ j ∈ I, ((mrssVecs G m).getD j.val []).getD c 0 = 0 := fun j hj =>
          Nat.le_zero.mp (hnone j hj)
        rw [Finset.sum_eq_zero hz] at hs1
        omega
      refine ⟨idx, hidx, hpos, fun j hj hne => ?_⟩
      by_contra hj0
      have hj1 : 1 ≤ ((mrssVecs G m).getD j.val []).getD c 0 := Nat.pos_of_ne_zero hj0
      have hle2 : ((mrssVecs G m).getD idx.val []).getD c 0 +
          ((mrssVecs G m).getD j.val []).getD c 0 ≤
          ∑ x ∈ I, ((mrssVecs G m).getD x.val []).getD c 0 := by
        have hsub : {idx, j} ⊆ I := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hidx
          · rw [Finset.mem_singleton.mp hx]; exact hj
        calc ((mrssVecs G m).getD idx.val []).getD c 0 +
              ((mrssVecs G m).getD j.val []).getD c 0
            = ∑ x ∈ ({idx, j} : Finset _), ((mrssVecs G m).getD x.val []).getD c 0 := by
                rw [Finset.sum_pair hne.symm]
          _ ≤ ∑ x ∈ I, ((mrssVecs G m).getD x.val []).getD c 0 :=
                Finset.sum_le_sum_of_subset hsub
      omega
    have hslot_choice : ∀ i < m, ∃ (idx : Fin (mrssVecs G m).length) (v : ℕ),
        idx ∈ I ∧ v < N ∧ (mrssVecs G m).getD idx.val [] = mrssSlotVec N m ps i v ∧
        ∀ j ∈ I, j ≠ idx → ((mrssVecs G m).getD j.val []).getD i 0 = 0 := by
      intro i hi
      obtain ⟨idx, hidx, hpos, huniq⟩ := hex_uniq i (Nat.lt_add_right P hi)
      have hmem : (mrssVecs G m).getD idx.val [] ∈ mrssVecs G m := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem idx.isLt,
          Option.getD_some, List.getElem_mem]
      rcases mem_mrssVecs_iff.mp hmem with
        ⟨s, v, hs, hv, hveq⟩ | ⟨pIdx, a, b, hp, _, _, _, _, hveq⟩
      · have hsi : s = i := by
          rw [hveq, mrssSlotVec_getD_sel hs (Nat.lt_add_right ps.length hi)] at hpos
          split_ifs at hpos with heq
          · exact heq.symm
          · omega
        subst hsi
        exact ⟨idx, v, hidx, hv, hveq, huniq⟩
      · rw [hveq, mrssEdgeVec_getD_sel hp (Nat.lt_add_right ps.length hi)] at hpos
        split_ifs at hpos with heq <;> omega
    have hedge_choice : ∀ pIdx < P, ∃ (idx : Fin (mrssVecs G m).length) (a b : ℕ),
        idx ∈ I ∧ a < N ∧ b < N ∧ a ≠ b ∧
        G.toSimpleGraph.Adj (dv.getD a 0) (dv.getD b 0) ∧
        (mrssVecs G m).getD idx.val [] = mrssEdgeVec N m ps pIdx a b ∧
        ∀ j ∈ I, j ≠ idx → ((mrssVecs G m).getD j.val []).getD (m + pIdx) 0 = 0 := by
      intro pIdx hp
      have hp' : pIdx < P := hp
      obtain ⟨idx, hidx, hpos, huniq⟩ := hex_uniq (m + pIdx) (by omega)
      have hmem : (mrssVecs G m).getD idx.val [] ∈ mrssVecs G m := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem idx.isLt,
          Option.getD_some, List.getElem_mem]
      rcases mem_mrssVecs_iff.mp hmem with
        ⟨s, v, hs, _, hveq⟩ | ⟨q, a, b, hq, ha, hb, hne, hadj, hveq⟩
      · have hp_ps : pIdx < ps.length := hp
        rw [hveq, mrssSlotVec_getD_sel hs (Nat.add_lt_add_left hp_ps m)] at hpos
        split_ifs at hpos with heq <;> omega
      · have hp_ps : pIdx < ps.length := hp
        have hqp : q = pIdx := by
          rw [hveq, mrssEdgeVec_getD_sel hq (Nat.add_lt_add_left hp_ps m)] at hpos
          split_ifs at hpos with heq <;> omega
        subst hqp
        exact ⟨idx, a, b, hidx, ha, hb, hne, hadj, hveq, huniq⟩
    let idxSlot (i : Fin m) := Classical.choose (hslot_choice i.val i.isLt)
    let vSlot (i : Fin m) := Classical.choose (Classical.choose_spec (hslot_choice i.val i.isLt))
    have hvSlot_spec (i : Fin m) :=
      Classical.choose_spec (Classical.choose_spec (hslot_choice i.val i.isLt))
    have hpair_adj : ∀ pIdx < P, ∀ h1 : (ps.getD pIdx (0, 0)).1 < m,
        ∀ h2 : (ps.getD pIdx (0, 0)).2 < m,
          vSlot ⟨(ps.getD pIdx (0, 0)).1, h1⟩ ≠ vSlot ⟨(ps.getD pIdx (0, 0)).2, h2⟩ ∧
          G.toSimpleGraph.Adj (dv.getD (vSlot ⟨(ps.getD pIdx (0, 0)).1, h1⟩) 0)
            (dv.getD (vSlot ⟨(ps.getD pIdx (0, 0)).2, h2⟩) 0) := by
      intro pIdx hp h1 h2
      obtain ⟨idxE, a, b, hidxE, _, _, hab, hadj, hEeq, hEuniq⟩ := hedge_choice pIdx hp
      let p1 := (ps.getD pIdx (0, 0)).1
      let p2 := (ps.getD pIdx (0, 0)).2
      have hpi := hvSlot_spec ⟨p1, h1⟩
      have hpj := hvSlot_spec ⟨p2, h2⟩
      have hp_ps : pIdx < ps.length := hp
      have hne_pi_E : idxSlot ⟨p1, h1⟩ ≠ idxE := by
        intro heq
        have hv1 : ((mrssVecs G m).getD (idxSlot ⟨p1, h1⟩).val []).getD p1 0 = 1 := by
          rw [hpi.2.2.1, mrssSlotVec_getD_sel h1 (Nat.lt_add_right ps.length h1)]
          simp
        rw [heq, hEeq, mrssEdgeVec_getD_sel hp_ps (Nat.lt_add_right ps.length h1)] at hv1
        split_ifs at hv1 with hc; omega
      have hne_pj_E : idxSlot ⟨p2, h2⟩ ≠ idxE := by
        intro heq
        have hv1 : ((mrssVecs G m).getD (idxSlot ⟨p2, h2⟩).val []).getD p2 0 = 1 := by
          rw [hpj.2.2.1, mrssSlotVec_getD_sel h2 (Nat.lt_add_right ps.length h2)]
          simp
        rw [heq, hEeq, mrssEdgeVec_getD_sel hp_ps (Nat.lt_add_right ps.length h2)] at hv1
        split_ifs at hv1 with hc; omega
      have hsum_red : ∀ off < 4, ∀ idx₀ idx₁ : Fin (mrssVecs G m).length,
          idx₀ ∈ I → idx₁ ∈ I → idx₀ ≠ idx₁ →
          (∀ j ∈ I, j ≠ idx₀ → j ≠ idx₁ →
            ((mrssVecs G m).getD j.val []).getD (m + P + (4 * pIdx + off)) 0 = 0) →
          ∑ j ∈ I, ((mrssVecs G m).getD j.val []).getD (m + P + (4 * pIdx + off)) 0 =
            ((mrssVecs G m).getD idx₀.val []).getD (m + P + (4 * pIdx + off)) 0 +
            ((mrssVecs G m).getD idx₁.val []).getD (m + P + (4 * pIdx + off)) 0 := by
        intro off _ idx₀ idx₁ h0 h1' hne hzero
        have hsub : {idx₀, idx₁} ⊆ I := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
          · exact h0
          · rw [Finset.mem_singleton.mp hz]; exact h1'
        rw [← Finset.sum_subset hsub (fun z hz hzn => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzn
          exact hzero z hz hzn.1 hzn.2)]
        exact Finset.sum_pair hne
      have hzero_first : ∀ off < 2, ∀ j ∈ I, j ≠ idxSlot ⟨p1, h1⟩ → j ≠ idxE →
          ((mrssVecs G m).getD j.val []).getD (m + P + (4 * pIdx + off)) 0 = 0 := by
        intro off hoff j hj hjn1 hjnE
        have hjmem : (mrssVecs G m).getD j.val [] ∈ mrssVecs G m := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt,
            Option.getD_some, List.getElem_mem]
        rcases mem_mrssVecs_iff.mp hjmem with
          ⟨s, v, hs, _, hveq⟩ | ⟨q, a', b', hq, _, _, _, _, hveq⟩
        · have hsne1 : s ≠ p1 := by
            intro hseq; subst hseq
            have h0 := hpi.2.2.2 j hj hjn1
            rw [hveq, mrssSlotVec_getD_sel hs (Nat.lt_add_right ps.length hs)] at h0
            simp at h0
          rw [hveq, mrssSlotVec_getD_cons hp_ps (by omega)]
          have hsne1' : s ≠ (ps[pIdx]?.getD (0, 0)).1 := by
            simpa only [p1, List.getD_eq_getElem?_getD] using hsne1
          interval_cases off <;> simp [hsne1']
        · have hqne : q ≠ pIdx := by
            intro hqeq; subst hqeq
            have h0 := hEuniq j hj hjnE
            rw [hveq, mrssEdgeVec_getD_sel hq (Nat.add_lt_add_left hp_ps m)] at h0
            simp at h0
          rw [hveq, mrssEdgeVec_getD_cons hp_ps (by omega)]
          simp [hqne.symm]
      have hzero_second : ∀ off, (off = 2 ∨ off = 3) → ∀ j ∈ I, j ≠ idxSlot ⟨p2, h2⟩ →
          j ≠ idxE →
          ((mrssVecs G m).getD j.val []).getD (m + P + (4 * pIdx + off)) 0 = 0 := by
        intro off hoff j hj hjn2 hjnE
        have hjmem : (mrssVecs G m).getD j.val [] ∈ mrssVecs G m := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt,
            Option.getD_some, List.getElem_mem]
        rcases mem_mrssVecs_iff.mp hjmem with
          ⟨s, v, hs, _, hveq⟩ | ⟨q, a', b', hq, _, _, _, _, hveq⟩
        · have hsne2 : s ≠ p2 := by
            intro hseq; subst hseq
            have h0 := hpj.2.2.2 j hj hjn2
            rw [hveq, mrssSlotVec_getD_sel hs (Nat.lt_add_right ps.length hs)] at h0
            simp at h0
          rw [hveq, mrssSlotVec_getD_cons hp_ps (by rcases hoff with rfl | rfl <;> omega)]
          have hsne2' : s ≠ (ps[pIdx]?.getD (0, 0)).2 := by
            simpa only [p2, List.getD_eq_getElem?_getD] using hsne2
          rcases hoff with rfl | rfl <;> simp [hsne2']
        · have hqne : q ≠ pIdx := by
            intro hqeq; subst hqeq
            have h0 := hEuniq j hj hjnE
            rw [hveq, mrssEdgeVec_getD_sel hq (Nat.add_lt_add_left hp_ps m)] at h0
            simp at h0
          rw [hveq, mrssEdgeVec_getD_cons hp_ps (by rcases hoff with rfl | rfl <;> omega)]
          simp [hqne.symm]
      have hcov_cons : ∀ off < 4, N ≤
          ∑ j ∈ I, ((mrssVecs G m).getD j.val []).getD (m + P + (4 * pIdx + off)) 0 := by
        intro off hoff
        have hp_lt : pIdx < P := hp
        have hlt_t : m + P + (4 * pIdx + off) < (mrssTarget m N P).length := by
          rw [mrssTarget_length]; omega
        have h0 := hIcov (m + P + (4 * pIdx + off)) hlt_t
        rwa [mrssTarget_getD_cons (P := P) (by omega)] at h0
      have hc0 : N ≤ vSlot ⟨p1, h1⟩ + (N - a) := by
        have htg := hcov_cons 0 (by omega)
        have heq0 := hsum_red 0 (by omega) (idxSlot ⟨p1, h1⟩) idxE hpi.1 hidxE hne_pi_E
          (fun j hj hjn1 hjnE => hzero_first 0 (by omega) j hj hjn1 hjnE)
        rw [heq0, hpi.2.2.1, hEeq, mrssSlotVec_getD_cons hp_ps (by omega),
          mrssEdgeVec_getD_cons hp_ps (by omega)] at htg
        simp only [p1, ↓reduceIte] at htg
        exact htg
      have hc1 : N ≤ (N - vSlot ⟨p1, h1⟩) + a := by
        have htg := hcov_cons 1 (by omega)
        have heq1 := hsum_red 1 (by omega) (idxSlot ⟨p1, h1⟩) idxE hpi.1 hidxE hne_pi_E
          (fun j hj hjn1 hjnE => hzero_first 1 (by omega) j hj hjn1 hjnE)
        rw [heq1, hpi.2.2.1, hEeq, mrssSlotVec_getD_cons hp_ps (by omega),
          mrssEdgeVec_getD_cons hp_ps (by omega)] at htg
        simp only [p1, ↓reduceIte, one_ne_zero] at htg
        exact htg
      have hc2 : N ≤ vSlot ⟨p2, h2⟩ + (N - b) := by
        have htg := hcov_cons 2 (by omega)
        have heq2 := hsum_red 2 (by omega) (idxSlot ⟨p2, h2⟩) idxE hpj.1 hidxE hne_pj_E
          (fun j hj hjn2 hjnE => hzero_second 2 (Or.inl rfl) j hj hjn2 hjnE)
        rw [heq2, hpj.2.2.1, hEeq, mrssSlotVec_getD_cons hp_ps (by omega),
          mrssEdgeVec_getD_cons hp_ps (by omega)] at htg
        simp only [p2, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] at htg
        exact htg
      have hc3 : N ≤ (N - vSlot ⟨p2, h2⟩) + b := by
        have htg := hcov_cons 3 (by omega)
        have heq3 := hsum_red 3 (by omega) (idxSlot ⟨p2, h2⟩) idxE hpj.1 hidxE hne_pj_E
          (fun j hj hjn2 hjnE => hzero_second 3 (Or.inr rfl) j hj hjn2 hjnE)
        rw [heq3, hpj.2.2.1, hEeq, mrssSlotVec_getD_cons hp_ps (by omega),
          mrssEdgeVec_getD_cons hp_ps (by omega)] at htg
        simp only [p2, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] at htg
        exact htg
      have hvi_lt : vSlot ⟨p1, h1⟩ < N := hpi.2.1
      have hvj_lt : vSlot ⟨p2, h2⟩ < N := hpj.2.1
      have hvia : vSlot ⟨p1, h1⟩ = a := by omega
      have hvjb : vSlot ⟨p2, h2⟩ = b := by omega
      change vSlot ⟨p1, h1⟩ ≠ vSlot ⟨p2, h2⟩ ∧
        G.toSimpleGraph.Adj (dv.getD (vSlot ⟨p1, h1⟩) 0) (dv.getD (vSlot ⟨p2, h2⟩) 0)
      rw [hvia, hvjb]
      exact ⟨hab, hadj⟩
    have hpair_ij : ∀ {i j : Fin m}, i.val < j.val →
        vSlot i ≠ vSlot j ∧
        G.toSimpleGraph.Adj (dv.getD (vSlot i) 0) (dv.getD (vSlot j) 0) := by
      intro i j hij_lt
      have hmem : (i.val, j.val) ∈ ps := mem_mrssPairs_iff.mpr ⟨i.isLt, j.isLt, hij_lt⟩
      obtain ⟨pIdx, hp, hpeq⟩ := List.mem_iff_getElem.mp hmem
      have hget : ps.getD pIdx (0, 0) = (i.val, j.val) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, hpeq]
      have h1 : (ps.getD pIdx (0, 0)).1 < m := by rw [hget]; exact i.isLt
      have h2 : (ps.getD pIdx (0, 0)).2 < m := by rw [hget]; exact j.isLt
      have hpa := hpair_adj pIdx hp h1 h2
      have hv1 : vSlot ⟨(ps.getD pIdx (0, 0)).1, h1⟩ = vSlot i :=
        congrArg vSlot (Fin.ext (congrArg Prod.fst hget))
      have hv2 : vSlot ⟨(ps.getD pIdx (0, 0)).2, h2⟩ = vSlot j :=
        congrArg vSlot (Fin.ext (congrArg Prod.snd hget))
      rw [hv1, hv2] at hpa
      exact hpa
    let vertFn : Fin m → ℕ := fun i => dv.getD (vSlot i) 0
    have hvert_inj : Function.Injective vertFn := by
      intro i j hij
      by_contra hne
      have hvne : vSlot i ≠ vSlot j := by
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hij_lt | hji_lt
        · exact (hpair_ij hij_lt).1
        · exact (hpair_ij hji_lt).1.symm
      have hnodup := Graph.nodup_distinctVertices G
      have hi_lt : vSlot i < dv.length := (hvSlot_spec i).2.1
      have hj_lt : vSlot j < dv.length := (hvSlot_spec j).2.1
      have heq_el : dv[vSlot i] = dv[vSlot j] := by
        simpa [vertFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt,
          List.getElem?_eq_getElem hj_lt] using hij
      exact hvne ((List.Nodup.getElem_inj_iff hnodup).mp heq_el)
    let S : Finset ℕ := Finset.univ.image vertFn
    refine mem_Clique_iff.mpr ⟨S, ?_, ?_, ?_⟩
    · intro u hu
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      have hi_lt : vSlot i < dv.length := (hvSlot_spec i).2.1
      have hmem : dv.getD (vSlot i) 0 ∈ dv := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
      exact Graph.mem_distinctVertices.mp hmem
    · intro u hu v hv huv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      have hne : i ≠ j := fun h => huv (congrArg vertFn h)
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hij_lt | hji_lt
      · exact (hpair_ij hij_lt).2
      · exact (hpair_ij hji_lt).2.symm
    · rw [Finset.card_image_of_injective _ hvert_inj, Finset.card_fin]
  · intro hcl
    obtain ⟨S, hS_mem, hS_cl, hS_card⟩ := mem_Clique_iff.mp hcl
    refine ⟨hlen_ok, ?_⟩
    have hcardS : S.card = m := hS_card
    have heqv : Fin m ≃ S := (finCongr hcardS.symm).trans S.equivFin.symm
    have hv_mem : ∀ i : Fin m, (heqv i).val ∈ dv := fun i =>
      Graph.mem_distinctVertices.mpr (hS_mem _ (heqv i).prop)
    have hv_idx : ∀ i : Fin m, ∃ v < N, dv.getD v 0 = (heqv i).val := fun i => by
      obtain ⟨v, hv, hveq⟩ := List.mem_iff_getElem.mp (hv_mem i)
      exact ⟨v, hv, by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv] using hveq⟩
    let vOf (i : Fin m) : ℕ := Classical.choose (hv_idx i)
    have hvOf_spec (i : Fin m) := Classical.choose_spec (hv_idx i)
    have hadj_ij : ∀ pIdx < P,
        let pq := ps.getD pIdx (0, 0)
        ∀ h1 : pq.1 < m, ∀ h2 : pq.2 < m,
          vOf ⟨pq.1, h1⟩ ≠ vOf ⟨pq.2, h2⟩ ∧
          G.toSimpleGraph.Adj (dv.getD (vOf ⟨pq.1, h1⟩) 0) (dv.getD (vOf ⟨pq.2, h2⟩) 0) := by
      intro pIdx hp pq h1 h2
      have hne_fin : (⟨pq.1, h1⟩ : Fin m) ≠ ⟨pq.2, h2⟩ := by
        have hlt : (ps.getD pIdx (0, 0)).1 < (ps.getD pIdx (0, 0)).2 :=
          (mem_mrssPairs_getD hp).2.2
        intro heq
        have hv : (ps.getD pIdx (0, 0)).1 = (ps.getD pIdx (0, 0)).2 := congrArg Fin.val heq
        omega
      have hne_el : (heqv ⟨pq.1, h1⟩).val ≠ (heqv ⟨pq.2, h2⟩).val := fun heq =>
        hne_fin (heqv.injective (Subtype.ext heq))
      have hne_v : vOf ⟨pq.1, h1⟩ ≠ vOf ⟨pq.2, h2⟩ := fun heq => by
        have hv1 := (hvOf_spec ⟨pq.1, h1⟩).2
        have hv2 := (hvOf_spec ⟨pq.2, h2⟩).2
        apply hne_el
        rw [← hv1, ← hv2]
        exact congrArg (fun k => dv.getD k 0) heq
      have hadj : G.toSimpleGraph.Adj (dv.getD (vOf ⟨pq.1, h1⟩) 0)
          (dv.getD (vOf ⟨pq.2, h2⟩) 0) := by
        rw [(hvOf_spec ⟨pq.1, h1⟩).2, (hvOf_spec ⟨pq.2, h2⟩).2]
        exact hS_cl (heqv ⟨pq.1, h1⟩).prop (heqv ⟨pq.2, h2⟩).prop hne_el
      exact ⟨hne_v, hadj⟩
    have hslot_idx : ∀ i : Fin m, ∃ idx : Fin (mrssVecs G m).length,
        (mrssVecs G m).getD idx.val [] = mrssSlotVec N m ps i.val (vOf i) := by
      intro i
      have hmem : mrssSlotVec N m ps i.val (vOf i) ∈ mrssVecs G m :=
        mem_mrssVecs_iff.mpr (Or.inl ⟨i.val, vOf i, i.isLt, (hvOf_spec i).1, rfl⟩)
      obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨⟨idx, hidx⟩, by
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx] using heq⟩
    have hedge_idx : ∀ pIdx : Fin P, ∃ idx : Fin (mrssVecs G m).length,
        let pq := ps.getD pIdx.val (0, 0)
        ∃ h1 : pq.1 < m, ∃ h2 : pq.2 < m,
          (mrssVecs G m).getD idx.val [] =
            mrssEdgeVec N m ps pIdx.val (vOf ⟨pq.1, h1⟩) (vOf ⟨pq.2, h2⟩) := by
      intro pIdx
      have hpq := mem_mrssPairs_getD pIdx.isLt
      have ha := hadj_ij pIdx.val pIdx.isLt hpq.1 hpq.2.1
      have hmem : mrssEdgeVec N m ps pIdx.val (vOf ⟨(ps.getD pIdx.val (0, 0)).1, hpq.1⟩)
          (vOf ⟨(ps.getD pIdx.val (0, 0)).2, hpq.2.1⟩) ∈ mrssVecs G m :=
        mem_mrssVecs_iff.mpr (Or.inr ⟨pIdx.val, _, _, pIdx.isLt,
          (hvOf_spec _).1, (hvOf_spec _).1, ha.1, ha.2, rfl⟩)
      obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨⟨idx, hidx⟩, hpq.1, hpq.2.1, by
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx] using heq⟩
    let sMap : Fin m ⊕ Fin P → Fin (mrssVecs G m).length
      | .inl i => Classical.choose (hslot_idx i)
      | .inr pIdx => Classical.choose (hedge_idx pIdx)
    let I : Finset (Fin (mrssVecs G m).length) := Finset.univ.image sMap
    dsimp only [cliqueToMRSSMain]
    refine ⟨I, ?_, ?_⟩
    · calc I.card ≤ (Finset.univ : Finset (Fin m ⊕ Fin P)).card := Finset.card_image_le
        _ = m + P := by simp
    · intro c hc
      rw [mrssTarget_length] at hc
      have hPs : ps.length = P := rfl
      by_cases hcs : c < m
      · have htg : (mrssTarget m N P).getD c 0 = 1 :=
          mrssTarget_getD_sel (Nat.lt_add_right P hcs)
        rw [htg]
        have hmem_I : sMap (Sum.inl ⟨c, hcs⟩) ∈ I :=
          Finset.mem_image_of_mem sMap (Finset.mem_univ (Sum.inl ⟨c, hcs⟩))
        have h1 : ((mrssVecs G m).getD (sMap (Sum.inl ⟨c, hcs⟩)).val []).getD c 0 = 1 := by
          dsimp only [sMap]
          rw [Classical.choose_spec (hslot_idx ⟨c, hcs⟩),
            mrssSlotVec_getD_sel hcs (Nat.lt_add_right ps.length hcs)]
          simp
        rw [← h1]
        exact Finset.single_le_sum (f := fun i : Fin (mrssVecs G m).length =>
          ((mrssVecs G m).getD i.val []).getD c 0) (fun _ _ => Nat.zero_le _) hmem_I
      · by_cases hcp : c < m + P
        · have htg : (mrssTarget m N P).getD c 0 = 1 := mrssTarget_getD_sel hcp
          rw [htg]
          let pIdx : Fin P := ⟨c - m, by dsimp only [P]; omega⟩
          have hmem_I : sMap (Sum.inr pIdx) ∈ I :=
            Finset.mem_image_of_mem sMap (Finset.mem_univ (Sum.inr pIdx))
          have hspec := Classical.choose_spec (hedge_idx pIdx)
          have h1 : ((mrssVecs G m).getD (sMap (Sum.inr pIdx)).val []).getD c 0 = 1 := by
            dsimp only [sMap]
            obtain ⟨_, _, heq⟩ := hspec
            rw [heq, mrssEdgeVec_getD_sel pIdx.isLt hcp]
            have hcmp : c = m + pIdx.val := by dsimp [pIdx]; omega
            simp [hcmp]
          rw [← h1]
          exact Finset.single_le_sum (f := fun i : Fin (mrssVecs G m).length =>
            ((mrssVecs G m).getD i.val []).getD c 0) (fun _ _ => Nat.zero_le _) hmem_I
        · have hk : c - (m + P) < 4 * P := by rw [hPs] at hc; omega
          have hck : c = m + P + (c - (m + P)) := by dsimp only [P] at *; omega
          rw [hck, mrssTarget_getD_cons hk]
          let pIdx : Fin P := ⟨(c - (m + P)) / 4, Nat.div_lt_of_lt_mul (by omega)⟩
          let off := (c - (m + P)) % 4
          have hdiv : c - (m + P) = 4 * pIdx.val + off := by
            dsimp only [pIdx, off]; omega
          have hoff : off < 4 := Nat.mod_lt _ (by decide)
          have hspec := Classical.choose_spec (hedge_idx pIdx)
          obtain ⟨h1, h2, hEeq⟩ := hspec
          let pq := ps.getD pIdx.val (0, 0)
          have hne_i : ∀ i : Fin m, sMap (.inl i) ≠ sMap (.inr pIdx) := by
            intro i heq
            have hv1 : ((mrssVecs G m).getD (sMap (.inl i)).val []).getD i.val 0 = 1 := by
              dsimp only [sMap]
              rw [Classical.choose_spec (hslot_idx i),
                mrssSlotVec_getD_sel i.isLt (Nat.lt_add_right ps.length i.isLt)]
              simp
            dsimp only [sMap] at heq hv1
            rw [heq, hEeq, mrssEdgeVec_getD_sel pIdx.isLt
              (Nat.lt_add_right ps.length i.isLt)] at hv1
            split_ifs at hv1 with hcmp; omega
          by_cases h01 : off < 2
          · let i1 : Fin m := ⟨pq.1, h1⟩
            have hsub : ({sMap (Sum.inl i1), sMap (Sum.inr pIdx)} :
                Finset (Fin (mrssVecs G m).length)) ⊆ I := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
              · exact Finset.mem_image_of_mem sMap (Finset.mem_univ (Sum.inl i1))
              · rw [Finset.mem_singleton.mp hz]
                exact Finset.mem_image_of_mem sMap (Finset.mem_univ (Sum.inr pIdx))
            have hsum_ge : N ≤ ((mrssVecs G m).getD (sMap (.inl i1)).val []).getD
                  (m + P + (4 * pIdx.val + off)) 0 +
                ((mrssVecs G m).getD (sMap (.inr pIdx)).val []).getD
                  (m + P + (4 * pIdx.val + off)) 0 := by
              dsimp only [sMap]
              rw [Classical.choose_spec (hslot_idx i1), hEeq,
                mrssSlotVec_getD_cons pIdx.isLt hoff, mrssEdgeVec_getD_cons pIdx.isLt hoff]
              have hvi_lt : vOf i1 < N := (hvOf_spec i1).1
              interval_cases off <;> simp [pq, i1] <;> omega
            calc N ≤ ((mrssVecs G m).getD (sMap (.inl i1)).val []).getD
                    (m + P + (4 * pIdx.val + off)) 0 +
                  ((mrssVecs G m).getD (sMap (.inr pIdx)).val []).getD
                    (m + P + (4 * pIdx.val + off)) 0 := hsum_ge
              _ = ∑ j ∈ ({sMap (.inl i1), sMap (.inr pIdx)} : Finset _),
                    ((mrssVecs G m).getD j.val []).getD (m + P + (4 * pIdx.val + off)) 0 := by
                    rw [Finset.sum_pair (hne_i i1)]
              _ ≤ ∑ j ∈ I,
                    ((mrssVecs G m).getD j.val []).getD (m + P + (4 * pIdx.val + off)) 0 :=
                    Finset.sum_le_sum_of_subset hsub
              _ = ∑ j ∈ I,
                    ((mrssVecs G m).getD j.val []).getD (m + P + (c - (m + P))) 0 := by
                    rw [← hdiv]
          · let i2 : Fin m := ⟨pq.2, h2⟩
            have hsub : ({sMap (Sum.inl i2), sMap (Sum.inr pIdx)} :
                Finset (Fin (mrssVecs G m).length)) ⊆ I := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
              · exact Finset.mem_image_of_mem sMap (Finset.mem_univ (Sum.inl i2))
              · rw [Finset.mem_singleton.mp hz]
                exact Finset.mem_image_of_mem sMap (Finset.mem_univ (Sum.inr pIdx))
            have hsum_ge : N ≤ ((mrssVecs G m).getD (sMap (.inl i2)).val []).getD
                  (m + P + (4 * pIdx.val + off)) 0 +
                ((mrssVecs G m).getD (sMap (.inr pIdx)).val []).getD
                  (m + P + (4 * pIdx.val + off)) 0 := by
              dsimp only [sMap]
              rw [Classical.choose_spec (hslot_idx i2), hEeq,
                mrssSlotVec_getD_cons pIdx.isLt hoff, mrssEdgeVec_getD_cons pIdx.isLt hoff]
              have hvj_lt : vOf i2 < N := (hvOf_spec i2).1
              interval_cases off <;> simp [pq, i2] <;> omega
            calc N ≤ ((mrssVecs G m).getD (sMap (.inl i2)).val []).getD
                    (m + P + (4 * pIdx.val + off)) 0 +
                  ((mrssVecs G m).getD (sMap (.inr pIdx)).val []).getD
                    (m + P + (4 * pIdx.val + off)) 0 := hsum_ge
              _ = ∑ j ∈ ({sMap (.inl i2), sMap (.inr pIdx)} : Finset _),
                    ((mrssVecs G m).getD j.val []).getD (m + P + (4 * pIdx.val + off)) 0 := by
                    rw [Finset.sum_pair (hne_i i2)]
              _ ≤ ∑ j ∈ I,
                    ((mrssVecs G m).getD j.val []).getD (m + P + (4 * pIdx.val + off)) 0 :=
                    Finset.sum_le_sum_of_subset hsub
              _ = ∑ j ∈ I,
                    ((mrssVecs G m).getD j.val []).getD (m + P + (c - (m + P))) 0 := by
                    rw [← hdiv]

theorem cliqueToMRSS_mem_iff (x : CliqueInstance) :
    x ∈ Clique ↔ cliqueToMRSS x ∈ MRSS := by
  let N₀ := x.graph.distinctVertices.length
  let m := min (N₀ + 2) x.m
  have hdef : cliqueToMRSS x =
      if decide (m = 0) then mrssYesInstance
      else if decide (N₀ < m) then mrssNoInstance
      else if decide (m = 1) then mrssYesInstance
      else cliqueToMRSSMain x.graph m := rfl
  rw [hdef]
  split_ifs with h0 hN h1
  · have hx0 : x.m = 0 := by simp only [decide_eq_true_eq] at h0; omega
    constructor
    · intro _; exact mrssYesInstance_mem
    · intro _; exact mem_Clique_iff.mpr ⟨∅, fun _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _), by simp [hx0]⟩
  · have hNm : N₀ < x.m := by simp only [decide_eq_true_eq] at hN; omega
    constructor
    · intro hcl
      exfalso
      obtain ⟨S, hS_mem, _, hS_card⟩ := mem_Clique_iff.mp hcl
      have hcard : S.card ≤ N₀ := by
        have hsub : S ⊆ x.graph.distinctVertices.toFinset := fun v hv =>
          List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr (hS_mem v hv))
        calc S.card ≤ x.graph.distinctVertices.toFinset.card := Finset.card_le_card hsub
          _ = x.graph.distinctVertices.length :=
            List.toFinset_card_of_nodup (Graph.nodup_distinctVertices _)
      rw [hS_card] at hcard; omega
    · intro hno; exact absurd hno mrssNoInstance_not_mem
  · have hm1 : m = 1 := by simp only [decide_eq_true_eq] at h1; exact h1
    have hN0_ge : 1 ≤ N₀ := by simp only [decide_eq_true_eq, not_lt] at hN; omega
    have hx1 : x.m = 1 := by omega
    constructor
    · intro _; exact mrssYesInstance_mem
    · intro _
      have hne : x.graph.distinctVertices ≠ [] := by
        intro hnil; dsimp only [N₀] at hN0_ge; rw [hnil, List.length_nil] at hN0_ge; omega
      obtain ⟨v0, hv0⟩ := List.exists_mem_of_ne_nil _ hne
      exact mem_Clique_iff.mpr ⟨{v0},
        fun v hv => by rw [Finset.mem_singleton.mp hv]; exact Graph.mem_distinctVertices.mp hv0,
        fun a ha b hb hab => by
          rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab; exact (hab rfl).elim,
        by simp [hx1]⟩
  · have hxm : x.m = m := by
      simp only [decide_eq_true_eq, not_lt] at h0 hN h1
      omega
    rw [cliqueToMRSSMain_mem_iff, ← hxm]

theorem cliqueToMRSS_param_le (x : CliqueInstance) :
    (cliqueToMRSS x).target.length + (cliqueToMRSS x).k' ≤ 6 * x.m ^ 2 + 2 * x.m := by
  let N₀ := x.graph.distinctVertices.length
  let m := min (N₀ + 2) x.m
  have hdef : cliqueToMRSS x =
      if decide (m = 0) then mrssYesInstance
      else if decide (N₀ < m) then mrssNoInstance
      else if decide (m = 1) then mrssYesInstance
      else cliqueToMRSSMain x.graph m := rfl
  rw [hdef]
  split_ifs with h0 hN h1
  · simp [mrssYesInstance]
  · have hm_pos : 1 ≤ x.m := by simp only [decide_eq_true_eq] at h0; omega
    simp only [mrssNoInstance, List.length_cons, List.length_nil, Nat.add_zero]
    nlinarith
  · have hm_pos : 1 ≤ x.m := by simp only [decide_eq_true_eq] at h0; omega
    simp [mrssYesInstance]
  · dsimp only [cliqueToMRSSMain]
    rw [mrssTarget_length]
    have hP := mrssPairs_length_le m
    have hm_le : m ≤ x.m := min_le_right _ _
    have hP_le : (mrssPairs m).length ≤ x.m ^ 2 := by nlinarith
    omega

end Correctness

/-! ### Part 4: Polynomial-Time Computability and `MRSS_wHard` -/

section PolyTime

private lemma poly_list4 {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f₁ f₂ f₃ f₄ : α → β} (h₁ : ComputableInPolyTime f₁ encA encB)
    (h₂ : ComputableInPolyTime f₂ encA encB) (h₃ : ComputableInPolyTime f₃ encA encB)
    (h₄ : ComputableInPolyTime f₄ encA encB) :
    ComputableInPolyTime (fun x => [f₁ x, f₂ x, f₃ x, f₄ x]) encA (encList encB) :=
  (cons encB).comp (h₁.prod ((cons encB).comp (h₂.prod
    ((cons encB).comp (h₃.prod ((cons encB).comp (h₄.prod (const []))))))))

private lemma poly_append {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {f g : γ → List α}
    (hf : ComputableInPolyTime f encIn (encList encA))
    (hg : ComputableInPolyTime g encIn (encList encA)) :
    ComputableInPolyTime (fun x => f x ++ g x) encIn (encList encA) :=
  (listAppend encA).comp (hf.prod hg)

private lemma computableInPolyTime_mrssPairs :
    ComputableInPolyTime mrssPairs encUnary (encList (encPair encUnary encUnary)) := by
  unfold mrssPairs
  refine flatMapWithInput range ?_
  have hm := fst encUnary encUnary
  have hi := snd encUnary encUnary
  refine mapWithInput (filterWithInput (range.comp hm) ?_) ?_
  · have hi' := hi.comp (fst (encPair encUnary encUnary) encUnary)
    have hj' := snd (encPair encUnary encUnary) encUnary
    exact unary_lt' hi' hj'
  · have hi' := hi.comp (fst (encPair encUnary encUnary) encUnary)
    have hj' := snd (encPair encUnary encUnary) encUnary
    exact hi'.prod hj'

private lemma computableInPolyTime_mrssTarget :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => mrssTarget p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList encUnary) := by
  let encQ := encPair (encPair encUnary encUnary) encUnary
  have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encQ encUnary :=
    (fst encUnary encUnary).comp (fst _ _)
  have hN : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encQ encUnary :=
    (snd encUnary encUnary).comp (fst _ _)
  have hP : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encQ encUnary := snd _ _
  have hp1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ =>
      (List.range (p.1.1 + p.2)).map fun _ => 1) encQ (encList encUnary) :=
    mapWithInput (range.comp (unary_add' hm hP)) (const 1)
  have hp2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ =>
      (List.range (4 * p.2)).map fun _ => p.1.2) encQ (encList encUnary) :=
    mapWithInput (range.comp (unary_mul' (const 4) hP)) (hN.comp (fst encQ encUnary))
  unfold mrssTarget
  exact poly_append hp1 hp2

private lemma computableInPolyTime_mrssSlotVec :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
        mrssSlotVec p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encUnary encUnary) (encList (encPair encUnary encUnary)))
        (encPair encUnary encUnary))
      (encList encUnary) := by
  let encA := encPair (encPair encUnary encUnary) (encList (encPair encUnary encUnary))
  let encB := encPair encUnary encUnary
  let encQ := encPair encA encB
  have hN : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) => p.1.1.1)
      encQ encUnary := (fst encUnary encUnary).comp ((fst _ _).comp (fst _ _))
  have hm : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) => p.1.1.2)
      encQ encUnary := (snd encUnary encUnary).comp ((fst _ _).comp (fst _ _))
  have hps : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) => p.1.2)
      encQ (encList (encPair encUnary encUnary)) := (snd _ _).comp (fst _ _)
  have hi : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) => p.2.1)
      encQ encUnary := (fst encUnary encUnary).comp (snd _ _)
  have hv : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) => p.2.2)
      encQ encUnary := (snd encUnary encUnary).comp (snd _ _)
  have hp1 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
      (List.range p.1.1.2).map fun c => if decide (c = p.2.1) then 1 else 0)
      encQ (encList encUnary) := by
    refine mapWithInput (range.comp hm) ?_
    exact ite' (decide_eq' (snd encQ encUnary) (hi.comp (fst encQ encUnary))) (const 1) (const 0)
  have hp2 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
      (List.range p.1.2.length).map fun _ => 0)
      encQ (encList encUnary) :=
    mapWithInput (range.comp ((length_list (encPair encUnary encUnary)).comp hps)) (const 0)
  have hp3 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
      p.1.2.flatMap fun pq =>
        [if decide (p.2.1 = pq.1) then p.2.2 else 0,
         if decide (p.2.1 = pq.1) then p.1.1.1 - p.2.2 else 0,
         if decide (p.2.1 = pq.2) then p.2.2 else 0,
         if decide (p.2.1 = pq.2) then p.1.1.1 - p.2.2 else 0])
      encQ (encList encUnary) := by
    refine flatMapWithInput hps ?_
    have hq := fst encQ (encPair encUnary encUnary)
    have hpq := snd encQ (encPair encUnary encUnary)
    have hi' := hi.comp hq
    have hv' := hv.comp hq
    have hN' := hN.comp hq
    have hsub := unary_sub' hN' hv'
    exact poly_list4
      (ite' (decide_eq' hi' hpq.fst') hv' (const 0))
      (ite' (decide_eq' hi' hpq.fst') hsub (const 0))
      (ite' (decide_eq' hi' hpq.snd') hv' (const 0))
      (ite' (decide_eq' hi' hpq.snd') hsub (const 0))
  unfold mrssSlotVec
  exact poly_append (poly_append hp1 hp2) hp3

private lemma computableInPolyTime_mrssEdgeVec :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) =>
        mrssEdgeVec p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair (encPair encUnary encUnary) (encList (encPair encUnary encUnary)))
        (encPair encUnary (encPair encUnary encUnary)))
      (encList encUnary) := by
  let encA := encPair (encPair encUnary encUnary) (encList (encPair encUnary encUnary))
  let encB := encPair encUnary (encPair encUnary encUnary)
  let encQ := encPair encA encB
  have hN : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) => p.1.1.1)
      encQ encUnary := (fst encUnary encUnary).comp ((fst _ _).comp (fst _ _))
  have hm : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) => p.1.1.2)
      encQ encUnary := (snd encUnary encUnary).comp ((fst _ _).comp (fst _ _))
  have hps : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) => p.1.2)
      encQ (encList (encPair encUnary encUnary)) := (snd _ _).comp (fst _ _)
  have hpIdx : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) => p.2.1)
      encQ encUnary := (fst encUnary (encPair encUnary encUnary)).comp (snd _ _)
  have ha : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) => p.2.2.1)
      encQ encUnary := (fst encUnary encUnary).comp ((snd _ _).comp (snd _ _))
  have hb : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) => p.2.2.2)
      encQ encUnary := (snd encUnary encUnary).comp ((snd _ _).comp (snd _ _))
  have hp1 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) =>
      (List.range p.1.1.2).map fun _ => 0) encQ (encList encUnary) :=
    mapWithInput (range.comp hm) (const 0)
  have hP := (length_list (encPair encUnary encUnary)).comp hps
  have hp2 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) =>
      (List.range p.1.2.length).map fun q => if decide (q = p.2.1) then 1 else 0)
      encQ (encList encUnary) :=
    mapWithInput (range.comp hP)
      (ite' (decide_eq' (snd encQ encUnary) (hpIdx.comp (fst encQ encUnary))) (const 1) (const 0))
  have hp3 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) =>
      (List.range p.1.2.length).flatMap fun q =>
        if decide (q = p.2.1) then [p.1.1.1 - p.2.2.1, p.2.2.1, p.1.1.1 - p.2.2.2, p.2.2.2]
        else [0, 0, 0, 0])
      encQ (encList encUnary) := by
    refine flatMapWithInput (range.comp hP) ?_
    have hq := fst encQ encUnary
    have hqu := snd encQ encUnary
    have hN' := hN.comp hq
    have ha' := ha.comp hq
    have hb' := hb.comp hq
    have hthen := poly_list4 (unary_sub' hN' ha') ha' (unary_sub' hN' hb') hb'
    exact ite' (decide_eq' hqu (hpIdx.comp hq)) hthen (const [0, 0, 0, 0])
  unfold mrssEdgeVec
  exact poly_append (poly_append hp1 hp2) hp3

private lemma computableInPolyTime_mrssVecs :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => mrssVecs p.1 p.2)
      (encPair encGraph encUnary) (encList (encList encUnary)) := by
  let encP := encPair encGraph encUnary
  have hG : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1) encP encGraph :=
    fst _ _
  have hm : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.2) encP encUnary :=
    snd _ _
  have hdv := Graph.computableInPolyTime_distinctVertices.comp hG
  have hN := (length_list encNat).comp hdv
  have hps := computableInPolyTime_mrssPairs.comp hm
  have hP := (length_list (encPair encUnary encUnary)).comp hps
  have hsv : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ =>
      (List.range p.2).flatMap fun i =>
        (List.range p.1.distinctVertices.length).map fun v =>
          mrssSlotVec p.1.distinctVertices.length p.2 (mrssPairs p.2) i v)
      encP (encList (encList encUnary)) := by
    refine flatMapWithInput (range.comp hm) ?_
    have hq1 := fst encP encUnary
    have hi1 := snd encP encUnary
    refine mapWithInput (range.comp (hN.comp hq1)) ?_
    have hq2 := fst (encPair encP encUnary) encUnary
    have hv2 := snd (encPair encP encUnary) encUnary
    have hp2 := hq1.comp hq2
    have hslotArgs := ((hN.comp hp2).prod (hm.comp hp2)).prod (hps.comp hp2)
    have res := computableInPolyTime_mrssSlotVec.comp (hslotArgs.prod ((hi1.comp hq2).prod hv2))
    simpa only [Function.comp_def] using res
  have hev : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ =>
      (List.range (mrssPairs p.2).length).flatMap fun pIdx =>
        (List.range p.1.distinctVertices.length).flatMap fun a =>
          ((List.range p.1.distinctVertices.length).filter fun b =>
            decide (a ≠ b) &&
              p.1.adjBool (p.1.distinctVertices.getD a 0) (p.1.distinctVertices.getD b 0)).map
            fun b => mrssEdgeVec p.1.distinctVertices.length p.2 (mrssPairs p.2) pIdx a b)
      encP (encList (encList encUnary)) := by
    refine flatMapWithInput (range.comp hP) ?_
    let encQ1 := encPair encP encUnary
    have hq1 := fst encP encUnary
    have hpIdx1 := snd encP encUnary
    refine flatMapWithInput (range.comp (hN.comp hq1)) ?_
    let encQ2 := encPair encQ1 encUnary
    have hq2 := fst encQ1 encUnary
    have ha2 := snd encQ1 encUnary
    refine mapWithInput (filterWithInput (range.comp (hN.comp (hq1.comp hq2))) ?_) ?_
    · have hq3 := fst encQ2 encUnary
      have hb3 := snd encQ2 encUnary
      have hp3 := hq1.comp (hq2.comp hq3)
      have ha3 := ha2.comp hq3
      have hdv3 := hdv.comp hp3
      have hua := listGetDWithInput hdv3 ha3 0
      have hub := listGetDWithInput hdv3 hb3 0
      have hadj := Graph.computableInPolyTime_adjBool_comp (hG.comp hp3) hua hub
      exact bool_and.comp ((decide_ne ha3 hb3).prod hadj)
    · have hq3 := fst encQ2 encUnary
      have hb3 := snd encQ2 encUnary
      have hp3 := hq1.comp (hq2.comp hq3)
      have hedgeArgs := ((hN.comp hp3).prod (hm.comp hp3)).prod (hps.comp hp3)
      have res := computableInPolyTime_mrssEdgeVec.comp
        (hedgeArgs.prod ((hpIdx1.comp (hq2.comp hq3)).prod ((ha2.comp hq3).prod hb3)))
      simpa only [Function.comp_def] using res
  unfold mrssVecs
  exact poly_append hsv hev

private lemma computableInPolyTime_cliqueToMRSSMain :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => cliqueToMRSSMain p.1 p.2)
      (encPair encGraph encUnary) encMRSSInstance := by
  let encP := encPair encGraph encUnary
  have hG : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1) encP encGraph :=
    fst _ _
  have hm : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.2) encP encUnary :=
    snd _ _
  have hN := (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hps := computableInPolyTime_mrssPairs.comp hm
  have hP := (length_list (encPair encUnary encUnary)).comp hps
  have hk' := unary_add' hm hP
  have htg := computableInPolyTime_mrssTarget.comp ((hm.prod hN).prod hP)
  have hvs := computableInPolyTime_mrssVecs
  unfold cliqueToMRSSMain
  exact encMRSSInstance_mk_polyTime hk' htg hvs

/-- Polynomial-time computability of `cliqueToMRSS`. -/
theorem computableInPolyTime_cliqueToMRSS :
    ComputableInPolyTime cliqueToMRSS encCliqueInstance encMRSSInstance := by
  have hN0 : ComputableInPolyTime (fun x : CliqueInstance =>
      x.graph.distinctVertices.length) encCliqueInstance encUnary :=
    (length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp (encCliqueInstance_graph_polyTime id'))
  have hm : ComputableInPolyTime (fun x : CliqueInstance =>
      min (x.graph.distinctVertices.length + 2) x.m) encCliqueInstance encUnary :=
    binary_min_unary' (unary_add' hN0 (const 2)) (encCliqueInstance_m_polyTime id')
  have hmain := computableInPolyTime_cliqueToMRSSMain.comp
    ((encCliqueInstance_graph_polyTime id').prod hm)
  unfold cliqueToMRSS
  exact ite' (decide_eq' hm (const 0)) (const mrssYesInstance)
    (ite' (unary_lt' hN0 hm) (const mrssNoInstance)
      (ite' (decide_eq' hm (const 1)) (const mrssYesInstance) hmain))

/-- Unary **Multidimensional Relaxed Subset Sum (MRSS)** (`main.tex:1256–1267`) is `W[1]`-hard
parameterized by `k + k'`, proved unconditionally via reduction from `Clique_wHard`. -/
theorem MRSS_wHard :
    WHard 1 encMRSSInstance (fun x => x.target.length + x.k') MRSS := by
  refine Clique_wHard.trans ?_
  exact FPTReducible.of_computableInPolyTime computableInPolyTime_cliqueToMRSS
    (h := fun k => 6 * k ^ 2 + 2 * k) cliqueToMRSS_param_le cliqueToMRSS_mem_iff

end PolyTime

end Papers.arxiv_2111_06267
