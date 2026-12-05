module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuya Sasaki, "Cost-constrained Minimal
   Steiner Tree Enumeration by Binary Decision Diagram", arXiv:2104.06696,
   https://arxiv.org/abs/2104.06696. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06696.Traversal
public import Papers.arxiv_2104_06696.Preprocessing
public import Papers.arxiv_2104_06696.SharpPHardness

import Cslib.Algorithms.Lean.MergeSort.MergeSort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Exact Correctness of Top-`k` BFS Traversal and Joint Non-Vacuity Witnesses

This module establishes exact semantic correctness of the Top-`k` BFS BDD traversal algorithm
(`main.tex:795`) from Yuya Sasaki, *Cost-constrained Minimal Steiner Tree Enumeration by Binary
Decision Diagram* (`arXiv:2104.06696`), composes Algorithm 1 (`constructFrontierBDD`), bottom-up
reduction (`reduceBDD`), and `topKTraversal` end to end, and provides a concrete non-degenerate
5-vertex weighted graph witness jointly inhabiting the main theorems.

## Main definitions

* `Papers.arxiv_2104_06696.assignCost`
* `Papers.arxiv_2104_06696.allBools`
* `Papers.arxiv_2104_06696.acceptedCostList`

## Main results

* `Papers.arxiv_2104_06696.topKTraversal_correct`
* `Papers.arxiv_2104_06696.topKTraversal_constructFrontierBDD_correct`
* `Papers.arxiv_2104_06696.pipeline_joint_nonvacuity_witness`
-/

public section

namespace Papers.arxiv_2104_06696

open Cslib.Algorithms.Lean

section TopKCorrectness

private lemma sort_sorted (xs : List ℕ) :
    (xs.mergeSort (fun a b => decide (a ≤ b))).Pairwise (· ≤ ·) :=
  List.pairwise_mergeSort' (· ≤ ·) xs

private lemma sort_perm (xs : List ℕ) :
    (xs.mergeSort (fun a b => decide (a ≤ b))).Perm xs :=
  List.mergeSort_perm xs _

/-! #### Exact Semantic Correctness of Top-`k` BFS Traversal (`main.tex:795`) -/

/-- Total edge cost of Boolean assignment `x : Fin m → Bool` under weights `w : Fin m → ℕ`. -/
@[expose] def assignCost {m : ℕ} (w : Fin m → ℕ) (x : Fin m → Bool) : ℕ :=
  ∑ j : Fin m, if x j then w j else 0

/-- Canonical duplicate-free enumeration of all Boolean assignments `Fin n → Bool`. -/
def allBools : (n : ℕ) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n + 1 =>
    (allBools n).map (fun p => Fin.snoc p false) ++
    (allBools n).map (fun p => Fin.snoc p true)

/-- Every Boolean assignment `x : Fin n → Bool` belongs to `allBools n`. -/
theorem mem_allBools : ∀ {n : ℕ} (x : Fin n → Bool), x ∈ allBools n
  | 0, x => by
    have hx : x = Fin.elim0 := funext fun j => Fin.elim0 j
    simp [allBools, hx]
  | n + 1, x => by
    rw [allBools, List.mem_append]
    have hx : x = Fin.snoc (Fin.init x) (x (Fin.last n)) := (Fin.snoc_init_self x).symm
    cases hb : x (Fin.last n)
    · left
      exact List.mem_map.mpr ⟨Fin.init x, mem_allBools (Fin.init x), by rw [← hb, ← hx]⟩
    · right
      exact List.mem_map.mpr ⟨Fin.init x, mem_allBools (Fin.init x), by rw [← hb, ← hx]⟩

/-- `allBools n` contains no duplicate assignments. -/
theorem allBools_nodup : ∀ (n : ℕ), (allBools n).Nodup
  | 0 => by simp [allBools]
  | n + 1 => by
    have hinj : ∀ b : Bool,
        Function.Injective (fun p : Fin n → Bool => (Fin.snoc p b : Fin (n + 1) → Bool)) := by
      intro b p₁ p₂ h
      funext j
      have hj := congrFun h j.castSucc
      simpa using hj
    rw [allBools, List.nodup_append]
    refine ⟨(allBools_nodup n).map (hinj false), (allBools_nodup n).map (hinj true), ?_⟩
    intro x hx1 y hy2 hxy
    obtain ⟨p₁, _, rfl⟩ := List.mem_map.mp hx1
    obtain ⟨p₂, _, rfl⟩ := List.mem_map.mp hy2
    have hlast := congrFun hxy (Fin.last n)
    simp at hlast

/-- Exact multiset (as a list) of costs of all assignments `x : Fin m → Bool` accepted by `D`
with total cost at most `θ`. -/
def acceptedCostList {m : ℕ} (D : LayeredBDD m) (w : Fin m → ℕ) (θ : ℕ) : List ℕ :=
  ((allBools m).filter (fun x => D.eval x && decide (assignCost w x ≤ θ))).map (assignCost w)

/-- Execution state of a prefix `p : Fin i → Bool` after `i` steps in `D`. -/
private inductive TraceState {m : ℕ} (D : LayeredBDD m) (i : ℕ) (hi : i ≤ m) where
  | dead
  | acceptedEarly (cost : ℕ)
  | atNode (u : Fin (D.layerSize ⟨i, Nat.lt_succ_of_le hi⟩)) (cost : ℕ)

private def stepTrace {m : ℕ} (D : LayeredBDD m) (w : Fin m → ℕ) {i : ℕ} (hlt : i < m)
    (b : Bool) : TraceState D i hlt.le → TraceState D (i + 1) hlt
  | .dead => .dead
  | .acceptedEarly c => if b then .dead else .acceptedEarly c
  | .atNode u c =>
    let c' := if b then c + w ⟨i, hlt⟩ else c
    match D.arc ⟨i, hlt⟩ u b with
    | .zeroSink => .dead
    | .oneSink => .acceptedEarly c'
    | .node v => .atNode v c'

private def evalTrace {m : ℕ} (D : LayeredBDD m) (w : Fin m → ℕ) :
    (i : ℕ) → (hi : i ≤ m) → (Fin i → Bool) → TraceState D i hi
  | 0, _, _ => .atNode D.rootNode 0
  | i + 1, hi, p => stepTrace D w hi (p (Fin.last i))
      (evalTrace D w i (Nat.le_of_succ_le hi) (Fin.init p))

private lemma evalTrace_snoc {m : ℕ} (D : LayeredBDD m) (w : Fin m → ℕ) {i : ℕ} (hi : i < m)
    (p : Fin i → Bool) (b : Bool) :
    evalTrace D w (i + 1) hi (Fin.snoc p b) = stepTrace D w hi b (evalTrace D w i hi.le p) := by
  simp [evalTrace]

private def nodeCostsList {m : ℕ} (D : LayeredBDD m) (w : Fin m → ℕ) (θ : ℕ)
    (i : ℕ) (hi : i ≤ m) (u : Fin (D.layerSize ⟨i, Nat.lt_succ_of_le hi⟩)) : List ℕ :=
  (allBools i).filterMap fun p =>
    match evalTrace D w i hi p with
    | .atNode u' c => if u' = u ∧ c ≤ θ then some c else none
    | _ => none

private def earlyCostsList {m : ℕ} (D : LayeredBDD m) (w : Fin m → ℕ) (θ : ℕ)
    (i : ℕ) (hi : i ≤ m) : List ℕ :=
  (allBools i).filterMap fun p =>
    match evalTrace D w i hi p with
    | .acceptedEarly c => if c ≤ θ then some c else none
    | _ => none

private lemma flatMap_filterMap_perm {α β γ : Type*} [DecidableEq β]
    (us : List β) (hus : us.Nodup) (ps : List α)
    (key : α → Option β) (val : α → Option γ)
    (hmem : ∀ p ∈ ps, ∀ u, key p = some u → u ∈ us) :
    (us.flatMap fun u => ps.filterMap fun p => if key p = some u then val p else none).Perm
      (ps.filterMap fun p => if (key p).isSome then val p else none) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hmem' : ∀ q ∈ ps, ∀ u, key q = some u → u ∈ us :=
      fun q hq => hmem q (List.mem_cons_of_mem p hq)
    have hrec := ih hmem'
    cases hk : key p with
    | none =>
      have hcongr : (us.flatMap fun u =>
          (p :: ps).filterMap fun q => if key q = some u then val q else none) =
          us.flatMap fun u => ps.filterMap fun q => if key q = some u then val q else none := by
        congr 1; funext u; simp [hk]
      rw [hcongr]
      simpa [hk] using hrec
    | some u₀ =>
      have hu₀ : u₀ ∈ us := hmem p (List.mem_cons_self ..) u₀ hk
      have hperm_us : us.Perm (u₀ :: us.erase u₀) := List.perm_cons_erase hu₀
      have hnotmem : u₀ ∉ us.erase u₀ := hus.not_mem_erase
      have hleft :
          (us.flatMap fun u =>
            (p :: ps).filterMap fun q => if key q = some u then val q else none).Perm
          ((val p).toList ++
            (us.flatMap fun u =>
              ps.filterMap fun q => if key q = some u then val q else none)) := by
        refine (List.Perm.flatMap_right _ hperm_us).trans ?_
        rw [List.flatMap_cons]
        have hhead : ((p :: ps).filterMap fun q => if key q = some u₀ then val q else none) =
            (val p).toList ++
              (ps.filterMap fun q => if key q = some u₀ then val q else none) := by
          cases hv : val p <;> simp [hk, hv]
        have htail : ((us.erase u₀).flatMap fun u =>
            (p :: ps).filterMap fun q => if key q = some u then val q else none) =
            (us.erase u₀).flatMap fun u =>
              ps.filterMap fun q => if key q = some u then val q else none := by
          apply List.flatMap_congr
          intro u hu
          have hne : u₀ ≠ u := fun h => hnotmem (h ▸ hu)
          simp [hk, hne]
        rw [hhead, htail, List.append_assoc]
        refine List.Perm.append_left _ ?_
        change ((u₀ :: us.erase u₀).flatMap fun u =>
          ps.filterMap fun q => if key q = some u then val q else none).Perm _
        exact List.Perm.flatMap_right _ hperm_us.symm
      refine hleft.trans ?_
      have hrhs : ((p :: ps).filterMap fun q => if (key q).isSome then val q else none) =
          (val p).toList ++
            (ps.filterMap fun q => if (key q).isSome then val q else none) := by
        cases hv : val p <;> simp [hk, hv]
      rw [hrhs]
      exact hrec.append_left _

private lemma stepArcM_topK_ret {n : ℕ} (k c θ : ℕ) (srcList : List ℕ)
    (t : BDDTarget n) (accLists : (Fin n → List ℕ) × List ℕ) :
    let acc : (Fin n → List ℕ) × List ℕ :=
      (fun v => topK k (accLists.1 v), topK k accLists.2)
    let addList := (srcList.map (· + c)).filter (fun x => decide (x ≤ θ))
    let res := (stepArcM k c θ (topK k srcList) t acc).ret
    (∀ v, res.1 v = topK k (accLists.1 v ++ if t = .node v then addList else [])) ∧
    res.2 = topK k (accLists.2 ++ if t = .oneSink then addList else []) := by
  have hsh : ((topK k srcList).map (· + c)).filter (fun x => decide (x ≤ θ)) =
      topK k ((srcList.map (· + c)).filter (fun x => decide (x ≤ θ))) := by
    rw [topK_map_add, topK_filter_le]
  cases t with
  | zeroSink =>
    refine ⟨fun v => by simp [stepArcM_zeroSink_ret], by simp [stepArcM_zeroSink_ret]⟩
  | oneSink =>
    refine ⟨fun v => by simp [stepArcM_oneSink_ret], ?_⟩
    simp only [stepArcM_oneSink_ret, ↓reduceIte, hsh]
    exact topK_append k _ _
  | node w =>
    refine ⟨fun v => ?_, by simp [stepArcM_node_ret]⟩
    simp only [stepArcM_node_ret, hsh]
    by_cases hvw : v = w
    · subst hvw
      simp only [Function.update_self, ↓reduceIte]
      exact topK_append k _ _
    · simp [Function.update_of_ne hvw, Ne.symm hvw]

private lemma stepNodesM_topK_ret {m : ℕ} (D : LayeredBDD m) (w : Fin m → ℕ) (θ k : ℕ)
    (fi : Fin m) (st : BFSState D fi.castSucc)
    (srcOf : Fin (D.layerSize fi.castSucc) → List ℕ)
    (hst : ∀ u, st.nodeCosts u = topK k (srcOf u)) :
    ∀ (us : List (Fin (D.layerSize fi.castSucc)))
      (accLists : (Fin (D.layerSize fi.succ) → List ℕ) × List ℕ),
      let acc : (Fin (D.layerSize fi.succ) → List ℕ) × List ℕ :=
        (fun v => topK k (accLists.1 v), topK k accLists.2)
      let res := (stepNodesM D w θ k fi st us acc).ret
      (∀ v, res.1 v = topK k (accLists.1 v ++ us.flatMap fun u =>
        (if D.zeroArc fi u = .node v then ((srcOf u).map (· + 0)).filter (fun x => decide (x ≤ θ))
          else []) ++
        (if D.oneArc fi u = .node v then ((srcOf u).map (· + w fi)).filter (fun x => decide (x ≤ θ))
          else []))) ∧
      res.2 = topK k (accLists.2 ++ us.flatMap fun u =>
        (if D.zeroArc fi u = .oneSink then ((srcOf u).map (· + 0)).filter (fun x => decide (x ≤ θ))
          else []) ++
        (if D.oneArc fi u = .oneSink then
            ((srcOf u).map (· + w fi)).filter (fun x => decide (x ≤ θ))
          else [])) := by
  intro us
  induction us with
  | nil =>
    intro accLists
    exact ⟨fun v => by simp [stepNodesM_nil_ret], by simp [stepNodesM_nil_ret]⟩
  | cons u us ih =>
    intro accLists
    let z0 := ((srcOf u).map (· + 0)).filter (fun x => decide (x ≤ θ))
    let z1 := ((srcOf u).map (· + w fi)).filter (fun x => decide (x ≤ θ))
    let acc1Lists : (Fin (D.layerSize fi.succ) → List ℕ) × List ℕ :=
      (fun v => accLists.1 v ++ (if D.zeroArc fi u = .node v then z0 else []),
       accLists.2 ++ (if D.zeroArc fi u = .oneSink then z0 else []))
    let acc2Lists : (Fin (D.layerSize fi.succ) → List ℕ) × List ℕ :=
      (fun v => acc1Lists.1 v ++ (if D.oneArc fi u = .node v then z1 else []),
       acc1Lists.2 ++ (if D.oneArc fi u = .oneSink then z1 else []))
    have h0 := stepArcM_topK_ret k 0 θ (srcOf u) (D.zeroArc fi u) accLists
    have h0_eq :
        (stepArcM k 0 θ (st.nodeCosts u) (D.zeroArc fi u)
          (fun v => topK k (accLists.1 v), topK k accLists.2)).ret =
        (fun v => topK k (acc1Lists.1 v), topK k acc1Lists.2) := by
      rw [hst u]
      exact Prod.ext (funext h0.1) h0.2
    have h1 := stepArcM_topK_ret k (w fi) θ (srcOf u) (D.oneArc fi u) acc1Lists
    have h1_eq :
        (stepNodeM D w θ k fi st u (fun v => topK k (accLists.1 v), topK k accLists.2)).ret =
        (fun v => topK k (acc2Lists.1 v), topK k acc2Lists.2) := by
      rw [stepNodeM_ret, h0_eq, hst u]
      exact Prod.ext (funext h1.1) h1.2
    have hrec := ih acc2Lists
    dsimp only
    rw [stepNodesM_cons_ret, h1_eq]
    refine ⟨fun v => ?_, ?_⟩
    · rw [hrec.1 v]
      simp only [acc2Lists, acc1Lists, z0, z1, List.flatMap_cons, List.append_assoc]
    · rw [hrec.2]
      simp only [acc2Lists, acc1Lists, z0, z1, List.flatMap_cons, List.append_assoc]

private lemma nodeCostsList_filter_le {m : ℕ} (D : LayeredBDD m) (w : Fin m → ℕ) (θ : ℕ)
    (i : ℕ) (hi : i ≤ m) (u : Fin (D.layerSize ⟨i, Nat.lt_succ_of_le hi⟩)) :
    ((nodeCostsList D w θ i hi u).map (· + 0)).filter (fun x => decide (x ≤ θ)) =
      nodeCostsList D w θ i hi u := by
  have hmap : (nodeCostsList D w θ i hi u).map (· + 0) = nodeCostsList D w θ i hi u := by
    simp
  rw [hmap, List.filter_eq_self]
  intro c hc
  simp only [nodeCostsList, List.mem_filterMap] at hc
  obtain ⟨p, -, hp⟩ := hc
  cases htr : evalTrace D w i hi p <;> simp only [htr] at hp
  · simp at hp
  · simp at hp
  · split_ifs at hp with hcond
    injection hp with hEq
    subst hEq
    exact decide_eq_true hcond.2

private lemma nodeCostsList_succ_perm {m : ℕ} (D : LayeredBDD m) (w : Fin m → ℕ) (θ : ℕ)
    {i : ℕ} (hi : i < m) (v : Fin (D.layerSize (⟨i, hi⟩ : Fin m).succ)) :
    ((List.finRange (D.layerSize (⟨i, hi⟩ : Fin m).castSucc)).flatMap fun u =>
      (if D.zeroArc ⟨i, hi⟩ u = .node v then
          ((nodeCostsList D w θ i hi.le u).map (· + 0)).filter (fun x => decide (x ≤ θ))
        else []) ++
      (if D.oneArc ⟨i, hi⟩ u = .node v then
          ((nodeCostsList D w θ i hi.le u).map (· + w ⟨i, hi⟩)).filter (fun x => decide (x ≤ θ))
        else [])).Perm
    (nodeCostsList D w θ (i + 1) hi v) := by
  let fi : Fin m := ⟨i, hi⟩
  let us := List.finRange (D.layerSize fi.castSucc)
  have hpart : ∀ (b : Bool),
      (us.flatMap fun u =>
        if D.arc fi u b = .node v then
          ((nodeCostsList D w θ i hi.le u).map (· + if b then w fi else 0)).filter
            (fun x => decide (x ≤ θ))
        else []).Perm
      (((allBools i).map (Fin.snoc · b)).filterMap fun q =>
        match evalTrace D w (i + 1) hi q with
        | .atNode v' c => if v' = v ∧ c ≤ θ then some c else none
        | _ => none) := by
    intro b
    let key : (Fin i → Bool) → Option (Fin (D.layerSize fi.castSucc)) := fun p =>
      match evalTrace D w i hi.le p with
      | .atNode u _ => some u
      | _ => none
    let val : (Fin i → Bool) → Option ℕ := fun p =>
      match evalTrace D w i hi.le p with
      | .atNode u c =>
        let c' := if b then c + w fi else c
        if D.arc fi u b = .node v ∧ c' ≤ θ then some c' else none
      | _ => none
    have hEqL : ∀ u : Fin (D.layerSize fi.castSucc),
        (if D.arc fi u b = .node v then
          ((nodeCostsList D w θ i hi.le u).map (· + if b then w fi else 0)).filter
            (fun x => decide (x ≤ θ))
        else []) =
        (allBools i).filterMap fun p => if key p = some u then val p else none := by
      intro u
      by_cases harc : D.arc fi u b = .node v
      · simp only [harc, ↓reduceIte, nodeCostsList, List.filter_filterMap, List.map_filterMap]
        congr 1; funext p
        cases htr : evalTrace D w i hi.le p with
        | dead => simp [key, htr]
        | acceptedEarly _ => simp [key, htr]
        | atNode u' c =>
          by_cases hu' : u' = u
          · subst hu'
            cases b
            · rw [LayeredBDD.arc_false] at harc
              by_cases hc : c ≤ θ <;> simp [key, val, htr, harc, hc, Option.filter]
            · rw [LayeredBDD.arc_true] at harc
              by_cases hc' : c + w fi ≤ θ
              · have hc : c ≤ θ := by omega
                simp [key, val, htr, harc, hc, hc', Option.filter]
              · by_cases hc : c ≤ θ <;> simp [key, val, htr, harc, hc, hc', Option.filter]
          · simp [key, htr, hu']
      · simp only [harc, ↓reduceIte]
        symm
        rw [List.filterMap_eq_nil_iff]
        intro p _
        cases htr : evalTrace D w i hi.le p with
        | dead => simp [key, htr]
        | acceptedEarly _ => simp [key, htr]
        | atNode u' c =>
          by_cases hu' : u' = u
          · subst hu'; simp [key, val, htr, harc]
          · simp [key, htr, hu']
    have hEqR :
        (((allBools i).map (Fin.snoc · b)).filterMap fun q =>
          match evalTrace D w (i + 1) hi q with
          | .atNode v' c => if v' = v ∧ c ≤ θ then some c else none
          | _ => none) =
        (allBools i).filterMap fun p => if (key p).isSome then val p else none := by
      rw [List.filterMap_map]
      congr 1; funext p
      simp only [Function.comp_apply, evalTrace_snoc]
      cases htr : evalTrace D w i hi.le p with
      | dead => simp [stepTrace, key, htr]
      | acceptedEarly _ => cases b <;> simp [stepTrace, key, htr]
      | atNode u c =>
        simp only [stepTrace, key, val, htr, Option.isSome_some, ↓reduceIte]
        cases hda : D.arc fi u b with
        | zeroSink => simp [fi]
        | oneSink => simp [fi]
        | node w' => simp [fi]
    have hflat : (us.flatMap fun u =>
        if D.arc fi u b = .node v then
          ((nodeCostsList D w θ i hi.le u).map (· + if b then w fi else 0)).filter
            (fun x => decide (x ≤ θ))
        else []) =
        us.flatMap fun u =>
          (allBools i).filterMap fun p => if key p = some u then val p else none :=
      List.flatMap_congr fun u _ => hEqL u
    rw [hflat, hEqR]
    exact flatMap_filterMap_perm us (List.nodup_finRange _) (allBools i) key val
      (fun _ _ u _ => List.mem_finRange u)
  have hsplit : (us.flatMap fun u =>
      (if D.zeroArc fi u = .node v then
          ((nodeCostsList D w θ i hi.le u).map (· + 0)).filter (fun x => decide (x ≤ θ))
        else []) ++
      (if D.oneArc fi u = .node v then
          ((nodeCostsList D w θ i hi.le u).map (· + w fi)).filter (fun x => decide (x ≤ θ))
        else [])).Perm
      ((us.flatMap fun u =>
          if D.arc fi u false = .node v then
            ((nodeCostsList D w θ i hi.le u).map (· + if false then w fi else 0)).filter
              (fun x => decide (x ≤ θ))
          else []) ++
       (us.flatMap fun u =>
          if D.arc fi u true = .node v then
            ((nodeCostsList D w θ i hi.le u).map (· + if true then w fi else 0)).filter
              (fun x => decide (x ≤ θ))
          else [])) := by
    clear hpart
    induction us with
    | nil => simp
    | cons u us' ih =>
      simp only [List.flatMap_cons, LayeredBDD.arc_false, LayeredBDD.arc_true,
        Bool.false_eq_true, ↓reduceIte]
      have h1 := List.Perm.append_left
        (if D.zeroArc fi u = .node v then
          ((nodeCostsList D w θ i hi.le u).map (· + 0)).filter (fun x => decide (x ≤ θ)) else [])
        (List.Perm.append_left
          (if D.oneArc fi u = .node v then
            ((nodeCostsList D w θ i hi.le u).map (· + w fi)).filter (fun x => decide (x ≤ θ))
          else []) ih)
      simp only [← List.append_assoc] at h1 ⊢
      refine h1.trans ?_
      refine List.Perm.append_right _ ?_
      rw [List.append_assoc, List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
  refine hsplit.trans ?_
  have hrhs : nodeCostsList D w θ (i + 1) hi v =
      (((allBools i).map (Fin.snoc · false)).filterMap fun q =>
        match evalTrace D w (i + 1) hi q with
        | .atNode v' c => if v' = v ∧ c ≤ θ then some c else none
        | _ => none) ++
      (((allBools i).map (Fin.snoc · true)).filterMap fun q =>
        match evalTrace D w (i + 1) hi q with
        | .atNode v' c => if v' = v ∧ c ≤ θ then some c else none
        | _ => none) := by
    unfold nodeCostsList
    rw [allBools, List.filterMap_append]
    congr 1 <;> (congr 1; funext p; cases evalTrace D w (i + 1) hi p <;> rfl)
  rw [hrhs]
  exact (hpart false).append (hpart true)

private lemma earlyCostsList_succ_perm {m : ℕ} (D : LayeredBDD m) (w : Fin m → ℕ) (θ : ℕ)
    {i : ℕ} (hi : i < m) :
    (earlyCostsList D w θ i hi.le ++
      (List.finRange (D.layerSize (⟨i, hi⟩ : Fin m).castSucc)).flatMap fun u =>
        (if D.zeroArc ⟨i, hi⟩ u = .oneSink then
            ((nodeCostsList D w θ i hi.le u).map (· + 0)).filter (fun x => decide (x ≤ θ))
          else []) ++
        (if D.oneArc ⟨i, hi⟩ u = .oneSink then
            ((nodeCostsList D w θ i hi.le u).map (· + w ⟨i, hi⟩)).filter (fun x => decide (x ≤ θ))
          else [])).Perm
    (earlyCostsList D w θ (i + 1) hi) := by
  let fi : Fin m := ⟨i, hi⟩
  let us := List.finRange (D.layerSize fi.castSucc)
  have hpart : ∀ (b : Bool),
      (us.flatMap fun u =>
        if D.arc fi u b = .oneSink then
          ((nodeCostsList D w θ i hi.le u).map (· + if b then w fi else 0)).filter
            (fun x => decide (x ≤ θ))
        else []).Perm
      ((allBools i).filterMap fun p =>
        match evalTrace D w i hi.le p with
        | .atNode u c =>
          let c' := if b then c + w fi else c
          if D.arc fi u b = .oneSink ∧ c' ≤ θ then some c' else none
        | _ => none) := by
    intro b
    let key : (Fin i → Bool) → Option (Fin (D.layerSize fi.castSucc)) := fun p =>
      match evalTrace D w i hi.le p with
      | .atNode u _ => some u
      | _ => none
    let val : (Fin i → Bool) → Option ℕ := fun p =>
      match evalTrace D w i hi.le p with
      | .atNode u c =>
        let c' := if b then c + w fi else c
        if D.arc fi u b = .oneSink ∧ c' ≤ θ then some c' else none
      | _ => none
    have hEqL : ∀ u : Fin (D.layerSize fi.castSucc),
        (if D.arc fi u b = .oneSink then
          ((nodeCostsList D w θ i hi.le u).map (· + if b then w fi else 0)).filter
            (fun x => decide (x ≤ θ))
        else []) =
        (allBools i).filterMap fun p => if key p = some u then val p else none := by
      intro u
      by_cases harc : D.arc fi u b = .oneSink
      · simp only [harc, ↓reduceIte, nodeCostsList, List.filter_filterMap, List.map_filterMap]
        congr 1; funext p
        cases htr : evalTrace D w i hi.le p with
        | dead => simp [key, htr]
        | acceptedEarly _ => simp [key, htr]
        | atNode u' c =>
          by_cases hu' : u' = u
          · subst hu'
            cases b
            · rw [LayeredBDD.arc_false] at harc
              by_cases hc : c ≤ θ <;> simp [key, val, htr, harc, hc, Option.filter]
            · rw [LayeredBDD.arc_true] at harc
              by_cases hc' : c + w fi ≤ θ
              · have hc : c ≤ θ := by omega
                simp [key, val, htr, harc, hc, hc', Option.filter]
              · by_cases hc : c ≤ θ <;> simp [key, val, htr, harc, hc, hc', Option.filter]
          · simp [key, htr, hu']
      · simp only [harc, ↓reduceIte]
        symm
        rw [List.filterMap_eq_nil_iff]
        intro p _
        cases htr : evalTrace D w i hi.le p with
        | dead => simp [key, htr]
        | acceptedEarly _ => simp [key, htr]
        | atNode u' c =>
          by_cases hu' : u' = u
          · subst hu'; simp [key, val, htr, harc]
          · simp [key, htr, hu']
    have hEqR :
        ((allBools i).filterMap fun p => if (key p).isSome then val p else none) =
        ((allBools i).filterMap fun p =>
          match evalTrace D w i hi.le p with
          | .atNode u c =>
            let c' := if b then c + w fi else c
            if D.arc fi u b = .oneSink ∧ c' ≤ θ then some c' else none
          | _ => none) := by
      congr 1; funext p
      cases htr : evalTrace D w i hi.le p <;> simp [key, val, htr]
    have hflat := List.flatMap_congr (l := us) fun u _ => hEqL u
    rw [hflat, ← hEqR]
    exact flatMap_filterMap_perm us (List.nodup_finRange _) (allBools i) key val
      (fun _ _ u _ => List.mem_finRange u)
  have hsplit : (us.flatMap fun u =>
      (if D.zeroArc fi u = .oneSink then
          ((nodeCostsList D w θ i hi.le u).map (· + 0)).filter (fun x => decide (x ≤ θ))
        else []) ++
      (if D.oneArc fi u = .oneSink then
          ((nodeCostsList D w θ i hi.le u).map (· + w fi)).filter (fun x => decide (x ≤ θ))
        else [])).Perm
      ((us.flatMap fun u =>
          if D.arc fi u false = .oneSink then
            ((nodeCostsList D w θ i hi.le u).map (· + if false then w fi else 0)).filter
              (fun x => decide (x ≤ θ))
          else []) ++
       (us.flatMap fun u =>
          if D.arc fi u true = .oneSink then
            ((nodeCostsList D w θ i hi.le u).map (· + if true then w fi else 0)).filter
              (fun x => decide (x ≤ θ))
          else [])) := by
    clear hpart
    induction us with
    | nil => simp
    | cons u us' ih =>
      simp only [List.flatMap_cons, LayeredBDD.arc_false, LayeredBDD.arc_true,
        Bool.false_eq_true, ↓reduceIte]
      have h1 := List.Perm.append_left
        (if D.zeroArc fi u = .oneSink then
          ((nodeCostsList D w θ i hi.le u).map (· + 0)).filter (fun x => decide (x ≤ θ)) else [])
        (List.Perm.append_left
          (if D.oneArc fi u = .oneSink then
            ((nodeCostsList D w θ i hi.le u).map (· + w fi)).filter (fun x => decide (x ≤ θ))
          else []) ih)
      simp only [← List.append_assoc] at h1 ⊢
      refine h1.trans ?_
      refine List.Perm.append_right _ ?_
      rw [List.append_assoc, List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
  -- Combine `earlyCostsList i` with `false`-branch newly arriving `.oneSink` paths
  have hfalse_comb :
      (earlyCostsList D w θ i hi.le ++
        (allBools i).filterMap fun p =>
          match evalTrace D w i hi.le p with
          | .atNode u c =>
            let c' := if false then c + w fi else c
            if D.arc fi u false = .oneSink ∧ c' ≤ θ then some c' else none
          | _ => none).Perm
      (((allBools i).map (Fin.snoc · false)).filterMap fun q =>
        match evalTrace D w (i + 1) hi q with
        | .acceptedEarly c => if c ≤ θ then some c else none
        | _ => none) := by
    rw [List.filterMap_map]
    have hrhs_fn : ((fun q =>
        match evalTrace D w (i + 1) hi q with
        | .acceptedEarly c => if c ≤ θ then some c else none
        | _ => none) ∘ (Fin.snoc · false)) = fun p =>
        match stepTrace D w hi false (evalTrace D w i hi.le p) with
        | .acceptedEarly c => if c ≤ θ then some c else none
        | _ => none := by
      funext p; simp only [Function.comp_apply, evalTrace_snoc]
    rw [hrhs_fn]
    unfold earlyCostsList
    generalize allBools i = ps
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.filterMap_cons]
      cases htr : evalTrace D w i hi.le p with
      | dead =>
        have hs : stepTrace D w hi false .dead = .dead := rfl
        simpa [hs] using ih
      | acceptedEarly c =>
        have hs : stepTrace D w hi false (.acceptedEarly c) = .acceptedEarly c := rfl
        by_cases hc : c ≤ θ
        · simpa [hs, hc] using ih.cons c
        · simpa [hs, hc] using ih
      | atNode u c =>
        cases hda : D.arc fi u false with
        | zeroSink =>
          have hs : stepTrace D w hi false (.atNode u c) = .dead := by
            simp [stepTrace, fi, hda]
          simpa [hs, hda] using ih
        | node v =>
          have hs : stepTrace D w hi false (.atNode u c) = .atNode v c := by
            simp [stepTrace, fi, hda]
          simpa [hs, hda] using ih
        | oneSink =>
          have hs : stepTrace D w hi false (.atNode u c) = .acceptedEarly c := by
            simp [stepTrace, fi, hda]
          by_cases hc : c ≤ θ
          · simpa [hs, hda, hc] using List.perm_middle.trans (ih.cons c)
          · simpa [hs, hda, hc] using ih
  have htrue_eq :
      ((allBools i).filterMap fun p =>
        match evalTrace D w i hi.le p with
        | .atNode u c =>
          let c' := if true then c + w fi else c
          if D.arc fi u true = .oneSink ∧ c' ≤ θ then some c' else none
        | _ => none) =
      (((allBools i).map (Fin.snoc · true)).filterMap fun q =>
        match evalTrace D w (i + 1) hi q with
        | .acceptedEarly c => if c ≤ θ then some c else none
        | _ => none) := by
    rw [List.filterMap_map]
    congr 1; funext p
    simp only [Function.comp_apply, evalTrace_snoc]
    cases htr : evalTrace D w i hi.le p with
    | dead => simp [stepTrace]
    | acceptedEarly _ => simp [stepTrace]
    | atNode u c =>
      simp only [stepTrace, ↓reduceIte]
      cases hda : D.arc fi u true with
      | zeroSink => simp [fi]
      | oneSink => simp [fi]
      | node v => simp [fi]
  have hrhs : earlyCostsList D w θ (i + 1) hi =
      (((allBools i).map (Fin.snoc · false)).filterMap fun q =>
        match evalTrace D w (i + 1) hi q with
        | .acceptedEarly c => if c ≤ θ then some c else none
        | _ => none) ++
      (((allBools i).map (Fin.snoc · true)).filterMap fun q =>
        match evalTrace D w (i + 1) hi q with
        | .acceptedEarly c => if c ≤ θ then some c else none
        | _ => none) := by
    unfold earlyCostsList
    rw [allBools, List.filterMap_append]
    congr 1 <;> (congr 1; funext p; cases evalTrace D w (i + 1) hi p <;> rfl)
  rw [hrhs]
  refine (List.Perm.append_left _ hsplit).trans ?_
  rw [← List.append_assoc]
  exact ((List.Perm.append_left _ (hpart false)).trans hfalse_comb).append
    ((hpart true).trans (by rw [htrue_eq]))

private lemma runLayersM_ret_eq {m : ℕ} (D : LayeredBDD m) (w : Fin m → ℕ) (θ k : ℕ) :
    ∀ (i : ℕ) (hi : i ≤ m),
      (∀ u, (runLayersM D w θ k i hi).ret.nodeCosts u = topK k (nodeCostsList D w θ i hi u)) ∧
      (runLayersM D w θ k i hi).ret.sinkCosts = topK k (earlyCostsList D w θ i hi) := by
  intro i
  induction i with
  | zero =>
    intro hi
    refine ⟨fun u => ?_, ?_⟩
    · have hu : u = D.rootNode := by
        apply Fin.ext
        have h1 := u.isLt
        have h2 : D.layerSize ⟨0, Nat.lt_succ_of_le hi⟩ = 1 := D.root_unique
        change u.val = 0
        omega
      subst hu
      have h0 : nodeCostsList D w θ 0 hi D.rootNode = [0] := by
        simp [nodeCostsList, allBools, evalTrace]
      rw [h0]
      simp [runLayersM_zero_ret]
    · have he : earlyCostsList D w θ 0 hi = [] := by
        simp [earlyCostsList, allBools, evalTrace]
      rw [he]
      simp [runLayersM_zero_ret]
  | succ i ih =>
    intro hi
    have hprev := ih (Nat.le_of_succ_le hi)
    have hstep := stepNodesM_topK_ret D w θ k ⟨i, hi⟩
      (runLayersM D w θ k i (Nat.le_of_succ_le hi)).ret
      (nodeCostsList D w θ i (Nat.le_of_succ_le hi))
      hprev.1
      (List.finRange (D.layerSize (⟨i, hi⟩ : Fin m).castSucc))
      (fun _ => [], earlyCostsList D w θ i (Nat.le_of_succ_le hi))
    have hacc_eq :
        (fun _ : Fin (D.layerSize (⟨i, hi⟩ : Fin m).succ) => ([] : List ℕ),
          (runLayersM D w θ k i (Nat.le_of_succ_le hi)).ret.sinkCosts) =
        (fun _ => topK k [], topK k (earlyCostsList D w θ i (Nat.le_of_succ_le hi))) := by
      refine Prod.ext ?_ hprev.2
      funext _; simp
    rw [runLayersM_succ_ret, stepLayerM_ret]
    dsimp only
    rw [hacc_eq]
    refine ⟨fun v => ?_, ?_⟩
    · rw [hstep.1 v]
      simp only [List.nil_append]
      exact topK_perm (nodeCostsList_succ_perm D w θ hi v)
    · rw [hstep.2]
      exact topK_perm (earlyCostsList_succ_perm D w θ hi)

private lemma collectNodesM_topK_ret {m : ℕ} (D : LayeredBDD m) (k : ℕ)
    (st : BFSState D (Fin.last m)) (srcOf : Fin (D.layerSize (Fin.last m)) → List ℕ)
    (hst : ∀ u, st.nodeCosts u = topK k (srcOf u)) :
    ∀ (us : List (Fin (D.layerSize (Fin.last m)))) (accList : List ℕ),
      (collectNodesM D k st us (topK k accList)).ret =
        topK k (accList ++ us.flatMap fun u => if D.lastAccept u then srcOf u else []) := by
  intro us
  induction us with
  | nil => intro accList; simp [collectNodesM_nil_ret]
  | cons u us ih =>
    intro accList
    by_cases ha : D.lastAccept u = true
    · simp only [collectNodesM_cons_ret, ha, ↓reduceIte, hst u, topK_append, List.flatMap_cons]
      rw [ih (accList ++ srcOf u), List.append_assoc]
    · simp only [collectNodesM_cons_ret, ha, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons,
        List.nil_append]
      exact ih accList

private lemma evalTrace_eq_eval {m : ℕ} (D : LayeredBDD m) (w : Fin m → ℕ)
    (x : Fin m → Bool) :
    let prefCost : (i : ℕ) → ℕ := fun i =>
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i), if x j then w j else 0
    ∀ (i : ℕ) (hi : i ≤ m),
      match evalTrace D w i hi (fun j => x ⟨j.val, Nat.lt_of_lt_of_le j.is_lt hi⟩) with
      | .dead => D.eval x = false
      | .acceptedEarly c =>
        c = prefCost i ∧ D.eval x = LayeredBDD.tailAllFalse x i
      | .atNode u c =>
        c = prefCost i ∧ D.eval x = D.evalFrom x i hi u := by
  intro prefCost i
  induction i with
  | zero =>
    intro hi
    simp only [evalTrace, LayeredBDD.eval_eq]
    refine ⟨?_, trivial⟩
    simp [prefCost]
  | succ i ih =>
    intro hi
    have hprev := ih (Nat.le_of_succ_le hi)
    have hflt : Finset.univ.filter (fun j : Fin m => j.val < i + 1) =
        insert ⟨i, hi⟩ (Finset.univ.filter (fun j : Fin m => j.val < i)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact Or.inr hlt
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | hlt)
        · exact Nat.lt_succ_self i
        · exact Nat.lt_succ_of_lt hlt
    have hnotmem : (⟨i, hi⟩ : Fin m) ∉ Finset.univ.filter (fun j : Fin m => j.val < i) := by
      simp
    have hpc : prefCost (i + 1) = prefCost i + (if x ⟨i, hi⟩ then w ⟨i, hi⟩ else 0) := by
      simp only [prefCost, hflt, Finset.sum_insert hnotmem]
      omega
    have hinit : Fin.init (fun j : Fin (i + 1) => x ⟨j.val, Nat.lt_of_lt_of_le j.is_lt hi⟩) =
        (fun j : Fin i => x ⟨j.val, Nat.lt_of_lt_of_le j.is_lt (Nat.le_of_succ_le hi)⟩) := rfl
    simp only [evalTrace, hinit, Fin.val_last]
    cases htr : evalTrace D w i (Nat.le_of_succ_le hi)
        (fun j => x ⟨j.val, Nat.lt_of_lt_of_le j.is_lt (Nat.le_of_succ_le hi)⟩) with
    | dead =>
      simp only [htr] at hprev
      simpa [stepTrace] using hprev
    | acceptedEarly c =>
      simp only [htr] at hprev
      obtain ⟨hc, hev⟩ := hprev
      cases hxi : x ⟨i, hi⟩
      · simp only [stepTrace, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by rw [hpc, hxi]; simp [hc], ?_⟩
        rw [hev]
        apply Bool.eq_iff_iff.mpr
        rw [LayeredBDD.tailAllFalse_eq_true_iff, LayeredBDD.tailAllFalse_eq_true_iff]
        constructor
        · intro h j hj; exact h j (by omega)
        · intro h j hj
          rcases Nat.eq_or_lt_of_le hj with hEq | hlt
          · have : j = ⟨i, hi⟩ := Fin.ext hEq.symm
            rw [this, hxi]
          · exact h j (by omega)
      · simp only [stepTrace, ↓reduceIte]
        rw [hev]
        apply Bool.eq_false_iff.mpr
        intro htrue
        have := LayeredBDD.tailAllFalse_eq_true_iff.mp htrue ⟨i, hi⟩ le_rfl
        rw [hxi] at this
        exact Bool.noConfusion this
    | atNode u c =>
      simp only [htr] at hprev
      obtain ⟨hc, hev⟩ := hprev
      rw [LayeredBDD.evalFrom_step D x hi u] at hev
      simp only [stepTrace]
      cases hda : D.arc ⟨i, hi⟩ u (x ⟨i, hi⟩) with
      | zeroSink =>
        simp only [hda] at hev ⊢
        exact hev
      | oneSink =>
        simp only [hda] at hev ⊢
        refine ⟨?_, hev⟩
        cases hxi : x ⟨i, hi⟩ <;> simp [hpc, hxi, hc]
      | node v =>
        simp only [hda] at hev ⊢
        refine ⟨?_, hev⟩
        cases hxi : x ⟨i, hi⟩ <;> simp [hpc, hxi, hc]

/-- **Correctness of Top-`k` BFS Traversal (`main.tex:795`)**: `topKTraversal D w θ k` returns the
exact `k` smallest costs (in sorted non-decreasing order) among all Boolean assignments `x`
accepted by `D` with cost at most `θ`. -/
theorem topKTraversal_correct {m : ℕ} (D : LayeredBDD m) (w : Fin m → ℕ) (θ k : ℕ) :
    (topKTraversal D w θ k).ret = topK k (acceptedCostList D w θ) := by
  have hrun := runLayersM_ret_eq D w θ k m le_rfl
  rw [topKTraversal_ret, hrun.2]
  rw [collectNodesM_topK_ret D k (runLayersM D w θ k m le_rfl).ret
    (nodeCostsList D w θ m le_rfl) hrun.1]
  apply topK_perm
  -- Show `(earlyCostsList m ++ flatMap accepting nodeCostsList m).Perm (acceptedCostList D w θ)`
  let us := List.finRange (D.layerSize (Fin.last m))
  let key : (Fin m → Bool) → Option (Fin (D.layerSize (Fin.last m))) := fun x =>
    match evalTrace D w m le_rfl x with
    | .atNode u _ => some u
    | _ => none
  let val : (Fin m → Bool) → Option ℕ := fun x =>
    match evalTrace D w m le_rfl x with
    | .atNode u c => if D.lastAccept u && decide (c ≤ θ) then some c else none
    | _ => none
  have hflat : (us.flatMap fun u => if D.lastAccept u then nodeCostsList D w θ m le_rfl u else []) =
      us.flatMap fun u =>
        (allBools m).filterMap fun x => if key x = some u then val x else none := by
    apply List.flatMap_congr
    intro u _
    by_cases ha : D.lastAccept u = true
    · simp only [ha, ↓reduceIte, nodeCostsList]
      congr 1; funext x
      cases htr : evalTrace D w m le_rfl x with
      | dead => simp [key, htr]
      | acceptedEarly _ => simp [key, htr]
      | atNode u' c =>
        by_cases hu' : u' = u
        · subst hu'; simp [key, val, htr, ha]
        · simp [key, htr, hu']
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      symm
      rw [List.filterMap_eq_nil_iff]
      intro x _
      cases htr : evalTrace D w m le_rfl x with
      | dead => simp [key, htr]
      | acceptedEarly _ => simp [key, htr]
      | atNode u' c =>
        by_cases hu' : u' = u
        · subst hu'; simp [key, val, htr, ha]
        · simp [key, htr, hu']
  have hperm_nodes :
      (us.flatMap fun u => if D.lastAccept u then nodeCostsList D w θ m le_rfl u else []).Perm
      ((allBools m).filterMap fun x => if (key x).isSome then val x else none) := by
    rw [hflat]
    exact flatMap_filterMap_perm us (List.nodup_finRange _) (allBools m) key val
      (fun _ _ u _ => List.mem_finRange u)
  refine (List.Perm.append_left _ hperm_nodes).trans ?_
  have hacc_eq : acceptedCostList D w θ =
      (allBools m).filterMap fun x =>
        if D.eval x && decide (assignCost w x ≤ θ) then some (assignCost w x) else none := by
    unfold acceptedCostList
    generalize allBools m = ls
    induction ls with
    | nil => rfl
    | cons x ls ih =>
      simp only [List.filter_cons, List.filterMap_cons]
      by_cases hc : (D.eval x && decide (assignCost w x ≤ θ)) = true
      · simp [hc, ih]
      · simp [hc, ih]
  rw [hacc_eq]
  -- Combine `earlyCostsList m` and the `.atNode` `filterMap` entrywise over `allBools m`
  have hmatch : ∀ x : Fin m → Bool,
      match evalTrace D w m le_rfl x with
      | .dead => D.eval x = false
      | .acceptedEarly c => c = assignCost w x ∧ D.eval x = true
      | .atNode u c => c = assignCost w x ∧ D.eval x = D.lastAccept u := by
    intro x
    have h := evalTrace_eq_eval D w x m le_rfl
    have hpc : (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < m),
        if x j then w j else 0) = assignCost w x := by
      unfold assignCost
      congr 1; ext j; simp
    have htail : LayeredBDD.tailAllFalse x m = true := by
      rw [LayeredBDD.tailAllFalse_eq_true_iff]
      intro j hj; omega
    have hfun : (fun j : Fin m => x ⟨j.val, Nat.lt_of_lt_of_le j.is_lt le_rfl⟩) = x := rfl
    rw [hfun] at h
    cases htr : evalTrace D w m le_rfl x with
    | dead => simpa [htr] using h
    | acceptedEarly c =>
      simp only [htr, hpc, htail] at h
      exact h
    | atNode u c =>
      simp only [htr, hpc, LayeredBDD.evalFrom_last] at h
      exact h
  unfold earlyCostsList
  generalize allBools m = xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filterMap_cons]
    have hx := hmatch x
    cases htr : evalTrace D w m le_rfl x with
    | dead =>
      simp only [htr] at hx
      simpa [key, htr, hx] using ih
    | acceptedEarly c =>
      simp only [htr] at hx
      obtain ⟨rfl, hev⟩ := hx
      by_cases hc : assignCost w x ≤ θ
      · simpa [key, htr, hev, hc] using ih.cons (assignCost w x)
      · simpa [key, htr, hev, hc] using ih
    | atNode u c =>
      simp only [htr] at hx
      obtain ⟨rfl, hev⟩ := hx
      by_cases hcond : D.lastAccept u = true ∧ assignCost w x ≤ θ
      · simp only [key, val, htr, Option.isSome_some, hev, hcond.1, hcond.2, decide_true,
          Bool.and_self, ↓reduceIte]
        exact List.perm_middle.trans (ih.cons (assignCost w x))
      · have hcond' : (D.lastAccept u && decide (assignCost w x ≤ θ)) = false := by
          cases h1 : D.lastAccept u <;> simp_all
        simp only [key, val, htr, Option.isSome_some, hev, hcond', Bool.false_eq_true, ↓reduceIte]
        exact ih

/-- **End-to-end correctness of the complete BDD pipeline** (Algorithm 1 + bottom-up reduction +
Top-`k` BFS traversal, `main.tex:681-820`): running `topKTraversal` on the reduced frontier BDD
constructed by `constructFrontierBDD` produces the exact `k` smallest costs among all
cost-constrained minimal Steiner trees of cost at most `θ`. -/
theorem topKTraversal_constructFrontierBDD_correct {V : Type*} [DecidableEq V] {m : ℕ}
    {G : SimpleGraph V} {edges : Fin m → Sym2 V}
    (hinj : Function.Injective edges) (hedges : ∀ j, edges j ∈ G.edgeSet)
    {T : Finset V} (hT : 2 ≤ T.card) (c : Sym2 V → ℕ) (θ k : ℕ) :
    let D := reduceBDD (constructFrontierBDD edges T c θ)
    (topKTraversal D (c ∘ edges) θ k).ret =
      topK k (((allBools m).filter (fun x =>
        let _ := Classical.decPred (IsCostConstrainedMinimalSteinerTree G T c θ)
        decide (IsCostConstrainedMinimalSteinerTree G T c θ (fullEdgeSet edges x)))).map
        (fun x => steinerCost c (fullEdgeSet edges x))) := by
  classical
  dsimp only
  let D := reduceBDD (constructFrontierBDD edges T c θ)
  rw [topKTraversal_correct D (c ∘ edges) θ k]
  have hcost_eq : ∀ x : Fin m → Bool,
      assignCost (c ∘ edges) x = steinerCost c (fullEdgeSet edges x) := by
    intro x
    unfold assignCost
    rw [steinerCost_eq_sum, fullEdgeSet_eq_image,
      Finset.sum_image (fun j₁ _ j₂ _ h => hinj h), Finset.sum_filter]
    rfl
  congr 1
  unfold acceptedCostList
  have hflt_eq :
      (allBools m).filter (fun x => D.eval x && decide (assignCost (c ∘ edges) x ≤ θ)) =
      (allBools m).filter (fun x =>
        decide (IsCostConstrainedMinimalSteinerTree G T c θ (fullEdgeSet edges x))) := by
    congr 1; funext x
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, D, reduceBDD_eval_eq, hcost_eq]
    exact constructFrontierBDD_exact_costConstrained hinj hedges hT c θ x
  rw [hflt_eq]
  congr 1; funext x
  exact hcost_eq x

end TopKCorrectness

/-! ### Section 3: Concrete Joint Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete non-degenerate 5-vertex weighted graph witness (`Fin 5`, terminals `{0, 1, 2}`,
degree-2 non-terminal Steiner vertex `3`, branch vertex `4`, 6 edges) simultaneously witnessing:
1. A cost-constrained minimal Steiner tree `S₁` of cost `4 ≤ 6` (with Steiner vertex `3`).
2. A higher-cost minimal Steiner tree `S₃` of cost `7 > 6` rejected by the threshold.
3. Exact acceptance of `S₁` by `constructFrontierBDD` and `reduceBDD`.
4. Exact Top-`k` BFS output containing the optimal cost `4` and excluding `7`, alongside
   Theorem 2 and Theorem 3 bounds.
5. Degree-2 non-terminal vertex contraction bijection (`contractDegreeTwoEquiv`). -/
theorem pipeline_joint_nonvacuity_witness :
    ∃ (G : SimpleGraph (Fin 5)) (edges : Fin 6 → Sym2 (Fin 5)) (T : Finset (Fin 5))
      (c : Sym2 (Fin 5) → ℕ) (x₁ x₃ : Fin 6 → Bool),
      Function.Injective edges ∧
      (∀ j, edges j ∈ G.edgeSet) ∧
      T.card = 3 ∧
      IsCostConstrainedMinimalSteinerTree G T c 6 (fullEdgeSet edges x₁) ∧
      steinerCost c (fullEdgeSet edges x₁) = 4 ∧
      IsMinimalSteinerTree G T (fullEdgeSet edges x₃) ∧
      ¬ IsCostConstrainedMinimalSteinerTree G T c 6 (fullEdgeSet edges x₃) ∧
      (reduceBDD (constructFrontierBDD edges T c 6)).eval x₁ = true ∧
      4 ∈ (topKTraversal (reduceBDD (constructFrontierBDD edges T c 6)) (c ∘ edges) 6 2).ret ∧
      7 ∉ (topKTraversal (reduceBDD (constructFrontierBDD edges T c 6)) (c ∘ edges) 6 2).ret ∧
      (topKTraversal (reduceBDD (constructFrontierBDD edges T c 6)) (c ∘ edges) 6 2).time ≤
        14 * 2 * (reduceBDD (constructFrontierBDD edges T c 6)).bddSize * (Nat.clog 2 2 + 1) ∧
      topKPeakMemory (reduceBDD (constructFrontierBDD edges T c 6)) (c ∘ edges) 6 2 ≤
        3 * 2 * (reduceBDD (constructFrontierBDD edges T c 6)).maxLayerSize ∧
      Nonempty ({S : Finset (Sym2 (Fin 5)) // IsMinimalSteinerTree G T S} ≃
        {S' : Finset (Sym2 (Fin 5)) //
          IsMinimalSteinerTree (contractDegreeTwoGraph G (0 : Fin 5) 1 3) T S'}) := by
  let edges : Fin 6 → Sym2 (Fin 5) :=
    ![s(0, 3), s(3, 1), s(1, 2), s(0, 4), s(4, 1), s(4, 2)]
  let G : SimpleGraph (Fin 5) := SimpleGraph.fromEdgeSet
    ({s(0, 3), s(3, 1), s(1, 2), s(0, 4), s(4, 1), s(4, 2)} : Set (Sym2 (Fin 5)))
  let T : Finset (Fin 5) := {0, 1, 2}
  let c : Sym2 (Fin 5) → ℕ := fun e =>
    if e = s(0, 3) then 1
    else if e = s(3, 1) then 1
    else if e = s(1, 2) then 2
    else if e = s(0, 4) then 3
    else if e = s(4, 1) then 3
    else if e = s(4, 2) then 1
    else 0
  let x₁ : Fin 6 → Bool := ![true, true, true, false, false, false]
  let x₃ : Fin 6 → Bool := ![false, false, false, true, true, true]
  have hinj : Function.Injective edges := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [edges] at h ⊢
  have hedges : ∀ j, edges j ∈ G.edgeSet := by
    intro j
    fin_cases j <;> simp [G, edges]
  have hTcard : T.card = 3 := by decide
  have hT2 : 2 ≤ T.card := by omega
  have hS₁ : fullEdgeSet edges x₁ = {s(0, 3), s(3, 1), s(1, 2)} := by decide
  have hS₃ : fullEdgeSet edges x₃ = {s(0, 4), s(4, 1), s(4, 2)} := by decide
  have hcost₁ : steinerCost c (fullEdgeSet edges x₁) = 4 := by
    rw [hS₁]; decide
  have hcost₃ : steinerCost c (fullEdgeSet edges x₃) = 7 := by
    rw [hS₃]; decide
  have hSt₁ : IsSteinerTree G T {s(0, 3), s(3, 1), s(1, 2)} := by
    have hsub : (({s(0, 3), s(3, 1), s(1, 2)} : Finset (Sym2 (Fin 5))) : Set (Sym2 (Fin 5))) ⊆
        G.edgeSet := by
      intro e he
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> simp [G]
    have hne : Nonempty (treeVerts T ({s(0, 3), s(3, 1), s(1, 2)} : Finset (Sym2 (Fin 5)))) :=
      ⟨⟨0, mem_treeVerts_of_mem_terminals (by simp [T])⟩⟩
    have hconn : (SimpleGraph.fromEdgeSet
        (({s(0, 3), s(3, 1), s(1, 2)} : Finset (Sym2 (Fin 5))) : Set (Sym2 (Fin 5)))).induce
        (treeVerts T {s(0, 3), s(3, 1), s(1, 2)}) |>.Connected := by
      refine ⟨fun a b => induce_treeVerts_reachable_iff.mpr ?_⟩
      have h03 : SameComp ({s(0, 3), s(3, 1), s(1, 2)} : Finset (Sym2 (Fin 5))) 0 3 :=
        sameComp_of_mem_edge (by decide)
      have h31 : SameComp ({s(0, 3), s(3, 1), s(1, 2)} : Finset (Sym2 (Fin 5))) 3 1 :=
        sameComp_of_mem_edge (by decide)
      have h12 : SameComp ({s(0, 3), s(3, 1), s(1, 2)} : Finset (Sym2 (Fin 5))) 1 2 :=
        sameComp_of_mem_edge (by decide)
      have hmem : ∀ z : Fin 5,
          z ∈ treeVerts T ({s(0, 3), s(3, 1), s(1, 2)} : Finset (Sym2 (Fin 5))) →
          SameComp ({s(0, 3), s(3, 1), s(1, 2)} : Finset (Sym2 (Fin 5))) 0 z := by
        intro z hz
        fin_cases z
        · exact sameComp_refl _ _
        · exact sameComp_trans h03 h31
        · exact sameComp_trans (sameComp_trans h03 h31) h12
        · exact h03
        · exfalso
          rcases hz with h | ⟨e, he, h4e⟩
          · simp [T] at h
          · simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl <;> simp at h4e
      exact sameComp_trans (sameComp_symm (hmem a.1 a.2)) (hmem b.1 b.2)
    have hacyc : (SimpleGraph.fromEdgeSet
        (({s(0, 3), s(3, 1), s(1, 2)} : Finset (Sym2 (Fin 5))) :
          Set (Sym2 (Fin 5)))).IsAcyclic := by
      intro v p hp
      have hlen3 : 3 ≤ p.edges.length := by
        rw [SimpleGraph.Walk.length_edges]; exact hp.three_le_length
      have hsubE : p.edges.toFinset ⊆ ({s(0, 3), s(3, 1), s(1, 2)} : Finset (Sym2 (Fin 5))) := by
        intro e he
        have he' := p.edges_subset_edgeSet (List.mem_toFinset.mp he)
        induction e using Sym2.ind with
        | _ a b => exact ((SimpleGraph.fromEdgeSet_adj (s := _)).mp
            ((SimpleGraph.mem_edgeSet _).mp he')).1
      have hlen3 : p.length = 3 := by
        have h1 : p.edges.toFinset.card = p.edges.length :=
          List.toFinset_card_of_nodup hp.edges_nodup
        have h2 : p.edges.toFinset.card ≤ 3 := (Finset.card_le_card hsubE).trans (by decide)
        have h3 : 3 ≤ p.length := hp.three_le_length
        rw [SimpleGraph.Walk.length_edges] at h1
        omega
      cases p with
      | nil => simp at hlen3
      | @cons _ b _ hvb p1 =>
        cases p1 with
        | nil => simp at hlen3
        | @cons _ c' _ hbc p2 =>
          cases p2 with
          | nil => simp at hlen3
          | @cons _ d _ hcd p3 =>
            cases p3 with
            | nil =>
              have h1 := ((SimpleGraph.fromEdgeSet_adj (s := _)).mp hvb).1
              have h2 := ((SimpleGraph.fromEdgeSet_adj (s := _)).mp hbc).1
              have h3 := ((SimpleGraph.fromEdgeSet_adj (s := _)).mp hcd).1
              have hne1 : v ≠ b := hvb.ne
              have hne2 : b ≠ c' := hbc.ne
              have hne3 : c' ≠ v := hcd.ne
              simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
              rcases h1 with h1 | h1 | h1 <;> rw [Sym2.eq_iff] at h1 <;>
                rcases h2 with h2 | h2 | h2 <;> rw [Sym2.eq_iff] at h2 <;>
                rcases h3 with h3 | h3 | h3 <;> rw [Sym2.eq_iff] at h3 <;> omega
            | cons _ _ => simp at hlen3
    exact ⟨hsub, ⟨hconn, hacyc.induce _⟩⟩
  have hMin₁ : IsMinimalSteinerTree G T {s(0, 3), s(3, 1), s(1, 2)} := by
    rw [isMinimalSteinerTree_iff_leaves_subset_terminals hT2 hSt₁]
    intro v hv
    fin_cases v <;> first | exact absurd hv (by decide) | decide
  have hCM₁ : IsCostConstrainedMinimalSteinerTree G T c 6 (fullEdgeSet edges x₁) :=
    ⟨hS₁ ▸ hMin₁, by omega⟩
  have hSt₃ : IsSteinerTree G T {s(0, 4), s(4, 1), s(4, 2)} := by
    have hsub : (({s(0, 4), s(4, 1), s(4, 2)} : Finset (Sym2 (Fin 5))) : Set (Sym2 (Fin 5))) ⊆
        G.edgeSet := by
      intro e he
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> simp [G]
    have hne : Nonempty (treeVerts T ({s(0, 4), s(4, 1), s(4, 2)} : Finset (Sym2 (Fin 5)))) :=
      ⟨⟨0, mem_treeVerts_of_mem_terminals (by simp [T])⟩⟩
    have hconn : (SimpleGraph.fromEdgeSet
        (({s(0, 4), s(4, 1), s(4, 2)} : Finset (Sym2 (Fin 5))) : Set (Sym2 (Fin 5)))).induce
        (treeVerts T {s(0, 4), s(4, 1), s(4, 2)}) |>.Connected := by
      refine ⟨fun a b => induce_treeVerts_reachable_iff.mpr ?_⟩
      have h04 : SameComp ({s(0, 4), s(4, 1), s(4, 2)} : Finset (Sym2 (Fin 5))) 0 4 :=
        sameComp_of_mem_edge (by decide)
      have h41 : SameComp ({s(0, 4), s(4, 1), s(4, 2)} : Finset (Sym2 (Fin 5))) 4 1 :=
        sameComp_of_mem_edge (by decide)
      have h42 : SameComp ({s(0, 4), s(4, 1), s(4, 2)} : Finset (Sym2 (Fin 5))) 4 2 :=
        sameComp_of_mem_edge (by decide)
      have hmem : ∀ z : Fin 5,
          z ∈ treeVerts T ({s(0, 4), s(4, 1), s(4, 2)} : Finset (Sym2 (Fin 5))) →
          SameComp ({s(0, 4), s(4, 1), s(4, 2)} : Finset (Sym2 (Fin 5))) 4 z := by
        intro z hz
        fin_cases z
        · exact sameComp_symm h04
        · exact h41
        · exact h42
        · exfalso
          rcases hz with h | ⟨e, he, h3e⟩
          · simp [T] at h
          · simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl <;> simp at h3e
        · exact sameComp_refl _ _
      exact sameComp_trans (sameComp_symm (hmem a.1 a.2)) (hmem b.1 b.2)
    have hacyc : (SimpleGraph.fromEdgeSet
        (({s(0, 4), s(4, 1), s(4, 2)} : Finset (Sym2 (Fin 5))) :
          Set (Sym2 (Fin 5)))).IsAcyclic := by
      intro v p hp
      cases p with
      | nil => exact absurd SimpleGraph.Walk.Nil.nil hp.not_nil
      | @cons _ b _ hvb q =>
        cases q with
        | nil => exact hvb.ne rfl
        | @cons _ d _ hbd r =>
          have h1 := ((SimpleGraph.fromEdgeSet_adj (s := _)).mp hvb).1
          have h2 := ((SimpleGraph.fromEdgeSet_adj (s := _)).mp hbd).1
          have hvb4 : v = 4 ∨ b = 4 := by
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at h1
            rcases h1 with h | h | h <;> rw [Sym2.eq_iff] at h <;> omega
          have hbd4 : b = 4 ∨ d = 4 := by
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with h | h | h <;> rw [Sym2.eq_iff] at h <;> omega
          have hnodup := hp.edges_nodup
          rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
          rcases hvb4 with rfl | rfl
          · have hne : b ≠ 4 := hvb.ne.symm
            have hd4 : d = 4 := hbd4.resolve_left hne
            subst hd4
            exact hnodup.1 (by simp [Sym2.eq_swap])
          · cases r with
            | nil =>
              exact hnodup.1 (by simp [Sym2.eq_swap])
            | @cons _ e' _ hde r' =>
              have h3 := ((SimpleGraph.fromEdgeSet_adj (s := _)).mp hde).1
              have hde4 : d = 4 ∨ e' = 4 := by
                simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at h3
                rcases h3 with h | h | h <;> rw [Sym2.eq_iff] at h <;> omega
              have hne : d ≠ 4 := hbd.ne.symm
              have he4 : e' = 4 := hde4.resolve_left hne
              subst he4
              have hnod2 := (List.nodup_cons.mp hnodup.2).1
              exact hnod2 (by simp [Sym2.eq_swap])
    exact ⟨hsub, ⟨hconn, hacyc.induce _⟩⟩
  have hMin₃ : IsMinimalSteinerTree G T {s(0, 4), s(4, 1), s(4, 2)} := by
    rw [isMinimalSteinerTree_iff_leaves_subset_terminals hT2 hSt₃]
    intro v hv
    fin_cases v <;> first | exact absurd hv (by decide) | decide
  have hnotCM₃ : ¬ IsCostConstrainedMinimalSteinerTree G T c 6 (fullEdgeSet edges x₃) := by
    intro h; have := h.cost_le; omega
  let D := reduceBDD (constructFrontierBDD edges T c 6)
  have hacc₁ : D.eval x₁ = true := by
    rw [reduceBDD_eval_eq]
    exact constructFrontierBDD_complete hinj hedges hT2 c 6 x₁ hCM₁
  have hcost_ge4 :
      ∀ S : Finset (Sym2 (Fin 5)), IsMinimalSteinerTree G T S → 4 ≤ steinerCost c S := by
    intro S hM
    have hsubG := hM.isSteinerTree.subset_edgeSet
    have hmemG : ∀ e ∈ S,
        e = s(0, 3) ∨ e = s(3, 1) ∨ e = s(1, 2) ∨ e = s(0, 4) ∨ e = s(4, 1) ∨ e = s(4, 2) := by
      intro e he
      have hG := hsubG he
      induction e using Sym2.ind with
      | _ a b =>
        have h1 := ((SimpleGraph.fromEdgeSet_adj (s := _)).mp ((SimpleGraph.mem_edgeSet _).mp hG)).1
        simpa [G] using h1
    have hleaves := (isMinimalSteinerTree_iff_leaves_subset_terminals hT2 hM.isSteinerTree).mp hM
    have h0pos : 0 < incidentCount S (0 : Fin 5) :=
      incidentCount_pos_of_isSteinerTree hT2 hM.isSteinerTree
        (mem_treeVerts_of_mem_terminals (by simp [T]))
    have h2pos : 0 < incidentCount S (2 : Fin 5) :=
      incidentCount_pos_of_isSteinerTree hT2 hM.isSteinerTree
        (mem_treeVerts_of_mem_terminals (by simp [T]))
    obtain ⟨e₀, he₀S, h0e₀⟩ := incidentCount_pos_iff.mp h0pos
    obtain ⟨e₂, he₂S, h2e₂⟩ := incidentCount_pos_iff.mp h2pos
    have he₀_or : e₀ = s(0, 3) ∨ e₀ = s(0, 4) := by
      rcases hmemG e₀ he₀S with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h0e₀ ⊢
    have he₂_or : e₂ = s(1, 2) ∨ e₂ = s(4, 2) := by
      rcases hmemG e₂ he₂S with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h2e₂ ⊢
    have hsum_sub : ∀ A : Finset (Sym2 (Fin 5)), A ⊆ S → steinerCost c A ≤ steinerCost c S :=
      fun A hA => Finset.sum_le_sum_of_subset hA
    rcases he₀_or with rfl | rfl
    · -- `s(0, 3) ∈ S`: non-terminal `3` cannot have degree 1, so `s(3, 1) ∈ S`
      have h31 : s(3, 1) ∈ S := by
        by_contra hnot
        have hflt : S.filter ((3 : Fin 5) ∈ ·) = {s(0, 3)} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨heS, h3e⟩
            rcases hmemG e heS with rfl | rfl | rfl | rfl | rfl | rfl
            · rfl
            · exact absurd heS hnot
            · simp at h3e
            · simp at h3e
            · simp at h3e
            · simp at h3e
          · rintro rfl; exact ⟨he₀S, by simp⟩
        have hdeg3 : incidentCount S (3 : Fin 5) = 1 := by
          rw [incidentCount_eq_card_filter, hflt]; simp
        have h3T : (3 : Fin 5) ∈ T := hleaves 3 hdeg3
        simp [T] at h3T
      rcases he₂_or with rfl | rfl
      · have hsub : ({s(0, 3), s(3, 1), s(1, 2)} : Finset (Sym2 (Fin 5))) ⊆ S := by
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl <;> assumption
        have h4 : steinerCost c {s(0, 3), s(3, 1), s(1, 2)} = 4 := by decide
        exact h4 ▸ hsum_sub _ hsub
      · -- `s(4, 2) ∈ S`: non-terminal `4` cannot have degree 1, so `s(0, 4) ∈ S` or `s(4, 1) ∈ S`
        by_cases h04 : s(0, 4) ∈ S
        · have hsub : ({s(0, 4), s(4, 2)} : Finset (Sym2 (Fin 5))) ⊆ S := by
            intro e he
            simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl <;> assumption
          have h4 : steinerCost c {s(0, 4), s(4, 2)} = 4 := by decide
          exact h4 ▸ hsum_sub _ hsub
        · have h41 : s(4, 1) ∈ S := by
            by_contra hnot41
            have hflt : S.filter ((4 : Fin 5) ∈ ·) = {s(4, 2)} := by
              ext e
              simp only [Finset.mem_filter, Finset.mem_singleton]
              constructor
              · rintro ⟨heS, h4e⟩
                rcases hmemG e heS with rfl | rfl | rfl | rfl | rfl | rfl
                · simp at h4e
                · simp at h4e
                · simp at h4e
                · exact absurd heS h04
                · exact absurd heS hnot41
                · rfl
              · rintro rfl; exact ⟨he₂S, by simp⟩
            have hdeg4 : incidentCount S (4 : Fin 5) = 1 := by
              rw [incidentCount_eq_card_filter, hflt]; simp
            have h4T : (4 : Fin 5) ∈ T := hleaves 4 hdeg4
            simp [T] at h4T
          have hsub : ({s(4, 1), s(4, 2)} : Finset (Sym2 (Fin 5))) ⊆ S := by
            intro e he
            simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl <;> assumption
          have h4 : steinerCost c {s(4, 1), s(4, 2)} = 4 := by decide
          exact h4 ▸ hsum_sub _ hsub
    · -- `s(0, 4) ∈ S` (cost 3) plus `e₂ ∈ {s(1, 2), s(4, 2)}` (cost ≥ 1)
      rcases he₂_or with rfl | rfl
      · have hsub : ({s(0, 4), s(1, 2)} : Finset (Sym2 (Fin 5))) ⊆ S := by
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl <;> assumption
        have h5 : steinerCost c {s(0, 4), s(1, 2)} = 5 := by decide
        have := hsum_sub _ hsub
        omega
      · have hsub : ({s(0, 4), s(4, 2)} : Finset (Sym2 (Fin 5))) ⊆ S := by
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl <;> assumption
        have h4 : steinerCost c {s(0, 4), s(4, 2)} = 4 := by decide
        exact h4 ▸ hsum_sub _ hsub
  have h4_mem : 4 ∈ (topKTraversal D (c ∘ edges) 6 2).ret := by
    rw [topKTraversal_correct]
    have hcost_x : ∀ x : Fin 6 → Bool,
        assignCost (c ∘ edges) x = steinerCost c (fullEdgeSet edges x) := by
      intro x
      unfold assignCost
      rw [steinerCost_eq_sum, fullEdgeSet_eq_image,
        Finset.sum_image (fun j₁ _ j₂ _ h => hinj h), Finset.sum_filter]
      rfl
    have h4_in_acc : 4 ∈ acceptedCostList D (c ∘ edges) 6 := by
      unfold acceptedCostList
      refine List.mem_map.mpr ⟨x₁, List.mem_filter.mpr ⟨mem_allBools x₁, ?_⟩, ?_⟩
      · rw [hcost_x x₁, hcost₁, hacc₁]; decide
      · rw [hcost_x x₁, hcost₁]
    have h4_min : ∀ b ∈ acceptedCostList D (c ∘ edges) 6, 4 ≤ b := by
      intro b hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
      have hfilt := List.mem_filter.mp hx
      have hev : (constructFrontierBDD edges T c 6).eval x = true := by
        rw [← reduceBDD_eval_eq]
        exact (Bool.and_eq_true _ _).mp hfilt.2 |>.1
      rw [hcost_x x]
      exact hcost_ge4 _ (constructFrontierBDD_sound hinj hedges hT2 c 6 x hev)
    let s := (acceptedCostList D (c ∘ edges) 6).mergeSort (fun a b => decide (a ≤ b))
    have h4_s : 4 ∈ s := (sort_perm _).symm.subset h4_in_acc
    cases hs : s with
    | nil => simp [hs] at h4_s
    | cons h t =>
      have hh_in : h ∈ acceptedCostList D (c ∘ edges) 6 :=
        (sort_perm _).subset (by change h ∈ s; rw [hs]; exact List.mem_cons_self ..)
      have h4_le : 4 ≤ h := h4_min h hh_in
      have hh_le : h ≤ 4 := by
        have hpw : (h :: t).Pairwise (· ≤ ·) := hs ▸ sort_sorted _
        rcases List.mem_cons.mp (hs ▸ h4_s) with rfl | hmem
        · exact le_rfl
        · exact (List.pairwise_cons.mp hpw).1 4 hmem
      have hh4 : h = 4 := le_antisymm hh_le h4_le
      rw [topK_eq_take_mergeSort]
      change 4 ∈ s.take 2
      rw [hs, hh4]
      simp
  have h7_notmem : 7 ∉ (topKTraversal D (c ∘ edges) 6 2).ret := by
    rw [topKTraversal_correct]
    intro hmem
    rw [topK_eq_take_mergeSort] at hmem
    have h7_acc : 7 ∈ acceptedCostList D (c ∘ edges) 6 :=
      (sort_perm _).subset (List.mem_of_mem_take hmem)
    obtain ⟨x, hx, hx7⟩ := List.mem_map.mp h7_acc
    have hle6 : assignCost (c ∘ edges) x ≤ 6 :=
      decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hx).2).2
    omega
  have hcontract : Nonempty ({S : Finset (Sym2 (Fin 5)) // IsMinimalSteinerTree G T S} ≃
      {S' : Finset (Sym2 (Fin 5)) //
        IsMinimalSteinerTree (contractDegreeTwoGraph G (0 : Fin 5) 1 3) T S'}) := by
    refine ⟨contractDegreeTwoEquiv hT2 (by decide) (by decide) ?_ ?_ ?_ ?_⟩
    · exact (SimpleGraph.fromEdgeSet_adj (s := _)).mpr ⟨by simp [Sym2.eq_swap], by decide⟩
    · exact (SimpleGraph.fromEdgeSet_adj (s := _)).mpr ⟨by simp, by decide⟩
    · intro h
      have h1 := ((SimpleGraph.fromEdgeSet_adj (s := _)).mp h).1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
      rcases h1 with h | h | h | h | h | h <;> rw [Sym2.eq_iff] at h <;> omega
    · intro w hw
      have h1 := ((SimpleGraph.fromEdgeSet_adj (s := _)).mp hw).1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
      rcases h1 with h | h | h | h | h | h <;> rw [Sym2.eq_iff] at h <;> omega
  exact ⟨G, edges, T, c, x₁, x₃, hinj, hedges, hTcard, hCM₁, hcost₁, hS₃ ▸ hMin₃, hnotCM₃,
    hacc₁, h4_mem, h7_notmem, topKTraversal_time_bound D (c ∘ edges) 6 2 (by omega),
    topKTraversal_space_bound D (c ∘ edges) 6 2, hcontract⟩

end Witnesses

end Papers.arxiv_2104_06696

end
