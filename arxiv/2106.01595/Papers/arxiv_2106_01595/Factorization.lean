module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akio Nishimoto, Noriki Fujisato, Yuto
   Nakashima, Shunsuke Inenaga, "Position Heaps for Cartesian-tree Matching on Strings and
   Tries", arXiv:2106.01595, https://arxiv.org/abs/2106.01595. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01595.StringIndex
public import CslibFrontier.Algorithms.Lean.Query.BinarySearch

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Edge-Sorted CPH Binary Search, Greedy Factorization (Corollary 1), and PD Block Gluing

Shared pattern-matching primitives reused by both string matching (`StringMatching.lean`,
Theorem 4) and trie matching (`TrieMatching.lean`, Theorem 5):

* `ValidCPHTree` and `findChildEdge`: edge-sorted CPH child lookup using upstream
  `Cslib.Query.lowerBoundQ` (`CslibFrontier.Algorithms.Lean.Query.BinarySearch`) in
  `≤ Nat.log 2 (depth[u] + 1) + 2` queries via the sharp Lemma 9 branch bound (`outdeg ≤ |u| + 1`).
* **Corollary 1 (`factorizePattern_spec`, `main.tex:1096-1101`)**: greedy factorization
  `fact(P) = (P_1, ..., P_k)` in `O(m log(min{m, h}))` steps.
* `pd_append_eq_of_zeroPositions` and `pd_take_eq_of_blocks`: block-gluing verification lemmas.
* `collectNonRootAncs`, `blockZeroPositionsAux`, and `minLenBlock`.
-/

namespace Papers.arxiv_2106_01595

public section

open Cslib.Algorithms.Lean Cslib.Query

/-! ### Edge-Sorted CPH Binary Search (`findChildEdge`) -/

section Factorization

/-- Reusable specification of an edge-sorted CPH tree (satisfied by both string and trie CPHs). -/
@[expose] def ValidCPHTree (V : List (List ℕ)) (parent depth edgeLabel : List ℕ)
    (edges : List TreeEdge) (edgeStart : List ℕ) : Prop :=
  let N := V.length
  1 ≤ N ∧ V.Nodup ∧ V.getD 0 [] = [] ∧
  (∀ u ∈ V, ∀ p, p <+: u → p ∈ V) ∧
  (∀ u ∈ V, ∀ k (hk : k < u.length), u[k] ≤ k) ∧
  (∀ u < N, nodePath parent depth edgeLabel u = V.getD u []) ∧
  (∀ u < N, depth.getD u 0 = (V.getD u []).length) ∧
  (∀ u < N, u ≠ 0 → parent.getD u 0 < N ∧
    depth.getD u 0 = depth.getD (parent.getD u 0) 0 + 1) ∧
  (∀ u < N, edgeStart.getD u 0 ≤ edgeStart.getD (u + 1) 0 ∧
    edgeStart.getD (u + 1) 0 ≤ edges.length) ∧
  (∀ u < N, ∀ k, edgeStart.getD u 0 ≤ k → k < edgeStart.getD (u + 1) 0 →
    let e := edges.getD k (0, 0, 0)
    e.1 = u ∧ 1 ≤ e.2.2 ∧ e.2.2 < N ∧
    parent.getD e.2.2 0 = u ∧ edgeLabel.getD e.2.2 0 = e.2.1 ∧
    V.getD e.2.2 [] = V.getD u [] ++ [e.2.1]) ∧
  (∀ u < N, ∀ v < N, v ≠ 0 → parent.getD v 0 = u →
    ∃ k, edgeStart.getD u 0 ≤ k ∧ k < edgeStart.getD (u + 1) 0 ∧
      edges.getD k (0, 0, 0) = (u, edgeLabel.getD v 0, v)) ∧
  (∀ u < N, ∀ p q, edgeStart.getD u 0 ≤ p → p < q → q < edgeStart.getD (u + 1) 0 →
    (edges.getD p (0, 0, 0)).2.1 < (edges.getD q (0, 0, 0)).2.1)

/-- Helper: a strictly increasing sequence on `[s, e)` bounded above by `D` has length `≤ D + 1`. -/
private theorem slice_len_le_of_strictMono_le (f : ℕ → ℕ) (s e D : ℕ)
    (hmono : ∀ p q, s ≤ p → p < q → q < e → f p < f q)
    (hle : ∀ k, s ≤ k → k < e → f k ≤ D) :
    e - s ≤ D + 1 := by
  have hge : ∀ j, s + j < e → j ≤ f (s + j) := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hmono (s + j) (s + (j + 1)) (by omega) (by omega) hj
      omega
  by_cases h : s < e
  · have h1 := hge (e - s - 1) (by omega)
    have h2 := hle (s + (e - s - 1)) (by omega) (by omega)
    have h3 := le_trans h1 h2
    omega
  · omega

/-- Sharp out-degree bound for any node `u` in a `ValidCPHTree`:
`edgeStart[u + 1] - edgeStart[u] ≤ depth[u] + 1` (sharp Lemma 9 bound). -/
theorem validCPHTree_outdeg_le {V : List (List ℕ)} {parent depth edgeLabel : List ℕ}
    {edges : List TreeEdge} {edgeStart : List ℕ}
    (ht : ValidCPHTree V parent depth edgeLabel edges edgeStart) {u : ℕ} (hu : u < V.length) :
    edgeStart.getD (u + 1) 0 - edgeStart.getD u 0 ≤ depth.getD u 0 + 1 := by
  obtain ⟨_, _, _, _, hpd_le, _, hdep, _, _, hslice, _, hstrict⟩ := ht
  refine slice_len_le_of_strictMono_le (fun k => (edges.getD k (0, 0, 0)).2.1)
    (edgeStart.getD u 0) (edgeStart.getD (u + 1) 0) (depth.getD u 0) (hstrict u hu) ?_
  intro k hlo hhi
  obtain ⟨_, _, hvN, _, _, hveq⟩ := hslice u hu k hlo hhi
  set v := (edges.getD k (0, 0, 0)).2.2
  have hv_mem : V.getD v [] ∈ V := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvN, Option.getD_some]
    exact List.getElem_mem hvN
  have hlen_v : (V.getD v []).length = depth.getD u 0 + 1 := by
    rw [hveq, List.length_append, List.length_singleton, hdep u hu]
  have hget : (V.getD v [])[depth.getD u 0]'(by omega) = (edges.getD k (0, 0, 0)).2.1 := by
    have h1 : (V.getD v []).getD (depth.getD u 0) 0 = (V.getD v [])[depth.getD u 0]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have h2 : (V.getD v []).getD (depth.getD u 0) 0 = (edges.getD k (0, 0, 0)).2.1 := by
      rw [hveq, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [hdep u hu]), hdep u hu, Nat.sub_self]
      rfl
    exact h1.symm.trans h2
  have hle := hpd_le _ hv_mem (depth.getD u 0) (by omega)
  rwa [hget] at hle

/-- Binary-search child lookup from node `u` by edge label `c` using upstream
`Cslib.Query.lowerBoundQ`. Returns `(childOpt, steps)`. -/
def findChildEdge (edges : List TreeEdge) (edgeStart : List ℕ) (u c : ℕ) : Option ℕ × ℕ :=
  let s := edgeStart.getD u 0
  let e := edgeStart.getD (u + 1) 0
  let t : ℕ → Bool := fun k => decide ((edges.getD k (0, 0, 0)).2.1 < c)
  let k := (lowerBoundQ s e).eval (ProbeQuery.oracleOf t)
  let qSt := (lowerBoundQ s e).countQueries (ProbeQuery.oracleOf t) + 1
  if k < e ∧ (edges.getD k (0, 0, 0)).2.1 = c then
    (some (edges.getD k (0, 0, 0)).2.2, qSt)
  else
    (none, qSt)

/-- Exact specification and logarithmic query-complexity bound for `findChildEdge`. -/
theorem findChildEdge_spec {V : List (List ℕ)} {parent depth edgeLabel : List ℕ}
    {edges : List TreeEdge} {edgeStart : List ℕ}
    (ht : ValidCPHTree V parent depth edgeLabel edges edgeStart)
    {u : ℕ} (hu : u < V.length) (c : ℕ) :
    let res := findChildEdge edges edgeStart u c
    (∀ v, res.1 = some v ↔ v < V.length ∧ V.getD v [] = V.getD u [] ++ [c]) ∧
    (res.1 = none ↔ V.getD u [] ++ [c] ∉ V) ∧
    res.2 ≤ Nat.log 2 (depth.getD u 0 + 1) + 2 := by
  have ht_copy := ht
  obtain ⟨_, hnd, h0, _, _, _, hdep, hpar, hrng, hslice, hexist, hstrict⟩ := ht
  set s := edgeStart.getD u 0
  set e := edgeStart.getD (u + 1) 0
  set t : ℕ → Bool := fun k => decide ((edges.getD k (0, 0, 0)).2.1 < c)
  have hmono : ∀ m m', s ≤ m → m ≤ m' → m' < e → t m' = true → t m = true := by
    intro m m' hsm hmm' hm'e htm'
    simp only [t, decide_eq_true_eq] at htm' ⊢
    rcases Nat.eq_or_lt_of_le hmm' with rfl | hlt
    · exact htm'
    · exact lt_trans (hstrict u hu m m' hsm hlt hm'e) htm'
  have hlb_eval : (lowerBoundQ s e).eval (ProbeQuery.oracleOf t) = lowerBound t s e := by
    rw [eval_lowerBoundQ]; rfl
  have hlb_spec := lowerBound_spec t hmono
  set k := lowerBound t s e
  have hse : s ≤ e := (hrng u hu).1
  have hk_lo : s ≤ k := hlb_spec.1
  have hk_hi : k ≤ e := by have := hlb_spec.2.1; rw [Nat.max_eq_right hse] at this; exact this
  have hq_le : (lowerBoundQ s e).countQueries (ProbeQuery.oracleOf t) ≤ Nat.log 2 (e - s) + 1 :=
    countQueries_lowerBoundQ_le (ProbeQuery.oracleOf t) s e
  have hout := validCPHTree_outdeg_le ht_copy hu
  have hlog_le : Nat.log 2 (e - s) ≤ Nat.log 2 (depth.getD u 0 + 1) := Nat.log_mono_right hout
  have hsome_iff : ∀ v, (findChildEdge edges edgeStart u c).1 = some v ↔
      v < V.length ∧ V.getD v [] = V.getD u [] ++ [c] := by
    intro v
    unfold findChildEdge
    dsimp only
    have hev : (lowerBoundQ s e).eval (ProbeQuery.oracleOf t) = k := hlb_eval
    change (if (lowerBoundQ s e).eval (ProbeQuery.oracleOf t) < e ∧
        (edges.getD ((lowerBoundQ s e).eval (ProbeQuery.oracleOf t)) (0, 0, 0)).2.1 = c then
      (some (edges.getD ((lowerBoundQ s e).eval (ProbeQuery.oracleOf t)) (0, 0, 0)).2.2,
        (lowerBoundQ s e).countQueries (ProbeQuery.oracleOf t) + 1)
      else (none, (lowerBoundQ s e).countQueries (ProbeQuery.oracleOf t) + 1)).1 = some v ↔ _
    rw [hev]
    constructor
    · intro h
      split_ifs at h with hcond
      dsimp only at h
      have hveq : (edges.getD k (0, 0, 0)).2.2 = v := Option.some.inj h
      obtain ⟨_, _, hvN, _, _, hpath_v⟩ := hslice u hu k hk_lo hcond.1
      rw [hveq] at hvN hpath_v
      rw [hcond.2] at hpath_v
      exact ⟨hvN, hpath_v⟩
    · rintro ⟨hvN, hvpath⟩
      have hv0 : v ≠ 0 := by
        intro h0v; subst h0v; rw [h0] at hvpath
        have := congrArg List.length hvpath; simp at this
      have hpar_v : parent.getD v 0 = u := by
        have hpar_le := (hpar v hvN hv0).1
        have hnp_v := @nodePath_eq_parent_append parent depth edgeLabel v hv0 (hpar v hvN hv0).2
        rw [ht_copy.2.2.2.2.2.1 v hvN, ht_copy.2.2.2.2.2.1 (parent.getD v 0) hpar_le] at hnp_v
        have hdl := congrArg List.dropLast (hvpath.symm.trans hnp_v)
        rw [List.dropLast_concat, List.dropLast_concat] at hdl
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hu, List.getElem?_eq_getElem hpar_le,
          Option.getD_some, Option.getD_some] at hdl
        have hfin : (⟨u, hu⟩ : Fin V.length) = ⟨parent.getD v 0, hpar_le⟩ :=
          (List.nodup_iff_injective_getElem.mp hnd) hdl
        exact (congrArg Fin.val hfin).symm
      have hel_v : edgeLabel.getD v 0 = c := by
        have hnp_v := @nodePath_eq_parent_append parent depth edgeLabel v hv0 (hpar v hvN hv0).2
        rw [ht_copy.2.2.2.2.2.1 v hvN, hpar_v, ht_copy.2.2.2.2.2.1 u hu] at hnp_v
        have hlast := congrArg (fun l : List ℕ => l.getLast?) (hvpath.symm.trans hnp_v)
        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_singleton] at hlast
        exact (Option.some.inj hlast).symm
      obtain ⟨j, hj_lo, hj_hi, hjeq⟩ := hexist u hu v hvN hv0 hpar_v
      rw [hel_v] at hjeq
      have hj_lab : (edges.getD j (0, 0, 0)).2.1 = c := by rw [hjeq]
      have hk_le_j : k ≤ j := by
        by_contra hgt
        have htrue := hlb_spec.2.2.1 j hj_lo (by omega)
        dsimp only [t] at htrue
        rw [hj_lab, decide_eq_true_eq] at htrue
        omega
      have hj_le_k : j ≤ k := by
        by_contra hlt
        have hfalse := hlb_spec.2.2.2 k (le_refl k) (by omega)
        have hlt_lab := hstrict u hu k j hk_lo (by omega) hj_hi
        dsimp only [t] at hfalse
        rw [hj_lab] at hlt_lab
        exact absurd (decide_eq_true hlt_lab) (by rw [hfalse]; decide)
      have hkj : k = j := by omega
      have hj_e : j < e := hj_hi
      rw [hkj, hjeq]
      simp only [hj_e, and_true, ↓reduceIte]
  have hnone_iff : (findChildEdge edges edgeStart u c).1 = none ↔ V.getD u [] ++ [c] ∉ V := by
    constructor
    · intro hnone hmem
      obtain ⟨v, hvN, hget⟩ := List.mem_iff_getElem.mp hmem
      have hv_getD : V.getD v [] = V.getD u [] ++ [c] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvN, Option.getD_some, hget]
      have hsome := (hsome_iff v).mpr ⟨hvN, hv_getD⟩
      rw [hnone] at hsome
      exact absurd hsome (by simp)
    · intro hnot
      cases hres : (findChildEdge edges edgeStart u c).1 with
      | none => rfl
      | some v =>
        obtain ⟨hvN, hvpath⟩ := (hsome_iff v).mp hres
        have hmem : V.getD v [] ∈ V := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvN, Option.getD_some]
          exact List.getElem_mem hvN
        exact absurd (hvpath ▸ hmem) hnot
  have hsteps_le : (findChildEdge edges edgeStart u c).2 ≤ Nat.log 2 (depth.getD u 0 + 1) + 2 := by
    unfold findChildEdge
    dsimp only
    split_ifs <;> (change (lowerBoundQ s e).countQueries (ProbeQuery.oracleOf t) + 1 ≤ _; omega)
  exact ⟨hsome_iff, hnone_iff, hsteps_le⟩

/-! ### Greedy Factorization (`factorizePattern`, Corollary 1) -/

/-- A single block `P_l = P[offset .. offset + len)` in the greedy factorization `fact(P)`,
represented by CPH node `nodeId`. -/
structure FactorBlock where
  /-- `0`-based start offset in `P`. -/
  offset : ℕ
  /-- Block length `|P_l| ≥ 1`. -/
  len : ℕ
  /-- Node ID in the CPH representing `PD(P_l)`. -/
  nodeId : ℕ

/-- Output of greedy factorization `factorizePattern`. -/
structure FactorizeResult where
  /-- Blocks `P_1, ..., P_k` partitioning `P`. -/
  blocks : List FactorBlock
  /-- Precomputed `PD(P)` array of length `P.length`. -/
  pdP : List ℕ
  /-- Total elementary steps charged during factorization (including online `PD(P)`). -/
  steps : ℕ
  /-- `true` iff every position of `P` was covered (`false` only if `[0] ∉ V`, i.e., empty text). -/
  matchedAll : Bool

/-- Greedy descent from node `u` at local block length `j` along `PD(P[offset..])`,
returning `(nodeId, blockLen, steps)`. -/
def descendFactor (pdP : List ℕ) (edges : List TreeEdge) (edgeStart : List ℕ)
    (offset m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, u, j, st => (u, j, st)
  | fuel + 1, u, j, st =>
    if offset + j < m then
      let raw := pdP.getD (offset + j) 0
      let c := if raw ≤ j then raw else 0
      let (nextOpt, qSt) := findChildEdge edges edgeStart u c
      match nextOpt with
      | some v => descendFactor pdP edges edgeStart offset m fuel v (j + 1) (st + qSt + 1)
      | none => (u, j, st + qSt + 1)
    else (u, j, st)

/-- Specification of `descendFactor`: finds the longest prefix of `pd (P.drop offset)` in `V`
in `≤ (len + 1) * (Nat.log 2 (min m h + 1) + 3)` steps. -/
private theorem descendFactor_spec {α : Type*} [LinearOrder α] (P : List α)
    {V : List (List ℕ)} {parent depth edgeLabel : List ℕ}
    {edges : List TreeEdge} {edgeStart : List ℕ}
    (ht : ValidCPHTree V parent depth edgeLabel edges edgeStart)
    {offset : ℕ} (hoff : offset ≤ P.length) :
    ∀ fuel u j st,
      P.length - (offset + j) ≤ fuel →
      u < V.length →
      offset + j ≤ P.length →
      V.getD u [] = pd ((P.drop offset).take j) →
      let res := descendFactor (pd P) edges edgeStart offset P.length fuel u j st
      res.1 < V.length ∧
      j ≤ res.2.1 ∧
      offset + res.2.1 ≤ P.length ∧
      V.getD res.1 [] = pd ((P.drop offset).take res.2.1) ∧
      (offset + res.2.1 < P.length → pd ((P.drop offset).take (res.2.1 + 1)) ∉ V) ∧
      res.2.2 ≤ st + (res.2.1 - j + 1) * (Nat.log 2 (min P.length (shtHeight V) + 1) + 3) := by
  have ht_copy := ht
  obtain ⟨_, _, _, _, _, _, hdep, _, _, _, _, _⟩ := ht
  intro fuel
  induction fuel with
  | zero =>
    intro u j st hfuel hu hj hpath
    have heq : offset + j = P.length := by omega
    dsimp only [descendFactor]
    exact ⟨hu, le_refl _, by omega, hpath, fun h => by omega, by omega⟩
  | succ fuel ih =>
    intro u j st hfuel hu hj hpath
    dsimp only [descendFactor]
    by_cases hlt : offset + j < P.length
    · simp only [hlt, ↓reduceIte]
      have hraw_eq : (pd P).getD (offset + j) 0 = pdAt P (offset + j) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_pd]; omega),
          Option.getD_some, getElem_pd]
      set c := if (pd P).getD (offset + j) 0 ≤ j then (pd P).getD (offset + j) 0 else 0
      have hc_eq : c = pdAt (P.drop offset) j := by
        dsimp only [c]; rw [hraw_eq, pdAt_drop]
      have htake_succ : pd ((P.drop offset).take (j + 1)) =
          pd ((P.drop offset).take j) ++ [c] := by
        rw [pd_take, pd_take,
          List.take_succ_eq_append_getElem (by rw [length_pd, List.length_drop]; omega),
          getElem_pd, hc_eq]
      have hf := findChildEdge_spec ht_copy hu c
      rcases hfc : findChildEdge edges edgeStart u c with ⟨nextOpt, qSt⟩
      rw [hfc] at hf
      dsimp only at hf ⊢
      obtain ⟨hsome, hnone, hq_le⟩ := hf
      have hu_mem : V.getD u [] ∈ V := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
        exact List.getElem_mem hu
      have hdep_le_h : depth.getD u 0 ≤ shtHeight V := by
        rw [hdep u hu]; exact length_le_shtHeight hu_mem
      have hdep_le_m : depth.getD u 0 ≤ P.length := by
        rw [hdep u hu, hpath, length_pd, List.length_take, List.length_drop]; omega
      have hlog_u : Nat.log 2 (depth.getD u 0 + 1) ≤ Nat.log 2 (min P.length (shtHeight V) + 1) :=
        Nat.log_mono_right (by omega)
      cases nextOpt with
      | some v =>
        dsimp only
        obtain ⟨hvN, hvpath⟩ := (hsome v).mp rfl
        have hvpath' : V.getD v [] = pd ((P.drop offset).take (j + 1)) := by
          rw [hvpath, hpath, htake_succ]
        have hrec := ih v (j + 1) (st + qSt + 1) (by omega) hvN (by omega) hvpath'
        rcases hrc : descendFactor (pd P) edges edgeStart offset P.length fuel v (j + 1)
            (st + qSt + 1) with ⟨u', j', st'⟩
        rw [hrc] at hrec
        dsimp only at hrec ⊢
        obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrec
        have hmul : (j' - j + 1) * (Nat.log 2 (min P.length (shtHeight V) + 1) + 3) =
            (j' - (j + 1) + 1) * (Nat.log 2 (min P.length (shtHeight V) + 1) + 3) +
              (Nat.log 2 (min P.length (shtHeight V) + 1) + 3) := by
          rw [show j' - j + 1 = (j' - (j + 1) + 1) + 1 by omega, Nat.succ_mul]
        exact ⟨r1, by omega, r3, r4, r5, by omega⟩
      | none =>
        have hnot := hnone.mp rfl
        rw [hpath, ← htake_succ] at hnot
        exact ⟨hu, le_refl _, hj, hpath, fun _ => hnot, by simp; omega⟩
    · simp only [hlt, ↓reduceIte]
      exact ⟨hu, le_refl _, hj, hpath, fun h => False.elim h, by omega⟩

/-- Repeatedly extract greedy factors covering `P[offset .. m)`. -/
def factorizeAux (pdP : List ℕ) (edges : List TreeEdge) (edgeStart : List ℕ) (m : ℕ) :
    ℕ → ℕ → List FactorBlock × ℕ × Bool
  | 0, offset => ([], 1, decide (m ≤ offset))
  | fuel + 1, offset =>
    if offset < m then
      let (u, len, dSt) := descendFactor pdP edges edgeStart offset m (m - offset) 0 0 0
      if len = 0 then ([], dSt + 1, false)
      else
        let (rest, rSt, ok) := factorizeAux pdP edges edgeStart m fuel (offset + len)
        ({ offset := offset, len := len, nodeId := u } :: rest, dSt + rSt + 1, ok)
    else ([], 1, true)

/-- Greedy factorization `fact(P)` against any edge-sorted CPH tree (`main.tex:1069-1101`). -/
def factorizePattern {α : Type*} [LinearOrder α] (P : List α)
    (edges : List TreeEdge) (edgeStart : List ℕ) : FactorizeResult :=
  let pdSt := onlinePDBuild P
  let (blocks, fSt, ok) := factorizeAux pdSt.pdArr edges edgeStart P.length P.length 0
  { blocks := blocks, pdP := pdSt.pdArr, steps := pdSt.steps + fSt, matchedAll := ok }

/-- Contiguous partition invariant for a list of `FactorBlock`s covering `[startOff, endOff)`. -/
@[expose] def BlocksPartition (blocks : List FactorBlock) (startOff endOff : ℕ) : Prop :=
  match blocks with
  | [] => startOff = endOff
  | b :: rest => b.offset = startOff ∧ 1 ≤ b.len ∧ BlocksPartition rest (startOff + b.len) endOff

/-- Empty block list partitions `[s, e)` iff `s = e`. -/
theorem blocksPartition_nil_iff (s e : ℕ) : BlocksPartition [] s e ↔ s = e := Iff.rfl

/-- Cons characterization of `BlocksPartition`. -/
theorem blocksPartition_cons_iff (b : FactorBlock) (rest : List FactorBlock) (s e : ℕ) :
    BlocksPartition (b :: rest) s e ↔
      b.offset = s ∧ 1 ≤ b.len ∧ BlocksPartition rest (s + b.len) e := Iff.rfl

/-- Singleton characterization of `BlocksPartition`. -/
theorem blocksPartition_singleton_iff (b : FactorBlock) (s e : ℕ) :
    BlocksPartition [b] s e ↔ b.offset = s ∧ 1 ≤ b.len ∧ s + b.len = e := Iff.rfl

/-- Sum of block lengths equals `endOff - startOff`. -/
theorem blocksPartition_sum_len {blocks : List FactorBlock} {s e : ℕ}
    (hp : BlocksPartition blocks s e) :
    s ≤ e ∧ (blocks.map fun b => b.len).sum = e - s := by
  induction blocks generalizing s with
  | nil => simp [BlocksPartition] at hp; exact ⟨by omega, by simp; omega⟩
  | cons b rest ih =>
    obtain ⟨_, h1, hrest⟩ := hp
    obtain ⟨hle, hsum⟩ := ih hrest
    simp only [List.map_cons, List.sum_cons]
    exact ⟨by omega, by omega⟩

/-- Every block in a partition has `b.offset + b.len ≤ endOff` and `1 ≤ b.len`. -/
theorem blocksPartition_mem_bounds {blocks : List FactorBlock} {s e : ℕ}
    (hp : BlocksPartition blocks s e) :
    ∀ b ∈ blocks, s ≤ b.offset ∧ 1 ≤ b.len ∧ b.offset + b.len ≤ e := by
  induction blocks generalizing s with
  | nil => intro _ h; simp at h
  | cons b0 rest ih =>
    obtain ⟨hoff, h1, hrest⟩ := hp
    obtain ⟨hle, _⟩ := blocksPartition_sum_len hrest
    intro b hb
    rw [List.mem_cons] at hb
    rcases hb with rfl | hr
    · exact ⟨by omega, h1, by omega⟩
    · obtain ⟨a, c, d⟩ := ih hrest b hr
      exact ⟨by omega, c, d⟩

private theorem factorizeAux_spec {α : Type*} [LinearOrder α] (P : List α)
    {V : List (List ℕ)} {parent depth edgeLabel : List ℕ}
    {edges : List TreeEdge} {edgeStart : List ℕ}
    (ht : ValidCPHTree V parent depth edgeLabel edges edgeStart)
    (h0mem : [0] ∈ V) :
    ∀ fuel offset,
      P.length - offset ≤ fuel →
      offset ≤ P.length →
      let res := factorizeAux (pd P) edges edgeStart P.length fuel offset
      res.2.2 = true ∧
      BlocksPartition res.1 offset P.length ∧
      (∀ b ∈ res.1, b.nodeId < V.length ∧
        V.getD b.nodeId [] = pd ((P.drop b.offset).take b.len) ∧
        (b.offset + b.len < P.length → pd ((P.drop b.offset).take (b.len + 1)) ∉ V)) ∧
      res.2.1 ≤ (P.length - offset) *
        (2 * (Nat.log 2 (min P.length (shtHeight V) + 1) + 3) + 1) + 1 := by
  have ht_copy := ht
  obtain ⟨hN1, _, hV0, _, _, _, _, _, _, _, _, _⟩ := ht
  intro fuel
  induction fuel with
  | zero =>
    intro offset hfuel hoff
    have heq : offset = P.length := by omega
    subst heq
    dsimp only [factorizeAux, BlocksPartition]
    exact ⟨by simp, rfl, fun _ h => by simp at h, by omega⟩
  | succ fuel ih =>
    intro offset hfuel hoff
    dsimp only [factorizeAux]
    by_cases hlt : offset < P.length
    · simp only [hlt, ↓reduceIte]
      have hdesc := descendFactor_spec P ht_copy hoff (P.length - offset) 0 0 0 (le_refl _)
        (by omega) (by omega) (by rw [hV0, List.take_zero, pd_nil])
      rcases hd : descendFactor (pd P) edges edgeStart offset P.length (P.length - offset) 0 0 0
        with ⟨u, len, dSt⟩
      rw [hd] at hdesc
      dsimp only at hdesc ⊢
      obtain ⟨huN, _, hlen_le, hupath, hmax, hdSt⟩ := hdesc
      have hlen_pos : 1 ≤ len := by
        by_contra h0
        have hlen0 : len = 0 := by omega
        have hnot := hmax (by omega)
        rw [hlen0] at hnot
        have htake1 : pd ((P.drop offset).take 1) = [0] := by
          apply List.ext_getElem
          · rw [length_pd, List.length_take, List.length_drop]; simp; omega
          · intro k hk _
            have hk0 : k = 0 := by rw [length_pd, List.length_take, List.length_drop] at hk; omega
            subst hk0; rw [getElem_pd]; exact Nat.le_zero.mp (pdAt_le _ 0)
        exact hnot (htake1 ▸ h0mem)
      have hlen_ne : len ≠ 0 := by omega
      simp only [hlen_ne, ↓reduceIte]
      have hrec := ih (offset + len) (by omega) hlen_le
      rcases hr : factorizeAux (pd P) edges edgeStart P.length fuel (offset + len) with
        ⟨rest, rSt, ok⟩
      rw [hr] at hrec
      dsimp only at hrec ⊢
      obtain ⟨hok, hpart, hall, hrSt⟩ := hrec
      refine ⟨hok, ⟨rfl, hlen_pos, hpart⟩, ?_, ?_⟩
      · intro b hb
        rw [List.mem_cons] at hb
        rcases hb with rfl | hbr
        · exact ⟨huN, hupath, hmax⟩
        · exact hall b hbr
      · set L := Nat.log 2 (min P.length (shtHeight V) + 1) + 3
        have h1 : (len + 1) * L ≤ (2 * len) * L := Nat.mul_le_mul_right L (by omega)
        have h2 : (2 * len) * L + len = len * (2 * L + 1) := by
          rw [Nat.mul_add len (2 * L) 1, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm len 2]
        have h3 : len * (2 * L + 1) + (P.length - (offset + len)) * (2 * L + 1) =
            (P.length - offset) * (2 * L + 1) := by
          rw [← Nat.add_mul, show len + (P.length - (offset + len)) = P.length - offset by omega]
        have hdSt' : dSt ≤ (len + 1) * L := by simpa using hdSt
        omega
    · simp only [hlt, ↓reduceIte]
      exact ⟨trivial, by unfold BlocksPartition; omega, fun _ h => by simp at h, by omega⟩

/-- **Corollary 1 (`main.tex:1096-1101`)**:
For any non-empty text CPH tree (`[0] ∈ V`) and any pattern `P` of length `m`, `factorizePattern`
computes the exact greedy factorization `fact(P) = (P_1, ..., P_k)` in
`O(m log(min{m, h}))` steps (`≤ P.length * (2 * Nat.log 2 (min m h + 1) + 11) + 1`). -/
theorem factorizePattern_spec {α : Type*} [LinearOrder α] (P : List α)
    {V : List (List ℕ)} {parent depth edgeLabel : List ℕ}
    {edges : List TreeEdge} {edgeStart : List ℕ}
    (ht : ValidCPHTree V parent depth edgeLabel edges edgeStart)
    (h0mem : [0] ∈ V) :
    let fr := factorizePattern P edges edgeStart
    fr.matchedAll = true ∧
    fr.pdP = pd P ∧
    BlocksPartition fr.blocks 0 P.length ∧
    (∀ b ∈ fr.blocks, b.nodeId < V.length ∧
      V.getD b.nodeId [] = pd ((P.drop b.offset).take b.len) ∧
      (b.offset + b.len < P.length → pd ((P.drop b.offset).take (b.len + 1)) ∉ V)) ∧
    fr.steps ≤ P.length * (2 * Nat.log 2 (min P.length (shtHeight V) + 1) + 11) + 1 := by
  unfold factorizePattern
  dsimp only
  obtain ⟨hpd_eq, _, hpd_st, _⟩ := onlinePDBuild_spec P
  rw [hpd_eq]
  have hf := factorizeAux_spec P ht h0mem P.length 0 (by omega) (Nat.zero_le _)
  rcases hfa : factorizeAux (pd P) edges edgeStart P.length P.length 0 with ⟨blocks, fSt, ok⟩
  rw [hfa] at hf
  dsimp only at hf ⊢
  obtain ⟨hok, hpart, hall, hfSt⟩ := hf
  have hmul : P.length * (2 * (Nat.log 2 (min P.length (shtHeight V) + 1) + 3) + 1) +
      4 * P.length =
      P.length * (2 * Nat.log 2 (min P.length (shtHeight V) + 1) + 11) := by
    rw [Nat.mul_comm 4 P.length, ← Nat.mul_add]
    congr 1
  rw [Nat.sub_zero] at hfSt
  exact ⟨hok, rfl, hpart, hall, by omega⟩

end Factorization

/-! ### Reusable Block-Gluing Verification Lemmas & Ancestor/Block Utilities -/

section PDBlockGluing

variable {α : Type*} [LinearOrder α]

/-- **Block-gluing lemma (`main.tex:1168-1179`)**: if `pd A = pd C`, `pd B = pd D`, and
`pdAt (A ++ B) (|A| + z) = pdAt (C ++ D) (|A| + z)` for every zero position
`z ∈ zeroPositions (pd B)`, then `pd (A ++ B) = pd (C ++ D)`. -/
theorem pd_append_eq_of_zeroPositions {A B C D : List α}
    (hAC : pd A = pd C) (hBD : pd B = pd D)
    (hzeros : ∀ z ∈ zeroPositions (pd B),
      pdAt (A ++ B) (A.length + z) = pdAt (C ++ D) (C.length + z)) :
    pd (A ++ B) = pd (C ++ D) := by
  have hlenAC : A.length = C.length := by
    have := congrArg List.length hAC; rwa [length_pd, length_pd] at this
  have hlenBD : B.length = D.length := by
    have := congrArg List.length hBD; rwa [length_pd, length_pd] at this
  apply List.ext_getElem
  · rw [length_pd, length_pd, List.length_append, List.length_append, hlenAC, hlenBD]
  · intro k hk₁ hk₂
    rw [length_pd, List.length_append] at hk₁
    rw [getElem_pd, getElem_pd]
    rcases Nat.lt_or_ge k A.length with hlt | hge
    · have h1 : pdAt (A ++ B) k = pdAt A k := by
        simpa [List.take_left] using (pdAt_take (A ++ B) (k := A.length) hlt).symm
      have h2 : pdAt (C ++ D) k = pdAt C k := by
        simpa [List.take_left] using (pdAt_take (C ++ D) (k := C.length) (by omega)).symm
      have h3 : (pd A)[k]'(by rw [length_pd]; exact hlt) =
          (pd C)[k]'(by rw [length_pd]; omega) := by simp [hAC]
      rw [getElem_pd, getElem_pd] at h3
      rw [h1, h2, h3]
    · set z := k - A.length
      have hk_eq : k = A.length + z := by omega
      have hk_eqC : k = C.length + z := by omega
      have hzB : z < B.length := by omega
      have hzD : z < D.length := by omega
      have hBz_eq_Dz : pdAt B z = pdAt D z := by
        have h3 : (pd B)[z]'(by rw [length_pd]; exact hzB) =
            (pd D)[z]'(by rw [length_pd]; exact hzD) := by simp [hBD]
        rwa [getElem_pd, getElem_pd] at h3
      by_cases hzero : pdAt B z = 0
      · have hz_mem : z ∈ zeroPositions (pd B) := by
          rw [mem_zeroPositions_iff]
          exact ⟨by rw [length_pd]; exact hzB, by rw [getElem_pd]; exact hzero⟩
        rw [hk_eq, hzeros z hz_mem, ← hk_eqC, hk_eq]
      · have hdrop1 : pdAt B z =
            if pdAt (A ++ B) (A.length + z) ≤ z then pdAt (A ++ B) (A.length + z) else 0 := by
          simpa [List.drop_left] using pdAt_drop (A ++ B) A.length z
        have hdrop2 : pdAt D z =
            if pdAt (C ++ D) (C.length + z) ≤ z then pdAt (C ++ D) (C.length + z) else 0 := by
          simpa [List.drop_left] using pdAt_drop (C ++ D) C.length z
        have hAB : pdAt (A ++ B) (A.length + z) = pdAt B z := by
          split_ifs at hdrop1 with hle
          · exact hdrop1.symm
          · exact absurd hdrop1 hzero
        have hCD : pdAt (C ++ D) (C.length + z) = pdAt D z := by
          split_ifs at hdrop2 with hle
          · exact hdrop2.symm
          · exact absurd (hBz_eq_Dz.trans hdrop2) hzero
        rw [hk_eq, hAB, hBz_eq_Dz, ← hCD, ← hk_eqC, hk_eq]

/-- Inductive multi-block gluing over any contiguous `BlocksPartition blocks 0 m`. -/
theorem pd_take_eq_of_blocks {X P : List α} {blocks : List FactorBlock} {m : ℕ}
    (hXm : m ≤ X.length) (hPm : m ≤ P.length) (hne : blocks ≠ [])
    (hpart : BlocksPartition blocks 0 m)
    (hblocks : ∀ b ∈ blocks,
      pd ((X.drop b.offset).take b.len) = pd ((P.drop b.offset).take b.len))
    (hzeros : ∀ b ∈ blocks.tail, ∀ z ∈ zeroPositions (pd ((P.drop b.offset).take b.len)),
      pdAt X (b.offset + z) = pdAt P (b.offset + z)) :
    pd (X.take m) = pd (P.take m) := by
  have haux : ∀ (bs : List FactorBlock) (endOff : ℕ),
      bs ≠ [] →
      BlocksPartition bs 0 endOff →
      endOff ≤ m →
      (∀ b ∈ bs, pd ((X.drop b.offset).take b.len) = pd ((P.drop b.offset).take b.len)) →
      (∀ b ∈ bs.tail, ∀ z ∈ zeroPositions (pd ((P.drop b.offset).take b.len)),
        pdAt X (b.offset + z) = pdAt P (b.offset + z)) →
      pd (X.take endOff) = pd (P.take endOff) := by
    intro bs
    induction bs using List.reverseRecOn with
    | nil => intro _ hne; exact absurd rfl hne
    | append_singleton init bLast ih =>
      intro endOff _ hbp hend hbl hzr
      cases init with
      | nil =>
        simp only [List.nil_append, BlocksPartition] at hbp
        obtain ⟨hoff, _, heq⟩ := hbp
        have hlen_eq : bLast.len = endOff := by omega
        have hb0 := hbl bLast List.mem_cons_self
        rw [hoff, hlen_eq, List.drop_zero, List.drop_zero] at hb0
        exact hb0
      | cons b0 rest =>
        have hsplit_part : ∀ (l : List FactorBlock) (s : ℕ),
            BlocksPartition (l ++ [bLast]) s endOff →
            BlocksPartition l s bLast.offset ∧ 1 ≤ bLast.len ∧
              bLast.offset + bLast.len = endOff := by
          intro l
          induction l with
          | nil =>
            intro s hp
            simp only [List.nil_append, BlocksPartition] at hp
            exact ⟨hp.1.symm, hp.2.1, hp.1 ▸ hp.2.2⟩
          | cons bh bt ih_l =>
            intro s hp
            simp only [List.cons_append, BlocksPartition] at hp
            obtain ⟨hbp_t, hlen1, hend_eq⟩ := ih_l (s + bh.len) hp.2.2
            exact ⟨⟨hp.1, hp.2.1, hbp_t⟩, hlen1, hend_eq⟩
        obtain ⟨hpart_init, hlen_last, hend_eq⟩ := hsplit_part (b0 :: rest) 0 hbp
        have hpd_init : pd (X.take bLast.offset) = pd (P.take bLast.offset) :=
          ih bLast.offset (List.cons_ne_nil _ _) hpart_init (by omega)
            (fun b hb => hbl b (List.mem_append_left _ hb))
            (fun b hb => hzr b (by
              simp only [List.cons_append, List.tail_cons] at hb ⊢
              exact List.mem_append_left _ hb))
        have hpd_last : pd ((X.drop bLast.offset).take bLast.len) =
            pd ((P.drop bLast.offset).take bLast.len) :=
          hbl bLast (List.mem_append_right _ List.mem_cons_self)
        have hX_split : X.take endOff =
            X.take bLast.offset ++ (X.drop bLast.offset).take bLast.len := by
          rw [← hend_eq, List.take_add]
        have hP_split : P.take endOff =
            P.take bLast.offset ++ (P.drop bLast.offset).take bLast.len := by
          rw [← hend_eq, List.take_add]
        rw [hX_split, hP_split]
        refine pd_append_eq_of_zeroPositions hpd_init hpd_last ?_
        intro z hz
        rw [hpd_last] at hz
        have hz_lt : z < bLast.len := by
          have := ((mem_zeroPositions_iff _ z).mp hz).1
          rw [length_pd, List.length_take, List.length_drop] at this; omega
        have hlenX : (X.take bLast.offset).length = bLast.offset := by rw [List.length_take]; omega
        have hlenP : (P.take bLast.offset).length = bLast.offset := by rw [List.length_take]; omega
        rw [hlenX, hlenP, ← hX_split, ← hP_split,
          pdAt_take X (by omega : bLast.offset + z < endOff),
          pdAt_take P (by omega : bLast.offset + z < endOff)]
        exact hzr bLast (by simp) z hz
  exact haux blocks m hne hpart (le_refl m) hblocks hzeros

/-- Walk non-root ancestors of `cur` (`fuel` hops, stopping at `0`) collecting `cur` and its
ancestors in strictly decreasing depth order. -/
def collectNonRootAncs (parent : List ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, cur =>
    if cur = 0 then []
    else cur :: collectNonRootAncs parent fuel (parent.getD cur 0)

/-- Specification of `collectNonRootAncs`: returns every non-root ancestor `v` of `cur` (including
`cur` itself when `cur ≠ 0`), duplicate-free, of length `= depth[cur]`. -/
theorem collectNonRootAncs_spec {parent depth : List ℕ} {N : ℕ}
    (hd0 : depth.getD 0 0 = 0)
    (hpar : ∀ u < N, u ≠ 0 → parent.getD u 0 < N ∧
      depth.getD u 0 = depth.getD (parent.getD u 0) 0 + 1) :
    ∀ fuel cur,
      cur < N →
      depth.getD cur 0 ≤ fuel →
      let ancs := collectNonRootAncs parent fuel cur
      ancs.length = depth.getD cur 0 ∧
      ancs.Nodup ∧
      (∀ v ∈ ancs, 1 ≤ v ∧ v < N ∧ depth.getD v 0 ≤ depth.getD cur 0 ∧ IsTreeAnc parent v cur) ∧
      (∀ v, 1 ≤ v → v < N → IsTreeAnc parent v cur → v ∈ ancs) := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur hcur hfuel
    have hcur0 : cur = 0 := by
      by_contra hne; have := (hpar cur hcur hne).2; omega
    subst hcur0
    dsimp only [collectNonRootAncs]
    refine ⟨hd0.symm, List.nodup_nil, fun _ h => by simp at h, fun v hv1 _ ha => ?_⟩
    cases ha with
    | refl => omega
    | step h => exact absurd rfl h
  | succ fuel ih =>
    intro cur hcur hfuel
    dsimp only [collectNonRootAncs]
    by_cases h0 : cur = 0
    · subst h0
      simp only [↓reduceIte]
      refine ⟨hd0.symm, List.nodup_nil, fun _ h => by simp at h, fun v hv1 _ ha => ?_⟩
      cases ha with
      | refl => omega
      | step h => exact absurd rfl h
    · simp only [h0, ↓reduceIte]
      obtain ⟨hpN, hpd⟩ := hpar cur hcur h0
      have hrec := ih (parent.getD cur 0) hpN (by omega)
      dsimp only at hrec
      obtain ⟨rlen, rnd, rmem, rcomp⟩ := hrec
      have hnotmem : cur ∉ collectNonRootAncs parent fuel (parent.getD cur 0) := by
        intro hm
        have := (rmem cur hm).2.2.1
        omega
      refine ⟨by rw [List.length_cons, rlen, hpd], List.nodup_cons.mpr ⟨hnotmem, rnd⟩, ?_, ?_⟩
      · intro v hv
        rw [List.mem_cons] at hv
        rcases hv with rfl | hr
        · exact ⟨by omega, hcur, le_refl _, IsTreeAnc.refl _⟩
        · obtain ⟨h1, h2, h3, h4⟩ := rmem v hr
          exact ⟨h1, h2, by omega, IsTreeAnc.step h0 h4⟩
      · intro v hv1 hvN ha
        cases ha with
        | refl => exact List.mem_cons_self
        | step _ hpa => exact List.mem_cons_of_mem cur (rcomp v hv1 hvN hpa)

/-- Precompute block-local zero positions `Z_{PD(P_l)}` for a single block from `pdP`. -/
def blockZeroPositionsAux (pdP : List ℕ) (offset : ℕ) : ℕ → List ℕ
  | 0 => []
  | j + 1 =>
    let prev := blockZeroPositionsAux pdP offset j
    let raw := pdP.getD (offset + j) 0
    if raw ≤ j then
      if raw = 0 then prev ++ [j] else prev
    else prev ++ [j]

/-- Helper: two strictly increasing lists of naturals with the same elements are equal. -/
private theorem eq_of_mem_iff_pairwise_lt : ∀ {l₁ l₂ : List ℕ},
    l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => absurd ((h y).mpr List.mem_cons_self) List.not_mem_nil
  | x :: _, [], _, _, h => absurd ((h x).mp List.mem_cons_self) List.not_mem_nil
  | x :: xs, y :: ys, h1, h2, h => by
    obtain ⟨hx_lt, hxs⟩ := List.pairwise_cons.mp h1
    obtain ⟨hy_lt, hys⟩ := List.pairwise_cons.mp h2
    have hxy : x = y := by
      have hx_in := (h x).mp List.mem_cons_self
      have hy_in := (h y).mpr List.mem_cons_self
      rw [List.mem_cons] at hx_in hy_in
      rcases hx_in with rfl | hxy'
      · rfl
      · rcases hy_in with rfl | hyx'
        · rfl
        · exact absurd (lt_trans (hy_lt x hxy') (hx_lt y hyx')) (lt_irrefl y)
    subst hxy
    congr 1
    refine eq_of_mem_iff_pairwise_lt hxs hys fun z => ?_
    have hz := h z
    rw [List.mem_cons, List.mem_cons] at hz
    constructor
    · intro hzx
      rcases hz.mp (Or.inr hzx) with rfl | hzy
      · exact absurd (hx_lt z hzx) (lt_irrefl z)
      · exact hzy
    · intro hzy
      rcases hz.mpr (Or.inr hzy) with rfl | hzx
      · exact absurd (hy_lt z hzy) (lt_irrefl z)
      · exact hzx

/-- Specification of `blockZeroPositionsAux`. -/
theorem blockZeroPositionsAux_spec (P : List α) (offset : ℕ) :
    ∀ k, offset + k ≤ P.length →
      blockZeroPositionsAux (pd P) offset k = zeroPositions (pd ((P.drop offset).take k)) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [blockZeroPositionsAux, List.take_zero, pd_nil]
    symm; rw [List.eq_nil_iff_forall_not_mem]
    intro z hz; exact absurd ((mem_zeroPositions_iff [] z).mp hz).1 (by simp)
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    dsimp only [blockZeroPositionsAux]
    rw [hprev]
    have hraw : (pd P).getD (offset + k) 0 = pdAt P (offset + k) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_pd]; omega),
        Option.getD_some, getElem_pd]
    have hpd_k : pdAt ((P.drop offset).take (k + 1)) k =
        if pdAt P (offset + k) ≤ k then pdAt P (offset + k) else 0 := by
      rw [pdAt_take _ (Nat.lt_succ_self k), pdAt_drop]
    have htake : pd ((P.drop offset).take (k + 1)) =
        pd ((P.drop offset).take k) ++ [pdAt ((P.drop offset).take (k + 1)) k] := by
      rw [pd_take, pd_take,
        List.take_succ_eq_append_getElem (by rw [length_pd, List.length_drop]; omega),
        getElem_pd, pdAt_take _ (Nat.lt_succ_self k)]
    have hlen_k : (pd ((P.drop offset).take k)).length = k := by
      rw [length_pd, List.length_take, List.length_drop]; omega
    have hzero_append : ∀ (u : List ℕ) (x : ℕ),
        zeroPositions (u ++ [x]) =
          if x = 0 then zeroPositions u ++ [u.length] else zeroPositions u := by
      intro u x
      have hpw1 : (zeroPositions (u ++ [x])).Pairwise (· < ·) := pairwise_lt_zeroPositions _
      have hpw2 : (if x = 0 then zeroPositions u ++ [u.length] else zeroPositions u).Pairwise
          (· < ·) := by
        split_ifs
        · rw [List.pairwise_append]
          exact ⟨pairwise_lt_zeroPositions u, List.pairwise_singleton _ _,
            fun a ha b hb => by
              rw [List.mem_singleton] at hb; subst hb
              exact ((mem_zeroPositions_iff u a).mp ha).1⟩
        · exact pairwise_lt_zeroPositions u
      refine eq_of_mem_iff_pairwise_lt hpw1 hpw2 fun z => ?_
      rw [mem_zeroPositions_iff]
      split_ifs with hx0
      · rw [List.mem_append, mem_zeroPositions_iff, List.mem_singleton]
        constructor
        · rintro ⟨hz1, hz2⟩
          rw [List.length_append, List.length_singleton] at hz1
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hz1) with hlt | rfl
          · left; refine ⟨hlt, ?_⟩
            simpa [List.getElem_append_left hlt] using hz2
          · right; rfl
        · rintro (⟨hlt, hv⟩ | rfl)
          · exact ⟨by rw [List.length_append]; omega,
              by simpa [List.getElem_append_left hlt] using hv⟩
          · exact ⟨by rw [List.length_append]; simp, by simp [hx0]⟩
      · rw [mem_zeroPositions_iff]
        constructor
        · rintro ⟨hz1, hz2⟩
          rw [List.length_append, List.length_singleton] at hz1
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hz1) with hlt | rfl
          · exact ⟨hlt, by simpa [List.getElem_append_left hlt] using hz2⟩
          · simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
              List.getElem_cons_zero] at hz2
            exact absurd hz2 hx0
        · rintro ⟨hlt, hv⟩
          exact ⟨by rw [List.length_append]; omega,
            by simpa [List.getElem_append_left hlt] using hv⟩
    rw [htake, hzero_append, hlen_k, hpd_k, hraw]
    by_cases hle : pdAt P (offset + k) ≤ k
    · simp only [hle, ↓reduceIte]
    · simp only [hle, ↓reduceIte]

/-- Pick the minimum-length block from a non-empty list of blocks. -/
def minLenBlock : List FactorBlock → FactorBlock
  | [] => { offset := 0, len := 0, nodeId := 0 }
  | [b] => b
  | b :: rest =>
    let best := minLenBlock rest
    if b.len ≤ best.len then b else best

/-- Specification of `minLenBlock`. -/
theorem minLenBlock_spec : ∀ bs : List FactorBlock, bs ≠ [] →
    minLenBlock bs ∈ bs ∧ ∀ b ∈ bs, (minLenBlock bs).len ≤ b.len
  | [], h => absurd rfl h
  | [b], _ => ⟨List.mem_cons_self, fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; exact le_refl _⟩
  | b :: b2 :: rest, _ => by
    have ih := minLenBlock_spec (b2 :: rest) (List.cons_ne_nil _ _)
    dsimp only [minLenBlock]
    split_ifs with hle
    · refine ⟨List.mem_cons_self, fun x hx => ?_⟩
      rw [List.mem_cons] at hx
      rcases hx with rfl | hr
      · exact le_refl _
      · exact le_trans hle (ih.2 x hr)
    · refine ⟨List.mem_cons_of_mem b ih.1, fun x hx => ?_⟩
      rw [List.mem_cons] at hx
      rcases hx with rfl | hr
      · omega
      · exact ih.2 x hr

/-- Helper: `c * bs.length ≤ (bs.map (·.len)).sum` when `∀ b ∈ bs, c ≤ b.len`. -/
theorem mul_length_le_sum_len (c : ℕ) : ∀ bs : List FactorBlock,
    (∀ b ∈ bs, c ≤ b.len) → c * bs.length ≤ (bs.map fun b => b.len).sum
  | [], _ => by simp
  | b :: rest, h => by
    have h1 := h b List.mem_cons_self
    have h2 := mul_length_le_sum_len c rest (fun x hx => h x (List.mem_cons_of_mem b hx))
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ]
    omega

/-- Helper: any element of a `List ℕ` is `≤` its sum. -/
theorem mem_le_list_sum : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.sum
  | [], _, h => absurd h List.not_mem_nil
  | a :: rest, x, hx => by
    rw [List.mem_cons] at hx
    rcases hx with rfl | hr
    · simp
    · have := mem_le_list_sum rest x hr; simp; omega

end PDBlockGluing

end

end Papers.arxiv_2106_01595
