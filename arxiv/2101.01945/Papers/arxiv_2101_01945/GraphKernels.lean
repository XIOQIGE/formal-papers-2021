module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Casel, Markus L. Schmid,
   "Fine-Grained Complexity of Regular Path Queries", arXiv:2101.01945,
   https://arxiv.org/abs/2101.01945, DOI: https://doi.org/10.46298/lmcs-19(4:15)2023. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01945.ProductGraph
public import Papers.arxiv_2101_01945.RAMEnum

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reusable Word-RAM Graph Kernels, CSR Specifications, and Lemma 2.2

This module provides reusable verification infrastructure and verified linear-time Word-RAM graph
kernels shared across Sections 2, 3, 5, 6, and 7:

1. Structured loop-invariant lemmas for `RAMProg.forRange` and `RAMProg.whileFuel`.
2. Abstract CSR graph representation `CSRGraph` and exact specification `encodeAdjGraph_spec`
   connecting `encodeAdjGraph G` to the semantic `AdjSigmaGraph` edges.
3. Verified 3-pass CSR reversal `reverseCSRProg` (for unlabeled CSR graphs in memory) and
   **Lemma 2.2 (`reversalLemma`)** (`reverseGraphRAM` reversing any `AdjSigmaGraph` in `O(|G|)`).
4. Verified multi-source tag-propagating BFS `bfsTagProg` running in `O(N + M)` on any `CSRGraph`.

## Main results

- `encodeAdjGraph_spec`: exact CSR offset/target semantics of `encodeAdjGraph`.
- `reverseCSRProg_spec`: 3-pass CSR reversal in `O(N + M)` steps.
- `reversalLemma`: Lemma 2.2 of `arXiv:2101.01945` (Word-RAM `O(|G|)` reversal of `Σ`-graphs).
- `bfsTagProg_spec`: multi-source tag-propagating BFS in `O(N + M)` steps.
-/

public section

namespace Papers.arxiv_2101_01945

/-! ### Reusable `RAMProg` Loop-Invariant Combinators -/

namespace RAMProg

/-- Generalized invariant rule for `execFor` starting from arbitrary offset `start`. -/
theorem execFor_inv_from (rIdx : ℕ) (runBody : RAMState → RAMState × ℕ × ℕ)
    (Inv : ℕ → RAMState → Prop) (sc : ℕ → ℕ) (wb : ℕ)
    (hstep : ∀ i st, Inv i st →
      let (st', s, m) := runBody (st.setReg rIdx i)
      Inv (i + 1) st' ∧ s ≤ sc i ∧ m ≤ wb) :
    ∀ rem start st, Inv start st →
      let (st', s, m) := execFor rIdx runBody rem start st
      Inv (start + rem) st' ∧
      s ≤ rem + ∑ k ∈ Finset.range rem, sc (start + k) ∧
      m ≤ max (start + rem) wb
  | 0, start, st, hinv => by
    simp only [RAMProg.execFor_zero, Nat.add_zero, Finset.range_zero,
      Finset.sum_empty, le_refl, Nat.zero_le, and_self, hinv]
  | rem + 1, start, st, hinv => by
    dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
    obtain ⟨hinv1, hs1, hm1⟩ := hstep start st hinv
    obtain ⟨hinv2, hs2, hm2⟩ :=
      execFor_inv_from rIdx runBody Inv sc wb hstep rem (start + 1)
        (runBody (st.setReg rIdx start)).1 hinv1
    have hsum : ∑ k ∈ Finset.range (rem + 1), sc (start + k) =
        sc start + ∑ k ∈ Finset.range rem, sc (start + 1 + k) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero, add_comm (∑ _ ∈ _, _)]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by congr 1; omega
    have hadd : start + 1 + rem = start + (rem + 1) := by omega
    rw [hadd] at hinv2 hm2
    refine ⟨hinv2, ?_, ?_⟩
    · rw [hsum]; omega
    · refine max_le (by omega) (max_le (hm1.trans (le_max_right _ _)) hm2)

/-- Clean invariant rule for `execFor` starting at `0`. -/
theorem execFor_inv (rIdx : ℕ) (runBody : RAMState → RAMState × ℕ × ℕ)
    (N : ℕ) (Inv : ℕ → RAMState → Prop) (sc : ℕ → ℕ) (wb : ℕ)
    (hstep : ∀ i < N, ∀ st, Inv i st →
      let (st', s, m) := runBody (st.setReg rIdx i)
      Inv (i + 1) st' ∧ s ≤ sc i ∧ m ≤ wb)
    (st : RAMState) (h0 : Inv 0 st) :
    let (st', s, m) := execFor rIdx runBody N 0 st
    Inv N st' ∧ s ≤ N + ∑ k ∈ Finset.range N, sc k ∧ m ≤ max N wb := by
  suffices h : ∀ rem start st, start + rem ≤ N → Inv start st →
      let (st', s, m) := execFor rIdx runBody rem start st
      Inv (start + rem) st' ∧
      s ≤ rem + ∑ k ∈ Finset.range rem, sc (start + k) ∧
      m ≤ max (start + rem) wb by
    have h' := h N 0 st (by omega) h0
    simpa only [Nat.zero_add] using h'
  intro rem
  induction rem with
  | zero =>
    intro start st _ hinv
    simp only [RAMProg.execFor_zero, Nat.add_zero, Finset.range_zero,
      Finset.sum_empty, le_refl, Nat.zero_le, and_self, hinv]
  | succ rem ih =>
    intro start st hle hinv
    dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
    obtain ⟨hinv1, hs1, hm1⟩ := hstep start (by omega) st hinv
    obtain ⟨hinv2, hs2, hm2⟩ := ih (start + 1) (runBody (st.setReg rIdx start)).1 (by omega) hinv1
    have hsum : ∑ k ∈ Finset.range (rem + 1), sc (start + k) =
        sc start + ∑ k ∈ Finset.range rem, sc (start + 1 + k) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero, add_comm (∑ _ ∈ _, _)]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by congr 1; omega
    have hadd : start + 1 + rem = start + (rem + 1) := by omega
    rw [hadd] at hinv2 hm2
    refine ⟨hinv2, ?_, ?_⟩
    · rw [hsum]; omega
    · exact max_le (by omega) (max_le (hm1.trans (le_max_right _ _)) hm2)

/-- Variant-based invariant rule for `execWhile`: if a potential `V st` strictly decreases on each
active iteration and `V st < fuel`, the loop terminates with `cond = 0`, preserving `Inv`. -/
theorem execWhile_inv (cond : RAMExpr) (inp : RAMInput) (runBody : RAMState → RAMState × ℕ × ℕ)
    (Inv : RAMState → Prop) (V : RAMState → ℕ) (sb wb : ℕ)
    (hcondMax : ∀ st, Inv st → cond.maxVal inp st.regs ≤ wb)
    (hstep : ∀ st, Inv st → cond.eval inp st.regs ≠ 0 →
      let (st', s, m) := runBody st
      Inv st' ∧ V st' < V st ∧ s ≤ sb ∧ m ≤ wb) :
    ∀ fuel st, Inv st → V st < fuel →
      let (st', s, m) := execWhile cond inp runBody fuel st
      Inv st' ∧ cond.eval inp st'.regs = 0 ∧
      s ≤ (V st + 1) * (1 + cond.ops + sb) ∧ m ≤ wb
  | 0, _, _, hv => by omega
  | fuel + 1, st, hinv, hv => by
    dsimp only [RAMProg.execWhile_zero, RAMProg.execWhile_succ]
    split_ifs with hc
    · refine ⟨hinv, hc, ?_, hcondMax st hinv⟩
      have : 1 + cond.ops ≤ 1 * (1 + cond.ops + sb) := by omega
      exact this.trans (Nat.mul_le_mul_right _ (by omega))
    · obtain ⟨hinv1, hv1, hs1, hm1⟩ := hstep st hinv hc
      obtain ⟨hinv2, hc2, hs2, hm2⟩ :=
        execWhile_inv cond inp runBody Inv V sb wb hcondMax hstep fuel (runBody st).1 hinv1
          (by omega)
      refine ⟨hinv2, hc2, ?_, max_le (hcondMax st hinv) (max_le hm1 hm2)⟩
      have hmul : (V (runBody st).1 + 1) * (1 + cond.ops + sb) + (1 + cond.ops + sb) ≤
          (V st + 1) * (1 + cond.ops + sb) := by
        have hle : V (runBody st).1 + 1 + 1 ≤ V st + 1 := by omega
        calc (V (runBody st).1 + 1) * (1 + cond.ops + sb) + (1 + cond.ops + sb)
            = (V (runBody st).1 + 1 + 1) * (1 + cond.ops + sb) := by ring
          _ ≤ (V st + 1) * (1 + cond.ops + sb) := Nat.mul_le_mul_right _ hle
      omega

end RAMProg

/-! ### List Scanl / Flatten Lemmas and Exact CSR Specification of `encodeAdjGraph` -/

private theorem scanl_add_length_getD (lists : List (List ℕ)) :
    ∀ i ≤ lists.length,
      (lists.scanl (fun acc l ↦ acc + l.length) 0).getD i 0 =
        ((lists.take i).map List.length).sum := by
  suffices h : ∀ (acc : ℕ) (ls : List (List ℕ)) (i : ℕ), i ≤ ls.length →
      (ls.scanl (fun a l ↦ a + l.length) acc).getD i 0 =
        acc + ((ls.take i).map List.length).sum by
    intro i hi; simpa using h 0 lists i hi
  intro acc ls
  induction ls generalizing acc with
  | nil =>
    intro i hi
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0; simp
  | cons hd tl ih =>
    intro i hi
    cases i with
    | zero => simp
    | succ i' =>
      simp only [List.scanl_cons, List.getD_cons_succ, List.take_succ_cons, List.map_cons,
        List.sum_cons]
      rw [ih (acc + hd.length) i' (by simpa using hi)]
      omega

private theorem flatten_getD_eq (lists : List (List ℕ)) :
    ∀ (i : ℕ) (hi : i < lists.length) (k : ℕ) (hk : k < lists[i].length),
      lists.flatten.getD (((lists.take i).map List.length).sum + k) 0 = lists[i][k] := by
  induction lists with
  | nil => intro _ hi; simp at hi
  | cons hd tl ih =>
    intro i hi k hk
    cases i with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatten_cons,
        List.getElem_cons_zero] at hk ⊢
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
      rfl
    | succ i' =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons,
        List.getElem_cons_succ] at hk ⊢
      rw [Nat.add_assoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_add_right _ _)]
      have hsub : hd.length + (((tl.take i').map List.length).sum + k) - hd.length =
          ((tl.take i').map List.length).sum + k := by omega
      rw [hsub, ← List.getD_eq_getElem?_getD]
      exact ih i' (by simpa using hi) k hk

/-- Abstract unlabeled CSR graph on vertices `{0, ..., numVerts - 1}` stored via `off` and `dst`. -/
structure CSRGraph where
  /-- Number of vertices `|V|`. -/
  numVerts : ℕ
  /-- CSR offset array (`off u .. off (u + 1)` indexes outgoing arcs of `u`). -/
  off : ℕ → ℕ
  /-- CSR destination array storing target vertex for each arc index. -/
  dst : ℕ → ℕ
  hoff0 : off 0 = 0
  hmono : ∀ u < numVerts, off u ≤ off (u + 1)
  hdst : ∀ p < off numVerts, dst p < numVerts

namespace CSRGraph

/-- Total number of stored arcs `off[numVerts]`. -/
@[expose] def numEdges (G : CSRGraph) : ℕ := G.off G.numVerts

theorem numEdges_eq (G : CSRGraph) :
    numEdges G = G.off G.numVerts := rfl

/-- Directed edge relation `(u, v)` present in the CSR adjacency slice of `u`. -/
@[expose] def hasEdge (G : CSRGraph) (u v : ℕ) : Prop :=
  u < G.numVerts ∧ ∃ p, G.off u ≤ p ∧ p < G.off (u + 1) ∧ G.dst p = v

/-- Reflexive-transitive reachability in `G`. -/
@[expose] def reaches (G : CSRGraph) (u v : ℕ) : Prop :=
  u < G.numVerts ∧ v < G.numVerts ∧ Relation.ReflTransGen G.hasEdge u v

theorem off_le_numEdges (G : CSRGraph) : ∀ u ≤ G.numVerts, G.off u ≤ G.numEdges := by
  intro u hu
  have hgen : ∀ d u, u + d = G.numVerts → G.off u ≤ G.off (u + d) := by
    intro d
    induction d with
    | zero => intro _ _; exact le_rfl
    | succ d ih =>
      intro u h
      have h1 := G.hmono u (by omega)
      have h2 := ih (u + 1) (by omega)
      have heq : u + 1 + d = u + (d + 1) := by omega
      rw [heq] at h2
      exact h1.trans h2
  have h3 := hgen (G.numVerts - u) u (by omega)
  have heq : u + (G.numVerts - u) = G.numVerts := by omega
  rw [heq] at h3
  exact h3

theorem hasEdge_snd_lt (G : CSRGraph) {u v : ℕ} (h : G.hasEdge u v) : v < G.numVerts := by
  obtain ⟨hu, p, _, hp, rfl⟩ := h
  exact G.hdst p (hp.trans_le (G.off_le_numEdges (u + 1) hu))

theorem sum_outDeg (G : CSRGraph) :
    ∑ u ∈ Finset.range G.numVerts, (G.off (u + 1) - G.off u) = G.numEdges := by
  suffices h : ∀ n ≤ G.numVerts,
      ∑ u ∈ Finset.range n, (G.off (u + 1) - G.off u) = G.off n by
    exact h G.numVerts le_rfl
  intro n
  induction n with
  | zero => intro _; simp [G.hoff0]
  | succ n ih =>
    intro hle
    rw [Finset.sum_range_succ, ih (by omega)]
    have hmon := G.hmono n (by omega)
    omega

end CSRGraph

/-- Exact CSR specification of `encodeAdjGraph G`: relates every bank cell directly to `G.adj`
and `G.toSigmaGraph`. -/
theorem encodeAdjGraph_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (G : AdjSigmaGraph Sym) :
    let inp := encodeAdjGraph G
    let K := Fintype.card Sym + 1
    let M := G.toSigmaGraph.edges.card
    inp.bankLen 0 = 3 ∧
    inp.bankLen 1 = G.numVerts * K + 1 ∧
    inp.bankLen 2 = M ∧
    inp.read 0 0 = G.numVerts ∧
    inp.read 0 1 = K ∧
    inp.read 0 2 = M ∧
    inp.read 1 0 = 0 ∧
    inp.read 1 (G.numVerts * K) = M ∧
    (∀ idx < G.numVerts * K, inp.read 1 idx ≤ inp.read 1 (idx + 1)) ∧
    (∀ p < M, inp.read 2 p < G.numVerts) ∧
    (∀ (u : Fin G.numVerts) (c : Fin K),
      inp.read 1 (u.val * K + c.val + 1) - inp.read 1 (u.val * K + c.val) =
        (G.adj u (optionCode.symm c)).length) ∧
    (∀ (u : Fin G.numVerts) (c : Fin K) (v : Fin G.numVerts),
      (u, optionCode.symm c, v) ∈ G.toSigmaGraph.edges ↔
        ∃ p, inp.read 1 (u.val * K + c.val) ≤ p ∧
             p < inp.read 1 (u.val * K + c.val + 1) ∧
             inp.read 2 p = v.val) ∧
    G.numVerts * K + 1 ≤ inp.baseBound ∧ M ≤ inp.baseBound ∧ K ≤ inp.baseBound := by
  set K := Fintype.card Sym + 1
  set lists : List (List ℕ) :=
    (List.finRange G.numVerts).flatMap fun u ↦
      (List.finRange K).map fun c ↦
        (G.adj u (optionCode.symm c)).map Fin.val
  have hlen_lists : lists.length = G.numVerts * K := by
    simp [lists, List.length_flatMap]
  have hget_lists : ∀ (u : Fin G.numVerts) (c : Fin K),
      lists[u.val * K + c.val]'(by
        rw [hlen_lists]
        have hu := u.isLt; have hc := c.isLt
        calc u.val * K + c.val < u.val * K + K := by omega
          _ = (u.val + 1) * K := by ring
          _ ≤ G.numVerts * K := Nat.mul_le_mul_right K hu) =
      (G.adj u (optionCode.symm c)).map Fin.val := by
    intro u c
    have hflat : ∀ (us : List (Fin G.numVerts)) (f : Fin G.numVerts → List (List ℕ))
        (hflen : ∀ x, (f x).length = K) (i j : ℕ) (hi : i < us.length) (hj : j < K),
        (us.flatMap f)[i * K + j]'(by
          have hL : (us.flatMap f).length = us.length * K := by
            simp [List.length_flatMap, hflen]
          rw [hL]
          calc i * K + j < i * K + K := by omega
            _ = (i + 1) * K := by ring
            _ ≤ us.length * K := Nat.mul_le_mul_right K hi) =
        (f us[i])[j]'(by rw [hflen]; exact hj) := by
      intro us f hflen
      induction us with
      | nil => intro _ _ hi; simp at hi
      | cons hd tl ih =>
        intro i j hi hj
        cases i with
        | zero =>
          simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
          rw [List.getElem_append_left (by rw [hflen]; exact hj)]
        | succ i' =>
          simp only [List.flatMap_cons, List.getElem_cons_succ]
          have hge : (f hd).length ≤ (i' + 1) * K + j := by
            rw [hflen]; calc K ≤ 1 * K := by omega
              _ ≤ (i' + 1) * K := Nat.mul_le_mul_right K (by omega)
              _ ≤ (i' + 1) * K + j := Nat.le_add_right _ _
          rw [List.getElem_append_right hge]
          have hsub : (i' + 1) * K + j - (f hd).length = i' * K + j := by
            rw [hflen]; ring_nf; omega
          simp only [hsub]
          exact ih i' j (by simpa using hi) hj
    have hspec := hflat (List.finRange G.numVerts)
      (fun u ↦ (List.finRange K).map fun c ↦ (G.adj u (optionCode.symm c)).map Fin.val)
      (fun _ ↦ by simp) u.val c.val (by simp) c.isLt
    simpa [lists] using hspec
  have hsum_flatMap : ∀ (l : List (Fin G.numVerts)) (f : Fin G.numVerts → List ℕ),
      (l.flatMap f).sum = (l.map fun x ↦ (f x).sum).sum := by
    intro l f
    induction l with
    | nil => rfl
    | cons hd tl ih => simp [List.flatMap_cons, List.sum_append, ih]
  have hflat_len : lists.flatten.length = G.toSigmaGraph.edges.card := by
    rw [G.card_toSigmaGraph_edges, List.length_flatten]
    simp only [lists, List.map_flatMap, List.map_map, Function.comp_def, List.length_map]
    rw [hsum_flatMap, ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Fin.sum_univ_def]
    exact Equiv.sum_comp optionCode.symm (fun x ↦ (G.adj u x).length)
  have hoffs_len : (lists.scanl (fun acc l ↦ acc + l.length) 0).length = G.numVerts * K + 1 := by
    simp [hlen_lists]
  have hoff_read : ∀ idx ≤ G.numVerts * K,
      (encodeAdjGraph G).read 1 idx = ((lists.take idx).map List.length).sum := by
    intro idx hidx
    have hlt : idx < (lists.scanl (fun acc l ↦ acc + l.length) 0).length := by omega
    dsimp only [RAMInput.read_eq, encodeAdjGraph_eq, csrLists_eq]
    change (if (1 : ℕ) < 3 ∧ idx < (lists.scanl (fun acc l ↦ acc + l.length) 0).length then
      (if (1 : ℕ) = 0 then _ else if (1 : ℕ) = 1 then
        (lists.scanl (fun acc l ↦ acc + l.length) 0).getD idx 0 else _) else 0) = _
    simp only [show (1 : ℕ) < 3 by omega, hlt, true_and, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
    exact scanl_add_length_getD lists idx (by omega)
  have hdst_read : ∀ p < G.toSigmaGraph.edges.card,
      (encodeAdjGraph G).read 2 p = lists.flatten.getD p 0 := by
    intro p hp
    have hlt : p < lists.flatten.length := by rwa [hflat_len]
    dsimp only [RAMInput.read_eq, encodeAdjGraph_eq, csrLists_eq]
    change (if (2 : ℕ) < 3 ∧ p < lists.flatten.length then
      (if (2 : ℕ) = 0 then _ else if (2 : ℕ) = 1 then _ else
        if (2 : ℕ) = 2 then lists.flatten.getD p 0 else 0) else 0) = _
    simp only [show (2 : ℕ) < 3 by omega, hlt, true_and, show (2 : ℕ) ≠ 0 by omega,
      show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
  have hdst_lt : ∀ p < G.toSigmaGraph.edges.card, (encodeAdjGraph G).read 2 p < G.numVerts := by
    intro p hp
    rw [hdst_read p hp]
    have hp' : p < lists.flatten.length := by rwa [hflat_len]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp']
    simp only [Option.getD_some]
    have hmem : lists.flatten[p] ∈ lists.flatten := List.getElem_mem hp'
    rw [List.mem_flatten] at hmem
    obtain ⟨l, hl, hmeml⟩ := hmem
    simp only [lists, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hl
    obtain ⟨u, c, hlu⟩ := hl
    rw [← hlu] at hmeml
    obtain ⟨v, _, hval⟩ := List.mem_map.mp hmeml
    rw [← hval]
    exact v.isLt
  have hdiff : ∀ (u : Fin G.numVerts) (c : Fin K),
      (encodeAdjGraph G).read 1 (u.val * K + c.val + 1) -
        (encodeAdjGraph G).read 1 (u.val * K + c.val) =
        (G.adj u (optionCode.symm c)).length := by
    intro u c
    have hidx : u.val * K + c.val < G.numVerts * K := by
      calc u.val * K + c.val < u.val * K + K := by omega
        _ = (u.val + 1) * K := by ring
        _ ≤ G.numVerts * K := Nat.mul_le_mul_right K u.isLt
    rw [hoff_read (u.val * K + c.val + 1) (by omega), hoff_read (u.val * K + c.val) (by omega)]
    have hlt' : u.val * K + c.val < lists.length := by rwa [hlen_lists]
    rw [List.take_succ_eq_append_getElem hlt', List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, hget_lists u c, List.length_map]
    omega
  have hlen1 : (encodeAdjGraph G).bankLen 1 = G.numVerts * K + 1 := by
    dsimp only [encodeAdjGraph_eq, RAMInput.bankLen_eq, csrLists_eq]
    simp only [show (1 : ℕ) < 3 by omega, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
    exact hoffs_len
  have hlen2 : (encodeAdjGraph G).bankLen 2 = G.toSigmaGraph.edges.card := by
    dsimp only [encodeAdjGraph_eq, RAMInput.bankLen_eq, csrLists_eq]
    simp only [show (2 : ℕ) < 3 by omega, show (2 : ℕ) ≠ 0 by omega,
      show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
    exact hflat_len
  have hread01 : (encodeAdjGraph G).read 0 1 = K := by
    simp [encodeAdjGraph_eq, K]
  refine ⟨?_, hlen1, hlen2, ?_, hread01, ?_, ?_, ?_, ?_, hdst_lt, hdiff, ?_, ?_, ?_, ?_⟩
  · simp [encodeAdjGraph_eq]
  · simp [encodeAdjGraph_eq]
  · dsimp only [encodeAdjGraph_eq, RAMInput.read_eq, csrLists_eq]
    simp only [show (0 : ℕ) < 3 by omega, show (2 : ℕ) < 3 by omega,
      show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, and_self]
    exact hflat_len
  · rw [hoff_read 0 (Nat.zero_le _)]; simp
  · rw [hoff_read (G.numVerts * K) le_rfl, ← hlen_lists, List.take_length, ← List.length_flatten,
      hflat_len]
  · intro idx hidx
    rw [hoff_read idx (Nat.le_of_lt hidx), hoff_read (idx + 1) hidx]
    have hlt' : idx < lists.length := by rwa [hlen_lists]
    rw [List.take_succ_eq_append_getElem hlt', List.map_append, List.sum_append]
    exact Nat.le_add_right _ _
  · intro u c v
    rw [AdjSigmaGraph.mem_toSigmaGraph_edges]
    have hidx : u.val * K + c.val < G.numVerts * K := by
      calc u.val * K + c.val < u.val * K + K := by omega
        _ = (u.val + 1) * K := by ring
        _ ≤ G.numVerts * K := Nat.mul_le_mul_right K u.isLt
    have hlt' : u.val * K + c.val < lists.length := by rwa [hlen_lists]
    have hoff_u := hoff_read (u.val * K + c.val) (Nat.le_of_lt hidx)
    have hoff_u1 := hoff_read (u.val * K + c.val + 1) hidx
    have hstep_len : ((lists.take (u.val * K + c.val + 1)).map List.length).sum =
        ((lists.take (u.val * K + c.val)).map List.length).sum +
        (G.adj u (optionCode.symm c)).length := by
      rw [List.take_succ_eq_append_getElem hlt', List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, hget_lists u c, List.length_map]
    have hend_le : ((lists.take (u.val * K + c.val + 1)).map List.length).sum ≤
        G.toSigmaGraph.edges.card := by
      rw [← hflat_len, List.length_flatten]
      have hsub := List.take_append_drop (u.val * K + c.val + 1) lists
      conv_rhs => rw [← hsub, List.map_append, List.sum_append]
      exact Nat.le_add_right _ _
    constructor
    · intro hv
      obtain ⟨k, hk, hvk⟩ := List.getElem_of_mem hv
      refine ⟨((lists.take (u.val * K + c.val)).map List.length).sum + k,
        by rw [hoff_u]; omega, by rw [hoff_u1, hstep_len]; omega, ?_⟩
      rw [hdst_read _ (by omega)]
      have hfl := flatten_getD_eq lists (u.val * K + c.val) hlt' k
        (by rw [hget_lists u c, List.length_map]; exact hk)
      rw [hfl]
      simp only [hget_lists u c, List.getElem_map, hvk]
    · rintro ⟨p, hp1, hp2, hdstp⟩
      rw [hoff_u] at hp1; rw [hoff_u1, hstep_len] at hp2
      set k := p - ((lists.take (u.val * K + c.val)).map List.length).sum
      have hk : k < (G.adj u (optionCode.symm c)).length := by omega
      have hp_eq : ((lists.take (u.val * K + c.val)).map List.length).sum + k = p := by omega
      rw [hdst_read p (by omega), ← hp_eq] at hdstp
      have hfl := flatten_getD_eq lists (u.val * K + c.val) hlt' k
        (by rw [hget_lists u c, List.length_map]; exact hk)
      rw [hfl] at hdstp
      simp only [hget_lists u c, List.getElem_map] at hdstp
      have hveq : (G.adj u (optionCode.symm c))[k] = v := Fin.ext hdstp
      rw [← hveq]
      exact List.getElem_mem hk
  · change G.numVerts * K + 1 ≤ (encodeAdjGraph G).baseBound
    rw [← hlen1]; exact (encodeAdjGraph G).bankLen_le_baseBound 1
  · rw [← hlen2]; exact (encodeAdjGraph G).bankLen_le_baseBound 2
  · change K ≤ (encodeAdjGraph G).baseBound
    rw [← hread01]; exact (encodeAdjGraph G).read_le_baseBound 0 1

/-! ### 3-Pass CSR Reversal in Memory and Lemma 2.2 (`reversalLemma`) -/

/-- In-memory 3-pass CSR reversal program: given an unlabeled CSR graph on `N` vertices (in
register `rN`) stored in memory banks `(inOffB, inDstB)`, computes the reversed CSR graph into
banks `(outOffB, outDstB)` using scratch banks `(degB, ptrB)` (assumed initially zero on
`0..N-1`) and scratch registers `rOff..rOff+7`. -/
@[expose] def reverseCSRProg (rN rOff inOffB inDstB outOffB outDstB degB ptrB : ℕ) : RAMProg :=
  let rU := rOff
  let rS := rOff + 1
  let rE := rOff + 2
  let rK := rOff + 3
  let rV := rOff + 4
  let rC := rOff + 5
  let rP := rOff + 6
  RAMProg.seqList
    [ -- Pass 1: count in-degrees of each vertex v into degB
      .forRange rU (.reg rN)
        (RAMProg.seqList
          [ .load rS (.lit inOffB) (.reg rU)
          , .load rE (.lit inOffB) (.binOp .add (.reg rU) (.lit 1))
          , .forRange rK (.binOp .sub (.reg rE) (.reg rS))
              (RAMProg.seqList
                [ .load rV (.lit inDstB) (.binOp .add (.reg rS) (.reg rK))
                , .load rC (.lit degB) (.reg rV)
                , .store (.lit degB) (.reg rV) (.binOp .add (.reg rC) (.lit 1))
                ])
          ])
    , -- Pass 2: prefix sums into outOffB and write-pointer ptrB
      .assign rC (.lit 0)
    , .forRange rV (.reg rN)
        (RAMProg.seqList
          [ .store (.lit outOffB) (.reg rV) (.reg rC)
          , .store (.lit ptrB) (.reg rV) (.reg rC)
          , .load rS (.lit degB) (.reg rV)
          , .assign rC (.binOp .add (.reg rC) (.reg rS))
          ])
    , .store (.lit outOffB) (.reg rN) (.reg rC)
    , -- Pass 3: scatter reversed arcs into outDstB
      .forRange rU (.reg rN)
        (RAMProg.seqList
          [ .load rS (.lit inOffB) (.reg rU)
          , .load rE (.lit inOffB) (.binOp .add (.reg rU) (.lit 1))
          , .forRange rK (.binOp .sub (.reg rE) (.reg rS))
              (RAMProg.seqList
                [ .load rV (.lit inDstB) (.binOp .add (.reg rS) (.reg rK))
                , .load rP (.lit ptrB) (.reg rV)
                , .store (.lit outDstB) (.reg rP) (.reg rU)
                , .store (.lit ptrB) (.reg rV) (.binOp .add (.reg rP) (.lit 1))
                ])
          ])
    ]

/-- Helper: exact count of incoming edges to `v` among sources `u < lim` in `G`. -/
@[expose] def csrInDegPrefix (G : CSRGraph) (lim v : ℕ) : ℕ :=
  ((Finset.range (G.off lim)).filter fun p ↦ G.dst p = v).card

theorem csrInDegPrefix_zero (G : CSRGraph) (v : ℕ) : csrInDegPrefix G 0 v = 0 := by
  simp [csrInDegPrefix, G.hoff0]

theorem csrInDegPrefix_sum (G : CSRGraph) :
    ∑ v ∈ Finset.range G.numVerts, csrInDegPrefix G G.numVerts v = G.numEdges := by
  unfold csrInDegPrefix CSRGraph.numEdges
  rw [← Finset.card_biUnion]
  · have hEq : (Finset.range G.numVerts).biUnion
        (fun v ↦ (Finset.range (G.off G.numVerts)).filter fun p ↦ G.dst p = v) =
        Finset.range (G.off G.numVerts) := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hp, _⟩; exact hp
      · intro hp; exact ⟨G.dst p, G.hdst p hp, hp, rfl⟩
    rw [hEq, Finset.card_range]
  · intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun p ha hb ↦ hab ?_
    exact (Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2

/-- Full correctness, `O(N + M)` step bound, and word bound for `reverseCSRProg`. -/
theorem reverseCSRProg_spec (rN rOff inOffB inDstB outOffB outDstB degB ptrB : ℕ)
    (hrN : rN < rOff)
    (hb_disj : [inOffB, inDstB, outOffB, outDstB, degB, ptrB].Nodup)
    (G : CSRGraph) (inp : RAMInput) (st : RAMState)
    (hN : st.regs rN = G.numVerts)
    (hOff : ∀ i ≤ G.numVerts, st.mem inOffB i = G.off i)
    (hDst : ∀ p < G.numEdges, st.mem inDstB p = G.dst p)
    (hDeg0 : ∀ v < G.numVerts, st.mem degB v = 0) :
    let (st', steps, maxW) :=
      (reverseCSRProg rN rOff inOffB inDstB outOffB outDstB degB ptrB).exec inp st
    (∃ GR : CSRGraph,
      GR.numVerts = G.numVerts ∧
      GR.numEdges = G.numEdges ∧
      (∀ i ≤ G.numVerts, st'.mem outOffB i = GR.off i) ∧
      (∀ p < G.numEdges, st'.mem outDstB p = GR.dst p) ∧
      (∀ u v, GR.hasEdge u v ↔ G.hasEdge v u)) ∧
    (∀ b, b ≠ outOffB → b ≠ outDstB → b ≠ degB → b ≠ ptrB → ∀ a, st'.mem b a = st.mem b a) ∧
    (∀ r < rOff, st'.regs r = st.regs r) ∧
    steps ≤ 30 * G.numVerts + 30 * G.numEdges + 30 ∧
    maxW ≤ max (max G.numVerts G.numEdges)
      (max inOffB (max inDstB (max outOffB (max outDstB (max degB (max ptrB 1)))))) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq,
    List.nodup_nil, not_false_eq_true, and_true] at hb_disj
  rcases hb_disj with ⟨⟨_, h_io_oo, h_io_od, h_io_dg, h_io_pt⟩,
    ⟨h_id_oo, h_id_od, h_id_dg, h_id_pt⟩, ⟨h_oo_od, h_oo_dg, h_oo_pt⟩,
    ⟨h_od_dg, h_od_pt⟩, h_dg_pt⟩
  set BMax := max (max G.numVerts G.numEdges)
    (max inOffB (max inDstB (max outOffB (max outDstB (max degB (max ptrB 1))))))
  have hN_le : G.numVerts ≤ BMax := (le_max_left _ _).trans (le_max_left _ _)
  have hM_le : G.numEdges ≤ BMax := (le_max_right _ _).trans (le_max_left _ _)
  have hio_le : inOffB ≤ BMax := (le_max_left _ _).trans (le_max_right _ _)
  have hid_le : inDstB ≤ BMax :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hoo_le : outOffB ≤ BMax :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hod_le : outDstB ≤ BMax :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hdg_le : degB ≤ BMax :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  have hpt_le : ptrB ≤ BMax :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))))
  have h1_le : 1 ≤ BMax :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))))
  -- Stage 1: Pass 1 (in-degree count into degB)
  let inner1 : RAMProg := RAMProg.seqList
    [ .load (rOff + 4) (.lit inDstB) (.binOp .add (.reg (rOff + 1)) (.reg (rOff + 3)))
    , .load (rOff + 5) (.lit degB) (.reg (rOff + 4))
    , .store (.lit degB) (.reg (rOff + 4)) (.binOp .add (.reg (rOff + 5)) (.lit 1))
    ]
  let body1 : RAMProg := RAMProg.seqList
    [ .load (rOff + 1) (.lit inOffB) (.reg rOff)
    , .load (rOff + 2) (.lit inOffB) (.binOp .add (.reg rOff) (.lit 1))
    , .forRange (rOff + 3) (.binOp .sub (.reg (rOff + 2)) (.reg (rOff + 1))) inner1
    ]
  set st1 := (RAMProg.execFor rOff (body1.exec inp) G.numVerts 0 st).1
  set s1 := (RAMProg.execFor rOff (body1.exec inp) G.numVerts 0 st).2.1
  set m1 := (RAMProg.execFor rOff (body1.exec inp) G.numVerts 0 st).2.2
  have hP1 :
      (∀ v < G.numVerts, st1.mem degB v = csrInDegPrefix G G.numVerts v) ∧
      (∀ b, b ≠ degB → ∀ a, st1.mem b a = st.mem b a) ∧
      (∀ r < rOff, st1.regs r = st.regs r) ∧
      s1 ≤ G.numVerts + ∑ u ∈ Finset.range G.numVerts, (8 + 8 * (G.off (u + 1) - G.off u)) ∧
      m1 ≤ BMax := by
    let Inv1 : ℕ → RAMState → Prop := fun u s ↦
      (∀ v < G.numVerts, s.mem degB v = csrInDegPrefix G u v) ∧
      (∀ b, b ≠ degB → ∀ a, s.mem b a = st.mem b a) ∧
      (∀ r < rOff, s.regs r = st.regs r)
    have hstep1 : ∀ u < G.numVerts, ∀ s, Inv1 u s →
        let (s', stp, mw) := body1.exec inp (s.setReg rOff u)
        Inv1 (u + 1) s' ∧ stp ≤ 8 + 8 * (G.off (u + 1) - G.off u) ∧ mw ≤ BMax := by
      intro u hu s ⟨hdeg, hmem, hreg⟩
      have hOffS : s.mem inOffB u = G.off u := (hmem inOffB h_io_dg u).trans (hOff u (by omega))
      have hOffE : s.mem inOffB (u + 1) = G.off (u + 1) :=
        (hmem inOffB h_io_dg (u + 1)).trans (hOff (u + 1) hu)
      have hmonoU := G.hmono u hu
      have hEu_le : G.off (u + 1) ≤ G.numEdges := G.off_le_numEdges (u + 1) hu
      set s_a := ((s.setReg rOff u).setReg (rOff + 1) (G.off u)).setReg (rOff + 2) (G.off (u + 1))
      let InvIn1 : ℕ → RAMState → Prop := fun k t ↦
        t.regs (rOff + 1) = G.off u ∧
        (∀ v < G.numVerts, t.mem degB v =
          ((Finset.range (G.off u + k)).filter fun p ↦ G.dst p = v).card) ∧
        (∀ b, b ≠ degB → ∀ a, t.mem b a = st.mem b a) ∧
        (∀ r < rOff, t.regs r = st.regs r)
      have hIn1 := RAMProg.execFor_inv (rOff + 3) (inner1.exec inp) (G.off (u + 1) - G.off u)
        InvIn1 (fun _ ↦ 6) BMax (by
          intro k hk t ⟨htS, htDeg, htMem, htReg⟩
          have hp_lt : G.off u + k < G.numEdges := by omega
          have hdstP : t.mem inDstB (G.off u + k) = G.dst (G.off u + k) :=
            (htMem inDstB h_id_dg _).trans (hDst _ hp_lt)
          have hv_lt : G.dst (G.off u + k) < G.numVerts := G.hdst _ hp_lt
          have hc_le : t.mem degB (G.dst (G.off u + k)) < G.numEdges := by
            rw [htDeg _ hv_lt]
            have hcard := Finset.card_filter_le (Finset.range (G.off u + k))
              (fun p ↦ G.dst p = G.dst (G.off u + k))
            rw [Finset.card_range] at hcard; omega
          have hne_r1 : rOff + 1 ≠ rOff + 3 := by omega
          dsimp [inner1, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
          simp only [RAMState.setReg_regs_self, RAMState.setReg_regs_ne _ hne_r1,
            RAMState.setReg_regs_ne _ (by omega : rOff + 4 ≠ rOff + 5),
            htS, hdstP]
          refine ⟨⟨?_, ?_, ?_, ?_⟩, by omega, ?_⟩
          · simp only [RAMState.setMem_regs,
              RAMState.setReg_regs_ne _ (by omega : rOff + 1 ≠ rOff + 5),
              RAMState.setReg_regs_ne _ (by omega : rOff + 1 ≠ rOff + 4),
              RAMState.setReg_regs_ne _ hne_r1, htS]
          · intro v hv
            rw [show G.off u + (k + 1) = (G.off u + k) + 1 by omega, Finset.range_add_one,
              Finset.filter_insert]
            by_cases hveq : v = G.dst (G.off u + k)
            · subst hveq
              simp only [RAMState.setMem_eq, RAMState.setReg_mem, true_and, ↓reduceIte, htDeg _ hv]
              rw [Finset.card_insert_of_notMem (by simp)]
            · have hne' : G.dst (G.off u + k) ≠ v := Ne.symm hveq
              simp only [RAMState.setMem_eq, RAMState.setReg_mem, true_and, hveq, hne', ↓reduceIte]
              exact htDeg v hv
          · intro b hb a
            simp only [RAMState.setMem_eq, RAMState.setReg_mem, hb, false_and, ↓reduceIte]
            exact htMem b hb a
          · intro r hr
            simp only [RAMState.setMem_regs,
              RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + 5),
              RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + 4),
              RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + 3), htReg r hr]
          · repeat first
              | apply max_le | exact hid_le | exact hdg_le | exact h1_le
              | exact (by omega : _ ≤ G.numVerts).trans hN_le
              | exact (by omega : _ ≤ G.numEdges).trans hM_le)
        s_a ⟨by simp only [s_a, RAMState.setReg_regs_ne _ (by omega : rOff + 1 ≠ rOff + 2),
              RAMState.setReg_regs_self],
          fun v hv ↦ by simpa [s_a, csrInDegPrefix] using hdeg v hv,
          fun b hb a ↦ by simpa [s_a] using hmem b hb a,
          fun r hr ↦ by
            simp only [s_a, RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + 2),
              RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + 1),
              RAMState.setReg_regs_ne _ (by omega : r ≠ rOff), hreg r hr]⟩
      dsimp [body1, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by omega : rOff ≠ rOff + 1),
        RAMState.setReg_regs_ne _ (by omega : rOff + 1 ≠ rOff + 2),
        hOffS, hOffE]
      rcases hIn1 with ⟨⟨_, hdeg', hmem', hreg'⟩, hs', hm'⟩
      dsimp only [s_a] at hdeg' hmem' hreg' hs' hm'
      refine ⟨⟨fun v hv ↦ ?_, hmem', hreg'⟩, ?_, ?_⟩
      · have hdv := hdeg' v hv
        have heq : G.off u + (G.off (u + 1) - G.off u) = G.off (u + 1) := by omega
        rw [heq] at hdv
        exact hdv
      · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hs'
        omega
      · have hm'' : (RAMProg.execFor (rOff + 3) (inner1.exec inp)
            (G.off (u + 1) - G.off u) 0
              (((s.setReg rOff u).setReg (rOff + 1) (G.off u)).setReg (rOff + 2)
                (G.off (u + 1)))).2.2 ≤ BMax :=
          hm'.trans (max_le ((by omega : _ ≤ G.numEdges).trans hM_le) le_rfl)
        repeat first
          | apply max_le | exact hm'' | exact hio_le | exact h1_le
          | exact (by omega : _ ≤ G.numVerts).trans hN_le
          | exact (by omega : _ ≤ G.numEdges).trans hM_le
    have hrun1 := RAMProg.execFor_inv rOff (body1.exec inp) G.numVerts Inv1
      (fun u ↦ 8 + 8 * (G.off (u + 1) - G.off u)) BMax hstep1 st
      ⟨fun v hv ↦ by rw [hDeg0 v hv, csrInDegPrefix_zero], fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    rcases hrun1 with ⟨⟨hd1, hm1, hr1⟩, hs1, hmw1⟩
    exact ⟨hd1, hm1, hr1, hs1, hmw1.trans (max_le hN_le le_rfl)⟩
  rcases hP1 with ⟨hDeg1, hMem1, hReg1, hs1, hm1⟩
  have hst1_rN : st1.regs rN = G.numVerts := (hReg1 rN hrN).trans hN
  -- Stage 2: Pass 2 (prefix sums into outOffB and ptrB)
  let body2 : RAMProg := RAMProg.seqList
    [ .store (.lit outOffB) (.reg (rOff + 4)) (.reg (rOff + 5))
    , .store (.lit ptrB) (.reg (rOff + 4)) (.reg (rOff + 5))
    , .load (rOff + 1) (.lit degB) (.reg (rOff + 4))
    , .assign (rOff + 5) (.binOp .add (.reg (rOff + 5)) (.reg (rOff + 1)))
    ]
  let prefOff : ℕ → ℕ := fun k ↦ ∑ v ∈ Finset.range k, csrInDegPrefix G G.numVerts v
  have hpref_mono : ∀ v < G.numVerts, prefOff v ≤ prefOff (v + 1) := fun v _ ↦ by
    simp only [prefOff, Finset.sum_range_succ]; omega
  have hpref_end : prefOff G.numVerts = G.numEdges := csrInDegPrefix_sum G
  have hpref_le : ∀ k ≤ G.numVerts, prefOff k ≤ G.numEdges := fun k hk ↦ by
    rw [← hpref_end]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hk)
  set st1' := st1.setReg (rOff + 5) 0
  set st2 := (RAMProg.execFor (rOff + 4) (body2.exec inp) G.numVerts 0 st1').1
  set s2 := (RAMProg.execFor (rOff + 4) (body2.exec inp) G.numVerts 0 st1').2.1
  set m2 := (RAMProg.execFor (rOff + 4) (body2.exec inp) G.numVerts 0 st1').2.2
  have hP2 :
      st2.regs (rOff + 5) = G.numEdges ∧
      (∀ v < G.numVerts, st2.mem outOffB v = prefOff v ∧ st2.mem ptrB v = prefOff v) ∧
      (∀ b, b ≠ outOffB → b ≠ ptrB → ∀ a, st2.mem b a = st1.mem b a) ∧
      (∀ r < rOff, st2.regs r = st.regs r) ∧
      s2 ≤ 8 * G.numVerts ∧ m2 ≤ BMax := by
    let Inv2 : ℕ → RAMState → Prop := fun k t ↦
      t.regs (rOff + 5) = prefOff k ∧
      (∀ v < k, t.mem outOffB v = prefOff v ∧ t.mem ptrB v = prefOff v) ∧
      (∀ b, b ≠ outOffB → b ≠ ptrB → ∀ a, t.mem b a = st1.mem b a) ∧
      (∀ r < rOff, t.regs r = st.regs r)
    have hrun2 := RAMProg.execFor_inv (rOff + 4) (body2.exec inp) G.numVerts Inv2
      (fun _ ↦ 7) BMax (by
        intro v hv t ⟨htC, htPref, htMem, htReg⟩
        have hdv : t.mem degB v = csrInDegPrefix G G.numVerts v :=
          (htMem degB h_oo_dg.symm h_dg_pt v).trans (hDeg1 v hv)
        have hnext : prefOff v + csrInDegPrefix G G.numVerts v = prefOff (v + 1) := by
          simp [prefOff, Finset.sum_range_succ]
        have hnext_le : prefOff (v + 1) ≤ G.numEdges := hpref_le (v + 1) hv
        dsimp [body2, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [RAMState.setMem_regs, RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by omega : rOff + 5 ≠ rOff + 4),
          RAMState.setReg_regs_ne _ (by omega : rOff + 5 ≠ rOff + 1), htC]
        have hdeg_read :
            (((t.setReg (rOff + 4) v).setMem outOffB v (prefOff v)).setMem ptrB v (prefOff v)).mem
              degB v = csrInDegPrefix G G.numVerts v := by
          simp only [RAMState.setMem_eq, RAMState.setReg_mem, h_dg_pt, h_oo_dg.symm, false_and,
            ↓reduceIte, hdv]
        rw [hdeg_read]
        refine ⟨⟨?_, fun w hw ↦ ?_, fun b hbo hbp a ↦ ?_, fun r hr ↦ ?_⟩, by omega, ?_⟩
        · simp only [RAMState.setReg_regs_self, hnext]
        · simp only [RAMState.setReg_mem, RAMState.setMem_eq, true_and]
          by_cases hweq : w = v
          · subst hweq
            simp only [h_oo_pt, false_and, ↓reduceIte, and_self]
          · have hlt : w < v := by omega
            simp only [hweq, h_oo_pt, and_false, ↓reduceIte,
              (htPref w hlt).1, (htPref w hlt).2, and_self]
        · simp only [RAMState.setReg_mem, RAMState.setMem_eq, hbo, hbp, false_and, ↓reduceIte]
          exact htMem b hbo hbp a
        · simp only [RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + 5),
            RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + 1), RAMState.setMem_regs,
            RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + 4), htReg r hr]
        · repeat first
            | apply max_le | exact hoo_le | exact hdg_le | exact hpt_le
            | exact (by omega : _ ≤ G.numVerts).trans hN_le
            | exact (by omega : _ ≤ G.numEdges).trans hM_le)
      st1' ⟨by simp [st1', prefOff], fun _ h ↦ by omega, fun _ _ _ _ ↦ rfl,
        fun r hr ↦ by
          simp only [st1', RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + 5), hReg1 r hr]⟩
    rcases hrun2 with ⟨⟨hC, hPr, hM, hR⟩, hs2, hm2⟩
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, hpref_end] at hC hs2
    exact ⟨hC, hPr, hM, hR, hs2.trans (by omega), hm2.trans (max_le hN_le le_rfl)⟩
  rcases hP2 with ⟨hC2, hPref2, hMem2, hReg2, hs2, hm2⟩
  set st2' := st2.setMem outOffB G.numVerts G.numEdges
  have hst2'_rN : st2'.regs rN = G.numVerts := by
    simp only [st2', RAMState.setMem_regs, hReg2 rN hrN, hN]
  -- Stage 3: Pass 3 (scatter reversed arcs into outDstB)
  let inner3 : RAMProg := RAMProg.seqList
    [ .load (rOff + 4) (.lit inDstB) (.binOp .add (.reg (rOff + 1)) (.reg (rOff + 3)))
    , .load (rOff + 6) (.lit ptrB) (.reg (rOff + 4))
    , .store (.lit outDstB) (.reg (rOff + 6)) (.reg rOff)
    , .store (.lit ptrB) (.reg (rOff + 4)) (.binOp .add (.reg (rOff + 6)) (.lit 1))
    ]
  let body3 : RAMProg := RAMProg.seqList
    [ .load (rOff + 1) (.lit inOffB) (.reg rOff)
    , .load (rOff + 2) (.lit inOffB) (.binOp .add (.reg rOff) (.lit 1))
    , .forRange (rOff + 3) (.binOp .sub (.reg (rOff + 2)) (.reg (rOff + 1))) inner3
    ]
  let Inv3 : ℕ → RAMState → Prop := fun u s ↦
    (∀ v < G.numVerts, s.mem ptrB v = prefOff v + csrInDegPrefix G u v) ∧
    (∀ v < G.numVerts, ∀ p, prefOff v ≤ p → p < prefOff v + csrInDegPrefix G u v →
      s.mem outDstB p < u ∧ G.hasEdge (s.mem outDstB p) v) ∧
    (∀ v < G.numVerts, ∀ u' < u, G.hasEdge u' v →
      ∃ p, prefOff v ≤ p ∧ p < prefOff v + csrInDegPrefix G u v ∧ s.mem outDstB p = u') ∧
    (∀ b, b ≠ outDstB → b ≠ ptrB → ∀ a, s.mem b a = st2'.mem b a) ∧
    (∀ r < rOff, s.regs r = st.regs r)
  set st3 := (RAMProg.execFor rOff (body3.exec inp) G.numVerts 0 st2').1
  set s3 := (RAMProg.execFor rOff (body3.exec inp) G.numVerts 0 st2').2.1
  set m3 := (RAMProg.execFor rOff (body3.exec inp) G.numVerts 0 st2').2.2
  have hP3 :
      Inv3 G.numVerts st3 ∧
      s3 ≤ G.numVerts + ∑ u ∈ Finset.range G.numVerts, (8 + 10 * (G.off (u + 1) - G.off u)) ∧
      m3 ≤ BMax := by
    have hstep3 : ∀ u < G.numVerts, ∀ s, Inv3 u s →
        let (s', stp, mw) := body3.exec inp (s.setReg rOff u)
        Inv3 (u + 1) s' ∧ stp ≤ 8 + 10 * (G.off (u + 1) - G.off u) ∧ mw ≤ BMax := by
      intro u hu s ⟨hptr, hsound, hcomp, hmem, hreg⟩
      have hOffS : s.mem inOffB u = G.off u := by
        rw [hmem inOffB h_io_od h_io_pt]
        simp only [st2', RAMState.setMem_eq, h_io_oo, false_and, ↓reduceIte]
        rw [hMem2 inOffB h_io_oo h_io_pt, hMem1 inOffB h_io_dg, hOff u (by omega)]
      have hOffE : s.mem inOffB (u + 1) = G.off (u + 1) := by
        rw [hmem inOffB h_io_od h_io_pt]
        simp only [st2', RAMState.setMem_eq, h_io_oo, false_and, ↓reduceIte]
        rw [hMem2 inOffB h_io_oo h_io_pt, hMem1 inOffB h_io_dg, hOff (u + 1) hu]
      have hmonoU := G.hmono u hu
      have hEu_le : G.off (u + 1) ≤ G.numEdges := G.off_le_numEdges (u + 1) hu
      set s_a := ((s.setReg rOff u).setReg (rOff + 1) (G.off u)).setReg (rOff + 2) (G.off (u + 1))
      let cntK : ℕ → ℕ → ℕ := fun k v ↦
        ((Finset.range (G.off u + k)).filter fun p ↦ G.dst p = v).card
      let InvIn3 : ℕ → RAMState → Prop := fun k t ↦
        t.regs rOff = u ∧ t.regs (rOff + 1) = G.off u ∧
        (∀ v < G.numVerts, t.mem ptrB v = prefOff v + cntK k v) ∧
        (∀ v < G.numVerts, ∀ p, prefOff v ≤ p → p < prefOff v + cntK k v →
          t.mem outDstB p ≤ u ∧ G.hasEdge (t.mem outDstB p) v) ∧
        (∀ v < G.numVerts, ∀ u' < u, G.hasEdge u' v →
          ∃ p, prefOff v ≤ p ∧ p < prefOff v + cntK k v ∧ t.mem outDstB p = u') ∧
        (∀ j < k, ∃ p, prefOff (G.dst (G.off u + j)) ≤ p ∧
          p < prefOff (G.dst (G.off u + j)) + cntK k (G.dst (G.off u + j)) ∧
          t.mem outDstB p = u) ∧
        (∀ b, b ≠ outDstB → b ≠ ptrB → ∀ a, t.mem b a = st2'.mem b a) ∧
        (∀ r < rOff, t.regs r = st.regs r)
      have hIn3 := RAMProg.execFor_inv (rOff + 3) (inner3.exec inp) (G.off (u + 1) - G.off u)
        InvIn3 (fun _ ↦ 8) BMax (by
          intro k hk t ⟨htU, htS, htPtr, htSnd, htCmp, htCur, htMem, htReg⟩
          have hp_lt : G.off u + k < G.numEdges := by omega
          have hdstP : t.mem inDstB (G.off u + k) = G.dst (G.off u + k) := by
            rw [htMem inDstB h_id_od h_id_pt]
            simp only [st2', RAMState.setMem_eq, h_id_oo, false_and, ↓reduceIte]
            rw [hMem2 inDstB h_id_oo h_id_pt, hMem1 inDstB h_id_dg, hDst _ hp_lt]
          set v0 := G.dst (G.off u + k)
          have hv0_lt : v0 < G.numVerts := G.hdst _ hp_lt
          have hcnt_le : cntK k v0 < csrInDegPrefix G G.numVerts v0 := by
            unfold cntK csrInDegPrefix
            refine Finset.card_lt_card ?_
            refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset_filter _
              (Finset.range_mono (Nat.le_of_lt hp_lt)), fun heq ↦ ?_⟩
            have hmem : G.off u + k ∈
                (Finset.range (G.off G.numVerts)).filter (fun p ↦ G.dst p = v0) := by
              simp only [Finset.mem_filter, Finset.mem_range]
              exact ⟨hp_lt, rfl⟩
            rw [← heq] at hmem
            simp only [Finset.mem_filter, Finset.mem_range] at hmem
            omega
          have hpos_lt : prefOff v0 + cntK k v0 < prefOff (v0 + 1) := by
            simp only [prefOff, Finset.sum_range_succ]; omega
          have hpos_leM : prefOff v0 + cntK k v0 < G.numEdges :=
            hpos_lt.trans_le (hpref_le (v0 + 1) hv0_lt)
          have hcnt_succ : ∀ v, cntK (k + 1) v = cntK k v + if v = v0 then 1 else 0 := by
            intro v
            simp only [cntK, show G.off u + (k + 1) = (G.off u + k) + 1 by omega,
              Finset.range_add_one, Finset.filter_insert]
            by_cases hveq : v = v0
            · subst hveq
              simp only [v0, ↓reduceIte]
              rw [Finset.card_insert_of_notMem (by simp)]
            · have hne' : G.dst (G.off u + k) ≠ v := Ne.symm hveq
              simp only [hveq, hne', ↓reduceIte, Nat.add_zero]
          have hpref_disj : ∀ v < G.numVerts, v ≠ v0 →
              ∀ p, prefOff v ≤ p → p < prefOff v + cntK k v → p ≠ prefOff v0 + cntK k v0 := by
            intro v hv hne p hp1 hp2
            have hv_bound : prefOff v + cntK k v ≤ prefOff (v + 1) := by
              have hle : cntK k v ≤ csrInDegPrefix G G.numVerts v :=
                Finset.card_le_card (Finset.filter_subset_filter _
                  (Finset.range_mono (Nat.le_of_lt hp_lt)))
              simp only [prefOff, Finset.sum_range_succ]; omega
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · have : prefOff (v + 1) ≤ prefOff v0 :=
                Finset.sum_le_sum_of_subset (Finset.range_mono hlt)
              omega
            · have : prefOff (v0 + 1) ≤ prefOff v :=
                Finset.sum_le_sum_of_subset (Finset.range_mono hgt)
              omega
          have hne03 : rOff ≠ rOff + 3 := by omega
          have hne04 : rOff ≠ rOff + 4 := by omega
          have hne06 : rOff ≠ rOff + 6 := by omega
          have hne13 : rOff + 1 ≠ rOff + 3 := by omega
          have hne14 : rOff + 1 ≠ rOff + 4 := by omega
          have hne16 : rOff + 1 ≠ rOff + 6 := by omega
          have hne46 : rOff + 4 ≠ rOff + 6 := by omega
          dsimp [inner3, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
          simp only [RAMState.setReg_regs_self,
            RAMState.setReg_regs_ne _ hne03, RAMState.setReg_regs_ne _ hne04,
            RAMState.setReg_regs_ne _ hne06, RAMState.setReg_regs_ne _ hne13,
            RAMState.setReg_regs_ne _ hne46, htU, htS, hdstP]
          have htPtr0 : t.mem ptrB v0 = prefOff v0 + cntK k v0 := htPtr v0 hv0_lt
          refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega, ?_⟩
          · simp only [RAMState.setMem_regs, RAMState.setReg_regs_ne _ hne06,
              RAMState.setReg_regs_ne _ hne04, RAMState.setReg_regs_ne _ hne03, htU]
          · simp only [RAMState.setMem_regs, RAMState.setReg_regs_ne _ hne16,
              RAMState.setReg_regs_ne _ hne14, RAMState.setReg_regs_ne _ hne13, htS]
          · intro v hv
            rw [hcnt_succ v]
            by_cases hveq : v = v0
            · subst hveq
              simp only [RAMState.setMem_eq, true_and, ↓reduceIte, htPtr0, Nat.add_assoc]
            · simp only [RAMState.setMem_eq, RAMState.setReg_mem, true_and, hveq, h_od_pt.symm,
              false_and, ↓reduceIte, htPtr v hv, Nat.add_zero]
          · intro v hv p hp1 hp2
            simp only [RAMState.setMem_eq, RAMState.setReg_mem, h_od_pt, false_and, ↓reduceIte,
              true_and, htPtr0]
            rw [hcnt_succ v] at hp2
            by_cases hpeq : p = prefOff v0 + cntK k v0
            · simp only [hpeq, ↓reduceIte]
              have hv_eq : v = v0 := by
                by_contra hne
                have h2 : p < prefOff v + cntK k v := by simpa [hne] using hp2
                exact hpref_disj v hv hne p hp1 h2 hpeq
              subst hv_eq
              exact ⟨le_rfl, hu, G.off u + k, by omega, by omega, rfl⟩
            · simp only [hpeq, ↓reduceIte]
              have hp2' : p < prefOff v + cntK k v := by
                split_ifs at hp2 with heq
                · subst heq; omega
                · omega
              exact htSnd v hv p hp1 hp2'
          · intro v hv u' hu' hedge
            obtain ⟨p, hp1, hp2, hdst⟩ := htCmp v hv u' hu' hedge
            refine ⟨p, hp1, by rw [hcnt_succ v]; omega, ?_⟩
            simp only [RAMState.setMem_eq, RAMState.setReg_mem, h_od_pt, false_and, ↓reduceIte,
              true_and, htPtr0]
            have hne_p : p ≠ prefOff v0 + cntK k v0 := by
              by_cases hveq : v = v0
              · subst hveq; omega
              · exact hpref_disj v hv hveq p hp1 hp2
            simp only [hne_p, ↓reduceIte, hdst]
          · intro j hj
            by_cases hjk : j = k
            · rw [hjk]
              refine ⟨prefOff v0 + cntK k v0, Nat.le_add_right _ _, ?_, ?_⟩
              · change prefOff v0 + cntK k v0 < prefOff v0 + cntK (k + 1) v0
                rw [hcnt_succ v0]; simp
              · simp only [RAMState.setMem_eq, h_od_pt, false_and, true_and, ↓reduceIte, htPtr0]
            · obtain ⟨p, hp1, hp2, hdst⟩ := htCur j (by omega)
              set vj := G.dst (G.off u + j)
              have hvj_lt : vj < G.numVerts := G.hdst _ (by omega : G.off u + j < G.numEdges)
              refine ⟨p, hp1, by rw [hcnt_succ vj]; omega, ?_⟩
              simp only [RAMState.setMem_eq, RAMState.setReg_mem, h_od_pt, false_and,
                ↓reduceIte, true_and, htPtr0]
              have hne_p : p ≠ prefOff v0 + cntK k v0 := by
                by_cases hveq : vj = v0
                · rw [hveq] at hp2; omega
                · exact hpref_disj vj hvj_lt hveq p hp1 hp2
              simp only [hne_p, ↓reduceIte, hdst]
          · intro b hbo hbp a
            simp only [RAMState.setMem_eq, RAMState.setReg_mem, hbo, hbp, false_and, ↓reduceIte]
            exact htMem b hbo hbp a
          · intro r hr
            simp only [RAMState.setMem_regs,
              RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + 6),
              RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + 4),
              RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + 3), htReg r hr]
          · rw [htPtr0]
            repeat first
              | apply max_le | exact hid_le | exact hod_le | exact hpt_le | exact h1_le
              | exact (by omega : _ ≤ G.numVerts).trans hN_le
              | exact (by omega : _ ≤ G.numEdges).trans hM_le)
        s_a ⟨by simp only [s_a, RAMState.setReg_regs_ne _ (by omega : rOff ≠ rOff + 2),
              RAMState.setReg_regs_ne _ (by omega : rOff ≠ rOff + 1), RAMState.setReg_regs_self],
          by simp only [s_a, RAMState.setReg_regs_ne _ (by omega : rOff + 1 ≠ rOff + 2),
              RAMState.setReg_regs_self],
          fun v hv ↦ by simpa [s_a, cntK, csrInDegPrefix] using hptr v hv,
          fun v hv p hp1 hp2 ↦ by
            have h1 := hsound v hv p hp1 (by simpa [cntK, csrInDegPrefix] using hp2)
            exact ⟨Nat.le_of_lt h1.1, h1.2⟩,
          fun v hv u' hu' he ↦ by simpa [s_a, cntK, csrInDegPrefix] using hcomp v hv u' hu' he,
          fun _ h ↦ by omega,
          fun b hbo hbp a ↦ by simpa [s_a] using hmem b hbo hbp a,
          fun r hr ↦ by
            simp only [s_a, RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + 2),
              RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + 1),
              RAMState.setReg_regs_ne _ (by omega : r ≠ rOff), hreg r hr]⟩
      dsimp [body3, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by omega : rOff ≠ rOff + 1),
        RAMState.setReg_regs_ne _ (by omega : rOff + 1 ≠ rOff + 2),
        hOffS, hOffE]
      rcases hIn3 with ⟨⟨_, _, hptr', hsnd', hcmp', hcur', hmem', hreg'⟩, hs', hm'⟩
      dsimp only [s_a] at hptr' hsnd' hcmp' hcur' hmem' hreg' hs' hm'
      have hcnt_end : ∀ v, cntK (G.off (u + 1) - G.off u) v = csrInDegPrefix G (u + 1) v := by
        intro v
        simp only [cntK, csrInDegPrefix,
          show G.off u + (G.off (u + 1) - G.off u) = G.off (u + 1) by omega]
      refine ⟨⟨fun v hv ↦ by rw [← hcnt_end]; exact hptr' v hv,
        fun v hv p hp1 hp2 ↦ by
          rw [← hcnt_end] at hp2
          have h1 := hsnd' v hv p hp1 hp2
          exact ⟨by omega, h1.2⟩,
        fun v hv u' hu' hedge ↦ by
          rw [← hcnt_end]
          by_cases hu'eq : u' = u
          · rw [hu'eq] at hedge
            obtain ⟨_, q, hq1, hq2, hqv⟩ := hedge
            have hc := hcur' (q - G.off u) (by omega)
            have heq : G.off u + (q - G.off u) = q := by omega
            rw [heq, hqv] at hc
            simpa only [hu'eq] using hc
          · exact hcmp' v hv u' (by omega) hedge,
        hmem', hreg'⟩, ?_, ?_⟩
      · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hs'
        omega
      · have hm'' : (RAMProg.execFor (rOff + 3) (inner3.exec inp)
            (G.off (u + 1) - G.off u) 0
              (((s.setReg rOff u).setReg (rOff + 1) (G.off u)).setReg (rOff + 2)
                (G.off (u + 1)))).2.2 ≤ BMax :=
          hm'.trans (max_le ((by omega : _ ≤ G.numEdges).trans hM_le) le_rfl)
        repeat first
          | apply max_le | exact hm'' | exact hio_le | exact h1_le
          | exact (by omega : _ ≤ G.numVerts).trans hN_le
          | exact (by omega : _ ≤ G.numEdges).trans hM_le
    have hrun3 := RAMProg.execFor_inv rOff (body3.exec inp) G.numVerts Inv3
      (fun u ↦ 8 + 10 * (G.off (u + 1) - G.off u)) BMax hstep3 st2'
      ⟨fun v hv ↦ by
          simp only [st2', RAMState.setMem_eq, h_oo_pt.symm, false_and, ↓reduceIte,
            (hPref2 v hv).2, csrInDegPrefix_zero, Nat.add_zero],
       fun _ _ _ _ h ↦ by simp only [csrInDegPrefix_zero, Nat.add_zero] at h; omega,
       fun _ _ _ h _ ↦ by omega,
       fun _ _ _ _ ↦ rfl,
       fun r hr ↦ by simp only [st2', RAMState.setMem_regs, hReg2 r hr]⟩
    rcases hrun3 with ⟨hinv3, hs3, hmw3⟩
    exact ⟨hinv3, hs3, hmw3.trans (max_le hN_le le_rfl)⟩
  -- Assemble final result across all stages
  rcases hP3 with ⟨⟨hptr3, hsnd3, hcmp3, hmem3, hreg3⟩, hs3, hm3⟩
  have hst1'_rN : st1'.regs rN = G.numVerts := by
    simp only [st1', RAMState.setReg_regs_ne _ (by omega : rN ≠ rOff + 5), hst1_rN]
  have hst2_rN : st2.regs rN = G.numVerts := (hReg2 rN hrN).trans hN
  have hrun_full : (reverseCSRProg rN rOff inOffB inDstB outOffB outDstB degB ptrB).exec inp st =
      (st3, (1 + s1) + (1 + ((1 + s2) + (1 + (1 + s3)))),
        max (max G.numVerts m1)
          (max 0 (max (max G.numVerts m2)
            (max (max outOffB (max G.numVerts G.numEdges)) (max G.numVerts m3))))) := by
    change (RAMProg.seq (.forRange rOff (.reg rN) body1)
      (RAMProg.seq (.assign (rOff + 5) (.lit 0))
        (RAMProg.seq (.forRange (rOff + 4) (.reg rN) body2)
          (RAMProg.seq (.store (.lit outOffB) (.reg rN) (.reg (rOff + 5)))
            (.forRange rOff (.reg rN) body3))))).exec inp st = _
    simp only [RAMProg.exec_assign,
      RAMProg.exec_store, RAMProg.exec_seq, RAMProg.exec_forRange,
      RAMExpr.eval_lit, RAMExpr.eval_reg,
      RAMExpr.ops_lit, RAMExpr.ops_reg,
      RAMExpr.maxVal_lit, RAMExpr.maxVal_reg,
      hN]
    change (_, (1 + s1) + (1 + _), max (max G.numVerts m1) (max 0 _)) = _
    rw [show (RAMProg.execFor rOff (body1.exec inp) G.numVerts 0 st).1.setReg (rOff + 5) 0 = st1'
      from rfl]
    simp only [hst1'_rN]
    rw [show (RAMProg.execFor (rOff + 4) (body2.exec inp) G.numVerts 0 st1').1 = st2 from rfl,
      show (RAMProg.execFor (rOff + 4) (body2.exec inp) G.numVerts 0 st1').2.1 = s2 from rfl,
      show (RAMProg.execFor (rOff + 4) (body2.exec inp) G.numVerts 0 st1').2.2 = m2 from rfl,
      hst2_rN, hC2]
    rw [show st2.setMem outOffB G.numVerts G.numEdges = st2' from rfl, hst2'_rN]
  rw [hrun_full]
  have houtOff : ∀ i ≤ G.numVerts, st3.mem outOffB i = prefOff i := by
    intro i hi
    rw [hmem3 outOffB h_oo_od h_oo_pt]
    simp only [st2', RAMState.setMem_eq, true_and]
    by_cases hN_eq : i = G.numVerts
    · subst hN_eq; simp only [↓reduceIte, hpref_end]
    · simp only [hN_eq, ↓reduceIte, (hPref2 i (by omega)).1]
  have hdst_lt3 : ∀ p < prefOff G.numVerts, st3.mem outDstB p < G.numVerts := by
    intro p hp
    rw [hpref_end] at hp
    have hex : ∃ v < G.numVerts, prefOff v ≤ p ∧ p < prefOff (v + 1) := by
      suffices h : ∀ n ≤ G.numVerts, p < prefOff n →
          ∃ v < n, prefOff v ≤ p ∧ p < prefOff (v + 1) from h G.numVerts le_rfl (by omega)
      intro n
      induction n with
      | zero => intro _ h; simp [prefOff] at h
      | succ n ih =>
        intro hle hlt
        by_cases hpn : p < prefOff n
        · obtain ⟨v, hv, h1, h2⟩ := ih (by omega) hpn
          exact ⟨v, by omega, h1, h2⟩
        · exact ⟨n, by omega, by omega, hlt⟩
    obtain ⟨v, hv, hp1, hp2⟩ := hex
    simp only [prefOff, Finset.sum_range_succ] at hp2
    exact (hsnd3 v hv p hp1 hp2).1
  let GR : CSRGraph :=
    { numVerts := G.numVerts
      off := prefOff
      dst := fun p ↦ st3.mem outDstB p
      hoff0 := by simp [prefOff]
      hmono := hpref_mono
      hdst := hdst_lt3 }
  have hsum_deg := G.sum_outDeg
  have hstep_sum1 : ∑ u ∈ Finset.range G.numVerts, (8 + 8 * (G.off (u + 1) - G.off u)) =
      8 * G.numVerts + 8 * G.numEdges := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      ← Finset.mul_sum, hsum_deg, mul_comm G.numVerts 8]
  have hstep_sum3 : ∑ u ∈ Finset.range G.numVerts, (8 + 10 * (G.off (u + 1) - G.off u)) =
      8 * G.numVerts + 10 * G.numEdges := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      ← Finset.mul_sum, hsum_deg, mul_comm G.numVerts 8]
  refine ⟨⟨GR, rfl, hpref_end, houtOff, fun _ _ ↦ rfl, fun u v ↦ ?_⟩, ?_, hreg3, ?_, ?_⟩
  · constructor
    · rintro ⟨hu, p, hp1, hp2, hdp⟩
      simp only [GR, prefOff, Finset.sum_range_succ] at hp1 hp2 hdp
      have h2 := (hsnd3 u hu p hp1 hp2).2
      rwa [hdp] at h2
    · intro hvu
      have hu := G.hasEdge_snd_lt hvu
      obtain ⟨p, hp1, hp2, hdp⟩ := hcmp3 u hu v hvu.1 hvu
      exact ⟨hu, p, hp1, by simpa [GR, prefOff, Finset.sum_range_succ] using hp2, hdp⟩
  · intro b hbo hbd hdg hpt a
    rw [hmem3 b hbd hpt]
    simp only [st2', RAMState.setMem_eq, hbo, false_and, ↓reduceIte]
    rw [hMem2 b hbo hpt, hMem1 b hdg]
  · rw [hstep_sum1] at hs1; rw [hstep_sum3] at hs3
    omega
  · repeat first
      | apply max_le | exact hm1 | exact hm2 | exact hm3 | exact hoo_le
      | exact hN_le | exact hM_le | exact Nat.zero_le _

end Papers.arxiv_2101_01945
