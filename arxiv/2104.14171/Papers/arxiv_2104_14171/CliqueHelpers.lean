module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Bulteau, Michael R. Fellows,
   Christian Komusiewicz, Frances Rosamond, "Parameterized String Equations", arXiv:2104.14171,
   https://arxiv.org/abs/2104.14171. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique
public import Papers.arxiv_2104_14171.Defs

import CslibFrontier.Computability.Complexity.Problems.Clique
import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Infix

/-!
# Section 4 (Part I): `Clique` Normalization Helpers and Theorem 5

Formalization of **Theorem 5 (`prop:W-hard-1eq`)** of *Parameterized String Equations*
(`arXiv:2104.14171`):

- `thm_5_StringEquations_r1_wOneHard`: `StringEquations` with `r = 1` equation is `W[1]`-hard for
  parameter `c` (`maxEqSize`) and hence for `k` (`numBlocks`).

This module also provides shared `Clique` graph-normalization helpers (`cliqueOrderedEdges`,
`orderedPairs`, `cliqueSmallDecide`, `sublist_of_pairwise_subset`, `exists_gaps_of_sublist`,
`mkEdgeSec_infix_two_mem`, `mkVertSec_infix_const`) reused by `ConstantEquations.lean`,
`ConstantEquationsEmpty.lean`, and `ConstantSizesThm10.lean`.
-/

public section

namespace Papers.arxiv_2104_14171

open Cslib Cslib.Complexity Turing.MultiTapeTM
open scoped List

/-! ### Shared `Clique` normalization and gap-matching helpers -/

/-- Strict lexicographically ordered list of undirected edges `(i, j)` (`i < j`) of `G`, indexed by
positions in `G.distinctVertices`. -/
@[expose] def cliqueOrderedEdges (G : Graph) : List (ℕ × ℕ) :=
  let vs := G.distinctVertices
  let n := vs.length
  (List.range n).flatMap fun i ↦
    ((List.range n).filter fun j ↦
      decide (i < j) && G.adjBool (vs.getD i 0) (vs.getD j 0)).map fun j ↦ (i, j)

/-- Strict lexicographically ordered list of index pairs `(i, j)` with `0 ≤ i < j < κ`. -/
@[expose] def orderedPairs (κ : ℕ) : List (ℕ × ℕ) :=
  (List.range κ).flatMap fun i ↦
    ((List.range κ).filter fun j ↦ decide (i < j)).map fun j ↦ (i, j)

theorem orderedPairs_eq (κ : ℕ) :
    orderedPairs κ = (List.range κ).flatMap fun i ↦
      ((List.range κ).filter fun j ↦ decide (i < j)).map fun j ↦ (i, j) :=
  rfl

/-- Polynomial-time decider for `Clique` on instances with target size `x.m ≤ 2`. -/
@[expose] def cliqueSmallDecide (x : CliqueInstance) : Bool :=
  if x.m == 0 then true
  else if x.m == 1 then decide (0 < x.graph.distinctVertices.length)
  else decide (0 < (cliqueOrderedEdges x.graph).length)

/-- Strict lexicographical order on pairs of natural numbers. -/
@[expose] def pairLexLt (e₁ e₂ : ℕ × ℕ) : Prop :=
  e₁.1 < e₂.1 ∨ (e₁.1 = e₂.1 ∧ e₁.2 < e₂.2)

theorem mem_cliqueOrderedEdges_iff {G : Graph} {i j : ℕ} :
    (i, j) ∈ cliqueOrderedEdges G ↔
      i < G.distinctVertices.length ∧ j < G.distinctVertices.length ∧ i < j ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0) := by
  simp only [cliqueOrderedEdges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hab, hadj⟩, rfl, rfl⟩
    exact ⟨ha, hb, hab, hadj⟩
  · rintro ⟨ha, hb, hab, hadj⟩
    exact ⟨i, ha, j, ⟨hb, hab, hadj⟩, rfl, rfl⟩

theorem mem_orderedPairs_iff {κ i j : ℕ} :
    (i, j) ∈ orderedPairs κ ↔ i < κ ∧ j < κ ∧ i < j := by
  simp only [orderedPairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hab⟩, rfl, rfl⟩
    exact ⟨ha, hb, hab⟩
  · rintro ⟨ha, hb, hab⟩
    exact ⟨i, ha, j, ⟨hb, hab⟩, rfl, rfl⟩

theorem length_orderedPairs_le (κ : ℕ) : (orderedPairs κ).length ≤ κ * κ := by
  unfold orderedPairs
  rw [List.length_flatMap]
  have hle : ∀ l : List ℕ,
      (l.map fun i ↦ ((List.range κ).filter fun j ↦ decide (i < j)).length).sum ≤
        l.length * κ := by
    intro l
    induction l with
    | nil => simp
    | cons a ls ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 : ((List.range κ).filter fun j ↦ decide (a < j)).length ≤ κ :=
        (List.length_filter_le _ _).trans (by simp)
      have h2 : (ls.length + 1) * κ = ls.length * κ + κ := by ring
      omega
  simpa only [List.length_map, List.length_range] using hle (List.range κ)

theorem pairLexLt_trans {a b c : ℕ × ℕ} (hab : pairLexLt a b) (hbc : pairLexLt b c) :
    pairLexLt a c := by
  unfold pairLexLt at *
  omega

theorem pairLexLt_irrefl (a : ℕ × ℕ) : ¬pairLexLt a a := by
  unfold pairLexLt; omega

theorem pairLexLt_cliqueOrderedEdges (G : Graph) :
    (cliqueOrderedEdges G).Pairwise pairLexLt := by
  unfold cliqueOrderedEdges
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · rw [List.pairwise_map]
    refine (List.pairwise_lt_range.filter _).imp fun {a b} hab ↦ ?_
    exact Or.inr ⟨rfl, hab⟩
  · refine List.pairwise_lt_range.imp fun {i₁ i₂} hlt e₁ he₁ e₂ he₂ ↦ ?_
    simp only [List.mem_map] at he₁ he₂
    obtain ⟨_, _, rfl⟩ := he₁
    obtain ⟨_, _, rfl⟩ := he₂
    exact Or.inl hlt

theorem pairLexLt_orderedPairs (κ : ℕ) : (orderedPairs κ).Pairwise pairLexLt := by
  unfold orderedPairs
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · rw [List.pairwise_map]
    refine (List.pairwise_lt_range.filter _).imp fun {a b} hab ↦ ?_
    exact Or.inr ⟨rfl, hab⟩
  · refine List.pairwise_lt_range.imp fun {i₁ i₂} hlt e₁ he₁ e₂ he₂ ↦ ?_
    simp only [List.mem_map] at he₁ he₂
    obtain ⟨_, _, rfl⟩ := he₁
    obtain ⟨_, _, rfl⟩ := he₂
    exact Or.inl hlt

/-- If two lists are strictly ordered by a transitive irreflexive relation `R` and every element of
the first appears in the second, then the first is a sublist of the second. -/
theorem sublist_of_pairwise_subset {α : Type*} {R : α → α → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c) (hirrefl : ∀ a, ¬R a a) :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise R → l₂.Pairwise R → (∀ x ∈ l₁, x ∈ l₂) → l₁ <+ l₂
  | [], _, _, _, _ => List.nil_sublist _
  | a :: _, [], _, _, hsub => absurd (hsub a List.mem_cons_self) (by simp)
  | a :: as, b :: bs, h1, h2, hsub => by
    obtain ⟨ha_as, has⟩ := List.pairwise_cons.1 h1
    obtain ⟨hb_bs, hbs⟩ := List.pairwise_cons.1 h2
    have ha_mem := hsub a List.mem_cons_self
    rcases List.mem_cons.1 ha_mem with rfl | ha_bs
    · refine List.Sublist.cons_cons a
        (sublist_of_pairwise_subset htrans hirrefl has hbs fun x hx ↦ ?_)
      rcases List.mem_cons.1 (hsub x (List.mem_cons_of_mem a hx)) with rfl | hx_bs
      · exact absurd (ha_as x hx) (hirrefl x)
      · exact hx_bs
    · refine List.Sublist.cons b
        (sublist_of_pairwise_subset htrans hirrefl h1 hbs fun x hx ↦ ?_)
      rcases List.mem_cons.1 hx with rfl | hx_as
      · exact ha_bs
      · rcases List.mem_cons.1 (hsub x (List.mem_cons_of_mem a hx_as)) with rfl | hx_bs
        · exact absurd (htrans x a x (hb_bs a ha_bs) (ha_as x hx_as)) (hirrefl x)
        · exact hx_bs

/-- If `(x, idx)` belongs to `l.zipIdx`, then `x ∈ l`. -/
theorem mem_of_mem_zipIdx {α : Type*} {l : List α} {p : α × ℕ} (h : p ∈ l.zipIdx) : p.1 ∈ l := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem h
  simp only [List.length_zipIdx] at hk
  simp only [List.getElem_zipIdx, Nat.zero_add] at hget
  rw [← congrArg Prod.fst hget]
  exact List.getElem_mem hk

/-- Given a sublist `sub <+ full` of separator-tagged items where `initSep` and every item's
trailing separator are non-empty, there exist non-empty gap strings filling the regions around
`sub`. -/
theorem exists_gaps_of_sublist {α : Type*} (item : α → List ℕ) :
    ∀ {sub full : List (α × List ℕ)} (initSep : List ℕ),
      sub <+ full → initSep ≠ [] → (∀ p ∈ full, p.2 ≠ []) →
      ∃ gaps : List (List ℕ), gaps.length = sub.length + 1 ∧ (∀ g ∈ gaps, g ≠ []) ∧
        initSep ++ full.flatMap (fun p ↦ item p.1 ++ p.2) =
          gaps.getD 0 [] ++
            (sub.zipIdx.flatMap fun (p, idx) ↦ item p.1 ++ gaps.getD (idx + 1) [])
  | [], [], initSep, _, hinit, _ =>
    ⟨[initSep], rfl, fun g hg ↦ by simp only [List.mem_singleton] at hg; exact hg ▸ hinit, by simp⟩
  | [], p :: full', initSep, _, hinit, hne => by
    have hinit' : initSep ++ item p.1 ++ p.2 ≠ [] := by simp [hinit]
    obtain ⟨gaps, hlen, hgne, heq⟩ := exists_gaps_of_sublist item (initSep ++ item p.1 ++ p.2)
      (List.nil_sublist full') hinit' fun q hq ↦ hne q (List.mem_cons_of_mem p hq)
    refine ⟨gaps, hlen, hgne, ?_⟩
    simpa [List.flatMap_cons, List.append_assoc] using heq
  | a :: sub', p :: full', initSep, hsub, hinit, hne => by
    cases hsub with
    | cons _ h' =>
      have hinit' : initSep ++ item p.1 ++ p.2 ≠ [] := by simp [hinit]
      obtain ⟨gaps, hlen, hgne, heq⟩ := exists_gaps_of_sublist item (initSep ++ item p.1 ++ p.2)
        h' hinit' fun q hq ↦ hne q (List.mem_cons_of_mem p hq)
      refine ⟨gaps, hlen, hgne, ?_⟩
      simpa [List.flatMap_cons, List.append_assoc] using heq
    | cons_cons _ h' =>
      obtain ⟨gaps', hlen', hgne', heq'⟩ := exists_gaps_of_sublist item a.2 h'
        (hne a List.mem_cons_self) fun q hq ↦ hne q (List.mem_cons_of_mem a hq)
      refine ⟨initSep :: gaps', by simp [hlen'], ?_, ?_⟩
      · intro g hg
        rcases List.mem_cons.1 hg with rfl | hg'
        · exact hinit
        · exact hgne' g hg'
      · have hzip : (a :: sub').zipIdx =
            (a, 0) :: sub'.zipIdx.map fun x ↦ (x.1, x.2 + 1) := by
          refine List.ext_getElem (by simp) fun idx h1 _ ↦ ?_
          cases idx with
          | zero => simp
          | succ k => simp [Nat.add_comm]
        rw [List.flatMap_cons, hzip, List.flatMap_cons, List.flatMap_map, List.getD_cons_zero]
        have hmap : (sub'.zipIdx.flatMap fun x ↦
            item x.1.1 ++ (initSep :: gaps').getD (x.2 + 1 + 1) []) =
            sub'.zipIdx.flatMap fun (p, idx) ↦ item p.1 ++ gaps'.getD (idx + 1) [] := by
          refine List.flatMap_congr fun x _ ↦ ?_
          simp only [List.getD_cons_succ]
        change initSep ++ (item a.1 ++ a.2 ++ full'.flatMap fun p ↦ item p.1 ++ p.2) =
          initSep ++ ((item a.1 ++ (initSep :: gaps').getD 1 []) ++
            sub'.zipIdx.flatMap fun x ↦ item x.1.1 ++ (initSep :: gaps').getD (x.2 + 1 + 1) [])
        rw [hmap, List.getD_cons_succ, List.append_assoc, List.append_assoc, heq']

/-- Characterization of `Clique` via strictly increasing index chains in `cliqueOrderedEdges`. -/
theorem mem_Clique_iff_strict_chain (x : CliqueInstance) :
    x ∈ Clique ↔
      ∃ f : ℕ → ℕ, (∀ i < x.m, f i < x.graph.distinctVertices.length) ∧
        (∀ i j, i < j → j < x.m → f i < f j ∧ (f i, f j) ∈ cliqueOrderedEdges x.graph) := by
  rw [mem_Clique_iff]
  set vs := x.graph.distinctVertices
  constructor
  · rintro ⟨S, hSv, hcl, hcard⟩
    let I : Finset ℕ := S.image fun v ↦ vs.idxOf v
    have hinj : Set.InjOn (fun v ↦ vs.idxOf v) (S : Set ℕ) := by
      intro u hu v hv heq
      have hu_vs : u ∈ vs := Graph.mem_distinctVertices.2 (hSv u hu)
      have hv_vs : v ∈ vs := Graph.mem_distinctVertices.2 (hSv v hv)
      have h1 : vs[vs.idxOf u]'(List.idxOf_lt_length_iff.2 hu_vs) = u := List.getElem_idxOf _
      have h2 : vs[vs.idxOf v]'(List.idxOf_lt_length_iff.2 hv_vs) = v := List.getElem_idxOf _
      rw [← h1, ← h2]; simp only [heq]
    have hIcard : I.card = x.m := (Finset.card_image_of_injOn hinj).trans hcard
    let emb := I.orderEmbOfFin hIcard
    let f : ℕ → ℕ := fun i ↦ if hi : i < x.m then emb ⟨i, hi⟩ else 0
    have hf_mem : ∀ i (hi : i < x.m), f i ∈ I := fun i hi ↦ by
      simp only [f, hi, ↓reduceDIte]; exact Finset.orderEmbOfFin_mem I hIcard ⟨i, hi⟩
    have hf_lt : ∀ i < x.m, f i < vs.length := by
      intro i hi
      obtain ⟨v, hvS, hvi⟩ := Finset.mem_image.1 (hf_mem i hi)
      rw [← hvi]
      exact List.idxOf_lt_length_iff.2 (Graph.mem_distinctVertices.2 (hSv v hvS))
    have hf_val : ∀ i < x.m, vs.getD (f i) 0 ∈ S := by
      intro i hi
      obtain ⟨v, hvS, hvi⟩ := Finset.mem_image.1 (hf_mem i hi)
      have hv_lt : vs.idxOf v < vs.length :=
        List.idxOf_lt_length_iff.2 (Graph.mem_distinctVertices.2 (hSv v hvS))
      have hget : vs.getD (f i) 0 = v := by
        rw [← hvi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv_lt, Option.getD_some,
          List.getElem_idxOf]
      rwa [hget]
    refine ⟨f, hf_lt, fun i j hij hj ↦ ?_⟩
    have hi : i < x.m := hij.trans hj
    have hlt : f i < f j := by
      simp only [f, hi, hj, ↓reduceDIte]
      exact emb.strictMono (show (⟨i, hi⟩ : Fin x.m) < ⟨j, hj⟩ from hij)
    refine ⟨hlt, mem_cliqueOrderedEdges_iff.2 ⟨hf_lt i hi, hf_lt j hj, hlt, ?_⟩⟩
    have hne : vs.getD (f i) 0 ≠ vs.getD (f j) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (hf_lt i hi), List.getElem?_eq_getElem (hf_lt j hj),
        Option.getD_some, Option.getD_some]
      intro heq
      have := (List.Nodup.getElem_inj_iff x.graph.nodup_distinctVertices).1 heq
      omega
    exact hcl (hf_val i hi) (hf_val j hj) hne
  · rintro ⟨f, hflt, hfedge⟩
    let S : Finset ℕ := (Finset.range x.m).image fun i ↦ vs.getD (f i) 0
    have hinj : Set.InjOn (fun i ↦ vs.getD (f i) 0) (Finset.range x.m : Set ℕ) := by
      intro i hi j hj heq
      dsimp only at heq
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (hflt i hi), List.getElem?_eq_getElem (hflt j hj),
        Option.getD_some, Option.getD_some] at heq
      have hfeq : f i = f j := (List.Nodup.getElem_inj_iff x.graph.nodup_distinctVertices).1 heq
      rcases lt_trichotomy i j with hij | rfl | hji
      · have := (hfedge i j hij hj).1; omega
      · rfl
      · have := (hfedge j i hji hi).1; omega
    refine ⟨S, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
      have hi_lt : i < x.m := Finset.mem_range.1 hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hflt i hi_lt), Option.getD_some]
      exact Graph.mem_distinctVertices.1 (List.getElem_mem _)
    · intro u hu v hv huv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
      have hi_lt : i < x.m := Finset.mem_range.1 hi
      have hj_lt : j < x.m := Finset.mem_range.1 hj
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact (mem_cliqueOrderedEdges_iff.1 (hfedge i j hij hj_lt).2).2.2.2
      · exact absurd rfl huv
      · exact (mem_cliqueOrderedEdges_iff.1 (hfedge j i hji hi_lt).2).2.2.2.symm
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range]

theorem cliqueSmallDecide_eq_true_iff {x : CliqueInstance} (hm : x.m ≤ 2) :
    cliqueSmallDecide x = true ↔ x ∈ Clique := by
  rw [mem_Clique_iff_strict_chain]
  unfold cliqueSmallDecide
  rcases Nat.le_iff_lt_or_eq.1 hm with hm1 | hm2
  · rcases Nat.le_iff_lt_or_eq.1 (Nat.lt_succ_iff.1 hm1) with hm0 | hm1'
    · have h0 : x.m = 0 := by omega
      simp only [h0, beq_self_eq_true, ↓reduceIte, true_iff]
      exact ⟨fun _ ↦ 0, fun i hi ↦ by omega, fun i j _ hj ↦ by omega⟩
    · simp only [hm1', beq_iff_eq, one_ne_zero, ↓reduceIte, decide_eq_true_eq]
      constructor
      · intro hpos
        exact ⟨fun _ ↦ 0, fun i hi ↦ by omega, fun i j hij hj ↦ by omega⟩
      · rintro ⟨f, hflt, _⟩
        have := hflt 0 (by omega)
        omega
  · simp only [hm2, beq_iff_eq, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
      decide_eq_true_eq]
    constructor
    · intro hpos
      obtain ⟨⟨u, v⟩, hmem⟩ := List.exists_mem_of_length_pos hpos
      obtain ⟨hu, hv, huv, hadj⟩ := mem_cliqueOrderedEdges_iff.1 hmem
      refine ⟨fun i ↦ if i = 0 then u else v, fun i hi ↦ by dsimp only; split_ifs <;> omega,
        fun i j hij hj ↦ ?_⟩
      have hi0 : i = 0 := by omega
      have hj1 : j = 1 := by omega
      subst hi0; subst hj1
      exact ⟨huv, hmem⟩
    · rintro ⟨f, _, hfedge⟩
      have hmem := (hfedge 0 1 (by omega) (by omega)).2
      exact List.length_pos_of_mem hmem

theorem computableInPolyTime_cliqueOrderedEdges :
    ComputableInPolyTime cliqueOrderedEdges encGraph (encList (encPair encUnary encUnary)) := by
  unfold cliqueOrderedEdges
  have hvs : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices) encGraph (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices.length) encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hvs
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn) ?_
  let encGI := encPair encGraph encUnary
  have hG1 : ComputableInPolyTime (fun p : Graph × ℕ ↦ p.1) encGI encGraph :=
    .fst encGraph encUnary
  have hi1 : ComputableInPolyTime (fun p : Graph × ℕ ↦ p.2) encGI encUnary :=
    .snd encGraph encUnary
  have hfilt : ComputableInPolyTime
      (fun p : Graph × ℕ ↦
        (List.range p.1.distinctVertices.length).filter fun j ↦
          decide (p.2 < j) &&
            p.1.adjBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD j 0))
      encGI (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp (hn.comp hG1)) ?_
    let encGIJ := encPair encGI encUnary
    have hG2 := hG1.comp (.fst encGI encUnary)
    have hi2 := hi1.comp (.fst encGI encUnary)
    have hj2 : ComputableInPolyTime (fun z : (Graph × ℕ) × ℕ ↦ z.2) encGIJ encUnary :=
      .snd encGI encUnary
    have hvi := ComputableInPolyTime.listGetDWithInput (encA := encNat) (hvs.comp hG2) hi2 0
    have hvj := ComputableInPolyTime.listGetDWithInput (encA := encNat) (hvs.comp hG2) hj2 0
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_lt' hi2 hj2)
      (Graph.computableInPolyTime_adjBool_comp hG2 hvi hvj)
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  exact (hi1.comp (.fst encGI encUnary)).prod (.snd encGI encUnary)

theorem computableInPolyTime_orderedPairs :
    ComputableInPolyTime orderedPairs encUnary (encList (encPair encUnary encUnary)) := by
  unfold orderedPairs
  refine ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.range.comp ComputableInPolyTime.id') ?_
  let encKI := encPair encUnary encUnary
  have hfilt : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ (List.range p.1).filter fun j ↦ decide (p.2 < j))
      encKI (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput
      (ComputableInPolyTime.range.comp (.fst encUnary encUnary)) ?_
    exact ComputableInPolyTime.unary_lt'
      ((ComputableInPolyTime.snd encUnary encUnary).comp (.fst encKI encUnary))
      (.snd encKI encUnary)
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  exact ((ComputableInPolyTime.snd encUnary encUnary).comp (.fst encKI encUnary)).prod
    (.snd encKI encUnary)

theorem computableInPolyTime_clique_graph :
    ComputableInPolyTime (fun x : CliqueInstance ↦ x.graph) encCliqueInstance encGraph :=
  encCliqueInstance_graph_polyTime ComputableInPolyTime.id'

theorem computableInPolyTime_clique_m :
    ComputableInPolyTime (fun x : CliqueInstance ↦ x.m) encCliqueInstance encNat :=
  encCliqueInstance_m_polyTime ComputableInPolyTime.id'

theorem computableInPolyTime_cliqueSmallDecide :
    ComputableInPolyTime cliqueSmallDecide encCliqueInstance encBool := by
  unfold cliqueSmallDecide
  have hm := computableInPolyTime_clique_m
  have hG := computableInPolyTime_clique_graph
  have h0 : ComputableInPolyTime (fun x : CliqueInstance ↦ x.m == 0) encCliqueInstance encBool :=
    (ComputableInPolyTime.decide_eq' hm (ComputableInPolyTime.const 0)).of_enc_eq fun _ ↦
      by simp [Bool.beq_eq_decide_eq]
  have h1 : ComputableInPolyTime (fun x : CliqueInstance ↦ x.m == 1) encCliqueInstance encBool :=
    (ComputableInPolyTime.decide_eq' hm (ComputableInPolyTime.const 1)).of_enc_eq fun _ ↦
      by simp [Bool.beq_eq_decide_eq]
  have hposV := ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0)
    ((ComputableInPolyTime.length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp hG))
  have hposE := ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0)
    ((ComputableInPolyTime.length_list _).comp (computableInPolyTime_cliqueOrderedEdges.comp hG))
  exact ComputableInPolyTime.ite' h0 (ComputableInPolyTime.const true)
    (ComputableInPolyTime.ite' h1 hposV hposE)

/-- `x.m` in unary, capped at `x.graph.distinctVertices.length + 3` so it stays poly-time
computable while preserving the exact value whenever `x.m ≤ n` (if `x.m > n`, `x ∉ Clique`). -/
@[expose] def cliqueCappedM (x : CliqueInstance) : ℕ :=
  min x.m (x.graph.distinctVertices.length + 3)

theorem computableInPolyTime_cliqueCappedM :
    ComputableInPolyTime cliqueCappedM encCliqueInstance encUnary := by
  unfold cliqueCappedM
  have hn3 := ComputableInPolyTime.unary_add'
    ((ComputableInPolyTime.length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp computableInPolyTime_clique_graph))
    (ComputableInPolyTime.const 3)
  exact (ComputableInPolyTime.binary_min_unary' hn3 computableInPolyTime_clique_m).of_enc_eq
    fun x ↦ by congr 1; exact Nat.min_comm _ _

/-! ### Shared target-string structure lemmas (`edgeSec` and `vertSec`) -/

/-- Edge section string `y_0 ∏_{idx} (u_idx v_idx y_{idx+1})` where `sepBase ≥ n`. -/
@[expose] def mkEdgeSec (sepBase : ℕ) (es : List (ℕ × ℕ)) : List ℕ :=
  [sepBase] ++ es.zipIdx.flatMap fun (e, idx) ↦ [e.1, e.2, sepBase + idx + 1]

theorem mkEdgeSec_eq (sepBase : ℕ) (es : List (ℕ × ℕ)) :
    mkEdgeSec sepBase es =
      [sepBase] ++ es.zipIdx.flatMap fun (e, idx) ↦ [e.1, e.2, sepBase + idx + 1] :=
  rfl

/-- Every element of `mkEdgeSec sepBase es` at a `3 * k` position is `≥ sepBase`, and every
length-3 contiguous infix of `mkEdgeSec sepBase es` contains an element `≥ sepBase`. -/
theorem mkEdgeSec_infix_three_has_sep {sepBase : ℕ} {es : List (ℕ × ℕ)} {u : List ℕ}
    (hinf : u <:+: mkEdgeSec sepBase es) (hlen : 3 ≤ u.length) :
    ∃ a ∈ u, sepBase ≤ a := by
  have hmod : ∀ (l : List (ℕ × ℕ)) (off : ℕ) (i : ℕ) (hi : i < (l.zipIdx off).length * 3 + 1),
      i % 3 = 0 →
      sepBase ≤ ([sepBase + off] ++ (l.zipIdx off).flatMap fun (e, idx) ↦
        [e.1, e.2, sepBase + idx + 1])[i]'(by
          have hlen_f : ((l.zipIdx off).flatMap fun (e, idx) ↦
              [e.1, e.2, sepBase + idx + 1]).length = (l.zipIdx off).length * 3 := by
            rw [List.length_flatMap]
            have : ((l.zipIdx off).map fun (e, idx) ↦ ([e.1, e.2, sepBase + idx + 1]).length) =
                List.replicate (l.zipIdx off).length 3 :=
              List.ext_getElem (by simp) fun j hj _ ↦ by simp
            rw [this, List.sum_replicate, smul_eq_mul]
          simp only [List.length_append, List.length_singleton, hlen_f]; omega) := by
    intro l
    induction l with
    | nil =>
      intro off i hi _
      simp only [List.zipIdx_nil, List.length_nil, Nat.zero_mul, Nat.zero_add] at hi
      have hi0 : i = 0 := by omega
      subst hi0; simp
    | cons e rest ih =>
      intro off i hi h3
      cases i with
      | zero => simp
      | succ i' =>
        cases i' with
        | zero => omega
        | succ i'' =>
          cases i'' with
          | zero => omega
          | succ j =>
            have hj_lt : j < (rest.zipIdx (off + 1)).length * 3 + 1 := by
              simp only [List.zipIdx_cons, List.length_cons] at hi ⊢; omega
            have hj3 : j % 3 = 0 := by omega
            have hrec := ih (off + 1) j hj_lt hj3
            have hstep : ([sepBase + off] ++ ((e :: rest).zipIdx off).flatMap fun (p, idx) ↦
                [p.1, p.2, sepBase + idx + 1]) =
                [sepBase + off, e.1, e.2] ++
                  ([sepBase + (off + 1)] ++ (rest.zipIdx (off + 1)).flatMap fun (p, idx) ↦
                    [p.1, p.2, sepBase + idx + 1]) := by
              simp [List.zipIdx_cons, List.flatMap_cons, Nat.add_assoc]
            simpa [hstep, Nat.add_assoc] using hrec
  obtain ⟨pre, suf, heq⟩ := hinf
  have hlen_f : (es.zipIdx.flatMap fun (e, idx) ↦ [e.1, e.2, sepBase + idx + 1]).length =
      es.zipIdx.length * 3 := by
    rw [List.length_flatMap]
    have : (es.zipIdx.map fun (e, idx) ↦ ([e.1, e.2, sepBase + idx + 1]).length) =
        List.replicate es.zipIdx.length 3 := List.ext_getElem (by simp) fun j _ _ ↦ by simp
    rw [this, List.sum_replicate, smul_eq_mul]
  have hT_len : (mkEdgeSec sepBase es).length = es.zipIdx.length * 3 + 1 := by
    simp only [mkEdgeSec, List.length_append, List.length_singleton, hlen_f]; omega
  let r := (3 - pre.length % 3) % 3
  have hr_lt : r < 3 := Nat.mod_lt _ (by omega)
  have hr_u : r < u.length := hr_lt.trans_le hlen
  have hidx_lt : pre.length + r < (mkEdgeSec sepBase es).length := by
    have := congrArg List.length heq
    simp only [List.length_append] at this
    omega
  have hmod0 : (pre.length + r) % 3 = 0 := by dsimp only [r]; omega
  have hsep := hmod es 0 (pre.length + r) (by simpa [hT_len] using hidx_lt) hmod0
  have hget : u[r] = (mkEdgeSec sepBase es)[pre.length + r] := by
    have hopt := congrArg (fun l ↦ l[pre.length + r]?) heq
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hr_u, List.getElem?_eq_getElem hr_u,
      List.getElem?_eq_getElem hidx_lt, Option.some.injEq] at hopt
    exact hopt
  refine ⟨u[r], List.getElem_mem hr_u, ?_⟩
  rw [hget]
  simpa [mkEdgeSec] using hsep

/-- Any length-2 contiguous infix `[a, b]` of `mkEdgeSec sepBase es` with `a < sepBase` and
`b < sepBase` must be an edge `(a, b) ∈ es`. -/
theorem mkEdgeSec_infix_two_mem {sepBase : ℕ} {es : List (ℕ × ℕ)} {a b : ℕ}
    (hinf : [a, b] <:+: mkEdgeSec sepBase es) (ha : a < sepBase) (hb : b < sepBase) :
    (a, b) ∈ es := by
  have haux : ∀ (l : List (ℕ × ℕ)) (off : ℕ),
      [a, b] <:+: ([sepBase + off] ++ (l.zipIdx off).flatMap fun (e, idx) ↦
        [e.1, e.2, sepBase + idx + 1]) → (a, b) ∈ l := by
    intro l
    induction l with
    | nil =>
      intro off h
      have := h.length_le
      simp at this
    | cons e rest ih =>
      intro off h
      obtain ⟨pre, suf, heq⟩ := h
      have hstep : ([sepBase + off] ++ ((e :: rest).zipIdx off).flatMap fun (p, idx) ↦
          [p.1, p.2, sepBase + idx + 1]) =
          (sepBase + off) :: e.1 :: e.2 ::
            ([sepBase + (off + 1)] ++ (rest.zipIdx (off + 1)).flatMap fun (p, idx) ↦
              [p.1, p.2, sepBase + idx + 1]) := by
        simp [List.zipIdx_cons, List.flatMap_cons, Nat.add_assoc]
      rw [hstep] at heq
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
        omega
      | cons p₁ pre₁ =>
        cases pre₁ with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
          rcases heq with ⟨_, h1, h2, _⟩
          have : (a, b) = e := Prod.ext h1 h2
          exact this ▸ List.mem_cons_self
        | cons p₂ pre₂ =>
          cases pre₂ with
          | nil =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
            rcases heq with ⟨_, _, _, h3, _⟩
            omega
          | cons p₃ pre₃ =>
            simp only [List.cons_append, List.cons.injEq] at heq
            exact List.mem_cons_of_mem e (ih (off + 1) ⟨pre₃, suf, heq.2.2.2⟩)
  exact haux es 0 (by simpa [mkEdgeSec] using hinf)

/-- Every separator `sepBase + j` occurs at most once in `mkEdgeSec sepBase es` whenever all edge
endpoints are `< sepBase`. -/
theorem mkEdgeSec_count_sep {sepBase : ℕ} {es : List (ℕ × ℕ)}
    (hlt : ∀ e ∈ es, e.1 < sepBase ∧ e.2 < sepBase) (j : ℕ) :
    (mkEdgeSec sepBase es).count (sepBase + j) ≤ 1 := by
  have haux : ∀ (l : List (ℕ × ℕ)) (off : ℕ), (∀ e ∈ l, e.1 < sepBase ∧ e.2 < sepBase) →
      (([sepBase + off] ++ (l.zipIdx off).flatMap fun (e, idx) ↦
        [e.1, e.2, sepBase + idx + 1]).count (sepBase + j)) ≤ (if off ≤ j then 1 else 0) := by
    intro l
    induction l with
    | nil =>
      intro off _
      simp only [List.zipIdx_nil, List.flatMap_nil, List.append_nil, List.count_singleton,
        beq_iff_eq]
      split_ifs <;> omega
    | cons e rest ih =>
      intro off hl
      have he := hl e List.mem_cons_self
      have hrest := ih (off + 1) fun q hq ↦ hl q (List.mem_cons_of_mem e hq)
      have hstep : ([sepBase + off] ++ ((e :: rest).zipIdx off).flatMap fun (p, idx) ↦
          [p.1, p.2, sepBase + idx + 1]) =
          [sepBase + off, e.1, e.2] ++
            ([sepBase + (off + 1)] ++ (rest.zipIdx (off + 1)).flatMap fun (p, idx) ↦
              [p.1, p.2, sepBase + idx + 1]) := by
        simp [List.zipIdx_cons, List.flatMap_cons, Nat.add_assoc]
      rw [hstep, List.count_append]
      have h3 : ([sepBase + off, e.1, e.2]).count (sepBase + j) = if off = j then 1 else 0 := by
        simp only [List.count_cons, List.count_nil, beq_iff_eq]
        have h1 : e.1 ≠ sepBase + j := by omega
        have h2 : e.2 ≠ sepBase + j := by omega
        simp only [h1, h2, ↓reduceIte, Nat.add_zero]
        split_ifs <;> omega
      rw [h3]
      split_ifs at hrest ⊢ <;> omega
  have h0 := haux es 0 hlt
  simp only [Nat.zero_le, ↓reduceIte, Nat.add_zero] at h0
  exact h0

/-- Vertex section string `x_0 ∏_{v < n} (v^{m} x_{v+1})` where `x_i = n + i`. -/
@[expose] def mkVertSec (n m : ℕ) : List ℕ :=
  [n] ++ (List.range n).flatMap fun v ↦ List.replicate m v ++ [n + v + 1]

theorem mkVertSec_eq (n m : ℕ) :
    mkVertSec n m = [n] ++ (List.range n).flatMap fun v ↦ List.replicate m v ++ [n + v + 1] :=
  rfl

/-- Any contiguous infix of `mkVertSec n m` consisting solely of vertex symbols `< n` is constant
(all its elements are equal). -/
theorem mkVertSec_infix_const {n m : ℕ} {u : List ℕ}
    (hinf : u <:+: mkVertSec n m) (hu : ∀ a ∈ u, a < n) :
    ∀ a ∈ u, ∀ b ∈ u, a = b := by
  have haux : ∀ (l : List ℕ), ∀ {u : List ℕ},
      u <:+: (l.flatMap fun v ↦ [n + v] ++ List.replicate m v) ++ [n + n] →
      (∀ a ∈ u, a < n) → ∀ a ∈ u, ∀ b ∈ u, a = b := by
    intro l
    induction l with
    | nil =>
      intro u h hu a ha
      obtain ⟨pre, suf, heq⟩ := h
      simp only [List.flatMap_nil, List.nil_append] at heq
      have hmem : a ∈ [n + n] := by rw [← heq]; simp [ha]
      simp only [List.mem_singleton] at hmem
      have := hu a ha; omega
    | cons v rest ih =>
      intro u h hu
      obtain ⟨pre, suf, heq⟩ := h
      rw [List.flatMap_cons, List.append_assoc, List.append_assoc, List.singleton_append] at heq
      cases pre with
      | nil =>
        cases u with
        | nil => intro a ha; simp at ha
        | cons x xs =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
          have := hu x List.mem_cons_self; omega
      | cons p pre' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨_, heq'⟩
        have hsub_all : pre' ++ (u ++ suf) = List.replicate m v ++
            ((rest.flatMap fun w ↦ [n + w] ++ List.replicate m w) ++ [n + n]) := by
          simpa [List.append_assoc] using heq'
        by_cases hpre_le : pre'.length < m
        · have hu_in_rep : pre'.length + u.length ≤ m := by
            by_contra hgt
            push Not at hgt
            have hidx_u : m - pre'.length < u.length := by omega
            have hval := congrArg (fun l ↦ l[m]?) hsub_all
            have hlhs : (pre' ++ (u ++ suf))[m]? = some u[m - pre'.length] := by
              rw [List.getElem?_append_right (by omega), List.getElem?_append_left hidx_u,
                List.getElem?_eq_getElem hidx_u]
            have hrhs : (List.replicate m v ++
                ((rest.flatMap fun w ↦ [n + w] ++ List.replicate m w) ++ [n + n]))[m]? =
                some (((rest.flatMap fun w ↦ [n + w] ++ List.replicate m w) ++ [n + n])[0]'(by
                  cases rest <;> simp)) := by
              rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self,
                List.getElem?_eq_getElem (by cases rest <;> simp)]
            rw [hlhs, hrhs, Option.some.injEq] at hval
            have hge : n ≤ ((rest.flatMap fun w ↦ [n + w] ++ List.replicate m w) ++ [n + n])[0]'(by
                cases rest <;> simp) := by
              cases rest with
              | nil => simp
              | cons w ws => simp [List.flatMap_cons]
            have := hu u[m - pre'.length] (List.getElem_mem hidx_u)
            omega
          have hu_rep : ∀ a ∈ u, a = v := by
            intro a ha
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ha
            have hval := congrArg (fun l ↦ l[pre'.length + idx]?) hsub_all
            have hlhs : (pre' ++ (u ++ suf))[pre'.length + idx]? = some u[idx] := by
              rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
                List.getElem?_append_left hidx, List.getElem?_eq_getElem hidx]
            have hrhs : (List.replicate m v ++
                ((rest.flatMap fun w ↦ [n + w] ++ List.replicate m w) ++ [n + n]))[pre'.length +
                  idx]? =
                some v := by
              rw [List.getElem?_append_left (by simp; omega),
                List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate]
            rw [hlhs, hrhs, Option.some.injEq] at hval
            exact hval
          intro a ha b hb
          rw [hu_rep a ha, hu_rep b hb]
        · have hdrop := congrArg (List.drop m) hsub_all
          rw [List.drop_append_of_le_length (by omega),
            List.drop_append_of_le_length (by simp)] at hdrop
          simp only [List.drop_replicate, Nat.sub_self, List.replicate_zero,
            List.nil_append] at hdrop
          exact ih ⟨pre'.drop m, suf, by simpa [List.append_assoc] using hdrop⟩ hu
  have hrew : mkVertSec n m =
      ((List.range n).flatMap fun v ↦ [n + v] ++ List.replicate m v) ++ [n + n] := by
    unfold mkVertSec
    have hgen : ∀ k : ℕ,
        [n] ++ ((List.range k).flatMap fun v ↦ List.replicate m v ++ [n + v + 1]) =
          ((List.range k).flatMap fun v ↦ [n + v] ++ List.replicate m v) ++ [n + k] := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
          List.flatMap_singleton, ← List.append_assoc, ihk]
        simp [List.append_assoc, Nat.add_assoc]
    exact hgen n
  exact haux (List.range n) (hrew ▸ hinf) hu

/-! ### Theorem 5 (`prop:W-hard-1eq`): `StringEquations` with `r = 1` is `W[1]`-hard for `c` -/

/-- Fixed satisfiable single-equation instance for Theorem 5 edge cases. -/
@[expose] def yes1Eq : StringEquationsSystem := ⟨[⟨[0], [0]⟩]⟩

/-- Fixed unsatisfiable single-equation instance for Theorem 5 edge cases. -/
@[expose] def no1Eq : StringEquationsSystem := ⟨[⟨[0], [0, 1]⟩]⟩

/-- Reduction from `Clique` to single-equation `StringEquations` (`r = 1`), following
`arXiv:2104.14171`, Theorem 5 (`prop:W-hard-1eq`). -/
@[expose] def cliqueTo1Eq (x : CliqueInstance) : StringEquationsSystem :=
  let κ := cliqueCappedM x
  let n := x.graph.distinctVertices.length
  let es := cliqueOrderedEdges x.graph
  if decide (x.m ≤ 2) then
    if cliqueSmallDecide x then yes1Eq else no1Eq
  else if decide (n < x.m) || decide (es.length = 0) then
    no1Eq
  else
    let ps := orderedPairs κ
    let target := mkEdgeSec n es
    let blocks := [κ] ++ ps.zipIdx.flatMap fun (p, idx) ↦ [p.1, p.2, κ + idx + 1]
    ⟨[⟨target, blocks⟩]⟩

theorem cliqueTo1Eq_props (x : CliqueInstance) :
    (cliqueTo1Eq x).numEquations = 1 ∧ (cliqueTo1Eq x).maxEqSize ≤ 3 * x.m * x.m + 3 := by
  dsimp only [cliqueTo1Eq]
  split_ifs with h1 h2 h3
  · exact ⟨rfl, by simp [yes1Eq, StringEquationsSystem.maxEqSize_eq]⟩
  · exact ⟨rfl, by simp [no1Eq, StringEquationsSystem.maxEqSize_eq]⟩
  · exact ⟨rfl, by simp [no1Eq, StringEquationsSystem.maxEqSize_eq]⟩
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h3
    have hκ : cliqueCappedM x = x.m := Nat.min_eq_left (by omega)
    refine ⟨rfl, ?_⟩
    have hlen : ([cliqueCappedM x] ++
        (orderedPairs (cliqueCappedM x)).zipIdx.flatMap
          fun (p, idx) ↦ [p.1, p.2, cliqueCappedM x + idx + 1]).length =
        1 + (orderedPairs (cliqueCappedM x)).length * 3 := by
      simp only [List.length_append, List.length_singleton, List.length_flatMap]
      have hmap : ((orderedPairs (cliqueCappedM x)).zipIdx.map
          fun (p, idx) ↦ ([p.1, p.2, cliqueCappedM x + idx + 1]).length) =
          List.replicate (orderedPairs (cliqueCappedM x)).length 3 :=
        List.ext_getElem (by simp) fun j _ _ ↦ by simp
      rw [hmap, List.sum_replicate, smul_eq_mul]
    simp only [StringEquationsSystem.maxEqSize_eq, List.map_singleton, List.foldl_cons,
      List.foldl_nil,
      Nat.zero_max]
    rw [hlen, hκ]
    have hps := length_orderedPairs_le x.m
    nlinarith

theorem cliqueTo1Eq_mem_iff (x : CliqueInstance) :
    x ∈ Clique ↔ cliqueTo1Eq x ∈ StringEquations := by
  unfold cliqueTo1Eq
  by_cases hm2 : x.m ≤ 2
  · simp only [hm2, decide_true, ↓reduceIte]
    rw [← cliqueSmallDecide_eq_true_iff hm2]
    cases cliqueSmallDecide x
    · simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
      rintro ⟨_, σ, hne, hsat⟩
      have heq := hsat ⟨[0], [0, 1]⟩ List.mem_cons_self
      have h0 : 1 ≤ (σ 0).length := List.length_pos_iff_ne_nil.2 (hne 0 (by decide))
      have h1 : 1 ≤ (σ 1).length := List.length_pos_iff_ne_nil.2 (hne 1 (by decide))
      have hlen := congrArg List.length heq
      simp only [evalBlocks_eq_flatMap, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.length_append, List.length_singleton] at hlen
      omega
    · simp only [↓reduceIte, true_iff]
      exact ⟨by simp [yes1Eq, StringEquationsSystem.wellFormed_iff, StringEquation.wellFormed_iff],
        fun _ ↦ [0], fun _ _ ↦ by simp, fun eq heq ↦ by
        simp only [yes1Eq, List.mem_cons, List.not_mem_nil, or_false] at heq
        subst heq; rfl⟩
  · simp only [hm2, decide_false, Bool.false_eq_true, ↓reduceIte]
    set n := x.graph.distinctVertices.length
    set es := cliqueOrderedEdges x.graph
    by_cases hbad : n < x.m ∨ es.length = 0
    · have hcond : (decide (n < x.m) || decide (es.length = 0)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hbad
      simp only [hcond, ↓reduceIte]
      have hx_not : x ∉ Clique := by
        intro hx
        rw [mem_Clique_iff_strict_chain] at hx
        obtain ⟨f, hflt, hfedge⟩ := hx
        rcases hbad with hn_lt | hes0
        · have hcard :=
            Graph.le_card_of_mem_Clique (mem_Clique_iff_strict_chain x |>.2 ⟨f, hflt, hfedge⟩)
          rw [← Graph.length_distinctVertices] at hcard
          omega
        · have hmem := (hfedge 0 1 (by omega) (by omega)).2
          have := List.length_pos_of_mem hmem
          dsimp only [es] at hes0
          omega
      have hno : no1Eq ∉ StringEquations := by
        rintro ⟨_, σ, hne, hsat⟩
        have heq := hsat ⟨[0], [0, 1]⟩ List.mem_cons_self
        have h0 : 1 ≤ (σ 0).length := List.length_pos_iff_ne_nil.2 (hne 0 (by decide))
        have h1 : 1 ≤ (σ 1).length := List.length_pos_iff_ne_nil.2 (hne 1 (by decide))
        have hlen := congrArg List.length heq
        simp only [evalBlocks_eq_flatMap, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.length_append, List.length_singleton] at hlen
        omega
      exact ⟨fun hx ↦ absurd hx hx_not, fun h ↦ absurd h hno⟩
    · have hcond : (decide (n < x.m) || decide (es.length = 0)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact not_or.1 hbad
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      push Not at hbad
      have hκ : cliqueCappedM x = x.m := Nat.min_eq_left (by omega)
      simp only [hκ]
      set κ := x.m
      set ps := orderedPairs κ
      set target := mkEdgeSec n es
      set blocks := [κ] ++ ps.zipIdx.flatMap fun (p, idx) ↦ [p.1, p.2, κ + idx + 1]
      rw [mem_Clique_iff_strict_chain]
      constructor
      · rintro ⟨f, hflt, hfedge⟩
        let full : List ((ℕ × ℕ) × List ℕ) :=
          es.zipIdx.map fun (e, idx) ↦ (e, [n + idx + 1])
        have hfull_fst : full.map Prod.fst = es :=
          List.ext_getElem (by simp [full]) fun idx h1 _ ↦ by simp [full]
        let subPairs : List (ℕ × ℕ) := ps.map fun p ↦ (f p.1, f p.2)
        have hsub_pw : subPairs.Pairwise pairLexLt := by
          rw [List.pairwise_map]
          refine (pairLexLt_orderedPairs κ).imp_of_mem fun {p₁ p₂} hp₁ hp₂ hlt ↦ ?_
          obtain ⟨h1a, h1b, _⟩ := mem_orderedPairs_iff.1 hp₁
          obtain ⟨h2a, h2b, _⟩ := mem_orderedPairs_iff.1 hp₂
          rcases hlt with h1 | ⟨heq1, h2⟩
          · exact Or.inl (hfedge _ _ h1 h2a).1
          · exact Or.inr ⟨congrArg f heq1, (hfedge _ _ h2 h2b).1⟩
        have hsub_es : subPairs <+ es :=
          sublist_of_pairwise_subset (R := pairLexLt) (fun _ _ _ h1 h2 ↦ pairLexLt_trans h1 h2)
            pairLexLt_irrefl hsub_pw (pairLexLt_cliqueOrderedEdges x.graph) fun e he ↦ by
              obtain ⟨⟨i, j⟩, hp, rfl⟩ := List.mem_map.1 he
              obtain ⟨_, hj, hij⟩ := mem_orderedPairs_iff.1 hp
              exact (hfedge i j hij hj).2
        have hlift : ∀ {l₁ : List (ℕ × ℕ)} {l₂ : List ((ℕ × ℕ) × List ℕ)},
            l₁ <+ l₂.map Prod.fst →
              ∃ s : List ((ℕ × ℕ) × List ℕ), s <+ l₂ ∧ s.map Prod.fst = l₁ := by
          intro l₁ l₂ h
          induction l₂ generalizing l₁ with
          | nil =>
            simp only [List.map_nil, List.sublist_nil] at h
            exact ⟨[], List.nil_sublist _, h.symm⟩
          | cons q qs ih =>
            rw [List.map_cons] at h
            cases h with
            | cons _ h' =>
              obtain ⟨s, hs, hmap⟩ := ih h'
              exact ⟨s, List.Sublist.cons q hs, hmap⟩
            | cons_cons _ h' =>
              obtain ⟨s, hs, hmap⟩ := ih h'
              exact ⟨q :: s, List.Sublist.cons_cons q hs, by simp [hmap]⟩
        have hfull_fst' : full.map Prod.fst = es := hfull_fst
        obtain ⟨sub, hsub_full, hsub_map⟩ := hlift (hfull_fst'.symm ▸ hsub_es)
        obtain ⟨gaps, hgaps_len, hgaps_ne, hgaps_eq⟩ := exists_gaps_of_sublist
          (fun e : ℕ × ℕ ↦ [e.1, e.2]) [n] hsub_full (by simp) fun p hp ↦ by
            obtain ⟨⟨_, idx⟩, _, rfl⟩ := List.mem_map.1 hp; simp
        let σ : ℕ → List ℕ := fun b ↦
          if b < κ then [f b] else gaps.getD (b - κ) [n]
        refine ⟨?_, σ, ?_, ?_⟩
        · intro eq heq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at heq
          subst heq
          exact ⟨by simp [target, mkEdgeSec], by simp [blocks]⟩
        · intro b _
          dsimp only [σ]
          split_ifs with hlt
          · simp
          · by_cases hidx : b - κ < gaps.length
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
              exact hgaps_ne _ (List.getElem_mem hidx)
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
              simp
        · intro eq heq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at heq
          subst heq
          have hsub_len : sub.length = ps.length := by
            have := congrArg List.length hsub_map
            simpa [subPairs] using this
          have hsub_get : ∀ idx (h : idx < ps.length),
              (sub[idx]'(hsub_len ▸ h)).1 = (f ps[idx].1, f ps[idx].2) := by
            intro idx h
            have := congrArg (fun l ↦ l[idx]?) hsub_map
            simp only [List.getElem?_map, List.getElem?_eq_getElem (hsub_len ▸ h), Option.map_some,
              subPairs, List.getElem?_eq_getElem h, Option.some.injEq] at this
            exact this
          have hlhs : evalBlocks σ blocks =
              gaps.getD 0 [] ++
                (sub.zipIdx.flatMap fun (p, idx) ↦ [p.1.1, p.1.2] ++ gaps.getD (idx + 1) []) := by
            have hσ0 : σ κ = gaps.getD 0 [] := by
              have h0_lt : 0 < gaps.length := by omega
              simp [σ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0_lt]
            simp only [blocks, evalBlocks_append, evalBlocks_cons, evalBlocks_nil, List.append_nil,
              hσ0]
            congr 1
            simp only [evalBlocks_eq_flatMap]
            rw [List.flatMap_assoc]
            have hzip_eq : (ps.zipIdx.flatMap fun x ↦
                [x.1.1, x.1.2, κ + x.2 + 1].flatMap σ) =
                sub.zipIdx.flatMap fun (p, idx) ↦ [p.1.1, p.1.2] ++ gaps.getD (idx + 1) [] := by
              have hlen_z : ps.zipIdx.length = sub.zipIdx.length := by simp [hsub_len]
              have hmap_eq : (ps.zipIdx.map fun x ↦ [x.1.1, x.1.2, κ + x.2 + 1].flatMap σ) =
                  sub.zipIdx.map fun (p, idx) ↦ [p.1.1, p.1.2] ++ gaps.getD (idx + 1) [] := by
                refine List.ext_getElem (by simp [hsub_len]) fun idx h1 _ ↦ ?_
                simp only [List.length_map, List.length_zipIdx] at h1
                have hp_mem : ps[idx] ∈ ps := List.getElem_mem h1
                obtain ⟨h1a, h1b, _⟩ := mem_orderedPairs_iff.1 hp_mem
                have hgap_lt : idx + 1 < gaps.length := by omega
                have hσ1 : σ ps[idx].1 = [f ps[idx].1] := ite_eq_left h1a
                have hσ2 : σ ps[idx].2 = [f ps[idx].2] := ite_eq_left h1b
                have hσg : σ (κ + idx + 1) = gaps.getD (idx + 1) [] := by
                  have hnot : ¬(κ + idx + 1 < κ) := by omega
                  simp only [σ, hnot, ↓reduceIte, show κ + idx + 1 - κ = idx + 1 by omega,
                    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgap_lt, Option.getD_some]
                have hsg := hsub_get idx h1
                simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.flatMap_cons,
                  List.flatMap_nil, List.append_nil, hσ1, hσ2, hσg, hsg]
                rfl
              rw [List.flatMap_def, List.flatMap_def, hmap_eq]
            exact hzip_eq
          change evalBlocks σ blocks = target
          rw [hlhs, ← hgaps_eq]
          simp only [target, mkEdgeSec, full, List.flatMap_map]
          rfl
      · rintro ⟨_, σ, hne, hsat⟩
        have hsat_eq : evalBlocks σ blocks = target := hsat ⟨target, blocks⟩ List.mem_cons_self
        have hσ_ne : ∀ i < κ, σ i ≠ [] := by
          intro i hi
          have hmem_b : i ∈ blocks := by
            have hj_ex : ∃ j < κ, j ≠ i := by
              by_cases hi0 : i = 0
              · exact ⟨1, by omega, by omega⟩
              · exact ⟨0, by omega, by omega⟩
            obtain ⟨j, hj, hji⟩ := hj_ex
            rcases lt_trichotomy i j with hij | rfl | hlt
            · have hp : (i, j) ∈ ps := mem_orderedPairs_iff.2 ⟨hi, hj, hij⟩
              obtain ⟨idx, hidx, hpi⟩ := List.getElem_of_mem hp
              simp only [blocks, List.mem_append, List.mem_flatMap]
              exact Or.inr ⟨((i, j), idx), by
                have hmem_z : ps.zipIdx[idx]'(by simp [hidx]) ∈ ps.zipIdx := List.getElem_mem _
                simpa [hpi] using hmem_z, by simp⟩
            · exact absurd rfl hji
            · have hp : (j, i) ∈ ps := mem_orderedPairs_iff.2 ⟨hj, hi, hlt⟩
              obtain ⟨idx, hidx, hpi⟩ := List.getElem_of_mem hp
              simp only [blocks, List.mem_append, List.mem_flatMap]
              exact Or.inr ⟨((j, i), idx), by
                have hmem_z : ps.zipIdx[idx]'(by simp [hidx]) ∈ ps.zipIdx := List.getElem_mem _
                simpa [hpi] using hmem_z, by simp⟩
          exact hne i (StringEquationsSystem.mem_blockVars_iff.2
            ⟨⟨target, blocks⟩, List.mem_cons_self, hmem_b⟩)
        have hcount_ge2 : ∀ i < κ, 2 ≤ blocks.count i := by
          intro i hi
          have htwo : ∃ j₁ j₂, j₁ < κ ∧ j₂ < κ ∧ j₁ ≠ i ∧ j₂ ≠ i ∧ j₁ ≠ j₂ := by
            by_cases hi0 : i = 0
            · exact ⟨1, 2, by omega, by omega, by omega, by omega, by omega⟩
            · by_cases hi1 : i = 1
              · exact ⟨0, 2, by omega, by omega, by omega, by omega, by omega⟩
              · exact ⟨0, 1, by omega, by omega, by omega, by omega, by omega⟩
          obtain ⟨j₁, j₂, hj₁, hj₂, h1, h2, h12⟩ := htwo
          let p₁ : ℕ × ℕ := if i < j₁ then (i, j₁) else (j₁, i)
          let p₂ : ℕ × ℕ := if i < j₂ then (i, j₂) else (j₂, i)
          have hp₁_mem : p₁ ∈ ps := by
            dsimp only [p₁]; split_ifs <;> exact mem_orderedPairs_iff.2 (by omega)
          have hp₂_mem : p₂ ∈ ps := by
            dsimp only [p₂]; split_ifs <;> exact mem_orderedPairs_iff.2 (by omega)
          have hp₁_ne_p₂ : p₁ ≠ p₂ := by
            dsimp only [p₁, p₂]; split_ifs <;> intro heq <;>
              (simp only [Prod.mk.injEq] at heq; omega)
          obtain ⟨idx₁, hidx₁, hget₁⟩ := List.getElem_of_mem hp₁_mem
          obtain ⟨idx₂, hidx₂, hget₂⟩ := List.getElem_of_mem hp₂_mem
          have hidx_ne : idx₁ ≠ idx₂ := by
            intro h; subst h; exact hp₁_ne_p₂ (hget₁.symm.trans hget₂)
          have hsub_count : ∀ (l : List ((ℕ × ℕ) × ℕ)) (f : (ℕ × ℕ) × ℕ → List ℕ) (a : ℕ),
              (l.flatMap f).count a = (l.map fun x ↦ (f x).count a).sum := by
            intro l f a
            induction l with
            | nil => simp
            | cons x xs ih => simp [List.flatMap_cons, List.count_append, ih]
          rw [show blocks =
            [κ] ++ ps.zipIdx.flatMap (fun x ↦ [x.1.1, x.1.2, κ + x.2 + 1]) from rfl,
            List.count_append, hsub_count ps.zipIdx (fun x ↦ [x.1.1, x.1.2, κ + x.2 + 1]) i]
          set g : (ℕ × ℕ) × ℕ → ℕ := fun x ↦ ([x.1.1, x.1.2, κ + x.2 + 1]).count i
          have hg1 : 1 ≤ g (ps.zipIdx[idx₁]'(by simp [hidx₁])) := by
            simp only [g, List.getElem_zipIdx, Nat.zero_add, hget₁]
            have : p₁.1 = i ∨ p₁.2 = i := by dsimp only [p₁]; split_ifs <;> simp
            rcases this with h | h <;> simp [h]
          have hg2 : 1 ≤ g (ps.zipIdx[idx₂]'(by simp [hidx₂])) := by
            simp only [g, List.getElem_zipIdx, Nat.zero_add, hget₂]
            have : p₂.1 = i ∨ p₂.2 = i := by dsimp only [p₂]; split_ifs <;> simp
            rcases this with h | h <;> simp [h]
          have hsum_two : ∀ (ls : List ℕ) (u v : ℕ) (hu : u < ls.length) (hv : v < ls.length),
              u ≠ v → ls[u] + ls[v] ≤ ls.sum := by
            intro ls
            induction ls with
            | nil => intro u _ hu; simp at hu
            | cons a as ih =>
              intro u v hu hv huv
              cases u with
              | zero =>
                cases v with
                | zero => exact absurd rfl huv
                | succ v' =>
                  simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons]
                  have := List.le_sum_of_mem (List.getElem_mem (Nat.lt_of_succ_lt_succ hv))
                  omega
              | succ u' =>
                cases v with
                | zero =>
                  simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons]
                  have := List.le_sum_of_mem (List.getElem_mem (Nat.lt_of_succ_lt_succ hu))
                  omega
                | succ v' =>
                  simp only [List.getElem_cons_succ, List.sum_cons]
                  have := ih u' v' (Nat.lt_of_succ_lt_succ hu) (Nat.lt_of_succ_lt_succ hv)
                    (by omega)
                  omega
          have h2 := hsum_two (ps.zipIdx.map g) idx₁ idx₂ (by simp [hidx₁])
            (by simp [hidx₂]) hidx_ne
          simp only [List.getElem_map] at h2
          omega
        have hcount_eval : ∀ (bs : List ℕ) (b a : ℕ),
            bs.count b * (σ b).count a ≤ (evalBlocks σ bs).count a := by
          intro bs b a
          induction bs with
          | nil => simp [evalBlocks_eq_flatMap]
          | cons c cs ih =>
            rw [evalBlocks_cons, List.count_append, List.count_cons]
            by_cases hcb : c = b
            · subst hcb; simp only [beq_self_eq_true, ↓reduceIte, Nat.add_mul, Nat.one_mul]; omega
            · have hne_cb : (c == b) = false := beq_eq_false_iff_ne.2 hcb
              simp only [hne_cb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
        have hlt_n : ∀ i < κ, ∀ a ∈ σ i, a < n := by
          intro i hi a ha
          by_contra hge
          push Not at hge
          have hcnt_a : 1 ≤ (σ i).count a := List.count_pos_iff.2 ha
          have hcnt_T : 2 ≤ target.count a := by
            rw [← hsat_eq]
            have h1 := hcount_eval blocks i a
            have h2 := hcount_ge2 i hi
            nlinarith
          have hle1 : target.count a ≤ 1 := by
            have ha_eq : a = n + (a - n) := by omega
            rw [ha_eq]
            exact mkEdgeSec_count_sep
              (fun e he ↦ ⟨(mem_cliqueOrderedEdges_iff.1 he).1,
                (mem_cliqueOrderedEdges_iff.1 he).2.1⟩) (a - n)
          omega
        have hinfix_pair : ∀ i j, i < j → j < κ → σ i ++ σ j <:+: target := by
          intro i j hij hj
          have hp : (i, j) ∈ ps := mem_orderedPairs_iff.2 ⟨hij.trans hj, hj, hij⟩
          obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hp
          have hmem_z : ((i, j), idx) ∈ ps.zipIdx := by
            have hmem' : ps.zipIdx[idx]'(by simp [hidx]) ∈ ps.zipIdx := List.getElem_mem _
            simpa [hget] using hmem'
          obtain ⟨pre, suf, hsplit⟩ := List.append_of_mem hmem_z
          have hblk_inf : [i, j] <:+: blocks := by
            refine ⟨[κ] ++ pre.flatMap (fun x ↦ [x.1.1, x.1.2, κ + x.2 + 1]),
              [κ + idx + 1] ++ suf.flatMap (fun x ↦ [x.1.1, x.1.2, κ + x.2 + 1]), ?_⟩
            simp [blocks, hsplit, List.flatMap_append, List.flatMap_cons, List.append_assoc]
          obtain ⟨pb, sb, hbeq⟩ := hblk_inf
          refine ⟨evalBlocks σ pb, evalBlocks σ sb, ?_⟩
          rw [← hsat_eq, ← hbeq, evalBlocks_append, evalBlocks_append]
          simp [evalBlocks_eq_flatMap]
        have hlen1 : ∀ i < κ, (σ i).length = 1 := by
          intro i hi
          have hpos : 1 ≤ (σ i).length := List.length_pos_iff_ne_nil.2 (hσ_ne i hi)
          have hother : ∃ j < κ, j ≠ i := by
            by_cases hi0 : i = 0
            · exact ⟨1, by omega, by omega⟩
            · exact ⟨0, by omega, by omega⟩
          obtain ⟨j, hj, hji⟩ := hother
          have hposj : 1 ≤ (σ j).length := List.length_pos_iff_ne_nil.2 (hσ_ne j hj)
          have hinf : (if i < j then σ i ++ σ j else σ j ++ σ i) <:+: target := by
            split_ifs with hij
            · exact hinfix_pair i j hij hj
            · exact hinfix_pair j i (by omega) hi
          have hall_lt : ∀ a ∈ (if i < j then σ i ++ σ j else σ j ++ σ i), a < n := by
            intro a ha
            split_ifs at ha <;>
              (rcases List.mem_append.1 ha with h | h; exact hlt_n _ (by assumption) a h;
                exact hlt_n _ (by assumption) a h)
          by_contra hne1
          have hge3 : 3 ≤ (if i < j then σ i ++ σ j else σ j ++ σ i).length := by
            split_ifs <;> (simp only [List.length_append]; omega)
          obtain ⟨a, ha_mem, ha_ge⟩ := mkEdgeSec_infix_three_has_sep hinf hge3
          have := hall_lt a ha_mem
          omega
        let f : ℕ → ℕ := fun i ↦ (σ i).getD 0 0
        have hσ_eq : ∀ i < κ, σ i = [f i] := by
          intro i hi
          have hl := hlen1 i hi
          rcases h : σ i with _ | ⟨a, rest⟩
          · simp [h] at hl
          · cases rest with
            | nil => simp [f, h]
            | cons _ _ => simp [h] at hl
        refine ⟨f, fun i hi ↦ hlt_n i hi (f i) (by rw [hσ_eq i hi]; simp),
          fun i j hij hj ↦ ?_⟩
        have hinf := hinfix_pair i j hij hj
        rw [hσ_eq i (hij.trans hj), hσ_eq j hj] at hinf
        have hmem := mkEdgeSec_infix_two_mem hinf
          (hlt_n i (hij.trans hj) (f i) (by rw [hσ_eq i (hij.trans hj)]; simp))
          (hlt_n j hj (f j) (by rw [hσ_eq j hj]; simp))
        exact ⟨(mem_cliqueOrderedEdges_iff.1 hmem).2.2.1, hmem⟩

private theorem computableInPolyTime_cliqueTo1Eq :
    ComputableInPolyTime cliqueTo1Eq encCliqueInstance encStringEquations := by
  unfold cliqueTo1Eq
  have hm := computableInPolyTime_clique_m
  have hG := computableInPolyTime_clique_graph
  have hκ := computableInPolyTime_cliqueCappedM
  have hn := (ComputableInPolyTime.length_list encNat).comp
    (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hes := computableInPolyTime_cliqueOrderedEdges.comp hG
  have hsmall : ComputableInPolyTime (fun x : CliqueInstance ↦ decide (x.m ≤ 2))
      encCliqueInstance encBool :=
    (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 2) hm)).of_enc_eq fun x ↦ by
      congr 1; change decide (x.m ≤ 2) = !decide (2 < x.m)
      by_cases h : 2 < x.m
      · simp [h, show ¬x.m ≤ 2 by omega]
      · simp [h, show x.m ≤ 2 by omega]
  have hbad := ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.unary_to_binary.comp hn) hm)
    (ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.length_list _).comp hes) (ComputableInPolyTime.const 0))
  have hmain : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        let κ := cliqueCappedM x
        let n := x.graph.distinctVertices.length
        let es := cliqueOrderedEdges x.graph
        let ps := orderedPairs κ
        let target := mkEdgeSec n es
        let blocks := [κ] ++ ps.zipIdx.flatMap fun (p, idx) ↦ [p.1, p.2, κ + idx + 1]
        (⟨[⟨target, blocks⟩]⟩ : StringEquationsSystem))
      encCliqueInstance encStringEquations := by
    have htgt : ComputableInPolyTime
        (fun x : CliqueInstance ↦
          mkEdgeSec x.graph.distinctVertices.length (cliqueOrderedEdges x.graph))
        encCliqueInstance (encList encNat) := by
      unfold mkEdgeSec
      have hsep0 := ComputableInPolyTime.cons' (ComputableInPolyTime.unary_to_binary.comp hn)
        (ComputableInPolyTime.const [])
      have hzip := (ComputableInPolyTime.zipIdx (encPair encUnary encUnary)).comp hes
      have hflat : ComputableInPolyTime
          (fun x : CliqueInstance ↦
            (cliqueOrderedEdges x.graph).zipIdx.flatMap fun (e, idx) ↦
              [e.1, e.2, x.graph.distinctVertices.length + idx + 1])
          encCliqueInstance (encList encNat) := by
        refine ComputableInPolyTime.flatMapWithInput hzip ?_
        have he1 := ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.fst encUnary encUnary).comp
            ((ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).comp
              (.snd encCliqueInstance _)))
        have he2 := ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.snd encUnary encUnary).comp
            ((ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).comp
              (.snd encCliqueInstance _)))
        have hidx := (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary).comp
          (.snd encCliqueInstance _)
        have hsep := ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_add' (hn.comp (.fst encCliqueInstance _)) hidx)
            (ComputableInPolyTime.const 1))
        exact ComputableInPolyTime.cons' he1
          (ComputableInPolyTime.cons' he2
            (ComputableInPolyTime.cons' hsep (ComputableInPolyTime.const [])))
      exact ComputableInPolyTime.listAppend' hsep0 hflat
    have hblks : ComputableInPolyTime
        (fun x : CliqueInstance ↦
          [cliqueCappedM x] ++ (orderedPairs (cliqueCappedM x)).zipIdx.flatMap
            fun (p, idx) ↦ [p.1, p.2, cliqueCappedM x + idx + 1])
        encCliqueInstance (encList encNat) := by
      have h0 := ComputableInPolyTime.cons' (ComputableInPolyTime.unary_to_binary.comp hκ)
        (ComputableInPolyTime.const [])
      have hzip := (ComputableInPolyTime.zipIdx (encPair encUnary encUnary)).comp
        (computableInPolyTime_orderedPairs.comp hκ)
      have hflat : ComputableInPolyTime
          (fun x : CliqueInstance ↦
            (orderedPairs (cliqueCappedM x)).zipIdx.flatMap
              fun (p, idx) ↦ [p.1, p.2, cliqueCappedM x + idx + 1])
          encCliqueInstance (encList encNat) := by
        refine ComputableInPolyTime.flatMapWithInput hzip ?_
        have hp1 := ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.fst encUnary encUnary).comp
            ((ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).comp
              (.snd encCliqueInstance _)))
        have hp2 := ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.snd encUnary encUnary).comp
            ((ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).comp
              (.snd encCliqueInstance _)))
        have hidx := (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary).comp
          (.snd encCliqueInstance _)
        have hjk := ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_add' (hκ.comp (.fst encCliqueInstance _)) hidx)
            (ComputableInPolyTime.const 1))
        exact ComputableInPolyTime.cons' hp1
          (ComputableInPolyTime.cons' hp2
            (ComputableInPolyTime.cons' hjk (ComputableInPolyTime.const [])))
      exact ComputableInPolyTime.listAppend' h0 hflat
    exact computableInPolyTime_sys_mk
      (ComputableInPolyTime.cons' (computableInPolyTime_eq_mk htgt hblks)
        (ComputableInPolyTime.const []))
  exact ComputableInPolyTime.ite' hsmall
    (ComputableInPolyTime.ite' computableInPolyTime_cliqueSmallDecide
      (ComputableInPolyTime.const yes1Eq) (ComputableInPolyTime.const no1Eq))
    (ComputableInPolyTime.ite' hbad (ComputableInPolyTime.const no1Eq) hmain)

/-- **Theorem 5 (`prop:W-hard-1eq`, `arXiv:2104.14171`, §4)**:
`StringEquations` with `r = 1` equation is `W[1]`-hard for parameter `c` (`maxEqSize`), and hence
also for parameter `k` (`numBlocks`, since `k ≤ r * c = c`). -/
theorem thm_5_StringEquations_r1_wOneHard :
    WHard 1 (encRestricted encStringEquations fun sys ↦ sys.numEquations = 1)
      (fun sys ↦ sys.1.maxEqSize) {sys | sys.1 ∈ StringEquations} ∧
    WHard 1 encStringEquations StringEquationsSystem.maxEqSize
      {sys | sys.numEquations = 1 ∧ sys ∈ StringEquations} ∧
    WHard 1 encStringEquations StringEquationsSystem.maxEqSize StringEquations ∧
    WHard 1 (encRestricted encStringEquations fun sys ↦ sys.numEquations = 1)
      (fun sys ↦ sys.1.numBlocks) {sys | sys.1 ∈ StringEquations} := by
  have hred : FPTReducible encCliqueInstance
      (encRestricted encStringEquations fun sys ↦ sys.numEquations = 1)
      (·.m) (fun sys ↦ sys.1.maxEqSize) Clique {sys | sys.1 ∈ StringEquations} :=
    FPTReducible.of_computableInPolyTime
      (computableInPolyTime_restricted_mk (fun x ↦ (cliqueTo1Eq_props x).1)
        computableInPolyTime_cliqueTo1Eq)
      (h := fun κ ↦ 3 * κ * κ + 3)
      (fun x ↦ (cliqueTo1Eq_props x).2)
      cliqueTo1Eq_mem_iff
  have hres : WHard 1 (encRestricted encStringEquations fun sys ↦ sys.numEquations = 1)
      (fun sys ↦ sys.1.maxEqSize) {sys | sys.1 ∈ StringEquations} :=
    Clique_wHard.trans hred
  obtain ⟨hsub, hamb⟩ := wHard_ambient_of_restricted
    (κB := StringEquationsSystem.maxEqSize) hres
  have hk : WHard 1 (encRestricted encStringEquations fun sys ↦ sys.numEquations = 1)
      (fun sys ↦ sys.1.numBlocks) {sys | sys.1 ∈ StringEquations} :=
    hres.trans (FPTReducible.of_computableInPolyTime ComputableInPolyTime.id'
      (h := id) (fun sys ↦ by
        have hle := sys.1.numBlocks_le_mul
        rw [sys.2, one_mul] at hle
        exact hle) fun _ ↦ Iff.rfl)
  exact ⟨hres, hsub, hamb, hk⟩


end Papers.arxiv_2104_14171
