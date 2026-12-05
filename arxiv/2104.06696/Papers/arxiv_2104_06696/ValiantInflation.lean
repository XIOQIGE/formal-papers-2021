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

public import Papers.arxiv_2104_06696.SharpPHamPath
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Undirected
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.GetD
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Undirected Hamiltonian Path Counting and Valiant's Diamond-Chain Graph

This module implements the middle stages of Theorem 1 in Yuya Sasaki, *Cost-constrained Minimal
Steiner Tree Enumeration by Binary Decision Diagram* (`arXiv:2104.06696`, Section 2,
`main.tex:462-471`):

1. **Parsimonious reduction `#DirHamPath ≤_pars #UndirHamPath`**: reusing
   `Cslib.Complexity.DirHamPath.toHamPath` and proving an explicit bijection between directed and
   undirected Hamiltonian paths, yielding `sharpUndirHamPath_sharpPHard`.
2. **Valiant's diamond-chain graph (`inflateGraph`)**: replacing every undirected edge of an
   `n`-vertex graph by a chain of `r = n^2 + 2` parallel-branch diamonds (`K_{2,2}`), proving
   polynomial-time computability of the query (`inflatePathInstance`) and right-shift recovery
   (`recoverHamPathCount`), characterizing neighborhoods, and defining the path expansion map
   `expandIdxPath`.

Forward validity, injectivity, and surjectivity of `expandIdxPath`, Valiant's recovery identity,
and the parsimonious reductions to minimal and cost-constrained minimal Steiner tree counting are
completed in `SharpPHardness.lean`.

## Main definitions

* `Papers.arxiv_2104_06696.IsUndirHamPath`, `Papers.arxiv_2104_06696.SharpUndirHamPath`
* `Papers.arxiv_2104_06696.IsSimpleSTPath`, `Papers.arxiv_2104_06696.SharpSimpleSTPath`
* `Papers.arxiv_2104_06696.inflateGraph`, `Papers.arxiv_2104_06696.inflatePathInstance`,
  `Papers.arxiv_2104_06696.recoverHamPathCount`

## Main results

* `Papers.arxiv_2104_06696.sharpUndirHamPath_sharpPHard`
* `Papers.arxiv_2104_06696.computableInPolyTime_inflatePathInstance`,
  `Papers.arxiv_2104_06696.computableInPolyTime_recoverHamPathCount`
* `Papers.arxiv_2104_06696.isSimpleSTPath_expandIdxPath`
-/

public section

namespace Papers.arxiv_2104_06696

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Part A: Parsimonious reduction `#DirHamPath ≤_pars #UndirHamPath` -/

/-- `p` is an undirected Hamiltonian path of `G` from `s` to `t`: it lists every declared vertex
of `G` exactly once, starts at `s`, ends at `t`, and consecutive vertices are adjacent in
`G.toSimpleGraph`. -/
def IsUndirHamPath (G : Graph) (s t : ℕ) (p : List ℕ) : Prop :=
  p.Nodup ∧ (∀ v, v ∈ p ↔ v ∈ G.vertices) ∧ p.head? = some s ∧ p.getLast? = some t ∧
    p.IsChain G.toSimpleGraph.Adj

/-- Characterization of `IsUndirHamPath`. -/
theorem isUndirHamPath_iff {G : Graph} {s t : ℕ} {p : List ℕ} :
    IsUndirHamPath G s t p ↔
      p.Nodup ∧ (∀ v, v ∈ p ↔ v ∈ G.vertices) ∧ p.head? = some s ∧ p.getLast? = some t ∧
        p.IsChain G.toSimpleGraph.Adj := by
  rfl

/-- Number of undirected Hamiltonian paths from `x.source` to `x.target` in `x.graph`. -/
noncomputable def SharpUndirHamPath (x : PathInstance) : ℕ :=
  Nat.card {p : List ℕ // IsUndirHamPath x.graph x.source x.target p}

/-- Characterization of `SharpUndirHamPath`. -/
theorem sharpUndirHamPath_eq_natCard (x : PathInstance) :
    SharpUndirHamPath x = Nat.card {p : List ℕ // IsUndirHamPath x.graph x.source x.target p} := by
  rfl

/-- The set of undirected Hamiltonian paths of any `PathInstance` is finite. -/
theorem finite_isUndirHamPath (x : PathInstance) :
    Finite {p : List ℕ // IsUndirHamPath x.graph x.source x.target p} := by
  have _ := finite_list_of_nodup_mem (V := x.graph.vertices)
  refine Finite.of_injective
    (fun q : {p : List ℕ // IsUndirHamPath x.graph x.source x.target p} =>
      (⟨q.1, q.2.1, q.2.2.1⟩ : {p : List ℕ // p.Nodup ∧ ∀ v, v ∈ p ↔ v ∈ x.graph.vertices}))
    fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab)

/-- Bijection between undirected Hamiltonian vertex lists and Mathlib's
`SimpleGraph.Walk.IsHamiltonian` walks on `G.induced`. -/
noncomputable def undirHamPathEquivWalk {G : Graph} {s t : ℕ}
    (hs : s ∈ G.vertices) (ht : t ∈ G.vertices) :
    {p : List ℕ // IsUndirHamPath G s t p} ≃
      {w : G.induced.Walk ⟨s, hs⟩ ⟨t, ht⟩ // w.IsHamiltonian} where
  toFun := fun ⟨p, hnd, hcov, hhead, hlast, hch⟩ => by
    have hV : ∀ v ∈ p, v ∈ G.vertices := fun v hv => (hcov v).1 hv
    let L : List {v // v ∈ G.vertices} := p.pmap Subtype.mk hV
    have hmap : L.map Subtype.val = p := by simp [L, List.map_pmap]
    have hne : p ≠ [] := by rintro rfl; simp at hhead
    have hneL : L ≠ [] := by simpa [L] using hne
    have hchL : L.IsChain G.induced.Adj :=
      List.isChain_pmap_of_isChain (S := G.induced.Adj)
        (f := fun a ha => (⟨a, ha⟩ : {v // v ∈ G.vertices})) (fun _ _ _ _ hab => hab) hch hV
    have hndL : L.Nodup := hnd.pmap fun _ _ _ _ hab => congrArg Subtype.val hab
    have hheadL : L.head hneL = ⟨s, hs⟩ := by
      simpa only [List.head?_map, List.head?_eq_some_head hneL, Option.map_some, hhead,
        Option.some.injEq, Subtype.ext_iff] using congrArg List.head? hmap
    have hlastL : L.getLast hneL = ⟨t, ht⟩ := by
      simpa only [List.getLast?_map, List.getLast?_eq_some_getLast hneL, Option.map_some, hlast,
        Option.some.injEq, Subtype.ext_iff] using congrArg List.getLast? hmap
    refine ⟨(SimpleGraph.Walk.ofSupport L hneL hchL).copy hheadL hlastL, fun v => ?_⟩
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport]
    have hvL : v ∈ L := List.mem_pmap.2 ⟨v.1, (hcov v.1).2 v.2, rfl⟩
    exact @List.count_eq_one_of_mem _ instBEqOfDecidableEq _ _ _ hndL hvL
  invFun := fun ⟨w, hw⟩ =>
    ⟨w.support.map Subtype.val, hw.isPath.support_nodup.map Subtype.val_injective,
      fun v => ⟨fun hv => by obtain ⟨u, -, rfl⟩ := List.mem_map.1 hv; exact u.2,
        fun hv => List.mem_map.2 ⟨⟨v, hv⟩, hw.mem_support _, rfl⟩⟩,
      by rw [List.head?_map, w.support.head?_eq_some_head w.support_ne_nil, w.head_support]; rfl,
      by rw [List.getLast?_map, w.support.getLast?_eq_some_getLast w.support_ne_nil,
        w.getLast_support]; rfl,
      List.isChain_map_of_isChain (S := G.toSimpleGraph.Adj) Subtype.val
        (fun _ _ hab => hab) w.isChain_adj_support⟩
  left_inv := fun ⟨p, _⟩ => by
    apply Subtype.ext
    simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport, List.map_pmap]
    simp
  right_inv := fun ⟨w, _⟩ => by
    apply Subtype.ext
    apply SimpleGraph.Walk.ext_support
    simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport]
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => Subtype.ext ?_
    simp

/-- When both endpoints are declared vertices, `SharpUndirHamPath` equals the number of
Hamiltonian walks in `x.graph.induced`. -/
theorem sharpUndirHamPath_eq_natCard_walk {x : PathInstance}
    (hs : x.source ∈ x.graph.vertices) (ht : x.target ∈ x.graph.vertices) :
    SharpUndirHamPath x =
      Nat.card {w : x.graph.induced.Walk ⟨x.source, hs⟩ ⟨x.target, ht⟩ // w.IsHamiltonian} :=
  Nat.card_congr (undirHamPathEquivWalk hs ht)

private def splitGadgets (G : Graph) (p : List ℕ) : List ℕ :=
  p.flatMap fun v => [G.splitVertex v 0, G.splitVertex v 1, G.splitVertex v 2]

private theorem mem_split_edges_iff {G : Graph} {a b : ℕ} :
    (a, b) ∈ G.split.edges ↔
      (∃ v ∈ G.vertices, (a = G.splitVertex v 0 ∧ b = G.splitVertex v 1) ∨
        (a = G.splitVertex v 1 ∧ b = G.splitVertex v 2)) ∨
      ∃ e ∈ G.edges, a = G.splitVertex e.1 2 ∧ b = G.splitVertex e.2 0 := by
  simp only [Graph.split, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map, Prod.mk.injEq]
  refine or_congr Iff.rfl (exists_congr fun e => and_congr_right fun _ => ?_)
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩

private theorem adj_in_mid_split {G : Graph} {v : ℕ} (hv : v ∈ G.vertices) :
    G.split.toSimpleGraph.Adj (G.splitVertex v 0) (G.splitVertex v 1) :=
  Graph.toSimpleGraph_adj.2 ⟨by simp [Graph.splitVertex_eq_splitVertex_iff],
    Or.inl (mem_split_edges_iff.2 (Or.inl ⟨v, hv, Or.inl ⟨rfl, rfl⟩⟩))⟩

private theorem adj_mid_out_split {G : Graph} {v : ℕ} (hv : v ∈ G.vertices) :
    G.split.toSimpleGraph.Adj (G.splitVertex v 1) (G.splitVertex v 2) :=
  Graph.toSimpleGraph_adj.2 ⟨by simp [Graph.splitVertex_eq_splitVertex_iff],
    Or.inl (mem_split_edges_iff.2 (Or.inl ⟨v, hv, Or.inr ⟨rfl, rfl⟩⟩))⟩

private theorem adj_out_in_split_iff {G : Graph} {u v : ℕ}
    (hu : u ∈ G.vertices) (hv : v ∈ G.vertices) :
    G.split.toSimpleGraph.Adj (G.splitVertex u 2) (G.splitVertex v 0) ↔ (u, v) ∈ G.edges := by
  rw [Graph.toSimpleGraph_adj, mem_split_edges_iff, mem_split_edges_iff]
  simp only [Graph.splitVertex_eq_splitVertex_iff]
  constructor
  · rintro ⟨-, (⟨w, -, h | h⟩ | ⟨⟨a, b⟩, he, h1, h2⟩) | (⟨w, -, h | h⟩ | ⟨e, -, h1, h2⟩)⟩ <;>
      try omega
    have ha : a = u := ((List.idxOf_inj hu).1 h1.1).symm
    have hb : b = v := ((List.idxOf_inj hv).1 h2.1).symm
    exact ha ▸ hb ▸ he
  · intro h
    refine ⟨by simp [Graph.splitVertex_eq_splitVertex_iff],
      Or.inl (Or.inr ⟨(u, v), h, ⟨rfl, trivial⟩, ⟨rfl, trivial⟩⟩)⟩

private theorem eq_of_adj_mid_split {G : Graph} {v x : ℕ}
    (h : G.split.toSimpleGraph.Adj (G.splitVertex v 1) x) :
    x = G.splitVertex v 0 ∨ x = G.splitVertex v 2 := by
  rw [Graph.toSimpleGraph_adj, mem_split_edges_iff, mem_split_edges_iff] at h
  rcases h with ⟨-, (⟨w, -, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩ | ⟨e, -, h1, rfl⟩) |
    (⟨w, -, ⟨rfl, h1⟩ | ⟨rfl, h1⟩⟩ | ⟨e, -, rfl, h1⟩)⟩ <;>
    simp only [Graph.splitVertex_eq_splitVertex_iff] at h1 ⊢ <;> try omega
  · exact Or.inr ⟨h1.1.symm, trivial⟩
  · exact Or.inl ⟨h1.1.symm, trivial⟩

private theorem eq_of_adj_out_split {G : Graph} {v x : ℕ} (hv : v ∈ G.vertices)
    (h : G.split.toSimpleGraph.Adj (G.splitVertex v 2) x) :
    x = G.splitVertex v 1 ∨ ∃ w, (v, w) ∈ G.edges ∧ x = G.splitVertex w 0 := by
  rw [Graph.toSimpleGraph_adj, mem_split_edges_iff, mem_split_edges_iff] at h
  rcases h with ⟨-, (⟨w, -, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩ | ⟨⟨a, b⟩, he, h1, rfl⟩) |
    (⟨w, -, ⟨rfl, h1⟩ | ⟨rfl, h1⟩⟩ | ⟨e, -, rfl, h1⟩)⟩ <;>
    simp only [Graph.splitVertex_eq_splitVertex_iff] at h1 <;> try omega
  · have ha : a = v := ((List.idxOf_inj hv).1 h1.1).symm
    exact Or.inr ⟨b, ha ▸ he, rfl⟩
  · exact Or.inl (Graph.splitVertex_eq_splitVertex_iff.2 ⟨h1.1.symm, rfl⟩)

private theorem splitGadgets_cons (G : Graph) (v : ℕ) (p : List ℕ) :
    splitGadgets G (v :: p) =
      G.splitVertex v 0 :: G.splitVertex v 1 :: G.splitVertex v 2 :: splitGadgets G p := rfl

private theorem head?_splitGadgets (G : Graph) (p : List ℕ) :
    (splitGadgets G p).head? = p.head?.map (G.splitVertex · 0) := by
  cases p <;> rfl

private theorem getLast?_splitGadgets (G : Graph) (p : List ℕ) :
    (splitGadgets G p).getLast? = p.getLast?.map (G.splitVertex · 2) := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p v _ => simp [splitGadgets, List.flatMap_append]

private theorem mem_splitGadgets {G : Graph} {p : List ℕ} {x : ℕ} :
    x ∈ splitGadgets G p ↔ ∃ v ∈ p, ∃ r < 3, x = G.splitVertex v r := by
  simp only [splitGadgets, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  constructor
  · rintro (rfl | rfl | rfl)
    exacts [⟨0, by omega, rfl⟩, ⟨1, by omega, rfl⟩, ⟨2, by omega, rfl⟩]
  · rintro ⟨r, hr, rfl⟩
    obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]

private theorem nodup_splitGadgets_iff {G : Graph} {p : List ℕ}
    (hp : ∀ v ∈ p, v ∈ G.vertices) :
    (splitGadgets G p).Nodup ↔ p.Nodup := by
  rw [splitGadgets, List.nodup_flatMap]
  constructor
  · rintro ⟨-, h⟩
    exact h.imp fun {a b} hab (h : a = b) =>
      hab (List.mem_cons_self ..) (h ▸ List.mem_cons_self ..)
  · intro h
    refine ⟨fun v _ => by simp [Graph.splitVertex_eq_splitVertex_iff],
      h.imp_of_mem fun {a b} _ hb hab x hxa hxb => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxa hxb
    apply hab
    rcases hxa with rfl | rfl | rfl <;> rcases hxb with h | h | h <;>
      exact ((Graph.splitVertex_eq_splitVertex_iff_of_mem (hp b hb)).1 h).1

private theorem isChain_splitGadgets_iff {G : Graph} {p : List ℕ}
    (hp : ∀ v ∈ p, v ∈ G.vertices) :
    (splitGadgets G p).IsChain G.split.toSimpleGraph.Adj ↔
      p.IsChain fun u v => (u, v) ∈ G.edges := by
  induction p with
  | nil => simp [splitGadgets]
  | cons a p ih =>
    have ha := hp a (List.mem_cons_self ..)
    have hp' : ∀ v ∈ p, v ∈ G.vertices := fun v hv => hp v (List.mem_cons_of_mem _ hv)
    have h3 : [G.splitVertex a 0, G.splitVertex a 1, G.splitVertex a 2].IsChain
        G.split.toSimpleGraph.Adj :=
      List.isChain_cons_cons.2 ⟨adj_in_mid_split ha, List.isChain_pair.2 (adj_mid_out_split ha)⟩
    have hhead : (∀ x ∈ [G.splitVertex a 0, G.splitVertex a 1, G.splitVertex a 2].getLast?,
        ∀ y ∈ p.head?.map (G.splitVertex · 0), G.split.toSimpleGraph.Adj x y) ↔
          ∀ y ∈ p.head?, (a, y) ∈ G.edges := by
      cases p with
      | nil => simp
      | cons b p => simp [adj_out_in_split_iff ha (hp' b (List.mem_cons_self ..))]
    rw [splitGadgets_cons, show ∀ l : List ℕ, G.splitVertex a 0 :: G.splitVertex a 1 ::
      G.splitVertex a 2 :: l = [G.splitVertex a 0, G.splitVertex a 1, G.splitVertex a 2] ++ l
      from fun _ => rfl, List.isChain_append, ih hp', head?_splitGadgets, hhead,
      List.isChain_cons (x := a)]
    exact ⟨fun ⟨_, h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h3, h2, h1⟩⟩

private theorem splitGadgets_injective {G : Graph} {p₁ p₂ : List ℕ}
    (hp₁ : ∀ v ∈ p₁, v ∈ G.vertices) (hp₂ : ∀ v ∈ p₂, v ∈ G.vertices)
    (heq : splitGadgets G p₁ = splitGadgets G p₂) : p₁ = p₂ := by
  induction p₁ generalizing p₂ with
  | nil =>
    cases p₂ with
    | nil => rfl
    | cons _ _ => simp [splitGadgets] at heq
  | cons a p₁ ih =>
    cases p₂ with
    | nil => simp [splitGadgets] at heq
    | cons b p₂ =>
      simp only [splitGadgets_cons, List.cons.injEq] at heq
      have hab : a = b :=
        ((Graph.splitVertex_eq_splitVertex_iff_of_mem (hp₂ b (List.mem_cons_self ..))).1 heq.1).1
      subst hab
      congr 1
      exact ih (fun v hv => hp₁ v (List.mem_cons_of_mem _ hv))
        (fun v hv => hp₂ v (List.mem_cons_of_mem _ hv)) heq.2.2.2

private theorem exists_eq_splitGadgets {G : Graph} (n : ℕ) :
    ∀ (l : List ℕ) (v : ℕ), l.length ≤ n →
      l.IsChain G.split.toSimpleGraph.Adj → l.Nodup → (∀ x ∈ l, x ∈ G.split.vertices) →
      l.head? = some (G.splitVertex v 0) → (∀ u, l.getLast? ≠ some (G.splitVertex u 1)) →
      (∀ u ∈ G.vertices, G.splitVertex u 0 ∈ l → G.splitVertex u 1 ∈ l) →
      ∃ p, (∀ u ∈ p, u ∈ G.vertices) ∧ l = splitGadgets G p := by
  induction n with
  | zero =>
    rintro (_ | _) _ hlen _ _ _ ⟨⟩
    cases hlen
  | succ n ih =>
    intro l v hlen hch hnd hdecl hhead hlast hmid
    obtain ⟨l₁, rfl⟩ := List.head?_eq_some_iff.1 hhead
    have hv : v ∈ G.vertices :=
      (Graph.splitVertex_mem_split_fst_iff.1 (hdecl _ (List.mem_cons_self ..))).1
    have hnd₀ : G.splitVertex v 0 ∉ l₁ := (List.nodup_cons.1 hnd).1
    have hnd₁ : l₁.Nodup := (List.nodup_cons.1 hnd).2
    have hch₁ : l₁.IsChain G.split.toSimpleGraph.Adj := hch.tail
    have hm : G.splitVertex v 1 ∈ l₁ := by
      have hm' := hmid v hv (List.mem_cons_self ..)
      rcases List.mem_cons.1 hm' with h | h
      · simp [Graph.splitVertex_eq_splitVertex_iff] at h
      · exact h
    obtain ⟨j, hj, hjm⟩ := List.getElem_of_mem hm
    have hj₁ : j + 1 < l₁.length := by
      by_contra h
      apply hlast v
      rw [List.getLast?_eq_getElem?, List.length_cons, Nat.add_sub_cancel,
        (by omega : l₁.length = j + 1), List.getElem?_cons_succ, List.getElem?_eq_getElem hj, hjm]
    have hsucc : l₁[j + 1] = G.splitVertex v 2 :=
      (eq_of_adj_mid_split (hjm ▸ hch₁.getElem j hj₁)).resolve_left fun h =>
        hnd₀ (h ▸ List.getElem_mem hj₁)
    have hj₀ : j = 0 := by
      rcases j with _ | i
      · rfl
      · rcases eq_of_adj_mid_split (hjm ▸ (hch₁.getElem i hj).symm) with h | h
        · exact absurd (h ▸ List.getElem_mem _) hnd₀
        · have := hnd₁.getElem_inj_iff.1 (h.trans hsucc.symm)
          omega
    subst hj₀
    obtain ⟨l₂, rfl⟩ : ∃ l₂, l₁ = G.splitVertex v 1 :: G.splitVertex v 2 :: l₂ := by
      rcases l₁ with _ | ⟨b, _ | ⟨c, l₂⟩⟩
      · simp at hj
      · simp at hj₁
      · exact ⟨l₂, by rw [← hjm, ← hsucc]; rfl⟩
    rcases l₂ with _ | ⟨x, l₃⟩
    · exact ⟨[v], by simpa using hv, rfl⟩
    rcases eq_of_adj_out_split hv (List.isChain_cons_cons.1 hch₁.tail).1 with rfl | ⟨w, -, rfl⟩
    · simp at hnd₁
    have hmid' : ∀ u ∈ G.vertices, G.splitVertex u 0 ∈ G.splitVertex w 0 :: l₃ →
        G.splitVertex u 1 ∈ G.splitVertex w 0 :: l₃ := by
      intro u hu hu0
      have hu1 := hmid u hu (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ hu0)))
      rcases List.mem_cons.1 hu1 with h | hu1
      · simp [Graph.splitVertex_eq_splitVertex_iff] at h
      rcases List.mem_cons.1 hu1 with h | hu1
      · have heq := (Graph.splitVertex_eq_splitVertex_iff.1 h).1
        have hu0' : G.splitVertex v 0 ∈ G.splitVertex w 0 :: l₃ := by
          rwa [Graph.splitVertex_eq_splitVertex_iff.2 ⟨heq, rfl⟩] at hu0
        exact absurd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu0')) hnd₀
      rcases List.mem_cons.1 hu1 with h | hu1
      · simp [Graph.splitVertex_eq_splitVertex_iff] at h
      · exact hu1
    obtain ⟨p, hp, hl⟩ := ih (G.splitVertex w 0 :: l₃) w
      (by simp only [List.length_cons] at hlen ⊢; omega) hch₁.tail.tail hnd₁.of_cons.of_cons
      (fun y hy => hdecl y (by simp [hy])) rfl
      (fun u => by simpa only [List.getLast?_cons_cons] using hlast u) hmid'
    exact ⟨v :: p, List.forall_mem_cons.2 ⟨hv, hp⟩, by rw [splitGadgets_cons, ← hl]⟩

/-- Bijection between directed Hamiltonian paths of `x` and undirected Hamiltonian paths of
`DirHamPath.toHamPath x`. -/
noncomputable def dirHamPathEquivUndirHamPath (x : PathInstance) :
    {p : List ℕ // x.graph.IsDirHamPath x.source x.target p} ≃
      {q : List ℕ // IsUndirHamPath (DirHamPath.toHamPath x).graph
        (DirHamPath.toHamPath x).source (DirHamPath.toHamPath x).target q} := by
  refine Equiv.ofBijective (fun ⟨p, hnd, hcov, hs, ht, hch⟩ => ?_) ⟨?_, ?_⟩
  · have hp : ∀ v ∈ p, v ∈ x.graph.vertices := fun v hv => (hcov v).1 hv
    refine ⟨splitGadgets x.graph p, (nodup_splitGadgets_iff hp).2 hnd,
      fun y => ?_, by rw [head?_splitGadgets, hs]; rfl,
      by rw [getLast?_splitGadgets, ht]; rfl, (isChain_splitGadgets_iff hp).2 hch⟩
    simp only [DirHamPath.toHamPath, Graph.mem_split_fst_iff, mem_splitGadgets, hcov]
  · rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ h
    apply Subtype.ext
    exact splitGadgets_injective (fun v hv => (hp₁.2.1 v).1 hv)
      (fun v hv => (hp₂.2.1 v).1 hv) (congrArg Subtype.val h)
  · rintro ⟨q, hnd, hcov, hs, ht, hch⟩
    simp only [DirHamPath.toHamPath] at hcov hs ht hch
    obtain ⟨p, hp, rfl⟩ := exists_eq_splitGadgets q.length q x.source le_rfl hch hnd
      (fun y hy => (hcov y).1 hy) hs
      (fun u h => by
        rw [ht, Option.some.injEq, Graph.splitVertex_eq_splitVertex_iff] at h
        omega)
      (fun u hu _ => (hcov _).2 (Graph.splitVertex_mem_split_fst_iff.2 ⟨hu, by omega⟩))
    have hcov' : ∀ v, v ∈ p ↔ v ∈ x.graph.vertices := fun v => by
      refine ⟨hp v, fun hv => ?_⟩
      obtain ⟨w, hw, _, -, h⟩ := mem_splitGadgets.1 ((hcov _).2
        (Graph.splitVertex_mem_split_fst_iff.2 ⟨hv, (by decide : 1 < 3)⟩))
      exact ((Graph.splitVertex_eq_splitVertex_iff_of_mem (hp w hw)).1 h).1 ▸ hw
    have hs' : p.head? = some x.source := by
      obtain ⟨a, ha, h⟩ := Option.map_eq_some_iff.1 (head?_splitGadgets x.graph p ▸ hs)
      rwa [← ((Graph.splitVertex_eq_splitVertex_iff_of_mem
        (hp a (List.mem_of_head? ha))).1 h.symm).1] at ha
    have ht' : p.getLast? = some x.target := by
      obtain ⟨b, hb, h⟩ := Option.map_eq_some_iff.1 (getLast?_splitGadgets x.graph p ▸ ht)
      rwa [← ((Graph.splitVertex_eq_splitVertex_iff_of_mem
        (hp b (List.mem_of_getLast? hb))).1 h.symm).1] at hb
    exact ⟨⟨p, (nodup_splitGadgets_iff hp).1 hnd, hcov', hs', ht',
      (isChain_splitGadgets_iff hp).1 hch⟩, rfl⟩

/-- Exact count preservation of `DirHamPath.toHamPath`. -/
theorem sharpUndirHamPath_toHamPath (x : PathInstance) :
    SharpUndirHamPath (DirHamPath.toHamPath x) = SharpDirHamPath x := by
  rw [sharpUndirHamPath_eq_natCard, sharpDirHamPath_eq_natCard]
  exact (Nat.card_congr (dirHamPathEquivUndirHamPath x)).symm

/-- `#DirHamPath` reduces parsimoniously to `#UndirHamPath`. -/
theorem parsimoniousReducible_DirHamPath_UndirHamPath :
    ParsimoniousReducible encPathInstance encPathInstance SharpDirHamPath SharpUndirHamPath :=
  ⟨DirHamPath.toHamPath, DirHamPath.computableInPolyTime_toHamPath,
    fun x => (sharpUndirHamPath_toHamPath x).symm⟩

/-- `#UndirHamPath` is parsimoniously `#P`-hard. -/
theorem sharpUndirHamPath_sharpPHard : SharpPHard encPathInstance SharpUndirHamPath :=
  sharpDirHamPath_sharpPHard.trans parsimoniousReducible_DirHamPath_UndirHamPath

/-! ### Part B: Simple `s`-`t` path counting & Valiant's diamond-chain graph -/

/-- `p` is a simple path in `G` from `s` to `t` through declared vertices of `G`. -/
def IsSimpleSTPath (G : Graph) (s t : ℕ) (p : List ℕ) : Prop :=
  p.Nodup ∧ (∀ v ∈ p, v ∈ G.vertices) ∧ p.head? = some s ∧ p.getLast? = some t ∧
    p.IsChain G.toSimpleGraph.Adj

/-- Characterization of `IsSimpleSTPath`. -/
theorem isSimpleSTPath_iff {G : Graph} {s t : ℕ} {p : List ℕ} :
    IsSimpleSTPath G s t p ↔
      p.Nodup ∧ (∀ v ∈ p, v ∈ G.vertices) ∧ p.head? = some s ∧ p.getLast? = some t ∧
        p.IsChain G.toSimpleGraph.Adj := by
  rfl

/-- Number of simple `s`-`t` paths in `x.graph` (`#SimpleSTPath`). -/
noncomputable def SharpSimpleSTPath (x : PathInstance) : ℕ :=
  Nat.card {p : List ℕ // IsSimpleSTPath x.graph x.source x.target p}

/-- Characterization of `SharpSimpleSTPath`. -/
theorem sharpSimpleSTPath_eq_natCard (x : PathInstance) :
    SharpSimpleSTPath x = Nat.card {p : List ℕ // IsSimpleSTPath x.graph x.source x.target p} := by
  rfl

/-- Bijection between simple `s`-`t` vertex lists and Mathlib's `SimpleGraph.Walk.IsPath` walks on
`G.induced`. -/
noncomputable def simpleSTPathEquivIsPath {G : Graph} {s t : ℕ}
    (hs : s ∈ G.vertices) (ht : t ∈ G.vertices) :
    {p : List ℕ // IsSimpleSTPath G s t p} ≃
      {w : G.induced.Walk ⟨s, hs⟩ ⟨t, ht⟩ // w.IsPath} where
  toFun := fun ⟨p, hnd, hV, hhead, hlast, hch⟩ => by
    let L : List {v // v ∈ G.vertices} := p.pmap Subtype.mk hV
    have hmap : L.map Subtype.val = p := by simp [L, List.map_pmap]
    have hne : p ≠ [] := by rintro rfl; simp at hhead
    have hneL : L ≠ [] := by simpa [L] using hne
    have hchL : L.IsChain G.induced.Adj :=
      List.isChain_pmap_of_isChain (S := G.induced.Adj)
        (f := fun a ha => (⟨a, ha⟩ : {v // v ∈ G.vertices})) (fun _ _ _ _ hab => hab) hch hV
    have hndL : L.Nodup := hnd.pmap fun _ _ _ _ hab => congrArg Subtype.val hab
    have hheadL : L.head hneL = ⟨s, hs⟩ := by
      simpa only [List.head?_map, List.head?_eq_some_head hneL, Option.map_some, hhead,
        Option.some.injEq, Subtype.ext_iff] using congrArg List.head? hmap
    have hlastL : L.getLast hneL = ⟨t, ht⟩ := by
      simpa only [List.getLast?_map, List.getLast?_eq_some_getLast hneL, Option.map_some, hlast,
        Option.some.injEq, Subtype.ext_iff] using congrArg List.getLast? hmap
    refine ⟨(SimpleGraph.Walk.ofSupport L hneL hchL).copy hheadL hlastL, ?_⟩
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy,
      SimpleGraph.Walk.support_ofSupport]
    exact hndL
  invFun := fun ⟨w, hw⟩ =>
    ⟨w.support.map Subtype.val, hw.support_nodup.map Subtype.val_injective,
      fun v hv => by obtain ⟨u, -, rfl⟩ := List.mem_map.1 hv; exact u.2,
      by rw [List.head?_map, w.support.head?_eq_some_head w.support_ne_nil, w.head_support]; rfl,
      by rw [List.getLast?_map, w.support.getLast?_eq_some_getLast w.support_ne_nil,
        w.getLast_support]; rfl,
      List.isChain_map_of_isChain (S := G.toSimpleGraph.Adj) Subtype.val
        (fun _ _ hab => hab) w.isChain_adj_support⟩
  left_inv := fun ⟨p, _⟩ => by
    apply Subtype.ext
    simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport, List.map_pmap]
    simp
  right_inv := fun ⟨w, _⟩ => by
    apply Subtype.ext
    apply SimpleGraph.Walk.ext_support
    simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport]
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => Subtype.ext ?_
    simp

/-- A duplicate-free list of declared vertices has length at most `G.distinctVertices.length`. -/
theorem length_le_distinctVertices_of_nodup {G : Graph} {p : List ℕ}
    (hnd : p.Nodup) (hV : ∀ v ∈ p, v ∈ G.vertices) :
    p.length ≤ G.distinctVertices.length := by
  rw [Graph.length_distinctVertices, ← List.toFinset_card_of_nodup hnd]
  refine Finset.card_le_card fun v hv => ?_
  rw [List.mem_toFinset] at hv ⊢
  exact hV v hv

private def encodeSimpleSTPath (G : Graph) (s t : ℕ) :
    {p : List ℕ // IsSimpleSTPath G s t p} →
      (Fin G.distinctVertices.length → Option (Fin G.distinctVertices.length)) :=
  fun ⟨p, _, hV, _, _, _⟩ i =>
    if h : i.1 < p.length then
      some ⟨G.distinctVertices.idxOf p[i.1],
        List.idxOf_lt_length_iff.2 (Graph.mem_distinctVertices.2 (hV _ (List.getElem_mem h)))⟩
    else none

private theorem injective_encodeSimpleSTPath (G : Graph) (s t : ℕ) :
    Function.Injective (encodeSimpleSTPath G s t) := by
  rintro ⟨p₁, hnd₁, hV₁, _, _, _⟩ ⟨p₂, hnd₂, hV₂, _, _, _⟩ h
  have hl₁ := length_le_distinctVertices_of_nodup hnd₁ hV₁
  have hl₂ := length_le_distinctVertices_of_nodup hnd₂ hV₂
  have hlen : p₁.length = p₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hi : p₁.length < G.distinctVertices.length := lt_of_lt_of_le hlt hl₂
      have := congrFun h ⟨p₁.length, hi⟩
      simp [encodeSimpleSTPath, hlt] at this
    · have hi : p₂.length < G.distinctVertices.length := lt_of_lt_of_le hgt hl₁
      have := congrFun h ⟨p₂.length, hi⟩
      simp [encodeSimpleSTPath, hgt] at this
  apply Subtype.ext
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have hiV : i < G.distinctVertices.length := lt_of_lt_of_le hi₁ hl₁
  have hval := congrFun h ⟨i, hiV⟩
  simp only [encodeSimpleSTPath, hi₁, hi₂, ↓reduceDIte, Option.some.injEq, Fin.mk.injEq] at hval
  have hm₁ : p₁[i] ∈ G.distinctVertices :=
    Graph.mem_distinctVertices.2 (hV₁ _ (List.getElem_mem hi₁))
  exact (List.idxOf_inj hm₁).1 hval

/-- The set of simple `s`-`t` paths in `G` is finite. -/
theorem finite_isSimpleSTPath (G : Graph) (s t : ℕ) :
    Finite {p : List ℕ // IsSimpleSTPath G s t p} :=
  Finite.of_injective (encodeSimpleSTPath G s t) (injective_encodeSimpleSTPath G s t)

/-- The number of simple `s`-`t` paths in an `n`-vertex graph is strictly less than
`2 ^ (n * n + 2)`. -/
theorem card_isSimpleSTPath_lt_two_pow (G : Graph) (s t : ℕ) :
    Nat.card {p : List ℕ // IsSimpleSTPath G s t p} <
      2 ^ (G.distinctVertices.length * G.distinctVertices.length + 2) := by
  let n := G.distinctVertices.length
  have hle : Nat.card {p : List ℕ // IsSimpleSTPath G s t p} ≤
      Nat.card (Fin n → Option (Fin n)) :=
    Nat.card_le_card_of_injective (encodeSimpleSTPath G s t)
      (injective_encodeSimpleSTPath G s t)
  have hcard : Nat.card (Fin n → Option (Fin n)) = (n + 1) ^ n := by
    simp [Nat.card_eq_fintype_card]
  have hn_pow : n + 1 ≤ 2 ^ n := by
    induction n with
    | zero => decide
    | succ k ih =>
      rw [Nat.pow_succ]
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
  have hpow_le : (n + 1) ^ n ≤ 2 ^ (n * n) := by
    calc (n + 1) ^ n ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left hn_pow n
      _ = 2 ^ (n * n) := (Nat.pow_mul 2 n n).symm
  have hlt : 2 ^ (n * n) < 2 ^ (n * n + 2) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  change Nat.card {p : List ℕ // IsSimpleSTPath G s t p} < 2 ^ (n * n + 2)
  omega

/-! #### Valiant diamond-chain graph construction -/

/-- Original vertex `i` in the Valiant diamond-chain graph. -/
@[expose] def origNode (i : ℕ) : ℕ := Nat.pair 0 i

theorem origNode_unpair_fst (i : ℕ) : (Nat.unpair (origNode i)).1 = 0 := by
  simp [origNode, Nat.unpair_pair]

/-- Joint node `k` (`0 ≤ k ≤ r`) along the `r`-diamond chain replacing edge `(i, j)`. -/
@[expose] def jointNode (i j k r : ℕ) : ℕ :=
  if k = 0 then origNode i
  else if k = r then origNode j
  else Nat.pair 1 (Nat.pair (Nat.pair i j) k)

theorem jointNode_zero (i j r : ℕ) : jointNode i j 0 r = origNode i := by
  simp [jointNode]

theorem jointNode_self (i j r : ℕ) (hr : 0 < r) : jointNode i j r r = origNode j := by
  simp [jointNode, hr.ne']

theorem jointNode_unpair_fst (i j k r : ℕ) (hk0 : 0 < k) (hkr : k < r) :
    (Nat.unpair (jointNode i j k r)).1 = 1 := by
  simp [jointNode, hk0.ne', hkr.ne, Nat.unpair_pair]

/-- Parallel branch node `(k, b)` inside diamond `k < r` of edge `(i, j)`. -/
@[expose] def branchNode (i j k : ℕ) (b : Bool) : ℕ :=
  Nat.pair 2 (Nat.pair (Nat.pair i j) (Nat.pair k b.toNat))

theorem branchNode_unpair_fst (i j k : ℕ) (b : Bool) :
    (Nat.unpair (branchNode i j k b)).1 = 2 := by
  simp [branchNode, Nat.unpair_pair]

/-- Ordered index pairs `(i, j)` with `i < j < G.distinctVertices.length` joined by an edge. -/
def adjIndexPairs (G : Graph) : List (ℕ × ℕ) :=
  let V := G.distinctVertices
  (List.range V.length).flatMap fun i =>
    ((List.range V.length).filter fun j =>
      decide (i < j) && G.adjBool (V.getD i 0) (V.getD j 0)).map fun j => (i, j)

/-- Internal vertices of the `r`-diamond chain replacing edge `e = (i, j)`. -/
def chainVerts (r : ℕ) (e : ℕ × ℕ) : List ℕ :=
  ((List.range (r - 1)).map fun k => jointNode e.1 e.2 (k + 1) r) ++
  ((List.range r).flatMap fun k =>
    [branchNode e.1 e.2 k false, branchNode e.1 e.2 k true])

/-- Four undirected edges of diamond `k` in the `r`-diamond chain of edge `e = (i, j)`. -/
def diamondUnitEdges (r : ℕ) (e : ℕ × ℕ) (k : ℕ) : List (ℕ × ℕ) :=
  [(jointNode e.1 e.2 k r, branchNode e.1 e.2 k false),
   (branchNode e.1 e.2 k false, jointNode e.1 e.2 (k + 1) r),
   (jointNode e.1 e.2 k r, branchNode e.1 e.2 k true),
   (branchNode e.1 e.2 k true, jointNode e.1 e.2 (k + 1) r)]

/-- All edges of the `r`-diamond chain replacing edge `e = (i, j)`. -/
def chainEdges (r : ℕ) (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  (List.range r).flatMap (diamondUnitEdges r e)

/-- The Valiant `r`-diamond-chain inflation of `G`. -/
def inflateGraph (G : Graph) (r : ℕ) : Graph :=
  let pairs := adjIndexPairs G
  ⟨(List.range G.distinctVertices.length).map origNode ++ pairs.flatMap (chainVerts r),
    pairs.flatMap (chainEdges r)⟩

/-- Fixed instance with zero simple `s`-`t` paths. -/
@[expose] def noSimplePathInstance : PathInstance := ⟨⟨[0, 1], []⟩, 0, 1⟩

theorem noSimplePathInstance_eq : noSimplePathInstance = ⟨⟨[0, 1], []⟩, 0, 1⟩ := rfl

/-- Fixed instance with exactly one simple `s`-`t` path (`[0]`). -/
@[expose] def singleVertexPathInstance : PathInstance := ⟨⟨[0], []⟩, 0, 0⟩

theorem singleVertexPathInstance_eq : singleVertexPathInstance = ⟨⟨[0], []⟩, 0, 0⟩ := rfl

/-- Query map of Valiant's metric reduction from `#UndirHamPath` to `#SimpleSTPath`. -/
@[expose] def inflatePathInstance (x : PathInstance) : PathInstance :=
  let V := x.graph.distinctVertices
  let n := V.length
  if !(V.any fun v => decide (v = x.source)) || !(V.any fun v => decide (v = x.target)) then
    noSimplePathInstance
  else if decide (n = 1) then
    singleVertexPathInstance
  else if decide (x.source = x.target) then
    noSimplePathInstance
  else
    let r := n * n + 2
    ⟨inflateGraph x.graph r, origNode (V.idxOf x.source), origNode (V.idxOf x.target)⟩

theorem inflatePathInstance_eq (x : PathInstance) :
    inflatePathInstance x =
      let V := x.graph.distinctVertices
      let n := V.length
      if !(V.any fun v => decide (v = x.source)) || !(V.any fun v => decide (v = x.target)) then
        noSimplePathInstance
      else if decide (n = 1) then
        singleVertexPathInstance
      else if decide (x.source = x.target) then
        noSimplePathInstance
      else
        let r := n * n + 2
        ⟨inflateGraph x.graph r, origNode (V.idxOf x.source), origNode (V.idxOf x.target)⟩ :=
  rfl

/-- Recovery map of Valiant's metric reduction: shift right by `(n^2 + 2) * (n - 1)` bits. -/
@[expose] def recoverHamPathCount (p : PathInstance × ℕ) : ℕ :=
  let n := p.1.graph.distinctVertices.length
  let r := n * n + 2
  p.2 >>> (r * (n - 1))

theorem recoverHamPathCount_eq_shiftRight (p : PathInstance × ℕ) :
    recoverHamPathCount p =
      let n := p.1.graph.distinctVertices.length
      p.2 >>> ((n * n + 2) * (n - 1)) :=
  rfl

/-! #### Polynomial-time computability of `inflatePathInstance` and `recoverHamPathCount` -/

private theorem computableInPolyTime_origNode :
    ComputableInPolyTime origNode encUnary encNat :=
  unary_to_binary.comp (show ComputableInPolyTime (fun i => Nat.pair 0 i) encUnary encUnary by
    fun_prop)

private theorem computableInPolyTime_jointNode :
    ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => jointNode q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encNat := by
  have horig := computableInPolyTime_origNode
  have hmid : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ => Nat.pair 1 (Nat.pair (Nat.pair q.1.1.1 q.1.1.2) q.1.2))
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encNat :=
    unary_to_binary.comp (by fun_prop)
  unfold jointNode
  exact ite_decide (by fun_prop) (horig.comp (by fun_prop))
    (ite_decide (by fun_prop) (horig.comp (by fun_prop)) hmid)

private theorem computableInPolyTime_branchNode :
    ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × Bool => branchNode q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encBool) encNat := by
  have htoNat0 : ComputableInPolyTime (fun b : Bool => if b then 1 else 0) encBool encUnary :=
    ComputableInPolyTime.ite id' (const 1) (const 0)
  have htoNat : ComputableInPolyTime (fun b : Bool => b.toNat) encBool encUnary :=
    htoNat0.of_enc_eq fun b => by cases b <;> rfl
  have hpair : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × Bool =>
        Nat.pair 2 (Nat.pair (Nat.pair q.1.1.1 q.1.1.2) (Nat.pair q.1.2 q.2.toNat)))
      (encPair (encPair (encPair encUnary encUnary) encUnary) encBool) encUnary := by
    fun_prop
  exact unary_to_binary.comp hpair

private theorem computableInPolyTime_adjIndexPairs :
    ComputableInPolyTime adjIndexPairs encGraph (encList (encPair encUnary encUnary)) := by
  have hget : ComputableInPolyTime (fun p : Graph × ℕ => p.1.distinctVertices.getD p.2 0)
      (encPair encGraph encUnary) encNat :=
    (listGetD 0).comp ((Graph.computableInPolyTime_distinctVertices.comp (fst _ _)).prod (snd _ _))
  unfold adjIndexPairs
  refine flatMapWithInput (range.comp ((length_list encNat).comp
    Graph.computableInPolyTime_distinctVertices)) ?_
  refine mapWithInput ?_
    (((snd encGraph encUnary).comp (fst (encPair encGraph encUnary) encUnary)).prod
      (snd (encPair encGraph encUnary) encUnary))
  refine filterWithInput (range.comp ((length_list encNat).comp
    (Graph.computableInPolyTime_distinctVertices.comp (fst _ _)))) ?_
  exact bool_and' (unary_lt' ((snd _ _).comp (fst _ _)) (snd _ _))
    (Graph.computableInPolyTime_adjBool_comp
      ((fst _ _).comp (fst _ _))
      (hget.comp (((fst _ _).comp (fst _ _)).prod ((snd _ _).comp (fst _ _))))
      (hget.comp (((fst _ _).comp (fst _ _)).prod (snd _ _))))

private theorem computableInPolyTime_chainVerts :
    ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => chainVerts p.1 p.2)
      (encPair encUnary (encPair encUnary encUnary)) (encList encNat) := by
  have hjoint := computableInPolyTime_jointNode
  have hbranch := computableInPolyTime_branchNode
  let eIn := encPair (encPair encUnary (encPair encUnary encUnary)) encUnary
  have hr : ComputableInPolyTime (fun q : (ℕ × (ℕ × ℕ)) × ℕ => q.1.1) eIn encUnary :=
    (fst _ _).comp (fst _ _)
  have he : ComputableInPolyTime (fun q : (ℕ × (ℕ × ℕ)) × ℕ => q.1.2) eIn
      (encPair encUnary encUnary) :=
    (snd _ _).comp (fst _ _)
  have hk : ComputableInPolyTime (fun q : (ℕ × (ℕ × ℕ)) × ℕ => q.2) eIn encUnary :=
    snd _ _
  unfold chainVerts
  refine listAppend' ?_ ?_
  · have hpj := (he.prod (unary_add' hk (const 1))).prod hr
    exact mapWithInput (range.comp (unary_sub' (fst _ _) (const 1))) (hjoint.comp hpj)
  · have hb0 := hbranch.comp ((he.prod hk).prod (const false))
    have hb1 := hbranch.comp ((he.prod hk).prod (const true))
    exact flatMapWithInput (range.comp (fst _ _)) (cons' hb0 (cons' hb1 (const [])))

private theorem computableInPolyTime_diamondUnitEdges :
    ComputableInPolyTime (fun q : (ℕ × (ℕ × ℕ)) × ℕ => diamondUnitEdges q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary (encPair encUnary encUnary)) encUnary)
      (encList (encPair encNat encNat)) := by
  have hjoint := computableInPolyTime_jointNode
  have hbranch := computableInPolyTime_branchNode
  let eIn := encPair (encPair encUnary (encPair encUnary encUnary)) encUnary
  have hr : ComputableInPolyTime (fun q : (ℕ × (ℕ × ℕ)) × ℕ => q.1.1) eIn encUnary :=
    (fst _ _).comp (fst _ _)
  have he : ComputableInPolyTime (fun q : (ℕ × (ℕ × ℕ)) × ℕ => q.1.2) eIn
      (encPair encUnary encUnary) :=
    (snd _ _).comp (fst _ _)
  have hk : ComputableInPolyTime (fun q : (ℕ × (ℕ × ℕ)) × ℕ => q.2) eIn encUnary :=
    snd _ _
  have hj0 := hjoint.comp ((he.prod hk).prod hr)
  have hj1 := hjoint.comp ((he.prod (unary_add' hk (const 1))).prod hr)
  have hb0 := hbranch.comp ((he.prod hk).prod (const false))
  have hb1 := hbranch.comp ((he.prod hk).prod (const true))
  unfold diamondUnitEdges
  exact cons' (hj0.prod hb0) (cons' (hb0.prod hj1)
    (cons' (hj0.prod hb1) (cons' (hb1.prod hj1) (const []))))

private theorem computableInPolyTime_chainEdges :
    ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => chainEdges p.1 p.2)
      (encPair encUnary (encPair encUnary encUnary)) (encList (encPair encNat encNat)) := by
  unfold chainEdges
  exact flatMapWithInput (range.comp (fst _ _)) computableInPolyTime_diamondUnitEdges

private theorem computableInPolyTime_inflateGraph :
    ComputableInPolyTime (fun p : Graph × ℕ => inflateGraph p.1 p.2)
      (encPair encGraph encUnary) encGraph := by
  have horig := computableInPolyTime_origNode
  have hpairs := computableInPolyTime_adjIndexPairs
  unfold inflateGraph
  refine encGraph_mk_polyTime ?_ ?_
  · refine listAppend' ?_ ?_
    · exact mapWithInput (range.comp ((length_list encNat).comp
        (Graph.computableInPolyTime_distinctVertices.comp (fst _ _))))
        (horig.comp (snd _ _))
    · exact flatMapWith computableInPolyTime_chainVerts (snd _ _) (hpairs.comp (fst _ _))
  · exact flatMapWith computableInPolyTime_chainEdges (snd _ _) (hpairs.comp (fst _ _))

private theorem computableInPolyTime_inflateRadius :
    ComputableInPolyTime
      (fun x : PathInstance =>
        x.graph.distinctVertices.length * x.graph.distinctVertices.length + 2)
      encPathInstance encUnary := by
  have hgr : ComputableInPolyTime (fun x : PathInstance => x.graph) encPathInstance encGraph :=
    encPathInstance_graph_polyTime id'
  have hV : ComputableInPolyTime (fun x : PathInstance => x.graph.distinctVertices)
      encPathInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hgr
  have hn : ComputableInPolyTime (fun x : PathInstance => x.graph.distinctVertices.length)
      encPathInstance encUnary := (length_list encNat).comp hV
  exact unary_add' (unary_mul' hn hn) (const 2)

private theorem computableInPolyTime_inflateGraphOfPath :
    ComputableInPolyTime
      (fun x : PathInstance =>
        inflateGraph x.graph
          (x.graph.distinctVertices.length * x.graph.distinctVertices.length + 2))
      encPathInstance encGraph := by
  have hgr : ComputableInPolyTime (fun x : PathInstance => x.graph) encPathInstance encGraph :=
    encPathInstance_graph_polyTime id'
  have hp := hgr.prod computableInPolyTime_inflateRadius
  have h0 := computableInPolyTime_inflateGraph.comp' hp
  exact h0

private theorem computableInPolyTime_idxOfSource :
    ComputableInPolyTime
      (fun x : PathInstance => origNode (x.graph.distinctVertices.idxOf x.source))
      encPathInstance encNat := by
  have hgr : ComputableInPolyTime (fun x : PathInstance => x.graph) encPathInstance encGraph :=
    encPathInstance_graph_polyTime id'
  have hsrc : ComputableInPolyTime (fun x : PathInstance => x.source) encPathInstance encNat :=
    encPathInstance_source_polyTime id'
  have hV : ComputableInPolyTime (fun x : PathInstance => x.graph.distinctVertices)
      encPathInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hgr
  exact computableInPolyTime_origNode.comp' (idxOfWithInput hV hsrc)

private theorem computableInPolyTime_idxOfTarget :
    ComputableInPolyTime
      (fun x : PathInstance => origNode (x.graph.distinctVertices.idxOf x.target))
      encPathInstance encNat := by
  have hgr : ComputableInPolyTime (fun x : PathInstance => x.graph) encPathInstance encGraph :=
    encPathInstance_graph_polyTime id'
  have htgt : ComputableInPolyTime (fun x : PathInstance => x.target) encPathInstance encNat :=
    encPathInstance_target_polyTime id'
  have hV : ComputableInPolyTime (fun x : PathInstance => x.graph.distinctVertices)
      encPathInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hgr
  exact computableInPolyTime_origNode.comp' (idxOfWithInput hV htgt)

private theorem computableInPolyTime_inflateMain :
    ComputableInPolyTime
      (fun x : PathInstance =>
        (⟨inflateGraph x.graph
            (x.graph.distinctVertices.length * x.graph.distinctVertices.length + 2),
          origNode (x.graph.distinctVertices.idxOf x.source),
          origNode (x.graph.distinctVertices.idxOf x.target)⟩ : PathInstance))
      encPathInstance encPathInstance :=
  encPathInstance_mk_polyTime
    computableInPolyTime_inflateGraphOfPath
    computableInPolyTime_idxOfSource
    computableInPolyTime_idxOfTarget

private theorem computableInPolyTime_inflateGuard1 :
    ComputableInPolyTime
      (fun x : PathInstance =>
        !(x.graph.distinctVertices.any fun v => decide (v = x.source)) ||
        !(x.graph.distinctVertices.any fun v => decide (v = x.target)))
      encPathInstance encBool := by
  have hgr : ComputableInPolyTime (fun x : PathInstance => x.graph) encPathInstance encGraph :=
    encPathInstance_graph_polyTime id'
  have hsrc : ComputableInPolyTime (fun x : PathInstance => x.source) encPathInstance encNat :=
    encPathInstance_source_polyTime id'
  have htgt : ComputableInPolyTime (fun x : PathInstance => x.target) encPathInstance encNat :=
    encPathInstance_target_polyTime id'
  have hV : ComputableInPolyTime (fun x : PathInstance => x.graph.distinctVertices)
      encPathInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hgr
  have hmemS : ComputableInPolyTime
      (fun x : PathInstance => x.graph.distinctVertices.any fun v => decide (v = x.source))
      encPathInstance encBool :=
    anyWithInput hV ((snd _ _).decide_eq' (hsrc.comp (fst _ _)))
  have hmemT : ComputableInPolyTime
      (fun x : PathInstance => x.graph.distinctVertices.any fun v => decide (v = x.target))
      encPathInstance encBool :=
    anyWithInput hV ((snd _ _).decide_eq' (htgt.comp (fst _ _)))
  exact bool_or' (bool_not.comp hmemS) (bool_not.comp hmemT)

/-- `inflatePathInstance` is computable in polynomial time. -/
theorem computableInPolyTime_inflatePathInstance :
    ComputableInPolyTime inflatePathInstance encPathInstance encPathInstance := by
  have hgr : ComputableInPolyTime (fun x : PathInstance => x.graph) encPathInstance encGraph :=
    encPathInstance_graph_polyTime id'
  have hsrc : ComputableInPolyTime (fun x : PathInstance => x.source) encPathInstance encNat :=
    encPathInstance_source_polyTime id'
  have htgt : ComputableInPolyTime (fun x : PathInstance => x.target) encPathInstance encNat :=
    encPathInstance_target_polyTime id'
  have hn : ComputableInPolyTime (fun x : PathInstance => x.graph.distinctVertices.length)
      encPathInstance encUnary :=
    (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hgr)
  have hguard2 : ComputableInPolyTime
      (fun x : PathInstance => decide (x.graph.distinctVertices.length = 1))
      encPathInstance encBool :=
    hn.decide_eq' (const 1)
  have hguard3 : ComputableInPolyTime
      (fun x : PathInstance => decide (x.source = x.target))
      encPathInstance encBool :=
    hsrc.decide_eq' htgt
  have hc0 : ComputableInPolyTime (fun _ : PathInstance => noSimplePathInstance)
      encPathInstance encPathInstance := const noSimplePathInstance
  have hc1 : ComputableInPolyTime (fun _ : PathInstance => singleVertexPathInstance)
      encPathInstance encPathInstance := const singleVertexPathInstance
  have hres := computableInPolyTime_inflateGuard1.ite hc0
    (hguard2.ite hc1 (hguard3.ite hc0 computableInPolyTime_inflateMain))
  exact hres.of_enc_eq fun x => congrArg encPathInstance (by rw [inflatePathInstance])

/-- `recoverHamPathCount` is computable in polynomial time. -/
theorem computableInPolyTime_recoverHamPathCount :
    ComputableInPolyTime recoverHamPathCount (encPair encPathInstance encNat) encNat := by
  have hn : ComputableInPolyTime (fun p : PathInstance × ℕ => p.1.graph.distinctVertices.length)
      (encPair encPathInstance encNat) encUnary := by fun_prop
  have hshift : ComputableInPolyTime
      (fun p : PathInstance × ℕ =>
        (p.1.graph.distinctVertices.length * p.1.graph.distinctVertices.length + 2) *
          (p.1.graph.distinctVertices.length - 1))
      (encPair encPathInstance encNat) encNat :=
    unary_to_binary.comp (unary_mul' (unary_add' (unary_mul' hn hn) (const 2))
      (unary_sub' hn (const 1)))
  unfold recoverHamPathCount
  exact binary_shiftRight.comp ((snd _ _).prod hshift)

/-! #### Node injectivity & adjacency characterizations in `inflateGraph` -/

/-- `origNode` is injective. -/
theorem origNode_inj {i j : ℕ} : origNode i = origNode j ↔ i = j := by
  simp [origNode, Nat.pair_eq_pair]

/-- `branchNode` is injective in all four arguments. -/
theorem branchNode_inj {i₁ j₁ k₁ i₂ j₂ k₂ : ℕ} {b₁ b₂ : Bool} :
    branchNode i₁ j₁ k₁ b₁ = branchNode i₂ j₂ k₂ b₂ ↔
      i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ ∧ b₁ = b₂ := by
  simp only [branchNode, Nat.pair_eq_pair]
  constructor
  · rintro ⟨-, ⟨rfl, rfl⟩, rfl, hb⟩
    refine ⟨rfl, rfl, rfl, ?_⟩
    cases b₁ <;> cases b₂ <;> simp_all
  · rintro ⟨rfl, rfl, rfl, rfl⟩; simp

/-- Original vertices and branch vertices are always distinct. -/
theorem origNode_ne_branchNode (a i j k : ℕ) (b : Bool) :
    origNode a ≠ branchNode i j k b := by
  simp [origNode, branchNode, Nat.pair_eq_pair]

/-- Joint vertices and branch vertices are always distinct. -/
theorem jointNode_ne_branchNode (i₁ j₁ k₁ r i₂ j₂ k₂ : ℕ) (b : Bool) :
    jointNode i₁ j₁ k₁ r ≠ branchNode i₂ j₂ k₂ b := by
  unfold jointNode
  split_ifs <;> simp [origNode, branchNode, Nat.pair_eq_pair]

/-- A joint node equals `origNode a` iff `k = 0 ∧ i = a` or `k = r ∧ j = a`. -/
theorem jointNode_eq_origNode_iff {i j k r a : ℕ} (hr : 0 < r) :
    jointNode i j k r = origNode a ↔ (k = 0 ∧ i = a) ∨ (k = r ∧ j = a) := by
  unfold jointNode
  split_ifs with h0 hr'
  · subst h0; simp [origNode_inj, hr.ne]
  · subst hr'; simp [origNode_inj, hr.ne']
  · simp [origNode, Nat.pair_eq_pair, h0, hr']

/-- Interior joint nodes (`0 < k < r`) determine `(i, j, k)`. -/
theorem jointNode_inner_inj {i₁ j₁ k₁ i₂ j₂ k₂ r : ℕ}
    (h10 : 0 < k₁) (h1r : k₁ < r) (h20 : 0 < k₂) (h2r : k₂ < r) :
    jointNode i₁ j₁ k₁ r = jointNode i₂ j₂ k₂ r ↔ i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ := by
  unfold jointNode
  simp [h10.ne', h1r.ne, h20.ne', h2r.ne, Nat.pair_eq_pair, and_assoc]

/-- Membership in `adjIndexPairs G`. -/
theorem mem_adjIndexPairs_iff {G : Graph} {i j : ℕ} :
    (i, j) ∈ adjIndexPairs G ↔
      i < j ∧ j < G.distinctVertices.length ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0) := by
  simp only [adjIndexPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hab, hadj⟩, rfl, rfl⟩
    exact ⟨hab, hb, hadj⟩
  · rintro ⟨hij, hj, hadj⟩
    exact ⟨i, lt_trans hij hj, j, ⟨hj, hij, hadj⟩, rfl, rfl⟩

private theorem mem_inflateGraph_edges_iff {G : Graph} {r a b : ℕ} :
    (a, b) ∈ (inflateGraph G r).edges ↔
      ∃ i j k, (i, j) ∈ adjIndexPairs G ∧ k < r ∧
        ((a = jointNode i j k r ∧ b = branchNode i j k false) ∨
         (a = branchNode i j k false ∧ b = jointNode i j (k + 1) r) ∨
         (a = jointNode i j k r ∧ b = branchNode i j k true) ∨
         (a = branchNode i j k true ∧ b = jointNode i j (k + 1) r)) := by
  simp only [inflateGraph, chainEdges, diamondUnitEdges, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨i, j⟩, hij, k, hk, h⟩
    exact ⟨i, j, k, hij, hk, h⟩
  · rintro ⟨i, j, k, hij, hk, h⟩
    exact ⟨(i, j), hij, k, hk, h⟩

private theorem adj_inflateGraph_iff {G : Graph} {r a b : ℕ} :
    (inflateGraph G r).toSimpleGraph.Adj a b ↔
      ∃ (i j k : ℕ) (c : Bool), (i, j) ∈ adjIndexPairs G ∧ k < r ∧
        ((a = jointNode i j k r ∧ b = branchNode i j k c) ∨
         (a = branchNode i j k c ∧ b = jointNode i j k r) ∨
         (a = branchNode i j k c ∧ b = jointNode i j (k + 1) r) ∨
         (a = jointNode i j (k + 1) r ∧ b = branchNode i j k c)) := by
  rw [Graph.toSimpleGraph_adj, mem_inflateGraph_edges_iff, mem_inflateGraph_edges_iff]
  constructor
  · rintro ⟨-, ⟨i, j, k, hij, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨i, j, k, hij, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
    · exact ⟨i, j, k, false, hij, hk, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨i, j, k, false, hij, hk, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨i, j, k, true, hij, hk, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨i, j, k, true, hij, hk, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨i, j, k, false, hij, hk, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨i, j, k, false, hij, hk, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    · exact ⟨i, j, k, true, hij, hk, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨i, j, k, true, hij, hk, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  · rintro ⟨i, j, k, c, hij, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · refine ⟨jointNode_ne_branchNode _ _ _ _ _ _ _ _, Or.inl ⟨i, j, k, hij, hk, ?_⟩⟩
      cases c <;> simp
    · refine ⟨(jointNode_ne_branchNode _ _ _ _ _ _ _ _).symm, Or.inr ⟨i, j, k, hij, hk, ?_⟩⟩
      cases c <;> simp
    · refine ⟨(jointNode_ne_branchNode _ _ _ _ _ _ _ _).symm, Or.inl ⟨i, j, k, hij, hk, ?_⟩⟩
      cases c <;> simp
    · refine ⟨jointNode_ne_branchNode _ _ _ _ _ _ _ _, Or.inr ⟨i, j, k, hij, hk, ?_⟩⟩
      cases c <;> simp

/-- Vertex membership characterization for `inflateGraph G r`. -/
theorem mem_inflateGraph_vertices {G : Graph} {r x : ℕ} :
    x ∈ (inflateGraph G r).vertices ↔
      (∃ i < G.distinctVertices.length, x = origNode i) ∨
      (∃ i j k, (i, j) ∈ adjIndexPairs G ∧ 0 < k ∧ k < r ∧ x = jointNode i j k r) ∨
      (∃ i j k b, (i, j) ∈ adjIndexPairs G ∧ k < r ∧ x = branchNode i j k b) := by
  simp only [inflateGraph, chainVerts, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨⟨i, j⟩, hij, ⟨k, hk, rfl⟩ | ⟨k, hk, rfl | rfl⟩⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr (Or.inl ⟨i, j, k + 1, hij, by omega, by omega, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, j, k, false, hij, hk, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, j, k, true, hij, hk, rfl⟩)
  · rintro (⟨i, hi, rfl⟩ | ⟨i, j, k, hij, hk0, hkr, rfl⟩ | ⟨i, j, k, b, hij, hkr, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · refine Or.inr ⟨(i, j), hij, Or.inl ⟨k - 1, by omega, ?_⟩⟩
      rw [Nat.sub_add_cancel hk0]
    · refine Or.inr ⟨(i, j), hij, Or.inr ⟨k, hkr, ?_⟩⟩
      cases b <;> simp

/-- Neighbors of a branch vertex in `inflateGraph G r`. -/
theorem adj_branchNode_iff {G : Graph} {r i j k y : ℕ} {c : Bool}
    (hij : (i, j) ∈ adjIndexPairs G) (hk : k < r) :
    (inflateGraph G r).toSimpleGraph.Adj (branchNode i j k c) y ↔
      y = jointNode i j k r ∨ y = jointNode i j (k + 1) r := by
  rw [adj_inflateGraph_iff]
  constructor
  · rintro ⟨i', j', k', c', _, _, ⟨h1, _⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, _⟩⟩
    · exact (jointNode_ne_branchNode _ _ _ _ _ _ _ _ h1.symm).elim
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := branchNode_inj.1 h1
      exact Or.inl rfl
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := branchNode_inj.1 h1
      exact Or.inr rfl
    · exact (jointNode_ne_branchNode _ _ _ _ _ _ _ _ h1.symm).elim
  · rintro (rfl | rfl)
    · exact ⟨i, j, k, c, hij, hk, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨i, j, k, c, hij, hk, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩

/-- Neighbors of an interior joint vertex (`0 < k < r`) in `inflateGraph G r`. -/
theorem adj_innerJoint_iff {G : Graph} {r i j k y : ℕ}
    (hij : (i, j) ∈ adjIndexPairs G) (hk0 : 0 < k) (hkr : k < r) :
    (inflateGraph G r).toSimpleGraph.Adj (jointNode i j k r) y ↔
      (∃ c : Bool, y = branchNode i j (k - 1) c) ∨ (∃ c : Bool, y = branchNode i j k c) := by
  rw [adj_inflateGraph_iff]
  constructor
  · rintro ⟨i', j', k', c', _, hk', ⟨h1, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, rfl⟩⟩
    · rcases Nat.eq_zero_or_pos k' with rfl | hk'0
      · simp [jointNode, hk0.ne', hkr.ne, origNode, Nat.pair_eq_pair] at h1
      · obtain ⟨rfl, rfl, rfl⟩ := (jointNode_inner_inj hk0 hkr hk'0 hk').1 h1
        exact Or.inr ⟨c', rfl⟩
    · exact (jointNode_ne_branchNode _ _ _ _ _ _ _ _ h1).elim
    · exact (jointNode_ne_branchNode _ _ _ _ _ _ _ _ h1).elim
    · by_cases hk1 : k' + 1 = r
      · rw [hk1] at h1
        have hr0 : r ≠ 0 := by omega
        simp [jointNode, hk0.ne', hkr.ne, hr0, origNode, Nat.pair_eq_pair] at h1
      · obtain ⟨rfl, rfl, hkk⟩ := (jointNode_inner_inj hk0 hkr (by omega) (by omega)).1 h1
        exact Or.inl ⟨c', by rw [hkk, Nat.add_sub_cancel]⟩
  · rintro (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · refine ⟨i, j, k - 1, c, hij, by omega, Or.inr (Or.inr (Or.inr ⟨?_, rfl⟩))⟩
      rw [Nat.sub_add_cancel hk0]
    · exact ⟨i, j, k, c, hij, hkr, Or.inl ⟨rfl, rfl⟩⟩

/-- Neighbors of an original vertex in `inflateGraph G r`. -/
theorem adj_origNode_iff {G : Graph} {r u y : ℕ} (hr : 0 < r) :
    (inflateGraph G r).toSimpleGraph.Adj (origNode u) y ↔
      (∃ v c, (u, v) ∈ adjIndexPairs G ∧ y = branchNode u v 0 c) ∨
      (∃ v c, (v, u) ∈ adjIndexPairs G ∧ y = branchNode v u (r - 1) c) := by
  rw [adj_inflateGraph_iff]
  constructor
  · rintro ⟨i, j, k, c, hij, hk, ⟨h1, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, rfl⟩⟩
    · rcases (jointNode_eq_origNode_iff hr).1 h1.symm with ⟨rfl, rfl⟩ | ⟨hkr, _⟩
      · exact Or.inl ⟨j, c, hij, rfl⟩
      · omega
    · exact (origNode_ne_branchNode _ _ _ _ _ h1).elim
    · exact (origNode_ne_branchNode _ _ _ _ _ h1).elim
    · rcases (jointNode_eq_origNode_iff hr).1 h1.symm with ⟨h0, _⟩ | ⟨hkr, rfl⟩
      · omega
      · exact Or.inr ⟨i, c, hij, by rw [show k = r - 1 by omega]⟩
  · rintro (⟨v, c, huv, rfl⟩ | ⟨v, c, hvu, rfl⟩)
    · exact ⟨u, v, 0, c, huv, hr, Or.inl ⟨by simp [jointNode], rfl⟩⟩
    · refine ⟨v, u, r - 1, c, hvu, by omega, Or.inr (Or.inr (Or.inr ⟨?_, rfl⟩))⟩
      rw [Nat.sub_add_cancel hr]
      simp [jointNode, hr.ne']

/-! #### Index-path expansion and injectivity -/

/-- Adjacency on distinct-vertex indices `0, ..., G.distinctVertices.length - 1`. -/
@[expose] def idxAdj (G : Graph) (a b : ℕ) : Prop :=
  a < G.distinctVertices.length ∧ b < G.distinctVertices.length ∧
    G.toSimpleGraph.Adj (G.distinctVertices.getD a 0) (G.distinctVertices.getD b 0)

/-- Characterization of `idxAdj` via `adjIndexPairs`. -/
theorem idxAdj_iff_adjIndexPairs {G : Graph} {a b : ℕ} :
    idxAdj G a b ↔ (a, b) ∈ adjIndexPairs G ∨ (b, a) ∈ adjIndexPairs G := by
  rw [idxAdj, mem_adjIndexPairs_iff, mem_adjIndexPairs_iff]
  constructor
  · rintro ⟨ha, hb, hadj⟩
    have hne : a ≠ b := fun h => hadj.ne (by rw [h])
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨hlt, hb, hadj⟩
    · exact Or.inr ⟨hgt, ha, hadj.symm⟩
  · rintro (⟨hlt, hb, hadj⟩ | ⟨hgt, ha, hadj⟩)
    · exact ⟨lt_trans hlt hb, hb, hadj⟩
    · exact ⟨ha, lt_trans hgt ha, hadj.symm⟩

/-- Simple path of distinct-vertex indices in `G` from `sIdx` to `tIdx`. -/
@[expose] def IsIdxSimplePath (G : Graph) (sIdx tIdx : ℕ) (p : List ℕ) : Prop :=
  p.Nodup ∧ (∀ u ∈ p, u < G.distinctVertices.length) ∧ p.head? = some sIdx ∧
    p.getLast? = some tIdx ∧ p.IsChain (idxAdj G)

/-- Bijection between `IsSimpleSTPath G s t` and `IsIdxSimplePath G (idxOf s) (idxOf t)`. -/
noncomputable def simpleSTPathEquivIdxPath {G : Graph} {s t : ℕ}
    (hs : s ∈ G.vertices) (ht : t ∈ G.vertices) :
    {p : List ℕ // IsSimpleSTPath G s t p} ≃
      {p : List ℕ // IsIdxSimplePath G (G.distinctVertices.idxOf s) (G.distinctVertices.idxOf t) p}
      where
  toFun := fun ⟨p, hnd, hV, hhead, hlast, hch⟩ => by
    let V := G.distinctVertices
    have hV' : ∀ v ∈ p, v ∈ V := fun v hv => Graph.mem_distinctVertices.2 (hV v hv)
    refine ⟨p.map V.idxOf, ?_, ?_, ?_, ?_, ?_⟩
    · exact hnd.map_on fun a ha b hb hab => (List.idxOf_inj (hV' a ha)).1 hab
    · intro u hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
      exact List.idxOf_lt_length_iff.2 (hV' v hv)
    · rw [List.head?_map, hhead]; rfl
    · rw [List.getLast?_map, hlast]; rfl
    · rw [List.isChain_iff_getElem] at hch ⊢
      intro k hk
      simp only [List.length_map] at hk
      simp only [List.getElem_map]
      have hk0 : k < p.length := by omega
      have ha : V.idxOf p[k] < V.length :=
        List.idxOf_lt_length_iff.2 (hV' p[k] (List.getElem_mem hk0))
      have hb : V.idxOf p[k + 1] < V.length :=
        List.idxOf_lt_length_iff.2 (hV' p[k + 1] (List.getElem_mem hk))
      refine ⟨ha, hb, ?_⟩
      change G.toSimpleGraph.Adj (V.getD (V.idxOf p[k]) 0) (V.getD (V.idxOf p[k + 1]) 0)
      rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb,
        List.getElem_idxOf ha, List.getElem_idxOf hb]
      exact hch k hk
  invFun := fun ⟨q, hnd, hlt, hhead, hlast, hch⟩ => by
    let V := G.distinctVertices
    have hndV := G.nodup_distinctVertices
    refine ⟨q.map fun i => V.getD i 0, ?_, ?_, ?_, ?_, ?_⟩
    · refine hnd.map_on fun a ha b hb hab => ?_
      rw [List.getD_eq_getElem _ _ (hlt a ha), List.getD_eq_getElem _ _ (hlt b hb)] at hab
      exact (hndV.getElem_inj_iff).1 hab
    · intro v hv
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
      rw [List.getD_eq_getElem _ _ (hlt i hi)]
      exact Graph.mem_distinctVertices.1 (List.getElem_mem (hlt i hi))
    · rw [List.head?_map, hhead, Option.map_some]
      have hidx := List.idxOf_lt_length_iff.2 (Graph.mem_distinctVertices.2 hs)
      rw [List.getD_eq_getElem _ _ hidx, List.getElem_idxOf hidx]
    · rw [List.getLast?_map, hlast, Option.map_some]
      have hidx := List.idxOf_lt_length_iff.2 (Graph.mem_distinctVertices.2 ht)
      rw [List.getD_eq_getElem _ _ hidx, List.getElem_idxOf hidx]
    · rw [List.isChain_map]
      exact hch.imp fun _ _ ⟨_, _, hadj⟩ => hadj
  left_inv := fun ⟨p, _, hV, _, _, _⟩ => by
    apply Subtype.ext
    dsimp only
    rw [List.map_map]
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    simp only [List.getElem_map, Function.comp_apply]
    have hidx := List.idxOf_lt_length_iff.2
      (Graph.mem_distinctVertices.2 (hV _ (List.getElem_mem hi₂)))
    rw [List.getD_eq_getElem _ _ hidx, List.getElem_idxOf hidx]
  right_inv := fun ⟨q, _, hlt, _, _, _⟩ => by
    apply Subtype.ext
    dsimp only
    rw [List.map_map]
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    simp only [List.getElem_map, Function.comp_apply]
    have hlt_i := hlt _ (List.getElem_mem hi₂)
    rw [List.getD_eq_getElem _ _ hlt_i, G.nodup_distinctVertices.idxOf_getElem _ hlt_i]

/-- `simpleSTPathEquivIdxPath` preserves path length. -/
theorem length_simpleSTPathEquivIdxPath {G : Graph} {s t : ℕ}
    (hs : s ∈ G.vertices) (ht : t ∈ G.vertices)
    (p : {p : List ℕ // IsSimpleSTPath G s t p}) :
    ((simpleSTPathEquivIdxPath hs ht) p).1.length = p.1.length := by
  simp [simpleSTPathEquivIdxPath]

/-- Expand one edge step `u → v` into the `2 * r` vertices after `origNode u` (ending at
`origNode v`), controlled by `bits : Fin r → Bool`. -/
@[expose] def edgeChain (r u v : ℕ) (bits : Fin r → Bool) : List ℕ :=
  (List.finRange r).flatMap fun k =>
    if u < v then
      [branchNode u v k.1 (bits k), jointNode u v (k.1 + 1) r]
    else
      [branchNode v u (r - 1 - k.1) (bits k), jointNode v u (r - 1 - k.1) r]

theorem edgeChain_eq_flatMap (r u v : ℕ) (bits : Fin r → Bool) :
    edgeChain r u v bits =
      (List.finRange r).flatMap fun k =>
        if u < v then
          [branchNode u v k.1 (bits k), jointNode u v (k.1 + 1) r]
        else
          [branchNode v u (r - 1 - k.1) (bits k), jointNode v u (r - 1 - k.1) r] :=
  rfl

/-- Expand an index path `p` with per-step diamond choices `bits` into a vertex list of
`inflateGraph G r`. -/
@[expose] def expandIdxPath (r : ℕ) (p : List ℕ) (bits : Fin (p.length - 1) → Fin r → Bool) :
    List ℕ :=
  match p with
  | [] => []
  | u :: rest =>
    origNode u ::
      (List.finRange rest.length).flatMap fun m =>
        edgeChain r ((u :: rest)[m.1]'(Nat.lt_succ_of_lt m.2))
          ((u :: rest)[m.1 + 1]'(Nat.succ_lt_succ m.2)) (bits ⟨m.1, by simp⟩)

theorem expandIdxPath_cons (r u : ℕ) (rest : List ℕ)
    (bits : Fin ((u :: rest).length - 1) → Fin r → Bool) :
    expandIdxPath r (u :: rest) bits =
      origNode u ::
        (List.finRange rest.length).flatMap fun m =>
          edgeChain r ((u :: rest)[m.1]'(Nat.lt_succ_of_lt m.2))
            ((u :: rest)[m.1 + 1]'(Nat.succ_lt_succ m.2)) (bits ⟨m.1, by simp⟩) :=
  rfl

/-- Every expanded edge chain has length `2 * r`. -/
theorem length_edgeChain (r u v : ℕ) (bits : Fin r → Bool) :
    (edgeChain r u v bits).length = 2 * r := by
  unfold edgeChain
  rw [List.length_flatMap]
  have hmap : ((List.finRange r).map fun k =>
      (if u < v then [branchNode u v k.1 (bits k), jointNode u v (k.1 + 1) r]
       else [branchNode v u (r - 1 - k.1) (bits k), jointNode v u (r - 1 - k.1) r]).length) =
      List.replicate r 2 := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_replicate]
    split_ifs <;> rfl
  rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]

/-- Membership characterization for `edgeChain r u v bits`. -/
theorem mem_edgeChain {r u v x : ℕ} {bits : Fin r → Bool} (hr : 0 < r) (huv : u ≠ v) :
    x ∈ edgeChain r u v bits ↔
      x = origNode v ∨
      (∃ k, 0 < k ∧ k < r ∧ x = jointNode (min u v) (max u v) k r) ∨
      (∃ k : Fin r, x = branchNode (min u v) (max u v) k.1
        (bits (if u < v then k else ⟨r - 1 - k.1, by omega⟩))) := by
  unfold edgeChain
  simp only [List.mem_flatMap, List.mem_finRange, true_and]
  by_cases hlt : u < v
  · have hmin : min u v = u := Nat.min_eq_left hlt.le
    have hmax : max u v = v := Nat.max_eq_right hlt.le
    simp only [hlt, ↓reduceIte, hmin, hmax, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨k, rfl | rfl⟩
      · exact Or.inr (Or.inr ⟨k, rfl⟩)
      · by_cases hk1 : k.1 + 1 = r
        · exact Or.inl (by simp [jointNode, hk1, hr.ne'])
        · exact Or.inr (Or.inl ⟨k.1 + 1, by omega, by omega, rfl⟩)
    · rintro (rfl | ⟨k, hk0, hkr, rfl⟩ | ⟨k, rfl⟩)
      · refine ⟨⟨r - 1, by omega⟩, Or.inr ?_⟩
        rw [Nat.sub_add_cancel hr]; simp [jointNode, hr.ne']
      · refine ⟨⟨k - 1, by omega⟩, Or.inr ?_⟩
        rw [Nat.sub_add_cancel hk0]
      · exact ⟨k, Or.inl rfl⟩
  · have hgt : v < u := lt_of_le_of_ne (Nat.le_of_not_lt hlt) huv.symm
    have hmin : min u v = v := Nat.min_eq_right hgt.le
    have hmax : max u v = u := Nat.max_eq_left hgt.le
    simp only [hlt, ↓reduceIte, hmin, hmax, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨k, rfl | rfl⟩
      · refine Or.inr (Or.inr ⟨⟨r - 1 - k.1, by omega⟩, ?_⟩)
        congr 1; apply congrArg bits; apply Fin.ext; dsimp only; omega
      · by_cases hk0 : r - 1 - k.1 = 0
        · exact Or.inl (by simp [jointNode, hk0])
        · exact Or.inr (Or.inl ⟨r - 1 - k.1, by omega, by omega, rfl⟩)
    · rintro (rfl | ⟨k, hk0, hkr, rfl⟩ | ⟨k, rfl⟩)
      · exact ⟨⟨r - 1, by omega⟩, Or.inr (by simp [jointNode])⟩
      · refine ⟨⟨r - 1 - k, by omega⟩, Or.inr ?_⟩
        rw [show r - 1 - (r - 1 - k) = k by omega]
      · refine ⟨⟨r - 1 - k.1, by omega⟩, Or.inl ?_⟩
        rw [show r - 1 - (r - 1 - k.1) = k.1 by omega]

/-- Every expanded edge chain has no duplicate vertices. -/
theorem nodup_edgeChain {r u v : ℕ} {bits : Fin r → Bool} (hr : 0 < r) :
    (edgeChain r u v bits).Nodup := by
  unfold edgeChain
  rw [List.nodup_flatMap]
  by_cases hlt : u < v
  · simp only [hlt, ↓reduceIte]
    refine ⟨fun k _ => by simp [jointNode_ne_branchNode, Ne.symm],
      (List.nodup_finRange r).pairwise_of_forall_ne fun k₁ _ k₂ _ hne x hx₁ hx₂ => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
    · exact hne (Fin.ext (branchNode_inj.1 h).2.2.1)
    · exact jointNode_ne_branchNode _ _ _ _ _ _ _ _ h.symm
    · exact jointNode_ne_branchNode _ _ _ _ _ _ _ _ h
    · by_cases hk1 : k₁.1 + 1 = r <;> by_cases hk2 : k₂.1 + 1 = r
      · exact hne (Fin.ext (by omega))
      · simp [jointNode, hk1, hk2, hr.ne', origNode, Nat.pair_eq_pair] at h
      · simp [jointNode, hk1, hk2, hr.ne', origNode, Nat.pair_eq_pair] at h
      · have := (jointNode_inner_inj (by omega) (by omega) (by omega) (by omega)).1 h
        exact hne (Fin.ext (by omega))
  · simp only [hlt, ↓reduceIte]
    refine ⟨fun k _ => by simp [jointNode_ne_branchNode, Ne.symm],
      (List.nodup_finRange r).pairwise_of_forall_ne fun k₁ _ k₂ _ hne x hx₁ hx₂ => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
    · have := (branchNode_inj.1 h).2.2.1
      exact hne (Fin.ext (by omega))
    · exact jointNode_ne_branchNode _ _ _ _ _ _ _ _ h.symm
    · exact jointNode_ne_branchNode _ _ _ _ _ _ _ _ h
    · by_cases hk1 : r - 1 - k₁.1 = 0 <;> by_cases hk2 : r - 1 - k₂.1 = 0
      · exact hne (Fin.ext (by omega))
      · simp [jointNode, hk1, hk2, show r - 1 - k₂.1 ≠ r by omega, origNode, Nat.pair_eq_pair] at h
      · simp [jointNode, hk1, hk2, show r - 1 - k₁.1 ≠ r by omega, origNode, Nat.pair_eq_pair] at h
      · have := (jointNode_inner_inj (by omega) (by omega) (by omega) (by omega)).1 h
        exact hne (Fin.ext (by omega))

/-- The last vertex of `edgeChain r u v bits` is `origNode v`. -/
theorem getLast?_edgeChain {r u v : ℕ} {bits : Fin r → Bool} (hr : 0 < r) :
    (edgeChain r u v bits).getLast? = some (origNode v) := by
  have hsub : List.finRange r = (List.finRange r).dropLast ++ [⟨r - 1, by omega⟩] := by
    have hne : List.finRange r ≠ [] := by simp [hr.ne']
    conv_lhs => rw [← List.dropLast_append_getLast hne]
    congr 1; congr 1
    rw [List.getLast_eq_getElem]
    simp
  unfold edgeChain
  rw [hsub, List.flatMap_append, List.flatMap_singleton, List.getLast?_append_of_ne_nil]
  · split_ifs with hlt
    · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq]
      rw [Nat.sub_add_cancel hr]; simp [jointNode, hr.ne']
    · simp [jointNode]
  · split_ifs <;> simp

end Papers.arxiv_2104_06696

end
