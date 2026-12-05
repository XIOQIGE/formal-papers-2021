module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li and Yuejian Peng,
   "Sufficient spectral conditions for graphs being k-edge-Hamiltonian or k-Hamiltonian",
   arXiv:2109.01973 (https://arxiv.org/abs/2109.01973; final revised version 2021-12-20;
   published in Linear and Multilinear Algebra 71 (13) (2023), 2093-2113,
   DOI: 10.1080/03081087.2022.2093321). Original paper copyright (c) 2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2109_01973.ClosureStability

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Linear-Forest Detour Contraction, Splicing, and Greedy Bridging

This module formalizes the virtual linear-forest contraction, detour splicing, and greedy
bridging reduction in the middle-frontier regime $k + 2 \le |F| \le \delta - 1$ for $(n + k)$-closed
graphs from Section 3 of Yongtao Li and Yuejian Peng, *Sufficient spectral conditions for graphs
being $k$-edge-Hamiltonian or $k$-Hamiltonian* (`arXiv:2109.01973`, final revised version
2021-12-20), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `EdgeDetour`, `DanglingR`, `splitPrefixR`, `splitSuffixR`, `contractCore`:
  decomposition of linear-forest paths into `FH`-cores, `F`-anchored detours, and `R`-tails.
* `spliceDetours`, `RPath`, `chainRPaths`:
  detour splicing and clique chaining for paths in `R = C \ F`.
* `BridgeRes`, `resolveDanglingAndBridge`, `hamCycle_delete_edge`, `walkGraph`:
  greedy dangling-tail resolution, `F`-to-`H` bridge construction, and Hamiltonian cycle
  edge deletion.

## Source correspondence

Corresponds to `Final-Revised-Li-Peng-k-Hamiltonian-2021-12-20.tex`
(`arXiv:2109.01973`, Section 3, Theorem 3.5 `\label{thmFKL}` middle-frontier reduction).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_01973

open Finset Function SimpleGraph

/-! ### 1. Detours, Dangling Paths, and Virtual Contraction -/

section KEdgeHamiltonianFrontier

/-- An `F`-anchored detour through `R = C \ F`: an `F`-to-`F` path whose interior lies in `R`. -/
structure EdgeDetour {V : Type*} (G' : SimpleGraph V) (F R : Finset V) where
  /-- Starting endpoint in `F`. -/
  u : V
  huF : u ∈ F
  /-- Ending endpoint in `F`. -/
  v : V
  hvF : v ∈ F
  hne : u ≠ v
  /-- Simple walk in `G'` from `u` to `v`. -/
  walk : G'.Walk u v
  isPath : walk.IsPath
  int_mem_R : ∀ x ∈ walk.support.tail.dropLast, x ∈ R
  int_nonempty : walk.support.tail.dropLast ≠ []

/-- Reversal of an `F`-anchored detour. -/
def EdgeDetour.reverse {V : Type*} {G' : SimpleGraph V} {F R : Finset V}
    (d : EdgeDetour G' F R) : EdgeDetour G' F R where
  u := d.v
  huF := d.hvF
  v := d.u
  hvF := d.huF
  hne := d.hne.symm
  walk := d.walk.reverse
  isPath := d.isPath.reverse
  int_mem_R x hx := d.int_mem_R x (by
    simpa [Walk.support_reverse, List.tail_reverse, List.dropLast_reverse, List.tail_dropLast]
      using hx)
  int_nonempty h := d.int_nonempty (by
    simpa [Walk.support_reverse, List.tail_reverse, List.dropLast_reverse, List.tail_dropLast]
      using h)

/-- A dangling `R`-tail attached to a single frontier vertex `f ∈ F`. -/
structure DanglingR {V : Type*} (G' : SimpleGraph V) (F R : Finset V) where
  /-- Anchor vertex in `F`. -/
  f : V
  hfF : f ∈ F
  /-- Terminal vertex in `R`. -/
  r : V
  hrR : r ∈ R
  /-- Simple walk in `G'` from `f` to `r`. -/
  walk : G'.Walk f r
  isPath : walk.IsPath
  tail_mem_R : ∀ x ∈ walk.support.tail, x ∈ R
  tail_nonempty : walk.support.tail ≠ []

/-- Closing a dangling `R`-tail to a second frontier vertex `f' ∈ F` inside the clique `C`. -/
def DanglingR.toDetour {V : Type*} {G' : SimpleGraph V} {C F R : Finset V}
    (hC_cl : G'.IsClique (C : Set V)) (hFC : F ⊆ C) (hRC : R ⊆ C) (hFR : Disjoint F R)
    (d : DanglingR G' F R) (f' : V) (hf'F : f' ∈ F) (hne : d.f ≠ f') : EdgeDetour G' F R where
  u := d.f
  huF := d.hfF
  v := f'
  hvF := hf'F
  hne := hne
  walk := d.walk.concat (hC_cl (hRC d.hrR) (hFC hf'F)
    (fun h ↦ Finset.disjoint_right.mp hFR d.hrR (h ▸ hf'F)))
  isPath := d.isPath.concat (fun hmem ↦ Finset.disjoint_right.mp hFR (by
    rw [← List.cons_head_tail (Walk.support_ne_nil d.walk), Walk.head_support, List.mem_cons]
      at hmem
    exact hmem.elim (fun h ↦ (hne h.symm).elim) (d.tail_mem_R f')) hf'F) _
  int_mem_R x hx := d.tail_mem_R x (by
    simpa [Walk.support_concat, List.tail_append_of_ne_nil (Walk.support_ne_nil _),
      List.dropLast_append_of_ne_nil] using hx)
  int_nonempty := by
    simpa [Walk.support_concat, List.tail_append_of_ne_nil (Walk.support_ne_nil _),
      List.dropLast_append_of_ne_nil] using d.tail_nonempty

/-- Splits off an initial dangling `R`-segment before the first vertex outside `R`. -/
lemma splitPrefixR {V : Type*} [DecidableEq V] {G' : SimpleGraph V}
    {F R : Finset V} (hadj_R : ∀ x ∈ R, ∀ y : V, G'.Adj x y → y ∈ F ∪ R)
    {a b : V} (q : G'.Walk a b) (hq : q.IsPath) (hex : ∃ x ∈ q.support, x ∉ R) :
    ∃ (f₁ : V) (_ : f₁ ∉ R) (q_mid : G'.Walk f₁ b) (d_opt : Option (DanglingR G' F R)),
      q_mid.IsPath ∧ q_mid.length + d_opt.toList.length ≤ q.length ∧
      (∀ x ∈ q_mid.support, x ∈ q.support) ∧ (∀ e ∈ q_mid.edges, e ∈ q.edges) ∧
      (∀ d ∈ d_opt.toList, d.f = f₁ ∧ d.r = a ∧
        (∀ x ∈ d.walk.support.tail, x ∈ q.support) ∧ (∀ e ∈ d.walk.edges, e ∈ q.edges) ∧
        (∀ x ∈ q.support, x ∈ q_mid.support ∨ x ∈ d.walk.support.tail) ∧
        (∀ e ∈ q.edges, e ∈ q_mid.edges ∨ e ∈ d.walk.edges) ∧
        q_mid.support.Disjoint d.walk.support.tail) ∧
      (d_opt = none → a = f₁ ∧ (∀ x ∈ q.support, x ∈ q_mid.support) ∧
        (∀ e ∈ q.edges, e ∈ q_mid.edges)) := by
  induction q with
  | nil =>
    obtain ⟨x, hx, hxR⟩ := hex; simp only [Walk.support_nil, List.mem_singleton] at hx; subst hx
    exact ⟨_, hxR, .nil, none, .nil, by simp, fun _ h ↦ h, fun _ h ↦ h,
      by simp, fun _ ↦ ⟨rfl, fun _ h ↦ h, fun _ h ↦ h⟩⟩
  | @cons a c' _ hadj q' ih =>
    by_cases haR : a ∈ R
    · have hex' : ∃ x ∈ q'.support, x ∉ R := by
        obtain ⟨x, hx, hxR⟩ := hex; rw [Walk.support_cons, List.mem_cons] at hx
        exact hx.elim (fun h ↦ (hxR (h ▸ haR)).elim) (fun hx' ↦ ⟨x, hx', hxR⟩)
      obtain ⟨f₁, hf₁R, q_mid, d_opt, hq_mid, hlen, hsupp_sub, hedge_sub, hd_spec, hnone_spec⟩ :=
        ih hq.of_cons hex'
      have ha_not_q' : a ∉ q'.support := fun h ↦ by rw [Walk.cons_isPath_iff] at hq; exact hq.2 h
      cases d_opt with
      | none =>
        obtain ⟨hf₁_eq, hq'_supp, hq'_edge⟩ := hnone_spec rfl; subst hf₁_eq
        have hf₁F : c' ∈ F := (Finset.mem_union.mp (hadj_R a haR c' hadj)).resolve_right hf₁R
        let w_pre : G'.Walk c' a := Walk.cons hadj.symm .nil
        have hw_path : w_pre.IsPath := (Walk.cons_isPath_iff _ _).mpr ⟨.nil, fun h ↦ ha_not_q' (by
          simp only [Walk.support_nil, List.mem_singleton] at h; exact h ▸ q'.start_mem_support)⟩
        let d : DanglingR G' F R := ⟨c', hf₁F, a, haR, w_pre, hw_path, fun x hx ↦ by
          simp only [w_pre, Walk.support_cons, Walk.support_nil, List.tail_cons,
            List.mem_singleton] at hx; exact hx ▸ haR, by simp [w_pre]⟩
        refine ⟨c', hf₁R, q_mid, some d, hq_mid, by simp [Walk.length_cons]; omega,
          fun x hx ↦ List.mem_cons_of_mem _ (hsupp_sub x hx),
          fun e he ↦ List.mem_cons_of_mem _ (hedge_sub e he), ?_, by simp⟩
        intro d' hd'; simp only [Option.toList_some, List.mem_singleton] at hd'; subst hd'
        refine ⟨rfl, rfl, fun x hx ↦ ?_, fun e he ↦ ?_, fun x hx ↦ ?_, fun e he ↦ ?_, ?_⟩
        · simp only [d, w_pre, Walk.support_cons, Walk.support_nil, List.tail_cons,
            List.mem_singleton] at hx; rw [hx]; exact List.mem_cons_self
        · simp only [d, w_pre, Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
          rw [he, Sym2.eq_swap]; exact List.mem_cons_self
        · rw [Walk.support_cons, List.mem_cons] at hx
          exact hx.elim (fun h ↦ .inr (by simp [d, w_pre, h])) (fun hx' ↦ .inl (hq'_supp x hx'))
        · rw [Walk.edges_cons, List.mem_cons] at he
          exact he.elim (fun h ↦ .inr (by simp [d, w_pre, h, Sym2.eq_swap]))
            (fun he' ↦ .inl (hq'_edge e he'))
        · rw [List.disjoint_right]; intro x hx
          simp only [d, w_pre, Walk.support_cons, Walk.support_nil, List.tail_cons,
            List.mem_singleton] at hx; subst hx; exact fun h ↦ ha_not_q' (hsupp_sub _ h)
      | some d₀ =>
        obtain ⟨rfl, rfl, hd₀_supp, hd₀_edge, hq'_supp, hq'_edge, hdisj₀⟩ := hd_spec d₀ (by simp)
        let w_pre : G'.Walk d₀.f a := d₀.walk.concat hadj.symm
        have ha_not_d₀ : a ∉ d₀.walk.support := fun h ↦ ha_not_q' (by
          rw [← List.cons_head_tail (Walk.support_ne_nil d₀.walk), Walk.head_support,
            List.mem_cons] at h
          exact h.elim (fun h' ↦ h' ▸ hsupp_sub d₀.f q_mid.start_mem_support) (hd₀_supp a))
        let d : DanglingR G' F R := ⟨d₀.f, d₀.hfF, a, haR, w_pre, d₀.isPath.concat ha_not_d₀ _,
          fun x hx ↦ by
            rw [Walk.support_concat, List.tail_append_of_ne_nil (Walk.support_ne_nil _),
              List.mem_append, List.mem_singleton] at hx
            exact hx.elim (d₀.tail_mem_R x) (fun h ↦ h ▸ haR),
          by rw [Walk.support_concat, List.tail_append_of_ne_nil (Walk.support_ne_nil _)]; simp⟩
        refine ⟨d₀.f, hf₁R, q_mid, some d, hq_mid, by simp [Walk.length_cons] at hlen ⊢; omega,
          fun x hx ↦ List.mem_cons_of_mem _ (hsupp_sub x hx),
          fun e he ↦ List.mem_cons_of_mem _ (hedge_sub e he), ?_, by simp⟩
        intro d' hd'; simp only [Option.toList_some, List.mem_singleton] at hd'; subst hd'
        refine ⟨rfl, rfl, fun x hx ↦ ?_, fun e he ↦ ?_, fun x hx ↦ ?_, fun e he ↦ ?_, ?_⟩
        · rw [Walk.support_concat, List.tail_append_of_ne_nil (Walk.support_ne_nil _),
            List.mem_append, List.mem_singleton] at hx
          exact hx.elim (fun htl ↦ List.mem_cons_of_mem _ (hd₀_supp x htl))
            (fun h ↦ h ▸ List.mem_cons_self)
        · rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at he
          exact he.elim (fun he' ↦ List.mem_cons_of_mem _ (hd₀_edge e he'))
            (fun h ↦ by rw [h, Sym2.eq_swap]; exact List.mem_cons_self)
        · rw [Walk.support_cons, List.mem_cons] at hx
          exact hx.elim (fun h ↦ .inr (by simp [d, w_pre, Walk.support_concat, h]))
            fun hx' ↦ (hq'_supp x hx').imp_right fun ht ↦ by
              rw [Walk.support_concat, List.tail_append_of_ne_nil (Walk.support_ne_nil _),
                List.mem_append]; exact .inl ht
        · rw [Walk.edges_cons, List.mem_cons] at he
          exact he.elim (fun h ↦ .inr (by simp [d, w_pre, Walk.edges_concat, Sym2.eq_swap, h]))
            fun he' ↦ (hq'_edge e he').imp_right fun ht ↦ by
              rw [Walk.edges_concat, List.concat_eq_append, List.mem_append]; exact .inl ht
        · rw [List.disjoint_right]; intro x hx
          rw [Walk.support_concat, List.tail_append_of_ne_nil (Walk.support_ne_nil _),
            List.mem_append, List.mem_singleton] at hx
          exact hx.elim (fun htl ↦ List.disjoint_right.mp hdisj₀ htl)
            (fun h h' ↦ ha_not_q' (hsupp_sub d.r (h ▸ h')))
    · exact ⟨a, haR, Walk.cons hadj q', none, hq, by simp, fun _ h ↦ h, fun _ h ↦ h,
        by simp, fun _ ↦ ⟨rfl, fun _ h ↦ h, fun _ h ↦ h⟩⟩

/-- Splits off a terminal dangling `R`-segment after the last vertex outside `R`. -/
lemma splitSuffixR {V : Type*} [DecidableEq V] {G' : SimpleGraph V}
    {F R : Finset V} (hadj_R : ∀ x ∈ R, ∀ y : V, G'.Adj x y → y ∈ F ∪ R)
    {a b : V} (q : G'.Walk a b) (hq : q.IsPath) (ha : a ∉ R) :
    ∃ (f₂ : V) (_ : f₂ ∉ R) (q_core : G'.Walk a f₂) (d_opt : Option (DanglingR G' F R)),
      q_core.IsPath ∧ q_core.length + d_opt.toList.length ≤ q.length ∧
      (∀ x ∈ q_core.support, x ∈ q.support) ∧ (∀ e ∈ q_core.edges, e ∈ q.edges) ∧
      (∀ d ∈ d_opt.toList, d.f = f₂ ∧ d.r = b ∧
        (∀ x ∈ d.walk.support.tail, x ∈ q.support) ∧ (∀ e ∈ d.walk.edges, e ∈ q.edges) ∧
        (∀ x ∈ q.support, x ∈ q_core.support ∨ x ∈ d.walk.support.tail) ∧
        (∀ e ∈ q.edges, e ∈ q_core.edges ∨ e ∈ d.walk.edges) ∧
        q_core.support.Disjoint d.walk.support.tail) ∧
      (d_opt = none → b = f₂ ∧ (∀ x ∈ q.support, x ∈ q_core.support) ∧
        (∀ e ∈ q.edges, e ∈ q_core.edges)) := by
  have hex : ∃ x ∈ q.reverse.support, x ∉ R :=
    ⟨a, by rw [Walk.support_reverse, List.mem_reverse]; exact q.start_mem_support, ha⟩
  obtain ⟨f₂, hf₂R, q_mid, d_opt, hq_mid, hlen, hsupp_sub, hedge_sub, hd_spec, hnone_spec⟩ :=
    splitPrefixR hadj_R q.reverse hq.reverse hex
  refine ⟨f₂, hf₂R, q_mid.reverse, d_opt, hq_mid.reverse, by simpa using hlen,
    fun x hx ↦ by
      simpa [Walk.support_reverse] using hsupp_sub x (by simpa [Walk.support_reverse] using hx),
    fun e he ↦ by
      simpa [Walk.edges_reverse] using hedge_sub e (by simpa [Walk.edges_reverse] using he),
    fun d hd ↦ ?_, fun hnone ↦ ?_⟩
  · obtain ⟨hf, hr, hds, hde, hqs, hqe, hdisj⟩ := hd_spec d hd
    refine ⟨hf, hr, fun x hx ↦ by simpa [Walk.support_reverse] using hds x hx,
      fun e he ↦ by simpa [Walk.edges_reverse] using hde e he,
      fun x hx ↦ by
        simpa [Walk.support_reverse] using hqs x (by simpa [Walk.support_reverse] using hx),
      fun e he ↦ by
        simpa [Walk.edges_reverse] using hqe e (by simpa [Walk.edges_reverse] using he),
      by simpa [Walk.support_reverse] using hdisj⟩
  · obtain ⟨hb, hqs, hqe⟩ := hnone_spec hnone; exact ⟨hb, fun x hx ↦ by
        simpa [Walk.support_reverse] using hqs x (by simpa [Walk.support_reverse] using hx),
      fun e he ↦ by
        simpa [Walk.edges_reverse] using hqe e (by simpa [Walk.edges_reverse] using he)⟩

/-- Replaces maximal `R`-interior segments of an `FH`-to-`FH` path by virtual `F`-edges. -/
lemma contractCore {V : Type*} [DecidableEq V] {G' : SimpleGraph V}
    {F R FH : Finset V} (hF_FH : F ⊆ FH) (hR_iff : ∀ x : V, x ∈ R ↔ x ∉ FH)
    (hadj_R : ∀ x ∈ R, ∀ y : V, G'.Adj x y → y ∈ F ∪ R)
    (hFH_R_F : ∀ x ∈ FH, ∀ y ∈ R, G'.Adj x y → x ∈ F)
    (hF_univ : ∀ u ∈ F, ∀ w : V, w ≠ u → G'.Adj u w)
    {a b : V} (q : G'.Walk a b) (hq : q.IsPath) (ha : a ∈ FH) (hb : b ∈ FH) :
    ∃ (p_fh : (G'.induce (FH : Set V)).Walk ⟨a, ha⟩ ⟨b, hb⟩) (dets : List (EdgeDetour G' F R)),
      p_fh.IsPath ∧ p_fh.length ≤ q.length ∧
      (∀ x ∈ p_fh.support.map Subtype.val, x ∈ q.support) ∧
      (∀ d ∈ dets, ∀ x ∈ d.walk.support.tail.dropLast, x ∈ q.support) ∧
      (∀ x ∈ q.support,
        x ∈ p_fh.support.map Subtype.val ∨ ∃ d ∈ dets, x ∈ d.walk.support.tail.dropLast) ∧
      (∀ d ∈ dets, s(⟨d.u, hF_FH d.huF⟩, ⟨d.v, hF_FH d.hvF⟩) ∈ p_fh.edges) ∧
      (∀ d ∈ dets, ∀ e ∈ d.walk.edges, e ∈ q.edges) ∧
      (∀ e ∈ q.edges, e ∈ p_fh.edges.map (Sym2.map Subtype.val) ∨ ∃ d ∈ dets, e ∈ d.walk.edges) ∧
      dets.Pairwise (fun d₁ d₂ ↦ s(d₁.u, d₁.v) ≠ s(d₂.u, d₂.v)) ∧
      dets.Pairwise (fun d₁ d₂ ↦
        d₁.walk.support.tail.dropLast.Disjoint d₂.walk.support.tail.dropLast) := by
  suffices hstrong : ∀ (m : ℕ) {a b : V} (q : G'.Walk a b),
      q.length = m → q.IsPath → ∀ (ha : a ∈ FH) (hb : b ∈ FH),
      ∃ (p_fh : (G'.induce (FH : Set V)).Walk ⟨a, ha⟩ ⟨b, hb⟩) (dets : List (EdgeDetour G' F R)),
        p_fh.IsPath ∧ p_fh.length ≤ q.length ∧
        (∀ x ∈ p_fh.support.map Subtype.val, x ∈ q.support) ∧
        (∀ d ∈ dets, ∀ x ∈ d.walk.support.tail.dropLast, x ∈ q.support) ∧
        (∀ x ∈ q.support,
          x ∈ p_fh.support.map Subtype.val ∨ ∃ d ∈ dets, x ∈ d.walk.support.tail.dropLast) ∧
        (∀ d ∈ dets, s(⟨d.u, hF_FH d.huF⟩, ⟨d.v, hF_FH d.hvF⟩) ∈ p_fh.edges) ∧
        (∀ d ∈ dets, ∀ e ∈ d.walk.edges, e ∈ q.edges) ∧
        (∀ e ∈ q.edges, e ∈ p_fh.edges.map (Sym2.map Subtype.val) ∨ ∃ d ∈ dets, e ∈ d.walk.edges) ∧
        dets.Pairwise (fun d₁ d₂ ↦ s(d₁.u, d₁.v) ≠ s(d₂.u, d₂.v)) ∧
        dets.Pairwise (fun d₁ d₂ ↦
          d₁.walk.support.tail.dropLast.Disjoint d₂.walk.support.tail.dropLast) from
    hstrong q.length q rfl hq ha hb
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a b q hlen hq ha hb; cases q with
    | nil =>
      exact ⟨.nil, [], .nil, by simp, fun _ h ↦ h, by simp, fun _ h ↦ .inl h,
        by simp, by simp, by simp, .nil, .nil⟩
    | cons hadj q₁ =>
      rename_i c; have hq₁ : q₁.IsPath := hq.of_cons
      have ha_not_q₁ : a ∉ q₁.support := fun h ↦ by rw [Walk.cons_isPath_iff] at hq; exact hq.2 h
      by_cases hc : c ∈ FH
      · obtain ⟨p_fh₁, dets, hp₁, hlen₁, hsupp₁, hdet_supp₁, hcov_supp₁, hdet_edge₁,
          hdet_qedge₁, hcov_edge₁, hnd₁, hpw₁⟩ :=
          ih q₁.length (by simp [Walk.length_cons] at hlen; omega) q₁ rfl hq₁ hc hb
        let p_fh : (G'.induce (FH : Set V)).Walk ⟨a, ha⟩ ⟨b, hb⟩ :=
          Walk.cons ((comap_adj (u := (⟨a, ha⟩ : ↥(FH : Set V)))
            (v := (⟨c, hc⟩ : ↥(FH : Set V)))).mpr hadj) p_fh₁
        have hp_path : p_fh.IsPath := (Walk.cons_isPath_iff _ _).mpr ⟨hp₁, fun hmem ↦
          ha_not_q₁ (hsupp₁ a (List.mem_map.mpr ⟨⟨a, ha⟩, hmem, rfl⟩))⟩
        refine ⟨p_fh, dets, hp_path, by simp [p_fh, Walk.length_cons]; omega,
          fun x hx ↦ ?_, fun d hd x hx ↦ List.mem_cons_of_mem _ (hdet_supp₁ d hd x hx),
          fun x hx ↦ ?_, fun d hd ↦ List.mem_cons_of_mem _ (hdet_edge₁ d hd),
          fun d hd e he ↦ List.mem_cons_of_mem _ (hdet_qedge₁ d hd e he),
          fun e he ↦ ?_, hnd₁, hpw₁⟩
        · dsimp only [p_fh] at hx; rw [Walk.support_cons, List.map_cons, List.mem_cons] at hx
          exact hx.elim (fun h ↦ h ▸ List.mem_cons_self)
            (fun hx' ↦ List.mem_cons_of_mem _ (hsupp₁ x hx'))
        · rw [Walk.support_cons, List.mem_cons] at hx
          exact hx.elim (fun h ↦ .inl (by simp [p_fh, h]))
            fun hx' ↦ (hcov_supp₁ x hx').imp_left fun h1 ↦ by
              dsimp only [p_fh]; rw [Walk.support_cons, List.map_cons, List.mem_cons]
              exact .inr h1
        · rw [Walk.edges_cons, List.mem_cons] at he
          exact he.elim (fun h ↦ .inl (by simp [p_fh, h]))
            fun he' ↦ (hcov_edge₁ e he').imp_left fun h1 ↦ by
              dsimp only [p_fh]; rw [Walk.edges_cons, List.map_cons, List.mem_cons]; exact .inr h1
      · have hcR : c ∈ R := (hR_iff c).mpr hc; have hex : ∃ x ∈ q₁.support, x ∉ R :=
          ⟨b, q₁.end_mem_support, fun hbR ↦ ((hR_iff b).mp hbR) hb⟩
        obtain ⟨f', hf'R, q₂, d_opt, hq₂, hlen₂, hsupp₂_sub, hedge₂_sub, hd_spec, hnone_spec⟩ :=
          splitPrefixR hadj_R q₁ hq₁ hex
        cases d_opt with
        | none => obtain ⟨rfl, _, _⟩ := hnone_spec rfl; exact (hf'R hcR).elim
        | some d₀ =>
          obtain ⟨rfl, rfl, hd₀_supp, hd₀_edge, hq₁_supp, hq₁_edge, hdisj_q₂_d₀⟩ :=
            hd_spec d₀ (by simp)
          have hf'FH : d₀.f ∈ FH := hF_FH d₀.hfF; have haF : a ∈ F := hFH_R_F a ha d₀.r hcR hadj
          let w_det : G'.Walk a d₀.f := Walk.cons hadj d₀.walk.reverse
          have ha_not_d₀ : a ∉ d₀.walk.support := fun h ↦ ha_not_q₁ (by
            rw [← List.cons_head_tail (Walk.support_ne_nil d₀.walk), Walk.head_support,
              List.mem_cons] at h
            exact h.elim (fun h' ↦ h' ▸ hsupp₂_sub d₀.f q₂.start_mem_support) (hd₀_supp a))
          have hne_af' : a ≠ d₀.f := fun h ↦ ha_not_d₀ (h ▸ d₀.walk.start_mem_support)
          have hw_det_int : w_det.support.tail.dropLast = d₀.walk.support.tail.reverse := by
            simp only [w_det, Walk.support_cons, List.tail_cons, Walk.support_reverse]
            conv_lhs =>
              rw [← List.cons_head_tail (Walk.support_ne_nil d₀.walk), Walk.head_support d₀.walk,
                List.reverse_cons, List.dropLast_concat]
          let det : EdgeDetour G' F R := ⟨a, haF, d₀.f, d₀.hfF, hne_af', w_det,
            (Walk.cons_isPath_iff _ _).mpr
              ⟨d₀.isPath.reverse, by simpa [Walk.support_reverse] using ha_not_d₀⟩,
            fun x hx ↦ d₀.tail_mem_R x (by rwa [hw_det_int, List.mem_reverse] at hx),
            fun h ↦ d₀.tail_nonempty (by rwa [hw_det_int, List.reverse_eq_nil_iff] at h)⟩
          obtain ⟨p_fh₂, dets₂, hp₂, hlen₂_fh, hsupp₂, hdet_supp₂, hcov_supp₂, hdet_edge₂,
            hdet_qedge₂, hcov_edge₂, hnd₂, hpw₂⟩ :=
            ih q₂.length (by simp [Walk.length_cons] at hlen hlen₂; omega) q₂ rfl hq₂ hf'FH hb
          let p_fh : (G'.induce (FH : Set V)).Walk ⟨a, ha⟩ ⟨b, hb⟩ :=
            Walk.cons ((comap_adj (u := (⟨a, ha⟩ : ↥(FH : Set V)))
              (v := (⟨d₀.f, hf'FH⟩ : ↥(FH : Set V)))).mpr
              (hF_univ a haF d₀.f hne_af'.symm)) p_fh₂
          have hp_path : p_fh.IsPath := (Walk.cons_isPath_iff _ _).mpr ⟨hp₂, fun hmem ↦
            ha_not_q₁ (hsupp₂_sub a (hsupp₂ a (List.mem_map.mpr ⟨⟨a, ha⟩, hmem, rfl⟩)))⟩
          refine ⟨p_fh, det :: dets₂, hp_path, by simp [p_fh, Walk.length_cons] at hlen₂ ⊢; omega,
            fun x hx ↦ ?_, fun d hd x hx ↦ ?_, fun x hx ↦ ?_, fun d hd ↦ ?_,
            fun d hd e he ↦ ?_, fun e he ↦ ?_,
            .cons (fun d₂ hd₂ heq ↦ ?_) hnd₂, .cons (fun d₂ hd₂ ↦ ?_) hpw₂⟩
          · dsimp only [p_fh] at hx; rw [Walk.support_cons, List.map_cons, List.mem_cons] at hx
            exact hx.elim (fun h ↦ h ▸ List.mem_cons_self)
              (fun hx' ↦ List.mem_cons_of_mem _ (hsupp₂_sub x (hsupp₂ x hx')))
          · rcases List.mem_cons.mp hd with rfl | hd'
            · rw [hw_det_int, List.mem_reverse] at hx
              exact List.mem_cons_of_mem _ (hd₀_supp x hx)
            · exact List.mem_cons_of_mem _ (hsupp₂_sub x (hdet_supp₂ d hd' x hx))
          · rw [Walk.support_cons, List.mem_cons] at hx; rcases hx with rfl | hx'
            · exact .inl (by simp [p_fh])
            · rcases hq₁_supp x hx' with hm | ht
              · exact (hcov_supp₂ x hm).imp (fun h1 ↦ by
                  change x ∈ List.map Subtype.val
                    (Walk.cons (comap_adj.mpr (hF_univ a haF d₀.f hne_af'.symm)) p_fh₂).support
                  rw [Walk.support_cons, List.map_cons, List.mem_cons]
                  exact .inr h1) (fun ⟨d, hd, h2⟩ ↦ ⟨d, List.mem_cons_of_mem _ hd, h2⟩)
              · exact .inr ⟨det, List.mem_cons_self, by rwa [hw_det_int, List.mem_reverse]⟩
          · rcases List.mem_cons.mp hd with rfl | hd'
            · change s(⟨a, hF_FH haF⟩, ⟨d₀.f, hF_FH d₀.hfF⟩) ∈
                (Walk.cons (comap_adj.mpr (hF_univ a haF d₀.f hne_af'.symm)) p_fh₂).edges
              rw [Walk.edges_cons, List.mem_cons]; exact .inl rfl
            · exact List.mem_cons_of_mem _ (hdet_edge₂ d hd')
          · rw [Walk.edges_cons, List.mem_cons]; rcases List.mem_cons.mp hd with rfl | hd'
            · simp only [det, w_det, Walk.edges_cons, Walk.edges_reverse, List.mem_cons,
                List.mem_reverse] at he
              exact he.imp (fun h ↦ h) (hd₀_edge e)
            · exact .inr (hedge₂_sub e (hdet_qedge₂ d hd' e he))
          · rw [Walk.edges_cons, List.mem_cons] at he; rcases he with rfl | he'
            · exact .inr ⟨det, List.mem_cons_self, by simp [det, w_det]⟩
            · rcases hq₁_edge e he' with hm | ht
              · exact (hcov_edge₂ e hm).imp (fun h1 ↦ by
                  change e ∈ List.map (Sym2.map Subtype.val)
                    (Walk.cons (comap_adj.mpr (hF_univ a haF d₀.f hne_af'.symm)) p_fh₂).edges
                  rw [Walk.edges_cons, List.map_cons, List.mem_cons]; exact .inr h1)
                  (fun ⟨d, hd, h2⟩ ↦ ⟨d, List.mem_cons_of_mem _ hd, h2⟩)
              · exact .inr ⟨det, List.mem_cons_self,
                  by simp [det, w_det, Walk.edges_cons, Walk.edges_reverse, ht]⟩
          · have he2 := hdet_edge₂ d₂ hd₂; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact ha_not_q₁ (hsupp₂_sub a (hsupp₂ a (List.mem_map.mpr ⟨⟨d₂.u, hF_FH d₂.huF⟩,
                Walk.fst_mem_support_of_mem_edges p_fh₂ he2, h1.symm⟩)))
            · exact ha_not_q₁ (hsupp₂_sub a (hsupp₂ a (List.mem_map.mpr ⟨⟨d₂.v, hF_FH d₂.hvF⟩,
                Walk.snd_mem_support_of_mem_edges p_fh₂ he2, h1.symm⟩)))
          · rw [List.disjoint_left]; intro x hx1 hx2; rw [hw_det_int, List.mem_reverse] at hx1
            exact List.disjoint_left.mp hdisj_q₂_d₀ (hdet_supp₂ d₂ hd₂ x hx2) hx1

/-- Appending two vertex-disjoint paths (sharing only their join vertex) yields a path. -/
lemma isPath_append_of_disjoint {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p₁ : G.Walk u v} {p₂ : G.Walk v w} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hdisj : p₁.support.dropLast.Disjoint p₂.support) : (p₁.append p₂).IsPath := by
  induction p₁ with
  | nil => exact hp₂
  | cons hadj p₁' ih =>
    rw [Walk.cons_append, Walk.cons_isPath_iff]
    rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _),
      List.disjoint_cons_left] at hdisj
    refine ⟨ih hp₁.of_cons hp₂ hdisj.2, fun hmem ↦ ?_⟩; rw [Walk.mem_support_append_iff] at hmem
    exact hmem.elim (fun h1 ↦ by rw [Walk.cons_isPath_iff] at hp₁; exact hp₁.2 h1) hdisj.1

/-- Removing the endpoint from the support of a non-trivial path preserves its prefix vertices. -/
lemma walk_support_dropLast_eq {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (hne : w.support.tail ≠ []) :
    w.support.dropLast = u :: w.support.tail.dropLast := by
  have hcons := List.cons_head_tail (Walk.support_ne_nil w); rw [Walk.head_support w] at hcons
  conv_lhs => rw [← hcons]
  cases htl : w.support.tail with | nil => exact (hne htl).elim | cons _ _ => simp

/-- Splices a single `EdgeDetour` into a walk containing its virtual `F`-edge. -/
lemma spliceDetour_aux {V : Type*} {G' : SimpleGraph V}
    {F R : Finset V} {u v : V} (p : G'.Walk u v) (hp : p.IsPath)
    (d : EdgeDetour G' F R) (hs : s(d.u, d.v) ∈ p.edges)
    (hdisj : p.support.Disjoint d.walk.support.tail.dropLast) : ∃ p' : G'.Walk u v, p'.IsPath ∧
      (∀ x ∈ p'.support, x ∈ p.support ∨ x ∈ d.walk.support.tail.dropLast) ∧
      (∀ x ∈ p.support, x ∈ p'.support) ∧
      (∀ x ∈ d.walk.support.tail.dropLast, x ∈ p'.support) ∧
      (∀ e ∈ p.edges, e ≠ s(d.u, d.v) → e ∈ p'.edges) ∧
      (∀ e ∈ d.walk.edges, e ∈ p'.edges) := by
  classical
  induction p with
  | nil => simp at hs
  | cons hadj q ih =>
    rename_i a c b; have hq : q.IsPath := hp.of_cons
    have ha_not_q : a ∉ q.support := fun h ↦ by rw [Walk.cons_isPath_iff] at hp; exact hp.2 h
    rw [Walk.edges_cons, List.mem_cons] at hs; by_cases heq : s(a, c) = s(d.u, d.v)
    · have splice_dir : ∀ (d₀ : EdgeDetour G' F R) (hdu : a = d₀.u) (hdv : c = d₀.v),
          (∀ x ∈ d₀.walk.support.tail.dropLast, x ∈ d.walk.support.tail.dropLast) →
          (∀ x ∈ d.walk.support.tail.dropLast, x ∈ d₀.walk.support.tail.dropLast) →
          (∀ e ∈ d.walk.edges, e ∈ d₀.walk.edges) →
          ∃ (p' : G'.Walk a b), p'.IsPath ∧
            (∀ x ∈ p'.support, x ∈ (Walk.cons hadj q).support ∨
              x ∈ d.walk.support.tail.dropLast) ∧
            (∀ x ∈ (Walk.cons hadj q).support, x ∈ p'.support) ∧
            (∀ x ∈ d.walk.support.tail.dropLast, x ∈ p'.support) ∧
            (∀ e ∈ (Walk.cons hadj q).edges, e ≠ s(d.u, d.v) → e ∈ p'.edges) ∧
            ∀ e ∈ d.walk.edges, e ∈ p'.edges := by
        intro d₀ hdu hdv hsub1 hsub2 hedges_sub; subst hdu hdv
        let p' : G'.Walk d₀.u b := d₀.walk.append q
        have hne' : d₀.walk.support.tail ≠ [] := fun hnil ↦ d₀.int_nonempty (by simp [hnil])
        have hdisj_dq : d₀.walk.support.dropLast.Disjoint q.support := by
          rw [walk_support_dropLast_eq d₀.walk hne', List.disjoint_cons_left]
          exact ⟨ha_not_q, List.disjoint_left.mpr fun x hx1 hx2 ↦
            List.disjoint_left.mp hdisj (List.mem_cons_of_mem _ hx2) (hsub1 x hx1)⟩
        refine ⟨p', isPath_append_of_disjoint d₀.isPath hq hdisj_dq,
          fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun e he hne ↦ ?_, fun e he ↦ ?_⟩
        · rw [Walk.mem_support_append_iff] at hx; rcases hx with h1 | h2
          · rw [← List.cons_head_tail (Walk.support_ne_nil d₀.walk), Walk.head_support,
              List.mem_cons] at h1
            rcases h1 with rfl | htl
            · exact .inl List.mem_cons_self
            · by_cases hxv : x = d₀.v
              · exact .inl (hxv.symm ▸ List.mem_cons_of_mem _ q.start_mem_support)
              · refine .inr (hsub1 x (List.mem_dropLast_of_mem_of_ne_getLast htl ?_))
                have hcons_eq : (d₀.walk.support.head (Walk.support_ne_nil d₀.walk) ::
                    d₀.walk.support.tail).getLast (List.cons_ne_nil _ _) =
                    d₀.walk.support.tail.getLast hne' := List.getLast_cons hne'
                simp only [List.cons_head_tail] at hcons_eq
                rw [hcons_eq.symm.trans (Walk.getLast_support d₀.walk)]; exact hxv
          · exact .inl (List.mem_cons_of_mem _ h2)
        · rw [Walk.support_cons, List.mem_cons] at hx; rw [Walk.mem_support_append_iff]
          exact hx.elim (fun h ↦ .inl (h ▸ d₀.walk.start_mem_support)) .inr
        · rw [Walk.mem_support_append_iff]
          exact .inl (List.mem_of_mem_tail (List.mem_of_mem_dropLast (hsub2 x hx)))
        · rw [Walk.edges_cons, List.mem_cons] at he
          exact he.elim (fun h ↦ (hne (h.trans heq)).elim)
            (fun he' ↦ by rw [Walk.edges_append, List.mem_append]; exact .inr he')
        · rw [Walk.edges_append, List.mem_append]; exact .inl (hedges_sub e he)
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact splice_dir d h1 h2 (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h)
      · exact splice_dir d.reverse h1 h2
          (fun x hx ↦ by simpa [EdgeDetour.reverse, Walk.support_reverse, List.tail_reverse,
            List.dropLast_reverse, List.tail_dropLast] using hx)
          (fun x hx ↦ by simpa [EdgeDetour.reverse, Walk.support_reverse, List.tail_reverse,
            List.dropLast_reverse, List.tail_dropLast] using hx)
          (fun e he ↦ by simpa [EdgeDetour.reverse, Walk.edges_reverse] using he)
    · have hsq : s(d.u, d.v) ∈ q.edges := hs.resolve_left (Ne.symm heq)
      obtain ⟨q', hq', hsupp_or, hsupp_q, hsupp_d, hedge_q, hedge_d⟩ :=
        ih hq hsq (List.disjoint_of_disjoint_cons_left hdisj)
      have ha_not_q' : a ∉ q'.support := fun h ↦ (hsupp_or a h).elim ha_not_q
        (List.disjoint_left.mp hdisj List.mem_cons_self)
      refine ⟨Walk.cons hadj q', (Walk.cons_isPath_iff hadj q').mpr ⟨hq', ha_not_q'⟩,
        fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun e he hne ↦ ?_, fun e he ↦ ?_⟩
      · rw [Walk.support_cons, List.mem_cons] at hx
        exact hx.elim (fun h ↦ .inl (h ▸ List.mem_cons_self))
          fun hx' ↦ (hsupp_or x hx').imp_left (List.mem_cons_of_mem _)
      · rw [Walk.support_cons, List.mem_cons] at hx ⊢; exact hx.imp_right (hsupp_q x)
      · rw [Walk.support_cons, List.mem_cons]; exact .inr (hsupp_d x hx)
      · rw [Walk.edges_cons, List.mem_cons] at he ⊢
        exact he.imp_right (fun he' ↦ hedge_q e he' hne)
      · rw [Walk.edges_cons, List.mem_cons]; exact .inr (hedge_d e he)

/-- Locates the virtual edge of a detour along a walk covering its interior vertices. -/
lemma exists_mem_edge_int {V : Type*} {G' : SimpleGraph V} {F R : Finset V}
    (d : EdgeDetour G' F R) {e : Sym2 V} (he : e ∈ d.walk.edges) :
    ∃ x ∈ e, x ∈ d.walk.support.tail.dropLast := by
  classical
  have hne' : d.walk.support.tail ≠ [] := fun hnil ↦ d.int_nonempty (by simp [hnil])
  have hlast : d.walk.support.tail.getLast hne' = d.v := by
    have hcons_eq : (d.walk.support.head (Walk.support_ne_nil d.walk) ::
        d.walk.support.tail).getLast (List.cons_ne_nil _ _) =
        d.walk.support.tail.getLast hne' := List.getLast_cons hne'
    simp only [List.cons_head_tail] at hcons_eq
    exact hcons_eq.symm.trans (Walk.getLast_support d.walk)
  have hnot_uv : s(d.u, d.v) ∉ d.walk.edges := fun hmem ↦ by
    have hsnd := d.isPath.eq_snd_of_mem_edges hmem
    have hpos : 0 < d.walk.length := by rw [← Walk.length_edges]; exact List.length_pos_of_mem he
    have hlen1 := d.isPath.getVert_injOn (by omega : 1 ≤ d.walk.length) (le_refl d.walk.length)
      (by simpa [Walk.snd] using hsnd.symm.trans (Walk.getVert_length d.walk).symm)
    have hsupp_len : d.walk.support.length = 2 := by rw [Walk.length_support]; omega
    exact d.int_nonempty
      (List.eq_nil_of_length_eq_zero (by rw [List.length_dropLast, List.length_tail, hsupp_len]))
  induction e using Sym2.ind with
  | h a b =>
    have hab : a ≠ b := G'.ne_of_adj (d.walk.edges_subset_edgeSet he)
    have classify : ∀ x ∈ d.walk.support,
        x = d.u ∨ x = d.v ∨ x ∈ d.walk.support.tail.dropLast := by
      intro x hx; rw [← List.cons_head_tail (Walk.support_ne_nil d.walk), Walk.head_support,
        List.mem_cons] at hx
      exact hx.elim (fun h ↦ .inl h) fun htl ↦
        if hxv : x = d.v then .inr (.inl hxv) else
          .inr (.inr (List.mem_dropLast_of_mem_of_ne_getLast htl
            fun h ↦ hxv (h.trans hlast)))
    rcases classify a (Walk.fst_mem_support_of_mem_edges d.walk he) with rfl | rfl | ha_int
    · rcases classify b (Walk.snd_mem_support_of_mem_edges d.walk he) with rfl | rfl | hb_int
      · exact (hab rfl).elim
      · exact (hnot_uv he).elim
      · exact ⟨b, Sym2.mem_mk_right _ _, hb_int⟩
    · rcases classify b (Walk.snd_mem_support_of_mem_edges d.walk he) with rfl | rfl | hb_int
      · exact (hnot_uv (Sym2.eq_swap ▸ he)).elim
      · exact (hab rfl).elim
      · exact ⟨b, Sym2.mem_mk_right _ _, hb_int⟩
    · exact ⟨a, Sym2.mem_mk_left _ _, ha_int⟩

/-- Iteratively splices a pairwise-disjoint list of `EdgeDetour`s into a walk in `FH`. -/
lemma spliceDetours {V : Type*} {G' : SimpleGraph V}
    {F R : Finset V} (hFR : Disjoint F R) {u v : V} (p₀ : G'.Walk u v) (hp₀ : p₀.IsPath)
    (dets : List (EdgeDetour G' F R)) (hs : ∀ d ∈ dets, s(d.u, d.v) ∈ p₀.edges)
    (hnd_edges : dets.Pairwise (fun d₁ d₂ ↦ s(d₁.u, d₁.v) ≠ s(d₂.u, d₂.v)))
    (hdisj_p₀ : ∀ d ∈ dets, p₀.support.Disjoint d.walk.support.tail.dropLast)
    (hpw_int : dets.Pairwise (fun d₁ d₂ ↦
      d₁.walk.support.tail.dropLast.Disjoint d₂.walk.support.tail.dropLast)) :
    ∃ p' : G'.Walk u v, p'.IsPath ∧
      (∀ x ∈ p'.support, x ∈ p₀.support ∨ ∃ d ∈ dets, x ∈ d.walk.support.tail.dropLast) ∧
      (∀ x ∈ p₀.support, x ∈ p'.support) ∧
      (∀ d ∈ dets, ∀ x ∈ d.walk.support.tail.dropLast, x ∈ p'.support) ∧
      (∀ e ∈ p₀.edges, (∀ d ∈ dets, e ≠ s(d.u, d.v)) → e ∈ p'.edges) ∧
      (∀ d ∈ dets, ∀ e ∈ d.walk.edges, e ∈ p'.edges) := by
  induction dets generalizing p₀ with
  | nil => exact ⟨p₀, hp₀, fun _ h ↦ .inl h, fun _ h ↦ h, by simp, fun e he _ ↦ he, by simp⟩
  | cons d ds ih =>
    rw [List.pairwise_cons] at hnd_edges hpw_int
    obtain ⟨p₁, hp₁, hsupp₁_or, hsupp₁_p₀, hsupp₁_d, hedge₁_p₀, hedge₁_d⟩ :=
      spliceDetour_aux p₀ hp₀ d (hs d List.mem_cons_self) (hdisj_p₀ d List.mem_cons_self)
    obtain ⟨p₂, hp₂, hsupp₂_or, hsupp₂_p₁, hsupp₂_ds, hedge₂_p₁, hedge₂_ds⟩ := ih p₁ hp₁
      (fun d' hd' ↦ hedge₁_p₀ _ (hs d' (List.mem_cons_of_mem _ hd')) (hnd_edges.1 d' hd').symm)
      hnd_edges.2 (fun d' hd' ↦ List.disjoint_left.mpr fun x hx1 hx2 ↦ (hsupp₁_or x hx1).elim
        (fun h1 ↦ List.disjoint_left.mp (hdisj_p₀ d' (List.mem_cons_of_mem _ hd')) h1 hx2)
        (fun h2 ↦ List.disjoint_left.mp (hpw_int.1 d' hd') h2 hx2))
      hpw_int.2
    refine ⟨p₂, hp₂, fun x hx ↦ ?_, fun x hx ↦ hsupp₂_p₁ x (hsupp₁_p₀ x hx),
      fun d' hd' x hx ↦ ?_, fun e he hne ↦ ?_, fun d' hd' e he ↦ ?_⟩
    · rcases hsupp₂_or x hx with h1 | ⟨d', hd', h2⟩
      · exact (hsupp₁_or x h1).imp_right fun h2' ↦ ⟨d, List.mem_cons_self, h2'⟩
      · exact .inr ⟨d', List.mem_cons_of_mem _ hd', h2⟩
    · rcases List.mem_cons.mp hd' with rfl | hd''
      · exact hsupp₂_p₁ x (hsupp₁_d x hx)
      · exact hsupp₂_ds d' hd'' x hx
    · exact hedge₂_p₁ e (hedge₁_p₀ e he (hne d List.mem_cons_self))
        (fun d'' hd'' ↦ hne d'' (List.mem_cons_of_mem _ hd''))
    · rcases List.mem_cons.mp hd' with heq_d | hd''
      · subst heq_d; exact hedge₂_p₁ e (hedge₁_d e he) fun d'' hd'' heq ↦ by
          obtain ⟨x, hx_e, hx_int⟩ := exists_mem_edge_int d' he; rw [heq, Sym2.mem_iff] at hx_e
          exact hx_e.elim (fun h ↦ Finset.disjoint_left.mp hFR d''.huF (h ▸ d'.int_mem_R x hx_int))
            (fun h ↦ Finset.disjoint_left.mp hFR d''.hvF (h ▸ d'.int_mem_R x hx_int))
      · exact hedge₂_ds d' hd'' e he

/-- A simple path contained entirely inside `R = C \ F`. -/
structure RPath {V : Type*} (G' : SimpleGraph V) (R : Finset V) where
  /-- Starting vertex in `R`. -/
  u : V
  huR : u ∈ R
  /-- Ending vertex in `R`. -/
  v : V
  hvR : v ∈ R
  /-- Simple walk in `G'` from `u` to `v`. -/
  walk : G'.Walk u v
  isPath : walk.IsPath
  supp_mem_R : ∀ x ∈ walk.support, x ∈ R

/-- Chains a pairwise-disjoint list of `RPath`s into a single path inside the clique `C`. -/
lemma chainRPaths {V : Type*} {G' : SimpleGraph V} {C R : Finset V}
    (hC_cl : G'.IsClique (C : Set V)) (hRC : R ⊆ C) (paths : List (RPath G' R))
    (cur : V) (hcur : cur ∈ C) (hdisj_cur : ∀ rp ∈ paths, cur ∉ rp.walk.support)
    (hpw : paths.Pairwise (fun r₁ r₂ ↦ r₁.walk.support.Disjoint r₂.walk.support)) :
    ∃ (last : V) (_ : last ∈ C) (w : G'.Walk cur last),
      w.IsPath ∧ (∀ x ∈ w.support, x = cur ∨ ∃ rp ∈ paths, x ∈ rp.walk.support) ∧
      (∀ rp ∈ paths, ∀ x ∈ rp.walk.support, x ∈ w.support) ∧
      (∀ rp ∈ paths, ∀ e ∈ rp.walk.edges, e ∈ w.edges) ∧
      (paths = [] → last = cur) ∧ (paths ≠ [] → last ∈ R) := by
  induction paths generalizing cur with
  | nil =>
    exact ⟨cur, hcur, .nil, .nil, fun _ hx ↦ .inl (by simpa using hx), by simp, by simp,
      fun _ ↦ rfl, fun h ↦ (h rfl).elim⟩
  | cons rp rs ih =>
    rw [List.pairwise_cons] at hpw
    have hcur_not_rp : cur ∉ rp.walk.support := hdisj_cur rp List.mem_cons_self
    have hcur_ne : cur ≠ rp.u := fun h ↦ hcur_not_rp (h ▸ rp.walk.start_mem_support)
    have hadj : G'.Adj cur rp.u := hC_cl hcur (hRC rp.huR) hcur_ne
    have hdisj_v : ∀ r ∈ rs, rp.v ∉ r.walk.support := fun r hr hr' ↦
      List.disjoint_right.mp (hpw.1 r hr) hr' rp.walk.end_mem_support
    obtain ⟨last, hlast, w_tail, hw_tail, hsupp_or, hsupp_rs, hedge_rs, hlast_nil, hlastR⟩ :=
      ih rp.v (hRC rp.hvR) hdisj_v hpw.2
    let w_step : G'.Walk cur rp.v := Walk.cons hadj rp.walk
    have hv_not_drop : rp.v ∉ rp.walk.support.dropLast := by
      have hnd := rp.isPath.support_nodup
      have hsplit : rp.walk.support = rp.walk.support.dropLast ++ [rp.v] := by
        conv_lhs =>
          rw [← List.dropLast_append_getLast (Walk.support_ne_nil rp.walk), Walk.getLast_support]
      rw [hsplit, List.nodup_append] at hnd
      exact fun hm ↦ hnd.2.2 rp.v hm rp.v (List.mem_singleton.mpr rfl) rfl
    have hdisj_append : w_step.support.dropLast.Disjoint w_tail.support := by
      rw [List.disjoint_left]; intro x hx1 hx2; simp only [w_step, Walk.support_cons,
        List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _), List.mem_cons] at hx1
      rcases hsupp_or x hx2 with rfl | ⟨r, hr, hxr⟩
      · exact hx1.elim (fun h ↦ hcur_not_rp (h ▸ rp.walk.end_mem_support)) hv_not_drop
      · exact hx1.elim (fun h ↦ hdisj_cur r (List.mem_cons_of_mem _ hr) (h ▸ hxr))
          (fun hx_drop ↦ List.disjoint_left.mp (hpw.1 r hr) (List.mem_of_mem_dropLast hx_drop) hxr)
    refine ⟨last, hlast, w_step.append w_tail,
      isPath_append_of_disjoint ((Walk.cons_isPath_iff _ _).mpr ⟨rp.isPath, hcur_not_rp⟩) hw_tail
        hdisj_append,
      fun x hx ↦ ?_, fun r hr x hx ↦ ?_, fun r hr e he ↦ ?_,
      fun h ↦ (List.cons_ne_nil _ _ h).elim, fun _ ↦ if hrs : rs = [] then (hlast_nil hrs) ▸ rp.hvR
        else hlastR hrs⟩
    · rw [Walk.mem_support_append_iff] at hx; rcases hx with h1 | h2
      · simp only [w_step, Walk.support_cons, List.mem_cons] at h1
        exact h1.imp (fun h ↦ h) (fun h1' ↦ ⟨rp, List.mem_cons_self, h1'⟩)
      · rcases hsupp_or x h2 with rfl | ⟨r, hr, hxr⟩
        · exact .inr ⟨rp, List.mem_cons_self, rp.walk.end_mem_support⟩
        · exact .inr ⟨r, List.mem_cons_of_mem _ hr, hxr⟩
    · rw [Walk.mem_support_append_iff]; rcases List.mem_cons.mp hr with rfl | hr'
      · left; simp only [w_step, Walk.support_cons, List.mem_cons]; exact .inr hx
      · exact .inr (hsupp_rs r hr' x hx)
    · rw [Walk.edges_append, List.mem_append]; rcases List.mem_cons.mp hr with rfl | hr'
      · left; simp only [w_step, Walk.edges_cons, List.mem_cons]; exact .inr he
      · exact .inr (hedge_rs r hr' e he)

/-- Adding an edge between disconnected degree-`≤ 1` vertices preserves `IsLinearForest`. -/
lemma isLinearForest_sup_edge_of_not_reachable {W : Type*} [Fintype W]
    {P : SimpleGraph W} [DecidableRel P.Adj] (hP : IsLinearForest P)
    {u v : W} [DecidableEq W] [DecidableRel (P ⊔ edge u v).Adj]
    (hnreach : ¬ P.Reachable u v) (hu : P.degree u ≤ 1) (hv : P.degree v ≤ 1) :
    IsLinearForest (P ⊔ edge u v) ∧ (P ⊔ edge u v).edgeSet.ncard ≤ P.edgeSet.ncard + 1 ∧
      ∀ w : W, (P ⊔ edge u v).degree w =
        P.degree w + (if w = u then 1 else 0) + (if w = v then 1 else 0) := by
  classical
  have huv : u ≠ v := fun h ↦ hnreach (h ▸ Reachable.refl u)
  have hnotadj : ¬ P.Adj u v := fun h ↦ hnreach h.reachable
  have hdeg_end : ∀ {a b : W} (Q : SimpleGraph W) [DecidableRel Q.Adj],
      a ≠ b → ¬ Q.Adj a b → (Q ⊔ edge a b).degree a = Q.degree a + 1 := by
    intro a b Q _ hab hna
    have hnbr : (Q ⊔ edge a b).neighborFinset a = insert b (Q.neighborFinset a) := by
      ext x; simp only [mem_neighborFinset, sup_adj, edge_adj, Finset.mem_insert]
      exact ⟨fun h ↦ h.elim .inr fun ⟨h1, _⟩ ↦ h1.elim (fun h1' ↦ .inl h1'.2)
        (fun h2' ↦ (hab h2'.1).elim),
        fun h ↦ h.elim
          (fun hxb ↦ hxb.symm ▸ Or.inr ⟨Or.inl ⟨trivial, rfl⟩, hab⟩)
          (fun h ↦ Or.inl h)⟩
    rw [← card_neighborFinset_eq_degree, hnbr,
      Finset.card_insert_of_notMem (by simpa [mem_neighborFinset] using hna),
      card_neighborFinset_eq_degree]
  have hdeg : ∀ w : W, (P ⊔ edge u v).degree w =
      P.degree w + (if w = u then 1 else 0) + (if w = v then 1 else 0) := by
    intro w; by_cases hwu : w = u
    · subst hwu; simp only [↓reduceIte, huv]; convert hdeg_end P huv hnotadj
    · by_cases hwv : w = v
      · subst hwv; simp only [hwu, ↓reduceIte]
        have hcongr : (P ⊔ edge u w).degree w = (P ⊔ edge w u).degree w := by
          rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]; congr 1; ext x
          simp only [mem_neighborFinset, sup_adj, edge_adj]; tauto
        rw [hcongr, hdeg_end P huv.symm (fun h ↦ hnotadj h.symm)]
      · simp only [hwu, hwv, ite_false, add_zero]
        have hnbr : (P ⊔ edge u v).neighborFinset w = P.neighborFinset w := by
          ext x; simp only [mem_neighborFinset, sup_adj, edge_adj]
          exact ⟨fun h ↦ h.elim (fun h ↦ h) fun ⟨h1, _⟩ ↦
            h1.elim (fun h2 ↦ (hwu h2.1).elim) (fun h2 ↦ (hwv h2.1).elim), .inl⟩
        rw [← card_neighborFinset_eq_degree, hnbr, card_neighborFinset_eq_degree]
  have hlf : IsLinearForest (P ⊔ edge u v) := by
    rw [isLinearForest_iff_isAcyclic_and_degree_le_two]
    refine ⟨hP.1.sup_edge_of_not_reachable hnreach, fun w ↦ ?_⟩
    have hw2 := (isLinearForest_iff_isAcyclic_and_degree_le_two P).mp hP |>.2 w; rw [hdeg w]
    by_cases h1 : w = u
    · subst h1; simp [huv]; omega
    · by_cases h2 : w = v
      · subst h2; simp [h1]; omega
      · simp [h1, h2]; omega
  have hcard : (P ⊔ edge u v).edgeSet.ncard ≤ P.edgeSet.ncard + 1 := by
    rw [edgeSet_sup]; refine (Set.ncard_union_le _ _).trans ?_
    have hedge_card : (edge u v).edgeSet.ncard ≤ 1 := by
      rw [edgeSet_edge]
      exact (Set.ncard_le_ncard (Set.sep_subset _ _) (Set.finite_singleton _)).trans (by simp)
    omega
  exact ⟨hlf, hcard, fun w ↦ by convert hdeg w⟩

/-- Sums degree deficits `2 - deg w` over a connected component of a linear forest. -/
lemma sum_two_sub_degree_component_le {W : Type*} [Fintype W]
    {P : SimpleGraph W} [DecidableRel P.Adj] (hP : IsLinearForest P)
    (F_W : Finset W) {w₁ : W} [DecidablePred (fun w ↦ P.Reachable w₁ w)]
    (hw₁ : P.degree w₁ ≤ 1) :
    ∑ w ∈ F_W.filter (fun w ↦ P.Reachable w₁ w), (2 - P.degree w) ≤ 3 := by
  classical
  let C := P.connectedComponentMk w₁; have hT := hP.1.isTree_connectedComponent C
  have hC_lf : IsLinearForest C.toSimpleGraph := by
    rw [isLinearForest_iff]; refine ⟨hT.isAcyclic, fun ⟨x, hx⟩ ↦ ?_⟩
    have hsub : Subtype.val '' C.toSimpleGraph.neighborSet ⟨x, hx⟩ ⊆ P.neighborSet x := by
      rintro _ ⟨⟨y, _⟩, hy, rfl⟩; exact hy
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hP.2 x)
  obtain ⟨a₀, b₀, q₀, hq₀⟩ := exists_isHamiltonian_walk_of_connected_isLinearForest hT.1 hC_lf
  let q₀' : (P.induce C.supp).Walk a₀ b₀ := q₀
  let p : P.Walk a₀.1 b₀.1 := q₀'.map (Embedding.induce C.supp).toHom
  have hp : p.IsPath := hq₀.isPath.map Subtype.val_injective
  have hp_supp : ∀ w : W, P.Reachable w₁ w ↔ w ∈ p.support := fun w ↦ by
    change P.Reachable w₁ w ↔ w ∈ (q₀'.map (Embedding.induce C.supp).toHom).support
    rw [Walk.support_map, List.mem_map]
    exact ⟨fun hr ↦ ⟨⟨w, (C.mem_supp_iff w).mpr (ConnectedComponent.sound hr).symm⟩,
      hq₀.mem_support _, rfl⟩, fun ⟨⟨x, hx⟩, _, hxeq⟩ ↦
      hxeq ▸ ConnectedComponent.exact ((C.mem_supp_iff x).mp hx).symm⟩
  have hint_deg : ∀ w ∈ p.support, w ≠ a₀.1 → w ≠ b₀.1 → P.degree w = 2 := by
    intro w hw hwa hwb; obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hw
    have hi0 : i ≠ 0 := fun h0 ↦ hwa (by rw [← hi_eq, h0, Walk.getVert_zero])
    have hil : i ≠ p.length := fun hl ↦ hwb (by rw [← hi_eq, hl, Walk.getVert_length])
    have hi_lt : i < p.length := Nat.lt_of_le_of_ne hi_le hil
    have hu₁ : P.Adj w (p.getVert (i - 1)) := by
      rw [← hi_eq]; have hstep := p.adj_getVert_succ (i := i - 1) (by omega)
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi0)] at hstep; exact hstep.symm
    have hu₂ : P.Adj w (p.getVert (i + 1)) := hi_eq ▸ p.adj_getVert_succ hi_lt
    have hu₁_ne : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun heq ↦ by
      have := hp.getVert_injOn (by simp; omega : i - 1 ≤ p.length)
        (by simp; omega : i + 1 ≤ p.length) heq; omega
    have hsub : ({p.getVert (i - 1), p.getVert (i + 1)} : Finset W) ⊆ P.neighborFinset w := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rw [mem_neighborFinset]
      rcases hx with rfl | rfl; exacts [hu₁, hu₂]
    have h2le : 2 ≤ P.degree w := by
      rw [← card_neighborFinset_eq_degree, ← Finset.card_pair hu₁_ne]
      exact Finset.card_le_card hsub
    have hle2 := (isLinearForest_iff_isAcyclic_and_degree_le_two P).mp hP |>.2 w; omega
  have hw₁_end : w₁ = a₀.1 ∨ w₁ = b₀.1 := by
    by_contra hnot; push Not at hnot
    have hdeg2 := hint_deg w₁ ((hp_supp w₁).mp (Reachable.refl w₁)) hnot.1 hnot.2; omega
  let S := F_W.filter (fun w ↦ P.Reachable w₁ w)
  have hS_sub : S ⊆ {a₀.1, b₀.1} ∪ S.filter (fun w ↦ w ≠ a₀.1 ∧ w ≠ b₀.1) := fun w hw ↦ by
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter]
    exact if hwa : w = a₀.1 then .inl (.inl hwa) else
      if hwb : w = b₀.1 then .inl (.inr hwb) else .inr ⟨hw, hwa, hwb⟩
  have hsum_zero : ∑ w ∈ S.filter (fun w ↦ w ≠ a₀.1 ∧ w ≠ b₀.1), (2 - P.degree w) = 0 :=
    Finset.sum_eq_zero fun w hw ↦ by
      obtain ⟨hwS, hwa, hwb⟩ := Finset.mem_filter.mp hw
      have := hint_deg w ((hp_supp w).mp (Finset.mem_filter.mp hwS).2) hwa hwb; omega
  have hunion_le := Finset.sum_union_inter (s₁ := ({a₀.1, b₀.1} : Finset W))
    (s₂ := S.filter (fun w ↦ w ≠ a₀.1 ∧ w ≠ b₀.1)) (f := fun w ↦ 2 - P.degree w)
  have hle_ab : ∑ w ∈ S, (2 - P.degree w) ≤ ∑ w ∈ ({a₀.1, b₀.1} : Finset W), (2 - P.degree w) := by
    have := Finset.sum_le_sum_of_subset (f := fun w ↦ 2 - P.degree w) hS_sub; omega
  refine hle_ab.trans ?_; by_cases hab : a₀.1 = b₀.1
  · rw [hab, Finset.pair_eq_singleton, Finset.sum_singleton]; omega
  · rw [Finset.sum_pair hab]; have hp_nil : ¬ p.Nil := fun hnil ↦ hab (Walk.Nil.eq hnil)
    rcases hw₁_end with h1 | h2
    · have ha₀_pos : 0 < P.degree a₀.1 := by
        rw [← card_neighborFinset_eq_degree, Finset.card_pos]
        exact ⟨p.snd, (mem_neighborFinset P a₀.1 p.snd).mpr (p.adj_snd hp_nil)⟩
      have : P.degree a₀.1 ≤ 1 := h1 ▸ hw₁; omega
    · have hb₀_pos : 0 < P.degree b₀.1 := by
        rw [← card_neighborFinset_eq_degree, Finset.card_pos]
        exact ⟨p.reverse.snd, (mem_neighborFinset P b₀.1 p.reverse.snd).mpr
          (p.reverse.adj_snd (by simpa using hp_nil))⟩
      have : P.degree b₀.1 ≤ 1 := h2 ▸ hw₁; omega

/-- Finds a vertex outside `S` of degree at most `1` when total degree deficit exceeds `2`. -/
lemma exists_low_deficit_outside {W : Type*} [Fintype W]
    {P : SimpleGraph W} [DecidableRel P.Adj] (hP : IsLinearForest P)
    (F_W : Finset W) (extra : W → ℕ)
    (hsum : 4 ≤ ∑ w ∈ F_W, (2 - (P.degree w + extra w))) {w₁ : W} (hw₁ : P.degree w₁ ≤ 1) :
    ∃ w₂ ∈ F_W, ¬ P.Reachable w₁ w₂ ∧ P.degree w₂ + extra w₂ ≤ 1 := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not F_W
    (fun w ↦ P.Reachable w₁ w) (fun w ↦ 2 - (P.degree w + extra w))
  have hle3 : ∑ w ∈ F_W.filter (fun w ↦ P.Reachable w₁ w), (2 - (P.degree w + extra w)) ≤ 3 :=
    (Finset.sum_le_sum fun w _ ↦ by omega).trans (sum_two_sub_degree_component_le hP F_W hw₁)
  have hpos : 0 < ∑ w ∈ F_W.filter (fun w ↦ ¬ P.Reachable w₁ w),
      (2 - (P.degree w + extra w)) := by omega
  obtain ⟨w₂, hw₂, hne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  obtain ⟨hw₂F, hnr⟩ := Finset.mem_filter.mp hw₂; exact ⟨w₂, hw₂F, hnr, by omega⟩

/-- Outcome of greedy dangling-tail pairing and frontier-to-`H` bridge construction. -/
structure BridgeRes {V : Type*} (G' : SimpleGraph V) (C F R FH : Finset V)
    (hF_FH : F ⊆ FH) (k : ℕ) (P₀ : SimpleGraph ↥(FH : Set V))
    (dets₀ : List (EdgeDetour G' F R)) (dangs₀ : List (DanglingR G' F R)) where
  /-- First endpoint of the added bridge edge in `F`. -/
  u : ↥(FH : Set V)
  /-- Second endpoint of the added bridge edge in `F`. -/
  v : ↥(FH : Set V)
  /-- Updated linear forest on `FH` after adding virtual detour and bridge edges. -/
  P_star : SimpleGraph ↥(FH : Set V)
  /-- Remaining unused `F`-anchored detours. -/
  dets₁ : List (EdgeDetour G' F R)
  /-- At most one unpaired dangling `R`-tail remaining. -/
  d_opt : Option (DanglingR G' F R)
  huF : u.1 ∈ F
  hvF : v.1 ∈ F
  huv : u ≠ v
  hPstar_le : P_star ≤ G'.induce (FH : Set V)
  hP₀_le : P₀ ≤ P_star
  hPstar_lf : IsLinearForest P_star
  hPstar_card : P_star.edgeSet.ncard ≤ k + 1
  hPstar_uv : P_star.Adj u v
  hnr : ¬ P₀.Reachable u v
  hdet_adj : ∀ d ∈ dets₁, P_star.Adj ⟨d.u, hF_FH d.huF⟩ ⟨d.v, hF_FH d.hvF⟩
  hdet_ne_uv : ∀ d ∈ dets₁, s(⟨d.u, hF_FH d.huF⟩, ⟨d.v, hF_FH d.hvF⟩) ≠ s(u, v)
  hsub : dets₀ ⊆ dets₁
  hnd : dets₁.Pairwise (fun d₁ d₂ ↦ s(d₁.u, d₁.v) ≠ s(d₂.u, d₂.v))
  hpw : dets₁.Pairwise (fun d₁ d₂ ↦
    d₁.walk.support.tail.dropLast.Disjoint d₂.walk.support.tail.dropLast)
  hd_opt : ∀ d_last ∈ d_opt.toList, d_last ∈ dangs₀ ∧ d_last.f = v.1 ∧
    ∀ d ∈ dets₁, d.walk.support.tail.dropLast.Disjoint d_last.walk.support.tail
  hdet_prov : ∀ d ∈ dets₁, (∃ d₀ ∈ dets₀, d = d₀) ∨
    (¬ P₀.Adj ⟨d.u, hF_FH d.huF⟩ ⟨d.v, hF_FH d.hvF⟩ ∧
      ∃ d₁ ∈ dangs₀, d.walk.support.tail.dropLast = d₁.walk.support.tail)
  hdang_prov : ∀ d ∈ dangs₀, (∃ d' ∈ dets₁, ∀ e ∈ d.walk.edges, e ∈ d'.walk.edges) ∨
    d ∈ d_opt.toList

/-- Pairs dangling `R`-tails into detours and builds a non-saturating `F`-to-`H` bridge edge. -/
lemma resolveDanglingAndBridge {V : Type*} [DecidableEq V]
    {G' : SimpleGraph V} {C F R FH : Finset V}
    (hC_cl : G'.IsClique (C : Set V)) (hFC : F ⊆ C) (hRC : R ⊆ C) (hFR : Disjoint F R)
    (hF_FH : F ⊆ FH) (hF_univ : ∀ u ∈ F, ∀ w : V, w ≠ u → G'.Adj u w)
    {k : ℕ} (hF_ge : k + 2 ≤ F.card)
    (P₀ : SimpleGraph ↥(FH : Set V)) [DecidableRel P₀.Adj]
    (dets₀ : List (EdgeDetour G' F R)) (dangs₀ : List (DanglingR G' F R))
    (hP₀_le : P₀ ≤ G'.induce (FH : Set V)) (hP₀_lf : IsLinearForest P₀)
    (hcard : P₀.edgeSet.ncard + dangs₀.length ≤ k)
    (hdeg_inv : ∀ w : ↥(FH : Set V),
      P₀.degree w + (dangs₀.filter fun d ↦ d.f = w.1).length ≤ 2)
    (hdet_adj : ∀ d ∈ dets₀, P₀.Adj ⟨d.u, hF_FH d.huF⟩ ⟨d.v, hF_FH d.hvF⟩)
    (hnd_det : dets₀.Pairwise (fun d₁ d₂ ↦ s(d₁.u, d₁.v) ≠ s(d₂.u, d₂.v)))
    (hpw_det : dets₀.Pairwise (fun d₁ d₂ ↦
      d₁.walk.support.tail.dropLast.Disjoint d₂.walk.support.tail.dropLast))
    (hdisj_det_dang : ∀ d₁ ∈ dets₀, ∀ d₂ ∈ dangs₀,
      d₁.walk.support.tail.dropLast.Disjoint d₂.walk.support.tail)
    (hpw_dang : dangs₀.Pairwise (fun d₁ d₂ ↦
      d₁.walk.support.tail.Disjoint d₂.walk.support.tail)) :
    Nonempty (BridgeRes G' C F R FH hF_FH k P₀ dets₀ dangs₀) := by
  classical
  let F_W : Finset ↥(FH : Set V) := Finset.univ.filter fun w ↦ w.1 ∈ F
  have hFW_card : F_W.card = F.card :=
    Finset.card_bij (fun w _ ↦ w.1) (fun _ hw ↦ (Finset.mem_filter.mp hw).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, hF_FH hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
  have hsum_deficit : ∀ (P : SimpleGraph ↥(FH : Set V)) [DecidableRel P.Adj]
      (ds : List (DanglingR G' F R)),
      P.edgeSet.ncard + ds.length ≤ k →
      (∀ w : ↥(FH : Set V), P.degree w + (ds.filter fun d ↦ d.f = w.1).length ≤ 2) →
      4 + ds.length ≤ ∑ w ∈ F_W, (2 - (P.degree w + (ds.filter fun d ↦ d.f = w.1).length)) := by
    intro P _ ds hc hd; have hdeg_sum : ∑ w ∈ F_W, P.degree w ≤ 2 * P.edgeSet.ncard := by
      have hP_card : P.edgeFinset.card = P.edgeSet.ncard :=
        (Set.ncard_eq_toFinset_card' P.edgeSet).symm
      rw [← hP_card, ← SimpleGraph.sum_degrees_eq_twice_card_edges P]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hextra_sum : ∀ l : List (DanglingR G' F R),
        ∑ w ∈ F_W, (l.filter fun d ↦ d.f = w.1).length ≤ l.length := by
      intro l; induction l with
      | nil => simp
      | cons d₀ dt ih =>
        have hstep : ∀ w : ↥(FH : Set V), ((d₀ :: dt).filter fun d ↦ d.f = w.1).length =
            (if d₀.f = w.1 then 1 else 0) + (dt.filter fun d ↦ d.f = w.1).length := fun w ↦ by
          by_cases h : d₀.f = w.1 <;> simp [h, Nat.add_comm]
        simp_rw [hstep, Finset.sum_add_distrib, List.length_cons]
        have h1 : ∑ w ∈ F_W, (if d₀.f = w.1 then 1 else 0) ≤ 1 := by
          rw [← Finset.sum_filter]
          have hsub : F_W.filter (fun w ↦ d₀.f = w.1) ⊆ {⟨d₀.f, hF_FH d₀.hfF⟩} := fun w hw ↦ by
            simp only [Finset.mem_filter, Finset.mem_singleton] at hw ⊢; exact Subtype.ext hw.2.symm
          simpa using Finset.card_le_card hsub
        omega
    have hextra_ds := hextra_sum ds
    have htot : ∑ w ∈ F_W, ((2 - (P.degree w + (ds.filter fun d ↦ d.f = w.1).length)) +
        (P.degree w + (ds.filter fun d ↦ d.f = w.1).length)) = 2 * F_W.card := by
      have h2 : ∀ w ∈ F_W, (2 - (P.degree w + (ds.filter fun d ↦ d.f = w.1).length)) +
          (P.degree w + (ds.filter fun d ↦ d.f = w.1).length) = 2 := by
        intro w _; have := hd w; omega
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at htot; omega
  have hedge_le_Gstar : ∀ {a b : ↥(FH : Set V)}, a.1 ∈ F → b.1 ∈ F → a ≠ b →
      edge a b ≤ G'.induce (FH : Set V) := fun {a b} haF hbF hab x y hadj ↦
    ((edge_adj a b x y).mp hadj).1.elim
      (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hF_univ a haF b (Subtype.coe_ne_coe.mpr hab.symm))
      (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hF_univ b hbF a (Subtype.coe_ne_coe.mpr hab))
  have mkBridge : ∀ (P : SimpleGraph ↥(FH : Set V)) [DecidableRel P.Adj]
      (dets : List (EdgeDetour G' F R))
      (ds : List (DanglingR G' F R)) (d_opt : Option (DanglingR G' F R)),
      P ≤ G'.induce (FH : Set V) → IsLinearForest P → P.edgeSet.ncard + d_opt.toList.length ≤ k →
      (∀ d ∈ dets, P.Adj ⟨d.u, hF_FH d.huF⟩ ⟨d.v, hF_FH d.hvF⟩) →
      dets.Pairwise (fun d₁ d₂ ↦ s(d₁.u, d₁.v) ≠ s(d₂.u, d₂.v)) →
      dets.Pairwise (fun d₁ d₂ ↦
        d₁.walk.support.tail.dropLast.Disjoint d₂.walk.support.tail.dropLast) →
      ∀ (v : ↥(FH : Set V)), v.1 ∈ F → P.degree v ≤ 1 →
      4 ≤ ∑ w ∈ F_W, (2 - (P.degree w + 0)) →
      (∀ d_last ∈ d_opt.toList, d_last ∈ ds ∧ d_last.f = v.1 ∧
        ∀ d ∈ dets, d.walk.support.tail.dropLast.Disjoint d_last.walk.support.tail) →
      (∀ d ∈ ds, d ∈ d_opt.toList) →
      Nonempty (BridgeRes G' C F R FH hF_FH k P dets ds) := by
    intro P _ dets ds d_opt hPle hPlf hPcard hdetA hndD hpwD v hvF hv_deg hsum4 hd_spec hd_cov
    obtain ⟨u, huF, hnr, hu_deg⟩ := exists_low_deficit_outside hPlf F_W (fun _ ↦ 0) hsum4 hv_deg
    have huv : u ≠ v := fun h ↦ hnr (h ▸ Reachable.refl u); obtain ⟨hlf, hcard', _⟩ :=
      isLinearForest_sup_edge_of_not_reachable hPlf (fun h ↦ hnr h.symm) hu_deg hv_deg
    have huF' : u.1 ∈ F := (Finset.mem_filter.mp huF).2
    refine ⟨BridgeRes.mk u v (P ⊔ edge u v) dets d_opt huF' hvF huv
      (sup_le hPle (hedge_le_Gstar huF' hvF huv)) le_sup_left hlf (by omega)
      (Or.inr ((edge_adj u v u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩)) (fun h ↦ hnr h.symm)
      (fun d hd ↦ Or.inl (hdetA d hd)) (fun d hd heq ↦ ?_)
      (List.Subset.refl _) hndD hpwD hd_spec
      (fun d hd ↦ Or.inl ⟨d, hd, rfl⟩) (fun d hd ↦ Or.inr (hd_cov d hd))⟩
    have hadj_d := hdetA d hd
    exact (Sym2.eq_iff.mp heq).elim (fun ⟨h1, h2⟩ ↦ hnr ((h1 ▸ h2 ▸ hadj_d).symm.reachable))
      (fun ⟨h1, h2⟩ ↦ hnr ((h1 ▸ h2 ▸ hadj_d).reachable))
  induction dangs₀ generalizing P₀ dets₀ with
  | nil =>
    have hsum4' : 4 ≤ ∑ w ∈ F_W, (2 - P₀.degree w) :=
      by simpa using hsum_deficit P₀ [] hcard hdeg_inv
    obtain ⟨v, hvF, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
      ∑ w ∈ F_W, (2 - P₀.degree w) ≠ 0)
    exact mkBridge P₀ dets₀ [] none hP₀_le hP₀_lf (by simpa using hcard) hdet_adj hnd_det hpw_det
      v (Finset.mem_filter.mp hvF).2 (by omega) (by simpa using hsum4') (by simp) (by simp)
  | cons d₁ ds ih =>
    cases ds with
    | nil =>
      let v : ↥(FH : Set V) := ⟨d₁.f, hF_FH d₁.hfF⟩; have hv_deg : P₀.degree v ≤ 1 := by
        have hv2 : P₀.degree v + 1 ≤ 2 := by simpa [v] using hdeg_inv v
        omega
      have hsum4 : 4 ≤ ∑ w ∈ F_W, (2 - (P₀.degree w + 0)) := by
        have hsd := hsum_deficit P₀ [d₁] hcard hdeg_inv
        have hle : ∑ w ∈ F_W, (2 - (P₀.degree w + ([d₁].filter fun d ↦ d.f = w.1).length)) ≤
            ∑ w ∈ F_W, (2 - (P₀.degree w + 0)) := Finset.sum_le_sum fun w _ ↦ by omega
        simp only [List.length_singleton] at hsd; omega
      exact mkBridge P₀ dets₀ [d₁] (some d₁) hP₀_le hP₀_lf (by simpa using hcard) hdet_adj hnd_det
        hpw_det v d₁.hfF hv_deg hsum4 (fun d_last hd_last ↦ by
          simp only [Option.toList_some, List.mem_singleton] at hd_last; subst hd_last
          exact ⟨List.mem_cons_self, rfl, fun d hd ↦ hdisj_det_dang d hd d_last List.mem_cons_self⟩)
        (fun d hd ↦ by simp only [List.mem_singleton] at hd; subst hd; simp)
    | cons d₂ ds' =>
      let ds_rem := d₂ :: ds'; let w₁ : ↥(FH : Set V) := ⟨d₁.f, hF_FH d₁.hfF⟩
      have hw₁_deg : P₀.degree w₁ ≤ 1 := by
        have hw2 : P₀.degree w₁ + (1 + (ds_rem.filter fun d ↦ d.f = w₁.1).length) ≤ 2 := by
          simpa [w₁, ds_rem, Nat.add_comm] using hdeg_inv w₁
        omega
      let extra : ↥(FH : Set V) → ℕ := fun w ↦ (ds_rem.filter fun d ↦ d.f = w.1).length
      have hsum4 : 4 ≤ ∑ w ∈ F_W, (2 - (P₀.degree w + extra w)) := by
        have hsd := hsum_deficit P₀ (d₁ :: ds_rem) hcard hdeg_inv
        have hle : ∑ w ∈ F_W, (2 - (P₀.degree w +
            ((d₁ :: ds_rem).filter fun d ↦ d.f = w.1).length)) ≤
            ∑ w ∈ F_W, (2 - (P₀.degree w + extra w)) := Finset.sum_le_sum fun w _ ↦ by
          have : extra w ≤ ((d₁ :: ds_rem).filter fun d ↦ d.f = w.1).length := by
            simp only [extra, List.filter_cons]; split_ifs <;> simp
          omega
        simp only [List.length_cons] at hsd; omega
      obtain ⟨w₂, hw₂F, hnr, hw₂_deg⟩ := exists_low_deficit_outside hP₀_lf F_W extra hsum4 hw₁_deg
      have hw₁₂ : w₁ ≠ w₂ := fun h ↦ hnr (h ▸ Reachable.refl w₁)
      have hw₂F' : w₂.1 ∈ F := (Finset.mem_filter.mp hw₂F).2; obtain ⟨hlf₁, hcard₁, hdeg₁⟩ :=
        isLinearForest_sup_edge_of_not_reachable hP₀_lf hnr hw₁_deg (by omega)
      let det₁ := d₁.toDetour hC_cl hFC hRC hFR w₂.1 hw₂F' (Subtype.coe_ne_coe.mpr hw₁₂)
      have hdet₁_int : det₁.walk.support.tail.dropLast = d₁.walk.support.tail := by
        simp only [det₁, DanglingR.toDetour, Walk.support_concat,
          List.tail_append_of_ne_nil (Walk.support_ne_nil _), List.dropLast_concat]
      rw [List.pairwise_cons] at hpw_dang
      have hdeg_next : ∀ [DecidableRel (P₀ ⊔ edge w₁ w₂).Adj] (w : ↥(FH : Set V)),
          (P₀ ⊔ edge w₁ w₂).degree w + (ds_rem.filter fun d ↦ d.f = w.1).length ≤ 2 := by
        intro _ w; have hdw : (P₀ ⊔ edge w₁ w₂).degree w =
            P₀.degree w + (if w = w₁ then 1 else 0) + (if w = w₂ then 1 else 0) := by
          convert hdeg₁ w
        have hp0 : P₀.degree w + ((d₁ :: ds_rem).filter fun d ↦ d.f = w.1).length ≤ 2 := hdeg_inv w
        have hflt : ((d₁ :: ds_rem).filter fun d ↦ d.f = w.1).length =
            (if d₁.f = w.1 then 1 else 0) + (ds_rem.filter fun d ↦ d.f = w.1).length := by
          by_cases hf1 : d₁.f = w.1 <;> simp [hf1, Nat.add_comm]
        by_cases h1 : w = w₁
        · have h2 : w ≠ w₂ := h1 ▸ hw₁₂; have hf1 : d₁.f = w.1 := congrArg Subtype.val h1.symm
          rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim),
            ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim)] at hdw
          rw [ite_eq_left_iff.mpr (fun h ↦ (h hf1).elim)] at hflt; omega
        · by_cases h2 : w = w₂
          · rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
              ite_eq_left_iff.mpr (fun h ↦ (h h2).elim)] at hdw
            have h2' : P₀.degree w + extra w ≤ 1 := h2 ▸ hw₂_deg; dsimp [extra] at h2'; omega
          · rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
              ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim)] at hdw; omega
      have hdet_adj_next : ∀ d ∈ det₁ :: dets₀,
          (P₀ ⊔ edge w₁ w₂).Adj ⟨d.u, hF_FH d.huF⟩ ⟨d.v, hF_FH d.hvF⟩ := fun d hd ↦
        (List.mem_cons.mp hd).elim
          (fun h ↦ h ▸ Or.inr ((edge_adj w₁ w₂ w₁ w₂).mpr ⟨Or.inl ⟨rfl, rfl⟩, hw₁₂⟩))
          fun hd' ↦ Or.inl (hdet_adj d hd')
      have hnd_next : (det₁ :: dets₀).Pairwise (fun d₁ d₂ ↦ s(d₁.u, d₁.v) ≠ s(d₂.u, d₂.v)) := by
        refine .cons (fun d hd heq ↦ ?_) hnd_det; have hadj_d := hdet_adj d hd
        have heq' : s(w₁, w₂) = s(⟨d.u, hF_FH d.huF⟩, ⟨d.v, hF_FH d.hvF⟩) :=
          (Sym2.eq_iff.mp heq).elim
            (fun ⟨h1, h2⟩ ↦ Sym2.eq_iff.mpr (.inl ⟨Subtype.ext h1, Subtype.ext h2⟩))
            (fun ⟨h1, h2⟩ ↦ Sym2.eq_iff.mpr (.inr ⟨Subtype.ext h1, Subtype.ext h2⟩))
        exact (Sym2.eq_iff.mp heq').elim (fun ⟨h1, h2⟩ ↦ hnr (h1 ▸ h2 ▸ hadj_d).reachable)
          (fun ⟨h1, h2⟩ ↦ hnr (h2 ▸ h1 ▸ hadj_d).symm.reachable)
      have hpw_det_next : (det₁ :: dets₀).Pairwise (fun d₁ d₂ ↦
          d₁.walk.support.tail.dropLast.Disjoint d₂.walk.support.tail.dropLast) :=
        .cons (fun d hd ↦ hdet₁_int ▸ (hdisj_det_dang d hd d₁ List.mem_cons_self).symm) hpw_det
      have hdisj_next : ∀ d ∈ det₁ :: dets₀, ∀ d' ∈ ds_rem,
          d.walk.support.tail.dropLast.Disjoint d'.walk.support.tail := fun d hd d' hd' ↦
        (List.mem_cons.mp hd).elim (fun h ↦ h ▸ hdet₁_int ▸ hpw_dang.1 d' hd')
          (fun hd_old ↦ hdisj_det_dang d hd_old d' (List.mem_cons_of_mem _ hd'))
      obtain ⟨res⟩ := ih (P₀ ⊔ edge w₁ w₂) (det₁ :: dets₀)
          (sup_le hP₀_le (hedge_le_Gstar d₁.hfF hw₂F' hw₁₂)) hlf₁
          (by simp only [List.length_cons] at hcard ⊢; omega)
          (fun w ↦ by convert hdeg_next w) hdet_adj_next hnd_next hpw_det_next hdisj_next
          hpw_dang.2
      exact ⟨{ res with
        hP₀_le := le_sup_left.trans res.hP₀_le, hnr := fun hr ↦ res.hnr (hr.mono le_sup_left),
        hsub := fun d hd ↦ res.hsub (List.mem_cons_of_mem _ hd),
        hd_opt := fun d_last hd_last ↦ by
          obtain ⟨hmem, hf, hdisj⟩ := res.hd_opt d_last hd_last
          exact ⟨List.mem_cons_of_mem _ hmem, hf, hdisj⟩,
        hdet_prov := fun d hd ↦ by
          rcases res.hdet_prov d hd with ⟨d₀, hd₀, rfl⟩ | ⟨hnadj, d', hd', hint⟩
          · exact (List.mem_cons.mp hd₀).elim
              (fun h ↦ h ▸ .inr ⟨fun hadj ↦ hnr hadj.reachable, d₁, List.mem_cons_self, hdet₁_int⟩)
              (fun hd₀_old ↦ .inl ⟨d, hd₀_old, rfl⟩)
          · exact .inr ⟨fun hadj ↦ hnadj (Or.inl hadj), d', List.mem_cons_of_mem _ hd', hint⟩,
        hdang_prov := fun d hd ↦ (List.mem_cons.mp hd).elim
          (fun h ↦ h ▸ .inl ⟨det₁, res.hsub List.mem_cons_self, fun e he ↦ by
            simp only [det₁, DanglingR.toDetour, Walk.edges_concat, List.concat_eq_append,
              List.mem_append, he, true_or]⟩)
          (res.hdang_prov d) }⟩

/-! ### 4. Cycle Edge Deletion, Component Path Decomposition, and Main Reduction -/

/-- Deletes one edge from a Hamiltonian cycle to obtain a spanning Hamiltonian path. -/
lemma hamCycle_delete_edge {W : Type*} [DecidableEq W]
    {Gstar : SimpleGraph W} {a : W} (c : Gstar.Walk a a) (hc : c.IsHamiltonianCycle)
    {u v : W} (hmem : s(u, v) ∈ c.edges) :
    ∃ p : Gstar.Walk u v, p.IsHamiltonian ∧ ∀ e ∈ c.edges, e ≠ s(u, v) → e ∈ p.edges := by
  have hv_mem : v ∈ c.support := hc.mem_support v; let c' := c.rotate v hv_mem
  have hc' : c'.IsHamiltonianCycle := hc.rotate hv_mem; have he' : s(v, u) ∈ c'.edges := by
    rw [Sym2.eq_swap]; exact (c.rotate_edges v hv_mem).mem_iff.mpr hmem
  rcases hc'.isCycle.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges he' with
    hsnd | hpen
  · refine ⟨c'.tail.copy hsnd.symm rfl, hc'.isHamiltonian_tail.copy hsnd.symm rfl,
      fun e he hne ↦ ?_⟩
    have hec' : e ∈ c'.edges := (c.rotate_edges v hv_mem).mem_iff.mpr he
    rw [← c'.cons_tail_eq hc'.not_nil, Walk.edges_cons, List.mem_cons] at hec'
    rw [Walk.edges_copy]; exact hec'.resolve_left fun h ↦ hne (by rw [h, ← hsnd, Sym2.eq_swap])
  · refine ⟨c'.dropLast.reverse.copy hpen.symm rfl,
      hc'.isHamiltonian_dropLast.reverse.copy hpen.symm rfl, fun e he hne ↦ ?_⟩
    have hec' : e ∈ c'.edges := (c.rotate_edges v hv_mem).mem_iff.mpr he
    rw [← c'.concat_dropLast (c'.adj_penultimate hc'.not_nil), Walk.edges_concat,
      List.concat_eq_append, List.mem_append] at hec'
    rw [Walk.edges_copy, Walk.edges_reverse, List.mem_reverse]
    exact hec'.resolve_right fun h ↦ hne (by simp only [List.mem_singleton] at h; rw [h, ← hpen])

/-- Extracts a spanning path covering all edges of a connected component of a linear forest. -/
lemma tree_hamWalk_edges_mem {W : Type*} [DecidableEq W] [Finite W]
    {T : SimpleGraph W} (hT : T.IsTree) {a b : W} (q : T.Walk a b) (hq : q.IsHamiltonian)
    {x y : W} (hadj : T.Adj x y) : s(x, y) ∈ q.edges := by
  classical
  let _ : Fintype W := Fintype.ofFinite W; have hT_edges : q.edges.toFinset = T.edgeFinset := by
    refine Finset.eq_of_subset_of_card_le
      (fun e he ↦ mem_edgeFinset.mpr (q.edges_subset_edgeSet (List.mem_toFinset.mp he))) ?_
    rw [List.toFinset_card_of_nodup hq.isPath.isTrail.edges_nodup, Walk.length_edges, hq.length_eq]
    have := hT.card_edgeFinset; omega
  have he_T : s(x, y) ∈ T.edgeFinset := mem_edgeFinset.mpr hadj
  rwa [← hT_edges, List.mem_toFinset] at he_T

/-- A path whose endpoints already form an edge in its edge list has length `1`. -/
lemma length_eq_one_of_endpoints_mem_edges {W : Type*} {G : SimpleGraph W} {u v : W}
    {p : G.Walk u v} (hp : p.IsPath) (he : s(u, v) ∈ p.edges) : p.length = 1 := by
  cases p with
  | nil => simp at he
  | @cons _ w _ hadj q =>
    rw [Walk.cons_isPath_iff] at hp; rw [Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at he
    rcases he with (⟨_, rfl⟩ | ⟨rfl, _⟩) | heq
    · simp [Walk.isPath_iff_nil.mp hp.1]
    · exact (hp.2 q.start_mem_support).elim
    · exact (hp.2 (Walk.fst_mem_support_of_mem_edges q heq)).elim

/-- The subgraph spanned by the edges traversed by a walk. -/
def walkGraph {W : Type*} {G : SimpleGraph W} : ∀ {a b : W}, G.Walk a b → SimpleGraph W
  | _, _, .nil => ⊥
  | _, _, Walk.cons (u := u) (v := v) _ q => walkGraph q ⊔ edge u v

/-- The walk graph of the empty walk `Walk.nil` is `⊥`. -/
@[simp] lemma walkGraph_nil {W : Type*} {G : SimpleGraph W} (a : W) :
    walkGraph (Walk.nil : G.Walk a a) = ⊥ := rfl

/-- `walkGraph p` is a subgraph of the ambient graph `G`. -/
lemma walkGraph_le {W : Type*} {G : SimpleGraph W} {a b : W} (p : G.Walk a b) :
    walkGraph p ≤ G := by
  induction p with
  | nil => exact bot_le
  | cons h q ih =>
    refine sup_le ih fun x y hxy ↦ ((edge_adj _ _ x y).mp hxy).1.elim
      (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ h) fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ h.symm

/-- Edge membership in `walkGraph p` characterizes membership in `p.edges`. -/
lemma mem_edgeSet_walkGraph {W : Type*} {G : SimpleGraph W} {a b : W}
    (p : G.Walk a b) (e : Sym2 W) : e ∈ (walkGraph p).edgeSet ↔ e ∈ p.edges := by
  induction p with
  | nil => simp [walkGraph]
  | cons h q ih =>
    induction e using Sym2.ind with | h x y =>
      simp only [walkGraph, Walk.edges_cons, List.mem_cons, mem_edgeSet, sup_adj, edge_adj,
        Sym2.eq_iff]
      simp only [mem_edgeSet] at ih; rw [ih]
      refine ⟨fun hp_mem ↦ hp_mem.elim .inr fun ⟨h2, _⟩ ↦ .inl h2, fun hp_mem ↦ hp_mem.elim
        (fun h1 ↦ .inr ⟨h1, h1.elim (fun ⟨rfl, rfl⟩ ↦ G.ne_of_adj h)
          (fun ⟨rfl, rfl⟩ ↦ (G.ne_of_adj h).symm)⟩) .inl⟩

/-- A path `p` induces a linear forest `walkGraph p` of size at most `p.length`. -/
lemma isPath_walkGraph_props {W : Type*} [Fintype W] {G : SimpleGraph W}
    {a b : W} (p : G.Walk a b) [DecidableRel (walkGraph p).Adj] (hp : p.IsPath) :
    IsLinearForest (walkGraph p) ∧ (walkGraph p).edgeSet.ncard ≤ p.length ∧
      (∀ w : W, w ∉ p.support → (walkGraph p).degree w = 0) ∧
      (a ≠ b → (walkGraph p).degree a = 1 ∧ (walkGraph p).degree b = 1) := by
  classical
  have hbot : ∀ (P : SimpleGraph W) [DecidableRel P.Adj] (x : W), P = ⊥ → P.degree x = 0 :=
    fun P _ x hP ↦ by
      rw [← card_neighborFinset_eq_degree]; exact Finset.card_eq_zero.mpr (by ext y; simp [hP])
  suffices haux : ∀ {a b : W} (p : G.Walk a b), p.IsPath →
      ∀ [DecidableRel (walkGraph p).Adj],
        IsLinearForest (walkGraph p) ∧ (walkGraph p).edgeSet.ncard ≤ p.length ∧
          (∀ w : W, w ∉ p.support → (walkGraph p).degree w = 0) ∧
          (a ≠ b → (walkGraph p).degree a = 1 ∧ (walkGraph p).degree b = 1) from haux p hp
  intro a b p hp
  induction p with
  | nil =>
    intro _
    exact ⟨isLinearForest_bot, by simp [walkGraph], fun w _ ↦ hbot _ w rfl, fun h ↦ (h rfl).elim⟩
  | @cons a c b hadj q ih =>
    intro _
    obtain ⟨hq, ha_not_q⟩ := (Walk.cons_isPath_iff hadj q).mp hp
    obtain ⟨hq_lf, hq_card, hq_supp, hq_ends⟩ := ih hq
    have hq_adj_supp : ∀ {x y : W}, (walkGraph q).Adj x y → x ∈ q.support ∧ y ∈ q.support :=
      fun hxy ↦ ⟨Walk.fst_mem_support_of_mem_edges q ((mem_edgeSet_walkGraph q _).mp hxy),
        Walk.snd_mem_support_of_mem_edges q ((mem_edgeSet_walkGraph q _).mp hxy)⟩
    have hnreach : ¬ (walkGraph q).Reachable a c := fun ⟨r⟩ ↦ match r with
      | .nil => ha_not_q q.start_mem_support
      | .cons h _ => ha_not_q (hq_adj_supp h).1
    have hc_deg1 : (walkGraph q).degree c ≤ 1 := by
      by_cases hcb : c = b
      · subst hcb; have hnil : q = .nil := (Walk.isPath_iff_nil.mp hq).eq_nil; subst hnil
        have h0 : (walkGraph (Walk.nil : G.Walk c c)).degree c = 0 := hbot _ _ rfl; omega
      · exact (hq_ends hcb).1.le
    obtain ⟨hlf, hcard', hdeg⟩ := isLinearForest_sup_edge_of_not_reachable hq_lf
      hnreach (by have := hq_supp a ha_not_q; omega) hc_deg1
    have hdeg' : ∀ w : W, (walkGraph (Walk.cons hadj q)).degree w =
        (walkGraph q).degree w + (if w = a then 1 else 0) + (if w = c then 1 else 0) := fun w ↦ by
      rw [← card_neighborFinset_eq_degree, ← hdeg w, ← card_neighborFinset_eq_degree]
      congr 1; ext y; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]; rfl
    refine ⟨hlf, hcard'.trans (by simp [Walk.length_cons]; omega), fun w hw ↦ ?_, fun hab ↦ ?_⟩
    · rw [Walk.support_cons, List.mem_cons, not_or] at hw
      have hwc : w ≠ c := fun h ↦ hw.2 (h ▸ q.start_mem_support)
      rw [hdeg' w, hq_supp w hw.2]; simp [hw.1, hwc]
    · have hac : a ≠ c := fun h ↦ ha_not_q (h ▸ q.start_mem_support)
      refine ⟨by rw [hdeg' a, hq_supp a ha_not_q]; split_ifs <;> simp_all, ?_⟩
      rw [hdeg' b]; by_cases hbc : b = c
      · subst hbc; have hnil : q = .nil := (Walk.isPath_iff_nil.mp hq).eq_nil; subst hnil
        have h0 : (walkGraph (Walk.nil : G.Walk b b)).degree b = 0 := hbot _ _ rfl
        rw [h0]; split_ifs <;> simp_all
      · rw [(hq_ends (Ne.symm hbc)).2]; split_ifs <;> simp_all

/-- The union of two vertex-degree-disjoint linear forests is a linear forest. -/
lemma isLinearForest_sup_of_disjoint_degree {W : Type*} [Fintype W]
    {P₁ P₂ : SimpleGraph W} [DecidableRel P₁.Adj] [DecidableRel P₂.Adj]
    [DecidableRel (P₁ ⊔ P₂).Adj]
    (hP₁ : IsLinearForest P₁) (hP₂ : IsLinearForest P₂)
    (hdisj : ∀ w : W, P₁.degree w = 0 ∨ P₂.degree w = 0) :
    IsLinearForest (P₁ ⊔ P₂) ∧ (P₁ ⊔ P₂).edgeSet.ncard ≤ P₁.edgeSet.ncard + P₂.edgeSet.ncard ∧
      ∀ w : W, (P₁ ⊔ P₂).degree w = P₁.degree w + P₂.degree w := by
  have hdeg_pos : ∀ {Q : SimpleGraph W} [DecidableRel Q.Adj] {x y : W},
    Q.Adj x y → 0 < Q.degree x :=
    fun {Q _ x y} h ↦ by
      rw [← card_neighborFinset_eq_degree, Finset.card_pos]
      exact ⟨y, (mem_neighborFinset Q x y).mpr h⟩
  have hdeg_side : ∀ {Q₁ Q₂ : SimpleGraph W} [DecidableRel Q₁.Adj] [DecidableRel Q₂.Adj]
      [DecidableRel (Q₁ ⊔ Q₂).Adj] (w : W),
      Q₁.degree w = 0 → (Q₁ ⊔ Q₂).degree w = Q₂.degree w := by
    intro Q₁ Q₂ _ _ _ w h1; have hnbr : (Q₁ ⊔ Q₂).neighborFinset w = Q₂.neighborFinset w := by
      ext x; simp only [mem_neighborFinset, sup_adj]
      exact ⟨fun h ↦ h.resolve_left fun hadj ↦ by have := hdeg_pos hadj; omega, .inr⟩
    rw [← card_neighborFinset_eq_degree, hnbr, card_neighborFinset_eq_degree]
  have hdeg : ∀ w : W, (P₁ ⊔ P₂).degree w = P₁.degree w + P₂.degree w := fun w ↦
    (hdisj w).elim (fun h1 ↦ by rw [hdeg_side w h1, h1, zero_add]) fun h2 ↦ by
      have hcomm : (P₁ ⊔ P₂).degree w = (P₂ ⊔ P₁).degree w := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]; congr 1; ext x
        simp only [mem_neighborFinset, sup_adj]; exact or_comm
      rw [hcomm, hdeg_side w h2, h2, add_zero]
  classical
  have hwalk_side : ∀ {Q₁ Q₂ : SimpleGraph W} [DecidableRel Q₁.Adj] [DecidableRel Q₂.Adj],
      (∀ w : W, Q₁.degree w = 0 ∨ Q₂.degree w = 0) →
      ∀ {x y : W} (w : (Q₁ ⊔ Q₂).Walk x y), 0 < Q₁.degree x → ∀ e ∈ w.edges, e ∈ Q₁.edgeSet := by
    intro Q₁ Q₂ _ _ hd x y w; induction w with
    | nil => intro _ _ h; simp at h
    | @cons x z y hadj w' ih =>
      intro hx e he; have hadj1 : Q₁.Adj x z := hadj.resolve_right fun h2 ↦ by
        have := hdeg_pos h2; rcases hd x with h0 | h0 <;> omega
      rcases List.mem_cons.mp (Walk.edges_cons hadj w' ▸ he) with rfl | he'
      · exact hadj1
      · exact ih (hdeg_pos hadj1.symm) e he'
  have hacyc : (P₁ ⊔ P₂).IsAcyclic := fun v c hc ↦ match c with
    | .nil => (Walk.IsCycle.not_nil hc) (by simp)
    | .cons hadj c' => by
      rcases hadj with h1 | h2
      · let c_full : (P₁ ⊔ P₂).Walk v v := Walk.cons (Or.inl h1) c'
        exact hP₁.1 (c_full.transfer P₁ (hwalk_side hdisj c_full (hdeg_pos h1)))
          (hc.transfer (hwalk_side hdisj c_full (hdeg_pos h1)))
      · let c_full : (P₁ ⊔ P₂).Walk v v := Walk.cons (Or.inr h2) c'
        have hsub2 : ∀ e ∈ c_full.edges, e ∈ P₂.edgeSet := fun e he ↦
          hwalk_side (fun u ↦ (hdisj u).symm)
            (c_full.transfer (P₂ ⊔ P₁) fun _ he' ↦ by
              simpa [sup_comm] using c_full.edges_subset_edgeSet he')
            (hdeg_pos h2) e (by simpa [Walk.edges_transfer] using he)
        exact hP₂.1 (c_full.transfer P₂ hsub2) (hc.transfer hsub2)
  refine ⟨(isLinearForest_iff_isAcyclic_and_degree_le_two _).mpr ⟨hacyc, fun w ↦ ?_⟩,
    (edgeSet_sup P₁ P₂).symm ▸ Set.ncard_union_le _ _, fun w ↦ by convert hdeg w⟩
  have hw1 := (isLinearForest_iff_isAcyclic_and_degree_le_two P₁).mp hP₁ |>.2 w
  have hw2 := (isLinearForest_iff_isAcyclic_and_degree_le_two P₂).mp hP₂ |>.2 w
  rw [hdeg w]; rcases hdisj w with h0 | h0 <;> omega

end KEdgeHamiltonianFrontier

end Papers.arxiv_2109_01973
