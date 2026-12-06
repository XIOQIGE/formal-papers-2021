module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loïc Magne, Christophe Paul, Abhijat
   Sharma, Dimitrios M. Thilikos, "Edge-trewidth: Algorithmic and combinatorial properties",
   arXiv:2112.07524, https://arxiv.org/abs/2112.07524. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_07524.UniversalObstructions

import Papers.arxiv_2112_07524.ExcludedGrid.GridMinor
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Section 5 (Claim 4, Part 1): Path Subdivisions, Subcubic Minors, and Wall-Treewidth Bound

This module establishes the topological-subdivision and excluded-wall infrastructure needed for
Claim 4 of Theorem 7 (`arXiv:2112.07524`, Section 5):

1. `orientWalk` and `weakTopMinor_of_pathSubdivision`: any internally vertex-disjoint path
   subdivision of a simple `FinMultigraph` `H` inside `G` whose subdivided edges each have an
   endpoint of edge-degree `2` in `H` witnesses `WeakTopMinor H G`.
2. `exists_first_mem_walk` and `subcubic_minor_imp_pathSubdivision`: if `H` is simple with
   `Δ_e(H) ≤ 3` and `IsMinor H.toSimpleGraph G.toSimpleGraph`, then `G` contains an internally
   vertex-disjoint path subdivision of `H`.
3. `treewidth_bound_of_not_weakTopMinor_dotWall`: excluding `dot(W_{3+k})` as a weak topological
   minor bounds the treewidth of a finite multigraph by a function of `k` alone (via the
   Excluded Grid Theorem in `ExcludedGrid.GridMinor`).
-/

public section

namespace Papers.arxiv_2112_07524

open Combinatorics SimpleGraph

/-! ### 1. Walk Orientation and General Path-Subdivision Bridge -/

section PathSubdivision

/-- Re-orient a walk `p : G.Walk a b` along an unordered endpoint equality `s(a, b) = s(u, v)`. -/
noncomputable def orientWalk {V : Type*} {G : SimpleGraph V} {a b u v : V}
    (p : G.Walk a b) (h : s(a, b) = s(u, v)) : G.Walk u v := by
  classical
  exact if h1 : a = u ∧ b = v then p.copy h1.1 h1.2
    else p.reverse.copy
      ((Sym2.eq_iff.mp h).elim (fun h' ↦ (h1 h').elim) (fun h' ↦ h'.2))
      ((Sym2.eq_iff.mp h).elim (fun h' ↦ (h1 h').elim) (fun h' ↦ h'.1))

private lemma walk_isPath_copy_iff {V : Type*} {G : SimpleGraph V} {u v u' v' : V}
    (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).IsPath ↔ p.IsPath := by
  rw [Walk.isPath_def, Walk.isPath_def, Walk.support_copy]

private lemma walk_length_pos_of_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hne : u ≠ v) : 0 < p.length := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons _ _ => exact Nat.succ_pos _

private lemma adj_of_walk_length_one {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (h : p.length = 1) : G.Adj u v := by
  cases p with
  | nil => simp at h
  | cons h1 rest =>
    cases rest with
    | nil => exact h1
    | cons _ _ => simp at h

private lemma walk_cons_decomp {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (h : 1 ≤ p.length) :
    ∃ (w : V) (hadj : G.Adj u w) (rest : G.Walk w v), p = Walk.cons hadj rest := by
  cases p with
  | nil => simp at h
  | cons hadj rest => exact ⟨_, hadj, rest, rfl⟩

lemma orientWalk_isPath {V : Type*} {G : SimpleGraph V} {a b u v : V}
    (p : G.Walk a b) (h : s(a, b) = s(u, v)) :
    (orientWalk p h).IsPath ↔ p.IsPath := by
  classical
  dsimp only [orientWalk]
  split_ifs with h1
  · exact walk_isPath_copy_iff _ _ _
  · exact (walk_isPath_copy_iff _ _ _).trans
      ⟨fun hp ↦ by simpa using hp.reverse, Walk.IsPath.reverse⟩

lemma orientWalk_length {V : Type*} {G : SimpleGraph V} {a b u v : V}
    (p : G.Walk a b) (h : s(a, b) = s(u, v)) :
    (orientWalk p h).length = p.length := by
  classical
  dsimp only [orientWalk]
  split_ifs with h1
  · exact Walk.length_copy _ _ _
  · rw [Walk.length_copy, Walk.length_reverse]

lemma mem_support_orientWalk {V : Type*} {G : SimpleGraph V} {a b u v : V}
    (p : G.Walk a b) (h : s(a, b) = s(u, v)) (w : V) :
    w ∈ (orientWalk p h).support ↔ w ∈ p.support := by
  classical
  dsimp only [orientWalk]
  split_ifs with h1
  · rw [Walk.support_copy]
  · rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse]

/-- `subdivideEdges H ∅` is isomorphic to `H`. -/
private noncomputable def subdivideEdges_empty_iso (H : FinMultigraph) :
    Multigraph.Iso H.graph (subdivideEdges H ∅).graph where
  vertexEquiv := finCongr (by change H.n = H.n + (∅ : Finset (Fin H.m)).card; simp)
  edgeEquiv := finCongr (by change H.m = H.m + (∅ : Finset (Fin H.m)).card; simp)
  map_ends e := by
    change subdivideEdgesEnds H ∅ ⟨e.1, by simp [e.isLt]⟩ =
      Sym2.map (finCongr _) (H.graph.ends e)
    rw [subdivideEdgesEnds_eq]
    have hlt : e.1 < H.m := e.isLt
    have hnot : (⟨e.1, hlt⟩ : Fin H.m) ∉ (∅ : Finset (Fin H.m)) := Finset.notMem_empty _
    simp only [hlt, ↓reduceDIte, hnot]
    rw [(edgeEnd_isLink H e).ends_eq, Sym2.map_mk]
    exact congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext rfl) (Fin.ext rfl)

/-- If a simple `FinMultigraph` `H` has a path subdivision `(φ, P)` in `G` such that every edge
subdivided at least once (`2 ≤ (P e).length`) has an endpoint of edge-degree `2` in `H`, then
`WeakTopMinor H G`. -/
theorem weakTopMinor_of_pathSubdivision {H G : FinMultigraph} (hSimple : IsSimpleMultigraph H)
    (φ : Fin H.n → Fin G.n) (hφ : Function.Injective φ)
    (P : ∀ e : Fin H.m, G.graph.toSimpleGraph.Walk (φ (edgeEndA H e)) (φ (edgeEndB H e)))
    (hpath : ∀ e, (P e).IsPath)
    (havoid : ∀ e w, w ∈ (P e).support → w ≠ φ (edgeEndA H e) → w ≠ φ (edgeEndB H e) →
      w ∉ Set.range φ)
    (hdisj : ∀ e₁ e₂, e₁ ≠ e₂ → ∀ w, w ∈ (P e₁).support → w ∈ (P e₂).support →
      w ∈ Set.range φ)
    (hsub_deg2 : ∀ e, 2 ≤ (P e).length → ∃ u ∈ H.graph.ends e, edeg H.graph u = 2) :
    WeakTopMinor H G := by
  classical
  have hgen : ∀ (N : ℕ) (H : FinMultigraph), IsSimpleMultigraph H →
      ∀ (φ : Fin H.n → Fin G.n), Function.Injective φ →
      ∀ (P : ∀ e : Fin H.m, G.graph.toSimpleGraph.Walk (φ (edgeEndA H e)) (φ (edgeEndB H e))),
      (∀ e, (P e).IsPath) →
      (∀ e w, w ∈ (P e).support → w ≠ φ (edgeEndA H e) → w ≠ φ (edgeEndB H e) →
        w ∉ Set.range φ) →
      (∀ e₁ e₂, e₁ ≠ e₂ → ∀ w, w ∈ (P e₁).support → w ∈ (P e₂).support → w ∈ Set.range φ) →
      (∀ e, 2 ≤ (P e).length → ∃ u ∈ H.graph.ends e, edeg H.graph u = 2) →
      (∑ e : Fin H.m, ((P e).length - 1)) = N → WeakTopMinor H G := by
    intro N
    induction N with
    | zero =>
      intro H hS φ hφ P _ _ _ _ hsum
      have hall1 : ∀ e : Fin H.m, (P e).length = 1 := by
        intro e
        have h0 : (P e).length - 1 = 0 :=
          (Finset.sum_eq_zero_iff.mp hsum) e (Finset.mem_univ e)
        have hpos : 0 < (P e).length := walk_length_pos_of_ne (P e) (hφ.ne (edgeEnd_ne H e))
        omega
      have hadj : ∀ e : Fin H.m, ∃ eG : Fin G.m,
          G.graph.ends eG = s(φ (edgeEndA H e), φ (edgeEndB H e)) := by
        intro e
        have hGadj : G.graph.toSimpleGraph.Adj (φ (edgeEndA H e)) (φ (edgeEndB H e)) :=
          adj_of_walk_length_one (P e) (hall1 e)
        rcases (G.graph.adj_iff).mp ((Multigraph.toSimpleGraph_adj _).mp hGadj) with ⟨_, eG, heG⟩
        exact ⟨eG, heG⟩
      choose ψ hψ using hadj
      have hmap : ∀ e : Fin H.m, G.graph.ends (ψ e) = Sym2.map φ (H.graph.ends e) := fun e ↦ by
        rw [hψ e, (edgeEnd_isLink H e).ends_eq, Sym2.map_mk]
      have hψ_inj : Function.Injective ψ := by
        intro e₁ e₂ heq
        have h1 : Sym2.map φ (H.graph.ends e₁) = Sym2.map φ (H.graph.ends e₂) := by
          rw [← hmap e₁, ← hmap e₂, heq]
        exact (isSimpleMultigraph_iff.mp hS) e₁ e₂ (Sym2.map.injective hφ h1)
      exact weakTopMinor_iff.mpr
        ⟨H, isMultigraphSubgraph_iff.mpr ⟨⟨φ, ψ, hmap⟩, hφ, hψ_inj⟩,
         WeakContractStar.of_iso (Multigraph.Iso.refl H.graph)⟩
    | succ n ih =>
      intro H hS φ hφ P hpath havoid hdisj hsub_deg2 hsum
      have hex : ∃ e₀ : Fin H.m, 2 ≤ (P e₀).length := by
        by_contra hno; push Not at hno
        have h0 : ∑ e : Fin H.m, ((P e).length - 1) = 0 :=
          Finset.sum_eq_zero fun e _ ↦ by have := hno e; omega
        omega
      obtain ⟨e₀, he₀_len⟩ := hex
      let S : Finset (Fin H.m) := {e₀}
      let H' : FinMultigraph := subdivideEdges H S
      have hScard : S.card = 1 := Finset.card_singleton e₀
      have hHn : H'.n = H.n + 1 := by change H.n + S.card = H.n + 1; omega
      have hHm : H'.m = H.m + 1 := by change H.m + S.card = H.m + 1; omega
      have hS' : IsSimpleMultigraph H' := hS.subdivideEdges S
      have hwtp_step : WeakTopMinor H H' := by
        have h1 : WeakTopMinor H (subdivideEdges H ∅) :=
          weakTopMinor_iff.mpr ⟨subdivideEdges H ∅, isMultigraphSubgraph_refl _,
            WeakContractStar.of_iso (subdivideEdges_empty_iso H).symm⟩
        have h2 : WeakTopMinor (subdivideEdges H ∅) H' :=
          weakTopMinor_subdivideEdges_of_subset hS (Finset.empty_subset S) fun e he ↦ by
            have he_eq : e = e₀ := Finset.mem_singleton.mp (Finset.mem_sdiff.mp he).1
            exact he_eq ▸ hsub_deg2 e₀ he₀_len
        exact h1.trans h2
      -- Split `P e₀` into first edge `hadj` (`φ a — w₀`) and tail `rest` (`w₀ ⋯ φ b`).
      obtain ⟨w₀, hadj, rest, hp0⟩ := walk_cons_decomp (P e₀) (by omega)
      have hp0_path : (Walk.cons hadj rest).IsPath := hp0 ▸ hpath e₀
      have hrest_path : rest.IsPath := hp0_path.of_cons
      have hrest_len : 1 ≤ rest.length := by
        rw [hp0, Walk.length_cons] at he₀_len; omega
      have hw₀_ne_a : w₀ ≠ φ (edgeEndA H e₀) := hadj.ne.symm
      have hw₀_ne_b : w₀ ≠ φ (edgeEndB H e₀) := by
        intro heq
        obtain ⟨_, _, r1, hr⟩ := walk_cons_decomp rest hrest_len
        have hnod := List.nodup_cons.mp (hr ▸ hrest_path.support_nodup)
        exact hnod.1 (heq ▸ r1.end_mem_support)
      have hw₀_mem : w₀ ∈ (P e₀).support := by
        rw [hp0]; exact List.mem_cons_of_mem _ rest.start_mem_support
      have hw₀_not_range : w₀ ∉ Set.range φ :=
        havoid e₀ w₀ hw₀_mem hw₀_ne_a hw₀_ne_b
      have hw₀_not_other : ∀ e : Fin H.m, e ≠ e₀ → w₀ ∉ (P e).support := fun e hne hm ↦
        hw₀_not_range (hdisj e₀ e hne.symm w₀ hw₀_mem hm)
      let φ' : Fin H'.n → Fin G.n := fun v ↦ if h : v.1 < H.n then φ ⟨v.1, h⟩ else w₀
      have hφ'_inj : Function.Injective φ' := by
        intro u v heq
        dsimp only [φ'] at heq
        by_cases hu : u.1 < H.n <;> by_cases hv : v.1 < H.n
        · simp only [hu, hv, ↓reduceDIte] at heq
          have hv := congrArg Fin.val (hφ heq); exact Fin.ext hv
        · simp only [hu, hv, ↓reduceDIte] at heq
          exact (hw₀_not_range ⟨⟨u.1, hu⟩, heq⟩).elim
        · simp only [hu, hv, ↓reduceDIte] at heq
          exact (hw₀_not_range ⟨⟨v.1, hv⟩, heq.symm⟩).elim
        · have huLt := u.isLt; have hvLt := v.isLt; exact Fin.ext (by omega)
      have hrange_φ' : Set.range φ' = insert w₀ (Set.range φ) := by
        ext x; simp only [Set.mem_range, Set.mem_insert_iff]
        constructor
        · rintro ⟨v, rfl⟩
          dsimp only [φ']
          by_cases hv : v.1 < H.n
          · simp only [hv, ↓reduceDIte]; exact Or.inr ⟨⟨v.1, hv⟩, rfl⟩
          · simp only [hv, ↓reduceDIte]; exact Or.inl trivial
        · rintro (rfl | ⟨u, rfl⟩)
          · refine ⟨⟨H.n, by omega⟩, ?_⟩
            dsimp only [φ']; simp only [lt_irrefl, ↓reduceDIte]
          · refine ⟨⟨u.1, by have := u.isLt; omega⟩, ?_⟩
            dsimp only [φ']; simp only [u.isLt, ↓reduceDIte]
      -- Helper: exact `Sym2.map φ'` of every edge `f : Fin H'.m`.
      have hends_eq : ∀ f : Fin H'.m,
          s(φ' (edgeEndA H' f), φ' (edgeEndB H' f)) =
            if hf : f.1 < H.m then
              if (⟨f.1, hf⟩ : Fin H.m) = e₀ then s(φ (edgeEndA H e₀), w₀)
              else s(φ (edgeEndA H ⟨f.1, hf⟩), φ (edgeEndB H ⟨f.1, hf⟩))
            else s(w₀, φ (edgeEndB H e₀)) := by
        intro f
        have h1 : s(φ' (edgeEndA H' f), φ' (edgeEndB H' f)) = Sym2.map φ' (H'.graph.ends f) := by
          rw [(edgeEnd_isLink H' f).ends_eq, Sym2.map_mk]
        rw [h1]
        have hfLt : f.1 < H.m + S.card := f.isLt
        change Sym2.map (fun v : Fin (H.n + S.card) ↦ if h : v.1 < H.n then φ ⟨v.1, h⟩ else w₀)
            (subdivideEdgesEnds H S ⟨f.1, hfLt⟩) = _
        rw [subdivideEdgesEnds_eq]
        by_cases hf : f.1 < H.m
        · simp only [hf, ↓reduceDIte]
          by_cases he : (⟨f.1, hf⟩ : Fin H.m) = e₀
          · simp only [he, ↓reduceIte]
            have he0S : e₀ ∈ S := Finset.mem_singleton_self e₀
            simp only [he0S, ↓reduceDIte, Sym2.map_mk]
            have hltA : (edgeEndA H e₀).1 < H.n := (edgeEndA H e₀).isLt
            have hgeW : ¬ H.n + (subdivEquiv S ⟨e₀, he0S⟩).1 < H.n := by omega
            simp only [hltA, hgeW, ↓reduceDIte]
          · have heS : (⟨f.1, hf⟩ : Fin H.m) ∉ S := fun h ↦ he (Finset.mem_singleton.mp h)
            simp only [heS, ↓reduceDIte, he, ↓reduceIte, Sym2.map_mk]
            have hltA : (edgeEndA H ⟨f.1, hf⟩).1 < H.n := (edgeEndA H _).isLt
            have hltB : (edgeEndB H ⟨f.1, hf⟩).1 < H.n := (edgeEndB H _).isLt
            simp only [hltA, hltB, ↓reduceDIte]
        · simp only [hf, ↓reduceDIte, Sym2.map_mk]
          have hsub_eq : ((subdivEquiv S).symm ⟨f.1 - H.m, by omega⟩).1 = e₀ :=
            Finset.mem_singleton.mp ((subdivEquiv S).symm _).2
          have hgeW : ¬ H.n + (f.1 - H.m) < H.n := by omega
          have hltB : (edgeEndB H e₀).1 < H.n := (edgeEndB H e₀).isLt
          simp only [hsub_eq, hgeW, hltB, ↓reduceDIte]
      -- Define `P'` on `H'` using `orientWalk`.
      let P' : ∀ f : Fin H'.m,
          G.graph.toSimpleGraph.Walk (φ' (edgeEndA H' f)) (φ' (edgeEndB H' f)) := fun f ↦
        if hf : f.1 < H.m then
          if he : (⟨f.1, hf⟩ : Fin H.m) = e₀ then
            orientWalk (Walk.cons hadj Walk.nil) (by
              have h := hends_eq f; simp only [hf, he, ↓reduceDIte, ↓reduceIte] at h; exact h.symm)
          else
            orientWalk (P ⟨f.1, hf⟩) (by
              have h := hends_eq f; simp only [hf, he, ↓reduceDIte, ↓reduceIte] at h; exact h.symm)
        else
          orientWalk rest (by
            have h := hends_eq f; simp only [hf, ↓reduceDIte] at h; exact h.symm)
      have hP'_path : ∀ f, (P' f).IsPath := by
        intro f; dsimp only [P']
        split_ifs with hf he
        · rw [orientWalk_isPath]; exact Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne])
        · rw [orientWalk_isPath]; exact hpath ⟨f.1, hf⟩
        · rw [orientWalk_isPath]; exact hrest_path
      have hP'_len : ∀ f : Fin H'.m,
          (P' f).length =
            if hf : f.1 < H.m then
              if (⟨f.1, hf⟩ : Fin H.m) = e₀ then 1 else (P ⟨f.1, hf⟩).length
            else rest.length := by
        intro f; dsimp only [P']
        split_ifs with hf he <;> rw [orientWalk_length]
        rfl
      have hP'_supp : ∀ (f : Fin H'.m) (w : Fin G.n),
          w ∈ (P' f).support ↔
            if hf : f.1 < H.m then
              if (⟨f.1, hf⟩ : Fin H.m) = e₀ then w = φ (edgeEndA H e₀) ∨ w = w₀
              else w ∈ (P ⟨f.1, hf⟩).support
            else w ∈ rest.support := by
        intro f w; dsimp only [P']
        split_ifs with hf he <;> rw [mem_support_orientWalk]
        simp
      have hP'_avoid : ∀ f w, w ∈ (P' f).support →
          w ≠ φ' (edgeEndA H' f) → w ≠ φ' (edgeEndB H' f) → w ∉ Set.range φ' := by
        intro f w hmem hneA hneB
        have hnot_ends : w ∉ s(φ' (edgeEndA H' f), φ' (edgeEndB H' f)) := by
          rw [Sym2.mem_iff]; exact fun h ↦ h.elim hneA hneB
        rw [hends_eq f] at hnot_ends
        rw [hP'_supp f w] at hmem
        rw [hrange_φ', Set.mem_insert_iff]
        by_cases hf : f.1 < H.m
        · simp only [hf, ↓reduceDIte] at hmem hnot_ends
          by_cases he : (⟨f.1, hf⟩ : Fin H.m) = e₀
          · simp only [he, ↓reduceIte, Sym2.mem_iff] at hmem hnot_ends
            exact (hnot_ends hmem).elim
          · simp only [he, ↓reduceIte, Sym2.mem_iff] at hmem hnot_ends
            push Not at hnot_ends
            rintro (rfl | hrange)
            · exact hw₀_not_other ⟨f.1, hf⟩ he hmem
            · exact havoid ⟨f.1, hf⟩ w hmem hnot_ends.1 hnot_ends.2 hrange
        · simp only [hf, ↓reduceDIte, Sym2.mem_iff] at hmem hnot_ends
          push Not at hnot_ends
          rintro (rfl | hrange)
          · exact hnot_ends.1 rfl
          · have hmem0 : w ∈ (P e₀).support := by
              rw [hp0]; exact List.mem_cons_of_mem _ hmem
            have hne_a : w ≠ φ (edgeEndA H e₀) := fun h ↦
              (List.nodup_cons.mp hp0_path.support_nodup).1 (h ▸ hmem)
            exact havoid e₀ w hmem0 hne_a hnot_ends.2 hrange
      have hP'_disj : ∀ f₁ f₂, f₁ ≠ f₂ → ∀ w,
          w ∈ (P' f₁).support → w ∈ (P' f₂).support → w ∈ Set.range φ' := by
        intro f₁ f₂ hne w hm1 hm2
        rw [hP'_supp f₁ w] at hm1
        rw [hP'_supp f₂ w] at hm2
        rw [hrange_φ', Set.mem_insert_iff]
        by_cases h1 : f₁.1 < H.m <;> by_cases h2 : f₂.1 < H.m
        · simp only [h1, ↓reduceDIte] at hm1; simp only [h2, ↓reduceDIte] at hm2
          have he12 : (⟨f₁.1, h1⟩ : Fin H.m) ≠ ⟨f₂.1, h2⟩ := fun h ↦ by
            have hv := congrArg Fin.val h; exact hne (Fin.ext hv)
          by_cases e1 : (⟨f₁.1, h1⟩ : Fin H.m) = e₀
          · have e2 : (⟨f₂.1, h2⟩ : Fin H.m) ≠ e₀ := fun h ↦ he12 (e1.trans h.symm)
            simp only [e1, ↓reduceIte] at hm1; simp only [e2, ↓reduceIte] at hm2
            rcases hm1 with rfl | rfl
            · exact Or.inr ⟨edgeEndA H e₀, rfl⟩
            · exact Or.inl rfl
          · by_cases e2 : (⟨f₂.1, h2⟩ : Fin H.m) = e₀
            · simp only [e1, ↓reduceIte] at hm1; simp only [e2, ↓reduceIte] at hm2
              rcases hm2 with rfl | rfl
              · exact Or.inr ⟨edgeEndA H e₀, rfl⟩
              · exact Or.inl rfl
            · simp only [e1, ↓reduceIte] at hm1; simp only [e2, ↓reduceIte] at hm2
              exact Or.inr (hdisj ⟨f₁.1, h1⟩ ⟨f₂.1, h2⟩ he12 w hm1 hm2)
        · simp only [h1, ↓reduceDIte] at hm1; simp only [h2, ↓reduceDIte] at hm2
          by_cases e1 : (⟨f₁.1, h1⟩ : Fin H.m) = e₀
          · simp only [e1, ↓reduceIte] at hm1
            rcases hm1 with rfl | rfl
            · exact Or.inr ⟨edgeEndA H e₀, rfl⟩
            · exact Or.inl rfl
          · simp only [e1, ↓reduceIte] at hm1
            have hm0 : w ∈ (P e₀).support := by rw [hp0]; exact List.mem_cons_of_mem _ hm2
            exact Or.inr (hdisj ⟨f₁.1, h1⟩ e₀ e1 w hm1 hm0)
        · simp only [h1, ↓reduceDIte] at hm1; simp only [h2, ↓reduceDIte] at hm2
          by_cases e2 : (⟨f₂.1, h2⟩ : Fin H.m) = e₀
          · simp only [e2, ↓reduceIte] at hm2
            rcases hm2 with rfl | rfl
            · exact Or.inr ⟨edgeEndA H e₀, rfl⟩
            · exact Or.inl rfl
          · simp only [e2, ↓reduceIte] at hm2
            have hm0 : w ∈ (P e₀).support := by rw [hp0]; exact List.mem_cons_of_mem _ hm1
            exact Or.inr (hdisj e₀ ⟨f₂.1, h2⟩ (Ne.symm e2) w hm0 hm2)
        · exfalso; have := f₁.isLt; have := f₂.isLt; exact hne (Fin.ext (by omega))
      have hP'_deg2 : ∀ f, 2 ≤ (P' f).length →
          ∃ u ∈ H'.graph.ends f, edeg H'.graph u = 2 := by
        intro f hlen
        rw [hP'_len f] at hlen
        by_cases hf : f.1 < H.m
        · simp only [hf, ↓reduceDIte] at hlen
          by_cases he : (⟨f.1, hf⟩ : Fin H.m) = e₀
          · simp only [he, ↓reduceIte] at hlen; omega
          · simp only [he, ↓reduceIte] at hlen
            obtain ⟨u, hu_mem, hu_deg⟩ := hsub_deg2 ⟨f.1, hf⟩ hlen
            refine ⟨⟨u.1, by have := u.isLt; omega⟩, ?_, ?_⟩
            · change (⟨u.1, _⟩ : Fin (H.n + S.card)) ∈ subdivideEdgesEnds H S ⟨f.1, f.isLt⟩
              rw [subdivideEdgesEnds_eq]
              have heS : (⟨f.1, hf⟩ : Fin H.m) ∉ S := fun h ↦ he (Finset.mem_singleton.mp h)
              simp only [hf, heS, ↓reduceDIte, Sym2.mem_iff]
              rw [(edgeEnd_isLink H ⟨f.1, hf⟩).ends_eq, Sym2.mem_iff] at hu_mem
              rcases hu_mem with rfl | rfl
              · left; exact Fin.ext rfl
              · right; exact Fin.ext rfl
            · have h1 := edeg_subdivideEdges_orig H S u
              change edeg (subdivideEdges H S).graph (⟨u.1, _⟩ : Fin (H.n + S.card)) = 2
              exact (congrArg (edeg (subdivideEdges H S).graph) (Fin.ext rfl)).trans
                (h1.trans hu_deg)
        · refine ⟨⟨H.n + (f.1 - H.m), by have := f.isLt; omega⟩, ?_, ?_⟩
          · change (⟨H.n + (f.1 - H.m), _⟩ : Fin (H.n + S.card)) ∈
              subdivideEdgesEnds H S ⟨f.1, f.isLt⟩
            rw [subdivideEdgesEnds_eq]
            simp only [hf, ↓reduceDIte, Sym2.mem_iff]
            left; trivial
          · have h1 := edeg_subdivideEdges_new H S
              ⟨f.1 - H.m, by have := f.isLt; change f.1 < H.m + S.card at this; omega⟩
            change edeg (subdivideEdges H S).graph
              (⟨H.n + (f.1 - H.m), _⟩ : Fin (H.n + S.card)) = 2
            exact (congrArg (edeg (subdivideEdges H S).graph) (Fin.ext rfl)).trans h1
      have hP'_sum : (∑ f : Fin H'.m, ((P' f).length - 1)) = n := by
        have hrew : (∑ f : Fin H'.m, ((P' f).length - 1)) =
            ∑ f : Fin (H.m + 1), ((P' ((finCongr hHm).symm f)).length - 1) :=
          (Equiv.sum_comp (finCongr hHm).symm (fun f : Fin H'.m ↦ (P' f).length - 1)).symm
        rw [hrew, Fin.sum_univ_castSucc]
        have hlast : (P' ((finCongr hHm).symm (Fin.last H.m))).length - 1 = rest.length - 1 := by
          rw [hP'_len]
          have hnot : ¬ ((finCongr hHm).symm (Fin.last H.m)).1 < H.m := by
            simp [Fin.last]
          simp only [hnot, ↓reduceDIte]
        have hinit : (∑ i : Fin H.m, ((P' ((finCongr hHm).symm i.castSucc)).length - 1)) =
            ∑ i : Fin H.m, (if i = e₀ then 0 else (P i).length - 1) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hP'_len]
          have hlt : ((finCongr hHm).symm i.castSucc).1 < H.m := by simp [i.isLt]
          simp only [hlt, ↓reduceDIte]
          have heq : (⟨((finCongr hHm).symm i.castSucc).1, hlt⟩ : Fin H.m) = i :=
            Fin.ext (by simp)
          rw [heq]; split_ifs <;> simp
        rw [hlast, hinit]
        have hsplit1 := Finset.add_sum_erase Finset.univ
          (fun i : Fin H.m ↦ if i = e₀ then 0 else (P i).length - 1) (Finset.mem_univ e₀)
        have hsplit2 := Finset.add_sum_erase Finset.univ
          (fun i : Fin H.m ↦ (P i).length - 1) (Finset.mem_univ e₀)
        have herase_eq : (∑ i ∈ Finset.univ.erase e₀,
            (if i = e₀ then 0 else (P i).length - 1)) =
            ∑ i ∈ Finset.univ.erase e₀, ((P i).length - 1) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp only [(Finset.mem_erase.mp hi).1, ↓reduceIte]
        simp only [↓reduceIte, zero_add] at hsplit1
        rw [← hsplit1, herase_eq]
        have hp0_len : (P e₀).length = rest.length + 1 := by rw [hp0]; rfl
        omega
      exact hwtp_step.trans
        (ih H' hS' φ' hφ'_inj P' hP'_path hP'_avoid hP'_disj hP'_deg2 hP'_sum)
  exact hgen (∑ e : Fin H.m, ((P e).length - 1)) H hSimple φ hφ P hpath havoid hdisj hsub_deg2 rfl

end PathSubdivision

/-! ### 2. Subcubic Minor to Path Subdivision -/

section SubcubicMinor

/-- First vertex along a walk `p : G.Walk a b` that belongs to a target set `S` containing `b`. -/
theorem exists_first_mem_walk {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b : V} (S : Set V)
    (p : G.Walk a b) (hb : b ∈ S) :
    ∃ (z : V) (hz : z ∈ p.support), z ∈ S ∧
      ∀ w ∈ (p.takeUntil z hz).support, w ∈ S → w = z := by
  induction p with
  | nil =>
    refine ⟨_, Walk.start_mem_support _, hb, fun w hw _ ↦ ?_⟩
    have hsub := Walk.support_takeUntil_subset_support Walk.nil (Walk.start_mem_support _) hw
    simp only [Walk.support_nil, List.mem_singleton] at hsub
    exact hsub
  | @cons u v c huv rest ih =>
    by_cases hu : u ∈ S
    · refine ⟨u, Walk.start_mem_support _, hu, fun w hw _ ↦ ?_⟩
      simp only [Walk.takeUntil, ↓reduceDIte, Walk.support_nil, List.mem_singleton] at hw
      exact hw
    · obtain ⟨z, hz, hzS, hfirst⟩ := ih hb
      have hzu : z ≠ u := fun h ↦ hu (h ▸ hzS)
      refine ⟨z, List.mem_cons_of_mem u hz, hzS, fun w hw hwS ↦ ?_⟩
      have htake : (Walk.cons huv rest).takeUntil z (List.mem_cons_of_mem u hz) =
          Walk.cons huv (rest.takeUntil z hz) := by
        simp only [Walk.takeUntil, hzu.symm, ↓reduceDIte]
      rw [htake, Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw'
      · exact (hu hwS).elim
      · exact hfirst w hw' hwS

/-- In any connected simple graph, for any `≤ 3` terminal vertices `c : Fin k → V` (`k ≤ 3`), there
exists a center vertex `r : V` and simple paths `Q i : Walk r (c i)` pairwise meeting only at `r`.
-/
private theorem exists_star_paths_le_three {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {k : ℕ} (hk : k ≤ 3) (c : Fin k → V) :
    ∃ (r : V) (Q : ∀ i : Fin k, G.Walk r (c i)),
      (∀ i, (Q i).IsPath) ∧
      (∀ i j, i ≠ j → ∀ w, w ∈ (Q i).support → w ∈ (Q j).support → w = r) := by
  classical
  match k with
  | 0 =>
    obtain ⟨r⟩ := hconn.nonempty
    exact ⟨r, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | 1 =>
    refine ⟨c 0, fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have hi : i = 0 := Fin.eq_zero i
      exact Walk.nil.copy rfl (congrArg c hi.symm)
    · exact (walk_isPath_copy_iff _ _ _).mpr Walk.IsPath.nil
    · exact (hij ((Fin.eq_zero i).trans (Fin.eq_zero j).symm)).elim
  | 2 =>
    obtain ⟨p, hp⟩ := (hconn (c 0) (c 1)).exists_isPath
    refine ⟨c 0, fun i ↦ if hi : i = 0 then Walk.nil.copy rfl (congrArg c hi.symm)
        else p.copy rfl (congrArg c (by omega : (1 : Fin 2) = i)),
      fun i ↦ ?_, fun i j hij w hwi hwj ↦ ?_⟩
    · dsimp only
      split_ifs with hi
      · exact (walk_isPath_copy_iff _ _ _).mpr Walk.IsPath.nil
      · exact (walk_isPath_copy_iff _ _ _).mpr hp
    · dsimp only at hwi hwj
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · exact (hij (hi.trans hj.symm)).elim
      · simp only [hi, ↓reduceDIte, Walk.support_copy, Walk.support_nil, List.mem_singleton] at hwi
        exact hwi
      · simp only [hj, ↓reduceDIte, Walk.support_copy, Walk.support_nil, List.mem_singleton] at hwj
        exact hwj
      · exfalso
        have hiLt := i.isLt; have hjLt := j.isLt
        have hi' : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
        have hj' : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
        exact hij (Fin.ext (by omega))
  | 3 =>
    obtain ⟨p12, hp12⟩ := (hconn (c 0) (c 1)).exists_isPath
    obtain ⟨p3, hp3⟩ := (hconn (c 2) (c 0)).exists_isPath
    obtain ⟨z, hz3, hz12, hfirst⟩ :=
      exists_first_mem_walk {v | v ∈ p12.support} p3 p12.start_mem_support
    let q0 : G.Walk z (c 0) := (p12.takeUntil z hz12).reverse
    let q1 : G.Walk z (c 1) := p12.dropUntil z hz12
    let q2 : G.Walk z (c 2) := (p3.takeUntil z hz3).reverse
    have hq0_path : q0.IsPath := (hp12.takeUntil hz12).reverse
    have hq1_path : q1.IsPath := hp12.dropUntil hz12
    have hq2_path : q2.IsPath := (hp3.takeUntil hz3).reverse
    have hq01 : ∀ w, w ∈ q0.support → w ∈ q1.support → w = z := by
      intro w hw0 hw1
      rw [Walk.support_reverse, List.mem_reverse] at hw0
      have hspec := Walk.take_spec p12 hz12
      have hnod := hp12.support_nodup
      rw [← hspec, Walk.support_append] at hnod
      have hdisj_tail : List.Disjoint (p12.takeUntil z hz12).support
          (p12.dropUntil z hz12).support.tail := by
        have h1 := List.nodup_append.mp hnod
        intro x hx1 hx2
        exact h1.2.2 x hx1 x hx2 rfl
      have hcons : (p12.dropUntil z hz12).support =
          z :: (p12.dropUntil z hz12).support.tail := by
        cases h : (p12.dropUntil z hz12).support with
        | nil => exact (Walk.support_ne_nil _ h).elim
        | cons a l =>
          have ha : a = z := by
            have hhead : (p12.dropUntil z hz12).support.head (Walk.support_ne_nil _) = z :=
              Walk.head_support _
            simp only [h, List.head_cons] at hhead
            exact hhead
          rw [ha]; rfl
      rw [hcons, List.mem_cons] at hw1
      rcases hw1 with rfl | htail
      · rfl
      · exact (hdisj_tail hw0 htail).elim
    have hq2_p12 : ∀ w, w ∈ q2.support → w ∈ p12.support → w = z := by
      intro w hw2 hwp12
      rw [Walk.support_reverse, List.mem_reverse] at hw2
      exact hfirst w hw2 hwp12
    have hq0_sub : ∀ w, w ∈ q0.support → w ∈ p12.support := fun w hw ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hw
      exact Walk.support_takeUntil_subset_support p12 hz12 hw
    have hq1_sub : ∀ w, w ∈ q1.support → w ∈ p12.support := fun w hw ↦
      Walk.support_dropUntil_subset_support p12 hz12 hw
    let Q : ∀ i : Fin 3, G.Walk z (c i) := fun i ↦
      if h0 : i = 0 then q0.copy rfl (congrArg c h0.symm)
      else if h1 : i = 1 then q1.copy rfl (congrArg c h1.symm)
      else q2.copy rfl (congrArg c (by
        have hi := i.isLt
        have h0' : i.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
        have h1' : i.1 ≠ 1 := fun h ↦ h1 (Fin.ext h)
        exact Fin.ext (by omega)))
    refine ⟨z, Q, fun i ↦ ?_, fun i j hij w hwi hwj ↦ ?_⟩
    · dsimp only [Q]; split_ifs <;> exact (walk_isPath_copy_iff _ _ _).mpr (by assumption)
    · dsimp only [Q] at hwi hwj
      by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
      · exact (hij (hi0.trans hj0.symm)).elim
      · simp only [hi0, hj0, ↓reduceDIte, Walk.support_copy] at hwi hwj
        split_ifs at hwj with hj1
        · rw [Walk.support_copy] at hwj; exact hq01 w hwi hwj
        · rw [Walk.support_copy] at hwj; exact hq2_p12 w hwj (hq0_sub w hwi)
      · simp only [hi0, hj0, ↓reduceDIte, Walk.support_copy] at hwi hwj
        split_ifs at hwi with hi1
        · rw [Walk.support_copy] at hwi; exact hq01 w hwj hwi
        · rw [Walk.support_copy] at hwi; exact hq2_p12 w hwi (hq0_sub w hwj)
      · simp only [hi0, hj0, ↓reduceDIte] at hwi hwj
        by_cases hi1 : i = 1 <;> by_cases hj1 : j = 1
        · exact (hij (hi1.trans hj1.symm)).elim
        · simp only [hi1, hj1, ↓reduceDIte, Walk.support_copy] at hwi hwj
          exact hq2_p12 w hwj (hq1_sub w hwi)
        · simp only [hi1, hj1, ↓reduceDIte, Walk.support_copy] at hwi hwj
          exact hq2_p12 w hwi (hq1_sub w hwj)
        · exact (hij (Fin.ext (by
            have := i.isLt; have := j.isLt
            have hi0' : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
            have hi1' : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
            have hj0' : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
            have hj1' : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext h); omega))).elim
  | k + 4 => omega

/-- If `H` is simple with `Δ_e(H) ≤ 3` and `IsMinor H.toSimpleGraph G.toSimpleGraph`,
then `G` contains an internally vertex-disjoint path subdivision of `H`. -/
theorem subcubic_minor_imp_pathSubdivision {H G : FinMultigraph}
    (_hSimple : IsSimpleMultigraph H) (hdeg3 : ∀ u : Fin H.n, edeg H.graph u ≤ 3)
    (hminor : IsMinor H.graph.toSimpleGraph G.graph.toSimpleGraph) :
    ∃ (φ : Fin H.n → Fin G.n)
      (P : ∀ e : Fin H.m, G.graph.toSimpleGraph.Walk (φ (edgeEndA H e)) (φ (edgeEndB H e))),
      Function.Injective φ ∧ (∀ e, (P e).IsPath) ∧
      (∀ e w, w ∈ (P e).support → w ≠ φ (edgeEndA H e) → w ≠ φ (edgeEndB H e) →
        w ∉ Set.range φ) ∧
      (∀ e₁ e₂, e₁ ≠ e₂ → ∀ w, w ∈ (P e₁).support → w ∈ (P e₂).support → w ∈ Set.range φ) := by
  classical
  rcases (isMinor_iff _ _).mp hminor with ⟨B, hmodel⟩
  rcases (isMinorModel_iff _ _ _).mp hmodel with ⟨hnonempty, hconn, hdisjB, hadjB⟩
  -- For each edge `e : Fin H.m`, choose crossing vertices `x_e ∈ B (edgeEndA H e)` and
  -- `y_e ∈ B (edgeEndB H e)` adjacent in `G.toSimpleGraph`.
  have hcross : ∀ e : Fin H.m, ∃ x ∈ B (edgeEndA H e), ∃ y ∈ B (edgeEndB H e),
      G.graph.toSimpleGraph.Adj x y := fun e ↦
    hadjB ((Multigraph.toSimpleGraph_adj _).mpr ((H.graph.adj_iff).mpr
      ⟨edgeEnd_ne H e, e, (edgeEnd_isLink H e).ends_eq⟩))
  choose xE hxB yE hyB hadjE using hcross
  -- Contact vertex in `B u` for an edge `e` incident to `u`.
  let contact (u : Fin H.n) (e : Fin H.m) (he : H.graph.Inc e u) : B u :=
    if h : edgeEndA H e = u then ⟨xE e, h ▸ hxB e⟩
    else ⟨yE e, (by
      have hm := (H.graph.inc_iff).mp he
      rw [(edgeEnd_isLink H e).ends_eq, Sym2.mem_iff] at hm
      exact hm.elim (fun h1 ↦ (h h1.symm).elim) (fun h2 ↦ h2.symm ▸ hyB e))⟩
  -- For each `u : Fin H.n`, enumerate its `≤ 3` incident edges and apply star paths.
  have hstar : ∀ u : Fin H.n, ∃ (r : B u)
      (Q : ∀ e : Fin H.m, ∀ he : H.graph.Inc e u,
        (G.graph.toSimpleGraph.induce (B u)).Walk r (contact u e he)),
      (∀ e he, (Q e he).IsPath) ∧
      (∀ e₁ he₁ e₂ he₂, e₁ ≠ e₂ → ∀ w, w ∈ (Q e₁ he₁).support → w ∈ (Q e₂ he₂).support →
        w = r) := by
    intro u
    let S_u : Finset (Fin H.m) := Finset.univ.filter fun e : Fin H.m ↦ H.graph.Inc e u
    have hcard : S_u.card ≤ 3 := by
      have heq : S_u.card = edeg H.graph u := by
        rw [edeg_eq, ← Set.ncard_coe_finset]; congr 1; ext e; simp [S_u]
      have h3 := hdeg3 u
      omega
    let eqv : S_u ≃ Fin S_u.card := Fintype.equivFinOfCardEq (Fintype.card_coe S_u)
    let c : Fin S_u.card → B u := fun i ↦
      contact u (eqv.symm i).1 (Finset.mem_filter.mp (eqv.symm i).2).2
    obtain ⟨r, Q₀, hQ₀_path, hQ₀_disj⟩ := exists_star_paths_le_three (hconn u) hcard c
    refine ⟨r, fun e he ↦ ?_, fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne w hw1 hw2 ↦ ?_⟩
    · let idx : Fin S_u.card := eqv ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
      exact (Q₀ idx).copy rfl (by
        dsimp only [c, idx]; rw [Equiv.symm_apply_apply])
    · exact (walk_isPath_copy_iff _ _ _).mpr (hQ₀_path _)
    · rw [Walk.support_copy] at hw1 hw2
      have hidx : eqv ⟨e₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁⟩⟩ ≠
          eqv ⟨e₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₂⟩⟩ := fun h ↦
        hne (congrArg Subtype.val (eqv.injective h))
      exact hQ₀_disj _ _ hidx w hw1 hw2
  choose rB Q hQ_path hQ_disj using hstar
  let φ : Fin H.n → Fin G.n := fun u ↦ (rB u).1
  have hφ_inj : Function.Injective φ := by
    intro u v heq
    by_contra hne
    have hval : (rB u).1 = (rB v).1 := heq
    exact Set.disjoint_left.mp (hdisjB hne) (rB u).2 (hval ▸ (rB v).2)
  -- Assemble path `P e` for each edge `e : Fin H.m`.
  have hincA : ∀ e : Fin H.m, H.graph.Inc e (edgeEndA H e) := fun e ↦
    (H.graph.inc_iff).mpr (edgeEnd_isLink H e).left_mem
  have hincB : ∀ e : Fin H.m, H.graph.Inc e (edgeEndB H e) := fun e ↦
    (H.graph.inc_iff).mpr (edgeEnd_isLink H e).right_mem
  have hcA : ∀ e : Fin H.m,
      (Embedding.induce (G := G.graph.toSimpleGraph) (B (edgeEndA H e))).toHom
        (contact (edgeEndA H e) e (hincA e)) = xE e := fun e ↦ by
    change (contact (edgeEndA H e) e (hincA e)).1 = xE e
    dsimp only [contact]; simp only [↓reduceDIte]
  have hcB : ∀ e : Fin H.m,
      (Embedding.induce (G := G.graph.toSimpleGraph) (B (edgeEndB H e))).toHom
        (contact (edgeEndB H e) e (hincB e)) = yE e := fun e ↦ by
    change (contact (edgeEndB H e) e (hincB e)).1 = yE e
    dsimp only [contact]; simp only [edgeEnd_ne H e, ↓reduceDIte]
  have hφ_eq : ∀ u : Fin H.n,
      (Embedding.induce (G := G.graph.toSimpleGraph) (B u)).toHom (rB u) = φ u := fun _ ↦ rfl
  let Qa (e : Fin H.m) : G.graph.toSimpleGraph.Walk (φ (edgeEndA H e)) (xE e) :=
    ((Q (edgeEndA H e) e (hincA e)).map
      (Embedding.induce (G := G.graph.toSimpleGraph) (B (edgeEndA H e))).toHom).copy
      (hφ_eq (edgeEndA H e)) (hcA e)
  let Qb (e : Fin H.m) : G.graph.toSimpleGraph.Walk (yE e) (φ (edgeEndB H e)) :=
    (((Q (edgeEndB H e) e (hincB e)).reverse).map
      (Embedding.induce (G := G.graph.toSimpleGraph) (B (edgeEndB H e))).toHom).copy
      (hcB e) (hφ_eq (edgeEndB H e))
  let P : ∀ e : Fin H.m, G.graph.toSimpleGraph.Walk (φ (edgeEndA H e)) (φ (edgeEndB H e)) :=
    fun e ↦ (Qa e).append (Walk.cons (hadjE e) (Qb e))
  have hQa_supp : ∀ e w, w ∈ (Qa e).support →
      ∃ hw : w ∈ B (edgeEndA H e), ⟨w, hw⟩ ∈ (Q (edgeEndA H e) e (hincA e)).support := by
    intro e w hw
    dsimp only [Qa] at hw
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at hw
    rcases hw with ⟨z, hz, rfl⟩
    exact ⟨z.2, hz⟩
  have hQb_supp : ∀ e w, w ∈ (Qb e).support →
      ∃ hw : w ∈ B (edgeEndB H e), ⟨w, hw⟩ ∈ (Q (edgeEndB H e) e (hincB e)).support := by
    intro e w hw
    dsimp only [Qb] at hw
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at hw
    rcases hw with ⟨z, hz, rfl⟩
    rw [Walk.support_reverse, List.mem_reverse] at hz
    exact ⟨z.2, hz⟩
  have hP_supp : ∀ e w, w ∈ (P e).support → w ∈ (Qa e).support ∨ w ∈ (Qb e).support := by
    intro e w hw
    rcases (Walk.mem_support_append_iff _ _).mp hw with h1 | h2
    · exact Or.inl h1
    · rw [Walk.support_cons, List.mem_cons] at h2
      rcases h2 with rfl | h2'
      · exact Or.inl (Qa e).end_mem_support
      · exact Or.inr h2'
  refine ⟨φ, P, hφ_inj, fun e ↦ ?_, fun e w hmem hneA hneB ↦ ?_, fun e₁ e₂ hne w hm1 hm2 ↦ ?_⟩
  · -- `(P e).IsPath`: `Qa e` and `Qb e` are paths living in disjoint sets `B a` and `B b`!
    have hQa_path : (Qa e).IsPath :=
      (walk_isPath_copy_iff _ _ _).mpr ((hQ_path (edgeEndA H e) e (hincA e)).map
        (Embedding.induce (G := G.graph.toSimpleGraph) (B (edgeEndA H e))).injective)
    have hQb_path : (Qb e).IsPath :=
      (walk_isPath_copy_iff _ _ _).mpr (((hQ_path (edgeEndB H e) e (hincB e)).reverse).map
        (Embedding.induce (G := G.graph.toSimpleGraph) (B (edgeEndB H e))).injective)
    rw [Walk.isPath_def]
    change ((Qa e).append (Walk.cons (hadjE e) (Qb e))).support.Nodup
    rw [Walk.support_append, Walk.support_cons, List.tail_cons]
    refine List.nodup_append.mpr
      ⟨hQa_path.support_nodup, hQb_path.support_nodup, fun u hu v hv ↦ ?_⟩
    intro heq; subst heq
    obtain ⟨huA, _⟩ := hQa_supp e u hu
    obtain ⟨huB, _⟩ := hQb_supp e u hv
    exact Set.disjoint_left.mp (hdisjB (edgeEnd_ne H e)) huA huB
  · -- Internal vertices avoid `Set.range φ`.
    rintro ⟨u, rfl⟩
    rcases hP_supp e (φ u) hmem with hA | hB
    · obtain ⟨huA, _⟩ := hQa_supp e (φ u) hA
      have hu_eq : u = edgeEndA H e := by
        by_contra hne; exact Set.disjoint_left.mp (hdisjB hne) (rB u).2 huA
      exact hneA (congrArg φ hu_eq)
    · obtain ⟨huB, _⟩ := hQb_supp e (φ u) hB
      have hu_eq : u = edgeEndB H e := by
        by_contra hne; exact Set.disjoint_left.mp (hdisjB hne) (rB u).2 huB
      exact hneB (congrArg φ hu_eq)
  · -- Distinct edges share only vertices in `Set.range φ`.
    have hstep_disj : ∀ {u₁ u₂ : Fin H.n} (h1 : H.graph.Inc e₁ u₁) (h2 : H.graph.Inc e₂ u₂),
        (∃ hw1 : w ∈ B u₁, ⟨w, hw1⟩ ∈ (Q u₁ e₁ h1).support) →
        (∃ hw2 : w ∈ B u₂, ⟨w, hw2⟩ ∈ (Q u₂ e₂ h2).support) → w ∈ Set.range φ := by
      rintro u₁ u₂ h1 h2 ⟨hw1, hq1⟩ ⟨hw2, hq2⟩
      have hu_eq : u₁ = u₂ := by
        by_contra hne_u; exact Set.disjoint_left.mp (hdisjB hne_u) hw1 hw2
      subst hu_eq
      have heq := hQ_disj u₁ e₁ h1 e₂ h2 hne ⟨w, hw1⟩ hq1 hq2
      exact ⟨u₁, (congrArg Subtype.val heq).symm⟩
    rcases hP_supp e₁ w hm1 with h1A | h1B <;> rcases hP_supp e₂ w hm2 with h2A | h2B
    · exact hstep_disj (hincA e₁) (hincA e₂) (hQa_supp e₁ w h1A) (hQa_supp e₂ w h2A)
    · exact hstep_disj (hincA e₁) (hincB e₂) (hQa_supp e₁ w h1A) (hQb_supp e₂ w h2B)
    · exact hstep_disj (hincB e₁) (hincA e₂) (hQb_supp e₁ w h1B) (hQa_supp e₂ w h2A)
    · exact hstep_disj (hincB e₁) (hincB e₂) (hQb_supp e₁ w h1B) (hQb_supp e₂ w h2B)

end SubcubicMinor

/-! ### 3. Full Subdivision of `W_r` Embeds in `rectGridGraph (4*r) (4*r)` and Treewidth Bound -/

section WallTreewidthBound

/-- `(fullSubdiv (wallGraph r hr)).toSimpleGraph` is a subgraph (hence minor) of
`ExcludedGrid.rectGridGraph (4 * r) (4 * r)`, via the midpoint embedding `(x, y) ↦ (2x, 2y)`. -/
private theorem isMinor_fullSubdiv_wallGraph_rectGridGraph {r : ℕ} (hr : 2 ≤ r) :
    IsMinor (fullSubdiv (wallGraph r hr)).graph.toSimpleGraph
      (ExcludedGrid.rectGridGraph (4 * r) (4 * r)) := by
  classical
  let W := wallGraph r hr
  let Wf := fullSubdiv W
  let iso : W.graph.toSimpleGraph ≃g wallSimpleGraph r hr := wallGraph_iso hr
  have hWn : Wf.n = W.n + W.m := by
    change W.n + (Finset.univ : Finset (Fin W.m)).card = W.n + W.m; simp
  have hWm : Wf.m = W.m + W.m := by
    change W.m + (Finset.univ : Finset (Fin W.m)).card = W.m + W.m; simp
  -- Coordinates `(x, y)` of a vertex `v : Fin W.n` in `wallSimpleGraph r hr`.
  let vx : Fin W.n → ℕ := fun v ↦ (iso v).1.1.1
  let vy : Fin W.n → ℕ := fun v ↦ (iso v).1.2.1
  have hvxLt : ∀ v : Fin W.n, vx v < 2 * r := fun v ↦ (iso v).1.1.isLt
  have hvyLt : ∀ v : Fin W.n, vy v < r := fun v ↦ (iso v).1.2.isLt
  -- For any edge `e : Fin W.m`, its two endpoints are adjacent in `wallSimpleGraph r hr`.
  have hedge_adj : ∀ e : Fin W.m, (wallSimpleGraph r hr).Adj
      (iso (edgeEndA W e)) (iso (edgeEndB W e)) := fun e ↦
    iso.map_rel_iff.mpr ((Multigraph.toSimpleGraph_adj _).mpr ((W.graph.adj_iff).mpr
      ⟨edgeEnd_ne W e, e, (edgeEnd_isLink W e).ends_eq⟩))
  -- Midpoint map `f : Fin Wf.n → Fin (4 * r) × Fin (4 * r)`.
  let f : Fin Wf.n → Fin (4 * r) × Fin (4 * r) := fun v ↦
    if hv : v.1 < W.n then
      (⟨2 * vx ⟨v.1, hv⟩, by have := hvxLt ⟨v.1, hv⟩; omega⟩,
       ⟨2 * vy ⟨v.1, hv⟩, by have := hvyLt ⟨v.1, hv⟩; omega⟩)
    else
      let e := ((subdivEquiv (Finset.univ : Finset (Fin W.m))).symm
        ⟨v.1 - W.n, by
          have := v.isLt
          change v.1 < W.n + (Finset.univ : Finset (Fin W.m)).card at this; omega⟩).1
      (⟨vx (edgeEndA W e) + vx (edgeEndB W e), by
          have := hvxLt (edgeEndA W e); have := hvxLt (edgeEndB W e); omega⟩,
       ⟨vy (edgeEndA W e) + vy (edgeEndB W e), by
          have := hvyLt (edgeEndA W e); have := hvyLt (edgeEndB W e); omega⟩)
  -- Helper: adjacent vertices in `wallSimpleGraph r hr` have Manhattan distance `1`.
  have hwall_dist : ∀ e : Fin W.m,
      (vy (edgeEndA W e) = vy (edgeEndB W e) ∧
        (vx (edgeEndA W e) + 1 = vx (edgeEndB W e) ∨ vx (edgeEndB W e) + 1 = vx (edgeEndA W e))) ∨
      (vx (edgeEndA W e) = vx (edgeEndB W e) ∧
        (vy (edgeEndA W e) + 1 = vy (edgeEndB W e) ∨
          vy (edgeEndB W e) + 1 = vy (edgeEndA W e))) := by
    intro e
    have h := hedge_adj e
    change (wallRawGraph r).Adj (iso (edgeEndA W e)).1 (iso (edgeEndB W e)).1 at h
    rw [wallRawGraph_adj_iff] at h
    rcases h with ⟨h2, h1⟩ | ⟨h1, ⟨h2, _⟩ | ⟨h2, _⟩⟩
    · exact Or.inl ⟨congrArg Fin.val h2, h1⟩
    · exact Or.inr ⟨congrArg Fin.val h1, Or.inl h2⟩
    · exact Or.inr ⟨congrArg Fin.val h1, Or.inr h2⟩
  have hiso_of_xy : ∀ {a b : Fin W.n}, vx a = vx b → vy a = vy b → a = b := fun hx hy ↦
    iso.injective (Subtype.ext (Prod.ext (Fin.ext hx) (Fin.ext hy)))
  -- `f` is injective!
  have hf_inj : Function.Injective f := by
    intro u v heq
    have hx_eq := congrArg (fun p : Fin (4 * r) × Fin (4 * r) ↦ p.1.1) heq
    have hy_eq := congrArg (fun p : Fin (4 * r) × Fin (4 * r) ↦ p.2.1) heq
    dsimp only [f] at hx_eq hy_eq
    by_cases hu : u.1 < W.n <;> by_cases hv : v.1 < W.n
    · simp only [hu, hv, ↓reduceDIte] at hx_eq hy_eq
      have h1 : (⟨u.1, hu⟩ : Fin W.n) = ⟨v.1, hv⟩ := hiso_of_xy (by omega) (by omega)
      have hval := congrArg Fin.val h1
      exact Fin.ext hval
    · simp only [hu, hv, ↓reduceDIte] at hx_eq hy_eq
      have hvLt : v.1 - W.n < (Finset.univ : Finset (Fin W.m)).card := by
        have := v.isLt; change v.1 < W.n + (Finset.univ : Finset (Fin W.m)).card at this; omega
      let e := ((subdivEquiv (Finset.univ : Finset (Fin W.m))).symm ⟨v.1 - W.n, hvLt⟩).1
      have hxe : 2 * vx ⟨u.1, hu⟩ = vx (edgeEndA W e) + vx (edgeEndB W e) := hx_eq
      have hye : 2 * vy ⟨u.1, hu⟩ = vy (edgeEndA W e) + vy (edgeEndB W e) := hy_eq
      rcases hwall_dist e with ⟨_, h1 | h1⟩ | ⟨_, h2 | h2⟩ <;> omega
    · simp only [hu, hv, ↓reduceDIte] at hx_eq hy_eq
      have huLt : u.1 - W.n < (Finset.univ : Finset (Fin W.m)).card := by
        have := u.isLt; change u.1 < W.n + (Finset.univ : Finset (Fin W.m)).card at this; omega
      let e := ((subdivEquiv (Finset.univ : Finset (Fin W.m))).symm ⟨u.1 - W.n, huLt⟩).1
      have hxe : vx (edgeEndA W e) + vx (edgeEndB W e) = 2 * vx ⟨v.1, hv⟩ := hx_eq
      have hye : vy (edgeEndA W e) + vy (edgeEndB W e) = 2 * vy ⟨v.1, hv⟩ := hy_eq
      rcases hwall_dist e with ⟨_, h1 | h1⟩ | ⟨_, h2 | h2⟩ <;> omega
    · simp only [hu, hv, ↓reduceDIte] at hx_eq hy_eq
      have huLt : u.1 - W.n < (Finset.univ : Finset (Fin W.m)).card := by
        have := u.isLt; change u.1 < W.n + (Finset.univ : Finset (Fin W.m)).card at this; omega
      have hvLt : v.1 - W.n < (Finset.univ : Finset (Fin W.m)).card := by
        have := v.isLt; change v.1 < W.n + (Finset.univ : Finset (Fin W.m)).card at this; omega
      let e1 := ((subdivEquiv (Finset.univ : Finset (Fin W.m))).symm ⟨u.1 - W.n, huLt⟩).1
      let e2 := ((subdivEquiv (Finset.univ : Finset (Fin W.m))).symm ⟨v.1 - W.n, hvLt⟩).1
      have hxe : vx (edgeEndA W e1) + vx (edgeEndB W e1) =
          vx (edgeEndA W e2) + vx (edgeEndB W e2) := hx_eq
      have hye : vy (edgeEndA W e1) + vy (edgeEndB W e1) =
          vy (edgeEndA W e2) + vy (edgeEndB W e2) := hy_eq
      have hend_eq : W.graph.ends e1 = W.graph.ends e2 := by
        rw [(edgeEnd_isLink W e1).ends_eq, (edgeEnd_isLink W e2).ends_eq]
        have hpair :
            (edgeEndA W e1 = edgeEndA W e2 ∧ edgeEndB W e1 = edgeEndB W e2) ∨
            (edgeEndA W e1 = edgeEndB W e2 ∧ edgeEndB W e1 = edgeEndA W e2) := by
          rcases hwall_dist e1 with ⟨h1y, h1x | h1x⟩ | ⟨h1x, h1y | h1y⟩ <;>
            rcases hwall_dist e2 with ⟨h2y, h2x | h2x⟩ | ⟨h2x, h2y | h2y⟩
          · exact Or.inl ⟨hiso_of_xy (by omega) (by omega), hiso_of_xy (by omega) (by omega)⟩
          · exact Or.inr ⟨hiso_of_xy (by omega) (by omega), hiso_of_xy (by omega) (by omega)⟩
          · omega
          · omega
          · exact Or.inr ⟨hiso_of_xy (by omega) (by omega), hiso_of_xy (by omega) (by omega)⟩
          · exact Or.inl ⟨hiso_of_xy (by omega) (by omega), hiso_of_xy (by omega) (by omega)⟩
          · omega
          · omega
          · omega
          · omega
          · exact Or.inl ⟨hiso_of_xy (by omega) (by omega), hiso_of_xy (by omega) (by omega)⟩
          · exact Or.inr ⟨hiso_of_xy (by omega) (by omega), hiso_of_xy (by omega) (by omega)⟩
          · omega
          · omega
          · exact Or.inr ⟨hiso_of_xy (by omega) (by omega), hiso_of_xy (by omega) (by omega)⟩
          · exact Or.inl ⟨hiso_of_xy (by omega) (by omega), hiso_of_xy (by omega) (by omega)⟩
        rcases hpair with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · rw [hA, hB]
        · rw [hA, hB, Sym2.eq_swap]
      have he12 : e1 = e2 :=
        (isSimpleMultigraph_iff.mp (isSimpleMultigraph_wallGraph hr)) e1 e2 hend_eq
      have hk : (⟨u.1 - W.n, huLt⟩ : Fin (Finset.univ : Finset (Fin W.m)).card) =
          ⟨v.1 - W.n, hvLt⟩ := (subdivEquiv _).symm.injective (Subtype.ext he12)
      have hkv := congrArg Fin.val hk; dsimp only at hkv
      exact Fin.ext (by omega)
  -- `f` maps every edge of `Wf` to an edge of `rectGridGraph (4 * r) (4 * r)`!
  have hf_adj : ∀ u v : Fin Wf.n, Wf.graph.toSimpleGraph.Adj u v →
      (ExcludedGrid.rectGridGraph (4 * r) (4 * r)).Adj (f u) (f v) := by
    intro u v huv
    rcases (Wf.graph.adj_iff).mp ((Multigraph.toSimpleGraph_adj _).mp huv) with ⟨_, g, hg⟩
    have hmid_adj : ∀ (e : Fin W.m) (a : Fin W.n), a = edgeEndA W e ∨ a = edgeEndB W e →
        (ExcludedGrid.rectGridGraph (4 * r) (4 * r)).Adj
          (⟨2 * vx a, by have := hvxLt a; omega⟩, ⟨2 * vy a, by have := hvyLt a; omega⟩)
          (⟨vx (edgeEndA W e) + vx (edgeEndB W e), by
              have := hvxLt (edgeEndA W e); have := hvxLt (edgeEndB W e); omega⟩,
           ⟨vy (edgeEndA W e) + vy (edgeEndB W e), by
              have := hvyLt (edgeEndA W e); have := hvyLt (edgeEndB W e); omega⟩) := by
      intro e a ha
      rw [ExcludedGrid.rectGridGraph_adj_iff]
      rcases hwall_dist e with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩ <;> rcases ha with rfl | rfl
      · exact Or.inr ⟨Fin.ext (by dsimp only; omega), Or.inl (by dsimp only; omega)⟩
      · exact Or.inr ⟨Fin.ext (by dsimp only; omega), Or.inr (by dsimp only; omega)⟩
      · exact Or.inr ⟨Fin.ext (by dsimp only; omega), Or.inr (by dsimp only; omega)⟩
      · exact Or.inr ⟨Fin.ext (by dsimp only; omega), Or.inl (by dsimp only; omega)⟩
      · exact Or.inl ⟨Fin.ext (by dsimp only; omega), Or.inl (by dsimp only; omega)⟩
      · exact Or.inl ⟨Fin.ext (by dsimp only; omega), Or.inr (by dsimp only; omega)⟩
      · exact Or.inl ⟨Fin.ext (by dsimp only; omega), Or.inr (by dsimp only; omega)⟩
      · exact Or.inl ⟨Fin.ext (by dsimp only; omega), Or.inl (by dsimp only; omega)⟩
    change subdivideEdgesEnds W Finset.univ ⟨g.1, g.isLt⟩ = s(⟨u.1, u.isLt⟩, ⟨v.1, v.isLt⟩) at hg
    rw [subdivideEdgesEnds_eq] at hg
    by_cases hglt : g.1 < W.m
    · simp only [hglt, Finset.mem_univ, ↓reduceDIte] at hg
      let e : Fin W.m := ⟨g.1, hglt⟩
      let k : Fin (Finset.univ : Finset (Fin W.m)).card :=
        subdivEquiv Finset.univ ⟨e, Finset.mem_univ e⟩
      have hfu_eq : ∀ (x : Fin Wf.n), x.1 = (edgeEndA W e).1 →
          f x = (⟨2 * vx (edgeEndA W e), by have := hvxLt (edgeEndA W e); omega⟩,
            ⟨2 * vy (edgeEndA W e), by have := hvyLt (edgeEndA W e); omega⟩) := fun x hx ↦ by
        have hlt : x.1 < W.n := by rw [hx]; exact (edgeEndA W e).isLt
        dsimp only [f]; simp only [hlt, ↓reduceDIte]
        have heq : (⟨x.1, hlt⟩ : Fin W.n) = edgeEndA W e := Fin.ext hx
        exact Prod.ext (Fin.ext (by dsimp only; rw [heq])) (Fin.ext (by dsimp only; rw [heq]))
      have hfw_eq : ∀ (x : Fin Wf.n), x.1 = W.n + k.1 →
          f x = (⟨vx (edgeEndA W e) + vx (edgeEndB W e), by
              have := hvxLt (edgeEndA W e); have := hvxLt (edgeEndB W e); omega⟩,
            ⟨vy (edgeEndA W e) + vy (edgeEndB W e), by
              have := hvyLt (edgeEndA W e); have := hvyLt (edgeEndB W e); omega⟩) := fun x hx ↦ by
        have hnot : ¬ x.1 < W.n := by omega
        dsimp only [f]; simp only [hnot, ↓reduceDIte]
        have hxLt : x.1 - W.n < (Finset.univ : Finset (Fin W.m)).card := by
          have := x.isLt; change x.1 < W.n + (Finset.univ : Finset (Fin W.m)).card at this; omega
        have hk' : (⟨x.1 - W.n, hxLt⟩ : Fin (Finset.univ : Finset (Fin W.m)).card) = k :=
          Fin.ext (by dsimp only; omega)
        have hsub : ((subdivEquiv (Finset.univ : Finset (Fin W.m))).symm
            ⟨x.1 - W.n, hxLt⟩).1 = e := by rw [hk', Equiv.symm_apply_apply]
        simp only [hsub]
      rcases Sym2.eq_iff.mp hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hfu_eq u (congrArg Fin.val h1).symm, hfw_eq v (congrArg Fin.val h2).symm]
        exact hmid_adj e (edgeEndA W e) (Or.inl rfl)
      · rw [hfu_eq v (congrArg Fin.val h1).symm, hfw_eq u (congrArg Fin.val h2).symm]
        exact (hmid_adj e (edgeEndA W e) (Or.inl rfl)).symm
    · simp only [hglt, ↓reduceDIte] at hg
      have hkLt : g.1 - W.m < (Finset.univ : Finset (Fin W.m)).card := by
        have := g.isLt; change g.1 < W.m + (Finset.univ : Finset (Fin W.m)).card at this; omega
      let k : Fin (Finset.univ : Finset (Fin W.m)).card := ⟨g.1 - W.m, hkLt⟩
      let e : Fin W.m := ((subdivEquiv (Finset.univ : Finset (Fin W.m))).symm k).1
      have hfu_eq : ∀ (x : Fin Wf.n), x.1 = (edgeEndB W e).1 →
          f x = (⟨2 * vx (edgeEndB W e), by have := hvxLt (edgeEndB W e); omega⟩,
            ⟨2 * vy (edgeEndB W e), by have := hvyLt (edgeEndB W e); omega⟩) := fun x hx ↦ by
        have hlt : x.1 < W.n := by rw [hx]; exact (edgeEndB W e).isLt
        dsimp only [f]; simp only [hlt, ↓reduceDIte]
        have heq : (⟨x.1, hlt⟩ : Fin W.n) = edgeEndB W e := Fin.ext hx
        exact Prod.ext (Fin.ext (by dsimp only; rw [heq])) (Fin.ext (by dsimp only; rw [heq]))
      have hfw_eq : ∀ (x : Fin Wf.n), x.1 = W.n + k.1 →
          f x = (⟨vx (edgeEndA W e) + vx (edgeEndB W e), by
              have := hvxLt (edgeEndA W e); have := hvxLt (edgeEndB W e); omega⟩,
            ⟨vy (edgeEndA W e) + vy (edgeEndB W e), by
              have := hvyLt (edgeEndA W e); have := hvyLt (edgeEndB W e); omega⟩) := fun x hx ↦ by
        have hnot : ¬ x.1 < W.n := by omega
        dsimp only [f]; simp only [hnot, ↓reduceDIte]
        have hxLt : x.1 - W.n < (Finset.univ : Finset (Fin W.m)).card := by
          have := x.isLt; change x.1 < W.n + (Finset.univ : Finset (Fin W.m)).card at this; omega
        have hk' : (⟨x.1 - W.n, hxLt⟩ : Fin (Finset.univ : Finset (Fin W.m)).card) = k :=
          Fin.ext (by dsimp only; omega)
        have hsub : ((subdivEquiv (Finset.univ : Finset (Fin W.m))).symm
            ⟨x.1 - W.n, hxLt⟩).1 = e := by rw [hk']
        simp only [hsub]
      rcases Sym2.eq_iff.mp hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hfw_eq u (congrArg Fin.val h1).symm, hfu_eq v (congrArg Fin.val h2).symm]
        exact (hmid_adj e (edgeEndB W e) (Or.inr rfl)).symm
      · rw [hfw_eq v (congrArg Fin.val h1).symm, hfu_eq u (congrArg Fin.val h2).symm]
        exact hmid_adj e (edgeEndB W e) (Or.inr rfl)
  -- Singleton minor model from injective `SimpleGraph.Hom`!
  refine (isMinor_iff _ _).mpr ⟨fun u ↦ {f u}, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro u; exact ⟨f u, Set.mem_singleton _⟩
  · intro u
    refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨f u, Set.mem_singleton _⟩⟩⟩
    have hab : a = b := Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans
      (Set.mem_singleton_iff.mp b.2).symm)
    rw [hab]
  · intro u v hne; exact Set.disjoint_singleton.mpr (hf_inj.ne hne)
  · intro u v huv; exact ⟨f u, Set.mem_singleton _, f v, Set.mem_singleton _, hf_adj u v huv⟩

/-- **Branch 1 of Claim 4**: excluding `dot(W_{3+k})` as a weak topological minor bounds the
treewidth of every finite loopless multigraph `H` by a constant depending only on `k`. -/
theorem treewidth_bound_of_not_weakTopMinor_dotWall (k : ℕ) :
    ∃ W : ℕ, ∀ H : FinMultigraph,
      ¬ WeakTopMinor (dotWall (3 + k) (by omega)) H →
      H.graph.toSimpleGraph.treewidth ≤ W := by
  classical
  let r := 3 + k
  obtain ⟨W, hW⟩ :=
    ExcludedGrid.GridMinor.exists_treewidth_bound_of_not_isMinor_rectGridGraph (4 * r)
  refine ⟨W, fun H hno ↦ hW H.graph.toSimpleGraph fun hgrid ↦ hno ?_⟩
  let Wr := wallGraph r (by omega)
  let Wf := fullSubdiv Wr
  have hminor : IsMinor Wf.graph.toSimpleGraph H.graph.toSimpleGraph :=
    (isMinor_fullSubdiv_wallGraph_rectGridGraph (r := r) (by omega)).trans hgrid
  have hWf_simple : IsSimpleMultigraph Wf :=
    (isSimpleMultigraph_wallGraph (r := r) (by omega)).subdivideEdges Finset.univ
  have hWf_deg3 : ∀ v : Fin Wf.n, edeg Wf.graph v ≤ 3 := by
    intro v
    have hn : Wf.n = Wr.n + (Finset.univ : Finset (Fin Wr.m)).card := rfl
    by_cases hv : v.1 < Wr.n
    · have h1 := edeg_subdivideEdges_orig Wr Finset.univ ⟨v.1, hv⟩
      have h2 : edeg Wf.graph v = edeg Wr.graph ⟨v.1, hv⟩ := by
        change edeg (subdivideEdges Wr Finset.univ).graph
          (⟨v.1, v.isLt⟩ : Fin (Wr.n + (Finset.univ : Finset (Fin Wr.m)).card)) = _
        exact (congrArg (edeg (subdivideEdges Wr Finset.univ).graph) (Fin.ext rfl)).trans h1
      rw [h2]; exact (edeg_wallGraph_bounds (r := r) (by omega) ⟨v.1, hv⟩).2
    · have h1 := edeg_subdivideEdges_new Wr Finset.univ
        ⟨v.1 - Wr.n, by have := v.isLt; omega⟩
      have h2 : edeg Wf.graph v = 2 := by
        change edeg (subdivideEdges Wr Finset.univ).graph
          (⟨v.1, v.isLt⟩ : Fin (Wr.n + (Finset.univ : Finset (Fin Wr.m)).card)) = 2
        exact (congrArg (edeg (subdivideEdges Wr Finset.univ).graph)
          (Fin.ext (by dsimp only; omega))).trans h1
      omega
  -- Every edge of `fullSubdiv Wr` has an endpoint of edge-degree `2` (the subdivision vertex!).
  have hWf_edge_deg2 : ∀ e : Fin Wf.m, ∃ u ∈ Wf.graph.ends e, edeg Wf.graph u = 2 := by
    intro e
    have hn : Wf.n = Wr.n + (Finset.univ : Finset (Fin Wr.m)).card := rfl
    have hm : Wf.m = Wr.m + (Finset.univ : Finset (Fin Wr.m)).card := rfl
    by_cases he : e.1 < Wr.m
    · let idx : Fin (Finset.univ : Finset (Fin Wr.m)).card :=
        subdivEquiv Finset.univ ⟨⟨e.1, he⟩, Finset.mem_univ _⟩
      refine ⟨⟨Wr.n + idx.1, by omega⟩, ?_, ?_⟩
      · change (⟨Wr.n + idx.1, _⟩ : Fin (Wr.n + _)) ∈
          subdivideEdgesEnds Wr Finset.univ ⟨e.1, e.isLt⟩
        rw [subdivideEdgesEnds_eq]
        simp only [he, Finset.mem_univ, ↓reduceDIte, Sym2.mem_iff]
        right; exact Fin.ext rfl
      · have h1 := edeg_subdivideEdges_new Wr Finset.univ idx
        change edeg (subdivideEdges Wr Finset.univ).graph (⟨Wr.n + idx.1, _⟩ : Fin (Wr.n + _)) = 2
        exact (congrArg (edeg (subdivideEdges Wr Finset.univ).graph) (Fin.ext rfl)).trans h1
    · let idx : Fin (Finset.univ : Finset (Fin Wr.m)).card :=
        ⟨e.1 - Wr.m, by have := e.isLt; omega⟩
      refine ⟨⟨Wr.n + idx.1, by omega⟩, ?_, ?_⟩
      · change (⟨Wr.n + idx.1, _⟩ : Fin (Wr.n + _)) ∈
          subdivideEdgesEnds Wr Finset.univ ⟨e.1, e.isLt⟩
        rw [subdivideEdgesEnds_eq]
        simp only [he, ↓reduceDIte, Sym2.mem_iff]
        left; exact Fin.ext rfl
      · have h1 := edeg_subdivideEdges_new Wr Finset.univ idx
        change edeg (subdivideEdges Wr Finset.univ).graph (⟨Wr.n + idx.1, _⟩ : Fin (Wr.n + _)) = 2
        exact (congrArg (edeg (subdivideEdges Wr Finset.univ).graph) (Fin.ext rfl)).trans h1
  obtain ⟨φ, P, hφ, hpath, havoid, hdisj⟩ :=
    subcubic_minor_imp_pathSubdivision hWf_simple hWf_deg3 hminor
  have hWf_wtp : WeakTopMinor Wf H :=
    weakTopMinor_of_pathSubdivision hWf_simple φ hφ P hpath havoid hdisj
      fun e _ ↦ hWf_edge_deg2 e
  have hdot_le_Wf : WeakTopMinor (dotWall r (by omega)) Wf := by
    refine weakTopMinor_subdivideEdges_of_subset
      (isSimpleMultigraph_wallGraph (r := r) (by omega)) (Finset.subset_univ _) fun e he ↦ ?_
    have hnot := (Finset.mem_sdiff.mp he).2
    have hex : ∃ u ∈ Wr.graph.ends e, ¬ (3 ≤ edeg Wr.graph u) := by
      by_contra hall; push Not at hall
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
    rcases hex with ⟨u, hu, hlt⟩
    have hge : 2 ≤ edeg (wallGraph r (by omega)).graph u :=
      (edeg_wallGraph_bounds (r := r) (by omega) u).1
    change ¬ (3 ≤ edeg (wallGraph r (by omega)).graph u) at hlt
    exact ⟨u, hu, by omega⟩
  exact hdot_le_Wf.trans hWf_wtp

end WallTreewidthBound

end Papers.arxiv_2112_07524
