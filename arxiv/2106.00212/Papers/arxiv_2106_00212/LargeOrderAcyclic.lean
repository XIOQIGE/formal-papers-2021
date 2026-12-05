module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenhua Lyu, "A note on extremal digraphs
   containing at most $t$ walks of length $k$ with the same endpoints", arXiv:2106.00212,
   https://arxiv.org/abs/2106.00212, DOI: https://doi.org/10.1007/s00373-021-02449-9. Original
   paper copyright (c) 2022 Zhenhua Lyu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00212.LargeOrderBase

/-!
# Acyclic Base-Order Characterization (`arXiv:2106.00212`)

This module completes the base-order (`n₀ = k + 5 + Nat.log 2 t`) extremal characterization
needed for Theorem `\ref{th3}`, its sharpened `max (2t + 1) (2 * aHalf t + 3)` version, and the
`k ≥ 5` regime of `t = 1`.

## Main declarations

- `isBalancedBlowupTT_base_of_isWalkFamilyFree`: any `\mathscr{F}_{k, t+1}`-free digraph
  of order `n₀ = k + 5 + Nat.log 2 t` (`1 ≤ t`, `5 ≤ k`,
  `max (2t + 1) (2 * aHalf t + 3) ≤ k ∨ t = 1`) with at least `SimpleGraph.turanNumber n₀ k` arcs
  is a balanced blow-up of `TT_k`
- `walkExtremalNumber_base_eq_turanNumber`: exact extremal size
  `ex(n₀, \mathscr{F}_{k, t+1}) = T(n₀, k)`
- `isWalkExtremal_iff_isBalancedBlowupTT_base`: exact base-order characterization
  `EX(n₀, \mathscr{F}_{k, t+1}) = {balanced blow-ups of TT_k}`

## Source correspondence

- `main.tex`:
  - Section 1 (``, lines 84–99): `walkExtremalNumber_base_eq_turanNumber`,
    `isWalkExtremal_iff_isBalancedBlowupTT_base`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_00212

open Finset Function Digraph

section AcyclicAndMissingHelpers

private noncomputable def missEdges {V : Type*} [Fintype V] (D : Digraph V) : Finset (Sym2 V) := by
  classical exact D.toSimpleGraphInclusiveᶜ.edgeFinset

private lemma mem_missEdges {V : Type*} [Fintype V] {D : Digraph V} {u v : V} :
    s(u, v) ∈ missEdges D ↔ u ≠ v ∧ ¬ D.Adj u v ∧ ¬ D.Adj v u := by
  classical
  have h1 : s(u, v) ∈ missEdges D ↔ D.toSimpleGraphInclusiveᶜ.Adj u v := by
    rw [missEdges, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  rw [h1, SimpleGraph.compl_adj, toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  tauto

private lemma isOrientationOf_toSimpleGraphInclusive_of_isAcyclic {V : Type*} {D : Digraph V}
    (hacyc : D.IsAcyclic) : D.IsOrientationOf D.toSimpleGraphInclusive := by
  rw [isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩
  · ext u v
    simp only [inf_adj, reverse_adj, bot_adj, iff_false, not_and]
    exact fun huv hvu ↦ hacyc.isOriented.not_adj_symm huv hvu
  · ext u v
    simp only [sup_adj, reverse_adj, SimpleGraph.toDigraph_adj, toSimpleGraphInclusive,
      SimpleGraph.fromRel_adj]
    exact ⟨fun h ↦ h.elim (fun huv ↦ ⟨hacyc.isLoopless.ne_of_adj huv, .inl huv⟩)
        (fun hvu ↦ ⟨(hacyc.isLoopless.ne_of_adj hvu).symm, .inr hvu⟩),
      fun ⟨_, h⟩ ↦ h⟩

private lemma card_missEdges_of_isAcyclic {V : Type*} [Fintype V] {D : Digraph V}
    (hacyc : D.IsAcyclic) :
    D.arcCount + #(missEdges D) = (Fintype.card V).choose 2 := by
  classical
  let G := D.toSimpleGraphInclusive
  have hori := isOrientationOf_toSimpleGraphInclusive_of_isAcyclic hacyc
  rw [hori.arcCount_eq_card_edgeFinset]
  have hmiss_eq : missEdges D = Gᶜ.edgeFinset := by
    ext e; simp only [missEdges, G, SimpleGraph.mem_edgeFinset]
  rw [hmiss_eq]
  have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with | _ a b =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj]
      at he1 he2
    exact he2.2 he1
  have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      SimpleGraph.compl_adj, SimpleGraph.top_adj]
    exact ⟨fun h ↦ h.elim G.ne_of_adj And.left, fun hne ↦ by
      by_cases hadj : G.Adj a b
      · exact .inl hadj
      · exact .inr ⟨hne, hadj⟩⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]

private lemma longestWalk_coloring_of_isAcyclic {V : Type*} {D : Digraph V}
    {k : ℕ} (hk : 0 < k)
    (hlen : ∀ (u v : V) (p : TauCeti.ArrowWalk D.AdjHom u v), p.length < k) :
    ∃ c : V → Fin k, ∀ u v : V, D.Adj u v → c u < c v := by
  let L : V → Set ℕ := fun v ↦
    {n : ℕ | ∃ (u : V) (p : TauCeti.ArrowWalk D.AdjHom u v), p.length = n}
  have hne : ∀ v : V, (L v).Nonempty := fun v ↦ ⟨0, v, .nil v, rfl⟩
  have hbdd : ∀ v : V, BddAbove (L v) := fun v ↦
    ⟨k - 1, by rintro n ⟨u, p, rfl⟩; have := hlen u v p; omega⟩
  let lenAt : V → ℕ := fun v ↦ sSup (L v)
  have hmem : ∀ v : V, lenAt v ∈ L v := fun v ↦ Nat.sSup_mem (hne v) (hbdd v)
  have hlt : ∀ v : V, lenAt v < k := fun v ↦ by
    obtain ⟨u, p, hp⟩ := hmem v
    exact hp ▸ hlen u v p
  refine ⟨fun v ↦ ⟨lenAt v, hlt v⟩, fun u v huv ↦ ?_⟩
  obtain ⟨w, p, hp⟩ := hmem u
  have hstep : lenAt u + 1 ∈ L v := ⟨w, p.cons ⟨huv⟩, congrArg (· + 1) hp⟩
  have hle : lenAt u + 1 ≤ lenAt v := le_csSup (hbdd v) hstep
  change lenAt u < lenAt v
  omega

private lemma exists_max_length_arrowWalk {V : Type*} [Finite V] {D : Digraph V} {k : ℕ}
    (hacyc : D.IsAcyclic)
    (hnot : ¬ ∀ (u v : V) (p : TauCeti.ArrowWalk D.AdjHom u v), p.length < k) :
    ∃ m : ℕ, k ≤ m ∧
      (∃ (u v : V) (p : TauCeti.ArrowWalk D.AdjHom u v), p.length = m) ∧
      (∀ (u v : V) (p : TauCeti.ArrowWalk D.AdjHom u v), p.length ≤ m) := by
  have := Fintype.ofFinite V
  push Not at hnot
  obtain ⟨u₀, v₀, p₀, hp₀⟩ := hnot
  let L : Set ℕ := {m : ℕ | ∃ (u v : V) (p : TauCeti.ArrowWalk D.AdjHom u v), p.length = m}
  have hne : L.Nonempty := ⟨p₀.length, u₀, v₀, p₀, rfl⟩
  have hbdd : BddAbove L := by
    refine ⟨Fintype.card V, ?_⟩
    rintro m ⟨u, v, p, rfl⟩
    have hnodup : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp (hacyc.isPath_arrowWalk p)
    have hlen : p.vertices.length = p.length + 1 :=
      @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ u v p
    have hcard := hnodup.length_le_card
    omega
  refine ⟨sSup L, le_csSup hbdd ⟨u₀, v₀, p₀, rfl⟩ |>.trans' hp₀,
    Nat.sSup_mem hne hbdd, fun u v p ↦ le_csSup hbdd ⟨u, v, p, rfl⟩⟩

private lemma walk_max_length_seq {V : Type*} {D : Digraph V} {m : ℕ}
    (hacyc : D.IsAcyclic) {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) (hp : p.length = m) :
    ∃ x : Fin (m + 1) → V, Function.Injective x ∧
      (∀ i : Fin m, D.Adj (x i.castSucc) (x i.succ)) ∧ x 0 = u ∧ x (Fin.last m) = v := by
  let w := walkOfLengthEquiv D m u v ⟨p, hp⟩
  refine ⟨w.1, fun a b hab ↦ ?_, w.2.2.2, w.2.1, w.2.2.1⟩
  have hnodup : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp (hacyc.isPath_arrowWalk p)
  have hlen : p.vertices.length = m + 1 :=
    (@Quiver.Path.vertices_length V ⟨D.AdjHom⟩ u v p).trans (congrArg (· + 1) hp)
  have ha : p.vertices[a.val]'(by omega) = p.vertices[b.val]'(by omega) := hab
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp ha)

private lemma not_adj_head_of_max_walk {V : Type*} {D : Digraph V} {m : ℕ}
    (x : Fin (m + 1) → V) (hx_adj : ∀ i : Fin m, D.Adj (x i.castSucc) (x i.succ))
    (hmax : ∀ (a b : V) (q : TauCeti.ArrowWalk D.AdjHom a b), q.length ≤ m)
    {y : V} (h : D.Adj y (x 0)) : False := by
  let w : Fin (m + 2) → V := fun j ↦ if j.val = 0 then y else x ⟨j.val - 1, by omega⟩
  have hw_cond : w 0 = y ∧ w (Fin.last (m + 1)) = x (Fin.last m) ∧
      ∀ i : Fin (m + 1), D.Adj (w i.castSucc) (w i.succ) := by
    refine ⟨by simp [w], ?_, fun i ↦ ?_⟩
    · dsimp only [w]
      rw [ite_eq_right (show (Fin.last (m + 1)).val ≠ 0 by simp)]
      exact congrArg x (Fin.ext (by simp))
    · change D.Adj (w ⟨i.val, by omega⟩) (w ⟨i.val + 1, by omega⟩)
      by_cases hi0 : i.val = 0
      · dsimp only [w]
        rw [ite_eq_left hi0, ite_eq_right (by omega)]
        have heq0 : (⟨i.val + 1 - 1, by omega⟩ : Fin (m + 1)) = 0 :=
          Fin.ext (by change i.val + 1 - 1 = 0; omega)
        rwa [heq0]
      · dsimp only [w]
        rw [ite_eq_right hi0, ite_eq_right (by omega)]
        have him : i.val - 1 < m := by omega
        have heq1 : (⟨i.val - 1, by omega⟩ : Fin (m + 1)) = (⟨i.val - 1, him⟩ : Fin m).castSucc :=
          rfl
        have heq2 : (⟨i.val + 1 - 1, by omega⟩ : Fin (m + 1)) = (⟨i.val - 1, him⟩ : Fin m).succ :=
          Fin.ext (by simp; omega)
        rw [heq1, heq2]
        exact hx_adj ⟨i.val - 1, him⟩
  let q := (walkOfLengthEquiv D (m + 1) y (x (Fin.last m))).symm ⟨w, hw_cond⟩
  have hq := hmax y (x (Fin.last m)) q.1
  have hq_len := q.2
  omega

private lemma not_adj_tail_of_max_walk {V : Type*} {D : Digraph V} {m : ℕ}
    (x : Fin (m + 1) → V) (hx_adj : ∀ i : Fin m, D.Adj (x i.castSucc) (x i.succ))
    (hmax : ∀ (a b : V) (q : TauCeti.ArrowWalk D.AdjHom a b), q.length ≤ m)
    {y : V} (h : D.Adj (x (Fin.last m)) y) : False := by
  let w : Fin (m + 2) → V := fun j ↦ if hlt : j.val < m + 1 then x ⟨j.val, hlt⟩ else y
  have hw_cond : w 0 = x 0 ∧ w (Fin.last (m + 1)) = y ∧
      ∀ i : Fin (m + 1), D.Adj (w i.castSucc) (w i.succ) := by
    refine ⟨by simp [w], by simp [w], fun i ↦ ?_⟩
    change D.Adj (w ⟨i.val, by omega⟩) (w ⟨i.val + 1, by omega⟩)
    by_cases hil : i.val + 1 < m + 1
    · simp only [w, show i.val < m + 1 by omega, hil, ↓reduceDIte]
      exact hx_adj ⟨i.val, by omega⟩
    · have hieq : i.val = m := by omega
      simp only [w, hieq, show m < m + 1 by omega, show ¬ m + 1 < m + 1 by omega, ↓reduceDIte]
      exact h
  let q := (walkOfLengthEquiv D (m + 1) (x 0) y).symm ⟨w, hw_cond⟩
  have hq := hmax (x 0) y q.1
  have hq_len := q.2
  omega

private lemma not_insert_of_max_walk {V : Type*} {D : Digraph V} {m : ℕ}
    (x : Fin (m + 1) → V) (hx_adj : ∀ i : Fin m, D.Adj (x i.castSucc) (x i.succ))
    (hmax : ∀ (a b : V) (q : TauCeti.ArrowWalk D.AdjHom a b), q.length ≤ m)
    {y : V} (r : Fin m) (hr1 : D.Adj (x r.castSucc) y) (hr2 : D.Adj y (x r.succ)) : False := by
  let w : Fin (m + 2) → V := fun j ↦
    if hlt : j.val ≤ r.val then x ⟨j.val, by omega⟩
    else if j.val = r.val + 1 then y
    else x ⟨j.val - 1, by omega⟩
  have hw_cond : w 0 = x 0 ∧ w (Fin.last (m + 1)) = x (Fin.last m) ∧
      ∀ i : Fin (m + 1), D.Adj (w i.castSucc) (w i.succ) := by
    refine ⟨by simp [w], ?_, fun i ↦ ?_⟩
    · dsimp only [w]
      rw [dite_eq_right (show ¬ (Fin.last (m + 1)).val ≤ r.val by simp only [Fin.val_last]; omega),
        ite_eq_right (show (Fin.last (m + 1)).val ≠ r.val + 1 by simp only [Fin.val_last]; omega)]
      exact congrArg x (Fin.ext (by simp))
    · change D.Adj (w ⟨i.val, by omega⟩) (w ⟨i.val + 1, by omega⟩)
      by_cases h1 : i.val + 1 ≤ r.val
      · simp only [w, show i.val ≤ r.val by omega, h1, ↓reduceDIte]
        exact hx_adj ⟨i.val, by omega⟩
      · by_cases h0 : i.val ≤ r.val
        · have hieq : i.val = r.val := by omega
          dsimp only [w]
          rw [dite_eq_left h0, dite_eq_right h1, ite_eq_left (by omega)]
          have heqr : (⟨i.val, by omega⟩ : Fin (m + 1)) = r.castSucc := Fin.ext hieq
          rwa [heqr]
        · by_cases h2 : i.val = r.val + 1
          · dsimp only [w]
            rw [dite_eq_right h0, ite_eq_left h2, dite_eq_right h1, ite_eq_right (by omega)]
            have heqr : (⟨i.val + 1 - 1, by omega⟩ : Fin (m + 1)) = r.succ :=
              Fin.ext (by change i.val + 1 - 1 = r.val + 1; omega)
            rwa [heqr]
          · dsimp only [w]
            rw [dite_eq_right h0, ite_eq_right h2, dite_eq_right h1, ite_eq_right (by omega)]
            have him : i.val - 1 < m := by omega
            have heq1 : (⟨i.val - 1, by omega⟩ : Fin (m + 1)) =
                (⟨i.val - 1, him⟩ : Fin m).castSucc := rfl
            have heq2 : (⟨i.val + 1 - 1, by omega⟩ : Fin (m + 1)) =
                (⟨i.val - 1, him⟩ : Fin m).succ := Fin.ext (by simp; omega)
            rw [heq1, heq2]
            exact hx_adj ⟨i.val - 1, him⟩
  let q := (walkOfLengthEquiv D (m + 1) (x 0) (x (Fin.last m))).symm ⟨w, hw_cond⟩
  have hq := hmax (x 0) (x (Fin.last m)) q.1
  have hq_len := q.2
  omega

private lemma exists_miss_on_max_walk {V : Type*} {D : Digraph V} {m : ℕ}
    (x : Fin (m + 1) → V)
    (hx_adj : ∀ i : Fin m, D.Adj (x i.castSucc) (x i.succ))
    (hmax : ∀ (a b : V) (q : TauCeti.ArrowWalk D.AdjHom a b), q.length ≤ m)
    {y : V} :
    ∃ i : Fin (m + 1), ¬ D.Adj y (x i) ∧ ¬ D.Adj (x i) y := by
  by_contra hnone
  push Not at hnone
  have hor : ∀ i : Fin (m + 1), D.Adj y (x i) ∨ D.Adj (x i) y := fun i ↦
    by_cases (fun h : D.Adj y (x i) ↦ .inl h) fun hn ↦ .inr (hnone i hn)
  have hnot0 : ¬ D.Adj y (x 0) := fun h ↦ not_adj_head_of_max_walk x hx_adj hmax h
  have hnot_last : ¬ D.Adj (x (Fin.last m)) y := fun h ↦ not_adj_tail_of_max_walk x hx_adj hmax h
  have hall : ∀ (r : ℕ) (hr : r < m + 1), D.Adj (x ⟨r, hr⟩) y := by
    intro r
    induction r with
    | zero => intro _; exact (hor 0).resolve_left hnot0
    | succ r' ih =>
      intro hr
      have hprev := ih (by omega)
      refine (hor ⟨r' + 1, hr⟩).resolve_left fun hyr ↦
        not_insert_of_max_walk x hx_adj hmax ⟨r', by omega⟩ hprev hyr
  exact hnot_last (hall m (Nat.lt_succ_self m))

end AcyclicAndMissingHelpers

section ZeroExcessWalk

private lemma prefix_suffix_of_unique_miss {V : Type*} {D : Digraph V} {k : ℕ}
    (x : Fin (k + 1) → V) (hx_adj : ∀ i : Fin k, D.Adj (x i.castSucc) (x i.succ))
    (hmax : ∀ (a b : V) (q : TauCeti.ArrowWalk D.AdjHom a b), q.length ≤ k)
    {y : V} (r : Fin (k + 1))
    (hmiss_only : ∀ i : Fin (k + 1), (¬ D.Adj y (x i) ∧ ¬ D.Adj (x i) y) ↔ i = r) :
    (∀ i : Fin (k + 1), i < r → D.Adj (x i) y) ∧
      (∀ i : Fin (k + 1), r < i → D.Adj y (x i)) := by
  have hnot0 : ¬ D.Adj y (x 0) := fun h ↦ not_adj_head_of_max_walk x hx_adj hmax h
  have hnot_last : ¬ D.Adj (x (Fin.last k)) y := fun h ↦ not_adj_tail_of_max_walk x hx_adj hmax h
  have hor_ne : ∀ (i : Fin (k + 1)), i ≠ r → D.Adj y (x i) ∨ D.Adj (x i) y := by
    intro i hi
    by_contra hnone
    push Not at hnone
    exact hi ((hmiss_only i).mp hnone)
  have hpref : ∀ (m : ℕ) (hm : m < r.val), D.Adj (x ⟨m, by omega⟩) y := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hne : (⟨0, by omega⟩ : Fin (k + 1)) ≠ r := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      exact (hor_ne ⟨0, by omega⟩ hne).resolve_left hnot0
    | succ m' ih =>
      intro hm
      have hprev := ih (by omega)
      have hne : (⟨m' + 1, by omega⟩ : Fin (k + 1)) ≠ r := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      exact (hor_ne ⟨m' + 1, by omega⟩ hne).resolve_left fun hyr ↦
        not_insert_of_max_walk x hx_adj hmax ⟨m', by omega⟩ hprev hyr
  have hsuff : ∀ (s : ℕ) (hs : s < k - r.val), D.Adj y (x ⟨k - s, by omega⟩) := by
    intro s
    induction s with
    | zero =>
      intro hs
      have hne : (⟨k - 0, by omega⟩ : Fin (k + 1)) ≠ r := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      have hlast' : (⟨k - 0, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp)
      exact (hor_ne ⟨k - 0, by omega⟩ hne).resolve_right (hlast'.symm ▸ hnot_last)
    | succ s' ih =>
      intro hs
      have hprev := ih (by omega)
      have hne : (⟨k - (s' + 1), by omega⟩ : Fin (k + 1)) ≠ r := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      refine (hor_ne ⟨k - (s' + 1), by omega⟩ hne).resolve_right fun hxy ↦ ?_
      have hidx : (⟨k - (s' + 1), by omega⟩ : Fin k).succ = ⟨k - s', by omega⟩ :=
        Fin.ext (by simp; omega)
      exact not_insert_of_max_walk x hx_adj hmax ⟨k - (s' + 1), by omega⟩ hxy (hidx ▸ hprev)
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · simpa using hpref i.val hi
  · have hlt : k - i.val < k - r.val := by change r.val < i.val at hi; omega
    have heq : (⟨k - (k - i.val), by omega⟩ : Fin (k + 1)) = i :=
      Fin.ext (by change k - (k - i.val) = i.val; omega)
    simpa [heq] using hsuff (k - i.val) hlt

private lemma miss_pos_strict_mono_of_adj {V : Type*} {D : Digraph V} {k : ℕ} (hk : 1 ≤ k)
    (x : Fin (k + 1) → V) (hx_adj : ∀ i : Fin k, D.Adj (x i.castSucc) (x i.succ))
    (hmax : ∀ (a b : V) (q : TauCeti.ArrowWalk D.AdjHom a b), q.length ≤ k)
    {y₁ y₂ : V} (hy₁₂ : D.Adj y₁ y₂) {r₁ r₂ : Fin (k + 1)}
    (hp₁ : (∀ i : Fin (k + 1), i < r₁ → D.Adj (x i) y₁) ∧
      (∀ i : Fin (k + 1), r₁ < i → D.Adj y₁ (x i)))
    (hp₂ : (∀ i : Fin (k + 1), i < r₂ → D.Adj (x i) y₂) ∧
      (∀ i : Fin (k + 1), r₂ < i → D.Adj y₂ (x i))) :
    r₁ < r₂ := by
  by_contra hle
  have hr₂₁ : r₂ ≤ r₁ := not_lt.mp hle
  rcases eq_or_lt_of_le hr₂₁ with rfl | hlt
  · by_cases hr0 : r₂.val = 0
    · let w : Fin (k + 2) → V := fun j ↦
        if j.val = 0 then y₁ else if j.val = 1 then y₂ else x ⟨j.val - 1, by omega⟩
      have hw_cond : w 0 = y₁ ∧ w (Fin.last (k + 1)) = x (Fin.last k) ∧
          ∀ i : Fin (k + 1), D.Adj (w i.castSucc) (w i.succ) := by
        refine ⟨by simp [w], ?_, fun i ↦ ?_⟩
        · dsimp only [w]
          rw [ite_eq_right (show (Fin.last (k + 1)).val ≠ 0 by simp),
            ite_eq_right (show (Fin.last (k + 1)).val ≠ 1 by simp; omega)]
          exact congrArg x (Fin.ext (by simp))
        · change D.Adj (w ⟨i.val, by omega⟩) (w ⟨i.val + 1, by omega⟩)
          by_cases h0 : i.val = 0
          · dsimp only [w]
            rw [ite_eq_left h0, ite_eq_right (by omega), ite_eq_left (by omega)]
            exact hy₁₂
          · by_cases h1 : i.val = 1
            · dsimp only [w]
              rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega)]
              have heq1 : (⟨i.val + 1 - 1, by omega⟩ : Fin (k + 1)) = ⟨1, by omega⟩ :=
                Fin.ext (by change i.val + 1 - 1 = 1; omega)
              rw [heq1]
              exact hp₂.2 ⟨1, by omega⟩ (by simp [Fin.lt_def, hr0])
            · dsimp only [w]
              rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right (by omega),
                ite_eq_right (by omega)]
              have him : i.val - 1 < k := by omega
              have heq1 : (⟨i.val - 1, by omega⟩ : Fin (k + 1)) =
                  (⟨i.val - 1, him⟩ : Fin k).castSucc := rfl
              have heq2 : (⟨i.val + 1 - 1, by omega⟩ : Fin (k + 1)) =
                  (⟨i.val - 1, him⟩ : Fin k).succ := Fin.ext (by simp; omega)
              rw [heq1, heq2]
              exact hx_adj ⟨i.val - 1, him⟩
      let q := (walkOfLengthEquiv D (k + 1) y₁ (x (Fin.last k))).symm ⟨w, hw_cond⟩
      have hq := hmax y₁ (x (Fin.last k)) q.1
      have hq_len := q.2
      omega
    · by_cases hrk : r₂.val = k
      · let w : Fin (k + 2) → V := fun j ↦
          if hlt : j.val < k then x ⟨j.val, by omega⟩
          else if j.val = k then y₁ else y₂
        have hw_cond : w 0 = x 0 ∧ w (Fin.last (k + 1)) = y₂ ∧
            ∀ i : Fin (k + 1), D.Adj (w i.castSucc) (w i.succ) := by
          refine ⟨by simp [w, show 0 < k by omega],
            by simp [w, show ¬ k + 1 < k by omega], fun i ↦ ?_⟩
          change D.Adj (w ⟨i.val, by omega⟩) (w ⟨i.val + 1, by omega⟩)
          by_cases h1 : i.val + 1 < k
          · simp only [w, show i.val < k by omega, h1, ↓reduceDIte]
            exact hx_adj ⟨i.val, by omega⟩
          · by_cases h0 : i.val < k
            · have hieq : i.val = k - 1 := by omega
              dsimp only [w]
              rw [dite_eq_left h0, dite_eq_right h1, ite_eq_left (by omega)]
              exact hp₁.1 ⟨i.val, by omega⟩ (by simp [Fin.lt_def, hrk]; omega)
            · dsimp only [w]
              rw [dite_eq_right h0, ite_eq_left (by omega), dite_eq_right h1,
                ite_eq_right (by omega)]
              exact hy₁₂
        let q := (walkOfLengthEquiv D (k + 1) (x 0) y₂).symm ⟨w, hw_cond⟩
        have hq := hmax (x 0) y₂ q.1
        have hq_len := q.2
        omega
      · let m := r₂.val
        let w : Fin (k + 2) → V := fun j ↦
          if hlt : j.val < m then x ⟨j.val, by omega⟩
          else if j.val = m then y₁
          else if j.val = m + 1 then y₂
          else x ⟨j.val - 1, by omega⟩
        have hw_cond : w 0 = x 0 ∧ w (Fin.last (k + 1)) = x (Fin.last k) ∧
            ∀ i : Fin (k + 1), D.Adj (w i.castSucc) (w i.succ) := by
          refine ⟨by simp [w, show 0 < m by omega], ?_, fun i ↦ ?_⟩
          · dsimp only [w]
            rw [dite_eq_right (show ¬ (Fin.last (k + 1)).val < m by simp; omega),
              ite_eq_right (show (Fin.last (k + 1)).val ≠ m by simp; omega),
              ite_eq_right (show (Fin.last (k + 1)).val ≠ m + 1 by simp; omega)]
            exact congrArg x (Fin.ext (by simp))
          · change D.Adj (w ⟨i.val, by omega⟩) (w ⟨i.val + 1, by omega⟩)
            by_cases h1 : i.val + 1 < m
            · simp only [w, show i.val < m by omega, h1, ↓reduceDIte]
              exact hx_adj ⟨i.val, by omega⟩
            · by_cases h0 : i.val < m
              · dsimp only [w]
                rw [dite_eq_left h0, dite_eq_right h1, ite_eq_left (by omega)]
                exact hp₁.1 ⟨i.val, by omega⟩ (by simp [Fin.lt_def, m, h0])
              · by_cases hm0 : i.val = m
                · dsimp only [w]
                  rw [dite_eq_right h0, ite_eq_left hm0, dite_eq_right h1,
                    ite_eq_right (by omega), ite_eq_left (by omega)]
                  exact hy₁₂
                · by_cases hm1 : i.val = m + 1
                  · dsimp only [w]
                    rw [dite_eq_right h0, ite_eq_right hm0, ite_eq_left hm1,
                      dite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by omega)]
                    exact hp₂.2 ⟨i.val + 1 - 1, by omega⟩ (by simp [Fin.lt_def, m, hm1])
                  · dsimp only [w]
                    rw [dite_eq_right h0, ite_eq_right hm0, ite_eq_right hm1,
                      dite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by omega)]
                    have him : i.val - 1 < k := by omega
                    have heq1 : (⟨i.val - 1, by omega⟩ : Fin (k + 1)) =
                        (⟨i.val - 1, him⟩ : Fin k).castSucc := rfl
                    have heq2 : (⟨i.val + 1 - 1, by omega⟩ : Fin (k + 1)) =
                        (⟨i.val - 1, him⟩ : Fin k).succ := Fin.ext (by simp; omega)
                    rw [heq1, heq2]
                    exact hx_adj ⟨i.val - 1, him⟩
        let q := (walkOfLengthEquiv D (k + 1) (x 0) (x (Fin.last k))).symm ⟨w, hw_cond⟩
        have hq := hmax (x 0) (x (Fin.last k)) q.1
        have hq_len := q.2
        omega
  · let m := r₂.val
    let w : Fin (k + 3) → V := fun j ↦
      if hlt : j.val ≤ m then x ⟨j.val, by omega⟩
      else if j.val = m + 1 then y₁
      else if j.val = m + 2 then y₂
      else x ⟨j.val - 2, by omega⟩
    have hw_cond : w 0 = x 0 ∧ w (Fin.last (k + 2)) = x (Fin.last k) ∧
        ∀ i : Fin (k + 2), D.Adj (w i.castSucc) (w i.succ) := by
      refine ⟨by simp [w], ?_, fun i ↦ ?_⟩
      · dsimp only [w]
        rw [dite_eq_right (show ¬ (Fin.last (k + 2)).val ≤ m by simp; omega),
          ite_eq_right (show (Fin.last (k + 2)).val ≠ m + 1 by simp; omega),
          ite_eq_right (show (Fin.last (k + 2)).val ≠ m + 2 by simp; omega)]
        exact congrArg x (Fin.ext (by simp))
      · change D.Adj (w ⟨i.val, by omega⟩) (w ⟨i.val + 1, by omega⟩)
        by_cases h1 : i.val + 1 ≤ m
        · simp only [w, show i.val ≤ m by omega, h1, ↓reduceDIte]
          exact hx_adj ⟨i.val, by omega⟩
        · by_cases h0 : i.val ≤ m
          · dsimp only [w]
            rw [dite_eq_left h0, dite_eq_right h1, ite_eq_left (by omega)]
            have hieq : i.val = m := by omega
            exact hp₁.1 ⟨i.val, by omega⟩ (by simp [hieq, m, hlt])
          · by_cases h2 : i.val = m + 1
            · dsimp only [w]
              rw [dite_eq_right h0, ite_eq_left h2, dite_eq_right h1,
                ite_eq_right (by omega), ite_eq_left (by omega)]
              exact hy₁₂
            · by_cases h3 : i.val = m + 2
              · dsimp only [w]
                rw [dite_eq_right h0, ite_eq_right h2, ite_eq_left h3,
                  dite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by omega)]
                exact hp₂.2 ⟨i.val + 1 - 2, by omega⟩ (by simp [Fin.lt_def, m, h3])
              · dsimp only [w]
                rw [dite_eq_right h0, ite_eq_right h2, ite_eq_right h3,
                  dite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by omega)]
                have him : i.val - 2 < k := by omega
                have heq1 : (⟨i.val - 2, by omega⟩ : Fin (k + 1)) =
                    (⟨i.val - 2, him⟩ : Fin k).castSucc := rfl
                have heq2 : (⟨i.val + 1 - 2, by omega⟩ : Fin (k + 1)) =
                    (⟨i.val - 2, him⟩ : Fin k).succ := Fin.ext (by simp; omega)
                rw [heq1, heq2]
                exact hx_adj ⟨i.val - 2, him⟩
    let q := (walkOfLengthEquiv D (k + 2) (x 0) (x (Fin.last k))).symm ⟨w, hw_cond⟩
    have hq := hmax (x 0) (x (Fin.last k)) q.1
    have hq_len := q.2
    omega

private lemma exists_good_Y_of_zero_excess {V : Type*} [Fintype V] {D : Digraph V} {k t : ℕ}
    (hk : 1 ≤ k) (hn : Fintype.card V = k + 5 + Nat.log 2 t)
    (hmiss_le : #(missEdges D) ≤ 5 + Nat.log 2 t)
    (x : Fin (k + 1) → V) (hx_inj : Function.Injective x)
    (hx_adj : ∀ i : Fin k, D.Adj (x i.castSucc) (x i.succ))
    (hmax : ∀ (a b : V) (q : TauCeti.ArrowWalk D.AdjHom a b), q.length ≤ k) :
    ∃ (Y_good : Finset V) (r : V → Fin (k + 1)),
      1 + Nat.log 2 t ≤ #Y_good ∧
      Set.InjOn r Y_good ∧
      (∀ y ∈ Y_good, y ∉ Set.range x) ∧
      (∀ y₁ ∈ Y_good, ∀ y₂ ∈ Y_good, y₁ ≠ y₂ → (D.Adj y₁ y₂ ↔ r y₁ < r y₂)) ∧
      (∀ y ∈ Y_good, r y ≠ 0 ∧ r y ≠ Fin.last k ∧
        (∀ i : Fin (k + 1), i < r y → D.Adj (x i) y) ∧
        (∀ i : Fin (k + 1), r y < i → D.Adj y (x i))) := by
  classical
  let V_P : Finset V := Finset.univ.image x
  let Y : Finset V := V_Pᶜ
  have hVP_card : #V_P = k + 1 := by
    rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
  have hY_card : #Y = 4 + Nat.log 2 t := by
    rw [Finset.card_compl, hVP_card, hn]
    omega
  have hy_not_range : ∀ y ∈ Y, y ∉ Set.range x := fun y hy ⟨i, hi⟩ ↦
    (mem_compl.mp hy) (mem_image.mpr ⟨i, mem_univ i, hi⟩)
  let E_YY := (missEdges D).filter fun e ↦ ∀ z ∈ e, z ∈ Y
  let E_YP := (missEdges D).filter fun e ↦ (∃ z ∈ e, z ∈ Y) ∧ (∃ z ∈ e, z ∈ V_P)
  have hdisj_E : Disjoint E_YY E_YP := by
    refine Finset.disjoint_filter.mpr fun e _ h1 h2 ↦ ?_
    obtain ⟨z, hze, hzP⟩ := h2.2
    exact (mem_compl.mp (h1 z hze)) hzP
  have hsub_E : E_YY ∪ E_YP ⊆ missEdges D :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum_E : #E_YY + #E_YP ≤ 5 + Nat.log 2 t := by
    rw [← Finset.card_union_of_disjoint hdisj_E]
    exact (Finset.card_le_card hsub_E).trans hmiss_le
  let missIdx (y : V) : Finset (Fin (k + 1)) :=
    Finset.univ.filter fun i ↦ s(y, x i) ∈ missEdges D
  have hmiss_pos : ∀ y ∈ Y, 1 ≤ #(missIdx y) := fun y hy ↦ by
    obtain ⟨i, hi1, hi2⟩ := exists_miss_on_max_walk x hx_adj hmax (y := y)
    refine Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, ?_⟩⟩
    exact mem_missEdges.mpr ⟨fun h ↦ hy_not_range y hy ⟨i, h.symm⟩, hi1, hi2⟩
  have hEYP_eq : E_YP = Y.biUnion fun y ↦ (missIdx y).image fun i ↦ s(y, x i) := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [E_YP, mem_filter, Sym2.mem_iff, mem_biUnion, mem_image, missIdx, mem_univ, true_and]
    constructor
    · rintro ⟨hab, ⟨y, rfl | rfl, hy⟩, ⟨z, rfl | rfl, hz⟩⟩
      · exact absurd hz (mem_compl.mp hy)
      · obtain ⟨i, -, rfl⟩ := mem_image.mp hz
        exact ⟨y, hy, i, hab, rfl⟩
      · obtain ⟨i, -, rfl⟩ := mem_image.mp hz
        exact ⟨y, hy, i, by rwa [Sym2.eq_swap], Sym2.eq_swap⟩
      · exact absurd hz (mem_compl.mp hy)
    · rintro ⟨y, hy, i, hi, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hi, ⟨y, .inl rfl, hy⟩, ⟨x i, .inr rfl, mem_image_of_mem x (mem_univ i)⟩⟩
      · exact ⟨by rwa [Sym2.eq_swap], ⟨y, .inr rfl, hy⟩,
          ⟨x i, .inl rfl, mem_image_of_mem x (mem_univ i)⟩⟩
  have hEYP_card : #E_YP = ∑ y ∈ Y, #(missIdx y) := by
    rw [hEYP_eq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun y hy ↦ Finset.card_image_of_injOn fun i₁ _ i₂ _ h ↦ ?_
      rcases Sym2.eq_iff.mp h with ⟨_, hx⟩ | ⟨hyx, _⟩
      · exact hx_inj hx
      · exact (hy_not_range y hy ⟨i₂, hyx.symm⟩).elim
    · intro y₁ hy₁ y₂ hy₂ hne
      refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
      obtain ⟨i₁, -, rfl⟩ := mem_image.mp he₁
      obtain ⟨i₂, -, heq⟩ := mem_image.mp he₂
      rcases Sym2.eq_iff.mp heq with ⟨hy, _⟩ | ⟨hy, _⟩
      · exact hne hy.symm
      · exact hy_not_range y₂ hy₂ ⟨i₁, hy.symm⟩
  let badP : Finset V := Y.filter fun y ↦ 2 ≤ #(missIdx y)
  have hEYP_ge : #Y + #badP ≤ #E_YP := by
    have hsplit : ∑ y ∈ Y \ badP, #(missIdx y) + ∑ y ∈ badP, #(missIdx y) =
        ∑ y ∈ Y, #(missIdx y) := Finset.sum_sdiff (Finset.filter_subset _ Y)
    have h1 : 2 * #badP ≤ ∑ y ∈ badP, #(missIdx y) := by
      calc
        2 * #badP = ∑ _y ∈ badP, 2 := by simp [mul_comm]
        _ ≤ ∑ y ∈ badP, #(missIdx y) := Finset.sum_le_sum fun y hy ↦ (mem_filter.mp hy).2
    have h2 : #(Y \ badP) ≤ ∑ y ∈ Y \ badP, #(missIdx y) := by
      calc
        #(Y \ badP) = ∑ _y ∈ Y \ badP, 1 := by simp
        _ ≤ ∑ y ∈ Y \ badP, #(missIdx y) :=
          Finset.sum_le_sum fun y hy ↦ hmiss_pos y (mem_sdiff.mp hy).1
    have h3 : #badP + #(Y \ badP) = #Y := by
      rw [add_comm]
      exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ Y)
    omega
  have hbad_sum : #E_YY + #badP ≤ 1 := by omega
  have hex_badY : ∃ badY : Finset V, badY ⊆ Y ∧ #badY ≤ 1 ∧ badP ⊆ badY ∧
      ∀ e ∈ E_YY, ∃ z ∈ badY, z ∈ e := by
    by_cases hE0 : E_YY = ∅
    · refine ⟨badP, Finset.filter_subset _ Y, by omega, Subset.rfl, fun e he ↦ ?_⟩
      rw [hE0] at he
      exact absurd he (Finset.notMem_empty e)
    · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hE0
      have hEYY_pos : 1 ≤ #E_YY := Finset.card_pos.mpr ⟨e₀, he₀⟩
      have hbadP0 : badP = ∅ := Finset.card_eq_zero.mp (by omega)
      have hEYY_1 : #E_YY = 1 := by omega
      obtain ⟨e₁, he₁⟩ := Finset.card_eq_one.mp hEYY_1
      induction e₀ using Sym2.ind with | _ a₀ b₀ =>
      have ha₀_mem : a₀ ∈ s(a₀, b₀) := Sym2.mem_mk_left a₀ b₀
      have ha₀_Y : a₀ ∈ Y := (mem_filter.mp he₀).2 a₀ ha₀_mem
      refine ⟨{a₀}, Finset.singleton_subset_iff.mpr ha₀_Y, by simp, by simp [hbadP0],
        fun e he ↦ ?_⟩
      have he_eq : e = s(a₀, b₀) := by
        have h1 : e ∈ ({e₁} : Finset (Sym2 V)) := he₁ ▸ he
        have h0 : s(a₀, b₀) ∈ ({e₁} : Finset (Sym2 V)) := he₁ ▸ he₀
        exact (mem_singleton.mp h1).trans (mem_singleton.mp h0).symm
      exact ⟨a₀, mem_singleton_self _, he_eq ▸ ha₀_mem⟩
  obtain ⟨badY, hbadY_sub, hbadY_card, hbadP_sub, hbadY_hit⟩ := hex_badY
  let Y' := Y \ badY
  have hY'_card : 3 + Nat.log 2 t ≤ #Y' := by
    have := Finset.card_sdiff_add_card_eq_card hbadY_sub
    change #Y' + #badY = #Y at this
    omega
  let r (y : V) : Fin (k + 1) := if h : (missIdx y).Nonempty then h.choose else 0
  have hr_spec : ∀ y ∈ Y', ∀ i : Fin (k + 1),
      (¬ D.Adj y (x i) ∧ ¬ D.Adj (x i) y) ↔ i = r y := by
    intro y hy i
    have hyY : y ∈ Y := (mem_sdiff.mp hy).1
    have hnot_badP : y ∉ badP := fun h ↦ (mem_sdiff.mp hy).2 (hbadP_sub h)
    have hlt2 : #(missIdx y) < 2 := by
      by_contra hge
      exact hnot_badP (mem_filter.mpr ⟨hyY, not_lt.mp hge⟩)
    have hpos := hmiss_pos y hyY
    have h1 : #(missIdx y) = 1 := by omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    have hne : (missIdx y).Nonempty := ⟨a, ha ▸ mem_singleton_self a⟩
    have hr_eq : r y = a := by
      have hch : hne.choose ∈ missIdx y := hne.choose_spec
      have hch' : hne.choose ∈ ({a} : Finset (Fin (k + 1))) := ha ▸ hch
      have hca : hne.choose = a := mem_singleton.mp hch'
      dsimp only [r]
      rw [dite_eq_left hne]
      exact hca
    have him : i ∈ missIdx y ↔ ¬ D.Adj y (x i) ∧ ¬ D.Adj (x i) y := by
      simp only [missIdx, mem_filter, mem_univ, true_and, mem_missEdges]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ hy_not_range y hyY ⟨i, heq.symm⟩, h⟩⟩
    rw [← him, ha, mem_singleton, hr_eq]
  have hps : ∀ y ∈ Y', (∀ i : Fin (k + 1), i < r y → D.Adj (x i) y) ∧
      (∀ i : Fin (k + 1), r y < i → D.Adj y (x i)) := fun y hy ↦
    prefix_suffix_of_unique_miss x hx_adj hmax (r y) (hr_spec y hy)
  have hY'_tourn : ∀ y₁ ∈ Y', ∀ y₂ ∈ Y', y₁ ≠ y₂ → D.Adj y₁ y₂ ∨ D.Adj y₂ y₁ := by
    intro y₁ hy₁ y₂ hy₂ hne
    by_contra hnone
    push Not at hnone
    have he_mem : s(y₁, y₂) ∈ E_YY := by
      refine mem_filter.mpr ⟨mem_missEdges.mpr ⟨hne, hnone.1, hnone.2⟩, fun z hz ↦ ?_⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact (mem_sdiff.mp hy₁).1
      · exact (mem_sdiff.mp hy₂).1
    obtain ⟨z, hz_bad, hz_e⟩ := hbadY_hit _ he_mem
    rcases Sym2.mem_iff.mp hz_e with rfl | rfl
    · exact (mem_sdiff.mp hy₁).2 hz_bad
    · exact (mem_sdiff.mp hy₂).2 hz_bad
  have hr_mono : ∀ y₁ ∈ Y', ∀ y₂ ∈ Y', y₁ ≠ y₂ → D.Adj y₁ y₂ → r y₁ < r y₂ :=
    fun y₁ hy₁ y₂ hy₂ _ hadj ↦ miss_pos_strict_mono_of_adj hk x hx_adj hmax hadj
      (hps y₁ hy₁) (hps y₂ hy₂)
  have hr_iff : ∀ y₁ ∈ Y', ∀ y₂ ∈ Y', y₁ ≠ y₂ → (D.Adj y₁ y₂ ↔ r y₁ < r y₂) := by
    intro y₁ hy₁ y₂ hy₂ hne
    refine ⟨hr_mono y₁ hy₁ y₂ hy₂ hne, fun hlt ↦ ?_⟩
    rcases hY'_tourn y₁ hy₁ y₂ hy₂ hne with h | h
    · exact h
    · exact absurd (lt_trans hlt (hr_mono y₂ hy₂ y₁ hy₁ hne.symm h)) (lt_irrefl _)
  have hr_inj : Set.InjOn r Y' := fun y₁ hy₁ y₂ hy₂ heq ↦ by
    by_contra hne
    have hne' : y₁ ≠ y₂ := hne
    rcases hY'_tourn y₁ hy₁ y₂ hy₂ hne' with h | h
    · exact (hr_mono y₁ hy₁ y₂ hy₂ hne' h).ne heq
    · exact (hr_mono y₂ hy₂ y₁ hy₁ hne'.symm h).ne heq.symm
  let Y_bad0 := Y'.filter fun y ↦ r y = 0
  let Y_badk := Y'.filter fun y ↦ r y = Fin.last k
  have hbad0_card : #Y_bad0 ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
    hr_inj (mem_filter.mp ha).1 (mem_filter.mp hb).1
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hbadk_card : #Y_badk ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
    hr_inj (mem_filter.mp ha).1 (mem_filter.mp hb).1
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  let Y_good := Y'.filter fun y ↦ r y ≠ 0 ∧ r y ≠ Fin.last k
  have hsub_good : Y' ⊆ Y_good ∪ (Y_bad0 ∪ Y_badk) := fun y hy ↦ by
    by_cases h0 : r y = 0
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hy, h0⟩))
    · by_cases hk' : r y = Fin.last k
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hy, hk'⟩))
      · exact mem_union_left _ (mem_filter.mpr ⟨hy, h0, hk'⟩)
  have hgood_card : 1 + Nat.log 2 t ≤ #Y_good := by
    have hle := (Finset.card_le_card hsub_good).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    omega
  refine ⟨Y_good, r, hgood_card, hr_inj.mono (Finset.filter_subset _ _),
    fun y hy ↦ hy_not_range y (mem_sdiff.mp (mem_filter.mp hy).1).1,
    fun y₁ hy₁ y₂ hy₂ hne ↦ hr_iff y₁ (mem_filter.mp hy₁).1 y₂ (mem_filter.mp hy₂).1 hne,
    fun y hy ↦ ?_⟩
  have hy' := (mem_filter.mp hy).1
  exact ⟨(mem_filter.mp hy).2.1, (mem_filter.mp hy).2.2, (hps y hy').1, (hps y hy').2⟩

private lemma not_isWalkFamilyFree_zero_excess_base {V : Type*} [Fintype V] {D : Digraph V}
    {k t : ℕ} (hk : 1 ≤ k) (hn : Fintype.card V = k + 5 + Nat.log 2 t)
    (hmiss_le : #(missEdges D) ≤ 5 + Nat.log 2 t)
    (x : Fin (k + 1) → V) (hx_inj : Function.Injective x)
    (hx_adj : ∀ i : Fin k, D.Adj (x i.castSucc) (x i.succ))
    (hmax : ∀ (a b : V) (q : TauCeti.ArrowWalk D.AdjHom a b), q.length ≤ k) :
    ¬ IsWalkFamilyFree D k (t + 1) := by
  classical
  obtain ⟨Y_good, r, hgood_card, hr_inj, hy_not_range, hadj_iff, hr_props⟩ :=
    exists_good_Y_of_zero_excess hk hn hmiss_le x hx_inj hx_adj hmax
  let q := 1 + Nat.log 2 t
  have hpow : t + 1 ≤ 2 ^ q := by
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) t
    have hq : q = Nat.log 2 t + 1 := add_comm 1 (Nat.log 2 t)
    rw [hq]
    omega
  obtain ⟨f_sub, hf_inj⟩ := exists_inj_fin_two_pow_to_subset (S := Y_good) hgood_card
  let embS : Fin (t + 1) → {S : Finset V // S ⊆ Y_good} :=
    fun j ↦ f_sub ⟨j.val, j.isLt.trans_le hpow⟩
  have hemb_inj : Function.Injective embS := fun j₁ j₂ h ↦
    Fin.ext (congrArg (@Fin.val (2 ^ q)) (hf_inj h))
  let w_of (S : Finset V) (i : Fin (k + 1)) : V :=
    if h : ∃ y ∈ S, r y = i then h.choose else x i
  have hw_at : ∀ (S : Finset V), S ⊆ Y_good → ∀ y ∈ S, w_of S (r y) = y := by
    intro S hS y hy
    have hex : ∃ z ∈ S, r z = r y := ⟨y, hy, rfl⟩
    have hspec := hex.choose_spec
    simp only [w_of, hex, ↓reduceDIte]
    exact hr_inj (hS hspec.1) (hS hy) hspec.2
  have hw_miss : ∀ (S : Finset V), S ⊆ Y_good → ∀ y ∈ Y_good, y ∉ S →
      w_of S (r y) = x (r y) := by
    intro S hS y hy hyS
    have hnot : ¬ ∃ z ∈ S, r z = r y := by
      rintro ⟨z, hzS, hrz⟩
      exact hyS ((hr_inj (hS hzS) hy hrz) ▸ hzS)
    simp only [w_of, hnot, ↓reduceDIte]
  let seq : Fin (t + 1) → Fin (k + 1) → V := fun j i ↦ w_of (embS j).1 i
  rw [isWalkFamilyFree_iff_not_exists_fin_seq]
  push Not
  refine ⟨x 0, x (Fin.last k), seq, fun j₁ j₂ heq ↦ hemb_inj (Subtype.ext ?_), fun j ↦ ?_⟩
  · ext y
    by_cases hy : y ∈ Y_good
    · constructor <;> intro hyj
      · by_contra hyj'
        have h1 := hw_at _ (embS j₁).2 y hyj
        have h2 := hw_miss _ (embS j₂).2 y hy hyj'
        have hval := congrFun heq (r y)
        change w_of (embS j₁).1 (r y) = w_of (embS j₂).1 (r y) at hval
        rw [h1, h2] at hval
        exact hy_not_range y hy ⟨r y, hval.symm⟩
      · by_contra hyj'
        have h1 := hw_miss _ (embS j₁).2 y hy hyj'
        have h2 := hw_at _ (embS j₂).2 y hyj
        have hval := congrFun heq (r y)
        change w_of (embS j₁).1 (r y) = w_of (embS j₂).1 (r y) at hval
        rw [h1, h2] at hval
        exact hy_not_range y hy ⟨r y, hval⟩
    · exact ⟨fun h ↦ absurd ((embS j₁).2 h) hy, fun h ↦ absurd ((embS j₂).2 h) hy⟩
  · let S := (embS j).1
    have hS : S ⊆ Y_good := (embS j).2
    refine ⟨?_, ?_, fun i ↦ ?_⟩
    · have hnot : ¬ ∃ y ∈ S, r y = 0 := by rintro ⟨y, hy, h0⟩; exact (hr_props y (hS hy)).1 h0
      simp only [seq, w_of, S, hnot, ↓reduceDIte]
    · have hnot : ¬ ∃ y ∈ S, r y = Fin.last k := by
        rintro ⟨y, hy, hk'⟩; exact (hr_props y (hS hy)).2.1 hk'
      simp only [seq, w_of, S, hnot, ↓reduceDIte]
    · have hlt_i : i.castSucc < i.succ := Fin.castSucc_lt_succ
      by_cases h1 : ∃ y₁ ∈ S, r y₁ = i.castSucc <;> by_cases h2 : ∃ y₂ ∈ S, r y₂ = i.succ
      · obtain ⟨y₁, hy₁, hr₁⟩ := h1
        obtain ⟨y₂, hy₂, hr₂⟩ := h2
        have hne : y₁ ≠ y₂ := fun h ↦ hlt_i.ne (hr₁.symm.trans (h ▸ hr₂))
        change D.Adj (w_of S i.castSucc) (w_of S i.succ)
        rw [← hr₁, ← hr₂, hw_at S hS y₁ hy₁, hw_at S hS y₂ hy₂]
        exact (hadj_iff y₁ (hS hy₁) y₂ (hS hy₂) hne).mpr (by rw [hr₁, hr₂]; exact hlt_i)
      · obtain ⟨y₁, hy₁, hr₁⟩ := h1
        change D.Adj (w_of S i.castSucc) (w_of S i.succ)
        have hw1 : w_of S i.castSucc = y₁ := hr₁ ▸ hw_at S hS y₁ hy₁
        have hw2 : w_of S i.succ = x i.succ := by simp only [w_of, h2, ↓reduceDIte]
        rw [hw1, hw2]
        exact (hr_props y₁ (hS hy₁)).2.2.2 i.succ (hr₁ ▸ hlt_i)
      · obtain ⟨y₂, hy₂, hr₂⟩ := h2
        change D.Adj (w_of S i.castSucc) (w_of S i.succ)
        have hw1 : w_of S i.castSucc = x i.castSucc := by simp only [w_of, h1, ↓reduceDIte]
        have hw2 : w_of S i.succ = y₂ := hr₂ ▸ hw_at S hS y₂ hy₂
        rw [hw1, hw2]
        exact (hr_props y₂ (hS hy₂)).2.2.1 i.castSucc (hr₂ ▸ hlt_i)
      · change D.Adj (w_of S i.castSucc) (w_of S i.succ)
        simp only [w_of, h1, h2, ↓reduceDIte]
        exact hx_adj i

end ZeroExcessWalk

section PositiveExcessWalk

private lemma le_choose_of_one_le_lt {n s : ℕ} (hs : 1 ≤ s) (hsn : s < n) :
    n ≤ n.choose s := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hs with rfl | hs2
    · simp
    · rcases eq_or_lt_of_le (by omega : s ≤ n) with rfl | hlt
      · rw [Nat.choose_succ_self_right]
      · obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
        rw [Nat.choose_succ_succ]
        have h1 : n ≤ n.choose (r + 1) := ih (by omega) hlt
        have h2 : 1 ≤ n.choose r := Nat.choose_pos (by omega)
        have h3 : n.choose r.succ = n.choose (r + 1) := rfl
        omega

private lemma not_adj_back_of_walk {V : Type*} {D : Digraph V} {m : ℕ}
    (hacyc : D.IsAcyclic) (x : Fin (m + 1) → V)
    (hx_adj : ∀ i : Fin m, D.Adj (x i.castSucc) (x i.succ)) :
    ∀ {a b : Fin (m + 1)}, a < b → ¬ D.Adj (x b) (x a) := by
  have hreach : ∀ d : ℕ, ∀ (a b : Fin (m + 1)), b.val = a.val + d →
      Relation.ReflTransGen D.Adj (x a) (x b) := by
    intro d
    induction d with
    | zero =>
      intro a b h
      have : a = b := Fin.ext (by omega)
      subst this
      exact .refl
    | succ d ih =>
      intro a b h
      let c : Fin (m + 1) := ⟨a.val + d, by omega⟩
      have h1 : Relation.ReflTransGen D.Adj (x a) (x c) := ih a c rfl
      have hstep := hx_adj ⟨a.val + d, by omega⟩
      have heq : (⟨a.val + d + 1, by omega⟩ : Fin (m + 1)) = b := Fin.ext h.symm
      exact h1.tail (heq ▸ hstep)
  intro a b hab hadj
  have htg : Relation.TransGen D.Adj (x b) (x b) :=
    Relation.TransGen.head'_iff.mpr ⟨x a, hadj, hreach (b.val - a.val) a b (by omega)⟩
  exact hacyc (x b) htg

private lemma epp_card_le_of_pos_excess {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {k t s : ℕ} (hn : Fintype.card V = k + 5 + Nat.log 2 t)
    (hmiss_le : #(missEdges D) ≤ 5 + Nat.log 2 t)
    (x : Fin (k + s + 1) → V) (hx_inj : Function.Injective x)
    (hx_adj : ∀ i : Fin (k + s), D.Adj (x i.castSucc) (x i.succ))
    (hmax : ∀ (a b : V) (q : TauCeti.ArrowWalk D.AdjHom a b), q.length ≤ k + s) :
    s ≤ 4 + Nat.log 2 t ∧
      #((missEdges D).filter fun e ↦ ∀ z ∈ e, z ∈ Finset.univ.image x) ≤ s + 1 := by
  let V_P : Finset V := Finset.univ.image x
  let Y : Finset V := V_Pᶜ
  have hVP_card : #V_P = k + s + 1 := by
    rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
  have hVP_le : #V_P ≤ Fintype.card V := by simpa using Finset.card_le_univ V_P
  have hs_le : s ≤ 4 + Nat.log 2 t := by omega
  have hY_card : #Y = 4 + Nat.log 2 t - s := by
    rw [Finset.card_compl, hVP_card, hn]
    omega
  have hy_not_range : ∀ y ∈ Y, y ∉ Set.range x := fun y hy ⟨i, hi⟩ ↦
    (mem_compl.mp hy) (mem_image.mpr ⟨i, mem_univ i, hi⟩)
  let E_PP := (missEdges D).filter fun e ↦ ∀ z ∈ e, z ∈ V_P
  let E_YP := (missEdges D).filter fun e ↦ (∃ z ∈ e, z ∈ Y) ∧ (∃ z ∈ e, z ∈ V_P)
  have hdisj : Disjoint E_PP E_YP := Finset.disjoint_filter.mpr fun e _ h1 h2 ↦ by
    obtain ⟨z, hze, hzY⟩ := h2.1
    exact (mem_compl.mp hzY) (h1 z hze)
  have hsum : #E_PP + #E_YP ≤ 5 + Nat.log 2 t := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))).trans hmiss_le
  have hY_le_EYP : #Y ≤ #E_YP := by
    have hex_miss : ∀ y ∈ Y, ∃ i : Fin (k + s + 1), s(y, x i) ∈ E_YP := fun y hy ↦ by
      obtain ⟨i, hi1, hi2⟩ := exists_miss_on_max_walk x hx_adj hmax (y := y)
      refine ⟨i, mem_filter.mpr ⟨mem_missEdges.mpr ⟨fun h ↦ hy_not_range y hy ⟨i, h.symm⟩,
        hi1, hi2⟩, ⟨y, Sym2.mem_mk_left _ _, hy⟩,
        ⟨x i, Sym2.mem_mk_right _ _, mem_image_of_mem x (mem_univ i)⟩⟩⟩
    let f (y : V) : Sym2 V := if h : y ∈ Y then s(y, x (hex_miss y h).choose) else s(y, y)
    refine Finset.card_le_card_of_injOn f (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hy₂ heq ↦ ?_)
    · have hy' : y ∈ Y := hy
      change f y ∈ E_YP
      dsimp only [f]
      rw [dite_eq_left hy']
      exact (hex_miss y hy').choose_spec
    · have hy₁' : y₁ ∈ Y := hy₁
      have hy₂' : y₂ ∈ Y := hy₂
      dsimp only [f] at heq
      rw [dite_eq_left hy₁', dite_eq_left hy₂'] at heq
      rcases Sym2.eq_iff.mp heq with ⟨hy, _⟩ | ⟨hy, _⟩
      · exact hy
      · exact (hy_not_range y₁ hy₁' ⟨_, hy.symm⟩).elim
  exact ⟨hs_le, by dsimp only [E_PP, V_P] at hsum; omega⟩

private lemma not_isWalkFamilyFree_pos_excess_choose {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {k t s : ℕ} (hacyc : D.IsAcyclic) (hs1 : 1 ≤ s) (hsk : s ≤ k - 3)
    (ht_le : t + 1 ≤ k - 2) (x : Fin (k + s + 1) → V)
    (hEPP : #((missEdges D).filter fun e ↦ ∀ z ∈ e, z ∈ Finset.univ.image x) ≤ s + 1)
    (hx_inj : Function.Injective x)
    (hx_adj : ∀ i : Fin (k + s), D.Adj (x i.castSucc) (x i.succ)) :
    ¬ IsWalkFamilyFree D k (t + 1) := by
  classical
  let V_P : Finset V := Finset.univ.image x
  let E_PP := (missEdges D).filter fun e ↦ ∀ z ∈ e, z ∈ V_P
  let R : Finset ℕ := (Finset.Icc 1 (k + s - 1)).filter fun i ↦
    ∃ h : i - 1 < k + s + 1, ∃ b : Fin (k + s + 1), i ≤ b.val ∧ ¬ D.Adj (x ⟨i - 1, h⟩) (x b)
  have hR_le : #R ≤ #E_PP := by
    let pickB (i : ℕ) (hi : i ∈ R) : Fin (k + s + 1) := (mem_filter.mp hi).2.choose_spec.choose
    have hpick_spec (i : ℕ) (hi : i ∈ R) :
        i ≤ (pickB i hi).val ∧
          ¬ D.Adj (x ⟨i - 1, (mem_filter.mp hi).2.choose⟩) (x (pickB i hi)) :=
      (mem_filter.mp hi).2.choose_spec.choose_spec
    let f (i : ℕ) : Sym2 V :=
      if hi : i ∈ R then s(x ⟨i - 1, (mem_filter.mp hi).2.choose⟩, x (pickB i hi))
      else s(x 0, x 0)
    refine Finset.card_le_card_of_injOn f (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
    · have hi' : i ∈ R := hi
      have hiI := Finset.mem_Icc.mp (mem_filter.mp hi').1
      have hsp := hpick_spec i hi'
      have hlt : (⟨i - 1, (mem_filter.mp hi').2.choose⟩ : Fin (k + s + 1)) < pickB i hi' := by
        simp [Fin.lt_def]; omega
      have hne : x ⟨i - 1, (mem_filter.mp hi').2.choose⟩ ≠ x (pickB i hi') := hx_inj.ne hlt.ne
      have hnback := not_adj_back_of_walk hacyc x hx_adj hlt
      change f i ∈ E_PP
      dsimp only [f]
      rw [dite_eq_left hi']
      refine mem_filter.mpr ⟨mem_missEdges.mpr ⟨hne, hsp.2, hnback⟩, fun z hz ↦ ?_⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact mem_image_of_mem x (mem_univ _)
    · have hi₁' : i₁ ∈ R := hi₁
      have hi₂' : i₂ ∈ R := hi₂
      have hi1I := Finset.mem_Icc.mp (mem_filter.mp hi₁').1
      have hi2I := Finset.mem_Icc.mp (mem_filter.mp hi₂').1
      have hsp1 := hpick_spec i₁ hi₁'
      have hsp2 := hpick_spec i₂ hi₂'
      dsimp only [f] at heq
      rw [dite_eq_left hi₁', dite_eq_left hi₂'] at heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have h1v : i₁ - 1 = i₂ - 1 := congrArg Fin.val (hx_inj h1)
        omega
      · have h1v : i₁ - 1 = (pickB i₂ hi₂').val := congrArg Fin.val (hx_inj h1)
        have h2v : (pickB i₁ hi₁').val = i₂ - 1 := congrArg Fin.val (hx_inj h2)
        omega
  let G : Finset ℕ := Finset.Icc 1 (k + s - 1) \ R
  have hG_card : k - 2 ≤ #G := by
    have hR_sub : R ⊆ Finset.Icc 1 (k + s - 1) := Finset.filter_subset _ _
    have hs1' := Finset.card_sdiff_add_card_eq_card hR_sub
    have hIcc : #(Finset.Icc 1 (k + s - 1)) = k + s - 1 := by simp
    change #G + #R = #(Finset.Icc 1 (k + s - 1)) at hs1'
    have hE_le : #E_PP ≤ s + 1 := hEPP
    omega
  have hchoose : t + 1 ≤ #(G.powersetCard s) := by
    rw [Finset.card_powersetCard]
    exact ht_le.trans (hG_card.trans (le_choose_of_one_le_lt hs1 (by omega)))
  let e_pow : Fin (#(G.powersetCard s)) ≃ G.powersetCard s :=
    ((Fintype.equivFin (G.powersetCard s)).trans (finCongr (Fintype.card_coe _))).symm
  let pickS : Fin (t + 1) → Finset ℕ := fun j ↦ (e_pow ⟨j.val, j.isLt.trans_le hchoose⟩).1
  have hpickS_mem : ∀ j, pickS j ∈ G.powersetCard s := fun j ↦ (e_pow _).2
  have hpickS_inj : Function.Injective pickS := fun j₁ j₂ h ↦
    Fin.ext (congrArg (@Fin.val (#(G.powersetCard s))) (e_pow.injective (Subtype.ext h)))
  let keepSet (S : Finset ℕ) : Finset (Fin (k + s + 1)) :=
    Finset.univ.filter fun a ↦ a.val ∉ S
  have hkeep_card (S : Finset ℕ) (hS : S ∈ G.powersetCard s) : #(keepSet S) = k + 1 := by
    obtain ⟨hSG, hScard⟩ := mem_powersetCard.mp hS
    let Sfin : Finset (Fin (k + s + 1)) := Finset.univ.filter fun a ↦ a.val ∈ S
    have hSfin_eq : #Sfin = #S := by
      refine Finset.card_bij (fun a _ ↦ a.val) (fun a ha ↦ (mem_filter.mp ha).2)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun n hn ↦ ?_)
      have hnI := Finset.mem_Icc.mp (mem_sdiff.mp (hSG hn)).1
      exact ⟨⟨n, by omega⟩, mem_filter.mpr ⟨mem_univ _, hn⟩, rfl⟩
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (k + s + 1)))) (p := fun a ↦ a.val ∈ S)
    simp only [Finset.card_univ, Fintype.card_fin] at hsplit
    change #Sfin + #(keepSet S) = k + s + 1 at hsplit
    omega
  let w_of (j : Fin (t + 1)) : Fin (k + 1) → V :=
    fun r ↦ x ((keepSet (pickS j)).orderEmbOfFin (hkeep_card (pickS j) (hpickS_mem j)) r)
  rw [isWalkFamilyFree_iff_not_exists_fin_seq]
  push Not
  refine ⟨x 0, x (Fin.last (k + s)), w_of, fun j₁ j₂ heq ↦ hpickS_inj ?_, fun j ↦ ?_⟩
  · let emb₁ := (keepSet (pickS j₁)).orderEmbOfFin (hkeep_card _ (hpickS_mem j₁))
    let emb₂ := (keepSet (pickS j₂)).orderEmbOfFin (hkeep_card _ (hpickS_mem j₂))
    have hset : keepSet (pickS j₁) = keepSet (pickS j₂) := by
      have h1 : (keepSet (pickS j₁) : Set (Fin (k + s + 1))) = Set.range emb₁ :=
        (Finset.range_orderEmbOfFin _ _).symm
      have h2 : (keepSet (pickS j₂) : Set (Fin (k + s + 1))) = Set.range emb₂ :=
        (Finset.range_orderEmbOfFin _ _).symm
      apply Finset.coe_injective
      rw [h1, h2]
      ext a
      simp only [Set.mem_range]
      constructor
      · rintro ⟨r, rfl⟩
        have hval : x (emb₁ r) = x (emb₂ r) := congrFun heq r
        exact ⟨r, (hx_inj hval).symm⟩
      · rintro ⟨r, rfl⟩
        have hval : x (emb₁ r) = x (emb₂ r) := congrFun heq r
        exact ⟨r, hx_inj hval⟩
    have hSG₁ := (mem_powersetCard.mp (hpickS_mem j₁)).1
    have hSG₂ := (mem_powersetCard.mp (hpickS_mem j₂)).1
    ext n
    by_cases hn_lt : n < k + s + 1
    · have he := Finset.ext_iff.mp hset ⟨n, hn_lt⟩
      simpa [keepSet] using he.not
    · refine ⟨fun hn ↦ absurd (Finset.mem_Icc.mp (mem_sdiff.mp (hSG₁ hn)).1).2 (by omega),
        fun hn ↦ absurd (Finset.mem_Icc.mp (mem_sdiff.mp (hSG₂ hn)).1).2 (by omega)⟩
  · let S := pickS j
    let hSm := hpickS_mem j
    have hSG := (mem_powersetCard.mp hSm).1
    let emb := (keepSet S).orderEmbOfFin (hkeep_card S hSm)
    have hmem_range : ∀ a : Fin (k + s + 1), a ∈ keepSet S → ∃ r : Fin (k + 1), emb r = a := by
      intro a ha
      have ha' : a ∈ (keepSet S : Set (Fin (k + s + 1))) := ha
      rwa [← Finset.range_orderEmbOfFin (keepSet S) (hkeep_card S hSm)] at ha'
    have h0_mem : (0 : Fin (k + s + 1)) ∈ keepSet S := by
      simp only [keepSet, mem_filter, mem_univ, true_and, Fin.val_zero]
      intro h0S
      have := (Finset.mem_Icc.mp (mem_sdiff.mp (hSG h0S)).1).1
      omega
    have hlast_mem : Fin.last (k + s) ∈ keepSet S := by
      simp only [keepSet, mem_filter, mem_univ, true_and, Fin.val_last]
      intro hlS
      have := (Finset.mem_Icc.mp (mem_sdiff.mp (hSG hlS)).1).2
      omega
    have hemb0 : emb 0 = 0 := by
      by_contra hne
      obtain ⟨r, hr⟩ := hmem_range 0 h0_mem
      have hpos : (0 : Fin (k + 1)) < r := Fin.pos_iff_ne_zero.mpr fun hz ↦ hne (hz ▸ hr)
      exact (Fin.zero_le (emb 0)).not_gt (hr ▸ emb.strictMono hpos)
    have hemb_last : emb (Fin.last k) = Fin.last (k + s) := by
      by_contra hne
      obtain ⟨r, hr⟩ := hmem_range (Fin.last (k + s)) hlast_mem
      have hlt : r < Fin.last k := lt_of_le_of_ne (Fin.le_last r) fun hl ↦ hne (hl ▸ hr)
      exact (Fin.le_last (emb (Fin.last k))).not_gt (hr ▸ emb.strictMono hlt)
    refine ⟨by simp [w_of, S, emb, hemb0], by simp [w_of, S, emb, hemb_last], fun i ↦ ?_⟩
    change D.Adj (x (emb i.castSucc)) (x (emb i.succ))
    have hlt_i : i.castSucc < i.succ := Fin.castSucc_lt_succ
    have hlt : emb i.castSucc < emb i.succ := emb.strictMono hlt_i
    by_cases hcon : (emb i.succ).val = (emb i.castSucc).val + 1
    · have hieq : (emb i.castSucc).val < k + s := by omega
      have h1 : (⟨(emb i.castSucc).val, hieq⟩ : Fin (k + s)).castSucc = emb i.castSucc := rfl
      have h2 : (⟨(emb i.castSucc).val, hieq⟩ : Fin (k + s)).succ = emb i.succ := Fin.ext hcon.symm
      rw [← h1, ← h2]
      exact hx_adj ⟨(emb i.castSucc).val, hieq⟩
    · have hgap : (emb i.castSucc).val + 1 < (emb i.succ).val := by
        change (emb i.castSucc).val < (emb i.succ).val at hlt; omega
      let mid : Fin (k + s + 1) := ⟨(emb i.castSucc).val + 1, by omega⟩
      have hmid_not : mid ∉ keepSet S := by
        intro hmem
        obtain ⟨r, hr⟩ := hmem_range mid hmem
        have hlt1 : i.castSucc < r :=
          emb.strictMono.lt_iff_lt.mp (by rw [hr]; simp [Fin.lt_def, mid])
        have hlt2 : r < i.succ :=
          emb.strictMono.lt_iff_lt.mp (by rw [hr]; change mid.val < (emb i.succ).val; omega)
        have hr1 : i.val < r.val := hlt1
        have hr2 : r.val < i.val + 1 := hlt2
        omega
      have hmid_S : mid.val ∈ S := by
        simpa [keepSet, mem_filter, mem_univ] using hmid_not
      have hmid_G := hSG hmid_S
      have hnot_R : mid.val ∉ R := (mem_sdiff.mp hmid_G).2
      have hmid_I := (mem_sdiff.mp hmid_G).1
      simp only [R, mem_filter, hmid_I, true_and] at hnot_R
      push Not at hnot_R
      have hmid_lt : mid.val - 1 < k + s + 1 := by have := mid.isLt; omega
      have hsub := hnot_R hmid_lt (emb i.succ) (by change (emb i.castSucc).val + 1 ≤ _; omega)
      have heq0 : (⟨mid.val - 1, hmid_lt⟩ : Fin (k + s + 1)) = emb i.castSucc :=
        Fin.ext (by simp [mid])
      exact heq0 ▸ hsub

private lemma not_isWalkFamilyFree_of_chordDisjointTemplates {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {k s m : ℕ}
    (x : Fin (k + s + 1) → V) (hx_inj : Function.Injective x)
    (hx_adj : ∀ i : Fin (k + s), D.Adj (x i.castSucc) (x i.succ))
    (hback : ∀ {a b : Fin (k + s + 1)}, a < b → ¬ D.Adj (x b) (x a))
    (hEPP : #((missEdges D).filter fun e ↦ ∀ z ∈ e, z ∈ Finset.univ.image x) + 2 ≤ m)
    (T : Fin m → Fin (k + 1) → Fin (k + s + 1))
    (hT0 : ∀ j, T j 0 = 0) (hTk : ∀ j, T j (Fin.last k) = Fin.last (k + s))
    (hT_mono : ∀ j (i : Fin k), T j i.castSucc < T j i.succ)
    (hT_inj : Function.Injective T)
    (hT_disj : ∀ j₁ j₂ : Fin m, ∀ i₁ i₂ : Fin k,
      (T j₁ i₁.castSucc).val + 1 < (T j₁ i₁.succ).val →
      (T j₂ i₂.castSucc).val + 1 < (T j₂ i₂.succ).val →
      s(T j₁ i₁.castSucc, T j₁ i₁.succ) = s(T j₂ i₂.castSucc, T j₂ i₂.succ) → j₁ = j₂) :
    ¬ IsWalkFamilyFree D k 2 := by
  classical
  let E_PP := (missEdges D).filter fun e ↦ ∀ z ∈ e, z ∈ Finset.univ.image x
  let BadJ : Finset (Fin m) :=
    Finset.univ.filter fun j ↦ ∃ i : Fin k, ¬ D.Adj (x (T j i.castSucc)) (x (T j i.succ))
  let pickI (j : Fin m) (hj : j ∈ BadJ) : Fin k := (mem_filter.mp hj).2.choose
  have hpick_spec (j : Fin m) (hj : j ∈ BadJ) :
      ¬ D.Adj (x (T j (pickI j hj).castSucc)) (x (T j (pickI j hj).succ)) :=
    (mem_filter.mp hj).2.choose_spec
  have hpick_gap (j : Fin m) (hj : j ∈ BadJ) :
      (T j (pickI j hj).castSucc).val + 1 < (T j (pickI j hj).succ).val := by
    have hlt := hT_mono j (pickI j hj)
    change (T j (pickI j hj).castSucc).val < (T j (pickI j hj).succ).val at hlt
    by_contra hle
    have hcon : (T j (pickI j hj).succ).val = (T j (pickI j hj).castSucc).val + 1 := by omega
    have hlt_ks : (T j (pickI j hj).castSucc).val < k + s := by omega
    have h1 : (⟨(T j (pickI j hj).castSucc).val, hlt_ks⟩ : Fin (k + s)).castSucc =
        T j (pickI j hj).castSucc := rfl
    have h2 : (⟨(T j (pickI j hj).castSucc).val, hlt_ks⟩ : Fin (k + s)).succ =
        T j (pickI j hj).succ := Fin.ext hcon.symm
    exact hpick_spec j hj (h1 ▸ h2 ▸ hx_adj ⟨(T j (pickI j hj).castSucc).val, hlt_ks⟩)
  let f (j : Fin m) : Sym2 V :=
    if hj : j ∈ BadJ then s(x (T j (pickI j hj).castSucc), x (T j (pickI j hj).succ))
    else s(x 0, x 0)
  have hBad_le : #BadJ ≤ #E_PP := by
    refine Finset.card_le_card_of_injOn f (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
    · have hj' : j ∈ BadJ := hj
      have hlt := hT_mono j (pickI j hj')
      change f j ∈ E_PP
      dsimp only [f]
      rw [dite_eq_left hj']
      refine mem_filter.mpr ⟨mem_missEdges.mpr ⟨hx_inj.ne hlt.ne, hpick_spec j hj', hback hlt⟩,
        fun z hz ↦ ?_⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact mem_image_of_mem x (mem_univ _)
    · have hj₁' : j₁ ∈ BadJ := hj₁
      have hj₂' : j₂ ∈ BadJ := hj₂
      dsimp only [f] at heq
      rw [dite_eq_left hj₁', dite_eq_left hj₂'] at heq
      have hsym : s(T j₁ (pickI j₁ hj₁').castSucc, T j₁ (pickI j₁ hj₁').succ) =
          s(T j₂ (pickI j₂ hj₂').castSucc, T j₂ (pickI j₂ hj₂').succ) := by
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hx_inj h1, hx_inj h2]
        · rw [hx_inj h1, hx_inj h2, Sym2.eq_swap]
      exact hT_disj j₁ j₂ (pickI j₁ hj₁') (pickI j₂ hj₂')
        (hpick_gap j₁ hj₁') (hpick_gap j₂ hj₂') hsym
  have hGood_ge : 2 ≤ #BadJᶜ := by
    have hcc := Finset.card_compl BadJ
    rw [Fintype.card_fin] at hcc
    have hE_eq : #E_PP + 2 ≤ m := hEPP
    omega
  obtain ⟨j₀, hj₀, j₁, hj₁, hjne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) hGood_ge)
  have hgood_adj : ∀ j ∈ BadJᶜ, ∀ i : Fin k, D.Adj (x (T j i.castSucc)) (x (T j i.succ)) := by
    intro j hj
    have hnot : j ∉ BadJ := mem_compl.mp hj
    simp only [BadJ, mem_filter, mem_univ, true_and] at hnot
    push Not at hnot
    exact hnot
  rw [isWalkFamilyFree_iff_not_exists_fin_seq]
  push Not
  refine ⟨x 0, x (Fin.last (k + s)), fun r i ↦ x (T (if r = 0 then j₀ else j₁) i),
    fun r₁ r₂ heq ↦ ?_, fun r ↦ ?_⟩
  · fin_cases r₁ <;> fin_cases r₂
    · rfl
    · exact absurd (hT_inj (funext fun i ↦ hx_inj (congrFun heq i))) hjne
    · exact absurd (hT_inj (funext fun i ↦ hx_inj (congrFun heq i))).symm hjne
    · rfl
  · fin_cases r
    · exact ⟨by simp [hT0], by simp [hTk], hgood_adj j₀ hj₀⟩
    · exact ⟨by simp [hT0], by simp [hTk], hgood_adj j₁ hj₁⟩

private def tpl64 : Fin 7 → Fin 7 → Fin 11 := fun j r ↦
  match j with
  | 0 => #[0, 5, 6, 7, 8, 9, 10][r]
  | 1 => #[0, 1, 6, 7, 8, 9, 10][r]
  | 2 => #[0, 1, 2, 7, 8, 9, 10][r]
  | 3 => #[0, 1, 2, 3, 8, 9, 10][r]
  | 4 => #[0, 1, 2, 3, 4, 9, 10][r]
  | 5 => #[0, 1, 2, 3, 4, 5, 10][r]
  | 6 => #[0, 3, 4, 5, 6, 7, 10][r]

private def tpl53 : Fin 6 → Fin 6 → Fin 9 := fun j r ↦
  match j with
  | 0 => #[0, 4, 5, 6, 7, 8][r]
  | 1 => #[0, 1, 5, 6, 7, 8][r]
  | 2 => #[0, 1, 2, 6, 7, 8][r]
  | 3 => #[0, 1, 2, 3, 7, 8][r]
  | 4 => #[0, 1, 2, 3, 4, 8][r]
  | 5 => #[0, 2, 4, 5, 6, 8][r]

private def tpl54 : Fin 7 → Fin 6 → Fin 10 := fun j r ↦
  match j with
  | 0 => #[0, 5, 6, 7, 8, 9][r]
  | 1 => #[0, 1, 6, 7, 8, 9][r]
  | 2 => #[0, 1, 2, 7, 8, 9][r]
  | 3 => #[0, 1, 2, 3, 8, 9][r]
  | 4 => #[0, 1, 2, 3, 4, 9][r]
  | 5 => #[0, 3, 4, 5, 6, 9][r]
  | 6 => #[0, 2, 3, 6, 7, 9][r]

private lemma tpl64_valid :
    (∀ j, tpl64 j 0 = 0) ∧ (∀ j, tpl64 j (Fin.last 6) = Fin.last 10) ∧
    (∀ j (i : Fin 6), tpl64 j i.castSucc < tpl64 j i.succ) ∧
    (∀ j₁ j₂ : Fin 7, (∀ r, tpl64 j₁ r = tpl64 j₂ r) → j₁ = j₂) ∧
    (∀ j₁ j₂ : Fin 7, ∀ i₁ i₂ : Fin 6,
      (tpl64 j₁ i₁.castSucc).val + 1 < (tpl64 j₁ i₁.succ).val →
      (tpl64 j₂ i₂.castSucc).val + 1 < (tpl64 j₂ i₂.succ).val →
      (tpl64 j₁ i₁.castSucc = tpl64 j₂ i₂.castSucc ∧ tpl64 j₁ i₁.succ = tpl64 j₂ i₂.succ) ∨
      (tpl64 j₁ i₁.castSucc = tpl64 j₂ i₂.succ ∧ tpl64 j₁ i₁.succ = tpl64 j₂ i₂.castSucc) →
      j₁ = j₂) := by decide

private lemma tpl53_valid :
    (∀ j, tpl53 j 0 = 0) ∧ (∀ j, tpl53 j (Fin.last 5) = Fin.last 8) ∧
    (∀ j (i : Fin 5), tpl53 j i.castSucc < tpl53 j i.succ) ∧
    (∀ j₁ j₂ : Fin 6, (∀ r, tpl53 j₁ r = tpl53 j₂ r) → j₁ = j₂) ∧
    (∀ j₁ j₂ : Fin 6, ∀ i₁ i₂ : Fin 5,
      (tpl53 j₁ i₁.castSucc).val + 1 < (tpl53 j₁ i₁.succ).val →
      (tpl53 j₂ i₂.castSucc).val + 1 < (tpl53 j₂ i₂.succ).val →
      (tpl53 j₁ i₁.castSucc = tpl53 j₂ i₂.castSucc ∧ tpl53 j₁ i₁.succ = tpl53 j₂ i₂.succ) ∨
      (tpl53 j₁ i₁.castSucc = tpl53 j₂ i₂.succ ∧ tpl53 j₁ i₁.succ = tpl53 j₂ i₂.castSucc) →
      j₁ = j₂) := by decide

private lemma tpl54_valid :
    (∀ j, tpl54 j 0 = 0) ∧ (∀ j, tpl54 j (Fin.last 5) = Fin.last 9) ∧
    (∀ j (i : Fin 5), tpl54 j i.castSucc < tpl54 j i.succ) ∧
    (∀ j₁ j₂ : Fin 7, (∀ r, tpl54 j₁ r = tpl54 j₂ r) → j₁ = j₂) ∧
    (∀ j₁ j₂ : Fin 7, ∀ i₁ i₂ : Fin 5,
      (tpl54 j₁ i₁.castSucc).val + 1 < (tpl54 j₁ i₁.succ).val →
      (tpl54 j₂ i₂.castSucc).val + 1 < (tpl54 j₂ i₂.succ).val →
      (tpl54 j₁ i₁.castSucc = tpl54 j₂ i₂.castSucc ∧ tpl54 j₁ i₁.succ = tpl54 j₂ i₂.succ) ∨
      (tpl54 j₁ i₁.castSucc = tpl54 j₂ i₂.succ ∧ tpl54 j₁ i₁.succ = tpl54 j₂ i₂.castSucc) →
      j₁ = j₂) := by decide

private lemma not_isWalkFamilyFree_pos_excess_base {V : Type*} [Fintype V] {D : Digraph V}
    {k t s : ℕ} (hacyc : D.IsAcyclic) (hk5 : 5 ≤ k)
    (hk : max (2 * t + 1) (2 * aHalf t + 3) ≤ k ∨ t = 1) (ht : 1 ≤ t)
    (hn : Fintype.card V = k + 5 + Nat.log 2 t)
    (hmiss_le : #(missEdges D) ≤ 5 + Nat.log 2 t)
    (hs1 : 1 ≤ s) (x : Fin (k + s + 1) → V) (hx_inj : Function.Injective x)
    (hx_adj : ∀ i : Fin (k + s), D.Adj (x i.castSucc) (x i.succ))
    (hmax : ∀ (a b : V) (q : TauCeti.ArrowWalk D.AdjHom a b), q.length ≤ k + s) :
    ¬ IsWalkFamilyFree D k (t + 1) := by
  classical
  obtain ⟨hs_le, hEPP⟩ := epp_card_le_of_pos_excess hn hmiss_le x hx_inj hx_adj hmax
  by_cases hsk : s ≤ k - 3
  · have ht_le : t + 1 ≤ k - 2 := by
      rcases hk with hmax_k | rfl
      · have ha3 := three_le_aHalf ht
        have := le_max_left (2 * t + 1) (2 * aHalf t + 3)
        have := le_max_right (2 * t + 1) (2 * aHalf t + 3)
        omega
      · omega
    exact not_isWalkFamilyFree_pos_excess_choose hacyc hs1 hsk ht_le x hEPP hx_inj hx_adj
  · have ht1 : t = 1 := by
      rcases hk with hmax_k | rfl
      · exfalso
        have : 7 + Nat.log 2 t ≤ k := by
          by_cases ht3 : t ≤ 3
          · have hlog3 : Nat.log 2 3 = 1 := by decide
            have hlog : Nat.log 2 t ≤ 1 := (Nat.log_mono_right ht3).trans_eq hlog3
            have ha3 := three_le_aHalf ht
            have := le_max_right (2 * t + 1) (2 * aHalf t + 3)
            omega
          · have h2le : 2 ≤ Nat.log 2 t := Nat.le_log_of_pow_le (by decide) (by omega)
            have hq : ∀ m : ℕ, 2 ≤ m → m + 6 ≤ 2 * 2 ^ m := by
              intro m hm
              induction m, hm using Nat.le_induction with
              | base => norm_num
              | succ m hm ih => rw [pow_succ]; omega
            have hpow : 2 ^ Nat.log 2 t ≤ t := Nat.pow_log_le_self 2 (by omega)
            have := le_max_left (2 * t + 1) (2 * aHalf t + 3)
            have := hq (Nat.log 2 t) h2le
            omega
        omega
      · rfl
    subst ht1
    have hlog1 : Nat.log 2 1 = 0 := by decide
    rw [hlog1, add_zero] at hs_le
    have hcases : (k = 6 ∧ s = 4) ∨ (k = 5 ∧ s = 3) ∨ (k = 5 ∧ s = 4) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine not_isWalkFamilyFree_of_chordDisjointTemplates x hx_inj hx_adj
        (not_adj_back_of_walk hacyc x hx_adj) (by omega) tpl64
        tpl64_valid.1 tpl64_valid.2.1 tpl64_valid.2.2.1
        (fun _ _ h ↦ tpl64_valid.2.2.2.1 _ _ (congrFun h))
        (fun j₁ j₂ i₁ i₂ h1 h2 hsym ↦
          tpl64_valid.2.2.2.2 j₁ j₂ i₁ i₂ h1 h2 (Sym2.eq_iff.mp hsym))
    · refine not_isWalkFamilyFree_of_chordDisjointTemplates x hx_inj hx_adj
        (not_adj_back_of_walk hacyc x hx_adj) (by omega) tpl53
        tpl53_valid.1 tpl53_valid.2.1 tpl53_valid.2.2.1
        (fun _ _ h ↦ tpl53_valid.2.2.2.1 _ _ (congrFun h))
        (fun j₁ j₂ i₁ i₂ h1 h2 hsym ↦
          tpl53_valid.2.2.2.2 j₁ j₂ i₁ i₂ h1 h2 (Sym2.eq_iff.mp hsym))
    · refine not_isWalkFamilyFree_of_chordDisjointTemplates x hx_inj hx_adj
        (not_adj_back_of_walk hacyc x hx_adj) (by omega) tpl54
        tpl54_valid.1 tpl54_valid.2.1 tpl54_valid.2.2.1
        (fun _ _ h ↦ tpl54_valid.2.2.2.1 _ _ (congrFun h))
        (fun j₁ j₂ i₁ i₂ h1 h2 hsym ↦
          tpl54_valid.2.2.2.2 j₁ j₂ i₁ i₂ h1 h2 (Sym2.eq_iff.mp hsym))

end PositiveExcessWalk

section MainBaseTheorem

private lemma five_add_log_le_k {k t : ℕ} (ht : 1 ≤ t) (hk5 : 5 ≤ k)
    (hk : max (2 * t + 1) (2 * aHalf t + 3) ≤ k ∨ t = 1) :
    5 + Nat.log 2 t ≤ k := by
  rcases hk with h | rfl
  · by_cases ht3 : t ≤ 3
    · have hlog3 : Nat.log 2 3 = 1 := by decide
      have hlog : Nat.log 2 t ≤ 1 := (Nat.log_mono_right ht3).trans_eq hlog3
      have ha3 := three_le_aHalf ht
      omega
    · have h2le : 2 ≤ Nat.log 2 t := Nat.le_log_of_pow_le (by decide) (by omega)
      have hq : ∀ m : ℕ, 2 ≤ m → m + 4 ≤ 2 * 2 ^ m := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ m hm ih => rw [pow_succ]; omega
      have hpow : 2 ^ Nat.log 2 t ≤ t := Nat.pow_log_le_self 2 (by omega)
      have := hq (Nat.log 2 t) h2le
      have := le_max_left (2 * t + 1) (2 * aHalf t + 3)
      omega
  · have : Nat.log 2 1 = 0 := by decide
    omega

/-- Any `\mathscr{F}_{k, t+1}`-free digraph of base order `n₀ = k + 5 + Nat.log 2 t`
(`1 ≤ t`, `5 ≤ k`, `max (2 * t + 1) (2 * aHalf t + 3) ≤ k ∨ t = 1`) with at least
`SimpleGraph.turanNumber n₀ k` arcs is a balanced blow-up of the transitive tournament of order
`k`. -/
theorem isBalancedBlowupTT_base_of_isWalkFamilyFree {V : Type*} [Fintype V] {D : Digraph V}
    {k t : ℕ} (ht : 1 ≤ t) (hk5 : 5 ≤ k)
    (hk : max (2 * t + 1) (2 * aHalf t + 3) ≤ k ∨ t = 1)
    (hn : Fintype.card V = k + 5 + Nat.log 2 t)
    (hfree : IsWalkFamilyFree D k (t + 1))
    (harc : SimpleGraph.turanNumber (Fintype.card V) k ≤ D.arcCount) :
    IsBalancedBlowupTT D k := by
  have hacyc := isAcyclic_base_of_isWalkFamilyFree ht hk5 hk hn hfree harc
  have hr₀_le := five_add_log_le_k ht hk5 hk
  have hturan_eq : SimpleGraph.turanNumber (Fintype.card V) k =
      (Fintype.card V).choose 2 - (5 + Nat.log 2 t) := by
    rw [hn, add_assoc]
    exact turanNumber_add_le_eq (by omega) hr₀_le
  have hcompl_eq := card_missEdges_of_isAcyclic hacyc
  have hmiss_le : #(missEdges D) ≤ 5 + Nat.log 2 t := by
    rw [hturan_eq] at harc
    omega
  have hwalk_lt : ∀ (u v : V) (p : TauCeti.ArrowWalk D.AdjHom u v), p.length < k := by
    by_contra hnot
    obtain ⟨m, hkm, ⟨u₀, v₀, p₀, hp₀⟩, hmax⟩ := exists_max_length_arrowWalk hacyc hnot
    obtain ⟨x, hx_inj, hx_adj, -, -⟩ := walk_max_length_seq hacyc p₀ hp₀
    rcases eq_or_lt_of_le hkm with rfl | hgt
    · exact not_isWalkFamilyFree_zero_excess_base (by omega) hn hmiss_le
        x hx_inj hx_adj hmax hfree
    · obtain ⟨s, rfl⟩ : ∃ s, m = k + s := ⟨m - k, by omega⟩
      exact not_isWalkFamilyFree_pos_excess_base hacyc hk5 hk ht hn hmiss_le
        (by omega) x hx_inj hx_adj hmax hfree
  obtain ⟨c, hc⟩ := longestWalk_coloring_of_isAcyclic (by omega) hwalk_lt
  exact isBalancedBlowupTT_of_strictOrder_of_turanNumber_le (by omega) c hc harc

/-- Exact base-order Turán extremal number: for `1 ≤ t`, `5 ≤ k`,
`max (2 * t + 1) (2 * aHalf t + 3) ≤ k ∨ t = 1`, and `n₀ = k + 5 + Nat.log 2 t`,
`walkExtremalNumber n₀ k (t + 1) = SimpleGraph.turanNumber n₀ k`. -/
theorem walkExtremalNumber_base_eq_turanNumber {k t : ℕ} (ht : 1 ≤ t) (hk5 : 5 ≤ k)
    (hk : max (2 * t + 1) (2 * aHalf t + 3) ≤ k ∨ t = 1) :
    walkExtremalNumber (k + 5 + Nat.log 2 t) k (t + 1) =
      SimpleGraph.turanNumber (k + 5 + Nat.log 2 t) k := by
  refine le_antisymm ((walkExtremalNumber_le_iff (.inl (by omega))).mpr fun D hfree ↦ ?_)
    (turanNumber_le_walkExtremalNumber _ (by omega) (by omega))
  by_cases harc : SimpleGraph.turanNumber (k + 5 + Nat.log 2 t) k ≤ D.arcCount
  · have hbal := isBalancedBlowupTT_base_of_isWalkFamilyFree ht hk5 hk (Fintype.card_fin _) hfree
      (by simpa [Fintype.card_fin] using harc)
    have heq := hbal.arcCount_eq_turanNumber
    simpa [Fintype.card_fin] using heq.le
  · omega

/-- Base-order extremal characterization: at order `n₀ = k + 5 + Nat.log 2 t` (`1 ≤ t`, `5 ≤ k`,
`max (2 * t + 1) (2 * aHalf t + 3) ≤ k ∨ t = 1`), `D ∈ EX(n₀, \mathscr{F}_{k, t+1})` if and
only if `D` is a balanced blow-up of the transitive tournament of order `k`. -/
theorem isWalkExtremal_iff_isBalancedBlowupTT_base {V : Type*} [Fintype V] {D : Digraph V}
    {k t : ℕ} (ht : 1 ≤ t) (hk5 : 5 ≤ k)
    (hk : max (2 * t + 1) (2 * aHalf t + 3) ≤ k ∨ t = 1)
    (hn : Fintype.card V = k + 5 + Nat.log 2 t) :
    IsWalkExtremal D k (t + 1) ↔ IsBalancedBlowupTT D k := by
  have hex := walkExtremalNumber_base_eq_turanNumber ht hk5 hk
  constructor
  · rintro ⟨hfree, harc⟩
    have hge : SimpleGraph.turanNumber (Fintype.card V) k ≤ D.arcCount := by
      rw [harc, hn, hex]
    exact isBalancedBlowupTT_base_of_isWalkFamilyFree ht hk5 hk hn hfree hge
  · intro hbal
    exact hbal.isWalkExtremal_of_le (by omega) (by rw [hn, hex])

end MainBaseTheorem

end Papers.arxiv_2106_00212
