module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Jozef Širáň,
   "Fragments in symmetric configurations with block size 3", arXiv:2108.06795,
   https://arxiv.org/abs/2108.06795. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06795.VPlus10Gadget

/-!
# Recursive Construction of Triangle-Free Symmetric Configurations (`G ↦ G^*`)

Formalization in Lean under standard Lean axioms of the girth-`8` preservation proof for the
`20`-vertex gadget attachment `vplus10Graph G c` (`G ↦ G^*`) and the recursive `v ↦ v + 5`
(`2v ↦ 2v + 10`) inductive step from Section 2 of Erskine, Griggs, and Širáň, *"Fragments in
symmetric configurations with block size 3"* (`arXiv:2108.06795v1`, `arXiv:2108.06795`).

## Main declarations

- `Papers.arxiv_2108_06795.eight_le_egirth_vplus10Graph`,
  `Papers.arxiv_2108_06795.egirth_vplus10Graph_le_eight`,
  `Papers.arxiv_2108_06795.egirth_vplus10Graph_eq_eight`:
  every cycle in `vplus10Graph G c` has length at least `8`, and the extended girth equals `8`.
- `Papers.arxiv_2108_06795.proposition_vplus10`,
  `Papers.arxiv_2108_06795.proposition_vplus10_connected`:
  full graph-level `2v ↦ 2v + 10` recursive step (with and without connectivity).
- `Papers.arxiv_2108_06795.exists_connected_triangleFree_add_five`,
  `Papers.arxiv_2108_06795.exists_connected_triangleFree_twenty`:
  configuration-level `v ↦ v + 5` step and concrete `v = 15 ↦ v = 20` non-vacuity witness.

## Source correspondence

- `Fragments.tex` (`arXiv:2108.06795v1`), Section
  ``, Proposition `` and Figure ``
  (`GraphG.tex`, `GraphGp.tex`, `GraphH.tex`): the `v ↦ v + 5` (`2v ↦ 2v + 10`) graph
  construction and its girth-`8` cycle analysis.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2108_06795

/-! ### Girth-`8` preservation and Proposition `vplus10` -/

section GirthPreservation

private def gPrime {V : Type*} (G : SimpleGraph V) (c : Fin 10 → V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬ vplus10DeletedPred c x y
  symm := ⟨fun _ _ ⟨hxy, hdel⟩ ↦ ⟨hxy.symm, fun h ↦ hdel (vplus10DeletedPred_symm h)⟩⟩
  loopless := ⟨fun _ hxx ↦ G.ne_of_adj hxx.1 rfl⟩

private lemma gPrime_le {V : Type*} (G : SimpleGraph V) (c : Fin 10 → V) : gPrime G c ≤ G :=
  fun _ _ h ↦ h.1

private noncomputable def cycleArcWalk {V : Type*} {G : SimpleGraph V} (c : Fin 10 → V)
    (hc : ∀ i : Fin 10, G.Adj (c i) (c (i + 1))) :
    (a : Fin 10) → (k : ℕ) → G.Walk (c a) (c (a + Fin.ofNat 10 k))
  | a, 0 => SimpleGraph.Walk.nil.copy rfl (by simp)
  | a, k + 1 =>
    (SimpleGraph.Walk.cons (hc a) (cycleArcWalk c hc (a + 1) k)).copy rfl
      (by rw [fin10_ofNat_succ, add_assoc])

private lemma length_cycleArcWalk {V : Type*} {G : SimpleGraph V} (c : Fin 10 → V)
    (hc : ∀ i : Fin 10, G.Adj (c i) (c (i + 1))) (a : Fin 10) :
    ∀ k : ℕ, (cycleArcWalk c hc a k).length = k
  | 0 => by simp [cycleArcWalk]
  | k + 1 => by simp [cycleArcWalk, length_cycleArcWalk c hc (a + 1) k]

private lemma mem_support_cycleArcWalk {V : Type*} {G : SimpleGraph V} (c : Fin 10 → V)
    (hc : ∀ i : Fin 10, G.Adj (c i) (c (i + 1))) (a : Fin 10) :
    ∀ (k : ℕ) {v : V}, v ∈ (cycleArcWalk c hc a k).support →
      ∃ j : ℕ, j ≤ k ∧ v = c (a + Fin.ofNat 10 j)
  | 0, v, hv => by
    simp only [cycleArcWalk, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
      List.mem_singleton] at hv
    exact ⟨0, le_rfl, by simpa using hv⟩
  | k + 1, v, hv => by
    simp only [cycleArcWalk, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons,
      List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨0, Nat.zero_le _, by simp⟩
    · obtain ⟨j, hj, rfl⟩ := mem_support_cycleArcWalk c hc (a + 1) k hv
      exact ⟨j + 1, Nat.succ_le_succ hj, by rw [fin10_ofNat_succ, add_assoc]⟩

private lemma isPath_cycleArcWalk {V : Type*} {G : SimpleGraph V} {c : Fin 10 → V}
    (hinj : Function.Injective c) (hc : ∀ i : Fin 10, G.Adj (c i) (c (i + 1)))
    (a : Fin 10) : ∀ {k : ℕ}, k ≤ 5 → (cycleArcWalk c hc a k).IsPath
  | 0, _ => by simp [cycleArcWalk]
  | k + 1, hk => by
    simp only [cycleArcWalk, SimpleGraph.Walk.isPath_copy, SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨isPath_cycleArcWalk hinj hc (a + 1) (Nat.le_of_succ_le hk), fun hmem ↦ ?_⟩
    obtain ⟨j, hj, heq⟩ := mem_support_cycleArcWalk c hc (a + 1) k hmem
    have hclosed : ∀ x : Fin 10, 1 + x = 0 → x.val ≤ 4 → False := by decide
    have h1 : 1 + Fin.ofNat 10 j = 0 := by
      rw [← add_left_cancel_iff (a := a)]; simpa [add_assoc] using (hinj heq).symm
    exact hclosed (Fin.ofNat 10 j) h1 (by simp; omega)

private lemma mem_edges_cycleArcWalk {V : Type*} {G : SimpleGraph V} (c : Fin 10 → V)
    (hc : ∀ i : Fin 10, G.Adj (c i) (c (i + 1))) :
    ∀ (k : ℕ) (a : Fin 10) (j : ℕ), j < k →
      s(c (a + Fin.ofNat 10 j), c (a + Fin.ofNat 10 j + 1)) ∈ (cycleArcWalk c hc a k).edges
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, a, 0, _ => by simp [cycleArcWalk]
  | k + 1, a, j + 1, hj => by
    simp only [cycleArcWalk, SimpleGraph.Walk.edges_copy,
      SimpleGraph.Walk.edges_cons, List.mem_cons]
    right
    have hm := mem_edges_cycleArcWalk c hc k (a + 1) j (Nat.lt_of_succ_lt_succ hj)
    have h1 : a + 1 + Fin.ofNat 10 j = a + Fin.ofNat 10 (j + 1) := by
      rw [fin10_ofNat_succ, add_assoc]
    rwa [h1] at hm

private lemma cycleArc_deleted_witness :
    ∀ a b : Fin 10, 1 ≤ (b - a).val → (b - a).val ≤ 5 →
      (¬ ∃ i : Fin 5, (a = Fin.ofNat 10 (2 * i.1) ∧ b = Fin.ofNat 10 (2 * i.1 + 1)) ∨
        (a = Fin.ofNat 10 (2 * i.1 + 1) ∧ b = Fin.ofNat 10 (2 * i.1))) →
      ∃ j : Fin 5, j.val < (b - a).val ∧ ∃ i : Fin 5,
        (a + Fin.ofNat 10 j.val = Fin.ofNat 10 (2 * i.1 + 1) ∧
          a + Fin.ofNat 10 j.val + 1 = Fin.ofNat 10 (2 * i.1 + 2)) ∨
        (a + Fin.ofNat 10 j.val = Fin.ofNat 10 (2 * i.1 + 2) ∧
          a + Fin.ofNat 10 j.val + 1 = Fin.ofNat 10 (2 * i.1 + 1)) := by decide

private lemma cycleArcWalk_has_deleted_edge {V : Type*} {G : SimpleGraph V} {c : Fin 10 → V}
    (hinj : Function.Injective c) (hc : ∀ i : Fin 10, G.Adj (c i) (c (i + 1)))
    {a b : Fin 10} (hd1 : 1 ≤ (b - a).val) (hd5 : (b - a).val ≤ 5)
    (hnot : ¬ ∃ i : Fin 5, (a = Fin.ofNat 10 (2 * i.1) ∧ b = Fin.ofNat 10 (2 * i.1 + 1)) ∨
      (a = Fin.ofNat 10 (2 * i.1 + 1) ∧ b = Fin.ofNat 10 (2 * i.1))) :
    ∃ p : G.Walk (c a) (c b), p.IsPath ∧ p.length = (b - a).val ∧
      ∃ x y : V, vplus10DeletedPred c x y ∧ s(x, y) ∈ p.edges := by
  set d := (b - a).val
  have hd : Fin.ofNat 10 d = b - a := Fin.ext (Nat.mod_eq_of_lt (b - a).isLt)
  have hab : a + Fin.ofNat 10 d = b := by rw [hd, add_sub_cancel]
  obtain ⟨j, hj_lt, i, hi⟩ := cycleArc_deleted_witness a b hd1 hd5 hnot
  refine ⟨(cycleArcWalk c hc a d).copy rfl (congrArg c hab), ?_, ?_,
    c (a + Fin.ofNat 10 j.val), c (a + Fin.ofNat 10 j.val + 1), ?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_copy]; exact isPath_cycleArcWalk hinj hc a hd5
  · rw [SimpleGraph.Walk.length_copy, length_cycleArcWalk]
  · rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨i, Or.inl ⟨congrArg c h1, congrArg c h2⟩⟩
    · exact ⟨i, Or.inr ⟨congrArg c h1, congrArg c h2⟩⟩
  · rw [SimpleGraph.Walk.edges_copy]; exact mem_edges_cycleArcWalk c hc d a j.val hj_lt

private lemma eight_le_add_of_gPrime_of_gadgetH0 {V : Type*} {G : SimpleGraph V} {c : Fin 10 → V}
    (hg : 8 ≤ G.egirth) (hinj : Function.Injective c)
    (hc : ∀ i : Fin 10, G.Adj (c i) (c (i + 1))) {m n : Fin 10} (hne : m ≠ n)
    (p : (gPrime G c).Walk (c m) (c n)) (q : vplus10GadgetH0.Walk (Sum.inl m) (Sum.inl n)) :
    8 ≤ p.length + q.length := by
  classical
  by_cases hkept : ∃ i : Fin 5,
      (m = Fin.ofNat 10 (2 * i.1) ∧ n = Fin.ofNat 10 (2 * i.1 + 1)) ∨
      (m = Fin.ofNat 10 (2 * i.1 + 1) ∧ n = Fin.ofNat 10 (2 * i.1))
  · have hp1 : 1 ≤ p.length := by
      by_contra h0
      have hp0 : p.length = 0 := by omega
      exact hne (hinj (SimpleGraph.Walk.eq_of_length_eq_zero hp0))
    have hq7 : 7 ≤ q.length := seven_le_length_vplus10GadgetH0_of_kept hkept q
    omega
  · have hbounds : ∀ x y : Fin 10, x ≠ y →
        (y - x).val + (x - y).val = 10 ∧ 1 ≤ (y - x).val ∧ 1 ≤ (x - y).val := by decide
    obtain ⟨hsum, hb1, hb2⟩ := hbounds m n hne
    have hex_arc : ∃ arc : G.Walk (c m) (c n), arc.IsPath ∧ arc.length = vplus10CycDist m n ∧
        ∃ x y : V, vplus10DeletedPred c x y ∧ s(x, y) ∈ arc.edges := by
      by_cases hle : (n - m).val ≤ (m - n).val
      · obtain ⟨arc, hp, hl, ex⟩ := cycleArcWalk_has_deleted_edge hinj hc hb1 (by omega) hkept
        refine ⟨arc, hp, ?_, ex⟩
        rw [vplus10CycDist_apply, hl, min_eq_right hle]
      · have hnot' : ¬ ∃ i : Fin 5,
            (n = Fin.ofNat 10 (2 * i.1) ∧ m = Fin.ofNat 10 (2 * i.1 + 1)) ∨
            (n = Fin.ofNat 10 (2 * i.1 + 1) ∧ m = Fin.ofNat 10 (2 * i.1)) := by
          rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
            [exact hkept ⟨i, Or.inr ⟨h2, h1⟩⟩; exact hkept ⟨i, Or.inl ⟨h2, h1⟩⟩]
        obtain ⟨arc, hp, hl, x, y, hdel, hmem⟩ :=
          cycleArcWalk_has_deleted_edge hinj hc hb2 (by omega) hnot'
        refine ⟨arc.reverse, hp.reverse, ?_, x, y, hdel, by simpa using hmem⟩
        rw [vplus10CycDist_apply, SimpleGraph.Walk.length_reverse, hl,
          min_eq_left (Nat.le_of_not_ge hle)]
    obtain ⟨arc, harc_path, harc_len, x, y, hdel, hmem⟩ := hex_arc
    let pG : G.Walk (c m) (c n) := p.toPath.1.mapLe (gPrime_le G c)
    have hpG_path : pG.IsPath := p.toPath.2.mapLe (gPrime_le G c)
    have hne_walk : pG ≠ arc := by
      intro heq
      have hmem' : s(x, y) ∈ pG.edges := heq ▸ hmem
      simp only [pG, SimpleGraph.Walk.edges_map, List.mem_map] at hmem'
      obtain ⟨⟨u', v'⟩, he, hmap⟩ := hmem'
      have hmap' : s(u', v') = s(x, y) := by simpa using hmap
      have hadj := (p.toPath.1).adj_of_mem_edges he
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.mp hmap'
      · exact hadj.2 hdel
      · exact hadj.2 (vplus10DeletedPred_symm hdel)
    obtain ⟨_, _, _, cyc, hcyc, hlen⟩ :=
      hpG_path.exists_isCycle_length_le_add_of_ne harc_path hne_walk
    have h8_cyc : 8 ≤ cyc.length :=
      Nat.cast_le.mp ((hg.trans hcyc.egirth_le_length : ((8 : ℕ) : ℕ∞) ≤ (cyc.length : ℕ∞)))
    have hpG_le : pG.length ≤ p.length := by
      simp only [pG, SimpleGraph.Walk.length_mapLe]
      exact p.length_bypass_le_length
    have hq_ge : vplus10CycDist m n ≤ q.length := vplus10CycDist_le_length_vplus10GadgetH0 hne q
    omega

private noncomputable def liftSubWalk {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (P : Set α) (f : G.induce P →g H) :
    ∀ {u v : α} (w : G.Walk u v) (hu : u ∈ P) (hv : v ∈ P),
      (∀ z ∈ w.support, z ∈ P) → H.Walk (f ⟨u, hu⟩) (f ⟨v, hv⟩)
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons (v := z) hadj w', _, hv, hall =>
    have hz : z ∈ P := hall z (List.mem_cons_of_mem _ w'.start_mem_support)
    .cons (f.map_rel (SimpleGraph.induce_adj.mpr hadj))
      (liftSubWalk P f w' hz hv fun x hx ↦ hall x (List.mem_cons_of_mem _ hx))

private lemma length_liftSubWalk {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (P : Set α) (f : G.induce P →g H) :
    ∀ {u v : α} (w : G.Walk u v) (hu : u ∈ P) (hv : v ∈ P) (hall : ∀ z ∈ w.support, z ∈ P),
      (liftSubWalk P f w hu hv hall).length = w.length
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons _ w', _, hv, hall => by
    have hz := hall _ (List.mem_cons_of_mem _ w'.start_mem_support)
    have hall' : ∀ z ∈ w'.support, z ∈ P := fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)
    simp [liftSubWalk, length_liftSubWalk P f w' hz hv hall']

private lemma support_liftSubWalk {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (P : Set α) (f : G.induce P →g H) (g : β → α)
    (hg : ∀ (x : α) (hx : x ∈ P), g (f ⟨x, hx⟩) = x) :
    ∀ {u v : α} (w : G.Walk u v) (hu : u ∈ P) (hv : v ∈ P) (hall : ∀ z ∈ w.support, z ∈ P),
      (liftSubWalk P f w hu hv hall).support.map g = w.support
  | _, _, .nil, hu, _, _ => by simpa [liftSubWalk] using hg _ hu
  | _, _, .cons _ w', hu, hv, hall => by
    have hz := hall _ (List.mem_cons_of_mem _ w'.start_mem_support)
    have hall' : ∀ z ∈ w'.support, z ∈ P := fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)
    simp [liftSubWalk, hg _ hu, support_liftSubWalk P f g hg w' hz hv hall']

private lemma isCycle_liftSubWalk {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (P : Set α) (f : G.induce P →g H) (g : β → α)
    (hg : ∀ (x : α) (hx : x ∈ P), g (f ⟨x, hx⟩) = x)
    {u : α} (w : G.Walk u u) (hw : w.IsCycle) (hu : u ∈ P) (hall : ∀ z ∈ w.support, z ∈ P) :
    (liftSubWalk P f w hu hu hall).IsCycle := by
  rcases w with _ | ⟨_, w0⟩
  · exact absurd hw SimpleGraph.Walk.not_isCycle_nil
  · have hz := hall _ (List.mem_cons_of_mem _ w0.start_mem_support)
    have hall0 : ∀ z ∈ w0.support, z ∈ P := fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)
    have hsup := support_liftSubWalk P f g hg w0 hz hu hall0
    have hlen := length_liftSubWalk P f w0 hz hu hall0
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length] at hw ⊢
    simp only [liftSubWalk, SimpleGraph.Walk.tail_cons, SimpleGraph.Walk.length_cons] at hw ⊢
    erw [SimpleGraph.Walk.isPath_copy] at hw ⊢
    rw [SimpleGraph.Walk.isPath_def] at hw ⊢
    exact ⟨List.Nodup.of_map g (hsup.symm ▸ hw.1), hlen.symm ▸ hw.2⟩

private noncomputable def gPrimeHom {V : Type*} (G : SimpleGraph V) (c : Fin 10 → V) :
    (vplus10Graph G c).induce {v : V ⊕ Fin 10 | v.isLeft} →g gPrime G c where
  toFun | ⟨Sum.inl x, _⟩ => x | ⟨Sum.inr _, h⟩ => False.elim (by simp at h)
  map_rel' {u v} huv := by
    rcases u with ⟨x | a, hx⟩ <;> rcases v with ⟨y | b, hy⟩
    · exact vplus10Graph_adj_inl_inl.mp (SimpleGraph.induce_adj.mp huv)
    · simp at hy
    · simp at hx
    · simp at hx

private lemma cycle10Adj_iff : ∀ i j : Fin 10, vplus10CycleAdj i j ↔
    (SimpleGraph.cycleGraph 10).Adj (vplus10Equiv.symm i) (vplus10Equiv.symm j) := by decide

private noncomputable def cycle10Hom {V : Type*} (G : SimpleGraph V) (c : Fin 10 → V) :
    (vplus10Graph G c).induce {v : V ⊕ Fin 10 | v.isRight} →g SimpleGraph.cycleGraph 10 where
  toFun | ⟨Sum.inl _, h⟩ => False.elim (by simp at h) | ⟨Sum.inr a, _⟩ => vplus10Equiv.symm a
  map_rel' {u v} huv := by
    rcases u with ⟨x | a, hx⟩ <;> rcases v with ⟨y | b, hy⟩
    · simp at hx
    · simp at hx
    · simp at hy
    · exact (cycle10Adj_iff a b).mp (SimpleGraph.induce_adj.mp huv)

private noncomputable def gadgetH0InternalHom {V : Type*} (G : SimpleGraph V) (c : Fin 10 → V) :
    (vplus10Graph G c).induce {v : V ⊕ Fin 10 | v.isRight} →g vplus10GadgetH0 where
  toFun | ⟨Sum.inl _, h⟩ => False.elim (by simp at h) | ⟨Sum.inr a, _⟩ => Sum.inr a
  map_rel' {u v} huv := by
    rcases u with ⟨x | a, hx⟩ <;> rcases v with ⟨y | b, hy⟩
    · simp at hx
    · simp at hx
    · simp at hy
    · exact SimpleGraph.induce_adj.mp huv

private lemma sym2_getVert_mem_edges {α : Type*} {G : SimpleGraph α} :
    ∀ {u v : α} (w : G.Walk u v) (t : ℕ), t < w.length →
      s(w.getVert t, w.getVert (t + 1)) ∈ w.edges
  | _, _, .nil, _, ht => absurd ht (Nat.not_lt_zero _)
  | _, _, .cons _ _, 0, _ => by simp
  | _, _, .cons _ w', t + 1, ht => by
    simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.getVert_cons_succ, List.mem_cons]
    exact Or.inr (sym2_getVert_mem_edges w' t (Nat.lt_of_succ_lt_succ ht))

private lemma list_idxOf_eq {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ (l : List α) (a : α) (j : ℕ) (hj : j < l.length),
      l[j] = a → (∀ t : ℕ, (ht : t < j) → l[t] ≠ a) → l.idxOf a = j
  | [], _, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | x :: _, a, 0, _, h0, _ => by
    have hxa : x = a := by simpa using h0
    subst hxa
    exact List.idxOf_cons_self
  | x :: xs, a, j + 1, hj, hj1, hlt => by
    have hx : x ≠ a := hlt 0 (Nat.zero_lt_succ j)
    rw [List.idxOf_cons_ne _ hx]
    exact congrArg Nat.succ (list_idxOf_eq xs a j (Nat.lt_of_succ_lt_succ hj) hj1
      (fun t ht ↦ hlt (t + 1) (Nat.succ_lt_succ ht)))

private lemma exists_first_left {V : Type*} {G : SimpleGraph V} {c : Fin 10 → V}
    {x : V ⊕ Fin 10} {b₀ : Fin 10} (w : (vplus10Graph G c).Walk x (Sum.inl (c b₀)))
    {s : ℕ} (hs : s ≤ w.length) (hsR : (w.getVert s).isRight) :
    ∃ t : ℕ, s < t ∧ t ≤ w.length ∧ (w.getVert t).isLeft ∧
      ∀ k : ℕ, s ≤ k → k < t → (w.getVert k).isRight := by
  classical
  let P : ℕ → Prop := fun t ↦ s ≤ t ∧ t ≤ w.length ∧ (w.getVert t).isLeft
  have hex : ∃ t, P t := ⟨w.length, hs, le_rfl, by simp⟩
  let t := Nat.find hex
  obtain ⟨hst, htl, htL⟩ := Nat.find_spec hex
  have hlt : s < t := by
    rcases eq_or_lt_of_le hst with h | hlt
    · cases hv : w.getVert s with
      | inl _ => simp [hv] at hsR
      | inr _ => rw [← h, hv] at htL; simp at htL
    · exact hlt
  refine ⟨t, hlt, htl, htL, fun k hsk hkt ↦ ?_⟩
  have hnotL : ¬ (w.getVert k).isLeft := fun h ↦ Nat.find_min hex hkt ⟨hsk, by omega, h⟩
  cases hv : w.getVert k <;> simp_all

private lemma exists_first_right {V : Type*} {G : SimpleGraph V} {c : Fin 10 → V}
    {a₁ a₀ : Fin 10} (q : (vplus10Graph G c).Walk (Sum.inl (c a₁)) (Sum.inl (c a₀)))
    (hnotL : ¬ ∀ v ∈ q.support, v.isLeft) :
    ∃ j₁ : ℕ, 1 ≤ j₁ ∧ j₁ ≤ q.length ∧ (q.getVert j₁).isRight ∧ (q.getVert (j₁ - 1)).isLeft := by
  classical
  push Not at hnotL
  obtain ⟨vR, hvR_mem, hvR⟩ := hnotL
  obtain ⟨kR, hkR_vert, hkR_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hvR_mem
  let Q₁ : ℕ → Prop := fun t ↦ t ≤ q.length ∧ (q.getVert t).isRight
  have hexQ₁ : ∃ t, Q₁ t := ⟨kR, hkR_le, by rw [hkR_vert]; cases vR <;> simp_all⟩
  let j₁ := Nat.find hexQ₁
  obtain ⟨hj₁_le, hj₁_R⟩ := Nat.find_spec hexQ₁
  have hj₁_pos : 1 ≤ j₁ := by
    by_contra h0
    have hj₁0 : Nat.find hexQ₁ = 0 := Nat.eq_zero_of_not_pos h0
    change (q.getVert (Nat.find hexQ₁)).isRight = true at hj₁_R
    rw [hj₁0] at hj₁_R
    simp at hj₁_R
  have hj₁_L : (q.getVert (j₁ - 1)).isLeft := by
    by_contra hnot
    have hR' : (q.getVert (j₁ - 1)).isRight := by cases hv : q.getVert (j₁ - 1) <;> simp_all
    exact Nat.find_min hexQ₁ (Nat.sub_lt hj₁_pos Nat.one_pos) ⟨by omega, hR'⟩
  exact ⟨j₁, hj₁_pos, hj₁_le, hj₁_R, hj₁_L⟩

private lemma isCycle_cons_of_eq {V : Type*} {G : SimpleGraph V} {c : Fin 10 → V}
    {a₀ : Fin 10} {x : V ⊕ Fin 10} (hx : x = Sum.inr a₀)
    (hadj : (vplus10Graph G c).Adj (Sum.inl (c a₀)) x)
    (p' : (vplus10Graph G c).Walk x (Sum.inl (c a₀)))
    (hp : (SimpleGraph.Walk.cons hadj p').IsCycle) :
    ∃ q' : (vplus10Graph G c).Walk (Sum.inr a₀) (Sum.inl (c a₀)),
      (SimpleGraph.Walk.cons (vplus10Graph_adj_inl_inr.mpr rfl) q').IsCycle ∧
      (SimpleGraph.Walk.cons (vplus10Graph_adj_inl_inr.mpr rfl) q').length =
        (SimpleGraph.Walk.cons hadj p').length := by
  subst hx
  exact ⟨p', hp, rfl⟩

private lemma exists_spoke_step_of_mixed {V : Type*} {G : SimpleGraph V}
    {c : Fin 10 → V} {u : V ⊕ Fin 10} (w : (vplus10Graph G c).Walk u u) (hw : w.IsCycle)
    (hnotL : ¬ ∀ v ∈ w.support, v.isLeft) (hnotR : ¬ ∀ v ∈ w.support, v.isRight) :
    ∃ (a₀ : Fin 10) (p' : (vplus10Graph G c).Walk (Sum.inr a₀) (Sum.inl (c a₀))),
      (SimpleGraph.Walk.cons (vplus10Graph_adj_inl_inr.mpr rfl) p').IsCycle ∧
      (SimpleGraph.Walk.cons (vplus10Graph_adj_inl_inr.mpr rfl) p').length = w.length := by
  classical
  push Not at hnotL hnotR
  have hex : ∃ i : ℕ, i ≤ w.length ∧ (w.getVert i).isLeft ≠ u.isLeft := by
    rcases u with x₀ | b₀
    · obtain ⟨vR, hvR_mem, hvR⟩ := hnotL
      obtain ⟨k, hk_vert, hk_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hvR_mem
      rcases vR with _ | _
      · exact False.elim (hvR rfl)
      · exact ⟨k, hk_le, by simp [hk_vert]⟩
    · obtain ⟨vL, hvL_mem, hvL⟩ := hnotR
      obtain ⟨k, hk_vert, hk_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hvL_mem
      rcases vL with _ | _
      · exact ⟨k, hk_le, by simp [hk_vert]⟩
      · exact False.elim (hvL rfl)
  let i := Nat.find hex
  obtain ⟨hi_le, hi_ne⟩ := Nat.find_spec hex
  have hi_le' : i ≤ w.length := hi_le
  have hi_pos : 0 < i := by
    by_contra h0
    rw [show Nat.find hex = 0 from Nat.eq_zero_of_not_pos h0] at hi_ne
    simp at hi_ne
  have hprev : (w.getVert (i - 1)).isLeft = u.isLeft := by
    by_contra hne
    exact Nat.find_min hex (Nat.sub_lt hi_pos Nat.one_pos) ⟨by omega, hne⟩
  have hadj := w.adj_getVert_succ (by omega : i - 1 < w.length)
  have hstep : ∃ (w₀ : (vplus10Graph G c).Walk u u), w₀.IsCycle ∧ w₀.length = w.length ∧
      ∃ (j : ℕ) (a₀ : Fin 10), j < w₀.length ∧
        w₀.getVert j = Sum.inl (c a₀) ∧ w₀.getVert (j + 1) = Sum.inr a₀ := by
    cases h1 : w.getVert (i - 1) <;> cases h2 : w.getVert i
    · rw [h1] at hprev; rw [h2] at hi_ne; simp_all
    · rename_i x₀ a₀
      have hadj' := hadj
      rw [Nat.sub_add_cancel hi_pos, h1, h2, vplus10Graph_adj_inl_inr] at hadj'
      subst hadj'
      refine ⟨w, hw, rfl, i - 1, a₀, by omega, h1, ?_⟩
      rw [Nat.sub_add_cancel hi_pos]
      exact h2
    · rename_i a₀ x₀
      have hadj' := hadj
      rw [Nat.sub_add_cancel hi_pos, h1, h2, vplus10Graph_adj_inr_inl] at hadj'
      subst hadj'
      have hlt_rev : w.length - i < w.reverse.length := by
        rw [SimpleGraph.Walk.length_reverse]
        omega
      have hrev1 : w.reverse.getVert (w.length - i) = w.getVert (w.length - (w.length - i)) :=
        SimpleGraph.Walk.getVert_reverse w (w.length - i)
      have hrev2 : w.reverse.getVert (w.length - i + 1) =
          w.getVert (w.length - (w.length - i + 1)) :=
        SimpleGraph.Walk.getVert_reverse w (w.length - i + 1)
      refine ⟨w.reverse, hw.reverse, w.length_reverse, w.length - i, a₀, hlt_rev, ?_, ?_⟩
      · rw [hrev1, Nat.sub_sub_self hi_le', h2]
      · have hsub : w.length - (w.length - i + 1) = i - 1 := by omega
        rw [hrev2, hsub, h1]
    · rw [h1] at hprev; rw [h2] at hi_ne; simp_all
  obtain ⟨w₀, hw₀, hw₀_len, j, a₀, hj_lt, hjL, hjR⟩ := hstep
  have hmem : Sum.inl (c a₀) ∈ w₀.support := hjL ▸ w₀.getVert_mem_support j
  have hidx : w₀.support.idxOf (Sum.inl (c a₀)) = j := by
    have hlt_sup : j < w₀.support.length := by rw [w₀.length_support]; exact Nat.lt_succ_of_lt hj_lt
    have hget_j : w₀.support[j] = Sum.inl (c a₀) := by
      simpa [SimpleGraph.Walk.getVert_eq_support_getElem _ hj_lt.le] using hjL
    refine list_idxOf_eq w₀.support (Sum.inl (c a₀)) j hlt_sup hget_j fun t htj ↦ ?_
    have hget_t : w₀.support[t] = w₀.getVert t :=
      (SimpleGraph.Walk.getVert_eq_support_getElem _ (by omega)).symm
    rw [hget_t]
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · intro h0
      have hne : w₀.getVert j ≠ u :=
        (hw₀.getVert_endpoint_iff hj_lt.le).not.mpr (by push Not; exact ⟨by omega, hj_lt.ne⟩)
      exact hne (hjL.trans (h0.symm.trans w₀.getVert_zero))
    · have hne := hw₀.getVert_injOn.ne ⟨ht0, by omega⟩ ⟨by omega, hj_lt.le⟩ (by omega)
      exact fun h ↦ hne (h.trans hjL.symm)
  have hbeq_eq : (@List.idxOf (V ⊕ Fin 10) instBEqOfDecidableEq
      (Sum.inl (c a₀)) w₀.support) = w₀.support.idxOf (Sum.inl (c a₀)) := by
    congr 1
    ext a b
    exact Bool.eq_iff_iff.mpr
      ((@beq_iff_eq _ instBEqOfDecidableEq _ a b).trans (@beq_iff_eq _ Sum.instBEq _ a b).symm)
  have hdrop_eq := w₀.dropUntil_eq_drop hmem
  have hp_snd : (w₀.rotate (Sum.inl (c a₀)) hmem).getVert 1 = Sum.inr a₀ := by
    change ((w₀.dropUntil (Sum.inl (c a₀)) hmem).append
      (w₀.takeUntil (Sum.inl (c a₀)) hmem)).getVert 1 = Sum.inr a₀
    rw [SimpleGraph.Walk.getVert_append]
    split_ifs with hlt
    · rw [hdrop_eq, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.drop_getVert,
        hbeq_eq, hidx, hjR]
    · rw [SimpleGraph.Walk.length_dropUntil, hbeq_eq, hidx] at hlt
      have hlen1 : (w₀.dropUntil (Sum.inl (c a₀)) hmem).length = 1 := by
        rw [SimpleGraph.Walk.length_dropUntil, hbeq_eq, hidx]; omega
      rw [hlen1, Nat.sub_self, SimpleGraph.Walk.getVert_zero]
      exact w₀.getVert_length.symm.trans ((congrArg w₀.getVert (by omega)).trans hjR)
  have hp : (w₀.rotate (Sum.inl (c a₀)) hmem).IsCycle := hw₀.rotate hmem
  have hplen : (w₀.rotate (Sum.inl (c a₀)) hmem).length = w.length :=
    (SimpleGraph.Walk.length_rotate w₀ _ hmem).trans hw₀_len
  cases hrot : w₀.rotate (Sum.inl (c a₀)) hmem with
  | nil => exact absurd (hrot ▸ hp) SimpleGraph.Walk.not_isCycle_nil
  | cons hadj1 p' =>
    rw [hrot, SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero] at hp_snd
    rw [hrot] at hp hplen
    obtain ⟨q', hq', hqlen⟩ := isCycle_cons_of_eq hp_snd hadj1 p' hp
    exact ⟨a₀, q', hq', hqlen.trans hplen⟩

private lemma exists_gadgetH0Walk_of_segment {V : Type*} {G : SimpleGraph V} {c : Fin 10 → V}
    (hinj : Function.Injective c) {x y : V ⊕ Fin 10} (u : (vplus10Graph G c).Walk x y)
    {s e : ℕ} (hs1 : s + 1 < e) (he : e ≤ u.length) (a b : Fin 10)
    (hus : u.getVert s = Sum.inl (c a)) (hue : u.getVert e = Sum.inl (c b))
    (hright : ∀ t : ℕ, s < t → t < e → (u.getVert t).isRight) :
    ∃ H : vplus10GadgetH0.Walk (Sum.inl a) (Sum.inl b), H.length = e - s := by
  have hadj_s := u.adj_getVert_succ (by omega : s < u.length)
  have hus1_R : (u.getVert (s + 1)).isRight := hright (s + 1) (by omega) hs1
  cases hvs1 : u.getVert (s + 1) with
  | inl _ => simp [hvs1] at hus1_R
  | inr a' =>
    rw [hus, hvs1, vplus10Graph_adj_inl_inr] at hadj_s
    obtain rfl : a = a' := hinj hadj_s
    have hadj_e := u.adj_getVert_succ (by omega : e - 1 < u.length)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ e)] at hadj_e
    have hue1_R : (u.getVert (e - 1)).isRight := hright (e - 1) (by omega) (by omega)
    cases hve1 : u.getVert (e - 1) with
    | inl _ => simp [hve1] at hue1_R
    | inr b' =>
      rw [hve1, hue, vplus10Graph_adj_inr_inl] at hadj_e
      obtain rfl : b = b' := hinj hadj_e
      have hend : (u.drop (s + 1)).getVert ((e - 1) - (s + 1)) = Sum.inr b := by
        rw [SimpleGraph.Walk.drop_getVert, show s + 1 + ((e - 1) - (s + 1)) = e - 1 by omega, hve1]
      let mid : (vplus10Graph G c).Walk (Sum.inr a) (Sum.inr b) :=
        ((u.drop (s + 1)).take ((e - 1) - (s + 1))).copy (by simp [hvs1]) (by simp [hend])
      have hmidR : ∀ v ∈ mid.support, v ∈ {z : V ⊕ Fin 10 | z.isRight} := by
        intro v hv
        rw [SimpleGraph.Walk.support_copy] at hv
        obtain ⟨t, rfl, ht⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hv
        rw [SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length] at ht
        have ht' : t ≤ (e - 1) - (s + 1) := le_trans ht (min_le_left _ _)
        rw [SimpleGraph.Walk.take_getVert, SimpleGraph.Walk.drop_getVert, min_eq_right ht']
        exact hright (s + 1 + t) (by omega) (by omega)
      have haR : (Sum.inr a : V ⊕ Fin 10) ∈ {z : V ⊕ Fin 10 | z.isRight} := rfl
      have hbR : (Sum.inr b : V ⊕ Fin 10) ∈ {z : V ⊕ Fin 10 | z.isRight} := rfl
      let hMid := liftSubWalk {z : V ⊕ Fin 10 | z.isRight}
        (gadgetH0InternalHom G c) mid haR hbR hmidR
      have h1 : vplus10GadgetH0.Adj (Sum.inl a) (gadgetH0InternalHom G c ⟨Sum.inr a, haR⟩) := rfl
      have h2 : vplus10GadgetH0.Adj (gadgetH0InternalHom G c ⟨Sum.inr b, hbR⟩) (Sum.inl b) := rfl
      refine ⟨SimpleGraph.Walk.cons h1 (hMid.concat h2), ?_⟩
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat]
      rw [length_liftSubWalk]
      simp only [mid, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length,
        SimpleGraph.Walk.drop_length]
      omega

/-- Every cycle in `vplus10Graph G c` has length at least `8` when `8 ≤ G.egirth` and `c` is an
embedded `10`-cycle in `G`. -/
theorem eight_le_egirth_vplus10Graph {V : Type*} {G : SimpleGraph V} {c : Fin 10 → V}
    (hg : 8 ≤ G.egirth) (hinj : Function.Injective c)
    (hc : ∀ i : Fin 10, G.Adj (c i) (c (i + 1))) :
    8 ≤ (vplus10Graph G c).egirth := by
  classical
  rw [SimpleGraph.le_egirth]
  intro u w hw
  change ((8 : ℕ) : ℕ∞) ≤ (w.length : ℕ∞)
  rw [Nat.cast_le]
  by_cases hL : ∀ v ∈ w.support, v.isLeft
  · rcases u with x | a
    · have hlen1 := length_liftSubWalk {v : V ⊕ Fin 10 | v.isLeft} (gPrimeHom G c)
        w (by simp) (by simp) hL
      have hcyc1 := (isCycle_liftSubWalk {v : V ⊕ Fin 10 | v.isLeft} (gPrimeHom G c) Sum.inl
        (fun x hx ↦ match x, hx with
          | Sum.inl _, _ => rfl
          | Sum.inr _, hx => False.elim (by simp at hx))
        w hw (by simp) hL).egirth_le_length
      rw [hlen1] at hcyc1
      exact Nat.cast_le.mp ((hg.trans (SimpleGraph.egirth_anti (gPrime_le G c))).trans hcyc1)
    · exact absurd (hL _ w.start_mem_support) (by simp)
  · by_cases hR : ∀ v ∈ w.support, v.isRight
    · rcases u with x | a
      · exact absurd (hR _ w.start_mem_support) (by simp)
      · have h10 := ten_le_length_isCycle_cycleGraph10
          (isCycle_liftSubWalk {v : V ⊕ Fin 10 | v.isRight} (cycle10Hom G c)
            (fun k ↦ Sum.inr (vplus10Equiv k))
            (fun x hx ↦ match x, hx with
              | Sum.inl _, hx => False.elim (by simp at hx)
              | Sum.inr _, _ => by simp [cycle10Hom])
            w hw (by simp) hR)
        have hlen_sub := length_liftSubWalk {v : V ⊕ Fin 10 | v.isRight} (cycle10Hom G c)
          w (by simp) (by simp) hR
        rw [hlen_sub] at h10
        omega
    · obtain ⟨a₀, p', hp, hplen⟩ := exists_spoke_step_of_mixed w hw hL hR
      let p := SimpleGraph.Walk.cons (vplus10Graph_adj_inl_inr.mpr rfl :
        (vplus10Graph G c).Adj (Sum.inl (c a₀)) (Sum.inr a₀)) p'
      have hp_len : p.length = p'.length + 1 := rfl
      have hw_len : w.length = p'.length + 1 := hplen.symm
      obtain ⟨i₂, hi₂_pos, hi₂_le, hi₂_L, hi₂_R⟩ := exists_first_left p' (Nat.zero_le _) (by simp)
      have hadj_i₂ := p'.adj_getVert_succ (by omega : i₂ - 1 < p'.length)
      rw [Nat.sub_add_cancel hi₂_pos] at hadj_i₂
      cases hpi₂_prev : p'.getVert (i₂ - 1) with
      | inl _ => exact absurd (hi₂_R (i₂ - 1) (Nat.zero_le _) (by omega)) (by simp [hpi₂_prev])
      | inr a₁ =>
        cases hpi₂ : p'.getVert i₂ with
        | inr _ => simp [hpi₂] at hi₂_L
        | inl x₁ =>
          rw [hpi₂_prev, hpi₂, vplus10Graph_adj_inr_inl] at hadj_i₂
          obtain rfl : x₁ = c a₁ := hadj_i₂
          have hi₂_lt : i₂ < p'.length := by
            by_contra hge
            obtain rfl : i₂ = p'.length := le_antisymm hi₂_le (not_lt.mp hge)
            have h01 : a₁ = a₀ :=
              hinj (@Sum.inl.inj V (Fin 10) (c a₁) (c a₀) (by simpa using hpi₂.symm))
            have hpen : p.penultimate = Sum.inr a₀ := by
              have hlen_p' : p'.length = (p'.length - 1) + 1 := (Nat.sub_add_cancel hi₂_pos).symm
              change (SimpleGraph.Walk.cons _ p').getVert p'.length = Sum.inr a₀
              rw [hlen_p', SimpleGraph.Walk.getVert_cons_succ, hpi₂_prev, h01]
            have hsnd : p.snd = Sum.inr a₀ := SimpleGraph.Walk.snd_cons _ _
            have hsnd_ne : p.snd ≠ p.penultimate := hp.snd_ne_penultimate
            exact absurd (hsnd.trans hpen.symm) hsnd_ne
          have ha₀₁ : a₀ ≠ a₁ := by
            intro heq
            have hget : p.getVert (i₂ + 1) = Sum.inl (c a₀) := by simp [p, hpi₂, heq]
            have hne := (hp.getVert_endpoint_iff (by omega : i₂ + 1 ≤ p.length)).mp hget
            omega
          obtain ⟨H₁, hH₁_len⟩ := exists_gadgetH0Walk_of_segment hinj p
            (by omega : 0 + 1 < i₂ + 1) (by omega : i₂ + 1 ≤ p.length) a₀ a₁
            rfl (by simp [p, hpi₂]) (fun t ht1 ht2 ↦ by
              obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, (Nat.sub_add_cancel ht1).symm⟩
              simpa [p] using hi₂_R t' (Nat.zero_le _) (by omega))
          let q : (vplus10Graph G c).Walk (Sum.inl (c a₁)) (Sum.inl (c a₀)) :=
            (p'.drop i₂).copy hpi₂ rfl
          have hq_len : q.length = p'.length - i₂ := by simp [q]
          have hq_path : q.IsPath := by
            rw [SimpleGraph.Walk.isPath_copy]
            exact (by simpa [p] using hp.isPath_tail : p'.IsPath).drop i₂
          have hedg_p : p.edges =
              s(Sum.inl (c a₀), Sum.inr a₀) :: ((p'.take i₂).edges ++ (p'.drop i₂).edges) := by
            have htd := SimpleGraph.Walk.append_take_drop_eq p' i₂
            have hedg : p'.edges = (p'.take i₂).edges ++ (p'.drop i₂).edges := by
              rw [← SimpleGraph.Walk.edges_append, htd]
            simp only [p, SimpleGraph.Walk.edges_cons, hedg]
          have hnodup_edg : p.edges.Nodup := hp.isTrail.edges_nodup
          rw [hedg_p] at hnodup_edg
          have ha₀_not_q : s(Sum.inl (c a₀), Sum.inr a₀) ∉ q.edges := fun hm ↦
            (List.nodup_cons.mp hnodup_edg).1 (List.mem_append.mpr (Or.inr (by simpa [q] using hm)))
          have ha₁_not_q : s(Sum.inl (c a₁), Sum.inr a₁) ∉ q.edges := by
            have hin_take : s(Sum.inl (c a₁), Sum.inr a₁) ∈ (p'.take i₂).edges := by
              have hmem := sym2_getVert_mem_edges (p'.take i₂) (i₂ - 1) (by simp [hi₂_le]; omega)
              have hget1 : (p'.take i₂).getVert (i₂ - 1) = Sum.inr a₁ := by
                simp [SimpleGraph.Walk.take_getVert, show i₂ - 1 ≤ i₂ by omega, hpi₂_prev]
              have hget2 : (p'.take i₂).getVert ((i₂ - 1) + 1) = Sum.inl (c a₁) := by
                rw [Nat.sub_add_cancel hi₂_pos]; simp [SimpleGraph.Walk.take_getVert, hpi₂]
              rw [hget1, hget2, Sym2.eq_swap] at hmem
              exact hmem
            intro hm
            exact List.disjoint_of_nodup_append (List.nodup_cons.mp hnodup_edg).2
              hin_take (by simpa [q] using hm)
          by_cases hqL : ∀ v ∈ q.support, v.isLeft
          · have ha₁L : (Sum.inl (c a₁) : V ⊕ Fin 10) ∈ {v : V ⊕ Fin 10 | v.isLeft} := rfl
            have ha₀L : (Sum.inl (c a₀) : V ⊕ Fin 10) ∈ {v : V ⊕ Fin 10 | v.isLeft} := rfl
            let qG : (gPrime G c).Walk (c a₁) (c a₀) :=
              liftSubWalk {v : V ⊕ Fin 10 | v.isLeft} (gPrimeHom G c) q ha₁L ha₀L hqL
            have hqG_len : qG.length = q.length := length_liftSubWalk _ _ q ha₁L ha₀L hqL
            have h8 := eight_le_add_of_gPrime_of_gadgetH0 hg hinj hc ha₀₁.symm qG H₁.reverse
            rw [SimpleGraph.Walk.length_reverse, hH₁_len, hqG_len, hq_len] at h8
            omega
          · obtain ⟨j₁, hj₁_pos, hj₁_le, hj₁_R, hj₁_L⟩ := exists_first_right q hqL
            have hadj_j₁ := q.adj_getVert_succ (by omega : j₁ - 1 < q.length)
            rw [Nat.sub_add_cancel hj₁_pos] at hadj_j₁
            cases hqj₁_prev : q.getVert (j₁ - 1) with
            | inr _ => rw [hqj₁_prev] at hj₁_L; simp at hj₁_L
            | inl xm₁ =>
              cases hqj₁ : q.getVert j₁ with
              | inl _ => rw [hqj₁] at hj₁_R; simp at hj₁_R
              | inr m₁ =>
                rw [hqj₁_prev, hqj₁, vplus10Graph_adj_inl_inr] at hadj_j₁
                obtain rfl : xm₁ = c m₁ := hadj_j₁
                have hm₁_ne : m₁ ≠ a₁ := by
                  rintro rfl
                  have hin := sym2_getVert_mem_edges q (j₁ - 1) (by omega)
                  rw [Nat.sub_add_cancel hj₁_pos, hqj₁_prev, hqj₁] at hin
                  exact ha₁_not_q hin
                have hj₁_ge2 : 2 ≤ j₁ := by
                  by_contra hlt
                  have hj₁1 : j₁ = 1 := by omega
                  have h0 : q.getVert 0 = Sum.inl (c m₁) := by
                    rw [hj₁1] at hqj₁_prev; exact hqj₁_prev
                  rw [SimpleGraph.Walk.getVert_zero] at h0
                  exact hm₁_ne (hinj (Sum.inl.inj h0)).symm
                obtain ⟨j₂, hj₁₂_lt, hj₂_le, hj₂_L, hj₂_R⟩ := exists_first_left q hj₁_le hj₁_R
                have hadj_j₂ := q.adj_getVert_succ (by omega : j₂ - 1 < q.length)
                rw [Nat.sub_add_cancel (by omega : 1 ≤ j₂)] at hadj_j₂
                cases hqj₂_prev : q.getVert (j₂ - 1) with
                | inl _ =>
                  exact absurd (hj₂_R (j₂ - 1) (by omega) (by omega)) (by simp [hqj₂_prev])
                | inr m₂ =>
                  cases hqj₂ : q.getVert j₂ with
                  | inr _ => simp [hqj₂] at hj₂_L
                  | inl xm₂ =>
                    rw [hqj₂_prev, hqj₂, vplus10Graph_adj_inr_inl] at hadj_j₂
                    obtain rfl : xm₂ = c m₂ := hadj_j₂
                    have hm₂_ne : m₂ ≠ a₀ := by
                      rintro rfl
                      have hin := sym2_getVert_mem_edges q (j₂ - 1) (by omega)
                      rw [Nat.sub_add_cancel (by omega : 1 ≤ j₂), hqj₂_prev, hqj₂,
                        Sym2.eq_swap] at hin
                      exact ha₀_not_q hin
                    have hj₂_lt : j₂ < q.length := by
                      rcases eq_or_lt_of_le hj₂_le with rfl | hlt
                      · simp only [SimpleGraph.Walk.getVert_length, Sum.inl.injEq] at hqj₂
                        exact False.elim (hm₂_ne (hinj hqj₂).symm)
                      · exact hlt
                    have hm₁₂ : m₁ ≠ m₂ := by
                      intro heq
                      have hne := hq_path.getVert_injOn.ne
                        (by omega : j₁ - 1 ≤ q.length) hj₂_le (by omega)
                      simp [hqj₁_prev, hqj₂, heq] at hne
                    obtain ⟨H₂, hH₂_len⟩ := exists_gadgetH0Walk_of_segment hinj q
                      (by omega : (j₁ - 1) + 1 < j₂) hj₂_le m₁ m₂ hqj₁_prev hqj₂
                      (fun t ht1 ht2 ↦ hj₂_R t (by omega) ht2)
                    have h3_1 := three_le_length_vplus10GadgetH0 ha₀₁ H₁
                    have h3_2 := three_le_length_vplus10GadgetH0 hm₁₂ H₂
                    have hj₂_lt' : j₂ < p'.length - i₂ := hq_len ▸ hj₂_lt
                    omega

/-- `vplus10Graph G c` contains an explicit `8`-cycle, so its extended girth is at most `8`. -/
theorem egirth_vplus10Graph_le_eight {V : Type*} {G : SimpleGraph V} {c : Fin 10 → V}
    (hinj : Function.Injective c) (hc : ∀ i : Fin 10, G.Adj (c i) (c (i + 1))) :
    (vplus10Graph G c).egirth ≤ 8 := by
  have hnot01 : ¬ vplus10DeletedPred c (c 0) (c 1) := by
    have hfin : ∀ i : Fin 5,
        ¬ (((0 : Fin 10) = Fin.ofNat 10 (2 * i.1 + 1) ∧
            (1 : Fin 10) = Fin.ofNat 10 (2 * i.1 + 2)) ∨
           ((0 : Fin 10) = Fin.ofNat 10 (2 * i.1 + 2) ∧
            (1 : Fin 10) = Fin.ofNat 10 (2 * i.1 + 1))) := by decide
    rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact hfin i (Or.inl ⟨hinj h1, hinj h2⟩)
    · exact hfin i (Or.inr ⟨hinj h1, hinj h2⟩)
  have hadj01 : (vplus10Graph G c).Adj (Sum.inl (c 0)) (Sum.inl (c 1)) := ⟨hc 0, hnot01⟩
  have h1 : (vplus10Graph G c).Adj (Sum.inl (c 1)) (Sum.inr 1) := rfl
  have h2 : (vplus10Graph G c).Adj (Sum.inr 1) (Sum.inr 8) := ⟨4, Or.inr ⟨rfl, rfl⟩⟩
  have h3 : (vplus10Graph G c).Adj (Sum.inr 8) (Sum.inr 7) := ⟨3, Or.inr ⟨rfl, rfl⟩⟩
  have h4 : (vplus10Graph G c).Adj (Sum.inr 7) (Sum.inr 4) := ⟨2, Or.inr ⟨rfl, rfl⟩⟩
  have h5 : (vplus10Graph G c).Adj (Sum.inr 4) (Sum.inr 3) := ⟨1, Or.inr ⟨rfl, rfl⟩⟩
  have h6 : (vplus10Graph G c).Adj (Sum.inr 3) (Sum.inr 0) := ⟨0, Or.inr ⟨rfl, rfl⟩⟩
  have h7 : (vplus10Graph G c).Adj (Sum.inr 0) (Sum.inl (c 0)) := rfl
  let w : (vplus10Graph G c).Walk (Sum.inl (c 0)) (Sum.inl (c 0)) :=
    .cons hadj01 (.cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 (.cons h6 (.cons h7 .nil)))))))
  have hw : w.IsCycle := by
    refine SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by simp [w]⟩
    have h01 : (Sum.inl (c 1) : V ⊕ Fin 10) ≠ Sum.inl (c 0) :=
      fun h ↦ absurd (hinj (Sum.inl.inj h)) (by decide)
    simp [w, SimpleGraph.Walk.isPath_def, h01]
  exact hw.egirth_le_length

/-- When `8 ≤ G.egirth` and `c` is an embedded `10`-cycle in `G`, `vplus10Graph G c` has
extended girth equal to `8`. -/
theorem egirth_vplus10Graph_eq_eight {V : Type*} {G : SimpleGraph V} {c : Fin 10 → V}
    (hg : 8 ≤ G.egirth) (hinj : Function.Injective c)
    (hc : ∀ i : Fin 10, G.Adj (c i) (c (i + 1))) :
    (vplus10Graph G c).egirth = 8 :=
  le_antisymm (egirth_vplus10Graph_le_eight hinj hc) (eight_le_egirth_vplus10Graph hg hinj hc)

universe u w

/-- Any cubic bipartite graph of order `2 * v` and extended girth `8` containing a `10`-cycle
extends to a cubic bipartite graph of order `2 * v + 10` and extended girth `8` containing a
`10`-cycle. -/
theorem proposition_vplus10 {V : Type u} {G : SimpleGraph V} [Fintype V] [G.LocallyFinite]
    {v : ℕ} (hcard : Fintype.card V = 2 * v) (hreg : G.IsRegularOfDegree 3)
    (hbip : G.IsBipartite) (hgirth : G.egirth = 8) (hten : HasTenCycle G) :
    ∃ (V' : Type u) (G' : SimpleGraph V') (_ : Fintype V') (_ : G'.LocallyFinite),
      Fintype.card V' = 2 * v + 10 ∧ G'.IsRegularOfDegree 3 ∧ G'.IsBipartite ∧
        G'.egirth = 8 ∧ HasTenCycle G' := by
  obtain ⟨c, hinj, hc⟩ := hten
  exact ⟨V ⊕ Fin 10, vplus10Graph G c, inferInstance, inferInstance,
    fintypeCard_vplus10Graph hcard, isRegularOfDegree_vplus10Graph hreg hinj hc,
    isBipartite_vplus10Graph hbip hc, egirth_vplus10Graph_eq_eight hgirth.ge hinj hc,
    hasTenCycle_vplus10Graph G c⟩

/-- Connected variant: if `G` is also connected, then `G^*` is connected as well. -/
theorem proposition_vplus10_connected {V : Type u} {G : SimpleGraph V} [Fintype V] [G.LocallyFinite]
    {v : ℕ} (hcard : Fintype.card V = 2 * v) (hreg : G.IsRegularOfDegree 3)
    (hbip : G.IsBipartite) (hconn : G.Connected) (hgirth : G.egirth = 8)
    (hten : HasTenCycle G) :
    ∃ (V' : Type u) (G' : SimpleGraph V') (_ : Fintype V') (_ : G'.LocallyFinite),
      Fintype.card V' = 2 * v + 10 ∧ G'.IsRegularOfDegree 3 ∧ G'.IsBipartite ∧
        G'.Connected ∧ G'.egirth = 8 ∧ HasTenCycle G' := by
  obtain ⟨c, hinj, hc⟩ := hten
  exact ⟨V ⊕ Fin 10, vplus10Graph G c, inferInstance, inferInstance,
    fintypeCard_vplus10Graph hcard, isRegularOfDegree_vplus10Graph hreg hinj hc,
    isBipartite_vplus10Graph hbip hc, connected_vplus10Graph hconn,
    egirth_vplus10Graph_eq_eight hgirth.ge hinj hc, hasTenCycle_vplus10Graph G c⟩

/-- Configuration-level `v ↦ v + 5` step: any connected, partial linear, triangle-free
`3`-symmetric configuration `(P, L)` on `v` points and `v` lines whose Levi graph contains a
`10`-cycle yields a connected, partial linear, triangle-free `3`-symmetric configuration
`(P', L')` on `v + 5` points and `v + 5` lines whose Levi graph also contains a `10`-cycle. -/
theorem exists_connected_triangleFree_add_five {P : Type u} {L : Type w} [Membership P L]
    [Fintype P] [Fintype L] [Configuration.PartialLinear P L]
    [Configuration.IsSymmetricConfig P L 3] {v : ℕ} (hp : Fintype.card P = v)
    (hl : Fintype.card L = v) (hconn : (Configuration.leviGraph P L).Connected)
    (hnt : Configuration.HasNoTriangles P L)
    (hten : HasTenCycle (Configuration.leviGraph P L)) :
    ∃ (P' : Type (max u w)) (L' : Type (max u w))
      (_ : Membership P' L') (_ : Fintype P') (_ : Fintype L'),
      Configuration.PartialLinear P' L' ∧
      Configuration.IsSymmetricConfig P' L' 3 ∧
      Fintype.card P' = v + 5 ∧
      Fintype.card L' = v + 5 ∧
      (Configuration.leviGraph P' L').Connected ∧
      Configuration.HasNoTriangles P' L' ∧
      HasTenCycle (Configuration.leviGraph P' L') := by
  classical
  let G := Configuration.leviGraph P L
  have hcard : Fintype.card (P ⊕ L) = 2 * v := by rw [Fintype.card_sum, hp, hl]; omega
  have hreg : G.IsRegularOfDegree 3 :=
    Configuration.isRegularOfDegree_leviGraph_iff.mpr inferInstance
  have hg8 : 8 ≤ G.egirth := hasNoTriangles_iff_eight_le_egirth_leviGraph.mp hnt
  obtain ⟨c, hinj, hc⟩ := hten
  let col' := vplus10Coloring (Configuration.leviGraphColoring P L) c hc
  let G' := vplus10Graph G c
  have hcard' : Fintype.card ((P ⊕ L) ⊕ Fin 10) = 2 * (v + 5) := fintypeCard_vplus10Graph hcard
  have hreg' : G'.IsRegularOfDegree 3 := isRegularOfDegree_vplus10Graph hreg hinj hc
  have hg8' : 8 ≤ G'.egirth := eight_le_egirth_vplus10Graph hg8 hinj hc
  have hg6' : 6 ≤ G'.egirth := le_trans (by decide) hg8'
  have hconn' : G'.Connected := connected_vplus10Graph hconn
  have hten' : HasTenCycle G' := hasTenCycle_vplus10Graph G c
  exact ⟨BipPoint col', BipLine col', instMembershipBipPointLine col',
    inferInstance, inferInstance, partialLinear_of_six_le_egirth col' hg6',
    isSymmetricConfig_of_isRegularOfDegree_three col' hreg',
    fintypeCard_bipPoint hreg' col' hcard', fintypeCard_bipLine hreg' col' hcard',
    (leviGraphBipIso col').connected_iff.mpr hconn',
    (hasNoTriangles_iff_eight_le_egirth col' hg6').mpr hg8',
    (Iso.hasTenCycle_iff (leviGraphBipIso col')).mpr hten'⟩

/-- Non-vacuity witness: applying `exists_connected_triangleFree_add_five` to the `15_3`
Cremona–Richmond configuration yields a connected, partial linear, triangle-free `3`-symmetric
configuration on `20` points and `20` lines whose Levi graph contains a `10`-cycle. -/
theorem exists_connected_triangleFree_twenty :
    ∃ (P' L' : Type) (_ : Membership P' L') (_ : Fintype P') (_ : Fintype L'),
      Configuration.PartialLinear P' L' ∧
      Configuration.IsSymmetricConfig P' L' 3 ∧
      Fintype.card P' = 20 ∧
      Fintype.card L' = 20 ∧
      (Configuration.leviGraph P' L').Connected ∧
      Configuration.HasNoTriangles P' L' ∧
      HasTenCycle (Configuration.leviGraph P' L') :=
  exists_connected_triangleFree_add_five
    (P := CremonaRichmondPoint) (L := CremonaRichmondLine)
    card_cremonaRichmondPoint card_cremonaRichmondLine
    isConnectedSymmetricConfig_cremonaRichmond.connected_leviGraph
    hasNoTriangles_cremonaRichmond hasTenCycle_leviGraph_cremonaRichmond

end GirthPreservation

end Papers.arxiv_2108_06795

end
