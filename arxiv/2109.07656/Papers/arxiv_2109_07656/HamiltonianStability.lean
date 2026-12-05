module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng-Li Zhang, Lihua Feng, Weijun Liu,
   Xiao-Dong Zhang, "The Q-index and connectivity of graphs", arXiv:2109.07656 (v1),
   https://arxiv.org/abs/2109.07656. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_07656.HamiltonianFamilies
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Li–Ning Bondy–Chvátal Stability Theorem

This module formalizes the Li–Ning Bondy–Chvátal stability theorem characterizing non-Hamiltonian
graphs of order $n \ge k^3 + k + 4$ ($k \ge 2$) and minimum degree at least $k$ with high edge
density as spanning subgraphs of $M_k(n)$ or $L_k(n)$ preserving all edges incident to the
degree-$k$ part, supporting Section 1 of `arXiv:2109.07656v1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2109_07656

open SimpleGraph Finset

section LiNingStability

private lemma neighborFinset_subset_of_le {V : Type*} [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hGH : G ≤ H) (v : V) :
    G.neighborFinset v ⊆ H.neighborFinset v :=
  fun y hy ↦ (H.mem_neighborFinset v y).mpr (hGH ((G.mem_neighborFinset v y).mp hy))

private lemma chvatal_quadratic_gap {n k t : ℕ} (hk : 2 ≤ k) (hn : k ^ 3 + k + 4 ≤ n)
    (ht : k + 1 ≤ t) (h2t : 2 * t < n) :
    (n - t) * (n - t - 1) + 2 * t ^ 2 + (n - 2 * k - 1) ≤
      (n - k) * (n - k - 1) + 2 * k ^ 2 := by
  by_cases hsmall : k = 2 ∧ n ≤ 16
  · rcases hsmall with ⟨rfl, hn16⟩
    have hn14 : 14 ≤ n := hn
    have ht7 : t ≤ 7 := by omega
    rcases (by omega : n = 14 ∨ n = 15 ∨ n = 16) with rfl | rfl | rfl <;>
      rcases (by omega : t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7) with
        rfl | rfl | rfl | rfl | rfl <;> omega
  · have hM_nat : 4 * k + 5 + 2 * k ≤ n := by
      rcases (by omega : 3 ≤ k ∨ (k = 2 ∧ 17 ≤ n)) with hk3 | ⟨rfl, hn17⟩
      · have hk_sq : 9 ≤ k * k := by nlinarith
        have hk_cube : 9 * k ≤ k ^ 3 :=
          (Nat.mul_le_mul_right k hk_sq).trans_eq (by ring)
        omega
      · omega
    zify [(by omega : t ≤ n), (by omega : 1 ≤ n - t), (by omega : 2 * k ≤ n),
      (by omega : 1 ≤ n - 2 * k), (by omega : k ≤ n), (by omega : 1 ≤ n - k)]
    set s : ℤ := (t : ℤ) - k - 1
    set M : ℤ := (n : ℤ) - 2 * k - 3
    have hs : 0 ≤ s := by dsimp [s]; omega
    have h2s : 2 * s ≤ M := by dsimp [s, M]; omega
    have hM : 4 * (k : ℤ) + 2 ≤ M := by dsimp [M]; omega
    have hid : 2 * (((n : ℤ) - k) * ((n : ℤ) - k - 1) + 2 * (k : ℤ) ^ 2 -
        (((n : ℤ) - t) * ((n : ℤ) - t - 1) + 2 * (t : ℤ) ^ 2 + ((n : ℤ) - 2 * k - 1))) =
        s * (3 * (M - 2 * s) + (M - 4 * k - 2)) + 2 * (M - 2 * k) := by dsimp [s, M]; ring
    have hnn : 0 ≤ s * (3 * (M - 2 * s) + (M - 4 * k - 2)) := mul_nonneg hs (by linarith)
    linarith

private lemma two_mul_card_edges_le_of_sorted_chvatal_fail {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {n : ℕ} (v : Fin n ≃ V) (hn : 3 ≤ n)
    (hmono : Monotone fun i ↦ H.degree (v i)) {i₀ : Fin n}
    (h2t : 2 * (i₀.val + 1) < n) (hdeg1 : H.degree (v i₀) ≤ i₀.val + 1)
    (hdeg2 : H.degree (v ⟨n - 2 - i₀.val, sub_two_sub_val_lt hn i₀⟩) < n - (i₀.val + 1)) :
    2 * H.edgeFinset.card ≤
      (n - (i₀.val + 1)) * (n - (i₀.val + 1) - 1) + 2 * (i₀.val + 1) ^ 2 := by
  set t : ℕ := i₀.val + 1
  have hcard : Fintype.card V = n := by rw [← Fintype.card_congr v, Fintype.card_fin]
  have hsum_deg : 2 * H.edgeFinset.card = ∑ j : Fin n, H.degree (v j) := by
    rw [← H.sum_degrees_eq_twice_card_edges, ← Equiv.sum_comp v (fun x ↦ H.degree x)]
  let g : ℕ → ℕ := fun m ↦ if m < t then t else if m < n - t then n - t - 1 else n - 1
  have hpt : ∀ j : Fin n, H.degree (v j) ≤ g j.val := by
    intro j; dsimp only [g]; split_ifs with h1 h2
    · exact (hmono (Fin.le_def.mpr (by omega))).trans hdeg1
    · have hj_le : j ≤ ⟨n - 2 - i₀.val, sub_two_sub_val_lt hn i₀⟩ :=
        Fin.le_def.mpr (by dsimp; omega)
      have hlt : H.degree (v j) < n - t := (hmono hj_le).trans_lt hdeg2
      omega
    · have hlt : H.degree (v j) < n := hcard ▸ H.degree_lt_card_verts (v j)
      omega
  have hle_sum : ∑ j : Fin n, H.degree (v j) ≤ ∑ m ∈ range n, g m := by
    rw [← Fin.sum_univ_eq_sum_range]; exact sum_le_sum fun j _ ↦ hpt j
  have hn_split : n = t + ((n - 2 * t) + t) := by omega
  have hsum_g : ∑ m ∈ range n, g m = t * t + ((n - 2 * t) * (n - t - 1) + t * (n - 1)) := by
    conv_lhs => rw [hn_split]
    rw [sum_range_add g t ((n - 2 * t) + t),
      sum_range_add (fun m ↦ g (t + m)) (n - 2 * t) t]
    have hs1 : ∑ x ∈ range t, g x = t * t := by
      rw [sum_congr rfl (g := fun _ ↦ t) fun x hx ↦ by
        dsimp only [g]; exact ite_eq_left_iff.mpr fun h ↦ absurd (mem_range.mp hx) h]
      simp
    have hs2 : ∑ x ∈ range (n - 2 * t), g (t + x) = (n - 2 * t) * (n - t - 1) := by
      rw [sum_congr rfl (g := fun _ ↦ n - t - 1) fun x hx ↦ by
        have := mem_range.mp hx; dsimp only [g]
        rw [ite_eq_right_iff.mpr fun h ↦ by omega]; exact ite_eq_left_iff.mpr fun h ↦ by omega]
      simp
    have hs3 : ∑ x ∈ range t, g (t + (n - 2 * t + x)) = t * (n - 1) := by
      rw [sum_congr rfl (g := fun _ ↦ n - 1) fun x hx ↦ by
        have := mem_range.mp hx; dsimp only [g]
        rw [ite_eq_right_iff.mpr fun h ↦ by omega]; exact ite_eq_right_iff.mpr fun h ↦ by omega]
      simp
    rw [hs1, hs2, hs3]
  have halg : t * t + ((n - 2 * t) * (n - t - 1) + t * (n - 1)) =
      (n - t) * (n - t - 1) + 2 * t ^ 2 := by
    zify [(by omega : 2 * t ≤ n), (by omega : t ≤ n), (by omega : 1 ≤ n - t), (by omega : 1 ≤ n)]
    ring
  omega

private lemma closed_walk_isCycle_of_tail_nodup {V : Type*} {G : SimpleGraph V}
    {u : V} (w : G.Walk u u) (hlen : 3 ≤ w.length) (hnd : w.support.tail.Nodup) :
    w.IsCycle := by
  classical
  rcases w with _ | @⟨_, a, _, hadj, rest⟩
  · simp at hlen
  have hrest_len : 2 ≤ rest.length := by simpa using hlen
  have hrest_nd : rest.support.Nodup := by simpa using hnd
  have hrest_path : rest.IsPath := Walk.isPath_def rest |>.mpr hrest_nd
  rw [Walk.isCycle_def]
  refine ⟨?_, (by intro h; cases h), hnd⟩
  rw [Walk.isTrail_def, Walk.edges_cons, List.nodup_cons]
  refine ⟨?_, hrest_path.isTrail.edges_nodup⟩
  rcases rest with _ | @⟨_, b, _, hadj', rest'⟩
  · simp at hrest_len
  rw [Walk.edges_cons, List.mem_cons]
  rintro (heq | hmem)
  · have hua : u ≠ a := G.ne_of_adj hadj
    have hub : u = b := (Sym2.eq_iff.mp heq).elim (fun h ↦ (hua h.1).elim) (·.1)
    subst hub
    rcases rest' with _ | @⟨_, c, _, _, r''⟩
    · simp at hrest_len
    simp only [Walk.support_cons, List.nodup_cons] at hrest_nd
    exact hrest_nd.2.1 r''.end_mem_support
  · simp only [Walk.support_cons, List.nodup_cons] at hrest_nd
    exact hrest_nd.1 (Walk.snd_mem_support_of_mem_edges rest' hmem)

private lemma clique_chain_walk {V : Type*} {H : SimpleGraph V} {W : Finset V}
    (hW : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → H.Adj x y) (L : List V)
    (hL_sub : ∀ x ∈ L, x ∈ W) (hL_nd : L.Nodup) {s₁ : V} (hs₁ : s₁ ∈ W) (hs₁_not : s₁ ∉ L) :
    ∀ {s₂ : V}, s₂ ∈ W → s₂ ∉ L → (L = [] → s₂ ≠ s₁) →
      ∃ p : H.Walk s₂ s₁, p.length = L.length + 1 ∧ p.support.tail = L ++ [s₁] := by
  induction L with
  | nil => exact fun hs₂ _ hne ↦ ⟨Walk.cons (hW _ hs₂ _ hs₁ (hne rfl)) .nil, rfl, rfl⟩
  | cons a L' ih =>
    intro s₂ hs₂ hs₂_not _
    rw [List.nodup_cons] at hL_nd
    rw [List.mem_cons, not_or] at hs₁_not hs₂_not
    have haW : a ∈ W := hL_sub a List.mem_cons_self
    obtain ⟨p', hp'_len, hp'_tail⟩ := ih (fun x hx ↦ hL_sub x (List.mem_cons_of_mem _ hx))
      hL_nd.2 hs₁_not.2 haW hL_nd.1 (fun _ ↦ Ne.symm hs₁_not.1)
    have hp'_supp : p'.support = a :: (L' ++ [s₁]) := by cases p' <;> simp_all
    exact ⟨Walk.cons (hW s₂ hs₂ a haW hs₂_not.1) p', by simp [hp'_len], by simp [hp'_supp]⟩

private def auxApexGraph {V : Type*} (H : SimpleGraph V) (US S : Finset V) :
    SimpleGraph (Option {x : V // x ∈ US}) where
  Adj o₁ o₂ := match o₁, o₂ with
    | none, none => False
    | none, some y => y.1 ∈ S
    | some x, none => x.1 ∈ S
    | some x, some y => H.Adj x.1 y.1
  symm := ⟨by rintro (_ | x) (_ | y) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun | none, h => h | some x, h => H.loopless.irrefl x.1 h⟩

private instance instDecidableRelAuxApexGraph {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (US S : Finset V) : DecidableRel (auxApexGraph H US S).Adj
  | none, none => isFalse id
  | none, some y => inferInstanceAs (Decidable (y.1 ∈ S))
  | some x, none => inferInstanceAs (Decidable (x.1 ∈ S))
  | some x, some y => inferInstanceAs (Decidable (H.Adj x.1 y.1))

@[simp] private lemma auxApexGraph_adj_none_some {V : Type*} (H : SimpleGraph V)
    (US S : Finset V) (y : {x : V // x ∈ US}) :
    (auxApexGraph H US S).Adj none (some y) ↔ y.1 ∈ S := Iff.rfl

@[simp] private lemma auxApexGraph_adj_some_none {V : Type*} (H : SimpleGraph V)
    (US S : Finset V) (x : {x : V // x ∈ US}) :
    (auxApexGraph H US S).Adj (some x) none ↔ x.1 ∈ S := Iff.rfl

@[simp] private lemma auxApexGraph_adj_some_some {V : Type*} (H : SimpleGraph V)
    (US S : Finset V) (x y : {x : V // x ∈ US}) :
    (auxApexGraph H US S).Adj (some x) (some y) ↔ H.Adj x.1 y.1 := Iff.rfl

private lemma lift_auxApex_walk {V : Type*} {H : SimpleGraph V} {US S : Finset V}
    {a b : Option {x : V // x ∈ US}} (w : (auxApexGraph H US S).Walk a b)
    (hw : none ∉ w.support) :
    ∃ (u v : {x : V // x ∈ US}) (_ : a = some u) (_ : b = some v) (p : H.Walk u.1 v.1),
      p.length = w.length ∧ (∀ z ∈ p.support, z ∈ US) ∧
        w.support.map (Option.map Subtype.val) = p.support.map some := by
  induction w with
  | @nil a =>
    rcases a with _ | u; · exact (hw (by simp)).elim
    exact ⟨u, u, rfl, rfl, .nil, rfl, by simp [u.2], rfl⟩
  | @cons a b₀ c hadj w' ih =>
    rcases a with _ | u; · exact (hw (by simp)).elim
    obtain ⟨u₀, v, rfl, rfl, p', hp'_len, hp'_sub, hp'_map⟩ :=
      ih (fun h ↦ hw (List.mem_cons_of_mem _ h))
    have hadjH : H.Adj u.1 u₀.1 := hadj
    refine ⟨u, v, rfl, rfl, Walk.cons hadjH p', by simp [hp'_len],
      fun z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ h ▸ u.2) (hp'_sub z),
      by simp [Walk.support_cons, hp'_map]⟩

private lemma walk_support_eq_cons_tail {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (q : G.Walk a b), q.support = a :: q.support.tail
  | _, _, .nil => rfl
  | _, _, .cons _ _ => rfl

private lemma not_two_le_card_S_lt_k {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {n k : ℕ}
    (hk : 2 ≤ k) (hn : k ^ 3 + k + 4 ≤ n) (hcard : Fintype.card V = n)
    (hnot : ¬ H.IsHamiltonian) {U W S : Finset V}
    (hUW_disj : Disjoint U W) (hUW_univ : U ∪ W = Finset.univ)
    (hUcard : U.card = k) (hWcard : W.card = n - k) (hSW : S ⊆ W)
    (hU_deg : ∀ u ∈ U, H.degree u = k)
    (hW_clique : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → H.Adj x y)
    (hSU_adj : ∀ s ∈ S, ∀ u ∈ U, H.Adj s u)
    (hU_W_iff : ∀ u ∈ U, ∀ w ∈ W, H.Adj u w ↔ w ∈ S) :
    ¬ (2 ≤ S.card ∧ S.card ≤ k - 1) := by
  rintro ⟨hr2, hrk⟩
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  set r : ℕ := S.card
  let US : Finset V := U ∪ S
  have hUS_disj : Disjoint U S := hUW_disj.mono_right hSW
  have hUS_card : US.card = k + r := by rw [card_union_of_disjoint hUS_disj, hUcard]
  let H' := auxApexGraph H US S
  have hcard_H' : Fintype.card (Option {x : V // x ∈ US}) = k + r + 1 := by
    rw [Fintype.card_option, Fintype.card_coe, hUS_card]
  have hdeg_U : ∀ (x : {x : V // x ∈ US}), x.1 ∈ U → H'.degree (some x) = k := by
    intro x hxU
    rw [← H'.card_neighborFinset_eq_degree, ← hU_deg x.1 hxU, ← H.card_neighborFinset_eq_degree]
    have hx_not_S : x.1 ∉ S := Finset.disjoint_left.mp hUS_disj hxU
    refine Finset.card_bij (fun o _ ↦ match o with | none => x.1 | some y => y.1)
      (fun o ho ↦ ?_) (fun o₁ ho₁ o₂ ho₂ heq ↦ ?_) (fun y hy ↦ ?_)
    · rcases o with _ | y
      · exact (hx_not_S ((H'.mem_neighborFinset _ _).mp ho)).elim
      · exact (H.mem_neighborFinset _ _).mpr ((H'.mem_neighborFinset _ _).mp ho)
    · rcases o₁ with _ | y₁
      · exact (hx_not_S ((H'.mem_neighborFinset _ _).mp ho₁)).elim
      · rcases o₂ with _ | y₂
        · exact (hx_not_S ((H'.mem_neighborFinset _ _).mp ho₂)).elim
        · exact congrArg some (Subtype.ext heq)
    · have hadj : H.Adj x.1 y := (H.mem_neighborFinset _ _).mp hy
      have hyUS : y ∈ US := by
        rcases mem_union.mp (hUW_univ ▸ mem_univ y) with hyU | hyW
        · exact mem_union_left S hyU
        · exact mem_union_right U ((hU_W_iff x.1 hxU y hyW).mp hadj)
      exact ⟨some ⟨y, hyUS⟩, (H'.mem_neighborFinset _ _).mpr hadj, rfl⟩
  have hdeg_S : ∀ (x : {x : V // x ∈ US}), x.1 ∈ S → H'.degree (some x) = k + r := by
    intro x hxS
    have hnb : H'.neighborFinset (some x) = Finset.univ.erase (some x) := by
      ext o
      simp only [mem_neighborFinset, mem_erase, mem_univ, and_true]
      rcases o with _ | y
      · simp [H', hxS]
      · simp only [H', auxApexGraph_adj_some_some]
        refine ⟨fun hadj h ↦ H.ne_of_adj hadj (congrArg Subtype.val (Option.some.inj h.symm)),
          fun hne ↦ ?_⟩
        have hval_ne : x.1 ≠ y.1 := fun hv ↦ hne (congrArg some (Subtype.ext hv.symm))
        exact (mem_union.mp y.2).elim (hSU_adj x.1 hxS y.1)
          (fun hyS ↦ hW_clique x.1 (hSW hxS) y.1 (hSW hyS) hval_ne)
    rw [← H'.card_neighborFinset_eq_degree, hnb, card_erase_of_mem (mem_univ _), card_univ,
      hcard_H']
    omega
  have hdeg_none : H'.degree none = r := by
    rw [← H'.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun o _ ↦ match o with | none => Classical.arbitrary V | some y => y.1)
      (fun o ho ↦ ?_) (fun o₁ ho₁ o₂ ho₂ heq ↦ ?_) (fun s hs ↦ ?_)
    · rcases o with _ | y
      · exact ((H'.mem_neighborFinset _ _).mp ho).elim
      · exact (H'.mem_neighborFinset _ _).mp ho
    · rcases o₁ with _ | y₁
      · exact ((H'.mem_neighborFinset _ _).mp ho₁).elim
      · rcases o₂ with _ | y₂
        · exact ((H'.mem_neighborFinset _ _).mp ho₂).elim
        · exact congrArg some (Subtype.ext heq)
    · exact ⟨some ⟨s, mem_union_right U hs⟩, (H'.mem_neighborFinset _ _).mpr hs, rfl⟩
  set m : ℕ := k + r + 1
  have hm3 : 3 ≤ m := by omega
  obtain ⟨w, hw_mono⟩ : ∃ w : Fin m ≃ Option {x : V // x ∈ US},
      Monotone fun i ↦ H'.degree (w i) := by
    let e₀ : Fin m ≃ Option {x : V // x ∈ US} := (Fintype.equivFinOfCardEq hcard_H').symm
    exact ⟨(Tuple.sort fun i ↦ H'.degree (e₀ i)).trans e₀,
      Tuple.monotone_sort fun i ↦ H'.degree (e₀ i)⟩
  have hH'_ham : H'.IsHamiltonian := by
    refine H'.isHamiltonian_of_chvatal w hm3 hw_mono fun j hj2 hj_deg ↦ ?_
    by_cases hj0 : j.val = 0
    · by_contra hlt
      push Not at hlt
      have hall_lt : ∀ i : Fin m, i.val ≤ m - 2 → H'.degree (w i) < k + r := by
        intro i hi
        have hle : i ≤ ⟨m - 2 - j.val, sub_two_sub_val_lt hm3 j⟩ :=
          Fin.le_def.mpr (by dsimp; omega)
        have hlt' : H'.degree (w i) < m - (j.val + 1) := (hw_mono hle).trans_lt hlt
        omega
      let idxS : Finset (Fin m) :=
        S.attach.map ⟨fun s ↦ w.symm (some ⟨s.1, mem_union_right U s.2⟩),
          fun a b hab ↦ Subtype.ext (Subtype.mk.inj (Option.some.inj (w.symm.injective hab)))⟩
      have hidxS_card : idxS.card = r := by simp [idxS, r]
      have hsub_last : idxS ⊆ {⟨m - 1, by omega⟩} := by
        intro i hi
        obtain ⟨s, -, rfl⟩ := mem_map.mp hi
        rw [mem_singleton]
        by_contra hne
        have hi_le : (w.symm (some ⟨s.1, mem_union_right U s.2⟩)).val ≤ m - 2 := by
          have := (w.symm (some ⟨s.1, mem_union_right U s.2⟩)).isLt
          have : (w.symm (some ⟨s.1, mem_union_right U s.2⟩)).val ≠ m - 1 :=
            fun hv ↦ hne (Fin.ext hv)
          omega
        have hlt_s := hall_lt _ hi_le
        rw [Equiv.apply_symm_apply, hdeg_S _ s.2] at hlt_s; omega
      have := Finset.card_le_card hsub_last
      simp only [hidxS_card, card_singleton] at this; omega
    · have hj_lt_k : j.val + 1 < k := by omega
      have heq_none : ∀ z : Option {x : V // x ∈ US}, H'.degree z < k → z = none := by
        rintro (_ | x) hdeg
        · rfl
        · rcases mem_union.mp x.2 with hxU | hxS
          · rw [hdeg_U x hxU] at hdeg; omega
          · rw [hdeg_S x hxS] at hdeg; omega
      have hw0 : w ⟨0, by omega⟩ = none := heq_none _
        ((hw_mono (Fin.le_def.mpr (Nat.zero_le j.val))).trans_lt (hj_deg.trans_lt hj_lt_k))
      have hwj : w j = none := heq_none _ (hj_deg.trans_lt hj_lt_k)
      exact (hj0 (Fin.ext_iff.mp (w.injective (hw0.trans hwj.symm))).symm).elim
  have : Nontrivial (Option {x : V // x ∈ US}) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c, hc⟩ := hH'_ham.exists_isHamiltonianCycle none
  have hlen_c : c.length = m := by rw [hc.length_eq, hcard_H']
  rcases c with _ | @⟨_, a₁, _, hadj₁, rest⟩
  · simp at hlen_c
  have hlen_rest : rest.length = k + r := by simpa [m] using hlen_c
  have hnd_rest : rest.support.Nodup := by simpa using hc.isCycle.isPath_tail.support_nodup
  rcases hrev : rest.reverse with _ | @⟨_, a₂, _, hadj₂, prev⟩
  · have := congrArg Walk.length hrev; simp [hlen_rest] at this; omega
  let p₀ : H'.Walk a₁ a₂ := prev.reverse
  have hrest_eq : rest = p₀.append (Walk.cons hadj₂.symm .nil) := by
    simpa [p₀] using congrArg Walk.reverse hrev
  have hsupp_rest : rest.support = p₀.support ++ [none] := by
    rw [hrest_eq, Walk.support_append]; rfl
  rw [hsupp_rest, List.nodup_append] at hnd_rest
  have hp₀_no_none : none ∉ p₀.support := fun hm_none ↦
    hnd_rest.2.2 _ hm_none _ (List.mem_singleton_self _) rfl
  have hp₀_len : p₀.length = k + r - 1 := by
    have := congrArg Walk.length hrest_eq; rw [Walk.length_append, hlen_rest] at this
    simp at this; omega
  obtain ⟨u₁, u₂, rfl, rfl, p₁, hp₁_len, hp₁_sub, hp₁_map⟩ := lift_auxApex_walk p₀ hp₀_no_none
  have hs₁ : u₁.1 ∈ S := hadj₁
  have hs₂ : u₂.1 ∈ S := hadj₂
  have hp₁_nd : p₁.support.Nodup :=
    List.Nodup.of_map some (hp₁_map ▸ hnd_rest.1.map (by
      rintro (_ | x) (_ | y) h
      · rfl
      · nomatch h
      · nomatch h
      · exact congrArg some (Subtype.ext (Option.some.inj h))))
  let R : Finset V := W \ S
  have hR_card : R.card = n - k - r := by rw [card_sdiff_of_subset hSW, hWcard]
  have h2k_le_cube : 2 * k ≤ k ^ 3 := by
    have : 2 * k ≤ k * (k * k) := by nlinarith
    linarith [show k * (k * k) = k ^ 3 by ring]
  have hR_pos : 1 ≤ R.card := by omega
  have hR_disj_US : Disjoint R US := by
    rw [Finset.disjoint_left]; intro x hxR hxUS
    exact (mem_union.mp hxUS).elim
      (fun hxU ↦ Finset.disjoint_left.mp hUW_disj hxU (mem_sdiff.mp hxR).1) (mem_sdiff.mp hxR).2
  have hL_ne : R.toList ≠ [] :=
    List.ne_nil_of_length_pos (by rw [length_toList]; exact hR_pos)
  obtain ⟨p₂, hp₂_len, hp₂_tail⟩ := clique_chain_walk hW_clique R.toList
    (fun x hx ↦ (mem_sdiff.mp (mem_toList.mp hx)).1) (nodup_toList R)
    (hSW hs₁) (fun hx ↦ (mem_sdiff.mp (mem_toList.mp hx)).2 hs₁)
    (hSW hs₂) (fun hx ↦ (mem_sdiff.mp (mem_toList.mp hx)).2 hs₂)
    (fun hemp ↦ (hL_ne hemp).elim)
  let C : H.Walk u₁.1 u₁.1 := p₁.append p₂
  have hC_len : C.length = n := by
    rw [Walk.length_append, hp₁_len, hp₀_len, hp₂_len, length_toList, hR_card]; omega
  have hp₁_cons : p₁.support = u₁.1 :: p₁.support.tail := walk_support_eq_cons_tail p₁
  have hC_tail : C.support.tail = p₁.support.tail ++ (R.toList ++ [u₁.1]) := by
    dsimp only [C]; rw [Walk.support_append, hp₂_tail]; conv_lhs => rw [hp₁_cons]
    rfl
  have hC_tail_nd : C.support.tail.Nodup := by
    rw [hC_tail, List.nodup_append]
    have hp₁_cons_nd := hp₁_cons ▸ hp₁_nd
    rw [List.nodup_cons] at hp₁_cons_nd
    refine ⟨hp₁_cons_nd.2, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨nodup_toList R, List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
      rw [List.mem_singleton.mp hy] at hxy; subst hxy
      exact (mem_sdiff.mp (mem_toList.mp hx)).2 hs₁
    · intro x hx y hy hxy; subst hxy
      have hxUS : x ∈ US := hp₁_sub x (hp₁_cons ▸ List.mem_cons_of_mem _ hx)
      exact (List.mem_append.mp hy).elim
        (fun hyR ↦ Finset.disjoint_left.mp hR_disj_US (mem_toList.mp hyR) hxUS)
        (fun hy1 ↦ hp₁_cons_nd.1 (List.mem_singleton.mp hy1 ▸ hx))
  exact hnot (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
    ⟨closed_walk_isCycle_of_tail_nodup C (by rw [hC_len]; omega) hC_tail_nd,
      hC_len.trans hcard.symm⟩).isHamiltonian

private lemma exists_threePartEquiv {V : Type*} [Fintype V] {a b c : ℕ}
    (hcard : Fintype.card V = a + b + c) {S R U : Finset V}
    (hSR : Disjoint S R) (hSU : Disjoint S U) (hRU : Disjoint R U)
    (hS : S.card = a) (hR : R.card = b) (hU : U.card = c) :
    ∃ e : Fin a ⊕ (Fin b ⊕ Fin c) ≃ V,
      (∀ i, e (.inl i) ∈ S) ∧ (∀ i, e (.inr (.inl i)) ∈ R) ∧ (∀ i, e (.inr (.inr i)) ∈ U) := by
  let eS : {x : V // x ∈ S} ≃ Fin a := Fintype.equivFinOfCardEq (by simp [hS])
  let eR : {x : V // x ∈ R} ≃ Fin b := Fintype.equivFinOfCardEq (by simp [hR])
  let eU : {x : V // x ∈ U} ≃ Fin c := Fintype.equivFinOfCardEq (by simp [hU])
  let f : Fin a ⊕ (Fin b ⊕ Fin c) → V
    | .inl i => (eS.symm i).1
    | .inr (.inl i) => (eR.symm i).1
    | .inr (.inr i) => (eU.symm i).1
  have hf_inj : Function.Injective f := by
    rintro (i | i | i) (j | j | j) hij <;> dsimp only [f] at hij
    · exact congrArg Sum.inl (eS.symm.injective (Subtype.ext hij))
    · exact (Finset.disjoint_left.mp hSR (eS.symm i).2 (hij ▸ (eR.symm j).2)).elim
    · exact (Finset.disjoint_left.mp hSU (eS.symm i).2 (hij ▸ (eU.symm j).2)).elim
    · exact (Finset.disjoint_left.mp hSR (hij ▸ (eS.symm j).2) (eR.symm i).2).elim
    · exact congrArg (Sum.inr ∘ Sum.inl) (eR.symm.injective (Subtype.ext hij))
    · exact (Finset.disjoint_left.mp hRU (eR.symm i).2 (hij ▸ (eU.symm j).2)).elim
    · exact (Finset.disjoint_left.mp hSU (hij ▸ (eS.symm j).2) (eU.symm i).2).elim
    · exact (Finset.disjoint_left.mp hRU (hij ▸ (eR.symm j).2) (eU.symm i).2).elim
    · exact congrArg (Sum.inr ∘ Sum.inr) (eU.symm.injective (Subtype.ext hij))
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hcard, add_assoc]⟩
  exact ⟨Equiv.ofBijective f hbij, fun i ↦ (eS.symm i).2, fun i ↦ (eR.symm i).2,
    fun i ↦ (eU.symm i).2⟩

private lemma exists_deleteEdges_of_iso_supergraph {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq W] {G H : SimpleGraph V} [DecidableRel G.Adj]
    {M : SimpleGraph W} [DecidableRel M.Adj]
    (ψ : M ≃g H) (hGH : G ≤ H) {k : ℕ} (g : Fin k → W)
    (hM_deg : ∀ u : Fin k, M.degree (g u) = k)
    (hG_deg : ∀ u : Fin k, k ≤ G.degree (ψ (g u))) :
    ∃ E' ⊆ M.edgeFinset.filter (fun e ↦ ∀ u : Fin k, g u ∉ e),
      Nonempty (G ≃g M.deleteEdges (E' : Set (Sym2 W))) := by
  classical
  let G' : SimpleGraph W := G.comap ψ.toEquiv
  let f_iso : G' ≃g G := { toEquiv := ψ.toEquiv, map_rel_iff' := Iff.rfl }
  have hG'M : G' ≤ M := fun x y hxy ↦ ψ.map_rel_iff'.mp (hGH hxy)
  let E' : Finset (Sym2 W) := M.edgeFinset \ G'.edgeFinset
  have hG'_eq : G' = M.deleteEdges (E' : Set (Sym2 W)) := by
    ext x y
    simp only [deleteEdges_adj, mem_coe, E', mem_sdiff, mem_edgeFinset]
    exact ⟨fun h ↦ ⟨hG'M h, fun ⟨_, hn⟩ ↦ hn h⟩,
      fun ⟨hm, hn⟩ ↦ by by_contra hg; exact hn ⟨hm, hg⟩⟩
  have hnb_eq : ∀ u : Fin k, G'.neighborFinset (g u) = M.neighborFinset (g u) := by
    intro u
    refine eq_of_subset_of_card_le (neighborFinset_subset_of_le hG'M (g u)) ?_
    rw [G'.card_neighborFinset_eq_degree, M.card_neighborFinset_eq_degree, hM_deg u,
      ← f_iso.degree_eq (g u)]
    exact hG_deg u
  refine ⟨E', ?_, ⟨f_iso.symm.trans (hG'_eq ▸ Iso.refl)⟩⟩
  intro e he
  rw [mem_sdiff] at he
  refine mem_filter.mpr ⟨he.1, fun u hu_mem ↦ ?_⟩
  induction e using Sym2.ind with | _ x y =>
  rw [mem_edgeFinset] at he
  rcases Sym2.mem_iff.mp hu_mem with rfl | rfl
  · have hy : y ∈ G'.neighborFinset (g u) :=
      (hnb_eq u).symm ▸ (M.mem_neighborFinset _ _).mpr he.1
    exact he.2 (mem_edgeFinset.mpr ((G'.mem_neighborFinset _ _).mp hy))
  · have hx : x ∈ G'.neighborFinset (g u) :=
      (hnb_eq u).symm ▸ (M.mem_neighborFinset _ _).mpr he.1.symm
    exact he.2 (mem_edgeFinset.mpr ((G'.mem_neighborFinset _ _).mp hx).symm)

/-- **Li–Ning Bondy–Chvátal stability theorem**: if a non-Hamiltonian simple graph `G` of order
`n ≥ k ^ 3 + k + 4` (`2 ≤ k`) has minimum degree at least `k` and satisfies
`(n - k) * (n - k - 1) + 2 * k ^ 2 < 2 * G.edgeFinset.card + (n - 2 * k - 1)`, then `G` is
isomorphic to an edge-deletion subgraph of `graphMk k n` or `graphLk k n` preserving all edges
incident to the degree-`k` part `.inr (.inr _)`. -/
theorem exists_iso_deleteEdges_graphMk_or_graphLk {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ}
    (hk : 2 ≤ k) (hn : k ^ 3 + k + 4 ≤ n) (hcard : Fintype.card V = n)
    (hmin : k ≤ G.minDegree) (hnot : ¬ G.IsHamiltonian)
    (hm : (n - k) * (n - k - 1) + 2 * k ^ 2 < 2 * G.edgeFinset.card + (n - 2 * k - 1)) :
    (∃ E' ⊆ yzEdgesMk k n,
        Nonempty (G ≃g (graphMk k n).deleteEdges (E' : Set (Sym2 (ExtVertMk k n))))) ∨
      (∃ E' ⊆ yzEdgesLk k n,
        Nonempty (G ≃g (graphLk k n).deleteEdges (E' : Set (Sym2 (ExtVertLk k n))))) := by
  classical
  have hk_cube : 8 ≤ k ^ 3 := by
    have hk_sq : 4 ≤ k * k := by nlinarith
    exact (Nat.mul_le_mul hk hk_sq).trans_eq (by ring)
  have h2k_lt : 2 * k + 4 ≤ n := by
    have : 2 * k ≤ k * (k * k) := by nlinarith
    have : 2 * k ≤ k ^ 3 := by linarith [show k * (k * k) = k ^ 3 by ring]
    omega
  let H : SimpleGraph V := bondyChvatalClosure G
  have hGH : G ≤ H := le_bondyChvatalClosure G
  have hH_closed : H.IsBondyChvatalClosed := isBondyChvatalClosed_bondyChvatalClosure G
  have hH_not : ¬ H.IsHamiltonian := fun hH ↦
    hnot ((isHamiltonian_bondyChvatalClosure_iff (by omega)).mp hH)
  have hG_deg_ge : ∀ x : V, k ≤ G.degree x := fun x ↦ hmin.trans (G.minDegree_le_degree x)
  have hH_deg_ge : ∀ x : V, k ≤ H.degree x := fun x ↦ by
    have hsub := card_le_card (neighborFinset_subset_of_le hGH x)
    rw [G.card_neighborFinset_eq_degree, H.card_neighborFinset_eq_degree] at hsub
    exact (hG_deg_ge x).trans hsub
  have hm_H : G.edgeFinset.card ≤ H.edgeFinset.card := card_le_card (edgeFinset_mono hGH)
  obtain ⟨v, hv_mono⟩ : ∃ v : Fin n ≃ V, Monotone fun i ↦ H.degree (v i) := by
    let e₀ : Fin n ≃ V := (Fintype.equivFinOfCardEq hcard).symm
    exact ⟨(Tuple.sort fun i ↦ H.degree (e₀ i)).trans e₀,
      Tuple.monotone_sort fun i ↦ H.degree (e₀ i)⟩
  have hn3 : 3 ≤ n := by omega
  have hfail : ∃ i₀ : Fin n, 2 * (i₀.val + 1) < n ∧ H.degree (v i₀) ≤ i₀.val + 1 ∧
      H.degree (v ⟨n - 2 - i₀.val, sub_two_sub_val_lt hn3 i₀⟩) < n - (i₀.val + 1) := by
    by_contra hall; push Not at hall
    exact hH_not (H.isHamiltonian_of_chvatal v hn3 hv_mono hall)
  obtain ⟨i₀, h2t, hdeg_i₀, hdeg_sym⟩ := hfail
  have ht_eq_k : i₀.val + 1 = k := by
    have hk_le : k ≤ i₀.val + 1 := (hH_deg_ge (v i₀)).trans hdeg_i₀
    by_contra hne
    have hedge_le := two_mul_card_edges_le_of_sorted_chvatal_fail v hn3 hv_mono h2t hdeg_i₀
      hdeg_sym
    have hgap := chvatal_quadratic_gap hk hn (by omega) h2t
    omega
  let U : Finset V := Finset.univ.filter fun x ↦ (v.symm x).val < k
  let W : Finset V := Finset.univ.filter fun x ↦ k ≤ (v.symm x).val
  have hUW_disj : Disjoint U W := by
    rw [Finset.disjoint_left]; intro x hxU hxW
    simp only [U, W, mem_filter, mem_univ, true_and] at hxU hxW; omega
  have hUW_univ : U ∪ W = Finset.univ := by ext x; simp [U, W, lt_or_ge]
  have hUcard : U.card = k := by
    rw [← Fintype.card_fin k, ← card_univ]
    exact Finset.card_bij (fun x hx ↦ ⟨(v.symm x).val, (mem_filter.mp hx).2⟩)
      (fun _ _ ↦ mem_univ _)
      (fun x₁ _ x₂ _ h ↦ v.symm.injective (Fin.ext (by simpa using Fin.ext_iff.mp h)))
      (fun j _ ↦ ⟨v ⟨j.val, by omega⟩, by simp [U, j.isLt], by simp⟩)
  have hWcard : W.card = n - k := by
    have := card_union_of_disjoint hUW_disj
    rw [hUW_univ, card_univ, hcard, hUcard] at this; omega
  have hU_deg : ∀ u ∈ U, H.degree u = k := by
    intro u hu
    have hu_lt : (v.symm u).val < k := (mem_filter.mp hu).2
    have hle : H.degree (v (v.symm u)) ≤ H.degree (v i₀) := hv_mono (Fin.le_def.mpr (by omega))
    rw [Equiv.apply_symm_apply] at hle
    exact le_antisymm (by omega) (hH_deg_ge u)
  have hdeg_mid : ∀ j : Fin n, j.val < n - k → H.degree (v j) ≤ n - k - 1 := by
    intro j hj
    have hle : j ≤ ⟨n - 2 - i₀.val, sub_two_sub_val_lt hn3 i₀⟩ :=
      Fin.le_def.mpr (by dsimp; omega)
    have hlt : H.degree (v j) < n - (i₀.val + 1) := (hv_mono hle).trans_lt hdeg_sym
    omega
  let defW : V → ℕ := fun w ↦ (n - k - 1) - H.degree w
  have hdefW_sum_lt : ∑ w ∈ W, defW w < n - 2 * k - 1 := by
    have hsplit_sum : 2 * H.edgeFinset.card + ∑ w ∈ W, defW w =
        (∑ u ∈ U, H.degree u) + ∑ w ∈ W, (H.degree w + defW w) := by
      rw [← H.sum_degrees_eq_twice_card_edges, ← hUW_univ,
        sum_union hUW_disj, sum_add_distrib, add_assoc]
    have hsum_U : ∑ u ∈ U, H.degree u = k * k := by
      rw [sum_congr rfl fun u hu ↦ hU_deg u hu, sum_const, hUcard, smul_eq_mul]
    let W₁ : Finset V := Finset.univ.filter fun x ↦ k ≤ (v.symm x).val ∧ (v.symm x).val < n - k
    let W₂ : Finset V := Finset.univ.filter fun x ↦ n - k ≤ (v.symm x).val
    have hW12_disj : Disjoint W₁ W₂ := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [W₁, W₂, mem_filter, mem_univ, true_and] at hx1 hx2; omega
    have hW12_eq : W = W₁ ∪ W₂ := by
      ext x; simp only [W, W₁, W₂, mem_union, mem_filter, mem_univ, true_and]; omega
    have hW₂_card : W₂.card = k := by
      rw [← Fintype.card_fin k, ← card_univ]
      refine Finset.card_bij
        (fun x hx ↦ ⟨(v.symm x).val - (n - k), by
          have := (v.symm x).isLt; have := (mem_filter.mp hx).2; omega⟩)
        (fun _ _ ↦ mem_univ _)
        (fun x₁ hx₁ x₂ hx₂ h ↦ by
          have := (mem_filter.mp hx₁).2; have := (mem_filter.mp hx₂).2
          have := Fin.ext_iff.mp h; dsimp at this
          exact v.symm.injective (Fin.ext (by omega)))
        (fun j _ ↦ ⟨v ⟨n - k + j.val, by omega⟩, by simp [W₂]; omega, Fin.ext (by simp)⟩)
    have hW₁_card : W₁.card = n - 2 * k := by
      have := card_union_of_disjoint hW12_disj
      rw [← hW12_eq, hWcard, hW₂_card] at this; omega
    have hsum_W₁ : ∑ w ∈ W₁, (H.degree w + defW w) = (n - 2 * k) * (n - k - 1) := by
      have hcongr : ∀ w ∈ W₁, H.degree w + defW w = n - k - 1 := fun w hw ↦ by
        have hle := hdeg_mid (v.symm w) (mem_filter.mp hw).2.2
        rw [Equiv.apply_symm_apply] at hle; dsimp [defW]; omega
      rw [sum_congr rfl hcongr, sum_const, hW₁_card, smul_eq_mul]
    have hsum_W₂ : ∑ w ∈ W₂, (H.degree w + defW w) ≤ k * (n - 1) := by
      refine (sum_le_sum fun w _ ↦ ?_).trans (by rw [sum_const, hW₂_card, smul_eq_mul])
      have hlt : H.degree w < n := hcard ▸ H.degree_lt_card_verts w
      dsimp [defW]; omega
    have htot_le : 2 * H.edgeFinset.card + ∑ w ∈ W, defW w ≤
        (n - k) * (n - k - 1) + 2 * k ^ 2 := by
      rw [hsplit_sum, hsum_U, hW12_eq, sum_union hW12_disj, hsum_W₁]
      have halg : k * k + ((n - 2 * k) * (n - k - 1) + k * (n - 1)) =
          (n - k) * (n - k - 1) + 2 * k ^ 2 := by
        zify [(by omega : 2 * k ≤ n), (by omega : k ≤ n), (by omega : 1 ≤ n - k),
          (by omega : 1 ≤ n)]
        ring
      omega
    omega
  have hW_deg_ge : ∀ w ∈ W, n - k - 1 ≤ H.degree w := by
    intro x₀ hx₀
    by_contra hlt; push Not at hlt
    set d : ℕ := H.degree x₀
    have hkd : k ≤ d := hH_deg_ge x₀
    by_cases hdk : d = k
    · have hx₀_def : defW x₀ = n - 2 * k - 1 := by dsimp [defW, d] at hdk ⊢; omega
      have hle : defW x₀ ≤ ∑ w ∈ W, defW w := single_le_sum (fun _ _ ↦ Nat.zero_le _) hx₀
      omega
    · let NonNbr : Finset V := (W.erase x₀).filter fun y ↦ ¬ H.Adj x₀ y
      let NbrW : Finset V := (W.erase x₀).filter fun y ↦ H.Adj x₀ y
      have hpart : NbrW.card + NonNbr.card = n - k - 1 := by
        have hdisj_nn : Disjoint NbrW NonNbr := by
          rw [Finset.disjoint_left]; intro y hy1 hy2
          exact (mem_filter.mp hy2).2 (mem_filter.mp hy1).2
        have hun_nn : NbrW ∪ NonNbr = W.erase x₀ := by
          ext y; simp only [NbrW, NonNbr, mem_union, mem_filter]; tauto
        rw [← card_union_of_disjoint hdisj_nn, hun_nn, card_erase_of_mem hx₀, hWcard]
      have hNbr_le : NbrW.card ≤ d :=
        (card_le_card fun y hy ↦ (H.mem_neighborFinset x₀ y).mpr (mem_filter.mp hy).2).trans_eq
          (H.card_neighborFinset_eq_degree x₀)
      have hdef_non : ∀ y ∈ NonNbr, d - k ≤ defW y := by
        intro y hy
        obtain ⟨hy_er, hnot_adj⟩ := mem_filter.mp hy
        have hsum_lt : H.degree x₀ + H.degree y < n := by
          by_contra hge; push Not at hge
          exact hnot_adj ((isBondyChvatalClosed_iff_degree H).mp hH_closed
            (ne_of_mem_erase hy_er).symm (hcard ▸ hge))
        dsimp [defW, d] at hsum_lt ⊢; omega
      have hx₀_not_non : x₀ ∉ NonNbr := fun h ↦ notMem_erase x₀ W (mem_filter.mp h).1
      have hins_sub : insert x₀ NonNbr ⊆ W := fun y hy ↦
        (mem_insert.mp hy).elim (fun h ↦ h ▸ hx₀) (fun h ↦ mem_of_mem_erase (mem_filter.mp h).1)
      have hsum_ge : defW x₀ + ∑ y ∈ NonNbr, defW y ≤ ∑ w ∈ W, defW w := by
        rw [← sum_insert hx₀_not_non]; exact sum_le_sum_of_subset hins_sub
      have hnon_sum_ge : (n - k - 1 - d) * (d - k) ≤ ∑ y ∈ NonNbr, defW y :=
        (Nat.mul_le_mul_right _ (by omega : n - k - 1 - d ≤ NonNbr.card)).trans
          (by rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum hdef_non)
      set a : ℕ := n - k - 1 - d
      set b : ℕ := d - k
      have hab : b ≤ a * b := by simpa using Nat.mul_le_mul_right b (by dsimp [a]; omega : 1 ≤ a)
      have hx₀_def : defW x₀ = a := rfl
      have : n - 2 * k - 1 = a + b := by dsimp [a, b]; omega
      omega
  have hW_clique : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → H.Adj x y := fun x hx y hy hxy ↦
    (isBondyChvatalClosed_iff_degree H).mp hH_closed hxy
      (by have := hW_deg_ge x hx; have := hW_deg_ge y hy; omega)
  let S : Finset V := W.filter fun w ↦ ∃ u ∈ U, H.Adj w u
  have hSW : S ⊆ W := filter_subset _ _
  have hS_deg : ∀ s ∈ S, n - k ≤ H.degree s := by
    intro s hs
    obtain ⟨hsW, u₀, hu₀U, hadj₀⟩ := mem_filter.mp hs
    have hsub : insert u₀ (W.erase s) ⊆ H.neighborFinset s := fun y hy ↦
      (H.mem_neighborFinset s y).mpr <| (mem_insert.mp hy).elim (fun h ↦ h ▸ hadj₀)
        (fun hy' ↦ hW_clique s hsW y (mem_of_mem_erase hy') (ne_of_mem_erase hy').symm)
    have hu₀_not : u₀ ∉ W.erase s := fun h ↦
      Finset.disjoint_left.mp hUW_disj hu₀U (mem_of_mem_erase h)
    rw [← H.card_neighborFinset_eq_degree]
    exact (by rw [card_insert_of_notMem hu₀_not, card_erase_of_mem hsW, hWcard]; omega :
      n - k ≤ (insert u₀ (W.erase s)).card).trans (card_le_card hsub)
  have hSU_adj : ∀ s ∈ S, ∀ u ∈ U, H.Adj s u := fun s hs u hu ↦
    (isBondyChvatalClosed_iff_degree H).mp hH_closed
      (fun h ↦ Finset.disjoint_left.mp hUW_disj (h ▸ hu) (hSW hs))
      (by have := hS_deg s hs; have := hU_deg u hu; omega)
  have hU_W_iff : ∀ u ∈ U, ∀ w ∈ W, H.Adj u w ↔ w ∈ S := fun u hu w hw ↦
    ⟨fun hadj ↦ mem_filter.mpr ⟨hw, u, hu, hadj.symm⟩, fun hwS ↦ (hSU_adj w hwS u hu).symm⟩
  have hU_inter_card : ∀ u ∈ U, ((H.neighborFinset u) ∩ U).card + S.card = k := by
    intro u hu
    have hnb_split : H.neighborFinset u = ((H.neighborFinset u) ∩ U) ∪ S := by
      ext y; simp only [mem_union, mem_inter, mem_neighborFinset]
      rcases mem_union.mp (hUW_univ ▸ mem_univ y) with hyU | hyW
      · simp [hyU, show y ∉ S from fun h ↦ Finset.disjoint_left.mp hUW_disj hyU (hSW h)]
      · simp [Finset.disjoint_right.mp hUW_disj hyW, hU_W_iff u hu y hyW]
    have hdisj : Disjoint ((H.neighborFinset u) ∩ U) S := hUW_disj.mono inter_subset_right hSW
    have := congrArg Finset.card hnb_split
    rw [H.card_neighborFinset_eq_degree, hU_deg u hu, card_union_of_disjoint hdisj] at this
    exact this.symm
  obtain ⟨u₀, hu₀U⟩ : U.Nonempty := card_pos.mp (by omega)
  have hr_le_k : S.card ≤ k := by have := hU_inter_card u₀ hu₀U; omega
  have hr_ne_zero : S.card ≠ 0 := by
    intro hr0
    have hc := hU_inter_card u₀ hu₀U; rw [hr0, add_zero] at hc
    have hsub : (H.neighborFinset u₀) ∩ U ⊆ U.erase u₀ := fun y hy ↦
      mem_erase.mpr ⟨(H.ne_of_adj ((H.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)).symm,
        (mem_inter.mp hy).2⟩
    have := card_le_card hsub; rw [hc, card_erase_of_mem hu₀U, hUcard] at this; omega
  have hnot_mid := not_two_le_card_S_lt_k hk hn hcard hH_not hUW_disj hUW_univ hUcard hWcard
    hSW hU_deg hW_clique hSU_adj hU_W_iff
  have hr_cases : S.card = k ∨ S.card = 1 := by omega
  let R : Finset V := W \ S
  have hSR : Disjoint S R := disjoint_sdiff_self_right
  have hSU : Disjoint S U := hUW_disj.symm.mono_left hSW
  have hRU : Disjoint R U := hUW_disj.symm.mono_left sdiff_subset
  rcases hr_cases with hr_k | hr_1
  · left
    have hRcard : R.card = n - 2 * k := by rw [card_sdiff_of_subset hSW, hWcard, hr_k]; omega
    have hU_indep : ∀ u ∈ U, ∀ u' ∈ U, ¬ H.Adj u u' := by
      intro u hu u' hu' hadj
      have hc := hU_inter_card u hu; rw [hr_k] at hc
      have hmem : u' ∈ (H.neighborFinset u) ∩ U :=
        mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr hadj, hu'⟩
      have := card_pos.mpr ⟨u', hmem⟩; omega
    obtain ⟨e, he_S, he_R, he_U⟩ := exists_threePartEquiv
      (by omega : Fintype.card V = k + (n - 2 * k) + k) hSR hSU hRU hr_k hRcard hUcard
    let ψ : graphMk k n ≃g H :=
      { toEquiv := e
        map_rel_iff' := by
          rintro (i | i | i) (j | j | j)
          · simp only [graphMk_adj_inl]
            exact ⟨fun h hij ↦ H.ne_of_adj h (congrArg (e ∘ Sum.inl) hij),
              fun hij ↦ hW_clique _ (hSW (he_S i)) _ (hSW (he_S j))
                (fun h ↦ hij (Sum.inl.inj (e.injective h)))⟩
          · simp only [graphMk_adj_inl_inr, iff_true]
            exact hW_clique _ (hSW (he_S i)) _ (mem_sdiff.mp (he_R j)).1
              (fun h ↦ by nomatch e.injective h)
          · simp only [graphMk_adj_inl_inr, iff_true]; exact hSU_adj _ (he_S i) _ (he_U j)
          · simp only [graphMk_adj_inr_inl, iff_true]
            exact hW_clique _ (mem_sdiff.mp (he_R i)).1 _ (hSW (he_S j))
              (fun h ↦ by nomatch e.injective h)
          · simp only [graphMk_adj_inr_inl_inr_inl]
            exact ⟨fun h hij ↦ H.ne_of_adj h (congrArg (fun x ↦ e (.inr (.inl x))) hij),
              fun hij ↦ hW_clique _ (mem_sdiff.mp (he_R i)).1 _ (mem_sdiff.mp (he_R j)).1
                (fun h ↦ hij (Sum.inl.inj (Sum.inr.inj (e.injective h))))⟩
          · simp only [not_graphMk_adj_inr_inl_inr_inr, iff_false]
            exact fun hadj ↦ (mem_sdiff.mp (he_R i)).2
              ((hU_W_iff _ (he_U j) _ (mem_sdiff.mp (he_R i)).1).mp hadj.symm)
          · simp only [graphMk_adj_inr_inl, iff_true]; exact (hSU_adj _ (he_S j) _ (he_U i)).symm
          · simp only [not_graphMk_adj_inr_inr_inr_inl, iff_false]
            exact fun hadj ↦ (mem_sdiff.mp (he_R j)).2
              ((hU_W_iff _ (he_U i) _ (mem_sdiff.mp (he_R j)).1).mp hadj)
          · simp only [not_graphMk_adj_inr_inr_inr_inr, iff_false]
            exact hU_indep _ (he_U i) _ (he_U j) }
    obtain ⟨E', hE', hiso⟩ := exists_deleteEdges_of_iso_supergraph ψ hGH
      (fun u ↦ .inr (.inr u)) degree_graphMk_inr_inr (fun u ↦ hG_deg_ge (e (.inr (.inr u))))
    exact ⟨E', yzEdgesMk_def k n ▸ hE', hiso⟩
  · right
    have hRcard : R.card = n - k - 1 := by rw [card_sdiff_of_subset hSW, hWcard, hr_1]
    have hU_clique : ∀ u ∈ U, ∀ u' ∈ U, u ≠ u' → H.Adj u u' := by
      intro u hu u' hu' hne
      have hc := hU_inter_card u hu; rw [hr_1] at hc
      have hsub : (H.neighborFinset u) ∩ U ⊆ U.erase u := fun y hy ↦
        mem_erase.mpr ⟨(H.ne_of_adj ((H.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)).symm,
          (mem_inter.mp hy).2⟩
      have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hu, hUcard]; omega)
      have hmem : u' ∈ (H.neighborFinset u) ∩ U := heq ▸ mem_erase.mpr ⟨hne.symm, hu'⟩
      exact (H.mem_neighborFinset _ _).mp (mem_inter.mp hmem).1
    obtain ⟨e, he_S, he_R, he_U⟩ := exists_threePartEquiv
      (by omega : Fintype.card V = 1 + (n - k - 1) + k) hSR hSU hRU hr_1 hRcard hUcard
    let ψ : graphLk k n ≃g H :=
      { toEquiv := e
        map_rel_iff' := by
          rintro (i | i | i) (j | j | j)
          · simp only [not_graphLk_adj_inl, iff_false]
            rw [Subsingleton.elim i j]; exact H.loopless.irrefl _
          · simp only [graphLk_adj_inl_inr, iff_true]
            exact hW_clique _ (hSW (he_S i)) _ (mem_sdiff.mp (he_R j)).1
              (fun h ↦ by nomatch e.injective h)
          · simp only [graphLk_adj_inl_inr, iff_true]; exact hSU_adj _ (he_S i) _ (he_U j)
          · simp only [graphLk_adj_inr_inl, iff_true]
            exact hW_clique _ (mem_sdiff.mp (he_R i)).1 _ (hSW (he_S j))
              (fun h ↦ by nomatch e.injective h)
          · simp only [graphLk_adj_inr_inl_inr_inl]
            exact ⟨fun h hij ↦ H.ne_of_adj h (congrArg (fun x ↦ e (.inr (.inl x))) hij),
              fun hij ↦ hW_clique _ (mem_sdiff.mp (he_R i)).1 _ (mem_sdiff.mp (he_R j)).1
                (fun h ↦ hij (Sum.inl.inj (Sum.inr.inj (e.injective h))))⟩
          · simp only [not_graphLk_adj_inr_inl_inr_inr, iff_false]
            exact fun hadj ↦ (mem_sdiff.mp (he_R i)).2
              ((hU_W_iff _ (he_U j) _ (mem_sdiff.mp (he_R i)).1).mp hadj.symm)
          · simp only [graphLk_adj_inr_inl, iff_true]; exact (hSU_adj _ (he_S j) _ (he_U i)).symm
          · simp only [not_graphLk_adj_inr_inr_inr_inl, iff_false]
            exact fun hadj ↦ (mem_sdiff.mp (he_R j)).2
              ((hU_W_iff _ (he_U i) _ (mem_sdiff.mp (he_R j)).1).mp hadj)
          · simp only [graphLk_adj_inr_inr_inr_inr]
            exact ⟨fun h hij ↦ H.ne_of_adj h (congrArg (fun x ↦ e (.inr (.inr x))) hij),
              fun hij ↦ hU_clique _ (he_U i) _ (he_U j)
                (fun h ↦ hij (Sum.inr.inj (Sum.inr.inj (e.injective h))))⟩ }
    obtain ⟨E', hE', hiso⟩ := exists_deleteEdges_of_iso_supergraph ψ hGH
      (fun u ↦ .inr (.inr u)) degree_graphLk_inr_inr (fun u ↦ hG_deg_ge (e (.inr (.inr u))))
    exact ⟨E', yzEdgesLk_def k n ▸ hE', hiso⟩

/-- Under the hypotheses of `exists_iso_deleteEdges_graphMk_or_graphLk`, the minimum degree of `G`
is equal to `k`. -/
theorem minDegree_eq_of_not_isHamiltonian_of_edge_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ}
    (hk : 2 ≤ k) (hn : k ^ 3 + k + 4 ≤ n) (hcard : Fintype.card V = n)
    (hmin : k ≤ G.minDegree) (hnot : ¬ G.IsHamiltonian)
    (hm : (n - k) * (n - k - 1) + 2 * k ^ 2 < 2 * G.edgeFinset.card + (n - 2 * k - 1)) :
    G.minDegree = k := by
  classical
  rcases exists_iso_deleteEdges_graphMk_or_graphLk hk hn hcard hmin hnot hm with
    ⟨E', hE', ⟨f⟩⟩ | ⟨E', hE', ⟨f⟩⟩
  · have hdeg := f.symm.degree_eq (.inr (.inr ⟨0, by omega⟩))
    rw [degree_deleteEdges_graphMk_inr_inr hE'] at hdeg
    exact le_antisymm ((G.minDegree_le_degree _).trans hdeg.le) hmin
  · have hdeg := f.symm.degree_eq (.inr (.inr ⟨0, by omega⟩))
    rw [degree_deleteEdges_graphLk_inr_inr hE'] at hdeg
    exact le_antisymm ((G.minDegree_le_degree _).trans hdeg.le) hmin

end LiNingStability

end Papers.arxiv_2109_07656
