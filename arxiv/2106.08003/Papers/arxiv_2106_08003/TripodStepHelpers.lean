module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Bekos, Martin Gronemann,
   Chrysanthi N. Raftopoulou, "On the Queue Number of Planar Graphs", arXiv:2106.08003,
   https://arxiv.org/abs/2106.08003. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_08003.TripodStepTwo

import Mathlib.Tactic.FinCases

/-!
# Helpers for the Three-Arc Sperner Tripod Step

This module collects the reusable sequential-slitting, signed Sperner outer-sum, and Property
`(P.8)` crossing-obstruction lemmas used by `TripodStepThree.lean` for Section 4.3
(`sec:planar-refine`) of Bekos, Gronemann, and Raftopoulou, *On the Queue Number of Planar Graphs*
(`arXiv:2106.08003`).

## Main results

* `Papers.arxiv_2106_08003.sperner_outer_sum_eq_one`: signed Sperner outer-boundary sum equals
  `+1` on a `3`-arc boundary partition colored `0, 1, 2`.
* `Papers.arxiv_2106_08003.slitPath_split3`,
  `Papers.arxiv_2106_08003.slitPath_lift_triangle`,
  `Papers.arxiv_2106_08003.slitPath_lift_disj_path`: sequential-slit transport lemmas.
* `Papers.arxiv_2106_08003.no_crossing_of_three_exits`: Property `(P.8)` for `3` vertical BFS
  paths ending at a triangle with distinct boundary exits.
-/

public section

namespace Papers.arxiv_2106_08003

open Equiv Equiv.Perm SimpleGraph

universe u

/-- Extending the boundary set `B ⊆ B'` by vertices disjoint from `bfsDownPath B v` leaves
`bfsDownPath` unchanged. -/
theorem bfsDownPath_eq_of_subset_disj {V : Type u} {H T_bfs : SimpleGraph V} {root : V}
    (hBFS : H.IsBFSTree T_bfs root) {B B' : Set V} (hB : root ∈ B) (hB' : root ∈ B')
    (hsub : B ⊆ B') {v : V} (hdisj : ∀ z ∈ bfsDownPath hBFS B hB v, z ∉ B') :
    bfsDownPath hBFS B' hB' v = bfsDownPath hBFS B hB v := by
  have hidx : bfsExitIdx hBFS B' hB' v = bfsExitIdx hBFS B hB v := by
    apply le_antisymm
    · by_contra hgt
      have hlt : bfsExitIdx hBFS B hB v < bfsExitIdx hBFS B' hB' v := not_le.mp hgt
      have hnot := bfsChain_not_mem_B_of_lt_exitIdx hBFS B' hB' v hlt
      have hmem : (bfsChain hBFS v)[bfsExitIdx hBFS B hB v]'(bfsExitIdx_lt hBFS B hB v) ∈ B' := by
        rw [← bfsExit_eq_getElem hBFS B hB v]
        exact hsub (bfsExit_mem_B hBFS B hB v)
      exact hnot hmem
    · by_contra hgt
      have hlt : bfsExitIdx hBFS B' hB' v < bfsExitIdx hBFS B hB v := not_le.mp hgt
      have hmemP : (bfsChain hBFS v)[bfsExitIdx hBFS B' hB' v]'(bfsExitIdx_lt hBFS B' hB' v) ∈
          bfsDownPath hBFS B hB v :=
        (mem_bfsDownPath_iff hBFS B hB v _).mpr ⟨bfsExitIdx hBFS B' hB' v, hlt, rfl⟩
      have hmemB' : (bfsChain hBFS v)[bfsExitIdx hBFS B' hB' v]'(bfsExitIdx_lt hBFS B' hB' v) ∈
          B' := by
        rw [← bfsExit_eq_getElem hBFS B' hB' v]
        exact bfsExit_mem_B hBFS B' hB' v
      exact hdisj _ hmemP hmemB'
  apply List.ext_getElem
  · rw [bfsDownPath_length, bfsDownPath_length, hidx]
  · intro i hi1 hi2
    rw [bfsDownPath_getElem, bfsDownPath_getElem]
    congr 1; omega

/-- Signed Sperner weight sum over an outer cycle split into `3` nonempty arcs colored `0, 1, 2`
equals `+1`. -/
theorem sperner_outer_sum_eq_one {W : Type u} {G : SimpleGraph W} {M : PlanarMap G}
    {d_out : G.Dart} {L : List G.Dart} (hL : IsFaceCycle M d_out L) (c : W → Fin 3)
    {n₀ n₁ n₂ : ℕ} (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hlen : L.length = n₀ + n₁ + n₂)
    (hc0 : ∀ (i : ℕ) (hi : i < L.length), i < n₀ → c (L[i]'hi).fst = 0)
    (hc1 : ∀ (i : ℕ) (hi : i < L.length), n₀ ≤ i → i < n₀ + n₁ → c (L[i]'hi).fst = 1)
    (hc2 : ∀ (i : ℕ) (hi : i < L.length), n₀ + n₁ ≤ i → c (L[i]'hi).fst = 2) :
    (L.map (spernerWeight c)).sum = 1 := by
  have hsum_fin : (L.map (spernerWeight c)).sum =
      ∑ i : Fin L.length, spernerWeight c (L[i.1]'i.2) := by
    rw [List.sum_eq_foldr, Fin.sum_univ_def]
    have hmap : (List.finRange L.length).map (fun i : Fin L.length ↦ spernerWeight c (L[i.1]'i.2)) =
        L.map (spernerWeight c) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp
    rw [hmap, List.sum_eq_foldr]
  rw [hsum_fin]
  let i0 : Fin L.length := ⟨n₀ - 1, by omega⟩
  rw [Finset.sum_eq_single i0]
  · have hfst : c (L[n₀ - 1]'(by omega)).fst = 0 := hc0 (n₀ - 1) (by omega) (by omega)
    have hstep := hL.snd_eq_next_fst (n₀ - 1) (by omega)
    have hmod : (n₀ - 1 + 1) % L.length = n₀ := by
      rw [show n₀ - 1 + 1 = n₀ by omega, Nat.mod_eq_of_lt (by omega)]
    have hsnd_eq : (L[n₀ - 1]'(by omega)).snd = (L[n₀]'(by omega)).fst := by
      simpa [hmod] using hstep
    have hsnd : c (L[n₀ - 1]'(by omega)).snd = 1 := by
      rw [hsnd_eq]; exact hc1 n₀ (by omega) le_rfl (by omega)
    exact spernerWeight_eq_one hfst hsnd
  · intro i _ hne
    have hne_val : i.1 ≠ n₀ - 1 := fun h ↦ hne (Fin.ext h)
    have hstep := hL.snd_eq_next_fst i.1 i.2
    by_cases hlt0 : i.1 < n₀
    · have hfst := hc0 i.1 i.2 hlt0
      have hmod : (i.1 + 1) % L.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hsnd : c (L[i.1]'i.2).snd = 0 := by
        rw [hstep]; simpa [hmod] using hc0 (i.1 + 1) (by omega) (by omega)
      exact spernerWeight_eq_zero (by simp [hfst, hsnd]) (by simp [hfst, hsnd])
    · by_cases hlt1 : i.1 < n₀ + n₁
      · have hfst := hc1 i.1 i.2 (not_lt.mp hlt0) hlt1
        have hmod : (i.1 + 1) % L.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        by_cases hlt1' : i.1 + 1 < n₀ + n₁
        · have hsnd : c (L[i.1]'i.2).snd = 1 := by
            rw [hstep]; simpa [hmod] using hc1 (i.1 + 1) (by omega) (by omega) hlt1'
          exact spernerWeight_eq_zero (by simp [hfst, hsnd]) (by simp [hfst, hsnd])
        · have hsnd : c (L[i.1]'i.2).snd = 2 := by
            rw [hstep]; simpa [hmod] using hc2 (i.1 + 1) (by omega) (by omega)
          exact spernerWeight_eq_zero (by simp [hfst, hsnd]) (by simp [hfst, hsnd])
      · have hfst := hc2 i.1 i.2 (not_lt.mp hlt1)
        exact spernerWeight_eq_zero (by simp [hfst]) (by simp [hfst])
  · intro h; exact (h (Finset.mem_univ i0)).elim

/-- Split `S.D_orig'` along a `3`-chunk decomposition `L = X ++ Y ++ Z`, preserving lengths,
dart projections, and `E.φ`-mapped vertex lists. -/
theorem slitPath_split3 {W : Type u} {G : SimpleGraph W} {M : PlanarMap G} {b_u : G.Dart}
    {X Y Z : List G.Dart} {P : List W} (S : SlitPath M b_u (X ++ Y ++ Z) P) :
    ∃ (X' Y' Z' : List S.G'.Dart),
      S.D_orig' = X' ++ Y' ++ Z' ∧
      ∃ (hX : X'.length = X.length) (hY : Y'.length = Y.length) (hZ : Z'.length = Z.length),
      (∀ (i : ℕ) (hi : i < X.length),
        S.proj (X'[i]'(hX ▸ hi)).fst = (X[i]'hi).fst ∧
        S.proj (X'[i]'(hX ▸ hi)).snd = (X[i]'hi).snd) ∧
      (∀ (i : ℕ) (hi : i < Y.length),
        S.proj (Y'[i]'(hY ▸ hi)).fst = (Y[i]'hi).fst ∧
        S.proj (Y'[i]'(hY ▸ hi)).snd = (Y[i]'hi).snd) ∧
      (∀ (i : ℕ) (hi : i < Z.length),
        S.proj (Z'[i]'(hZ ▸ hi)).fst = (Z[i]'hi).fst ∧
        S.proj (Z'[i]'(hZ ▸ hi)).snd = (Z[i]'hi).snd) := by
  have hlen : S.D_orig'.length = X.length + Y.length + Z.length := by
    rw [S.D_orig'_len]; simp [Nat.add_assoc]
  let X' := S.D_orig'.take X.length
  let Y' := (S.D_orig'.drop X.length).take Y.length
  let Z' := S.D_orig'.drop (X.length + Y.length)
  have hX_len : X'.length = X.length := by
    simp [X', Nat.min_eq_left (by omega : X.length ≤ S.D_orig'.length)]
  have hY_len : Y'.length = Y.length := by
    simp [Y', Nat.min_eq_left (by omega : Y.length ≤ S.D_orig'.length - X.length)]
  have hZ_len : Z'.length = Z.length := by simp [Z', hlen]
  refine ⟨X', Y', Z', ?_, hX_len, hY_len, hZ_len, ?_, ?_, ?_⟩
  · calc S.D_orig'
        = X' ++ S.D_orig'.drop X.length := (List.take_append_drop X.length S.D_orig').symm
      _ = X' ++ (Y' ++ (S.D_orig'.drop X.length).drop Y.length) := by
          congr 1; exact (List.take_append_drop Y.length _).symm
      _ = X' ++ Y' ++ Z' := by simp [Z', List.drop_drop, List.append_assoc]
  · intro i hi
    have hi' : i < (X ++ Y ++ Z).length := by simp; omega
    have h := S.D_orig'_proj i hi'
    have hL : (X ++ Y ++ Z)[i]'hi' = X[i]'hi := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hi]
    simp only [X', List.getElem_take, hL] at h ⊢
    exact h
  · intro i hi
    have hi' : X.length + i < (X ++ Y ++ Z).length := by simp; omega
    have h := S.D_orig'_proj (X.length + i) hi'
    have hL : (X ++ Y ++ Z)[X.length + i]'hi' = Y[i]'hi := by
      rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_right (Nat.le_add_right _ _)]
      simp
    simp only [Y', List.getElem_take, List.getElem_drop, hL] at h ⊢
    exact h
  · intro i hi
    have hi' : X.length + Y.length + i < (X ++ Y ++ Z).length := by simp; omega
    have h := S.D_orig'_proj (X.length + Y.length + i) hi'
    have hL : (X ++ Y ++ Z)[X.length + Y.length + i]'hi' = Z[i]'hi := by
      rw [List.getElem_append_right (by simp)]
      congr 1; simp only [List.length_append]; omega
    simp only [Z', List.getElem_drop, hL] at h ⊢
    exact h

/-- Lift an interior triangle `(f, fp f, fp² f)` across a `SlitPath` while preserving dart
projections on all `3` darts of the triangle. -/
theorem slitPath_lift_triangle {W : Type u} {G : SimpleGraph W} {M : PlanarMap G}
    {b_u : G.Dart} {L : List G.Dart} {P : List W} (S : SlitPath M b_u L P)
    {f : G.Dart} (hf_in : ¬ M.SameFace b_u f) :
    ∃ f' : S.G'.Dart,
      ¬ S.M'.SameFace S.b_u' f' ∧
      (S.proj f'.fst = f.fst ∧ S.proj f'.snd = f.snd) ∧
      (S.proj (S.M'.facePerm f').fst = (M.facePerm f).fst ∧
       S.proj (S.M'.facePerm f').snd = (M.facePerm f).snd) ∧
      (S.proj ((S.M'.facePerm ^ 2) f').fst = ((M.facePerm ^ 2) f).fst ∧
       S.proj ((S.M'.facePerm ^ 2) f').snd = ((M.facePerm ^ 2) f).snd) := by
  obtain ⟨f', hf'_in, hf'_pow⟩ := S.inner_lift f hf_in
  exact ⟨f', hf'_in, by simpa using hf'_pow 0, by simpa using hf'_pow 1, hf'_pow 2⟩

/-- Lift a simple strictly interior path `(b_other.fst :: Q)` across a `SlitPath` along a disjoint
base/path `(b_u.fst :: P)`. -/
theorem slitPath_lift_disj_path {W : Type u} {G : SimpleGraph W} {M : PlanarMap G}
    {b_u : G.Dart} {L : List G.Dart} {P : List W} (S : SlitPath M b_u L P)
    {b_other : G.Dart} {b_other' : S.G'.Dart} {Q : List W}
    (hb_proj : S.proj b_other'.fst = b_other.fst)
    (hb_not_dup : P ≠ [] → b_other.fst ∉ b_u.fst :: P.dropLast)
    (hQ_nodup : Q.Nodup)
    (hQ_in : ∀ w ∈ Q, ¬ onOuter M b_u w)
    (hQ_disj : ∀ w ∈ Q, w ∉ P)
    (hQ_chain : List.IsChain G.Adj (b_other.fst :: Q)) :
    let Q' : List S.V' := Q.map S.lift
    Q'.map S.proj = Q ∧
    Q'.Nodup ∧
    (∀ w ∈ Q', ¬ onOuter S.M' S.b_u' w) ∧
    List.IsChain S.G'.Adj (b_other'.fst :: Q') := by
  intro Q'
  have hmap : Q'.map S.proj = Q := by
    simp only [Q', List.map_map]
    conv_rhs => rw [← List.map_id Q]
    refine List.map_congr_left fun x _ ↦ S.proj_lift x
  have hnd : Q'.Nodup := List.Nodup.of_map S.proj (hmap.symm ▸ hQ_nodup)
  have hin : ∀ w ∈ Q', ¬ onOuter S.M' S.b_u' w := by
    intro w hw ho
    obtain ⟨x, hxQ, rfl⟩ := List.mem_map.mp hw
    rcases (S.onOuter_proj (S.lift x)).mp ho with h1 | h2
    · rw [S.proj_lift] at h1; exact hQ_in x hxQ h1
    · rw [S.proj_lift] at h2; exact hQ_disj x hxQ h2
  have hnot_dup_Q : ∀ x ∈ Q, P ≠ [] → x ∉ b_u.fst :: P.dropLast := by
    intro x hxQ _ hmem
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | h2
    · exact hQ_in b_u.fst hxQ ⟨b_u, M.sameFace_refl b_u, rfl⟩
    · exact hQ_disj x hxQ (List.dropLast_subset P h2)
  have hb_eq : b_other'.fst = S.lift b_other.fst :=
    S.unique_preimage b_other.fst hb_not_dup b_other'.fst hb_proj
  have hch : List.IsChain S.G'.Adj (b_other'.fst :: Q') := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hstep := (List.isChain_iff_getElem.mp hQ_chain) i (by simpa [Q'] using hi)
    cases i with
    | zero =>
      have h0 : 0 < Q.length := by simpa [Q'] using hi
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, Q', List.getElem_map] at hstep ⊢
      obtain ⟨y, hy_proj, hy_adj⟩ :=
        S.adj_lift_of_not_dup b_other.fst hb_not_dup (Q[0]'h0) hstep
      have hy_eq : y = S.lift (Q[0]'h0) :=
        S.unique_preimage (Q[0]'h0) (hnot_dup_Q _ (List.getElem_mem h0)) y hy_proj
      rw [hb_eq, ← hy_eq]; exact hy_adj
    | succ j =>
      have hj : j + 1 < Q.length := by simpa [Q'] using hi
      simp only [List.getElem_cons_succ, Q', List.getElem_map] at hstep ⊢
      obtain ⟨y, hy_proj, hy_adj⟩ := S.adj_lift_of_not_dup (Q[j]'(by omega))
        (hnot_dup_Q _ (List.getElem_mem (by omega))) (Q[j + 1]'hj) hstep
      have hy_eq : y = S.lift (Q[j + 1]'hj) :=
        S.unique_preimage (Q[j + 1]'hj) (hnot_dup_Q _ (List.getElem_mem hj)) y hy_proj
      rw [← hy_eq]; exact hy_adj
  exact ⟨hmap, hnd, hin, hch⟩

/-- Compute the `V`-projected vertex list of `S.D_down` followed by `[φ w]`, equal to
`[e_V] ++ P_V`. -/
theorem slitPath_D_down_proj_V {V : Type u} {W : Type u} {G : SimpleGraph W}
    {M : PlanarMap G} {b_u : G.Dart} {L : List G.Dart} {P_W : List W}
    (S : SlitPath M b_u L P_W) (φ : W → V) {w : W} {e_V : V} {P_V : List V}
    (hb_φ : φ b_u.fst = e_V) (hmap : P_W.map φ = P_V)
    (hnil : P_W = [] → b_u.fst = w) (hlast : P_W ≠ [] → P_W.getLast? = some w) :
    S.D_down.map (fun d ↦ φ (S.proj d.fst)) ++ [φ w] = [e_V] ++ P_V := by
  by_cases hPW0 : P_W = []
  · have hdown0 : S.D_down = [] :=
      List.eq_nil_of_length_eq_zero (by rw [S.D_down_len, hPW0]; rfl)
    have hPV0 : P_V = [] := by rw [← hmap, hPW0]; rfl
    have hew : e_V = φ w := by rw [← hb_φ, hnil hPW0]
    simp [hdown0, hPV0, hew]
  · have hPV_len : P_V.length = P_W.length := by rw [← hmap, List.length_map]
    apply List.ext_getElem
    · simp [S.D_down_len, hPV_len]
    · intro i hi1 hi2
      cases i with
      | zero =>
        have h0 : 0 < S.D_down.length := by rw [S.D_down_len]; exact List.length_pos_of_ne_nil hPW0
        rw [List.getElem_append_left (by simp [h0])]
        simp only [List.getElem_map, List.cons_append, List.nil_append, List.getElem_cons_zero]
        have h := (S.D_down_proj 0 (S.D_down_len ▸ h0)).1
        simp only [List.getElem_cons_zero] at h
        exact (congrArg φ h).trans hb_φ
      | succ j =>
        simp only [List.cons_append, List.nil_append, List.getElem_cons_succ]
        by_cases hj : j + 1 < S.D_down.length
        · rw [List.getElem_append_left (by simp [hj])]
          simp only [List.getElem_map]
          have h1 := (S.D_down_proj (j + 1) (S.D_down_len ▸ hj)).1
          simp only [List.getElem_cons_succ] at h1
          have hlt_j : j < P_W.length := by rw [← S.D_down_len]; omega
          rw [h1]
          have hm := congrArg (fun l : List V ↦ l[j]?) hmap
          simp only [List.getElem?_eq_getElem hlt_j,
            List.getElem?_eq_getElem (hPV_len.symm ▸ hlt_j),
            List.getElem?_map, Option.map_some, Option.some.injEq] at hm
          exact hm
        · have hj_eq : j + 1 = S.D_down.length := by
            simp only [List.length_append, List.length_map, List.length_cons,
              List.length_nil] at hi1
            omega
          rw [List.getElem_append_right (by simp [hj_eq])]
          simp only [List.length_map, hj_eq, Nat.sub_self, List.getElem_cons_zero]
          have hj_last : j = P_V.length - 1 := by rw [hPV_len, ← S.D_down_len]; omega
          have hgl := hlast hPW0
          rw [List.getLast?_eq_some_getLast hPW0] at hgl
          have hgw := Option.some.inj hgl
          rw [← hgw, List.getLast_eq_getElem]
          have hm := congrArg (fun l : List V ↦ l[P_W.length - 1]?) hmap
          have hlt_l : P_W.length - 1 < P_W.length :=
            Nat.sub_lt (List.length_pos_of_ne_nil hPW0) (by omega)
          simp only [List.getElem?_map, List.getElem?_eq_getElem hlt_l, Option.map_some] at hm
          have hlt_v : P_W.length - 1 < P_V.length := by omega
          rw [List.getElem?_eq_getElem hlt_v] at hm
          simpa [hj_last, hPV_len] using Option.some.inj hm

/-- Compute the `V`-projected vertex list of `S.D_up` equal to `P_V.reverse`. -/
theorem slitPath_D_up_proj_V {V : Type u} {W : Type u} {G : SimpleGraph W}
    {M : PlanarMap G} {b_u : G.Dart} {L : List G.Dart} {P_W : List W}
    (S : SlitPath M b_u L P_W) (φ : W → V) {P_V : List V} (hmap : P_W.map φ = P_V) :
    S.D_up.map (fun d ↦ φ (S.proj d.fst)) = P_V.reverse := by
  have hPV_len : P_V.length = P_W.length := by rw [← hmap, List.length_map]
  apply List.ext_getElem
  · simp [S.D_up_len, hPV_len]
  · intro i hi1 hi2
    have hi : i < P_W.length := by simpa [S.D_up_len] using hi1
    simp only [List.getElem_map, List.getElem_reverse]
    have h1 := (S.D_up_proj i hi).1
    rw [h1]
    have hlt : P_W.length - 1 - i < P_W.length := by omega
    have hm := congrArg (fun l : List V ↦ l[P_W.length - 1 - i]?) hmap
    simp only [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some] at hm
    rw [List.getElem?_eq_getElem (by omega : P_W.length - 1 - i < P_V.length)] at hm
    simpa [hPV_len] using Option.some.inj hm

/-- Exact interior vertex set after slitting an `EmbedMap` along `P_W` (whose `E.φ`-image is `P_V`
with `E.φ` injective on `E.innerVerts`, i.e., `E.dup_outer`). -/
theorem slitAlong_innerVerts {V : Type u} {H T_bfs : SimpleGraph V} {root : V}
    {hBFS : H.IsBFSTree T_bfs root} (E : EmbedMap hBFS) {b_u : E.G.Dart} {L_rot : List E.G.Dart}
    (hsf_bu : E.M.SameFace E.d_out b_u) {P_W : List E.W} (S : SlitPath E.M b_u L_rot P_W)
    (hbfs_P : ∀ w ∈ P_W, ∀ y : E.W, ¬ onOuter E.M b_u y → y ∉ P_W →
      E.φ y ∉ bfsChain hBFS (E.φ w))
    {P_V : List V} (hmap : P_W.map E.φ = P_V) :
    (E.slitAlong hsf_bu P_W S hbfs_P).innerVerts = E.innerVerts \ { v : V | v ∈ P_V } := by
  ext v
  simp only [EmbedMap.mem_innerVerts_iff, Set.mem_sdiff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hnot := (S.onOuter_proj x).not.mp hx
    push Not at hnot
    have hnotE : ¬ onOuter E.M E.d_out (S.proj x) := fun h ↦
      hnot.1 ((onOuter_congr_sameFace hsf_bu _).mp h)
    refine ⟨⟨S.proj x, hnotE, rfl⟩, ?_⟩
    intro hvP
    simp only [Set.mem_ofPred_eq, ← hmap, List.mem_map] at hvP
    obtain ⟨z, hzP, hzφ⟩ := hvP
    exact hnot.2 (E.eq_of_not_onOuter_of_φ_eq hnotE hzφ.symm ▸ hzP)
  · rintro ⟨⟨z, hz_in, rfl⟩, hz_notP⟩
    refine ⟨S.lift z, ?_, congrArg E.φ (S.proj_lift z)⟩
    intro ho
    rcases (S.onOuter_proj (S.lift z)).mp ho with h1 | h2
    · rw [S.proj_lift] at h1
      exact hz_in ((onOuter_congr_sameFace hsf_bu z).mpr h1)
    · rw [S.proj_lift] at h2
      exact hz_notP (hmap ▸ List.mem_map_of_mem h2)

/-- Property `(P.8)` for `3` vertical BFS paths ending at a triangle `(y 0, y 1, y 2)` with pairwise
distinct boundary exits on the outer face of `R`. -/
theorem no_crossing_of_three_exits {V : Type u} {H T_bfs : SimpleGraph V} {root : V}
    (hW : H.IsWagnerPlanar) {hBFS : H.IsBFSTree T_bfs root} (R : RegionState hBFS)
    (y : Fin 3 → V)
    (hadj : ∀ s t : Fin 3, s ≠ t → H.Adj (y s) (y t))
    (hex_ne : ∀ s t : Fin 3, s ≠ t →
      bfsExit hBFS (R.E.innerVerts)ᶜ R.root_mem_compl_inner (y s) ≠
      bfsExit hBFS (R.E.innerVerts)ᶜ R.root_mem_compl_inner (y t))
    (hex_out : ∀ s : Fin 3,
      bfsExit hBFS (R.E.innerVerts)ᶜ R.root_mem_compl_inner (y s) ∈ R.U 0 ++ R.U 1 ++ R.U 2) :
    ∀ (s t : Fin 3), s ≠ t → ∀ {u_s v_s u_t v_t : V},
      u_s ∈ bfsDownPath hBFS (R.E.innerVerts)ᶜ R.root_mem_compl_inner (y s) →
      v_s ∈ bfsDownPath hBFS (R.E.innerVerts)ᶜ R.root_mem_compl_inner (y s) →
      u_t ∈ bfsDownPath hBFS (R.E.innerVerts)ᶜ R.root_mem_compl_inner (y t) →
      v_t ∈ bfsDownPath hBFS (R.E.innerVerts)ᶜ R.root_mem_compl_inner (y t) →
      H.dist root v_s = H.dist root u_s + 1 →
      H.dist root u_t = H.dist root u_s →
      H.dist root v_t = H.dist root u_s + 1 →
      ¬ (H.Adj u_s v_t ∧ H.Adj u_t v_s) := by
  let B : Set V := (R.E.innerVerts)ᶜ
  have hrootB : root ∈ B := R.root_mem_compl_inner
  intro s t hst u_s v_s u_t v_t hus hvs hut hvt hdv_s hdu_t hdv_t ⟨hc1, hc2⟩
  have hr_ex : ∃ r : Fin 3, r ≠ s ∧ r ≠ t := by
    fin_cases s <;> fin_cases t
    · exact (hst rfl).elim
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact (hst rfl).elim
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact (hst rfl).elim
  obtain ⟨r, hrs, hrt⟩ := hr_ex
  have hdisj : ∀ (a b : Fin 3), a ≠ b → ∀ {u_a : V},
      u_a ∈ bfsDownPath hBFS B hrootB (y a) →
      ∀ z, H.dist root u_a ≤ H.dist root z →
        z ∈ bfsChain hBFS (y a) → z ∉ bfsChain hBFS (y b) := by
    intro a b hab u_a hua z hge hza hzb
    have hzPa : z ∈ bfsDownPath hBFS B hrootB (y a) :=
      bfsChain_mem_downPath_of_dist_ge hBFS B hrootB hua hza hge
    have hz_in : z ∈ R.E.innerVerts := by
      have := bfsDownPath_not_mem_B hBFS B hrootB hzPa; simpa [B] using this
    obtain ⟨iz, hiz, hzeq⟩ := List.getElem_of_mem hzb
    by_cases hlt : iz < bfsExitIdx hBFS B hrootB (y b)
    · have hzPb : z ∈ bfsDownPath hBFS B hrootB (y b) :=
        (mem_bfsDownPath_iff hBFS B hrootB (y b) z).mpr ⟨iz, hlt, hzeq⟩
      exact bfsDownPath_disjoint_of_exit_ne hBFS B hrootB (hex_ne a b hab) z hzPa hzPb
    · have hge_idx : bfsExitIdx hBFS B hrootB (y b) ≤ iz := not_lt.mp hlt
      have hex_lt := bfsExitIdx_lt hBFS B hrootB (y b)
      have hdrop := bfsChain_drop_eq hBFS (y b) (bfsExitIdx hBFS B hrootB (y b)) hex_lt
      have hz_ex : z ∈ bfsChain hBFS (bfsExit hBFS B hrootB (y b)) := by
        rw [bfsExit_eq_getElem hBFS B hrootB (y b), ← hdrop]
        refine List.mem_iff_getElem.mpr
          ⟨iz - bfsExitIdx hBFS B hrootB (y b), by rw [List.length_drop]; omega, ?_⟩
        simp only [List.getElem_drop]
        have hsum : bfsExitIdx hBFS B hrootB (y b) +
            (iz - bfsExitIdx hBFS B hrootB (y b)) = iz := by omega
        simpa [hsum] using hzeq
      obtain ⟨xe, hxe_out, hxe_φ⟩ := (R.mem_outer_iff _).mpr (hex_out b)
      obtain ⟨xz, hxz_in, hxz_φ⟩ := hz_in
      exact R.E.bfs_closed xe hxe_out xz hxz_in (hxe_φ.symm ▸ hxz_φ.symm ▸ hz_ex)
  exact no_crossing_edges_of_tripod hW hBFS (hadj s r hrs.symm) (hadj t r hrt.symm)
    (bfsDownPath_subset_bfsChain hBFS B hrootB hus)
    (bfsDownPath_subset_bfsChain hBFS B hrootB hvs)
    (bfsDownPath_subset_bfsChain hBFS B hrootB hut)
    (bfsDownPath_subset_bfsChain hBFS B hrootB hvt)
    rfl hdv_s hdu_t hdv_t
    (hdisj s t hst hus) (hdisj s r hrs.symm hus)
    (fun z hz ↦ hdisj t r hrt.symm hut z (hdu_t.symm ▸ hz))
    hc1 hc2

/-! ### Stage 1: Oriented Sperner Rainbow Triangle and Lifted Vertical Paths -/

/-- Data extracted from the oriented Sperner lemma on a `3`-arc `RegionState`: the interior
rainbow triangle `f₀ : w 1 → w 0`, its `3` lifted vertical BFS paths `(b s, PW s)`, exact
boundary split indices `idx s`, and the `3`-chunk outer cycle split `C₀₁ ++ C₁₂ ++ C₂₀`. -/
structure RainbowData {V : Type u} {H T_bfs : SimpleGraph V} {root : V}
    {hBFS : H.IsBFSTree T_bfs root} (R : RegionState hBFS) where
  /-- Oriented interior rainbow dart `f₀ : w 1 → w 0`. -/
  f₀ : R.E.G.Dart
  hf₀_in : ¬ R.E.M.SameFace R.E.d_out f₀
  /-- The three vertices of the rainbow triangle in `R.E.W`. -/
  w : Fin 3 → R.E.W
  hw0 : w 0 = (R.E.M.facePerm f₀).fst
  hw1 : w 1 = f₀.fst
  hw2 : w 2 = ((R.E.M.facePerm ^ 2) f₀).fst
  hf₀_snd : f₀.snd = w 0
  hf₁_snd : (R.E.M.facePerm f₀).snd = w 2
  hf₂_snd : ((R.E.M.facePerm ^ 2) f₀).snd = w 1
  /-- Ambient projections of the three rainbow vertices in `H`. -/
  y : Fin 3 → V
  hy_eq : ∀ s, y s = R.E.φ (w s)
  /-- The three ambient vertical BFS paths in `H`. -/
  P_V : Fin 3 → List V
  hPV_eq : ∀ s, P_V s = bfsDownPath hBFS (R.E.innerVerts)ᶜ R.root_mem_compl_inner (y s)
  /-- Exit vertices of the three BFS paths on the outer boundary arcs `R.U s`. -/
  e_V : Fin 3 → V
  heV_eq : ∀ s, e_V s = bfsExit hBFS (R.E.innerVerts)ᶜ R.root_mem_compl_inner (y s)
  he_ne : ∀ s t : Fin 3, s ≠ t → e_V s ≠ e_V t
  hPV_disj : ∀ s t : Fin 3, s ≠ t → ∀ v ∈ P_V s, v ∉ P_V t
  hno_cross : ∀ (s t : Fin 3), s ≠ t → ∀ {u_s v_s u_t v_t : V},
    u_s ∈ P_V s → v_s ∈ P_V s → u_t ∈ P_V t → v_t ∈ P_V t →
    H.dist root v_s = H.dist root u_s + 1 →
    H.dist root u_t = H.dist root u_s →
    H.dist root v_t = H.dist root u_s + 1 →
    ¬ (H.Adj u_s v_t ∧ H.Adj u_t v_s)
  /-- Outer-face exit darts on `R.E.L` projecting to `e_V s`. -/
  b : Fin 3 → R.E.G.Dart
  /-- Lifted interior path vertices in `R.E.W` projecting to `P_V s`. -/
  PW : Fin 3 → List R.E.W
  hb_m : ∀ s, b s ∈ R.E.L
  hb_φ : ∀ s, R.E.φ (b s).fst = e_V s
  hPW_map : ∀ s, (PW s).map R.E.φ = P_V s
  hPW_nd : ∀ s, (PW s).Nodup
  hPW_in : ∀ s, ∀ u ∈ PW s, ¬ onOuter R.E.M R.E.d_out u
  hPW_ch : ∀ s, List.IsChain R.E.G.Adj ((b s).fst :: PW s)
  hPW_nil : ∀ s, PW s = [] → (b s).fst = w s
  hPW_last : ∀ s, PW s ≠ [] → (PW s).getLast? = some (w s)
  /-- Indices of the exit vertices `e_V s` along each boundary arc `R.U s`. -/
  idx : Fin 3 → ℕ
  hidx_lt : ∀ s, idx s < (R.U s).length
  hidx_get : ∀ s, (R.U s)[idx s]'(hidx_lt s) = e_V s
  /-- Outer-cycle dart chunk from `b 0` to `b 1`. -/
  C₀₁ : List R.E.G.Dart
  /-- Outer-cycle dart chunk from `b 1` to `b 2`. -/
  C₁₂ : List R.E.G.Dart
  /-- Outer-cycle dart chunk from `b 2` to `b 0`. -/
  C₂₀ : List R.E.G.Dart
  hC₀₁_pos : 0 < C₀₁.length
  hC₁₂_pos : 0 < C₁₂.length
  hC₂₀_pos : 0 < C₂₀.length
  hC₀₁_head : C₀₁[0]'hC₀₁_pos = b 0
  hC₁₂_head : C₁₂[0]'hC₁₂_pos = b 1
  hC₂₀_head : C₂₀[0]'hC₂₀_pos = b 2
  hcyc0 : IsFaceCycle R.E.M (b 0) (C₀₁ ++ C₁₂ ++ C₂₀)
  hC₀₁_map : C₀₁.map (fun d ↦ R.E.φ d.fst) = (R.U 0).drop (idx 0) ++ (R.U 1).take (idx 1)
  hC₁₂_map : C₁₂.map (fun d ↦ R.E.φ d.fst) = (R.U 1).drop (idx 1) ++ (R.U 2).take (idx 2)
  hC₂₀_map : C₂₀.map (fun d ↦ R.E.φ d.fst) = (R.U 2).drop (idx 2) ++ (R.U 0).take (idx 0)
  hnot_dup_tip : ∀ s t : Fin 3, PW s ≠ [] → w t ∉ (b s).fst :: (PW s).dropLast

theorem sperner_rainbow_data {V : Type u} {H T_bfs : SimpleGraph V} {root : V}
    (hW : H.IsWagnerPlanar) {hBFS : H.IsBFSTree T_bfs root} (R : RegionState hBFS)
    (hU0 : R.U 0 ≠ []) (hU1 : R.U 1 ≠ []) (hU2 : R.U 2 ≠ []) :
    Nonempty (RainbowData R) := by
  classical
  have : Finite R.E.W := R.E.finiteW
  have : Finite R.E.G.Dart := R.E.M.finite_dart
  let n₀ := (R.U 0).length
  let n₁ := (R.U 1).length
  let n₂ := (R.U 2).length
  have hn₀ : 0 < n₀ := List.length_pos_of_ne_nil hU0
  have hn₁ : 0 < n₁ := List.length_pos_of_ne_nil hU1
  have hn₂ : 0 < n₂ := List.length_pos_of_ne_nil hU2
  have hL_len : R.E.L.length = n₀ + n₁ + n₂ := by
    have := congrArg List.length R.outer_split
    simp only [List.length_map, List.length_append] at this
    exact this
  let B : Set V := (R.E.innerVerts)ᶜ
  have hrootB : root ∈ B := R.root_mem_compl_inner
  let eOf : R.E.W → V := fun x ↦ bfsExit hBFS B hrootB (R.E.φ x)
  have heOf_outer : ∀ x : R.E.W, eOf x ∈ R.U 0 ++ R.U 1 ++ R.U 2 := by
    intro x
    by_cases hx : onOuter R.E.M R.E.d_out x
    · have hxB : R.E.φ x ∈ B := fun ⟨y, hy_in, hy_eq⟩ ↦ hy_in (R.φ_inj hy_eq ▸ hx)
      have heq : eOf x = R.E.φ x := bfsExit_eq_self_of_mem hBFS B hrootB hxB
      rw [heq]; exact (R.mem_outer_iff _).mp ⟨x, hx, rfl⟩
    · obtain ⟨b_e, _, hb_m, hb_φ, _⟩ := R.E.bfsDownPath_lift hx
      have hmem : R.E.φ b_e.fst ∈ R.U 0 ++ R.U 1 ++ R.U 2 := by
        rw [← R.outer_split]; exact List.mem_map_of_mem hb_m
      change bfsExit hBFS B hrootB (R.E.φ x) ∈ R.U 0 ++ R.U 1 ++ R.U 2
      exact hb_φ ▸ hmem
  have hnodup_U := R.outer_nodup
  have hdisj01 : ∀ v ∈ R.U 0, v ∉ R.U 1 := fun v h0 h1 ↦
    (List.nodup_append.mp (List.nodup_append.mp hnodup_U).1).2.2 v h0 v h1 rfl
  have hdisj02 : ∀ v ∈ R.U 0, v ∉ R.U 2 := fun v h0 h2 ↦
    (List.nodup_append.mp hnodup_U).2.2 v (List.mem_append_left _ h0) v h2 rfl
  have hdisj12 : ∀ v ∈ R.U 1, v ∉ R.U 2 := fun v h1 h2 ↦
    (List.nodup_append.mp hnodup_U).2.2 v (List.mem_append_right _ h1) v h2 rfl
  let c : R.E.W → Fin 3 := fun x ↦
    if eOf x ∈ R.U 0 then 0 else if eOf x ∈ R.U 1 then 1 else 2
  have hc_iff0 : ∀ x, c x = 0 ↔ eOf x ∈ R.U 0 := fun x ↦ by
    dsimp only [c]; split_ifs with h0 h1 <;> simp_all
  have hc_iff1 : ∀ x, c x = 1 ↔ eOf x ∈ R.U 1 := fun x ↦ by
    dsimp only [c]; split_ifs with h0 h1
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ (hdisj01 _ h0 h).elim⟩
    · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ (h1 h).elim⟩
  have hc_iff2 : ∀ x, c x = 2 ↔ eOf x ∈ R.U 2 := fun x ↦ by
    dsimp only [c]; split_ifs with h0 h1
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ (hdisj02 _ h0 h).elim⟩
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ (hdisj12 _ h1 h).elim⟩
    · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
      have hm := heOf_outer x
      simp only [List.mem_append] at hm
      rcases hm with (hm0 | hm1) | hm2
      · exact (h0 hm0).elim
      · exact (h1 hm1).elim
      · exact hm2
  have hL_φ_get : ∀ (i : ℕ) (hi : i < R.E.L.length),
      R.E.φ (R.E.L[i]'hi).fst =
        (R.U 0 ++ R.U 1 ++ R.U 2)[i]'(by simp only [List.length_append]; omega) := by
    intro i hi
    have hm := congrArg (fun l : List V ↦ l[i]?) R.outer_split
    have hi' : i < (R.U 0 ++ R.U 1 ++ R.U 2).length := by simp only [List.length_append]; omega
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
      Option.map_some, Option.some.injEq] at hm
    exact hm
  have hc_outer_get : ∀ (i : ℕ) (hi : i < R.E.L.length),
      eOf (R.E.L[i]'hi).fst =
        (R.U 0 ++ R.U 1 ++ R.U 2)[i]'(by simp only [List.length_append]; omega) := by
    intro i hi
    have ho : onOuter R.E.M R.E.d_out (R.E.L[i]'hi).fst :=
      ⟨R.E.L[i]'hi, (R.E.isFaceCycle.2.2.1 _).mp (List.getElem_mem hi), rfl⟩
    have hB : R.E.φ (R.E.L[i]'hi).fst ∈ B := fun ⟨y, hy_in, hy_eq⟩ ↦ hy_in (R.φ_inj hy_eq ▸ ho)
    exact (bfsExit_eq_self_of_mem hBFS B hrootB hB).trans (hL_φ_get i hi)
  have hsum_one : (R.E.L.map (spernerWeight c)).sum = 1 := by
    apply sperner_outer_sum_eq_one R.E.isFaceCycle c hn₀ hn₁ hn₂ hL_len
    · intro i hi hlt
      rw [hc_iff0, hc_outer_get i hi,
        List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_left hlt]
      exact List.getElem_mem hlt
    · intro i hi hge hlt
      rw [hc_iff1, hc_outer_get i hi,
        List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_right hge]
      exact List.getElem_mem (by omega)
    · intro i hi hge
      rw [hc_iff2, hc_outer_get i hi,
        List.getElem_append_right (by simp only [List.length_append]; omega)]
      exact List.getElem_mem (by simp only [List.length_append]; omega)
  obtain ⟨f₀, hf₀_in, hc_f0, hc_f1, hc_f2⟩ :=
    sperner_oriented_rainbow_triangle R.E.M R.E.isFaceCycle R.E.nearTri c hsum_one
  let f₁ : R.E.G.Dart := R.E.M.facePerm f₀
  let f₂ : R.E.G.Dart := (R.E.M.facePerm ^ 2) f₀
  have htri_f0 : (R.E.M.facePerm ^ 3) f₀ = f₀ := R.E.nearTri f₀ (fun h ↦ hf₀_in h.symm)
  have hf₀_snd : f₀.snd = f₁.fst := (R.E.M.facePerm_fst f₀).symm
  have hf₁_snd : f₁.snd = f₂.fst := by
    have h1 := (R.E.M.facePerm_fst f₁).symm
    have h2 : R.E.M.facePerm f₁ = f₂ := by dsimp only [f₁, f₂]; rw [pow_two, Perm.mul_apply]
    rwa [h2] at h1
  have hf₂_snd : f₂.snd = f₀.fst := by
    have h1 := (R.E.M.facePerm_fst f₂).symm
    have h2 : R.E.M.facePerm f₂ = f₀ := by
      dsimp only [f₂]; rw [← Perm.mul_apply, ← pow_succ', htri_f0]
    rwa [h2] at h1
  let w : Fin 3 → R.E.W := ![f₁.fst, f₀.fst, f₂.fst]
  have hcw : ∀ s : Fin 3, c (w s) = s := fun s ↦ by
    fin_cases s
    · exact hc_f1
    · exact hc_f0
    · exact hc_f2
  let y : Fin 3 → V := fun s ↦ R.E.φ (w s)
  let P_V : Fin 3 → List V := fun s ↦ bfsDownPath hBFS B hrootB (y s)
  let e_V : Fin 3 → V := fun s ↦ bfsExit hBFS B hrootB (y s)
  have he_mem_U : ∀ s : Fin 3, e_V s ∈ R.U s := fun s ↦ by
    fin_cases s
    · exact (hc_iff0 (w 0)).mp (hcw 0)
    · exact (hc_iff1 (w 1)).mp (hcw 1)
    · exact (hc_iff2 (w 2)).mp (hcw 2)
  have he_ne : ∀ s t : Fin 3, s ≠ t → e_V s ≠ e_V t := fun s t hst heq ↦ by
    fin_cases s <;> fin_cases t
    · exact hst rfl
    · exact hdisj01 _ (he_mem_U 0) (heq ▸ he_mem_U 1)
    · exact hdisj02 _ (he_mem_U 0) (heq ▸ he_mem_U 2)
    · exact hdisj01 _ (he_mem_U 0) (heq.symm ▸ he_mem_U 1)
    · exact hst rfl
    · exact hdisj12 _ (he_mem_U 1) (heq ▸ he_mem_U 2)
    · exact hdisj02 _ (he_mem_U 0) (heq.symm ▸ he_mem_U 2)
    · exact hdisj12 _ (he_mem_U 1) (heq.symm ▸ he_mem_U 2)
    · exact hst rfl
  have hPV_disj : ∀ s t : Fin 3, s ≠ t → ∀ v ∈ P_V s, v ∉ P_V t := fun s t hst ↦
    bfsDownPath_disjoint_of_exit_ne hBFS B hrootB (he_ne s t hst)
  have hy_adj : ∀ s t : Fin 3, s ≠ t → H.Adj (y s) (y t) := by
    intro s t hst
    fin_cases s <;> fin_cases t
    · exact (hst rfl).elim
    · exact R.E.φ_adj (by change R.E.G.Adj f₁.fst f₀.fst; rw [← hf₀_snd]; exact f₀.adj.symm)
    · exact R.E.φ_adj (by change R.E.G.Adj f₁.fst f₂.fst; rw [← hf₁_snd]; exact f₁.adj)
    · exact R.E.φ_adj (by change R.E.G.Adj f₀.fst f₁.fst; rw [← hf₀_snd]; exact f₀.adj)
    · exact (hst rfl).elim
    · exact R.E.φ_adj (by change R.E.G.Adj f₀.fst f₂.fst; rw [← hf₂_snd]; exact f₂.adj.symm)
    · exact R.E.φ_adj (by change R.E.G.Adj f₂.fst f₁.fst; rw [← hf₁_snd]; exact f₁.adj.symm)
    · exact R.E.φ_adj (by change R.E.G.Adj f₂.fst f₀.fst; rw [← hf₂_snd]; exact f₂.adj)
    · exact (hst rfl).elim
  have hlift : ∀ s : Fin 3, ∃ (b_s : R.E.G.Dart) (P_W : List R.E.W),
      b_s ∈ R.E.L ∧ R.E.φ b_s.fst = e_V s ∧
      P_W.map R.E.φ = P_V s ∧ P_W.Nodup ∧
      (∀ u ∈ P_W, ¬ onOuter R.E.M R.E.d_out u) ∧
      List.IsChain R.E.G.Adj (b_s.fst :: P_W) ∧
      (P_W = [] → b_s.fst = w s) ∧
      (P_W ≠ [] → P_W.getLast? = some (w s)) := by
    intro s
    by_cases hwo : onOuter R.E.M R.E.d_out (w s)
    · have hwB : y s ∈ B := fun ⟨z, hz_in, hz_eq⟩ ↦ hz_in (R.φ_inj hz_eq ▸ hwo)
      have hnil : P_V s = [] := (bfsDownPath_eq_nil_iff hBFS B hrootB (y s)).mpr hwB
      have heq : e_V s = y s := bfsExit_eq_self_of_mem hBFS B hrootB hwB
      obtain ⟨b_s, hbm, hbfst⟩ := List.mem_map.mp ((R.E.onOuter_iff_mem_L_fst (w s)).mp hwo)
      exact ⟨b_s, [], hbm, by rw [hbfst, heq], by simp [hnil], List.nodup_nil,
        fun _ h ↦ by simp at h, List.isChain_singleton _, fun _ ↦ hbfst, fun h ↦ (h rfl).elim⟩
    · obtain ⟨b_s, P_W, hbm, hbφ, hmap, hnd, hin, hch, hgl⟩ := R.E.bfsDownPath_lift hwo
      have hne : P_W ≠ [] := fun h ↦ by simp [h] at hgl
      exact ⟨b_s, P_W, hbm, hbφ, hmap, hnd, hin, hch, fun h ↦ (hne h).elim, fun _ ↦ hgl⟩
  obtain ⟨b₀, PW₀, hb₀_m, hb₀_φ, hPW₀_map, hPW₀_nd, hPW₀_in, hPW₀_ch, hPW₀_nil, hPW₀_last⟩ :=
    hlift 0
  obtain ⟨b₁, PW₁, hb₁_m, hb₁_φ, hPW₁_map, hPW₁_nd, hPW₁_in, hPW₁_ch, hPW₁_nil, hPW₁_last⟩ :=
    hlift 1
  obtain ⟨b₂, PW₂, hb₂_m, hb₂_φ, hPW₂_map, hPW₂_nd, hPW₂_in, hPW₂_ch, hPW₂_nil, hPW₂_last⟩ :=
    hlift 2
  obtain ⟨idx₀, hidx₀_lt, hidx₀_get⟩ := List.mem_iff_getElem.mp (he_mem_U 0)
  obtain ⟨idx₁, hidx₁_lt, hidx₁_get⟩ := List.mem_iff_getElem.mp (he_mem_U 1)
  obtain ⟨idx₂, hidx₂_lt, hidx₂_get⟩ := List.mem_iff_getElem.mp (he_mem_U 2)
  let k₀ : ℕ := idx₀
  let k₁ : ℕ := n₀ + idx₁
  let k₂ : ℕ := n₀ + n₁ + idx₂
  have hk₀_lt : k₀ < R.E.L.length := by omega
  have hk₁_lt : k₁ < R.E.L.length := by omega
  have hk₂_lt : k₂ < R.E.L.length := by omega
  have hb₀_get : R.E.L[k₀]'hk₀_lt = b₀ := by
    have hsf := (R.E.isFaceCycle.2.2.1 _).mp (List.getElem_mem hk₀_lt)
    have hsf' := (R.E.isFaceCycle.2.2.1 b₀).mp hb₀_m
    apply R.E.M.eq_of_sameFace_of_fst_eq R.E.conn (hsf.symm.trans hsf')
    apply R.φ_inj
    rw [hL_φ_get k₀ hk₀_lt, hb₀_φ,
      List.getElem_append_left (by simp only [List.length_append]; omega),
      List.getElem_append_left hidx₀_lt]
    exact hidx₀_get
  have hb₁_get : R.E.L[k₁]'hk₁_lt = b₁ := by
    have hsf := (R.E.isFaceCycle.2.2.1 _).mp (List.getElem_mem hk₁_lt)
    have hsf' := (R.E.isFaceCycle.2.2.1 b₁).mp hb₁_m
    apply R.E.M.eq_of_sameFace_of_fst_eq R.E.conn (hsf.symm.trans hsf')
    apply R.φ_inj
    rw [hL_φ_get k₁ hk₁_lt, hb₁_φ,
      List.getElem_append_left (by simp only [List.length_append]; omega),
      List.getElem_append_right (by omega : n₀ ≤ k₁)]
    have hsub : k₁ - (R.U 0).length = idx₁ := by omega
    simpa [hsub] using hidx₁_get
  have hb₂_get : R.E.L[k₂]'hk₂_lt = b₂ := by
    have hsf := (R.E.isFaceCycle.2.2.1 _).mp (List.getElem_mem hk₂_lt)
    have hsf' := (R.E.isFaceCycle.2.2.1 b₂).mp hb₂_m
    apply R.E.M.eq_of_sameFace_of_fst_eq R.E.conn (hsf.symm.trans hsf')
    apply R.φ_inj
    rw [hL_φ_get k₂ hk₂_lt, hb₂_φ,
      List.getElem_append_right (by simp only [List.length_append]; omega)]
    have hsub : k₂ - ((R.U 0).length + (R.U 1).length) = idx₂ := by omega
    simpa [hsub] using hidx₂_get
  let C₀₁ : List R.E.G.Dart := (R.E.L.drop k₀).take (k₁ - k₀)
  let C₁₂ : List R.E.G.Dart := (R.E.L.drop k₁).take (k₂ - k₁)
  let C₂₀ : List R.E.G.Dart := R.E.L.drop k₂ ++ R.E.L.take k₀
  have hC₀₁_len : C₀₁.length = k₁ - k₀ := by
    simp [C₀₁, Nat.min_eq_left (by omega : k₁ - k₀ ≤ R.E.L.length - k₀)]
  have hC₁₂_len : C₁₂.length = k₂ - k₁ := by
    simp [C₁₂, Nat.min_eq_left (by omega : k₂ - k₁ ≤ R.E.L.length - k₁)]
  have hC₂₀_len : C₂₀.length = (R.E.L.length - k₂) + k₀ := by
    simp [C₂₀, Nat.min_eq_left (by omega : k₀ ≤ R.E.L.length)]
  have hC_rot : R.E.L.drop k₀ ++ R.E.L.take k₀ = C₀₁ ++ C₁₂ ++ C₂₀ := by
    have h1 : R.E.L.drop k₀ = C₀₁ ++ R.E.L.drop k₁ := by
      have h := (List.take_append_drop (k₁ - k₀) (R.E.L.drop k₀)).symm
      rw [List.drop_drop, show k₀ + (k₁ - k₀) = k₁ by omega] at h
      exact h
    have h2 : R.E.L.drop k₁ = C₁₂ ++ R.E.L.drop k₂ := by
      have h := (List.take_append_drop (k₂ - k₁) (R.E.L.drop k₁)).symm
      rw [List.drop_drop, show k₁ + (k₂ - k₁) = k₂ by omega] at h
      exact h
    rw [h1, h2]; simp [C₂₀, List.append_assoc]
  have hC₀₁_map : C₀₁.map (fun d ↦ R.E.φ d.fst) = (R.U 0).drop idx₀ ++ (R.U 1).take idx₁ := by
    dsimp only [C₀₁]
    rw [List.map_take, List.map_drop, R.outer_split]
    have hdrop : (R.U 0 ++ R.U 1 ++ R.U 2).drop k₀ = (R.U 0).drop idx₀ ++ (R.U 1 ++ R.U 2) := by
      rw [List.append_assoc, List.drop_append_of_le_length (by omega : k₀ ≤ (R.U 0).length)]
    rw [hdrop, List.take_append]
    have hlen_d : ((R.U 0).drop idx₀).length = n₀ - idx₀ := by simp [n₀]
    rw [List.take_of_length_le (by omega), hlen_d,
      show k₁ - k₀ - (n₀ - idx₀) = idx₁ by omega,
      List.take_append_of_le_length (by omega : idx₁ ≤ (R.U 1).length)]
  have hC₁₂_map : C₁₂.map (fun d ↦ R.E.φ d.fst) = (R.U 1).drop idx₁ ++ (R.U 2).take idx₂ := by
    dsimp only [C₁₂]
    rw [List.map_take, List.map_drop, R.outer_split]
    have hdrop : (R.U 0 ++ R.U 1 ++ R.U 2).drop k₁ = (R.U 1).drop idx₁ ++ R.U 2 := by
      rw [List.drop_append_of_le_length (by simp only [List.length_append]; omega),
        List.drop_append, List.drop_of_length_le (by omega : (R.U 0).length ≤ k₁),
        List.nil_append, show k₁ - (R.U 0).length = idx₁ by omega]
    rw [hdrop, List.take_append]
    have hlen_d : ((R.U 1).drop idx₁).length = n₁ - idx₁ := by simp [n₁]
    rw [List.take_of_length_le (by omega), hlen_d,
      show k₂ - k₁ - (n₁ - idx₁) = idx₂ by omega]
  have hC₂₀_map : C₂₀.map (fun d ↦ R.E.φ d.fst) = (R.U 2).drop idx₂ ++ (R.U 0).take idx₀ := by
    dsimp only [C₂₀]
    rw [List.map_append, List.map_drop, List.map_take, R.outer_split]
    have hdrop : (R.U 0 ++ R.U 1 ++ R.U 2).drop k₂ = (R.U 2).drop idx₂ := by
      rw [List.drop_append, List.drop_of_length_le (by simp [n₀, n₁, k₂]), List.nil_append]
      congr 1; simp only [List.length_append]; omega
    have htake : (R.U 0 ++ R.U 1 ++ R.U 2).take k₀ = (R.U 0).take idx₀ := by
      rw [List.append_assoc, List.take_append_of_le_length (by omega : k₀ ≤ (R.U 0).length)]
    rw [hdrop, htake]
  have hsf_b0 : R.E.M.SameFace R.E.d_out b₀ := (R.E.isFaceCycle.2.2.1 b₀).mp hb₀_m
  have hcyc0 : IsFaceCycle R.E.M b₀ (C₀₁ ++ C₁₂ ++ C₂₀) := by
    have hrot := IsFaceCycle.rotate (by simpa [List.take_append_drop] using R.E.isFaceCycle :
      IsFaceCycle R.E.M R.E.d_out (R.E.L.take k₀ ++ R.E.L.drop k₀))
    rw [hC_rot] at hrot
    exact hrot.change_base hsf_b0
  let bFn : Fin 3 → R.E.G.Dart := ![b₀, b₁, b₂]
  let PWFn : Fin 3 → List R.E.W := ![PW₀, PW₁, PW₂]
  let idxFn : Fin 3 → ℕ := ![idx₀, idx₁, idx₂]
  have hb_φ_fn : ∀ s, R.E.φ (bFn s).fst = e_V s := fun s ↦ by
    fin_cases s <;> [exact hb₀_φ; exact hb₁_φ; exact hb₂_φ]
  have hPW_map_fn : ∀ s, (PWFn s).map R.E.φ = P_V s := fun s ↦ by
    fin_cases s <;> [exact hPW₀_map; exact hPW₁_map; exact hPW₂_map]
  have hPW_in_fn : ∀ s, ∀ u ∈ PWFn s, ¬ onOuter R.E.M R.E.d_out u := fun s ↦ by
    fin_cases s <;> [exact hPW₀_in; exact hPW₁_in; exact hPW₂_in]
  have hPW_nd_fn : ∀ s, (PWFn s).Nodup := fun s ↦ by
    fin_cases s <;> [exact hPW₀_nd; exact hPW₁_nd; exact hPW₂_nd]
  have hPW_last_fn : ∀ s, PWFn s ≠ [] → (PWFn s).getLast? = some (w s) := fun s ↦ by
    fin_cases s <;> [exact hPW₀_last; exact hPW₁_last; exact hPW₂_last]
  have hnot_dup_tip : ∀ s t : Fin 3, PWFn s ≠ [] → w t ∉ (bFn s).fst :: (PWFn s).dropLast := by
    intro s t hne hmem
    simp only [List.mem_cons] at hmem
    rcases hmem with h1 | h2
    · have hc_eq : c (w t) = c (bFn s).fst := congrArg c h1
      have hcb : c (bFn s).fst = s := by
        have hbo : onOuter R.E.M R.E.d_out (bFn s).fst := by
          by_contra hnot
          exact bfsExit_mem_B hBFS B hrootB (y s) ⟨(bFn s).fst, hnot, hb_φ_fn s⟩
        have hbB : R.E.φ (bFn s).fst ∈ B := fun ⟨z, hzin, hzeq⟩ ↦ hzin (R.φ_inj hzeq ▸ hbo)
        have heq : eOf (bFn s).fst = e_V s :=
          (bfsExit_eq_self_of_mem hBFS B hrootB hbB).trans (hb_φ_fn s)
        fin_cases s
        · exact (hc_iff0 _).mpr (heq ▸ he_mem_U 0)
        · exact (hc_iff1 _).mpr (heq ▸ he_mem_U 1)
        · exact (hc_iff2 _).mpr (heq ▸ he_mem_U 2)
      have hts : t = s := (hcw t).symm.trans (hc_eq.trans hcb)
      subst hts
      have hw_in := hPW_in_fn t (w t) (List.mem_of_getLast? (hPW_last_fn t hne))
      have hw_B : R.E.φ (w t) ∈ B := h1 ▸ hb_φ_fn t ▸ bfsExit_mem_B hBFS B hrootB (y t)
      exact hw_B ⟨w t, hw_in, rfl⟩
    · by_cases hts : t = s
      · subst hts
        have hnd := hPW_nd_fn t
        rw [← List.dropLast_append_getLast hne] at hnd
        have hgl : (PWFn t).getLast hne = w t :=
          Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans (hPW_last_fn t hne))
        rw [hgl, List.nodup_append] at hnd
        exact hnd.2.2 (w t) h2 (w t) (List.mem_singleton_self _) rfl
      · have hwt_in_Ps : R.E.φ (w t) ∈ P_V s :=
          hPW_map_fn s ▸ List.mem_map_of_mem (List.dropLast_subset _ h2)
        have hex_eq := bfsExit_eq_of_mem_bfsDownPath hBFS B hrootB hwt_in_Ps
        exact he_ne t s hts hex_eq
  refine ⟨{
    f₀ := f₀
    hf₀_in := hf₀_in
    w := w
    hw0 := rfl
    hw1 := rfl
    hw2 := rfl
    hf₀_snd := hf₀_snd
    hf₁_snd := hf₁_snd
    hf₂_snd := hf₂_snd
    y := y
    hy_eq := fun _ ↦ rfl
    P_V := P_V
    hPV_eq := fun _ ↦ rfl
    e_V := e_V
    heV_eq := fun _ ↦ rfl
    he_ne := he_ne
    hPV_disj := hPV_disj
    hno_cross := no_crossing_of_three_exits hW R y hy_adj he_ne (fun s ↦ by
      have hm := he_mem_U s
      fin_cases s
      · exact List.mem_append_left _ (List.mem_append_left _ hm)
      · exact List.mem_append_left _ (List.mem_append_right _ hm)
      · exact List.mem_append_right _ hm)
    b := bFn
    PW := PWFn
    hb_m := fun s ↦ by fin_cases s <;> [exact hb₀_m; exact hb₁_m; exact hb₂_m]
    hb_φ := hb_φ_fn
    hPW_map := hPW_map_fn
    hPW_nd := hPW_nd_fn
    hPW_in := hPW_in_fn
    hPW_ch := fun s ↦ by fin_cases s <;> [exact hPW₀_ch; exact hPW₁_ch; exact hPW₂_ch]
    hPW_nil := fun s ↦ by fin_cases s <;> [exact hPW₀_nil; exact hPW₁_nil; exact hPW₂_nil]
    hPW_last := hPW_last_fn
    idx := idxFn
    hidx_lt := fun s ↦ by fin_cases s <;> [exact hidx₀_lt; exact hidx₁_lt; exact hidx₂_lt]
    hidx_get := fun s ↦ by fin_cases s <;> [exact hidx₀_get; exact hidx₁_get; exact hidx₂_get]
    C₀₁ := C₀₁
    C₁₂ := C₁₂
    C₂₀ := C₂₀
    hC₀₁_pos := by omega
    hC₁₂_pos := by omega
    hC₂₀_pos := by omega
    hC₀₁_head := by simp [C₀₁, bFn, hb₀_get]
    hC₁₂_head := by simp [C₁₂, bFn, hb₁_get]
    hC₂₀_head := by
      rw [List.getElem_append_left (by simp; omega)]
      simp [bFn, hb₂_get]
    hcyc0 := hcyc0
    hC₀₁_map := hC₀₁_map
    hC₁₂_map := hC₁₂_map
    hC₂₀_map := hC₂₀_map
    hnot_dup_tip := hnot_dup_tip
  }⟩

end Papers.arxiv_2106_08003
