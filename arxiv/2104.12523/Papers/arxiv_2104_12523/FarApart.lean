module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Coudert, André Nusser, Laurent
   Viennot, "Enumeration of Far-Apart Pairs by Decreasing Distance for Faster Hyperbolicity
   Computation", arXiv:2104.12523, https://arxiv.org/abs/2104.12523. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2104_12523.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Max

/-!
# Far Vertices, Shortest-Path Trees, and Reverse BFS (`arXiv:2104.12523`, §2 & Appendix B)

Formalization of the structural properties of $v$-far vertices and far-apart pairs from
Coudert, Nusser, and Viennot (`arXiv:2104.12523`):

* **Lemma 1** (`lem:far`, `main.tex:198-203`): vertex $u$ is $v$-far iff $u$ is a rooted leaf
  of every shortest-path tree rooted at $v$.
* **Corollary 1** (`cor:ecc`, `main.tex:208-210`): every vertex attaining $\mathrm{d}(u, v) =
  \mathrm{ecc}(u)$ is $u$-far, so $F_u$ is nonempty (`main.tex:216`).
* **Corollary 2** (`cor:diameterisfarapart`, `main.tex:212-214`): every diametral pair is
  far-apart.
* **Complete graphs and $p \times q$ grids** (`main.tex:193`): exact classification of far-apart
  pairs in `⊤` and `pathGraph p □ pathGraph q` (two unordered pairs for $p, q \ge 2$).
* **Corollary 5** (`cor:meanleaf`, `main.tex:919-921`) and **4-cycle sharpness** (`main.tex:923`):
  every shortest-path tree rooted at $v$ has at least $|F_v|$ rooted leaves, and on `cycleGraph 4`
  every shortest-path tree rooted at `0` has `2` leaves while $|F_0| = 1$.
* **Appendix B Reverse BFS Lemma** (`main.tex:928-944`): neighbor distance bounds for far vertices,
  exact layer recovery $L_d = \{u \mid \mathrm{d}(v, u) = d\}$ from $F_v$ and distances,
  pairwise layer disjointness, exact recovery of $S = \{u \mid \mathrm{d}(v, u) \ge c\}$, and
  exact work count $|F_v| + \sum_{u \in S} |N(u)|$.
-/

public section

namespace Papers.arxiv_2104_12523

open SimpleGraph

/-! ### Shortest-Path Tree Construction and Lemma 1 (`lem:far`) -/

section ShortestPathTrees

variable {V : Type*}

/-- Every non-root vertex `w ≠ v` in a connected graph has a neighbor closer to `v` by `1`. -/
private lemma exists_dist_pred_adj {G : SimpleGraph V} (hconn : G.Connected) {v w : V}
    (hne : w ≠ v) : ∃ u : V, G.Adj w u ∧ G.dist v u + 1 = G.dist v w := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist w v
  have hpos : 0 < p.length := hp ▸ hconn.pos_dist_of_ne hne
  cases p with
  | nil => simp at hpos
  | @cons _ u _ hadj q =>
    refine ⟨u, hadj, ?_⟩
    simp only [Walk.length_cons] at hp
    have hq : G.dist u v ≤ q.length := dist_le q
    have htri : G.dist v w ≤ G.dist v u + 1 := by
      have := hconn.dist_triangle (u := v) (v := u) (w := w)
      rwa [dist_eq_one_iff_adj.mpr hadj.symm] at this
    rw [SimpleGraph.dist_comm (u := w) (v := v)] at hp
    rw [SimpleGraph.dist_comm (u := u) (v := v)] at hq
    omega

/-- Spanning graph defined by a parent map `p : V → V` rooted at `v`. -/
private def parentTree (v : V) (p : V → V) (hp_ne : ∀ w, w ≠ v → p w ≠ w) : SimpleGraph V where
  Adj x y := (x ≠ v ∧ p x = y) ∨ (y ≠ v ∧ p y = x)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨hne, hp⟩ | ⟨hne, hp⟩ <;> exact hp_ne x hne hp⟩

private lemma parentTree_le {G : SimpleGraph V} {v : V} {p : V → V}
    (hp_adj : ∀ w, w ≠ v → G.Adj w (p w)) :
    parentTree v p (fun w hne ↦ (hp_adj w hne).ne.symm) ≤ G := by
  intro x y hxy
  rcases hxy with ⟨hne, rfl⟩ | ⟨hne, rfl⟩
  · exact hp_adj x hne
  · exact (hp_adj y hne).symm

private lemma parentTree_exists_walk_len {G : SimpleGraph V} (hconn : G.Connected) {v : V}
    {p : V → V} (hp_adj : ∀ w, w ≠ v → G.Adj w (p w))
    (hp_dist : ∀ w, w ≠ v → G.dist v (p w) + 1 = G.dist v w) :
    ∀ (k : ℕ) (w : V), G.dist v w = k →
      ∃ q : (parentTree v p (fun x hne ↦ (hp_adj x hne).ne.symm)).Walk v w, q.length = k := by
  intro k
  induction k with
  | zero =>
    intro w hw
    have rflw : v = w := (hconn.dist_eq_zero_iff).mp hw
    subst rflw
    exact ⟨.nil, rfl⟩
  | succ k ih =>
    intro w hw
    have hne : w ≠ v := by
      rintro rfl
      simp at hw
    have hp_k : G.dist v (p w) = k := by
      have := hp_dist w hne
      omega
    obtain ⟨q, hq⟩ := ih (p w) hp_k
    have hadj : (parentTree v p (fun x hne ↦ (hp_adj x hne).ne.symm)).Adj (p w) w :=
      Or.inr ⟨hne, rfl⟩
    exact ⟨q.concat hadj, by rw [Walk.length_concat, hq]⟩

private lemma parentTree_isShortestPathTree {G : SimpleGraph V} (hconn : G.Connected) {v : V}
    {p : V → V} (hp_adj : ∀ w, w ≠ v → G.Adj w (p w))
    (hp_dist : ∀ w, w ≠ v → G.dist v (p w) + 1 = G.dist v w) :
    IsShortestPathTree G v (parentTree v p (fun w hne ↦ (hp_adj w hne).ne.symm)) := by
  let T := parentTree v p (fun w hne ↦ (hp_adj w hne).ne.symm)
  have hle : T ≤ G := parentTree_le hp_adj
  have hreach : ∀ w, T.Reachable v w := fun w ↦ by
    obtain ⟨q, -⟩ := parentTree_exists_walk_len hconn hp_adj hp_dist (G.dist v w) w rfl
    exact ⟨q⟩
  have : Nonempty V := hconn.nonempty
  have hTconn : T.Connected := Connected.mk fun x y ↦ (hreach x).symm.trans (hreach y)
  have hdist : ∀ w, T.dist v w = G.dist v w := fun w ↦ by
    apply le_antisymm
    · obtain ⟨q, hq⟩ := parentTree_exists_walk_len hconn hp_adj hp_dist (G.dist v w) w rfl
      exact hq ▸ dist_le q
    · exact (hreach w).dist_anti hle
  have hacyc : T.IsAcyclic := by
    intro x c hc
    set k := c.length
    have hk3 : 3 ≤ k := hc.three_le_length
    have hkne : (Finset.univ : Finset (Fin k)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin k ↦ G.dist v (c.getVert i.val)) hkne
    let z := c.getVert i₀.val
    let iPrev : Fin k := ⟨(i₀.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
    let iNext : Fin k := ⟨(i₀.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    have hadj_next : T.Adj z (c.getVert iNext.val) := by
      have hi1 : i₀.val + 1 ≤ k := i₀.isLt
      by_cases hlast : i₀.val + 1 = k
      · have hmod : iNext.val = 0 := by simp [iNext, hlast]
        rw [hmod, c.getVert_zero]
        have hstep := c.adj_getVert_succ i₀.isLt
        rw [hlast, c.getVert_length] at hstep
        exact hstep
      · have hlt : i₀.val + 1 < k := by omega
        have hmod : iNext.val = i₀.val + 1 := Nat.mod_eq_of_lt hlt
        rw [hmod]
        exact c.adj_getVert_succ i₀.isLt
    have hadj_prev : T.Adj z (c.getVert iPrev.val) := by
      by_cases h0 : i₀.val = 0
      · have hmod : iPrev.val = k - 1 := by
          simp only [iPrev, h0, Nat.zero_add]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have hstep := c.adj_getVert_succ (i := k - 1) (by omega)
        have hkm : k - 1 + 1 = k := by omega
        rw [hkm, c.getVert_length] at hstep
        simpa [z, h0, c.getVert_zero] using hstep.symm
      · have hmod : iPrev.val = i₀.val - 1 := by
          have heq : i₀.val + k - 1 = (i₀.val - 1) + k := by omega
          simp only [iPrev, heq, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have hstep := c.adj_getVert_succ (i := i₀.val - 1) (by omega)
        have hkm : i₀.val - 1 + 1 = i₀.val := by omega
        rw [hkm] at hstep
        exact hstep.symm
    have hprev_eq_p : ∀ y, T.Adj z y → G.dist v y ≤ G.dist v z → y = p z := by
      intro y hadj hyle
      rcases hadj with ⟨_, rfl⟩ | ⟨hyne, hpy⟩
      · rfl
      · exfalso
        have := hp_dist y hyne
        rw [hpy] at this
        omega
    have heq_vert : c.getVert iPrev.val = c.getVert iNext.val := by
      have hp1 := hprev_eq_p _ hadj_prev (hi₀_max iPrev (Finset.mem_univ _))
      have hp2 := hprev_eq_p _ hadj_next (hi₀_max iNext (Finset.mem_univ _))
      exact hp1.trans hp2.symm
    have hne_idx : iPrev.val ≠ iNext.val := by
      intro hmod
      have h1 : iPrev.val < k := iPrev.isLt
      have h2 : iNext.val < k := iNext.isLt
      have hsub : (i₀.val + k - 1) % k = (i₀.val + 1) % k := hmod
      by_cases h0 : i₀.val = 0
      · have hpv : (0 + k - 1) % k = k - 1 := by
          rw [Nat.zero_add]
          exact Nat.mod_eq_of_lt (by omega)
        have hnv : (0 + 1) % k = 1 := Nat.mod_eq_of_lt (by omega)
        rw [h0, hpv, hnv] at hsub
        omega
      · by_cases hlast : i₀.val + 1 = k
        · have hpv : (i₀.val + k - 1) % k = i₀.val - 1 := by
            have : i₀.val + k - 1 = (i₀.val - 1) + k := by omega
            rw [this, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          have hnv : (i₀.val + 1) % k = 0 := by simp [hlast]
          rw [hpv, hnv] at hsub
          omega
        · have hpv : (i₀.val + k - 1) % k = i₀.val - 1 := by
            have : i₀.val + k - 1 = (i₀.val - 1) + k := by omega
            rw [this, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          have hnv : (i₀.val + 1) % k = i₀.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hpv, hnv] at hsub
          omega
    -- Use `hc.support_nodup : c.support.tail.Nodup` to get injectivity of `getVert` on `Fin k`.
    have hnodup : c.support.dropLast.Nodup := by
      have hlen_supp : c.support.length = k + 1 := c.length_support
      have hhead : c.support.head (c.support_ne_nil) = x := c.head_support
      have hlast : c.support.getLast (c.support_ne_nil) = x := c.getLast_support
      have htail_nodup : c.support.tail.Nodup := hc.support_nodup
      have hperm : c.support.dropLast.Perm c.support.tail := by
        cases hs : c.support with
        | nil => exact absurd hs c.support_ne_nil
        | cons a l =>
          cases l with
          | nil =>
            simp only [hs, List.length_singleton] at hlen_supp
            omega
          | cons b l' =>
            have ha : a = x := by simpa [hs] using hhead
            have hl_ne : (b :: l') ≠ [] := List.cons_ne_nil _ _
            have hgl : (b :: l').getLast hl_ne = x := by simpa [hs] using hlast
            have hdl : (a :: b :: l').dropLast = a :: (b :: l').dropLast := rfl
            rw [hdl, List.tail_cons, ha]
            have hrec : (b :: l') = (b :: l').dropLast ++ [x] := by
              rw [← hgl]
              exact (List.dropLast_append_getLast hl_ne).symm
            conv_rhs => rw [hrec]
            exact (List.perm_append_singleton x (b :: l').dropLast).symm
      exact hperm.nodup_iff.mpr htail_nodup
    have hlen_dl : c.support.dropLast.length = k := by
      rw [List.length_dropLast, c.length_support]; omega
    have hget : ∀ j : Fin k, c.support.dropLast[j.val]'(by omega) = c.getVert j.val := fun j ↦ by
      rw [List.getElem_dropLast, c.getVert_eq_support_getElem (Nat.le_of_lt j.isLt)]
    have hidx_eq : iPrev.val = iNext.val := by
      apply (List.Nodup.getElem_inj_iff hnodup (hi := by omega) (hj := by omega)).mp
      rw [hget iPrev, hget iNext]
      exact heq_vert
    exact hne_idx hidx_eq
  exact isShortestPathTree_iff.mpr ⟨⟨hTconn, hacyc⟩, hle, hdist⟩

/-- Every connected graph admits a shortest-path tree rooted at any vertex `v`. -/
theorem exists_isShortestPathTree {G : SimpleGraph V} (hconn : G.Connected) (v : V) :
    ∃ T : SimpleGraph V, IsShortestPathTree G v T := by
  classical
  let p : V → V := fun w ↦
    if h : w ≠ v then Classical.choose (exists_dist_pred_adj hconn h) else v
  refine ⟨parentTree v p ?_, parentTree_isShortestPathTree hconn ?_ ?_⟩
  · intro w hne
    have hspec := Classical.choose_spec (exists_dist_pred_adj hconn hne)
    simpa [p, hne] using hspec.1.ne.symm
  · intro w hne
    have hspec := Classical.choose_spec (exists_dist_pred_adj hconn hne)
    simpa [p, hne] using hspec.1
  · intro w hne
    have hspec := Classical.choose_spec (exists_dist_pred_adj hconn hne)
    simpa [p, hne] using hspec.2

/-- Given any edge `G.Adj u w` with `G.dist v u + 1 = G.dist v w`, there exists a shortest-path
tree rooted at `v` in which `u` is adjacent to `w` (so `w` is a child of `u`). -/
theorem exists_isShortestPathTree_with_edge {G : SimpleGraph V} (hconn : G.Connected) {v u w : V}
    (hadj : G.Adj u w) (hdist : G.dist v u + 1 = G.dist v w) :
    ∃ T : SimpleGraph V, IsShortestPathTree G v T ∧ T.Adj u w := by
  classical
  have hwne : w ≠ v := by
    rintro rfl
    simp at hdist
  let p : V → V := fun z ↦
    if z = w then u
    else if h : z ≠ v then Classical.choose (exists_dist_pred_adj hconn h) else v
  have hp_adj : ∀ z, z ≠ v → G.Adj z (p z) := fun z hz ↦ by
    dsimp only [p]
    split_ifs with hzw
    · exact hzw ▸ hadj.symm
    · exact (Classical.choose_spec (exists_dist_pred_adj hconn hz)).1
  have hp_dist : ∀ z, z ≠ v → G.dist v (p z) + 1 = G.dist v z := fun z hz ↦ by
    dsimp only [p]
    split_ifs with hzw
    · exact hzw ▸ hdist
    · exact (Classical.choose_spec (exists_dist_pred_adj hconn hz)).2
  refine ⟨parentTree v p (fun z hz ↦ (hp_adj z hz).ne.symm),
    parentTree_isShortestPathTree hconn hp_adj hp_dist, ?_⟩
  exact Or.inr ⟨hwne, by simp [p]⟩

/-- **Lemma 1** (`lem:far`, `main.tex:198-203`): in a connected graph `G`, vertex `u` is $v$-far
if and only if `u` is a rooted leaf of every shortest-path tree rooted at `v`. -/
theorem isFar_iff_forall_isShortestPathTree_isLeaf {G : SimpleGraph V} (hconn : G.Connected)
    {v u : V} :
    IsFar G v u ↔ ∀ T : SimpleGraph V, (hT : IsShortestPathTree G v T) → hT.isTree.IsLeaf v u := by
  constructor
  · intro hfar T hT
    rw [hT.isTree.isLeaf_iff]
    intro w hchild
    rw [hT.isTree.isChild_iff_adj_and_dist_eq] at hchild
    have hGadj : G.Adj u w := hT.le hchild.1
    have hle : G.dist v w ≤ G.dist v u := hfar.dist_le_of_adj hGadj
    have hdw := hchild.2
    rw [hT.dist_eq w, hT.dist_eq u] at hdw
    omega
  · intro hall
    rw [isFar_iff]
    intro w hadj
    by_contra hlt
    push Not at hlt
    have hstep : G.dist v w ≤ G.dist v u + 1 := by
      have := hconn.dist_triangle (u := v) (v := u) (w := w)
      rwa [dist_eq_one_iff_adj.mpr hadj] at this
    have hdist : G.dist v u + 1 = G.dist v w := by omega
    obtain ⟨T, hT, hTadj⟩ := exists_isShortestPathTree_with_edge hconn hadj hdist
    have hleaf := hall T hT
    rw [hT.isTree.isLeaf_iff] at hleaf
    apply hleaf w
    rw [hT.isTree.isChild_iff_adj_and_dist_eq, hT.dist_eq w, hT.dist_eq u]
    exact ⟨hTadj, hdist.symm⟩

end ShortestPathTrees

/-! ### Corollaries 1, 2, and 5 (`cor:ecc`, `cor:diameterisfarapart`, `cor:meanleaf`) -/

section Corollaries

variable {V : Type*}

/-- **Corollary 1** (`cor:ecc`, `main.tex:208-210`): for every `u : V`, any vertex `v` attaining
`G.dist u v = ecc G u` is $u$-far. -/
theorem isFar_of_dist_eq_ecc [Finite V] {G : SimpleGraph V} (hconn : G.Connected) {u v : V}
    (h : G.dist u v = ecc G u) : IsFar G u v := by
  rw [isFar_iff]
  intro w _
  exact h ▸ dist_le_ecc hconn u w

/-- Non-emptiness of the set of $u$-far vertices (`main.tex:216`, consequence of Corollary 1). -/
theorem farVertices_nonempty [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) (u : V) :
    (farVertices G u).Nonempty := by
  obtain ⟨v, hv⟩ := exists_dist_eq_ecc hconn u
  exact ⟨v, mem_farVertices.mpr (isFar_of_dist_eq_ecc hconn hv)⟩

/-- For every `u`, the set of $u$-far vertices at distance `ecc G u` is nonempty. -/
theorem farVerticesAtDist_ecc_nonempty [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (u : V) : (farVerticesAtDist G u (ecc G u)).Nonempty := by
  obtain ⟨v, hv⟩ := exists_dist_eq_ecc hconn u
  exact ⟨v, mem_farVerticesAtDist.mpr ⟨isFar_of_dist_eq_ecc hconn hv, hv⟩⟩

/-- **Corollary 2** (`cor:diameterisfarapart`, `main.tex:212-214`): for any `u, v : V`, if
`G.dist u v = G.diam`, then `(u, v)` is far-apart. -/
theorem isFarApart_of_dist_eq_diam [Finite V] {G : SimpleGraph V} (hconn : G.Connected) {u v : V}
    (h : G.dist u v = G.diam) : IsFarApart G u v := by
  rw [isFarApart_iff]
  refine ⟨?_, ?_⟩
  · apply isFar_of_dist_eq_ecc hconn
    rw [SimpleGraph.dist_comm]
    exact h.trans (ecc_eq_diam_of_dist_eq_diam hconn (SimpleGraph.dist_comm ▸ h)).symm
  · apply isFar_of_dist_eq_ecc hconn
    exact h.trans (ecc_eq_diam_of_dist_eq_diam hconn h).symm

/-- **Corollary 5** (`cor:meanleaf`, `main.tex:919-921`): for any `v : V`, the number of rooted
leaves of any shortest-path tree rooted at `v` is at least `|F_v|`. -/
theorem card_farVertices_le_card_rootedLeaves [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {v : V} {T : SimpleGraph V} (hT : IsShortestPathTree G v T) :
    (farVertices G v).card ≤ (rootedLeaves T hT.isTree v).card := by
  refine Finset.card_le_card fun u hu ↦ ?_
  rw [mem_rootedLeaves]
  exact (isFar_iff_forall_isShortestPathTree_isLeaf hconn).mp (mem_farVertices.mp hu) T hT

end Corollaries

/-! ### Complete Graphs, Grids (`main.tex:193`), and 4-Cycle Sharpness (`main.tex:923`) -/

section ConcreteExamples

/-- In a complete graph `⊤` on at least two vertices, every pair of distinct vertices is far-apart
(`main.tex:193`). -/
theorem isFarApart_top_iff {V : Type*} [Nontrivial V] {u v : V} :
    IsFarApart (⊤ : SimpleGraph V) u v ↔ u ≠ v := by
  classical
  constructor
  · exact IsFarApart.ne_of_nontrivial SimpleGraph.connected_top
  · intro hne
    rw [isFarApart_iff, isFar_iff, isFar_iff]
    refine ⟨fun w _ ↦ ?_, fun w _ ↦ ?_⟩
    · rw [dist_top, dist_top]
      split_ifs <;> simp_all
    · rw [dist_top, dist_top]
      split_ifs <;> simp_all

/-- Distance in a box product of connected simple graphs is additive. -/
theorem dist_boxProd {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (hG : G.Connected) (hH : H.Connected) (x y : α × β) :
    (G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2 := by
  apply Nat.cast_injective (R := ℕ∞)
  rw [Nat.cast_add, ((hG.boxProd hH) x y).coe_dist_eq_edist, (hG x.1 y.1).coe_dist_eq_edist,
    (hH x.2 y.2).coe_dist_eq_edist, edist_boxProd]

/-- Product characterization of `IsFar`: in `G □ H`, `(a₂, b₂)` is `(a₁, b₁)`-far iff `a₂` is
`a₁`-far in `G` and `b₂` is `b₁`-far in `H`. -/
theorem isFar_boxProd_iff {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (hG : G.Connected) (hH : H.Connected) {x y : α × β} :
    IsFar (G □ H) x y ↔ IsFar G x.1 y.1 ∧ IsFar H x.2 y.2 := by
  rw [isFar_iff, isFar_iff, isFar_iff]
  constructor
  · intro hfar
    refine ⟨fun a hadj ↦ ?_, fun b hadj ↦ ?_⟩
    · have hle := hfar (a, y.2) (Or.inl ⟨hadj, rfl⟩)
      rw [dist_boxProd hG hH, dist_boxProd hG hH] at hle
      dsimp only at hle
      omega
    · have hle := hfar (y.1, b) (Or.inr ⟨hadj, rfl⟩)
      rw [dist_boxProd hG hH, dist_boxProd hG hH] at hle
      dsimp only at hle
      omega
  · rintro ⟨hfG, hfH⟩ ⟨a, b⟩ hadj
    rw [dist_boxProd hG hH, dist_boxProd hG hH]
    rcases hadj with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
    · exact Nat.add_le_add_right (hfG a ha) _
    · exact Nat.add_le_add_left (hfH b hb) _

/-- Product characterization of `IsFarApart` in `G □ H`. -/
theorem isFarApart_boxProd_iff {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (hG : G.Connected) (hH : H.Connected) {x y : α × β} :
    IsFarApart (G □ H) x y ↔ IsFarApart G x.1 y.1 ∧ IsFarApart H x.2 y.2 := by
  simp only [isFarApart_iff, isFar_boxProd_iff hG hH]
  tauto

/-- Distance in `pathGraph n` equals `Int.natAbs ((i : ℤ) - (j : ℤ))`. -/
theorem dist_pathGraph {n : ℕ} (i j : Fin n) :
    (pathGraph n).dist i j = Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) := by
  have hwalk : ∀ (a b : Fin n), a.val ≤ b.val →
      ∃ p : (pathGraph n).Walk a b, p.length = b.val - a.val := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    induction d generalizing a b with
    | zero =>
      have heq : a = b := Fin.ext (by omega)
      subst heq
      exact ⟨.nil, by simp⟩
    | succ d ih =>
      let a' : Fin n := ⟨a.val + 1, by omega⟩
      have hadj : (pathGraph n).Adj a a' := pathGraph_adj.mpr (Or.inl rfl)
      obtain ⟨p, hp⟩ := ih a' b (by dsimp [a']; omega) (by dsimp [a']; omega)
      exact ⟨.cons hadj p, by simp [hp, a']; omega⟩
  have hlower : ∀ {a b : Fin n} (p : (pathGraph n).Walk a b),
      Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) ≤ p.length := by
    intro a b p
    induction p with
    | nil => simp
    | @cons x y z hxy q ih =>
      rw [pathGraph_adj] at hxy
      simp only [Walk.length_cons]
      omega
  apply le_antisymm
  · rcases le_total i.val j.val with hij | hji
    · obtain ⟨p, hp⟩ := hwalk i j hij
      have hle := dist_le p
      omega
    · obtain ⟨p, hp⟩ := hwalk j i hji
      have hle := dist_le p.reverse
      rw [Walk.length_reverse] at hle
      omega
  · have hreach : (pathGraph n).Reachable i j := by
      rcases le_total i.val j.val with hij | hji
      · obtain ⟨p, -⟩ := hwalk i j hij; exact ⟨p⟩
      · obtain ⟨p, -⟩ := hwalk j i hji; exact ⟨p.reverse⟩
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    exact hp ▸ hlower p

/-- `pathGraph n` is connected whenever `1 ≤ n`. -/
theorem connected_pathGraph {n : ℕ} (hn : 1 ≤ n) : (pathGraph n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine Connected.mk fun i j ↦ ?_
  have hwalk : ∀ (a b : Fin n), a.val ≤ b.val → (pathGraph n).Reachable a b := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    induction d generalizing a b with
    | zero =>
      have : a = b := Fin.ext (by omega)
      subst this
      exact Reachable.refl _
    | succ d ih =>
      let a' : Fin n := ⟨a.val + 1, by omega⟩
      have hadj : (pathGraph n).Adj a a' := pathGraph_adj.mpr (Or.inl rfl)
      exact hadj.reachable.trans (ih a' b (by dsimp [a']; omega) (by dsimp [a']; omega))
  rcases le_total i.val j.val with hij | hji
  · exact hwalk i j hij
  · exact (hwalk j i hji).symm

/-- In `pathGraph n` (`2 ≤ n`), the far-apart pairs are precisely the two endpoints `(0, n - 1)`
and `(n - 1, 0)`. -/
theorem isFarApart_pathGraph_iff {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} :
    IsFarApart (pathGraph n) i j ↔
      (i.val = 0 ∧ j.val = n - 1) ∨ (i.val = n - 1 ∧ j.val = 0) := by
  constructor
  · intro hfa
    obtain ⟨hi, hj⟩ := isFarApart_iff.mp hfa
    have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩,
      Fin.ext_iff.ne.mpr (by dsimp; omega)⟩⟩
    have hne : i ≠ j := hi.ne_of_nontrivial (connected_pathGraph (by omega))
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with hlt | hgt
    · left
      constructor
      · by_contra hi0
        let i' : Fin n := ⟨i.val - 1, by omega⟩
        have hadj : (pathGraph n).Adj i i' := pathGraph_adj.mpr (Or.inr (by dsimp [i']; omega))
        have hle := hi.dist_le_of_adj hadj
        rw [dist_pathGraph, dist_pathGraph] at hle
        dsimp [i'] at hle
        omega
      · by_contra hjn
        let j' : Fin n := ⟨j.val + 1, by omega⟩
        have hadj : (pathGraph n).Adj j j' := pathGraph_adj.mpr (Or.inl rfl)
        have hle := hj.dist_le_of_adj hadj
        rw [dist_pathGraph, dist_pathGraph] at hle
        dsimp [j'] at hle
        omega
    · right
      constructor
      · by_contra hin
        let i' : Fin n := ⟨i.val + 1, by omega⟩
        have hadj : (pathGraph n).Adj i i' := pathGraph_adj.mpr (Or.inl rfl)
        have hle := hi.dist_le_of_adj hadj
        rw [dist_pathGraph, dist_pathGraph] at hle
        dsimp [i'] at hle
        omega
      · by_contra hj0
        let j' : Fin n := ⟨j.val - 1, by omega⟩
        have hadj : (pathGraph n).Adj j j' := pathGraph_adj.mpr (Or.inr (by dsimp [j']; omega))
        have hle := hj.dist_le_of_adj hadj
        rw [dist_pathGraph, dist_pathGraph] at hle
        dsimp [j'] at hle
        omega
  · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
    · rw [isFarApart_iff, isFar_iff, isFar_iff]
      refine ⟨fun w _ ↦ ?_, fun w _ ↦ ?_⟩ <;>
      · rw [dist_pathGraph, dist_pathGraph]; omega
    · rw [isFarApart_iff, isFar_iff, isFar_iff]
      refine ⟨fun w _ ↦ ?_, fun w _ ↦ ?_⟩ <;>
      · rw [dist_pathGraph, dist_pathGraph]; omega

/-- The finite set of unordered far-apart pairs `{u, v}` of a finite simple graph `G`. -/
noncomputable def unorderedFarApartPairs {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset (Sym2 V) := by
  classical
  exact Finset.univ.filter fun e : Sym2 V ↦
    Sym2.lift ⟨fun x y ↦ IsFarApart G x y, fun _ _ ↦ propext isFarApart_comm⟩ e

/-- Membership characterization of `unorderedFarApartPairs`. -/
@[simp]
theorem mem_unorderedFarApartPairs {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V} :
    s(x, y) ∈ unorderedFarApartPairs G ↔ IsFarApart G x y := by
  classical
  simp [unorderedFarApartPairs]

/-- Grid graph example (`main.tex:193`): in a $p \times q$ grid `pathGraph p □ pathGraph q` with
$p, q \ge 2$, the unordered far-apart pairs are precisely the two pairs of opposite corners. -/
theorem card_unordered_farApart_grid {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (unorderedFarApartPairs (pathGraph p □ pathGraph q)).card = 2 := by
  let c00 : Fin p × Fin q := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let c11 : Fin p × Fin q := (⟨p - 1, by omega⟩, ⟨q - 1, by omega⟩)
  let c01 : Fin p × Fin q := (⟨0, by omega⟩, ⟨q - 1, by omega⟩)
  let c10 : Fin p × Fin q := (⟨p - 1, by omega⟩, ⟨0, by omega⟩)
  have hset : unorderedFarApartPairs (pathGraph p □ pathGraph q) =
      {s(c00, c11), s(c01, c10)} := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_unorderedFarApartPairs, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff,
        Sym2.eq_iff, isFarApart_boxProd_iff (connected_pathGraph (by omega))
          (connected_pathGraph (by omega)),
        isFarApart_pathGraph_iff hp, isFarApart_pathGraph_iff hq]
      constructor
      · rintro ⟨(⟨hx1, hy1⟩ | ⟨hx1, hy1⟩), (⟨hx2, hy2⟩ | ⟨hx2, hy2⟩)⟩
        · left; left
          exact ⟨Prod.ext (Fin.ext hx1) (Fin.ext hx2), Prod.ext (Fin.ext hy1) (Fin.ext hy2)⟩
        · right; left
          exact ⟨Prod.ext (Fin.ext hx1) (Fin.ext hx2), Prod.ext (Fin.ext hy1) (Fin.ext hy2)⟩
        · right; right
          exact ⟨Prod.ext (Fin.ext hx1) (Fin.ext hx2), Prod.ext (Fin.ext hy1) (Fin.ext hy2)⟩
        · left; right
          exact ⟨Prod.ext (Fin.ext hx1) (Fin.ext hx2), Prod.ext (Fin.ext hy1) (Fin.ext hy2)⟩
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;> simp [c00, c11, c01, c10]
  rw [hset, Finset.card_pair]
  intro heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
  · have hq0 := congrArg (fun x : Fin p × Fin q ↦ x.2.val) h1
    dsimp [c00, c01] at hq0
    omega
  · have hp0 := congrArg (fun x : Fin p × Fin q ↦ x.1.val) h1
    dsimp [c00, c10] at hp0
    omega

/-- Distances from vertex `0` in `cycleGraph 4`. -/
private lemma dist_cycleGraph4_zero :
    (cycleGraph 4).dist 0 0 = 0 ∧
    (cycleGraph 4).dist 0 1 = 1 ∧
    (cycleGraph 4).dist 0 2 = 2 ∧
    (cycleGraph 4).dist 0 3 = 1 := by
  have h01 : (cycleGraph 4).Adj 0 1 := by decide
  have h12 : (cycleGraph 4).Adj 1 2 := by decide
  have h03 : (cycleGraph 4).Adj 0 3 := by decide
  have h02_nadj : ¬(cycleGraph 4).Adj 0 2 := by decide
  have h02_reach : (cycleGraph 4).Reachable 0 2 := h01.reachable.trans h12.reachable
  have h02_le : (cycleGraph 4).dist 0 2 ≤ 2 :=
    dist_le (Walk.cons h01 (Walk.cons h12 Walk.nil))
  have h02_gt : 1 < (cycleGraph 4).dist 0 2 :=
    h02_reach.one_lt_dist_of_ne_of_not_adj (by decide) h02_nadj
  exact ⟨dist_self, dist_eq_one_iff_adj.mpr h01, by omega, dist_eq_one_iff_adj.mpr h03⟩

/-- `cycleGraph 4` is connected. -/
theorem connected_cycleGraph4 : (cycleGraph 4).Connected := by
  have h01 : (cycleGraph 4).Adj 0 1 := by decide
  have h12 : (cycleGraph 4).Adj 1 2 := by decide
  have h03 : (cycleGraph 4).Adj 0 3 := by decide
  have hreach : ∀ v : Fin 4, (cycleGraph 4).Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h03.reachable
  exact Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v)

/-- **Sharpness remark for Corollary 5** (`main.tex:923`): on `cycleGraph 4` rooted at `0`,
`|F_0| = 1` (specifically `F_0 = {2}`), yet every shortest-path tree rooted at `0` has
exactly `2` rooted leaves. -/
theorem cycleGraph4_farVertices_and_spt_leaves :
    (farVertices (cycleGraph 4) 0 = {2} ∧ (farVertices (cycleGraph 4) 0).card = 1) ∧
    ∀ T : SimpleGraph (Fin 4), (hT : IsShortestPathTree (cycleGraph 4) 0 T) →
      (rootedLeaves T hT.isTree 0).card = 2 := by
  obtain ⟨hd0, hd1, hd2, hd3⟩ := dist_cycleGraph4_zero
  have hF0 : farVertices (cycleGraph 4) 0 = {2} := by
    ext u
    rw [mem_farVertices, Finset.mem_singleton]
    fin_cases u
    · change IsFar (cycleGraph 4) 0 0 ↔ (0 : Fin 4) = 2
      constructor
      · intro h; exfalso; have := h.dist_le_of_adj (by decide : (cycleGraph 4).Adj 0 1); omega
      · intro h; exact absurd h (by decide)
    · change IsFar (cycleGraph 4) 0 1 ↔ (1 : Fin 4) = 2
      constructor
      · intro h; exfalso; have := h.dist_le_of_adj (by decide : (cycleGraph 4).Adj 1 2); omega
      · intro h; exact absurd h (by decide)
    · change IsFar (cycleGraph 4) 0 2 ↔ (2 : Fin 4) = 2
      constructor
      · intro _; rfl
      · intro _
        rw [isFar_iff]
        intro w hadj
        fin_cases w
        · exact absurd hadj (by decide)
        · change (cycleGraph 4).dist 0 1 ≤ (cycleGraph 4).dist 0 2; omega
        · exact absurd hadj (by decide)
        · change (cycleGraph 4).dist 0 3 ≤ (cycleGraph 4).dist 0 2; omega
    · change IsFar (cycleGraph 4) 0 3 ↔ (3 : Fin 4) = 2
      constructor
      · intro h; exfalso; have := h.dist_le_of_adj (by decide : (cycleGraph 4).Adj 3 2); omega
      · intro h; exact absurd h (by decide)
  refine ⟨⟨hF0, by rw [hF0]; rfl⟩, fun T hT ↦ ?_⟩
  have hleaf2 : hT.isTree.IsLeaf 0 2 := by
    have h2 : (2 : Fin 4) ∈ farVertices (cycleGraph 4) 0 := by rw [hF0]; simp
    exact (isFar_iff_forall_isShortestPathTree_isLeaf connected_cycleGraph4).mp
      (mem_farVertices.mp h2) T hT
  have hnotleaf0 : ¬ hT.isTree.IsLeaf 0 0 := by
    intro h0
    obtain ⟨p, hp⟩ := hT.isTree.connected.exists_walk_length_eq_dist 0 1
    rw [hT.dist_eq 1, hd1] at hp
    cases p with
    | @cons _ w _ hadj q =>
      simp only [Walk.length_cons] at hp
      have hlen0 : q.length = 0 := by omega
      have hw1 : w = 1 := Walk.eq_of_length_eq_zero hlen0
      subst hw1
      rw [hT.isTree.isLeaf_iff] at h0
      apply h0 1
      rw [hT.isTree.isChild_iff_adj_and_dist_eq, hT.dist_eq 1, hT.dist_eq 0]
      exact ⟨hadj, by omega⟩
  -- Vertex `2` has a unique parent in `T`, which must be `1` or `3`.
  obtain ⟨par, hpar, hpar_uniq⟩ := hT.isTree.existsUnique_parent (o := (0 : Fin 4)) (v := 2)
    (by decide)
  rw [hT.isTree.isChild_iff_adj_and_dist_eq, hT.dist_eq 2, hT.dist_eq par] at hpar
  have hpar_adj : (cycleGraph 4).Adj par 2 := hT.le hpar.1
  have h1_or_3 : par = 1 ∨ par = 3 := by
    fin_cases par
    · exact absurd hpar_adj (by decide)
    · exact Or.inl rfl
    · exact absurd hpar_adj (by decide)
    · exact Or.inr rfl
  have hnot_child_of_dist : ∀ x y : Fin 4, hT.isTree.IsChild 0 x y →
      (cycleGraph 4).dist 0 y = (cycleGraph 4).dist 0 x + 1 := fun x y hc ↦ by
    have h := (hT.isTree.isChild_iff_adj_and_dist_eq.mp hc).2
    rwa [hT.dist_eq y, hT.dist_eq x] at h
  rcases h1_or_3 with rfl | rfl
  · have hleaves : rootedLeaves T hT.isTree 0 = {2, 3} := by
      ext u
      rw [mem_rootedLeaves, Finset.mem_insert, Finset.mem_singleton]
      fin_cases u
      · change hT.isTree.IsLeaf 0 0 ↔ (0 : Fin 4) = 2 ∨ (0 : Fin 4) = 3
        simpa using hnotleaf0
      · change hT.isTree.IsLeaf 0 1 ↔ (1 : Fin 4) = 2 ∨ (1 : Fin 4) = 3
        constructor
        · intro h1
          rw [hT.isTree.isLeaf_iff] at h1
          exfalso
          apply h1 2
          rw [hT.isTree.isChild_iff_adj_and_dist_eq, hT.dist_eq 2, hT.dist_eq 1]
          exact hpar
        · intro h; exact absurd h (by decide)
      · change hT.isTree.IsLeaf 0 2 ↔ (2 : Fin 4) = 2 ∨ (2 : Fin 4) = 3
        simpa using hleaf2
      · change hT.isTree.IsLeaf 0 3 ↔ (3 : Fin 4) = 2 ∨ (3 : Fin 4) = 3
        refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ?_⟩
        rw [hT.isTree.isLeaf_iff]
        intro w hc
        have hdw := hnot_child_of_dist 3 w hc
        fin_cases w
        · change (cycleGraph 4).dist 0 0 = (cycleGraph 4).dist 0 3 + 1 at hdw; omega
        · change (cycleGraph 4).dist 0 1 = (cycleGraph 4).dist 0 3 + 1 at hdw; omega
        · have heq := hpar_uniq 3 hc
          exact absurd heq (by decide)
        · change (cycleGraph 4).dist 0 3 = (cycleGraph 4).dist 0 3 + 1 at hdw; omega
    rw [hleaves]
    decide
  · have hleaves : rootedLeaves T hT.isTree 0 = {1, 2} := by
      ext u
      rw [mem_rootedLeaves, Finset.mem_insert, Finset.mem_singleton]
      fin_cases u
      · change hT.isTree.IsLeaf 0 0 ↔ (0 : Fin 4) = 1 ∨ (0 : Fin 4) = 2
        simpa using hnotleaf0
      · change hT.isTree.IsLeaf 0 1 ↔ (1 : Fin 4) = 1 ∨ (1 : Fin 4) = 2
        refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ?_⟩
        rw [hT.isTree.isLeaf_iff]
        intro w hc
        have hdw := hnot_child_of_dist 1 w hc
        fin_cases w
        · change (cycleGraph 4).dist 0 0 = (cycleGraph 4).dist 0 1 + 1 at hdw; omega
        · change (cycleGraph 4).dist 0 1 = (cycleGraph 4).dist 0 1 + 1 at hdw; omega
        · have heq := hpar_uniq 1 hc
          exact absurd heq (by decide)
        · change (cycleGraph 4).dist 0 3 = (cycleGraph 4).dist 0 1 + 1 at hdw; omega
      · change hT.isTree.IsLeaf 0 2 ↔ (2 : Fin 4) = 1 ∨ (2 : Fin 4) = 2
        simpa using hleaf2
      · change hT.isTree.IsLeaf 0 3 ↔ (3 : Fin 4) = 1 ∨ (3 : Fin 4) = 2
        constructor
        · intro h3
          rw [hT.isTree.isLeaf_iff] at h3
          exfalso
          apply h3 2
          rw [hT.isTree.isChild_iff_adj_and_dist_eq, hT.dist_eq 2, hT.dist_eq 3]
          exact hpar
        · intro h; exact absurd h (by decide)
    rw [hleaves]
    decide

end ConcreteExamples

/-! ### Appendix B: Retrieving Distances from Far Vertices (`sec:distfromfarvertices`) -/

section ReverseBFS

variable {V : Type*}

/-- First neighbor property (`main.tex:933-936`): if `u` is $v$-far and `w` is a neighbor of `u`,
then `G.dist v u ≤ G.dist v w + 1` and `G.dist v w ≤ G.dist v u`. -/
theorem dist_neighbor_bounds_of_isFar {G : SimpleGraph V} (hconn : G.Connected) {v u w : V}
    (hfar : IsFar G v u) (hadj : G.Adj u w) :
    G.dist v u ≤ G.dist v w + 1 ∧ G.dist v w ≤ G.dist v u := by
  refine ⟨?_, hfar.dist_le_of_adj hadj⟩
  have := hconn.dist_triangle (u := v) (v := w) (w := u)
  rwa [dist_eq_one_iff_adj.mpr hadj.symm] at this

/-- Second neighbor property (`main.tex:937`): a neighbor `w` of `u` with
`G.dist v w + 1 = G.dist v u` is not $v$-far. -/
theorem not_isFar_of_adj_of_dist_succ {G : SimpleGraph V} {v u w : V}
    (hadj : G.Adj u w) (hdist : G.dist v w + 1 = G.dist v u) : ¬ IsFar G v w := by
  intro hw
  have hle := hw.dist_le_of_adj hadj.symm
  omega

/-- Third neighbor property (`main.tex:937`): two adjacent $v$-far vertices have the same
distance from `v`. -/
theorem dist_eq_of_isFar_of_isFar_of_adj {G : SimpleGraph V} {v u w : V}
    (hu : IsFar G v u) (hw : IsFar G v w) (hadj : G.Adj u w) :
    G.dist v u = G.dist v w :=
  le_antisymm (hw.dist_le_of_adj hadj.symm) (hu.dist_le_of_adj hadj)

/-- Auxiliary downward recursion for reverse BFS starting at layer `E + 1` (`main.tex:940-942`):
step `k` computes layer `L_{E + 1 - k}` from `F_v` and adjacency alone. -/
noncomputable def reverseBfsAux (G : SimpleGraph V) [Fintype V] (v : V) (E : ℕ) :
    ℕ → Finset V
  | 0 => ∅
  | 1 => farVerticesAtDist G v E
  | k + 2 =>
    let _ : DecidableEq V := Classical.decEq V
    let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    let prev := reverseBfsAux G v E (k + 1)
    let prev2 := reverseBfsAux G v E k
    farVerticesAtDist G v (E - (k + 1)) ∪
      prev.biUnion (fun u ↦ (G.neighborFinset u).filter (fun w ↦ w ∉ prev ∧ w ∉ prev2))

/-- Reverse BFS layer `L_d` constructed downward from `ecc G v + 1` using only `farVerticesAtDist`
and graph neighborhoods (`main.tex:940-942`). -/
noncomputable def reverseBfsLayer (G : SimpleGraph V) [Fintype V] (v : V) (d : ℕ) : Finset V :=
  if d ≤ ecc G v + 1 then reverseBfsAux G v (ecc G v) (ecc G v + 1 - d) else ∅

/-- Set of vertices at distance at least `c` from `v`, computed by reverse BFS from `F_v`
(`main.tex:928-944`). -/
noncomputable def reverseBfsGe (G : SimpleGraph V) [Fintype V] (v : V) (c : ℕ) : Finset V := by
  classical
  exact (Finset.Icc c (ecc G v)).biUnion (reverseBfsLayer G v)

private lemma reverseBfsAux_eq_dist_filter [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (v : V) : ∀ k ≤ ecc G v + 1,
      reverseBfsAux G v (ecc G v) k =
        Finset.univ.filter (fun u ↦ G.dist v u = ecc G v + 1 - k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    match k with
    | 0 =>
      ext u
      simp only [reverseBfsAux, Finset.notMem_empty, Finset.mem_filter, Finset.mem_univ, true_and,
        Nat.sub_zero, false_iff]
      have hle := dist_le_ecc hconn v u
      omega
    | 1 =>
      ext u
      simp only [reverseBfsAux, mem_farVerticesAtDist, Finset.mem_filter, Finset.mem_univ, true_and,
        Nat.add_sub_cancel]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨isFar_of_dist_eq_ecc hconn h, h⟩⟩
    | m + 2 =>
      have hm1 : m + 1 ≤ ecc G v + 1 := by omega
      have hm0 : m ≤ ecc G v + 1 := by omega
      have ih1 := ih (m + 1) (by omega) hm1
      have ih0 := ih m (by omega) hm0
      have hd_eq : ecc G v - (m + 1) = ecc G v + 1 - (m + 2) := by omega
      have hd1_eq : ecc G v + 1 - (m + 1) = ecc G v + 1 - (m + 2) + 1 := by omega
      have hd2_eq : ecc G v + 1 - m = ecc G v + 1 - (m + 2) + 2 := by omega
      classical
      ext w
      simp only [reverseBfsAux, Finset.mem_union, mem_farVerticesAtDist, Finset.mem_biUnion,
        Finset.mem_filter, mem_neighborFinset, Finset.mem_univ, true_and]
      rw [ih1, ih0]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hd_eq, hd1_eq, hd2_eq]
      set d := ecc G v + 1 - (m + 2)
      constructor
      · rintro (⟨_, hdw⟩ | ⟨u, hdu, hadj, hne1, hne2⟩)
        · exact hdw
        · rcases hadj.diff_dist_adj (u := v) with hsame | hplus | hminus <;> omega
      · intro hdw
        by_cases hfar : IsFar G v w
        · exact Or.inl ⟨hfar, hdw⟩
        · right
          simp only [isFar_iff, not_forall, not_le] at hfar
          obtain ⟨u, hadj, hgt⟩ := hfar
          have hstep : G.dist v u ≤ G.dist v w + 1 := by
            have := hconn.dist_triangle (u := v) (v := w) (w := u)
            rwa [dist_eq_one_iff_adj.mpr hadj] at this
          refine ⟨u, by omega, hadj.symm, by omega, by omega⟩

/-- **Appendix B Reverse BFS Layer Correctness** (`main.tex:943`): for every `d`, the reverse-BFS
layer `L_d` equals the exact distance shell `{u | G.dist v u = d}`. -/
theorem reverseBfsLayer_eq_dist_eq [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (v : V) (d : ℕ) :
    reverseBfsLayer G v d = Finset.univ.filter (fun u ↦ G.dist v u = d) := by
  unfold reverseBfsLayer
  split_ifs with hd
  · rw [reverseBfsAux_eq_dist_filter hconn v (ecc G v + 1 - d) (by omega)]
    have heq : ecc G v + 1 - (ecc G v + 1 - d) = d := by omega
    rw [heq]
  · ext u
    simp only [Finset.notMem_empty, Finset.mem_filter, Finset.mem_univ, true_and, false_iff]
    have hle := dist_le_ecc hconn v u
    omega

/-- **Appendix B Disjointness** (`main.tex:943`): distinct reverse-BFS layers are pairwise
disjoint. -/
theorem disjoint_reverseBfsLayer [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (v : V) {d d' : ℕ} (hne : d ≠ d') :
    Disjoint (reverseBfsLayer G v d) (reverseBfsLayer G v d') := by
  rw [reverseBfsLayer_eq_dist_eq hconn v d, reverseBfsLayer_eq_dist_eq hconn v d',
    Finset.disjoint_left]
  intro u hu hu'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hu'
  exact hne (hu.symm.trans hu')

/-- **Appendix B Reverse BFS Lemma (correctness)** (`main.tex:928-944`): starting from `F_v` and
distances from `v`, reverse BFS computes the exact set `S = {u | c ≤ G.dist v u}`. -/
theorem reverseBfsGe_eq_dist_ge [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (v : V) (c : ℕ) :
    reverseBfsGe G v c = Finset.univ.filter (fun u ↦ c ≤ G.dist v u) := by
  classical
  ext u
  simp only [reverseBfsGe, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
    true_and, reverseBfsLayer_eq_dist_eq hconn v]
  constructor
  · rintro ⟨d, ⟨hcd, -⟩, rfl⟩
    exact hcd
  · intro hcu
    exact ⟨G.dist v u, ⟨hcu, dist_le_ecc hconn v u⟩, rfl⟩

/-- **Appendix B Reverse BFS Lemma (exact work bound)** (`main.tex:929-930`): initializing with
`F_v` and scanning the neighborhoods of each vertex in `L_d` for `c ≤ d ≤ ecc(v)` performs
exactly `|F_v| + ∑_{u ∈ S} |N(u)|` work (yielding time `O(|F_v| + ∑_{u ∈ S} |N(u)|)`). -/
theorem reverseBfs_work_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (v : V) (c : ℕ) :
    (farVertices G v).card +
      ∑ d ∈ Finset.Icc c (ecc G v), ∑ u ∈ reverseBfsLayer G v d, (G.neighborFinset u).card =
      (farVertices G v).card +
        ∑ u ∈ Finset.univ.filter (fun u ↦ c ≤ G.dist v u), (G.neighborFinset u).card := by
  congr 1
  rw [← reverseBfsGe_eq_dist_ge hconn v c]
  unfold reverseBfsGe
  classical
  rw [Finset.sum_biUnion]
  intro d _ d' _ hne
  exact disjoint_reverseBfsLayer hconn v hne

end ReverseBFS

end Papers.arxiv_2104_12523
