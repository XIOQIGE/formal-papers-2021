module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Darabi, Yaser Alizadeh, Sandi
   Klavžar, Kinkar Chandra Das, "On the Relation Between Wiener Index and Eccentricity of a
   Graph", arXiv:2103.02307, https://arxiv.org/abs/2103.02307. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.Forest
public import PaperLib.Combinatorics.SimpleGraph.TotalEccentricity

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import Mathlib.Order.Int.LeastGreatest

/-!
# Caterpillar Minimization of Wiener Index Minus Total Eccentricity

This module formalizes the caterpillar minimization theorem from `arXiv:2103.02307v1`, showing
that among all trees on $n \ge 1$ vertices, the difference $W(T) - \varepsilon(T)$ between the
Wiener index and the total eccentricity achieves its minimum on a caterpillar tree
(`SimpleGraph.IsCaterpillar`).

We first establish the equivalence `isCaterpillar_iff_exists_path_dist_le_one` between the
canonical caterpillar predicate `SimpleGraph.IsCaterpillar` and the spine-distance condition that
$T$ is a tree containing a path $P$ from which every vertex has distance at most $1$. Given a tree
$T$ on a finite vertex set that is not a caterpillar, let $P$ be the path between a diametrical
pair of vertices $x, y$. Every vertex $w$ satisfies
$\varepsilon_T(w) = \max(d_T(w, x), d_T(w, y))$. Selecting a vertex $u \notin V(P)$ of degree at
least $2$ maximizing its distance $\ell = d_T(u, P) \ge 1$ to $P$, let $z \in V(P)$ be the unique
closest vertex of $P$ to $u$, let $v$ be the neighbor of $u$ on the unique $u, z$-path, and let
$S = N_T(u) \setminus \{v\}$ ($s = |S| \ge 1$). Every vertex of $S$ is a leaf of $T$, and replacing
the edges $\{u, j\}$ ($j \in S$) by $\{v, j\}$ ($j \in S$) yields a tree $T'$ satisfying
$W(T) - W(T') = s(n - s - 2)$ and $\varepsilon(T) - \varepsilon(T') = s$ with $n \ge s + 6$, hence
both $W(T') < W(T)$ and $W(T') - \varepsilon(T') < W(T) - \varepsilon(T)$. All proofs rely only on
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_02307.IsCaterpillar.exists_diametrical_path_dist_le_one`: every finite
  caterpillar `T` contains a diametrical path `P` of length `T.diam` such that every vertex outside
  `P.support` lies at distance `1` from `P.support`.
* `Papers.arxiv_2103_02307.isCaterpillar_iff_exists_path_dist_le_one`: a finite simple graph `T`
  satisfies `SimpleGraph.IsCaterpillar` if and only if `T` is a tree containing a path `P` such
  that every vertex lies at distance at most `1` from `P.support`.
* `Papers.arxiv_2103_02307.exists_isCaterpillar_minimizing_wienerIndex_sub_totalEccentricity`:
  for every $n \ge 1$, the minimum of $(W(T) : \mathbb{Z}) - \varepsilon(T)$ over all trees `T` on
  `Fin n` is achieved on a caterpillar `T₀` (`T₀.IsCaterpillar`).
* Universal caterpillar minimization:
  `Papers.arxiv_2103_02307.exists_isCaterpillar_minimizing_wienerIndex_sub_totalEccentricity_univ`
  (universe-polymorphic version over any nonempty finite vertex type `V`).

## Source correspondence

`main.tex` (`arXiv:2103.02307v1`, ``, lines
275--294):
* Caterpillar spine-distance characterization (line 275):
  `Papers.arxiv_2103_02307.IsCaterpillar.exists_diametrical_path_dist_le_one` and
  `Papers.arxiv_2103_02307.isCaterpillar_iff_exists_path_dist_le_one` (bridging to canonical
  `SimpleGraph.IsCaterpillar` and `SimpleGraph.isCaterpillar_pathGraph`).
* Caterpillar minimization theorem (lines 276--294):
  `Papers.arxiv_2103_02307.exists_isCaterpillar_minimizing_wienerIndex_sub_totalEccentricity` and
  `Papers.arxiv_2103_02307.exists_isCaterpillar_minimizing_wienerIndex_sub_totalEccentricity_univ`
  (over `Fin n` and arbitrary nonempty finite `V`).

## Formalization Notes

None.
-/

public section

open SimpleGraph
open scoped Finset

namespace Papers.arxiv_2103_02307

/-! ### 1. Tree Gates and Eccentricity from Diametrical Endpoints -/

private lemma isAncestor_total {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {o u₁ u₂ a : V} (h₁ : hT.IsAncestor o u₁ a) (h₂ : hT.IsAncestor o u₂ a) :
    hT.IsAncestor o u₁ u₂ ∨ hT.IsAncestor o u₂ u₁ := by
  have hu₁ : u₁ ∈ (hT.uniquePath o a).support := (hT.isAncestor_def o u₁ a).mp h₁
  have hu₂ : u₂ ∈ (hT.uniquePath o a).support := (hT.isAncestor_def o u₂ a).mp h₂
  rw [← hT.uniquePath_append_of_mem_support hu₁, Walk.mem_support_append_iff] at hu₂
  rcases hu₂ with hu₂ | hu₂
  · exact Or.inr ((hT.isAncestor_def o u₂ u₁).mpr hu₂)
  · have d1 : T.dist o u₁ + T.dist u₁ a = T.dist o a :=
      hT.isAncestor_iff_dist_add_dist_eq.mp h₁
    have d2 : T.dist o u₂ + T.dist u₂ a = T.dist o a :=
      hT.isAncestor_iff_dist_add_dist_eq.mp h₂
    have d3 : T.dist u₁ u₂ + T.dist u₂ a = T.dist u₁ a :=
      hT.dist_add_dist_eq_of_mem_uniquePath_support hu₂
    exact Or.inl (hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega))

private lemma exists_tree_gate {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (o x y : V) :
    ∃ z ∈ (hT.uniquePath x y).support,
      hT.IsAncestor o z x ∧ hT.IsAncestor o z y ∧
      (∀ c : V, hT.IsAncestor o c x → hT.IsAncestor o c y → T.dist o c ≤ T.dist o z) ∧
      ∀ p ∈ (hT.uniquePath x y).support, T.dist o p = T.dist o z + T.dist z p := by
  classical
  cases nonempty_fintype V
  let A : Finset V := hT.ancestorFinset o x ∩ hT.ancestorFinset o y
  have hoA : o ∈ A := Finset.mem_inter.mpr
    ⟨(hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_root o x),
     (hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_root o y)⟩
  obtain ⟨z, hzA, hz_max⟩ := Finset.exists_max_image A (fun c ↦ T.dist o c) ⟨o, hoA⟩
  obtain ⟨hzx_mem, hzy_mem⟩ := Finset.mem_inter.mp hzA
  have hzx : hT.IsAncestor o z x := (hT.mem_ancestorFinset_iff).mp hzx_mem
  have hzy : hT.IsAncestor o z y := (hT.mem_ancestorFinset_iff).mp hzy_mem
  have hzx_dist : T.dist o z + T.dist z x = T.dist o x :=
    hT.isAncestor_iff_dist_add_dist_eq.mp hzx
  have hzy_dist : T.dist o z + T.dist z y = T.dist o y :=
    hT.isAncestor_iff_dist_add_dist_eq.mp hzy
  let p₁ := hT.uniquePath z x
  let p₂ := hT.uniquePath z y
  have hp₁_step : ∀ v ∈ p₁.support, T.dist o v = T.dist o z + T.dist z v ∧ hT.IsAncestor o v x := by
    intro v hv
    have d_zv : T.dist z v + T.dist v x = T.dist z x :=
      hT.dist_add_dist_eq_of_mem_uniquePath_support hv
    have tri₁ : T.dist o v ≤ T.dist o z + T.dist z v := hT.connected.dist_triangle
    have tri₂ : T.dist o x ≤ T.dist o v + T.dist v x := hT.connected.dist_triangle
    exact ⟨by omega, hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)⟩
  have hp₂_step : ∀ v ∈ p₂.support, T.dist o v = T.dist o z + T.dist z v ∧ hT.IsAncestor o v y := by
    intro v hv
    have d_zv : T.dist z v + T.dist v y = T.dist z y :=
      hT.dist_add_dist_eq_of_mem_uniquePath_support hv
    have tri₁ : T.dist o v ≤ T.dist o z + T.dist z v := hT.connected.dist_triangle
    have tri₂ : T.dist o y ≤ T.dist o v + T.dist v y := hT.connected.dist_triangle
    exact ⟨by omega, hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)⟩
  have hjoin_isPath : (p₁.reverse.append p₂).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    have hp₁_nodup : p₁.reverse.support.Nodup := (hT.uniquePath_isPath z x).reverse.support_nodup
    have hp₂_cons : p₂.support = z :: p₂.support.tail := by cases p₂ <;> rfl
    have hp₂_nodup : p₂.support.Nodup := (hT.uniquePath_isPath z y).support_nodup
    rw [hp₂_cons, List.nodup_cons] at hp₂_nodup
    refine ⟨hp₁_nodup, hp₂_nodup.2, ?_⟩
    rintro v hv₁ _ hv₂ rfl
    rw [Walk.support_reverse, List.mem_reverse] at hv₁
    have hv₂_full : v ∈ p₂.support := by
      rw [hp₂_cons]
      exact List.mem_cons_of_mem z hv₂
    have hvA : v ∈ A := Finset.mem_inter.mpr
      ⟨(hT.mem_ancestorFinset_iff).mpr (hp₁_step v hv₁).2,
       (hT.mem_ancestorFinset_iff).mpr (hp₂_step v hv₂_full).2⟩
    have hle : T.dist o v ≤ T.dist o z := hz_max v hvA
    have heq : T.dist o v = T.dist o z + T.dist z v := (hp₁_step v hv₁).1
    have hdzv : T.dist z v = 0 := by omega
    have hvz : v = z := by
      rw [← vertexLength_def, hT.vertexLength_eq_zero_iff] at hdzv
      exact hdzv
    exact hp₂_nodup.1 (hvz ▸ hv₂)
  have hjoin_eq : p₁.reverse.append p₂ = hT.uniquePath x y :=
    hT.uniquePath_eq_of_isPath hjoin_isPath
  have hz_supp : z ∈ (hT.uniquePath x y).support := by
    rw [← hjoin_eq, Walk.mem_support_append_iff]
    exact Or.inr (Walk.start_mem_support p₂)
  refine ⟨z, hz_supp, hzx, hzy, ?_, ?_⟩
  · intro c hcx hcy
    exact hz_max c (Finset.mem_inter.mpr
      ⟨(hT.mem_ancestorFinset_iff).mpr hcx, (hT.mem_ancestorFinset_iff).mpr hcy⟩)
  · intro p hp
    rw [← hjoin_eq, Walk.mem_support_append_iff] at hp
    rcases hp with hp | hp
    · rw [Walk.support_reverse, List.mem_reverse] at hp
      exact (hp₁_step p hp).1
    · exact (hp₂_step p hp).1

private lemma toNat_eccent_eq_max_dist_of_diam {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {x y : V} (hxy : ∀ a b : V, T.dist a b ≤ T.dist x y) (w : V) :
    (T.eccent w).toNat = max (T.dist w x) (T.dist w y) := by
  have hbound : ∀ q : V, T.dist w q ≤ max (T.dist w x) (T.dist w y) := by
    intro q
    obtain ⟨z_xy, hz_xy_supp, _, _, hz_xy_max, hz_xy_dist⟩ := exists_tree_gate hT w x y
    obtain ⟨z_xq, hz_xq_supp, hz_xq_x, hz_xq_q, _, hz_xq_dist⟩ := exists_tree_gate hT w x q
    obtain ⟨z_yq, hz_yq_supp, hz_yq_y, hz_yq_q, _, hz_yq_dist⟩ := exists_tree_gate hT w y q
    have d_xy : T.dist x y = T.dist z_xy x + T.dist z_xy y := by
      have h := hT.dist_add_dist_eq_of_mem_uniquePath_support hz_xy_supp
      rw [T.dist_comm (u := x) (v := z_xy)] at h
      exact h.symm
    have d_wx : T.dist w x = T.dist w z_xy + T.dist z_xy x :=
      hz_xy_dist x (Walk.start_mem_support _)
    have d_wy : T.dist w y = T.dist w z_xy + T.dist z_xy y :=
      hz_xy_dist y (Walk.end_mem_support _)
    have d_xq : T.dist x q = T.dist z_xq x + T.dist z_xq q := by
      have h := hT.dist_add_dist_eq_of_mem_uniquePath_support hz_xq_supp
      rw [T.dist_comm (u := x) (v := z_xq)] at h
      exact h.symm
    have d_wx' : T.dist w x = T.dist w z_xq + T.dist z_xq x :=
      hz_xq_dist x (Walk.start_mem_support _)
    have d_wq₁ : T.dist w q = T.dist w z_xq + T.dist z_xq q :=
      hz_xq_dist q (Walk.end_mem_support _)
    have d_yq : T.dist y q = T.dist z_yq y + T.dist z_yq q := by
      have h := hT.dist_add_dist_eq_of_mem_uniquePath_support hz_yq_supp
      rw [T.dist_comm (u := y) (v := z_yq)] at h
      exact h.symm
    have d_wy' : T.dist w y = T.dist w z_yq + T.dist z_yq y :=
      hz_yq_dist y (Walk.start_mem_support _)
    have d_wq₂ : T.dist w q = T.dist w z_yq + T.dist z_yq q :=
      hz_yq_dist q (Walk.end_mem_support _)
    rcases isAncestor_total hT hz_xq_q hz_yq_q with h_anc | h_anc
    · have hz_xq_y : hT.IsAncestor w z_xq y := hT.isAncestor_trans h_anc hz_yq_y
      have hle_z : T.dist w z_xq ≤ T.dist w z_xy := hz_xy_max z_xq hz_xq_x hz_xq_y
      have hle_diam : T.dist x q ≤ T.dist x y := hxy x q
      exact le_max_of_le_right (by omega)
    · have hz_yq_x : hT.IsAncestor w z_yq x := hT.isAncestor_trans h_anc hz_xq_x
      have hle_z : T.dist w z_yq ≤ T.dist w z_xy := hz_xy_max z_yq hz_yq_x hz_yq_y
      have hle_diam : T.dist y q ≤ T.dist x y := hxy y q
      exact le_max_of_le_left (by omega)
  apply le_antisymm
  · obtain ⟨q, hq⟩ := hT.connected.exists_dist_eq_toNat_eccent w
    rw [← hq]
    exact hbound q
  · exact max_le (hT.connected.dist_le_toNat_eccent w x) (hT.connected.dist_le_toNat_eccent w y)

/-! ### 2. Spine-Distance Characterization of Finite Caterpillars -/

private def HasCaterpillarSpine {V : Type*} (T : SimpleGraph V) : Prop :=
  T.IsTree ∧ ∃ (x y : V) (P : T.Walk x y), P.IsPath ∧ ∀ w : V, ∃ z ∈ P.support, T.dist w z ≤ 1

private lemma exists_adj_nontrivial_mem_uniquePath_of_two_le_dist {V : Type*}
    {T : SimpleGraph V} (hT : T.IsTree) {z q : V} (hd : 2 ≤ T.dist z q) :
    ∃ u ∈ (hT.uniquePath z q).support, T.Adj z u ∧ (T.neighborSet u).Nontrivial := by
  have hlen := hT.uniquePath_length_eq_dist z q
  have hpath := hT.uniquePath_isPath z q
  cases hp : hT.uniquePath z q with
  | nil =>
    rw [hp, Walk.length_nil] at hlen
    omega
  | @cons _ u _ hadj₁ p₁ =>
    cases p₁ with
    | nil =>
      rw [hp, Walk.length_cons, Walk.length_nil] at hlen
      omega
    | @cons _ r _ hadj₂ p₂ =>
      rw [hp, Walk.cons_isPath_iff] at hpath
      have hr_mem : r ∈ (Walk.cons hadj₂ p₂).support := by
        rw [Walk.support_cons]
        exact List.mem_cons_of_mem u (Walk.start_mem_support p₂)
      have hzr : z ≠ r := fun h ↦ hpath.2 (by rw [h]; exact hr_mem)
      exact ⟨u, by simp [Walk.support_cons], hadj₁, ⟨z, hadj₁.symm, r, hadj₂, hzr⟩⟩

private lemma dist_uniquePath_le_one_of_isCaterpillar_of_diam {V : Type*} [Finite V]
    {T : SimpleGraph V} (hcat : T.IsCaterpillar) {x y : V}
    (hxy : ∀ a b : V, T.dist a b ≤ T.dist x y) (w : V) :
    ∃ z ∈ (hcat.isTree.uniquePath x y).support, T.dist w z ≤ 1 := by
  have hT : T.IsTree := hcat.isTree
  let P := hT.uniquePath x y
  obtain ⟨z, hz_supp, _, _, _, hz_gate⟩ := exists_tree_gate hT w x y
  refine ⟨z, hz_supp, ?_⟩
  by_contra! hwz_gt
  have hxy_split : T.dist x z + T.dist z y = T.dist x y :=
    hT.dist_add_dist_eq_of_mem_uniquePath_support hz_supp
  have hwx : T.dist w x = T.dist w z + T.dist z x := hz_gate x (Walk.start_mem_support P)
  have hwy : T.dist w y = T.dist w z + T.dist z y := hz_gate y (Walk.end_mem_support P)
  have hdiam_wx : T.dist w x ≤ T.dist x y := hxy w x
  have hdiam_wy : T.dist w y ≤ T.dist x y := hxy w y
  have hzx_comm : T.dist z x = T.dist x z := T.dist_comm
  have hzw_comm : T.dist w z = T.dist z w := T.dist_comm
  have hzx : 2 ≤ T.dist z x := by omega
  have hzy : 2 ≤ T.dist z y := by omega
  have hzw : 2 ≤ T.dist z w := by omega
  obtain ⟨u₁, hu₁_zx, hadj₁, hn₁⟩ :=
    exists_adj_nontrivial_mem_uniquePath_of_two_le_dist hT hzx
  obtain ⟨u₂, hu₂_zy, hadj₂, hn₂⟩ :=
    exists_adj_nontrivial_mem_uniquePath_of_two_le_dist hT hzy
  obtain ⟨u₃, hu₃_zw, hadj₃, hn₃⟩ :=
    exists_adj_nontrivial_mem_uniquePath_of_two_le_dist hT hzw
  have hu₁_xz : u₁ ∈ (hT.uniquePath x z).support := by
    rw [← hT.uniquePath_reverse z x, Walk.support_reverse, List.mem_reverse]
    exact hu₁_zx
  have hP_split : (hT.uniquePath x z).append (hT.uniquePath z y) = P :=
    hT.uniquePath_append_of_mem_support hz_supp
  have hu₁P : u₁ ∈ P.support := by
    rw [← hP_split, Walk.mem_support_append_iff]
    exact Or.inl hu₁_xz
  have hu₂P : u₂ ∈ P.support := by
    rw [← hP_split, Walk.mem_support_append_iff]
    exact Or.inr hu₂_zy
  have hdu₁ : T.dist x u₁ + 1 = T.dist x z := by
    have h := hT.dist_add_dist_eq_of_mem_uniquePath_support hu₁_xz
    rw [T.dist_eq_one_iff_adj.mpr hadj₁.symm] at h
    exact h
  have hdu₂ : T.dist x z + 1 ≤ T.dist x u₂ := by
    have h := hT.dist_add_dist_eq_of_mem_uniquePath_support hu₂_zy
    rw [T.dist_eq_one_iff_adj.mpr hadj₂] at h
    have tri : T.dist x y ≤ T.dist x u₂ + T.dist u₂ y := hT.connected.dist_triangle
    omega
  have h12 : u₁ ≠ u₂ := by
    rintro rfl
    omega
  have hu₃_not_P : u₃ ∉ P.support := by
    intro hu₃P
    have h1 : T.dist w u₃ = T.dist w z + T.dist z u₃ := hz_gate u₃ hu₃P
    have h2 : T.dist z u₃ + T.dist u₃ w = T.dist z w :=
      hT.dist_add_dist_eq_of_mem_uniquePath_support hu₃_zw
    have h3 : T.dist z u₃ = 1 := T.dist_eq_one_iff_adj.mpr hadj₃
    have h4 : T.dist w u₃ = T.dist u₃ w := T.dist_comm
    omega
  have h13 : u₁ ≠ u₃ := fun h ↦ hu₃_not_P (h ▸ hu₁P)
  have h23 : u₂ ≠ u₃ := fun h ↦ hu₃_not_P (h ▸ hu₂P)
  rcases hcat.2.2 z u₁ u₂ u₃ hadj₁ hadj₂ hadj₃ hn₁ hn₂ hn₃ with h | h | h
  · exact h12 h
  · exact h13 h
  · exact h23 h

/-- Every finite caterpillar `T` contains a diametrical path `P` (of length `T.diam`) such that
every vertex outside `P.support` lies at distance `1` from `P.support` (and every vertex of `T`
lies at distance at most `1` from `P.support`). -/
theorem IsCaterpillar.exists_diametrical_path_dist_le_one {V : Type*} [Finite V]
    {T : SimpleGraph V} (hcat : T.IsCaterpillar) :
    ∃ (x y : V) (P : T.Walk x y),
      P.IsPath ∧ P.length = T.diam ∧
      (∀ w : V, w ∉ P.support →
        (∃ z ∈ P.support, T.dist w z = 1) ∧ ∀ p ∈ P.support, 1 ≤ T.dist w p) ∧
      ∀ w : V, ∃ z ∈ P.support, T.dist w z ≤ 1 := by
  classical
  cases nonempty_fintype V
  have hT : T.IsTree := hcat.isTree
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨⟨x, y⟩, -, hxy_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (V × V)) (fun p ↦ T.dist p.1 p.2)
      Finset.univ_nonempty
  have hxy : ∀ a b : V, T.dist a b ≤ T.dist x y :=
    fun a b ↦ hxy_max (a, b) (Finset.mem_univ _)
  let P := hT.uniquePath x y
  have hcov : ∀ w : V, ∃ z ∈ P.support, T.dist w z ≤ 1 :=
    dist_uniquePath_le_one_of_isCaterpillar_of_diam hcat hxy
  have hdiam : P.length = T.diam := by
    rw [hT.uniquePath_length_eq_dist]
    apply le_antisymm
    · exact (hT.connected.dist_le_toNat_eccent x y).trans
        (ENat.toNat_le_toNat T.eccent_le_ediam hT.connected.ediam_ne_top)
    · obtain ⟨u, hu⟩ := T.exists_eccent_eq_ediam_of_finite
      obtain ⟨v, hv⟩ := hT.connected.exists_dist_eq_toNat_eccent u
      have hdiam_eq : T.diam = (T.eccent u).toNat := (congrArg ENat.toNat hu).symm
      rw [hdiam_eq, ← hv]
      exact hxy u v
  refine ⟨x, y, P, hT.uniquePath_isPath x y, hdiam, fun w hw ↦ ?_, hcov⟩
  have hge : ∀ p ∈ P.support, 1 ≤ T.dist w p := fun p hp ↦
    hT.connected.pos_dist_of_ne (fun h ↦ hw (h ▸ hp))
  obtain ⟨z, hz, hwz⟩ := hcov w
  exact ⟨⟨z, hz, le_antisymm hwz (hge z hz)⟩, hge⟩

private lemma hasCaterpillarSpine_of_isCaterpillar {V : Type*} [Finite V] {T : SimpleGraph V}
    (hcat : T.IsCaterpillar) : HasCaterpillarSpine T := by
  obtain ⟨x, y, P, hP, -, -, hcov⟩ := IsCaterpillar.exists_diametrical_path_dist_le_one hcat
  exact ⟨hcat.isTree, x, y, P, hP, hcov⟩

private lemma isCaterpillar_of_hasCaterpillarSpine {V : Type*} [Finite V] {T : SimpleGraph V}
    (hspine : HasCaterpillarSpine T) : T.IsCaterpillar := by
  classical
  obtain ⟨hT, x, y, P, hP_path, hcov⟩ := hspine
  have hP_eq : P = hT.uniquePath x y := hT.uniquePath_eq_of_isPath hP_path
  rw [hP_eq] at hcov
  rw [isCaterpillar_iff, isCaterpillarForest_iff]
  refine ⟨hT, hT.isAcyclic, fun v u₁ u₂ u₃ hv₁ hv₂ hv₃ hn₁ hn₂ hn₃ ↦ ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨h12, h13, h23⟩ := hne
  have hmem_P_of_adj_nontrivial :
      ∀ u : V, T.Adj v u → (T.neighborSet u).Nontrivial → u ∈ (hT.uniquePath x y).support := by
    intro u hvu hnu
    by_contra hu_not_P
    obtain ⟨a, hau, b, hbu, hab⟩ := hnu
    obtain ⟨w, hwu, hwv⟩ : ∃ w : V, T.Adj u w ∧ w ≠ v := by
      by_cases hav : a = v
      · exact ⟨b, hbu, hav ▸ hab.symm⟩
      · exact ⟨a, hau, hav⟩
    obtain ⟨z, hz_supp, _, _, _, hz_gate⟩ := exists_tree_gate hT u x y
    have huz_ne : u ≠ z := fun h ↦ hu_not_P (h ▸ hz_supp)
    have huz_pos : 1 ≤ T.dist u z := by
      have h := hT.vertexLength_pos_of_ne huz_ne
      rwa [vertexLength_def, T.dist_comm (u := z) (v := u)] at h
    have hstep_not_parent :
        ∀ q : V, T.Adj u q → q ≠ hT.treeParent z u →
          ∀ p ∈ (hT.uniquePath x y).support, T.dist p q = T.dist p u + 1 := by
      intro q huq hq_par p hp
      let r := hT.treeParent z u
      have hchild_ru : hT.IsChild z r u := hT.isChild_treeParent huz_ne
      have hru : T.Adj r u := hchild_ru.adj
      have hdist_zu : T.dist z u = T.dist z r + 1 :=
        ((hT.isChild_iff_adj_and_dist_eq).mp hchild_ru).2
      have hpr_child : hT.IsChild p r u := by
        rw [hT.isChild_iff_adj_and_dist_eq]
        refine ⟨hru, ?_⟩
        have hup : T.dist u p = T.dist u z + T.dist z p := hz_gate p hp
        have tri₁ : T.dist p u ≤ T.dist p r + T.dist r u := hT.connected.dist_triangle
        have tri₂ : T.dist p r ≤ T.dist p z + T.dist z r := hT.connected.dist_triangle
        have hru_one : T.dist r u = 1 := T.dist_eq_one_iff_adj.mpr hru
        rw [T.dist_comm (u := u) (v := p), T.dist_comm (u := u) (v := z),
          T.dist_comm (u := z) (v := p)] at hup
        omega
      rcases (hT.adj_iff_isChild_or_isChild (o := p)).mp huq with hchild_uq | hchild_qu
      · exact ((hT.isChild_iff_adj_and_dist_eq).mp hchild_uq).2
      · exact absurd (hchild_qu.unique_parent hpr_child) hq_par
    by_cases hvp : v = hT.treeParent z u
    · have hw_ne_par : w ≠ hT.treeParent z u := hvp ▸ hwv
      obtain ⟨p, hp, hwp_le⟩ := hcov w
      have hpw := hstep_not_parent w hwu hw_ne_par p hp
      have hup := hz_gate p hp
      rw [T.dist_comm (u := p) (v := w)] at hpw
      rw [T.dist_comm (u := p) (v := u)] at hpw
      omega
    · obtain ⟨p, hp, hvp_le⟩ := hcov v
      have hpv := hstep_not_parent v hvu.symm hvp p hp
      have hup := hz_gate p hp
      rw [T.dist_comm (u := p) (v := v)] at hpv
      rw [T.dist_comm (u := p) (v := u)] at hpv
      omega
  have hu₁P : u₁ ∈ (hT.uniquePath x y).support := hmem_P_of_adj_nontrivial u₁ hv₁ hn₁
  have hu₂P : u₂ ∈ (hT.uniquePath x y).support := hmem_P_of_adj_nontrivial u₂ hv₂ hn₂
  have hu₃P : u₃ ∈ (hT.uniquePath x y).support := hmem_P_of_adj_nontrivial u₃ hv₃ hn₃
  have hvP : v ∈ (hT.uniquePath x y).support := by
    have hpath_u₁u₂ : ((Walk.cons hv₁.symm .nil).append (Walk.cons hv₂ .nil)).IsPath := by
      simp [Walk.isPath_def, h12, hv₁.ne.symm, hv₂.ne]
    have huniq_u₁u₂ : (Walk.cons hv₁.symm .nil).append (Walk.cons hv₂ .nil) =
        hT.uniquePath u₁ u₂ :=
      hT.uniquePath_eq_of_isPath hpath_u₁u₂
    have hv_u₁u₂ : v ∈ (hT.uniquePath u₁ u₂).support := by
      rw [← huniq_u₁u₂]
      simp
    obtain ⟨z_v, hz_v_supp, hzv_x, hzv_y, _, hz_v_gate⟩ := exists_tree_gate hT v x y
    have hdu₁ : T.dist v u₁ = T.dist v z_v + T.dist z_v u₁ := hz_v_gate u₁ hu₁P
    have hdu₂ : T.dist v u₂ = T.dist v z_v + T.dist z_v u₂ := hz_v_gate u₂ hu₂P
    have hdu₁_one : T.dist v u₁ = 1 := T.dist_eq_one_iff_adj.mpr hv₁
    have hdu₂_one : T.dist v u₂ = 1 := T.dist_eq_one_iff_adj.mpr hv₂
    by_cases hvz : T.dist v z_v = 0
    · have hv_eq_z : v = z_v := by
        rw [T.dist_comm, ← vertexLength_def, hT.vertexLength_eq_zero_iff] at hvz
        exact hvz
      exact hv_eq_z ▸ hz_v_supp
    · have hvz_one : T.dist v z_v = 1 := by omega
      have hzu₁ : T.dist z_v u₁ = 0 := by omega
      have hzu₂ : T.dist z_v u₂ = 0 := by omega
      have hu₁_eq : u₁ = z_v := by
        rw [← vertexLength_def, hT.vertexLength_eq_zero_iff] at hzu₁
        exact hzu₁
      have hu₂_eq : u₂ = z_v := by
        rw [← vertexLength_def, hT.vertexLength_eq_zero_iff] at hzu₂
        exact hzu₂
      exact absurd (hu₁_eq.trans hu₂_eq.symm) h12
  have hdist_inj : ∀ {a b : V}, a ∈ (hT.uniquePath x y).support →
      b ∈ (hT.uniquePath x y).support → T.dist x a = T.dist x b → a = b := by
    intro a b ha hb hd
    have ha_anc : hT.IsAncestor x a y := (hT.isAncestor_def x a y).mpr ha
    have hb_anc : hT.IsAncestor x b y := (hT.isAncestor_def x b y).mpr hb
    rcases isAncestor_total hT ha_anc hb_anc with hab_anc | hba_anc
    · have hsum := hT.isAncestor_iff_dist_add_dist_eq.mp hab_anc
      have hab0 : T.dist a b = 0 := by omega
      rw [← vertexLength_def, hT.vertexLength_eq_zero_iff] at hab0
      exact hab0.symm
    · have hsum := hT.isAncestor_iff_dist_add_dist_eq.mp hba_anc
      have hba0 : T.dist b a = 0 := by omega
      rw [← vertexLength_def, hT.vertexLength_eq_zero_iff] at hba0
      exact hba0
  have hstep_x : ∀ {u : V}, T.Adj v u →
      T.dist x u = T.dist x v + 1 ∨ T.dist x v = T.dist x u + 1 := by
    intro u hvu
    rcases (hT.adj_iff_isChild_or_isChild (o := x)).mp hvu with hc | hc
    · exact Or.inl ((hT.isChild_iff_adj_and_dist_eq).mp hc).2
    · exact Or.inr ((hT.isChild_iff_adj_and_dist_eq).mp hc).2
  have hstep₁ := hstep_x hv₁
  have hstep₂ := hstep_x hv₂
  have hstep₃ := hstep_x hv₃
  have hne_d12 : T.dist x u₁ ≠ T.dist x u₂ := fun h ↦ h12 (hdist_inj hu₁P hu₂P h)
  have hne_d13 : T.dist x u₁ ≠ T.dist x u₃ := fun h ↦ h13 (hdist_inj hu₁P hu₃P h)
  have hne_d23 : T.dist x u₂ ≠ T.dist x u₃ := fun h ↦ h23 (hdist_inj hu₂P hu₃P h)
  omega

/-- A finite simple graph `T` is a caterpillar (`SimpleGraph.IsCaterpillar`) if and only if `T` is
a tree containing a path `P` such that every vertex lies at distance at most `1` from `P.support`.
-/
theorem isCaterpillar_iff_exists_path_dist_le_one {V : Type*} [Finite V] (T : SimpleGraph V) :
    T.IsCaterpillar ↔
      T.IsTree ∧ ∃ (x y : V) (P : T.Walk x y), P.IsPath ∧
        ∀ w : V, ∃ z ∈ P.support, T.dist w z ≤ 1 :=
  ⟨hasCaterpillarSpine_of_isCaterpillar, isCaterpillar_of_hasCaterpillarSpine⟩

/-! ### 3. Leaf-Sibling Reattachment Transformation -/

private lemma notMem_support_of_isPath_of_unique_adj {V : Type*} {G : SimpleGraph V}
    {j r : V} (hj : ∀ w : V, G.Adj j w ↔ w = r) :
    ∀ {a b : V} (p : G.Walk a b), p.IsPath → a ≠ j → b ≠ j → j ∉ p.support
  | a, _, .nil, _, ha, _ => by
    simp [ha.symm]
  | a, b, .cons (v := c) hadj p', hp, ha, hb => by
    rw [Walk.cons_isPath_iff] at hp
    obtain ⟨hp', ha_not_mem⟩ := hp
    rw [Walk.support_cons, List.mem_cons]
    rintro (rfl | hj_mem)
    · exact ha rfl
    · by_cases hcj : c = j
      · subst hcj
        cases p' with
        | nil => exact hb rfl
        | cons hadj₂ p'' =>
          have har : a = r := (hj a).mp hadj.symm
          have hdr := (hj _).mp hadj₂
          have had : a = _ := har.trans hdr.symm
          cases had
          exact ha_not_mem (List.mem_cons_of_mem _ (Walk.start_mem_support p''))
      · exact notMem_support_of_isPath_of_unique_adj hj p' hp' hcj hb hj_mem

private lemma dist_eq_one_add_of_unique_adj {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {j r b : V} (hj : ∀ w : V, G.Adj j w ↔ w = r) (hbj : b ≠ j) :
    G.dist j b = 1 + G.dist r b := by
  apply le_antisymm
  · have hjr : G.Adj j r := (hj r).mpr rfl
    calc
      G.dist j b ≤ G.dist j r + G.dist r b := hG.dist_triangle
      _ = 1 + G.dist r b := by rw [G.dist_eq_one_iff_adj.mpr hjr]
  · obtain ⟨p, hp⟩ := (hG j b).exists_walk_length_eq_dist
    cases p with
    | nil => exact absurd rfl hbj
    | cons hadj p' =>
      have hcr := (hj _).mp hadj
      cases hcr
      have hle : G.dist r b ≤ p'.length := dist_le p'
      rw [Walk.length_cons] at hp
      omega

private lemma walk_transfer_outside {V : Type*} {G H : SimpleGraph V} {S : Finset V}
    (hGH : ∀ x y : V, x ∉ S → y ∉ S → G.Adj x y → H.Adj x y) :
    ∀ {a b : V} (p : G.Walk a b), (∀ z ∈ p.support, z ∉ S) →
      ∃ q : H.Walk a b, q.length = p.length ∧ q.support = p.support ∧ q.edges = p.edges
  | _, _, .nil, _ => ⟨.nil, rfl, rfl, rfl⟩
  | a, _, .cons (v := c) hadj p', hsupp => by
    have ha : a ∉ S := hsupp a (Walk.start_mem_support _)
    have hc : c ∉ S := hsupp c (by simp)
    have hp' : ∀ z ∈ p'.support, z ∉ S := fun z hz ↦ hsupp z (by simp [hz])
    obtain ⟨q', hlen, hsup, hedg⟩ := walk_transfer_outside hGH p' hp'
    exact ⟨.cons (hGH a c ha hc hadj) q', by simp [hlen], by simp [hsup], by simp [hedg]⟩

private def reattachLeaves {V : Type*} (T : SimpleGraph V) (u v : V) (S : Finset V) :
    SimpleGraph V where
  Adj a b :=
    (T.Adj a b ∧ ¬ (a = u ∧ b ∈ S) ∧ ¬ (b = u ∧ a ∈ S)) ∨
      (a ≠ b ∧ ((a = v ∧ b ∈ S) ∨ (b = v ∧ a ∈ S)))
  symm := ⟨fun a b h ↦ by
    rcases h with ⟨h1, h2, h3⟩ | ⟨hne, h2 | h3⟩
    · exact Or.inl ⟨h1.symm, h3, h2⟩
    · exact Or.inr ⟨hne.symm, Or.inr h2⟩
    · exact Or.inr ⟨hne.symm, Or.inl h3⟩⟩
  loopless := ⟨fun a h ↦ by
    rcases h with ⟨h1, _, _⟩ | ⟨hne, _⟩
    · exact T.loopless.irrefl a h1
    · exact hne rfl⟩

private lemma reattachLeaves_adj_outside {V : Type*} {T : SimpleGraph V} {u v : V} {S : Finset V}
    {a b : V} (ha : a ∉ S) (hb : b ∉ S) :
    (reattachLeaves T u v S).Adj a b ↔ T.Adj a b := by
  simp [reattachLeaves, ha, hb]

private lemma reattachLeaves_adj_mem {V : Type*} {T : SimpleGraph V} {u v : V} {S : Finset V}
    (hvS : v ∉ S) (hleaf : ∀ j ∈ S, ∀ w : V, T.Adj j w ↔ w = u)
    {j : V} (hj : j ∈ S) (w : V) :
    (reattachLeaves T u v S).Adj j w ↔ w = v := by
  constructor
  · rintro (⟨hadj, _, hbu⟩ | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩)
    · exact absurd ⟨(hleaf j hj w).mp hadj, hj⟩ hbu
    · exact absurd hj hvS
    · rfl
  · intro hwv
    subst w
    have hjv : j ≠ v := fun h ↦ hvS (h ▸ hj)
    exact Or.inr ⟨hjv, Or.inr ⟨rfl, hj⟩⟩

private lemma reattachLeaves_isTree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} {S : Finset V} (hvS : v ∉ S)
    (hleaf : ∀ j ∈ S, ∀ w : V, T.Adj j w ↔ w = u) :
    (reattachLeaves T u v S).IsTree := by
  classical
  let T' := reattachLeaves T u v S
  have hneV : Nonempty V := hT.connected.nonempty
  have hleaf' : ∀ j ∈ S, ∀ w : V, T'.Adj j w ↔ w = v :=
    fun j hj w ↦ reattachLeaves_adj_mem hvS hleaf hj w
  have hreach : ∀ a : V, T'.Reachable v a := by
    intro a
    by_cases ha : a ∈ S
    · exact ((hleaf' a ha v).mpr rfl).symm.reachable
    · have hp : ∀ z ∈ (hT.uniquePath v a).support, z ∉ S := by
        intro z hz hzS
        exact notMem_support_of_isPath_of_unique_adj (hleaf z hzS) (hT.uniquePath v a)
          (hT.uniquePath_isPath v a) (fun h ↦ hvS (h ▸ hzS)) (fun h ↦ ha (h ▸ hzS)) hz
      obtain ⟨q, _, _, _⟩ := walk_transfer_outside
        (fun x y hx hy h ↦ (reattachLeaves_adj_outside hx hy).mpr h) (hT.uniquePath v a) hp
      exact q.reachable
  have hconn : T'.Connected := ⟨fun a b ↦ (hreach a).symm.trans (hreach b)⟩
  have hacyc : T'.IsAcyclic := by
    intro a c hc
    have hc_outside : ∀ z ∈ c.support, z ∉ S := by
      intro z hz hzS
      have hc_rot : (c.rotate z hz).IsCycle := hc.rotate hz
      cases hrot : c.rotate z hz with
      | nil =>
        rw [hrot] at hc_rot
        exact hc_rot.ne_nil rfl
      | cons hadj₁ q =>
        rw [hrot, Walk.cons_isCycle_iff] at hc_rot
        obtain ⟨_, hnot_edge⟩ := hc_rot
        have hcv := (hleaf' z hzS _).mp hadj₁
        cases hcv
        cases hqrev : q.reverse with
        | nil => exact hvS hzS
        | cons hadj₂ _ =>
          have hdv := (hleaf' z hzS _).mp hadj₂
          cases hdv
          have hedge_rev : s(z, v) ∈ q.reverse.edges := by
            rw [hqrev]
            simp
          rw [Walk.edges_reverse, List.mem_reverse] at hedge_rev
          exact hnot_edge hedge_rev
    obtain ⟨q, _, hsup, hedg⟩ := walk_transfer_outside
      (fun x y hx hy h ↦ (reattachLeaves_adj_outside hx hy).mp h) c hc_outside
    have hq_cycle : q.IsCycle := by
      rw [Walk.isCycle_def, Walk.isTrail_def] at hc ⊢
      refine ⟨hedg ▸ hc.1, ?_, hsup ▸ hc.2.2⟩
      rintro rfl
      cases c with
      | nil => exact hc.2.1 rfl
      | cons _ _ => simp at hedg
    exact hT.isAcyclic q hq_cycle
  exact ⟨hconn, hacyc⟩

private lemma reattachLeaves_dist_outside {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} {S : Finset V} (hvS : v ∉ S)
    (hleaf : ∀ j ∈ S, ∀ w : V, T.Adj j w ↔ w = u)
    {a b : V} (ha : a ∉ S) (hb : b ∉ S) :
    (reattachLeaves T u v S).dist a b = T.dist a b := by
  let T' := reattachLeaves T u v S
  have hT' : T'.IsTree := reattachLeaves_isTree hT hvS hleaf
  have hleaf' : ∀ j ∈ S, ∀ w : V, T'.Adj j w ↔ w = v :=
    fun j hj w ↦ reattachLeaves_adj_mem hvS hleaf hj w
  apply le_antisymm
  · have hp : ∀ z ∈ (hT.uniquePath a b).support, z ∉ S := by
      intro z hz hzS
      exact notMem_support_of_isPath_of_unique_adj (hleaf z hzS) (hT.uniquePath a b)
        (hT.uniquePath_isPath a b) (fun h ↦ ha (h ▸ hzS)) (fun h ↦ hb (h ▸ hzS)) hz
    obtain ⟨q, hlen, _, _⟩ := walk_transfer_outside
      (fun x y hx hy h ↦ (reattachLeaves_adj_outside hx hy).mpr h) (hT.uniquePath a b) hp
    calc
      T'.dist a b ≤ q.length := dist_le q
      _ = (hT.uniquePath a b).length := hlen
      _ = T.dist a b := hT.uniquePath_length_eq_dist a b
  · have hp' : ∀ z ∈ (hT'.uniquePath a b).support, z ∉ S := by
      intro z hz hzS
      exact notMem_support_of_isPath_of_unique_adj (hleaf' z hzS) (hT'.uniquePath a b)
        (hT'.uniquePath_isPath a b) (fun h ↦ ha (h ▸ hzS)) (fun h ↦ hb (h ▸ hzS)) hz
    obtain ⟨q, hlen, _, _⟩ := walk_transfer_outside
      (fun x y hx hy h ↦ (reattachLeaves_adj_outside hx hy).mp h) (hT'.uniquePath a b) hp'
    calc
      T.dist a b ≤ q.length := dist_le q
      _ = (hT'.uniquePath a b).length := hlen
      _ = T'.dist a b := hT'.uniquePath_length_eq_dist a b

private lemma dist_u_outside_eq_one_add {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} {S : Finset V} (huv : T.Adj u v) (huS : u ∉ S)
    (hleaf : ∀ j ∈ S, ∀ w : V, T.Adj j w ↔ w = u)
    (hu_nb : ∀ w : V, T.Adj u w ↔ w = v ∨ w ∈ S)
    {w : V} (hwS : w ∉ S) (hwu : w ≠ u) :
    T.dist u w = 1 + T.dist v w := by
  apply le_antisymm
  · calc
      T.dist u w ≤ T.dist u v + T.dist v w := hT.connected.dist_triangle
      _ = 1 + T.dist v w := by rw [T.dist_eq_one_iff_adj.mpr huv]
  · have hp_supp : ∀ z ∈ (hT.uniquePath u w).support, z ∉ S := by
      intro z hz hzS
      exact notMem_support_of_isPath_of_unique_adj (hleaf z hzS) (hT.uniquePath u w)
        (hT.uniquePath_isPath u w) (fun h ↦ huS (h ▸ hzS)) (fun h ↦ hwS (h ▸ hzS)) hz
    have hlen := hT.uniquePath_length_eq_dist u w
    cases hp : hT.uniquePath u w with
    | nil => exact absurd rfl hwu
    | cons hadj p' =>
      have hc_not_S :=
        hp_supp _ (by rw [hp]; exact List.mem_cons_of_mem _ (Walk.start_mem_support p'))
      rcases (hu_nb _).mp hadj with hcv | hcS
      · cases hcv
        have hle : T.dist v w ≤ p'.length := dist_le p'
        rw [hp, Walk.length_cons] at hlen
        omega
      · exact absurd hcS hc_not_S

private lemma reattachLeaves_wienerIndex_diff {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} {S : Finset V} (huv : T.Adj u v) (huS : u ∉ S) (hvS : v ∉ S)
    (hleaf : ∀ j ∈ S, ∀ w : V, T.Adj j w ↔ w = u)
    (hu_nb : ∀ w : V, T.Adj u w ↔ w = v ∨ w ∈ S) :
    (T.wienerIndex : ℤ) - ((reattachLeaves T u v S).wienerIndex : ℤ) =
      (S.card : ℤ) * ((Fintype.card V : ℤ) - (S.card : ℤ) - 2) := by
  classical
  let T' := reattachLeaves T u v S
  have hT' : T'.IsTree := reattachLeaves_isTree hT hvS hleaf
  have hleaf' : ∀ j ∈ S, ∀ w : V, T'.Adj j w ↔ w = v :=
    fun j hj w ↦ reattachLeaves_adj_mem hvS hleaf hj w
  let Δ : V → V → ℤ := fun a b ↦ (T.dist a b : ℤ) - (T'.dist a b : ℤ)
  have hΔ_symm : ∀ a b : V, Δ a b = Δ b a := by
    intro a b
    simp only [Δ, T.dist_comm (u := a) (v := b), T'.dist_comm (u := a) (v := b)]
  have hΔ_out_out : ∀ a ∉ S, ∀ b ∉ S, Δ a b = 0 := by
    intro a ha b hb
    dsimp only [Δ]
    rw [reattachLeaves_dist_outside hT hvS hleaf ha hb, sub_self]
  have hΔ_in_in : ∀ a ∈ S, ∀ b ∈ S, Δ a b = 0 := by
    intro a ha b hb
    by_cases hab : a = b
    · subst hab; simp [Δ]
    · have ha_ne : b ≠ a := Ne.symm hab
      have hub_ne : u ≠ b := by rintro rfl; exact huS hb
      have hvb_ne : v ≠ b := by rintro rfl; exact hvS hb
      have h1 : T.dist a b = 2 := by
        rw [dist_eq_one_add_of_unique_adj hT.connected (hleaf a ha) ha_ne,
          T.dist_comm (u := u) (v := b),
          dist_eq_one_add_of_unique_adj hT.connected (hleaf b hb) hub_ne,
          T.dist_self]
      have h2 : T'.dist a b = 2 := by
        rw [dist_eq_one_add_of_unique_adj hT'.connected (hleaf' a ha) ha_ne,
          T'.dist_comm (u := v) (v := b),
          dist_eq_one_add_of_unique_adj hT'.connected (hleaf' b hb) hvb_ne,
          T'.dist_self]
      simp [Δ, h1, h2]
  have hΔ_in_u : ∀ a ∈ S, Δ a u = -1 := by
    intro a ha
    have hua : u ≠ a := fun h ↦ huS (h ▸ ha)
    have h1 : T.dist a u = 1 := by
      rw [dist_eq_one_add_of_unique_adj hT.connected (hleaf a ha) hua, T.dist_self, add_zero]
    have h2 : T'.dist a u = 2 := by
      have hvu : T'.dist v u = 1 := by
        rw [reattachLeaves_dist_outside hT hvS hleaf hvS huS,
          T.dist_eq_one_iff_adj.mpr huv.symm]
      rw [dist_eq_one_add_of_unique_adj hT'.connected (hleaf' a ha) hua, hvu]
    simp [Δ, h1, h2]
  have hΔ_in_other : ∀ a ∈ S, ∀ b ∉ S, b ≠ u → Δ a b = 1 := by
    intro a ha b hb hbu
    have hba : b ≠ a := fun h ↦ hb (h ▸ ha)
    have h1 : T.dist a b = 2 + T.dist v b := by
      rw [dist_eq_one_add_of_unique_adj hT.connected (hleaf a ha) hba,
        dist_u_outside_eq_one_add hT huv huS hleaf hu_nb hb hbu]
      omega
    have h2 : T'.dist a b = 1 + T.dist v b := by
      rw [dist_eq_one_add_of_unique_adj hT'.connected (hleaf' a ha) hba,
        reattachLeaves_dist_outside hT hvS hleaf hvS hb]
    simp only [Δ, h1, h2]
    omega
  have hu_compl : u ∈ Sᶜ := Finset.mem_compl.mpr huS
  have hcard_compl : S.card + Sᶜ.card = Fintype.card V := Finset.card_add_card_compl S
  have hcard_erase : (Sᶜ.erase u).card + 1 = Sᶜ.card := Finset.card_erase_add_one hu_compl
  have hsum_in_compl : ∀ a ∈ S, ∑ b ∈ Sᶜ, Δ a b = (Fintype.card V : ℤ) - (S.card : ℤ) - 2 := by
    intro a ha
    rw [← Finset.add_sum_erase _ _ hu_compl, hΔ_in_u a ha]
    have hconst : ∑ b ∈ Sᶜ.erase u, Δ a b = ∑ _b ∈ Sᶜ.erase u, (1 : ℤ) := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      obtain ⟨hbu, hb_compl⟩ := Finset.mem_erase.mp hb
      exact hΔ_in_other a ha b (Finset.mem_compl.mp hb_compl) hbu
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
    omega
  have h2W : 2 * ((T.wienerIndex : ℤ) - (T'.wienerIndex : ℤ)) = ∑ a : V, ∑ b : V, Δ a b := by
    have hT_2W : (2 * T.wienerIndex : ℕ) = ∑ a : V, ∑ b : V, T.dist a b := by
      rw [two_mul_wienerIndex]
      exact Finset.sum_congr rfl fun a _ ↦ transmission_def T a
    have hT'_2W : (2 * T'.wienerIndex : ℕ) = ∑ a : V, ∑ b : V, T'.dist a b := by
      rw [two_mul_wienerIndex]
      exact Finset.sum_congr rfl fun a _ ↦ transmission_def T' a
    have hT_z : 2 * (T.wienerIndex : ℤ) = ∑ a : V, ∑ b : V, (T.dist a b : ℤ) := by
      exact_mod_cast hT_2W
    have hT'_z : 2 * (T'.wienerIndex : ℤ) = ∑ a : V, ∑ b : V, (T'.dist a b : ℤ) := by
      exact_mod_cast hT'_2W
    simp only [Δ, Finset.sum_sub_distrib]
    linarith
  have hrow_in : ∀ a ∈ S, ∑ b : V, Δ a b = (Fintype.card V : ℤ) - (S.card : ℤ) - 2 := by
    intro a ha
    rw [← Finset.sum_add_sum_compl S (fun b ↦ Δ a b)]
    have h0 : ∑ b ∈ S, Δ a b = 0 := Finset.sum_eq_zero fun b hb ↦ hΔ_in_in a ha b hb
    rw [h0, zero_add, hsum_in_compl a ha]
  have hrow_out : ∑ a ∈ Sᶜ, ∑ b : V, Δ a b =
      (S.card : ℤ) * ((Fintype.card V : ℤ) - (S.card : ℤ) - 2) := by
    have hswap : ∑ a ∈ Sᶜ, ∑ b : V, Δ a b = ∑ a ∈ Sᶜ, ∑ b ∈ S, Δ b a := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [← Finset.sum_add_sum_compl S (fun b ↦ Δ a b)]
      have h0 : ∑ b ∈ Sᶜ, Δ a b = 0 :=
        Finset.sum_eq_zero fun b hb ↦
          hΔ_out_out a (Finset.mem_compl.mp ha) b (Finset.mem_compl.mp hb)
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun b _ ↦ hΔ_symm a b
    rw [hswap, Finset.sum_comm]
    have hconst : ∑ b ∈ S, ∑ a ∈ Sᶜ, Δ b a =
        ∑ _b ∈ S, ((Fintype.card V : ℤ) - (S.card : ℤ) - 2) :=
      Finset.sum_congr rfl fun b hb ↦ hsum_in_compl b hb
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have htotal : ∑ a : V, ∑ b : V, Δ a b =
      2 * ((S.card : ℤ) * ((Fintype.card V : ℤ) - (S.card : ℤ) - 2)) := by
    rw [← Finset.sum_add_sum_compl S (fun a ↦ ∑ b : V, Δ a b)]
    have hin : ∑ a ∈ S, ∑ b : V, Δ a b =
        (S.card : ℤ) * ((Fintype.card V : ℤ) - (S.card : ℤ) - 2) := by
      have hconst : ∑ a ∈ S, ∑ b : V, Δ a b =
          ∑ _a ∈ S, ((Fintype.card V : ℤ) - (S.card : ℤ) - 2) :=
        Finset.sum_congr rfl fun a ha ↦ hrow_in a ha
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hin, hrow_out]
    ring
  linarith

private lemma reattachLeaves_totalEccentricity_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {x y u v : V} {S : Finset V}
    (hxy : ∀ a b : V, T.dist a b ≤ T.dist x y) (hdiam_ge_two : 2 ≤ T.dist x y)
    (huv : T.Adj u v) (huS : u ∉ S) (hvS : v ∉ S)
    (hxS : x ∉ S) (hyS : y ∉ S) (hxu : x ≠ u) (hyu : y ≠ u)
    (hleaf : ∀ j ∈ S, ∀ w : V, T.Adj j w ↔ w = u)
    (hu_nb : ∀ w : V, T.Adj u w ↔ w = v ∨ w ∈ S) :
    T.totalEccentricity = (reattachLeaves T u v S).totalEccentricity + S.card := by
  classical
  let T' := reattachLeaves T u v S
  have hT' : T'.IsTree := reattachLeaves_isTree hT hvS hleaf
  have hleaf' : ∀ j ∈ S, ∀ w : V, T'.Adj j w ↔ w = v :=
    fun j hj w ↦ reattachLeaves_adj_mem hvS hleaf hj w
  have hT'_xy : T'.dist x y = T.dist x y :=
    reattachLeaves_dist_outside hT hvS hleaf hxS hyS
  have hxy'_in : ∀ a ∈ S, ∀ b : V, T'.dist a b ≤ T.dist x y := by
    intro a ha b
    by_cases hb : b ∈ S
    · by_cases hab : a = b
      · subst hab; simp
      · have hba : b ≠ a := Ne.symm hab
        have hvb_ne : v ≠ b := by rintro rfl; exact hvS hb
        have h2 : T'.dist a b = 2 := by
          rw [dist_eq_one_add_of_unique_adj hT'.connected (hleaf' a ha) hba,
            T'.dist_comm (u := v) (v := b),
            dist_eq_one_add_of_unique_adj hT'.connected (hleaf' b hb) hvb_ne,
            T'.dist_self]
        omega
    · by_cases hbu : b = u
      · rw [hbu]
        have hua : u ≠ a := fun h ↦ huS (h ▸ ha)
        have hvu : T'.dist v u = 1 := by
          rw [reattachLeaves_dist_outside hT hvS hleaf hvS huS,
            T.dist_eq_one_iff_adj.mpr huv.symm]
        have h2 : T'.dist a u = 2 := by
          rw [dist_eq_one_add_of_unique_adj hT'.connected (hleaf' a ha) hua, hvu]
        omega
      · have hba : b ≠ a := fun h ↦ hb (h ▸ ha)
        have h1 : T.dist a b = 2 + T.dist v b := by
          rw [dist_eq_one_add_of_unique_adj hT.connected (hleaf a ha) hba,
            dist_u_outside_eq_one_add hT huv huS hleaf hu_nb hb hbu]
          omega
        have h2 : T'.dist a b = 1 + T.dist v b := by
          rw [dist_eq_one_add_of_unique_adj hT'.connected (hleaf' a ha) hba,
            reattachLeaves_dist_outside hT hvS hleaf hvS hb]
        have h3 : T.dist a b ≤ T.dist x y := hxy a b
        omega
  have hxy' : ∀ a b : V, T'.dist a b ≤ T'.dist x y := by
    intro a b
    rw [hT'_xy]
    by_cases ha : a ∈ S
    · exact hxy'_in a ha b
    · by_cases hb : b ∈ S
      · rw [T'.dist_comm (u := a) (v := b)]
        exact hxy'_in b hb a
      · rw [reattachLeaves_dist_outside hT hvS hleaf ha hb]
        exact hxy a b
  have hecc_out : ∀ w ∉ S, (T'.eccent w).toNat = (T.eccent w).toNat := by
    intro w hw
    rw [toNat_eccent_eq_max_dist_of_diam hT' hxy' w,
      toNat_eccent_eq_max_dist_of_diam hT hxy w,
      reattachLeaves_dist_outside hT hvS hleaf hw hxS,
      reattachLeaves_dist_outside hT hvS hleaf hw hyS]
  have hecc_in : ∀ j ∈ S, (T.eccent j).toNat = (T'.eccent j).toNat + 1 := by
    intro j hj
    have hjx : x ≠ j := fun h ↦ hxS (h ▸ hj)
    have hjy : y ≠ j := fun h ↦ hyS (h ▸ hj)
    have hdx : T.dist j x = T'.dist j x + 1 := by
      rw [dist_eq_one_add_of_unique_adj hT.connected (hleaf j hj) hjx,
        dist_u_outside_eq_one_add hT huv huS hleaf hu_nb hxS hxu,
        dist_eq_one_add_of_unique_adj hT'.connected (hleaf' j hj) hjx,
        reattachLeaves_dist_outside hT hvS hleaf hvS hxS]
      omega
    have hdy : T.dist j y = T'.dist j y + 1 := by
      rw [dist_eq_one_add_of_unique_adj hT.connected (hleaf j hj) hjy,
        dist_u_outside_eq_one_add hT huv huS hleaf hu_nb hyS hyu,
        dist_eq_one_add_of_unique_adj hT'.connected (hleaf' j hj) hjy,
        reattachLeaves_dist_outside hT hvS hleaf hvS hyS]
      omega
    rw [toNat_eccent_eq_max_dist_of_diam hT hxy j,
      toNat_eccent_eq_max_dist_of_diam hT' hxy' j, hdx, hdy]
    omega
  rw [totalEccentricity_def, totalEccentricity_def,
    ← Finset.sum_add_sum_compl S (fun w ↦ (T.eccent w).toNat),
    ← Finset.sum_add_sum_compl S (fun w ↦ (T'.eccent w).toNat)]
  have hout_eq : ∑ w ∈ Sᶜ, (T.eccent w).toNat = ∑ w ∈ Sᶜ, (T'.eccent w).toNat :=
    Finset.sum_congr rfl fun w hw ↦ (hecc_out w (Finset.mem_compl.mp hw)).symm
  have hin_eq : ∑ j ∈ S, (T.eccent j).toNat = (∑ j ∈ S, (T'.eccent j).toNat) + S.card := by
    calc
      ∑ j ∈ S, (T.eccent j).toNat = ∑ j ∈ S, ((T'.eccent j).toNat + 1) :=
        Finset.sum_congr rfl fun j hj ↦ hecc_in j hj
      _ = (∑ j ∈ S, (T'.eccent j).toNat) + S.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  omega

/-! ### 4. Strictly Decreasing Caterpillar Reduction and Main Theorem -/

private lemma exists_tree_step_of_not_isCaterpillar {V : Type*} [Fintype V] [Nonempty V]
    {T : SimpleGraph V} (hT : T.IsTree) (hcat : ¬ T.IsCaterpillar) :
    ∃ T' : SimpleGraph V, T'.IsTree ∧
      T'.wienerIndex < T.wienerIndex ∧
      (T'.wienerIndex : ℤ) - T'.totalEccentricity <
        (T.wienerIndex : ℤ) - T.totalEccentricity := by
  classical
  obtain ⟨⟨x, y⟩, -, hxy_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (V × V)) (fun p ↦ T.dist p.1 p.2)
      Finset.univ_nonempty
  have hxy : ∀ a b : V, T.dist a b ≤ T.dist x y :=
    fun a b ↦ hxy_max (a, b) (Finset.mem_univ _)
  let P := hT.uniquePath x y
  have hP_nonempty : P.support.toFinset.Nonempty :=
    ⟨x, List.mem_toFinset.mpr (Walk.start_mem_support P)⟩
  let dP : V → ℕ := fun w ↦ (P.support.toFinset.image (T.dist w)).min' (hP_nonempty.image _)
  have hdP_le : ∀ w : V, ∀ p ∈ P.support, dP w ≤ T.dist w p := by
    intro w p hp
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨p, List.mem_toFinset.mpr hp, rfl⟩)
  have hdP_exists : ∀ w : V, ∃ p ∈ P.support, T.dist w p = dP w := by
    intro w
    obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hP_nonempty.image (T.dist w)))
    exact ⟨p, List.mem_toFinset.mp hp, hpeq⟩
  have hex_far : ∃ q : V, 2 ≤ dP q := by
    by_contra! hall
    refine hcat ((isCaterpillar_iff_exists_path_dist_le_one T).mpr
      ⟨hT, x, y, P, hT.uniquePath_isPath x y, fun w ↦ ?_⟩)
    obtain ⟨p, hp, hpeq⟩ := hdP_exists w
    have hle : dP w ≤ 1 := Nat.lt_succ_iff.mp (hall w)
    exact ⟨p, hp, by omega⟩
  let B : Finset V := Finset.univ.filter fun w ↦
    w ∉ P.support ∧ ∃ a b : V, a ≠ b ∧ T.Adj w a ∧ T.Adj w b
  have hB_nonempty : B.Nonempty := by
    obtain ⟨q, hq⟩ := hex_far
    obtain ⟨z_q, hz_q_supp, _, _, _, hz_q_dist⟩ := exists_tree_gate hT q x y
    have hqz_ge : 2 ≤ T.dist q z_q := le_trans hq (hdP_le q z_q hz_q_supp)
    have hqz_ne : q ≠ z_q := by
      rintro rfl
      simp at hqz_ge
    let u₀ := hT.treeParent z_q q
    have hchild_q : hT.IsChild z_q u₀ q := hT.isChild_treeParent hqz_ne
    have hadj_u₀q : T.Adj u₀ q := hchild_q.adj
    have hdist_u₀ : T.dist z_q q = T.dist z_q u₀ + 1 :=
      ((hT.isChild_iff_adj_and_dist_eq).mp hchild_q).2
    have hu₀_not_P : u₀ ∉ P.support := by
      intro hu₀P
      have hqp : T.dist q u₀ = T.dist q z_q + T.dist z_q u₀ := hz_q_dist u₀ hu₀P
      have hqu₀ : T.dist q u₀ = 1 := T.dist_eq_one_iff_adj.mpr hadj_u₀q.symm
      omega
    have hu₀z_ne : u₀ ≠ z_q := fun h ↦ hu₀_not_P (h ▸ hz_q_supp)
    let v₀ := hT.treeParent z_q u₀
    have hchild_u₀ : hT.IsChild z_q v₀ u₀ := hT.isChild_treeParent hu₀z_ne
    have hadj_v₀u₀ : T.Adj v₀ u₀ := hchild_u₀.adj
    have hdist_v₀ : T.dist z_q u₀ = T.dist z_q v₀ + 1 :=
      ((hT.isChild_iff_adj_and_dist_eq).mp hchild_u₀).2
    have hqv₀ : q ≠ v₀ := by
      intro h
      rw [← h] at hdist_v₀
      omega
    exact ⟨u₀, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hu₀_not_P, q, v₀, hqv₀, hadj_u₀q, hadj_v₀u₀.symm⟩⟩
  obtain ⟨u, huB, hu_max⟩ := Finset.exists_max_image B dP hB_nonempty
  obtain ⟨-, hu_not_P, a₀, b₀, hab₀, hadj_a₀, hadj_b₀⟩ := Finset.mem_filter.mp huB
  obtain ⟨z, hz_supp, _, _, _, hz_gate⟩ := exists_tree_gate hT u x y
  have hdP_u : dP u = T.dist u z := by
    apply le_antisymm (hdP_le u z hz_supp)
    obtain ⟨p, hp, hpeq⟩ := hdP_exists u
    rw [← hpeq, hz_gate p hp]
    omega
  have huz_ne : u ≠ z := fun h ↦ hu_not_P (h ▸ hz_supp)
  have hℓ_pos : 1 ≤ T.dist u z := by
    have h := hT.vertexLength_pos_of_ne huz_ne
    rwa [vertexLength_def, T.dist_comm (u := z) (v := u)] at h
  let v := hT.treeParent z u
  have hchild_vu : hT.IsChild z v u := hT.isChild_treeParent huz_ne
  have huv : T.Adj u v := hchild_vu.adj.symm
  have hdist_zu : T.dist z u = T.dist z v + 1 :=
    ((hT.isChild_iff_adj_and_dist_eq).mp hchild_vu).2
  let S : Finset V := Finset.univ.filter fun w ↦ T.Adj u w ∧ w ≠ v
  have huS : u ∉ S := by simp [S]
  have hvS : v ∉ S := by simp [S]
  have hu_nb : ∀ w : V, T.Adj u w ↔ w = v ∨ w ∈ S := by
    intro w
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hw ↦ if hwv : w = v then Or.inl hwv else Or.inr ⟨hw, hwv⟩,
      fun h ↦ h.elim (fun h' ↦ h' ▸ huv) And.left⟩
  have hS_nonempty : S.Nonempty := by
    by_cases ha : a₀ = v
    · exact ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_b₀, ha ▸ hab₀.symm⟩⟩
    · exact ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_a₀, ha⟩⟩
  have hS_step_P : ∀ j ∈ S, ∀ p ∈ P.support, T.dist p j = T.dist p u + 1 := by
    intro j hj p hp
    obtain ⟨-, hadj_uj, hjv⟩ := Finset.mem_filter.mp hj
    have hpv_child : hT.IsChild p v u := by
      rw [hT.isChild_iff_adj_and_dist_eq]
      refine ⟨huv.symm, ?_⟩
      have hpu : T.dist u p = T.dist u z + T.dist z p := hz_gate p hp
      have tri₁ : T.dist p u ≤ T.dist p v + T.dist v u := hT.connected.dist_triangle
      have tri₂ : T.dist p v ≤ T.dist p z + T.dist z v := hT.connected.dist_triangle
      have hvu_one : T.dist v u = 1 := T.dist_eq_one_iff_adj.mpr huv.symm
      rw [T.dist_comm (u := u) (v := p), T.dist_comm (u := u) (v := z),
        T.dist_comm (u := z) (v := p)] at hpu
      omega
    rcases (hT.adj_iff_isChild_or_isChild (o := p)).mp hadj_uj with hchild_uj | hchild_ju
    · exact ((hT.isChild_iff_adj_and_dist_eq).mp hchild_uj).2
    · exact absurd (hchild_ju.unique_parent hpv_child) hjv
  have hS_not_P : ∀ j ∈ S, j ∉ P.support := by
    intro j hj hjP
    have h := hS_step_P j hj j hjP
    simp at h
  have hdP_S : ∀ j ∈ S, dP j = dP u + 1 := by
    intro j hj
    apply le_antisymm
    · have h := hdP_le j z hz_supp
      rw [T.dist_comm (u := j) (v := z), hS_step_P j hj z hz_supp,
        T.dist_comm (u := z) (v := u), ← hdP_u] at h
      exact h
    · obtain ⟨p, hp, hpeq⟩ := hdP_exists j
      have hup := hdP_le u p hp
      rw [T.dist_comm (u := j) (v := p), hS_step_P j hj p hp,
        T.dist_comm (u := p) (v := u)] at hpeq
      omega
  have hleaf : ∀ j ∈ S, ∀ w : V, T.Adj j w ↔ w = u := by
    intro j hj w
    obtain ⟨-, hadj_uj, _⟩ := Finset.mem_filter.mp hj
    refine ⟨fun hadj_jw ↦ ?_, fun h ↦ h ▸ hadj_uj.symm⟩
    by_contra hwu
    have hjB : j ∈ B := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hS_not_P j hj, u, w, Ne.symm hwu, hadj_uj.symm, hadj_jw⟩
    have hle := hu_max j hjB
    have heq := hdP_S j hj
    omega
  obtain ⟨j₀, hj₀S⟩ : S.Nonempty := hS_nonempty
  have hxy_split : T.dist x z + T.dist z y = T.dist x y :=
    hT.dist_add_dist_eq_of_mem_uniquePath_support hz_supp
  have hdz_x : T.dist u z + 1 ≤ T.dist x z := by
    have hyj₀ : T.dist y j₀ = T.dist y u + 1 :=
      hS_step_P j₀ hj₀S y (Walk.end_mem_support P)
    have huy : T.dist u y = T.dist u z + T.dist z y :=
      hz_gate y (Walk.end_mem_support P)
    have hdiam_yj₀ : T.dist y j₀ ≤ T.dist x y := hxy y j₀
    rw [T.dist_comm (u := y) (v := u)] at hyj₀
    omega
  have hdz_y : T.dist u z + 1 ≤ T.dist z y := by
    have hxj₀ : T.dist x j₀ = T.dist x u + 1 :=
      hS_step_P j₀ hj₀S x (Walk.start_mem_support P)
    have hux : T.dist u x = T.dist u z + T.dist z x :=
      hz_gate x (Walk.start_mem_support P)
    have hdiam_xj₀ : T.dist x j₀ ≤ T.dist x y := hxy x j₀
    rw [T.dist_comm (u := x) (v := u)] at hxj₀
    rw [T.dist_comm (u := z) (v := x)] at hux
    omega
  have hdiam_ge_four : 4 ≤ T.dist x y := by omega
  have hcard_P : T.dist x y + 1 ≤ P.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup (hT.uniquePath_isPath x y).support_nodup,
      Walk.length_support, hT.uniquePath_length_eq_dist]
  have hdisj_PS : Disjoint P.support.toFinset S := by
    rw [Finset.disjoint_left]
    exact fun p hp hpS ↦ hS_not_P p hpS (List.mem_toFinset.mp hp)
  have hu_not_PS : u ∉ P.support.toFinset ∪ S := by simp [hu_not_P, huS]
  have hn_ge : S.card + 6 ≤ Fintype.card V := by
    have hcard_le := Finset.card_le_card (Finset.subset_univ (insert u (P.support.toFinset ∪ S)))
    rw [Finset.card_univ, Finset.card_insert_of_notMem hu_not_PS,
      Finset.card_union_of_disjoint hdisj_PS] at hcard_le
    omega
  let T' := reattachLeaves T u v S
  have hT' : T'.IsTree := reattachLeaves_isTree hT hvS hleaf
  have hxS : x ∉ S := fun hxS ↦ hS_not_P x hxS (Walk.start_mem_support P)
  have hyS : y ∉ S := fun hyS ↦ hS_not_P y hyS (Walk.end_mem_support P)
  have hxu : x ≠ u := fun h ↦ hu_not_P (h ▸ Walk.start_mem_support P)
  have hyu : y ≠ u := fun h ↦ hu_not_P (h ▸ Walk.end_mem_support P)
  have hecc_eq : T.totalEccentricity = T'.totalEccentricity + S.card :=
    reattachLeaves_totalEccentricity_eq hT hxy (by omega) huv huS hvS hxS hyS hxu hyu hleaf hu_nb
  have hW_diff : (T.wienerIndex : ℤ) - (T'.wienerIndex : ℤ) =
      (S.card : ℤ) * ((Fintype.card V : ℤ) - (S.card : ℤ) - 2) :=
    reattachLeaves_wienerIndex_diff hT huv huS hvS hleaf hu_nb
  have hs_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨j₀, hj₀S⟩
  have hfactor_gt : (1 : ℤ) < (Fintype.card V : ℤ) - (S.card : ℤ) - 2 := by omega
  have hprod_gt : (S.card : ℤ) < (S.card : ℤ) * ((Fintype.card V : ℤ) - (S.card : ℤ) - 2) := by
    nlinarith
  refine ⟨T', hT', ?_, ?_⟩
  · omega
  · omega

private lemma exists_isCaterpillar_le_of_isTree_aux {V : Type*} [Fintype V] [Nonempty V] :
    ∀ (k : ℕ) (T : SimpleGraph V), T.IsTree → T.wienerIndex ≤ k →
      ∃ T₀ : SimpleGraph V, T₀.IsCaterpillar ∧
        (T₀.wienerIndex : ℤ) - T₀.totalEccentricity ≤
          (T.wienerIndex : ℤ) - T.totalEccentricity
  | k, T, hT, hk => by
    by_cases hcat : T.IsCaterpillar
    · exact ⟨T, hcat, le_rfl⟩
    · obtain ⟨T', hT', hW, hdiff⟩ := exists_tree_step_of_not_isCaterpillar hT hcat
      match k with
      | 0 => omega
      | k' + 1 =>
        obtain ⟨T₀, hcat₀, hle₀⟩ :=
          exists_isCaterpillar_le_of_isTree_aux k' T' hT' (by omega)
        exact ⟨T₀, hcat₀, le_trans hle₀ (le_of_lt hdiff)⟩

private lemma totalEccentricity_le_card_sq {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    T.totalEccentricity ≤ Fintype.card V * Fintype.card V := by
  classical
  rw [totalEccentricity_def]
  calc
    ∑ u : V, (T.eccent u).toNat ≤ ∑ _u : V, Fintype.card V := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      obtain ⟨v, hv⟩ := hT.connected.exists_dist_eq_toNat_eccent u
      rw [← hv, ← hT.uniquePath_length_eq_dist]
      have hnodup := (hT.uniquePath_isPath u v).support_nodup
      have hcard : (hT.uniquePath u v).support.toFinset.card ≤ Fintype.card V :=
        Finset.card_le_univ _
      rw [List.toFinset_card_of_nodup hnodup, Walk.length_support] at hcard
      omega
    _ = Fintype.card V * Fintype.card V := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Over any nonempty finite vertex type `V`, the minimum of
`(T.wienerIndex : ℤ) - T.totalEccentricity` over all trees `T` on `V` is achieved on a caterpillar.
-/
theorem exists_isCaterpillar_minimizing_wienerIndex_sub_totalEccentricity_univ
    {V : Type*} [Fintype V] [Nonempty V] :
    ∃ T₀ : SimpleGraph V, T₀.IsCaterpillar ∧
      ∀ T : SimpleGraph V, T.IsTree →
        (T₀.wienerIndex : ℤ) - T₀.totalEccentricity ≤
          (T.wienerIndex : ℤ) - T.totalEccentricity := by
  classical
  let n := Fintype.card V
  have hn : n ≠ 0 := Fintype.card_ne_zero
  let eV : V ≃ Fin n := Fintype.equivFin V
  let C₀ : SimpleGraph V := SimpleGraph.comap eV (pathGraph n)
  have hIso : C₀ ≃g pathGraph n := ⟨eV, Iff.rfl⟩
  have hC₀ : C₀.IsCaterpillar := hIso.isCaterpillar_iff.mpr (isCaterpillar_pathGraph hn)
  let P : ℤ → Prop := fun z ↦
    ∃ C : SimpleGraph V, C.IsCaterpillar ∧ (C.wienerIndex : ℤ) - C.totalEccentricity = z
  have hbdd : ∃ b : ℤ, ∀ z : ℤ, P z → b ≤ z := by
    refine ⟨-((n * n : ℕ) : ℤ), ?_⟩
    rintro z ⟨C, hcatC, rfl⟩
    have hle : C.totalEccentricity ≤ n * n := totalEccentricity_le_card_sq hcatC.isTree
    omega
  have hex : ∃ z : ℤ, P z := ⟨(C₀.wienerIndex : ℤ) - C₀.totalEccentricity, C₀, hC₀, rfl⟩
  obtain ⟨z₀, ⟨T₀, hcat₀, rfl⟩, hmin₀⟩ := Int.exists_least_of_bdd hbdd hex
  refine ⟨T₀, hcat₀, fun T hT ↦ ?_⟩
  obtain ⟨C, hcatC, hleC⟩ := exists_isCaterpillar_le_of_isTree_aux T.wienerIndex T hT le_rfl
  exact le_trans (hmin₀ _ ⟨C, hcatC, rfl⟩) hleC

/-- For every positive integer `n`, the minimum of `(T.wienerIndex : ℤ) - T.totalEccentricity`
over all trees `T` on `Fin n` is achieved on a caterpillar. -/
theorem exists_isCaterpillar_minimizing_wienerIndex_sub_totalEccentricity
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ T₀ : SimpleGraph (Fin n), T₀.IsCaterpillar ∧
      ∀ T : SimpleGraph (Fin n), T.IsTree →
        (T₀.wienerIndex : ℤ) - T₀.totalEccentricity ≤
          (T.wienerIndex : ℤ) - T.totalEccentricity := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact exists_isCaterpillar_minimizing_wienerIndex_sub_totalEccentricity_univ

end Papers.arxiv_2103_02307
