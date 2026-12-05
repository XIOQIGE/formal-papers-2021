module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard C. Tillquist, Rafael M. Frongillo,
   and Manuel E. Lladser, "Truncated Metric Dimension for Finite Graphs", arXiv:2106.14314 (v1),
   https://arxiv.org/abs/2106.14314. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14314.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian

/-!
# Truncated Metric Dimension: Matrix Formulation, Paths, and Graph Joins

This module extends `Papers.arxiv_2106_14314.Defs` with the remaining Section 2 preliminaries
from Richard C. Tillquist, Rafael M. Frongillo, and Manuel E. Lladser, *Truncated Metric
Dimension for Finite Graphs* (`arXiv:2106.14314v1`), together with reusable path-characterization
and graph-join infrastructure needed in later sections:

1. **Matrix truncated metric dimension**: `Papers.arxiv_2106_14314.matrixTruncated`,
   `Papers.arxiv_2106_14314.IsMatrixTruncatedResolving`,
   `Papers.arxiv_2106_14314.matrixTruncatedMetricDim`
   ($\beta_k(\mathbf{M}) \in \mathbb{N}_\infty$, equalling $\top$ when rows are identical on a
   nontrivial index type), and the identity $\beta_k(\mathbf{D}) = \beta_k(G)$ for the canonical
   distance matrix `G.distanceMatrix ℝ` (`SimpleGraph.distanceMatrix`).
2. **Traditional metric dimension $1$ characterization**: exact distances in `pathGraph n`,
   predecessor neighbor existence (`Papers.arxiv_2106_14314.exists_adj_dist_pred`), and the
   Chartrand et al. theorem $\beta(G) = 1 \iff G \cong P_n$
   (`Papers.arxiv_2106_14314.nonemptyMetricDim_eq_one_iff_nonempty_iso_pathGraph`).
3. **Graph join**: connectedness and diameter bound $\mathrm{diam}(G + H) \le 2$ on the canonical
   graph join `SimpleGraph.join` (`G.join H`).

## Main declarations

* `Papers.arxiv_2106_14314.matrixTruncated`,
  `Papers.arxiv_2106_14314.IsMatrixTruncatedResolving`,
  `Papers.arxiv_2106_14314.matrixTruncatedMetricDim`,
  `Papers.arxiv_2106_14314.matrixTruncatedMetricDim_eq_top_of_all_rows_eq`,
  `Papers.arxiv_2106_14314.isMatrixTruncatedResolving_distanceMatrix_iff`,
  `Papers.arxiv_2106_14314.matrixTruncatedMetricDim_distanceMatrix_eq`.
* `Papers.arxiv_2106_14314.dist_pathGraph`, `Papers.arxiv_2106_14314.dist_pathGraph_of_le`,
  `Papers.arxiv_2106_14314.exists_adj_dist_pred`,
  `Papers.arxiv_2106_14314.nonemptyMetricDim_eq_one_iff_nonempty_iso_pathGraph`.
* `Papers.arxiv_2106_14314.connected_join`, `Papers.arxiv_2106_14314.dist_join_le_two`,
  `Papers.arxiv_2106_14314.diam_join_le_two`.

## Source correspondence

* `arxiv.tex` (`arXiv:2106.14314v1`):
  * Section 2 Definitions 2.3–2.4 & $\beta_k(G) = \beta_k(\mathbf{D})$:
    `Papers.arxiv_2106_14314.matrixTruncated`,
    `Papers.arxiv_2106_14314.IsMatrixTruncatedResolving`,
    `Papers.arxiv_2106_14314.matrixTruncatedMetricDim`,
    `SimpleGraph.distanceMatrix`,
    `Papers.arxiv_2106_14314.isMatrixTruncatedResolving_distanceMatrix_iff`,
    `Papers.arxiv_2106_14314.matrixTruncatedMetricDim_distanceMatrix_eq`,
    `Papers.arxiv_2106_14314.matrixTruncatedMetricDim_eq_top_of_all_rows_eq`.
  * Section 2–3 Chartrand et al. characterization of $\beta(G) = 1$:
    `Papers.arxiv_2106_14314.nonemptyMetricDim_eq_one_iff_nonempty_iso_pathGraph`.
  * Graph join infrastructure on `SimpleGraph.join`: `Papers.arxiv_2106_14314.connected_join`,
    `Papers.arxiv_2106_14314.dist_join_le_two`, `Papers.arxiv_2106_14314.diam_join_le_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_14314

open SimpleGraph

/-! ### Matrix Truncated Metric Dimension -/

section MatrixTruncated

/-- The $k$-truncated matrix $\mathbf{M}_k$ with entries $\min\{\mathbf{M}(a, b), k + 1\}$. -/
def matrixTruncated {α β : Type*} (M : Matrix α β ℝ) (k : ℕ) : Matrix α β ℝ :=
  Matrix.of fun i j ↦ min (M i j) ((k + 1 : ℕ) : ℝ)

/-- Definitional expansion of `Papers.arxiv_2106_14314.matrixTruncated`. -/
theorem matrixTruncated_def {α β : Type*} (M : Matrix α β ℝ) (k : ℕ) :
    matrixTruncated M k = Matrix.of fun i j ↦ min (M i j) ((k + 1 : ℕ) : ℝ) := by rfl

@[simp, grind =] theorem matrixTruncated_apply {α β : Type*} (M : Matrix α β ℝ)
    (k : ℕ) (i : α) (j : β) :
    matrixTruncated M k i j = min (M i j) ((k + 1 : ℕ) : ℝ) := by rfl

/-- A nonempty column subset `R : Set β` is a *$k$-truncated resolving set* on a real
`α × β` matrix `M` if every pair of distinct rows `u ≠ v` differs in some column `r ∈ R`
of `matrixTruncated M k`. -/
def IsMatrixTruncatedResolving {α β : Type*} (M : Matrix α β ℝ) (k : ℕ)
    (R : Set β) : Prop :=
  R.Nonempty ∧ ∀ ⦃u v : α⦄, u ≠ v → ∃ r ∈ R, matrixTruncated M k u r ≠ matrixTruncated M k v r

/-- Definitional expansion of `Papers.arxiv_2106_14314.IsMatrixTruncatedResolving`. -/
theorem isMatrixTruncatedResolving_def {α β : Type*} (M : Matrix α β ℝ) (k : ℕ)
    (R : Set β) :
    IsMatrixTruncatedResolving M k R ↔
      R.Nonempty ∧
        ∀ ⦃u v : α⦄, u ≠ v → ∃ r ∈ R, matrixTruncated M k u r ≠ matrixTruncated M k v r := by
  rfl

/-- The *$k$-truncated metric dimension* $\beta_k(\mathbf{M}) \in \mathbb{N}_\infty$ of a real
`α × β` matrix `M`, taking the value `⊤` ($+\infty$) when no resolving set exists (in
particular, whenever `α` is nontrivial and all rows of `M` coincide). -/
noncomputable def matrixTruncatedMetricDim {α β : Type*} (M : Matrix α β ℝ) (k : ℕ) : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ R : Finset β, IsMatrixTruncatedResolving M k (R : Set β) ∧
    (R.card : ℕ∞) = d}

/-- Definitional expansion of `Papers.arxiv_2106_14314.matrixTruncatedMetricDim`. -/
theorem matrixTruncatedMetricDim_def {α β : Type*} (M : Matrix α β ℝ) (k : ℕ) :
    matrixTruncatedMetricDim M k =
      sInf {d : ℕ∞ | ∃ R : Finset β, IsMatrixTruncatedResolving M k (R : Set β) ∧
        (R.card : ℕ∞) = d} := by rfl

/-- If `α` is nontrivial and all rows of `M` are equal, then `matrixTruncatedMetricDim M k = ⊤`.
-/
theorem matrixTruncatedMetricDim_eq_top_of_all_rows_eq {α β : Type*} [Nontrivial α]
    {M : Matrix α β ℝ} (hrows : ∀ u v : α, ∀ j : β, M u j = M v j) (k : ℕ) :
    matrixTruncatedMetricDim M k = ⊤ := by
  rw [matrixTruncatedMetricDim_def]
  have hempty : {d : ℕ∞ | ∃ R : Finset β, IsMatrixTruncatedResolving M k (R : Set β) ∧
      (R.card : ℕ∞) = d} = ∅ := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro R hR _
    obtain ⟨u, v, huv⟩ := exists_pair_ne α
    obtain ⟨r, _, hne⟩ := hR.2 huv
    exact hne (by simp [matrixTruncated_apply, hrows u v r])
  rw [hempty, sInf_empty]

/-- On a connected graph, $k$-truncated resolving sets of `G` coincide with
$k$-truncated resolving sets of its distance matrix `G.distanceMatrix ℝ`. -/
theorem isMatrixTruncatedResolving_distanceMatrix_iff {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (k : ℕ) (R : Set V) :
    IsMatrixTruncatedResolving (G.distanceMatrix ℝ) k R ↔ IsTruncatedResolving G k R := by
  rw [isMatrixTruncatedResolving_def, isTruncatedResolving_iff_exists_dist hconn]
  refine and_congr_right fun _ ↦ forall₃_congr fun u v _ ↦ exists_congr fun r ↦
    and_congr_right fun _ ↦ ?_
  simp only [matrixTruncated_apply, SimpleGraph.distanceMatrix_apply, truncatedDist_def]
  rw [← Nat.cast_min (α := ℝ), ← Nat.cast_min (α := ℝ), Nat.cast_injective.ne_iff]

/-- For any finite connected graph `G`, $\beta_k(\mathbf{D}) = \beta_k(G)$. -/
theorem matrixTruncatedMetricDim_distanceMatrix_eq {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (k : ℕ) :
    matrixTruncatedMetricDim (G.distanceMatrix ℝ) k = (truncatedMetricDim G k : ℕ∞) := by
  have : Nonempty V := hconn.nonempty
  apply le_antisymm
  · obtain ⟨R, hcard, hR⟩ := exists_finset_card_eq_truncatedMetricDim G k
    rw [matrixTruncatedMetricDim_def]
    exact sInf_le ⟨R, (isMatrixTruncatedResolving_distanceMatrix_iff hconn k _).mpr hR,
      by rw [hcard]⟩
  · rw [matrixTruncatedMetricDim_def]
    refine le_sInf ?_
    rintro d ⟨R, hR, rfl⟩
    exact Nat.cast_le.mpr (truncatedMetricDim_le_of_isTruncatedResolving
      ((isMatrixTruncatedResolving_distanceMatrix_iff hconn k _).mp hR))

end MatrixTruncated

/-! ### Path Distances and Characterization of Traditional Metric Dimension $1$ -/

section PathMetricDim

variable {V : Type*}

/-- Exact shortest-path distance in `pathGraph n`: `(u.val - v.val) + (v.val - u.val)` (the
absolute difference of coordinates in `ℕ`). -/
theorem dist_pathGraph (n : ℕ) (u v : Fin n) :
    (pathGraph n).dist u v = (u.val - v.val) + (v.val - u.val) := by
  apply le_antisymm
  · suffices h : ∀ d : ℕ, ∀ a b : Fin n, a.val + d = b.val → (pathGraph n).dist a b ≤ d by
      rcases le_total u.val v.val with huv | hvu
      · have h1 : (u.val - v.val) + (v.val - u.val) = v.val - u.val := by omega
        rw [h1]
        exact h (v.val - u.val) u v (by omega)
      · have h1 : (u.val - v.val) + (v.val - u.val) = u.val - v.val := by omega
        rw [dist_comm, h1]
        exact h (u.val - v.val) v u (by omega)
    intro d
    induction d with
    | zero =>
      intro a b hab
      have : a = b := Fin.ext (by omega)
      subst this; simp
    | succ d ih =>
      intro a b hab
      let c : Fin n := ⟨a.val + 1, by omega⟩
      have hadj : (pathGraph n).Adj a c := by simp [pathGraph_adj, c]
      have h1 : (pathGraph n).dist a c = 1 := dist_eq_one_iff_adj.mpr hadj
      have h2 : (pathGraph n).dist c b ≤ d := ih c b (by simp [c]; omega)
      calc (pathGraph n).dist a b
          ≤ (pathGraph n).dist a c + (pathGraph n).dist c b :=
            (preconnected_pathGraph n a c).dist_triangle_left b
        _ ≤ 1 + d := by omega
        _ = d + 1 := by omega
  · obtain ⟨p, hp⟩ := (preconnected_pathGraph n u v).exists_walk_length_eq_dist
    rw [← hp]
    clear hp
    induction p with
    | nil => simp
    | @cons a b c hadj q ih =>
      rw [Walk.length_cons]
      rw [pathGraph_adj] at hadj
      omega

/-- Exact shortest-path distance in `pathGraph n` when `u.val ≤ v.val`. -/
theorem dist_pathGraph_of_le {n : ℕ} {u v : Fin n} (h : u.val ≤ v.val) :
    (pathGraph n).dist u v = v.val - u.val := by
  rw [dist_pathGraph]
  omega

/-- On a connected graph, for every vertex `v` at distance `d + 1` from `r`, there exists a
neighbor `w` of `v` at distance `d` from `r`. -/
theorem exists_adj_dist_pred {G : SimpleGraph V} (hconn : G.Connected) {r v : V} {d : ℕ}
    (hdist : G.dist r v = d + 1) : ∃ w : V, G.Adj w v ∧ G.dist r w = d := by
  obtain ⟨p, hp⟩ := (hconn r v).exists_walk_length_eq_dist
  rw [hdist] at hp
  have hrev : p.reverse.length = d + 1 := by simp [hp]
  generalize hq : p.reverse = q at hrev
  cases q with
  | nil => simp at hrev
  | @cons _ w _ hadj q' =>
    rw [Walk.length_cons] at hrev
    have hqlen : q'.reverse.length = d := by rw [Walk.length_reverse]; omega
    have hle : G.dist r w ≤ d := hqlen ▸ dist_le q'.reverse
    have htri : G.dist r v ≤ G.dist r w + 1 := by
      calc G.dist r v ≤ G.dist r w + G.dist w v := hconn.dist_triangle
        _ = G.dist r w + 1 := by rw [dist_eq_one_iff_adj.mpr hadj.symm]
    exact ⟨w, hadj.symm, by omega⟩

/-- **Chartrand et al. (2000), Theorem 2**: a finite connected graph $G$ has traditional
(nonempty-resolving-set) metric dimension $1$ if and only if $G$ is isomorphic to the path graph
$P_{|V|}$. -/
theorem nonemptyMetricDim_eq_one_iff_nonempty_iso_pathGraph [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    nonemptyMetricDim G = 1 ↔ Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  have : Nonempty V := hconn.nonempty
  constructor
  · intro hdim
    obtain ⟨R, hcard, -, hR⟩ := exists_finset_card_eq_nonemptyMetricDim G
    rw [hdim] at hcard
    obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hcard
    have hinj : Function.Injective (G.dist r) := by
      intro u v huv
      rw [isMetricGenerator_iff] at hR
      apply hR
      intro x hx
      have hxr : x = r := by simpa using hx
      subst hxr
      rw [← (hconn x u).coe_dist_eq_edist, ← (hconn x v).coe_dist_eq_edist, huv]
    have hdown : ∀ d : ℕ, (∃ v : V, G.dist r v = d + 1) → ∃ w : V, G.dist r w = d := by
      rintro d ⟨v, hv⟩
      obtain ⟨w, -, hw⟩ := exists_adj_dist_pred hconn hv
      exact ⟨w, hw⟩
    have hdown_le : ∀ d₁ d₂ : ℕ, d₁ ≤ d₂ → (∃ v : V, G.dist r v = d₂) →
        ∃ w : V, G.dist r w = d₁ := by
      intro d₁ d₂ hle h₂
      induction hle with
      | refl => exact h₂
      | @step m _ ih => exact ih (hdown m h₂)
    have hlt : ∀ v : V, G.dist r v < Fintype.card V := by
      intro v
      by_contra hge
      push Not at hge
      have hsub : Finset.range (Fintype.card V + 1) ⊆ Finset.univ.image (G.dist r) := by
        intro d hd
        rw [Finset.mem_range] at hd
        rw [Finset.mem_image]
        obtain ⟨w, hw⟩ := hdown_le d (G.dist r v) (by omega) ⟨v, rfl⟩
        exact ⟨w, Finset.mem_univ w, hw⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_range, Finset.card_image_of_injective _ hinj, Finset.card_univ] at hc
      omega
    let f : V → Fin (Fintype.card V) := fun v ↦ ⟨G.dist r v, hlt v⟩
    have hfinj : Function.Injective f := fun u v huv ↦ hinj (congrArg Fin.val huv)
    let hfEquiv : V ≃ Fin (Fintype.card V) := Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp⟩)
    refine ⟨⟨hfEquiv, ?_⟩⟩
    intro u v
    have hval : ∀ x : V, (hfEquiv x).val = G.dist r x := fun x ↦ rfl
    rw [pathGraph_adj, hval u, hval v]
    constructor
    · intro h
      rcases h with h | h
      · obtain ⟨w, hwv, hdist⟩ := exists_adj_dist_pred hconn h.symm
        have hwu : w = u := hinj hdist
        exact hwu ▸ hwv
      · obtain ⟨w, hwu, hdist⟩ := exists_adj_dist_pred hconn h.symm
        have hwv : w = v := hinj hdist
        exact (hwv ▸ hwu).symm
    · intro hadj
      have hne : G.dist r u ≠ G.dist r v := fun h ↦ hadj.ne (hinj h)
      have h1 : G.dist r v ≤ G.dist r u + 1 := by
        calc G.dist r v ≤ G.dist r u + G.dist u v := hconn.dist_triangle
          _ = G.dist r u + 1 := by rw [dist_eq_one_iff_adj.mpr hadj]
      have h2 : G.dist r u ≤ G.dist r v + 1 := by
        calc G.dist r u ≤ G.dist r v + G.dist v u := hconn.dist_triangle
          _ = G.dist r v + 1 := by rw [dist_eq_one_iff_adj.mpr hadj.symm]
      omega
  · rintro ⟨f⟩
    rw [iso_nonemptyMetricDim_eq f]
    have hcard_pos : 0 < Fintype.card V := Fintype.card_pos
    have hpath_conn : (pathGraph (Fintype.card V)).Connected :=
      ⟨preconnected_pathGraph (Fintype.card V)⟩
    apply le_antisymm
    · let r0 : Fin (Fintype.card V) := ⟨0, hcard_pos⟩
      refine (nonemptyMetricDim_le_of_isMetricGenerator (R := {r0}) (by simp) ?_).trans_eq
        (Finset.card_singleton r0)
      rw [hpath_conn.isMetricGenerator_iff_dist]
      intro u v huv
      refine ⟨r0, by simp, ?_⟩
      rw [dist_pathGraph_of_le (Nat.zero_le _), dist_pathGraph_of_le (Nat.zero_le _)]
      simp only [r0, tsub_zero]
      exact fun h ↦ huv (Fin.ext h)
    · obtain ⟨R, hcard, hne, -⟩ :=
        exists_finset_card_eq_nonemptyMetricDim (pathGraph (Fintype.card V))
      exact hcard ▸ Finset.card_pos.mpr (Finset.coe_nonempty.mp hne)

end PathMetricDim

/-! ### Graph Join ($G + H$) -/

section GraphJoin

variable {V W : Type*}

/-- The graph join `G.join H` of two nonempty graphs is connected. -/
theorem connected_join [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).Connected := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  obtain ⟨w₀⟩ := (inferInstance : Nonempty W)
  rcases x with u | u <;> rcases y with v | v
  · exact (Adj.reachable (SimpleGraph.join_adj_inl_inr (G := G) (H := H) u w₀)).trans
      (Adj.reachable (SimpleGraph.join_adj_inr_inl (G := G) (H := H) w₀ v))
  · exact Adj.reachable (SimpleGraph.join_adj_inl_inr (G := G) (H := H) u v)
  · exact Adj.reachable (SimpleGraph.join_adj_inr_inl (G := G) (H := H) u v)
  · exact (Adj.reachable (SimpleGraph.join_adj_inr_inl (G := G) (H := H) u v₀)).trans
      (Adj.reachable (SimpleGraph.join_adj_inl_inr (G := G) (H := H) v₀ v))

/-- Every pair of vertices in the join `G.join H` of two nonempty graphs has distance at most
`2`. -/
theorem dist_join_le_two [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W)
    (x y : V ⊕ W) : (G.join H).dist x y ≤ 2 := by
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  obtain ⟨w₀⟩ := (inferInstance : Nonempty W)
  rcases x with u | u <;> rcases y with v | v
  · exact dist_le (Walk.cons (SimpleGraph.join_adj_inl_inr (G := G) (H := H) u w₀)
      (Walk.cons (SimpleGraph.join_adj_inr_inl (G := G) (H := H) w₀ v) .nil))
  · rw [dist_eq_one_iff_adj.mpr (SimpleGraph.join_adj_inl_inr (G := G) (H := H) u v)]; omega
  · rw [dist_eq_one_iff_adj.mpr (SimpleGraph.join_adj_inr_inl (G := G) (H := H) u v)]; omega
  · exact dist_le (Walk.cons (SimpleGraph.join_adj_inr_inl (G := G) (H := H) u v₀)
      (Walk.cons (SimpleGraph.join_adj_inl_inr (G := G) (H := H) v₀ v) .nil))

/-- The diameter of the join `G.join H` of two nonempty graphs is at most `2`. -/
theorem diam_join_le_two [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).diam ≤ 2 := by
  have hconn := connected_join G H
  have hed : (G.join H).ediam ≤ 2 := ediam_le_of_edist_le fun x y ↦ by
    rw [← (hconn x y).coe_dist_eq_edist]
    exact Nat.cast_le.mpr (dist_join_le_two G H x y)
  exact ENat.toNat_le_of_le_natCast hed

end GraphJoin

end Papers.arxiv_2106_14314
