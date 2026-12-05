module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunjeong Yi, "On the edge dimension and
   fractional edge dimension of graphs", arXiv:2103.07375, https://arxiv.org/abs/2103.07375.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07375.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
public import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# Planarity, Excluded $K_5$ and $K_{3,3}$ Subgraphs, and Non-Planar Dimension-$2$ Witnesses

This module formalizes the planarity results from Section 2 of Eunjeong Yi, *On the edge dimension
and fractional edge dimension of graphs* (`arXiv:2103.07375`):

1. **Wagner's planarity theorem (`\label{graph_minor}`)**: `wagner_planar_iff_not_isMinor`,
   characterizing topological planarity of finite simple graphs by exclusion of $K_5$ and $K_{3,3}$
   minors.
2. **Excluded subgraphs at dimension $2$ (`\label{dim2_planarity}`)**:
   `not_isContained_k5_and_k33_of_metricDim_eq_two` and
   `not_isContained_k5_and_k33_of_edgeMetricDim_eq_two`, proving that any connected finite graph
   with $\dim(G) = 2$ or $\mathrm{edim}(G) = 2$ excludes $K_5$ and $K_{3,3}$ as subgraphs.
3. **Non-planar witnesses with $\dim(G) = \mathrm{edim}(G) = 2$ (Figure 2)**: explicit $15$-vertex
   $K_{3,3}$-subdivision `fig2Graph`, proving both `exists_nonplanar_metricDim_eq_two` and
   `exists_nonplanar_edgeMetricDim_eq_two`.

## Main declarations

* `Papers.«arxiv-2103.07375».wagner_planar_iff_not_isMinor`.
* `Papers.«arxiv-2103.07375».not_isContained_k5_and_k33_of_metricDim_le_two`,
  `Papers.«arxiv-2103.07375».not_isContained_k5_and_k33_of_metricDim_eq_two`.
* `Papers.«arxiv-2103.07375».not_isContained_k5_and_k33_of_edgeMetricDim_le_two`,
  `Papers.«arxiv-2103.07375».not_isContained_k5_and_k33_of_edgeMetricDim_eq_two`.
* `Papers.«arxiv-2103.07375».fig2Graph`,
  `Papers.«arxiv-2103.07375».not_isTopologicallyPlanar_fig2Graph`,
  `Papers.«arxiv-2103.07375».fig2Graph_metricDim_eq_two`,
  `Papers.«arxiv-2103.07375».fig2Graph_edgeMetricDim_eq_two`,
  `Papers.«arxiv-2103.07375».exists_nonplanar_metricDim_eq_two`,
  `Papers.«arxiv-2103.07375».exists_nonplanar_edgeMetricDim_eq_two`.

## Source correspondence

* Section 2 (`main.tex:261-342`, `\label{graph_minor}`, `\label{dim2_planarity}`,
  `\label{fig_edim2_nonplanar}`): `wagner_planar_iff_not_isMinor`,
  `not_isContained_k5_and_k33_of_metricDim_eq_two`,
  `not_isContained_k5_and_k33_of_edgeMetricDim_eq_two`, `fig2Graph`,
  `exists_nonplanar_metricDim_eq_two`, `exists_nonplanar_edgeMetricDim_eq_two`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_07375

open SimpleGraph

section PlanarityAndDimTwo

variable {V : Type*}

/-- Wagner's planarity theorem: a finite simple graph $G$ is topologically planar if and only if
neither $K_5$ nor $K_{3,3}$ is a minor of $G$. -/
theorem wagner_planar_iff_not_isMinor [Finite V] (G : SimpleGraph V) :
    G.IsTopologicallyPlanar ↔
      ¬ IsMinor (completeGraph (Fin 5)) G ∧ ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G :=
  G.isTopologicallyPlanar_iff_isWagnerPlanar

private lemma exists_pair_cover_of_card_le_two {α : Type*} [Nonempty α] (S : Finset α)
    (hS : S.card ≤ 2) : ∃ w₁ w₂ : α, ∀ u ∈ S, u = w₁ ∨ u = w₂ := by
  classical
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · obtain ⟨v₀⟩ := ‹Nonempty α›
    exact ⟨v₀, v₀, fun u hu ↦ by simp [Finset.card_eq_zero.mp h0] at hu⟩
  · by_cases h1 : S.card = 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      exact ⟨a, a, fun u hu ↦ Or.inl (Finset.mem_singleton.mp hu)⟩
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (by omega : S.card = 2)
      exact ⟨a, b, fun u hu ↦ by simpa using hu⟩

private lemma k33_inj_side_forces_mid {d : Fin 3 ⊕ Fin 3 → ℕ}
    (hlip : ∀ i j : Fin 3, d (.inl i) ≤ d (.inr j) + 1 ∧ d (.inr j) ≤ d (.inl i) + 1)
    (hinj : Function.Injective (fun j : Fin 3 ↦ d (.inr j))) :
    ∃ c : ℕ, (∀ i : Fin 3, d (.inl i) = c) ∧ ∃ j₀ : Fin 3, d (.inr j₀) = c := by
  let img := (Finset.univ : Finset (Fin 3)).image (fun j ↦ d (.inr j))
  have hcard : img.card = 3 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hne : img.Nonempty := Finset.card_pos.mp (by omega)
  let b := img.min' hne
  let M := img.max' hne
  obtain ⟨j_min, -, hj_min⟩ := Finset.mem_image.mp (img.min'_mem hne)
  obtain ⟨j_max, -, hj_max⟩ := Finset.mem_image.mp (img.max'_mem hne)
  have hgap : b + 2 ≤ M := by
    have hsub : img ⊆ Finset.Icc b M := fun x hx ↦
      Finset.mem_Icc.mpr ⟨img.min'_le x hx, img.le_max' x hx⟩
    have hc := Finset.card_le_card hsub
    rw [hcard, Nat.card_Icc] at hc
    omega
  have hconst : ∀ i : Fin 3, d (.inl i) = b + 1 ∧ M = b + 2 := by
    intro i
    have h1 := (hlip i j_min).1
    have h2 := (hlip i j_max).2
    rw [hj_min] at h1
    rw [hj_max] at h2
    omega
  have hM : M = b + 2 := (hconst 0).2
  have hex_mid : b + 1 ∈ img := by
    by_contra hnot
    have hsub : img ⊆ {b, b + 2} := by
      intro x hx
      have hlo := img.min'_le x hx
      have hhi : x ≤ M := img.le_max' x hx
      rw [hM] at hhi
      have hxm : x ≠ b + 1 := fun hEq ↦ hnot (hEq ▸ hx)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hc := Finset.card_le_card hsub
    have hp : ({b, b + 2} : Finset ℕ).card ≤ 2 := Finset.card_insert_le b {b + 2}
    omega
  obtain ⟨j₀, -, hj₀⟩ := Finset.mem_image.mp hex_mid
  exact ⟨b + 1, fun i ↦ (hconst i).1, j₀, hj₀⟩

/-- Any connected finite graph $G$ with $\dim(G) \le 2$ contains neither $K_5$ nor $K_{3,3}$ as a
subgraph. -/
theorem not_isContained_k5_and_k33_of_metricDim_le_two [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdim : G.metricDim ≤ 2) :
    ¬ (completeGraph (Fin 5) ⊑ G) ∧ ¬ (completeBipartiteGraph (Fin 3) (Fin 3) ⊑ G) := by
  classical
  cases nonempty_fintype V
  have : Nonempty V := hconn.nonempty
  obtain ⟨S, hcardS, hS⟩ := G.exists_finset_card_eq_metricDim
  obtain ⟨w₁, w₂, hw_cov⟩ := exists_pair_cover_of_card_le_two S (hcardS.trans_le hdim)
  have hsep : ∀ x y : V, x ≠ y → ¬ (G.dist w₁ x = G.dist w₁ y ∧ G.dist w₂ x = G.dist w₂ y) := by
    intro x y hxy ⟨h1, h2⟩
    rw [hconn.isMetricGenerator_iff_dist] at hS
    obtain ⟨u, huS, hne_d⟩ := hS hxy
    rcases hw_cov u huS with rfl | rfl
    · exact hne_d (by simpa [G.dist_comm] using h1)
    · exact hne_d (by simpa [G.dist_comm] using h2)
  refine ⟨fun ⟨f⟩ ↦ ?_, fun ⟨f⟩ ↦ ?_⟩
  · -- Exclude K_5
    have clique_range : ∀ w : V, ∃ m : ℕ, ∀ i : Fin 5,
        m ≤ G.dist w (f i) ∧ G.dist w (f i) ≤ m + 1 := by
      intro w
      let vals := (Finset.univ : Finset (Fin 5)).image (fun i ↦ G.dist w (f i))
      have hne : vals.Nonempty := Finset.univ_nonempty.image _
      let m := vals.min' hne
      obtain ⟨i₀, -, hi₀⟩ := Finset.mem_image.mp (vals.min'_mem hne)
      refine ⟨m, fun i ↦ ⟨vals.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), ?_⟩⟩
      by_cases hi : i = i₀
      · subst hi; omega
      · have hadj : G.Adj (f i₀) (f i) := f.toHom.map_adj (Ne.symm hi)
        obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist w (f i₀)
        have hle := G.dist_le (p.append hadj.toWalk)
        simp only [Walk.length_append, Walk.length_cons, Walk.length_nil, hp, hi₀] at hle
        omega
    obtain ⟨m₁, hm₁⟩ := clique_range w₁
    obtain ⟨m₂, hm₂⟩ := clique_range w₂
    let code : Fin 5 → Fin 2 × Fin 2 := fun i ↦
      (⟨G.dist w₁ (f i) - m₁, by have := hm₁ i; omega⟩,
       ⟨G.dist w₂ (f i) - m₂, by have := hm₂ i; omega⟩)
    obtain ⟨i, j, hij, hceq⟩ := Fintype.exists_ne_map_eq_of_card_lt code (by decide)
    have hc1 := congrArg (fun p : Fin 2 × Fin 2 ↦ p.1.1) hceq
    have hc2 := congrArg (fun p : Fin 2 × Fin 2 ↦ p.2.1) hceq
    dsimp [code] at hc1 hc2
    have hd1 : G.dist w₁ (f i) = G.dist w₁ (f j) := by
      have := hm₁ i; have := hm₁ j; omega
    have hd2 : G.dist w₂ (f i) = G.dist w₂ (f j) := by
      have := hm₂ i; have := hm₂ j; omega
    exact hsep (f i) (f j) (f.injective.ne hij) ⟨hd1, hd2⟩
  · -- Exclude K_{3,3}
    let d₁ : Fin 3 ⊕ Fin 3 → ℕ := fun u ↦ G.dist w₁ (f u)
    let d₂ : Fin 3 ⊕ Fin 3 → ℕ := fun u ↦ G.dist w₂ (f u)
    have lip_of : ∀ w : V, ∀ i j : Fin 3,
        G.dist w (f (.inl i)) ≤ G.dist w (f (.inr j)) + 1 ∧
        G.dist w (f (.inr j)) ≤ G.dist w (f (.inl i)) + 1 := by
      intro w i j
      have hadj : G.Adj (f (.inl i)) (f (.inr j)) := f.toHom.map_adj (by simp)
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist w (f (.inl i))
      obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist w (f (.inr j))
      have h1 := G.dist_le (q.append hadj.symm.toWalk)
      have h2 := G.dist_le (p.append hadj.toWalk)
      simp only [Walk.length_append, Walk.length_cons, Walk.length_nil, hp, hq] at h1 h2
      exact ⟨h1, h2⟩
    have hlip₁ : ∀ i j : Fin 3, d₁ (.inl i) ≤ d₁ (.inr j) + 1 ∧ d₁ (.inr j) ≤ d₁ (.inl i) + 1 :=
      lip_of w₁
    have hlip₂ : ∀ i j : Fin 3, d₂ (.inl i) ≤ d₂ (.inr j) + 1 ∧ d₂ (.inr j) ≤ d₂ (.inl i) + 1 :=
      lip_of w₂
    have dichot : ∀ d : Fin 3 ⊕ Fin 3 → ℕ,
        (∀ i j : Fin 3, d (.inl i) ≤ d (.inr j) + 1 ∧ d (.inr j) ≤ d (.inl i) + 1) →
        (∃ m : ℕ, ∀ u, m ≤ d u ∧ d u ≤ m + 1) ∨
        (∃ c : ℕ, ∀ j : Fin 3, d (.inr j) = c) ∨
        (∃ c : ℕ, ∀ i : Fin 3, d (.inl i) = c) := by
      intro d hlip
      let vals := (Finset.univ : Finset (Fin 3 ⊕ Fin 3)).image d
      have hne : vals.Nonempty := Finset.univ_nonempty.image d
      let m := vals.min' hne
      have hm_le : ∀ u, m ≤ d u := fun u ↦
        vals.min'_le _ (Finset.mem_image_of_mem d (Finset.mem_univ u))
      obtain ⟨u₀, -, hu₀⟩ := Finset.mem_image.mp (vals.min'_mem hne)
      rcases u₀ with i₀ | j₀
      · by_cases hex : ∃ j₁ : Fin 3, d (.inr j₁) = m
        · obtain ⟨j₁, hj₁⟩ := hex
          refine Or.inl ⟨m, fun u ↦ ⟨hm_le u, ?_⟩⟩
          rcases u with i | j
          · have := (hlip i j₁).1; omega
          · have := (hlip i₀ j).2; omega
        · push Not at hex
          refine Or.inr (Or.inl ⟨m + 1, fun j ↦ ?_⟩)
          have hlo := hm_le (.inr j)
          have hhi := (hlip i₀ j).2
          have hne_m := hex j
          omega
      · by_cases hex : ∃ i₁ : Fin 3, d (.inl i₁) = m
        · obtain ⟨i₁, hi₁⟩ := hex
          refine Or.inl ⟨m, fun u ↦ ⟨hm_le u, ?_⟩⟩
          rcases u with i | j
          · have := (hlip i j₀).1; omega
          · have := (hlip i₁ j).2; omega
        · push Not at hex
          refine Or.inr (Or.inr ⟨m + 1, fun i ↦ ?_⟩)
          have hlo := hm_le (.inl i)
          have hhi := (hlip i j₀).1
          have hne_m := hex i
          omega
    -- Helper when d_a is constant on .inr: forces a collision with d_b
    have kill_inr_const : ∀ (da db : Fin 3 ⊕ Fin 3 → ℕ),
        (∀ i j, da (.inl i) ≤ da (.inr j) + 1 ∧ da (.inr j) ≤ da (.inl i) + 1) →
        (∀ i j, db (.inl i) ≤ db (.inr j) + 1 ∧ db (.inr j) ≤ db (.inl i) + 1) →
        (∀ u v, u ≠ v → ¬ (da u = da v ∧ db u = db v)) →
        (∃ c, ∀ j, da (.inr j) = c) → False := by
      intro da db hlip_a hlip_b hsep_ab ⟨c₁, hc₁⟩
      have hinj_b : Function.Injective (fun j : Fin 3 ↦ db (.inr j)) := by
        intro j₁ j₂ hjb
        by_contra hne
        exact hsep_ab (.inr j₁) (.inr j₂) (Sum.inr_injective.ne hne)
          ⟨(hc₁ j₁).trans (hc₁ j₂).symm, hjb⟩
      obtain ⟨c₂, hc₂_inl, j₀, hj₀⟩ := k33_inj_side_forces_mid hlip_b hinj_b
      have hinj_a : Function.Injective (fun i : Fin 3 ↦ da (.inl i)) := by
        intro i₁ i₂ hia
        by_contra hne
        exact hsep_ab (.inl i₁) (.inl i₂) (Sum.inl_injective.ne hne)
          ⟨hia, (hc₂_inl i₁).trans (hc₂_inl i₂).symm⟩
      let swap : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 := Sum.elim Sum.inr Sum.inl
      have hlip_a_swap : ∀ i j : Fin 3,
          (da ∘ swap) (.inl i) ≤ (da ∘ swap) (.inr j) + 1 ∧
          (da ∘ swap) (.inr j) ≤ (da ∘ swap) (.inl i) + 1 :=
        fun i j ↦ ⟨(hlip_a j i).2, (hlip_a j i).1⟩
      obtain ⟨c₁', hc₁'_inr, i₀, hi₀⟩ := k33_inj_side_forces_mid hlip_a_swap hinj_a
      have hc_eq : c₁ = c₁' := (hc₁ 0).symm.trans (hc₁'_inr 0)
      exact hsep_ab (.inl i₀) (.inr j₀) (by simp)
        ⟨by dsimp [swap] at hi₀; rw [hi₀, hc₁ j₀, hc_eq], (hc₂_inl i₀).trans hj₀.symm⟩
    have hsep_f : ∀ u v : Fin 3 ⊕ Fin 3, u ≠ v → ¬ (d₁ u = d₁ v ∧ d₂ u = d₂ v) :=
      fun u v huv ↦ hsep (f u) (f v) (f.injective.ne huv)
    let swap : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 := Sum.elim Sum.inr Sum.inl
    have swap_inj : Function.Injective swap := by
      rintro (i₁ | j₁) (i₂ | j₂) h
      · exact congrArg Sum.inl (Sum.inr_injective h)
      · cases h
      · cases h
      · exact congrArg Sum.inr (Sum.inl_injective h)
    rcases dichot d₁ hlip₁ with ⟨m₁, hm₁⟩ | hconst₁_r | ⟨c₁, hc₁_l⟩
    · rcases dichot d₂ hlip₂ with ⟨m₂, hm₂⟩ | hconst₂_r | ⟨c₂, hc₂_l⟩
      · let code : Fin 3 ⊕ Fin 3 → Fin 2 × Fin 2 := fun u ↦
          (⟨d₁ u - m₁, by have := hm₁ u; omega⟩,
           ⟨d₂ u - m₂, by have := hm₂ u; omega⟩)
        obtain ⟨u, v, huv, hceq⟩ := Fintype.exists_ne_map_eq_of_card_lt code (by decide)
        have hc1 := congrArg (fun p : Fin 2 × Fin 2 ↦ p.1.1) hceq
        have hc2 := congrArg (fun p : Fin 2 × Fin 2 ↦ p.2.1) hceq
        dsimp [code] at hc1 hc2
        exact hsep_f u v huv
          ⟨by have := hm₁ u; have := hm₁ v; omega, by have := hm₂ u; have := hm₂ v; omega⟩
      · exact kill_inr_const d₂ d₁ hlip₂ hlip₁
          (fun u v huv ⟨h2, h1⟩ ↦ hsep_f u v huv ⟨h1, h2⟩) hconst₂_r
      · exact kill_inr_const (d₂ ∘ swap) (d₁ ∘ swap)
          (fun i j ↦ ⟨(hlip₂ j i).2, (hlip₂ j i).1⟩)
          (fun i j ↦ ⟨(hlip₁ j i).2, (hlip₁ j i).1⟩)
          (fun u v huv ⟨h2, h1⟩ ↦ hsep_f (swap u) (swap v) (swap_inj.ne huv) ⟨h1, h2⟩)
          ⟨c₂, hc₂_l⟩
    · exact kill_inr_const d₁ d₂ hlip₁ hlip₂ hsep_f hconst₁_r
    · exact kill_inr_const (d₁ ∘ swap) (d₂ ∘ swap)
        (fun i j ↦ ⟨(hlip₁ j i).2, (hlip₁ j i).1⟩)
        (fun i j ↦ ⟨(hlip₂ j i).2, (hlip₂ j i).1⟩)
        (fun u v huv ↦ hsep_f (swap u) (swap v) (swap_inj.ne huv))
        ⟨c₁, hc₁_l⟩

/-- Any connected finite graph $G$ with $\dim(G) = 2$ contains neither $K_5$ nor $K_{3,3}$ as a
subgraph. -/
theorem not_isContained_k5_and_k33_of_metricDim_eq_two [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdim : G.metricDim = 2) :
    ¬ (completeGraph (Fin 5) ⊑ G) ∧ ¬ (completeBipartiteGraph (Fin 3) (Fin 3) ⊑ G) :=
  not_isContained_k5_and_k33_of_metricDim_le_two hconn hdim.le

/-- Any connected finite graph $G$ with $\mathrm{edim}(G) \le 2$ contains neither $K_5$ nor
$K_{3,3}$ as a subgraph. -/
theorem not_isContained_k5_and_k33_of_edgeMetricDim_le_two [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hedim : G.edgeMetricDim ≤ 2) :
    ¬ (completeGraph (Fin 5) ⊑ G) ∧ ¬ (completeBipartiteGraph (Fin 3) (Fin 3) ⊑ G) := by
  classical
  cases nonempty_fintype V
  have : Nonempty V := hconn.nonempty
  obtain ⟨S, hcardS, hS⟩ := G.exists_finset_card_eq_edgeMetricDim
  obtain ⟨w₁, w₂, hw_cov⟩ := exists_pair_cover_of_card_le_two S (hcardS.trans_le hedim)
  have hsep : ∀ e₁ e₂ : G.edgeSet, e₁ ≠ e₂ →
      ¬ (G.edgeDist w₁ e₁.1 = G.edgeDist w₁ e₂.1 ∧ G.edgeDist w₂ e₁.1 = G.edgeDist w₂ e₂.1) := by
    intro e₁ e₂ hne ⟨h1, h2⟩
    rw [hconn.isEdgeMetricGenerator_iff_dist] at hS
    obtain ⟨u, huS, hne_d⟩ := hS hne
    rcases hw_cov u huS with rfl | rfl
    · exact hne_d h1
    · exact hne_d h2
  refine ⟨fun ⟨f⟩ ↦ ?_, fun ⟨f⟩ ↦ ?_⟩
  · -- Exclude K_5: minimize d(w₁, f i) over i : Fin 5
    let vals := (Finset.univ : Finset (Fin 5)).image (fun i ↦ G.dist w₁ (f i))
    have hne : vals.Nonempty := Finset.univ_nonempty.image _
    obtain ⟨i₀, -, hi₀⟩ := Finset.mem_image.mp (vals.min'_mem hne)
    have hi₀_le : ∀ i : Fin 5, G.dist w₁ (f i₀) ≤ G.dist w₁ (f i) := fun i ↦ by
      rw [hi₀]; exact vals.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    let others : Finset (Fin 5) := Finset.univ.erase i₀
    have hcard_oth : others.card = 4 := by
      have hc := Finset.card_erase_add_one (Finset.mem_univ i₀)
      simp only [Finset.card_univ, Fintype.card_fin] at hc
      dsimp only [others]
      omega
    have hcard_sort : Fintype.card others = 4 := by
      simpa [Fintype.card_coe] using hcard_oth
    let edgeOf : others → G.edgeSet := fun j ↦
      ⟨s(f i₀, f j.1), f.toHom.map_adj (Finset.ne_of_mem_erase j.2).symm⟩
    have hedge_inj : Function.Injective edgeOf := by
      intro j₁ j₂ heq
      apply Subtype.ext
      have hm : f j₂.1 ∈ s(f i₀, f j₁.1) := by
        have : f j₂.1 ∈ (edgeOf j₂).1 := Sym2.mem_mk_right _ _
        rwa [← heq] at this
      rcases Sym2.mem_iff.mp hm with h1 | h2
      · exact ((Finset.ne_of_mem_erase j₂.2) (f.injective h1)).elim
      · exact f.injective h2.symm
    let base₂ := G.dist w₂ (f i₀) - 1
    have hrange₂ : ∀ j : others,
        base₂ ≤ G.edgeDist w₂ (edgeOf j).1 ∧ G.edgeDist w₂ (edgeOf j).1 ≤ base₂ + 1 := by
      intro j
      have hadj : G.Adj (f i₀) (f j.1) := f.toHom.map_adj (Finset.ne_of_mem_erase j.2).symm
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist w₂ (f j.1)
      have htri := G.dist_le (p.append hadj.symm.toWalk)
      simp only [Walk.length_append, Walk.length_cons, Walk.length_nil, hp] at htri
      dsimp only [edgeOf]
      simp only [SimpleGraph.edgeDist_def, Sym2.lift_mk]
      dsimp only [base₂]
      omega
    let code : others → Fin 2 := fun j ↦
      ⟨G.edgeDist w₂ (edgeOf j).1 - base₂, by have := hrange₂ j; omega⟩
    have hlt_card : Fintype.card (Fin 2) < Fintype.card others := by rw [hcard_sort]; decide
    obtain ⟨j₁, j₂, hj_ne, hceq⟩ := Fintype.exists_ne_map_eq_of_card_lt code hlt_card
    have hc2 := congrArg Fin.val hceq
    dsimp [code] at hc2
    have hed1 : G.edgeDist w₁ (edgeOf j₁).1 = G.edgeDist w₁ (edgeOf j₂).1 := by
      dsimp only [edgeOf]
      simp only [SimpleGraph.edgeDist_def, Sym2.lift_mk]
      rw [min_eq_left (hi₀_le j₁.1), min_eq_left (hi₀_le j₂.1)]
    have hed2 : G.edgeDist w₂ (edgeOf j₁).1 = G.edgeDist w₂ (edgeOf j₂).1 := by
      have := hrange₂ j₁; have := hrange₂ j₂; omega
    exact hsep (edgeOf j₁) (edgeOf j₂) (hedge_inj.ne hj_ne) ⟨hed1, hed2⟩
  · -- Exclude K_{3,3}: 9 edges take at most 2 × 2 = 4 edge codes
    let edgeOf : Fin 3 × Fin 3 → G.edgeSet := fun p ↦
      ⟨s(f (.inl p.1), f (.inr p.2)), f.toHom.map_adj (by simp)⟩
    have hedge_inj : Function.Injective edgeOf := by
      intro p₁ p₂ heq
      have hm1 : f (.inl p₂.1) ∈ s(f (.inl p₁.1), f (.inr p₁.2)) := by
        have : f (.inl p₂.1) ∈ (edgeOf p₂).1 := Sym2.mem_mk_left _ _
        rwa [← heq] at this
      have hm2 : f (.inr p₂.2) ∈ s(f (.inl p₁.1), f (.inr p₁.2)) := by
        have : f (.inr p₂.2) ∈ (edgeOf p₂).1 := Sym2.mem_mk_right _ _
        rwa [← heq] at this
      have hp1 : p₁.1 = p₂.1 := by
        rcases Sym2.mem_iff.mp hm1 with h | h
        · exact (Sum.inl_injective (f.injective h)).symm
        · exact absurd (f.injective h) (by simp)
      have hp2 : p₁.2 = p₂.2 := by
        rcases Sym2.mem_iff.mp hm2 with h | h
        · exact absurd (f.injective h) (by simp)
        · exact (Sum.inr_injective (f.injective h)).symm
      exact Prod.ext hp1 hp2
    have edist_range : ∀ w : V, ∃ α : ℕ, ∀ p : Fin 3 × Fin 3,
        α ≤ G.edgeDist w (edgeOf p).1 ∧ G.edgeDist w (edgeOf p).1 ≤ α + 1 := by
      intro w
      let vals := (Finset.univ : Finset (Fin 3 × Fin 3)).image (fun p ↦ G.edgeDist w (edgeOf p).1)
      have hne : vals.Nonempty := Finset.univ_nonempty.image _
      let α := vals.min' hne
      obtain ⟨p₀, -, hp₀⟩ := Finset.mem_image.mp (vals.min'_mem hne)
      refine ⟨α, fun p ↦ ⟨vals.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)), ?_⟩⟩
      dsimp only [edgeOf] at hp₀ ⊢
      simp only [SimpleGraph.edgeDist_def, Sym2.lift_mk] at hp₀ ⊢
      rcases min_cases (G.dist w (f (.inl p₀.1))) (G.dist w (f (.inr p₀.2))) with
        ⟨hmin, _⟩ | ⟨hmin, _⟩
      · have hα : α = G.dist w (f (.inl p₀.1)) := hp₀.symm.trans hmin
        have hadj : G.Adj (f (.inl p₀.1)) (f (.inr p.2)) := f.toHom.map_adj (by simp)
        obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist w (f (.inl p₀.1))
        have hle := G.dist_le (q.append hadj.toWalk)
        simp only [Walk.length_append, Walk.length_cons, Walk.length_nil, hq] at hle
        omega
      · have hα : α = G.dist w (f (.inr p₀.2)) := hp₀.symm.trans hmin
        have hadj : G.Adj (f (.inl p.1)) (f (.inr p₀.2)) := f.toHom.map_adj (by simp)
        obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist w (f (.inr p₀.2))
        have hle := G.dist_le (q.append hadj.symm.toWalk)
        simp only [Walk.length_append, Walk.length_cons, Walk.length_nil, hq] at hle
        omega
    obtain ⟨α₁, hα₁⟩ := edist_range w₁
    obtain ⟨α₂, hα₂⟩ := edist_range w₂
    let code : Fin 3 × Fin 3 → Fin 2 × Fin 2 := fun p ↦
      (⟨G.edgeDist w₁ (edgeOf p).1 - α₁, by have := hα₁ p; omega⟩,
       ⟨G.edgeDist w₂ (edgeOf p).1 - α₂, by have := hα₂ p; omega⟩)
    obtain ⟨p₁, p₂, hp_ne, hceq⟩ := Fintype.exists_ne_map_eq_of_card_lt code (by decide)
    have hc1 := congrArg (fun q : Fin 2 × Fin 2 ↦ q.1.1) hceq
    have hc2 := congrArg (fun q : Fin 2 × Fin 2 ↦ q.2.1) hceq
    dsimp [code] at hc1 hc2
    exact hsep (edgeOf p₁) (edgeOf p₂) (hedge_inj.ne hp_ne)
      ⟨by have := hα₁ p₁; have := hα₁ p₂; omega, by have := hα₂ p₁; have := hα₂ p₂; omega⟩

/-- Any connected finite graph $G$ with $\mathrm{edim}(G) = 2$ contains neither $K_5$ nor $K_{3,3}$
as a subgraph. -/
theorem not_isContained_k5_and_k33_of_edgeMetricDim_eq_two [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hedim : G.edgeMetricDim = 2) :
    ¬ (completeGraph (Fin 5) ⊑ G) ∧ ¬ (completeBipartiteGraph (Fin 3) (Fin 3) ⊑ G) :=
  not_isContained_k5_and_k33_of_edgeMetricDim_le_two hconn hedim.le

/-- The $15$-vertex subdivision of $K_{3,3}$ on `Fin 15` (`0..2` = $u_1..u_3$, `3..5` = $v_1..v_3$,
`6..7` = $x_1, x_2$, `8..11` = $y_1..y_4$, `12..14` = $z_1..z_3$) witnessing non-planarity with
$\dim(G) = \mathrm{edim}(G) = 2$. -/
@[expose] def fig2Graph : SimpleGraph (Fin 15) where
  Adj u v :=
    ((u == 0 && v == 6) || (u == 6 && v == 0) ||
     (u == 6 && v == 7) || (u == 7 && v == 6) ||
     (u == 7 && v == 3) || (u == 3 && v == 7) ||
     (u == 3 && v == 1) || (u == 1 && v == 3) ||
     (u == 1 && v == 5) || (u == 5 && v == 1) ||
     (u == 4 && v == 0) || (u == 0 && v == 4) ||
     (u == 0 && v == 5) || (u == 5 && v == 0) ||
     (u == 5 && v == 2) || (u == 2 && v == 5) ||
     (u == 2 && v == 4) || (u == 4 && v == 2) ||
     (u == 1 && v == 8) || (u == 8 && v == 1) ||
     (u == 8 && v == 9) || (u == 9 && v == 8) ||
     (u == 9 && v == 10) || (u == 10 && v == 9) ||
     (u == 10 && v == 11) || (u == 11 && v == 10) ||
     (u == 11 && v == 4) || (u == 4 && v == 11) ||
     (u == 2 && v == 12) || (u == 12 && v == 2) ||
     (u == 12 && v == 13) || (u == 13 && v == 12) ||
     (u == 13 && v == 14) || (u == 14 && v == 13) ||
     (u == 14 && v == 3) || (u == 3 && v == 14)) = true
  symm.symm u v := by revert u v; decide
  loopless.irrefl u := by revert u; decide

/-- Decidable adjacency instance for `fig2Graph`. -/
instance instDecidableRelFig2GraphAdj : DecidableRel fig2Graph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

private def fig2Dist : Fin 15 → Fin 15 → ℕ
  | 0 => ![0, 2, 2, 3, 1, 1, 1, 2, 3, 4, 3, 2, 3, 4, 4]
  | 1 => ![2, 0, 2, 1, 3, 1, 3, 2, 1, 2, 3, 4, 3, 3, 2]
  | 2 => ![2, 2, 0, 3, 1, 1, 3, 4, 3, 4, 3, 2, 1, 2, 3]
  | 3 => ![3, 1, 3, 0, 4, 2, 2, 1, 2, 3, 4, 5, 3, 2, 1]
  | 4 => ![1, 3, 1, 4, 0, 2, 2, 3, 4, 3, 2, 1, 2, 3, 4]
  | 5 => ![1, 1, 1, 2, 2, 0, 2, 3, 2, 3, 4, 3, 2, 3, 3]
  | 6 => ![1, 3, 3, 2, 2, 2, 0, 1, 4, 5, 4, 3, 4, 4, 3]
  | 7 => ![2, 2, 4, 1, 3, 3, 1, 0, 3, 4, 5, 4, 4, 3, 2]
  | 8 => ![3, 1, 3, 2, 4, 2, 4, 3, 0, 1, 2, 3, 4, 4, 3]
  | 9 => ![4, 2, 4, 3, 3, 3, 5, 4, 1, 0, 1, 2, 5, 5, 4]
  | 10 => ![3, 3, 3, 4, 2, 4, 4, 5, 2, 1, 0, 1, 4, 5, 5]
  | 11 => ![2, 4, 2, 5, 1, 3, 3, 4, 3, 2, 1, 0, 3, 4, 5]
  | 12 => ![3, 3, 1, 3, 2, 2, 4, 4, 4, 5, 4, 3, 0, 1, 2]
  | 13 => ![4, 3, 2, 2, 3, 3, 4, 3, 4, 5, 5, 4, 1, 0, 1]
  | 14 => ![4, 2, 3, 1, 4, 3, 3, 2, 3, 4, 5, 5, 2, 1, 0]

private lemma fig2Graph_connected_and_dist :
    fig2Graph.Connected ∧ ∀ u v : Fin 15, fig2Graph.dist u v = fig2Dist u v :=
  connected_and_dist_eq_of_step fig2Graph fig2Dist (by decide)
    (fun u v huv ↦ by revert u v huv; decide)
    (fun u w v hadj ↦ by revert u w v hadj; decide)

private def fig2BranchFinset : Fin 3 ⊕ Fin 3 → Finset (Fin 15)
  | .inl 0 => {0, 6, 7}
  | .inl 1 => {1, 8, 9, 10, 11}
  | .inl 2 => {2, 12, 13, 14}
  | .inr 0 => {3}
  | .inr 1 => {4}
  | .inr 2 => {5}

private lemma connected_induce_of_root {S : Finset (Fin 15)} {r : Fin 15} (hr : r ∈ S)
    (hreach : ∀ x : S, (fig2Graph.induce (S : Set (Fin 15))).Reachable ⟨r, hr⟩ x) :
    (fig2Graph.induce (S : Set (Fin 15))).Connected :=
  { preconnected := fun x y ↦ (hreach x).symm.trans (hreach y)
    nonempty := ⟨⟨r, hr⟩⟩ }

/-- `fig2Graph` contains $K_{3,3}$ as a graph minor and is therefore not topologically planar. -/
theorem not_isTopologicallyPlanar_fig2Graph : ¬ fig2Graph.IsTopologicallyPlanar := by
  rw [fig2Graph.isTopologicallyPlanar_iff_isWagnerPlanar, isWagnerPlanar_iff]
  rintro ⟨-, hno33⟩
  apply hno33
  refine ⟨fun u ↦ (fig2BranchFinset u : Set (Fin 15)), ?_, ?_, ?_, ?_⟩
  · intro u
    exact Finset.coe_nonempty.mpr (by rcases u with i | j <;> [fin_cases i; fin_cases j] <;> decide)
  · rintro (i | j)
    · fin_cases i <;> dsimp only
      · refine connected_induce_of_root (r := 0) (by decide) ?_
        rintro ⟨x, hx⟩
        have hmem : x ∈ fig2BranchFinset (.inl 0) := hx
        have hx_cases : x = 0 ∨ x = 6 ∨ x = 7 := by revert x hmem; decide
        let G0 := fig2Graph.induce (fig2BranchFinset (.inl 0) : Set (Fin 15))
        have r6 : G0.Reachable ⟨0, by decide⟩ ⟨6, by decide⟩ :=
          Adj.reachable (show G0.Adj ⟨0, by decide⟩ ⟨6, by decide⟩ by decide)
        have r7 : G0.Reachable ⟨0, by decide⟩ ⟨7, by decide⟩ :=
          r6.trans (Adj.reachable (show G0.Adj ⟨6, by decide⟩ ⟨7, by decide⟩ by decide))
        rcases hx_cases with rfl | rfl | rfl
        · exact Reachable.refl _
        · exact r6
        · exact r7
      · refine connected_induce_of_root (r := 1) (by decide) ?_
        rintro ⟨x, hx⟩
        have hmem : x ∈ fig2BranchFinset (.inl 1) := hx
        have hx_cases : x = 1 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 := by revert x hmem; decide
        let G1 := fig2Graph.induce (fig2BranchFinset (.inl 1) : Set (Fin 15))
        have r8 : G1.Reachable ⟨1, by decide⟩ ⟨8, by decide⟩ :=
          Adj.reachable (show G1.Adj ⟨1, by decide⟩ ⟨8, by decide⟩ by decide)
        have r9 : G1.Reachable ⟨1, by decide⟩ ⟨9, by decide⟩ :=
          r8.trans (Adj.reachable (show G1.Adj ⟨8, by decide⟩ ⟨9, by decide⟩ by decide))
        have r10 : G1.Reachable ⟨1, by decide⟩ ⟨10, by decide⟩ :=
          r9.trans (Adj.reachable (show G1.Adj ⟨9, by decide⟩ ⟨10, by decide⟩ by decide))
        have r11 : G1.Reachable ⟨1, by decide⟩ ⟨11, by decide⟩ :=
          r10.trans (Adj.reachable (show G1.Adj ⟨10, by decide⟩ ⟨11, by decide⟩ by decide))
        rcases hx_cases with rfl | rfl | rfl | rfl | rfl
        · exact Reachable.refl _
        · exact r8
        · exact r9
        · exact r10
        · exact r11
      · refine connected_induce_of_root (r := 2) (by decide) ?_
        rintro ⟨x, hx⟩
        have hmem : x ∈ fig2BranchFinset (.inl 2) := hx
        have hx_cases : x = 2 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by revert x hmem; decide
        let G2 := fig2Graph.induce (fig2BranchFinset (.inl 2) : Set (Fin 15))
        have r12 : G2.Reachable ⟨2, by decide⟩ ⟨12, by decide⟩ :=
          Adj.reachable (show G2.Adj ⟨2, by decide⟩ ⟨12, by decide⟩ by decide)
        have r13 : G2.Reachable ⟨2, by decide⟩ ⟨13, by decide⟩ :=
          r12.trans (Adj.reachable (show G2.Adj ⟨12, by decide⟩ ⟨13, by decide⟩ by decide))
        have r14 : G2.Reachable ⟨2, by decide⟩ ⟨14, by decide⟩ :=
          r13.trans (Adj.reachable (show G2.Adj ⟨13, by decide⟩ ⟨14, by decide⟩ by decide))
        rcases hx_cases with rfl | rfl | rfl | rfl
        · exact Reachable.refl _
        · exact r12
        · exact r13
        · exact r14
    · fin_cases j <;> dsimp only
      · exact connected_induce_of_root (r := 3) (by decide) fun ⟨x, hx⟩ ↦ by
          have hmem : x ∈ fig2BranchFinset (.inr 0) := hx
          have rfl_x : x = 3 := by revert x hmem; decide
          subst rfl_x; exact Reachable.refl _
      · exact connected_induce_of_root (r := 4) (by decide) fun ⟨x, hx⟩ ↦ by
          have hmem : x ∈ fig2BranchFinset (.inr 1) := hx
          have rfl_x : x = 4 := by revert x hmem; decide
          subst rfl_x; exact Reachable.refl _
      · exact connected_induce_of_root (r := 5) (by decide) fun ⟨x, hx⟩ ↦ by
          have hmem : x ∈ fig2BranchFinset (.inr 2) := hx
          have rfl_x : x = 5 := by revert x hmem; decide
          subst rfl_x; exact Reachable.refl _
  · intro u v hne
    exact Finset.disjoint_coe.mpr (by revert u v hne; decide)
  · rintro (i | j) (k | l) hadj
    · simp at hadj
    · change ∃ x ∈ fig2BranchFinset (.inl i), ∃ y ∈ fig2BranchFinset (.inr l), fig2Graph.Adj x y
      clear hadj
      fin_cases i <;> fin_cases l <;> decide
    · change ∃ x ∈ fig2BranchFinset (.inr j), ∃ y ∈ fig2BranchFinset (.inl k), fig2Graph.Adj x y
      clear hadj
      fin_cases j <;> fin_cases k <;> decide
    · simp at hadj

/-- `fig2Graph` has integral metric dimension $\dim(\mathrm{fig2Graph}) = 2$, witnessed by the
resolving basis $\{x_1, z_3\} = \{6, 14\}$. -/
theorem fig2Graph_metricDim_eq_two : fig2Graph.metricDim = 2 := by
  obtain ⟨hconn, hdist⟩ := fig2Graph_connected_and_dist
  apply le_antisymm
  · let S : Finset (Fin 15) := {6, 14}
    have hcard : S.card = 2 := by decide
    have hgen : fig2Graph.IsMetricGenerator (S : Set (Fin 15)) := by
      have hinj : Function.Injective (vertexCode fig2Graph [6, 14]) := by
        intro x y hxy
        have hc : (fig2Dist x 6, fig2Dist x 14) = (fig2Dist y 6, fig2Dist y 14) := by
          simp only [vertexCode_def, List.map, hdist, List.cons.injEq, and_true] at hxy
          exact Prod.ext hxy.1 hxy.2
        clear hxy
        revert x y hc; decide
      have hset : ({u : Fin 15 | u ∈ ([6, 14] : List (Fin 15))} : Set (Fin 15)) = (S : Set _) := by
        ext u; simp [S]
      exact hset ▸
        (Connected.isMetricGenerator_setOf_mem_iff_injective_vertexCode hconn [6, 14]).mpr hinj
    exact (fig2Graph.metricDim_le_of_isMetricGenerator hgen).trans_eq hcard
  · by_contra hlt
    have hle1 : fig2Graph.metricDim ≤ 1 := by omega
    obtain ⟨S, hcardS, hS⟩ := fig2Graph.exists_finset_card_eq_metricDim
    rw [hconn.isMetricGenerator_iff_dist] at hS
    have hex_w : ∃ w : Fin 15, ∀ u ∈ S, u = w := by
      rcases Nat.eq_zero_or_pos S.card with h0 | hpos
      · exact ⟨0, fun u hu ↦ by simp [Finset.card_eq_zero.mp h0] at hu⟩
      · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
        exact ⟨w, fun u hu ↦ Finset.mem_singleton.mp hu⟩
    obtain ⟨w, hw⟩ := hex_w
    have hall : ∀ w' : Fin 15, ∃ x y : Fin 15, x ≠ y ∧ fig2Dist w' x = fig2Dist w' y := by decide
    obtain ⟨x, y, hxy, heq⟩ := hall w
    obtain ⟨u, huS, hne_d⟩ := hS hxy
    rw [hw u huS, hdist, hdist] at hne_d
    exact hne_d heq

private def fig2EdgeVec : Fin 18 → Fin 15 × Fin 15 :=
  ![(0, 6), (6, 7), (7, 3), (3, 1), (1, 5), (4, 0), (0, 5), (5, 2), (2, 4),
    (1, 8), (8, 9), (9, 10), (10, 11), (11, 4), (2, 12), (12, 13), (13, 14), (14, 3)]

/-- `fig2Graph` has integral edge metric dimension $\mathrm{edim}(\mathrm{fig2Graph}) = 2$,
witnessed by the edge resolving basis $\{x_1, y_4\} = \{6, 11\}$. -/
theorem fig2Graph_edgeMetricDim_eq_two : fig2Graph.edgeMetricDim = 2 := by
  obtain ⟨hconn, hdist⟩ := fig2Graph_connected_and_dist
  apply le_antisymm
  · let S : Finset (Fin 15) := {6, 11}
    have hcard : S.card = 2 := by decide
    have hedge_idx : ∀ a b : Fin 15, fig2Graph.Adj a b →
        ∃ k : Fin 18, s(a, b) = s((fig2EdgeVec k).1, (fig2EdgeVec k).2) := by
      intro a b hab
      have hcases : ∃ k : Fin 18, (a = (fig2EdgeVec k).1 ∧ b = (fig2EdgeVec k).2) ∨
          (a = (fig2EdgeVec k).2 ∧ b = (fig2EdgeVec k).1) := by
        revert a b hab; decide
      obtain ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hcases
      · exact ⟨k, rfl⟩
      · exact ⟨k, Sym2.eq_swap⟩
    let code18 : Fin 18 → ℕ × ℕ := fun k ↦
      (min (fig2Dist 6 (fig2EdgeVec k).1) (fig2Dist 6 (fig2EdgeVec k).2),
       min (fig2Dist 11 (fig2EdgeVec k).1) (fig2Dist 11 (fig2EdgeVec k).2))
    have hinj18 : Function.Injective code18 := by intro k₁ k₂ h; revert k₁ k₂ h; decide
    have hgen : fig2Graph.IsEdgeMetricGenerator (S : Set (Fin 15)) := by
      rw [hconn.isEdgeMetricGenerator_iff_dist]
      rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hne
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          obtain ⟨k₁, hk₁⟩ := hedge_idx a₁ b₁ he₁
          obtain ⟨k₂, hk₂⟩ := hedge_idx a₂ b₂ he₂
          have hk_ne : k₁ ≠ k₂ := fun hEq ↦ hne (Subtype.ext (by dsimp only; rw [hk₁, hk₂, hEq]))
          have hc_ne := hinj18.ne hk_ne
          have hpair_ne : (fig2Graph.edgeDist 6 s(a₁, b₁), fig2Graph.edgeDist 11 s(a₁, b₁)) ≠
              (fig2Graph.edgeDist 6 s(a₂, b₂), fig2Graph.edgeDist 11 s(a₂, b₂)) := by
            rw [hk₁, hk₂]
            simpa [SimpleGraph.edgeDist_def, Sym2.lift_mk, hdist, code18] using hc_ne
          by_cases h6 : fig2Graph.edgeDist 6 s(a₁, b₁) = fig2Graph.edgeDist 6 s(a₂, b₂)
          · exact ⟨11, by simp [S], fun h11 ↦ hpair_ne (Prod.ext h6 h11)⟩
          · exact ⟨6, by simp [S], h6⟩
    exact (fig2Graph.edgeMetricDim_le_of_isEdgeMetricGenerator hgen).trans_eq hcard
  · refine two_le_edgeMetricDim_of_forall_two_le_degree fun v ↦ ?_
    rw [← fig2Graph.card_neighborFinset_eq_degree]
    revert v; decide

/-- There exists a finite connected non-planar graph $G$ with $\dim(G) = 2$. -/
theorem exists_nonplanar_metricDim_eq_two :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W),
      G.Connected ∧ ¬ G.IsTopologicallyPlanar ∧ G.metricDim = 2 :=
  ⟨Fin 15, inferInstance, fig2Graph, fig2Graph_connected_and_dist.1,
    not_isTopologicallyPlanar_fig2Graph, fig2Graph_metricDim_eq_two⟩

/-- There exists a finite connected non-planar graph $G$ with $\mathrm{edim}(G) = 2$. -/
theorem exists_nonplanar_edgeMetricDim_eq_two :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W),
      G.Connected ∧ ¬ G.IsTopologicallyPlanar ∧ G.edgeMetricDim = 2 :=
  ⟨Fin 15, inferInstance, fig2Graph, fig2Graph_connected_and_dist.1,
    not_isTopologicallyPlanar_fig2Graph, fig2Graph_edgeMetricDim_eq_two⟩

end PlanarityAndDimTwo


end Papers.arxiv_2103_07375
