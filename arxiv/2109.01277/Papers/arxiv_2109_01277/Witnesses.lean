module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao and Songling Shan,
   "Erdős–Gyárfás Conjecture for P_8-free graphs", arXiv:2109.01277,
   https://arxiv.org/abs/2109.01277. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import Papers.arxiv_2109_01277.GraphTools

/-!
# Non-Vacuity and Sharpness Witnesses for $P_5$-Free and $P_8$-Free Graphs

This module provides concrete non-vacuity and sharpness witnesses for the Erdős–Gyárfás theorems
for $P_5$-free and $P_8$-free graphs:

1. **Non-complete $P_5$-free witness ($K_{3,3}$)**: `completeBipartiteGraph (Fin 3) (Fin 3)` is
   non-complete, $3$-regular (`minDegree = 3`), $P_5$-free, and contains $C_4$.
2. **Strict $C_8$-only non-$P_5$-free witness (`petersenGraph`)**: the Petersen graph on
   `Fin 5 × Bool` has minimum degree `3`, contains no $C_4$, is $P_8$-free, is not $P_5$-free,
   and contains $C_8$.
3. **Minimum-degree sharpness witness ($C_5$)**: `cycleGraph 5` has minimum degree `2`, is
   $P_5$-free (and $P_8$-free), and contains neither $C_4$ nor $C_8$.

## Main declarations

* `Papers.arxiv_2109_01277.instDecidableRelCompleteBipartiteGraphFinThreeAdj`,
  `Papers.arxiv_2109_01277.completeBipartiteGraph_three_three_ne_top`,
  `Papers.arxiv_2109_01277.minDegree_completeBipartiteGraph_three_three`,
  `Papers.arxiv_2109_01277.isInducedSubgraphFree_pathGraph_five_completeBipartiteGraph_three_three`,
  `Papers.arxiv_2109_01277.isContained_cycleGraph_four_completeBipartiteGraph_three_three`.
* `Papers.arxiv_2109_01277.minDegree_petersenGraph`,
  `Papers.arxiv_2109_01277.not_isContained_cycleGraph_four_petersenGraph`,
  `Papers.arxiv_2109_01277.isInducedSubgraphFree_pathGraph_eight_petersenGraph`,
  `Papers.arxiv_2109_01277.not_isInducedSubgraphFree_pathGraph_five_petersenGraph`,
  `Papers.arxiv_2109_01277.isContained_cycleGraph_eight_petersenGraph`.
* `Papers.arxiv_2109_01277.minDegree_cycleGraph_five`,
  `Papers.arxiv_2109_01277.isInducedSubgraphFree_pathGraph_five_cycleGraph_five`,
  `Papers.arxiv_2109_01277.isInducedSubgraphFree_pathGraph_eight_cycleGraph_five`,
  `Papers.arxiv_2109_01277.not_isContained_cycleGraph_four_cycleGraph_five`,
  `Papers.arxiv_2109_01277.not_isContained_cycleGraph_eight_cycleGraph_five`.

## Source correspondence

* `cycle.tex`:
  * Section 1 (Theorem 1.1, Theorem 1.2): concrete non-vacuity, $P_5$-vs-$P_8$ separation,
    and minimum-degree sharpness witnesses (`completeBipartiteGraph (Fin 3) (Fin 3)`,
    `SimpleGraph.petersenGraph`, and `SimpleGraph.cycleGraph 5`).
-/

@[expose] public section

namespace Papers.arxiv_2109_01277

open SimpleGraph

/-! ### 1. Non-Complete $P_5$-Free Witness ($K_{3,3}$) -/

/-- Decidable adjacency instance for `completeBipartiteGraph (Fin 3) (Fin 3)`. -/
scoped instance instDecidableRelCompleteBipartiteGraphFinThreeAdj :
    DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj :=
  fun u v ↦ decidable_of_iff' _ (completeBipartiteGraph_adj (Fin 3) (Fin 3) u v).to_iff

/-- The complete bipartite graph $K_{3,3}$ is not complete. -/
theorem completeBipartiteGraph_three_three_ne_top :
    completeBipartiteGraph (Fin 3) (Fin 3) ≠ ⊤ :=
  ne_top_iff_exists_not_adj.mpr ⟨Sum.inl 0, Sum.inl 1, by simp, by simp⟩

/-- Every vertex of $K_{3,3}$ has degree `3`, so its minimum degree equals `3`. -/
theorem minDegree_completeBipartiteGraph_three_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).minDegree = 3 := by
  have hreg : (completeBipartiteGraph (Fin 3) (Fin 3)).IsRegularOfDegree 3 := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    cases v with
    | inl i =>
      have hs : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset (Sum.inl i) =
          Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext x; cases x <;> simp
      rw [hs, Finset.card_map, Finset.card_fin]
    | inr j =>
      have hs : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset (Sum.inr j) =
          Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext x; cases x <;> simp
      rw [hs, Finset.card_map, Finset.card_fin]
  exact hreg.minDegree_eq

/-- The complete bipartite graph $K_{3,3}$ is $P_5$-free. -/
theorem isInducedSubgraphFree_pathGraph_five_completeBipartiteGraph_three_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).IsInducedSubgraphFree (pathGraph 5) := by
  rintro ⟨f⟩
  have hadj_iff : ∀ {u v : Fin 3 ⊕ Fin 3},
      (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v ↔ u.isLeft ≠ v.isLeft := by
    intro u v
    cases u <;> cases v <;> simp
  have h01 : (f 0).isLeft ≠ (f 1).isLeft :=
    hadj_iff.mp (f.map_adj_iff.mpr (by decide))
  have h12 : (f 1).isLeft ≠ (f 2).isLeft :=
    hadj_iff.mp (f.map_adj_iff.mpr (by decide))
  have h23 : (f 2).isLeft ≠ (f 3).isLeft :=
    hadj_iff.mp (f.map_adj_iff.mpr (by decide))
  have hn03 : (f 0).isLeft = (f 3).isLeft := by
    by_contra hne
    have h03 : (pathGraph 5).Adj 0 3 := f.map_adj_iff.mp (hadj_iff.mpr hne)
    exact (by decide : ¬ (pathGraph 5).Adj 0 3) h03
  cases h0 : (f 0).isLeft <;> cases h1 : (f 1).isLeft <;>
    cases h2 : (f 2).isLeft <;> cases h3 : (f 3).isLeft <;> simp_all

/-- The complete bipartite graph $K_{3,3}$ contains a $4$-cycle. -/
theorem isContained_cycleGraph_four_completeBipartiteGraph_three_three :
    cycleGraph 4 ⊑ completeBipartiteGraph (Fin 3) (Fin 3) :=
  isContained_cycleGraph_four_of_adj (a := Sum.inl 0) (b := Sum.inr 0)
    (c := Sum.inl 1) (d := Sum.inr 1)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-! ### 2. Strict $C_8$-Only Non-$P_5$-Free Witness (`petersenGraph`) -/

/-- The Petersen graph has minimum degree `3`. -/
theorem minDegree_petersenGraph : petersenGraph.minDegree = 3 :=
  isRegularOfDegree_petersenGraph.minDegree_eq

private lemma card_inter_neighborFinset_petersenGraph_eq_zero :
    ∀ u v : Fin 5 × Bool, petersenGraph.Adj u v →
      (petersenGraph.neighborFinset u ∩ petersenGraph.neighborFinset v).card = 0 := by
  decide

private lemma card_inter_neighborFinset_petersenGraph_le_one :
    ∀ u v : Fin 5 × Bool, u ≠ v →
      (petersenGraph.neighborFinset u ∩ petersenGraph.neighborFinset v).card ≤ 1 := by
  decide

/-- The Petersen graph contains no $4$-cycle. -/
theorem not_isContained_cycleGraph_four_petersenGraph : ¬ cycleGraph 4 ⊑ petersenGraph := by
  rintro ⟨f⟩
  have h02 : f 0 ≠ f 2 := f.injective.ne (by decide)
  have h13 : f 1 ≠ f 3 := f.injective.ne (by decide)
  have h01 : petersenGraph.Adj (f 0) (f 1) := f.toHom.map_adj (by decide)
  have h12 : petersenGraph.Adj (f 1) (f 2) := f.toHom.map_adj (by decide)
  have h23 : petersenGraph.Adj (f 2) (f 3) := f.toHom.map_adj (by decide)
  have h30 : petersenGraph.Adj (f 3) (f 0) := f.toHom.map_adj (by decide)
  have hpair : ({f 1, f 3} : Finset (Fin 5 × Bool)) ⊆
      petersenGraph.neighborFinset (f 0) ∩ petersenGraph.neighborFinset (f 2) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_inter.mpr
        ⟨(petersenGraph.mem_neighborFinset _ _).mpr h01,
         (petersenGraph.mem_neighborFinset _ _).mpr h12.symm⟩
    · exact Finset.mem_inter.mpr
        ⟨(petersenGraph.mem_neighborFinset _ _).mpr h30.symm,
         (petersenGraph.mem_neighborFinset _ _).mpr h23⟩
  have h2 : 2 ≤ (petersenGraph.neighborFinset (f 0) ∩ petersenGraph.neighborFinset (f 2)).card := by
    simpa [Finset.card_pair h13] using Finset.card_le_card hpair
  have h1 := card_inter_neighborFinset_petersenGraph_le_one (f 0) (f 2) h02
  omega

/-- The Petersen graph is $P_8$-free. -/
theorem isInducedSubgraphFree_pathGraph_eight_petersenGraph :
    petersenGraph.IsInducedSubgraphFree (pathGraph 8) := by
  rintro ⟨f⟩
  let S : Finset (Fin 5 × Bool) := Finset.univ.image f
  let R : Finset (Fin 5 × Bool) := Finset.univ \ S
  have hScard : S.card = 8 := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]
  have hRcard : R.card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hScard]
  let idx : Fin 6 → Fin 8 := fun k ↦ ⟨k.val + 1, by omega⟩
  have hex : ∀ k : Fin 6, ∃ w : Fin 5 × Bool, w ∈ R ∧ petersenGraph.Adj (f (idx k)) w := by
    intro k
    let pred : Fin 8 := ⟨k.val, by omega⟩
    let succ : Fin 8 := ⟨k.val + 2, by omega⟩
    let T : Finset (Fin 5 × Bool) := {f pred, f succ}
    have hsub : ∀ x ∈ S, petersenGraph.Adj (f (idx k)) x → x ∈ T := by
      intro x hxS hadj
      rw [Finset.mem_image] at hxS
      obtain ⟨j, _, rfl⟩ := hxS
      have hp : (pathGraph 8).Adj (idx k) j := f.map_adj_iff.mp hadj
      rw [pathGraph_adj] at hp
      have hj : j = pred ∨ j = succ := by
        rcases hp with h | h
        · right; exact Fin.ext (by dsimp only [idx, succ] at h ⊢; omega)
        · left; exact Fin.ext (by dsimp only [idx, pred] at h ⊢; omega)
      rcases hj with rfl | rfl <;> simp [T]
    have hTle : T.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have hdeg : T.card < petersenGraph.degree (f (idx k)) := by
      rw [isRegularOfDegree_petersenGraph (f (idx k))]
      omega
    obtain ⟨w, hadj, hwS⟩ := exists_adj_notMem_of_filter_le hsub hdeg
    exact ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwS⟩, hadj⟩
  choose g hgR hgad using hex
  have hsum : (Finset.univ : Finset (Fin 6)).card =
      ∑ z ∈ R, (Finset.univ.filter fun k : Fin 6 ↦ g k = z).card :=
    Finset.card_eq_sum_card_fiberwise fun k _ ↦ hgR k
  have hex_z : ∃ z ∈ R, 3 ≤ (Finset.univ.filter fun k : Fin 6 ↦ g k = z).card := by
    by_contra! hle
    have hbound : ∑ z ∈ R, (Finset.univ.filter fun k : Fin 6 ↦ g k = z).card ≤
        ∑ _z ∈ R, 2 :=
      Finset.sum_le_sum fun z hz ↦ Nat.lt_succ_iff.mp (hle z hz)
    rw [Finset.sum_const, smul_eq_mul, hRcard] at hbound
    rw [Finset.card_fin] at hsum
    omega
  obtain ⟨z, hzR, hzcard⟩ := hex_z
  obtain ⟨T, hTF, hTcard⟩ := Finset.exists_subset_card_eq hzcard
  let e : Fin 3 ↪o Fin 6 := T.orderEmbOfFin hTcard
  have hemem : ∀ i : Fin 3, g (e i) = z := fun i ↦
    (Finset.mem_filter.mp (hTF (T.orderEmbOfFin_mem hTcard i))).2
  have hgap : ∀ a b : Fin 6, a < b → g a = z → g b = z → a.val + 3 ≤ b.val := by
    intro a b hab hga hgb
    have haz : petersenGraph.Adj (f (idx a)) z := hga ▸ hgad a
    have hbz : petersenGraph.Adj (f (idx b)) z := hgb ▸ hgad b
    by_contra! hlt
    have h12 : b.val = a.val + 1 ∨ b.val = a.val + 2 := by
      have : a.val < b.val := hab
      omega
    rcases h12 with h1 | h2
    · have hp : (pathGraph 8).Adj (idx a) (idx b) := by
        rw [pathGraph_adj]; left; dsimp only [idx]; omega
      have hfab : petersenGraph.Adj (f (idx a)) (f (idx b)) := f.map_adj_iff.mpr hp
      have hzmem : z ∈ petersenGraph.neighborFinset (f (idx a)) ∩
          petersenGraph.neighborFinset (f (idx b)) :=
        Finset.mem_inter.mpr
          ⟨(petersenGraph.mem_neighborFinset _ _).mpr haz,
           (petersenGraph.mem_neighborFinset _ _).mpr hbz⟩
      have hpos : 0 < (petersenGraph.neighborFinset (f (idx a)) ∩
          petersenGraph.neighborFinset (f (idx b))).card :=
        Finset.card_pos.mpr ⟨z, hzmem⟩
      have h0 := card_inter_neighborFinset_petersenGraph_eq_zero (f (idx a)) (f (idx b)) hfab
      omega
    · let mid : Fin 8 := ⟨a.val + 2, by omega⟩
      have hp1 : (pathGraph 8).Adj (idx a) mid := by
        rw [pathGraph_adj]; left; rfl
      have hp2 : (pathGraph 8).Adj mid (idx b) := by
        rw [pathGraph_adj]; left; dsimp only [idx, mid]; omega
      have hf1 : petersenGraph.Adj (f (idx a)) (f mid) := f.map_adj_iff.mpr hp1
      have hf2 : petersenGraph.Adj (f mid) (f (idx b)) := f.map_adj_iff.mpr hp2
      have hne_zm : z ≠ f mid := by
        intro heq
        have hmemS : f mid ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ mid)
        exact (Finset.mem_sdiff.mp hzR).2 (heq ▸ hmemS)
      have hne_ab : f (idx a) ≠ f (idx b) :=
        f.injective.ne fun heq ↦ by
          have := congrArg Fin.val heq
          dsimp only [idx] at this
          omega
      have hsub : ({f (idx a), f (idx b)} : Finset (Fin 5 × Bool)) ⊆
          petersenGraph.neighborFinset z ∩ petersenGraph.neighborFinset (f mid) := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_inter.mpr
            ⟨(petersenGraph.mem_neighborFinset _ _).mpr haz.symm,
             (petersenGraph.mem_neighborFinset _ _).mpr hf1.symm⟩
        · exact Finset.mem_inter.mpr
            ⟨(petersenGraph.mem_neighborFinset _ _).mpr hbz.symm,
             (petersenGraph.mem_neighborFinset _ _).mpr hf2⟩
      have h2le : 2 ≤ (petersenGraph.neighborFinset z ∩
          petersenGraph.neighborFinset (f mid)).card := by
        simpa [Finset.card_pair hne_ab] using Finset.card_le_card hsub
      have hle1 := card_inter_neighborFinset_petersenGraph_le_one z (f mid) hne_zm
      omega
  have hg01 := hgap (e 0) (e 1) (e.strictMono (by decide)) (hemem 0) (hemem 1)
  have hg12 := hgap (e 1) (e 2) (e.strictMono (by decide)) (hemem 1) (hemem 2)
  have he2 : (e 2).val < 6 := (e 2).isLt
  omega

/-- The Petersen graph is not $P_5$-free. -/
theorem not_isInducedSubgraphFree_pathGraph_five_petersenGraph :
    ¬ petersenGraph.IsInducedSubgraphFree (pathGraph 5) :=
  not_isInducedSubgraphFree_pathGraph_five_of_adj
    (v₀ := (0, false)) (v₁ := (1, false)) (v₂ := (2, false))
    (v₃ := (2, true)) (v₄ := (4, true))
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The Petersen graph contains an $8$-cycle. -/
theorem isContained_cycleGraph_eight_petersenGraph : cycleGraph 8 ⊑ petersenGraph :=
  isContained_cycleGraph_eight_of_adj
    (v₀ := (0, false)) (v₁ := (1, false)) (v₂ := (2, false)) (v₃ := (3, false))
    (v₄ := (4, false)) (v₅ := (4, true)) (v₆ := (2, true)) (v₇ := (0, true))
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-! ### 3. Minimum-Degree Sharpness Witness ($C_5$) -/

/-- The $5$-cycle has minimum degree `2`. -/
theorem minDegree_cycleGraph_five : (cycleGraph 5).minDegree = 2 :=
  (show (cycleGraph 5).IsRegularOfDegree 2 from
    fun v ↦ cycleGraph_degree_three_le (n := 2) (v := v)).minDegree_eq

/-- The $5$-cycle is $P_5$-free. -/
theorem isInducedSubgraphFree_pathGraph_five_cycleGraph_five :
    (cycleGraph 5).IsInducedSubgraphFree (pathGraph 5) := by
  rintro ⟨f⟩
  have hsurj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, rfl⟩ |>.2
  have hsub : (cycleGraph 5).neighborFinset (f 0) ⊆ {f 1} := by
    intro w hw
    rw [mem_neighborFinset] at hw
    obtain ⟨i, rfl⟩ := hsurj w
    have hp : (pathGraph 5).Adj 0 i := f.map_adj_iff.mp hw
    rw [pathGraph_adj] at hp
    have hi : i = 1 := Fin.ext (by omega)
    simp [hi]
  have hcard : (cycleGraph 5).degree (f 0) ≤ 1 := by
    rw [← card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans (by simp)
  have hdeg : (cycleGraph 5).degree (f 0) = 2 := cycleGraph_degree_three_le (n := 2) (v := f 0)
  omega

/-- The $5$-cycle is $P_8$-free. -/
theorem isInducedSubgraphFree_pathGraph_eight_cycleGraph_five :
    (cycleGraph 5).IsInducedSubgraphFree (pathGraph 8) := by
  rintro ⟨f⟩
  have hle := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_fin] at hle
  omega

/-- The $5$-cycle contains no $4$-cycle. -/
theorem not_isContained_cycleGraph_four_cycleGraph_five :
    ¬ cycleGraph 4 ⊑ cycleGraph 5 := by
  rintro ⟨f⟩
  have h01 : (cycleGraph 5).Adj (f 0) (f 1) := f.toHom.map_adj (by decide)
  have h12 : (cycleGraph 5).Adj (f 1) (f 2) := f.toHom.map_adj (by decide)
  have h23 : (cycleGraph 5).Adj (f 2) (f 3) := f.toHom.map_adj (by decide)
  have h30 : (cycleGraph 5).Adj (f 3) (f 0) := f.toHom.map_adj (by decide)
  have h02 : f 0 ≠ f 2 := f.injective.ne (by decide)
  have h13 : f 1 ≠ f 3 := f.injective.ne (by decide)
  have hnb : ∀ {x y : Fin 5}, (cycleGraph 5).Adj x y → y = x - 1 ∨ y = x + 1 := by
    intro x y hxy
    have hmem : y ∈ (cycleGraph 5).neighborSet x := hxy
    rw [cycleGraph_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    exact hmem
  have step : ∀ {a b c d : Fin 5}, b = a - 1 → d = a + 1 →
      (c = b - 1 ∨ c = b + 1) → (c = d - 1 ∨ c = d + 1) → a ≠ c → False := by
    intro a b c d hb hd hcb hcd hac
    subst hb; subst hd
    have hc1 : c = a - 2 := by
      have h := hcb.resolve_right fun h ↦ hac (by rw [h, sub_add_cancel])
      rwa [sub_sub, show (1 : Fin 5) + 1 = 2 from rfl] at h
    have hc2 : c = a + 2 := by
      have h := hcd.resolve_left fun h ↦ hac (by rw [h, add_sub_cancel_right])
      rwa [add_assoc, show (1 : Fin 5) + 1 = 2 from rfl] at h
    have hadd : a + 0 = a + 4 := calc
      a + 0 = (a - 2) + 2 := by rw [add_zero, sub_add_cancel]
      _ = (a + 2) + 2 := by rw [hc1.symm.trans hc2]
      _ = a + 4 := by rw [add_assoc, show (2 : Fin 5) + 2 = 4 from rfl]
    exact absurd (add_left_cancel hadd).symm (by decide)
  rcases hnb h01 with h1 | h1 <;> rcases hnb h30.symm with h3 | h3
  · exact h13 (h1.trans h3.symm)
  · exact step h1 h3 (hnb h12) (hnb h23.symm) h02
  · exact step h3 h1 (hnb h23.symm) (hnb h12) h02
  · exact h13 (h1.trans h3.symm)

/-- The $5$-cycle contains no $8$-cycle. -/
theorem not_isContained_cycleGraph_eight_cycleGraph_five :
    ¬ cycleGraph 8 ⊑ cycleGraph 5 := by
  rintro ⟨f⟩
  have hle := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_fin] at hle
  omega

end Papers.arxiv_2109_01277
