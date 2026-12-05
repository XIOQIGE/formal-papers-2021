module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Tommaso Traetta,
   "Vertex-regular $1$-factorizations in infinite graphs", arXiv:2106.09468 (v1),
   https://arxiv.org/abs/2106.09468. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_09468.Preliminaries

import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# 1-Factorizations of Infinite Cayley Graphs

This module formalizes Section 3 of Costa and Traetta (`arXiv:2106.09468v1`):

1. **Involution-free Cayley graphs** (`exists_leftRegular_oneFactorization_of_no_involutions`,
   Proposition 3.6): if `G` is an infinite group and `U : Set G` is a connection set
   disjoint from `involutionSet G` with `#U = #G`, then `SimpleGraph.mulCayley U` admits a
   `G`-left-regular (hence `G`-regular) `1`-factorization, constructed by transfinite recursion
   along a well-order on `G` with minimum `1` and initial segments of cardinality `< #G`.
2. **Infinite Cayley graph theorem** (`exists_leftRegular_oneFactorization_cayley`,
   `exists_vertexRegular_oneFactorization_cayley`, Theorem 3.1): if `G` is an infinite group
   and `S : Set G` is a connection set such that `#(S \ involutionSet G : Set G)` is either `0` or
   `#G`, then `SimpleGraph.mulCayley S` admits a `G`-left-regular (and hence `G`-regular)
   `1`-factorization.

## Source correspondence

Corresponds to Theorem 3.1 and Proposition 3.6 of `main.tex` (`arXiv:2106.09468v1`).
-/

public section

namespace Papers.arxiv_2106_09468

open SimpleGraph
open scoped Cardinal

/-! ### 1. Subgraph Matching Extension Helpers -/

section MatchingExtension

private lemma isMatching_iSup_directed {V : Type*} {G : SimpleGraph V} {ι : Type*}
    (M : ι → G.Subgraph) (hM : ∀ i, (M i).IsMatching)
    (hdir : ∀ i j, M i ≤ M j ∨ M j ≤ M i) : (⨆ i, M i).IsMatching := by
  classical
  intro v hv
  rw [Subgraph.verts_iSup, Set.mem_iUnion] at hv
  obtain ⟨i, hi⟩ := hv
  obtain ⟨w, hw, huniq⟩ := hM i hi
  refine ⟨w, ?_, fun y hy ↦ ?_⟩
  · simp only [Subgraph.iSup_adj]
    exact ⟨i, hw⟩
  · simp only [Subgraph.iSup_adj] at hy
    obtain ⟨j, hj⟩ := hy
    rcases hdir i j with hij | hji
    · have hw' : (M j).Adj v w := hij.2 hw
      exact (hM j (hij.1 hi)).unique hj hw'
    · have hj' : (M i).Adj v y := hji.2 hj
      exact huniq y hj'

private lemma leftDiffSet_iSup_subset {G : Type*} [Group G] {ι : Type*}
    (M : ι → (⊤ : SimpleGraph G).Subgraph) {U : Set G}
    (hsub : ∀ i, leftDiffSet (M i).spanningCoe ⊆ U) :
    leftDiffSet (⨆ i, M i).spanningCoe ⊆ U := by
  rintro d ⟨u, v, huv, rfl⟩
  rw [Subgraph.spanningCoe_adj, Subgraph.iSup_adj] at huv
  obtain ⟨i, hi⟩ := huv
  exact hsub i ⟨u, v, hi, rfl⟩

private lemma hasMultiplicityOneDiffs_iSup_directed {G : Type*} [Group G] {ι : Type*}
    (M : ι → (⊤ : SimpleGraph G).Subgraph)
    (hmult : ∀ i, HasMultiplicityOneDiffs (M i).spanningCoe)
    (hdir : ∀ i j, M i ≤ M j ∨ M j ≤ M i) :
    HasMultiplicityOneDiffs (⨆ i, M i).spanningCoe := by
  rw [hasMultiplicityOneDiffs_iff]
  intro u₁ v₁ u₂ v₂ h1 h2 hdiff
  rw [Subgraph.spanningCoe_adj, Subgraph.iSup_adj] at h1 h2
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  rcases hdir i j with hij | hji
  · exact hasMultiplicityOneDiffs_iff.mp (hmult j) u₁ v₁ u₂ v₂ (hij.2 hi) hj hdiff
  · exact hasMultiplicityOneDiffs_iff.mp (hmult i) u₁ v₁ u₂ v₂ hi (hji.2 hj) hdiff

private lemma card_leftDiffSet_le_verts {G : Type*} [Group G]
    {M : (⊤ : SimpleGraph G).Subgraph} (hM : M.IsMatching) :
    #(leftDiffSet M.spanningCoe) ≤ #M.verts := by
  classical
  let f : M.verts → G := fun v ↦ v.1⁻¹ * (hM v.2).choose
  have hsub : leftDiffSet M.spanningCoe ⊆ Set.range f := by
    rintro d ⟨u, v, huv, rfl⟩
    rw [Subgraph.spanningCoe_adj] at huv
    refine ⟨⟨u, huv.fst_mem⟩, ?_⟩
    dsimp [f]
    rw [← (hM huv.fst_mem).choose_spec.2 v huv]
  calc
    #(leftDiffSet M.spanningCoe) ≤ #(Set.range f) := Cardinal.mk_le_mk_of_subset hsub
    _ ≤ #M.verts := Cardinal.mk_range_le

private lemma sup_subgraphOfAdj_isMatching {G : Type*} (M : (⊤ : SimpleGraph G).Subgraph)
    (hM : M.IsMatching) {a b : G} (ha : a ∉ M.verts) (hb : b ∉ M.verts) (hne : a ≠ b) :
    let e : (⊤ : SimpleGraph G).Subgraph := (⊤ : SimpleGraph G).subgraphOfAdj hne
    (M ⊔ e).IsMatching ∧ (M ⊔ e).verts = M.verts ∪ {a, b} := by
  intro e
  have hMe : Disjoint M.verts e.verts := by
    rw [Set.disjoint_left]
    intro x hxM hxe
    rw [SimpleGraph.subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hxe
    rcases hxe with rfl | rfl
    · exact ha hxM
    · exact hb hxM
  have he_match : e.IsMatching := Subgraph.IsMatching.subgraphOfAdj hne
  have hdisj_supp : Disjoint M.support e.support :=
    hMe.mono M.support_subset_verts e.support_subset_verts
  refine ⟨hM.sup he_match hdisj_supp, ?_⟩
  rw [Subgraph.verts_sup, SimpleGraph.subgraphOfAdj_verts]

private lemma leftDiffSet_sup_subgraphOfAdj {G : Type*} [Group G]
    (M : (⊤ : SimpleGraph G).Subgraph) {a b : G} (hne : a ≠ b) :
    let e : (⊤ : SimpleGraph G).Subgraph := (⊤ : SimpleGraph G).subgraphOfAdj hne
    leftDiffSet (M ⊔ e).spanningCoe ⊆ leftDiffSet M.spanningCoe ∪ {a⁻¹ * b, b⁻¹ * a} := by
  intro e d hd
  rw [mem_leftDiffSet_iff] at hd
  obtain ⟨u, v, huv, rfl⟩ := hd
  rw [Subgraph.spanningCoe_adj, Subgraph.sup_adj] at huv
  rcases huv with huv | huv
  · exact Or.inl ⟨u, v, huv, rfl⟩
  · rw [SimpleGraph.subgraphOfAdj_adj, Sym2.eq_iff] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Set.mem_insert _ _)
    · exact Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _))

private lemma hasMultiplicityOneDiffs_sup_subgraphOfAdj {G : Type*} [Group G]
    (M : (⊤ : SimpleGraph G).Subgraph) (hmult : HasMultiplicityOneDiffs M.spanningCoe)
    {a b : G} (hne : a ≠ b) (hdiff : a⁻¹ * b ∉ leftDiffSet M.spanningCoe)
    (hnoinv : a⁻¹ * b ∉ involutionSet G) :
    let e : (⊤ : SimpleGraph G).Subgraph := (⊤ : SimpleGraph G).subgraphOfAdj hne
    HasMultiplicityOneDiffs (M ⊔ e).spanningCoe := by
  intro e
  have hdiff' : b⁻¹ * a ∉ leftDiffSet M.spanningCoe := by
    intro hmem
    apply hdiff
    have hinv := (isConnectionSet_iff.mp (isConnectionSet_leftDiffSet M.spanningCoe)).2 _ hmem
    simpa [mul_inv_rev] using hinv
  have hne_diff : a⁻¹ * b ≠ b⁻¹ * a := by
    intro heq
    apply hnoinv
    rw [mem_involutionSet_iff]
    refine ⟨fun h1 ↦ hne ?_, ?_⟩
    · calc
        a = a * 1 := (mul_one a).symm
        _ = a * (a⁻¹ * b) := by rw [h1]
        _ = b := mul_inv_cancel_left a b
    · calc
        (a⁻¹ * b) * (a⁻¹ * b) = (a⁻¹ * b) * (b⁻¹ * a) := by rw [← heq]
        _ = 1 := by group
  rw [hasMultiplicityOneDiffs_iff]
  intro u₁ v₁ u₂ v₂ h1 h2 heq
  rw [Subgraph.spanningCoe_adj, Subgraph.sup_adj] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact hasMultiplicityOneDiffs_iff.mp hmult u₁ v₁ u₂ v₂ h1 h2 heq
  · rw [SimpleGraph.subgraphOfAdj_adj, Sym2.eq_iff] at h2
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd ⟨u₁, v₁, h1, heq⟩ hdiff
    · exact absurd ⟨u₁, v₁, h1, heq⟩ hdiff'
  · rw [SimpleGraph.subgraphOfAdj_adj, Sym2.eq_iff] at h1
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd ⟨u₂, v₂, h2, heq.symm⟩ hdiff
    · exact absurd ⟨u₂, v₂, h2, heq.symm⟩ hdiff'
  · rw [SimpleGraph.subgraphOfAdj_adj, Sym2.eq_iff] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd heq hne_diff
    · exact absurd heq.symm hne_diff
    · exact ⟨rfl, rfl⟩

private lemma exists_mem_mul_sdiff_of_card_lt {G : Type*} [Group G]
    {U : Set G} (hU : #U = #G) (g : G) {H : Set G} (hH : #H < #G) :
    ∃ z : G, z ∈ (fun u ↦ g * u) '' U \ H := by
  have himg : #((fun u ↦ g * u) '' U) = #G := by
    rw [Cardinal.mk_image_eq (mul_right_injective g), hU]
  by_contra hemp
  rw [not_exists] at hemp
  have hsub : (fun u ↦ g * u) '' U ⊆ H := fun z hz ↦ by
    by_contra hzH
    exact hemp z ⟨hz, hzH⟩
  exact hH.not_ge (himg ▸ Cardinal.mk_le_mk_of_subset hsub)

private lemma exists_mem_compl_of_card_lt {G : Type*}
    {H : Set G} (hH : #H < #G) : ∃ y : G, y ∉ H := by
  by_contra hall
  rw [not_exists] at hall
  have huniv : H = Set.univ := Set.eq_univ_iff_forall.mpr fun y ↦ not_not.mp (hall y)
  have hcard : #H = #G := by rw [huniv, Cardinal.mk_univ]
  exact hH.ne hcard

private lemma card_lt_of_finite_or_le_Iio {G : Type*} [Infinite G] [LinearOrder G]
    (hIio : ∀ g : G, #(Set.Iio g) < #G) {g : G} {S : Set G}
    (hS : S.Finite ∨ #S ≤ #(Set.Iio g)) : #S < #G := by
  rcases hS with hfin | hle
  · exact (Cardinal.lt_aleph0_iff_finite.mpr (Set.finite_coe_iff.mpr hfin)).trans_le
      (Cardinal.aleph0_le_mk G)
  · exact hle.trans_lt (hIio g)

end MatchingExtension

/-! ### 2. Transfinite Construction and Infinite Cayley Graph Theorems -/

section TransfiniteConstruction

private noncomputable def extendBaseStep {G : Type*} [Group G] (U : Set G) :
    (⊤ : SimpleGraph G).Subgraph :=
  let _ := Classical.propDecidable
  if hU : U.Nonempty then
    let z := hU.some
    if hz : (1 : G) ≠ z then (⊤ : SimpleGraph G).subgraphOfAdj hz else ⊥
  else ⊥

private noncomputable def extendVertStep {G : Type*} [Group G] (U : Set G) (g : G)
    (M₀ : (⊤ : SimpleGraph G).Subgraph) : (⊤ : SimpleGraph G).Subgraph :=
  let _ := Classical.propDecidable
  if g ∈ M₀.verts then M₀
  else
    let H := M₀.verts ∪ (fun d ↦ g * d) '' leftDiffSet M₀.spanningCoe
    if hne : (((fun u ↦ g * u) '' U) \ H).Nonempty then
      let z := hne.some
      if hgz : g ≠ z then M₀ ⊔ (⊤ : SimpleGraph G).subgraphOfAdj hgz else M₀
    else M₀

private noncomputable def extendDiffStep {G : Type*} [Group G] (U : Set G) (g : G)
    (M₁ : (⊤ : SimpleGraph G).Subgraph) : (⊤ : SimpleGraph G).Subgraph :=
  let _ := Classical.propDecidable
  if g ∉ U ∨ g ∈ leftDiffSet M₁.spanningCoe then M₁
  else
    let H' := M₁.verts ∪ (fun v ↦ v * g⁻¹) '' M₁.verts
    if hne : (H'ᶜ).Nonempty then
      let y := hne.some
      if hy : y ≠ y * g then M₁ ⊔ (⊤ : SimpleGraph G).subgraphOfAdj hy else M₁
    else M₁

private noncomputable def extendStep {G : Type*} [Group G] (U : Set G) (g : G)
    (M₀ : (⊤ : SimpleGraph G).Subgraph) : (⊤ : SimpleGraph G).Subgraph :=
  let _ := Classical.propDecidable
  if g = 1 then extendBaseStep U else extendDiffStep U g (extendVertStep U g M₀)

/-- Clean finite-or-small-Iio preservation under inserting two points `{a, b}` (or finite sets). -/
private lemma small_insert_two {G : Type*} [LinearOrder G]
    {g : G} {S : Set G} (hS : S.Finite ∨ #S ≤ #(Set.Iio g)) (a b : G) :
    (S ∪ ({a, b} : Set G)).Finite ∨ #(S ∪ ({a, b} : Set G) : Set G) ≤ #(Set.Iio g) := by
  by_cases hIio_fin : (Set.Iio g).Finite
  · left
    have hSfin : S.Finite := by
      rcases hS with hf | hle
      · exact hf
      · rw [← Set.finite_coe_iff, ← Cardinal.lt_aleph0_iff_finite]
        exact hle.trans_lt (Cardinal.lt_aleph0_iff_finite.mpr (Set.finite_coe_iff.mpr hIio_fin))
    exact hSfin.union ((Set.finite_singleton b).insert a)
  · rcases hS with hf | hle
    · exact Or.inl (hf.union ((Set.finite_singleton b).insert a))
    · right
      have hIio_inf : Cardinal.aleph0 ≤ #(Set.Iio g) :=
        not_lt.mp (by rwa [Cardinal.lt_aleph0_iff_finite, Set.finite_coe_iff])
      have hpair : #({a, b} : Set G) ≤ 2 := by
        calc
          #({a, b} : Set G) ≤ #({a} : Set G) + #({b} : Set G) := Cardinal.mk_union_le {a} {b}
          _ = 1 + 1 := by simp
          _ = 2 := by norm_num
      have h2_le : (2 : Cardinal) ≤ #(Set.Iio g) :=
        (by norm_num : (2 : Cardinal) < Cardinal.aleph0).le.trans hIio_inf
      calc
        #(S ∪ ({a, b} : Set G) : Set G) ≤ #S + #({a, b} : Set G) :=
          Cardinal.mk_union_le S ({a, b} : Set G)
        _ ≤ #(Set.Iio g) + 2 := add_le_add hle hpair
        _ = #(Set.Iio g) := by
          rw [Cardinal.add_eq_max hIio_inf, max_eq_left h2_le]

private lemma small_iSup_directed {G : Type*} [LinearOrder G]
    {g : G} (M : Set.Iio g → (⊤ : SimpleGraph G).Subgraph)
    (hsmall : ∀ h : Set.Iio g, (M h).verts.Finite ∨ #(M h).verts ≤ #(Set.Iio h.1)) :
    (⨆ h : Set.Iio g, M h).verts.Finite ∨ #(⨆ h : Set.Iio g, M h).verts ≤ #(Set.Iio g) := by
  rw [Subgraph.verts_iSup]
  by_cases hIio_fin : (Set.Iio g).Finite
  · left
    have _ : Finite (Set.Iio g) := Set.finite_coe_iff.mpr hIio_fin
    refine Set.finite_iUnion fun h ↦ ?_
    rcases hsmall h with hf | hle
    · exact hf
    · rw [← Set.finite_coe_iff, ← Cardinal.lt_aleph0_iff_finite]
      exact hle.trans_lt (Cardinal.lt_aleph0_iff_finite.mpr
        (Set.finite_coe_iff.mpr (hIio_fin.subset (Set.Iio_subset_Iio h.2.le))))
  · right
    have hIio_inf : Cardinal.aleph0 ≤ #(Set.Iio g) :=
      not_lt.mp (by rwa [Cardinal.lt_aleph0_iff_finite, Set.finite_coe_iff])
    have hle_each : ∀ h : Set.Iio g, #(M h).verts ≤ #(Set.Iio g) := fun h ↦ by
      rcases hsmall h with hf | hle
      · exact (Cardinal.lt_aleph0_iff_finite.mpr (Set.finite_coe_iff.mpr hf)).le.trans hIio_inf
      · exact hle.trans (Cardinal.mk_le_mk_of_subset (Set.Iio_subset_Iio h.2.le))
    calc
      #(⋃ h : Set.Iio g, (M h).verts) ≤ Cardinal.sum fun h : Set.Iio g ↦ #(M h).verts :=
        Cardinal.mk_iUnion_le_sum_mk
      _ ≤ #(Set.Iio g) * #(Set.Iio g) := by
        calc
          Cardinal.sum (fun h : Set.Iio g ↦ #(M h).verts) ≤
              Cardinal.sum (fun _ : Set.Iio g ↦ #(Set.Iio g)) :=
            Cardinal.sum_le_sum _ _ hle_each
          _ = #(Set.Iio g) * #(Set.Iio g) := by rw [Cardinal.sum_const']
      _ = #(Set.Iio g) := Cardinal.mul_eq_self hIio_inf

/-- If `G` is an infinite group and `U : Set G` is a connection set disjoint from `involutionSet G`
with `#U = #G`, then `mulCayley U` admits a `G`-left-regular `1`-factorization. -/
theorem exists_leftRegular_oneFactorization_of_no_involutions {G : Type*} [Group G] [Infinite G]
    {U : Set G} (hU_conn : IsConnectionSet U) (hU_disj : Disjoint U (involutionSet G))
    (hU_card : #U = #G) :
    ∃ F : G → SimpleGraph G,
      (mulCayley U).IsKFactorization 1 F ∧ IsLeftRegularFamily G F := by
  classical
  obtain ⟨instLO, instWF, hbot, hlt⟩ := exists_wellOrder_bot_card_Iio_lt G
  let _ : LinearOrder G := instLO
  have _ : WellFoundedLT G := instWF
  let M : G → (⊤ : SimpleGraph G).Subgraph :=
    WellFoundedLT.fix (motive := fun _ ↦ (⊤ : SimpleGraph G).Subgraph)
      fun g f ↦ extendStep U g (⨆ h : Set.Iio g, f h.1 h.2)
  have hM_eq : ∀ g : G, M g = extendStep U g (⨆ h : Set.Iio g, M h.1) := by
    intro g
    dsimp only [M]
    rw [WellFoundedLT.fix_eq]
  have hinv : ∀ g : G,
      (M g).IsMatching ∧
      ((M g).verts.Finite ∨ #(M g).verts ≤ #(Set.Iio g)) ∧
      g ∈ (M g).verts ∧
      (g ∈ U → g ∈ leftDiffSet (M g).spanningCoe) ∧
      leftDiffSet (M g).spanningCoe ⊆ U ∧
      HasMultiplicityOneDiffs (M g).spanningCoe ∧
      (∀ h : G, h ≤ g → M h ≤ M g) := by
    intro g
    induction g using WellFoundedLT.induction with
    | ind g ih =>
      rcases eq_or_lt_of_le (hbot g) with rfl | hg1
      · have hM1 : M 1 = extendBaseStep U := by
          rw [hM_eq 1]
          dsimp only [extendStep]
          split_ifs with h1
          · rfl
          · exact absurd rfl h1
        have hUne : U.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          have hc : (#U : Cardinal) = 0 := by simp [hemp]
          rw [hU_card] at hc
          exact (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk G)).ne' hc
        let z := hUne.some
        have hzU : z ∈ U := hUne.some_mem
        have hz1 : (1 : G) ≠ z := fun h ↦
          (isConnectionSet_iff.mp hU_conn).1 (h ▸ hzU)
        have hM1_eq : M 1 = (⊤ : SimpleGraph G).subgraphOfAdj hz1 := by
          rw [hM1]
          dsimp only [extendBaseStep]
          split_ifs
          rfl
        rw [hM1_eq]
        refine ⟨Subgraph.IsMatching.subgraphOfAdj hz1, Or.inl ?_, ?_, fun h1 ↦ ?_, ?_, ?_, ?_⟩
        · rw [SimpleGraph.subgraphOfAdj_verts]
          exact (Set.finite_singleton z).insert 1
        · rw [SimpleGraph.subgraphOfAdj_verts]
          exact Set.mem_insert 1 _
        · exact absurd h1 (isConnectionSet_iff.mp hU_conn).1
        · rintro d ⟨u, v, huv, rfl⟩
          rw [Subgraph.spanningCoe_adj, SimpleGraph.subgraphOfAdj_adj, Sym2.eq_iff] at huv
          rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simpa using hzU
          · simpa using (isConnectionSet_iff.mp hU_conn).2 _ hzU
        · rw [hasMultiplicityOneDiffs_iff]
          intro u₁ v₁ u₂ v₂ h1 h2 heq
          rw [Subgraph.spanningCoe_adj, SimpleGraph.subgraphOfAdj_adj, Sym2.eq_iff] at h1 h2
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
          · exfalso
            have hinvz : z ∈ involutionSet G := by
              rw [mem_involutionSet_iff]
              refine ⟨hz1.symm, ?_⟩
              have h' : z = z⁻¹ := by simpa using heq
              calc
                z * z = z * z⁻¹ := by nth_rw 2 [h']
                _ = 1 := mul_inv_cancel z
            exact Set.disjoint_left.mp hU_disj hzU hinvz
          · exfalso
            have hinvz : z ∈ involutionSet G := by
              rw [mem_involutionSet_iff]
              refine ⟨hz1.symm, ?_⟩
              have h' : z⁻¹ = z := by simpa using heq
              calc
                z * z = z * z⁻¹ := by nth_rw 2 [← h']
                _ = 1 := mul_inv_cancel z
            exact Set.disjoint_left.mp hU_disj hzU hinvz
          · exact ⟨rfl, rfl⟩
        · intro h hh
          have h1 : h = 1 := le_antisymm hh (hbot h)
          subst h1
          rw [hM1_eq]
      · let M_lt : (⊤ : SimpleGraph G).Subgraph := ⨆ h : Set.Iio g, M h.1
        have hdir_lt : ∀ a b : Set.Iio g, M a.1 ≤ M b.1 ∨ M b.1 ≤ M a.1 := by
          intro a b
          rcases le_total a.1 b.1 with hab | hba
          · exact Or.inl ((ih b.1 b.2).2.2.2.2.2.2 a.1 hab)
          · exact Or.inr ((ih a.1 a.2).2.2.2.2.2.2 b.1 hba)
        have hMlt_match : M_lt.IsMatching :=
          isMatching_iSup_directed (fun h : Set.Iio g ↦ M h.1) (fun h ↦ (ih h.1 h.2).1) hdir_lt
        have hMlt_small : M_lt.verts.Finite ∨ #M_lt.verts ≤ #(Set.Iio g) :=
          small_iSup_directed (fun h : Set.Iio g ↦ M h.1) (fun h ↦ (ih h.1 h.2).2.1)
        have hMlt_diff : leftDiffSet M_lt.spanningCoe ⊆ U :=
          leftDiffSet_iSup_subset (fun h : Set.Iio g ↦ M h.1) (fun h ↦ (ih h.1 h.2).2.2.2.2.1)
        have hMlt_mult : HasMultiplicityOneDiffs M_lt.spanningCoe :=
          hasMultiplicityOneDiffs_iSup_directed (fun h : Set.Iio g ↦ M h.1)
            (fun h ↦ (ih h.1 h.2).2.2.2.2.2.1) hdir_lt
        -- Step 1: M₁ = extendVertStep U g M_lt
        let M₁ := extendVertStep U g M_lt
        have hM1_prop : M₁.IsMatching ∧
            (M₁.verts.Finite ∨ #M₁.verts ≤ #(Set.Iio g)) ∧
            g ∈ M₁.verts ∧
            leftDiffSet M₁.spanningCoe ⊆ U ∧
            HasMultiplicityOneDiffs M₁.spanningCoe ∧
            M_lt ≤ M₁ := by
          by_cases hgM : g ∈ M_lt.verts
          · have hM1_eq : M₁ = M_lt := by
              dsimp only [M₁, extendVertStep]
              split_ifs
              rfl
            rw [hM1_eq]
            exact ⟨hMlt_match, hMlt_small, hgM, hMlt_diff, hMlt_mult, le_rfl⟩
          · let H : Set G := M_lt.verts ∪ (fun d ↦ g * d) '' leftDiffSet M_lt.spanningCoe
            have hMlt_lt : #M_lt.verts < #G := card_lt_of_finite_or_le_Iio hlt hMlt_small
            have hdiff_lt : #((fun d ↦ g * d) '' leftDiffSet M_lt.spanningCoe) < #G := by
              calc
                #((fun d ↦ g * d) '' leftDiffSet M_lt.spanningCoe)
                    ≤ #(leftDiffSet M_lt.spanningCoe) := Cardinal.mk_image_le
                _ ≤ #M_lt.verts := card_leftDiffSet_le_verts hMlt_match
                _ < #G := hMlt_lt
            have hH_lt : #H < #G := by
              have hinf := Cardinal.aleph0_le_mk G
              exact (Cardinal.mk_union_le _ _).trans_lt
                (Cardinal.add_lt_of_lt hinf hMlt_lt hdiff_lt)
            have hne : (((fun u ↦ g * u) '' U) \ H).Nonempty :=
              exists_mem_mul_sdiff_of_card_lt hU_card g hH_lt
            let z := hne.some
            have hz_mem : z ∈ ((fun u ↦ g * u) '' U) \ H := hne.some_mem
            obtain ⟨u, huU, hgu⟩ := hz_mem.1
            have hzH : z ∉ H := hz_mem.2
            have hzM : z ∉ M_lt.verts := fun h ↦ hzH (Or.inl h)
            have hdiff_notMem : g⁻¹ * z ∉ leftDiffSet M_lt.spanningCoe := by
              intro hmem
              apply hzH
              refine Or.inr ⟨g⁻¹ * z, hmem, ?_⟩
              simp
            have hdiff_eq : g⁻¹ * z = u := by
              rw [← hgu]
              simp
            have hgz_ne : g ≠ z := by
              intro heq
              rw [← heq, inv_mul_cancel] at hdiff_eq
              exact (isConnectionSet_iff.mp hU_conn).1 (hdiff_eq ▸ huU)
            have hnoinv : g⁻¹ * z ∉ involutionSet G := by
              rw [hdiff_eq]
              exact fun hinv_u ↦ Set.disjoint_left.mp hU_disj huU hinv_u
            have hM1_eq : M₁ = M_lt ⊔ (⊤ : SimpleGraph G).subgraphOfAdj hgz_ne := by
              dsimp only [M₁, extendVertStep]
              split_ifs
              rfl
            rw [hM1_eq]
            obtain ⟨hmatch1, hverts1⟩ :=
              sup_subgraphOfAdj_isMatching M_lt hMlt_match hgM hzM hgz_ne
            refine ⟨hmatch1, ?_, ?_, ?_, ?_, le_sup_left⟩
            · rw [hverts1]
              exact small_insert_two hMlt_small g z
            · rw [hverts1]
              exact Or.inr (Set.mem_insert g _)
            · intro d hd
              rcases leftDiffSet_sup_subgraphOfAdj M_lt hgz_ne hd with hd0 | hpair
              · exact hMlt_diff hd0
              · rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hpair
                rcases hpair with rfl | rfl
                · rwa [hdiff_eq]
                · have hinvu : u⁻¹ ∈ U := (isConnectionSet_iff.mp hU_conn).2 u huU
                  have heq_inv : z⁻¹ * g = u⁻¹ := by
                    rw [← hdiff_eq, mul_inv_rev, inv_inv]
                  rwa [heq_inv]
            · exact hasMultiplicityOneDiffs_sup_subgraphOfAdj M_lt hMlt_mult hgz_ne
                hdiff_notMem hnoinv
        -- Step 2: M g = extendDiffStep U g M₁
        obtain ⟨hM1_match, hM1_small, hgM1, hM1_diff, hM1_mult, hMlt_le_M1⟩ := hM1_prop
        have hMg_eq : M g = extendDiffStep U g M₁ := by
          rw [hM_eq g]
          dsimp only [extendStep]
          split_ifs with h1
          · exact absurd h1 hg1.ne'
          · rfl
        rw [hMg_eq]
        by_cases hcond : g ∉ U ∨ g ∈ leftDiffSet M₁.spanningCoe
        · have hM2_eq : extendDiffStep U g M₁ = M₁ := by
            dsimp only [extendDiffStep]
            split_ifs
            rfl
          rw [hM2_eq]
          refine ⟨hM1_match, hM1_small, hgM1, fun hgU ↦ ?_, hM1_diff, hM1_mult, ?_⟩
          · exact hcond.resolve_left (not_not.mpr hgU)
          · intro h hh
            rcases eq_or_lt_of_le hh with rfl | hlt_g
            · rw [hMg_eq, hM2_eq]
            · exact (le_iSup (fun k : Set.Iio g ↦ M k.1) ⟨h, hlt_g⟩).trans hMlt_le_M1
        · rw [not_or, not_not] at hcond
          obtain ⟨hgU, hg_not_diff⟩ := hcond
          let H' : Set G := M₁.verts ∪ (fun v ↦ v * g⁻¹) '' M₁.verts
          have hM1_lt : #M₁.verts < #G := card_lt_of_finite_or_le_Iio hlt hM1_small
          have hshift_lt : #((fun v ↦ v * g⁻¹) '' M₁.verts) < #G :=
            (Cardinal.mk_image_le).trans_lt hM1_lt
          have hH'_lt : #H' < #G :=
            (Cardinal.mk_union_le _ _).trans_lt
              (Cardinal.add_lt_of_lt (Cardinal.aleph0_le_mk G) hM1_lt hshift_lt)
          have hne' : (H'ᶜ).Nonempty := by
            obtain ⟨y, hy⟩ := exists_mem_compl_of_card_lt hH'_lt
            exact ⟨y, hy⟩
          let y := hne'.some
          have hyH' : y ∉ H' := hne'.some_mem
          have hyM1 : y ∉ M₁.verts := fun h ↦ hyH' (Or.inl h)
          have hygM1 : y * g ∉ M₁.verts := by
            intro hmem
            apply hyH'
            refine Or.inr ⟨y * g, hmem, ?_⟩
            simp
          have hyg_ne : y ≠ y * g := by
            intro heq
            exact hg1.ne' (by simpa using heq.symm)
          have hdiff_eq' : y⁻¹ * (y * g) = g := by simp
          have hy_not_diff : y⁻¹ * (y * g) ∉ leftDiffSet M₁.spanningCoe := by
            rwa [hdiff_eq']
          have hy_noinv : y⁻¹ * (y * g) ∉ involutionSet G := by
            rw [hdiff_eq']
            exact fun hinv_g ↦ Set.disjoint_left.mp hU_disj hgU hinv_g
          have hM2_eq : extendDiffStep U g M₁ =
              M₁ ⊔ (⊤ : SimpleGraph G).subgraphOfAdj hyg_ne := by
            dsimp only [extendDiffStep]
            split_ifs with hc1
            · exact absurd hc1 fun h ↦ h.elim (fun hnu ↦ hnu hgU) hg_not_diff
            · rfl
          rw [hM2_eq]
          obtain ⟨hmatch2, hverts2⟩ :=
            sup_subgraphOfAdj_isMatching M₁ hM1_match hyM1 hygM1 hyg_ne
          refine ⟨hmatch2, ?_, ?_, fun _ ↦ ?_, ?_, ?_, ?_⟩
          · rw [hverts2]
            exact small_insert_two hM1_small y (y * g)
          · rw [hverts2]
            exact Or.inl hgM1
          · rw [mem_leftDiffSet_iff]
            refine ⟨y, y * g, ?_, hdiff_eq'⟩
            rw [Subgraph.spanningCoe_adj, Subgraph.sup_adj]
            exact Or.inr ((SimpleGraph.subgraphOfAdj_adj (⊤ : SimpleGraph G) hyg_ne _ _).mpr rfl)
          · intro d hd
            rcases leftDiffSet_sup_subgraphOfAdj M₁ hyg_ne hd with hd1 | hpair
            · exact hM1_diff hd1
            · rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hpair
              rcases hpair with rfl | rfl
              · rwa [hdiff_eq']
              · have heq_inv : (y * g)⁻¹ * y = g⁻¹ := by group
                rw [heq_inv]
                exact (isConnectionSet_iff.mp hU_conn).2 g hgU
          · exact hasMultiplicityOneDiffs_sup_subgraphOfAdj M₁ hM1_mult hyg_ne
              hy_not_diff hy_noinv
          · intro h hh
            rcases eq_or_lt_of_le hh with rfl | hlt_g
            · rw [hMg_eq, hM2_eq]
            · exact ((le_iSup (fun k : Set.Iio g ↦ M k.1) ⟨h, hlt_g⟩).trans hMlt_le_M1).trans
                le_sup_left
  -- Final union M_final = ⨆ g : G, M g
  let M_final : (⊤ : SimpleGraph G).Subgraph := ⨆ g : G, M g
  have hdir_all : ∀ a b : G, M a ≤ M b ∨ M b ≤ M a := fun a b ↦ by
    rcases le_total a b with hab | hba
    · exact Or.inl ((hinv b).2.2.2.2.2.2 a hab)
    · exact Or.inr ((hinv a).2.2.2.2.2.2 b hba)
  have hMfinal_match : M_final.IsMatching :=
    isMatching_iSup_directed M (fun g ↦ (hinv g).1) hdir_all
  have hMfinal_span : M_final.IsSpanning := by
    intro g
    rw [Subgraph.verts_iSup, Set.mem_iUnion]
    exact ⟨g, (hinv g).2.2.1⟩
  have hMfinal_perf : M_final.IsPerfectMatching := ⟨hMfinal_match, hMfinal_span⟩
  have hMfinal_kfactor : (⊤ : SimpleGraph G).IsKFactor M_final.spanningCoe 1 := by
    refine ⟨le_top, fun v ↦ ?_⟩
    obtain ⟨w, hw, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hMfinal_perf v
    have hns : M_final.spanningCoe.neighborSet v = {w} := by
      ext u
      rw [mem_neighborSet, Subgraph.spanningCoe_adj, Set.mem_singleton_iff]
      exact ⟨fun hu ↦ huniq u hu, fun hu ↦ hu ▸ hw⟩
    rw [hns, Set.encard_singleton, Nat.cast_one]
  have hMfinal_diff : leftDiffSet M_final.spanningCoe = U := by
    apply le_antisymm
    · exact leftDiffSet_iSup_subset M (fun g ↦ (hinv g).2.2.2.2.1)
    · intro g hgU
      obtain ⟨u, v, huv, rfl⟩ := (hinv g).2.2.2.1 hgU
      refine ⟨u, v, ?_, rfl⟩
      rw [Subgraph.spanningCoe_adj, Subgraph.iSup_adj]
      exact ⟨u⁻¹ * v, huv⟩
  have hMfinal_mult : HasMultiplicityOneDiffs M_final.spanningCoe :=
    hasMultiplicityOneDiffs_iSup_directed M (fun g ↦ (hinv g).2.2.2.2.2.1) hdir_all
  obtain ⟨hfac, hreg⟩ :=
    exists_leftRegular_oneFactorization_of_baseFactor hMfinal_kfactor hMfinal_mult
  rw [hMfinal_diff] at hfac
  exact ⟨fun g ↦ M_final.spanningCoe.map (MulAction.toPerm g).toEmbedding, hfac, hreg⟩

/-- `G`-regular form of `exists_leftRegular_oneFactorization_of_no_involutions`: if `G` is an
infinite group and `U : Set G` is a connection set disjoint from `involutionSet G` with `#U = #G`,
then `mulCayley U` admits a `G`-regular `1`-factorization. -/
theorem exists_vertexRegular_oneFactorization_of_no_involutions {G : Type*} [Group G] [Infinite G]
    {U : Set G} (hU_conn : IsConnectionSet U) (hU_disj : Disjoint U (involutionSet G))
    (hU_card : #U = #G) :
    ∃ F : G → SimpleGraph G,
      (mulCayley U).IsKFactorization 1 F ∧ IsVertexRegularFamily G F := by
  obtain ⟨F, hF, hreg⟩ :=
    exists_leftRegular_oneFactorization_of_no_involutions hU_conn hU_disj hU_card
  exact ⟨F, hF, hreg.isVertexRegularFamily⟩

section

universe u

/-- If `G` is an infinite group and `S : Set G` is a connection set such that
`#(S \ involutionSet G : Set G)` is either `0` or `#G`, then `SimpleGraph.mulCayley S` admits a
`G`-left-regular `1`-factorization. -/
theorem exists_leftRegular_oneFactorization_cayley {G : Type u} [Group G] [Infinite G]
    {S : Set G} (hS : IsConnectionSet S)
    (hcard : #(S \ involutionSet G : Set G) = 0 ∨ #(S \ involutionSet G : Set G) = #G) :
    ∃ (ι : Type u) (F : ι → SimpleGraph G),
      (mulCayley S).IsKFactorization 1 F ∧ IsLeftRegularFamily G F := by
  rcases hcard with h0 | hG
  · have hsub : S ⊆ involutionSet G := by
      have hemp : (S \ involutionSet G : Set G) = ∅ := by
        rwa [Cardinal.mk_eq_zero_iff, Set.isEmpty_coe_sort] at h0
      exact Set.sdiff_eq_empty.mp hemp
    obtain ⟨F, hF, hreg⟩ := exists_leftRegular_oneFactorization_of_subset_involutionSet hsub
    exact ⟨↥S, F, hF, hreg⟩
  · let S₁ : Set G := S ∩ involutionSet G
    let U : Set G := S \ involutionSet G
    have hS₁ : S₁ ⊆ involutionSet G := Set.inter_subset_right
    have hU_conn : IsConnectionSet U := hS.sdiff isConnectionSet_involutionSet
    have hU_disj : Disjoint U (involutionSet G) := disjoint_sdiff_self_left
    obtain ⟨F₁, hF₁, hreg₁⟩ := exists_leftRegular_oneFactorization_of_subset_involutionSet hS₁
    obtain ⟨F₂, hF₂, hreg₂⟩ :=
      exists_leftRegular_oneFactorization_of_no_involutions hU_conn hU_disj hG
    let F : ↥S₁ ⊕ G → SimpleGraph G := Sum.elim F₁ F₂
    have hSunion : S₁ ∪ U = S := Set.inter_union_sdiff S (involutionSet G)
    have hmul_union : mulCayley S = mulCayley S₁ ⊔ mulCayley U := by
      rw [← hSunion, mulCayley_union]
    refine ⟨↥S₁ ⊕ G, F, ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩, ?_⟩
    · rcases i with s | g
      · exact (hF₁.isKFactor s).mono_graph (hmul_union ▸ le_sup_left)
      · exact (hF₂.isKFactor g).mono_graph (hmul_union ▸ le_sup_right)
    · rcases i with s₁ | g₁ <;> rcases j with s₂ | g₂
      · exact hF₁.pairwise_disjoint (fun h ↦ hij (congrArg Sum.inl h))
      · rw [disjoint_iff]
        ext u v
        simp only [inf_adj, bot_adj, iff_false, not_and, F, Sum.elim_inl, Sum.elim_inr]
        intro h1 h2
        have hm1 : (mulCayley S₁).Adj u v := (hF₁.isKFactor s₁).le h1
        have hm2 : (mulCayley U).Adj u v := (hF₂.isKFactor g₂).le h2
        rw [mulCayley_adj_iff_of_isConnectionSet (isConnectionSet_of_subset_involutionSet hS₁)]
          at hm1
        rw [mulCayley_adj_iff_of_isConnectionSet hU_conn] at hm2
        exact hm2.2 hm1.2
      · rw [disjoint_iff]
        ext u v
        simp only [inf_adj, bot_adj, iff_false, not_and, F, Sum.elim_inl, Sum.elim_inr]
        intro h1 h2
        have hm1 : (mulCayley U).Adj u v := (hF₂.isKFactor g₁).le h1
        have hm2 : (mulCayley S₁).Adj u v := (hF₁.isKFactor s₂).le h2
        rw [mulCayley_adj_iff_of_isConnectionSet hU_conn] at hm1
        rw [mulCayley_adj_iff_of_isConnectionSet (isConnectionSet_of_subset_involutionSet hS₁)]
          at hm2
        exact hm1.2 hm2.2
      · exact hF₂.pairwise_disjoint (fun h ↦ hij (congrArg Sum.inr h))
    · rw [hmul_union, ← hF₁.iSup_eq, ← hF₂.iSup_eq]
      apply le_antisymm
      · exact iSup_le fun i ↦ by
          rcases i with s | g
          · exact (le_iSup F₁ s).trans le_sup_left
          · exact (le_iSup F₂ g).trans le_sup_right
      · refine sup_le (iSup_le fun s ↦ le_iSup F (Sum.inl s))
          (iSup_le fun g ↦ le_iSup F (Sum.inr g))
    · rw [isLeftRegularFamily_iff]
      intro g i
      rcases i with s | x
      · obtain ⟨s', hs'⟩ := (isLeftRegularFamily_iff.mp hreg₁) g s
        exact ⟨Sum.inl s', hs'⟩
      · obtain ⟨x', hx'⟩ := (isLeftRegularFamily_iff.mp hreg₂) g x
        exact ⟨Sum.inr x', hx'⟩

/-- `G`-regular form of `exists_leftRegular_oneFactorization_cayley`: if `G` is an infinite group
and `S : Set G` is a connection set such that `#(S \ involutionSet G : Set G)` is either `0` or
`#G`, then `SimpleGraph.mulCayley S` admits a `G`-regular `1`-factorization. -/
theorem exists_vertexRegular_oneFactorization_cayley {G : Type u} [Group G] [Infinite G]
    {S : Set G} (hS : IsConnectionSet S)
    (hcard : #(S \ involutionSet G : Set G) = 0 ∨ #(S \ involutionSet G : Set G) = #G) :
    ∃ (ι : Type u) (F : ι → SimpleGraph G),
      (mulCayley S).IsKFactorization 1 F ∧ IsVertexRegularFamily G F := by
  obtain ⟨ι, F, hF, hreg⟩ := exists_leftRegular_oneFactorization_cayley hS hcard
  exact ⟨ι, F, hF, hreg.isVertexRegularFamily⟩

end

end TransfiniteConstruction

end Papers.arxiv_2106_09468
