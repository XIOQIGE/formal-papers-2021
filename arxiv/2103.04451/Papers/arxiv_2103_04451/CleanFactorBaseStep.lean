module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Crespelle, Matthieu Latapy, Thi
   Ha Duong Phan, "On the Termination of Some Biclique Operators on Multipartite Graphs",
   arXiv:2103.04451v1, https://arxiv.org/abs/2103.04451v1, DOI:
   https://doi.org/10.1016/j.dam.2015.02.006. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04451.CleanFactorStepHelpers

/-!
# Clean-Factor Bijection Induction: Base Cases (`k = 2, 3`)

Proves the `k = 2` base invariants (`cleanHN_two`, `cleanHTar_two`, `cleanHInj_two`,
`cleanHSur_two`) from Lemma 2 and proves the `k = 3` initialisation step
(`cleanHN_three`, `cleanHTar_three`, `cleanHInj_three`, `cleanHSur_three`) of Theorem 1.

## Main declarations

- `cleanHN_two`, `cleanHTar_two`, `cleanHInj_two`, `cleanHSur_two`.
- `cleanHN_three`, `cleanHTar_three`, `cleanHInj_three`, `cleanHSur_three`.

## Source correspondence

- `Multipartie.tex` (`arXiv:2103.04451v1`):
  - Theorem 1 (lines 541–625): `k = 2` reduction and initialisation step `k = 3`
    (`H_N(3)`, `H_tar(3)`, `H_inj(3)`, `H_sur(3)`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_04451

open SimpleGraph

universe u

section BaseTwo

variable {W₀ : Type u} [Fintype W₀] (H : OrderedPartiteGraph W₀ 2)

/-- `H_N(2)` holds vacuously since there is no `j` with `2 ≤ j < 2`. -/
theorem cleanHN_two : CleanHN H 2 := by
  rw [cleanHN_iff]; exact fun _ _ _ _ hj2 hjk ↦ by omega

/-- `H_tar(2)` follows from Lemma 2. -/
theorem cleanHTar_two : CleanHTar H 2 := by
  rw [cleanHTar_iff]
  intro P hP x hx
  refine ⟨fun j hj1 hj2 ↦ ?_, fun j₁ j₂ hj1 hj12 hj2 ↦ by omega⟩
  obtain rfl : j = 1 := by omega
  rw [cleanCharO_one]
  exact cleanNbr0_mem_nonSimpleFamilyInters_of_mem_part_two H le_rfl hP hx

/-- `H_inj(2)` follows from the injectivity of `levels012Equiv`. -/
theorem cleanHInj_two : CleanHInj H 2 := by
  rw [cleanHInj_iff]
  intro P hP x y hx hy hseq
  have hO : cleanCharO H P hP x 1 = cleanCharO H P hP y 1 := by
    have h0 := congrArg (fun L ↦ L[0]?) hseq
    simpa [cleanCharSeq_def] using h0
  rw [cleanCharO_one, cleanCharO_one] at hO
  have hxEq : levels012Equiv H P hP ⟨x, hx⟩ = levels012Equiv H P hP ⟨y, hy⟩ := by
    apply Subtype.ext
    rw [levels012Equiv_apply, levels012Equiv_apply]
    exact hO
  exact congrArg Subtype.val ((levels012Equiv H P hP).injective hxEq)

/-- `H_sur(2)` follows from the surjectivity of `levels012Equiv`. -/
theorem cleanHSur_two : CleanHSur H 2 := by
  rw [cleanHSur_iff]
  intro O _ hOmem
  have hs : (factorSeries cleanFactorCandidates H 2).isSome :=
    (isSome_cleanFactorSeries_two_iff H).mpr ⟨O 0, hOmem 0⟩
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨⟨x, hx⟩, hxEq⟩ := (levels012Equiv H P hP).surjective ⟨O 0, hOmem 0⟩
  refine ⟨P, hP, x, hx, fun i ↦ ?_⟩
  obtain rfl : i = 0 := Fin.ext (by omega)
  have hxVal := congrArg Subtype.val hxEq
  rw [levels012Equiv_apply] at hxVal
  simpa [cleanCharO_one] using hxVal

end BaseTwo

section BaseThree

variable {W₀ : Type u} [Fintype W₀] (H : OrderedPartiteGraph W₀ 2)

/-- `H_N(3)`: for every `x ∈ V_3`, `N_2(x) = W_2(x)`. -/
theorem cleanHN_three : CleanHN H 3 := by
  classical
  rw [cleanHN_iff]
  intro P hP x hx j hj2 hjk
  obtain rfl : j = 2 := by omega
  have hs2 := isSome_factorSeries_of_succ_eq_some (by omega : 1 ≤ 2) hP
  obtain ⟨P₂, hP₂⟩ := Option.isSome_iff_exists.mp hs2
  ext y
  rw [OrderedPartiteGraph.mem_levelNbr_iff, cleanWSet_two_iff (h2 := by omega)]
  constructor
  · rintro ⟨hadj, hypart⟩
    refine ⟨hypart, ?_, ?_⟩
    · have hyN : y ∈ P.graph.levelNbrFinset ⟨2, by omega⟩ x :=
        P.graph.mem_levelNbrFinset.mpr ⟨hadj, hypart⟩
      rw [cleanNbr0_eq_iInter H (i := 3) (by omega) le_rfl hP hx]
      exact fun u hu ↦ mem_finsetInter.mp hu y hyN
    · have hKeq : containing (baseFamily H) (cleanCharO H P hP x 2) =
          finsetInter (fun a ↦ containing (baseFamily H) (cleanNbr0 H P hP a))
            (P.graph.levelNbrFinset ⟨2, by omega⟩ x) := by
        rw [containing_cleanCharO_eq_iInter H (by omega) (by omega) hP x]
        ext z; simp only [mem_finsetInter, OrderedPartiteGraph.mem_levelNbrFinset]
        exact forall₂_congr fun a ha ↦ by
          rw [cleanNbr1_eq_containing_cleanNbr0_of_mem_part_two H (by omega) hP ha.2]
      have hO2 : cleanCharO H P hP x 2 ∈ familyClosure (baseFamily H) :=
        cleanCharO_mem_familyClosure H (by omega) (by omega) (by omega) (by omega) hP hx
      exact subset_of_iInter_containing_eq hO2 hKeq.symm y
        (P.graph.mem_levelNbrFinset.mpr ⟨hadj, hypart⟩)
  · rintro ⟨hypart, hsub0, hsub2⟩
    refine ⟨?_, hypart⟩
    have hKsub : cleanNbr1 H P hP x ⊆ cleanNbr1 H P hP y := by
      rw [← containing_cleanCharO_pred_eq_cleanNbr1 H (by omega) le_rfl hP hx,
        show (3 - 1 : ℕ) = 2 from rfl,
        cleanNbr1_eq_containing_cleanNbr0_of_mem_part_two H (by omega) hP hypart]
      exact containing_anti hsub2
    obtain ⟨X, S, rfl, hSsub, hScard, hcom, hXeq, hN⟩ :=
      exists_cand_data_of_mem_part_last H (by omega : 1 ≤ 2) hP₂ hP hx
    obtain ⟨y', hy'part, rfl⟩ := exists_cleanSeriesStepEmbed_of_mem_part_of_lt H hP₂ hP
      (j := 2) (by omega) hypart
    suffices hy'S : y' ∈ S by
      have hy'N : cleanSeriesStepEmbed H hP₂ hP y' ∈ P.graph.levelNbrFinset ⟨2, by omega⟩
          (cleanSeriesStepIso H hP₂ hP (Sum.inr X)) := by
        rw [hN]; exact Finset.mem_map.mpr ⟨y', hy'S, rfl⟩
      exact (P.graph.mem_levelNbrFinset.mp hy'N).1
    have hadj_com : ∀ w ∈ P₂.graph.commonNbrFinset S, P₂.graph.graph.Adj y' w := by
      intro w hw
      obtain ⟨q, hq⟩ := P₂.graph.exists_mem_part w
      have hwcom := P₂.graph.mem_commonNbrFinset.mp hw
      obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      fin_cases q
      · obtain ⟨u, hu⟩ := exists_cleanSeriesEmbedBase_of_mem_part_zero H hP₂ hq
        have hu_x : u ∈ cleanNbr0 H P hP (cleanSeriesStepIso H hP₂ hP (Sum.inr X)) := by
          rw [mem_cleanNbr0, cleanSeriesEmbedBase_step H hP₂ hP, stepIso_inr_adj_stepEmbed_iff,
            ← Finset.mem_coe, hXeq]
          exact Or.inr (hu ▸ hw)
        have hu_y := hsub0 hu_x
        rw [mem_cleanNbr0, cleanSeriesEmbedBase_step H hP₂ hP, cleanSeriesStepEmbed_adj_iff,
          hu] at hu_y
        exact hu_y
      · obtain ⟨z, hz⟩ := exists_cleanSeriesEmbedBase_of_mem_part_one H hP₂ (h1 := by omega) hq
        have hz_x : z ∈ cleanNbr1 H P hP (cleanSeriesStepIso H hP₂ hP (Sum.inr X)) := by
          rw [mem_cleanNbr1, cleanSeriesEmbedBase_step H hP₂ hP, stepIso_inr_adj_stepEmbed_iff,
            ← Finset.mem_coe, hXeq]
          exact Or.inr (hz ▸ hw)
        have hz_y := hKsub hz_x
        rw [mem_cleanNbr1, cleanSeriesEmbedBase_step H hP₂ hP, cleanSeriesStepEmbed_adj_iff,
          hz] at hz_y
        exact hz_y
      · exact absurd (hwcom s₀ hs₀) (P₂.graph.not_adj_of_mem_part (hSsub hs₀) hq)
    have hcom_eq : P₂.graph.commonNbrFinset (insert y' S) = P₂.graph.commonNbrFinset S := by
      apply Finset.Subset.antisymm (P₂.graph.commonNbrFinset_anti (Finset.subset_insert _ _))
      intro w hw; rw [P₂.graph.mem_commonNbrFinset]; intro a ha
      rcases Finset.mem_insert.mp ha with rfl | haS
      · exact hadj_com w hw
      · exact (P₂.graph.mem_commonNbrFinset.mp hw) a haS
    have hXcand := (mem_maximalCandidates_iff.mp X.2).1
    obtain ⟨S₀, hS₀sub, hS₀c, -, hX₀eq, h1c, h0c⟩ := mem_cleanFactorCandidates_three_iff.mp hXcand
    have hS_eq := set_eq_of_union_commonNbrFinset hSsub (Finset.card_pos.mp (by omega)) hS₀sub
      (Finset.card_pos.mp (by omega)) (hXeq.symm.trans hX₀eq)
    subst hS_eq
    have hcom0 : P₂.graph.commonLevelNbrFinset (insert y' S) 0 =
        P₂.graph.commonLevelNbrFinset S 0 := by
      ext w; simp only [OrderedPartiteGraph.mem_commonLevelNbrFinset, Finset.mem_insert]
      exact and_congr_right fun _ ↦ ⟨fun h a ha ↦ h a (.inr ha),
        fun h a ha ↦ ha.elim (fun ha' ↦ ha' ▸ hadj_com w (P₂.graph.mem_commonNbrFinset.mpr h))
          (h a)⟩
    have hcom1 : P₂.graph.commonLevelNbrFinset (insert y' S) 1 =
        P₂.graph.commonLevelNbrFinset S 1 := by
      ext w; simp only [OrderedPartiteGraph.mem_commonLevelNbrFinset, Finset.mem_insert]
      exact and_congr_right fun _ ↦ ⟨fun h a ha ↦ h a (.inr ha),
        fun h a ha ↦ ha.elim (fun ha' ↦ ha' ▸ hadj_com w (P₂.graph.mem_commonNbrFinset.mpr h))
          (h a)⟩
    have hX'mem : insert y' S ∪ P₂.graph.commonNbrFinset (insert y' S) ∈
        cleanFactorCandidates P₂.graph := by
      rw [mem_cleanFactorCandidates_three_iff]
      refine ⟨insert y' S, ?_, le_trans hScard (Finset.card_le_card (Finset.subset_insert _ _)),
        by rw [hcom_eq]; exact hcom, Finset.coe_union _ _, by rw [hcom1]; exact h1c,
        by rw [hcom0]; exact h0c⟩
      intro v hv; rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv) with rfl | hvS
      exacts [hy'part, hSsub hvS]
    have hX'sub := (mem_maximalCandidates_iff.mp X.2).2 _ hX'mem (by
      intro w hw
      have hw' : w ∈ (X.1 : Set P₂.Vertex) := hw
      rw [hXeq] at hw'
      rcases hw' with hwS | hwcom
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hwS)
      · exact Finset.mem_union_right _ (hcom_eq ▸ hwcom))
    have hy'mem : y' ∈ (X.1 : Set P₂.Vertex) :=
      hX'sub (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    rw [hXeq] at hy'mem
    exact hy'mem.resolve_right fun hy'com ↦ by
      obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      rw [Finset.mem_coe, OrderedPartiteGraph.mem_commonNbrFinset] at hy'com
      exact P₂.graph.not_adj_of_mem_part (hSsub hs₀) hy'part (hy'com s₀ hs₀)

/-- `H_tar(3)`: for every `x ∈ V_3`, `O₁(x) ⊂ O₂(x)` and both lie in
`nonSimpleFamilyInters (baseFamily H)`. -/
theorem cleanHTar_three : CleanHTar H 3 := by
  rw [cleanHTar_iff]
  intro P hP x hx
  have hW : P.graph.levelNbr ⟨2, by omega⟩ x = cleanWSet H P hP x 2 :=
    (cleanHN_iff H 3).mp (cleanHN_three H) hP hx (j := 2) (by omega) (by omega)
  have h2card : 2 ≤ (P.graph.levelNbrFinset ⟨2, by omega⟩ x).card :=
    two_le_card_levelNbrFinset_pred H (by omega) hP hx
  obtain ⟨a, ha⟩ := Finset.card_pos.mp
    (by omega : 0 < (P.graph.levelNbrFinset ⟨2, by omega⟩ x).card)
  have haW : a ∈ cleanWSet H P hP x 2 := by
    rw [← hW, OrderedPartiteGraph.mem_levelNbr_iff]
    exact P.graph.mem_levelNbrFinset.mp ha
  rw [cleanWSet_two_iff (h2 := by omega)] at haW
  have hsub12 : cleanCharO H P hP x 1 ⊆ cleanCharO H P hP x 2 := by
    rw [cleanCharO_one]; exact haW.2.1.trans haW.2.2
  have hne12 : cleanCharO H P hP x 1 ≠ cleanCharO H P hP x 2 := by
    intro heq
    rw [cleanCharO_one] at heq
    obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := Finset.one_lt_card.mp h2card
    have hw₁ : a₁ ∈ cleanWSet H P hP x 2 := by
      rw [← hW, OrderedPartiteGraph.mem_levelNbr_iff]; exact P.graph.mem_levelNbrFinset.mp ha₁
    have hw₂ : a₂ ∈ cleanWSet H P hP x 2 := by
      rw [← hW, OrderedPartiteGraph.mem_levelNbr_iff]; exact P.graph.mem_levelNbrFinset.mp ha₂
    rw [cleanWSet_two_iff (h2 := by omega), ← heq] at hw₁ hw₂
    have hOeq : cleanNbr0 H P hP a₁ = cleanNbr0 H P hP a₂ :=
      (Finset.Subset.antisymm hw₁.2.2 hw₁.2.1).trans (Finset.Subset.antisymm hw₂.2.1 hw₂.2.2)
    have hP₂ := isSome_factorSeries_of_le (cand := cleanFactorCandidates) (H := H)
      (by omega : 1 ≤ 2) (by omega : 2 ≤ 3) (by rw [hP]; rfl)
    obtain ⟨P₂, hP₂eq⟩ := Option.isSome_iff_exists.mp hP₂
    obtain ⟨b₁, hb₁, rfl⟩ := exists_cleanSeriesLift_of_mem_part H (by omega : 2 ≤ 3) hP₂eq hP
      (j := 2) (by omega) hw₁.1
    obtain ⟨b₂, hb₂, rfl⟩ := exists_cleanSeriesLift_of_mem_part H (by omega : 2 ≤ 3) hP₂eq hP
      (j := 2) (by omega) hw₂.1
    rw [cleanNbr0_cleanSeriesLift, cleanNbr0_cleanSeriesLift] at hOeq
    have hb_eq_sub : levels012Equiv H P₂ hP₂eq ⟨b₁, hb₁⟩ =
        levels012Equiv H P₂ hP₂eq ⟨b₂, hb₂⟩ := by
      apply Subtype.ext
      rw [levels012Equiv_apply, levels012Equiv_apply]
      exact hOeq
    have hb_eq := congrArg Subtype.val ((levels012Equiv H P₂ hP₂eq).injective hb_eq_sub)
    exact hne (congrArg _ hb_eq)
  have hss12 : cleanCharO H P hP x 1 ⊂ cleanCharO H P hP x 2 :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub12, hne12⟩
  have hO1_card : 2 ≤ (cleanCharO H P hP x 1).card := by
    rw [cleanCharO_one]; exact two_le_card_cleanNbr0_of_mem_part_three H hP hx
  have hO2_card : 2 ≤ (cleanCharO H P hP x 2).card :=
    hO1_card.trans (Finset.card_le_card hsub12)
  have hK2_card : 2 ≤ (containing (baseFamily H) (cleanCharO H P hP x 2)).card := by
    rw [containing_cleanCharO_pred_eq_cleanNbr1 H (by omega) le_rfl hP hx]
    exact two_le_card_cleanNbr1_of_mem_part_last H (by omega) hP hx
  have hK1_card : 2 ≤ (containing (baseFamily H) (cleanCharO H P hP x 1)).card :=
    hK2_card.trans (Finset.card_le_card (containing_anti hsub12))
  refine ⟨fun j hj1 hj3 ↦ ?_, fun j₁ j₂ hj1 hj12 hj2 ↦ ?_⟩
  · have hcl := cleanCharO_mem_familyClosure H hj1 (by omega) (by omega) (by omega) hP hx
    rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
    · exact mem_nonSimpleFamilyInters_iff.mpr ⟨hcl, hO1_card, hK1_card⟩
    · exact mem_nonSimpleFamilyInters_iff.mpr ⟨hcl, hO2_card, hK2_card⟩
  · obtain rfl : j₁ = 1 := by omega
    obtain rfl : j₂ = 2 := by omega
    exact hss12

/-- `H_inj(3)`: `cleanCharSeq` is injective on `V_3`. -/
theorem cleanHInj_three : CleanHInj H 3 := by
  rw [cleanHInj_iff]
  intro P hP x y hx hy hseq
  have h1 : cleanCharO H P hP x 1 = cleanCharO H P hP y 1 := by
    have h := congrArg (fun L ↦ L[0]?) hseq
    simpa [cleanCharSeq_def] using h
  have h2 : cleanCharO H P hP x 2 = cleanCharO H P hP y 2 := by
    have h := congrArg (fun L ↦ L[1]?) hseq
    simpa [cleanCharSeq_def] using h
  apply eq_of_levelNbr_pred_eq H (by omega) hP hx hy
  change P.graph.levelNbr ⟨2, by omega⟩ x = P.graph.levelNbr ⟨2, by omega⟩ y
  rw [(cleanHN_iff H 3).mp (cleanHN_three H) hP hx (j := 2) (by omega) (by omega),
    (cleanHN_iff H 3).mp (cleanHN_three H) hP hy (j := 2) (by omega) (by omega)]
  ext z
  rw [cleanWSet_two_iff (h2 := by decide), cleanWSet_two_iff (h2 := by decide)]
  rw [cleanCharO_one, cleanCharO_one] at h1
  rw [h1, h2]

/-- `H_sur(3)`: every strict `2`-chain `O 0 ⊂ O 1` in `nonSimpleFamilyInters (baseFamily H)` is
realized by some `x ∈ V_3`. -/
theorem cleanHSur_three : CleanHSur H 3 := by
  classical
  rw [cleanHSur_iff]
  intro O hOmono hOmem
  have hO1_mem := hOmem 0
  have hO2_mem := hOmem 1
  have hO12 : O 0 ⊂ O 1 := hOmono (by decide : (0 : Fin 2) < 1)
  have hs2 : (factorSeries cleanFactorCandidates H 2).isSome :=
    (isSome_cleanFactorSeries_two_iff H).mpr ⟨O 0, hO1_mem⟩
  obtain ⟨P₂, hP₂⟩ := Option.isSome_iff_exists.mp hs2
  let Y : Finset P₂.Vertex := (P₂.graph.partFinset ⟨2, Nat.lt_succ_self 2⟩).filter fun y ↦
    O 0 ⊆ cleanNbr0 H P₂ hP₂ y ∧ cleanNbr0 H P₂ hP₂ y ⊆ O 1
  have hYsub : (Y : Set P₂.Vertex) ⊆ P₂.graph.part ⟨2, Nat.lt_succ_self 2⟩ := fun y hy ↦
    P₂.graph.mem_partFinset.mp (Finset.mem_filter.mp hy).1
  obtain ⟨⟨y₁, hy₁⟩, hy₁eq⟩ := (levels012Equiv H P₂ hP₂).surjective ⟨O 0, hO1_mem⟩
  obtain ⟨⟨y₂, hy₂⟩, hy₂eq⟩ := (levels012Equiv H P₂ hP₂).surjective ⟨O 1, hO2_mem⟩
  have hO_y₁ : cleanNbr0 H P₂ hP₂ y₁ = O 0 := by
    have h := congrArg Subtype.val hy₁eq; rwa [levels012Equiv_apply] at h
  have hO_y₂ : cleanNbr0 H P₂ hP₂ y₂ = O 1 := by
    have h := congrArg Subtype.val hy₂eq; rwa [levels012Equiv_apply] at h
  have hy₁Y : y₁ ∈ Y := Finset.mem_filter.mpr
    ⟨P₂.graph.mem_partFinset.mpr hy₁, hO_y₁ ▸ le_rfl, hO_y₁ ▸ hO12.subset⟩
  have hy₂Y : y₂ ∈ Y := Finset.mem_filter.mpr
    ⟨P₂.graph.mem_partFinset.mpr hy₂, hO_y₂ ▸ hO12.subset, hO_y₂ ▸ le_rfl⟩
  have hy12_ne : y₁ ≠ y₂ := fun h ↦ hO12.ne (hO_y₁.symm.trans (h ▸ hO_y₂))
  have hYcard : 2 ≤ Y.card := Finset.one_lt_card.mpr ⟨y₁, hy₁Y, y₂, hy₂Y, hy12_ne⟩
  have hcom0 : P₂.graph.commonLevelNbrFinset Y 0 =
      (O 0).map ((⟨Subtype.val, Subtype.val_injective⟩ : PartZero H ↪ W₀).trans
        (cleanSeriesEmbedBase H hP₂)) := by
    ext w
    rw [OrderedPartiteGraph.mem_commonLevelNbrFinset, Finset.mem_map]
    constructor
    · rintro ⟨hw0, hadj⟩
      obtain ⟨u, rfl⟩ := exists_cleanSeriesEmbedBase_of_mem_part_zero H hP₂ hw0
      refine ⟨u, ?_, rfl⟩
      have hu_y1 : u ∈ cleanNbr0 H P₂ hP₂ y₁ :=
        mem_cleanNbr0.mpr (hadj y₁ hy₁Y)
      rwa [hO_y₁] at hu_y1
    · rintro ⟨u, hu, rfl⟩
      refine ⟨(cleanSeriesEmbedBase_mem_part_zero_iff H hP₂ u.1).mpr u.2, fun y hy ↦ ?_⟩
      have hy0 := (Finset.mem_filter.mp hy).2.1
      exact mem_cleanNbr0.mp (hy0 hu)
  have hcom1 : P₂.graph.commonLevelNbrFinset Y 1 =
      (containing (baseFamily H) (O 1)).map
        ((⟨Subtype.val, Subtype.val_injective⟩ : PartOne H ↪ W₀).trans
          (cleanSeriesEmbedBase H hP₂)) := by
    ext w
    rw [OrderedPartiteGraph.mem_commonLevelNbrFinset, Finset.mem_map]
    constructor
    · rintro ⟨hw1, hadj⟩
      obtain ⟨z, rfl⟩ := exists_cleanSeriesEmbedBase_of_mem_part_one H hP₂ (h1 := by omega) hw1
      refine ⟨z, ?_, rfl⟩
      have hz_y2 : z ∈ cleanNbr1 H P₂ hP₂ y₂ :=
        mem_cleanNbr1.mpr (hadj y₂ hy₂Y)
      rwa [cleanNbr1_eq_containing_cleanNbr0_of_mem_part_two H le_rfl hP₂ hy₂, hO_y₂] at hz_y2
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(cleanSeriesEmbedBase_mem_part_one_iff H hP₂ z.1).mpr z.2, fun y hy ↦ ?_⟩
      have hypart := P₂.graph.mem_partFinset.mp (Finset.mem_filter.mp hy).1
      have hsub := (Finset.mem_filter.mp hy).2.2
      have hz_y : z ∈ cleanNbr1 H P₂ hP₂ y := by
        rw [cleanNbr1_eq_containing_cleanNbr0_of_mem_part_two H le_rfl hP₂ hypart]
        exact containing_anti hsub hz
      exact mem_cleanNbr1.mp hz_y
  have hcom0_card : 2 ≤ (P₂.graph.commonLevelNbrFinset Y 0).card := by
    rw [hcom0, Finset.card_map]; exact (mem_nonSimpleFamilyInters_iff.mp hO1_mem).2.1
  have hcom1_card : 2 ≤ (P₂.graph.commonLevelNbrFinset Y 1).card := by
    rw [hcom1, Finset.card_map]; exact (mem_nonSimpleFamilyInters_iff.mp hO2_mem).2.2
  have hcom_card : 2 ≤ (P₂.graph.commonNbrFinset Y).card :=
    hcom0_card.trans (Finset.card_le_card fun w hw ↦
      P₂.graph.mem_commonNbrFinset.mpr (P₂.graph.mem_commonLevelNbrFinset.mp hw).2)
  have hXcand : Y ∪ P₂.graph.commonNbrFinset Y ∈ cleanFactorCandidates P₂.graph := by
    rw [mem_cleanFactorCandidates_three_iff]
    exact ⟨Y, hYsub, hYcard, hcom_card, Finset.coe_union _ _, hcom1_card, hcom0_card⟩
  have hXmax : Y ∪ P₂.graph.commonNbrFinset Y ∈
      maximalCandidates (cleanFactorCandidates P₂.graph) := by
    refine union_commonNbrFinset_mem_maximalCandidates (by omega) hYsub hYcard hXcand ?_
    intro z hzpart hzY
    right
    rw [Finset.mem_filter] at hzY
    have hnot : ¬ (O 0 ⊆ cleanNbr0 H P₂ hP₂ z ∧ cleanNbr0 H P₂ hP₂ z ⊆ O 1) :=
      fun h ↦ hzY ⟨P₂.graph.mem_partFinset.mpr hzpart, h⟩
    rw [not_and_or] at hnot
    rcases hnot with hnot0 | hnot1
    · obtain ⟨u, huO1, hunz⟩ := Finset.not_subset.mp hnot0
      refine ⟨cleanSeriesEmbedBase H hP₂ u.1, P₂.graph.mem_commonNbrFinset.mpr fun y hy ↦ ?_,
        fun hadj ↦ hunz (mem_cleanNbr0.mpr hadj)⟩
      exact mem_cleanNbr0.mp ((Finset.mem_filter.mp hy).2.1 huO1)
    · have hKnot : ¬ containing (baseFamily H) (O 1) ⊆
          containing (baseFamily H) (cleanNbr0 H P₂ hP₂ z) :=
        fun hK ↦ hnot1 (subset_of_containing_subset (mem_nonSimpleFamilyInters_iff.mp hO2_mem).1 hK)
      obtain ⟨c, hcO2, hcnz⟩ := Finset.not_subset.mp hKnot
      refine ⟨cleanSeriesEmbedBase H hP₂ c.1, P₂.graph.mem_commonNbrFinset.mpr fun y hy ↦ ?_, ?_⟩
      · have hyp := P₂.graph.mem_partFinset.mp (Finset.mem_filter.mp hy).1
        have hsub := (Finset.mem_filter.mp hy).2.2
        have hc_y : c ∈ cleanNbr1 H P₂ hP₂ y := by
          rw [cleanNbr1_eq_containing_cleanNbr0_of_mem_part_two H le_rfl hP₂ hyp]
          exact containing_anti hsub hcO2
        exact mem_cleanNbr1.mp hc_y
      · intro hadj
        apply hcnz
        rw [← cleanNbr1_eq_containing_cleanNbr0_of_mem_part_two H le_rfl hP₂ hzpart]
        exact mem_cleanNbr1.mpr hadj
  have hne : (maximalCandidates (cleanFactorCandidates P₂.graph)).Nonempty :=
    ⟨_, hXmax⟩
  have hs3 : (factorSeries cleanFactorCandidates H 3).isSome := by
    rw [factorSeries_succ_succ_of_nonempty hP₂ hne]; simp
  obtain ⟨P₃, hP₃⟩ := Option.isSome_iff_exists.mp hs3
  let x := cleanSeriesStepIso H hP₂ hP₃ (Sum.inr ⟨Y ∪ P₂.graph.commonNbrFinset Y, hXmax⟩)
  have hxpart : x ∈ P₃.graph.part ⟨3, Nat.lt_succ_self 3⟩ := by
    change cleanSeriesStepIso H hP₂ hP₃ (Sum.inr _) ∈ P₃.graph.part (Fin.last 3)
    rw [PartiteIso.map_part_iff, factorise_part_last]
    exact Set.mem_range_self _
  have hO1_eq : cleanCharO H P₃ hP₃ x 1 = O 0 := by
    rw [cleanCharO_one]
    ext u
    rw [mem_cleanNbr0, cleanSeriesEmbedBase_step H hP₂ hP₃, stepIso_inr_adj_stepEmbed_iff,
      Finset.mem_union]
    constructor
    · rintro (huY | hucom)
      · exact absurd ((cleanSeriesEmbedBase_mem_part_zero_iff H hP₂ u.1).mpr u.2)
          (fun hu0 ↦ absurd (congrArg Fin.val (P₂.graph.eq_of_mem_part hu0 (hYsub huY)))
            (by simp))
      · have hu0 : cleanSeriesEmbedBase H hP₂ u.1 ∈ P₂.graph.commonLevelNbrFinset Y 0 :=
          P₂.graph.mem_commonLevelNbrFinset.mpr
            ⟨(cleanSeriesEmbedBase_mem_part_zero_iff H hP₂ u.1).mpr u.2,
              fun y hy ↦ (P₂.graph.mem_commonNbrFinset.mp hucom) y hy⟩
        rw [hcom0, Finset.mem_map] at hu0
        obtain ⟨u', hu', huu'⟩ := hu0
        have heq := (cleanSeriesEmbedBase H hP₂).injective huu'
        exact Subtype.ext heq ▸ hu'
    · intro hu
      refine Or.inr (P₂.graph.mem_commonNbrFinset.mpr fun y hy ↦ ?_)
      exact mem_cleanNbr0.mp ((Finset.mem_filter.mp hy).2.1 hu)
  have hK2_eq : containing (baseFamily H) (cleanCharO H P₃ hP₃ x 2) =
      containing (baseFamily H) (O 1) := by
    rw [containing_cleanCharO_pred_eq_cleanNbr1 H (by omega) le_rfl hP₃ hxpart]
    ext z
    rw [mem_cleanNbr1, cleanSeriesEmbedBase_step H hP₂ hP₃, stepIso_inr_adj_stepEmbed_iff,
      Finset.mem_union]
    constructor
    · rintro (hzY | hzcom)
      · exact absurd ((cleanSeriesEmbedBase_mem_part_one_iff H hP₂ (h1 := by omega) z.1).mpr z.2)
          (fun hz1 ↦ absurd (congrArg Fin.val (P₂.graph.eq_of_mem_part hz1 (hYsub hzY)))
            (by simp))
      · have hz1 : cleanSeriesEmbedBase H hP₂ z.1 ∈ P₂.graph.commonLevelNbrFinset Y 1 :=
          P₂.graph.mem_commonLevelNbrFinset.mpr
            ⟨(cleanSeriesEmbedBase_mem_part_one_iff H hP₂ (h1 := by omega) z.1).mpr z.2,
              fun y hy ↦ (P₂.graph.mem_commonNbrFinset.mp hzcom) y hy⟩
        rw [hcom1, Finset.mem_map] at hz1
        obtain ⟨z', hz', hzz'⟩ := hz1
        have heq := (cleanSeriesEmbedBase H hP₂).injective hzz'
        exact Subtype.ext heq ▸ hz'
    · intro hz
      refine Or.inr (P₂.graph.mem_commonNbrFinset.mpr fun y hy ↦ ?_)
      have hyp := P₂.graph.mem_partFinset.mp (Finset.mem_filter.mp hy).1
      have hsub := (Finset.mem_filter.mp hy).2.2
      have hz_y : z ∈ cleanNbr1 H P₂ hP₂ y := by
        rw [cleanNbr1_eq_containing_cleanNbr0_of_mem_part_two H le_rfl hP₂ hyp]
        exact containing_anti hsub hz
      exact mem_cleanNbr1.mp hz_y
  have hO2_eq : cleanCharO H P₃ hP₃ x 2 = O 1 :=
    eq_of_containing_eq
      (cleanCharO_mem_familyClosure H (by omega) (by omega) (by omega) (by omega) hP₃ hxpart)
      (mem_nonSimpleFamilyInters_iff.mp hO2_mem).1 hK2_eq
  refine ⟨P₃, hP₃, x, hxpart, fun i ↦ ?_⟩
  fin_cases i
  exacts [hO1_eq, hO2_eq]

end BaseThree

end Papers.arxiv_2103_04451
