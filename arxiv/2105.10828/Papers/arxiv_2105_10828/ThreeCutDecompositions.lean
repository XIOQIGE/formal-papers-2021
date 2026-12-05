module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoon H. Boode, "Three new decompositions
   of graphs based on a vertex-removing synchronised graph product", arXiv:2105.10828,
   https://arxiv.org/abs/2105.10828. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10828.ThreeCutHelpers

/-!
# The Second (Three-Part Cut) VRSP Decomposition Theorem

This module formalizes Theorem 2 of Section 4 of `arXiv:2105.10828`
(originally from `[ejgta1]`), both under the in-degree-only VRSP `vrspIn` (where Theorem 2 holds
verbatim, including shared labels between `[X₁, Y]` and `[Y, X₂]`) and under the full
in/out-degree VRSP `vrsp` (where Theorem 2 requires `G.sinks ⊆ X₂`).

## Main declarations

- `theorem_2_vrspIn`, `theorem_2_vrsp`

## Source correspondence

- `threenewgraphdecomposition.tex` (`\label{theorem_2}`,
  lines 287–293).

## Formalization Notes

See `README.md#formalization-notes` and `Errata.lean` for the `vrspIn` vs `vrsp` sink-vertex
counterexample to
Theorem 2 under full `vrsp`.
-/

public section

namespace Papers.arxiv_2105_10828

open Function Relation Set

section Theorem2Main

universe u v

private lemma theorem_2_mem_Z_closed {V : Type u} {L : Type v}
    {G : LabelledDigraph V L} (hacyc : G.IsAcyclic) {X₁ Y X₂ : Set V}
    (h1Y : Disjoint X₁ Y) (hYX2 : Disjoint Y X₂) (h12 : Disjoint X₁ X₂)
    (huniv : X₁ ∪ Y ∪ X₂ = Set.univ)
    (hdisj_lbl : Disjoint (G.cutLabels X₁ X₂) (G.cutLabels X₁ Y ∪ G.cutLabels Y X₂))
    (hsync : OnlyThreeCutSynchronising G X₁ Y X₂)
    (hfwd1Y : G.HasNoBackwardArcs X₁ Y) (hfwdYX2 : G.HasNoBackwardArcs Y X₂)
    (hfwd12 : G.HasNoBackwardArcs X₁ X₂)
    (hX1ne : X₁.Nonempty) (hX2ne : X₂.Nonempty) :
    let φ : V → ContractVertex Y × FamilyContractVertex ![X₁, X₂] :=
      fun v ↦ (contractMap Y v, familyContractMap ![X₁, X₂] v)
    ∀ v : V, ∀ p : ContractVertex Y × FamilyContractVertex ![X₁, X₂],
      (intermProd (G.contract Y) (G.contractFamily ![X₁, X₂])).HasEdge (φ v) p →
      p ∈ Set.range φ := by
  intro φ v p ⟨l, hl⟩
  have hlbl_eq : (G.contractFamily ![X₁, X₂]).labels = (G.contractSeq [X₁, X₂]).labels :=
    (twoSeqIso G h12 hX1ne hX2ne).symm.labels_eq
  have hY_arc_labels : ∀ {a b : ContractVertex Y} {l' : L},
      (G.contract Y).Adj a b l' → l' ∈ (G.contractFamily ![X₁, X₂]).labels ∨
        (∃ (u₁ : V) (hu₁ : u₁ ∈ X₁) (v₁ : V) (hv₁ : v₁ ∈ X₁),
          a = .keep ⟨u₁, h1Y.notMem_of_mem_left hu₁⟩ ∧
          b = .keep ⟨v₁, h1Y.notMem_of_mem_left hv₁⟩) ∨
        (∃ (u₂ : V) (hu₂ : u₂ ∈ X₂) (v₂ : V) (hv₂ : v₂ ∈ X₂),
          a = .keep ⟨u₂, hYX2.notMem_of_mem_right hu₂⟩ ∧
          b = .keep ⟨v₂, hYX2.notMem_of_mem_right hv₂⟩) := by
    rintro a b l' ⟨hne, x, y, rfl, rfl, hxy⟩
    rcases mem_three_parts huniv x with hx | hx | hx <;>
      rcases mem_three_parts huniv y with hy | hy | hy
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, contractMap_of_notMem _, contractMap_of_notMem _⟩)
    · left
      refine ⟨.contracted 0, .keep ⟨y, notMem_pair_of_mem_Y h1Y hYX2 hy⟩,
        (by intro h; cases h), x, y,
        familyContractMap_of_mem (pair_disjoint h12) (i := 0) hx,
        familyContractMap_of_notMem (notMem_pair_of_mem_Y h1Y hYX2 hy), hxy⟩
    · left
      refine ⟨.contracted 0, .contracted 1, (by intro h; cases h), x, y,
        familyContractMap_of_mem (pair_disjoint h12) (i := 0) hx,
        familyContractMap_of_mem (pair_disjoint h12) (i := 1) hy, hxy⟩
    · exact absurd hxy (hfwd1Y x hx y hy l')
    · rw [contractMap_of_mem hx, contractMap_of_mem hy] at hne; exact absurd rfl hne
    · left
      refine ⟨.keep ⟨x, notMem_pair_of_mem_Y h1Y hYX2 hx⟩, .contracted 1,
        (by intro h; cases h), x, y,
        familyContractMap_of_notMem (notMem_pair_of_mem_Y h1Y hYX2 hx),
        familyContractMap_of_mem (pair_disjoint h12) (i := 1) hy, hxy⟩
    · exact absurd hxy (hfwd12 x hx y hy l')
    · exact absurd hxy (hfwdYX2 x hx y hy l')
    · exact Or.inr (Or.inr ⟨x, hx, y, hy, contractMap_of_notMem _, contractMap_of_notMem _⟩)
  have hY_out_contracted : ∀ {b : ContractVertex Y} {l' : L},
      (G.contract Y).Adj .contracted b l' → ∃ y ∈ Y, ∃ (x₂ : V) (hx₂ : x₂ ∈ X₂),
        b = .keep ⟨x₂, hYX2.notMem_of_mem_right hx₂⟩ ∧ G.Adj y x₂ l' := by
    intro b l' hadj
    cases b with
    | contracted => exact absurd hadj (G.contract_adj_contracted_contracted Y l')
    | keep w =>
      obtain ⟨y, hy, hyw⟩ := (G.contract_adj_contracted_keep Y w l').mp hadj
      rcases mem_three_parts huniv w.1 with hw | hw | hw
      · exact absurd hyw (hfwd1Y y hy w.1 hw l')
      · exact absurd hw w.2
      · exact ⟨y, hy, w.1, hw, rfl, hyw⟩
  have hfam_out_0 : ∀ {b : FamilyContractVertex ![X₁, X₂]} {l' : L},
      (G.contractFamily ![X₁, X₂]).Adj (.contracted 0) b l' →
      (∃ x₁ ∈ X₁, ∃ (y : V) (hy : y ∈ Y),
        b = .keep ⟨y, notMem_pair_of_mem_Y h1Y hYX2 hy⟩ ∧ G.Adj x₁ y l') ∨
      (∃ x₁ ∈ X₁, ∃ x₂ ∈ X₂, b = .contracted 1 ∧ G.Adj x₁ x₂ l') := by
    intro b l' ⟨hne, x, y, hx, hy, hxy⟩
    have hx1 := fam_mem_contracted_0_iff h1Y hYX2 h12 huniv hx
    rcases mem_three_parts huniv y with h | h | h
    · exact absurd ((familyContractMap_of_mem (pair_disjoint h12) (i := 0) h).symm.trans hy) hne
    · exact Or.inl ⟨x, hx1, y, h,
        hy ▸ familyContractMap_of_notMem (notMem_pair_of_mem_Y h1Y hYX2 h), hxy⟩
    · exact Or.inr ⟨x, hx1, y, h,
        hy ▸ familyContractMap_of_mem (pair_disjoint h12) (i := 1) h, hxy⟩
  have hfam_snk_1 : ∀ {b : FamilyContractVertex ![X₁, X₂]} {l' : L},
      ¬ (G.contractFamily ![X₁, X₂]).Adj (.contracted 1) b l' := by
    intro b l' ⟨hne, x, y, hx, hy, hxy⟩
    have hx2 := fam_mem_contracted_1_iff h1Y hYX2 h12 huniv hx
    rcases mem_three_parts huniv y with h | h | h
    · exact hfwd12 x hx2 y h l' hxy
    · exact hfwdYX2 x hx2 y h l' hxy
    · exact hne ((familyContractMap_of_mem (pair_disjoint h12) (i := 1) h).symm.trans hy)
  rcases mem_three_parts huniv v with hv | hv | hv
  · dsimp only [φ] at hl
    rw [contractMap_of_notMem (h1Y.notMem_of_mem_left hv),
      familyContractMap_of_mem (pair_disjoint h12) (i := 0) hv] at hl
    rcases hl with ⟨h1, hlF, h2⟩ | ⟨_, h2, hlY⟩ | ⟨h1, h2⟩
    · rcases hY_arc_labels h1 with hl_in | ⟨u₁, hu₁, v₁, hv₁, _, hp1⟩ | ⟨u₂, hu₂, _, _, hu₂_eq, _⟩
      · exact absurd hl_in hlF
      · refine ⟨v₁, Prod.ext ?_ ?_⟩
        · rw [hp1]; exact contractMap_of_notMem (h1Y.notMem_of_mem_left hv₁)
        · dsimp only at h2
          rw [← h2]
          exact familyContractMap_of_mem (pair_disjoint h12) (i := 0) hv₁
      · exfalso; cases hu₂_eq; exact h12.le_bot ⟨hv, hu₂⟩
    · exfalso
      rcases hfam_out_0 h2 with ⟨x₁, hx₁, y, hy, _, hxy⟩ | ⟨x₁, hx₁, x₂, hx₂, _, hxy⟩
      · exact hlY ⟨.keep ⟨x₁, h1Y.notMem_of_mem_left hx₁⟩, .contracted,
          (G.contract_adj_keep_contracted Y _ l).mpr ⟨y, hy, hxy⟩⟩
      · exact hlY ⟨.keep ⟨x₁, h1Y.notMem_of_mem_left hx₁⟩,
          .keep ⟨x₂, hYX2.notMem_of_mem_right hx₂⟩,
          (G.contract_adj_keep_keep_of_isAcyclic hacyc Y _ _ l).mpr hxy⟩
    · rcases hfam_out_0 h2 with ⟨x₁, hx₁, y, hy, hp2, hx₁y⟩ | ⟨x₁, hx₁, x₂, hx₂, hp2, hx₁x₂⟩
      · cases hp1 : p.1 with
        | contracted =>
          refine ⟨y, Prod.ext ?_ ?_⟩
          · rw [hp1]; exact contractMap_of_mem hy
          · rw [hp2]; exact familyContractMap_of_notMem (notMem_pair_of_mem_Y h1Y hYX2 hy)
        | keep w =>
          rw [hp1] at h1
          have hvw := (G.contract_adj_keep_keep_of_isAcyclic hacyc Y _ _ l).mp h1
          rcases mem_three_parts huniv w.1 with hw | hw | hw
          · exact absurd (hlbl_eq ▸ ⟨.contracted 0, p.2, h2⟩) (hsync.1 v hv w.1 hw l hvw)
          · exact absurd hw w.2
          · exact False.elim (hdisj_lbl.le_bot ⟨⟨v, w.1, hvw, Or.inl ⟨hv, hw⟩⟩,
              Or.inl ⟨x₁, y, hx₁y, Or.inl ⟨hx₁, hy⟩⟩⟩)
      · cases hp1 : p.1 with
        | contracted =>
          rw [hp1] at h1
          obtain ⟨y, hy, hvy⟩ := (G.contract_adj_keep_contracted Y _ l).mp h1
          exact False.elim (hdisj_lbl.le_bot ⟨⟨x₁, x₂, hx₁x₂, Or.inl ⟨hx₁, hx₂⟩⟩,
            Or.inl ⟨v, y, hvy, Or.inl ⟨hv, hy⟩⟩⟩)
        | keep w =>
          rw [hp1] at h1
          have hvw := (G.contract_adj_keep_keep_of_isAcyclic hacyc Y _ _ l).mp h1
          rcases mem_three_parts huniv w.1 with hw | hw | hw
          · exact absurd (hlbl_eq ▸ ⟨.contracted 0, p.2, h2⟩) (hsync.1 v hv w.1 hw l hvw)
          · exact absurd hw w.2
          · refine ⟨w.1, Prod.ext ?_ ?_⟩
            · rw [hp1]; exact contractMap_of_notMem w.2
            · rw [hp2]; exact familyContractMap_of_mem (pair_disjoint h12) (i := 1) hw
  · dsimp only [φ] at hl
    rw [contractMap_of_mem hv,
      familyContractMap_of_notMem (notMem_pair_of_mem_Y h1Y hYX2 hv)] at hl
    rcases hl with ⟨h1, hlF, h2⟩ | ⟨h1, h2, hlY⟩ | ⟨h1, h2⟩
    · exfalso
      obtain ⟨y, hy, x₂, hx₂, _, hyx₂⟩ := hY_out_contracted h1
      exact hlF ⟨.keep ⟨y, notMem_pair_of_mem_Y h1Y hYX2 hy⟩, .contracted 1,
        (by intro h; cases h), y, x₂,
        familyContractMap_of_notMem (notMem_pair_of_mem_Y h1Y hYX2 hy),
        familyContractMap_of_mem (pair_disjoint h12) (i := 1) hx₂, hyx₂⟩
    · rcases h2 with ⟨hne, x, y, hx, hy, hxy⟩
      have hxv := fam_mem_keep_iff h1Y hYX2 h12 huniv x ⟨v, notMem_pair_of_mem_Y h1Y hYX2 hv⟩ hx
      subst hxv
      rcases mem_three_parts huniv y with hy1 | hyY | hy2
      · exact absurd hxy (hfwd1Y x hv y hy1 l)
      · refine ⟨y, Prod.ext ?_ ?_⟩
        · dsimp only at h1; rw [← h1]; exact contractMap_of_mem hyY
        · rw [← hy]
      · exact absurd ⟨.contracted, .keep ⟨y, hYX2.notMem_of_mem_right hy2⟩,
          (G.contract_adj_contracted_keep Y _ l).mpr ⟨x, hv, hxy⟩⟩ hlY
    · obtain ⟨y, hy, x₂, hx₂, hp1, hyx₂⟩ := hY_out_contracted h1
      rcases h2 with ⟨hne, x, z, hx, hz, hxz⟩
      have hxv := fam_mem_keep_iff h1Y hYX2 h12 huniv x ⟨v, notMem_pair_of_mem_Y h1Y hYX2 hv⟩ hx
      subst hxv
      rcases mem_three_parts huniv z with hz1 | hzY | hz2
      · exact absurd hxz (hfwd1Y x hv z hz1 l)
      · exact absurd ⟨.contracted, p.1, h1⟩ (hsync.2.2 x hv z hzY l hxz)
      · refine ⟨x₂, Prod.ext ?_ ?_⟩
        · rw [hp1]; exact contractMap_of_notMem (hYX2.notMem_of_mem_right hx₂)
        · dsimp only [φ]
          rw [← hz, familyContractMap_of_mem (pair_disjoint h12) (i := 1) hx₂,
            familyContractMap_of_mem (pair_disjoint h12) (i := 1) hz2]
  · dsimp only [φ] at hl
    rw [contractMap_of_notMem (hYX2.notMem_of_mem_right hv),
      familyContractMap_of_mem (pair_disjoint h12) (i := 1) hv] at hl
    rcases hl with ⟨h1, _, h2⟩ | ⟨_, h2, _⟩ | ⟨_, h2⟩
    · cases hp1 : p.1 with
      | contracted =>
        rw [hp1] at h1
        obtain ⟨y, hy, hvy⟩ := (G.contract_adj_keep_contracted Y _ l).mp h1
        exact absurd hvy (hfwdYX2 v hv y hy l)
      | keep w =>
        rw [hp1] at h1
        have hvw := (G.contract_adj_keep_keep_of_isAcyclic hacyc Y _ _ l).mp h1
        rcases mem_three_parts huniv w.1 with hw | hw | hw
        · exact absurd hvw (hfwd12 v hv w.1 hw l)
        · exact absurd hw w.2
        · refine ⟨w.1, Prod.ext ?_ ?_⟩
          · rw [hp1]; exact contractMap_of_notMem w.2
          · dsimp only at h2
            rw [← h2]
            exact familyContractMap_of_mem (pair_disjoint h12) (i := 1) hw
    · exact absurd h2 hfam_snk_1
    · exact absurd h2 hfam_snk_1

private lemma theorem_2_vrspInSet_eq {V : Type u} {L : Type v} [Finite V]
    {G : LabelledDigraph V L} (hacyc : G.IsAcyclic) {X₁ Y X₂ : Set V}
    (h1Y : Disjoint X₁ Y) (hYX2 : Disjoint Y X₂) (h12 : Disjoint X₁ X₂)
    (huniv : X₁ ∪ Y ∪ X₂ = Set.univ)
    (hYne : Y.Nonempty) (hX2ne : X₂.Nonempty)
    (hdisj_lbl : Disjoint (G.cutLabels X₁ X₂) (G.cutLabels X₁ Y ∪ G.cutLabels Y X₂))
    (hsync : OnlyThreeCutSynchronising G X₁ Y X₂)
    (hsrc : G.sources ⊆ X₁)
    (hfwd1Y : G.HasNoBackwardArcs X₁ Y) (hfwdYX2 : G.HasNoBackwardArcs Y X₂)
    (hfwd12 : G.HasNoBackwardArcs X₁ X₂) :
    vrspInSet (G.contract Y) (G.contractFamily ![X₁, X₂]) =
      Set.range (fun v ↦ (contractMap Y v, familyContractMap ![X₁, X₂] v)) := by
  have hX1ne : X₁.Nonempty := by
    obtain ⟨y₀, _⟩ := hYne
    have : Nonempty V := ⟨y₀⟩
    obtain ⟨s, hs⟩ := Digraph.IsAcyclic.exists_isSource (h := hacyc)
    exact ⟨s, hsrc hs⟩
  let φ : V → ContractVertex Y × FamilyContractVertex ![X₁, X₂] :=
    fun v ↦ (contractMap Y v, familyContractMap ![X₁, X₂] v)
  let Z : Set (ContractVertex Y × FamilyContractVertex ![X₁, X₂]) := Set.range φ
  have hisoF := twoSeqIso G h12 hX1ne hX2ne
  have hZ_sub : Z ⊆ vrspInSet (G.contract Y) (G.contractFamily ![X₁, X₂]) := by
    refine subset_vrspInSet ?_
    rintro _ ⟨v, rfl⟩
    refine ⟨⟨v, rfl⟩, fun ⟨q, hq⟩ ↦ ?_⟩
    rcases mem_three_parts huniv v with hv | hv | hv
    · rw [cartesianProd_hasEdge_iff] at hq
      rcases hq with ⟨⟨l, hl⟩, _⟩ | ⟨_, ⟨l, hl⟩⟩
      · dsimp only [φ] at hl
        rw [contractMap_of_notMem (h1Y.notMem_of_mem_left hv)] at hl
        cases hq1 : q.1 with
        | contracted =>
          rw [hq1] at hl
          obtain ⟨y, hy, hyv⟩ := (G.contract_adj_contracted_keep Y _ l).mp hl
          exact absurd hyv (hfwd1Y y hy v hv l)
        | keep u =>
          rw [hq1] at hl
          have huv := (G.contract_adj_keep_keep_of_isAcyclic hacyc Y _ _ l).mp hl
          rcases mem_three_parts huniv u.1 with hu | hu | hu
          · refine ⟨φ u.1, ⟨u.1, rfl⟩, l, ?_⟩
            dsimp only [φ]
            rw [contractMap_of_notMem u.2,
              familyContractMap_of_mem (pair_disjoint h12) (i := 0) hu,
              contractMap_of_notMem (h1Y.notMem_of_mem_left hv),
              familyContractMap_of_mem (pair_disjoint h12) (i := 0) hv]
            have hlF : l ∉ (G.contractFamily ![X₁, X₂]).labels :=
              hisoF.symm.mem_labels_iff l |>.not.mpr (hsync.1 u.1 hu v hv l huv)
            exact Or.inl ⟨(G.contract_adj_keep_keep_of_isAcyclic hacyc Y _ _ l).mpr huv, hlF, rfl⟩
          · exact absurd hu u.2
          · exact absurd huv (hfwd12 u.1 hu v hv l)
      · exfalso
        dsimp only [φ] at hl
        rw [familyContractMap_of_mem (pair_disjoint h12) (i := 0) hv] at hl
        rcases hl with ⟨hne, x, y, hx, hy, hxy⟩
        have hy1 := fam_mem_contracted_0_iff h1Y hYX2 h12 huniv hy
        rcases mem_three_parts huniv x with hx1 | hxY | hx2
        · exact hne (hx.symm.trans (familyContractMap_of_mem (pair_disjoint h12) (i := 0) hx1))
        · exact hfwd1Y x hxY y hy1 l hxy
        · exact hfwd12 x hx2 y hy1 l hxy
    · have hns : v ∉ G.sources := fun hs ↦ h1Y.le_bot ⟨hsrc hs, hv⟩
      obtain ⟨u, l, huv⟩ := (G.notMem_sources_iff v).mp hns
      refine ⟨φ u, ⟨u, rfl⟩, l, ?_⟩
      dsimp only [φ]
      rcases mem_three_parts huniv u with hu | hu | hu
      · rw [contractMap_of_notMem (h1Y.notMem_of_mem_left hu),
          familyContractMap_of_mem (pair_disjoint h12) (i := 0) hu, contractMap_of_mem hv,
          familyContractMap_of_notMem (notMem_pair_of_mem_Y h1Y hYX2 hv)]
        exact Or.inr (Or.inr ⟨(G.contract_adj_keep_contracted Y _ l).mpr ⟨v, hv, huv⟩,
          ⟨(by intro h; cases h), u, v,
            familyContractMap_of_mem (pair_disjoint h12) (i := 0) hu,
            familyContractMap_of_notMem (notMem_pair_of_mem_Y h1Y hYX2 hv), huv⟩⟩)
      · rw [contractMap_of_mem hu,
          familyContractMap_of_notMem (notMem_pair_of_mem_Y h1Y hYX2 hu),
          contractMap_of_mem hv,
          familyContractMap_of_notMem (notMem_pair_of_mem_Y h1Y hYX2 hv)]
        have hne : u ≠ v := by rintro rfl; exact hacyc u (.single ⟨l, huv⟩)
        exact Or.inr (Or.inl ⟨rfl, ⟨fun h ↦ hne (by cases h; rfl), u, v,
          familyContractMap_of_notMem (notMem_pair_of_mem_Y h1Y hYX2 hu),
          familyContractMap_of_notMem (notMem_pair_of_mem_Y h1Y hYX2 hv), huv⟩,
          hsync.2.2 u hu v hv l huv⟩)
      · exact absurd huv (hfwdYX2 u hu v hv l)
    · have hns : v ∉ G.sources := fun hs ↦ h12.le_bot ⟨hsrc hs, hv⟩
      obtain ⟨u, l, huv⟩ := (G.notMem_sources_iff v).mp hns
      refine ⟨φ u, ⟨u, rfl⟩, l, ?_⟩
      dsimp only [φ]
      rcases mem_three_parts huniv u with hu | hu | hu
      · rw [contractMap_of_notMem (h1Y.notMem_of_mem_left hu),
          familyContractMap_of_mem (pair_disjoint h12) (i := 0) hu,
          contractMap_of_notMem (hYX2.notMem_of_mem_right hv),
          familyContractMap_of_mem (pair_disjoint h12) (i := 1) hv]
        exact Or.inr (Or.inr ⟨(G.contract_adj_keep_keep_of_isAcyclic hacyc Y _ _ l).mpr huv,
          ⟨(by intro h; cases h), u, v, familyContractMap_of_mem (pair_disjoint h12) (i := 0) hu,
            familyContractMap_of_mem (pair_disjoint h12) (i := 1) hv, huv⟩⟩)
      · rw [contractMap_of_mem hu,
          familyContractMap_of_notMem (notMem_pair_of_mem_Y h1Y hYX2 hu),
          contractMap_of_notMem (hYX2.notMem_of_mem_right hv),
          familyContractMap_of_mem (pair_disjoint h12) (i := 1) hv]
        exact Or.inr (Or.inr ⟨(G.contract_adj_contracted_keep Y _ l).mpr ⟨u, hu, huv⟩,
          ⟨(by intro h; cases h), u, v,
            familyContractMap_of_notMem (notMem_pair_of_mem_Y h1Y hYX2 hu),
            familyContractMap_of_mem (pair_disjoint h12) (i := 1) hv, huv⟩⟩)
      · rw [contractMap_of_notMem (hYX2.notMem_of_mem_right hu),
          familyContractMap_of_mem (pair_disjoint h12) (i := 1) hu,
          contractMap_of_notMem (hYX2.notMem_of_mem_right hv),
          familyContractMap_of_mem (pair_disjoint h12) (i := 1) hv]
        have hlF : l ∉ (G.contractFamily ![X₁, X₂]).labels :=
          hisoF.symm.mem_labels_iff l |>.not.mpr (hsync.2.1 u hu v hv l huv)
        exact Or.inl ⟨(G.contract_adj_keep_keep_of_isAcyclic hacyc Y _ _ l).mpr huv, hlF, rfl⟩
  have hacyc_pair := contract_isAcyclic_three hacyc h1Y hYX2 h12 huniv
    hfwd1Y hfwdYX2 hfwd12 hX1ne hX2ne
  have hacyc_fam : (G.contractFamily ![X₁, X₂]).IsAcyclic := hisoF.isAcyclic_iff.mpr hacyc_pair.2
  have hacyc_prod : (intermProd (G.contract Y) (G.contractFamily ![X₁, X₂])).IsAcyclic :=
    IsAcyclic.intermProd hacyc_pair.1 hacyc_fam
  have hdisj_Z : Disjoint Zᶜ (vrspInSet (G.contract Y) (G.contractFamily ![X₁, X₂])) := by
    classical
    have : Fintype V := Fintype.ofFinite V
    have : Finite (FamilyContractVertex ![X₁, X₂]) := Finite.of_equiv _ hisoF.toEquiv.symm
    refine vrspInSet_disjoint_of_inClosed (hacyc_prod.induce _) ?_ ?_
    · intro p hp
      rcases p with ⟨a, b⟩
      cases b with
      | keep y =>
        have hyY : y.1 ∈ Y := by
          rcases mem_three_parts huniv y.1 with h | h | h
          · exact absurd h (y.2 0)
          · exact h
          · exact absurd h (y.2 1)
        have hns : y.1 ∉ G.sources := fun hs ↦ h1Y.le_bot ⟨hsrc hs, hyY⟩
        obtain ⟨x, l, hxy⟩ := (G.notMem_sources_iff y.1).mp hns
        have hne : familyContractMap ![X₁, X₂] x ≠ .keep y := by
          intro heq
          have hx := fam_mem_keep_iff h1Y hYX2 h12 huniv x y heq
          subst hx
          exact hacyc y.1 (.single ⟨l, hxy⟩)
        exact ⟨(a, familyContractMap ![X₁, X₂] x), l,
          Or.inr ⟨rfl, hne, x, y.1, rfl, familyContractMap_of_notMem y.2, hxy⟩⟩
      | contracted i =>
        fin_cases i
        · cases a with
          | keep x =>
            rcases mem_three_parts huniv x.1 with hx | hx | hx
            · exact absurd ⟨x.1, Prod.ext (contractMap_of_notMem x.2)
                (familyContractMap_of_mem (pair_disjoint h12) (i := 0) hx)⟩ hp
            · exact absurd hx x.2
            · have hns : x.1 ∉ G.sources := fun hs ↦ h12.le_bot ⟨hsrc hs, hx⟩
              obtain ⟨u, l, hux⟩ := (G.notMem_sources_iff x.1).mp hns
              have hne : contractMap Y u ≠ .keep x := by
                intro heq
                by_cases huY : u ∈ Y
                · rw [contractMap_of_mem huY] at heq; cases heq
                · rw [contractMap_of_notMem huY] at heq; cases heq
                  exact hacyc u (.single ⟨l, hux⟩)
              exact ⟨(contractMap Y u, .contracted 0), l,
                Or.inl ⟨⟨hne, u, x.1, rfl, contractMap_of_notMem x.2, hux⟩, rfl⟩⟩
          | contracted =>
            obtain ⟨y₀, hy₀, hmin⟩ := exists_source_in_induce G hYne (hacyc.induce Y)
            have hns : y₀ ∉ G.sources := fun hs ↦ h1Y.le_bot ⟨hsrc hs, hy₀⟩
            obtain ⟨x₀, l, hx₀y₀⟩ := (G.notMem_sources_iff y₀).mp hns
            have hx₀Y : x₀ ∉ Y := fun h ↦ hmin x₀ h ⟨l, hx₀y₀⟩
            exact ⟨(.keep ⟨x₀, hx₀Y⟩, .contracted 0), l,
              Or.inl ⟨(G.contract_adj_keep_contracted Y _ l).mpr ⟨y₀, hy₀, hx₀y₀⟩, rfl⟩⟩
        · obtain ⟨x₂, hx₂, hmin⟩ := exists_source_in_induce G hX2ne (hacyc.induce X₂)
          have hns : x₂ ∉ G.sources := fun hs ↦ h12.le_bot ⟨hsrc hs, hx₂⟩
          obtain ⟨u, l, hux₂⟩ := (G.notMem_sources_iff x₂).mp hns
          have hu_not2 : u ∉ X₂ := fun h ↦ hmin u h ⟨l, hux₂⟩
          have hne : familyContractMap ![X₁, X₂] u ≠ .contracted 1 :=
            fun heq ↦ hu_not2 (fam_mem_contracted_1_iff h1Y hYX2 h12 huniv heq)
          exact ⟨(a, familyContractMap ![X₁, X₂] u), l, Or.inr ⟨rfl, hne, u, x₂, rfl,
            familyContractMap_of_mem (pair_disjoint h12) (i := 1) hx₂, hux₂⟩⟩
    · intro p hp q _ hqp hqZ
      obtain ⟨v, rfl⟩ := hqZ
      exact hp (theorem_2_mem_Z_closed hacyc h1Y hYX2 h12 huniv hdisj_lbl hsync
        hfwd1Y hfwdYX2 hfwd12 hX1ne hX2ne v p hqp)
  refine subset_antisymm ?_ hZ_sub
  intro p hp
  by_contra hpZ
  exact hdisj_Z.le_bot ⟨hpZ, hp⟩

private lemma theorem_2_phi_inj {V : Type u} {X₁ Y X₂ : Set V}
    (h1Y : Disjoint X₁ Y) (hYX2 : Disjoint Y X₂) (h12 : Disjoint X₁ X₂)
    (huniv : X₁ ∪ Y ∪ X₂ = Set.univ) :
    Injective (fun v ↦ (contractMap Y v, familyContractMap ![X₁, X₂] v)) := by
  intro u v heq
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  dsimp only at h1 h2
  rcases mem_three_parts huniv u with hu | hu | hu
  · rw [familyContractMap_of_mem (pair_disjoint h12) (i := 0) hu] at h2
    have hv1 := fam_mem_contracted_0_iff h1Y hYX2 h12 huniv h2.symm
    rw [contractMap_of_notMem (h1Y.notMem_of_mem_left hu),
      contractMap_of_notMem (h1Y.notMem_of_mem_left hv1)] at h1
    cases h1; rfl
  · rw [contractMap_of_mem hu] at h1
    have hvY : v ∈ Y := by
      by_contra hnv
      rw [contractMap_of_notMem hnv] at h1; cases h1
    rw [familyContractMap_of_notMem (notMem_pair_of_mem_Y h1Y hYX2 hu),
      familyContractMap_of_notMem (notMem_pair_of_mem_Y h1Y hYX2 hvY)] at h2
    cases h2; rfl
  · rw [familyContractMap_of_mem (pair_disjoint h12) (i := 1) hu] at h2
    have hv2 := fam_mem_contracted_1_iff h1Y hYX2 h12 huniv h2.symm
    rw [contractMap_of_notMem (hYX2.notMem_of_mem_right hu),
      contractMap_of_notMem (hYX2.notMem_of_mem_right hv2)] at h1
    cases h1; rfl

/-- Second decomposition theorem under `vrspIn`: verbatim without any extra
sink condition (even when `[X₁, Y]` and `[Y, X₂]` share labels). -/
noncomputable def theorem_2_vrspIn {V : Type u} {L : Type v} [Finite V]
    (G : LabelledDigraph V L) (hacyc : G.IsAcyclic) {X₁ Y X₂ : Set V}
    (hYne : Y.Nonempty) (hX2ne : X₂.Nonempty)
    (h1Y : Disjoint X₁ Y) (hYX2 : Disjoint Y X₂) (h12 : Disjoint X₁ X₂)
    (huniv : X₁ ∪ Y ∪ X₂ = Set.univ)
    (hcomp1Y : IsCompleteBipartiteCut G X₁ Y) (hcompYX2 : IsCompleteBipartiteCut G Y X₂)
    (hdisj_lbl : Disjoint (G.cutLabels X₁ X₂) (G.cutLabels X₁ Y ∪ G.cutLabels Y X₂))
    (hsync : OnlyThreeCutSynchronising G X₁ Y X₂)
    (hsrc : G.sources ⊆ X₁)
    (hfwd1Y : G.HasNoBackwardArcs X₁ Y) (hfwdYX2 : G.HasNoBackwardArcs Y X₂)
    (hfwd12 : G.HasNoBackwardArcs X₁ X₂) :
    Iso G (vrspIn (G.contract Y) (G.contractSeq [X₁, X₂])) := by
  have hX1ne : X₁.Nonempty := by
    obtain ⟨y₀, _⟩ := hYne
    have : Nonempty V := ⟨y₀⟩
    obtain ⟨s, hs⟩ := Digraph.IsAcyclic.exists_isSource (h := hacyc)
    exact ⟨s, hsrc hs⟩
  let φ : V → ContractVertex Y × FamilyContractVertex ![X₁, X₂] :=
    fun v ↦ (contractMap Y v, familyContractMap ![X₁, X₂] v)
  have hiso_fam := isoVrspInOfSetEq
    (theorem_2_vrspInSet_eq hacyc h1Y hYX2 h12 huniv hYne hX2ne hdisj_lbl hsync
      hsrc hfwd1Y hfwdYX2 hfwd12)
    (Equiv.ofInjective φ (theorem_2_phi_inj h1Y hYX2 h12 huniv))
    (theorem_2_family_adj_iff hacyc h1Y hYX2 h12 huniv hcomp1Y hcompYX2 hsync
      hfwd1Y hfwdYX2 hfwd12 hX1ne hX2ne)
  exact hiso_fam.trans (vrspInCongr (Iso.refl _) (twoSeqIso G h12 hX1ne hX2ne))

/-- Second decomposition theorem under full `vrsp`: repaired by requiring
`G.sinks ⊆ X₂`. -/
noncomputable def theorem_2_vrsp {V : Type u} {L : Type v} [Finite V]
    (G : LabelledDigraph V L) (hacyc : G.IsAcyclic) {X₁ Y X₂ : Set V}
    (hYne : Y.Nonempty) (hX2ne : X₂.Nonempty)
    (h1Y : Disjoint X₁ Y) (hYX2 : Disjoint Y X₂) (h12 : Disjoint X₁ X₂)
    (huniv : X₁ ∪ Y ∪ X₂ = Set.univ)
    (hcomp1Y : IsCompleteBipartiteCut G X₁ Y) (hcompYX2 : IsCompleteBipartiteCut G Y X₂)
    (hdisj_lbl : Disjoint (G.cutLabels X₁ X₂) (G.cutLabels X₁ Y ∪ G.cutLabels Y X₂))
    (hsync : OnlyThreeCutSynchronising G X₁ Y X₂)
    (hsrc : G.sources ⊆ X₁) (hsnk : G.sinks ⊆ X₂)
    (hfwd1Y : G.HasNoBackwardArcs X₁ Y) (hfwdYX2 : G.HasNoBackwardArcs Y X₂)
    (hfwd12 : G.HasNoBackwardArcs X₁ X₂) :
    Iso G (vrsp (G.contract Y) (G.contractSeq [X₁, X₂])) := by
  have hX1ne : X₁.Nonempty := by
    obtain ⟨y₀, _⟩ := hYne
    have : Nonempty V := ⟨y₀⟩
    obtain ⟨s, hs⟩ := Digraph.IsAcyclic.exists_isSource (h := hacyc)
    exact ⟨s, hsrc hs⟩
  let φ : V → ContractVertex Y × FamilyContractVertex ![X₁, X₂] :=
    fun v ↦ (contractMap Y v, familyContractMap ![X₁, X₂] v)
  let Z : Set (ContractVertex Y × FamilyContractVertex ![X₁, X₂]) := Set.range φ
  have hZ_in := theorem_2_vrspInSet_eq hacyc h1Y hYX2 h12 huniv hYne hX2ne hdisj_lbl hsync
    hsrc hfwd1Y hfwdYX2 hfwd12
  have hadj_iff := theorem_2_family_adj_iff hacyc h1Y hYX2 h12 huniv hcomp1Y hcompYX2
    hsync hfwd1Y hfwdYX2 hfwd12 hX1ne hX2ne
  have hZ_sub : Z ⊆ vrspSet (G.contract Y) (G.contractFamily ![X₁, X₂]) := by
    refine subset_vrspSet ?_
    rintro _ ⟨v, rfl⟩
    have hv_in : φ v ∈ surviveStepIn (G.contract Y) (G.contractFamily ![X₁, X₂]) Z := by
      have hv_vrsp : φ v ∈ vrspInSet (G.contract Y) (G.contractFamily ![X₁, X₂]) := by
        rw [hZ_in]; exact ⟨v, rfl⟩
      rw [← vrspInSet_fixed, hZ_in] at hv_vrsp
      exact hv_vrsp
    refine ⟨⟨v, rfl⟩, hv_in.2, fun ⟨q, hq⟩ ↦ ?_⟩
    rcases mem_three_parts huniv v with hv | hv | hv
    · have hns : v ∉ G.sinks := fun hs ↦ h12.le_bot ⟨hv, hsnk hs⟩
      obtain ⟨w, l, hvw⟩ := (G.notMem_sinks_iff v).mp hns
      exact ⟨φ w, ⟨w, rfl⟩, l, (hadj_iff v w l).mpr hvw⟩
    · have hns : v ∉ G.sinks := fun hs ↦ hYX2.le_bot ⟨hv, hsnk hs⟩
      obtain ⟨w, l, hvw⟩ := (G.notMem_sinks_iff v).mp hns
      exact ⟨φ w, ⟨w, rfl⟩, l, (hadj_iff v w l).mpr hvw⟩
    · rw [cartesianProd_hasEdge_iff] at hq
      rcases hq with ⟨⟨l, hl⟩, _⟩ | ⟨_, ⟨l, hl⟩⟩
      · dsimp only [φ] at hl
        rw [contractMap_of_notMem (hYX2.notMem_of_mem_right hv)] at hl
        cases hq1 : q.1 with
        | contracted =>
          rw [hq1] at hl
          obtain ⟨y, hy, hvy⟩ := (G.contract_adj_keep_contracted Y _ l).mp hl
          exact absurd hvy (hfwdYX2 v hv y hy l)
        | keep w =>
          rw [hq1] at hl
          have hvw := (G.contract_adj_keep_keep_of_isAcyclic hacyc Y _ _ l).mp hl
          exact ⟨φ w.1, ⟨w.1, rfl⟩, l, (hadj_iff v w.1 l).mpr hvw⟩
      · exfalso
        dsimp only [φ] at hl
        rw [familyContractMap_of_mem (pair_disjoint h12) (i := 1) hv] at hl
        rcases hl with ⟨hne, x, y, hx, hy, hxy⟩
        have hx2 := fam_mem_contracted_1_iff h1Y hYX2 h12 huniv hx
        rcases mem_three_parts huniv y with h | h | h
        · exact hfwd12 x hx2 y h l hxy
        · exact hfwdYX2 x hx2 y h l hxy
        · exact hne ((familyContractMap_of_mem (pair_disjoint h12) (i := 1) h).symm.trans hy)
  have hZ_eq : vrspSet (G.contract Y) (G.contractFamily ![X₁, X₂]) = Z :=
    subset_antisymm ((vrspSet_subset_vrspInSet _ _).trans hZ_in.le) hZ_sub
  exact (isoVrspOfSetEq hZ_eq (Equiv.ofInjective φ (theorem_2_phi_inj h1Y hYX2 h12 huniv))
    hadj_iff).trans (vrspCongr (Iso.refl _) (twoSeqIso G h12 hX1ne hX2ne))

end Theorem2Main

end Papers.arxiv_2105_10828
