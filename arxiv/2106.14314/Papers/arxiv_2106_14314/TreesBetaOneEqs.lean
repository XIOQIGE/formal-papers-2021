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

public import Papers.arxiv_2106_14314.TreesBetaOneDP

/-!
# Dynamic Programming Recurrence Equations for $\beta_1$ on Trees

This module proves the dynamic programming recurrence equations (Eqs. (2)–(15)) from
Section 5.2 of Richard C. Tillquist, Rafael M. Frongillo, and Manuel E. Lladser, *Truncated Metric
Dimension for Finite Graphs* (`arXiv:2106.14314v1`).

## Main declarations

* `Papers.arxiv_2106_14314.dpRIn_eq`, `Papers.arxiv_2106_14314.dpR''_eq`,
  `Papers.arxiv_2106_14314.dpR'_eq`, `Papers.arxiv_2106_14314.dpR'''_eq`,
  `Papers.arxiv_2106_14314.dpR_eq`, `Papers.arxiv_2106_14314.dpR_eq_expanded`.

## Source correspondence & errata

* `arxiv.tex` (`arXiv:2106.14314v1`), Section 5.2, Eqs. (2)–(15).
* Eqs. (4)–(5) and (13)–(14) omit `u ≠ w` in $\min_{u, w \in C(v)}$ and misprint `C(u) \ {x}` for
  `C(w) \ {x}` in the second inner minimum; `dpR'''_eq` and `dpR_eq_expanded` formalize the repair.
-/

public section

namespace Papers.arxiv_2106_14314

open SimpleGraph

section DPHelpers

variable {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)

private lemma dom_mem {G : SimpleGraph V} {A R : Set V} (h : IsLocatingDominatingOn G A R)
    {v : V} (hv : v ∈ A) : ∃ r ∈ R, truncatedEDist G 1 v r ≤ 1 :=
  ((isLocatingDominatingOn_def G A R).mp h).1 v hv

private lemma dom_inj {G : SimpleGraph V} {A R : Set V} (h : IsLocatingDominatingOn G A R)
    {u v : V} (hu : u ∈ A) (hv : v ∈ A)
    (heq : ∀ r ∈ R, truncatedEDist G 1 u r = truncatedEDist G 1 v r) : u = v :=
  ((isLocatingDominatingOn_def G A R).mp h).2 hu hv heq

private lemma exists_child_mem_sector_of_mem_ne {root v x : V}
    (hx : x ∈ hT.sector root v) (hne : x ≠ v) :
    ∃ c, hT.IsChild root v c ∧ x ∈ hT.sector root c := by
  obtain ⟨c, hc, -⟩ := (hT.mem_sector_ne_iff_existsUnique_child).mp ⟨hx, hne⟩; exact ⟨c, hc⟩

private lemma pairwiseDisjoint_of_subset_sector [T.LocallyFinite] {root v : V}
    (f : V → Finset V) (hf : ∀ c ∈ hT.childrenFinset root v, (f c : Set V) ⊆ hT.sector root c) :
    Set.PairwiseDisjoint (hT.childrenFinset root v : Set V) f := by
  classical
  intro c₁ hc₁ c₂ hc₂ hne
  have hc₁' := hT.mem_childrenFinset_iff.mp (Finset.mem_coe.mp hc₁)
  have hc₂' := hT.mem_childrenFinset_iff.mp (Finset.mem_coe.mp hc₂)
  change Disjoint _ _; rw [Finset.disjoint_left]; intro r hr₁ hr₂
  exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc₁' hc₂' hne)
    (hf c₁ (Finset.mem_coe.mp hc₁) hr₁) (hf c₂ (Finset.mem_coe.mp hc₂) hr₂)

private lemma biUnion_subset_sector_sdiff [T.LocallyFinite] [DecidableEq V] {root v : V}
    (f : V → Finset V) (hf : ∀ c ∈ hT.childrenFinset root v, (f c : Set V) ⊆ hT.sector root c) :
    (((hT.childrenFinset root v).biUnion f : Finset V) : Set V) ⊆ hT.sector root v \ {v} := by
  intro r hr; rw [Finset.mem_coe, Finset.mem_biUnion] at hr; obtain ⟨c, hcC, hrc⟩ := hr
  have hc := hT.mem_childrenFinset_iff.mp hcC
  exact ⟨hT.isAncestor_trans hc.isAncestor (hf c hcC hrc),
    fun h ↦ hT.notMem_sector_of_isChild hc (h ▸ hf c hcC hrc)⟩

private lemma exists_family_dpR [Finite V] (root : V) (S : Finset V) :
    ∃ f : V → Finset V, (∀ c ∈ S, (f c : Set V) ⊆ hT.sector root c) ∧
      (∀ c ∈ S, IsLocatingDominatingOn T (hT.sector root c) (f c : Set V)) ∧
      (∀ c ∈ S, ((f c).card : ℕ∞) = dpR T hT root c) := by
  classical
  choose R hsub hdom hcard using
    fun c (_ : c ∈ S) ↦ exists_finset_card_eq_dpR (dpR_lt_top (T := T) (hT := hT) root c)
  exact ⟨fun c ↦ if hc : c ∈ S then R c hc else ∅, fun c hc ↦ by simp [hc, hsub c hc],
    fun c hc ↦ by simp [hc, hdom c hc], fun c hc ↦ by simp [hc, hcard c hc]⟩

private lemma exists_family_dpR' [Finite V] (root : V) (S : Finset V) :
    ∃ f : V → Finset V, (∀ c ∈ S, (f c : Set V) ⊆ hT.sector root c) ∧
      (∀ c ∈ S, IsLocatingDominatingOn T (hT.sector root c \ {c}) (f c : Set V)) ∧
      (∀ c ∈ S, ∃ r ∈ f c, truncatedEDist T 1 c r ≤ 1) ∧
      (∀ c ∈ S, ((f c).card : ℕ∞) = dpR' T hT root c) := by
  classical
  choose R hsub hdom hdomc hcard using
    fun c (_ : c ∈ S) ↦ exists_finset_card_eq_dpR' (dpR'_lt_top (T := T) (hT := hT) root c)
  exact ⟨fun c ↦ if hc : c ∈ S then R c hc else ∅, fun c hc ↦ by simp [hc, hsub c hc],
    fun c hc ↦ by simp [hc, hdom c hc], fun c hc ↦ by simp [hc, hdomc c hc],
    fun c hc ↦ by simp [hc, hcard c hc]⟩

private lemma dpRIn_le_of_mem_sdiff {root v : V} {R : Finset V} (hv : v ∈ R)
    (hsub : (R : Set V) ⊆ hT.sector root v)
    (hdom : IsLocatingDominatingOn T (hT.sector root v \ {v}) (R : Set V)) :
    dpRIn T hT root v ≤ (R.card : ℕ∞) := by
  classical
  refine dpRIn_le_of_isLocatingDominatingOn hv hsub ?_; rw [isLocatingDominatingOn_def]
  refine ⟨fun x hx ↦ if hxv : x = v then ⟨v, hv, by simp [hxv]⟩ else dom_mem hdom ⟨hx, hxv⟩,
    fun x y hx hy heq ↦ ?_⟩
  by_cases hxv : x = v
  · have h0 := heq v (Finset.mem_coe.mpr hv)
    rw [hxv, truncatedEDist_self, eq_comm, truncatedEDist_eq_zero_iff] at h0
    exact hxv.trans h0.symm
  · by_cases hyv : y = v
    · have h0 := heq v (Finset.mem_coe.mpr hv)
      rw [hyv, truncatedEDist_self, truncatedEDist_eq_zero_iff] at h0; exact h0.trans hyv.symm
    · exact dom_inj hdom ⟨hx, hxv⟩ ⟨hy, hyv⟩ heq

private lemma isLocatingDominatingOn_filter_aux {root v u : V} {A : Set V} {R : Finset V}
    (hu : hT.IsChild root v u) (hA : A ⊆ hT.sector root u)
    (hadj : ∀ x ∈ A, ∀ r ∈ R, T.Adj x r → r ∈ hT.sector root u)
    (hdom : IsLocatingDominatingOn T (hT.sector root v \ {v}) (R : Set V)) :
    IsLocatingDominatingOn T A ((sectorFilter hT root R u : Finset V) : Set V) := by
  rw [isLocatingDominatingOn_iff_neighborSet] at hdom ⊢
  have hsub : A ⊆ hT.sector root v \ {v} := fun x hx ↦
    ⟨hT.isAncestor_trans hu.isAncestor (hA hx), fun h ↦ hT.notMem_sector_of_isChild hu (h ▸ hA hx)⟩
  have hnei : ∀ x ∈ A,
      (sectorFilter hT root R u : Set V) ∩ T.neighborSet x = (R : Set V) ∩ T.neighborSet x := by
    intro x hx; ext r
    simp only [Set.mem_inter_iff, Finset.mem_coe, mem_sectorFilter_iff, mem_neighborSet]
    exact ⟨fun ⟨⟨hr, _⟩, h⟩ ↦ ⟨hr, h⟩, fun ⟨hr, h⟩ ↦ ⟨⟨hr, hadj x hx r hr h⟩, h⟩⟩
  refine ⟨fun x hx ↦ ?_, fun x hx y hy heq ↦ ?_⟩
  · rcases hdom.1 x (hsub hx) with hxR | ⟨r, hr, h⟩
    · exact Or.inl (Finset.mem_coe.mpr ((mem_sectorFilter_iff hT).mpr ⟨hxR, hA hx⟩))
    · exact Or.inr ⟨r, Finset.mem_coe.mpr ((mem_sectorFilter_iff hT).mpr ⟨hr, hadj x hx r hr h⟩), h⟩
  · have hin : ∀ {z}, z ∈ A → z ∉ (sectorFilter hT root R u : Set V) → z ∉ (R : Set V) :=
      fun hzA hzF hzR ↦ hzF (Finset.mem_coe.mpr ((mem_sectorFilter_iff hT).mpr ⟨hzR, hA hzA⟩))
    exact hdom.2 ⟨hsub hx.1, hin hx.1 hx.2⟩ ⟨hsub hy.1, hin hy.1 hy.2⟩
      ((hnei x hx.1).symm.trans (heq.trans (hnei y hy.1)))

private lemma isLocatingDominatingOn_filter_sector_sdiff {root v u : V} {R : Finset V}
    (hu : hT.IsChild root v u)
    (hdom : IsLocatingDominatingOn T (hT.sector root v \ {v}) (R : Set V)) :
    IsLocatingDominatingOn T (hT.sector root u \ {u})
      ((sectorFilter hT root R u : Finset V) : Set V) :=
  isLocatingDominatingOn_filter_aux hT hu Set.sdiff_subset
    (fun _ hx _ _ h ↦ adj_mem_sector_of_mem_sector_ne hT hx.1 hx.2 h) hdom

private lemma isLocatingDominatingOn_filter_sector {root v u : V} {R : Finset V}
    (hu : hT.IsChild root v u) (hv : v ∉ R)
    (hdom : IsLocatingDominatingOn T (hT.sector root v \ {v}) (R : Set V)) :
    IsLocatingDominatingOn T (hT.sector root u)
      ((sectorFilter hT root R u : Finset V) : Set V) :=
  isLocatingDominatingOn_filter_aux hT hu Set.Subset.rfl (fun x hx r hr h ↦ by
    by_cases hxu : x = u
    · subst hxu; rcases adj_eq_or_isChild_of_isChild hT hu h with rfl | hc
      · exact False.elim (hv hr)
      · exact hc.isAncestor
    · exact adj_mem_sector_of_mem_sector_ne hT hx hxu h) hdom

private lemma dpR_le_sectorFilter {root v c : V} {R : Finset V}
    (hc : hT.IsChild root v c) (hv : v ∉ R)
    (hdom : IsLocatingDominatingOn T (hT.sector root v \ {v}) (R : Set V)) :
    dpR T hT root c ≤ ((sectorFilter hT root R c).card : ℕ∞) :=
  dpR_le_of_isLocatingDominatingOn (coe_sectorFilter_subset hT root R c)
    (isLocatingDominatingOn_filter_sector hT hc hv hdom)

private lemma card_sector_partition_erase_le [T.LocallyFinite] [DecidableEq V]
    {root v u : V} {R : Finset V} (hsub : (R : Set V) ⊆ hT.sector root v)
    (hv : v ∉ R) (huC : u ∈ hT.childrenFinset root v) :
    ((sectorFilter hT root R u).card : ℕ∞) +
      ∑ w ∈ (hT.childrenFinset root v).erase u, ((sectorFilter hT root R w).card : ℕ∞) ≤
      (R.card : ℕ∞) := by
  have hpart := congrArg (Nat.cast (R := ℕ∞)) (card_sector_partition_of_notMem hT hsub hv)
  push_cast at hpart; rw [hpart, ← Finset.add_sum_erase (hT.childrenFinset root v) _ huC]

private lemma exists_child_all_others_dominated [T.LocallyFinite] [DecidableEq V]
    {root v : V} {R : Finset V} (hv : v ∈ R)
    (hdom : IsLocatingDominatingOn T (hT.sector root v \ {v}) (R : Set V))
    (hC : (hT.childrenFinset root v).Nonempty) :
    ∃ u ∈ hT.childrenFinset root v, ∀ w ∈ (hT.childrenFinset root v).erase u,
      ∃ r ∈ sectorFilter hT root R w, truncatedEDist T 1 w r ≤ 1 := by
  classical
  let domChild (w : V) : Prop := ∃ r ∈ sectorFilter hT root R w, truncatedEDist T 1 w r ≤ 1
  by_cases hall : ∀ w ∈ hT.childrenFinset root v, domChild w
  · obtain ⟨u, hu⟩ := hC; exact ⟨u, hu, fun w hw ↦ hall w (Finset.mem_of_mem_erase hw)⟩
  · push Not at hall; obtain ⟨u, huC, hubad⟩ := hall
    refine ⟨u, huC, fun w hw ↦ ?_⟩; by_contra hwbad
    have nei_eq : ∀ c, hT.IsChild root v c → ¬ domChild c →
        c ∈ (hT.sector root v \ {v}) \ (R : Set V) ∧ (R : Set V) ∩ T.neighborSet c = {v} := by
      intro c hc hcbad
      refine ⟨⟨⟨hc.isAncestor, hc.ne.symm⟩, fun h ↦ hcbad ⟨c, (mem_sectorFilter_iff hT).mpr
        ⟨h, hT.self_mem_sector root c⟩, by simp⟩⟩, ?_⟩
      ext r; simp only [Set.mem_inter_iff, Finset.mem_coe, mem_neighborSet, Set.mem_singleton_iff]
      refine ⟨fun ⟨hr, hadj⟩ ↦ ?_, fun h ↦ h ▸ ⟨hv, hc.adj.symm⟩⟩
      rcases adj_eq_or_isChild_of_isChild hT hc hadj with rfl | hchild
      · rfl
      · exact False.elim (hcbad ⟨r, (mem_sectorFilter_iff hT).mpr ⟨hr, hchild.isAncestor⟩,
          (truncatedEDist_one_le_one_iff T c r).mpr (Or.inr hadj)⟩)
    obtain ⟨hu_m, hu_n⟩ := nei_eq u (hT.mem_childrenFinset_iff.mp huC) hubad
    obtain ⟨hw_m, hw_n⟩ :=
      nei_eq w (hT.mem_childrenFinset_iff.mp (Finset.mem_of_mem_erase hw)) hwbad
    exact ((isLocatingDominatingOn_iff_neighborSet T _ _).mp hdom).2 hw_m hu_m
      (hw_n.trans hu_n.symm) |> (Finset.ne_of_mem_erase hw)

private lemma biUnion_children_locating [T.LocallyFinite] [DecidableEq V] {root v : V}
    (f : V → Finset V) (hfsub : ∀ c ∈ hT.childrenFinset root v, (f c : Set V) ⊆ hT.sector root c)
    (hfdom : ∀ c ∈ hT.childrenFinset root v,
      IsLocatingDominatingOn T (hT.sector root c) (f c : Set V)) :
    let R := (hT.childrenFinset root v).biUnion f
    (R : Set V) ⊆ hT.sector root v \ {v} ∧
      IsLocatingDominatingOn T (hT.sector root v \ {v}) (R : Set V) ∧
      (R.card : ℕ∞) = ∑ c ∈ hT.childrenFinset root v, ((f c).card : ℕ∞) := by
  let C := hT.childrenFinset root v; let R := C.biUnion f
  refine ⟨biUnion_subset_sector_sdiff hT f hfsub, ?_,
    by rw [Finset.card_biUnion (pairwiseDisjoint_of_subset_sector hT f hfsub), Nat.cast_sum]⟩
  rw [isLocatingDominatingOn_iff_neighborSet]; refine ⟨fun x hx ↦ ?_, fun x hx y hy heq ↦ ?_⟩
  · obtain ⟨c, hc, hxc⟩ := exists_child_mem_sector_of_mem_ne hT hx.1 hx.2
    have hcC := hT.mem_childrenFinset_iff.mpr hc
    obtain ⟨r, hr, hle⟩ := dom_mem (hfdom c hcC) hxc
    have hrR : r ∈ (R : Set V) := Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨c, hcC, hr⟩)
    rcases (truncatedEDist_one_le_one_iff T x r).mp hle with rfl | hadj <;>
      [exact Or.inl hrR; exact Or.inr ⟨r, hrR, hadj⟩]
  · obtain ⟨cx, hcx, hxx⟩ := exists_child_mem_sector_of_mem_ne hT hx.1.1 hx.1.2
    obtain ⟨cy, hcy, hyy⟩ := exists_child_mem_sector_of_mem_ne hT hy.1.1 hy.1.2
    have hcxC := hT.mem_childrenFinset_iff.mpr hcx
    by_cases hceq : cx = cy
    · subst hceq
      have hsub_nei : ∀ z ∈ hT.sector root cx,
          (f cx : Set V) ∩ T.neighborSet z = (R : Set V) ∩ T.neighborSet z := by
        intro z hz; ext r
        simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_biUnion, mem_neighborSet, R]
        refine ⟨fun ⟨hr, hadj⟩ ↦ ⟨⟨cx, hcxC, hr⟩, hadj⟩, fun ⟨⟨c', hc'C, hrc'⟩, hadj⟩ ↦ ?_⟩
        by_cases hcc' : c' = cx
        · exact ⟨hcc' ▸ hrc', hadj⟩
        · exact False.elim (not_adj_of_isChild_ne hT hcx (hT.mem_childrenFinset_iff.mp hc'C)
            (Ne.symm hcc') hz (hfsub c' hc'C hrc') hadj)
      have hinR : ∀ {z}, z ∉ (R : Set V) → z ∉ (f cx : Set V) :=
        fun hz h ↦ hz (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨cx, hcxC, h⟩))
      exact ((isLocatingDominatingOn_iff_neighborSet T _ _).mp (hfdom cx hcxC)).2
        ⟨hxx, hinR hx.2⟩ ⟨hyy, hinR hy.2⟩ ((hsub_nei x hxx).trans (heq.trans (hsub_nei y hyy).symm))
    · obtain ⟨r, hr, hle⟩ := dom_mem (hfdom cx hcxC) hxx
      have hrR : r ∈ (R : Set V) := Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨cx, hcxC, hr⟩)
      rcases (truncatedEDist_one_le_one_iff T x r).mp hle with rfl | hadj
      · exact False.elim (hx.2 hrR)
      · exact False.elim (not_adj_of_isChild_ne hT hcy hcx (Ne.symm hceq) hyy
          (hfsub cx hcxC hr) ((Set.ext_iff.mp heq r).mp ⟨hrR, hadj⟩).2)

private lemma biUnion_replace_one [T.LocallyFinite] [DecidableEq V] {root v u : V}
    (huC : u ∈ hT.childrenFinset root v) (Ru : Finset V) (Rz : V → Finset V)
    (hRu_sub : (Ru : Set V) ⊆ hT.sector root u)
    (hRu_dom : IsLocatingDominatingOn T (hT.sector root u) (Ru : Set V))
    (hRz_sub : ∀ c ∈ (hT.childrenFinset root v).erase u, (Rz c : Set V) ⊆ hT.sector root c)
    (hRz_dom : ∀ c ∈ (hT.childrenFinset root v).erase u,
      IsLocatingDominatingOn T (hT.sector root c) (Rz c : Set V)) :
    let R := (hT.childrenFinset root v).biUnion fun c ↦ if c = u then Ru else Rz c
    Ru ⊆ R ∧ (R : Set V) ⊆ hT.sector root v \ {v} ∧
      IsLocatingDominatingOn T (hT.sector root v \ {v}) (R : Set V) ∧
      (R.card : ℕ∞) = (Ru.card : ℕ∞) +
        ∑ w ∈ (hT.childrenFinset root v).erase u, ((Rz w).card : ℕ∞) := by
  let C := hT.childrenFinset root v; let f (c : V) : Finset V := if c = u then Ru else Rz c
  have hsub : ∀ c ∈ C, (f c : Set V) ⊆ hT.sector root c := fun c hcC ↦ by
    dsimp only [f]; split_ifs with h
    · exact h ▸ hRu_sub
    · exact hRz_sub c (Finset.mem_erase.mpr ⟨h, hcC⟩)
  have hdom : ∀ c ∈ C, IsLocatingDominatingOn T (hT.sector root c) (f c : Set V) := fun c hcC ↦ by
    dsimp only [f]; split_ifs with h
    · exact h ▸ hRu_dom
    · exact hRz_dom c (Finset.mem_erase.mpr ⟨h, hcC⟩)
  obtain ⟨hRsub, hRdom, hRcard⟩ := biUnion_children_locating hT f hsub hdom
  refine ⟨fun r hr ↦ Finset.mem_biUnion.mpr ⟨u, huC, by simp [hr]⟩, hRsub, hRdom, ?_⟩
  rw [hRcard, ← Finset.add_sum_erase C _ huC, show (f u).card = Ru.card by simp [f]]
  congr 1; exact Finset.sum_congr rfl fun w hw ↦ by simp [f, Finset.ne_of_mem_erase hw]

private lemma isLocatingDominatingOn_of_sdiff_and_sep_v {root v u : V} {R : Finset V}
    (hu : hT.IsChild root v u) (huR : u ∈ R)
    (hdom_sdiff : IsLocatingDominatingOn T (hT.sector root v \ {v}) (R : Set V))
    (hsep : ∀ z ∈ (hT.sector root v \ {v}) \ (R : Set V),
      (R : Set V) ∩ T.neighborSet v ≠ (R : Set V) ∩ T.neighborSet z) :
    IsLocatingDominatingOn T (hT.sector root v) (R : Set V) := by
  rw [isLocatingDominatingOn_iff_neighborSet] at hdom_sdiff ⊢
  refine ⟨fun x hx ↦ ?_, fun x hx y hy heq ↦ ?_⟩
  · by_cases hxv : x = v
    · exact Or.inr ⟨u, Finset.mem_coe.mpr huR, hxv ▸ hu.adj⟩
    · exact hdom_sdiff.1 x ⟨hx, hxv⟩
  · by_cases hxv : x = v <;> by_cases hyv : y = v
    · exact hxv.trans hyv.symm
    · exact False.elim (hsep y ⟨⟨hy.1, hyv⟩, hy.2⟩ (hxv ▸ heq))
    · exact False.elim (hsep x ⟨⟨hx.1, hxv⟩, hx.2⟩ (hyv ▸ heq.symm))
    · exact hdom_sdiff.2 ⟨⟨hx.1, hxv⟩, hx.2⟩ ⟨⟨hy.1, hyv⟩, hy.2⟩ heq

private lemma insert_root_children_locating [T.LocallyFinite] [DecidableEq V] {root v u : V}
    (huC : u ∈ hT.childrenFinset root v) (Rc : V → Finset V)
    (hRc_sub : ∀ c ∈ hT.childrenFinset root v, (Rc c : Set V) ⊆ hT.sector root c)
    (hRc_dom : ∀ c ∈ hT.childrenFinset root v,
      IsLocatingDominatingOn T (hT.sector root c \ {c}) (Rc c : Set V))
    (hRc_v : ∀ w ∈ (hT.childrenFinset root v).erase u,
      ∃ r ∈ Rc w, truncatedEDist T 1 w r ≤ 1) :
    let R := insert v ((hT.childrenFinset root v).biUnion Rc)
    v ∈ R ∧ (R : Set V) ⊆ hT.sector root v ∧
      IsLocatingDominatingOn T (hT.sector root v) (R : Set V) ∧
      (R.card : ℕ∞) = 1 + ((Rc u).card : ℕ∞) +
        ∑ w ∈ (hT.childrenFinset root v).erase u, ((Rc w).card : ℕ∞) := by
  let C := hT.childrenFinset root v; let R := insert v (C.biUnion Rc)
  have hBsub := biUnion_subset_sector_sdiff hT Rc hRc_sub
  have hRsub : (R : Set V) ⊆ hT.sector root v := fun r hr ↦ by
    rcases Finset.mem_insert.mp hr with hrv | hrb <;>
      [exact hrv ▸ hT.self_mem_sector root v; exact (hBsub hrb).1]
  have hcard : (R.card : ℕ∞) = 1 + ((Rc u).card : ℕ∞) + ∑ w ∈ C.erase u, ((Rc w).card : ℕ∞) := by
    rw [Finset.card_insert_of_notMem (fun h ↦ (hBsub h).2 rfl),
      Finset.card_biUnion (pairwiseDisjoint_of_subset_sector hT Rc hRc_sub),
      add_comm, ← Finset.add_sum_erase C _ huC]; push_cast; ring
  refine ⟨Finset.mem_insert_self v _, hRsub, ?_, hcard⟩
  have memR : ∀ {c r}, c ∈ C → r ∈ Rc c → r ∈ (R : Set V) := fun {c r} hc hr ↦
    Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, hc, hr⟩))
  rw [isLocatingDominatingOn_iff_neighborSet]; refine ⟨fun x hx ↦ ?_, fun x hx y hy heq ↦ ?_⟩
  · by_cases hxv : x = v
    · rw [hxv]; exact Or.inl (Finset.mem_coe.mpr (Finset.mem_insert_self v _))
    · obtain ⟨c, hc, hxc⟩ := exists_child_mem_sector_of_mem_ne hT hx hxv
      by_cases hxc_eq : x = c
      · exact Or.inr ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_self v _), hxc_eq ▸ hc.adj.symm⟩
      · have hcC := hT.mem_childrenFinset_iff.mpr hc
        obtain ⟨r, hr, hle⟩ := dom_mem (hRc_dom c hcC) ⟨hxc, hxc_eq⟩
        rcases (truncatedEDist_one_le_one_iff T x r).mp hle with rfl | hadj
        · exact Or.inl (memR hcC hr)
        · exact Or.inr ⟨r, memR hcC hr, hadj⟩
  · have hxv : x ≠ v := fun h ↦ hx.2 (by rw [h]; simp)
    have hyv : y ≠ v := fun h ↦ hy.2 (by rw [h]; simp)
    obtain ⟨cx, hcx, hxx⟩ := exists_child_mem_sector_of_mem_ne hT hx.1 hxv
    obtain ⟨cy, hcy, hyy⟩ := exists_child_mem_sector_of_mem_ne hT hy.1 hyv
    by_cases hceq : cx = cy
    · subst hceq; have hcxC := hT.mem_childrenFinset_iff.mpr hcx
      have hnei_sdiff : ∀ {z : V}, z ∈ hT.sector root cx \ {cx} →
          (Rc cx : Set V) ∩ T.neighborSet z = (R : Set V) ∩ T.neighborSet z := by
        intro z hz; ext r; simp only [Set.mem_inter_iff, Finset.mem_coe, mem_neighborSet]
        refine ⟨fun ⟨hr, hadj⟩ ↦ ⟨Finset.mem_coe.mp (memR hcxC hr), hadj⟩, fun ⟨hr, hadj⟩ ↦ ?_⟩
        have hr_sec := adj_mem_sector_of_mem_sector_ne hT hz.1 hz.2 hadj
        rcases Finset.mem_insert.mp hr with hrv | hrb
        · exact False.elim (hT.notMem_sector_of_isChild hcx (hrv ▸ hr_sec))
        · rw [Finset.mem_biUnion] at hrb; obtain ⟨w, hwC, hrw⟩ := hrb
          by_cases hcw : cx = w
          · subst hcw; exact ⟨hrw, hadj⟩
          · exact False.elim (Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hcx
              (hT.mem_childrenFinset_iff.mp hwC) hcw) hr_sec (hRc_sub w hwC hrw))
      have hchild_ne : ∀ z ∈ hT.sector root cx, z ≠ cx →
          (R : Set V) ∩ T.neighborSet cx ≠ (R : Set V) ∩ T.neighborSet z := fun z hz hzc heqc ↦
        hT.notMem_sector_of_isChild hcx (adj_mem_sector_of_mem_sector_ne hT hz hzc
          ((Set.ext_iff.mp heqc v).mp
            ⟨Finset.mem_coe.mpr (Finset.mem_insert_self v _), hcx.adj.symm⟩).2)
      by_cases hxc : x = cx
      · by_contra hyx; exact hchild_ne y hyy (fun h ↦ hyx (hxc.trans h.symm)) (hxc ▸ heq)
      · by_cases hyc : y = cx
        · by_contra hxy; exact hchild_ne x hxx (fun h ↦ hxy (h.trans hyc.symm)) (hyc ▸ heq.symm)
        · exact ((isLocatingDominatingOn_iff_neighborSet T _ _).mp (hRc_dom cx hcxC)).2
            ⟨⟨hxx, hxc⟩, fun h ↦ hx.2 (memR hcxC h)⟩ ⟨⟨hyy, hyc⟩, fun h ↦ hy.2 (memR hcxC h)⟩
            ((hnei_sdiff ⟨hxx, hxc⟩).trans (heq.trans (hnei_sdiff ⟨hyy, hyc⟩).symm))
    · have hneq_one : ∀ c₁ c₂, hT.IsChild root v c₁ → hT.IsChild root v c₂ → c₁ ≠ c₂ →
          c₂ ≠ u → ∀ z₁ ∈ hT.sector root c₁, ∀ z₂ ∈ hT.sector root c₂, z₂ ∉ (R : Set V) →
          (R : Set V) ∩ T.neighborSet z₁ ≠ (R : Set V) ∩ T.neighborSet z₂ := by
        intro c₁ c₂ hc₁ hc₂ hne hc₂u z₁ hz₁ z₂ hz₂ hz₂R heq'
        have hc₂C := hT.mem_childrenFinset_iff.mpr hc₂
        have hdom_z₂ : ∃ r ∈ Rc c₂, truncatedEDist T 1 z₂ r ≤ 1 := by
          by_cases hzc : z₂ = c₂
          · rw [hzc]; exact hRc_v c₂ (Finset.mem_erase.mpr ⟨hc₂u, hc₂C⟩)
          · exact dom_mem (hRc_dom c₂ hc₂C) ⟨hz₂, hzc⟩
        obtain ⟨r, hr, hle⟩ := hdom_z₂
        rcases (truncatedEDist_one_le_one_iff T z₂ r).mp hle with rfl | hadj
        · exact hz₂R (memR hc₂C hr)
        · exact not_adj_of_isChild_ne hT hc₁ hc₂ hne hz₁ (hRc_sub c₂ hc₂C hr)
            ((Set.ext_iff.mp heq' r).mpr ⟨Finset.mem_coe.mp (memR hc₂C hr), hadj⟩).2
      by_cases hcyu : cy = u
      · exact False.elim
          (hneq_one cy cx hcy hcx (Ne.symm hceq) (hcyu ▸ hceq) y hyy x hxx hx.2 heq.symm)
      · exact False.elim (hneq_one cx cy hcx hcy hceq hcyu x hxx y hyy hy.2 heq)

end DPHelpers

/-! ### Non-Leaf DP Recurrence Equations (Eqs. (2)–(15)) -/

section TreeDPEqs

variable {V : Type*} [Finite V] {T : SimpleGraph V} [T.LocallyFinite] [DecidableEq V]
  {hT : T.IsTree}

/-- Forced-root recurrence `dpRIn_eq`. -/
theorem dpRIn_eq {root v : V} (hC : (hT.childrenFinset root v).Nonempty) :
    dpRIn T hT root v = 1 + ⨅ u ∈ hT.childrenFinset root v,
      (dpR'' T hT root u + ∑ w ∈ (hT.childrenFinset root v).erase u, dpR' T hT root w) := by
  classical
  let C := hT.childrenFinset root v; apply le_antisymm
  · rw [ENat.add_iInf₂]; refine le_iInf₂ fun u huC ↦ ?_
    obtain ⟨Ru, hRu_sub, hRu_dom, hRu_card⟩ :=
      exists_finset_card_eq_dpR'' (dpR''_lt_top (T := T) (hT := hT) root u)
    obtain ⟨Rw, hRw_sub, hRw_dom, hRw_v, hRw_card⟩ := exists_family_dpR' hT root (C.erase u)
    let Rc (c : V) : Finset V := if c = u then Ru else Rw c
    have hRc_sub : ∀ c ∈ C, (Rc c : Set V) ⊆ hT.sector root c := fun c hcC ↦ by
      dsimp only [Rc]; split_ifs with h <;> [exact h ▸ hRu_sub;
        exact hRw_sub c (Finset.mem_erase.mpr ⟨h, hcC⟩)]
    have hRc_dom : ∀ c ∈ C, IsLocatingDominatingOn T (hT.sector root c \ {c}) (Rc c : Set V) :=
      fun c hcC ↦ by dsimp only [Rc]; split_ifs with h <;> [exact h ▸ hRu_dom;
        exact hRw_dom c (Finset.mem_erase.mpr ⟨h, hcC⟩)]
    obtain ⟨hvR, hRsub, hRdom, hRcard⟩ := insert_root_children_locating hT huC Rc hRc_sub hRc_dom
      (fun w hw ↦ by simp [Rc, Finset.ne_of_mem_erase hw, hRw_v w hw])
    refine (dpRIn_le_of_isLocatingDominatingOn hvR hRsub hRdom).trans_eq ?_
    rw [hRcard, show Rc u = Ru by simp [Rc], hRu_card, add_assoc]; congr 2
    exact Finset.sum_congr rfl fun w hw ↦ by simp [Rc, Finset.ne_of_mem_erase hw, hRw_card w hw]
  · rw [dpRIn_def]; refine le_sInf ?_; rintro d ⟨R, hvR, hRsub, hRdom, rfl⟩
    obtain ⟨u, huC, hother⟩ := exists_child_all_others_dominated hT hvR
      (hRdom.mono Set.sdiff_subset Set.Subset.rfl) hC
    have hpart := congrArg (Nat.cast (R := ℕ∞)) (card_sector_partition_of_mem hT hRsub hvR)
    push_cast at hpart; rw [← Finset.add_sum_erase C _ huC] at hpart
    refine le_trans ?_ hpart.ge
    exact add_le_add (le_refl (1 : ℕ∞)) (le_trans (iInf₂_le u huC) (add_le_add
      (dpR''_le_of_isLocatingDominatingOn (coe_sectorFilter_subset hT root R u)
        (isLocatingDominatingOn_filter_sector_sdiff hT (hT.mem_childrenFinset_iff.mp huC)
          (hRdom.mono Set.sdiff_subset Set.Subset.rfl)))
      (Finset.sum_le_sum fun w hw ↦ dpR'_le_of_isLocatingDominatingOn
        (coe_sectorFilter_subset hT root R w) (isLocatingDominatingOn_filter_sector_sdiff hT
          (hT.mem_childrenFinset_iff.mp (Finset.mem_of_mem_erase hw))
          (hRdom.mono Set.sdiff_subset Set.Subset.rfl)) (hother w hw))))

/-- Recurrence equation for `dpR''` (Eqs. (10)–(11)). -/
theorem dpR''_eq {root v : V} (hC : (hT.childrenFinset root v).Nonempty) :
    dpR'' T hT root v =
      min (1 + ⨅ u ∈ hT.childrenFinset root v,
            (dpR'' T hT root u + ∑ w ∈ (hT.childrenFinset root v).erase u, dpR' T hT root w))
          (∑ u ∈ hT.childrenFinset root v, dpR T hT root u) := by
  classical
  let C := hT.childrenFinset root v; rw [← dpRIn_eq hC]; apply le_antisymm
  · refine le_min ((dpR''_le_dpR' root v).trans ((dpR'_le_dpR root v).trans (dpR_le_dpRIn root v)))
      ?_
    obtain ⟨Rc, hRc_sub, hRc_dom, hRc_card⟩ := exists_family_dpR hT root C
    obtain ⟨hRsub, hRdom, hRcard⟩ := biUnion_children_locating hT Rc hRc_sub hRc_dom
    refine (dpR''_le_of_isLocatingDominatingOn (hRsub.trans Set.sdiff_subset) hRdom).trans_eq ?_
    rw [hRcard]; exact Finset.sum_congr rfl hRc_card
  · rw [dpR''_def]; refine le_sInf ?_; rintro d ⟨R, hRsub, hRdom, rfl⟩
    by_cases hv : v ∈ R
    · exact min_le_of_left_le (dpRIn_le_of_mem_sdiff hT hv hRsub hRdom)
    · refine min_le_of_right_le
        (le_trans ?_ (Nat.cast_le.mpr (card_sector_partition_of_notMem hT hRsub hv).ge))
      push_cast; exact Finset.sum_le_sum fun u huC ↦
        dpR_le_sectorFilter hT (hT.mem_childrenFinset_iff.mp huC) hv hRdom

/-- Recurrence equation for `dpR'` (Eqs. (7)–(9)). -/
theorem dpR'_eq {root v : V} (hC : (hT.childrenFinset root v).Nonempty) :
    dpR' T hT root v =
      min (1 + ⨅ u ∈ hT.childrenFinset root v,
            (dpR'' T hT root u + ∑ w ∈ (hT.childrenFinset root v).erase u, dpR' T hT root w))
          (⨅ u ∈ hT.childrenFinset root v,
            (1 + (⨅ w ∈ hT.childrenFinset root u,
                (dpR'' T hT root w + ∑ x ∈ (hT.childrenFinset root u).erase w, dpR' T hT root x)) +
              ∑ w ∈ (hT.childrenFinset root v).erase u, dpR T hT root w)) := by
  classical
  let C := hT.childrenFinset root v; rw [← dpRIn_eq hC]; apply le_antisymm
  · refine le_min ((dpR'_le_dpR root v).trans (dpR_le_dpRIn root v)) (le_iInf₂ fun u huC ↦ ?_)
    by_cases hCu : (hT.childrenFinset root u).Nonempty
    · rw [← dpRIn_eq hCu]
      obtain ⟨Ru, huRu, hRu_sub, hRu_dom, hRu_card⟩ :=
        exists_finset_card_eq_dpRIn (dpRIn_lt_top (T := T) (hT := hT) root u)
      obtain ⟨Rz, hRz_sub, hRz_dom, hRz_card⟩ := exists_family_dpR hT root (C.erase u)
      obtain ⟨huR, hRsub, hRdom, hRcard⟩ :=
        biUnion_replace_one hT huC Ru Rz hRu_sub hRu_dom hRz_sub hRz_dom
      refine (dpR'_le_of_isLocatingDominatingOn (hRsub.trans Set.sdiff_subset) hRdom
        ⟨u, huR huRu, (truncatedEDist_one_le_one_iff T v u).mpr
          (Or.inr (hT.mem_childrenFinset_iff.mp huC).adj)⟩).trans_eq ?_
      rw [hRcard, hRu_card]; congr 1; exact Finset.sum_congr rfl hRz_card
    · rw [Finset.not_nonempty_iff_eq_empty] at hCu; simp [hCu]
  · rw [dpR'_def]; refine le_sInf ?_; rintro d ⟨R, hRsub, hRdom, ⟨r₀, hr₀R, hr₀le⟩, rfl⟩
    by_cases hv : v ∈ R
    · exact min_le_of_left_le (dpRIn_le_of_mem_sdiff hT hv hRsub hRdom)
    · have hu_ex : ∃ u ∈ C, u ∈ R := by
        rcases (truncatedEDist_one_le_one_iff T v r₀).mp hr₀le with rfl | hadj
        · exact absurd hr₀R hv
        · exact ⟨r₀, hT.mem_childrenFinset_iff.mpr
            ((adj_mem_sector_iff_isChild hT root v r₀).mp ⟨hRsub hr₀R, hadj⟩), hr₀R⟩
      obtain ⟨u, huC, huR⟩ := hu_ex
      have hpart_le := card_sector_partition_erase_le hT hRsub hv huC
      have hle_w : ∀ w ∈ C.erase u, dpR T hT root w ≤ ((sectorFilter hT root R w).card : ℕ∞) :=
        fun w hw ↦ dpR_le_sectorFilter hT
          (hT.mem_childrenFinset_iff.mp (Finset.mem_of_mem_erase hw)) hv hRdom
      by_cases hCu : (hT.childrenFinset root u).Nonempty
      · refine min_le_of_right_le (le_trans (iInf₂_le u huC) (le_trans ?_ hpart_le))
        rw [← dpRIn_eq hCu]
        exact add_le_add (dpRIn_le_of_isLocatingDominatingOn
          ((mem_sectorFilter_iff hT).mpr ⟨huR, hT.self_mem_sector root u⟩)
          (coe_sectorFilter_subset hT root R u) (isLocatingDominatingOn_filter_sector hT
            (hT.mem_childrenFinset_iff.mp huC) hv hRdom)) (Finset.sum_le_sum hle_w)
      · rw [Finset.not_nonempty_iff_eq_empty] at hCu; refine min_le_of_left_le ?_; rw [dpRIn_eq hC]
        have h1_u : (1 : ℕ∞) ≤ ((sectorFilter hT root R u).card : ℕ∞) := Nat.cast_le.mpr
          (Finset.card_pos.mpr ⟨u, (mem_sectorFilter_iff hT).mpr ⟨huR, hT.self_mem_sector root u⟩⟩)
        refine le_trans (add_le_add (le_refl (1 : ℕ∞)) (iInf₂_le u huC)) (le_trans ?_ hpart_le)
        rw [dpR''_leaf hCu, zero_add]
        exact add_le_add h1_u (Finset.sum_le_sum fun w hw ↦ (dpR'_le_dpR root w).trans (hle_w w hw))

private lemma dpR'''_le_branch_one {root v u : V} (huC : u ∈ hT.childrenFinset root v) :
    dpR''' T hT root v ≤
      1 + (∑ w ∈ hT.childrenFinset root u, dpR' T hT root w) +
        ∑ w ∈ (hT.childrenFinset root v).erase u, dpR T hT root w := by
  classical
  let C := hT.childrenFinset root v
  obtain ⟨Rx, hRx_sub, hRx_dom, hRx_x, hRx_card⟩ :=
    exists_family_dpR' hT root (hT.childrenFinset root u)
  obtain ⟨Rz, hRz_sub, hRz_dom, hRz_card⟩ := exists_family_dpR hT root (C.erase u)
  let Ru := insert u ((hT.childrenFinset root u).biUnion Rx)
  obtain ⟨huRu, hRu_sub, hRu_dom, hRu_card⟩ :
      u ∈ Ru ∧ (Ru : Set V) ⊆ hT.sector root u ∧
        IsLocatingDominatingOn T (hT.sector root u) (Ru : Set V) ∧
        (Ru.card : ℕ∞) = 1 + ∑ x ∈ hT.childrenFinset root u, dpR' T hT root x := by
    by_cases hCu : (hT.childrenFinset root u).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hCu
      obtain ⟨huRu, hsub, hdom, hcard⟩ := insert_root_children_locating hT hx₀ Rx hRx_sub hRx_dom
        (fun x hx ↦ hRx_x x (Finset.mem_of_mem_erase hx))
      refine ⟨huRu, hsub, hdom, ?_⟩
      rw [hcard, add_assoc, hRx_card x₀ hx₀, Finset.sum_congr rfl fun x hx ↦
        hRx_card x (Finset.mem_of_mem_erase hx), ← Finset.add_sum_erase _ _ hx₀]
    · rw [Finset.not_nonempty_iff_eq_empty] at hCu
      have hsec_u := sector_eq_singleton_of_children_empty (hT := hT) hCu
      have hRu_eq : Ru = {u} := by simp [Ru, hCu]
      refine ⟨by simp [hRu_eq], by simp [hRu_eq, hsec_u], ?_, by simp [hRu_eq, hCu]⟩
      rw [hRu_eq, hsec_u, Finset.coe_singleton, isLocatingDominatingOn_def]
      exact ⟨fun x hx ↦ ⟨u, rfl, by rw [Set.mem_singleton_iff.mp hx]; simp⟩,
        fun x y hx hy _ ↦ by simp only [Set.mem_singleton_iff] at hx hy; rw [hx, hy]⟩
  obtain ⟨hRuR, hRsub, hRdom_sdiff, hRcard⟩ :=
    biUnion_replace_one hT huC Ru Rz hRu_sub hRu_dom hRz_sub hRz_dom
  let R := C.biUnion fun c ↦ if c = u then Ru else Rz c
  have huR : u ∈ R := hRuR huRu; have huc := hT.mem_childrenFinset_iff.mp huC
  have hRdom := isLocatingDominatingOn_of_sdiff_and_sep_v hT huc huR hRdom_sdiff fun z hz heqv ↦ by
    obtain ⟨c, hc, hzc⟩ := exists_child_mem_sector_of_mem_ne hT hz.1.1 hz.1.2
    have hu_in := (Set.ext_iff.mp heqv u).mp ⟨Finset.mem_coe.mpr huR, huc.adj⟩
    by_cases hcu : c = u
    · subst hcu; have huz : hT.IsChild root c z := ⟨hu_in.2.symm, hzc⟩
      have hzC : z ∈ hT.childrenFinset root c := hT.mem_childrenFinset_iff.mpr huz
      obtain ⟨r, hr, hle⟩ := hRx_x z hzC
      have hrR : r ∈ (R : Set V) := Finset.mem_coe.mpr
        (hRuR (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨z, hzC, hr⟩)))
      rcases (truncatedEDist_one_le_one_iff T z r).mp hle with rfl | hadj
      · exact hz.2 hrR
      · have hvr_c : hT.IsChild root v r := ⟨((Set.ext_iff.mp heqv r).mpr ⟨hrR, hadj⟩).2,
          hT.isAncestor_trans huc.isAncestor
            (hT.isAncestor_trans huz.isAncestor (hRx_sub z hzC hr))⟩
        have := hvr_c.vertexLength_eq; have := huz.vertexLength_eq
        have := huc.vertexLength_eq; have := hT.vertexLength_le_of_isAncestor (hRx_sub z hzC hr)
        omega
    · exact not_adj_of_isChild_ne hT hc huc hcu hzc (hT.self_mem_sector root u) hu_in.2
  refine (dpR'''_le_of_isLocatingDominatingOn hRsub hRdom).trans_eq ?_
  rw [hRcard, hRu_card]; congr 1; exact Finset.sum_congr rfl hRz_card

private lemma two_add_iInf_eq_dpRIn_add {root u w : V}
    (hCu : (hT.childrenFinset root u).Nonempty) (hCw : (hT.childrenFinset root w).Nonempty) :
    2 + (⨅ x ∈ hT.childrenFinset root u,
        (dpR'' T hT root x + ∑ y ∈ (hT.childrenFinset root u).erase x, dpR' T hT root y)) +
      (⨅ x ∈ hT.childrenFinset root w,
        (dpR'' T hT root x + ∑ y ∈ (hT.childrenFinset root w).erase x, dpR' T hT root y)) =
      dpRIn T hT root u + dpRIn T hT root w := by
  rw [dpRIn_eq hCu, dpRIn_eq hCw, show (2 : ℕ∞) = 1 + 1 by decide]; ring

private lemma dpR'''_le_branch_two {root v u w : V}
    (huC : u ∈ hT.childrenFinset root v) (hwC : w ∈ (hT.childrenFinset root v).erase u) :
    dpR''' T hT root v ≤
      2 + (⨅ x ∈ hT.childrenFinset root u,
          (dpR'' T hT root x + ∑ y ∈ (hT.childrenFinset root u).erase x, dpR' T hT root y)) +
        (⨅ x ∈ hT.childrenFinset root w,
          (dpR'' T hT root x + ∑ y ∈ (hT.childrenFinset root w).erase x, dpR' T hT root y)) +
        ∑ x ∈ ((hT.childrenFinset root v).erase u).erase w, dpR T hT root x := by
  classical
  let C := hT.childrenFinset root v
  by_cases hCu : (hT.childrenFinset root u).Nonempty
  · by_cases hCw : (hT.childrenFinset root w).Nonempty
    · have hwu := Finset.ne_of_mem_erase hwC; have hwC' := Finset.mem_of_mem_erase hwC
      rw [two_add_iInf_eq_dpRIn_add hCu hCw]
      obtain ⟨Ru, huRu, hRu_sub, hRu_dom, hRu_card⟩ :=
        exists_finset_card_eq_dpRIn (dpRIn_lt_top (T := T) (hT := hT) root u)
      obtain ⟨Rw, hwRw, hRw_sub, hRw_dom, hRw_card⟩ :=
        exists_finset_card_eq_dpRIn (dpRIn_lt_top (T := T) (hT := hT) root w)
      obtain ⟨Rz, hRz_sub, hRz_dom, hRz_card⟩ := exists_family_dpR hT root ((C.erase u).erase w)
      let f (c : V) : Finset V := if c = u then Ru else if c = w then Rw else Rz c
      have hsub : ∀ c ∈ C, (f c : Set V) ⊆ hT.sector root c := fun c hcC ↦ by
        dsimp only [f]; split_ifs with h1 h2 <;> [exact h1 ▸ hRu_sub; exact h2 ▸ hRw_sub;
          exact hRz_sub c (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hcC⟩⟩)]
      have hdom : ∀ c ∈ C, IsLocatingDominatingOn T (hT.sector root c) (f c : Set V) :=
        fun c hcC ↦ by dsimp only [f]; split_ifs with h1 h2 <;> [exact h1 ▸ hRu_dom;
          exact h2 ▸ hRw_dom; exact hRz_dom c (Finset.mem_erase.mpr
            ⟨h2, Finset.mem_erase.mpr ⟨h1, hcC⟩⟩)]
      obtain ⟨hRsub, hRdom_sdiff, hRcard⟩ := biUnion_children_locating hT f hsub hdom
      let R := C.biUnion f
      have huR : u ∈ R := Finset.mem_biUnion.mpr ⟨u, huC, by simp [f, huRu]⟩
      have hwR : w ∈ R := Finset.mem_biUnion.mpr ⟨w, hwC', by simp [f, hwu, hwRw]⟩
      have huc := hT.mem_childrenFinset_iff.mp huC; have hwc := hT.mem_childrenFinset_iff.mp hwC'
      have hRdom := isLocatingDominatingOn_of_sdiff_and_sep_v hT huc huR hRdom_sdiff
        fun z hz heqv ↦ by
          obtain ⟨c, hc, hzc⟩ := exists_child_mem_sector_of_mem_ne hT hz.1.1 hz.1.2
          by_cases hcu : c = u
          · subst hcu; exact not_adj_of_isChild_ne hT hc hwc hwu.symm hzc
              (hT.self_mem_sector root w)
              ((Set.ext_iff.mp heqv w).mp ⟨Finset.mem_coe.mpr hwR, hwc.adj⟩).2
          · exact not_adj_of_isChild_ne hT hc huc hcu hzc (hT.self_mem_sector root u)
              ((Set.ext_iff.mp heqv u).mp ⟨Finset.mem_coe.mpr huR, huc.adj⟩).2
      refine (dpR'''_le_of_isLocatingDominatingOn hRsub hRdom).trans_eq ?_
      rw [hRcard, ← Finset.add_sum_erase C _ huC, ← Finset.add_sum_erase (C.erase u) _ hwC,
        show ((f u).card : ℕ∞) = dpRIn T hT root u by simp [f, hRu_card],
        show ((f w).card : ℕ∞) = dpRIn T hT root w by simp [f, hwu, hRw_card], ← add_assoc]
      congr 1; exact Finset.sum_congr rfl fun z hz ↦ by simp [f, Finset.ne_of_mem_erase hz,
        Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz), hRz_card z hz]
    · rw [Finset.not_nonempty_iff_eq_empty] at hCw; simp [hCw]
  · rw [Finset.not_nonempty_iff_eq_empty] at hCu; simp [hCu]

/-- Recurrence equation for `dpR'''` (Eqs. (12)–(15), repaired with `(C v).erase u` and `C w`;
holds for all `root v : V`, evaluating to `⊤ = ⊤` at leaves). -/
theorem dpR'''_eq (root v : V) :
    dpR''' T hT root v =
      min (⨅ u ∈ hT.childrenFinset root v,
            (1 + (∑ w ∈ hT.childrenFinset root u, dpR' T hT root w) +
              ∑ w ∈ (hT.childrenFinset root v).erase u, dpR T hT root w))
          (⨅ u ∈ hT.childrenFinset root v, ⨅ w ∈ (hT.childrenFinset root v).erase u,
            (2 + (⨅ x ∈ hT.childrenFinset root u,
                (dpR'' T hT root x + ∑ y ∈ (hT.childrenFinset root u).erase x, dpR' T hT root y)) +
              (⨅ x ∈ hT.childrenFinset root w,
                (dpR'' T hT root x + ∑ y ∈ (hT.childrenFinset root w).erase x, dpR' T hT root y)) +
              ∑ x ∈ ((hT.childrenFinset root v).erase u).erase w, dpR T hT root x)) := by
  classical
  let C := hT.childrenFinset root v; apply le_antisymm
  · exact le_min (le_iInf₂ fun u huC ↦ dpR'''_le_branch_one huC)
      (le_iInf₂ fun u huC ↦ le_iInf₂ fun w hwC ↦ dpR'''_le_branch_two huC hwC)
  · rw [dpR'''_def]; refine le_sInf ?_; rintro d ⟨R, hRsub, hRdom, rfl⟩
    have hv : v ∉ R := fun h ↦ (hRsub h).2 rfl
    have hRsub' : (R : Set V) ⊆ hT.sector root v := hRsub.trans Set.sdiff_subset
    have hRdom' : IsLocatingDominatingOn T (hT.sector root v \ {v}) (R : Set V) :=
      hRdom.mono Set.sdiff_subset Set.Subset.rfl
    let K := C.filter (· ∈ R)
    have hK_ne : K.Nonempty := by
      obtain ⟨r, hr, hle⟩ := dom_mem hRdom (hT.self_mem_sector root v)
      rcases (truncatedEDist_one_le_one_iff T v r).mp hle with rfl | hadj
      · exact False.elim (hv hr)
      · exact ⟨r, Finset.mem_filter.mpr ⟨hT.mem_childrenFinset_iff.mpr
          ((adj_mem_sector_iff_isChild hT root v r).mp ⟨hRsub' hr, hadj⟩), hr⟩⟩
    by_cases hleaf_u : ∃ u ∈ K, hT.childrenFinset root u = ∅
    · obtain ⟨u, huK, hCu⟩ := hleaf_u; have huC := (Finset.mem_filter.mp huK).1
      refine min_le_of_left_le
        (le_trans (iInf₂_le u huC) (le_trans ?_ (card_sector_partition_erase_le hT hRsub' hv huC)))
      have h1 : (1 : ℕ∞) + ∑ w ∈ hT.childrenFinset root u, dpR' T hT root w ≤
          ((sectorFilter hT root R u).card : ℕ∞) := by
        rw [hCu, Finset.sum_empty, add_zero]
        exact Nat.cast_le.mpr (Finset.card_pos.mpr ⟨u, (mem_sectorFilter_iff hT).mpr
          ⟨(Finset.mem_filter.mp huK).2, hT.self_mem_sector root u⟩⟩)
      exact add_le_add h1 (Finset.sum_le_sum fun w hw ↦ dpR_le_sectorFilter hT
        (hT.mem_childrenFinset_iff.mp (Finset.mem_of_mem_erase hw)) hv hRdom')
    · push Not at hleaf_u
      by_cases hK1 : K.card = 1
      · obtain ⟨u, hKu⟩ := Finset.card_eq_one.mp hK1; have huK : u ∈ K := by simp [hKu]
        have huC := (Finset.mem_filter.mp huK).1; have huR := (Finset.mem_filter.mp huK).2
        have huc := hT.mem_childrenFinset_iff.mp huC
        refine min_le_of_left_le (le_trans (iInf₂_le u huC)
          (le_trans ?_ (card_sector_partition_erase_le hT hRsub' hv huC)))
        have hRu_filt : ∀ w ∈ hT.childrenFinset root u,
            sectorFilter hT root (sectorFilter hT root R u) w = sectorFilter hT root R w :=
          fun w hw ↦ by ext r; simp only [mem_sectorFilter_iff]; exact ⟨fun ⟨⟨hr, _⟩, hrw⟩ ↦
            ⟨hr, hrw⟩, fun ⟨hr, hrw⟩ ↦ ⟨⟨hr, hT.isAncestor_trans
            (hT.mem_childrenFinset_iff.mp hw).isAncestor hrw⟩, hrw⟩⟩
        have hRu_card : ((sectorFilter hT root R u).card : ℕ∞) = 1 +
            ∑ w ∈ hT.childrenFinset root u, ((sectorFilter hT root R w).card : ℕ∞) := by
          have := congrArg (Nat.cast (R := ℕ∞)) (card_sector_partition_of_mem hT
            (coe_sectorFilter_subset hT root R u)
            ((mem_sectorFilter_iff hT).mpr ⟨huR, hT.self_mem_sector root u⟩))
          push_cast at this; rw [this]; congr 1
          exact Finset.sum_congr rfl fun w hw ↦ congrArg _ (congrArg Finset.card (hRu_filt w hw))
        have hdom_u := isLocatingDominatingOn_filter_sector hT huc hv hRdom'
        have h_all_w : ∀ w ∈ hT.childrenFinset root u,
            dpR' T hT root w ≤ ((sectorFilter hT root R w).card : ℕ∞) := by
          intro w hw; have hwc := hT.mem_childrenFinset_iff.mp hw
          refine dpR'_le_of_isLocatingDominatingOn (coe_sectorFilter_subset hT root R w)
            (hRu_filt w hw ▸ isLocatingDominatingOn_filter_sector_sdiff hT hwc
              (hdom_u.mono Set.sdiff_subset Set.Subset.rfl)) ?_
          by_contra hwbad
          have hwR : w ∉ R := fun h ↦ hwbad ⟨w, (mem_sectorFilter_iff hT).mpr
            ⟨h, hT.self_mem_sector root w⟩, by simp⟩
          have hRv : (R : Set V) ∩ T.neighborSet v = {u} := by
            ext r; simp only [Set.mem_inter_iff, Finset.mem_coe, mem_neighborSet,
              Set.mem_singleton_iff]
            refine ⟨fun ⟨hr, hadj⟩ ↦ ?_, fun h ↦ h ▸ ⟨huR, huc.adj⟩⟩
            have hrK : r ∈ K := Finset.mem_filter.mpr ⟨hT.mem_childrenFinset_iff.mpr
              ((adj_mem_sector_iff_isChild hT root v r).mp ⟨hRsub' hr, hadj⟩), hr⟩
            simpa [hKu] using hrK
          have hRw : (R : Set V) ∩ T.neighborSet w = {u} := by
            ext r; simp only [Set.mem_inter_iff, Finset.mem_coe, mem_neighborSet,
              Set.mem_singleton_iff]
            refine ⟨fun ⟨hr, hadj⟩ ↦ ?_, fun h ↦ h ▸ ⟨huR, hwc.adj.symm⟩⟩
            rcases adj_eq_or_isChild_of_isChild hT hwc hadj with rfl | hchild
            · rfl
            · exact False.elim (hwbad ⟨r, (mem_sectorFilter_iff hT).mpr ⟨hr, hchild.isAncestor⟩,
                (truncatedEDist_one_le_one_iff T w r).mpr (Or.inr hadj)⟩)
          exact hT.notMem_sector_of_isChild huc (((isLocatingDominatingOn_iff_neighborSet T _ _).mp
            hRdom).2 ⟨hT.self_mem_sector root v, hv⟩
            ⟨hT.isAncestor_trans huc.isAncestor hwc.isAncestor, hwR⟩
            (hRv.trans hRw.symm) ▸ hwc.isAncestor)
        rw [hRu_card]; exact add_le_add (add_le_add (le_refl (1 : ℕ∞))
          (Finset.sum_le_sum h_all_w)) (Finset.sum_le_sum fun z hz ↦ dpR_le_sectorFilter hT
            (hT.mem_childrenFinset_iff.mp (Finset.mem_of_mem_erase hz)) hv hRdom')
      · obtain ⟨u, huK, w, hwK, hwu⟩ := Finset.one_lt_card.mp
          (Nat.lt_of_le_of_ne (Finset.card_pos.mpr hK_ne) (Ne.symm hK1))
        have huC := (Finset.mem_filter.mp huK).1; have huR := (Finset.mem_filter.mp huK).2
        have hwC' := (Finset.mem_filter.mp hwK).1; have hwR := (Finset.mem_filter.mp hwK).2
        have hwC : w ∈ C.erase u := Finset.mem_erase.mpr ⟨hwu.symm, hwC'⟩
        have hpart_le2 := card_sector_partition_erase_le hT hRsub' hv huC
        rw [← Finset.add_sum_erase (C.erase u) _ hwC, ← add_assoc] at hpart_le2
        refine min_le_of_right_le
          (le_trans (iInf₂_le u huC) (le_trans (iInf₂_le w hwC) (le_trans ?_ hpart_le2)))
        rw [two_add_iInf_eq_dpRIn_add (hleaf_u u huK) (hleaf_u w hwK)]
        exact add_le_add (add_le_add
          (dpRIn_le_of_isLocatingDominatingOn ((mem_sectorFilter_iff hT).mpr
            ⟨huR, hT.self_mem_sector root u⟩) (coe_sectorFilter_subset hT root R u)
            (isLocatingDominatingOn_filter_sector hT (hT.mem_childrenFinset_iff.mp huC) hv hRdom'))
          (dpRIn_le_of_isLocatingDominatingOn ((mem_sectorFilter_iff hT).mpr
            ⟨hwR, hT.self_mem_sector root w⟩) (coe_sectorFilter_subset hT root R w)
            (isLocatingDominatingOn_filter_sector hT
              (hT.mem_childrenFinset_iff.mp hwC') hv hRdom')))
          (Finset.sum_le_sum fun z hz ↦ dpR_le_sectorFilter hT (hT.mem_childrenFinset_iff.mp
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))) hv hRdom')

/-- Recurrence equation for `dpR` (combining `dpRIn` and `dpR'''`). -/
theorem dpR_eq {root v : V} (hC : (hT.childrenFinset root v).Nonempty) :
    dpR T hT root v =
      min (1 + ⨅ u ∈ hT.childrenFinset root v,
            (dpR'' T hT root u + ∑ w ∈ (hT.childrenFinset root v).erase u, dpR' T hT root w))
          (dpR''' T hT root v) := by
  rw [← dpRIn_eq hC]; apply le_antisymm
  · exact le_min (dpR_le_dpRIn root v) (dpR_le_dpR''' root v)
  · rw [dpR_def]; refine le_sInf ?_; rintro d ⟨R, hsub, hdom, rfl⟩
    by_cases hv : v ∈ R
    · exact min_le_of_left_le (dpRIn_le_of_isLocatingDominatingOn hv hsub hdom)
    · exact min_le_of_right_le
        (dpR'''_le_of_isLocatingDominatingOn (Set.subset_sdiff_singleton hsub hv) hdom)

/-- Expanded 3-branch recurrence equation for `dpR` matching Eqs. (2)–(6) directly. -/
theorem dpR_eq_expanded {root v : V} (hC : (hT.childrenFinset root v).Nonempty) :
    dpR T hT root v =
      min (1 + ⨅ u ∈ hT.childrenFinset root v,
            (dpR'' T hT root u + ∑ w ∈ (hT.childrenFinset root v).erase u, dpR' T hT root w))
        (min (⨅ u ∈ hT.childrenFinset root v, (1 + (∑ w ∈ hT.childrenFinset root u,
                dpR' T hT root w) + ∑ w ∈ (hT.childrenFinset root v).erase u, dpR T hT root w))
            (⨅ u ∈ hT.childrenFinset root v, ⨅ w ∈ (hT.childrenFinset root v).erase u,
              (2 + (⨅ x ∈ hT.childrenFinset root u, (dpR'' T hT root x +
                    ∑ y ∈ (hT.childrenFinset root u).erase x, dpR' T hT root y)) +
                (⨅ x ∈ hT.childrenFinset root w, (dpR'' T hT root x +
                    ∑ y ∈ (hT.childrenFinset root w).erase x, dpR' T hT root y)) +
                ∑ x ∈ ((hT.childrenFinset root v).erase u).erase w, dpR T hT root x))) := by
  rw [dpR_eq hC, dpR'''_eq]

end TreeDPEqs

end Papers.arxiv_2106_14314
