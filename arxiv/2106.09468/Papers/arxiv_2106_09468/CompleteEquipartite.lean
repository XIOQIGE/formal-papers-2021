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

public import Papers.arxiv_2106_09468.CayleyOneFactorization

import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# 1-Factorizations of Complete (Equipartite) Infinite Graphs

This module formalizes Section 4 of Costa and Traetta (`arXiv:2106.09468v1`):

1. **Non-involution complement cardinality** (`card_sdiff_involutionSet_singleton_one`,
   Lemma 4.1): in an infinite group `G`, if `(involutionSet G ∪ {1})ᶜ` is nonempty,
   then its cardinality equals `#G`.
2. **Subgroup complement non-involutions** (`card_sdiff_involutionSet_subgroup`, Theorem 4.2):
   for any infinite group `G` and subgroup `H ≤ G`, if `(involutionSet G ∪ (H : Set G))ᶜ` is
   nonempty, then its cardinality equals `#G`.
3. **Main characterization** (`exists_vertexRegular_oneFactorization_completeEquipartite_iff`,
   Theorem 1.1): for an infinite group `G` and cardinals `m, n`, `K_m[n]` admits a `G`-regular
   `1`-factorization if and only if `G` has a subgroup `H` of size `n` and index `m`.
4. **Complete graph corollary** (`exists_vertexRegular_oneFactorization_completeGraph`,
   Corollary 4.3): for every infinite group `G`, the complete graph `⊤ : SimpleGraph G` admits
   a `G`-regular `1`-factorization.

## Source correspondence

Corresponds to Lemma 4.1, Theorem 4.2, Theorem 1.1, and Corollary 4.3 of `main.tex`
(`arXiv:2106.09468v1`).

## Formalization notes

In the proof of Lemma 4.1 (`main.tex:353`), the paper writes
`C(g) = J ∪ (C(g) ∩ U)` (with `g` a typo for `x`), omitting the identity element `0 ∈ C(x)` since
`0 ∉ I(G)` and `0 ∉ U = G \ (I(G) ∪ {0})`; replacing this with `C(x) ⊆ J ∪ (C(x) ∩ U) ∪ {1}`
preserves `#C(x) < #G` on infinite `G` (`README.md#formalization-notes` §1.1,
`counterexample_centralizer_union_missing_one`).
-/

public section

namespace Papers.arxiv_2106_09468

open SimpleGraph
open scoped Cardinal

/-! ### 1. Cardinalities of Non-Involution Complements -/

section NonInvolutionCardinality

/-- In any infinite group `G`, if `(involutionSet G ∪ {(1 : G)})ᶜ` is nonempty, then its
cardinality equals `#G`. -/
theorem card_sdiff_involutionSet_singleton_one {G : Type*} [Group G] [Infinite G]
    (hne : ((involutionSet G ∪ {(1 : G)})ᶜ).Nonempty) :
    #((involutionSet G ∪ {(1 : G)})ᶜ : Set G) = #G := by
  let U : Set G := (involutionSet G ∪ {(1 : G)})ᶜ
  apply le_antisymm (Cardinal.mk_subtype_le (· ∈ U))
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨x, hxU⟩ := hne
  have hx1 : x ≠ 1 := fun h ↦ hxU (Or.inr (Set.mem_singleton_iff.mpr h))
  have hx_not_inv : x ∉ involutionSet G := fun h ↦ hxU (Or.inl h)
  have hx2 : x * x ≠ 1 := fun h ↦ hx_not_inv (mem_involutionSet_iff.mpr ⟨hx1, h⟩)
  let C : Subgroup G := Subgroup.centralizer {x}
  let J : Set G := (C : Set G) ∩ involutionSet G
  have hmul_sub : (fun j : G ↦ x * j) '' J ⊆ U := by
    rintro _ ⟨j, ⟨hjC, hjI⟩, rfl⟩
    have hcomm : x * j = j * x := Subgroup.mem_centralizer_iff.mp hjC x rfl
    have hj_sq : j * j = 1 := (mem_involutionSet_iff.mp hjI).2
    have hsq : (x * j) * (x * j) = x * x := by
      calc
        (x * j) * (x * j) = x * (j * x) * j := by group
        _ = x * (x * j) * j := by rw [hcomm]
        _ = (x * x) * (j * j) := by group
        _ = x * x := by rw [hj_sq, mul_one]
    have hsq_ne : (x * j) * (x * j) ≠ 1 := by rwa [hsq]
    rintro (hinv | h1)
    · exact hsq_ne (mem_involutionSet_iff.mp hinv).2
    · rw [Set.mem_singleton_iff] at h1
      exact hsq_ne (by simp [h1])
  have hJ_le : #J ≤ #U := by
    calc
      #J = #((fun j : G ↦ x * j) '' J) := (Cardinal.mk_image_eq (mul_right_injective x)).symm
      _ ≤ #U := Cardinal.mk_le_mk_of_subset hmul_sub
  have hJ_lt : #J < #G := hJ_le.trans_lt hlt
  have hC_sub : (C : Set G) ⊆ J ∪ ((C : Set G) ∩ U) ∪ {(1 : G)} := by
    intro c hcC
    by_cases hc1 : c = 1
    · exact Or.inr (Set.mem_singleton_iff.mpr hc1)
    · by_cases hcI : c ∈ involutionSet G
      · exact Or.inl (Or.inl ⟨hcC, hcI⟩)
      · refine Or.inl (Or.inr ⟨hcC, ?_⟩)
        rintro (h | h)
        · exact hcI h
        · exact hc1 (Set.mem_singleton_iff.mp h)
  let CU : Set G := (C : Set G) ∩ U
  have hC_le : #C ≤ #J + #CU + 1 := by
    calc
      #C ≤ #(J ∪ CU ∪ {(1 : G)} : Set G) := Cardinal.mk_le_mk_of_subset hC_sub
      _ ≤ #(J ∪ CU : Set G) + #({(1 : G)} : Set G) := Cardinal.mk_union_le _ _
      _ ≤ #J + #CU + 1 := by
        gcongr
        · exact Cardinal.mk_union_le J CU
        · simp
  have hCU_lt : #CU < #G :=
    (Cardinal.mk_le_mk_of_subset Set.inter_subset_right).trans_lt hlt
  have hinf : Cardinal.aleph0 ≤ #G := Cardinal.aleph0_le_mk G
  have hC_lt : #C < #G := by
    have hJU : #J + #CU < #G := Cardinal.add_lt_of_lt hinf hJ_lt hCU_lt
    have hJU1 : #J + #CU + 1 < #G :=
      Cardinal.add_lt_of_lt hinf hJU (Cardinal.one_lt_aleph0.trans_le hinf)
    exact hC_le.trans_lt hJU1
  have hconj_mem : ∀ a : G, a * x * a⁻¹ ∈ U := by
    rintro a (hinv | h1)
    · have hinv' := conj_mem_involutionSet (g := a) hinv
      have hx_eq : a⁻¹ * (a * x * a⁻¹) * a = x := by group
      exact hx_not_inv (hx_eq ▸ hinv')
    · rw [Set.mem_singleton_iff] at h1
      have h1' : a⁻¹ * (a * x * a⁻¹) * a = a⁻¹ * 1 * a := by rw [h1]
      exact hx1 (by simpa [mul_assoc] using h1')
  let conjMap : G ⧸ C → U := fun q ↦ ⟨q.out * x * q.out⁻¹, hconj_mem q.out⟩
  have hconj_inj : Function.Injective conjMap := by
    intro q₁ q₂ heq
    have hval : q₁.out * x * q₁.out⁻¹ = q₂.out * x * q₂.out⁻¹ := congrArg Subtype.val heq
    have hcomm : q₂.out⁻¹ * q₁.out ∈ C := by
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      calc
        x * (q₂.out⁻¹ * q₁.out) = q₂.out⁻¹ * (q₂.out * x * q₂.out⁻¹) * q₁.out := by group
        _ = q₂.out⁻¹ * (q₁.out * x * q₁.out⁻¹) * q₁.out := by rw [hval]
        _ = (q₂.out⁻¹ * q₁.out) * x := by group
    have hq_eq : (q₂.out : G ⧸ C) = (q₁.out : G ⧸ C) := QuotientGroup.eq.mpr hcomm
    simpa [QuotientGroup.out_eq'] using hq_eq.symm
  have hQ_lt : #(G ⧸ C) < #G := (Cardinal.mk_le_of_injective hconj_inj).trans_lt hlt
  have hG_eq : #(G ⧸ C) * #C = #G := by
    simpa using (Cardinal.mk_congr Subgroup.groupEquivQuotientProdSubgroup).symm
  have hmul_lt : #(G ⧸ C) * #C < #G := Cardinal.mul_lt_of_lt hinf hQ_lt hC_lt
  rw [hG_eq] at hmul_lt
  exact hmul_lt.false

private lemma subgroup_closure_eq_of_card_sdiff_lt {G : Type*} [Group G] (H : Subgroup G)
    [Infinite H] {S : Set G} (hSH : S ⊆ (H : Set G))
    (hlt : #((H : Set G) \ S : Set G) < #H) :
    Subgroup.closure S = H := by
  classical
  have hK_le : Subgroup.closure S ≤ H := (Subgroup.closure_le H).mpr hSH
  apply le_antisymm hK_le
  by_contra hnot
  rw [IsConcreteLE.not_le_iff_exists] at hnot
  obtain ⟨h, hhH, hhK⟩ := hnot
  let K : Subgroup G := Subgroup.closure S
  have hcoset_sub : (fun k : G ↦ h * k) '' (K : Set G) ⊆ (H : Set G) \ S := by
    rintro _ ⟨k, hkK, rfl⟩
    refine ⟨H.mul_mem hhH (hK_le hkK), fun hkS ↦ hhK ?_⟩
    have hmemK : h * k ∈ K := Subgroup.subset_closure hkS
    simpa using K.mul_mem hmemK (K.inv_mem hkK)
  have hK_lt : #K < #H := by
    calc
      #K = #((fun k : G ↦ h * k) '' (K : Set G)) :=
        (Cardinal.mk_image_eq (mul_right_injective h)).symm
      _ ≤ #((H : Set G) \ S : Set G) := Cardinal.mk_le_mk_of_subset hcoset_sub
      _ < #H := hlt
  have hH_sub : (H : Set G) ⊆ S ∪ ((H : Set G) \ S) := fun x hx ↦
    if hxS : x ∈ S then Or.inl hxS else Or.inr ⟨hx, hxS⟩
  have hH_le_sum : #H ≤ #S + #((H : Set G) \ S : Set G) := by
    calc
      #H ≤ #(S ∪ ((H : Set G) \ S) : Set G) := Cardinal.mk_le_mk_of_subset hH_sub
      _ ≤ #S + #((H : Set G) \ S : Set G) := Cardinal.mk_union_le _ _
  have hS_le_K : #S ≤ #K := Cardinal.mk_le_mk_of_subset Subgroup.subset_closure
  have hS_lt : #S < #H := hS_le_K.trans_lt hK_lt
  have hinfH : Cardinal.aleph0 ≤ #H := Cardinal.aleph0_le_mk H
  have hsum_lt : #S + #((H : Set G) \ S : Set G) < #H :=
    Cardinal.add_lt_of_lt hinfH hS_lt hlt
  exact (hH_le_sum.trans_lt hsum_lt).false

/-- For any infinite group `G` and subgroup `H ≤ G`, if `(involutionSet G ∪ (H : Set G))ᶜ` is
nonempty, then its cardinality equals `#G`. -/
theorem card_sdiff_involutionSet_subgroup {G : Type*} [Group G] [Infinite G] (H : Subgroup G)
    (hne : ((involutionSet G ∪ (H : Set G))ᶜ).Nonempty) :
    #((involutionSet G ∪ (H : Set G))ᶜ : Set G) = #G := by
  let U : Set G := (involutionSet G ∪ (H : Set G))ᶜ
  apply le_antisymm (Cardinal.mk_subtype_le (· ∈ U))
  by_cases hH_lt : #H < #G
  · have hne1 : ((involutionSet G ∪ {(1 : G)})ᶜ).Nonempty := by
      obtain ⟨u, hu⟩ := hne
      refine ⟨u, ?_⟩
      rintro (h | h)
      · exact hu (Or.inl h)
      · rw [Set.mem_singleton_iff] at h
        exact hu (Or.inr (h ▸ H.one_mem))
    have hcard1 : #((involutionSet G ∪ {(1 : G)})ᶜ : Set G) = #G :=
      card_sdiff_involutionSet_singleton_one hne1
    have hsub1 : (involutionSet G ∪ {(1 : G)})ᶜ ⊆ U ∪ (H : Set G) := by
      intro x hx
      by_cases hxH : x ∈ H
      · exact Or.inr hxH
      · refine Or.inl ?_
        rintro (h | h)
        · exact hx (Or.inl h)
        · exact hxH h
    have hG_le : #G ≤ #U + #H := by
      calc
        #G = #((involutionSet G ∪ {(1 : G)})ᶜ : Set G) := hcard1.symm
        _ ≤ #(U ∪ (H : Set G) : Set G) := Cardinal.mk_le_mk_of_subset hsub1
        _ ≤ #U + #H := Cardinal.mk_union_le U (H : Set G)
    by_contra hU_lt
    rw [not_le] at hU_lt
    have hsum_lt : #U + #H < #G :=
      Cardinal.add_lt_of_lt (Cardinal.aleph0_le_mk G) hU_lt hH_lt
    exact (hG_le.trans_lt hsum_lt).false
  · have hH_eq : #H = #G := le_antisymm (Cardinal.mk_subtype_le (· ∈ H)) (not_lt.mp hH_lt)
    have hinfH_card : Cardinal.aleph0 ≤ #H := hH_eq.symm ▸ Cardinal.aleph0_le_mk G
    have _ : Infinite H := Cardinal.infinite_iff.mpr hinfH_card
    by_contra hU_lt_G
    rw [not_le] at hU_lt_G
    have hU_lt : #U < #H := hH_eq.symm ▸ hU_lt_G
    let J : Set G := involutionSet G \ (H : Set G)
    have hcoset_inv : ∀ g : G, g ∉ H → ∃ j ∈ J, ∃ h ∈ H, h * j = g := by
      intro g hgH
      by_contra hnone
      have hsub_U : (fun h : G ↦ h * g) '' (H : Set G) ⊆ U := by
        rintro _ ⟨h, hhH, rfl⟩
        rintro (hinv | hmemH)
        · apply hnone
          refine ⟨h * g, ⟨hinv, fun hg_mem ↦ hgH ?_⟩, h⁻¹, H.inv_mem hhH, by group⟩
          have : g = h⁻¹ * (h * g) := by group
          rw [this]
          exact H.mul_mem (H.inv_mem hhH) hg_mem
        · exact hgH (by simpa using H.mul_mem (H.inv_mem hhH) hmemH)
      have hle_U : #H ≤ #U := by
        calc
          #H = #((fun h : G ↦ h * g) '' (H : Set G)) :=
            (Cardinal.mk_image_eq (mul_left_injective g)).symm
          _ ≤ #U := Cardinal.mk_le_mk_of_subset hsub_U
      exact (hle_U.trans_lt hU_lt).false
    let Hj : G → Set G := fun j ↦ {h : G | h ∈ H ∧ j⁻¹ * h * j = h⁻¹}
    have hHj_sub : ∀ j : G, Hj j ⊆ (H : Set G) := fun j _ h ↦ h.1
    have hHj_sdiff_lt : ∀ j ∈ J, #((H : Set G) \ Hj j : Set G) < #H := by
      intro j ⟨hj_inv, hjH⟩
      have hmul_U : (fun h : G ↦ h * j) '' ((H : Set G) \ Hj j) ⊆ U := by
        rintro _ ⟨h, ⟨hhH, hh_not⟩, rfl⟩
        rintro (hinv | hmemH)
        · apply hh_not
          refine ⟨hhH, ?_⟩
          have hsq : (h * j) * (h * j) = 1 := (mem_involutionSet_iff.mp hinv).2
          have hj_eq : j⁻¹ = j := inv_eq_self_of_mem_involutionSet hj_inv
          have hconj : h * (j⁻¹ * h * j) = 1 := by
            calc
              h * (j⁻¹ * h * j) = h * (j * h * j) := by rw [hj_eq]
              _ = (h * j) * (h * j) := by group
              _ = 1 := hsq
          exact inv_eq_of_mul_eq_one_right hconj |>.symm
        · exact hjH (by simpa using H.mul_mem (H.inv_mem hhH) hmemH)
      calc
        #((H : Set G) \ Hj j : Set G)
            = #((fun h : G ↦ h * j) '' ((H : Set G) \ Hj j)) :=
              (Cardinal.mk_image_eq (mul_left_injective j)).symm
        _ ≤ #U := Cardinal.mk_le_mk_of_subset hmul_U
        _ < #H := hU_lt
    have hHj_closure : ∀ j ∈ J, Subgroup.closure (Hj j) = H := fun j hj ↦
      subgroup_closure_eq_of_card_sdiff_lt H (hHj_sub j) (hHj_sdiff_lt j hj)
    have hH_comm : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a := by
      have hj_comm : ∀ j ∈ J, ∀ h ∈ Hj j, ∀ y ∈ H, y * h = h * y := by
        intro j ⟨hj_inv, hjH⟩ h ⟨hhH, hh_conj⟩ y hyH
        let Ustar : Set G := Hj j ∩ ((fun u : G ↦ u * j⁻¹ * h⁻¹) '' U)
        let Hjh : Set G := Hj j \ Ustar
        have hUstar_le : #Ustar ≤ #U := by
          calc
            #Ustar ≤ #((fun u : G ↦ u * j⁻¹ * h⁻¹) '' U) :=
              Cardinal.mk_le_mk_of_subset Set.inter_subset_right
            _ = #U :=
              Cardinal.mk_image_eq ((mul_left_injective h⁻¹).comp (mul_left_injective j⁻¹))
        have hdiff_sub : (H : Set G) \ Hjh ⊆ ((H : Set G) \ Hj j) ∪ Ustar := by
          intro x ⟨hxH, hxHjh⟩
          by_cases hxHj : x ∈ Hj j
          · exact Or.inr (by
              by_contra hxU
              exact hxHjh ⟨hxHj, hxU⟩)
          · exact Or.inl ⟨hxH, hxHj⟩
        have hdiff_lt : #((H : Set G) \ Hjh : Set G) < #H := by
          have hle_sum :
              #((H : Set G) \ Hjh : Set G) ≤ #((H : Set G) \ Hj j : Set G) + #Ustar := by
            calc
              #((H : Set G) \ Hjh : Set G) ≤ #(((H : Set G) \ Hj j) ∪ Ustar : Set G) :=
                Cardinal.mk_le_mk_of_subset hdiff_sub
              _ ≤ #((H : Set G) \ Hj j : Set G) + #Ustar := Cardinal.mk_union_le _ _
          have hsum_lt : #((H : Set G) \ Hj j : Set G) + #Ustar < #H :=
            Cardinal.add_lt_of_lt hinfH_card (hHj_sdiff_lt j ⟨hj_inv, hjH⟩)
              (hUstar_le.trans_lt hU_lt)
          exact hle_sum.trans_lt hsum_lt
        have hHjh_sub : Hjh ⊆ (H : Set G) := Set.sdiff_subset.trans (hHj_sub j)
        have hHjh_cl : Subgroup.closure Hjh = H :=
          subgroup_closure_eq_of_card_sdiff_lt H hHjh_sub hdiff_lt
        have hcomm_Hjh : ∀ x ∈ Hjh, x * h = h * x := by
          intro x ⟨⟨hxH, hx_conj⟩, hx_not⟩
          have hx_notU : (x * h) * j ∉ U := fun hmemU ↦
            hx_not ⟨⟨hxH, hx_conj⟩, ⟨(x * h) * j, hmemU, by group⟩⟩
          have xhj_notH : (x * h) * j ∉ H := fun hmemH ↦ by
            apply hjH
            have hxh : x * h ∈ H := H.mul_mem hxH hhH
            have : j = (x * h)⁻¹ * ((x * h) * j) := by group
            rw [this]
            exact H.mul_mem (H.inv_mem hxh) hmemH
          have xhj_inv : (x * h) * j ∈ involutionSet G := by
            by_contra hnot
            exact hx_notU (fun hbad ↦ hbad.elim hnot xhj_notH)
          have xhj_sq : ((x * h) * j) * ((x * h) * j) = 1 := (mem_involutionSet_iff.mp xhj_inv).2
          have hj_eq : j⁻¹ = j := inv_eq_self_of_mem_involutionSet hj_inv
          have xh_conj : j⁻¹ * (x * h) * j = (x * h)⁻¹ := by
            have h1 : (x * h) * (j⁻¹ * (x * h) * j) = 1 := by
              calc
                (x * h) * (j⁻¹ * (x * h) * j) = (x * h) * (j * (x * h) * j) := by rw [hj_eq]
                _ = ((x * h) * j) * ((x * h) * j) := by group
                _ = 1 := xhj_sq
            exact (inv_eq_of_mul_eq_one_right h1).symm
          have hinv_eq : h⁻¹ * x⁻¹ = x⁻¹ * h⁻¹ := by
            calc
              h⁻¹ * x⁻¹ = (x * h)⁻¹ := (mul_inv_rev x h).symm
              _ = j⁻¹ * (x * h) * j := xh_conj.symm
              _ = (j⁻¹ * x * j) * (j⁻¹ * h * j) := by group
              _ = x⁻¹ * h⁻¹ := by rw [hx_conj, hh_conj]
          have hrev := congrArg Inv.inv hinv_eq
          simpa [mul_inv_rev] using hrev
        have hh_cent : h ∈ Subgroup.centralizer Hjh :=
          Subgroup.mem_centralizer_iff.mpr hcomm_Hjh
        rw [← Subgroup.centralizer_closure, hHjh_cl, Subgroup.mem_centralizer_iff] at hh_cent
        exact hh_cent y hyH
      intro a ha b hb
      obtain ⟨u₀, hu₀⟩ := hne
      have hu₀H : u₀ ∉ H := fun h ↦ hu₀ (Or.inr h)
      obtain ⟨j, hjJ, -, -, -⟩ := hcoset_inv u₀ hu₀H
      have ha_cent : a ∈ Subgroup.centralizer (Hj j) :=
        Subgroup.mem_centralizer_iff.mpr fun h hh ↦ (hj_comm j hjJ h hh a ha).symm
      rw [← Subgroup.centralizer_closure, hHj_closure j hjJ, Subgroup.mem_centralizer_iff]
        at ha_cent
      exact (ha_cent b hb).symm
    have hHj_eq : ∀ j ∈ J, ∀ h ∈ H, j⁻¹ * h * j = h⁻¹ := by
      intro j hjJ h hhH
      let Kj : Subgroup G :=
        { carrier := {x : G | x ∈ H ∧ j⁻¹ * x * j = x⁻¹}
          mul_mem' := fun {a b} ⟨haH, ha_conj⟩ ⟨hbH, hb_conj⟩ ↦
            ⟨H.mul_mem haH hbH, by
              calc
                j⁻¹ * (a * b) * j = (j⁻¹ * a * j) * (j⁻¹ * b * j) := by group
                _ = a⁻¹ * b⁻¹ := by rw [ha_conj, hb_conj]
                _ = (b * a)⁻¹ := (mul_inv_rev b a).symm
                _ = (a * b)⁻¹ := by rw [hH_comm b hbH a haH]⟩
          one_mem' := ⟨H.one_mem, by simp⟩
          inv_mem' := fun {a} ⟨haH, ha_conj⟩ ↦
            ⟨H.inv_mem haH, by
              calc
                j⁻¹ * a⁻¹ * j = (j⁻¹ * a * j)⁻¹ := by group
                _ = a⁻¹⁻¹ := by rw [ha_conj]⟩ }
      have hsub_Kj : Hj j ⊆ (Kj : Set G) := fun _ hx ↦ hx
      have hH_le_Kj : H ≤ Kj := by
        rw [← hHj_closure j hjJ]
        exact (Subgroup.closure_le Kj).mpr hsub_Kj
      exact (hH_le_Kj hhH).2
    obtain ⟨u₀, hu₀⟩ := hne
    have hu₀H : u₀ ∉ H := fun h ↦ hu₀ (Or.inr h)
    obtain ⟨j, hjJ, h, hhH, rfl⟩ := hcoset_inv u₀ hu₀H
    apply hu₀
    left
    rw [mem_involutionSet_iff]
    refine ⟨fun heq ↦ hu₀H (heq ▸ H.one_mem), ?_⟩
    have hsq_j : j⁻¹ = j := inv_eq_self_of_mem_involutionSet hjJ.1
    have hconj_h : j⁻¹ * h * j = h⁻¹ := hHj_eq j hjJ h hhH
    calc
      (h * j) * (h * j) = h * (j * h * j) := by group
      _ = h * (j⁻¹ * h * j) := by rw [hsq_j]
      _ = h * h⁻¹ := by rw [hconj_h]
      _ = 1 := mul_inv_cancel h

end NonInvolutionCardinality

/-! ### 2. Complete Equipartite and Complete Graph Factorizations -/

section MainTheorem

universe u

/-- Any `G`-regular `1`-factorization `F` of `Λ : SimpleGraph V` pulls back along a basepoint
orbit bijection to a `G`-left-regular `1`-factorization of an isomorphic Cayley graph
`mulCayley S`. -/
theorem exists_leftRegular_iso_cayley_of_isVertexRegularFamily {G : Type u} [Group G]
    {V ι : Type*} {Λ : SimpleGraph V} {F : ι → SimpleGraph V}
    (hF : Λ.IsKFactorization 1 F) (hreg : IsVertexRegularFamily G F) :
    ∃ (S : Set G) (e : Λ ≃g mulCayley S),
      IsConnectionSet S ∧
      (mulCayley S).IsKFactorization 1 (fun i ↦ (F i).map e.toEquiv.toEmbedding) ∧
      IsLeftRegularFamily G (fun i ↦ (F i).map e.toEquiv.toEmbedding) := by
  obtain ⟨T, hTF, ⟨hV, hTsharp⟩, ⟨isoT⟩⟩ := hreg
  have hTaut : T ≤ graphAutGroup Λ := hTF.trans (factorizationAutGroup_le_graphAutGroup
    (IsKFactorization.isGraphDecomposition hF))
  obtain ⟨v₀⟩ := hV
  let α : G → V := fun g ↦ (isoT.symm g).1 v₀
  have hα_bij : Function.Bijective α := by
    refine ⟨fun g₁ g₂ heq ↦ ?_, fun v ↦ ?_⟩
    · obtain ⟨_, _, huniq⟩ := hTsharp v₀ ((isoT.symm g₂).1 v₀)
      have h1 : isoT.symm g₁ = isoT.symm g₂ := huniq (isoT.symm g₁) heq |>.trans (huniq _ rfl).symm
      exact isoT.symm.injective h1
    · obtain ⟨t, ht, -⟩ := hTsharp v₀ v
      exact ⟨isoT t, by simpa [α] using ht⟩
  let aEquiv : G ≃ V := Equiv.ofBijective α hα_bij
  let S : Set G := {g : G | Λ.Adj v₀ (α g)}
  have hS : IsConnectionSet S := by
    rw [isConnectionSet_iff]
    refine ⟨?_, ?_⟩
    · simp [S, α]
    · intro g hg
      have ht_aut : (isoT.symm g⁻¹).1 ∈ graphAutGroup Λ := hTaut (isoT.symm g⁻¹).2
      have hstep : Λ.Adj ((isoT.symm g⁻¹).1 v₀) ((isoT.symm g⁻¹).1 (α g)) :=
        (ht_aut v₀ (α g)).mpr hg
      have hmul : (isoT.symm g⁻¹).1 (α g) = v₀ := by
        have hinv : isoT.symm g⁻¹ * isoT.symm g = 1 := by
          rw [← isoT.symm.map_mul, inv_mul_cancel, isoT.symm.map_one]
        have hval : ((isoT.symm g⁻¹ * isoT.symm g : T) : Equiv.Perm V) v₀ = v₀ := by
          rw [hinv]
          rfl
        simp [α] at hval ⊢
      rw [hmul] at hstep
      exact hstep.symm
  have hmap_iso : ∀ u v : G, (mulCayley S).Adj u v ↔ Λ.Adj (aEquiv u) (aEquiv v) := by
    intro u v
    rw [mulCayley_adj_iff_of_isConnectionSet hS]
    change Λ.Adj v₀ (α (u⁻¹ * v)) ↔ Λ.Adj (α u) (α v)
    have hmul : (isoT.symm u⁻¹).1 (α u) = v₀ := by
      have hinv : isoT.symm u⁻¹ * isoT.symm u = 1 := by
        rw [← isoT.symm.map_mul, inv_mul_cancel, isoT.symm.map_one]
      have hval : ((isoT.symm u⁻¹ * isoT.symm u : T) : Equiv.Perm V) v₀ = v₀ := by
        rw [hinv]
        rfl
      simp [α] at hval ⊢
    have hcomp : (isoT.symm u⁻¹).1 (α v) = α (u⁻¹ * v) := by
      have hval : ((isoT.symm u⁻¹ * isoT.symm v : T) : Equiv.Perm V) v₀ = α (u⁻¹ * v) := by
        rw [← isoT.symm.map_mul]
      simp [α, Equiv.Perm.mul_apply] at hval ⊢
    have haut : (isoT.symm u⁻¹).1 ∈ graphAutGroup Λ := hTaut (isoT.symm u⁻¹).2
    have hiff := haut (α u) (α v)
    rw [hmul, hcomp] at hiff
    exact hiff
  let e : Λ ≃g mulCayley S :=
    { toEquiv := aEquiv.symm
      map_rel_iff' := fun {x y} ↦ by
        obtain ⟨u, rfl⟩ := aEquiv.surjective x
        obtain ⟨v, rfl⟩ := aEquiv.surjective y
        simpa [aEquiv.symm_apply_apply] using hmap_iso u v }
  refine ⟨S, e, hS, hF.congr e, ?_⟩
  rw [isLeftRegularFamily_iff]
  intro g i
  have hmem : (F i).map (isoT.symm g).1.toEmbedding ∈ Set.range F :=
    (subgroup_le_factorizationAutGroup_iff T F).mp hTF _ (isoT.symm g).2 i
  obtain ⟨j, hj⟩ := hmem
  refine ⟨j, ?_⟩
  ext x y
  simp only [map_adj]
  have hact : ∀ z : G, aEquiv (g⁻¹ * z) = (isoT.symm g)⁻¹.1 (aEquiv z) := fun z ↦ by
    have hval : ((isoT.symm g⁻¹ * isoT.symm z : T) : Equiv.Perm V) v₀ = aEquiv (g⁻¹ * z) := by
      rw [← isoT.symm.map_mul]
      rfl
    have hval' := hval.symm
    simp [aEquiv, α, Equiv.Perm.mul_apply, map_inv] at hval' ⊢
  constructor
  · rintro ⟨u, v, huv, rfl, rfl⟩
    have huv' : (F i).Adj ((isoT.symm g)⁻¹.1 u) ((isoT.symm g)⁻¹.1 v) := by
      have hm : ((F i).map (isoT.symm g).1.toEmbedding).Adj u v := hj ▸ huv
      rw [map_adj] at hm
      obtain ⟨u₀, v₀', huv₀, hu₀, hv₀⟩ := hm
      have hu_eq : u₀ = (isoT.symm g)⁻¹.1 u := by
        have h1 : (isoT.symm g).1.symm ((isoT.symm g).1 u₀) = (isoT.symm g).1.symm u :=
          congrArg (isoT.symm g).1.symm hu₀
        simpa [Equiv.Perm.inv_def] using h1
      have hv_eq : v₀' = (isoT.symm g)⁻¹.1 v := by
        have h1 : (isoT.symm g).1.symm ((isoT.symm g).1 v₀') = (isoT.symm g).1.symm v :=
          congrArg (isoT.symm g).1.symm hv₀
        simpa [Equiv.Perm.inv_def] using h1
      rwa [← hu_eq, ← hv_eq]
    refine ⟨g⁻¹ * aEquiv.symm u, g⁻¹ * aEquiv.symm v, ?_, by simp [e], by simp [e]⟩
    refine ⟨(isoT.symm g)⁻¹.1 u, (isoT.symm g)⁻¹.1 v, huv', ?_, ?_⟩
    · change aEquiv.symm ((isoT.symm g)⁻¹.1 u) = g⁻¹ * aEquiv.symm u
      rw [Equiv.symm_apply_eq, hact, aEquiv.apply_symm_apply]
    · change aEquiv.symm ((isoT.symm g)⁻¹.1 v) = g⁻¹ * aEquiv.symm v
      rw [Equiv.symm_apply_eq, hact, aEquiv.apply_symm_apply]
  · rintro ⟨a, b, ⟨u, v, huv, rfl, rfl⟩, rfl, rfl⟩
    refine ⟨aEquiv (g * e u), aEquiv (g * e v), ?_, by simp [e], by simp [e]⟩
    have hinv_u : aEquiv (e u) = (isoT.symm g)⁻¹.1 (aEquiv (g * e u)) := by
      simpa [inv_mul_cancel_left] using hact (g * e u)
    have hinv_v : aEquiv (e v) = (isoT.symm g)⁻¹.1 (aEquiv (g * e v)) := by
      simpa [inv_mul_cancel_left] using hact (g * e v)
    have hu : aEquiv (e u) = u := by simp [e]
    have hv : aEquiv (e v) = v := by simp [e]
    rw [hj, map_adj]
    refine ⟨u, v, huv, ?_, ?_⟩
    · have h1 := congrArg (isoT.symm g).1 (hu.symm.trans hinv_u)
      simpa [Equiv.Perm.inv_def] using h1
    · have h1 := congrArg (isoT.symm g).1 (hv.symm.trans hinv_v)
      simpa [Equiv.Perm.inv_def] using h1

/-- From a graph isomorphism `completeEquipartiteGraphCard m n ≃g mulCayley S` for a connection
set `S : Set G`, extract the subgroup `H ≤ G` with carrier `Sᶜ`, `#H = n`, and `#(G ⧸ H) = m`.
-/
theorem exists_subgroup_of_completeEquipartite_iso_mulCayley {G : Type u} [Group G]
    {m n : Cardinal.{u}} {S : Set G} (hS : IsConnectionSet S)
    (e : completeEquipartiteGraphCard m n ≃g mulCayley S) :
    ∃ H : Subgroup G, (H : Set G) = Sᶜ ∧ #H = n ∧ #(G ⧸ H) = m := by
  let φ : G ≃ m.out × n.out := e.symm.toEquiv
  have hadj_iff : ∀ x y : G, x⁻¹ * y ∈ Sᶜ ↔ (φ x).1 = (φ y).1 := fun x y ↦ by
    have he := (e.symm.map_rel_iff (a := x) (b := y))
    rw [mulCayley_adj_iff_of_isConnectionSet hS, completeEquipartiteGraphCard_adj] at he
    change (φ x).1 ≠ (φ y).1 ↔ x⁻¹ * y ∈ S at he
    rw [Set.mem_compl_iff]
    exact not_iff_comm.mp he
  have hmem_iff : ∀ x : G, x ∈ Sᶜ ↔ (φ x).1 = (φ 1).1 := fun x ↦ by
    simpa using (hadj_iff 1 x).trans eq_comm
  let H : Subgroup G :=
    { carrier := Sᶜ
      one_mem' := (isConnectionSet_iff.mp hS).1
      mul_mem' := fun {a b} ha hb ↦ by
        have ha1 : (φ a).1 = (φ 1).1 := (hmem_iff a).mp ha
        have hb1 : (φ b).1 = (φ 1).1 := (hmem_iff b).mp hb
        have hainv : a⁻¹ ∈ Sᶜ := fun hinv ↦ ha (by simpa using (isConnectionSet_iff.mp hS).2 _ hinv)
        have hainv1 : (φ a⁻¹).1 = (φ 1).1 := (hmem_iff a⁻¹).mp hainv
        have heq : (a⁻¹)⁻¹ * b ∈ Sᶜ := (hadj_iff a⁻¹ b).mpr (hainv1.trans hb1.symm)
        simpa using heq
      inv_mem' := fun {a} ha hinv ↦ ha (by simpa using (isConnectionSet_iff.mp hS).2 _ hinv) }
  have hH_card : #H = n := by
    let eH : H ≃ n.out :=
      { toFun := fun h ↦ (φ h.1).2
        invFun := fun y ↦ ⟨φ.symm ((φ 1).1, y), (hmem_iff _).mpr (by simp)⟩
        left_inv := fun h ↦ Subtype.ext <| by
          have h1 : ((φ h.1).1, (φ h.1).2) = ((φ 1).1, (φ h.1).2) := by
            ext
            · exact (hmem_iff h.1).mp h.2
            · rfl
          calc
            φ.symm ((φ 1).1, (φ h.1).2) = φ.symm ((φ h.1).1, (φ h.1).2) := by rw [← h1]
            _ = h.1 := φ.symm_apply_apply h.1
        right_inv := fun y ↦ by simp }
    calc
      #H = #(n.out) := Cardinal.mk_congr eH
      _ = n := Cardinal.mk_out n
  have hQ_card : #(G ⧸ H) = m := by
    let qMap : (G ⧸ H) → m.out := fun q ↦ (φ q.out).1
    have hq_bij : Function.Bijective qMap := by
      refine ⟨fun q₁ q₂ heq ↦ ?_, fun a ↦ ?_⟩
      · have hmem : q₁.out⁻¹ * q₂.out ∈ H := (hadj_iff q₁.out q₂.out).mpr heq
        have hq : (q₁.out : G ⧸ H) = (q₂.out : G ⧸ H) := QuotientGroup.eq.mpr hmem
        simpa [QuotientGroup.out_eq'] using hq
      · let g : G := φ.symm (a, (φ 1).2)
        refine ⟨(g : G ⧸ H), ?_⟩
        have hmem : ((g : G ⧸ H).out)⁻¹ * g ∈ H :=
          QuotientGroup.eq.mp (QuotientGroup.out_eq' (g : G ⧸ H))
        have heq1 : (φ ((g : G ⧸ H).out)).1 = (φ g).1 := (hadj_iff _ _).mp hmem
        simpa [qMap, g] using heq1
    calc
      #(G ⧸ H) = #(m.out) := Cardinal.mk_congr (Equiv.ofBijective qMap hq_bij)
      _ = m := Cardinal.mk_out m
  exact ⟨H, rfl, hH_card, hQ_card⟩

/-- For an infinite group `G` and cardinals `m, n : Cardinal.{u}`, the complete equipartite graph
`completeEquipartiteGraphCard m n` (`K_m[n]`) admits a `G`-regular `1`-factorization if and only if
`G` has a subgroup `H` of size `n` and index `m`. -/
theorem exists_vertexRegular_oneFactorization_completeEquipartite_iff
    {G : Type u} [Group G] [Infinite G] (m n : Cardinal.{u}) :
    (∃ (ι : Type u) (F : ι → SimpleGraph (m.out × n.out)),
      (completeEquipartiteGraphCard m n).IsKFactorization 1 F ∧ IsVertexRegularFamily G F) ↔
      ∃ H : Subgroup G, #H = n ∧ #(G ⧸ H) = m := by
  constructor
  · rintro ⟨ι, F, hF, hreg⟩
    obtain ⟨S, e, hS, -, -⟩ := exists_leftRegular_iso_cayley_of_isVertexRegularFamily hF hreg
    obtain ⟨H, -, hH, hQ⟩ := exists_subgroup_of_completeEquipartite_iso_mulCayley hS e
    exact ⟨H, hH, hQ⟩
  · rintro ⟨H, rfl, rfl⟩
    have hcard : #((H : Set G)ᶜ \ involutionSet G : Set G) = 0 ∨
        #((H : Set G)ᶜ \ involutionSet G : Set G) = #G := by
      have hcompl : (H : Set G)ᶜ \ involutionSet G = (involutionSet G ∪ (H : Set G))ᶜ := by
        ext g
        simp only [Set.mem_sdiff, Set.mem_compl_iff, Set.mem_union]
        tauto
      rw [hcompl]
      by_cases hne : ((involutionSet G ∪ (H : Set G))ᶜ).Nonempty
      · exact Or.inr (card_sdiff_involutionSet_subgroup H hne)
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        left
        rw [hne]
        simp
    obtain ⟨ι, F, hF, hreg⟩ :=
      exists_vertexRegular_oneFactorization_cayley (isConnectionSet_subgroup_compl H) hcard
    obtain ⟨e⟩ := mulCayley_subgroup_compl_iso_completeEquipartite H
    exact ⟨ι, fun i ↦ (F i).map e.toEquiv.toEmbedding, hF.congr e, hreg.congr_equiv e.toEquiv⟩

/-- For every infinite group `G`, the complete graph `⊤ : SimpleGraph G` admits a `G`-regular
`1`-factorization. -/
theorem exists_vertexRegular_oneFactorization_completeGraph {G : Type u} [Group G] [Infinite G] :
    ∃ (ι : Type u) (F : ι → SimpleGraph G),
      (⊤ : SimpleGraph G).IsKFactorization 1 F ∧ IsVertexRegularFamily G F := by
  have h1 : #(⊥ : Subgroup G) = (1 : Cardinal.{u}) := by
    let ebot : (⊥ : Subgroup G) ≃ PUnit.{u + 1} :=
      { toFun := fun _ ↦ PUnit.unit
        invFun := fun _ ↦ 1
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Subgroup.mem_bot.mp hx).symm
        right_inv := fun ⟨⟩ ↦ rfl }
    exact (Cardinal.mk_congr ebot).trans (by simp)
  have hq : #(G ⧸ (⊥ : Subgroup G)) = #G := by
    have eq_bot : (G ⧸ (⊥ : Subgroup G)) ≃ G :=
      { toFun := fun q ↦ q.out
        invFun := fun g ↦ (g : G ⧸ (⊥ : Subgroup G))
        left_inv := fun q ↦ QuotientGroup.out_eq' q
        right_inv := fun g ↦ by
          have hmem : ((g : G ⧸ (⊥ : Subgroup G)).out)⁻¹ * g ∈ (⊥ : Subgroup G) :=
            QuotientGroup.eq.mp (QuotientGroup.out_eq' (g : G ⧸ (⊥ : Subgroup G)))
          rw [Subgroup.mem_bot, inv_mul_eq_one] at hmem
          exact hmem }
    exact Cardinal.mk_congr eq_bot
  obtain ⟨ι, F, hF, hreg⟩ :=
    (exists_vertexRegular_oneFactorization_completeEquipartite_iff (G := G) #G 1).mpr
      ⟨⊥, h1, hq⟩
  obtain ⟨e⟩ := top_iso_completeEquipartiteGraphCard G
  exact ⟨ι, fun i ↦ (F i).map e.symm.toEquiv.toEmbedding, hF.congr e.symm,
    hreg.congr_equiv e.symm.toEquiv⟩

end MainTheorem

end Papers.arxiv_2106_09468
