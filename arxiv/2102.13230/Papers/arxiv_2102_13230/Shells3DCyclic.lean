module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge L. Arocha, Jorge Fernández-Hidalgo,
   "Reconstructing triangulations of 3-manifolds from their intersection matrix",
   arXiv:2102.13230, https://arxiv.org/abs/2102.13230. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13230.Defs

import Papers.arxiv_2102_13230.Shells2D
import Papers.arxiv_2102_13230.Shells3D

/-!
# Classification of 3-Cyclic Shells

Formalizes Section 3.7 and Theorem 3.9 of Arocha and Fernández-Hidalgo (`arXiv:2102.13230`,
`shells.tex`, lines 231–286), classifying all ways of closing a $3$-lineal shell with one final
facet into a $3$-cyclic shell:
- **Theorem 3.9 (`classification_threeCyclicShell`, `classification_threeCyclicShell_of_four_le`)**:
  every $3$-cyclic shell (with $k \ge 4$, or without a $3$-page book triangle when $k = 3$) is
  isomorphic to $3CW_k$ ($k \ge 3$), $3CE_5$, $3CE_6$, $CS_6$, or $CF_8$.
- **Counterexample (`book3D`, `complexBook3D`, `book3D_not_classification`)**:
  the $k = 3$ $3$-page book on `Fin 6` showing `hno_book` is sharp at $k = 3$.

## Source correspondence & errata

- `shells.tex` (Section 3.7, Theorem 3.9).
- Source discrepancies: `shells.tex` Theorem 3.9 omits the $3$-page book exclusion at $k = 3$,
  falsified
  by `book3D` / `complexBook3D`; repaired via `hno_book` (`classification_threeCyclicShell`) and
  unconditionally for $k \ge 4$ (`classification_threeCyclicShell_of_four_le`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2102_13230

open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex

section Classification3Cyclic

private lemma isLinealShellFacets_init_of_cyclic3 {V : Type*} [DecidableEq V] {m : ℕ}
    {H : Fin (m + 1) → Finset V} (hH : IsCyclicShellFacets 3 (m + 1) H) :
    IsLinealShellFacets 3 m (fun i : Fin m ↦ H i.castSucc) := by
  rcases isCyclicShellFacets_iff.mp hH with ⟨hn, hk, hinj, hcard, hinter⟩
  refine isLinealShellFacets_iff.mpr
    ⟨hn, by omega, hinj.comp (Fin.castSucc_injective _), fun i ↦ hcard i.castSucc,
      fun i j hij ↦ ?_⟩
  have h := hinter i.castSucc j.castSucc hij
  have hjlt := j.2
  simp only [Fin.val_castSucc, Nat.add_sub_cancel] at h
  by_cases hcond : j.1 = i.1 + 1
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (Or.inl hcond) hn)] at h
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hcond hn)]; exact h
  · rw [ite_eq_right_iff.mpr (fun hn ↦ by omega)] at h
    rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn hcond)]; exact h

private def equivClose3LW (m : ℕ) : Fin (m + 3) ≃ Fin (m + 1 + 2) :=
  finCongr (by omega)

private theorem close_3LW_of_three_le {V : Type*} [DecidableEq V] {m : ℕ}
    {H : Fin (m + 1) → Finset V} (hH : IsCyclicShellFacets 3 (m + 1) H) (hm : 3 ≤ m)
    (hinit : RealizesModel (fun i : Fin m ↦ H i.castSucc) (facets3LW m)) :
    RealizesModel H (facets3CW (m + 1)) := by
  obtain ⟨f, hfinj, hfeq⟩ := realizesModel_iff.mp hinit
  have hcard := (isCyclicShellFacets_iff.mp hH).2.2.2.1
  have hinter := (isCyclicShellFacets_iff.mp hH).2.2.2.2
  have hlast : ((Finset.univ.filter fun r : Fin (m + 3) ↦ f r ∈ H (Fin.last m)) ∩
      facets3LW m ⟨m - 1, by omega⟩).card = 3 :=
    filter_inter_card_eq hfinj hfeq (by
      have h := hinter ⟨m - 1, by omega⟩ (Fin.last m) (by simp; omega)
      rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn (Or.inl (by simp; omega))))] at h
      exact h)
  have hzero : ((Finset.univ.filter fun r : Fin (m + 3) ↦ f r ∈ H (Fin.last m)) ∩
      facets3LW m ⟨0, by omega⟩).card = 3 :=
    filter_inter_card_eq hfinj hfeq (by
      have h := hinter ⟨0, by omega⟩ (Fin.last m) (by simp; omega)
      rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn (Or.inr (by simp))))] at h
      exact h)
  have hmid : ∀ i : Fin m, 0 < i.1 → i.1 < m - 1 →
      ((Finset.univ.filter fun r : Fin (m + 3) ↦ f r ∈ H (Fin.last m)) ∩
        facets3LW m i).card = 2 := fun i hi0 him ↦
    filter_inter_card_eq hfinj hfeq (by
      have h := hinter i.castSucc (Fin.last m) (by simp)
      rwa [ite_eq_right_iff.mpr (fun hn ↦ by simp at hn; omega)] at h)
  have hfilter := (threeLW_filter_cases hm _
    ((card_filter_le hfinj _).trans (hcard (Fin.last m)).le) hlast hmid (Or.inr hzero)).2 hzero
  have h4 : ({⟨m, by omega⟩, ⟨0, by omega⟩, ⟨m + 1, by omega⟩, ⟨m + 2, by omega⟩} :
      Finset (Fin (m + 3))).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair] <;>
      simp [Fin.ext_iff]; omega
  have hext := realizesModel_extend_four hfinj hfeq (hcard (Fin.last m)) h4 hfilter
  refine realizesModel_map_equiv hext (equivClose3LW m) fun i ↦ ?_
  have hk0 : 0 < m + 1 := by omega
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · ext y
    simp only [Fin.lastCases_last, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
      facets3CW_apply hk0, Fin.val_last, Nat.mod_self, Fin.ext_iff, equivClose3LW, finCongr_apply,
      Fin.val_cast]
    have hy := y.2
    refine ⟨fun ⟨w, hw, hwy⟩ ↦ by rcases hw with h1 | h2 | h3 | h4 <;> omega, ?_⟩
    rintro (hy1 | hy2 | hy3 | hy4)
    · exact ⟨⟨m, by omega⟩, Or.inl rfl, hy1.symm⟩
    · exact ⟨⟨0, by omega⟩, Or.inr (Or.inl rfl), hy2.symm⟩
    · exact ⟨⟨m + 1, by omega⟩, Or.inr (Or.inr (Or.inl rfl)), hy3.symm⟩
    · exact ⟨⟨m + 2, by omega⟩, Or.inr (Or.inr (Or.inr rfl)), hy4.symm⟩
  · ext y
    simp only [Fin.lastCases_castSucc, Finset.mem_image, facets3LW_apply, facets3CW_apply hk0,
      Fin.val_castSucc, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, equivClose3LW,
      finCongr_apply, Fin.val_cast, Nat.mod_eq_of_lt (by omega : j.1 + 1 < m + 1)]
    have hy := y.2
    refine ⟨fun ⟨w, hw, hwy⟩ ↦ by rcases hw with h1 | h2 | h3 | h4 <;> omega, ?_⟩
    rintro (hy1 | hy2 | hy3 | hy4)
    · exact ⟨⟨j.1, by omega⟩, Or.inl rfl, hy1.symm⟩
    · exact ⟨⟨j.1 + 1, by omega⟩, Or.inr (Or.inl rfl), hy2.symm⟩
    · exact ⟨⟨m + 1, by omega⟩, Or.inr (Or.inr (Or.inl rfl)), hy3.symm⟩
    · exact ⟨⟨m + 2, by omega⟩, Or.inr (Or.inr (Or.inr rfl)), hy4.symm⟩

private lemma cyc3_all_inter {m n : ℕ} {V : Type*} [DecidableEq V]
    {H : Fin (m + 1) → Finset V} (hH : IsCyclicShellFacets 3 (m + 1) H)
    {M : Fin m → Finset (Fin n)} {f : Fin n → V}
    (hfinj : Function.Injective f) (hfeq : ∀ i : Fin m, H i.castSucc = (M i).image f) :
    ∀ i : Fin m, ((Finset.univ.filter fun r : Fin n ↦ f r ∈ H (Fin.last m)) ∩ M i).card =
      if m = i.1 + 1 ∨ i.1 = 0 then 3 else 2 := fun i ↦
  filter_inter_card_eq hfinj hfeq (by
    have h := (isCyclicShellFacets_iff.mp hH).2.2.2.2 i.castSucc (Fin.last m) (by simp)
    simpa only [Fin.val_last, Fin.val_castSucc, Nat.add_sub_cancel, and_true,
      Nat.reduceSubDiff] using h)

private lemma cyc_3LW2_candidates (T : Finset (Fin 5)) (hc : T.card ≤ 4)
    (hall : ∀ i : Fin 2, (T ∩ facets3LW 2 i).card = if 2 = i.1 + 1 ∨ i.1 = 0 then 3 else 2) :
    T = {0, 2, 3, 4} ∨ T = {0, 1, 2, 3} ∨ T = {0, 1, 2, 4} ∨ T = {1, 3, 4} := by
  simpa using finset_mask_check (facets3LW 2) (fun i ↦ if 2 = i.1 + 1 ∨ i.1 = 0 then 3 else 2)
    [{0, 2, 3, 4}, {0, 1, 2, 3}, {0, 1, 2, 4}, {1, 3, 4}] T hc hall (by decide)
private lemma cyc_3LE4_candidates (T : Finset (Fin 6)) (hc : T.card ≤ 4)
    (hall : ∀ i : Fin 4, (T ∩ facets3LE4Fin i).card = if 4 = i.1 + 1 ∨ i.1 = 0 then 3 else 2) :
    T = {0, 1, 4, 5} :=
  finset_mask_one facets3LE4Fin (fun i ↦ if 4 = i.1 + 1 ∨ i.1 = 0 then 3 else 2)
    {0, 1, 4, 5} (by decide) T hc hall
private lemma cyc_3LE5_candidates (T : Finset (Fin 7)) (hc : T.card ≤ 4)
    (hall : ∀ i : Fin 5, (T ∩ facets3LE5Fin i).card = if 5 = i.1 + 1 ∨ i.1 = 0 then 3 else 2) :
    T = {0, 2, 5, 6} :=
  finset_mask_one facets3LE5Fin (fun i ↦ if 5 = i.1 + 1 ∨ i.1 = 0 then 3 else 2)
    {0, 2, 5, 6} (by decide) T hc hall
private lemma cyc_3LE5_rev_candidates (T : Finset (Fin 7)) (hc : T.card ≤ 4)
    (hall : ∀ i : Fin 5,
      (T ∩ (facets3LE5Fin ∘ Fin.rev) i).card = if 5 = i.1 + 1 ∨ i.1 = 0 then 3 else 2) :
    T = {0, 2, 5, 6} :=
  finset_mask_one (facets3LE5Fin ∘ Fin.rev) (fun i ↦ if 5 = i.1 + 1 ∨ i.1 = 0 then 3 else 2)
    {0, 2, 5, 6} (by decide) T hc hall
private lemma cyc_3LE6_impossible (T : Finset (Fin 8)) (hc : T.card ≤ 4)
    (hall : ∀ i : Fin 6,
      (T ∩ facets3LE6OrdFin i).card = if 6 = i.1 + 1 ∨ i.1 = 0 then 3 else 2) : False :=
  finset_mask_nil facets3LE6OrdFin (fun i ↦ if 6 = i.1 + 1 ∨ i.1 = 0 then 3 else 2)
    (by decide) T hc hall
private lemma cyc_3LE6_rev_impossible (T : Finset (Fin 8)) (hc : T.card ≤ 4)
    (hall : ∀ i : Fin 6,
      (T ∩ (facets3LE6OrdFin ∘ Fin.rev) i).card = if 6 = i.1 + 1 ∨ i.1 = 0 then 3 else 2) :
    False :=
  finset_mask_nil (facets3LE6OrdFin ∘ Fin.rev) (fun i ↦ if 6 = i.1 + 1 ∨ i.1 = 0 then 3 else 2)
    (by decide) T hc hall
private lemma cyc_LS5_candidates (T : Finset (Fin 6)) (hc : T.card ≤ 4)
    (hall : ∀ i : Fin 5, (T ∩ facetsLS5 i).card = if 5 = i.1 + 1 ∨ i.1 = 0 then 3 else 2) :
    T = {0, 1, 2, 3} :=
  finset_mask_one facetsLS5 (fun i ↦ if 5 = i.1 + 1 ∨ i.1 = 0 then 3 else 2)
    {0, 1, 2, 3} (by decide) T hc hall
private lemma cyc_LF6_impossible (T : Finset (Fin 7)) (hc : T.card ≤ 4)
    (hall : ∀ i : Fin 6, (T ∩ facetsLF6 i).card = if 6 = i.1 + 1 ∨ i.1 = 0 then 3 else 2) : False :=
  finset_mask_nil facetsLF6 (fun i ↦ if 6 = i.1 + 1 ∨ i.1 = 0 then 3 else 2)
    (by decide) T hc hall

private lemma cyc_LF7_candidates (T : Finset (Fin 8)) (hc : T.card ≤ 4)
    (hall : ∀ i : Fin 7, (T ∩ facetsLF7 i).card = if 7 = i.1 + 1 ∨ i.1 = 0 then 3 else 2) :
    T = {0, 2, 6, 7} :=
  finset_mask_one facetsLF7 (fun i ↦ if 7 = i.1 + 1 ∨ i.1 = 0 then 3 else 2)
    {0, 2, 6, 7} (by decide) T hc hall

private lemma cyc_LF7_rev_candidates (T : Finset (Fin 8)) (hc : T.card ≤ 4)
    (hall : ∀ i : Fin 7,
      (T ∩ (facetsLF7 ∘ Fin.rev) i).card = if 7 = i.1 + 1 ∨ i.1 = 0 then 3 else 2) :
    T = {0, 2, 6, 7} :=
  finset_mask_one (facetsLF7 ∘ Fin.rev) (fun i ↦ if 7 = i.1 + 1 ∨ i.1 = 0 then 3 else 2)
    {0, 2, 6, 7} (by decide) T hc hall

private lemma cyc_LF8_impossible (T : Finset (Fin 9)) (hc : T.card ≤ 4)
    (hall : ∀ i : Fin 8, (T ∩ facetsLF8 i).card = if 8 = i.1 + 1 ∨ i.1 = 0 then 3 else 2) : False :=
  finset_mask_nil facetsLF8 (fun i ↦ if 8 = i.1 + 1 ∨ i.1 = 0 then 3 else 2)
    (by decide) T hc hall

private lemma cyc_LF8_rev_impossible (T : Finset (Fin 9)) (hc : T.card ≤ 4)
    (hall : ∀ i : Fin 8,
      (T ∩ (facetsLF8 ∘ Fin.rev) i).card = if 8 = i.1 + 1 ∨ i.1 = 0 then 3 else 2) :
    False :=
  finset_mask_nil (facetsLF8 ∘ Fin.rev) (fun i ↦ if 8 = i.1 + 1 ∨ i.1 = 0 then 3 else 2)
    (by decide) T hc hall

private lemma close_3LW2_spans {V : Type*} [DecidableEq V] {H : Fin 3 → Finset V}
    (hH : IsCyclicShellFacets 3 3 H)
    (hno_book : ∀ i j l : Fin 3, i ≠ j → j ≠ l → i ≠ l → (H i ∩ H j ∩ H l).card ≤ 2)
    (hinit : RealizesModel (fun i : Fin 2 ↦ H i.castSucc) (facets3LW 2)) :
    SpansShell H (facets3CW 3) := by
  obtain ⟨f, hfinj, hfeq⟩ := realizesModel_iff.mp hinit
  have hcard2 := (isCyclicShellFacets_iff.mp hH).2.2.2.1 2
  rcases cyc_3LW2_candidates _ ((card_filter_le hfinj _).trans hcard2.le)
    (cyc3_all_inter hH hfinj hfeq) with hT | hT | hT | hT
  · exact spansShell_of_realizesModel
      (realizesModel_map_equiv (realizesModel_extend_four hfinj hfeq hcard2 (by decide) hT)
        (permOfList ![0, 1, 2, 3, 4] ![0, 1, 2, 3, 4] (by decide) (by decide)) (by decide))
  · exact spansShell_of_realizesModel
      (realizesModel_map_equiv (realizesModel_extend_four hfinj hfeq hcard2 (by decide) hT)
        (permOfList ![0, 3, 2, 4, 1] ![0, 4, 2, 1, 3] (by decide) (by decide)) (by decide))
  · exact spansShell_of_realizesModel
      (realizesModel_map_equiv (realizesModel_extend_four hfinj hfeq hcard2 (by decide) hT)
        (permOfList ![0, 3, 2, 1, 4] ![0, 3, 2, 1, 4] (by decide) (by decide)) (by decide))
  · exfalso
    have hm0 : ∀ x : Fin 5, x ∈ ({1, 3, 4} : Finset (Fin 5)) → x ∈ facets3LW 2 0 := by decide
    have hm1 : ∀ x : Fin 5, x ∈ ({1, 3, 4} : Finset (Fin 5)) → x ∈ facets3LW 2 1 := by decide
    have hsub : (({1, 3, 4} : Finset (Fin 5)).image f) ⊆ H 0 ∩ H 1 ∩ H 2 := by
      intro x hx; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
      have hr2 : f r ∈ H 2 := by rw [← hT] at hr; exact (Finset.mem_filter.mp hr).2
      have h0' := hfeq 0; change H 0 = _ at h0'
      have h1' := hfeq 1; change H 1 = _ at h1'
      refine Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨?_, ?_⟩, hr2⟩
      · rw [h0']; exact Finset.mem_image_of_mem f (hm0 r hr)
      · rw [h1']; exact Finset.mem_image_of_mem f (hm1 r hr)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hfinj,
      (by decide : ({1, 3, 4} : Finset (Fin 5)).card = 3)] at hc
    have hb := hno_book 0 1 2 (by decide) (by decide) (by decide)
    omega

/-- **Theorem 3.9**: every $3$-cyclic shell (without a $3$-page book triangle when $k = 3$) is
isomorphic to $3CW_k$ ($k \ge 3$), $3CE_5$, $3CE_6$, $CS_6$, or $CF_8$. -/
theorem classification_threeCyclicShell {V : Type*} [DecidableEq V] {k : ℕ}
    {H : Fin k → Finset V} (hH : IsCyclicShellFacets 3 k H)
    (hno_book : ∀ i j l : Fin k, i ≠ j → j ≠ l → i ≠ l → (H i ∩ H j ∩ H l).card ≤ 2) :
    SpansShell H (facets3CW k) ∨ SpansShell H facets3CE5 ∨
      SpansShell H facets3CE6 ∨ SpansShell H facetsCS6 ∨ SpansShell H facetsCF8 := by
  have hk3 : 3 ≤ k := (isCyclicShellFacets_iff.mp hH).2.1
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm2 : 2 ≤ m := by omega
  have hcard := (isCyclicShellFacets_iff.mp hH).2.2.2.1
  rcases orderedModel3L_iff.mp
      (orderedModel3L_of_isLinealShellFacets (isLinealShellFacets_init_of_cyclic3 hH)) with
    h1 | ⟨hm4, h2⟩ | ⟨hm5, h2 | h2 | h2⟩ | ⟨hm6, h2 | h2 | h2⟩ | ⟨hm7, h2 | h2⟩ | ⟨hm8, h2 | h2⟩
  · by_cases hm2_eq : m = 2
    · subst hm2_eq; exact Or.inl (close_3LW2_spans hH hno_book h1)
    · exact Or.inl (spansShell_of_realizesModel (close_3LW_of_three_le hH (by omega) h1))
  · subst hm4; obtain ⟨f, hfinj, hfeq⟩ := realizesModel_iff.mp h2
    have hT := cyc_3LE4_candidates _ ((card_filter_le hfinj _).trans (hcard 4).le)
      (cyc3_all_inter hH hfinj hfeq)
    have hmod_eq : (Fin.lastCases ({0, 1, 4, 5} : Finset (Fin 6))
        (fun j : Fin 4 ↦ facets3LE4Fin ⟨j.1, by omega⟩)) = facets3CE5Fin := by
      funext i; fin_cases i <;> rfl
    have hreal' := realizesModel_extend_four hfinj hfeq (hcard 4) (by decide) hT
    rw [hmod_eq] at hreal'
    exact Or.inr (Or.inl (spansShell_trans (spansShell_of_realizesModel hreal')
      spansShell_facets3CE5Fin))
  · subst hm5; obtain ⟨f, hfinj, hfeq⟩ := realizesModel_iff.mp h2
    have hT := cyc_3LE5_candidates _ ((card_filter_le hfinj _).trans (hcard 5).le)
      (cyc3_all_inter hH hfinj hfeq)
    have hmod_eq : (Fin.lastCases ({0, 2, 5, 6} : Finset (Fin 7))
        (fun j : Fin 5 ↦ facets3LE5Fin ⟨j.1, by omega⟩)) = facets3CE6Fin := by
      funext i; fin_cases i <;> rfl
    have hreal' := realizesModel_extend_four hfinj hfeq (hcard 5) (by decide) hT
    rw [hmod_eq] at hreal'
    exact Or.inr (Or.inr (Or.inl (spansShell_trans (spansShell_of_realizesModel hreal')
      spansShell_facets3CE6Fin)))
  · subst hm5; obtain ⟨f, hfinj, hfeq⟩ := realizesModel_iff.mp h2
    have hT := cyc_3LE5_rev_candidates _ ((card_filter_le hfinj _).trans (hcard 5).le)
      (cyc3_all_inter hH hfinj hfeq)
    let σ : Equiv.Perm (Fin 6) :=
      { toFun := ![4, 3, 2, 1, 0, 5], invFun := ![4, 3, 2, 1, 0, 5]
        left_inv := fun i ↦ by fin_cases i <;> rfl, right_inv := fun i ↦ by fin_cases i <;> rfl }
    have hmod_eq : (Fin.lastCases ({0, 2, 5, 6} : Finset (Fin 7))
        (fun j : Fin 5 ↦ (facets3LE5Fin ∘ Fin.rev) ⟨j.1, by omega⟩)) = facets3CE6Fin ∘ σ := by
      funext i; fin_cases i <;> rfl
    have hreal' := realizesModel_extend_four hfinj hfeq (hcard 5) (by decide) hT
    rw [hmod_eq] at hreal'
    exact Or.inr (Or.inr (Or.inl (spansShell_trans (spansShell_of_realizesModel hreal')
      (spansShell_trans (spansShell_symm (spansShell_comp_perm facets3CE6Fin σ))
        spansShell_facets3CE6Fin))))
  · subst hm5; obtain ⟨f, hfinj, hfeq⟩ := realizesModel_iff.mp h2
    have hT := cyc_LS5_candidates _ ((card_filter_le hfinj _).trans (hcard 5).le)
      (cyc3_all_inter hH hfinj hfeq)
    have hmod_eq : (Fin.lastCases ({0, 1, 2, 3} : Finset (Fin 6))
        (fun j : Fin 5 ↦ facetsLS5 ⟨j.1, by omega⟩)) = facetsCS6 := by
      funext i; fin_cases i <;> decide
    have hreal' := realizesModel_extend_four hfinj hfeq (hcard 5) (by decide) hT
    rw [hmod_eq] at hreal'
    exact Or.inr (Or.inr (Or.inr (Or.inl (spansShell_of_realizesModel hreal'))))
  · subst hm6; obtain ⟨f, hfinj, hfeq⟩ := realizesModel_iff.mp h2
    exact False.elim (cyc_3LE6_impossible _ ((card_filter_le hfinj _).trans (hcard 6).le)
      (cyc3_all_inter hH hfinj hfeq))
  · subst hm6; obtain ⟨f, hfinj, hfeq⟩ := realizesModel_iff.mp h2
    exact False.elim (cyc_3LE6_rev_impossible _ ((card_filter_le hfinj _).trans (hcard 6).le)
      (cyc3_all_inter hH hfinj hfeq))
  · subst hm6; obtain ⟨f, hfinj, hfeq⟩ := realizesModel_iff.mp h2
    exact False.elim (cyc_LF6_impossible _ ((card_filter_le hfinj _).trans (hcard 6).le)
      (cyc3_all_inter hH hfinj hfeq))
  · subst hm7; obtain ⟨f, hfinj, hfeq⟩ := realizesModel_iff.mp h2
    have hT := cyc_LF7_candidates _ ((card_filter_le hfinj _).trans (hcard 7).le)
      (cyc3_all_inter hH hfinj hfeq)
    have hmod_eq : (Fin.lastCases ({0, 2, 6, 7} : Finset (Fin 8))
        (fun j : Fin 7 ↦ facetsLF7 ⟨j.1, by omega⟩)) = facetsCF8 := by
      funext i; fin_cases i <;> decide
    have hreal' := realizesModel_extend_four hfinj hfeq (hcard 7) (by decide) hT
    rw [hmod_eq] at hreal'
    exact Or.inr (Or.inr (Or.inr (Or.inr (spansShell_of_realizesModel hreal'))))
  · subst hm7; obtain ⟨f, hfinj, hfeq⟩ := realizesModel_iff.mp h2
    have hT := cyc_LF7_rev_candidates _ ((card_filter_le hfinj _).trans (hcard 7).le)
      (cyc3_all_inter hH hfinj hfeq)
    let σ : Equiv.Perm (Fin 8) :=
      { toFun := ![6, 5, 4, 3, 2, 1, 0, 7], invFun := ![6, 5, 4, 3, 2, 1, 0, 7]
        left_inv := fun i ↦ by fin_cases i <;> rfl, right_inv := fun i ↦ by fin_cases i <;> rfl }
    have hmod_eq : (Fin.lastCases ({0, 2, 6, 7} : Finset (Fin 8))
        (fun j : Fin 7 ↦ (facetsLF7 ∘ Fin.rev) ⟨j.1, by omega⟩)) = facetsCF8 ∘ σ := by
      funext i; fin_cases i <;> decide
    have hreal' := realizesModel_extend_four hfinj hfeq (hcard 7) (by decide) hT
    rw [hmod_eq] at hreal'
    exact Or.inr (Or.inr (Or.inr (Or.inr (spansShell_trans (spansShell_of_realizesModel hreal')
      (spansShell_symm (spansShell_comp_perm facetsCF8 σ))))))
  · subst hm8; obtain ⟨f, hfinj, hfeq⟩ := realizesModel_iff.mp h2
    exact False.elim (cyc_LF8_impossible _ ((card_filter_le hfinj _).trans (hcard 8).le)
      (cyc3_all_inter hH hfinj hfeq))
  · subst hm8; obtain ⟨f, hfinj, hfeq⟩ := realizesModel_iff.mp h2
    exact False.elim (cyc_LF8_rev_impossible _ ((card_filter_le hfinj _).trans (hcard 8).le)
      (cyc3_all_inter hH hfinj hfeq))

/-- For $k \ge 4$, every $3$-cyclic shell is isomorphic to $3CW_k$, $3CE_5$, $3CE_6$, $CS_6$, or
$CF_8$ with no extra hypothesis. -/
theorem classification_threeCyclicShell_of_four_le {V : Type*} [DecidableEq V] {k : ℕ}
    {H : Fin k → Finset V} (hH : IsCyclicShellFacets 3 k H) (hk : 4 ≤ k) :
    SpansShell H (facets3CW k) ∨ SpansShell H facets3CE5 ∨
      SpansShell H facets3CE6 ∨ SpansShell H facetsCS6 ∨ SpansShell H facetsCF8 := by
  refine classification_threeCyclicShell hH fun i j l hij hjl hil ↦ ?_
  by_contra hgt
  have hinter := (isCyclicShellFacets_iff.mp hH).2.2.2.2
  have h3 : ∀ a b : Fin k, a ≠ b → 3 ≤ (H a ∩ H b).card →
      b.1 = a.1 + 1 ∨ a.1 = b.1 + 1 ∨ (a.1 = 0 ∧ b.1 = k - 1) ∨ (b.1 = 0 ∧ a.1 = k - 1) := by
    intro a b hab hc3
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt'
    · have hc := hinter a b hlt; split_ifs at hc with hcond
      · rcases hcond with h1 | ⟨h2', h3'⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inl ⟨h2', h3'⟩))
      · omega
    · have hc := hinter b a hgt'; rw [Finset.inter_comm] at hc; split_ifs at hc with hcond
      · rcases hcond with h1 | ⟨h2', h3'⟩
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inr ⟨h2', h3'⟩))
      · omega
  have hij3 := h3 i j hij ((Finset.card_le_card (show H i ∩ H j ∩ H l ⊆ H i ∩ H j from
    fun x hx ↦ (Finset.mem_inter.mp hx).1)).trans' (by omega))
  have hjl3 := h3 j l hjl ((Finset.card_le_card (show H i ∩ H j ∩ H l ⊆ H j ∩ H l from
    fun x hx ↦ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).2,
      (Finset.mem_inter.mp hx).2⟩)).trans' (by omega))
  have hil3 := h3 i l hil ((Finset.card_le_card (show H i ∩ H j ∩ H l ⊆ H i ∩ H l from
    fun x hx ↦ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1,
      (Finset.mem_inter.mp hx).2⟩)).trans' (by omega))
  have hi := i.2; have hj := j.2; have hl := l.2
  have hijv := Fin.val_ne_of_ne hij; have hjlv := Fin.val_ne_of_ne hjl
  have hilv := Fin.val_ne_of_ne hil
  rcases hij3 with h1 | h1 | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases hjl3 with h2 | h2 | ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    rcases hil3 with h3 | h3 | ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;> omega

/-- Three-page book of tetrahedra on `Fin 6` sharing triangle `{0, 1, 2}`: a $3$-cyclic shell
with $k = 3$ facets falsifying the unguarded $3$-cyclic classification. -/
@[expose] def book3D : Fin 3 → Finset (Fin 6) :=
  ![{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}]

/-- The $3$-dimensional abstract simplicial complex on `Fin 6` spanned by `book3D`. -/
def complexBook3D : AbstractSimplicialComplex (Fin 6) where
  faces := (ofFacetFinset (Finset.univ.image book3D)).faces
  isRelLowerSet_faces := (ofFacetFinset (Finset.univ.image book3D)).isRelLowerSet_faces
  singleton_mem x := mem_ofFacetFinset_iff.mpr (by revert x; decide)

/-- `book3D` satisfies `IsCyclicShellFacets 3 3 book3D`. -/
theorem isCyclicShellFacets_book3D : IsCyclicShellFacets 3 3 book3D := by
  rw [isCyclicShellFacets_def]; decide

/-- `complexBook3D` is a genuine $3$-cyclic shell on `Fin 6`. -/
theorem isCyclicShell_complexBook3D : IsCyclicShell 3 complexBook3D 3 book3D :=
  isCyclicShell_iff.mpr ⟨isCyclicShellFacets_book3D, rfl⟩

/-- `book3D` covers all vertices of `Fin 6`. -/
theorem book3D_covers : ∀ v : Fin 6, ∃ i : Fin 3, v ∈ book3D i := by
  decide

/-- Counterexample showing `hno_book` is sharp at $k = 3$: `book3D` is not isomorphic to $3CW_3$,
$3CE_5$, $3CE_6$, $CS_6$, or $CF_8$. -/
theorem book3D_not_classification :
    ¬ (SpansShell book3D (facets3CW 3) ∨ SpansShell book3D facets3CE5 ∨
      SpansShell book3D facets3CE6 ∨ SpansShell book3D facetsCS6 ∨
      SpansShell book3D facetsCF8) := by
  rintro (h | h | h | h | h)
  · have hc := card_biUnion_eq_of_spansShell h
    have h1 : (Finset.univ.biUnion book3D).card = 6 := by decide
    have h2 : (Finset.univ.biUnion (facets3CW 3)).card = 5 := by decide
    omega
  · have hc := card_image_eq_of_spansShell (d := 4) (by decide) (by decide) (by decide) h
    have h1 : (Finset.univ.image book3D).card = 3 := by decide
    have h2 : (Finset.univ.image facets3CE5).card = 5 := by decide
    omega
  · have hc := card_biUnion_eq_of_spansShell h
    have h1 : (Finset.univ.biUnion book3D).card = 6 := by decide
    have h2 : (Finset.univ.biUnion facets3CE6).card = 7 := by decide
    omega
  · have hc := card_image_eq_of_spansShell (d := 4) (by decide) (by decide) (by decide) h
    have h1 : (Finset.univ.image book3D).card = 3 := by decide
    have h2 : (Finset.univ.image facetsCS6).card = 6 := by decide
    omega
  · have hc := card_biUnion_eq_of_spansShell h
    have h1 : (Finset.univ.biUnion book3D).card = 6 := by decide
    have h2 : (Finset.univ.biUnion facetsCF8).card = 8 := by decide
    omega

end Classification3Cyclic

end Papers.arxiv_2102_13230
