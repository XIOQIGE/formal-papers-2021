module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Bravo, Florencia Cubría, Marcelo
   Fiori, Vilmar Trevisan, "Characterization of digraphs with three complementarity
   eigenvalues", arXiv:2112.04097 (v2), https://arxiv.org/abs/2112.04097, DOI:
   https://doi.org/10.1007/s10801-023-01218-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04097.Preliminaries
public import Papers.arxiv_2112_04097.InftyDigraph
public import Papers.arxiv_2112_04097.ThetaDigraph
public import Papers.arxiv_2112_04097.ThetaSpectrum
public import Papers.arxiv_2112_04097.SubdigraphDichotomy
public import Papers.arxiv_2112_04097.FamiliesDefs
public import Papers.arxiv_2112_04097.InftyModifiedFamilies
public import Papers.arxiv_2112_04097.InftyCharacterization
public import Papers.arxiv_2112_04097.ThetaModifiedFamilies
public import Papers.arxiv_2112_04097.ThetaFamilyDisjoint
public import Papers.arxiv_2112_04097.ThetaCasePos
public import Papers.arxiv_2112_04097.ThetaCaseZeroSubcases
public import Papers.arxiv_2112_04097.ThetaCaseZero

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Main Characterization Theorems and Pairwise Disjointness (Section 4.3)

Formalization of Section 4.3 (Theorem 4.5 and its general strongly-connected-component corollary
Corollary 4.6) together with the 21-pair pairwise non-isomorphism of the seven families
(Section 3.3), compiling witnesses for the two literal source discrepancies in
`MainCharacterization.lean`
(documented in `README.md#formalization-notes`), and a concrete verification of the outer induced
cycle `\vec{C}_4` in `D_2(3, 3)` from Section 3.2 of Diego Bravo, Florencia Cubría, Marcelo Fiori,
and Vilmar Trevisan, *Characterization of digraphs with three complementarity eigenvalues*
(`arXiv:2112.04097v2`).

## Main declarations

- `Papers.arxiv_2112_04097.thm_three_complEigenvalues_classification`: **Theorem 4.5**: every
  finite loopless strongly connected digraph with three complementarity eigenvalues belongs to
  `IsInSevenFamilies` (`∞`-Family or `θ`-Family).
- `Papers.arxiv_2112_04097.IsInSevenFamilies_ncard_complSpectrum`: every finite digraph in one of
  the seven families is loopless, strongly connected, and has three complementarity eigenvalues.
- `Papers.arxiv_2112_04097.thm_three_complEigenvalues_iff_sevenFamilies`: full `↔`
  characterization `D.complSpectrum.ncard = 3 ↔ IsInSevenFamilies D` for finite loopless strongly
  connected digraphs.
- `Papers.arxiv_2112_04097.cor_general_three_complEigenvalues_scc` and
  `Papers.arxiv_2112_04097.cor_general_three_complEigenvalues_scc_iff`: **Corollary 4.6**
  (SCC structure of general finite loopless digraphs with three complementarity eigenvalues, plus
  the full equivalence).
- `Papers.arxiv_2112_04097.not_isInInftyFamily_and_isInThetaFamily` and
  `Papers.arxiv_2112_04097.sevenFamilies_pairwise_disjoint`: complete 21-pair pairwise
  non-isomorphism of the seven families (Section 3.3).
- `Papers.arxiv_2112_04097.fin_four_counterexample_strict_type4` and
  `Papers.arxiv_2112_04097.subcase5_remove_v_not_stronglyConnected`: explicit counterexamples to
  source discrepancies in Section 3.3 (`1 < y_1`) and Section 4.2, Case 2, Subcase (5) (deleting
  `v`).
- `Papers.arxiv_2112_04097.type2_three_three_counterexample_sc_cycles`: concrete verification
  that `type2Digraph 3 3` admits the 4-vertex outer induced directed cycle `{1, 2, 3, 4}`
  (`\vec{C}_{3+3-2}`), as noted in Section 3.2 of `arXiv:2112.04097v2`.

## Source correspondence

- `arxiv_Characterization_of_digraphs_with_three_complementarity_eigenvalues.tex`
  (`arXiv:2112.04097v2`, Section 3.2, Section 3.3, Section 4.2, and Section 4.3):
  - Theorem 4.5 (`\label{main_theorem}`): `thm_three_complEigenvalues_classification`,
    `thm_three_complEigenvalues_iff_sevenFamilies`.
  - Corollary 4.6: `cor_general_three_complEigenvalues_scc`,
    `cor_general_three_complEigenvalues_scc_iff`.
  - Pairwise non-isomorphism of the seven types (Section 3.3): `sevenFamilies_pairwise_disjoint`.
-/

public section

namespace Papers.arxiv_2112_04097

open Digraph Finset Function Relation

section MainClassification

variable {V : Type*}

/-- Every finite digraph in one of the seven families (`IsInSevenFamilies D`) is loopless,
strongly connected, and has exactly three complementarity eigenvalues. -/
theorem IsInSevenFamilies_ncard_complSpectrum [Fintype V] {D : Digraph V}
    (hD : IsInSevenFamilies D) :
    D.IsLoopless ∧ D.IsStronglyConnected ∧ D.complSpectrum.ncard = 3 := by
  rcases isInSevenFamilies_iff.mp hD with hinf | hth
  · exact IsInInftyFamily_ncard_complSpectrum hinf
  · exact IsInThetaFamily_ncard_complSpectrum hth

/-- **Theorem 4.5** (`\label{main_theorem}`, Section 4.3, lines 770–780): if `D` is a finite
loopless strongly connected digraph with three complementarity eigenvalues, then `D` belongs to one
of the seven families (`IsInInftyFamily D` or `IsInThetaFamily D`). -/
theorem thm_three_complEigenvalues_classification [Fintype V] {D : Digraph V}
    (hL : D.IsLoopless) (hD : D.IsStronglyConnected) (hcard : D.complSpectrum.ncard = 3) :
    IsInSevenFamilies D := by
  have hnec := thm_three_complEigenvalues_necessary hL hD hcard
  have _ : Nontrivial V := hnec.1
  have hnotC : ¬ D.IsCycleDigraph := hnec.2.1
  rw [isInSevenFamilies_iff]
  rcases (prop_exists_infty_or_theta hL hD hnotC).1 with hinf | hth
  · exact Or.inl (thm_infty_family_characterization hL hD hcard hinf)
  · by_cases hinf : HasInftySubdigraph D
    · exact Or.inl (thm_infty_family_characterization hL hD hcard hinf)
    · exact Or.inr (thm_theta_family_characterization hL hD hcard hth hinf)

/-- Full characterization equivalence for finite loopless strongly connected digraphs: `D` has
three complementarity eigenvalues if and only if `D` belongs to one of the seven families. -/
theorem thm_three_complEigenvalues_iff_sevenFamilies [Fintype V] {D : Digraph V}
    (hL : D.IsLoopless) (hD : D.IsStronglyConnected) :
    D.complSpectrum.ncard = 3 ↔ IsInSevenFamilies D :=
  ⟨thm_three_complEigenvalues_classification hL hD,
    fun hsev ↦ (IsInSevenFamilies_ncard_complSpectrum hsev).2.2⟩

end MainClassification

section GeneralSCCCorollary

private def induceFinsetCarrierIso {V : Type*} [Fintype V] (D : Digraph V) (C : D.SCC) :
    (D.induce (C.finset : Set V)).Iso (D.induce C.carrier) where
  toFun x := ⟨x.1, C.coe_finset ▸ x.2⟩
  invFun x := ⟨x.1, C.coe_finset.symm ▸ x.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := by intro _ _; simp only [induce_adj]; rfl

private lemma iso_isStronglyConnected_iff {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : D.IsStronglyConnected ↔ E.IsStronglyConnected := by
  have heq : E = D.mapEquiv φ.toEquiv := by
    ext u v; rw [mapEquiv_adj]; exact φ.symm.map_rel_iff.symm
  rw [heq, isStronglyConnected_mapEquiv_iff]

private lemma isStronglyConnected_induce_finset {V : Type*} [Fintype V]
    (D : Digraph V) (C : D.SCC) :
    (D.induce (C.finset : Set V)).IsStronglyConnected :=
  ((iso_isStronglyConnected_iff (induceFinsetCarrierIso D C)).mpr
    (isStronglyConnected_induce_scc C))

private lemma complSpectrum_scc_mem_one_or_two {V : Type*} [Fintype V] {D : Digraph V}
    (hL : D.IsLoopless) (C : D.SCC) :
    (D.induce (C.finset : Set V)).complSpectrum = {0} ∨
      (D.induce (C.finset : Set V)).complSpectrum = {0, 1} ∨
      3 ≤ (D.induce (C.finset : Set V)).complSpectrum.ncard := by
  have hHL : (D.induce (C.finset : Set V)).IsLoopless := hL.induce (C.finset : Set V)
  have _ : Nonempty (C.finset : Set V) :=
    let ⟨v, hv⟩ := C.finset_nonempty; ⟨⟨v, hv⟩⟩
  have hne : (D.induce (C.finset : Set V)).complSpectrum.Nonempty :=
    (D.induce (C.finset : Set V)).complSpectrum_nonempty
  rcases Nat.lt_trichotomy (D.induce (C.finset : Set V)).complSpectrum.ncard 2 with
      hlt | heq2 | hgt2
  · have hpos : 0 < (D.induce (C.finset : Set V)).complSpectrum.ncard :=
      (Set.ncard_pos (D.induce (C.finset : Set V)).complSpectrum_finite).mpr hne
    have heq1 : (D.induce (C.finset : Set V)).complSpectrum.ncard = 1 := by omega
    left
    exact ((thm_tfae_one_complEigenvalue hHL).out 2 1).mp heq1
  · right; left
    exact ((thm_tfae_two_complEigenvalues hHL).out 2 1).mp heq2
  · right; right
    omega

private lemma subsingleton_of_acyclic_scc {V : Type*} [Fintype V] {D : Digraph V}
    (C : D.SCC) (hacyc : (D.induce (C.finset : Set V)).IsAcyclic) : Subsingleton C.carrier := by
  rw [← C.coe_finset]
  refine ⟨fun u v ↦ ?_⟩
  have hsc := isStronglyConnected_induce_finset D C
  exact hacyc.eq_of_reflTransGen (hsc u v) (hsc v u)

private lemma isAcyclic_induce_finset_of_subsingleton {V : Type*} [Fintype V] {D : Digraph V}
    (hL : D.IsLoopless) (C : D.SCC) (hsub : Subsingleton C.carrier) :
    (D.induce (C.finset : Set V)).IsAcyclic := fun v hv ↦ by
  obtain ⟨u, huv, _⟩ := TransGen.head'_iff.mp hv
  have hu : u.1 ∈ C.carrier := C.coe_finset ▸ u.2
  have hv' : v.1 ∈ C.carrier := C.coe_finset ▸ v.2
  have huv_eq : (⟨u.1, hu⟩ : C.carrier) = ⟨v.1, hv'⟩ := hsub.elim _ _
  have heq : u = v := Subtype.ext (congrArg (fun x : C.carrier ↦ x.1) huv_eq)
  exact (hL.induce _) v (heq ▸ huv)

private lemma isCycleDigraph_of_complSpectrum_eq_zero_one_scc {V : Type*} [Fintype V]
    {D : Digraph V} (hL : D.IsLoopless) (C : D.SCC)
    (heq : (D.induce (C.finset : Set V)).complSpectrum = {0, 1}) :
    (D.induce (C.finset : Set V)).IsCycleDigraph := by
  let H := D.induce (C.finset : Set V)
  have hHL : H.IsLoopless := hL.induce (C.finset : Set V)
  have hHsc := isStronglyConnected_induce_finset D C
  obtain ⟨hnot_acyc, hall⟩ := ((thm_tfae_two_complEigenvalues hHL).out 1 3).mp heq
  have _ : Nonempty (C.finset : Set V) :=
    let ⟨v, hv⟩ := C.finset_nonempty; ⟨⟨v, hv⟩⟩
  have huniq : ∀ x y : (C.finset : Set V), H.toSCC x = H.toSCC y := fun x y ↦
    toSCC_eq_iff.mpr ⟨hHsc x y, hHsc y x⟩
  let x₀ : (C.finset : Set V) := Classical.arbitrary _
  let C₀ : H.SCC := H.toSCC x₀
  have hC₀_univ : (C₀.finset : Set (C.finset : Set V)) = Set.univ := by
    ext x
    simp only [Finset.mem_coe, SCC.mem_finset, Set.mem_univ, iff_true]
    exact huniq x x₀
  rcases hall C₀ with hsub | hcyc
  · exfalso
    have _ : Subsingleton (C.finset : Set V) := ⟨fun a b ↦ by
      have ha : a ∈ C₀.carrier := SCC.mem_carrier.mpr (huniq a x₀)
      have hb : b ∈ C₀.carrier := SCC.mem_carrier.mpr (huniq b x₀)
      exact congrArg Subtype.val (hsub.elim ⟨a, ha⟩ ⟨b, hb⟩)⟩
    apply hnot_acyc
    intro v hv
    obtain ⟨u, huv, _⟩ := TransGen.head'_iff.mp hv
    exact hHL v (Subsingleton.elim u v ▸ huv)
  · obtain ⟨n, hn, ⟨φ⟩⟩ := hcyc
    refine ⟨n, hn, ⟨?_⟩⟩
    refine RelIso.trans ?_ φ
    exact
      { toFun := fun x ↦ ⟨x, by rw [hC₀_univ]; exact Set.mem_univ x⟩
        invFun := fun x ↦ x.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ Subtype.ext rfl
        map_rel_iff' := by intro _ _; dsimp [H]; simp only [induce_adj] }

/-- **Corollary 4.6** (Section 4.3, lines 781–784): if a finite loopless digraph `D` has three
complementarity eigenvalues, then every strongly connected component induces either an isolated
vertex, a directed cycle, or a digraph in one of the seven families; at least one strongly
connected component belongs to the seven families; and any two seven-family components share the
same spectral radius (equal to `D.spectralRadius`). -/
theorem cor_general_three_complEigenvalues_scc {V : Type*} [Fintype V] {D : Digraph V}
    (hL : D.IsLoopless) (hcard : D.complSpectrum.ncard = 3) :
    (∀ C : D.SCC, Subsingleton C.carrier ∨
      (D.induce (C.finset : Set V)).IsCycleDigraph ∨
      IsInSevenFamilies (D.induce (C.finset : Set V))) ∧
    (∃ C : D.SCC, IsInSevenFamilies (D.induce (C.finset : Set V))) ∧
    (∀ C₁ C₂ : D.SCC,
      IsInSevenFamilies (D.induce (C₁.finset : Set V)) →
      IsInSevenFamilies (D.induce (C₂.finset : Set V)) →
      (D.induce (C₁.finset : Set V)).spectralRadius =
        (D.induce (C₂.finset : Set V)).spectralRadius) := by
  classical
  have hcomp_le3 : ∀ C : D.SCC, (D.induce (C.finset : Set V)).complSpectrum.ncard ≤ 3 := fun C ↦ by
    rw [← hcard]
    exact Set.ncard_le_ncard (D.complSpectrum_induce_subset _) D.complSpectrum_finite
  have hclass : ∀ C : D.SCC, Subsingleton C.carrier ∨
      (D.induce (C.finset : Set V)).IsCycleDigraph ∨
      IsInSevenFamilies (D.induce (C.finset : Set V)) := fun C ↦ by
    rcases complSpectrum_scc_mem_one_or_two hL C with h0 | h01 | hge3
    · left
      have _ : Nonempty (C.finset : Set V) :=
        let ⟨v, hv⟩ := C.finset_nonempty; ⟨⟨v, hv⟩⟩
      have hacyc := ((thm_tfae_one_complEigenvalue (hL.induce (C.finset : Set V))).out 1 3).mp h0
      exact subsingleton_of_acyclic_scc C hacyc
    · right; left
      exact isCycleDigraph_of_complSpectrum_eq_zero_one_scc hL C h01
    · right; right
      have h3 : (D.induce (C.finset : Set V)).complSpectrum.ncard = 3 :=
        le_antisymm (hcomp_le3 C) hge3
      exact thm_three_complEigenvalues_classification (hL.induce _)
        (isStronglyConnected_induce_finset D C) h3
  have hex7 : ∃ C : D.SCC, IsInSevenFamilies (D.induce (C.finset : Set V)) := by
    by_contra hno7
    push Not at hno7
    have hsub01 : D.complSpectrum ⊆ ({0, 1} : Set ℝ) := by
      rw [prop_complSpectrum_eq_iUnion_scc]
      refine Set.iUnion_subset fun C ↦ ?_
      rcases hclass C with hsub | hcyc | hsev
      · have _ : Nonempty (C.finset : Set V) :=
          let ⟨v, hv⟩ := C.finset_nonempty; ⟨⟨v, hv⟩⟩
        have hacyc := isAcyclic_induce_finset_of_subsingleton hL C hsub
        have h0 : (D.induce (C.finset : Set V)).complSpectrum = {0} :=
          ((thm_tfae_one_complEigenvalue (hL.induce (C.finset : Set V))).out 3 1).mp hacyc
        rw [h0]
        intro x hx
        simp only [Set.mem_singleton_iff] at hx
        simp [hx]
      · rw [hcyc.complSpectrum_eq]
      · exact absurd hsev (hno7 C)
    have hle2 : D.complSpectrum.ncard ≤ 2 := by
      have hfin01 : ({0, 1} : Set ℝ).Finite := Set.toFinite _
      calc D.complSpectrum.ncard
          ≤ ({0, 1} : Set ℝ).ncard := Set.ncard_le_ncard hsub01 hfin01
        _ = 2 := Set.ncard_pair zero_ne_one
    omega
  refine ⟨hclass, hex7, fun C₁ C₂ hC₁ hC₂ ↦ ?_⟩
  have h1 := thm_three_complEigenvalues_necessary (hL.induce _)
    (isStronglyConnected_induce_finset D C₁) (IsInSevenFamilies_ncard_complSpectrum hC₁).2.2
  have h2 := thm_three_complEigenvalues_necessary (hL.induce _)
    (isStronglyConnected_induce_finset D C₂) (IsInSevenFamilies_ncard_complSpectrum hC₂).2.2
  have hspec₁ : (D.induce (C₁.finset : Set V)).complSpectrum = D.complSpectrum :=
    Set.eq_of_subset_of_ncard_le (D.complSpectrum_induce_subset _)
      (by rw [(IsInSevenFamilies_ncard_complSpectrum hC₁).2.2, hcard])
      D.complSpectrum_finite
  have hspec₂ : (D.induce (C₂.finset : Set V)).complSpectrum = D.complSpectrum :=
    Set.eq_of_subset_of_ncard_le (D.complSpectrum_induce_subset _)
      (by rw [(IsInSevenFamilies_ncard_complSpectrum hC₂).2.2, hcard])
      D.complSpectrum_finite
  have hs₁ : (D.induce (C₁.finset : Set V)).spectralRadius ∈
      ({0, 1, (D.induce (C₂.finset : Set V)).spectralRadius} : Set ℝ) := by
    rw [← h2.2.2.2.1, hspec₂, ← hspec₁]
    have _ : Nonempty (C₁.finset : Set V) :=
      let ⟨v, hv⟩ := C₁.finset_nonempty; ⟨⟨v, hv⟩⟩
    exact (D.induce _).spectralRadius_mem_complSpectrum
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs₁
  rcases hs₁ with h0 | h1_eq | hρ
  · linarith [h1.2.2.1]
  · linarith [h1.2.2.1]
  · exact hρ

/-- Bidirectional equivalence strengthening Corollary 4.6 for finite loopless digraphs: `D` has
three complementarity eigenvalues if and only if its strongly connected components are isolated
vertices, cycles, or in the seven families, with at least one seven-family component and all
seven-family components sharing the same spectral radius. -/
theorem cor_general_three_complEigenvalues_scc_iff {V : Type*} [Fintype V] {D : Digraph V}
    (hL : D.IsLoopless) :
    D.complSpectrum.ncard = 3 ↔
      (∀ C : D.SCC, Subsingleton C.carrier ∨
        (D.induce (C.finset : Set V)).IsCycleDigraph ∨
        IsInSevenFamilies (D.induce (C.finset : Set V))) ∧
      (∃ C : D.SCC, IsInSevenFamilies (D.induce (C.finset : Set V))) ∧
      (∀ C₁ C₂ : D.SCC,
        IsInSevenFamilies (D.induce (C₁.finset : Set V)) →
        IsInSevenFamilies (D.induce (C₂.finset : Set V)) →
        (D.induce (C₁.finset : Set V)).spectralRadius =
          (D.induce (C₂.finset : Set V)).spectralRadius) := by
  classical
  refine ⟨cor_general_three_complEigenvalues_scc hL, fun ⟨hclass, ⟨C₀, hC₀⟩, hrad⟩ ↦ ?_⟩
  let ρ : ℝ := (D.induce (C₀.finset : Set V)).spectralRadius
  have hC₀_nec := thm_three_complEigenvalues_necessary (hL.induce _)
    (isStronglyConnected_induce_finset D C₀) (IsInSevenFamilies_ncard_complSpectrum hC₀).2.2
  have h1ρ : 1 < ρ := hC₀_nec.2.2.1
  have hspec01ρ : D.complSpectrum = {0, 1, ρ} := by
    refine Set.Subset.antisymm ?_ ?_
    · rw [prop_complSpectrum_eq_iUnion_scc]
      refine Set.iUnion_subset fun C ↦ ?_
      rcases hclass C with hsub | hcyc | hsev
      · have _ : Nonempty (C.finset : Set V) :=
          let ⟨v, hv⟩ := C.finset_nonempty; ⟨⟨v, hv⟩⟩
        have hacyc := isAcyclic_induce_finset_of_subsingleton hL C hsub
        have h0 : (D.induce (C.finset : Set V)).complSpectrum = {0} :=
          ((thm_tfae_one_complEigenvalue (hL.induce (C.finset : Set V))).out 3 1).mp hacyc
        rw [h0]
        intro x hx; simp only [Set.mem_singleton_iff] at hx; simp [hx]
      · rw [hcyc.complSpectrum_eq]
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl <;> simp
      · have hC_nec := thm_three_complEigenvalues_necessary (hL.induce _)
          (isStronglyConnected_induce_finset D C) (IsInSevenFamilies_ncard_complSpectrum hsev).2.2
        rw [hC_nec.2.2.2.1, hrad C C₀ hsev hC₀]
    · have hsubC₀ := D.complSpectrum_induce_subset (C₀.finset : Set V)
      rw [hC₀_nec.2.2.2.1] at hsubC₀
      exact hsubC₀
  rw [hspec01ρ, Set.ncard_insert_of_notMem, Set.ncard_pair (by linarith)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  push Not
  exact ⟨by norm_num, by linarith⟩

end GeneralSCCCorollary

section SevenFamiliesDisjoint

variable {V : Type*}

/-- No digraph belongs to both the `∞`-Family and the `θ`-Family. This simultaneously rules out
all 12 cross-family pairs between `{∞, D_1, D_2}` and `{θ, D_3, D_4, D_5}`. -/
theorem not_isInInftyFamily_and_isInThetaFamily {D : Digraph V} :
    ¬ (IsInInftyFamily D ∧ IsInThetaFamily D) := fun ⟨hinf, hth⟩ ↦
  IsInThetaFamily_not_hasInftySubdigraph hth (IsInInftyFamily_hasInftySubdigraph hinf)

/-- Complete 21-pair pairwise non-isomorphism of all seven families (Section 3.3, line 386): no
digraph belongs simultaneously to any two distinct families among `∞`, `D_1`, `D_2`, `θ`, `D_3`,
`D_4`, and `D_5`. -/
theorem sevenFamilies_pairwise_disjoint (D : Digraph V) :
    ¬ (IsInftyDigraph D ∧ IsType1Digraph D) ∧
    ¬ (IsInftyDigraph D ∧ IsType2Digraph D) ∧
    ¬ (IsInftyDigraph D ∧ IsThetaDigraph D) ∧
    ¬ (IsInftyDigraph D ∧ IsType3Digraph D) ∧
    ¬ (IsInftyDigraph D ∧ IsType4Digraph D) ∧
    ¬ (IsInftyDigraph D ∧ IsType5Digraph D) ∧
    ¬ (IsType1Digraph D ∧ IsType2Digraph D) ∧
    ¬ (IsType1Digraph D ∧ IsThetaDigraph D) ∧
    ¬ (IsType1Digraph D ∧ IsType3Digraph D) ∧
    ¬ (IsType1Digraph D ∧ IsType4Digraph D) ∧
    ¬ (IsType1Digraph D ∧ IsType5Digraph D) ∧
    ¬ (IsType2Digraph D ∧ IsThetaDigraph D) ∧
    ¬ (IsType2Digraph D ∧ IsType3Digraph D) ∧
    ¬ (IsType2Digraph D ∧ IsType4Digraph D) ∧
    ¬ (IsType2Digraph D ∧ IsType5Digraph D) ∧
    ¬ (IsThetaDigraph D ∧ IsType3Digraph D) ∧
    ¬ (IsThetaDigraph D ∧ IsType4Digraph D) ∧
    ¬ (IsThetaDigraph D ∧ IsType5Digraph D) ∧
    ¬ (IsType3Digraph D ∧ IsType4Digraph D) ∧
    ¬ (IsType3Digraph D ∧ IsType5Digraph D) ∧
    ¬ (IsType4Digraph D ∧ IsType5Digraph D) := by
  have hcross : ∀ {D : Digraph V}, IsInInftyFamily D → IsInThetaFamily D → False :=
    fun hi ht ↦ not_isInInftyFamily_and_isInThetaFamily ⟨hi, ht⟩
  refine ⟨not_isInftyDigraph_and_isType1Digraph, not_isInftyDigraph_and_isType2Digraph,
    fun ⟨h₁, h₂⟩ ↦ hcross (isInInftyFamily_iff.mpr (Or.inl h₁))
      (isInThetaFamily_iff.mpr (Or.inl h₂)),
    fun ⟨h₁, h₂⟩ ↦ hcross (isInInftyFamily_iff.mpr (Or.inl h₁))
      (isInThetaFamily_iff.mpr (Or.inr (Or.inl h₂))),
    fun ⟨h₁, h₂⟩ ↦ hcross (isInInftyFamily_iff.mpr (Or.inl h₁))
      (isInThetaFamily_iff.mpr (Or.inr (Or.inr (Or.inl h₂)))),
    fun ⟨h₁, h₂⟩ ↦ hcross (isInInftyFamily_iff.mpr (Or.inl h₁))
      (isInThetaFamily_iff.mpr (Or.inr (Or.inr (Or.inr h₂)))),
    not_isType1Digraph_and_isType2Digraph,
    fun ⟨h₁, h₂⟩ ↦ hcross (isInInftyFamily_iff.mpr (Or.inr (Or.inl h₁)))
      (isInThetaFamily_iff.mpr (Or.inl h₂)),
    fun ⟨h₁, h₂⟩ ↦ hcross (isInInftyFamily_iff.mpr (Or.inr (Or.inl h₁)))
      (isInThetaFamily_iff.mpr (Or.inr (Or.inl h₂))),
    fun ⟨h₁, h₂⟩ ↦ hcross (isInInftyFamily_iff.mpr (Or.inr (Or.inl h₁)))
      (isInThetaFamily_iff.mpr (Or.inr (Or.inr (Or.inl h₂)))),
    fun ⟨h₁, h₂⟩ ↦ hcross (isInInftyFamily_iff.mpr (Or.inr (Or.inl h₁)))
      (isInThetaFamily_iff.mpr (Or.inr (Or.inr (Or.inr h₂)))),
    fun ⟨h₁, h₂⟩ ↦ hcross (isInInftyFamily_iff.mpr (Or.inr (Or.inr h₁)))
      (isInThetaFamily_iff.mpr (Or.inl h₂)),
    fun ⟨h₁, h₂⟩ ↦ hcross (isInInftyFamily_iff.mpr (Or.inr (Or.inr h₁)))
      (isInThetaFamily_iff.mpr (Or.inr (Or.inl h₂))),
    fun ⟨h₁, h₂⟩ ↦ hcross (isInInftyFamily_iff.mpr (Or.inr (Or.inr h₁)))
      (isInThetaFamily_iff.mpr (Or.inr (Or.inr (Or.inl h₂)))),
    fun ⟨h₁, h₂⟩ ↦ hcross (isInInftyFamily_iff.mpr (Or.inr (Or.inr h₁)))
      (isInThetaFamily_iff.mpr (Or.inr (Or.inr (Or.inr h₂)))),
    not_isThetaDigraph_and_isType3Digraph,
    not_isThetaDigraph_and_isType4Digraph,
    not_isThetaDigraph_and_isType5Digraph,
    not_isType3Digraph_and_isType4Digraph,
    not_isType3Digraph_and_isType5Digraph,
    not_isType4Digraph_and_isType5Digraph⟩

end SevenFamiliesDisjoint

section ErrataWitnesses

/-- Explicit `Fin 4` digraph `D_4 = \vec{C}_4 ∪ {(1, 0), (3, 2)}` (`1`-indexed `(2, 1)` and
`(4, 3)`) attaining the boundary `y_1 = 1`. -/
def strictType4CounterexampleFin4 : Digraph (Fin 4) :=
  type4Digraph 4 ![⟨1, by omega⟩, ⟨3, by omega⟩] ![⟨0, by omega⟩, ⟨2, by omega⟩]

lemma strictType4CounterexampleFin4_def :
    strictType4CounterexampleFin4 =
      type4Digraph 4 ![⟨1, by omega⟩, ⟨3, by omega⟩] ![⟨0, by omega⟩, ⟨2, by omega⟩] := by rfl

private lemma strictType4CounterexampleFin4_valid :
    IsValidType4Chords (![⟨1, by omega⟩, ⟨3, by omega⟩] : Fin 2 → Fin 4)
      (![⟨0, by omega⟩, ⟨2, by omega⟩] : Fin 2 → Fin 4) := by
  rw [isValidType4Chords_iff]
  refine ⟨le_rfl, fun r ↦ ?_, fun r₁ r₂ hlt ↦ ?_⟩
  · fin_cases r <;> decide
  · fin_cases r₁ <;> fin_cases r₂ <;> first | exact absurd hlt (by decide) | decide

/-- **Erratum witness (Section 3.3, line 354 vs Theorems 4.3 and 4.5)**: `type4Digraph 4 ![1, 3]
![0, 2]` on `Fin 4` is loopless, strongly connected, has `#Π = 3`, contains a `θ`-subdigraph, and
has no `∞`-subdigraph, yet fails `IsInStrictThetaFamily` (and `IsInInftyFamily`) because any
strict Type 4 digraph requires `1 < y_1 < x_1 < y_2 < x_2 ≤ n`, i.e. `n ≥ 5`. -/
theorem fin_four_counterexample_strict_type4 :
    strictType4CounterexampleFin4.IsLoopless ∧
    strictType4CounterexampleFin4.IsStronglyConnected ∧
    strictType4CounterexampleFin4.complSpectrum.ncard = 3 ∧
    HasThetaSubdigraph strictType4CounterexampleFin4 ∧
    ¬ HasInftySubdigraph strictType4CounterexampleFin4 ∧
    IsType4Digraph strictType4CounterexampleFin4 ∧
    ¬ IsInInftyFamily strictType4CounterexampleFin4 ∧
    ¬ IsInStrictThetaFamily strictType4CounterexampleFin4 := by
  have hv := strictType4CounterexampleFin4_valid
  have h4 : IsType4Digraph strictType4CounterexampleFin4 :=
    isType4Digraph_iff.mpr ⟨4, 2, _, _, hv, ⟨RelIso.refl _⟩⟩
  have hnotInfFam : ¬ IsInInftyFamily strictType4CounterexampleFin4 := fun hinf ↦
    not_isInInftyFamily_and_isInThetaFamily
      ⟨hinf, isInThetaFamily_iff.mpr (Or.inr (Or.inr (Or.inl h4)))⟩
  have hnotStrict : ¬ IsInStrictThetaFamily strictType4CounterexampleFin4 := by
    rw [isInStrictThetaFamily_iff]
    rintro (hth | ht3 | hst4 | ht5)
    · exact not_isThetaDigraph_and_isType4Digraph ⟨hth, h4⟩
    · exact not_isType3Digraph_and_isType4Digraph ⟨ht3, h4⟩
    · rw [isStrictType4Digraph_iff] at hst4
      obtain ⟨n, k, x, y, hvk, hpos, ⟨φ⟩⟩ := hst4
      obtain ⟨hk, hyx, hsep⟩ := isValidType4Chords_iff.mp hvk
      have h0 : 0 < (y ⟨0, by omega⟩).val := hpos ⟨0, by omega⟩
      have h1 : (y ⟨0, by omega⟩).val < (x ⟨0, by omega⟩).val := hyx ⟨0, by omega⟩
      have h2 : (x ⟨0, by omega⟩).val < (y ⟨1, by omega⟩).val :=
        hsep (Fin.mk_lt_mk.mpr (by omega))
      have h3 : (y ⟨1, by omega⟩).val < (x ⟨1, by omega⟩).val := hyx ⟨1, by omega⟩
      have h4n : (x ⟨1, by omega⟩).val < n := (x ⟨1, by omega⟩).isLt
      have hcard := Fintype.card_congr φ.toEquiv
      rw [Fintype.card_fin, Fintype.card_fin] at hcard
      omega
    · exact not_isType4Digraph_and_isType5Digraph ⟨h4, ht5⟩
  exact ⟨type4Digraph_isLoopless hv, type4Digraph_isStronglyConnected hv,
    type4Digraph_ncard_complSpectrum hv, type4Digraph_hasThetaSubdigraph hv,
    type4Digraph_not_hasInftySubdigraph hv, h4, hnotInfFam, hnotStrict⟩

/-- **Outer-cycle witness (Section 3.2)**: `type2Digraph 3 3` admits `{u : Fin 5 | 1 ≤ u.val}`
as a nonempty proper strongly connected induced subdigraph isomorphic to `directedCycle 4`,
illustrating the third proper induced cycle `\vec{C}_{r+s-2}` (obtained by removing vertex
`1 = 1'`) explicitly noted in Section 3.2 of `arXiv:2112.04097v2`. -/
theorem type2_three_three_counterexample_sc_cycles :
    let S : Set (Fin 5) := {u | 1 ≤ u.val}
    S.Nonempty ∧ S ≠ Set.univ ∧ ((type2Digraph 3 3).induce S).IsStronglyConnected ∧
      ¬ Subsingleton S ∧
      Nonempty (((type2Digraph 3 3).induce S).Iso (directedCycle 4)) ∧
      S.ncard = 4 := by
  let S : Set (Fin 5) := {u | 1 ≤ u.val}
  have hSne : S.Nonempty := ⟨⟨1, by omega⟩, by simp [S]⟩
  have hSU : S ≠ Set.univ := fun h ↦ by
    have h0 : (⟨0, by omega⟩ : Fin 5) ∈ S := h ▸ Set.mem_univ _
    simp [S] at h0
  obtain ⟨φ⟩ := type2Digraph_cycleOuter_iso (r := 3) (s := 3) (by omega) (by omega)
  have hsc : ((type2Digraph 3 3).induce S).IsStronglyConnected :=
    (iso_isStronglyConnected_iff φ).mpr
      (isCycleDigraph_directedCycle (by omega)).isStronglyConnected
  have hnt : ¬ Subsingleton S := fun hsub ↦ by
    have h12 : (⟨⟨1, by omega⟩, by simp [S]⟩ : S) = ⟨⟨2, by omega⟩, by simp [S]⟩ :=
      hsub.elim _ _
    simp at h12
  have hncard : S.ncard = 4 := by
    have hcard := Fintype.card_congr φ.toEquiv
    rw [Fintype.card_fin] at hcard
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    exact hcard
  exact ⟨hSne, hSU, hsc, hnt, ⟨φ⟩, hncard⟩

/-- **Erratum witness (Section 4.2, line 706)**: when `a = 0, b = 1, c = 2` (`Fin 5`) and arcs
`(3, 1)` and `(4, 1)` are added to `thetaDigraph 0 1 2`, deleting vertex `v = ⟨2, _⟩` yields a
non-strongly-connected subdigraph (vertex `1` has no remaining out-neighbor), whereas deleting
`w = ⟨0, _⟩` (`{1, 2, 3, 4}`) yields a proper strongly connected induced subdigraph with
two in-neighbors at `1`. -/
theorem subcase5_remove_v_not_stronglyConnected :
    let D : Digraph (Fin 5) :=
      ⟨fun u v ↦ (thetaDigraph 0 1 2).Adj u v ∨
        (u.val = 3 ∧ v.val = 1) ∨ (u.val = 4 ∧ v.val = 1)⟩
    ¬ (D.induce {u : Fin 5 | u.val ≠ 2}).IsStronglyConnected ∧
      (D.induce {u : Fin 5 | 1 ≤ u.val}).IsStronglyConnected := by
  dsimp only
  let D : Digraph (Fin 5) :=
    ⟨fun u v ↦ (thetaDigraph 0 1 2).Adj u v ∨
      (u.val = 3 ∧ v.val = 1) ∨ (u.val = 4 ∧ v.val = 1)⟩
  constructor
  · intro hsc
    have hreach := hsc ⟨⟨1, by omega⟩, by simp⟩ ⟨⟨3, by omega⟩, by simp⟩
    have hstuck : ∀ {z : {u : Fin 5 | u.val ≠ 2}},
        ReflTransGen (D.induce {u : Fin 5 | u.val ≠ 2}).Adj ⟨⟨1, by omega⟩, by simp⟩ z →
        z.1.val = 1 := by
      intro z hz
      induction hz with
      | refl => rfl
      | @tail p q _ hpq ih =>
        have hpq' := induce_adj.mp hpq
        have hq2 : q.1.val ≠ 2 := q.2
        dsimp [D] at hpq'
        rw [thetaDigraph_adj] at hpq'
        omega
    have h13 := hstuck hreach
    dsimp at h13
    omega
  · have hcyc : ∀ i : Fin 4, (D.induce {u : Fin 5 | 1 ≤ u.val}).Adj
        ⟨⟨i.val + 1, by omega⟩, by simp⟩
        ⟨⟨((i.val + 1) % 4) + 1, by omega⟩, by simp⟩ := fun i ↦ by
      rw [induce_adj]
      dsimp [D]
      fin_cases i
      · left; rw [thetaDigraph_adj]; right; left; right; right
        exact ⟨by decide, rfl, rfl⟩
      · left; rw [thetaDigraph_adj]; right; right; left
        exact ⟨by decide, by decide, rfl⟩
      · left; rw [thetaDigraph_adj]; right; right; left
        exact ⟨by decide, by decide, rfl⟩
      · right; right; exact ⟨rfl, rfl⟩
    intro a b
    have ha : 1 ≤ a.1.val ∧ a.1.val ≤ 4 := ⟨a.2, by omega⟩
    have hb : 1 ≤ b.1.val ∧ b.1.val ≤ 4 := ⟨b.2, by omega⟩
    let ia : Fin 4 := ⟨a.1.val - 1, by omega⟩
    let ib : Fin 4 := ⟨b.1.val - 1, by omega⟩
    have ha_eq : (⟨⟨ia.val + 1, by omega⟩, by simp⟩ : {u : Fin 5 | 1 ≤ u.val}) = a :=
      Subtype.ext (Fin.ext (by dsimp [ia]; omega))
    have hb_eq : (⟨⟨ib.val + 1, by omega⟩, by simp⟩ : {u : Fin 5 | 1 ≤ u.val}) = b :=
      Subtype.ext (Fin.ext (by dsimp [ib]; omega))
    rw [← ha_eq, ← hb_eq]
    exact reflTransGen_cycle_of_succ (by omega)
      (fun i : Fin 4 ↦ (⟨⟨i.val + 1, by omega⟩, by simp⟩ : {u : Fin 5 | 1 ≤ u.val})) hcyc ia ib

end ErrataWitnesses

end Papers.arxiv_2112_04097
