module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Shaebani, Meysam Alishahi,
   "Frequency-Constrained Edge Coloring of Hypergraphs", arXiv:2101.04701v2,
   https://arxiv.org/abs/2101.04701. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Transversal
public import Papers.arxiv_2101_04701.HypergraphDefs

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Hypergraph Matchings, Frequency Colorings, and Matching Chromatic Numbers

This module develops `m`-matchings, `r`-color-frequency mappings `τ : C → ℕ`, `(A, τ)`-matching
colorings, `τ`-admissibility (`IsTauAdmissible`), and the extended `τ`-matching chromatic number
`χ_M(τ, H) : ℕ∞` from Shaebani and Alishahi, *Frequency-Constrained Edge Coloring of Hypergraphs*
(`arXiv:2101.04701v2`).

## Main declarations

- `IsSizeMatching`, `isSizeMatching_zero_iff`, `mem_kneserHypergraph_edgeSet_iff_isSizeMatching`:
  finite `m`-matchings of `H` and their identification with hyperedges of `H.kneserHypergraph r`.
- `IsColorFreq`, `IsMatchingColoring`, `isMatchingColoring_iff_forall_nonempty_matching`,
  `IsTauAdmissible`, `isTauAdmissible_iff_exists_finite`: color-frequency mappings `τ : C → ℕ`,
  `(A, τ)`-matching colorings, and `τ`-admissibility.
- `matchingChromaticNum`, `matchingChromaticNum_le_card`,
  `matchingChromaticNum_eq_zero_iff_edgeSet_eq_empty`,
  `matchingChromaticNum_ne_top_iff_isTauAdmissible`,
  `matchingChromaticNum_eq_top_iff_not_isTauAdmissible`,
  `exists_min_isMatchingColoring_of_ne_top`, `exists_min_isMatchingColoring_of_isTauAdmissible`:
  the extended `τ`-matching chromatic number `χ_M(τ, H) : ℕ∞`, admissibility characterization,
  minimal-palette attainment, and color-usage positivity.

## Source correspondence

- Section 1 (`Frequency.tex`, lines 110–126):
  `IsSizeMatching`, `IsColorFreq`, `IsMatchingColoring`, `IsTauAdmissible`,
  `matchingChromaticNum`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2101_04701

open Hypergraph

section SizeMatching

/-- A hyperedge family `M : Set (Set V)` is an *`m`-matching* of `H` if `M` is a finite matching
of `H` of natural cardinality `m`. -/
@[expose] def IsSizeMatching {V : Type*} (H : Hypergraph V) (m : ℕ) (M : Set (Set V)) : Prop :=
  H.IsMatching M ∧ M.Finite ∧ M.ncard = m

lemma isSizeMatching_def {V : Type*} (H : Hypergraph V) (m : ℕ) (M : Set (Set V)) :
    IsSizeMatching H m M ↔ H.IsMatching M ∧ M.Finite ∧ M.ncard = m := Iff.rfl

@[simp, grind =]
theorem isSizeMatching_iff {V : Type*} {H : Hypergraph V} {m : ℕ} {M : Set (Set V)} :
    IsSizeMatching H m M ↔ H.IsMatching M ∧ M.Finite ∧ M.ncard = m := Iff.rfl

/-- The `0`-matchings of `H` are precisely `∅`. -/
theorem isSizeMatching_zero_iff {V : Type*} {H : Hypergraph V} {M : Set (Set V)} :
    IsSizeMatching H 0 M ↔ M = ∅ := by
  rw [isSizeMatching_iff]
  refine ⟨fun ⟨_, hfin, hcard⟩ ↦ (Set.ncard_eq_zero hfin).mp hcard, ?_⟩
  rintro rfl
  exact ⟨H.isMatching_empty, Set.finite_empty, Set.ncard_empty (Set V)⟩

/-- The hyperedges of `H.kneserHypergraph r` are precisely the `r`-matchings of `H`. -/
theorem mem_kneserHypergraph_edgeSet_iff_isSizeMatching {V : Type*} {H : Hypergraph V} {r : ℕ}
    {F : Set (Set V)} :
    F ∈ E(H.kneserHypergraph r) ↔ IsSizeMatching H r F := by
  rw [Hypergraph.mem_kneserHypergraph_edgeSet_iff, isSizeMatching_iff, isMatching_iff]
  tauto

end SizeMatching

section MatchingColoring

/-- A mapping `τ : C → ℕ` is an *`r`-color-frequency mapping* if `τ a < r` for every `a : C`. -/
@[expose] def IsColorFreq {C : Type*} (r : ℕ) (τ : C → ℕ) : Prop :=
  ∀ a : C, τ a < r

lemma isColorFreq_def {C : Type*} (r : ℕ) (τ : C → ℕ) :
    IsColorFreq r τ ↔ ∀ a : C, τ a < r := Iff.rfl

@[simp, grind =]
theorem isColorFreq_iff {C : Type*} {r : ℕ} {τ : C → ℕ} :
    IsColorFreq r τ ↔ ∀ a : C, τ a < r := Iff.rfl

/-- An *`(A, τ)`-matching coloring* of `H` is a hyperedge coloring `c : E(H) → C` taking values in
`A` such that for each `a ∈ A`, `H` has no `a`-monochromatic `(τ a + 1)`-matching. -/
@[expose] def IsMatchingColoring {V C : Type*} (H : Hypergraph V) (A : Set C) (τ : C → ℕ)
    (c : E(H) → C) : Prop :=
  (∀ e : E(H), c e ∈ A) ∧
    ∀ a ∈ A, ¬ ∃ M : Set (Set V), IsSizeMatching H (τ a + 1) M ∧
      ∀ (e : Set V) (he : e ∈ E(H)), e ∈ M → c ⟨e, he⟩ = a

lemma isMatchingColoring_def {V C : Type*} (H : Hypergraph V) (A : Set C) (τ : C → ℕ)
    (c : E(H) → C) :
    IsMatchingColoring H A τ c ↔
      (∀ e : E(H), c e ∈ A) ∧
        ∀ a ∈ A, ¬ ∃ M : Set (Set V), IsSizeMatching H (τ a + 1) M ∧
          ∀ (e : Set V) (he : e ∈ E(H)), e ∈ M → c ⟨e, he⟩ = a :=
  Iff.rfl

@[simp, grind =]
theorem isMatchingColoring_iff {V C : Type*} {H : Hypergraph V} {A : Set C} {τ : C → ℕ}
    {c : E(H) → C} :
    IsMatchingColoring H A τ c ↔
      (∀ e : E(H), c e ∈ A) ∧
        ∀ a ∈ A, ¬ ∃ M : Set (Set V), IsSizeMatching H (τ a + 1) M ∧
          ∀ (e : Set V) (he : e ∈ E(H)), e ∈ M → c ⟨e, he⟩ = a :=
  Iff.rfl

/-- Equivalent characterization of `(A, τ)`-matching colorings in terms of nonempty monochromatic
matchings: `c` takes values in `A` and every nonempty `a`-monochromatic matching `M` satisfies
`M.encard ≤ (τ a : ℕ∞)`. -/
theorem isMatchingColoring_iff_forall_nonempty_matching {V C : Type*} {H : Hypergraph V}
    {A : Set C} {τ : C → ℕ} {c : E(H) → C} :
    IsMatchingColoring H A τ c ↔
      (∀ e : E(H), c e ∈ A) ∧
        ∀ (a : C) (M : Set (Set V)), H.IsMatching M → M.Nonempty →
          (∀ (e : Set V) (he : e ∈ E(H)), e ∈ M → c ⟨e, he⟩ = a) →
          M.encard ≤ (τ a : ℕ∞) := by
  rw [isMatchingColoring_iff]
  refine and_congr_right fun hcA ↦ ⟨fun h a M hM hMne hmono ↦ ?_, fun h a _ ⟨M, hM, hmono⟩ ↦ ?_⟩
  · obtain ⟨e₀, he₀⟩ := hMne
    have he₀E : e₀ ∈ E(H) := hM.1 he₀
    have haA : a ∈ A := (hmono e₀ he₀E he₀) ▸ hcA ⟨e₀, he₀E⟩
    by_contra hlt
    have hgt : (τ a : ℕ∞) < M.encard := lt_of_not_ge hlt
    have hle_card : ∃ M' ⊆ M, M'.Finite ∧ M'.ncard = τ a + 1 := by
      rcases M.finite_or_infinite with hfin | hinf
      · have hnc : τ a < M.ncard := by
          rw [← hfin.cast_ncard_eq] at hgt
          exact Nat.cast_lt.mp hgt
        obtain ⟨M', hsub, hcard⟩ := Set.exists_subset_card_eq hnc
        exact ⟨M', hsub, hfin.subset hsub, hcard⟩
      · obtain ⟨F, hsub, hcard⟩ := hinf.exists_subset_card_eq (τ a + 1)
        exact ⟨(F : Set (Set V)), hsub, F.finite_toSet, by simpa using hcard⟩
    obtain ⟨M', hM'_sub, hM'_fin, hM'_card⟩ := hle_card
    exact h a haA ⟨M', ⟨hM.subset hM'_sub, hM'_fin, hM'_card⟩,
      fun e he heM' ↦ hmono e he (hM'_sub heM')⟩
  · have hMne : M.Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [hM.2.2]; exact Nat.succ_ne_zero _)
    have hle := h a M hM.1 hMne hmono
    rw [← hM.2.1.cast_ncard_eq, hM.2.2] at hle
    have hnat : τ a + 1 ≤ τ a := Nat.cast_le.mp hle
    omega

/-- A hypergraph `H` is *`τ`-admissible* if it admits an `(A, τ)`-matching coloring for some
finite palette `A : Finset C`. -/
@[expose] def IsTauAdmissible {V C : Type*} (τ : C → ℕ) (H : Hypergraph V) : Prop :=
  ∃ (A : Finset C) (c : E(H) → C), IsMatchingColoring H (A : Set C) τ c

lemma isTauAdmissible_def {V C : Type*} (τ : C → ℕ) (H : Hypergraph V) :
    IsTauAdmissible τ H ↔
      ∃ (A : Finset C) (c : E(H) → C), IsMatchingColoring H (A : Set C) τ c := Iff.rfl

theorem isTauAdmissible_iff {V C : Type*} {τ : C → ℕ} {H : Hypergraph V} :
    IsTauAdmissible τ H ↔
      ∃ (A : Finset C) (c : E(H) → C), IsMatchingColoring H (A : Set C) τ c := Iff.rfl

/-- `IsTauAdmissible τ H` holds if and only if there exists a finite set `A : Set C` admitting an
`(A, τ)`-matching coloring of `H`. -/
theorem isTauAdmissible_iff_exists_finite {V C : Type*} {τ : C → ℕ} {H : Hypergraph V} :
    IsTauAdmissible τ H ↔
      ∃ A : Set C, A.Finite ∧ ∃ c : E(H) → C, IsMatchingColoring H A τ c := by
  refine ⟨fun ⟨A, c, hc⟩ ↦ ⟨(A : Set C), A.finite_toSet, c, hc⟩, ?_⟩
  rintro ⟨A, hAfin, c, hc⟩
  refine ⟨hAfin.toFinset, c, ?_⟩
  rwa [Set.Finite.coe_toFinset]

/-- The *`τ`-matching chromatic number* `χ_M(τ, H) : ℕ∞` of `H`: the minimum cardinality of a
finite subset `A : Finset C` (`⊤` if none exists) for which `H` admits an `(A, τ)`-matching
coloring. -/
@[expose] noncomputable def matchingChromaticNum {V C : Type*} (τ : C → ℕ)
    (H : Hypergraph V) : ℕ∞ :=
  sInf ((fun A : Finset C ↦ (A.card : ℕ∞)) ''
    {A : Finset C | ∃ c : E(H) → C, IsMatchingColoring H (A : Set C) τ c})

lemma matchingChromaticNum_def {V C : Type*} (τ : C → ℕ) (H : Hypergraph V) :
    matchingChromaticNum τ H =
      sInf ((fun A : Finset C ↦ (A.card : ℕ∞)) ''
        {A : Finset C | ∃ c : E(H) → C, IsMatchingColoring H (A : Set C) τ c}) := rfl

/-- Any `(A, τ)`-matching coloring of `H` with finite palette `A : Finset C` witnesses
`matchingChromaticNum τ H ≤ A.card`. -/
theorem matchingChromaticNum_le_card {V C : Type*} {τ : C → ℕ} {H : Hypergraph V} {A : Finset C}
    {c : E(H) → C} (hc : IsMatchingColoring H (A : Set C) τ c) :
    matchingChromaticNum τ H ≤ (A.card : ℕ∞) :=
  sInf_le ⟨A, ⟨c, hc⟩, rfl⟩

/-- The `τ`-matching chromatic number `matchingChromaticNum τ H` equals `0` if and only if
`E(H) = ∅`. -/
theorem matchingChromaticNum_eq_zero_iff_edgeSet_eq_empty {V C : Type*} {τ : C → ℕ}
    {H : Hypergraph V} :
    matchingChromaticNum τ H = 0 ↔ E(H) = ∅ := by
  constructor
  · intro h0
    by_contra hne
    obtain ⟨e₀, he₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hge1 : (1 : ℕ∞) ≤ matchingChromaticNum τ H := by
      rw [matchingChromaticNum_def]
      refine le_sInf ?_
      rintro _ ⟨A, ⟨c, hc⟩, rfl⟩
      exact Nat.cast_le.mpr (Finset.card_pos.mpr ⟨c ⟨e₀, he₀⟩, hc.1 ⟨e₀, he₀⟩⟩)
    rw [h0] at hge1
    exact absurd hge1 (by decide)
  · intro hE
    refine nonpos_iff_eq_zero.mp ?_
    let c₀ : E(H) → C := fun ⟨_, he⟩ ↦ False.elim (by rw [hE] at he; exact he)
    have hc : IsMatchingColoring H ((∅ : Finset C) : Set C) τ c₀ := by
      rw [isMatchingColoring_iff]
      refine ⟨fun ⟨_, he⟩ ↦ ?_, fun _ ha ↦ False.elim (by simp at ha)⟩
      rw [hE] at he
      exact he.elim
    simpa using matchingChromaticNum_le_card hc

/-- `matchingChromaticNum τ H ≠ ⊤` if and only if `H` is `τ`-admissible. -/
theorem matchingChromaticNum_ne_top_iff_isTauAdmissible {V C : Type*} {τ : C → ℕ}
    {H : Hypergraph V} :
    matchingChromaticNum τ H ≠ ⊤ ↔ IsTauAdmissible τ H := by
  constructor
  · intro hne
    by_contra hnot
    have hemp : {A : Finset C | ∃ c : E(H) → C, IsMatchingColoring H (A : Set C) τ c} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun A ⟨c, hc⟩ ↦ hnot ⟨A, c, hc⟩
    have htop : matchingChromaticNum τ H = ⊤ := by
      rw [matchingChromaticNum_def, hemp, Set.image_empty, sInf_empty]
    exact hne htop
  · rintro ⟨A, c, hc⟩
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top A.card) (matchingChromaticNum_le_card hc)

/-- `matchingChromaticNum τ H = ⊤` if and only if `H` is not `τ`-admissible. -/
theorem matchingChromaticNum_eq_top_iff_not_isTauAdmissible {V C : Type*} {τ : C → ℕ}
    {H : Hypergraph V} :
    matchingChromaticNum τ H = ⊤ ↔ ¬ IsTauAdmissible τ H :=
  not_ne_iff.symm.trans (not_congr matchingChromaticNum_ne_top_iff_isTauAdmissible)

/-- **Attainment and color-usage positivity for finite `matchingChromaticNum`.** Whenever
`matchingChromaticNum τ H = (t : ℕ∞)`, there exist `A : Finset C` of cardinality `t` and an
`(A, τ)`-matching coloring `c` of `H` such that every color `a ∈ A` appears on at least one
hyperedge `e ∈ E(H)` and hence satisfies `1 ≤ τ a`. -/
theorem exists_min_isMatchingColoring_of_ne_top {V C : Type*} {τ : C → ℕ} {H : Hypergraph V}
    {t : ℕ} (ht : matchingChromaticNum τ H = (t : ℕ∞)) :
    ∃ (A : Finset C) (c : E(H) → C),
      A.card = t ∧ IsMatchingColoring H (A : Set C) τ c ∧
        ∀ a ∈ A, (∃ (e : Set V) (he : e ∈ E(H)), c ⟨e, he⟩ = a) ∧ 1 ≤ τ a := by
  classical
  let S : Set (Finset C) :=
    {A : Finset C | ∃ c : E(H) → C, IsMatchingColoring H (A : Set C) τ c}
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have htop : matchingChromaticNum τ H = ⊤ := by
      rw [matchingChromaticNum_def]
      change sInf ((fun A : Finset C ↦ (A.card : ℕ∞)) '' S) = ⊤
      rw [hemp, Set.image_empty, sInf_empty]
    exact ENat.natCast_ne_top t (ht.symm.trans htop)
  let k₀ : ℕ := sInf (Finset.card '' S)
  obtain ⟨A, ⟨c, hc⟩, hAcard⟩ := Nat.sInf_mem (hSne.image Finset.card)
  have hle_t : (k₀ : ℕ∞) ≤ (t : ℕ∞) := by
    rw [← ht, matchingChromaticNum_def]
    refine le_sInf ?_
    rintro _ ⟨B, hB, rfl⟩
    exact Nat.cast_le.mpr (Nat.sInf_le ⟨B, hB, rfl⟩)
  have ht_le : (t : ℕ∞) ≤ (k₀ : ℕ∞) := by
    dsimp only [k₀]
    rw [← ht, ← hAcard]
    exact matchingChromaticNum_le_card hc
  have hcard_t : A.card = t := hAcard.trans (Nat.cast_injective (le_antisymm hle_t ht_le))
  refine ⟨A, c, hcard_t, hc, fun a ha ↦ ?_⟩
  have hused : ∃ (e : Set V) (he : e ∈ E(H)), c ⟨e, he⟩ = a := by
    by_contra hunused
    push Not at hunused
    let A' : Finset C := A.erase a
    have hc' : IsMatchingColoring H (A' : Set C) τ c := by
      rw [isMatchingColoring_iff] at hc ⊢
      exact ⟨fun e ↦ Finset.mem_erase.mpr ⟨hunused e.1 e.2, hc.1 e⟩,
        fun b hb ↦ hc.2 b (Finset.erase_subset a A hb)⟩
    have hlt : A'.card < t := hcard_t ▸ Finset.card_erase_lt_of_mem ha
    have hle' : (t : ℕ∞) ≤ (A'.card : ℕ∞) := ht ▸ matchingChromaticNum_le_card hc'
    exact not_lt_of_ge (Nat.cast_le.mp hle') hlt
  refine ⟨hused, ?_⟩
  obtain ⟨e₀, he₀, hce₀⟩ := hused
  by_contra hτ0
  have hτ_eq : τ a = 0 := by omega
  have hsing : IsSizeMatching H (τ a + 1) {e₀} := by
    rw [isSizeMatching_iff, isMatching_iff, hτ_eq]
    exact ⟨⟨Set.singleton_subset_iff.mpr he₀, Set.pairwise_singleton e₀ Disjoint⟩,
      Set.finite_singleton e₀, Set.ncard_singleton e₀⟩
  exact (isMatchingColoring_iff.mp hc).2 a ha ⟨{e₀}, hsing, fun e _ heM ↦ by
    have : e = e₀ := Set.mem_singleton_iff.mp heM
    subst this
    exact hce₀⟩

/-- **Attainment for `τ`-admissible hypergraphs.** Whenever `IsTauAdmissible τ H`, there exist a
finite palette `A : Finset C` and an `(A, τ)`-matching coloring `c` achieving
`matchingChromaticNum τ H` such that every color `a ∈ A` is used and satisfies `1 ≤ τ a`. -/
theorem exists_min_isMatchingColoring_of_isTauAdmissible {V C : Type*} {τ : C → ℕ}
    {H : Hypergraph V} (h : IsTauAdmissible τ H) :
    ∃ (A : Finset C) (c : E(H) → C),
      (A.card : ℕ∞) = matchingChromaticNum τ H ∧
        IsMatchingColoring H (A : Set C) τ c ∧
        ∀ a ∈ A, (∃ (e : Set V) (he : e ∈ E(H)), c ⟨e, he⟩ = a) ∧ 1 ≤ τ a := by
  have hne : matchingChromaticNum τ H ≠ ⊤ :=
    matchingChromaticNum_ne_top_iff_isTauAdmissible.mpr h
  obtain ⟨A, c, hcard, hc, hused⟩ :=
    exists_min_isMatchingColoring_of_ne_top (ENat.natCast_toNat hne).symm
  exact ⟨A, c, by rw [hcard, ENat.natCast_toNat hne], hc, hused⟩

end MatchingColoring

end Papers.arxiv_2101_04701

end
