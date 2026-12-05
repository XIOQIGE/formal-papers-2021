module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Eßmann, Tobias Nipkow, Simon
   Robillard, Ujkan Sulejmani, "Verified Approximation Algorithms", arXiv:2104.13851,
   https://arxiv.org/abs/2104.13851. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13851.Hoare
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 8: Bin Packing (`3/2`-Approximation)

This module formalizes Section 8 (*Bin Packing*) of *Verified Approximation Algorithms*
(`arXiv:2104.13851`, `main.tex:1675-1860`), verifying the linear-time `3/2`-approximation
algorithm of Berghammer and Reuter for bin packing, including the strengthened
functional-correctness invariant `inv₁` and full `inv₂`/`inv₃` chain.

## Main definitions

* `Papers.arxiv_2104_13851.BinPacking.binWeight` : total weight `W B = ∑ᶠ u ∈ B, w u`.
* `Papers.arxiv_2104_13851.BinPacking.IsPartitionOn` : set partition predicate `partition_on`.
* `Papers.arxiv_2104_13851.BinPacking.IsBinPacking` : valid bin packing `bp P`.
* `Papers.arxiv_2104_13851.BinPacking.wrapBin` : non-empty bin singleton `⟦B⟧`.
* `Papers.arxiv_2104_13851.BinPacking.fullPacking` : assembled bin packing from state.
* `Papers.arxiv_2104_13851.BinPacking.BijExists` : overflow bijection witness `bij_exists`.
* `Papers.arxiv_2104_13851.BinPacking.Inv1`, `Inv2`, `Inv3` : loop invariants `inv₁`–`inv₃`.
* `Papers.arxiv_2104_13851.BinPacking.bpProg` : Berghammer–Reuter bin-packing `WHILE` program.

## Main results

* `Papers.arxiv_2104_13851.BinPacking.inv1_case1`, `inv1_case2`, `inv1_case3` : preservation
  of `inv₁` in all three placement cases (`main.tex:1718-1783`).
* `Papers.arxiv_2104_13851.BinPacking.weak_inv1_not_preserved` : counterexample showing that
  the un-strengthened invariant from Berghammer–Reuter is not preserved (`main.tex:1739-1744`).
* `Papers.arxiv_2104_13851.BinPacking.large_card_le_bins` (`lem:L_lower_bound_card`,
  `main.tex:1786-1791`).
* `Papers.arxiv_2104_13851.BinPacking.large_bins_card_le_bins` (`lem:L_bins_lower_bound_card`,
  `main.tex:1800-1806`).
* `Papers.arxiv_2104_13851.BinPacking.sum_weight_le_cap_mul_bins` (`lem:sum_lower_bound_card`,
  `main.tex:1809-1813`).
* `Papers.arxiv_2104_13851.BinPacking.p1_card_add_one_le_bins` (`lem:P1_lower_bound_card`,
  `main.tex:1821-1827`).
* `Papers.arxiv_2104_13851.BinPacking.two_mul_p2_card_le_p1_add_one` (`main.tex:1848-1850`).
* `Papers.arxiv_2104_13851.BinPacking.approx_of_inv2` (Lemma at `main.tex:1853-1856`).
* `Papers.arxiv_2104_13851.BinPacking.bp_hoare`, `bp_terminates`, `bp_total` : partial
  correctness (framed Hoare triple at `main.tex:1700-1715`), termination, and total correctness.
-/

public section

namespace Papers.arxiv_2104_13851.BinPacking

open Papers.arxiv_2104_13851.Hoare

universe u

/-- Total weight `W(B) = ∑_{u ∈ B} w(u)` of a bin `B` (`main.tex:1681`). -/
noncomputable def binWeight {α : Type u} (w : α → ℝ) (B : Set α) : ℝ :=
  ∑ᶠ u ∈ B, w u

/-- Set partition predicate `partition_on U P` matching Isabelle/HOL (`main.tex:1689-1690`):
`P` is a pairwise-disjoint collection of nonempty subsets whose union is `U`. -/
def IsPartitionOn {α : Type u} (U : Set α) (P : Set (Set α)) : Prop :=
  ⋃₀ P = U ∧ P.PairwiseDisjoint id ∧ ∅ ∉ P

/-- A valid bin packing of `U` with weights `w` and capacity `c` (`bp P` in
`main.tex:1686-1687`). -/
def IsBinPacking {α : Type u} (U : Set α) (w : α → ℝ) (c : ℕ) (P : Set (Set α)) : Prop :=
  IsPartitionOn U P ∧ ∀ B ∈ P, binWeight w B ≤ (c : ℝ)

/-- Non-empty bin wrapper `⟦B⟧ = if B = ∅ then ∅ else {B}` (`main.tex:1696-1697`). -/
noncomputable def wrapBin {α : Type u} (B : Set α) : Set (Set α) :=
  @ite _ (B = ∅) (Classical.propDecidable _) ∅ {B}

/-- Full packing constructed from partial solutions `P₁`, `P₂`, active bins `B₁`, `B₂`, and
remaining unassigned objects `V` (`main.tex:1699`). -/
noncomputable def fullPacking {α : Type u} (P₁ P₂ : Set (Set α))
    (B₁ B₂ V : Set α) : Set (Set α) :=
  P₁ ∪ wrapBin B₁ ∪ P₂ ∪ wrapBin B₂ ∪ (fun v ↦ {v}) '' V

/-- Overflow-bijection predicate `bij_exists P V` (`main.tex:1817-1818`). -/
def BijExists {α : Type u} (w : α → ℝ) (c : ℕ) (P : Set (Set α)) (V : Set α) : Prop :=
  ∃ f : Set α → α, Set.BijOn f P V ∧ ∀ B ∈ P, (c : ℝ) < binWeight w B + w (f B)

/-- Strengthened functional-correctness loop invariant `inv₁` (`main.tex:1747-1753`). -/
def Inv1 {α : Type u} (U : Set α) (w : α → ℝ) (c : ℕ)
    (P₁ P₂ : Set (Set α)) (B₁ B₂ V : Set α) : Prop :=
  IsBinPacking U w c (fullPacking P₁ P₂ B₁ B₂ V) ∧
  ⋃₀ (P₁ ∪ wrapBin B₁ ∪ P₂ ∪ wrapBin B₂) = U \ V ∧
  B₁ ∉ P₁ ∪ P₂ ∪ wrapBin B₂ ∧
  B₂ ∉ P₁ ∪ wrapBin B₁ ∪ P₂ ∧
  (P₁ ∪ wrapBin B₁) ∩ (P₂ ∪ wrapBin B₂) = ∅

/-- Approximation-ratio loop invariant `inv₂` (`main.tex:1840-1843`). -/
def Inv2 {α : Type u} (U : Set α) (w : α → ℝ) (c : ℕ) (L : Set α)
    (P₁ P₂ : Set (Set α)) (B₁ B₂ V : Set α) : Prop :=
  Inv1 U w c P₁ P₂ B₁ B₂ V ∧
  ((V ∩ L).Nonempty → ∀ B ∈ P₁ ∪ wrapBin B₁, (B ∩ L).Nonempty) ∧
  BijExists w c P₁ (⋃₀ (P₂ ∪ wrapBin B₂)) ∧
  2 * P₂.ncard ≤ (⋃₀ P₂).ncard

/-- Inductive loop invariant `inv₃` adding `B₂ ⊆ S` (`main.tex:1844`). -/
def Inv3 {α : Type u} (U : Set α) (w : α → ℝ) (c : ℕ) (S L : Set α)
    (P₁ P₂ : Set (Set α)) (B₁ B₂ V : Set α) : Prop :=
  Inv2 U w c L P₁ P₂ B₁ B₂ V ∧ B₂ ⊆ S

private lemma wrapBin_empty {α : Type u} : wrapBin (∅ : Set α) = ∅ := by
  unfold wrapBin
  simp

private lemma wrapBin_of_ne_empty {α : Type u} {B : Set α} (h : B ≠ ∅) :
    wrapBin B = {B} := by
  unfold wrapBin
  simp [h]

private lemma mem_wrapBin_iff {α : Type u} {B X : Set α} :
    X ∈ wrapBin B ↔ B ≠ ∅ ∧ X = B := by
  by_cases h : B = ∅
  · subst h; simp [wrapBin_empty]
  · simp [wrapBin_of_ne_empty h, h]

private lemma sUnion_wrapBin {α : Type u} (B : Set α) : ⋃₀ wrapBin B = B := by
  by_cases h : B = ∅
  · subst h; simp [wrapBin_empty]
  · simp [wrapBin_of_ne_empty h]

private lemma finite_of_isPartitionOn {α : Type u} {U : Set α} {P : Set (Set α)}
    (hU_fin : U.Finite) (hP : IsPartitionOn U P) :
    P.Finite ∧ ∀ B ∈ P, B.Finite := by
  have hsub : P ⊆ Set.powerset U := by
    intro B hBP
    rw [Set.mem_powerset_iff, ← hP.1]
    exact Set.subset_sUnion_of_mem hBP
  exact ⟨hU_fin.powerset.subset hsub, fun B hBP ↦ hU_fin.subset (hsub hBP)⟩

private lemma not_mem_of_inv1 {α : Type u} {U : Set α} {w : α → ℝ} {c : ℕ}
    {P₁ P₂ : Set (Set α)} {B₁ B₂ V : Set α} {u : α}
    (hinv : Inv1 U w c P₁ P₂ B₁ B₂ V) (hu : u ∈ V) :
    ∀ B ∈ P₁ ∪ wrapBin B₁ ∪ P₂ ∪ wrapBin B₂, u ∉ B := by
  intro B hB huB
  have huU : u ∈ U \ V := hinv.2.1 ▸ Set.mem_sUnion.mpr ⟨B, hB, huB⟩
  exact huU.2 hu

private lemma mem_U_of_mem_V {α : Type u} {U : Set α} {w : α → ℝ} {c : ℕ}
    {P₁ P₂ : Set (Set α)} {B₁ B₂ V : Set α} {u : α}
    (hinv : Inv1 U w c P₁ P₂ B₁ B₂ V) (hu : u ∈ V) : u ∈ U := by
  rw [← hinv.1.1.1]
  exact Set.mem_sUnion.mpr ⟨{u}, Or.inr ⟨u, hu, rfl⟩, rfl⟩

private lemma u_not_mem_B1 {α : Type u} {U : Set α} {w : α → ℝ} {c : ℕ}
    {P₁ P₂ : Set (Set α)} {B₁ B₂ V : Set α} {u : α}
    (hinv : Inv1 U w c P₁ P₂ B₁ B₂ V) (hu : u ∈ V) : u ∉ B₁ := by
  intro huB₁
  have hB₁_ne : B₁ ≠ ∅ := fun h ↦ by subst h; exact huB₁
  exact not_mem_of_inv1 hinv hu B₁ (Or.inl (Or.inl (Or.inr (mem_wrapBin_iff.mpr ⟨hB₁_ne, rfl⟩))))
    huB₁

private lemma u_not_mem_B2 {α : Type u} {U : Set α} {w : α → ℝ} {c : ℕ}
    {P₁ P₂ : Set (Set α)} {B₁ B₂ V : Set α} {u : α}
    (hinv : Inv1 U w c P₁ P₂ B₁ B₂ V) (hu : u ∈ V) : u ∉ B₂ := by
  intro huB₂
  have hB₂_ne : B₂ ≠ ∅ := fun h ↦ by subst h; exact huB₂
  exact not_mem_of_inv1 hinv hu B₂ (Or.inr (mem_wrapBin_iff.mpr ⟨hB₂_ne, rfl⟩)) huB₂

private lemma finite_B1_of_inv1 {α : Type u} {U : Set α} {w : α → ℝ} {c : ℕ}
    {P₁ P₂ : Set (Set α)} {B₁ B₂ V : Set α}
    (hU_fin : U.Finite) (hinv : Inv1 U w c P₁ P₂ B₁ B₂ V) : B₁.Finite := by
  have hsub : B₁ ⊆ U := by
    rw [← hinv.1.1.1]
    intro x hx
    have hne : B₁ ≠ ∅ := fun h ↦ by subst h; exact hx
    exact Set.mem_sUnion.mpr
      ⟨B₁, Or.inl (Or.inl (Or.inl (Or.inr (mem_wrapBin_iff.mpr ⟨hne, rfl⟩)))), hx⟩
  exact hU_fin.subset hsub

private lemma finite_B2_of_inv1 {α : Type u} {U : Set α} {w : α → ℝ} {c : ℕ}
    {P₁ P₂ : Set (Set α)} {B₁ B₂ V : Set α}
    (hU_fin : U.Finite) (hinv : Inv1 U w c P₁ P₂ B₁ B₂ V) : B₂.Finite := by
  have hsub : B₂ ⊆ U := by
    rw [← hinv.1.1.1]
    intro x hx
    have hne : B₂ ≠ ∅ := fun h ↦ by subst h; exact hx
    exact Set.mem_sUnion.mpr ⟨B₂, Or.inl (Or.inr (mem_wrapBin_iff.mpr ⟨hne, rfl⟩)), hx⟩
  exact hU_fin.subset hsub

private lemma binWeight_union_singleton {α : Type u} {w : α → ℝ} {B : Set α} {u : α}
    (hfin : B.Finite) (hu : u ∉ B) :
    binWeight w (B ∪ {u}) = binWeight w B + w u := by
  unfold binWeight
  rw [Set.union_singleton, finsum_mem_insert w hu hfin, add_comm]

/-- Preservation of `Inv1` in Case 1: object `u ∈ V` fits into `B₁` (`main.tex:1718-1723`). -/
theorem inv1_case1 {α : Type u} {U : Set α} {w : α → ℝ} {c : ℕ}
    {P₁ P₂ : Set (Set α)} {B₁ B₂ V : Set α} {u : α}
    (hU_fin : U.Finite) (hinv : Inv1 U w c P₁ P₂ B₁ B₂ V) (hu : u ∈ V)
    (hfit : binWeight w B₁ + w u ≤ (c : ℝ)) :
    Inv1 U w c P₁ P₂ (B₁ ∪ {u}) B₂ (V \ {u}) := by
  have hnot_in := not_mem_of_inv1 hinv hu
  have huU : u ∈ U := mem_U_of_mem_V hinv hu
  have huB₁ : u ∉ B₁ := u_not_mem_B1 hinv hu
  have hB₁_fin : B₁.Finite := finite_B1_of_inv1 hU_fin hinv
  have hne_new : B₁ ∪ {u} ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨u, Or.inr rfl⟩
  have hbp := hinv.1
  have hpart := hbp.1
  have hpart_disj := hpart.2.1
  have hnot_empty := hpart.2.2
  have hB₁_not_other := hinv.2.2.1
  have hB₂_not_other := hinv.2.2.2.1
  have hP12_disj := hinv.2.2.2.2
  have hnew_not_old : ∀ X ∈ P₁ ∪ P₂ ∪ wrapBin B₂, X ≠ B₁ ∪ {u} := by
    intro X hX heq
    have huX : u ∈ X := heq ▸ Or.inr rfl
    rcases hX with (hXP₁ | hXP₂) | hXB₂
    · exact hnot_in X (Or.inl (Or.inl (Or.inl hXP₁))) huX
    · exact hnot_in X (Or.inl (Or.inr hXP₂)) huX
    · exact hnot_in X (Or.inr hXB₂) huX
  have hnew_disj_old : ∀ X ∈ P₁ ∪ P₂ ∪ wrapBin B₂ ∪ (fun v ↦ {v}) '' (V \ {u}),
      Disjoint (B₁ ∪ {u}) X := by
    intro X hX
    rw [Set.disjoint_left]
    intro x hx hxX
    rcases hx with hxB₁ | hxu
    · have hB₁_ne : B₁ ≠ ∅ := fun h ↦ by subst h; exact hxB₁
      have hB₁_mem : B₁ ∈ fullPacking P₁ P₂ B₁ B₂ V :=
        Or.inl (Or.inl (Or.inl (Or.inr (mem_wrapBin_iff.mpr ⟨hB₁_ne, rfl⟩))))
      rcases hX with ((hXP₁ | hXP₂) | hXB₂) | ⟨v, hv, rfl⟩
      · have hne : B₁ ≠ X := fun h ↦ hB₁_not_other (Or.inl (Or.inl (h ▸ hXP₁)))
        exact Set.disjoint_left.mp
          (hpart_disj hB₁_mem (Or.inl (Or.inl (Or.inl (Or.inl hXP₁)))) hne) hxB₁ hxX
      · have hne : B₁ ≠ X := fun h ↦ hB₁_not_other (Or.inl (Or.inr (h ▸ hXP₂)))
        exact Set.disjoint_left.mp
          (hpart_disj hB₁_mem (Or.inl (Or.inl (Or.inr hXP₂))) hne) hxB₁ hxX
      · have hne : B₁ ≠ X := fun h ↦ hB₁_not_other (Or.inr (h ▸ hXB₂))
        exact Set.disjoint_left.mp (hpart_disj hB₁_mem (Or.inl (Or.inr hXB₂)) hne) hxB₁ hxX
      · have hvV : v ∈ V := hv.1
        have hxv : x = v := Set.mem_singleton_iff.mp hxX
        exact not_mem_of_inv1 hinv hvV B₁
          (Or.inl (Or.inl (Or.inr (mem_wrapBin_iff.mpr ⟨hB₁_ne, rfl⟩)))) (hxv ▸ hxB₁)
    · rw [Set.mem_singleton_iff.mp hxu] at hxX
      rcases hX with ((hXP₁ | hXP₂) | hXB₂) | ⟨v, hv, rfl⟩
      · exact hnot_in X (Or.inl (Or.inl (Or.inl hXP₁))) hxX
      · exact hnot_in X (Or.inl (Or.inr hXP₂)) hxX
      · exact hnot_in X (Or.inr hXB₂) hxX
      · exact hv.2 (Set.mem_singleton_iff.mp hxX).symm
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
  · -- Union of fullPacking equals U.
    ext x
    simp only [fullPacking, Set.sUnion_union, sUnion_wrapBin, Set.sUnion_image,
      Set.mem_union, Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff]
    have hU : x ∈ U ↔ x ∈ ⋃₀ (fullPacking P₁ P₂ B₁ B₂ V) := by rw [hpart.1]
    rw [hU]
    simp only [fullPacking, Set.sUnion_union, sUnion_wrapBin, Set.sUnion_image,
      Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff]
    constructor
    · rintro ((((h1 | (h2 | hxu)) | h3) | h4) | ⟨v, hv, hxv⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
      · exact Or.inr ⟨u, hu, hxu⟩
      · exact Or.inl (Or.inl (Or.inr h3))
      · exact Or.inl (Or.inr h4)
      · exact Or.inr ⟨v, hv.1, hxv⟩
    · rintro ((((h1 | h2) | h3) | h4) | ⟨v, hv, hxv⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h2))))
      · exact Or.inl (Or.inl (Or.inr h3))
      · exact Or.inl (Or.inr h4)
      · by_cases hvu : v = u
        · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (hxv.trans hvu)))))
        · exact Or.inr ⟨v, ⟨hv, hvu⟩, hxv⟩
  · -- Pairwise disjointness.
    intro X hX Y hY hXY
    have hmem_case : ∀ Z ∈ fullPacking P₁ P₂ (B₁ ∪ {u}) B₂ (V \ {u}),
        Z = B₁ ∪ {u} ∨ (Z ∈ P₁ ∪ P₂ ∪ wrapBin B₂ ∪ (fun v ↦ {v}) '' (V \ {u}) ∧
          Z ∈ fullPacking P₁ P₂ B₁ B₂ V) := by
      intro Z hZ
      rcases hZ with (((hZP₁ | hZB₁) | hZP₂) | hZB₂) | ⟨v, hv, rfl⟩
      · exact Or.inr ⟨Or.inl (Or.inl (Or.inl hZP₁)), Or.inl (Or.inl (Or.inl (Or.inl hZP₁)))⟩
      · exact Or.inl (mem_wrapBin_iff.mp hZB₁).2
      · exact Or.inr ⟨Or.inl (Or.inl (Or.inr hZP₂)), Or.inl (Or.inl (Or.inr hZP₂))⟩
      · exact Or.inr ⟨Or.inl (Or.inr hZB₂), Or.inl (Or.inr hZB₂)⟩
      · exact Or.inr ⟨Or.inr ⟨v, hv, rfl⟩, Or.inr ⟨v, hv.1, rfl⟩⟩
    rcases hmem_case X hX with rfl | ⟨hXother, hXold⟩ <;>
      rcases hmem_case Y hY with rfl | ⟨hYother, hYold⟩
    · exact (hXY rfl).elim
    · exact hnew_disj_old Y hYother
    · exact (hnew_disj_old X hXother).symm
    · exact hpart_disj hXold hYold hXY
  · -- Empty set not in fullPacking.
    intro hempty
    rcases hempty with (((h1 | h2) | h3) | h4) | ⟨v, _, hv⟩
    · exact hnot_empty (Or.inl (Or.inl (Or.inl (Or.inl h1))))
    · exact hne_new (mem_wrapBin_iff.mp h2).2.symm
    · exact hnot_empty (Or.inl (Or.inl (Or.inr h3)))
    · exact hnot_empty (Or.inl (Or.inr h4))
    · exact Set.singleton_ne_empty v hv
  · -- Bin weight bound.
    intro B hB
    rcases hB with (((h1 | h2) | h3) | h4) | ⟨v, hv, rfl⟩
    · exact hbp.2 B (Or.inl (Or.inl (Or.inl (Or.inl h1))))
    · rw [(mem_wrapBin_iff.mp h2).2, binWeight_union_singleton hB₁_fin huB₁]
      exact hfit
    · exact hbp.2 B (Or.inl (Or.inl (Or.inr h3)))
    · exact hbp.2 B (Or.inl (Or.inr h4))
    · exact hbp.2 {v} (Or.inr ⟨v, hv.1, rfl⟩)
  · -- Union of assigned bins equals `U \ (V \ {u})`.
    have hEq : ⋃₀ (P₁ ∪ wrapBin (B₁ ∪ {u}) ∪ P₂ ∪ wrapBin B₂) =
        ⋃₀ (P₁ ∪ wrapBin B₁ ∪ P₂ ∪ wrapBin B₂) ∪ {u} := by
      simp only [Set.sUnion_union, sUnion_wrapBin]
      ext x
      simp only [Set.mem_union, Set.mem_singleton_iff]
      tauto
    rw [hEq, hinv.2.1]
    ext x
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨hxU, hxV⟩ | rfl)
      · exact ⟨hxU, fun h ↦ hxV h.1⟩
      · exact ⟨huU, fun h ↦ h.2 rfl⟩
    · rintro ⟨hxU, hnot⟩
      by_cases hxu : x = u
      · exact Or.inr hxu
      · exact Or.inl ⟨hxU, fun hxV ↦ hnot ⟨hxV, hxu⟩⟩
  · -- `B₁ ∪ {u} ∉ P₁ ∪ P₂ ∪ wrapBin B₂`.
    intro hmem
    exact hnew_not_old (B₁ ∪ {u}) hmem rfl
  · -- `B₂ ∉ P₁ ∪ wrapBin (B₁ ∪ {u}) ∪ P₂`.
    intro hmem
    rcases hmem with (h1 | h2) | h3
    · exact hB₂_not_other (Or.inl (Or.inl h1))
    · have heq : B₂ = B₁ ∪ {u} := (mem_wrapBin_iff.mp h2).2
      exact u_not_mem_B2 hinv hu (heq ▸ Or.inr rfl)
    · exact hB₂_not_other (Or.inr h3)
  · -- `(P₁ ∪ wrapBin (B₁ ∪ {u})) ∩ (P₂ ∪ wrapBin B₂) = ∅`.
    ext X
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_empty_iff_false, iff_false, not_and]
    rintro (h1 | h2) hR
    · have : X ∈ (P₁ ∪ wrapBin B₁) ∩ (P₂ ∪ wrapBin B₂) := ⟨Or.inl h1, hR⟩
      rw [hP12_disj] at this
      exact this
    · have heq : X = B₁ ∪ {u} := (mem_wrapBin_iff.mp h2).2
      rcases hR with hR1 | hR2
      · exact hnew_not_old X (Or.inl (Or.inr hR1)) heq
      · exact hnew_not_old X (Or.inr hR2) heq

/-- Preservation of `Inv1` in Case 2: `B₁` is closed into `P₁` and `u ∈ V` fits into `B₂`
(`main.tex:1724-1729`). -/
theorem inv1_case2 {α : Type u} {U : Set α} {w : α → ℝ} {c : ℕ}
    {P₁ P₂ : Set (Set α)} {B₁ B₂ V : Set α} {u : α}
    (hU_fin : U.Finite) (hinv : Inv1 U w c P₁ P₂ B₁ B₂ V) (hu : u ∈ V)
    (hfit : binWeight w B₂ + w u ≤ (c : ℝ)) :
    Inv1 U w c (P₁ ∪ wrapBin B₁) P₂ ∅ (B₂ ∪ {u}) (V \ {u}) := by
  have hnot_in := not_mem_of_inv1 hinv hu
  have huU : u ∈ U := mem_U_of_mem_V hinv hu
  have huB₂ : u ∉ B₂ := u_not_mem_B2 hinv hu
  have hB₂_fin : B₂.Finite := finite_B2_of_inv1 hU_fin hinv
  have hne_new : B₂ ∪ {u} ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨u, Or.inr rfl⟩
  have hbp := hinv.1
  have hpart := hbp.1
  have hpart_disj := hpart.2.1
  have hnot_empty := hpart.2.2
  have hB₂_not_other := hinv.2.2.2.1
  have hP12_disj := hinv.2.2.2.2
  have hnew_not_old : ∀ X ∈ (P₁ ∪ wrapBin B₁) ∪ P₂, X ≠ B₂ ∪ {u} := by
    intro X hX heq
    have huX : u ∈ X := heq ▸ Or.inr rfl
    rcases hX with (h1 | h2) | h3
    · exact hnot_in X (Or.inl (Or.inl (Or.inl h1))) huX
    · exact hnot_in X (Or.inl (Or.inl (Or.inr h2))) huX
    · exact hnot_in X (Or.inl (Or.inr h3)) huX
  have hnew_disj_old : ∀ X ∈ (P₁ ∪ wrapBin B₁) ∪ P₂ ∪ (fun v ↦ {v}) '' (V \ {u}),
      Disjoint (B₂ ∪ {u}) X := by
    intro X hX
    rw [Set.disjoint_left]
    intro x hx hxX
    rcases hx with hxB₂ | hxu
    · have hB₂_ne : B₂ ≠ ∅ := fun h ↦ by subst h; exact hxB₂
      have hB₂_mem : B₂ ∈ fullPacking P₁ P₂ B₁ B₂ V :=
        Or.inl (Or.inr (mem_wrapBin_iff.mpr ⟨hB₂_ne, rfl⟩))
      rcases hX with ((h1 | h2) | h3) | ⟨v, hv, rfl⟩
      · have hne : B₂ ≠ X := fun h ↦ hB₂_not_other (Or.inl (Or.inl (h ▸ h1)))
        exact Set.disjoint_left.mp
          (hpart_disj hB₂_mem (Or.inl (Or.inl (Or.inl (Or.inl h1)))) hne) hxB₂ hxX
      · have hne : B₂ ≠ X := fun h ↦ hB₂_not_other (Or.inl (Or.inr (h ▸ h2)))
        exact Set.disjoint_left.mp
          (hpart_disj hB₂_mem (Or.inl (Or.inl (Or.inl (Or.inr h2)))) hne) hxB₂ hxX
      · have hne : B₂ ≠ X := fun h ↦ hB₂_not_other (Or.inr (h ▸ h3))
        exact Set.disjoint_left.mp
          (hpart_disj hB₂_mem (Or.inl (Or.inl (Or.inr h3))) hne) hxB₂ hxX
      · have hxv : x = v := Set.mem_singleton_iff.mp hxX
        exact not_mem_of_inv1 hinv hv.1 B₂
          (Or.inr (mem_wrapBin_iff.mpr ⟨hB₂_ne, rfl⟩)) (hxv ▸ hxB₂)
    · rw [Set.mem_singleton_iff.mp hxu] at hxX
      rcases hX with ((h1 | h2) | h3) | ⟨v, hv, rfl⟩
      · exact hnot_in X (Or.inl (Or.inl (Or.inl h1))) hxX
      · exact hnot_in X (Or.inl (Or.inl (Or.inr h2))) hxX
      · exact hnot_in X (Or.inl (Or.inr h3)) hxX
      · exact hv.2 (Set.mem_singleton_iff.mp hxX).symm
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
  · -- Union of fullPacking equals U.
    ext x
    simp only [fullPacking, wrapBin_empty, Set.union_empty, Set.sUnion_union, sUnion_wrapBin,
      Set.sUnion_image, Set.mem_union, Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff]
    have hU : x ∈ U ↔ x ∈ ⋃₀ (fullPacking P₁ P₂ B₁ B₂ V) := by rw [hpart.1]
    rw [hU]
    simp only [fullPacking, Set.sUnion_union, sUnion_wrapBin, Set.sUnion_image,
      Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff]
    constructor
    · rintro ((((h1 | h2) | h3) | (h4 | hxu)) | ⟨v, hv, hxv⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
      · exact Or.inl (Or.inl (Or.inr h3))
      · exact Or.inl (Or.inr h4)
      · exact Or.inr ⟨u, hu, hxu⟩
      · exact Or.inr ⟨v, hv.1, hxv⟩
    · rintro ((((h1 | h2) | h3) | h4) | ⟨v, hv, hxv⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
      · exact Or.inl (Or.inl (Or.inr h3))
      · exact Or.inl (Or.inr (Or.inl h4))
      · by_cases hvu : v = u
        · exact Or.inl (Or.inr (Or.inr (hxv.trans hvu)))
        · exact Or.inr ⟨v, ⟨hv, hvu⟩, hxv⟩
  · -- Pairwise disjointness.
    intro X hX Y hY hXY
    have hmem_case : ∀ Z ∈ fullPacking (P₁ ∪ wrapBin B₁) P₂ ∅ (B₂ ∪ {u}) (V \ {u}),
        Z = B₂ ∪ {u} ∨ (Z ∈ (P₁ ∪ wrapBin B₁) ∪ P₂ ∪ (fun v ↦ {v}) '' (V \ {u}) ∧
          Z ∈ fullPacking P₁ P₂ B₁ B₂ V) := by
      intro Z hZ
      simp only [fullPacking, wrapBin_empty, Set.union_empty] at hZ
      rcases hZ with ((hZ12 | hZP₂) | hZB₂) | ⟨v, hv, rfl⟩
      · rcases hZ12 with hZP₁ | hZB₁
        · exact Or.inr ⟨Or.inl (Or.inl (Or.inl hZP₁)), Or.inl (Or.inl (Or.inl (Or.inl hZP₁)))⟩
        · exact Or.inr ⟨Or.inl (Or.inl (Or.inr hZB₁)), Or.inl (Or.inl (Or.inl (Or.inr hZB₁)))⟩
      · exact Or.inr ⟨Or.inl (Or.inr hZP₂), Or.inl (Or.inl (Or.inr hZP₂))⟩
      · exact Or.inl (mem_wrapBin_iff.mp hZB₂).2
      · exact Or.inr ⟨Or.inr ⟨v, hv, rfl⟩, Or.inr ⟨v, hv.1, rfl⟩⟩
    rcases hmem_case X hX with rfl | ⟨hXother, hXold⟩ <;>
      rcases hmem_case Y hY with rfl | ⟨hYother, hYold⟩
    · exact (hXY rfl).elim
    · exact hnew_disj_old Y hYother
    · exact (hnew_disj_old X hXother).symm
    · exact hpart_disj hXold hYold hXY
  · -- Empty set not in fullPacking.
    intro hempty
    simp only [fullPacking, wrapBin_empty, Set.union_empty] at hempty
    rcases hempty with (((h1 | h2) | h3) | h4) | ⟨v, _, hv⟩
    · exact hnot_empty (Or.inl (Or.inl (Or.inl (Or.inl h1))))
    · exact hnot_empty (Or.inl (Or.inl (Or.inl (Or.inr h2))))
    · exact hnot_empty (Or.inl (Or.inl (Or.inr h3)))
    · exact hne_new (mem_wrapBin_iff.mp h4).2.symm
    · exact Set.singleton_ne_empty v hv
  · -- Bin weight bound.
    intro B hB
    simp only [fullPacking, wrapBin_empty, Set.union_empty] at hB
    rcases hB with (((h1 | h2) | h3) | h4) | ⟨v, hv, rfl⟩
    · exact hbp.2 B (Or.inl (Or.inl (Or.inl (Or.inl h1))))
    · exact hbp.2 B (Or.inl (Or.inl (Or.inl (Or.inr h2))))
    · exact hbp.2 B (Or.inl (Or.inl (Or.inr h3)))
    · rw [(mem_wrapBin_iff.mp h4).2, binWeight_union_singleton hB₂_fin huB₂]
      exact hfit
    · exact hbp.2 {v} (Or.inr ⟨v, hv.1, rfl⟩)
  · -- Union of assigned bins equals `U \ (V \ {u})`.
    have hEq : ⋃₀ ((P₁ ∪ wrapBin B₁) ∪ wrapBin ∅ ∪ P₂ ∪ wrapBin (B₂ ∪ {u})) =
        ⋃₀ (P₁ ∪ wrapBin B₁ ∪ P₂ ∪ wrapBin B₂) ∪ {u} := by
      simp only [wrapBin_empty, Set.union_empty, Set.sUnion_union, sUnion_wrapBin]
      ext x
      simp only [Set.mem_union, Set.mem_singleton_iff]
      tauto
    rw [hEq, hinv.2.1]
    ext x
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨hxU, hxV⟩ | rfl)
      · exact ⟨hxU, fun h ↦ hxV h.1⟩
      · exact ⟨huU, fun h ↦ h.2 rfl⟩
    · rintro ⟨hxU, hnot⟩
      by_cases hxu : x = u
      · exact Or.inr hxu
      · exact Or.inl ⟨hxU, fun hxV ↦ hnot ⟨hxV, hxu⟩⟩
  · -- `∅ ∉ (P₁ ∪ wrapBin B₁) ∪ P₂ ∪ wrapBin (B₂ ∪ {u})`.
    intro hmem
    rcases hmem with ((h1 | h2) | h3) | h4
    · exact hnot_empty (Or.inl (Or.inl (Or.inl (Or.inl h1))))
    · exact hnot_empty (Or.inl (Or.inl (Or.inl (Or.inr h2))))
    · exact hnot_empty (Or.inl (Or.inl (Or.inr h3)))
    · exact hne_new (mem_wrapBin_iff.mp h4).2.symm
  · -- `B₂ ∪ {u} ∉ (P₁ ∪ wrapBin B₁) ∪ wrapBin ∅ ∪ P₂`.
    simp only [wrapBin_empty, Set.union_empty]
    intro hmem
    exact hnew_not_old (B₂ ∪ {u}) hmem rfl
  · -- `((P₁ ∪ wrapBin B₁) ∪ wrapBin ∅) ∩ (P₂ ∪ wrapBin (B₂ ∪ {u})) = ∅`.
    simp only [wrapBin_empty, Set.union_empty]
    ext X
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_empty_iff_false, iff_false, not_and]
    intro hL hR
    rcases hR with hR1 | hR2
    · have : X ∈ (P₁ ∪ wrapBin B₁) ∩ (P₂ ∪ wrapBin B₂) := ⟨hL, Or.inl hR1⟩
      rw [hP12_disj] at this
      exact this
    · exact hnew_not_old X (Or.inl hL) (mem_wrapBin_iff.mp hR2).2

/-- Preservation of `Inv1` in Case 3: both `B₁` and `B₂` are closed and `u ∈ V` starts a fresh
bin `{u}` (`main.tex:1730-1735`). -/
theorem inv1_case3 {α : Type u} {U : Set α} {w : α → ℝ} {c : ℕ}
    {P₁ P₂ : Set (Set α)} {B₁ B₂ V : Set α} {u : α}
    (hinv : Inv1 U w c P₁ P₂ B₁ B₂ V) (hu : u ∈ V) :
    Inv1 U w c (P₁ ∪ wrapBin B₁) (P₂ ∪ wrapBin B₂) ∅ {u} (V \ {u}) := by
  have hnot_in := not_mem_of_inv1 hinv hu
  have huU : u ∈ U := mem_U_of_mem_V hinv hu
  have hnot_empty := hinv.1.1.2.2
  have hP12_disj := hinv.2.2.2.2
  have hpack_eq : fullPacking (P₁ ∪ wrapBin B₁) (P₂ ∪ wrapBin B₂) ∅ {u} (V \ {u}) =
      fullPacking P₁ P₂ B₁ B₂ V := by
    ext X
    simp only [fullPacking, wrapBin_empty, wrapBin_of_ne_empty (Set.singleton_ne_empty u),
      Set.union_empty, Set.mem_union, Set.mem_singleton_iff, Set.mem_image, Set.mem_sdiff]
    constructor
    · rintro ((((h1 | h2) | (h3 | h4)) | rfl) | ⟨v, hv, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
      · exact Or.inl (Or.inl (Or.inr h3))
      · exact Or.inl (Or.inr h4)
      · exact Or.inr ⟨u, hu, rfl⟩
      · exact Or.inr ⟨v, hv.1, rfl⟩
    · rintro ((((h1 | h2) | h3) | h4) | ⟨v, hv, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
      · exact Or.inl (Or.inl (Or.inr (Or.inl h3)))
      · exact Or.inl (Or.inl (Or.inr (Or.inr h4)))
      · by_cases hvu : v = u
        · subst hvu; exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨v, ⟨hv, hvu⟩, rfl⟩
  refine ⟨hpack_eq.symm ▸ hinv.1, ?_, ?_, ?_, ?_⟩
  · have hEq : ⋃₀ ((P₁ ∪ wrapBin B₁) ∪ wrapBin ∅ ∪ (P₂ ∪ wrapBin B₂) ∪ wrapBin {u}) =
        ⋃₀ (P₁ ∪ wrapBin B₁ ∪ P₂ ∪ wrapBin B₂) ∪ {u} := by
      simp only [wrapBin_empty, Set.union_empty, Set.sUnion_union, sUnion_wrapBin]
      ext x
      simp only [Set.mem_union, Set.mem_singleton_iff]
      tauto
    rw [hEq, hinv.2.1]
    ext x
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨hxU, hxV⟩ | rfl)
      · exact ⟨hxU, fun h ↦ hxV h.1⟩
      · exact ⟨huU, fun h ↦ h.2 rfl⟩
    · rintro ⟨hxU, hnot⟩
      by_cases hxu : x = u
      · exact Or.inr hxu
      · exact Or.inl ⟨hxU, fun hxV ↦ hnot ⟨hxV, hxu⟩⟩
  · intro hmem
    rcases hmem with ((h1 | h2) | (h3 | h4)) | h5
    · exact hnot_empty (Or.inl (Or.inl (Or.inl (Or.inl h1))))
    · exact hnot_empty (Or.inl (Or.inl (Or.inl (Or.inr h2))))
    · exact hnot_empty (Or.inl (Or.inl (Or.inr h3)))
    · exact hnot_empty (Or.inl (Or.inr h4))
    · exact Set.singleton_ne_empty u (mem_wrapBin_iff.mp h5).2.symm
  · simp only [wrapBin_empty, Set.union_empty]
    intro hmem
    rcases hmem with (h1 | h2) | (h3 | h4)
    · exact hnot_in {u} (Or.inl (Or.inl (Or.inl h1))) rfl
    · exact hnot_in {u} (Or.inl (Or.inl (Or.inr h2))) rfl
    · exact hnot_in {u} (Or.inl (Or.inr h3)) rfl
    · exact hnot_in {u} (Or.inr h4) rfl
  · simp only [wrapBin_empty, Set.union_empty]
    ext X
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_empty_iff_false, iff_false, not_and]
    intro hL hR
    rcases hR with hR1 | hR2
    · have : X ∈ (P₁ ∪ wrapBin B₁) ∩ (P₂ ∪ wrapBin B₂) := ⟨hL, hR1⟩
      rw [hP12_disj] at this
      exact this
    · have heq : X = {u} := (mem_wrapBin_iff.mp hR2).2
      rcases hL with hL1 | hL2
      · exact hnot_in X (Or.inl (Or.inl (Or.inl hL1))) (heq ▸ rfl)
      · exact hnot_in X (Or.inl (Or.inl (Or.inr hL2))) (heq ▸ rfl)

/-- Counterexample confirming the remark at `main.tex:1739-1744`: Berghammer and Reuter's
un-strengthened invariant `bp (fullPacking P₁ P₂ B₁ B₂ V)` is not preserved in Case 1 when
`P₁` already contains `B₁`. -/
theorem weak_inv1_not_preserved :
    ∃ (U : Set (Fin 2)) (w : Fin 2 → ℝ) (c : ℕ)
      (P₁ P₂ : Set (Set (Fin 2))) (B₁ B₂ V : Set (Fin 2)) (u : Fin 2),
      U.Finite ∧ U.Nonempty ∧ (∀ x ∈ U, 0 < w x ∧ w x ≤ (c : ℝ)) ∧
      u ∈ V ∧ binWeight w B₁ + w u ≤ (c : ℝ) ∧
      IsBinPacking U w c (fullPacking P₁ P₂ B₁ B₂ V) ∧
      ¬ IsBinPacking U w c (fullPacking P₁ P₂ (B₁ ∪ {u}) B₂ (V \ {u})) := by
  let U : Set (Fin 2) := Set.univ
  let w : Fin 2 → ℝ := fun _ ↦ 1
  let c : ℕ := 2
  let B₁ : Set (Fin 2) := {0}
  let P₁ : Set (Set (Fin 2)) := {B₁}
  let P₂ : Set (Set (Fin 2)) := ∅
  let B₂ : Set (Fin 2) := ∅
  let V : Set (Fin 2) := {1}
  refine ⟨U, w, c, P₁, P₂, B₁, B₂, V, 1, Set.toFinite U, ⟨0, trivial⟩,
    fun _ _ ↦ ⟨by norm_num [w], by norm_num [w, c]⟩, rfl, ?_, ?_, ?_⟩
  · have hWB1 : binWeight w B₁ = 1 := by simp [binWeight, B₁, w]
    rw [hWB1]
    norm_num [w, c]
  · have hfp : fullPacking P₁ P₂ B₁ B₂ V = {{(0 : Fin 2)}, {(1 : Fin 2)}} := by
      ext X
      simp only [fullPacking, P₁, P₂, B₁, B₂, V, wrapBin_empty,
        wrapBin_of_ne_empty (Set.singleton_ne_empty (0 : Fin 2)),
        Set.union_empty, Set.mem_union, Set.mem_singleton_iff, Set.mem_image]
      constructor
      · rintro ((rfl | rfl) | ⟨v, rfl, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨1, rfl, rfl⟩
    rw [hfp]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · ext x
      simp only [U, Set.mem_univ, iff_true, Set.mem_sUnion, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      fin_cases x
      · exact ⟨{0}, Or.inl rfl, rfl⟩
      · exact ⟨{1}, Or.inr rfl, rfl⟩
    · intro X hX Y hY hXY
      rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
      · exact (hXY rfl).elim
      · dsimp only [Function.onFun, id]; simp
      · dsimp only [Function.onFun, id]; simp
      · exact (hXY rfl).elim
    · intro h
      rcases h with h0 | h1
      · exact Set.singleton_ne_empty (0 : Fin 2) h0.symm
      · exact Set.singleton_ne_empty (1 : Fin 2) h1.symm
    · intro B hB
      rcases hB with rfl | rfl <;> simp [binWeight, w, c]
  · intro hbp
    have hdisj := hbp.1.2.1
    have h1 : B₁ ∈ fullPacking P₁ P₂ (B₁ ∪ {1}) B₂ (V \ {1}) :=
      Or.inl (Or.inl (Or.inl (Or.inl rfl)))
    have hne_new : B₁ ∪ {1} ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨1, Or.inr rfl⟩
    have h2 : B₁ ∪ {1} ∈ fullPacking P₁ P₂ (B₁ ∪ {1}) B₂ (V \ {1}) :=
      Or.inl (Or.inl (Or.inl (Or.inr (mem_wrapBin_iff.mpr ⟨hne_new, rfl⟩))))
    have hne : B₁ ≠ B₁ ∪ {1} := by
      intro h
      have h1_mem : (1 : Fin 2) ∈ B₁ := h.symm ▸ Or.inr rfl
      exact absurd (Set.mem_singleton_iff.mp h1_mem) (by decide)
    exact Set.disjoint_left.mp (hdisj h1 h2 hne) (Set.mem_singleton (0 : Fin 2))
      (Or.inl (Set.mem_singleton 0))

/-- Lower bound from large objects: no bin can contain two large objects, so `|L| ≤ |P|`
(`lem:L_lower_bound_card`, `main.tex:1786-1791`). -/
theorem large_card_le_bins {α : Type u} {U L : Set α} {w : α → ℝ} {c : ℕ} {P : Set (Set α)}
    (hU_fin : U.Finite) (hw_pos : ∀ u ∈ U, 0 < w u)
    (hL_sub : L ⊆ U) (hL_large : ∀ u ∈ L, (c : ℝ) / 2 < w u)
    (hP : IsBinPacking U w c P) : L.ncard ≤ P.ncard := by
  classical
  have ⟨hP_fin, hB_fin⟩ := finite_of_isPartitionOn hU_fin hP.1
  have hex : ∀ u : L, ∃ B ∈ P, u.1 ∈ B := fun u ↦
    Set.mem_sUnion.mp (hP.1.1.symm ▸ hL_sub u.2)
  let f : L → P := fun u ↦ ⟨(hex u).choose, (hex u).choose_spec.1⟩
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ heq
    by_contra hne
    have hval : (hex u₁).choose = (hex u₂).choose := congrArg Subtype.val heq
    set B := (hex u₁).choose
    have hBP : B ∈ P := (hex u₁).choose_spec.1
    have hu₁B : u₁.1 ∈ B := (hex u₁).choose_spec.2
    have hu₂B : u₂.1 ∈ B := hval ▸ (hex u₂).choose_spec.2
    have hne_val : u₁.1 ≠ u₂.1 := fun h ↦ hne (Subtype.ext h)
    have hfinB : B.Finite := hB_fin B hBP
    have hsub : ({u₁.1, u₂.1} : Finset α) ⊆ hfinB.toFinset := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact hfinB.mem_toFinset.mpr hu₁B
      · exact hfinB.mem_toFinset.mpr ((Finset.mem_singleton.mp hx2) ▸ hu₂B)
    have hW_ge : w u₁.1 + w u₂.1 ≤ binWeight w B := by
      unfold binWeight
      rw [finsum_mem_eq_finite_toFinset_sum w hfinB]
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hsub fun x hx _ ↦ by
        have hxU : x ∈ U := hP.1.1 ▸ Set.mem_sUnion.mpr ⟨B, hBP, hfinB.mem_toFinset.mp hx⟩
        exact le_of_lt (hw_pos x hxU)
      rwa [Finset.sum_pair hne_val] at h1
    have h1 := hL_large u₁.1 u₁.2
    have h2 := hL_large u₂.1 u₂.2
    have hle := hP.2 B hBP
    linarith
  have : Finite P := hP_fin.to_subtype
  have hcard : Nat.card L ≤ Nat.card P := Nat.card_le_card_of_injective f hf_inj
  simpa only [Nat.card_coe_set_eq] using hcard

/-- Lower bound for bins containing large objects (`lem:L_bins_lower_bound_card`,
`main.tex:1800-1806`). -/
theorem large_bins_card_le_bins {α : Type u} {U L : Set α} {w : α → ℝ} {c : ℕ}
    {P P₁ P₂ : Set (Set α)} {B₁ B₂ V : Set α}
    (hU_fin : U.Finite) (hw_pos : ∀ u ∈ U, 0 < w u)
    (hL_sub : L ⊆ U) (hL_large : ∀ u ∈ L, (c : ℝ) / 2 < w u)
    (hP : IsBinPacking U w c P) (hinv : Inv1 U w c P₁ P₂ B₁ B₂ V)
    (hhasL : ∀ B ∈ P₁ ∪ wrapBin B₁, (B ∩ L).Nonempty) :
    (P₁ ∪ wrapBin B₁ ∪ (fun v ↦ {v}) '' (V ∩ L)).ncard ≤ P.ncard := by
  classical
  set Q := P₁ ∪ wrapBin B₁ ∪ (fun v ↦ {v}) '' (V ∩ L)
  have hQ_sub : Q ⊆ fullPacking P₁ P₂ B₁ B₂ V := by
    intro B hB
    rcases hB with (h1 | h2) | ⟨v, hv, rfl⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
    · exact Or.inr ⟨v, hv.1, rfl⟩
  have hQ_hasL : ∀ B : Q, (B.1 ∩ L).Nonempty := by
    intro B
    rcases B.2 with h1 | ⟨v, hv, hEq⟩
    · exact hhasL B.1 h1
    · exact ⟨v, hEq ▸ rfl, hv.2⟩
  let g : Q → L := fun B ↦ ⟨(hQ_hasL B).choose, (hQ_hasL B).choose_spec.2⟩
  have hg_inj : Function.Injective g := by
    intro A B heq
    by_contra hne
    have hdisj : Disjoint A.1 B.1 :=
      hinv.1.1.2.1 (hQ_sub A.2) (hQ_sub B.2) (fun h ↦ hne (Subtype.ext h))
    have hval : (hQ_hasL A).choose = (hQ_hasL B).choose := congrArg Subtype.val heq
    exact Set.disjoint_left.mp hdisj (hQ_hasL A).choose_spec.1 (hval ▸ (hQ_hasL B).choose_spec.1)
  have hL_fin : L.Finite := hU_fin.subset hL_sub
  have : Finite L := hL_fin.to_subtype
  have hQL : Q.ncard ≤ L.ncard := by
    have hcard : Nat.card Q ≤ Nat.card L := Nat.card_le_card_of_injective g hg_inj
    simpa only [Nat.card_coe_set_eq] using hcard
  exact hQL.trans (large_card_le_bins hU_fin hw_pos hL_sub hL_large hP)

/-- Total-weight lower bound on the number of bins (`lem:sum_lower_bound_card`,
`main.tex:1809-1813`). -/
theorem sum_weight_le_cap_mul_bins {α : Type u} {U : Set α} {w : α → ℝ} {c : ℕ} {P : Set (Set α)}
    (hU_fin : U.Finite) (hP : IsBinPacking U w c P) :
    (∑ᶠ u ∈ U, w u) ≤ (c : ℝ) * (P.ncard : ℝ) := by
  classical
  have ⟨hP_fin, hB_fin⟩ := finite_of_isPartitionOn hU_fin hP.1
  calc (∑ᶠ u ∈ U, w u)
      = ∑ᶠ u ∈ ⋃ B ∈ P, B, w u := by rw [← Set.sUnion_eq_biUnion, hP.1.1]
    _ = ∑ᶠ B ∈ P, binWeight w B :=
          finsum_mem_biUnion hP.1.2.1 hP_fin hB_fin
    _ = ∑ B ∈ hP_fin.toFinset, binWeight w B :=
          finsum_mem_eq_finite_toFinset_sum (binWeight w) hP_fin
    _ ≤ ∑ _B ∈ hP_fin.toFinset, (c : ℝ) :=
          Finset.sum_le_sum fun B hB ↦ hP.2 B (hP_fin.mem_toFinset.mp hB)
    _ = (hP_fin.toFinset.card : ℝ) * (c : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (c : ℝ) * (P.ncard : ℝ) := by rw [← Set.ncard_eq_toFinset_card P hP_fin, mul_comm]

/-- Strict lower bound `|P₁| + 1 ≤ |P|` for every valid bin packing `P`
(`lem:P1_lower_bound_card`, `main.tex:1821-1827`). -/
theorem p1_card_add_one_le_bins {α : Type u} {U : Set α} {w : α → ℝ} {c : ℕ}
    {P P₁ P₂ : Set (Set α)} {B₁ B₂ V : Set α}
    (hU_fin : U.Finite) (hU_ne : U.Nonempty) (hw_range : ∀ u ∈ U, 0 < w u ∧ w u ≤ (c : ℝ))
    (hP : IsBinPacking U w c P) (hinv : Inv1 U w c P₁ P₂ B₁ B₂ V)
    (hbij : BijExists w c P₁ (⋃₀ (P₂ ∪ wrapBin B₂))) :
    P₁.ncard + 1 ≤ P.ncard := by
  classical
  have ⟨hP_fin, _⟩ := finite_of_isPartitionOn hU_fin hP.1
  have ⟨hfull_fin, hfull_B_fin⟩ := finite_of_isPartitionOn hU_fin hinv.1.1
  by_cases hP₁_empty : P₁ = ∅
  · subst hP₁_empty
    rw [Set.ncard_empty, zero_add]
    have hP_ne : P.Nonempty := by
      by_contra h
      have hPe : P = ∅ := Set.not_nonempty_iff_eq_empty.mp h
      obtain ⟨u, hu⟩ := hU_ne
      have huP : u ∈ ⋃₀ P := hP.1.1.symm ▸ hu
      rw [hPe, Set.sUnion_empty] at huP
      exact huP
    exact (Set.ncard_pos hP_fin).mpr hP_ne
  · have hP₁_ne : P₁.Nonempty := Set.nonempty_iff_ne_empty.mpr hP₁_empty
    have hP₁_sub : P₁ ⊆ fullPacking P₁ P₂ B₁ B₂ V :=
      fun B hB ↦ Or.inl (Or.inl (Or.inl (Or.inl hB)))
    have hQ₂_sub : P₂ ∪ wrapBin B₂ ⊆ fullPacking P₁ P₂ B₁ B₂ V := by
      intro B hB
      rcases hB with h1 | h2
      · exact Or.inl (Or.inl (Or.inr h1))
      · exact Or.inl (Or.inr h2)
    have hP₁_fin : P₁.Finite := hfull_fin.subset hP₁_sub
    have hQ₂_fin : (P₂ ∪ wrapBin B₂).Finite := hfull_fin.subset hQ₂_sub
    have hU2_fin : (⋃₀ (P₂ ∪ wrapBin B₂)).Finite :=
      hQ₂_fin.sUnion fun B hB ↦ hfull_B_fin B (hQ₂_sub hB)
    obtain ⟨f, hfbij, hexceed⟩ := hbij
    have hdisj_P1_Q2 : Disjoint P₁ (P₂ ∪ wrapBin B₂) := by
      rw [Set.disjoint_left]
      intro B hB1 hB2
      have : B ∈ (P₁ ∪ wrapBin B₁) ∩ (P₂ ∪ wrapBin B₂) := ⟨Or.inl hB1, hB2⟩
      rw [hinv.2.2.2.2] at this
      exact this
    have hc_pos : (0 : ℝ) < (c : ℝ) := by
      obtain ⟨u₀, hu₀⟩ := hU_ne
      exact lt_of_lt_of_le (hw_range u₀ hu₀).1 (hw_range u₀ hu₀).2
    have hsum_f : (∑ B ∈ hP₁_fin.toFinset, w (f B)) = ∑ B ∈ hQ₂_fin.toFinset, binWeight w B := by
      have h1 : (∑ B ∈ hP₁_fin.toFinset, w (f B)) = ∑ u ∈ hU2_fin.toFinset, w u := by
        refine Finset.sum_bij (fun B _ ↦ f B) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro B hB
          exact hU2_fin.mem_toFinset.mpr (hfbij.mapsTo (hP₁_fin.mem_toFinset.mp hB))
        · intro B₁' hB₁' B₂' hB₂' heq
          exact hfbij.injOn (hP₁_fin.mem_toFinset.mp hB₁') (hP₁_fin.mem_toFinset.mp hB₂') heq
        · intro u hu
          obtain ⟨B, hBP₁, hfB⟩ := hfbij.surjOn (hU2_fin.mem_toFinset.mp hu)
          exact ⟨B, hP₁_fin.mem_toFinset.mpr hBP₁, hfB⟩
      have h2 : (∑ u ∈ hU2_fin.toFinset, w u) = ∑ B ∈ hQ₂_fin.toFinset, binWeight w B := by
        have hdisj_Q2 : (P₂ ∪ wrapBin B₂).PairwiseDisjoint (fun B ↦ B) :=
          hinv.1.1.2.1.subset hQ₂_sub
        rw [← finsum_mem_eq_finite_toFinset_sum w hU2_fin, Set.sUnion_eq_biUnion,
          finsum_mem_biUnion hdisj_Q2 hQ₂_fin (fun B hB ↦ hfull_B_fin B (hQ₂_sub hB))]
        exact finsum_mem_eq_finite_toFinset_sum (binWeight w) hQ₂_fin
      exact h1.trans h2
    have hsum_union_le :
        (∑ B ∈ hP₁_fin.toFinset, binWeight w B) + (∑ B ∈ hQ₂_fin.toFinset, binWeight w B) ≤
          ∑ᶠ u ∈ U, w u := by
      have hPQ_sub : P₁ ∪ (P₂ ∪ wrapBin B₂) ⊆ fullPacking P₁ P₂ B₁ B₂ V :=
        Set.union_subset hP₁_sub hQ₂_sub
      have hPQ_fin : (P₁ ∪ (P₂ ∪ wrapBin B₂)).Finite := hP₁_fin.union hQ₂_fin
      have hU_sub : ⋃₀ (P₁ ∪ (P₂ ∪ wrapBin B₂)) ⊆ U := by
        rw [← hinv.1.1.1]
        exact Set.sUnion_subset_sUnion hPQ_sub
      have hUPQ_fin : (⋃₀ (P₁ ∪ (P₂ ∪ wrapBin B₂))).Finite := hU_fin.subset hU_sub
      calc (∑ B ∈ hP₁_fin.toFinset, binWeight w B) + (∑ B ∈ hQ₂_fin.toFinset, binWeight w B)
          = (∑ᶠ B ∈ P₁, binWeight w B) + ∑ᶠ B ∈ P₂ ∪ wrapBin B₂, binWeight w B := by
              rw [finsum_mem_eq_finite_toFinset_sum _ hP₁_fin,
                finsum_mem_eq_finite_toFinset_sum _ hQ₂_fin]
        _ = ∑ᶠ B ∈ P₁ ∪ (P₂ ∪ wrapBin B₂), binWeight w B :=
              (finsum_mem_union hdisj_P1_Q2 hP₁_fin hQ₂_fin).symm
        _ = ∑ᶠ u ∈ ⋃₀ (P₁ ∪ (P₂ ∪ wrapBin B₂)), w u := by
              rw [Set.sUnion_eq_biUnion]
              exact (finsum_mem_biUnion (hinv.1.1.2.1.subset hPQ_sub) hPQ_fin
                (fun B hB ↦ hfull_B_fin B (hPQ_sub hB))).symm
        _ ≤ ∑ᶠ u ∈ U, w u := by
              rw [finsum_mem_eq_finite_toFinset_sum w hUPQ_fin,
                finsum_mem_eq_finite_toFinset_sum w hU_fin]
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (fun u hu ↦ hU_fin.mem_toFinset.mpr (hU_sub (hUPQ_fin.mem_toFinset.mp hu)))
                fun u hu _ ↦ le_of_lt (hw_range u (hU_fin.mem_toFinset.mp hu)).1
    have hlt_real : (c : ℝ) * (P₁.ncard : ℝ) < (c : ℝ) * (P.ncard : ℝ) := by
      calc (c : ℝ) * (P₁.ncard : ℝ)
          = ∑ _B ∈ hP₁_fin.toFinset, (c : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card P₁ hP₁_fin, mul_comm]
        _ < ∑ B ∈ hP₁_fin.toFinset, (binWeight w B + w (f B)) := by
              refine Finset.sum_lt_sum_of_nonempty (hP₁_fin.toFinset_nonempty.mpr hP₁_ne) ?_
              intro B hB
              exact hexceed B (hP₁_fin.mem_toFinset.mp hB)
        _ = (∑ B ∈ hP₁_fin.toFinset, binWeight w B) + ∑ B ∈ hP₁_fin.toFinset, w (f B) :=
              Finset.sum_add_distrib
        _ = (∑ B ∈ hP₁_fin.toFinset, binWeight w B) + ∑ B ∈ hQ₂_fin.toFinset, binWeight w B := by
              rw [hsum_f]
        _ ≤ ∑ᶠ u ∈ U, w u := hsum_union_le
        _ ≤ (c : ℝ) * (P.ncard : ℝ) := sum_weight_le_cap_mul_bins hU_fin hP
    have hlt_cast : (P₁.ncard : ℝ) < (P.ncard : ℝ) :=
      lt_of_mul_lt_mul_left hlt_real (le_of_lt hc_pos)
    have hlt_nat : P₁.ncard < P.ncard := Nat.cast_lt.mp hlt_cast
    omega

/-- Intermediate bound relating `|P₂ ∪ ⟦B₂⟧|` to `|P₁| + 1` (`main.tex:1848-1850`). -/
theorem two_mul_p2_card_le_p1_add_one {α : Type u} {U : Set α} {w : α → ℝ} {c : ℕ}
    {P₁ P₂ : Set (Set α)} {B₁ B₂ V : Set α}
    (hU_fin : U.Finite) (hinv : Inv1 U w c P₁ P₂ B₁ B₂ V)
    (hP₂_card : 2 * P₂.ncard ≤ (⋃₀ P₂).ncard)
    (hbij : BijExists w c P₁ (⋃₀ (P₂ ∪ wrapBin B₂))) :
    2 * (P₂ ∪ wrapBin B₂).ncard ≤ P₁.ncard + 1 := by
  classical
  have ⟨hfull_fin, hfull_B_fin⟩ := finite_of_isPartitionOn hU_fin hinv.1.1
  have hP₁_fin : P₁.Finite :=
    hfull_fin.subset fun B hB ↦ Or.inl (Or.inl (Or.inl (Or.inl hB)))
  have hP₂_fin : P₂.Finite :=
    hfull_fin.subset fun B hB ↦ Or.inl (Or.inl (Or.inr hB))
  have hUP₂_fin : (⋃₀ P₂).Finite :=
    hP₂_fin.sUnion fun B hB ↦ hfull_B_fin B (Or.inl (Or.inl (Or.inr hB)))
  have hB₂_fin : B₂.Finite := finite_B2_of_inv1 hU_fin hinv
  obtain ⟨f, hfbij, _⟩ := hbij
  have hP₁_eq : P₁.ncard = (⋃₀ (P₂ ∪ wrapBin B₂)).ncard := by
    have hU2_fin : (⋃₀ (P₂ ∪ wrapBin B₂)).Finite := by
      rw [Set.sUnion_union, sUnion_wrapBin]
      exact hUP₂_fin.union hB₂_fin
    have hcard_eq := Finset.card_bij (s := hP₁_fin.toFinset) (t := hU2_fin.toFinset)
      (fun B _ ↦ f B)
      (fun B hB ↦ hU2_fin.mem_toFinset.mpr (hfbij.mapsTo (hP₁_fin.mem_toFinset.mp hB)))
      (fun B₁' hB₁' B₂' hB₂' heq ↦
        hfbij.injOn (hP₁_fin.mem_toFinset.mp hB₁') (hP₁_fin.mem_toFinset.mp hB₂') heq)
      (fun u hu ↦ by
        obtain ⟨B, hBP₁, hfB⟩ := hfbij.surjOn (hU2_fin.mem_toFinset.mp hu)
        exact ⟨B, hP₁_fin.mem_toFinset.mpr hBP₁, hfB⟩)
    rwa [← Set.ncard_eq_toFinset_card P₁ hP₁_fin,
      ← Set.ncard_eq_toFinset_card _ hU2_fin] at hcard_eq
  by_cases hB₂_empty : B₂ = ∅
  · subst hB₂_empty
    simp only [wrapBin_empty, Set.union_empty] at hP₁_eq ⊢
    omega
  · have hB₂_ne : B₂.Nonempty := Set.nonempty_iff_ne_empty.mpr hB₂_empty
    have hB₂_not_P₂ : B₂ ∉ P₂ := fun h ↦ hinv.2.2.2.1 (Or.inr h)
    have hdisj_U : Disjoint (⋃₀ P₂) B₂ := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      obtain ⟨B, hBP₂, hxB⟩ := Set.mem_sUnion.mp hx1
      have hne : B ≠ B₂ := fun h ↦ hB₂_not_P₂ (h ▸ hBP₂)
      have hdisj := hinv.1.1.2.1 (Or.inl (Or.inl (Or.inr hBP₂)))
        (Or.inl (Or.inr (mem_wrapBin_iff.mpr ⟨hB₂_empty, rfl⟩))) hne
      exact Set.disjoint_left.mp hdisj hxB hx2
    have hLHS : (P₂ ∪ wrapBin B₂).ncard = P₂.ncard + 1 := by
      rw [wrapBin_of_ne_empty hB₂_empty, Set.union_singleton,
        Set.ncard_insert_of_notMem hB₂_not_P₂ hP₂_fin]
    have hRHS : (⋃₀ (P₂ ∪ wrapBin B₂)).ncard = (⋃₀ P₂).ncard + B₂.ncard := by
      rw [Set.sUnion_union, sUnion_wrapBin, Set.ncard_union_eq hdisj_U hUP₂_fin hB₂_fin]
    have hB₂_pos : 1 ≤ B₂.ncard := (Set.ncard_pos hB₂_fin).mpr hB₂_ne
    omega

/-- Main lower-bound lemma (Theorem 4.1 in Berghammer–Reuter; Lemma at `main.tex:1853-1856`):
when no small objects remain in `V` and `Inv2` holds, the assembled packing uses at most
`3/2` times the bins of any valid packing `P`. -/
theorem approx_of_inv2 {α : Type u} {U S L : Set α} {w : α → ℝ} {c : ℕ}
    {P P₁ P₂ : Set (Set α)} {B₁ B₂ V : Set α}
    (hU_fin : U.Finite) (hU_ne : U.Nonempty) (hw_range : ∀ u ∈ U, 0 < w u ∧ w u ≤ (c : ℝ))
    (hL_large : ∀ u ∈ L, (c : ℝ) / 2 < w u) (hSL_union : S ∪ L = U)
    (hVS_empty : V ∩ S = ∅)
    (hinv2 : Inv2 U w c L P₁ P₂ B₁ B₂ V) (hP : IsBinPacking U w c P) :
    ((fullPacking P₁ P₂ B₁ B₂ V).ncard : ℝ) ≤ (3 / 2 : ℝ) * (P.ncard : ℝ) := by
  obtain ⟨hinv1, hVL_imp, hbij, hP₂_card⟩ := hinv2
  have hL_sub : L ⊆ U := hSL_union ▸ Set.subset_union_right
  have hw_pos : ∀ u ∈ U, 0 < w u := fun u hu ↦ (hw_range u hu).1
  have ⟨hfull_fin, _⟩ := finite_of_isPartitionOn hU_fin hinv1.1.1
  have hV_sub_L : V ⊆ L := by
    intro v hv
    have hvU : v ∈ U := mem_U_of_mem_V hinv1 hv
    rw [← hSL_union] at hvU
    rcases hvU with hvS | hvL
    · have : v ∈ V ∩ S := ⟨hv, hvS⟩
      rw [hVS_empty] at this
      exact this.elim
    · exact hvL
  set Q₁ := P₁ ∪ wrapBin B₁ ∪ (fun v ↦ {v}) '' V
  set Q₂ := P₂ ∪ wrapBin B₂
  have hpack_union : fullPacking P₁ P₂ B₁ B₂ V = Q₁ ∪ Q₂ := by
    ext X
    simp only [fullPacking, Q₁, Q₂, Set.mem_union]
    tauto
  have hQ₁_fin : Q₁.Finite := hfull_fin.subset (hpack_union ▸ Set.subset_union_left)
  have hQ₂_fin : Q₂.Finite := hfull_fin.subset (hpack_union ▸ Set.subset_union_right)
  have hQ₁_le_P : Q₁.ncard ≤ P.ncard := by
    by_cases hV_empty : V = ∅
    · have hQ₁_eq : Q₁ = P₁ ∪ wrapBin B₁ := by simp [Q₁, hV_empty]
      have hwrap_le : (wrapBin B₁).ncard ≤ 1 := by
        by_cases hB₁ : B₁ = ∅
        · simp [wrapBin_empty, hB₁]
        · rw [wrapBin_of_ne_empty hB₁, Set.ncard_singleton]
      have hle : Q₁.ncard ≤ P₁.ncard + 1 := by
        rw [hQ₁_eq]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left hwrap_le _)
      exact hle.trans (p1_card_add_one_le_bins hU_fin hU_ne hw_range hP hinv1 hbij)
    · have hVL_eq : V ∩ L = V := Set.inter_eq_left.mpr hV_sub_L
      have hVL_ne : (V ∩ L).Nonempty := hVL_eq.symm ▸ Set.nonempty_iff_ne_empty.mpr hV_empty
      have hhasL := hVL_imp hVL_ne
      have hbound := large_bins_card_le_bins hU_fin hw_pos hL_sub hL_large hP hinv1 hhasL
      simpa only [Q₁, hVL_eq] using hbound
  have hQ₂_le : 2 * Q₂.ncard ≤ P.ncard :=
    (two_mul_p2_card_le_p1_add_one hU_fin hinv1 hP₂_card hbij).trans
      (p1_card_add_one_le_bins hU_fin hU_ne hw_range hP hinv1 hbij)
  have hcard_le : (fullPacking P₁ P₂ B₁ B₂ V).ncard ≤ Q₁.ncard + Q₂.ncard := by
    rw [hpack_union]
    exact Set.ncard_union_le Q₁ Q₂
  have hnat : 2 * (fullPacking P₁ P₂ B₁ B₂ V).ncard ≤ 3 * P.ncard := by omega
  have hreal : (2 : ℝ) * ((fullPacking P₁ P₂ B₁ B₂ V).ncard : ℝ) ≤ (3 : ℝ) * (P.ncard : ℝ) := by
    exact_mod_cast hnat
  linarith

private lemma bijExists_extend {α : Type u} {w : α → ℝ} {c : ℕ}
    {P₁ : Set (Set α)} {V : Set α} {B₁ : Set α} {u : α}
    (hbij : BijExists w c P₁ V) (hB₁_not : B₁ ∉ P₁) (hu_not : u ∉ V)
    (hexceed : (c : ℝ) < binWeight w B₁ + w u) :
    BijExists w c (P₁ ∪ {B₁}) (V ∪ {u}) := by
  classical
  obtain ⟨f, hfbij, hfex⟩ := hbij
  refine ⟨Function.update f B₁ u, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro B hB
    rcases hB with hBP₁ | hBB₁
    · have hne : B ≠ B₁ := fun h ↦ hB₁_not (h ▸ hBP₁)
      rw [Function.update_of_ne hne]
      exact Or.inl (hfbij.mapsTo hBP₁)
    · rw [Set.mem_singleton_iff.mp hBB₁, Function.update_self]
      exact Or.inr rfl
  · intro A hA B hB heq
    rcases hA with hAP₁ | hAB₁ <;> rcases hB with hBP₁ | hBB₁
    · have hneA : A ≠ B₁ := fun h ↦ hB₁_not (h ▸ hAP₁)
      have hneB : B ≠ B₁ := fun h ↦ hB₁_not (h ▸ hBP₁)
      rw [Function.update_of_ne hneA, Function.update_of_ne hneB] at heq
      exact hfbij.injOn hAP₁ hBP₁ heq
    · have hneA : A ≠ B₁ := fun h ↦ hB₁_not (h ▸ hAP₁)
      rw [Function.update_of_ne hneA, Set.mem_singleton_iff.mp hBB₁, Function.update_self] at heq
      exact (hu_not (heq ▸ hfbij.mapsTo hAP₁)).elim
    · have hneB : B ≠ B₁ := fun h ↦ hB₁_not (h ▸ hBP₁)
      rw [Set.mem_singleton_iff.mp hAB₁, Function.update_self, Function.update_of_ne hneB] at heq
      exact (hu_not (heq.symm ▸ hfbij.mapsTo hBP₁)).elim
    · rw [Set.mem_singleton_iff.mp hAB₁, Set.mem_singleton_iff.mp hBB₁]
  · intro y hy
    rcases hy with hyV | hyu
    · obtain ⟨B, hBP₁, hfB⟩ := hfbij.surjOn hyV
      have hne : B ≠ B₁ := fun h ↦ hB₁_not (h ▸ hBP₁)
      exact ⟨B, Or.inl hBP₁, by rw [Function.update_of_ne hne]; exact hfB⟩
    · rw [Set.mem_singleton_iff.mp hyu]
      exact ⟨B₁, Or.inr rfl, Function.update_self B₁ u f⟩
  · intro B hB
    rcases hB with hBP₁ | hBB₁
    · have hne : B ≠ B₁ := fun h ↦ hB₁_not (h ▸ hBP₁)
      rw [Function.update_of_ne hne]
      exact hfex B hBP₁
    · rw [Set.mem_singleton_iff.mp hBB₁, Function.update_self]
      exact hexceed

/-- Program state for Berghammer and Reuter's bin-packing algorithm (`main.tex:1702-1713`). -/
@[ext]
structure BPState (α : Type u) where
  /-- First closed partial solution `P₁`. -/
  P₁ : Set (Set α)
  /-- Second closed partial solution `P₂`. -/
  P₂ : Set (Set α)
  /-- First active open bin `B₁`. -/
  B₁ : Set α
  /-- Second active open bin `B₂`. -/
  B₂ : Set α
  /-- Remaining unassigned objects `V`. -/
  V : Set α
  /-- Object `u` chosen in the current iteration. -/
  u : α
  /-- Final output bin packing `P`. -/
  P : Set (Set α)

/-- Berghammer and Reuter's `3/2`-approximation bin-packing `WHILE` program
(`main.tex:1702-1713`). -/
noncomputable def bpProg {α : Type u} (U S L : Set α) (w : α → ℝ) (c : ℕ) : Com (BPState α) :=
  .seq (.basic fun st ↦ { st with P₁ := ∅, P₂ := ∅, B₁ := ∅, B₂ := ∅, V := U })
    (.seq
      (.while (fun st ↦ (st.V ∩ S).Nonempty)
        (.seq
          (.cond (fun st ↦ st.B₁.Nonempty)
            (.basic fun st ↦ { st with u := pickOr st.u (st.V ∩ S) })
            (.cond (fun st ↦ (st.V ∩ L).Nonempty)
              (.basic fun st ↦ { st with u := pickOr st.u (st.V ∩ L) })
              (.basic fun st ↦ { st with u := pickOr st.u (st.V ∩ S) })))
          (.seq (.basic fun st ↦ { st with V := st.V \ {st.u} })
            (.cond (fun st ↦ binWeight w st.B₁ + w st.u ≤ (c : ℝ))
              (.basic fun st ↦ { st with B₁ := st.B₁ ∪ {st.u} })
              (.seq
                (.cond (fun st ↦ binWeight w st.B₂ + w st.u ≤ (c : ℝ))
                  (.basic fun st ↦ { st with B₂ := st.B₂ ∪ {st.u} })
                  (.seq (.basic fun st ↦ { st with P₂ := st.P₂ ∪ wrapBin st.B₂ })
                        (.basic fun st ↦ { st with B₂ := {st.u} })))
                (.seq (.basic fun st ↦ { st with P₁ := st.P₁ ∪ wrapBin st.B₁ })
                      (.basic fun st ↦ { st with B₁ := ∅ })))))))
      (.basic fun st ↦ { st with P := fullPacking st.P₁ st.P₂ st.B₁ st.B₂ st.V }))

private lemma inv3_after_pick {α : Type u} {U S L : Set α} {w : α → ℝ} {c : ℕ}
    {P₁ P₂ : Set (Set α)} {B₁ B₂ V : Set α} {u : α}
    (hU_fin : U.Finite) (hw_range : ∀ x ∈ U, 0 < w x ∧ w x ≤ (c : ℝ))
    (hS_small : ∀ x ∈ S, w x ≤ (c : ℝ) / 2)
    (hinv3 : Inv3 U w c S L P₁ P₂ B₁ B₂ V) (huV : u ∈ V)
    (hchoose : (B₁.Nonempty → u ∈ S) ∧ (B₁ = ∅ → (V ∩ L).Nonempty → u ∈ L)) :
    (binWeight w B₁ + w u ≤ (c : ℝ) →
      Inv3 U w c S L P₁ P₂ (B₁ ∪ {u}) B₂ (V \ {u})) ∧
    (¬ binWeight w B₁ + w u ≤ (c : ℝ) → binWeight w B₂ + w u ≤ (c : ℝ) →
      Inv3 U w c S L (P₁ ∪ wrapBin B₁) P₂ ∅ (B₂ ∪ {u}) (V \ {u})) ∧
    (¬ binWeight w B₁ + w u ≤ (c : ℝ) → ¬ binWeight w B₂ + w u ≤ (c : ℝ) →
      Inv3 U w c S L (P₁ ∪ wrapBin B₁) (P₂ ∪ wrapBin B₂) ∅ {u} (V \ {u})) := by
  obtain ⟨⟨hinv1, hVL_imp, hbij, hP₂_card⟩, hB₂_sub_S⟩ := hinv3
  have huU : u ∈ U := mem_U_of_mem_V hinv1 huV
  have hwu_le : w u ≤ (c : ℝ) := (hw_range u huU).2
  have hnot_in := not_mem_of_inv1 hinv1 huV
  have hu_not_U2 : u ∉ ⋃₀ (P₂ ∪ wrapBin B₂) := by
    intro h
    obtain ⟨B, hB, huB⟩ := Set.mem_sUnion.mp h
    rcases hB with h1 | h2
    · exact hnot_in B (Or.inl (Or.inr h1)) huB
    · exact hnot_in B (Or.inr h2) huB
  have hB₁_ne_of_overflow : ¬ binWeight w B₁ + w u ≤ (c : ℝ) → B₁ ≠ ∅ := by
    intro hof h
    subst h
    have h0 : binWeight w (∅ : Set α) = 0 := by simp [binWeight]
    rw [h0, zero_add] at hof
    exact hof hwu_le
  have hB₂_ne_of_overflow : ¬ binWeight w B₂ + w u ≤ (c : ℝ) → B₂ ≠ ∅ := by
    intro hof h
    subst h
    have h0 : binWeight w (∅ : Set α) = 0 := by simp [binWeight]
    rw [h0, zero_add] at hof
    exact hof hwu_le
  refine ⟨?_, ?_, ?_⟩
  · -- Case 1: fits in `B₁`.
    intro hfit1
    refine ⟨⟨inv1_case1 hU_fin hinv1 huV hfit1, ?_, hbij, hP₂_card⟩, hB₂_sub_S⟩
    intro hV'L B hB
    have hVL_ne : (V ∩ L).Nonempty := hV'L.mono (Set.inter_subset_inter_left L Set.sdiff_subset)
    rcases hB with hBP₁ | hBB₁
    · exact hVL_imp hVL_ne B (Or.inl hBP₁)
    · rw [(mem_wrapBin_iff.mp hBB₁).2]
      by_cases hB₁_empty : B₁ = ∅
      · exact ⟨u, Or.inr rfl, hchoose.2 hB₁_empty hVL_ne⟩
      · obtain ⟨x, hxB₁, hxL⟩ :=
          hVL_imp hVL_ne B₁ (Or.inr (mem_wrapBin_iff.mpr ⟨hB₁_empty, rfl⟩))
        exact ⟨x, Or.inl hxB₁, hxL⟩
  · -- Case 2: overflows `B₁`, fits in `B₂`.
    intro hof1 hfit2
    have hB₁_ne : B₁ ≠ ∅ := hB₁_ne_of_overflow hof1
    have huS : u ∈ S := hchoose.1 (Set.nonempty_iff_ne_empty.mpr hB₁_ne)
    have hB₁_not_P₁ : B₁ ∉ P₁ := fun h ↦ hinv1.2.2.1 (Or.inl (Or.inl h))
    refine ⟨⟨inv1_case2 hU_fin hinv1 huV hfit2, ?_, ?_, hP₂_card⟩, ?_⟩
    · intro hV'L B hB
      have hVL_ne : (V ∩ L).Nonempty := hV'L.mono (Set.inter_subset_inter_left L Set.sdiff_subset)
      simp only [wrapBin_empty, Set.union_empty] at hB
      exact hVL_imp hVL_ne B hB
    · have hU2_eq : ⋃₀ (P₂ ∪ wrapBin (B₂ ∪ {u})) = ⋃₀ (P₂ ∪ wrapBin B₂) ∪ {u} := by
        simp only [Set.sUnion_union, sUnion_wrapBin, Set.union_assoc]
      rw [wrapBin_of_ne_empty hB₁_ne, hU2_eq]
      exact bijExists_extend hbij hB₁_not_P₁ hu_not_U2 (lt_of_not_ge hof1)
    · exact Set.union_subset hB₂_sub_S (Set.singleton_subset_iff.mpr huS)
  · -- Case 3: overflows both `B₁` and `B₂`.
    intro hof1 hof2
    have hB₁_ne : B₁ ≠ ∅ := hB₁_ne_of_overflow hof1
    have hB₂_ne : B₂ ≠ ∅ := hB₂_ne_of_overflow hof2
    have huS : u ∈ S := hchoose.1 (Set.nonempty_iff_ne_empty.mpr hB₁_ne)
    have hB₁_not_P₁ : B₁ ∉ P₁ := fun h ↦ hinv1.2.2.1 (Or.inl (Or.inl h))
    have hB₂_not_P₂ : B₂ ∉ P₂ := fun h ↦ hinv1.2.2.2.1 (Or.inr h)
    refine ⟨⟨inv1_case3 hinv1 huV, ?_, ?_, ?_⟩, Set.singleton_subset_iff.mpr huS⟩
    · intro hV'L B hB
      have hVL_ne : (V ∩ L).Nonempty := hV'L.mono (Set.inter_subset_inter_left L Set.sdiff_subset)
      simp only [wrapBin_empty, Set.union_empty] at hB
      exact hVL_imp hVL_ne B hB
    · have hU2_eq : ⋃₀ ((P₂ ∪ wrapBin B₂) ∪ wrapBin {u}) = ⋃₀ (P₂ ∪ wrapBin B₂) ∪ {u} := by
        simp only [Set.sUnion_union, sUnion_wrapBin]
      rw [wrapBin_of_ne_empty hB₁_ne, hU2_eq]
      exact bijExists_extend hbij hB₁_not_P₁ hu_not_U2 (lt_of_not_ge hof1)
    · have ⟨hfull_fin, hfull_B_fin⟩ := finite_of_isPartitionOn hU_fin hinv1.1.1
      have hP₂_fin : P₂.Finite :=
        hfull_fin.subset fun B hB ↦ Or.inl (Or.inl (Or.inr hB))
      have hUP₂_fin : (⋃₀ P₂).Finite :=
        hP₂_fin.sUnion fun B hB ↦ hfull_B_fin B (Or.inl (Or.inl (Or.inr hB)))
      have hB₂_fin : B₂.Finite := finite_B2_of_inv1 hU_fin hinv1
      have hB₂_ge_two : 2 ≤ B₂.ncard := by
        by_contra hlt
        have hle1 : B₂.ncard ≤ 1 := by omega
        have hpos : 1 ≤ B₂.ncard :=
          (Set.ncard_pos hB₂_fin).mpr (Set.nonempty_iff_ne_empty.mpr hB₂_ne)
        have heq1 : B₂.ncard = 1 := le_antisymm hle1 hpos
        obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp heq1
        have hWB₂ : binWeight w B₂ = w x := by rw [hx]; simp [binWeight]
        have hxS : x ∈ S := hB₂_sub_S (hx.symm ▸ rfl)
        have hwx : w x ≤ (c : ℝ) / 2 := hS_small x hxS
        have hwu : w u ≤ (c : ℝ) / 2 := hS_small u huS
        linarith
      have hdisj_U : Disjoint (⋃₀ P₂) B₂ := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        obtain ⟨B, hBP₂, hxB⟩ := Set.mem_sUnion.mp hx1
        have hne : B ≠ B₂ := fun h ↦ hB₂_not_P₂ (h ▸ hBP₂)
        have hdisj := hinv1.1.1.2.1 (Or.inl (Or.inl (Or.inr hBP₂)))
          (Or.inl (Or.inr (mem_wrapBin_iff.mpr ⟨hB₂_ne, rfl⟩))) hne
        exact Set.disjoint_left.mp hdisj hxB hx2
      rw [wrapBin_of_ne_empty hB₂_ne, Set.union_singleton,
        Set.ncard_insert_of_notMem hB₂_not_P₂ hP₂_fin, Set.sUnion_insert,
        Set.union_comm, Set.ncard_union_eq hdisj_U hUP₂_fin hB₂_fin]
      omega

private lemma inv3_init {α : Type u} {U S L : Set α} {w : α → ℝ} {c : ℕ}
    (hU_ne : U.Nonempty) (hw_range : ∀ u ∈ U, 0 < w u ∧ w u ≤ (c : ℝ)) :
    Inv3 U w c S L ∅ ∅ ∅ ∅ U := by
  have hfp : fullPacking (∅ : Set (Set α)) ∅ ∅ ∅ U = (fun v ↦ {v}) '' U := by
    simp [fullPacking, wrapBin_empty]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, Set.empty_subset S⟩
  · rw [hfp]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · ext x
      simp only [Set.sUnion_image, Set.mem_iUnion, Set.mem_singleton_iff]
      exact ⟨fun ⟨v, hv, hxv⟩ ↦ hxv ▸ hv, fun hx ↦ ⟨x, hx, rfl⟩⟩
    · rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ hne
      dsimp only [Function.onFun, id]
      rw [Set.disjoint_singleton]
      exact fun hab ↦ hne (hab ▸ rfl)
    · rintro ⟨v, _, hv⟩
      exact Set.singleton_ne_empty v hv
    · rintro _ ⟨v, hv, rfl⟩
      simpa [binWeight] using (hw_range v hv).2
  · simp [wrapBin_empty]
  · simp [wrapBin_empty]
  · simp [wrapBin_empty]
  · simp [wrapBin_empty]
  · intro _ _ hB
    simp [wrapBin_empty] at hB
  · refine ⟨fun _ ↦ hU_ne.choose, ?_, fun _ h ↦ h.elim⟩
    simp only [wrapBin_empty, Set.union_empty, Set.sUnion_empty]
    exact ⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
  · simp

/-- Partial correctness and `3/2`-approximation guarantee of Berghammer and Reuter's bin-packing
algorithm (framed Hoare triple at `main.tex:1700-1715`). -/
theorem bp_hoare {α : Type u} {U S L : Set α} {w : α → ℝ} {c : ℕ}
    (hU_fin : U.Finite) (hU_ne : U.Nonempty)
    (hw_range : ∀ u ∈ U, 0 < w u ∧ w u ≤ (c : ℝ))
    (hS_small : ∀ u ∈ S, w u ≤ (c : ℝ) / 2)
    (hL_large : ∀ u ∈ L, (c : ℝ) / 2 < w u)
    (hSL_union : S ∪ L = U) :
    HoareTriple (fun _ ↦ True) (bpProg U S L w c)
      (fun st ↦ IsBinPacking U w c st.P ∧
        ∀ Q, IsBinPacking U w c Q → (st.P.ncard : ℝ) ≤ (3 / 2 : ℝ) * (Q.ncard : ℝ)) := by
  refine hoare_seq (M := fun st ↦ Inv3 U w c S L st.P₁ st.P₂ st.B₁ st.B₂ st.V) ?_ ?_
  · exact hoare_basic_of fun _ _ ↦ inv3_init hU_ne hw_range
  · refine hoare_seq
      (M := fun st ↦ Inv3 U w c S L st.P₁ st.P₂ st.B₁ st.B₂ st.V ∧ ¬ (st.V ∩ S).Nonempty)
      (hoare_while ?_) ?_
    · refine hoare_seq
        (M := fun st ↦
          Inv3 U w c S L st.P₁ st.P₂ st.B₁ st.B₂ st.V ∧ st.u ∈ st.V ∧
            (st.B₁.Nonempty → st.u ∈ S) ∧ (st.B₁ = ∅ → (st.V ∩ L).Nonempty → st.u ∈ L))
        ?_ ?_
      · refine hoare_cond ?_ ?_
        · refine hoare_basic_of fun st ⟨⟨hinv3, hVS⟩, hB₁⟩ ↦ ?_
          have hmem : pickOr st.u (st.V ∩ S) ∈ st.V ∩ S := pickOr_mem hVS
          exact ⟨hinv3, hmem.1, fun _ ↦ hmem.2, fun h _ ↦ (Set.nonempty_iff_ne_empty.mp hB₁ h).elim⟩
        · refine hoare_cond ?_ ?_
          · refine hoare_basic_of fun st ⟨⟨⟨hinv3, _⟩, hB₁⟩, hVL⟩ ↦ ?_
            have hmem : pickOr st.u (st.V ∩ L) ∈ st.V ∩ L := pickOr_mem hVL
            exact ⟨hinv3, hmem.1, fun h ↦ (hB₁ h).elim, fun _ _ ↦ hmem.2⟩
          · refine hoare_basic_of fun st ⟨⟨⟨hinv3, hVS⟩, hB₁⟩, hVL⟩ ↦ ?_
            have hmem : pickOr st.u (st.V ∩ S) ∈ st.V ∩ S := pickOr_mem hVS
            exact ⟨hinv3, hmem.1, fun h ↦ (hB₁ h).elim, fun _ h ↦ (hVL h).elim⟩
      · refine hoare_seq
          (M := fun st ↦
            (binWeight w st.B₁ + w st.u ≤ (c : ℝ) →
              Inv3 U w c S L st.P₁ st.P₂ (st.B₁ ∪ {st.u}) st.B₂ st.V) ∧
            (¬ binWeight w st.B₁ + w st.u ≤ (c : ℝ) → binWeight w st.B₂ + w st.u ≤ (c : ℝ) →
              Inv3 U w c S L (st.P₁ ∪ wrapBin st.B₁) st.P₂ ∅ (st.B₂ ∪ {st.u}) st.V) ∧
            (¬ binWeight w st.B₁ + w st.u ≤ (c : ℝ) → ¬ binWeight w st.B₂ + w st.u ≤ (c : ℝ) →
              Inv3 U w c S L (st.P₁ ∪ wrapBin st.B₁) (st.P₂ ∪ wrapBin st.B₂) ∅ {st.u} st.V))
          ?_ ?_
        · exact hoare_basic_of fun st ⟨hinv3, huV, hch1, hch2⟩ ↦
            inv3_after_pick hU_fin hw_range hS_small hinv3 huV ⟨hch1, hch2⟩
        · refine hoare_cond ?_ ?_
          · exact hoare_basic_of fun st ⟨hcases, hfit1⟩ ↦ hcases.1 hfit1
          · refine hoare_seq
              (M := fun st ↦ Inv3 U w c S L (st.P₁ ∪ wrapBin st.B₁) st.P₂ ∅ st.B₂ st.V) ?_ ?_
            · refine hoare_cond ?_ ?_
              · exact hoare_basic_of fun st ⟨⟨hcases, hof1⟩, hfit2⟩ ↦ hcases.2.1 hof1 hfit2
              · exact hoare_seq
                  (M := fun st ↦ Inv3 U w c S L (st.P₁ ∪ wrapBin st.B₁) st.P₂ ∅ {st.u} st.V)
                  (hoare_basic_of fun st ⟨⟨hcases, hof1⟩, hof2⟩ ↦ hcases.2.2 hof1 hof2)
                  (hoare_basic_of fun _ h ↦ h)
            · exact hoare_seq
                (M := fun st ↦ Inv3 U w c S L st.P₁ st.P₂ ∅ st.B₂ st.V)
                (hoare_basic_of fun _ h ↦ h) (hoare_basic_of fun _ h ↦ h)
    · refine hoare_basic_of fun st ⟨hinv3, hVS⟩ ↦ ?_
      have hVS_empty : st.V ∩ S = ∅ := Set.not_nonempty_iff_eq_empty.mp hVS
      refine ⟨hinv3.1.1.1, fun Q hQ ↦
        approx_of_inv2 hU_fin hU_ne hw_range hL_large hSL_union hVS_empty hinv3.1 hQ⟩

/-- Termination of Berghammer and Reuter's bin-packing algorithm. -/
theorem bp_terminates {α : Type u} {U S L : Set α} {w : α → ℝ} {c : ℕ}
    (hU_fin : U.Finite) (hU_ne : U.Nonempty)
    (hw_range : ∀ u ∈ U, 0 < w u ∧ w u ≤ (c : ℝ))
    (hS_small : ∀ u ∈ S, w u ≤ (c : ℝ) / 2) :
    Terminates (fun _ ↦ True) (bpProg U S L w c) := by
  refine terminates_seq (M := fun st ↦ Inv3 U w c S L st.P₁ st.P₂ st.B₁ st.B₂ st.V)
    (hoare_basic_of fun _ _ ↦ inv3_init hU_ne hw_range) (terminates_basic _ _) ?_
  refine terminates_seq (M := fun _ ↦ True) (hoare_true _ _) ?_ (terminates_basic _ _)
  refine terminates_while_nat (fun st ↦ st.V.ncard) ?_
  intro st hinv3 hVS
  have hV_fin : st.V.Finite := hU_fin.subset fun v hv ↦ mem_U_of_mem_V hinv3.1.1 hv
  -- Execute the object-selection conditional.
  have hstep_pick :
      ∃ u, u ∈ st.V ∧ (st.B₁.Nonempty → u ∈ S) ∧ (st.B₁ = ∅ → (st.V ∩ L).Nonempty → u ∈ L) ∧
        BigStep
          (.cond (fun s ↦ s.B₁.Nonempty)
            (.basic fun s ↦ { s with u := pickOr s.u (s.V ∩ S) })
            (.cond (fun s ↦ (s.V ∩ L).Nonempty)
              (.basic fun s ↦ { s with u := pickOr s.u (s.V ∩ L) })
              (.basic fun s ↦ { s with u := pickOr s.u (s.V ∩ S) })))
          st { st with u := u } := by
    by_cases hB₁ : st.B₁.Nonempty
    · have hmem : pickOr st.u (st.V ∩ S) ∈ st.V ∩ S := pickOr_mem hVS
      exact ⟨pickOr st.u (st.V ∩ S), hmem.1, fun _ ↦ hmem.2,
        fun h _ ↦ (Set.nonempty_iff_ne_empty.mp hB₁ h).elim, .condTrue hB₁ (.basic _ st)⟩
    · by_cases hVL : (st.V ∩ L).Nonempty
      · have hmem : pickOr st.u (st.V ∩ L) ∈ st.V ∩ L := pickOr_mem hVL
        exact ⟨pickOr st.u (st.V ∩ L), hmem.1, fun h ↦ (hB₁ h).elim, fun _ _ ↦ hmem.2,
          .condFalse hB₁ (.condTrue hVL (.basic _ st))⟩
      · have hmem : pickOr st.u (st.V ∩ S) ∈ st.V ∩ S := pickOr_mem hVS
        exact ⟨pickOr st.u (st.V ∩ S), hmem.1, fun h ↦ (hB₁ h).elim, fun _ h ↦ (hVL h).elim,
          .condFalse hB₁ (.condFalse hVL (.basic _ st))⟩
  obtain ⟨u, huV, hch1, hch2, hpick_bs⟩ := hstep_pick
  have hcases := inv3_after_pick hU_fin hw_range hS_small hinv3 huV ⟨hch1, hch2⟩
  let st1 : BPState α := { st with u := u }
  let st2 : BPState α := { st1 with V := st1.V \ {u} }
  have hlt_V : (st.V \ {u}).ncard < st.V.ncard := by
    have hss : st.V \ {u} ⊂ st.V :=
      Set.ssubset_iff_subset_ne.mpr ⟨Set.sdiff_subset, fun heq ↦ (heq.symm ▸ huV).2 rfl⟩
    exact Set.ncard_lt_ncard hss hV_fin
  by_cases hfit1 : binWeight w st.B₁ + w u ≤ (c : ℝ)
  · refine ⟨{ st2 with B₁ := st2.B₁ ∪ {u} }, ?_, hcases.1 hfit1, hlt_V⟩
    exact .seq hpick_bs (.seq (.basic _ st1) (.condTrue hfit1 (.basic _ st2)))
  · by_cases hfit2 : binWeight w st.B₂ + w u ≤ (c : ℝ)
    · let st3 : BPState α := { st2 with B₂ := st2.B₂ ∪ {u} }
      let st4 : BPState α := { st3 with P₁ := st3.P₁ ∪ wrapBin st3.B₁ }
      refine ⟨{ st4 with B₁ := ∅ }, ?_, hcases.2.1 hfit1 hfit2, hlt_V⟩
      exact .seq hpick_bs (.seq (.basic _ st1)
        (.condFalse hfit1 (.seq (.condTrue hfit2 (.basic _ st2))
          (.seq (.basic _ st3) (.basic _ st4)))))
    · let st3a : BPState α := { st2 with P₂ := st2.P₂ ∪ wrapBin st2.B₂ }
      let st3 : BPState α := { st3a with B₂ := {u} }
      let st4 : BPState α := { st3 with P₁ := st3.P₁ ∪ wrapBin st3.B₁ }
      refine ⟨{ st4 with B₁ := ∅ }, ?_, hcases.2.2 hfit1 hfit2, hlt_V⟩
      exact .seq hpick_bs (.seq (.basic _ st1)
        (.condFalse hfit1 (.seq (.condFalse hfit2 (.seq (.basic _ st2) (.basic _ st3a)))
          (.seq (.basic _ st3) (.basic _ st4)))))

/-- Total correctness of Berghammer and Reuter's `3/2`-approximation bin-packing algorithm. -/
theorem bp_total {α : Type u} {U S L : Set α} {w : α → ℝ} {c : ℕ}
    (hU_fin : U.Finite) (hU_ne : U.Nonempty)
    (hw_range : ∀ u ∈ U, 0 < w u ∧ w u ≤ (c : ℝ))
    (hS_small : ∀ u ∈ S, w u ≤ (c : ℝ) / 2)
    (hL_large : ∀ u ∈ L, (c : ℝ) / 2 < w u)
    (hSL_union : S ∪ L = U) :
    TotalTriple (fun _ ↦ True) (bpProg U S L w c)
      (fun st ↦ IsBinPacking U w c st.P ∧
        ∀ Q, IsBinPacking U w c Q → (st.P.ncard : ℝ) ≤ (3 / 2 : ℝ) * (Q.ncard : ℝ)) :=
  totalTriple_of_hoare_terminates
    (bp_hoare hU_fin hU_ne hw_range hS_small hL_large hSL_union)
    (bp_terminates hU_fin hU_ne hw_range hS_small)

/-- Non-degenerate intended-domain witness for `bp_total` with capacity `c = 4` and 4 items of
weights `3, 3, 2, 1` (`L = {0, 1}`, `S = {2, 3}`). -/
theorem bp_nonvacuous_witness :
    ∃ (S L : Set (Fin 4)) (w : Fin 4 → ℝ) (st : BPState (Fin 4)),
      (∀ u ∈ (Set.univ : Set (Fin 4)), 0 < w u ∧ w u ≤ (4 : ℝ)) ∧
      (∀ u ∈ S, w u ≤ (4 : ℝ) / 2) ∧ (∀ u ∈ L, (4 : ℝ) / 2 < w u) ∧
      S ∪ L = Set.univ ∧ S ∩ L = ∅ ∧
      BigStep (bpProg Set.univ S L w 4) ⟨∅, ∅, ∅, ∅, ∅, 0, ∅⟩ st ∧
      IsBinPacking Set.univ w 4 st.P ∧
      ∀ Q, IsBinPacking Set.univ w 4 Q → (st.P.ncard : ℝ) ≤ (3 / 2 : ℝ) * (Q.ncard : ℝ) := by
  let S : Set (Fin 4) := {2, 3}
  let L : Set (Fin 4) := {0, 1}
  let w : Fin 4 → ℝ
    | 0 => 3
    | 1 => 3
    | 2 => 2
    | 3 => 1
  have hw : ∀ u ∈ (Set.univ : Set (Fin 4)), 0 < w u ∧ w u ≤ (4 : ℝ) := by
    intro u _
    fin_cases u <;> norm_num [w]
  have hS : ∀ u ∈ S, w u ≤ (4 : ℝ) / 2 := by
    intro u hu
    rcases hu with rfl | rfl <;> norm_num [w]
  have hL : ∀ u ∈ L, (4 : ℝ) / 2 < w u := by
    intro u hu
    rcases hu with rfl | rfl <;> norm_num [w]
  have hunion : S ∪ L = Set.univ := by
    ext x
    simp only [S, L, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ,
      iff_true]
    fin_cases x <;> decide
  have hdisj : S ∩ L = ∅ := by
    ext x
    simp only [S, L, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false]
    fin_cases x <;> decide
  obtain ⟨st, hstep, hbp, happrox⟩ :=
    (bp_total (Set.toFinite _) ⟨0, trivial⟩ hw hS hL hunion).run
      (s := ⟨∅, ∅, ∅, ∅, ∅, 0, ∅⟩) trivial
  exact ⟨S, L, w, st, hw, hS, hL, hunion, hdisj, hstep, hbp, happrox⟩

end Papers.arxiv_2104_13851.BinPacking
