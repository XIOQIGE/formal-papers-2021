module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew McGregor, David Tench, Hoa T. Vu,
   "Maximum Coverage in the Data Stream Model: Parameterized and Generalized", arXiv:2102.08476,
   https://arxiv.org/abs/2102.08476. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08476.Defs
public import Papers.arxiv_2102_08476.L0Sampler
public import CslibFrontier.Computability.Streaming.Basic

import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import CslibFrontier.Probability.PairwiseIndependentHash
import CslibFrontier.Probability.PairwiseIndependentHash.Affine
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Algorithms on Insert-Delete Streams (Section 6.1 & `theorem:deletion-exact`)

This module formalizes Section 6.1 (`main.tex:592-637`) and Theorem `theorem:deletion-exact`
(`main.tex:348-350`) of McGregor, Tench, and Vu (arXiv:2102.08476):

* `IsGoodSet` (`main.tex:597-599`) and `HasColorSet` (`main.tex:595`).
* `lemma_rep` (`lem:rep`, `main.tex:604-606`): replacing any family of good sets by same-colored
  replacements never decreases either coverage or unique coverage.
* `lemma_prob` (`lem:prob`, `main.tex:615-617`): under a pairwise independent coloring into
  `c ≥ 10 d² k` colors, at least `4 |C'| / 5` sets in `C' ⊆ C` are good with probability at
  least `1 / 2`.
* `theorem_deletion_coloring` (`main.tex:625-626`): repeating random coloring and replacement
  `O(log k)` times produces a subcollection containing optimal solutions for both `MC` and `UC`.
* `theorem_deletion_exact_mc` & `theorem_deletion_exact_uc` (`theorem:deletion-exact`,
  `main.tex:348-350`): concrete one-pass randomized `Õ(d^{2d} k^d)`-space turnstile streaming
  algorithms solving exact `Max Coverage` and exact `Max Unique Coverage` on `d`-bounded
  insert-delete streams.
-/

namespace Papers.arxiv_2102_08476

open Finset
open Cslib.Streaming
open Cslib.Probability

public section

/-! ### Turnstile Specifications & Color-Replacement Lemmas (`lem:rep`, `lem:prob`) -/

section ColoringLemmas

/-- Predicate stating that every set updated in a turnstile stream has size at most `d`. -/
@[expose] def TurnstileSizeLE {α : Type*} (d : ℕ) (s : List (StreamUpdate α)) : Prop :=
  ∀ u ∈ s, u.2.card ≤ d

/-- Exact `Max Coverage` streaming relation on valid insert-delete (turnstile) streams. -/
@[expose] def TurnstileMaxCoverageExactRel {α : Type*} [DecidableEq α] (k : ℕ)
    (P : List (StreamUpdate α) → Prop) : List (StreamUpdate α) → Finset (Finset α) → Prop :=
  fun s C =>
    ValidTurnstileStream s → P s →
      C ⊆ activeSets s ∧ C.card ≤ k ∧ (covered C).card = maxCoverage k (activeSets s)

/-- Exact `Max Unique Coverage` streaming relation on valid insert-delete (turnstile) streams. -/
@[expose] def TurnstileMaxUniqueCoverageExactRel {α : Type*} [DecidableEq α] (k : ℕ)
    (P : List (StreamUpdate α) → Prop) : List (StreamUpdate α) → Finset (Finset α) → Prop :=
  fun s C =>
    ValidTurnstileStream s → P s →
      C ⊆ activeSets s ∧ C.card ≤ k ∧ (uniquelyCovered C).card = maxUniqueCoverage k (activeSets s)

/-- A set `S` has color set `P` under coloring `col` if all elements of `S` receive distinct
colors and their image under `col` equals `P` (`main.tex:595`). -/
@[expose] def HasColorSet {α γ : Type*} [DecidableEq γ] (col : α → γ) (S : Finset α)
    (P : Finset γ) : Prop :=
  Set.InjOn col (S : Set α) ∧ S.image col = P

/-- Decidability of `HasColorSet` on finite sets. -/
instance instDecidableHasColorSet {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (col : α → γ) (S : Finset α) (P : Finset γ) : Decidable (HasColorSet col S P) :=
  decidable_of_iff ((∀ x ∈ S, ∀ y ∈ S, col x = col y → x = y) ∧ S.image col = P) Iff.rfl

/-- **Good set definition (`main.tex:597-599`)**: a set `S ∈ C` is good with respect to `C` under
coloring `col` if its elements receive distinct colors that are also disjoint from the colors of
all elements in `covered C \ S`. -/
@[expose] def IsGoodSet {α γ : Type*} [DecidableEq α] (col : α → γ)
    (C : Finset (Finset α)) (S : Finset α) : Prop :=
  S ∈ C ∧ Set.InjOn col (S : Set α) ∧ ∀ x ∈ S, ∀ y ∈ covered C \ S, col x ≠ col y

/-- Decidability of `IsGoodSet` on finite collections of finite sets. -/
instance instDecidableIsGoodSet {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (col : α → γ) (C : Finset (Finset α)) (S : Finset α) : Decidable (IsGoodSet col C S) :=
  decidable_of_iff
    (S ∈ C ∧ (∀ x ∈ S, ∀ y ∈ S, col x = col y → x = y) ∧
      ∀ x ∈ S, ∀ y ∈ covered C \ S, col x ≠ col y) Iff.rfl

theorem card_eq_of_hasColorSet {α γ : Type*} [DecidableEq γ] {col : α → γ}
    {S T : Finset α} {P : Finset γ} (hS : HasColorSet col S P) (hT : HasColorSet col T P) :
    T.card = S.card := by
  rw [← card_image_of_injOn hT.1, hT.2, ← hS.2, card_image_of_injOn hS.1]

private theorem mem_uc_iff_exists_unique {α : Type*} [DecidableEq α] {C : Finset (Finset α)}
    {x : α} : x ∈ uniquelyCovered C ↔ ∃ S ∈ C, x ∈ S ∧ ∀ T ∈ C, x ∈ T → T = S := by
  rw [mem_uniquelyCovered, multiplicity_eq_card_filter, card_eq_one]
  constructor
  · rintro ⟨S, hS⟩
    have hmem : S ∈ C.filter fun T => x ∈ T := hS ▸ mem_singleton_self S
    exact ⟨S, (mem_filter.mp hmem).1, (mem_filter.mp hmem).2, fun T hTC hxT =>
      mem_singleton.mp (hS ▸ mem_filter.mpr ⟨hTC, hxT⟩)⟩
  · rintro ⟨S, hSC, hxS, huniq⟩
    refine ⟨S, ext fun T => ?_⟩
    simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨hTC, hxT⟩ => huniq T hTC hxT, fun h => h ▸ ⟨hSC, hxS⟩⟩

/-- **Lemma (`lem:rep`, `main.tex:604-606`)**: Removing any subcollection `G ⊆ C` of sets that are
good with respect to `C` and replacing each `S ∈ G` by a same-colored replacement `r S` yields a
collection `C' = (C \ G) ∪ G.image r` of size at most `#C` that covers at least as many elements
and uniquely covers at least as many elements as `C`. -/
theorem lemma_rep {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    {col : α → γ} {C G : Finset (Finset α)} (hGC : G ⊆ C)
    (hgood : ∀ S ∈ G, IsGoodSet col C S)
    (r : Finset α → Finset α) (hr : ∀ S ∈ G, HasColorSet col (r S) (S.image col)) :
    let C' := (C \ G) ∪ G.image r
    C'.card ≤ C.card ∧
    (covered C).card ≤ (covered C').card ∧
    (uniquelyCovered C).card ≤ (uniquelyCovered C').card := by
  set C' : Finset (Finset α) := (C \ G) ∪ G.image r
  have hcard_le : C'.card ≤ C.card := by
    have hsplit : (C \ G).card + G.card = C.card := card_sdiff_add_card_eq_card hGC
    calc C'.card ≤ (C \ G).card + (G.image r).card := card_union_le _ _
      _ ≤ (C \ G).card + G.card := Nat.add_le_add_left card_image_le _
      _ = C.card := hsplit
  have hinj_G : Set.InjOn col (covered G : Set α) := by
    intro x hx y hy hcol
    by_contra hne
    obtain ⟨S, hSG, hxS⟩ := mem_covered.mp hx
    have hSgood := hgood S hSG
    by_cases hyS : y ∈ S
    · exact hne (hSgood.2.1 hxS hyS hcol)
    · have hyC : y ∈ covered C := covered_mono hGC hy
      exact hSgood.2.2 x hxS y (mem_sdiff.mpr ⟨hyC, hyS⟩) hcol
  set R₀ : Finset γ := (covered G).image col
  set R₁ : Finset γ := (covered C \ covered G).image col
  have hdisj_R : Disjoint R₀ R₁ := by
    rw [disjoint_left]
    intro c hc₀ hc₁
    obtain ⟨x, hxG, rfl⟩ := mem_image.mp hc₀
    obtain ⟨y, hyCG, hcol_eq⟩ := mem_image.mp hc₁
    obtain ⟨S, hSG, hxS⟩ := mem_covered.mp hxG
    have hynotS : y ∉ S := fun hyS => (mem_sdiff.mp hyCG).2 (mem_covered.mpr ⟨S, hSG, hyS⟩)
    exact (hgood S hSG).2.2 x hxS y (mem_sdiff.mpr ⟨(mem_sdiff.mp hyCG).1, hynotS⟩) hcol_eq.symm
  have hcov_stay : covered C \ covered G ⊆ covered C' := by
    intro y hy
    obtain ⟨hyC, hyG⟩ := mem_sdiff.mp hy
    obtain ⟨T, hTC, hyT⟩ := mem_covered.mp hyC
    have hTnotG : T ∉ G := fun hTG => hyG (mem_covered.mpr ⟨T, hTG, hyT⟩)
    exact mem_covered.mpr ⟨T, mem_union_left _ (mem_sdiff.mpr ⟨hTC, hTnotG⟩), hyT⟩
  have hcov_ge : (covered C).card ≤ (covered C').card := by
    let A₁ : Finset α := covered C \ covered G
    let A₀ : Finset α := (covered C').filter fun z => col z ∈ R₀
    have hdisj_A : Disjoint A₁ A₀ := by
      rw [disjoint_left]
      intro z hz1 hz0
      have hc1 : col z ∈ R₁ := mem_image_of_mem col hz1
      have hc0 : col z ∈ R₀ := (mem_filter.mp hz0).2
      exact disjoint_left.mp hdisj_R hc0 hc1
    have hsub_C' : A₁ ∪ A₀ ⊆ covered C' :=
      union_subset hcov_stay (filter_subset _ _)
    have hR₀_sub : R₀ ⊆ A₀.image col := by
      intro c hc
      obtain ⟨x, hxG, rfl⟩ := mem_image.mp hc
      obtain ⟨S, hSG, hxS⟩ := mem_covered.mp hxG
      have hcol_mem : col x ∈ (r S).image col := by
        rw [(hr S hSG).2]; exact mem_image_of_mem col hxS
      obtain ⟨z, hzrS, hcol_z⟩ := mem_image.mp hcol_mem
      have hzC' : z ∈ covered C' :=
        mem_covered.mpr ⟨r S, mem_union_right _ (mem_image_of_mem r hSG), hzrS⟩
      exact mem_image.mpr ⟨z, mem_filter.mpr ⟨hzC', hcol_z.symm ▸ hc⟩, hcol_z⟩
    have hA₀_ge : (covered G).card ≤ A₀.card := by
      calc (covered G).card = R₀.card := (card_image_of_injOn hinj_G).symm
        _ ≤ (A₀.image col).card := card_le_card hR₀_sub
        _ ≤ A₀.card := card_image_le
    have hsplit_C : (covered C \ covered G).card + (covered G).card = (covered C).card :=
      card_sdiff_add_card_eq_card (covered_mono hGC)
    calc (covered C).card = A₁.card + (covered G).card := hsplit_C.symm
      _ ≤ A₁.card + A₀.card := Nat.add_le_add_left hA₀_ge _
      _ = (A₁ ∪ A₀).card := (card_union_of_disjoint hdisj_A).symm
      _ ≤ (covered C').card := card_le_card hsub_C'
  have huc_ge : (uniquelyCovered C).card ≤ (uniquelyCovered C').card := by
    let U₁ : Finset α := uniquelyCovered C \ covered G
    let U₀ : Finset α := uniquelyCovered C ∩ covered G
    have hU₁_sub : U₁ ⊆ uniquelyCovered C' := by
      intro y hy
      obtain ⟨hyUC, hyNotG⟩ := mem_sdiff.mp hy
      obtain ⟨T₀, hT₀C, hyT₀, huniq⟩ := mem_uc_iff_exists_unique.mp hyUC
      have hT₀notG : T₀ ∉ G := fun hTG => hyNotG (mem_covered.mpr ⟨T₀, hTG, hyT₀⟩)
      have hT₀C' : T₀ ∈ C' := mem_union_left _ (mem_sdiff.mpr ⟨hT₀C, hT₀notG⟩)
      have hcol_R₁ : col y ∈ R₁ :=
        mem_image_of_mem col (mem_sdiff.mpr ⟨uniquelyCovered_subset_covered C hyUC, hyNotG⟩)
      refine mem_uc_iff_exists_unique.mpr ⟨T₀, hT₀C', hyT₀, ?_⟩
      intro T hTC' hyT
      rcases mem_union.mp hTC' with hTCG | hTimg
      · exact huniq T (mem_sdiff.mp hTCG).1 hyT
      · exfalso
        obtain ⟨S, hSG, rfl⟩ := mem_image.mp hTimg
        have hcol_S : col y ∈ S.image col := by
          rw [← (hr S hSG).2]; exact mem_image_of_mem col hyT
        have hcol_R₀ : col y ∈ R₀ := by
          obtain ⟨x, hxS, hcolx⟩ := mem_image.mp hcol_S
          exact mem_image.mpr ⟨x, mem_covered.mpr ⟨S, hSG, hxS⟩, hcolx⟩
        exact disjoint_left.mp hdisj_R hcol_R₀ hcol_R₁
    let B₀ : Finset α := (uniquelyCovered C').filter fun z => col z ∈ R₀
    have hdisj_UB : Disjoint U₁ B₀ := by
      rw [disjoint_left]
      intro z hz1 hz0
      have hc1 : col z ∈ R₁ := mem_image_of_mem col
        (mem_sdiff.mpr ⟨uniquelyCovered_subset_covered C (mem_sdiff.mp hz1).1,
          (mem_sdiff.mp hz1).2⟩)
      exact disjoint_left.mp hdisj_R (mem_filter.mp hz0).2 hc1
    have hU₀_img : U₀.image col ⊆ B₀.image col := by
      intro c hc
      obtain ⟨x, hxU₀, rfl⟩ := mem_image.mp hc
      obtain ⟨hxUC, hxG⟩ := mem_inter.mp hxU₀
      obtain ⟨S₀, hS₀C, hxS₀, huniq⟩ := mem_uc_iff_exists_unique.mp hxUC
      have hS₀G : S₀ ∈ G := by
        obtain ⟨S₁, hS₁G, hxS₁⟩ := mem_covered.mp hxG
        rwa [← huniq S₁ (hGC hS₁G) hxS₁]
      have hcol_rS₀ : col x ∈ (r S₀).image col := by
        rw [(hr S₀ hS₀G).2]; exact mem_image_of_mem col hxS₀
      obtain ⟨z, hzrS₀, hcol_z⟩ := mem_image.mp hcol_rS₀
      have hzUC' : z ∈ uniquelyCovered C' := by
        refine mem_uc_iff_exists_unique.mpr
          ⟨r S₀, mem_union_right _ (mem_image_of_mem r hS₀G), hzrS₀, ?_⟩
        intro T hTC' hzT
        rcases mem_union.mp hTC' with hTCG | hTimg
        · exfalso
          have hTC : T ∈ C := (mem_sdiff.mp hTCG).1
          have hTne : T ≠ S₀ := fun hEq => (mem_sdiff.mp hTCG).2 (hEq ▸ hS₀G)
          by_cases hzS₀ : z ∈ S₀
          · have hzx : z = x := (hgood S₀ hS₀G).2.1 hzS₀ hxS₀ hcol_z
            exact hTne (huniq T hTC (hzx ▸ hzT))
          · exact (hgood S₀ hS₀G).2.2 x hxS₀ z
              (mem_sdiff.mpr ⟨mem_covered.mpr ⟨T, hTC, hzT⟩, hzS₀⟩) hcol_z.symm
        · obtain ⟨S₁, hS₁G, rfl⟩ := mem_image.mp hTimg
          have hcol_S₁ : col x ∈ S₁.image col := by
            rw [← (hr S₁ hS₁G).2, ← hcol_z]; exact mem_image_of_mem col hzT
          obtain ⟨u, huS₁, hcol_u⟩ := mem_image.mp hcol_S₁
          have hux : u = x := hinj_G (mem_covered.mpr ⟨S₁, hS₁G, huS₁⟩) hxG hcol_u
          have hS₁eq : S₁ = S₀ := huniq S₁ (hGC hS₁G) (hux ▸ huS₁)
          rw [hS₁eq]
      have hcol_R₀ : col z ∈ R₀ := by rw [hcol_z]; exact mem_image_of_mem col hxG
      exact mem_image.mpr ⟨z, mem_filter.mpr ⟨hzUC', hcol_R₀⟩, hcol_z⟩
    have hB₀_ge : U₀.card ≤ B₀.card := by
      have hinj_U₀ : Set.InjOn col (U₀ : Set α) :=
        hinj_G.mono (by intro x hx; exact (mem_inter.mp hx).2)
      calc U₀.card = (U₀.image col).card := (card_image_of_injOn hinj_U₀).symm
        _ ≤ (B₀.image col).card := card_le_card hU₀_img
        _ ≤ B₀.card := card_image_le
    have hsplit_UC : U₁.card + U₀.card = (uniquelyCovered C).card :=
      card_sdiff_add_card_inter (uniquelyCovered C) (covered G)
    calc (uniquelyCovered C).card = U₁.card + U₀.card := hsplit_UC.symm
      _ ≤ U₁.card + B₀.card := Nat.add_le_add_left hB₀_ge _
      _ = (U₁ ∪ B₀).card := (card_union_of_disjoint hdisj_UB).symm
      _ ≤ (uniquelyCovered C').card := card_le_card (union_subset hU₁_sub (filter_subset _ _))
  exact ⟨hcard_le, hcov_ge, huc_ge⟩

private theorem dens_biUnion_le_sum' {α β : Type*} [Fintype α] [DecidableEq α]
    (F : Finset β) (bad : β → Finset α) :
    (dens (F.biUnion bad) : ℝ) ≤ ∑ b ∈ F, (dens (bad b) : ℝ) := by
  simp only [Finset.nnratCast_dens, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_biUnion_le) (Nat.cast_nonneg _)

/-- Expected number of bad sets in `C' ⊆ C` under a pairwise independent coloring into
`c ≥ 10 d² k` colors is at most `#C' / 10`. -/
theorem expect_bad_sets_le {ι α γ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq α]
    [Fintype γ] [DecidableEq γ]
    {h_col : ι → α → γ} (hh : IsPairwiseIndependentHash h_col)
    {d k : ℕ} (hc : 10 * d ^ 2 * k ≤ Fintype.card γ)
    {C C' : Finset (Finset α)} (hC'C : C' ⊆ C) (hCk : C.card ≤ k)
    (hCd : ∀ S ∈ C, S.card ≤ d) :
    (∑ θ : ι, ((C'.filter fun S => ¬IsGoodSet (h_col θ) C S).card : ℝ)) / Fintype.card ι ≤
      (C'.card : ℝ) / 10 := by
  classical
  have hcov_card : (covered C).card ≤ d * k := by
    calc (covered C).card ≤ ∑ S ∈ C, S.card := card_covered_le_sum_card C
      _ ≤ ∑ _S ∈ C, d := sum_le_sum hCd
      _ = C.card * d := by simp
      _ ≤ k * d := Nat.mul_le_mul_right d hCk
      _ = d * k := mul_comm k d
  have hcoll_pair : ∀ {x y : α}, x ≠ y →
      (dens (Finset.univ.filter fun θ : ι => h_col θ x = h_col θ y) : ℝ) =
        (1 : ℝ) / Fintype.card γ := by
    intro x y hxy
    have hsplit : (Finset.univ.filter fun θ : ι => h_col θ x = h_col θ y) =
        (Finset.univ : Finset γ).biUnion fun c =>
          Finset.univ.filter fun θ : ι => h_col θ x = c ∧ h_col θ y = c := by
      ext θ; simp only [mem_filter, mem_univ, true_and, mem_biUnion]
      exact ⟨fun h => ⟨h_col θ x, rfl, h.symm⟩, fun ⟨c, h1, h2⟩ => h1.trans h2.symm⟩
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset γ) : Set γ)
        (fun c => Finset.univ.filter fun θ : ι => h_col θ x = c ∧ h_col θ y = c) := by
      intro c₁ _ c₂ _ hne
      rw [Function.onFun, disjoint_left]
      intro θ h1 h2
      exact hne ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
    have hcard_eq : (Finset.univ.filter fun θ : ι => h_col θ x = h_col θ y).card =
        ∑ c : γ, (Finset.univ.filter fun θ : ι => h_col θ x = c ∧ h_col θ y = c).card := by
      rw [hsplit, card_biUnion hdisj]
    have hper (c : γ) :
        (dens (Finset.univ.filter fun θ : ι => h_col θ x = c ∧ h_col θ y = c) : ℝ) =
          (1 : ℝ) / (Fintype.card γ : ℝ) ^ 2 := by
      have h := hh.dens_filter_apply_eq_and_apply_eq hxy c c
      have hR := congrArg (fun q : ℚ≥0 => (q : ℝ)) h
      simpa [sq] using hR
    have hγpos : (0 : ℝ) < Fintype.card γ := by
      by_contra h0
      have hγ0 : Fintype.card γ = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast not_lt.mp h0)
      have := h_col (Classical.arbitrary ι) x
      exact (Fintype.card_eq_zero_iff.mp hγ0).false this
    rw [Finset.nnratCast_dens, hcard_eq, Nat.cast_sum, sum_div]
    calc ∑ c : γ, ((Finset.univ.filter fun θ : ι =>
            h_col θ x = c ∧ h_col θ y = c).card : ℝ) / Fintype.card ι
        = ∑ c : γ, (dens (Finset.univ.filter fun θ : ι =>
            h_col θ x = c ∧ h_col θ y = c) : ℝ) :=
          sum_congr rfl fun c _ => (Finset.nnratCast_dens _).symm
      _ = ∑ _c : γ, ((1 : ℝ) / (Fintype.card γ : ℝ) ^ 2) := sum_congr rfl fun c _ => hper c
      _ = (Fintype.card γ : ℝ) * ((1 : ℝ) / (Fintype.card γ : ℝ) ^ 2) := by simp
      _ = (1 : ℝ) / Fintype.card γ := by field_simp [hγpos.ne']
  have hbad_one (S : Finset α) (hSC : S ∈ C) :
      (dens (Finset.univ.filter fun θ : ι => ¬IsGoodSet (h_col θ) C S) : ℝ) ≤ 1 / 10 := by
    let pairs : Finset (α × α) := (S ×ˢ covered C).filter fun p => p.1 ≠ p.2
    have hsub : (Finset.univ.filter fun θ : ι => ¬IsGoodSet (h_col θ) C S) ⊆
        pairs.biUnion fun p => Finset.univ.filter fun θ : ι => h_col θ p.1 = h_col θ p.2 := by
      intro θ hθ
      have hnot := (mem_filter.mp hθ).2
      unfold IsGoodSet at hnot
      push Not at hnot
      have h := hnot hSC
      by_cases hinj : Set.InjOn (h_col θ) (S : Set α)
      · obtain ⟨x, hxS, y, hyCS, hcol⟩ := h hinj
        have hyC : y ∈ covered C := (mem_sdiff.mp hyCS).1
        have hne : x ≠ y := fun hEq => (mem_sdiff.mp hyCS).2 (hEq ▸ hxS)
        exact mem_biUnion.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hxS, hyC⟩, hne⟩,
          mem_filter.mpr ⟨mem_univ _, hcol⟩⟩
      · unfold Set.InjOn at hinj
        push Not at hinj
        obtain ⟨x, hxS, y, hyS, hcol, hne⟩ := hinj
        have hyC : y ∈ covered C := mem_covered.mpr ⟨S, hSC, hyS⟩
        exact mem_biUnion.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hxS, hyC⟩, hne⟩,
          mem_filter.mpr ⟨mem_univ _, hcol⟩⟩
    have hden_u := dens_biUnion_le_sum' pairs
      (fun p => Finset.univ.filter fun θ : ι => h_col θ p.1 = h_col θ p.2)
    have hpairs_card : pairs.card ≤ d ^ 2 * k := by
      calc pairs.card ≤ (S ×ˢ covered C).card := card_filter_le _ _
        _ = S.card * (covered C).card := card_product _ _
        _ ≤ d * (d * k) := Nat.mul_le_mul (hCd S hSC) hcov_card
        _ = d ^ 2 * k := by ring
    by_cases hp0 : pairs.card = 0
    · have hemp : (Finset.univ.filter fun θ : ι => ¬IsGoodSet (h_col θ) C S) = ∅ := by
        rw [card_eq_zero.mp hp0, biUnion_empty] at hsub
        exact subset_empty.mp hsub
      rw [hemp, dens_empty, NNRat.cast_zero]; norm_num
    · have hdk_pos : 0 < d ^ 2 * k := lt_of_lt_of_le (Nat.pos_of_ne_zero hp0) hpairs_card
      have hγ_pos : (0 : ℝ) < Fintype.card γ :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (by nlinarith : 0 < 10 * d ^ 2 * k) hc)
      calc (dens (Finset.univ.filter fun θ : ι => ¬IsGoodSet (h_col θ) C S) : ℝ)
          ≤ (dens (pairs.biUnion fun p =>
              Finset.univ.filter fun θ : ι => h_col θ p.1 = h_col θ p.2) : ℝ) := by
            exact_mod_cast dens_le_dens hsub
        _ ≤ ∑ p ∈ pairs, (dens (Finset.univ.filter fun θ : ι =>
              h_col θ p.1 = h_col θ p.2) : ℝ) := hden_u
        _ = ∑ _p ∈ pairs, ((1 : ℝ) / Fintype.card γ) :=
            sum_congr rfl fun p hp => hcoll_pair (mem_filter.mp hp).2
        _ = (pairs.card : ℝ) / Fintype.card γ := by simp [div_eq_mul_inv]
        _ ≤ (d ^ 2 * k : ℕ) / (Fintype.card γ : ℝ) := by
            gcongr
        _ ≤ 1 / 10 := by
            rw [div_le_div_iff₀ hγ_pos (by norm_num : (0 : ℝ) < 10)]
            have hcR : (10 * d ^ 2 * k : ℝ) ≤ Fintype.card γ := by exact_mod_cast hc
            push_cast; linarith
  have hswap : ∑ θ : ι, ((C'.filter fun S => ¬IsGoodSet (h_col θ) C S).card : ℝ) =
      ∑ S ∈ C', ((Finset.univ.filter fun θ : ι => ¬IsGoodSet (h_col θ) C S).card : ℝ) := by
    have hnat : ∑ θ : ι, (C'.filter fun S => ¬IsGoodSet (h_col θ) C S).card =
        ∑ S ∈ C', (Finset.univ.filter fun θ : ι => ¬IsGoodSet (h_col θ) C S).card := by
      simp_rw [card_filter]; exact sum_comm
    exact_mod_cast hnat
  rw [hswap, sum_div]
  calc ∑ S ∈ C', ((Finset.univ.filter fun θ : ι => ¬IsGoodSet (h_col θ) C S).card : ℝ) /
          Fintype.card ι
      = ∑ S ∈ C', (dens (Finset.univ.filter fun θ : ι => ¬IsGoodSet (h_col θ) C S) : ℝ) :=
        sum_congr rfl fun _ _ => (Finset.nnratCast_dens _).symm
    _ ≤ ∑ _S ∈ C', (1 / 10 : ℝ) := sum_le_sum fun S hS => hbad_one S (hC'C hS)
    _ = (C'.card : ℝ) / 10 := by simp [div_eq_mul_inv]

/-- **Lemma (`lem:prob`, `main.tex:615-617`)**: Under a pairwise independent coloring into
`c ≥ 10 d² k` colors, for any `C' ⊆ C` with `#C ≤ k` and all sets in `C` of size `≤ d`, the
probability that at least `4 |C'| / 5` sets in `C'` are good with respect to `C` is at least
`1 / 2`. -/
theorem lemma_prob {ι α γ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq α]
    [Fintype γ] [DecidableEq γ]
    {h_col : ι → α → γ} (hh : IsPairwiseIndependentHash h_col)
    {d k : ℕ} (hc : 10 * d ^ 2 * k ≤ Fintype.card γ)
    {C C' : Finset (Finset α)} (hC'C : C' ⊆ C) (hCk : C.card ≤ k)
    (hCd : ∀ S ∈ C, S.card ≤ d) :
    (1 / 2 : ℝ) ≤
      dens (@Finset.filter _ (fun θ : ι =>
        (4 / 5 : ℝ) * (C'.card : ℝ) ≤ (C'.filter fun S => IsGoodSet (h_col θ) C S).card)
        (Classical.decPred _) Finset.univ) := by
  classical
  by_cases hC'0 : C'.card = 0
  · have hall : (Finset.univ.filter fun θ : ι =>
        (4 / 5 : ℝ) * (C'.card : ℝ) ≤ (C'.filter fun S => IsGoodSet (h_col θ) C S).card) =
        Finset.univ := by
      ext θ; simp [hC'0]
    rw [hall, dens_univ]; norm_num
  · have hC'pos : (0 : ℝ) < C'.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC'0)
    have hexp := expect_bad_sets_le hh hc hC'C hCk hCd
    let fail : Finset ι := Finset.univ.filter fun θ =>
      (C'.card : ℝ) / 5 < (C'.filter fun S => ¬IsGoodSet (h_col θ) C S).card
    have hmarkov : (fail.card : ℝ) * ((C'.card : ℝ) / 5) ≤
        ∑ θ : ι, ((C'.filter fun S => ¬IsGoodSet (h_col θ) C S).card : ℝ) := by
      calc (fail.card : ℝ) * ((C'.card : ℝ) / 5)
          = ∑ _θ ∈ fail, ((C'.card : ℝ) / 5) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ θ ∈ fail, ((C'.filter fun S => ¬IsGoodSet (h_col θ) C S).card : ℝ) :=
            sum_le_sum fun θ hθ => (mem_filter.mp hθ).2.le
        _ ≤ ∑ θ : ι, ((C'.filter fun S => ¬IsGoodSet (h_col θ) C S).card : ℝ) :=
            sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
    have hιpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hfail_le : (dens fail : ℝ) ≤ 1 / 2 := by
      rw [Finset.nnratCast_dens, div_le_iff₀ hιpos]
      have h1 := (div_le_iff₀ hιpos).mp hexp
      nlinarith
    let succ : Finset ι := Finset.univ.filter fun θ =>
      (4 / 5 : ℝ) * (C'.card : ℝ) ≤ (C'.filter fun S => IsGoodSet (h_col θ) C S).card
    have hcompl : (Finset.univ \ fail) ⊆ succ := by
      intro θ hθ
      have hnot : ¬((C'.card : ℝ) / 5 < (C'.filter fun S => ¬IsGoodSet (h_col θ) C S).card) :=
        fun h => (mem_sdiff.mp hθ).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hpart : (C'.filter fun S => IsGoodSet (h_col θ) C S).card +
          (C'.filter fun S => ¬IsGoodSet (h_col θ) C S).card = C'.card :=
        Finset.card_filter_add_card_filter_not _
      have hpartR : ((C'.filter fun S => IsGoodSet (h_col θ) C S).card : ℝ) +
          ((C'.filter fun S => ¬IsGoodSet (h_col θ) C S).card : ℝ) = (C'.card : ℝ) := by
        exact_mod_cast hpart
      refine mem_filter.mpr ⟨mem_univ _, by linarith⟩
    have hsd : (Finset.univ \ fail).card + fail.card = Fintype.card ι := by
      simpa only [card_univ] using card_sdiff_add_card_eq_card (subset_univ fail)
    have hsucc_ge : (Fintype.card ι : ℝ) - (fail.card : ℝ) ≤ (succ.card : ℝ) := by
      have h1 : (Finset.univ \ fail).card ≤ succ.card := card_le_card hcompl
      have h1R : ((Finset.univ \ fail).card : ℝ) ≤ succ.card := by exact_mod_cast h1
      have hsdR : ((Finset.univ \ fail).card : ℝ) + (fail.card : ℝ) = Fintype.card ι := by
        exact_mod_cast hsd
      linarith
    rw [Finset.nnratCast_dens] at hfail_le ⊢
    rw [le_div_iff₀ hιpos]
    have h2 := (div_le_iff₀ hιpos).mp hfail_le
    linarith

end ColoringLemmas

/-! ### Multi-Round Coloring Analysis (`main.tex:625-626`) -/

section MultiRoundColoring

private noncomputable def coloringStepPair {ι α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (h_col : ι → α → γ) (sample : ι → Finset γ → Option (Finset α))
    (C₀ : Finset (Finset α)) {T : ℕ} (θ : Fin T → ι) :
    ℕ → Finset (Finset α) × Finset (Finset α)
  | 0 => (C₀, C₀)
  | j + 1 =>
      let pr := coloringStepPair h_col sample C₀ θ j
      if hlt : j < T then
        let t : Fin T := ⟨j, hlt⟩
        let G_j := pr.2.filter fun S => IsGoodSet (h_col (θ t)) pr.1 S
        let r_j (S : Finset α) : Finset α :=
          match sample (θ t) (S.image (h_col (θ t))) with
          | some S' => S'
          | none => S
        ((pr.1 \ G_j) ∪ G_j.image r_j, pr.2 \ G_j)
      else pr

/-- **Section 6.1 Coloring Theorem (`main.tex:625-626`)**: Repeating random pairwise-independent
coloring (into `c ≥ 10 d² k` colors) and color-signature replacement `T` times produces a
subcollection `K_samp ⊆ M` that achieves both `maxCoverage k M` and `maxUniqueCoverage k M`
except with probability at most `2 * (1 / 10) ^ T * k` (i.e. `O(log k)` repetitions suffice). -/
theorem theorem_deletion_coloring {ι α γ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq α]
    [Fintype γ] [DecidableEq γ]
    {h_col : ι → α → γ} (hh : IsPairwiseIndependentHash h_col)
    {T d k : ℕ} (hc : 10 * d ^ 2 * k ≤ Fintype.card γ)
    (M : Finset (Finset α)) (hMd : ∀ S ∈ M, S.card ≤ d)
    (sample : ι → Finset γ → Option (Finset α))
    (hsample_mem : ∀ θ P S, sample θ P = some S → S ∈ M ∧ HasColorSet (h_col θ) S P)
    (hsample_ne : ∀ θ P, (∃ S ∈ M, HasColorSet (h_col θ) S P) → (sample θ P).isSome) :
    let K_samp (θ : Fin T → ι) : Finset (Finset α) :=
      (Finset.univ : Finset (Fin T)).biUnion fun t =>
        (M.image fun S => S.image (h_col (θ t))).biUnion fun P =>
          match sample (θ t) P with
          | some S => {S}
          | none => ∅
    (dens (Finset.univ.filter fun θ : Fin T → ι =>
      maxCoverage k (K_samp θ) ≠ maxCoverage k M ∨
      maxUniqueCoverage k (K_samp θ) ≠ maxUniqueCoverage k M) : ℝ) ≤
      2 * (1 / 10 : ℝ) ^ T * (k : ℝ) := by
  classical
  intro K_samp
  have hK_sub (θ : Fin T → ι) : K_samp θ ⊆ M := by
    intro S hS
    obtain ⟨t, _, hSt⟩ := mem_biUnion.mp hS
    obtain ⟨P, _, hSP⟩ := mem_biUnion.mp hSt
    cases hs : sample (θ t) P with
    | none => simp [hs] at hSP
    | some S' =>
      rw [hs, mem_singleton] at hSP
      exact (hsample_mem (θ t) P S' hs).1 |> fun hm => hSP ▸ hm
  have hsingle (C₀ : Finset (Finset α)) (hC₀M : C₀ ⊆ M) (hC₀k : C₀.card ≤ k) :
      (dens (Finset.univ.filter fun θ : Fin T → ι =>
        ¬∃ C ⊆ K_samp θ, C.card ≤ k ∧
          (covered C₀).card ≤ (covered C).card ∧
          (uniquelyCovered C₀).card ≤ (uniquelyCovered C).card) : ℝ) ≤
        (1 / 10 : ℝ) ^ T * (k : ℝ) := by
    let stepPair := coloringStepPair h_col sample C₀ (T := T)
    have hdep (j : ℕ) (θ₁ θ₂ : Fin T → ι) (heq : ∀ r : Fin T, r.val < j → θ₁ r = θ₂ r) :
        stepPair θ₁ j = stepPair θ₂ j := by
      induction j with
      | zero => rfl
      | succ j ih =>
        simp only [stepPair, coloringStepPair]
        rw [show coloringStepPair h_col sample C₀ θ₁ j = coloringStepPair h_col sample C₀ θ₂ j from
          ih (fun r hr => heq r (Nat.lt_succ_of_lt hr))]
        split_ifs with hlt
        · rw [heq ⟨j, hlt⟩ (Nat.lt_succ_self j)]
        · rfl
    have hinv (θ : Fin T → ι) : ∀ j ≤ T,
        let (C_j, C'_j) := stepPair θ j
        C'_j ⊆ C_j ∧ C_j ⊆ M ∧ C_j.card ≤ k ∧
        (C_j \ C'_j) ⊆ K_samp θ ∧
        (covered C₀).card ≤ (covered C_j).card ∧
        (uniquelyCovered C₀).card ≤ (uniquelyCovered C_j).card := by
      intro j
      induction j with
      | zero =>
        intro _
        simp [stepPair, coloringStepPair, hC₀M, hC₀k]
      | succ j ih =>
        intro hjT
        have hjlt : j < T := Nat.lt_of_succ_le hjT
        obtain ⟨hsub, hCM, hCk, hdiffK, hcov, huc⟩ := ih (Nat.le_of_succ_le hjT)
        set pr := stepPair θ j
        let t : Fin T := ⟨j, hjlt⟩
        set G_j := pr.2.filter fun S => IsGoodSet (h_col (θ t)) pr.1 S
        let r_j (S : Finset α) : Finset α :=
          match sample (θ t) (S.image (h_col (θ t))) with
          | some S' => S'
          | none => S
        have hGsub : G_j ⊆ pr.1 := (filter_subset _ _).trans hsub
        have hr_spec (S : Finset α) (hSG : S ∈ G_j) :
            r_j S ∈ K_samp θ ∧ r_j S ∈ M ∧
              HasColorSet (h_col (θ t)) (r_j S) (S.image (h_col (θ t))) := by
          have hSgood : IsGoodSet (h_col (θ t)) pr.1 S := (mem_filter.mp hSG).2
          have hSM : S ∈ M := hCM (hGsub hSG)
          have hsome := hsample_ne (θ t) (S.image (h_col (θ t))) ⟨S, hSM, hSgood.2.1, rfl⟩
          cases hs : sample (θ t) (S.image (h_col (θ t))) with
          | none => simp [hs] at hsome
          | some S' =>
            have hmem := hsample_mem (θ t) (S.image (h_col (θ t))) S' hs
            have hr_eq : r_j S = S' := by simp [r_j, hs]
            rw [hr_eq]
            refine ⟨?_, hmem.1, hmem.2⟩
            refine mem_biUnion.mpr ⟨t, mem_univ t, mem_biUnion.mpr
              ⟨S.image (h_col (θ t)), mem_image_of_mem _ hSM, ?_⟩⟩
            rw [hs]; exact mem_singleton_self S'
        have hrep := lemma_rep hGsub (fun S hSG => (mem_filter.mp hSG).2) r_j
          (fun S hSG => (hr_spec S hSG).2.2)
        simp only [stepPair, coloringStepPair, hjlt, dite_true]
        refine ⟨?_, ?_, hrep.1.trans hCk, ?_, hcov.trans hrep.2.1, huc.trans hrep.2.2⟩
        · intro S hS
          exact mem_union_left _ (mem_sdiff.mpr ⟨hsub (mem_sdiff.mp hS).1, (mem_sdiff.mp hS).2⟩)
        · refine union_subset (sdiff_subset.trans hCM) ?_
          intro S hS
          obtain ⟨S₀, hS₀G, rfl⟩ := mem_image.mp hS
          exact (hr_spec S₀ hS₀G).2.1
        · intro S hS
          obtain ⟨hSin, hSnot⟩ := mem_sdiff.mp hS
          rcases mem_union.mp hSin with h1 | h2
          · have hnot2 : S ∉ pr.2 := fun h => hSnot (mem_sdiff.mpr ⟨h, (mem_sdiff.mp h1).2⟩)
            exact hdiffK (mem_sdiff.mpr ⟨(mem_sdiff.mp h1).1, hnot2⟩)
          · obtain ⟨S₀, hS₀G, rfl⟩ := mem_image.mp h2
            exact (hr_spec S₀ hS₀G).1
    have hexp : ∀ j ≤ T,
        (∑ θ : Fin T → ι, ((stepPair θ j).2.card : ℝ)) / Fintype.card (Fin T → ι) ≤
          (1 / 10 : ℝ) ^ j * (C₀.card : ℝ) := by
      intro j
      induction j with
      | zero =>
        intro _
        simp [stepPair, coloringStepPair]
      | succ j ih =>
        intro hjT
        have hjlt : j < T := Nat.lt_of_succ_le hjT
        have hprev := ih (Nat.le_of_succ_le hjT)
        let jfin : Fin T := ⟨j, hjlt⟩
        let e := Equiv.piSplitAt jfin (fun _ : Fin T => ι)
        let R_ty := (i : {i : Fin T // i ≠ jfin}) → ι
        have hsum_split :
            ∑ θ : Fin T → ι, ((stepPair θ (j + 1)).2.card : ℝ) =
            ∑ rest : R_ty, ∑ w : ι, ((stepPair (e.symm (w, rest)) (j + 1)).2.card : ℝ) := by
          rw [Fintype.sum_equiv e _ (fun p => ((stepPair (e.symm p) (j + 1)).2.card : ℝ))
            (fun θ => by rw [e.symm_apply_apply]), Fintype.sum_prod_type_right]
        have hsum_prev_split :
            ∑ θ : Fin T → ι, ((stepPair θ j).2.card : ℝ) =
            ∑ rest : R_ty, ∑ w : ι, ((stepPair (e.symm (w, rest)) j).2.card : ℝ) := by
          rw [Fintype.sum_equiv e _ (fun p => ((stepPair (e.symm p) j).2.card : ℝ))
            (fun θ => by rw [e.symm_apply_apply]), Fintype.sum_prod_type_right]
        have hper_rest (rest : R_ty) :
            ∑ w : ι, ((stepPair (e.symm (w, rest)) (j + 1)).2.card : ℝ) ≤
              (1 / 10 : ℝ) * ∑ w : ι, ((stepPair (e.symm (w, rest)) j).2.card : ℝ) := by
          let θ_ref : Fin T → ι := e.symm (Classical.arbitrary ι, rest)
          set pr := stepPair θ_ref j
          have hpr_eq (w : ι) : stepPair (e.symm (w, rest)) j = pr := by
            refine hdep j _ _ fun r hr => ?_
            have hne : r ≠ jfin := fun hEq => by subst hEq; exact lt_irrefl _ hr
            simp [e, θ_ref, Equiv.piSplitAt_symm_apply, hne]
          have hw_eq (w : ι) : e.symm (w, rest) jfin = w := by simp [e, Equiv.piSplitAt_symm_apply]
          obtain ⟨hsub, hCM, hCk, _, _, _⟩ := hinv θ_ref j (Nat.le_of_lt hjlt)
          have hstep_eq (w : ι) :
              (stepPair (e.symm (w, rest)) (j + 1)).2 =
                pr.2.filter fun S => ¬IsGoodSet (h_col w) pr.1 S := by
            simp only [stepPair, coloringStepPair, hjlt, dite_true]
            have h1 : coloringStepPair h_col sample C₀ (e.symm (w, rest)) j = pr := hpr_eq w
            rw [h1, hw_eq w]
            ext S; simp only [mem_sdiff, mem_filter]; tauto
          have hιpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
          have hexp_j := expect_bad_sets_le hh hc hsub hCk (fun S hS => hMd S (hCM hS))
          have hexp_j' := (div_le_iff₀ hιpos).mp hexp_j
          simp_rw [hstep_eq, hpr_eq]
          rw [sum_const, nsmul_eq_mul, card_univ]
          linarith
        have htot_pos : (0 : ℝ) < Fintype.card (Fin T → ι) := Nat.cast_pos.mpr Fintype.card_pos
        rw [hsum_split]
        calc _ ≤ (∑ rest : R_ty, ((1 / 10 : ℝ) *
                ∑ w : ι, ((stepPair (e.symm (w, rest)) j).2.card : ℝ))) /
                Fintype.card (Fin T → ι) :=
              div_le_div_of_nonneg_right (sum_le_sum fun rest _ => hper_rest rest) htot_pos.le
          _ = (1 / 10 : ℝ) * ((∑ θ : Fin T → ι, ((stepPair θ j).2.card : ℝ)) /
                Fintype.card (Fin T → ι)) := by
              rw [← mul_sum, ← hsum_prev_split, mul_div_assoc]
          _ ≤ (1 / 10 : ℝ) * ((1 / 10 : ℝ) ^ j * (C₀.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hprev (by norm_num)
          _ = (1 / 10 : ℝ) ^ (j + 1) * (C₀.card : ℝ) := by rw [pow_succ']; ring
    have hsub_ne : (Finset.univ.filter fun θ : Fin T → ι =>
        ¬∃ C ⊆ K_samp θ, C.card ≤ k ∧
          (covered C₀).card ≤ (covered C).card ∧
          (uniquelyCovered C₀).card ≤ (uniquelyCovered C).card) ⊆
        Finset.univ.filter fun θ : Fin T → ι => 1 ≤ (stepPair θ T).2.card := by
      intro θ hθ
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra hlt1
      have hemp : (stepPair θ T).2 = ∅ := card_eq_zero.mp (by omega)
      obtain ⟨_, _, hCk, hdiffK, hcov, huc⟩ := hinv θ T le_rfl
      rw [hemp, sdiff_empty] at hdiffK
      exact (mem_filter.mp hθ).2 ⟨(stepPair θ T).1, hdiffK, hCk, hcov, huc⟩
    have hmarkov : ((Finset.univ.filter fun θ : Fin T → ι => 1 ≤ (stepPair θ T).2.card).card : ℝ) ≤
        ∑ θ : Fin T → ι, ((stepPair θ T).2.card : ℝ) := by
      calc ((Finset.univ.filter fun θ : Fin T → ι => 1 ≤ (stepPair θ T).2.card).card : ℝ)
          = ∑ _θ ∈ Finset.univ.filter fun θ : Fin T → ι => 1 ≤ (stepPair θ T).2.card, (1 : ℝ) := by
            simp
        _ ≤ ∑ θ ∈ Finset.univ.filter fun θ : Fin T → ι => 1 ≤ (stepPair θ T).2.card,
              ((stepPair θ T).2.card : ℝ) :=
            sum_le_sum fun θ hθ => by exact_mod_cast (mem_filter.mp hθ).2
        _ ≤ ∑ θ : Fin T → ι, ((stepPair θ T).2.card : ℝ) :=
            sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
    have htot_pos : (0 : ℝ) < Fintype.card (Fin T → ι) := Nat.cast_pos.mpr Fintype.card_pos
    calc (dens (Finset.univ.filter fun θ : Fin T → ι =>
            ¬∃ C ⊆ K_samp θ, C.card ≤ k ∧
              (covered C₀).card ≤ (covered C).card ∧
              (uniquelyCovered C₀).card ≤ (uniquelyCovered C).card) : ℝ)
        ≤ (dens (Finset.univ.filter fun θ : Fin T → ι => 1 ≤ (stepPair θ T).2.card) : ℝ) := by
          exact_mod_cast dens_le_dens hsub_ne
      _ ≤ (∑ θ : Fin T → ι, ((stepPair θ T).2.card : ℝ)) / Fintype.card (Fin T → ι) := by
          rw [Finset.nnratCast_dens]
          exact div_le_div_of_nonneg_right hmarkov htot_pos.le
      _ ≤ (1 / 10 : ℝ) ^ T * (C₀.card : ℝ) := hexp T le_rfl
      _ ≤ (1 / 10 : ℝ) ^ T * (k : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hC₀k) (by positivity)
  obtain ⟨C_mc, hCmcM, hCmck, hCmc_eq⟩ := exists_opt_maxCoverage k M
  obtain ⟨C_uc, hCucM, hCuck, hCuc_eq⟩ := exists_opt_maxUniqueCoverage k M
  let badMC : Finset (Fin T → ι) := Finset.univ.filter fun θ =>
    ¬∃ C ⊆ K_samp θ, C.card ≤ k ∧
      (covered C_mc).card ≤ (covered C).card ∧
      (uniquelyCovered C_mc).card ≤ (uniquelyCovered C).card
  let badUC : Finset (Fin T → ι) := Finset.univ.filter fun θ =>
    ¬∃ C ⊆ K_samp θ, C.card ≤ k ∧
      (covered C_uc).card ≤ (covered C).card ∧
      (uniquelyCovered C_uc).card ≤ (uniquelyCovered C).card
  have hsub_all : (Finset.univ.filter fun θ : Fin T → ι =>
      maxCoverage k (K_samp θ) ≠ maxCoverage k M ∨
      maxUniqueCoverage k (K_samp θ) ≠ maxUniqueCoverage k M) ⊆ badMC ∪ badUC := by
    intro θ hθ
    by_contra hnot
    rw [mem_union, not_or] at hnot
    have hmc_ex : ∃ C ⊆ K_samp θ, C.card ≤ k ∧ (covered C_mc).card ≤ (covered C).card ∧
        (uniquelyCovered C_mc).card ≤ (uniquelyCovered C).card := by
      by_contra hc; exact hnot.1 (mem_filter.mpr ⟨mem_univ _, hc⟩)
    have huc_ex : ∃ C ⊆ K_samp θ, C.card ≤ k ∧ (covered C_uc).card ≤ (covered C).card ∧
        (uniquelyCovered C_uc).card ≤ (uniquelyCovered C).card := by
      by_contra hc; exact hnot.2 (mem_filter.mpr ⟨mem_univ _, hc⟩)
    obtain ⟨C₁, hC₁K, hC₁k, hC₁cov, _⟩ := hmc_ex
    obtain ⟨C₂, hC₂K, hC₂k, _, hC₂uc⟩ := huc_ex
    have hmc_eq : maxCoverage k (K_samp θ) = maxCoverage k M :=
      le_antisymm (maxCoverage_mono (hK_sub θ))
        (by rw [← hCmc_eq]; exact hC₁cov.trans (card_covered_le_maxCoverage hC₁K hC₁k))
    have huc_eq : maxUniqueCoverage k (K_samp θ) = maxUniqueCoverage k M :=
      le_antisymm (maxUniqueCoverage_mono (hK_sub θ))
        (by rw [← hCuc_eq]; exact hC₂uc.trans (card_uniquelyCovered_le_maxUniqueCoverage hC₂K hC₂k))
    rcases (mem_filter.mp hθ).2 with h1 | h2
    · exact h1 hmc_eq
    · exact h2 huc_eq
  have hunion : (dens (badMC ∪ badUC) : ℝ) ≤ (dens badMC : ℝ) + (dens badUC : ℝ) := by
    rw [Finset.nnratCast_dens, Finset.nnratCast_dens, Finset.nnratCast_dens, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le badMC badUC)
      (Nat.cast_nonneg _)
  have h1 := hsingle C_mc hCmcM hCmck
  have h2 := hsingle C_uc hCucM hCuck
  have hle : (dens (Finset.univ.filter fun θ : Fin T → ι =>
      maxCoverage k (K_samp θ) ≠ maxCoverage k M ∨
      maxUniqueCoverage k (K_samp θ) ≠ maxUniqueCoverage k M) : ℝ) ≤
      (dens (badMC ∪ badUC) : ℝ) := by exact_mod_cast dens_le_dens hsub_all
  linarith

end MultiRoundColoring

/-! ### One-Pass `Õ(d^{2d} k^d)`-Space Turnstile Algorithm (`theorem:deletion-exact`) -/

section DeletionExactStreaming

/-- Small `≤ d`-element subsets of `Fin n`. -/
abbrev SmallSet (n d : ℕ) : Type :=
  {S : Finset (Fin n) // S.card ≤ d}

/-- Color signatures of size at most `d` over `b_c`-bit color space `Fin b_c → ZMod 2`. -/
abbrev ColorSig (b_c d : ℕ) : Type :=
  {P : Finset (Fin b_c → ZMod 2) // P.card ≤ d}

/-- Pairwise-independent coloring seed mapping `b_n`-bit elements to `b_c`-bit colors. -/
abbrev ColorSeed (b_n b_c : ℕ) : Type :=
  Matrix (Fin b_c) (Fin b_n) (ZMod 2) × (Fin b_c → ZMod 2)

/-- Coloring function induced by `ColorSeed b_n b_c` on `Fin n`. -/
def elemColor {n : ℕ} (b_n b_c : ℕ) (θ : ColorSeed b_n b_c) (x : Fin n) : Fin b_c → ZMod 2 :=
  affineHash θ (finToBits b_n x)

/-- State of the one-pass turnstile coloring + `ℓ₀`-sampler algorithm: one `L0SamplerState` per
round `t : Fin T` and per color signature `P : ColorSig b_c d`. -/
abbrev TurnstileExactState (T b_c d B R_rep q : ℕ) : Type :=
  Fin T → ColorSig b_c d → L0SamplerState B R_rep q

/-- Full randomness seed: `T` independent coloring seeds plus a shared `ℓ₀`-sampler seed. -/
abbrev TurnstileExactSeed (T b_n b_c B R_rep q : ℕ) : Type :=
  (Fin T → ColorSeed b_n b_c) × L0SamplerSeed B R_rep q

/-- Deterministic one-pass turnstile algorithm parameterized by post-processing selector `pick`
(for `Max Coverage` or `Max Unique Coverage`) and seed `(θ, σ)`. -/
noncomputable def turnstileExactDet (n d T b_n b_c B R_rep q N : ℕ)
    (eSmall : SmallSet n d ≃ Fin N)
    (pick : Finset (Finset (Fin n)) → Finset (Finset (Fin n)))
    (seed : TurnstileExactSeed T b_n b_c B R_rep q) :
    Algorithm (TurnstileExactState T b_c d B R_rep q) (StreamUpdate (Fin n))
      (Finset (Finset (Fin n))) where
  init := fun _ _ => l0SamplerZero B R_rep q
  update st u := fun t P =>
    if hle : u.2.card ≤ d then
      if HasColorSet (elemColor b_n b_c (seed.1 t)) u.2 P.1 then
        l0SamplerStep seed.2 (st t P) (if u.1 then 1 else -1) (eSmall ⟨u.2, hle⟩)
      else st t P
    else st t P
  output st :=
    let K_samp : Finset (Finset (Fin n)) :=
      (Finset.univ : Finset (Fin T)).biUnion fun t =>
        (Finset.univ : Finset (ColorSig b_c d)).biUnion fun P =>
          match l0SamplerRecover N seed.2.2 (st t P) with
          | some idx => {(eSmall.symm idx).1}
          | none => ∅
    pick K_samp

private theorem state_turnstileExactDet (n d T b_n b_c B R_rep q N : ℕ)
    (eSmall : SmallSet n d ≃ Fin N)
    (pick : Finset (Finset (Fin n)) → Finset (Finset (Fin n)))
    (seed : TurnstileExactSeed T b_n b_c B R_rep q)
    (s : List (StreamUpdate (Fin n))) (t : Fin T) (P : ColorSig b_c d) :
    (turnstileExactDet n d T b_n b_c B R_rep q N eSmall pick seed).state s t P =
      l0SamplerEval seed.2 (fun idx : Fin N =>
        let S := (eSmall.symm idx).1
        if HasColorSet (elemColor b_n b_c (seed.1 t)) S P.1 then netMultiplicity s S else 0) := by
  let filtUpdates (u : List (StreamUpdate (Fin n))) : List (ℤ × Fin N) :=
    u.filterMap fun x =>
      if hle : x.2.card ≤ d then
        if HasColorSet (elemColor b_n b_c (seed.1 t)) x.2 P.1 then
          some (if x.1 then (1 : ℤ) else -1, eSmall ⟨x.2, hle⟩)
        else none
      else none
  have hfold : (turnstileExactDet n d T b_n b_c B R_rep q N eSmall pick seed).state s t P =
      (filtUpdates s).foldl (fun st p => l0SamplerStep seed.2 st p.1 p.2)
        (l0SamplerZero B R_rep q) := by
    induction s using List.reverseRecOn with
    | nil => simp [Algorithm.state, Algorithm.stateFrom, turnstileExactDet, filtUpdates]
    | append_singleton xs u ih =>
      rw [Algorithm.state_append]
      simp only [Algorithm.stateFrom_cons, Algorithm.stateFrom_nil]
      change (if hle : u.2.card ≤ d then
        if HasColorSet (elemColor b_n b_c (seed.1 t)) u.2 P.1 then
          l0SamplerStep seed.2
            ((turnstileExactDet n d T b_n b_c B R_rep q N eSmall pick seed).state xs t P)
            (if u.1 then 1 else -1) (eSmall ⟨u.2, hle⟩)
        else (turnstileExactDet n d T b_n b_c B R_rep q N eSmall pick seed).state xs t P
      else (turnstileExactDet n d T b_n b_c B R_rep q N eSmall pick seed).state xs t P) = _
      rw [ih]
      simp only [filtUpdates, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
      by_cases hle : u.2.card ≤ d
      · rw [dite_eq_left hle, dite_eq_left hle]
        by_cases hcol : HasColorSet (elemColor b_n b_c (seed.1 t)) u.2 P.1
        · rw [ite_eq_left hcol, ite_eq_left hcol, List.foldl_append, List.foldl_cons,
            List.foldl_nil]
        · rw [ite_eq_right hcol, ite_eq_right hcol, List.append_nil]
      · rw [dite_eq_right hle, dite_eq_right hle, List.append_nil]
  rw [hfold, foldl_l0SamplerStep_eq_eval]
  congr 1
  funext idx
  set S := (eSmall.symm idx).1
  have hsum_eq : ∀ u : List (StreamUpdate (Fin n)),
      ((filtUpdates u).map fun p => if p.2 = idx then p.1 else 0).sum =
        if HasColorSet (elemColor b_n b_c (seed.1 t)) S P.1 then netMultiplicity u S else 0 := by
    intro u
    induction u using List.reverseRecOn with
    | nil => simp [filtUpdates, netMultiplicity_nil]
    | append_singleton xs x ih =>
      simp only [filtUpdates, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
        netMultiplicity_append]
      by_cases hle : x.2.card ≤ d
      · rw [dite_eq_left hle]
        by_cases hcol : HasColorSet (elemColor b_n b_c (seed.1 t)) x.2 P.1
        · rw [ite_eq_left hcol, List.map_append, List.sum_append, ih, List.map_singleton,
            List.sum_singleton]
          have hidx_iff : eSmall ⟨x.2, hle⟩ = idx ↔ x.2 = S := by
            constructor
            · intro h; have := congrArg eSmall.symm h
              rw [eSmall.symm_apply_apply] at this
              exact congrArg Subtype.val this
            · intro h
              have hsub : (⟨x.2, hle⟩ : SmallSet n d) = eSmall.symm idx := Subtype.ext h
              rw [hsub, eSmall.apply_symm_apply]
          by_cases hEq : x.2 = S
          · have hcolS : HasColorSet (elemColor b_n b_c (seed.1 t)) S P.1 := hEq ▸ hcol
            simp only [ite_eq_left (hidx_iff.mpr hEq), ite_eq_left hcolS,
              netMultiplicity_singleton, ite_eq_left hEq]
          · rw [ite_eq_right (fun h => hEq (hidx_iff.mp h)), add_zero]
            split_ifs with hcolS
            · rw [netMultiplicity_singleton, ite_eq_right hEq, add_zero]
            · rfl
        · rw [ite_eq_right hcol, List.append_nil, ih]
          split_ifs with hcolS
          · have hne : x.2 ≠ S := fun h => hcol (h ▸ hcolS)
            rw [netMultiplicity_singleton, ite_eq_right hne, add_zero]
          · rfl
      · rw [dite_eq_right hle, List.append_nil, ih]
        split_ifs with hcolS
        · have hne : x.2 ≠ S := fun h => hle (h ▸ (eSmall.symm idx).2)
          rw [netMultiplicity_singleton, ite_eq_right hne, add_zero]
        · rfl
  exact hsum_eq s

private theorem card_smallSet_le (n d : ℕ) : Fintype.card (SmallSet n d) ≤ (n + 1) ^ d := by
  classical
  rw [Fintype.card_subtype, card_filter_card_le_eq_sum_choose, Fintype.card_fin]
  exact Cslib.sum_range_choose_le_add_one_pow n d

private theorem card_colorSig_le (b_c d : ℕ) :
    Fintype.card (ColorSig b_c d) ≤ (2 ^ b_c + 1) ^ d := by
  classical
  rw [Fintype.card_subtype, card_filter_card_le_eq_sum_choose, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]
  exact Cslib.sum_range_choose_le_add_one_pow (2 ^ b_c) d

private theorem card_Icc_neg_nat (a : ℕ) : (Finset.Icc (-(a : ℤ)) (a : ℤ)).card = 2 * a + 1 := by
  rw [Int.card_Icc]; omega

private theorem sum_abs_netMultiplicity_le {n d N : ℕ} (eSmall : SmallSet n d ≃ Fin N)
    (s : List (StreamUpdate (Fin n))) :
    ∑ i : Fin N, |netMultiplicity s (eSmall.symm i).1| ≤ (s.length : ℤ) := by
  induction s with
  | nil => simp [netMultiplicity_nil]
  | cons u xs ih =>
    have hstep (i : Fin N) : |netMultiplicity (u :: xs) (eSmall.symm i).1| ≤
        |netMultiplicity xs (eSmall.symm i).1| +
          if u.2 = (eSmall.symm i).1 then (1 : ℤ) else 0 := by
      rw [netMultiplicity_cons]
      refine (abs_add_le _ _).trans ?_
      have habs1 : |if u.2 = (eSmall.symm i).1 then (if u.1 then (1 : ℤ) else -1) else 0| =
          if u.2 = (eSmall.symm i).1 then (1 : ℤ) else 0 := by split_ifs <;> norm_num
      linarith
    have hsum_ind : ∑ i : Fin N, (if u.2 = (eSmall.symm i).1 then (1 : ℤ) else 0) ≤ 1 := by
      by_cases hle : u.2.card ≤ d
      · let i₀ := eSmall ⟨u.2, hle⟩
        have heq : ∑ i : Fin N, (if u.2 = (eSmall.symm i).1 then (1 : ℤ) else 0) = 1 := by
          rw [sum_eq_single i₀]
          · simp [i₀]
          · intro i _ hne
            have hne' : u.2 ≠ (eSmall.symm i).1 := fun h => hne (by
              have : (eSmall.symm i) = ⟨u.2, hle⟩ := Subtype.ext h.symm
              simpa [i₀] using congrArg eSmall this)
            rw [ite_eq_right hne']
          · intro h; exact absurd (mem_univ i₀) h
        linarith
      · have heq : ∑ i : Fin N, (if u.2 = (eSmall.symm i).1 then (1 : ℤ) else 0) = 0 :=
          sum_eq_zero fun i _ => ite_eq_right fun (h : u.2 = (eSmall.symm i).1) =>
            hle (h ▸ (eSmall.symm i).2)
        linarith
    calc ∑ i : Fin N, |netMultiplicity (u :: xs) (eSmall.symm i).1|
        ≤ ∑ i : Fin N, (|netMultiplicity xs (eSmall.symm i).1| +
            if u.2 = (eSmall.symm i).1 then (1 : ℤ) else 0) := sum_le_sum fun i _ => hstep i
      _ = (∑ i : Fin N, |netMultiplicity xs (eSmall.symm i).1|) +
            ∑ i : Fin N, (if u.2 = (eSmall.symm i).1 then (1 : ℤ) else 0) := sum_add_distrib
      _ ≤ (xs.length : ℤ) + 1 := by linarith
      _ = ((u :: xs).length : ℤ) := by simp

private theorem spaceLE_turnstileExactDet (n d T b_n b_c B R_rep q N : ℕ) [NeZero q]
    (hN_le : N ≤ (n + 1) ^ d) (eSmall : SmallSet n d ≃ Fin N)
    (pick : Finset (Finset (Fin n)) → Finset (Finset (Fin n)))
    (seed : TurnstileExactSeed T b_n b_c B R_rep q) {m b : ℕ}
    (hb : ((2 * m + 1) * (2 * m * (n + 1) ^ d + 1) * q) ^
      (T * (2 ^ b_c + 1) ^ d * R_rep * (B + 2)) ≤ 2 ^ b) :
    (turnstileExactDet n d T b_n b_c B R_rep q N eSmall pick seed).SpaceLE m b := by
  classical
  have hSig_le : Fintype.card (ColorSig b_c d) ≤ (2 ^ b_c + 1) ^ d := card_colorSig_le b_c d
  let rngA : Finset ℤ := Finset.Icc (-(m : ℤ)) (m : ℤ)
  let rngB : Finset ℤ := Finset.Icc (-((m * N : ℕ) : ℤ)) ((m * N : ℕ) : ℤ)
  let oneSlot : Finset (SlotState q) := rngA ×ˢ (rngB ×ˢ (Finset.univ : Finset (ZMod q)))
  let oneSampler : Finset (L0SamplerState B R_rep q) :=
    Fintype.piFinset fun _ : Fin R_rep => Fintype.piFinset fun _ : Fin (B + 2) => oneSlot
  let Tset : Finset (TurnstileExactState T b_c d B R_rep q) :=
    Fintype.piFinset fun _ : Fin T => Fintype.piFinset fun _ : ColorSig b_c d => oneSampler
  refine Algorithm.spaceLE_of_subset_finset (T := Tset) ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    refine Fintype.mem_piFinset.mpr fun t => Fintype.mem_piFinset.mpr fun P => ?_
    rw [state_turnstileExactDet]
    refine Fintype.mem_piFinset.mpr fun rep => Fintype.mem_piFinset.mpr fun j => ?_
    rw [l0SamplerEval_apply]
    set x : Fin N → ℤ := fun idx =>
      let S := (eSmall.symm idx).1
      if HasColorSet (elemColor b_n b_c (seed.1 t)) S P.1 then netMultiplicity s S else 0
    set W : Finset (Fin N) := Finset.univ.filter fun i =>
      prefixAffineHash B j (seed.2.1 rep) (finToBits B i) = 0
    have hsum_abs : ∑ i : Fin N, |x i| ≤ (s.length : ℤ) := by
      calc ∑ i : Fin N, |x i| ≤ ∑ i : Fin N, |netMultiplicity s (eSmall.symm i).1| := by
            refine sum_le_sum fun i _ => ?_
            simp only [x]; split_ifs <;> simp
        _ ≤ (s.length : ℤ) := sum_abs_netMultiplicity_le eSmall s
    have hA_abs : |∑ i ∈ W, x i| ≤ (m : ℤ) := by
      calc |∑ i ∈ W, x i| ≤ ∑ i ∈ W, |x i| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin N, |x i| := sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
        _ ≤ (s.length : ℤ) := hsum_abs
        _ ≤ (m : ℤ) := by exact_mod_cast hs
    have hB_abs : |∑ i ∈ W, x i * (i.val : ℤ)| ≤ ((m * N : ℕ) : ℤ) := by
      calc |∑ i ∈ W, x i * (i.val : ℤ)| ≤ ∑ i ∈ W, |x i * (i.val : ℤ)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ W, |x i| * (N : ℤ) := by
            refine sum_le_sum fun i _ => ?_
            rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast i.isLt.le) (abs_nonneg _)
        _ = (∑ i ∈ W, |x i|) * (N : ℤ) := (sum_mul W _ _).symm
        _ ≤ (m : ℤ) * (N : ℤ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Int.natCast_nonneg _)
            exact (sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _).trans
              (hsum_abs.trans (by exact_mod_cast hs))
        _ = ((m * N : ℕ) : ℤ) := by push_cast; rfl
    refine mem_product.mpr ⟨?_, mem_product.mpr ⟨?_, mem_univ _⟩⟩
    · rw [slotEval_fst]; exact mem_Icc.mpr (abs_le.mp hA_abs)
    · rw [slotEval_snd_fst]; exact mem_Icc.mpr (abs_le.mp hB_abs)
  · have hA_card : rngA.card = 2 * m + 1 := card_Icc_neg_nat m
    have hB_card : rngB.card ≤ 2 * m * (n + 1) ^ d + 1 := by
      rw [card_Icc_neg_nat (m * N), ← mul_assoc]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left (2 * m) hN_le) 1
    have hslot : oneSlot.card ≤ (2 * m + 1) * (2 * m * (n + 1) ^ d + 1) * q := by
      simp only [oneSlot, card_product, card_univ, ZMod.card, hA_card]
      calc (2 * m + 1) * (rngB.card * q) = (2 * m + 1) * rngB.card * q := by ring
        _ ≤ (2 * m + 1) * (2 * m * (n + 1) ^ d + 1) * q :=
            Nat.mul_le_mul_right q (Nat.mul_le_mul_left _ hB_card)
    have hsamp : oneSampler.card ≤
        ((2 * m + 1) * (2 * m * (n + 1) ^ d + 1) * q) ^ (R_rep * (B + 2)) := by
      have h1 : oneSampler.card = (oneSlot.card ^ (B + 2)) ^ R_rep := by
        simp [oneSampler, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
      rw [h1, ← pow_mul, mul_comm (B + 2) R_rep]
      exact Nat.pow_le_pow_left hslot _
    have hbase1 : 1 ≤ (2 * m + 1) * (2 * m * (n + 1) ^ d + 1) * q := by
      have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
      have h1 : 1 ≤ (2 * m + 1) * (2 * m * (n + 1) ^ d + 1) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      exact Nat.mul_le_mul h1 hq1
    calc Tset.card = (oneSampler.card ^ Fintype.card (ColorSig b_c d)) ^ T := by
          simp [Tset, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
      _ ≤ (((((2 * m + 1) * (2 * m * (n + 1) ^ d + 1) * q) ^ (R_rep * (B + 2))) ^
            Fintype.card (ColorSig b_c d)) ^ T) :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left hsamp _) _
      _ = ((2 * m + 1) * (2 * m * (n + 1) ^ d + 1) * q) ^
            (T * Fintype.card (ColorSig b_c d) * R_rep * (B + 2)) := by
          rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ ((2 * m + 1) * (2 * m * (n + 1) ^ d + 1) * q) ^
            (T * (2 ^ b_c + 1) ^ d * R_rep * (B + 2)) := by
          refine Nat.pow_le_pow_right hbase1 ?_
          exact Nat.mul_le_mul_right (B + 2) (Nat.mul_le_mul_right R_rep
            (Nat.mul_le_mul_left T hSig_le))
      _ ≤ 2 ^ b := hb

private theorem turnstileExact_core (n m d k T R_rep q b b_n b_c B N : ℕ) [Fact (Nat.Prime q)]
    (hmq : m < q) (hN_le : N ≤ (n + 1) ^ d) (hNB : N ≤ 2 ^ B) (hn_bn : n ≤ 2 ^ b_n)
    (hc_ge : 10 * d ^ 2 * k ≤ Fintype.card (Fin b_c → ZMod 2))
    (eSmall : SmallSet n d ≃ Fin N) {δ : ℝ}
    (hδ :
      (T : ℝ) * ((2 ^ b_c + 1) ^ d : ℕ) *
        ((13 / 16 : ℝ) ^ R_rep + ((R_rep * (B + 2) * (n + 1) ^ d : ℕ) : ℝ) / q) +
        2 * (1 / 10 : ℝ) ^ T * (k : ℝ) ≤ δ)
    (hb :
      ((2 * m + 1) * (2 * m * (n + 1) ^ d + 1) * q) ^
        (T * (2 ^ b_c + 1) ^ d * R_rep * (B + 2)) ≤ 2 ^ b)
    (pick : Finset (Finset (Fin n)) → Finset (Finset (Fin n)))
    (R : List (StreamUpdate (Fin n)) → Finset (Finset (Fin n)) → Prop)
    (hpick : ∀ (s : List (StreamUpdate (Fin n))) (K : Finset (Finset (Fin n))),
      ValidTurnstileStream s → TurnstileSizeLE d s → K ⊆ activeSets s →
      maxCoverage k K = maxCoverage k (activeSets s) →
      maxUniqueCoverage k K = maxUniqueCoverage k (activeSets s) →
      R s (pick K)) :
    ∃ (σ : Type) (μ : Randomized σ (StreamUpdate (Fin n)) (Finset (Finset (Fin n)))),
      μ.SpaceLE m b ∧
      μ.Solves δ (fun s C => ValidTurnstileStream s → TurnstileSizeLE d s → R s C) m := by
  classical
  have hcol_pi : IsPairwiseIndependentHash (elemColor (n := n) b_n b_c) :=
    isPairwiseIndependentHash_affineHash.comp (finToBits_injective b_n hn_bn)
  have hSig_le : Fintype.card (ColorSig b_c d) ≤ (2 ^ b_c + 1) ^ d := card_colorSig_le b_c d
  have : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
  let μ : Randomized (TurnstileExactState T b_c d B R_rep q) (StreamUpdate (Fin n))
      (Finset (Finset (Fin n))) :=
    (PMF.uniformOfFintype (TurnstileExactSeed T b_n b_c B R_rep q)).map
      (turnstileExactDet n d T b_n b_c B R_rep q N eSmall pick)
  refine ⟨_, μ, ?_, ?_⟩
  · intro A hA
    rw [PMF.support_map] at hA
    obtain ⟨seed, -, rfl⟩ := hA
    exact spaceLE_turnstileExactDet n d T b_n b_c B R_rep q N hN_le eSmall pick seed hb
  · intro s hs
    rw [Randomized.errorProb_map_uniformOfFintype]
    by_cases hvalid : ValidTurnstileStream s ∧ TurnstileSizeLE d s
    · obtain ⟨hval, hsz⟩ := hvalid
      set M : Finset (Finset (Fin n)) := activeSets s
      have hMd : ∀ S ∈ M, S.card ≤ d := fun S hSM => by
        have hpos : 0 < netMultiplicity s S := mem_activeSets_iff.mp hSM
        by_contra hgt
        have hzero : netMultiplicity s S = 0 :=
          netMultiplicity_eq_zero_of_forall_ne fun u hus hEq => hgt (hEq ▸ hsz u hus)
        omega
      let xOf (θ_t : ColorSeed b_n b_c) (P : ColorSig b_c d) (idx : Fin N) : ℤ :=
        let S := (eSmall.symm idx).1
        if HasColorSet (elemColor b_n b_c θ_t) S P.1 then netMultiplicity s S else 0
      let Kof (seed : TurnstileExactSeed T b_n b_c B R_rep q) : Finset (Finset (Fin n)) :=
        (Finset.univ : Finset (Fin T)).biUnion fun t =>
          (Finset.univ : Finset (ColorSig b_c d)).biUnion fun P =>
            match l0SamplerRecover N seed.2.2 (l0SamplerEval seed.2 (xOf (seed.1 t) P)) with
            | some idx => {(eSmall.symm idx).1}
            | none => ∅
      have hrun_eq (seed : TurnstileExactSeed T b_n b_c B R_rep q) :
          (turnstileExactDet n d T b_n b_c B R_rep q N eSmall pick seed).run s =
            pick (Kof seed) := by
        simp only [Algorithm.run]
        change pick ((Finset.univ : Finset (Fin T)).biUnion fun t =>
          (Finset.univ : Finset (ColorSig b_c d)).biUnion fun P =>
            match l0SamplerRecover N seed.2.2
              ((turnstileExactDet n d T b_n b_c B R_rep q N eSmall pick seed).state s t P) with
            | some idx => {(eSmall.symm idx).1}
            | none => ∅) = pick (Kof seed)
        congr 1
        refine Finset.biUnion_congr rfl fun t _ => Finset.biUnion_congr rfl fun P _ => ?_
        rw [state_turnstileExactDet]
      have hsum_x_lt (θ_t : ColorSeed b_n b_c) (P : ColorSig b_c d) :
          ∑ idx : Fin N, xOf θ_t P idx < (q : ℤ) := by
        have hnet_sum : ∑ idx : Fin N, netMultiplicity s (eSmall.symm idx).1 ≤ (s.length : ℤ) :=
          (sum_le_sum fun i _ => le_abs_self _).trans (sum_abs_netMultiplicity_le eSmall s)
        have hx_le : ∑ idx : Fin N, xOf θ_t P idx ≤
            ∑ idx : Fin N, netMultiplicity s (eSmall.symm idx).1 := by
          refine sum_le_sum fun idx _ => ?_
          simp only [xOf]
          split_ifs
          · exact le_rfl
          · exact hval _
        have hqgt : (s.length : ℤ) < (q : ℤ) := by exact_mod_cast (hs.trans_lt hmq)
        linarith
      let badL0 : Finset (TurnstileExactSeed T b_n b_c B R_rep q) :=
        Finset.univ.filter fun seed =>
          ∃ t : Fin T, ∃ P : ColorSig b_c d,
            (∃ i : Fin N, 0 < xOf (seed.1 t) P i) ∧
            ¬∃ i : Fin N,
              l0SamplerRecover N seed.2.2 (l0SamplerEval seed.2 (xOf (seed.1 t) P)) =
                some i ∧ 0 < xOf (seed.1 t) P i
      let oracleSample (θ_t : ColorSeed b_n b_c) (P_raw : Finset (Fin b_c → ZMod 2)) :
          Option (Finset (Fin n)) :=
        if h : ∃ S ∈ M, HasColorSet (elemColor b_n b_c θ_t) S P_raw then
          some (Classical.choose h)
        else none
      let sampFor (σ : L0SamplerSeed B R_rep q) (θ_t : ColorSeed b_n b_c)
          (P_raw : Finset (Fin b_c → ZMod 2)) : Option (Finset (Fin n)) :=
        if hPd : P_raw.card ≤ d then
          match l0SamplerRecover N σ.2 (l0SamplerEval σ (xOf θ_t ⟨P_raw, hPd⟩)) with
          | some idx =>
              if 0 < xOf θ_t ⟨P_raw, hPd⟩ idx then some (eSmall.symm idx).1
              else oracleSample θ_t P_raw
          | none => oracleSample θ_t P_raw
        else oracleSample θ_t P_raw
      let Kcol (σ : L0SamplerSeed B R_rep q) (θ : Fin T → ColorSeed b_n b_c) :
          Finset (Finset (Fin n)) :=
        (Finset.univ : Finset (Fin T)).biUnion fun t =>
          (M.image fun S => S.image (elemColor b_n b_c (θ t))).biUnion fun P =>
            match sampFor σ (θ t) P with
            | some S => {S}
            | none => ∅
      let badCol : Finset (TurnstileExactSeed T b_n b_c B R_rep q) :=
        Finset.univ.filter fun seed =>
          maxCoverage k (Kcol seed.2 seed.1) ≠ maxCoverage k M ∨
          maxUniqueCoverage k (Kcol seed.2 seed.1) ≠ maxUniqueCoverage k M
      have hbadL0_le : (dens badL0 : ℝ) ≤
          (T : ℝ) * ((2 ^ b_c + 1) ^ d : ℕ) *
            ((13 / 16 : ℝ) ^ R_rep + ((R_rep * (B + 2) * (n + 1) ^ d : ℕ) : ℝ) / q) := by
        set p_l0 : ℝ :=
          (13 / 16 : ℝ) ^ R_rep + ((R_rep * (B + 2) * (n + 1) ^ d : ℕ) : ℝ) / q
        have hper_θ (θ : Fin T → ColorSeed b_n b_c) :
            (dens (Finset.univ.filter fun σ : L0SamplerSeed B R_rep q =>
              ∃ t : Fin T, ∃ P : ColorSig b_c d,
                (∃ i : Fin N, 0 < xOf (θ t) P i) ∧
                ¬∃ i : Fin N,
                  l0SamplerRecover N σ.2 (l0SamplerEval σ (xOf (θ t) P)) =
                    some i ∧ 0 < xOf (θ t) P i) : ℝ) ≤
              (T : ℝ) * ((2 ^ b_c + 1) ^ d : ℕ) * p_l0 := by
          let badTP (tp : Fin T × ColorSig b_c d) : Finset (L0SamplerSeed B R_rep q) :=
            Finset.univ.filter fun σ =>
              (∃ i : Fin N, 0 < xOf (θ tp.1) tp.2 i) ∧
              ¬∃ i : Fin N,
                l0SamplerRecover N σ.2 (l0SamplerEval σ (xOf (θ tp.1) tp.2)) =
                  some i ∧ 0 < xOf (θ tp.1) tp.2 i
          have hsub_tp : (Finset.univ.filter fun σ : L0SamplerSeed B R_rep q =>
              ∃ t : Fin T, ∃ P : ColorSig b_c d,
                (∃ i : Fin N, 0 < xOf (θ t) P i) ∧
                ¬∃ i : Fin N,
                  l0SamplerRecover N σ.2 (l0SamplerEval σ (xOf (θ t) P)) =
                    some i ∧ 0 < xOf (θ t) P i) ⊆
              (Finset.univ : Finset (Fin T × ColorSig b_c d)).biUnion badTP := by
            intro σ hσ
            obtain ⟨t, P, hne, hfail⟩ := (mem_filter.mp hσ).2
            exact mem_biUnion.mpr ⟨(t, P), mem_univ _, mem_filter.mpr ⟨mem_univ _, hne, hfail⟩⟩
          have hper_tp (tp : Fin T × ColorSig b_c d) : (dens (badTP tp) : ℝ) ≤ p_l0 := by
            by_cases hne : ∃ i : Fin N, 0 < xOf (θ tp.1) tp.2 i
            · have hx0 : ∀ i, 0 ≤ xOf (θ tp.1) tp.2 i := fun i => by
                simp only [xOf]; split_ifs
                · exact hval _
                · exact le_rfl
              have hsub1 : badTP tp ⊆ Finset.univ.filter fun σ : L0SamplerSeed B R_rep q =>
                  ¬∃ i : Fin N,
                    l0SamplerRecover N σ.2 (l0SamplerEval σ (xOf (θ tp.1) tp.2)) =
                      some i ∧ 0 < xOf (θ tp.1) tp.2 i := fun σ hσ =>
                mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hσ).2.2⟩
              have hl0 :=
                l0Sampler_nonempty_error_le (R_rep := R_rep) hNB hx0 (hsum_x_lt (θ tp.1) tp.2) hne
              have hNmono : ((R_rep * (B + 2) * N : ℕ) : ℝ) / q ≤
                  ((R_rep * (B + 2) * (n + 1) ^ d : ℕ) : ℝ) / q := by
                refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
                exact_mod_cast Nat.mul_le_mul_left (R_rep * (B + 2)) hN_le
              have hd1 : (dens (badTP tp) : ℝ) ≤
                  (dens (Finset.univ.filter fun σ : L0SamplerSeed B R_rep q =>
                    ¬∃ i : Fin N,
                      l0SamplerRecover N σ.2 (l0SamplerEval σ (xOf (θ tp.1) tp.2)) =
                        some i ∧ 0 < xOf (θ tp.1) tp.2 i) : ℝ) := by
                exact_mod_cast dens_le_dens hsub1
              linarith
            · have hemp : badTP tp = ∅ := by
                rw [filter_eq_empty_iff]; intro σ _ h; exact hne h.1
              rw [hemp, dens_empty, NNRat.cast_zero]; positivity
          have hden_u := dens_biUnion_le_sum' (Finset.univ : Finset (Fin T × ColorSig b_c d)) badTP
          have hle_sum : ∑ tp : Fin T × ColorSig b_c d, (dens (badTP tp) : ℝ) ≤
              (T : ℝ) * ((2 ^ b_c + 1) ^ d : ℕ) * p_l0 := by
            calc ∑ tp : Fin T × ColorSig b_c d, (dens (badTP tp) : ℝ)
                ≤ ∑ _tp : Fin T × ColorSig b_c d, p_l0 := sum_le_sum fun tp _ => hper_tp tp
              _ = ((T * Fintype.card (ColorSig b_c d) : ℕ) : ℝ) * p_l0 := by
                  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_fin]
              _ ≤ ((T * (2 ^ b_c + 1) ^ d : ℕ) : ℝ) * p_l0 := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  exact_mod_cast Nat.mul_le_mul_left T hSig_le
              _ = (T : ℝ) * ((2 ^ b_c + 1) ^ d : ℕ) * p_l0 := by push_cast; ring
          exact ((NNRat.cast_le.mpr (dens_le_dens hsub_tp)).trans hden_u).trans hle_sum
        have hsum_card : badL0.card = ∑ θ : Fin T → ColorSeed b_n b_c,
            (Finset.univ.filter fun σ : L0SamplerSeed B R_rep q =>
              ∃ t : Fin T, ∃ P : ColorSig b_c d,
                (∃ i : Fin N, 0 < xOf (θ t) P i) ∧
                ¬∃ i : Fin N,
                  l0SamplerRecover N σ.2 (l0SamplerEval σ (xOf (θ t) P)) =
                    some i ∧ 0 < xOf (θ t) P i).card := by
          rw [card_filter, Fintype.sum_prod_type]
          simp_rw [card_filter]
        have hColPos : (0 : ℝ) < Fintype.card (Fin T → ColorSeed b_n b_c) :=
          Nat.cast_pos.mpr Fintype.card_pos
        have hSigPos : (0 : ℝ) < Fintype.card (L0SamplerSeed B R_rep q) :=
          Nat.cast_pos.mpr Fintype.card_pos
        have hcard_tot : Fintype.card (TurnstileExactSeed T b_n b_c B R_rep q) =
            Fintype.card (Fin T → ColorSeed b_n b_c) * Fintype.card (L0SamplerSeed B R_rep q) := by
          change Fintype.card ((Fin T → ColorSeed b_n b_c) × L0SamplerSeed B R_rep q) = _
          rw [Fintype.card_prod]
        rw [Finset.nnratCast_dens, hcard_tot, hsum_card, Nat.cast_mul, Nat.cast_sum,
          div_le_iff₀ (mul_pos hColPos hSigPos)]
        calc ∑ θ : Fin T → ColorSeed b_n b_c,
              ((Finset.univ.filter fun σ : L0SamplerSeed B R_rep q => _).card : ℝ)
            ≤ ∑ _θ : Fin T → ColorSeed b_n b_c,
                ((T : ℝ) * ((2 ^ b_c + 1) ^ d : ℕ) * p_l0 *
                  Fintype.card (L0SamplerSeed B R_rep q)) := by
              refine sum_le_sum fun θ _ => ?_
              have h := hper_θ θ
              rw [Finset.nnratCast_dens, div_le_iff₀ hSigPos] at h
              exact h
          _ = (T : ℝ) * ((2 ^ b_c + 1) ^ d : ℕ) * p_l0 *
                ((Fintype.card (Fin T → ColorSeed b_n b_c) : ℝ) *
                  Fintype.card (L0SamplerSeed B R_rep q)) := by
              rw [sum_const, nsmul_eq_mul, card_univ]; ring
      have hbadCol_le : (dens badCol : ℝ) ≤ 2 * (1 / 10 : ℝ) ^ T * (k : ℝ) := by
        have hper_σ (σ : L0SamplerSeed B R_rep q) :
            (dens (Finset.univ.filter fun θ : Fin T → ColorSeed b_n b_c =>
              maxCoverage k (Kcol σ θ) ≠ maxCoverage k M ∨
              maxUniqueCoverage k (Kcol σ θ) ≠ maxUniqueCoverage k M) : ℝ) ≤
              2 * (1 / 10 : ℝ) ^ T * (k : ℝ) := by
          have horacle : ∀ θ_t P_raw S, oracleSample θ_t P_raw = some S →
              S ∈ M ∧ HasColorSet (elemColor b_n b_c θ_t) S P_raw := fun θ_t P_raw S hS => by
            unfold oracleSample at hS
            split_ifs at hS with hex
            injection hS with hEq; rw [← hEq]; exact Classical.choose_spec hex
          have hmem_s : ∀ θ_t P_raw S, sampFor σ θ_t P_raw = some S →
              S ∈ M ∧ HasColorSet (elemColor b_n b_c θ_t) S P_raw := by
            intro θ_t P_raw S hS
            unfold sampFor at hS
            split_ifs at hS with hPd
            · cases hrec : l0SamplerRecover N σ.2 (l0SamplerEval σ (xOf θ_t ⟨P_raw, hPd⟩)) with
              | none => rw [hrec] at hS; exact horacle θ_t P_raw S hS
              | some idx =>
                rw [hrec] at hS; dsimp only at hS
                split_ifs at hS with hpos
                · injection hS with hEq; rw [← hEq]
                  simp only [xOf] at hpos
                  split_ifs at hpos with hcol
                  · exact ⟨mem_activeSets_iff.mpr hpos, hcol⟩
                  · omega
                · exact horacle θ_t P_raw S hS
            · exact horacle θ_t P_raw S hS
          have hne_s : ∀ θ_t P_raw,
              (∃ S ∈ M, HasColorSet (elemColor b_n b_c θ_t) S P_raw) →
                (sampFor σ θ_t P_raw).isSome := by
            intro θ_t P_raw hex
            unfold sampFor
            split_ifs with hPd
            · cases l0SamplerRecover N σ.2 (l0SamplerEval σ (xOf θ_t ⟨P_raw, hPd⟩)) with
              | none => simp only [oracleSample, dite_eq_left hex]; rfl
              | some idx =>
                dsimp only; split_ifs
                · rfl
                · simp only [oracleSample, dite_eq_left hex]; rfl
            · simp only [oracleSample, dite_eq_left hex]; rfl
          have hcol := theorem_deletion_coloring (T := T) hcol_pi hc_ge M hMd (sampFor σ)
            hmem_s hne_s
          refine (le_of_eq (congrArg (fun F => (dens F : ℝ)) ?_)).trans hcol
          ext θ; simp only [mem_filter, mem_univ, true_and, Kcol]
          exact Iff.of_eq (congrArg
            (fun C => maxCoverage k C ≠ maxCoverage k M ∨
              maxUniqueCoverage k C ≠ maxUniqueCoverage k M)
            (by
              refine Finset.biUnion_congr rfl fun t _ =>
                Finset.biUnion_congr (by congr!) fun P _ => ?_
              cases sampFor σ (θ t) P <;> rfl))
        have hsum_card : badCol.card = ∑ σ : L0SamplerSeed B R_rep q,
            (Finset.univ.filter fun θ : Fin T → ColorSeed b_n b_c =>
              maxCoverage k (Kcol σ θ) ≠ maxCoverage k M ∨
              maxUniqueCoverage k (Kcol σ θ) ≠ maxUniqueCoverage k M).card := by
          rw [card_filter, Fintype.sum_prod_type_right]
          simp_rw [card_filter]
        have hColPos : (0 : ℝ) < Fintype.card (Fin T → ColorSeed b_n b_c) :=
          Nat.cast_pos.mpr Fintype.card_pos
        have hSigPos : (0 : ℝ) < Fintype.card (L0SamplerSeed B R_rep q) :=
          Nat.cast_pos.mpr Fintype.card_pos
        have hcard_tot : Fintype.card (TurnstileExactSeed T b_n b_c B R_rep q) =
            Fintype.card (Fin T → ColorSeed b_n b_c) * Fintype.card (L0SamplerSeed B R_rep q) := by
          change Fintype.card ((Fin T → ColorSeed b_n b_c) × L0SamplerSeed B R_rep q) = _
          rw [Fintype.card_prod]
        rw [Finset.nnratCast_dens, hcard_tot, hsum_card, Nat.cast_mul, Nat.cast_sum,
          div_le_iff₀ (mul_pos hColPos hSigPos)]
        calc ∑ σ : L0SamplerSeed B R_rep q,
              ((Finset.univ.filter fun θ : Fin T → ColorSeed b_n b_c => _).card : ℝ)
            ≤ ∑ _σ : L0SamplerSeed B R_rep q,
                (2 * (1 / 10 : ℝ) ^ T * (k : ℝ) * Fintype.card (Fin T → ColorSeed b_n b_c)) := by
              refine sum_le_sum fun σ _ => ?_
              have h := hper_σ σ
              rw [Finset.nnratCast_dens, div_le_iff₀ hColPos] at h
              exact h
          _ = 2 * (1 / 10 : ℝ) ^ T * (k : ℝ) *
                ((Fintype.card (Fin T → ColorSeed b_n b_c) : ℝ) *
                  Fintype.card (L0SamplerSeed B R_rep q)) := by
              rw [sum_const, nsmul_eq_mul, card_univ]; ring
      have hsub_err : (Finset.univ.filter fun seed : TurnstileExactSeed T b_n b_c B R_rep q =>
          ¬(ValidTurnstileStream s → TurnstileSizeLE d s →
            R s ((turnstileExactDet n d T b_n b_c B R_rep q N eSmall pick seed).run s))) ⊆
          badL0 ∪ badCol := by
        intro seed hseed
        by_contra hnot
        rw [mem_union, not_or] at hnot
        obtain ⟨hnotL0, hnotCol⟩ := hnot
        apply (mem_filter.mp hseed).2
        intro _ _
        rw [hrun_eq seed]
        have hKof_sub : Kof seed ⊆ M := by
          intro S hS
          obtain ⟨t, _, hSt⟩ := mem_biUnion.mp hS
          obtain ⟨P, _, hSP⟩ := mem_biUnion.mp hSt
          cases hrec : l0SamplerRecover N seed.2.2 (l0SamplerEval seed.2 (xOf (seed.1 t) P)) with
          | none => simp [hrec] at hSP
          | some idx =>
            rw [hrec, mem_singleton] at hSP
            by_cases hne : ∃ i : Fin N, 0 < xOf (seed.1 t) P i
            · have hok : ∃ i : Fin N,
                  l0SamplerRecover N seed.2.2 (l0SamplerEval seed.2 (xOf (seed.1 t) P)) = some i ∧
                    0 < xOf (seed.1 t) P i := by
                by_contra hfail
                exact hnotL0 (mem_filter.mpr ⟨mem_univ _, t, P, hne, hfail⟩)
              obtain ⟨i, hi_eq, hi_pos⟩ := hok
              have hidx_eq : idx = i := Option.some.inj (hrec.symm.trans hi_eq)
              rw [hSP, hidx_eq]
              simp only [xOf] at hi_pos
              split_ifs at hi_pos
              · exact mem_activeSets_iff.mpr hi_pos
              · omega
            · exfalso
              have hxzero : ∀ i : Fin N, xOf (seed.1 t) P i = 0 := fun i => by
                have hle : xOf (seed.1 t) P i ≤ 0 := not_lt.mp fun h => hne ⟨i, h⟩
                have hge : 0 ≤ xOf (seed.1 t) P i := by
                  simp only [xOf]; split_ifs
                  · exact hval _
                  · exact le_rfl
                linarith
              rw [l0SamplerRecover_zero seed.2 hxzero] at hrec
              cases hrec
        have hKcol_sub : Kcol seed.2 seed.1 ⊆ Kof seed := by
          intro S hS
          obtain ⟨t, _, hSt⟩ := mem_biUnion.mp hS
          obtain ⟨P_raw, hPimg, hSP⟩ := mem_biUnion.mp hSt
          obtain ⟨S₀, hS₀M, rfl⟩ := mem_image.mp hPimg
          have hPd : (S₀.image (elemColor b_n b_c (seed.1 t))).card ≤ d :=
            card_image_le.trans (hMd S₀ hS₀M)
          let P : ColorSig b_c d := ⟨S₀.image (elemColor b_n b_c (seed.1 t)), hPd⟩
          by_cases hne : ∃ i : Fin N, 0 < xOf (seed.1 t) P i
          · have hok : ∃ i : Fin N,
                l0SamplerRecover N seed.2.2 (l0SamplerEval seed.2 (xOf (seed.1 t) P)) = some i ∧
                  0 < xOf (seed.1 t) P i := by
              by_contra hfail
              exact hnotL0 (mem_filter.mpr ⟨mem_univ _, t, P, hne, hfail⟩)
            obtain ⟨i, hi_eq, hi_pos⟩ := hok
            have hsamp_eq : sampFor seed.2 (seed.1 t) P.1 = some (eSmall.symm i).1 := by
              unfold sampFor
              rw [dite_eq_left hPd, hi_eq]
              dsimp only
              exact ite_eq_left hi_pos
            rw [hsamp_eq, mem_singleton] at hSP
            refine mem_biUnion.mpr ⟨t, mem_univ t, mem_biUnion.mpr ⟨P, mem_univ P, ?_⟩⟩
            rw [hi_eq, mem_singleton]
            exact hSP
          · have hnone : oracleSample (seed.1 t) P.1 = none := by
              unfold oracleSample
              refine dite_eq_right ?_
              rintro ⟨S₁, hS₁M, hcol₁⟩
              have hS₁d : S₁.card ≤ d := hMd S₁ hS₁M
              let i₁ := eSmall ⟨S₁, hS₁d⟩
              refine hne ⟨i₁, ?_⟩
              simp only [xOf, i₁, eSmall.symm_apply_apply, ite_eq_left hcol₁]
              exact mem_activeSets_iff.mp hS₁M
            have hxzero : ∀ i : Fin N, xOf (seed.1 t) P i = 0 := fun i =>
              le_antisymm (not_lt.mp fun h => hne ⟨i, h⟩)
                (by simp only [xOf]; split_ifs; exacts [hval _, le_rfl])
            have hsamp_none : sampFor seed.2 (seed.1 t) P.1 = none := by
              unfold sampFor
              rw [dite_eq_left hPd, l0SamplerRecover_zero seed.2 hxzero]
              exact hnone
            rw [hsamp_none] at hSP
            simp at hSP
        have hcol_ok : maxCoverage k (Kcol seed.2 seed.1) = maxCoverage k M ∧
            maxUniqueCoverage k (Kcol seed.2 seed.1) = maxUniqueCoverage k M := by
          by_contra hbad
          rw [not_and_or] at hbad
          exact hnotCol (mem_filter.mpr ⟨mem_univ _, hbad⟩)
        exact hpick s (Kof seed) hval hsz hKof_sub
          (le_antisymm (maxCoverage_mono hKof_sub) (hcol_ok.1 ▸ maxCoverage_mono hKcol_sub))
          (le_antisymm (maxUniqueCoverage_mono hKof_sub)
            (hcol_ok.2 ▸ maxUniqueCoverage_mono hKcol_sub))
      have hden_all : (dens (badL0 ∪ badCol) : ℝ) ≤ (dens badL0 : ℝ) + (dens badCol : ℝ) := by
        rw [Finset.nnratCast_dens, Finset.nnratCast_dens, Finset.nnratCast_dens, ← add_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le badL0 badCol)
          (Nat.cast_nonneg _)
      have hle_u : (dens (Finset.univ.filter fun seed : TurnstileExactSeed T b_n b_c B R_rep q =>
          ¬(ValidTurnstileStream s → TurnstileSizeLE d s →
            R s ((turnstileExactDet n d T b_n b_c B R_rep q N eSmall pick seed).run s))) : ℝ) ≤
          (dens (badL0 ∪ badCol) : ℝ) := by exact_mod_cast dens_le_dens hsub_err
      linarith
    · have hemp : (Finset.univ.filter fun seed : TurnstileExactSeed T b_n b_c B R_rep q =>
          ¬(ValidTurnstileStream s → TurnstileSizeLE d s →
            R s ((turnstileExactDet n d T b_n b_c B R_rep q N eSmall pick seed).run s))) = ∅ := by
        rw [filter_eq_empty_iff]
        intro seed _ h; apply h; intro h1 h2; exact absurd ⟨h1, h2⟩ hvalid
      rw [hemp, dens_empty, NNRat.cast_zero]
      linarith [show (0 : ℝ) ≤ (T : ℝ) * ((2 ^ b_c + 1) ^ d : ℕ) *
        ((13 / 16 : ℝ) ^ R_rep + ((R_rep * (B + 2) * (n + 1) ^ d : ℕ) : ℝ) / q) +
        2 * (1 / 10 : ℝ) ^ T * (k : ℝ) by positivity]

private theorem card_colorSpace_ge (d k : ℕ) :
    10 * d ^ 2 * k ≤ Fintype.card (Fin (Nat.clog 2 (max 1 (10 * d ^ 2 * k))) → ZMod 2) := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  exact (le_max_right 1 _).trans (Nat.le_pow_clog (by decide : 1 < 2) _)

/-- **Theorem (`theorem:deletion-exact`, `main.tex:348-350`) for `Max Coverage`**:
There exists a one-pass randomized `Õ(d^{2d} k^d)`-space algorithm solving `Max Coverage` exactly
on `d`-bounded insert-delete (turnstile) streams. -/
theorem theorem_deletion_exact_mc (n m d k T R_rep q b : ℕ) [Fact (Nat.Prime q)]
    (hmq : m < q) {δ : ℝ}
    (hδ :
      let b_c := Nat.clog 2 (max 1 (10 * d ^ 2 * k))
      let B := Nat.clog 2 ((n + 1) ^ d)
      (T : ℝ) * ((2 ^ b_c + 1) ^ d : ℕ) *
        ((13 / 16 : ℝ) ^ R_rep + ((R_rep * (B + 2) * (n + 1) ^ d : ℕ) : ℝ) / q) +
        2 * (1 / 10 : ℝ) ^ T * (k : ℝ) ≤ δ)
    (hb :
      let b_c := Nat.clog 2 (max 1 (10 * d ^ 2 * k))
      let B := Nat.clog 2 ((n + 1) ^ d)
      ((2 * m + 1) * (2 * m * (n + 1) ^ d + 1) * q) ^
        (T * (2 ^ b_c + 1) ^ d * R_rep * (B + 2)) ≤ 2 ^ b) :
    ∃ (σ : Type) (μ : Randomized σ (StreamUpdate (Fin n)) (Finset (Finset (Fin n)))),
      μ.SpaceLE m b ∧
      μ.Solves δ (TurnstileMaxCoverageExactRel k (TurnstileSizeLE d)) m := by
  classical
  have hN := card_smallSet_le n d
  refine turnstileExact_core n m d k T R_rep q b (Nat.clog 2 n)
    (Nat.clog 2 (max 1 (10 * d ^ 2 * k))) (Nat.clog 2 ((n + 1) ^ d)) (Fintype.card (SmallSet n d))
    hmq hN (hN.trans (Nat.le_pow_clog (by decide : 1 < 2) _))
    (Nat.le_pow_clog (by decide : 1 < 2) n) (card_colorSpace_ge d k) (Fintype.equivFin _) hδ hb
    (fun K => Classical.choose (exists_opt_maxCoverage k K))
    (fun s C => C ⊆ activeSets s ∧ C.card ≤ k ∧ (covered C).card = maxCoverage k (activeSets s))
    fun s K _ _ hKM hmc _ => ?_
  obtain ⟨hsub, hcard, hcov⟩ := Classical.choose_spec (exists_opt_maxCoverage k K)
  exact ⟨hsub.trans hKM, hcard, hcov.trans hmc⟩

/-- **Theorem (`theorem:deletion-exact`, `main.tex:348-350`) for `Max Unique Coverage`**:
There exists a one-pass randomized `Õ(d^{2d} k^d)`-space algorithm solving `Max Unique Coverage`
exactly on `d`-bounded insert-delete (turnstile) streams. -/
theorem theorem_deletion_exact_uc (n m d k T R_rep q b : ℕ) [Fact (Nat.Prime q)]
    (hmq : m < q) {δ : ℝ}
    (hδ :
      let b_c := Nat.clog 2 (max 1 (10 * d ^ 2 * k))
      let B := Nat.clog 2 ((n + 1) ^ d)
      (T : ℝ) * ((2 ^ b_c + 1) ^ d : ℕ) *
        ((13 / 16 : ℝ) ^ R_rep + ((R_rep * (B + 2) * (n + 1) ^ d : ℕ) : ℝ) / q) +
        2 * (1 / 10 : ℝ) ^ T * (k : ℝ) ≤ δ)
    (hb :
      let b_c := Nat.clog 2 (max 1 (10 * d ^ 2 * k))
      let B := Nat.clog 2 ((n + 1) ^ d)
      ((2 * m + 1) * (2 * m * (n + 1) ^ d + 1) * q) ^
        (T * (2 ^ b_c + 1) ^ d * R_rep * (B + 2)) ≤ 2 ^ b) :
    ∃ (σ : Type) (μ : Randomized σ (StreamUpdate (Fin n)) (Finset (Finset (Fin n)))),
      μ.SpaceLE m b ∧
      μ.Solves δ (TurnstileMaxUniqueCoverageExactRel k (TurnstileSizeLE d)) m := by
  classical
  have hN := card_smallSet_le n d
  refine turnstileExact_core n m d k T R_rep q b (Nat.clog 2 n)
    (Nat.clog 2 (max 1 (10 * d ^ 2 * k))) (Nat.clog 2 ((n + 1) ^ d)) (Fintype.card (SmallSet n d))
    hmq hN (hN.trans (Nat.le_pow_clog (by decide : 1 < 2) _))
    (Nat.le_pow_clog (by decide : 1 < 2) n) (card_colorSpace_ge d k) (Fintype.equivFin _) hδ hb
    (fun K => Classical.choose (exists_opt_maxUniqueCoverage k K))
    (fun s C => C ⊆ activeSets s ∧ C.card ≤ k ∧
      (uniquelyCovered C).card = maxUniqueCoverage k (activeSets s))
    fun s K _ _ hKM _ huc => ?_
  obtain ⟨hsub, hcard, hcov⟩ := Classical.choose_spec (exists_opt_maxUniqueCoverage k K)
  exact ⟨hsub.trans hKM, hcard, hcov.trans huc⟩

end DeletionExactStreaming

end

end Papers.arxiv_2102_08476
