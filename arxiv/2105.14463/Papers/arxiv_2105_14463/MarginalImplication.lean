module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Batya Kenig, "Approximate Implication with
   d-Separation", arXiv:2105.14463 (v1), https://arxiv.org/abs/2105.14463. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_14463.ExactImplication
public import PaperLib.InformationTheory.Entropy.IMeasure
public import PaperLib.InformationTheory.Entropy.PolymatroidCone.Basic

/-!
# Approximate Implication for Marginal Conditional Independencies

Sections 4.2 and 7 of Batya Kenig, *"Approximate Implication with d-Separation"*
(`arXiv:2105.14463v1`), proving that every exact implication `Γ_n ⊨_{EI} Σ ⇒ (A; B | C)` from
an arbitrary finite set `Σ` of marginal conditional independencies admits an `|A| · |B|`-
approximation `Γ_n ⊨ (|A| · |B|) · h(Σ) ≥ h(A; B | C)` over all polymatroid rank functions
`IsPolymatroidRank`, and proving a `1`-approximation for every elemental consequent `(a; b | C)`
together with the base-case single-triple covering characterization for `C = ∅`.

## Main declarations

- `Papers.arxiv_2105_14463.condMutualInfo_add_cond_le_add_condRank`,
  `Papers.arxiv_2105_14463.condRank_biUnion_le`: polymatroid conditioning-perturbation
  and subadditivity bounds used to handle arbitrary (possibly overlapping) marginal antecedents.
- `Papers.arxiv_2105_14463.marginalExistsSigma_empty`: base-case (`C = ∅`) single-triple
  covering equivalence for disjoint marginal antecedents.
- `Papers.arxiv_2105_14463.modelsEI_gammaSet_iff_modelsApprox_one_elemental_of_isMarginal`:
  repaired elemental marginal-implication equivalence showing `1`-approximation for every
  elemental consequent `(a; b | C)` implied by an arbitrary finite set of marginal antecedents.
- `Papers.arxiv_2105_14463.modelsEI_gammaSet_iff_modelsApprox_card_mul_of_isMarginal`:
  unconditional `|A| · |B|`-approximation equivalence for arbitrary finite sets of marginal
  antecedents and arbitrary consequents `(A; B | C)` over `gammaSet`.
- `Papers.arxiv_2105_14463.marginal_approx_nontrivial_witness`: non-degenerate intended-domain
  witness on `Fin 3` exhibiting exact implication, `1`-approximation, and a polymatroid rank
  function with strictly positive consequent mutual information.

## Source correspondence

In `mainNoFDs.tex` (`arXiv:2105.14463v1`):
- Section 4.2 (``, Theorem 4.2) and Section 7 (``):
  `modelsEI_gammaSet_iff_modelsApprox_card_mul_of_isMarginal`.
- Section 7 (``, Lemma 7.1): `marginalExistsSigma_empty` (exact
  `C = ∅` base case) and `modelsEI_gammaSet_iff_modelsApprox_one_elemental_of_isMarginal` (repaired
  elemental `1`-approximation statement valid for all `C`).

## Formalization notes

In `arXiv:2105.14463v1`, `` (Lemma 7.1) asserts a single-triple
existential characterization for elemental consequents `(a; b | C)` implied by marginal
antecedents, which fails as stated for symmetry, overlap, and nonempty conditioning sets `C`
(counterexamples in `Papers/arxiv_2105_14463/Counterexamples.lean`). The `1`-approximation
conclusion actually proved by the induction in Section 7 holds unconditionally for all marginal
sets `Σ` and all `C`, as does the main marginal theorem `` (Theorem 4.2). See
`Papers/arxiv_2105_14463/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory PaperLib.InformationTheory

namespace Papers.arxiv_2105_14463

/-! ### 1. Polymatroid Conditioning-Perturbation and Subadditivity Bounds -/

section PolymatroidBounds

variable {I : Type*} [DecidableEq I]

/-- Adding a set `E` to the conditioning argument of `condMutualInfo` increases mutual
information by at most `condRank h E (C ∪ A)`. -/
theorem condMutualInfo_add_cond_le_add_condRank {h : Finset I → ℝ}
    (hh : IsPolymatroidRank h) (A B C E : Finset I) :
    condMutualInfo h A B (C ∪ E) ≤
      condMutualInfo h A B C + condRank h E (C ∪ A) := by
  have h1 : 0 ≤ condMutualInfo h B E C := condMutualInfo_nonneg hh B E C
  have h2 : 0 ≤ condRank h E (A ∪ B ∪ C) :=
    PaperLib.InformationTheory.IsPolymatroidRank.condRank_nonneg hh E (A ∪ B ∪ C)
  rw [condMutualInfo_def, condMutualInfo_def, condRank_def] at *
  rw [show A ∪ (C ∪ E) = E ∪ (C ∪ A) by ac_rfl,
    show B ∪ (C ∪ E) = B ∪ E ∪ C by ac_rfl,
    show A ∪ B ∪ (C ∪ E) = E ∪ (A ∪ B ∪ C) by ac_rfl,
    show C ∪ E = E ∪ C by ac_rfl,
    show C ∪ A = A ∪ C by ac_rfl]
  linarith

/-- Subadditivity of conditional polymatroid entropy over finite indexed unions. -/
theorem condRank_biUnion_le {α : Type*} {h : Finset I → ℝ}
    (hh : IsPolymatroidRank h) (T : Finset α) (f : α → Finset I) (U : Finset I) :
    condRank h (T.biUnion f) U ≤ ∑ t ∈ T, condRank h (f t) U := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [condRank_def]
  | @insert t T ht ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ht]
    have hle := PaperLib.InformationTheory.IsPolymatroidRank.condRank_union_left_le
      hh (f t) (T.biUnion f) U
    exact hle.trans (add_le_add le_rfl ih)

private lemma condMutualInfo_add_condRank_le_marginal_left {h : Finset I → ℝ}
    (hh : IsPolymatroidRank h) {A B W X Y E : Finset I}
    (hAX : A ⊆ X) (hBY : B ⊆ Y) (hWXY : W ⊆ X ∪ Y) (hEXY : E ⊆ X ∩ Y) :
    condMutualInfo h A B W + condRank h E (W ∪ A) ≤
      condMutualInfo h X Y ∅ := by
  have hEX : E ⊆ X := hEXY.trans Finset.inter_subset_left
  have hEY : E ⊆ Y := hEXY.trans Finset.inter_subset_right
  have hid : condMutualInfo h X Y ∅ = condMutualInfo h X Y E + h E := by
    rw [condMutualInfo_def, condMutualInfo_def, hh.map_empty,
      Finset.union_eq_left.mpr hEX, Finset.union_eq_left.mpr hEY,
      Finset.union_eq_left.mpr (hEX.trans Finset.subset_union_left)]
    simp only [Finset.union_empty]
    ring
  have hle_sub : condMutualInfo h A B (W ∪ E) ≤ condMutualInfo h X Y E :=
    condMutualInfo_le_of_subset hh hAX hBY Finset.subset_union_right
      (Finset.union_subset (hWXY.trans Finset.subset_union_left) Finset.subset_union_right)
  have hmi : 0 ≤ condMutualInfo h E W ∅ := condMutualInfo_nonneg hh E W ∅
  have hanti : condRank h E (A ∪ B ∪ W) ≤ condRank h E (W ∪ B) :=
    PaperLib.InformationTheory.IsPolymatroidRank.condRank_mono_right hh E
      (Finset.union_subset Finset.subset_union_right
        (Finset.subset_union_right.trans Finset.subset_union_left))
  rw [condMutualInfo_def, hh.map_empty] at hmi
  simp only [Finset.union_empty] at hmi
  rw [condRank_def, condRank_def] at hanti
  have hstep : condMutualInfo h A B W + condRank h E (W ∪ A) ≤
      condMutualInfo h A B (W ∪ E) + h E := by
    rw [condMutualInfo_def, condMutualInfo_def, condRank_def,
      show A ∪ (W ∪ E) = E ∪ (W ∪ A) by ac_rfl,
      show W ∪ A = A ∪ W by ac_rfl,
      show B ∪ (W ∪ E) = E ∪ (W ∪ B) by ac_rfl,
      show B ∪ W = W ∪ B by ac_rfl,
      show A ∪ B ∪ (W ∪ E) = E ∪ (A ∪ B ∪ W) by ac_rfl,
      show W ∪ E = E ∪ W by ac_rfl]
    linarith
  linarith

private lemma condMutualInfo_add_condRank_le_marginal_right {h : Finset I → ℝ}
    (hh : IsPolymatroidRank h) {A B W X Y E : Finset I}
    (hAX : A ⊆ X) (hBY : B ⊆ Y) (hWXY : W ⊆ X ∪ Y) (hEXY : E ⊆ X ∩ Y) :
    condMutualInfo h A B W + condRank h E (W ∪ B) ≤
      condMutualInfo h X Y ∅ := by
  rw [condMutualInfo_comm h A B W, condMutualInfo_comm h X Y ∅]
  exact condMutualInfo_add_condRank_le_marginal_left hh hBY hAX
    (Finset.union_comm X Y ▸ hWXY) (Finset.inter_comm X Y ▸ hEXY)

private lemma condRank_inter_le_marginal {h : Finset I → ℝ} (hh : IsPolymatroidRank h)
    (X Y U : Finset I) :
    condRank h (X ∩ Y) U ≤ condMutualInfo h X Y ∅ := by
  have h1 : condRank h (X ∩ Y) U ≤ condRank h (X ∩ Y) ∅ :=
    PaperLib.InformationTheory.IsPolymatroidRank.condRank_mono_right hh (X ∩ Y)
      (Finset.empty_subset U)
  rw [PaperLib.InformationTheory.IsPolymatroidRank.condRank_empty_right_eq hh] at h1
  have h2 : h (X ∩ Y) = condMutualInfo h (X ∩ Y) (X ∩ Y) ∅ := by
    rw [condMutualInfo_self_eq, Finset.union_empty, hh.map_empty, sub_zero]
  have h3 : condMutualInfo h (X ∩ Y) (X ∩ Y) ∅ ≤ condMutualInfo h X Y ∅ :=
    condMutualInfo_le_of_subset hh Finset.inter_subset_left Finset.inter_subset_right
      Subset.rfl (Finset.empty_subset _)
  linarith

end PolymatroidBounds

/-! ### 2. Base-Case Covering Equivalence and Elemental `1`-Approximation -/

section ElementalMarginal

variable {I : Type*} [DecidableEq I]

private def stripOverlap (Z : Finset I) (σ : CITriple I) : CITriple I :=
  ⟨σ.lhs \ Z, σ.rhs \ Z, ∅⟩

private lemma isPolymatroidRank_sdiff {g : Finset I → ℝ} (hg : IsPolymatroidRank g)
    (Y : Finset I) : IsPolymatroidRank (fun A : Finset I ↦ g (A \ Y)) := by
  refine ⟨by simp [hg.map_empty], fun A B hAB ↦ hg.mono (Finset.sdiff_subset_sdiff hAB Subset.rfl),
    fun A B ↦ ?_⟩
  dsimp only
  have hinter : (A ∩ B) \ Y = (A \ Y) ∩ (B \ Y) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [Finset.union_sdiff_distrib, hinter]
  exact hg.submodular (A \ Y) (B \ Y)

private lemma eval_sdiff_eq (g : Finset I → ℝ) (Y : Finset I) (σ : CITriple I) :
    σ.eval (fun A ↦ g (A \ Y)) =
      condMutualInfo g (σ.lhs \ Y) (σ.rhs \ Y) (σ.cond \ Y) := by
  rw [CITriple.eval_def, condMutualInfo_def, condMutualInfo_def]
  simp only [Finset.union_sdiff_distrib]

private lemma modelsEI_erase_of_marginal_cover {S : Finset (CITriple I)}
    {Z : Finset I} (hZsub : ∀ σ ∈ S, σ.lhs ∩ σ.rhs ⊆ Z) {σ : CITriple I} (hσ : σ ∈ S)
    {a b : I} {C₀ : Finset I}
    (haL : a ∈ σ.lhs \ Z) (hbL : b ∈ σ.lhs \ Z)
    (hcov : C₀ ⊆ (σ.lhs \ Z) ∪ (σ.rhs \ Z))
    (hEI : ModelsEI (gammaSet I) (S.image (stripOverlap Z)) ⟨{a}, {b}, C₀⟩) :
    ModelsEI (gammaSet I) ((S.erase σ).image (stripOverlap Z))
      ⟨{a}, {b}, C₀ ∩ (σ.lhs \ Z)⟩ := by
  intro g hg hS0
  let Y' : Finset I := σ.rhs \ Z
  let f : Finset I → ℝ := fun A ↦ g (A \ Y')
  have hf : f ∈ gammaSet I := isPolymatroidRank_sdiff hg Y'
  have hdisj_XY : Disjoint (σ.lhs \ Z) Y' := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    exact (Finset.mem_sdiff.mp hxL).2
      (hZsub σ hσ (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hxL).1,
        (Finset.mem_sdiff.mp hxR).1⟩))
  have hfS : ciSetEval f (S.image (stripOverlap Z)) = 0 := by
    rw [ciSetEval_def]
    refine Finset.sum_eq_zero fun τ' hτ' ↦ ?_
    rcases Finset.mem_image.mp hτ' with ⟨σ', hσ', rfl⟩
    by_cases hEq : stripOverlap Z σ' = stripOverlap Z σ
    · rw [hEq, eval_sdiff_eq]
      simp [stripOverlap, Y']
    · have hσ'_ne : σ' ≠ σ := fun h ↦ hEq (congrArg (stripOverlap Z) h)
      have hmem_er : stripOverlap Z σ' ∈ (S.erase σ).image (stripOverlap Z) :=
        Finset.mem_image.mpr ⟨σ', Finset.mem_erase.mpr ⟨hσ'_ne, hσ'⟩, rfl⟩
      have hge0 : ∀ x ∈ (S.erase σ).image (stripOverlap Z), 0 ≤ x.eval g :=
        fun x _ ↦ x.eval_nonneg hg
      have hσ'0 : (stripOverlap Z σ').eval g = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hge0).mp hS0 (stripOverlap Z σ') hmem_er
      have hle : (stripOverlap Z σ').eval f ≤ (stripOverlap Z σ').eval g := by
        rw [eval_sdiff_eq, CITriple.eval_def]
        simp only [stripOverlap, Finset.empty_sdiff]
        exact condMutualInfo_le_of_subset hg Finset.sdiff_subset Finset.sdiff_subset
          Subset.rfl (Finset.empty_subset _)
      exact le_antisymm (hle.trans_eq hσ'0) ((stripOverlap Z σ').eval_nonneg hf)
  have hτ0 := hEI f hf hfS
  rw [eval_sdiff_eq] at hτ0
  have ha_notY' : a ∉ Y' := Finset.disjoint_left.mp hdisj_XY haL
  have hb_notY' : b ∉ Y' := Finset.disjoint_left.mp hdisj_XY hbL
  have ha_sdiff : ({a} : Finset I) \ Y' = {a} :=
    Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_left.mpr ha_notY')
  have hb_sdiff : ({b} : Finset I) \ Y' = {b} :=
    Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_left.mpr hb_notY')
  have hC_sdiff : C₀ \ Y' = C₀ ∩ (σ.lhs \ Z) := by
    ext x
    rw [Finset.mem_sdiff, Finset.mem_inter]
    refine ⟨fun ⟨hxC, hxY'⟩ ↦ ⟨hxC, (Finset.mem_union.mp (hcov hxC)).resolve_right hxY'⟩,
      fun ⟨hxC, hxL⟩ ↦ ⟨hxC, Finset.disjoint_left.mp hdisj_XY hxL⟩⟩
  simpa [CITriple.eval_mk, ha_sdiff, hb_sdiff, hC_sdiff] using hτ0

private lemma stripOverlap_disjoint {Z : Finset I} {σ : CITriple I}
    (hZ : σ.lhs ∩ σ.rhs ⊆ Z) :
    Disjoint ((stripOverlap Z σ).lhs \ (stripOverlap Z σ).cond)
      ((stripOverlap Z σ).rhs \ (stripOverlap Z σ).cond) := by
  simp only [stripOverlap, Finset.sdiff_empty]
  rw [Finset.disjoint_left]
  intro x hxL hxR
  exact (Finset.mem_sdiff.mp hxL).2
    (hZ (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hxL).1, (Finset.mem_sdiff.mp hxR).1⟩))

private lemma elemental_stripped_bound_aux :
    ∀ k : ℕ, ∀ (S : Finset (CITriple I)), (∀ σ ∈ S, σ.isMarginal) →
      ∀ (Z : Finset I), (∀ σ ∈ S, σ.lhs ∩ σ.rhs ⊆ Z) →
      ∀ (a b : I) (C₀ : Finset I), C₀.card = k →
      a ≠ b → a ∉ C₀ → b ∉ C₀ → a ∉ Z → b ∉ Z → Disjoint C₀ Z →
      ModelsEI (gammaSet I) (S.image (stripOverlap Z)) ⟨{a}, {b}, C₀⟩ →
      ∀ (h : Finset I → ℝ), IsPolymatroidRank h →
        condMutualInfo h {a} {b} C₀ +
          ∑ σ ∈ S, condRank h (σ.lhs ∩ σ.rhs) (insert a C₀) ≤ ciSetEval h S := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hSmarg Z hZsub a b C₀ hcard hne haC hbC haZ hbZ hCZ hEI h hh
    have hτl : ¬ ({a} : Finset I) ⊆ C₀ := by
      simpa [Finset.singleton_subset_iff] using haC
    have hτr : ¬ ({b} : Finset I) ⊆ C₀ := by
      simpa [Finset.singleton_subset_iff] using hbC
    have hSd : ∀ τ' ∈ S.image (stripOverlap Z),
        Disjoint (τ'.lhs \ τ'.cond) (τ'.rhs \ τ'.cond) := by
      intro τ' hτ'
      rcases Finset.mem_image.mp hτ' with ⟨σ, hσ, rfl⟩
      exact stripOverlap_disjoint (hZsub σ hσ)
    obtain ⟨τ', hτ'mem, hcov, hmeetL, hmeetR⟩ :=
      implicationCovers (S := S.image (stripOverlap Z)) (τ := ⟨{a}, {b}, C₀⟩) hτl hτr hSd hEI
    rcases Finset.mem_image.mp hτ'mem with ⟨σ, hσ, rfl⟩
    have hσmarg : σ.cond = ∅ := hSmarg σ hσ
    have hσeval : σ.eval h = condMutualInfo h σ.lhs σ.rhs ∅ := by
      rw [CITriple.eval_def, hσmarg]
    have hcov_vars : {a} ∪ {b} ∪ C₀ ⊆ (σ.lhs \ Z) ∪ (σ.rhs \ Z) := by
      simpa [CITriple.vars_mk, stripOverlap] using hcov
    have hC₀_cov : C₀ ⊆ (σ.lhs \ Z) ∪ (σ.rhs \ Z) :=
      Finset.subset_union_right.trans hcov_vars
    have ha_in : a ∈ (σ.lhs \ Z) ∪ (σ.rhs \ Z) :=
      hcov_vars (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self a)))
    have hb_in : b ∈ (σ.lhs \ Z) ∪ (σ.rhs \ Z) :=
      hcov_vars (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self b)))
    have hdisj_LR : Disjoint (σ.lhs \ Z) (σ.rhs \ Z) := by
      simpa [stripOverlap] using stripOverlap_disjoint (hZsub σ hσ)
    have hsum_split : ∑ σ' ∈ S, condRank h (σ'.lhs ∩ σ'.rhs) (insert a C₀) =
        condRank h (σ.lhs ∩ σ.rhs) (insert a C₀) +
          ∑ σ' ∈ S.erase σ, condRank h (σ'.lhs ∩ σ'.rhs) (insert a C₀) :=
      (Finset.add_sum_erase S (fun σ' ↦ condRank h (σ'.lhs ∩ σ'.rhs) (insert a C₀)) hσ).symm
    have hS_split : ciSetEval h S = σ.eval h + ciSetEval h (S.erase σ) :=
      ciSetEval_eq_add_erase h hσ
    have hstep_same : ∀ (X Y : Finset I),
        X ∪ Y = σ.lhs ∪ σ.rhs → X ∩ Y = σ.lhs ∩ σ.rhs →
        condMutualInfo h X Y ∅ = σ.eval h →
        a ∈ X \ Z → b ∈ X \ Z →
        C₀ ⊆ (X \ Z) ∪ (Y \ Z) →
        Disjoint (X \ Z) (Y \ Z) →
        ¬ Disjoint ({a} ∪ {b} ∪ C₀) (Y \ Z) →
        ModelsEI (gammaSet I) ((S.erase σ).image (stripOverlap Z)) ⟨{a}, {b}, C₀ ∩ (X \ Z)⟩ →
        condMutualInfo h {a} {b} C₀ +
          ∑ σ' ∈ S, condRank h (σ'.lhs ∩ σ'.rhs) (insert a C₀) ≤ ciSetEval h S := by
      intro X Y hXYu hXYi hXYeval haX hbX hCcov hdisjXY hmeetY hEI_er
      let CX : Finset I := C₀ ∩ (X \ Z)
      let CY : Finset I := C₀ ∩ (Y \ Z)
      have hCY_ne : CY.Nonempty := by
        rcases Finset.not_disjoint_iff.mp hmeetY with ⟨x, hxV, hxY⟩
        simp only [Finset.mem_union, Finset.mem_singleton] at hxV
        rcases hxV with (rfl | rfl) | hxC
        · exact (Finset.disjoint_left.mp hdisjXY haX hxY).elim
        · exact (Finset.disjoint_left.mp hdisjXY hbX hxY).elim
        · exact ⟨x, Finset.mem_inter.mpr ⟨hxC, hxY⟩⟩
      have hCX_union_CY : CX ∪ CY = C₀ := by
        ext x
        simp only [CX, CY, Finset.mem_union, Finset.mem_inter]
        exact ⟨fun h ↦ h.elim And.left And.left, fun hxC ↦
          (Finset.mem_union.mp (hCcov hxC)).elim (fun hxX ↦ Or.inl ⟨hxC, hxX⟩)
            (fun hxY ↦ Or.inr ⟨hxC, hxY⟩)⟩
      have hdisj_CX_CY : Disjoint CX CY :=
        hdisjXY.mono Finset.inter_subset_right Finset.inter_subset_right
      have hCX_lt : CX.card < k := by
        rw [← hcard, ← hCX_union_CY, Finset.card_union_of_disjoint hdisj_CX_CY]
        exact Nat.lt_add_of_pos_right hCY_ne.card_pos
      have hCX_sub : CX ⊆ C₀ := Finset.inter_subset_left
      have hIH_er := ih CX.card hCX_lt (S.erase σ)
        (fun σ' hσ' ↦ hSmarg σ' (Finset.mem_of_mem_erase hσ'))
        Z (fun σ' hσ' ↦ hZsub σ' (Finset.mem_of_mem_erase hσ'))
        a b CX rfl hne (fun h ↦ haC (hCX_sub h)) (fun h ↦ hbC (hCX_sub h)) haZ hbZ
        (hCZ.mono_left hCX_sub) hEI_er h hh
      have her_anti : ∑ σ' ∈ S.erase σ, condRank h (σ'.lhs ∩ σ'.rhs) (insert a C₀) ≤
          ∑ σ' ∈ S.erase σ, condRank h (σ'.lhs ∩ σ'.rhs) (insert a CX) :=
        Finset.sum_le_sum fun σ' _ ↦
          PaperLib.InformationTheory.IsPolymatroidRank.condRank_mono_right hh _
            (Finset.insert_subset_insert a hCX_sub)
      have hchain_C : condMutualInfo h {a} {b} C₀ ≤
          condMutualInfo h {a} {b} CX + condMutualInfo h {a} CY (CX ∪ {b}) := by
        have h1 := condMutualInfo_union_right h {a} {b} CY CX
        have h2 := condMutualInfo_union_right h {a} CY {b} CX
        rw [Finset.union_comm {b} CX] at h1
        rw [Finset.union_comm CY {b}, Finset.union_comm CY CX, hCX_union_CY] at h2
        have hnn := condMutualInfo_nonneg hh {a} CY CX
        linarith
      have hpeel_le : condMutualInfo h {a} CY (CX ∪ {b}) ≤
          condMutualInfo h ({a} ∪ {b}) CY CX := by
        rw [Finset.union_comm {a} {b}, condMutualInfo_union_left, Finset.union_comm {b} CX]
        linarith [condMutualInfo_nonneg hh {b} CY CX]
      have hab_sub_X : {a} ∪ {b} ⊆ X := by
        intro x hx
        simp only [Finset.mem_union, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (Finset.mem_sdiff.mp haX).1
        · exact (Finset.mem_sdiff.mp hbX).1
      have hCY_sub_Y : CY ⊆ Y := Finset.inter_subset_right.trans Finset.sdiff_subset
      have hCX_sub_XY : CX ⊆ X ∪ Y :=
        (Finset.inter_subset_right.trans Finset.sdiff_subset).trans Finset.subset_union_left
      have hbound_σ : condMutualInfo h ({a} ∪ {b}) CY CX +
          condRank h (X ∩ Y) (CX ∪ CY) ≤ condMutualInfo h X Y ∅ :=
        condMutualInfo_add_condRank_le_marginal_right hh hab_sub_X hCY_sub_Y hCX_sub_XY
          Subset.rfl
      have hanti_σ : condRank h (σ.lhs ∩ σ.rhs) (insert a C₀) ≤
          condRank h (X ∩ Y) (CX ∪ CY) := by
        rw [← hXYi, hCX_union_CY]
        exact PaperLib.InformationTheory.IsPolymatroidRank.condRank_mono_right hh _
          (Finset.subset_insert a C₀)
      rw [hsum_split, hS_split, ← hXYeval]
      linarith
    have hcase_sep : ∀ (X Y : Finset I),
        X ∪ Y = σ.lhs ∪ σ.rhs → X ∩ Y = σ.lhs ∩ σ.rhs →
        condMutualInfo h X Y ∅ = σ.eval h →
        a ∈ X → b ∈ Y →
        condMutualInfo h {a} {b} C₀ +
          ∑ σ' ∈ S, condRank h (σ'.lhs ∩ σ'.rhs) (insert a C₀) ≤ ciSetEval h S := by
      intro X Y hXYu hXYi hXYeval haX hbY
      have hC_sub_XY : C₀ ⊆ X ∪ Y := by
        rw [hXYu]
        exact hC₀_cov.trans (Finset.union_subset_union Finset.sdiff_subset Finset.sdiff_subset)
      have hbound_σ : condMutualInfo h {a} {b} C₀ +
          condRank h (σ.lhs ∩ σ.rhs) (insert a C₀) ≤ σ.eval h := by
        rw [← hXYi, ← hXYeval, show insert a C₀ = C₀ ∪ {a} by ext x; simp]
        exact condMutualInfo_add_condRank_le_marginal_left hh
          (Finset.singleton_subset_iff.mpr haX) (Finset.singleton_subset_iff.mpr hbY)
          hC_sub_XY Subset.rfl
      have hbound_rest : ∑ σ' ∈ S.erase σ, condRank h (σ'.lhs ∩ σ'.rhs) (insert a C₀) ≤
          ciSetEval h (S.erase σ) := by
        rw [ciSetEval_def]
        refine Finset.sum_le_sum fun σ' hσ' ↦ ?_
        have hσ'm : σ'.cond = ∅ := hSmarg σ' (Finset.mem_of_mem_erase hσ')
        rw [CITriple.eval_def, hσ'm]
        exact condRank_inter_le_marginal hh σ'.lhs σ'.rhs (insert a C₀)
      rw [hsum_split, hS_split]
      linarith
    rcases Finset.mem_union.mp ha_in with haL | haR <;>
      rcases Finset.mem_union.mp hb_in with hbL | hbR
    · exact hstep_same σ.lhs σ.rhs rfl rfl hσeval.symm haL hbL hC₀_cov hdisj_LR
        (by simpa [CITriple.vars_mk, stripOverlap] using hmeetR)
        (modelsEI_erase_of_marginal_cover hZsub hσ haL hbL hC₀_cov hEI)
    · exact hcase_sep σ.lhs σ.rhs rfl rfl hσeval.symm
        (Finset.mem_sdiff.mp haL).1 (Finset.mem_sdiff.mp hbR).1
    · exact hcase_sep σ.rhs σ.lhs (Finset.union_comm _ _) (Finset.inter_comm _ _)
        (by rw [condMutualInfo_comm, hσeval])
        (Finset.mem_sdiff.mp haR).1 (Finset.mem_sdiff.mp hbL).1
    · have hEI_er_R : ModelsEI (gammaSet I) ((S.erase σ).image (stripOverlap Z))
          ⟨{a}, {b}, C₀ ∩ (σ.rhs \ Z)⟩ := by
        intro g hg hS0
        let X' : Finset I := σ.lhs \ Z
        let f : Finset I → ℝ := fun A ↦ g (A \ X')
        have hf : f ∈ gammaSet I := isPolymatroidRank_sdiff hg X'
        have hfS : ciSetEval f (S.image (stripOverlap Z)) = 0 := by
          rw [ciSetEval_def]
          refine Finset.sum_eq_zero fun τ' hτ' ↦ ?_
          rcases Finset.mem_image.mp hτ' with ⟨σ', hσ', rfl⟩
          by_cases hEq : stripOverlap Z σ' = stripOverlap Z σ
          · rw [hEq, eval_sdiff_eq]
            simp [stripOverlap, X']
          · have hσ'_ne : σ' ≠ σ := fun h ↦ hEq (congrArg (stripOverlap Z) h)
            have hmem_er : stripOverlap Z σ' ∈ (S.erase σ).image (stripOverlap Z) :=
              Finset.mem_image.mpr ⟨σ', Finset.mem_erase.mpr ⟨hσ'_ne, hσ'⟩, rfl⟩
            have hge0 : ∀ x ∈ (S.erase σ).image (stripOverlap Z), 0 ≤ x.eval g :=
              fun x _ ↦ x.eval_nonneg hg
            have hσ'0 : (stripOverlap Z σ').eval g = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg hge0).mp hS0 (stripOverlap Z σ') hmem_er
            have hle : (stripOverlap Z σ').eval f ≤ (stripOverlap Z σ').eval g := by
              rw [eval_sdiff_eq, CITriple.eval_def]
              simp only [stripOverlap, Finset.empty_sdiff]
              exact condMutualInfo_le_of_subset hg Finset.sdiff_subset Finset.sdiff_subset
                Subset.rfl (Finset.empty_subset _)
            exact le_antisymm (hle.trans_eq hσ'0) ((stripOverlap Z σ').eval_nonneg hf)
        have hτ0 := hEI f hf hfS
        rw [eval_sdiff_eq] at hτ0
        have ha_notX' : a ∉ X' := Finset.disjoint_right.mp hdisj_LR haR
        have hb_notX' : b ∉ X' := Finset.disjoint_right.mp hdisj_LR hbR
        have ha_sdiff : ({a} : Finset I) \ X' = {a} :=
          Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_left.mpr ha_notX')
        have hb_sdiff : ({b} : Finset I) \ X' = {b} :=
          Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_left.mpr hb_notX')
        have hC_sdiff : C₀ \ X' = C₀ ∩ (σ.rhs \ Z) := by
          ext x
          rw [Finset.mem_sdiff, Finset.mem_inter]
          refine ⟨fun ⟨hxC, hxX'⟩ ↦ ⟨hxC, (Finset.mem_union.mp (hC₀_cov hxC)).resolve_left hxX'⟩,
            fun ⟨hxC, hxR⟩ ↦ ⟨hxC, Finset.disjoint_right.mp hdisj_LR hxR⟩⟩
        simpa [CITriple.eval_mk, ha_sdiff, hb_sdiff, hC_sdiff] using hτ0
      exact hstep_same σ.rhs σ.lhs (Finset.union_comm _ _) (Finset.inter_comm _ _)
        (by rw [condMutualInfo_comm, hσeval]) haR hbR
        (Finset.union_comm (σ.lhs \ Z) (σ.rhs \ Z) ▸ hC₀_cov) hdisj_LR.symm
        (by simpa [CITriple.vars_mk, stripOverlap] using hmeetL) hEI_er_R

/-- **Base-case marginal covering equivalence (`C = ∅`)**: when `S` consists of disjoint marginal
triples, `gammaSet I ⊨_{EI} S ⇒ ({a}; {b} | ∅)` holds if and only if some `σ ∈ S` separates
`a` and `b` across `σ.lhs` and `σ.rhs`. -/
theorem marginalExistsSigma_empty {S : Finset (CITriple I)}
    (hSmarg : ∀ σ ∈ S, σ.isMarginal ∧ Disjoint σ.lhs σ.rhs) (a b : I) :
    ModelsEI (gammaSet I) S ⟨{a}, {b}, ∅⟩ ↔
      ∃ σ ∈ S, (a ∈ σ.lhs ∧ b ∈ σ.rhs) ∨ (b ∈ σ.lhs ∧ a ∈ σ.rhs) := by
  constructor
  · intro hEI
    have hSd : ∀ σ ∈ S, Disjoint (σ.lhs \ σ.cond) (σ.rhs \ σ.cond) := fun σ hσ ↦ by
      rw [(hSmarg σ hσ).1, Finset.sdiff_empty, Finset.sdiff_empty]
      exact (hSmarg σ hσ).2
    have hτl : ¬ ({a} : Finset I) ⊆ ∅ := by simp
    have hτr : ¬ ({b} : Finset I) ⊆ ∅ := by simp
    obtain ⟨σ, hσ, hcov, hmeetL, hmeetR⟩ := implicationCovers hτl hτr hSd hEI
    have hvars : (⟨{a}, {b}, ∅⟩ : CITriple I).vars = {a, b} := by
      ext x
      simp [CITriple.vars_mk]
    have hσvars : σ.vars = σ.lhs ∪ σ.rhs := by
      rw [CITriple.vars_def, (hSmarg σ hσ).1, Finset.union_empty]
    rw [hvars] at hcov hmeetL hmeetR
    rw [hσvars] at hcov
    have hdisj := (hSmarg σ hσ).2
    have ha_in : a ∈ σ.lhs ∪ σ.rhs := hcov (by simp)
    have hb_in : b ∈ σ.lhs ∪ σ.rhs := hcov (by simp)
    rcases Finset.mem_union.mp ha_in with haL | haR <;>
      rcases Finset.mem_union.mp hb_in with hbL | hbR
    · exfalso
      rcases Finset.not_disjoint_iff.mp hmeetR with ⟨x, hxab, hxR⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxab
      rcases hxab with rfl | rfl
      · exact Finset.disjoint_left.mp hdisj haL hxR
      · exact Finset.disjoint_left.mp hdisj hbL hxR
    · exact ⟨σ, hσ, Or.inl ⟨haL, hbR⟩⟩
    · exact ⟨σ, hσ, Or.inr ⟨hbL, haR⟩⟩
    · exfalso
      rcases Finset.not_disjoint_iff.mp hmeetL with ⟨x, hxab, hxL⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxab
      rcases hxab with rfl | rfl
      · exact Finset.disjoint_left.mp hdisj hxL haR
      · exact Finset.disjoint_left.mp hdisj hxL hbR
  · rintro ⟨σ, hσ, ⟨haL, hbR⟩ | ⟨hbL, haR⟩⟩
    · intro h hh hS0
      have hσ0 : σ.eval h = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ x.eval_nonneg hh).mp hS0 σ hσ
      have hle : (⟨{a}, {b}, ∅⟩ : CITriple I).eval h ≤ σ.eval h := by
        rw [CITriple.eval_mk, CITriple.eval_def, (hSmarg σ hσ).1]
        exact condMutualInfo_le_of_subset hh (Finset.singleton_subset_iff.mpr haL)
          (Finset.singleton_subset_iff.mpr hbR) Subset.rfl (Finset.empty_subset _)
      exact le_antisymm (hle.trans_eq hσ0) (CITriple.eval_nonneg hh _)
    · intro h hh hS0
      have hσ0 : σ.eval h = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ x.eval_nonneg hh).mp hS0 σ hσ
      have hle : (⟨{a}, {b}, ∅⟩ : CITriple I).eval h ≤ σ.eval h := by
        rw [CITriple.eval_mk, CITriple.eval_def, (hSmarg σ hσ).1, condMutualInfo_comm]
        exact condMutualInfo_le_of_subset hh (Finset.singleton_subset_iff.mpr hbL)
          (Finset.singleton_subset_iff.mpr haR) Subset.rfl (Finset.empty_subset _)
      exact le_antisymm (hle.trans_eq hσ0) (CITriple.eval_nonneg hh _)

/-- **Elemental `1`-approximation from marginal antecedents**:
for any finite set `S` of marginal triples (possibly with overlapping sides) and any elemental
triple `({a}; {b} | C)`, exact implication over `gammaSet I` holds if and only if `1`-approximate
implication over `gammaSet I` holds. -/
theorem modelsEI_gammaSet_iff_modelsApprox_one_elemental_of_isMarginal
    {S : Finset (CITriple I)} (hSmarg : ∀ σ ∈ S, σ.isMarginal)
    (a b : I) (C : Finset I) :
    ModelsEI (gammaSet I) S ⟨{a}, {b}, C⟩ ↔
      ModelsApprox (gammaSet I) 1 S ⟨{a}, {b}, C⟩ := by
  refine ⟨fun hEI ↦ ⟨zero_le_one, fun h hh ↦ ?_⟩,
    modelsApprox_imp_modelsEI fun _ hh ↦ hh⟩
  rw [one_mul, CITriple.eval_mk]
  by_cases haC : a ∈ C
  · rw [condMutualInfo_of_subset_left hh (Finset.singleton_subset_iff.mpr haC)]
    exact ciSetEval_nonneg hh S
  by_cases hbC : b ∈ C
  · rw [condMutualInfo_of_subset_right hh (Finset.singleton_subset_iff.mpr hbC)]
    exact ciSetEval_nonneg hh S
  let Z : Finset I := S.biUnion fun σ ↦ σ.lhs ∩ σ.rhs
  have hZsub : ∀ σ ∈ S, σ.lhs ∩ σ.rhs ⊆ Z := fun σ hσ ↦
    Finset.subset_biUnion_of_mem (fun σ ↦ σ.lhs ∩ σ.rhs) hσ
  by_cases haZ : a ∈ Z
  · rcases Finset.mem_biUnion.mp haZ with ⟨σ, hσ, haσ⟩
    have h1 : condMutualInfo h {a} {b} C ≤ h {a} := by
      have hle : condMutualInfo h {a} {b} C ≤ condMutualInfo h {a} {a} C := by
        rw [condMutualInfo_self_eq, condMutualInfo_def]
        have hnn : 0 ≤ condRank h {a} ({b} ∪ C) :=
          PaperLib.InformationTheory.IsPolymatroidRank.condRank_nonneg hh {a} ({b} ∪ C)
        rw [condRank_def, ← Finset.union_assoc] at hnn
        linarith
      have hanti : condRank h {a} C ≤ condRank h {a} ∅ :=
        PaperLib.InformationTheory.IsPolymatroidRank.condRank_mono_right hh {a}
          (Finset.empty_subset C)
      rw [condMutualInfo_self_eq, ← condRank_def] at hle
      rw [PaperLib.InformationTheory.IsPolymatroidRank.condRank_empty_right_eq hh] at hanti
      linarith
    have h2 : h {a} ≤ σ.eval h := by
      rw [CITriple.eval_def, hSmarg σ hσ]
      have hha : h {a} = condMutualInfo h {a} {a} ∅ := by
        rw [condMutualInfo_self_eq, Finset.union_empty, hh.map_empty, sub_zero]
      rw [hha]
      exact condMutualInfo_le_of_subset hh
        (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp haσ).1)
        (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp haσ).2)
        Subset.rfl (Finset.empty_subset _)
    have h3 : σ.eval h ≤ ciSetEval h S := by
      rw [ciSetEval_eq_add_erase h hσ]
      linarith [ciSetEval_nonneg hh (S.erase σ)]
    linarith
  by_cases hbZ : b ∈ Z
  · rcases Finset.mem_biUnion.mp hbZ with ⟨σ, hσ, hbσ⟩
    have h1 : condMutualInfo h {a} {b} C ≤ h {b} := by
      rw [condMutualInfo_comm]
      have hle : condMutualInfo h {b} {a} C ≤ condMutualInfo h {b} {b} C := by
        rw [condMutualInfo_self_eq, condMutualInfo_def]
        have hnn : 0 ≤ condRank h {b} ({a} ∪ C) :=
          PaperLib.InformationTheory.IsPolymatroidRank.condRank_nonneg hh {b} ({a} ∪ C)
        rw [condRank_def, ← Finset.union_assoc] at hnn
        linarith
      have hanti : condRank h {b} C ≤ condRank h {b} ∅ :=
        PaperLib.InformationTheory.IsPolymatroidRank.condRank_mono_right hh {b}
          (Finset.empty_subset C)
      rw [condMutualInfo_self_eq, ← condRank_def] at hle
      rw [PaperLib.InformationTheory.IsPolymatroidRank.condRank_empty_right_eq hh] at hanti
      linarith
    have h2 : h {b} ≤ σ.eval h := by
      rw [CITriple.eval_def, hSmarg σ hσ]
      have hhb : h {b} = condMutualInfo h {b} {b} ∅ := by
        rw [condMutualInfo_self_eq, Finset.union_empty, hh.map_empty, sub_zero]
      rw [hhb]
      exact condMutualInfo_le_of_subset hh
        (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hbσ).1)
        (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hbσ).2)
        Subset.rfl (Finset.empty_subset _)
    have h3 : σ.eval h ≤ ciSetEval h S := by
      rw [ciSetEval_eq_add_erase h hσ]
      linarith [ciSetEval_nonneg hh (S.erase σ)]
    linarith
  by_cases hab : a = b
  · exfalso
    subst hab
    let ind : Finset I → ℝ := fun A ↦ if a ∈ A then 1 else 0
    have hind : ind ∈ gammaSet I := by
      refine ⟨by simp [ind], fun A B hAB ↦ ?_, fun A B ↦ ?_⟩
      · dsimp only [ind]
        by_cases hA : a ∈ A
        · simp [hA, hAB hA]
        · simp only [hA, ↓reduceIte]; split_ifs <;> norm_num
      · dsimp only [ind]
        by_cases hA : a ∈ A <;> by_cases hB : a ∈ B <;> simp [hA, hB]
    have hS0 : ciSetEval ind S = 0 := by
      rw [ciSetEval_def]
      refine Finset.sum_eq_zero fun σ hσ ↦ ?_
      rw [CITriple.eval_def, hSmarg σ hσ, condMutualInfo_def]
      dsimp only [ind]
      have hnot : ¬ (a ∈ σ.lhs ∧ a ∈ σ.rhs) := fun ⟨h1, h2⟩ ↦
        haZ (Finset.mem_biUnion.mpr ⟨σ, hσ, Finset.mem_inter.mpr ⟨h1, h2⟩⟩)
      by_cases h1 : a ∈ σ.lhs <;> by_cases h2 : a ∈ σ.rhs <;> simp [h1, h2] at hnot ⊢
    have hτ0 := hEI ind hind hS0
    rw [CITriple.eval_mk, condMutualInfo_def] at hτ0
    dsimp only [ind] at hτ0
    simp [haC] at hτ0
  let C₀ : Finset I := C \ Z
  let E : Finset I := C ∩ Z
  have hCE : C = C₀ ∪ E := (Finset.sdiff_union_inter C Z).symm
  have hEI_strip : ModelsEI (gammaSet I) (S.image (stripOverlap Z)) ⟨{a}, {b}, C₀⟩ := by
    intro g hg hS0
    let f : Finset I → ℝ := fun A ↦ g (A \ Z)
    have hf : f ∈ gammaSet I := isPolymatroidRank_sdiff hg Z
    have hfS : ciSetEval f S = 0 := by
      rw [ciSetEval_def]
      refine Finset.sum_eq_zero fun σ hσ ↦ ?_
      have hmem : stripOverlap Z σ ∈ S.image (stripOverlap Z) :=
        Finset.mem_image.mpr ⟨σ, hσ, rfl⟩
      have hge0 : ∀ x ∈ S.image (stripOverlap Z), 0 ≤ x.eval g :=
        fun x _ ↦ x.eval_nonneg hg
      have hσ0 : (stripOverlap Z σ).eval g = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hge0).mp hS0 (stripOverlap Z σ) hmem
      rw [eval_sdiff_eq, hSmarg σ hσ, Finset.empty_sdiff]
      simpa [CITriple.eval_def, stripOverlap] using hσ0
    have hτ0 := hEI f hf hfS
    rw [eval_sdiff_eq] at hτ0
    have ha_sd : ({a} : Finset I) \ Z = {a} :=
      Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_left.mpr haZ)
    have hb_sd : ({b} : Finset I) \ Z = {b} :=
      Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_left.mpr hbZ)
    simpa [CITriple.eval_mk, ha_sd, hb_sd, C₀] using hτ0
  have hmain := elemental_stripped_bound_aux C₀.card S hSmarg Z hZsub a b C₀ rfl hab
    (fun h ↦ haC (Finset.mem_sdiff.mp h).1) (fun h ↦ hbC (Finset.mem_sdiff.mp h).1)
    haZ hbZ Finset.sdiff_disjoint hEI_strip h hh
  have hpert : condMutualInfo h {a} {b} (C₀ ∪ E) ≤
      condMutualInfo h {a} {b} C₀ + condRank h E (C₀ ∪ {a}) :=
    condMutualInfo_add_cond_le_add_condRank hh {a} {b} C₀ E
  have hE_le_Z : condRank h E (C₀ ∪ {a}) ≤ condRank h Z (insert a C₀) := by
    rw [show C₀ ∪ {a} = insert a C₀ by ext x; simp]
    exact PaperLib.InformationTheory.IsPolymatroidRank.condRank_mono_left hh
      Finset.inter_subset_right (insert a C₀)
  have hZ_le_sum : condRank h Z (insert a C₀) ≤
      ∑ σ ∈ S, condRank h (σ.lhs ∩ σ.rhs) (insert a C₀) :=
    condRank_biUnion_le hh S (fun σ ↦ σ.lhs ∩ σ.rhs) (insert a C₀)
  rw [hCE]
  linarith

end ElementalMarginal

/-! ### 3. Main Marginal Implication Theorem -/

section MarginalTheorem

variable {I : Type*} [DecidableEq I]

private lemma modelsApprox_singleton_left_of_isMarginal {S : Finset (CITriple I)}
    (hSmarg : ∀ σ ∈ S, σ.isMarginal) (a : I) :
    ∀ (B C : Finset I), ModelsEI (gammaSet I) S ⟨{a}, B, C⟩ →
      ∀ h ∈ gammaSet I, condMutualInfo h {a} B C ≤ (B.card : ℝ) * ciSetEval h S := by
  intro B
  induction B using Finset.induction_on with
  | empty =>
    intro C _ h _
    simp
  | @insert b B' hbB' ih =>
    intro C hEI h hh
    have hsplit : ∀ f : Finset I → ℝ,
        condMutualInfo f {a} (insert b B') C =
          condMutualInfo f {a} {b} C + condMutualInfo f {a} B' (insert b C) :=
      fun f ↦ condMutualInfo_insert_right f {a} b B' C
    have hEI1 : ModelsEI (gammaSet I) S ⟨{a}, {b}, C⟩ := fun f hf hS0 ↦ by
      have h0 := hEI f hf hS0
      rw [CITriple.eval_mk, hsplit f] at h0
      rw [CITriple.eval_mk]
      linarith [condMutualInfo_nonneg hf {a} {b} C,
        condMutualInfo_nonneg hf {a} B' (insert b C)]
    have hEI2 : ModelsEI (gammaSet I) S ⟨{a}, B', insert b C⟩ := fun f hf hS0 ↦ by
      have h0 := hEI f hf hS0
      rw [CITriple.eval_mk, hsplit f] at h0
      rw [CITriple.eval_mk]
      linarith [condMutualInfo_nonneg hf {a} {b} C,
        condMutualInfo_nonneg hf {a} B' (insert b C)]
    have hle1 : condMutualInfo h {a} {b} C ≤ ciSetEval h S := by
      have h1 := ((modelsEI_gammaSet_iff_modelsApprox_one_elemental_of_isMarginal
        hSmarg a b C).mp hEI1).2 h hh
      simpa using h1
    have hle2 := ih (insert b C) hEI2 h hh
    rw [hsplit h, Finset.card_insert_of_notMem hbB', Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith

private lemma modelsApprox_card_mul_of_isMarginal_aux {S : Finset (CITriple I)}
    (hSmarg : ∀ σ ∈ S, σ.isMarginal) :
    ∀ (A B C : Finset I), ModelsEI (gammaSet I) S ⟨A, B, C⟩ →
      ∀ h ∈ gammaSet I,
        condMutualInfo h A B C ≤ ((A.card * B.card : ℕ) : ℝ) * ciSetEval h S := by
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro B C _ h _
    simp
  | @insert a A' haA' ih =>
    intro B C hEI h hh
    have hsplit : ∀ f : Finset I → ℝ,
        condMutualInfo f (insert a A') B C =
          condMutualInfo f {a} B C + condMutualInfo f A' B (insert a C) :=
      fun f ↦ condMutualInfo_insert_left f a A' B C
    have hEI1 : ModelsEI (gammaSet I) S ⟨{a}, B, C⟩ := fun f hf hS0 ↦ by
      have h0 := hEI f hf hS0
      rw [CITriple.eval_mk, hsplit f] at h0
      rw [CITriple.eval_mk]
      linarith [condMutualInfo_nonneg hf {a} B C,
        condMutualInfo_nonneg hf A' B (insert a C)]
    have hEI2 : ModelsEI (gammaSet I) S ⟨A', B, insert a C⟩ := fun f hf hS0 ↦ by
      have h0 := hEI f hf hS0
      rw [CITriple.eval_mk, hsplit f] at h0
      rw [CITriple.eval_mk]
      linarith [condMutualInfo_nonneg hf {a} B C,
        condMutualInfo_nonneg hf A' B (insert a C)]
    have hle1 := modelsApprox_singleton_left_of_isMarginal hSmarg a B C hEI1 h hh
    have hle2 := ih B (insert a C) hEI2 h hh
    rw [hsplit h, Finset.card_insert_of_notMem haA']
    have hcast : (((A'.card + 1) * B.card : ℕ) : ℝ) * ciSetEval h S =
        (B.card : ℝ) * ciSetEval h S + ((A'.card * B.card : ℕ) : ℝ) * ciSetEval h S := by
      push_cast
      ring
    linarith

/-- **Approximate implication from marginal conditional independencies**: for any finite set `S` of
marginal conditional independence triples and any consequent triple `τ = (A; B | C)`, exact
implication over `gammaSet I` holds if and only if `(|A| · |B|)`-approximate implication holds
over `gammaSet I`. -/
theorem modelsEI_gammaSet_iff_modelsApprox_card_mul_of_isMarginal
    {S : Finset (CITriple I)} (hSmarg : ∀ σ ∈ S, σ.isMarginal) (τ : CITriple I) :
    ModelsEI (gammaSet I) S τ ↔
      ModelsApprox (gammaSet I) ((τ.lhs.card * τ.rhs.card : ℕ) : ℝ) S τ := by
  refine ⟨fun hEI ↦ ⟨Nat.cast_nonneg _, fun h hh ↦ ?_⟩,
    modelsApprox_imp_modelsEI fun _ hh ↦ hh⟩
  rcases τ with ⟨A, B, C⟩
  exact modelsApprox_card_mul_of_isMarginal_aux hSmarg A B C hEI h hh

end MarginalTheorem

/-! ### 4. Intended-Domain Non-Vacuity Witness -/

section Witness

/-- Non-degenerate intended-domain witness on `Fin 3`: `S = {({0, 1}; {2} | ∅), ({0}; {1} | ∅)}`
is a marginal set, `τ = ({0}; {1} | {2})` satisfies both exact implication and `1`-approximate
implication over `gammaSet (Fin 3)`, and Bernstein's 3-bit parity distribution provides a
polymatroid with strictly positive `τ.eval h = Real.log 2 > 0`. -/
theorem marginal_approx_nontrivial_witness :
    let S : Finset (CITriple (Fin 3)) := {⟨{0, 1}, {2}, ∅⟩, ⟨{0}, {1}, ∅⟩}
    let τ : CITriple (Fin 3) := ⟨{0}, {1}, {2}⟩
    (∀ σ ∈ S, σ.isMarginal) ∧
      ModelsEI (gammaSet (Fin 3)) S τ ∧
      ModelsApprox (gammaSet (Fin 3)) ((τ.lhs.card * τ.rhs.card : ℕ) : ℝ) S τ ∧
      ∃ h ∈ gammaSet (Fin 3), 0 < τ.eval h := by
  intro S τ
  have hSmarg : ∀ σ ∈ S, σ.isMarginal := by
    simp [S, CITriple.isMarginal_iff]
  have hEI : ModelsEI (gammaSet (Fin 3)) S τ := by
    rw [modelsEI_iff]
    intro h hh hS0
    have hne : (⟨{0, 1}, {2}, ∅⟩ : CITriple (Fin 3)) ≠ ⟨{0}, {1}, ∅⟩ := by decide
    rw [ciSetEval_def, Finset.sum_pair hne] at hS0
    have h1 : 0 ≤ (⟨{0, 1}, {2}, ∅⟩ : CITriple (Fin 3)).eval h := CITriple.eval_nonneg hh _
    have h2 : 0 ≤ (⟨{0}, {1}, ∅⟩ : CITriple (Fin 3)).eval h := CITriple.eval_nonneg hh _
    have hle1 : (⟨{0}, {2}, {1}⟩ : CITriple (Fin 3)).eval h ≤
        (⟨{0, 1}, {2}, ∅⟩ : CITriple (Fin 3)).eval h :=
      eval_le_of_subset (τ := ⟨{0}, {2}, {1}⟩) (σ := ⟨{0, 1}, {2}, ∅⟩)
        (by decide) Subset.rfl (Finset.empty_subset _) (by decide) hh
    have hchain : τ.eval h ≤
        (⟨{0}, {1}, ∅⟩ : CITriple (Fin 3)).eval h +
          (⟨{0}, {2}, {1}⟩ : CITriple (Fin 3)).eval h := by
      rw [CITriple.eval_mk, CITriple.eval_mk, CITriple.eval_mk]
      have hu1 := condMutualInfo_union_right h {0} {1} {2} ∅
      have hu2 := condMutualInfo_union_right h {0} {2} {1} ∅
      rw [Finset.union_empty] at hu1 hu2
      rw [Finset.union_comm ({1} : Finset (Fin 3)) {2}] at hu1
      linarith [condMutualInfo_nonneg hh {0} {2} ∅]
    exact le_antisymm (by linarith) (CITriple.eval_nonneg hh _)
  have hApp := (modelsEI_gammaSet_iff_modelsApprox_card_mul_of_isMarginal hSmarg τ).mp hEI
  let hP : Finset (Fin 3) → ℝ := subsetEntropyReal (parityMeasure (Finset.univ : Finset (Fin 3)))
  have hV : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hτ_pos : 0 < τ.eval hP := by
    have hτ_eq : τ.eval hP = Real.log 2 := by
      rw [CITriple.eval_mk, condMutualInfo_def]
      dsimp only [hP]
      rw [subsetEntropyReal_parityMeasure hV ({0} ∪ {2}),
        subsetEntropyReal_parityMeasure hV ({1} ∪ {2}),
        subsetEntropyReal_parityMeasure hV ({0} ∪ {1} ∪ {2}),
        subsetEntropyReal_parityMeasure hV {2}]
      have hn02 : ¬ (Finset.univ : Finset (Fin 3)) ⊆ {0} ∪ {2} := by decide
      have hn12 : ¬ (Finset.univ : Finset (Fin 3)) ⊆ {1} ∪ {2} := by decide
      have h012 : (Finset.univ : Finset (Fin 3)) ⊆ {0} ∪ {1} ∪ {2} := by decide
      have hn2 : ¬ (Finset.univ : Finset (Fin 3)) ⊆ {2} := by decide
      simp only [hn02, hn12, h012, hn2, ↓reduceIte]
      have hc02 : (({0} : Finset (Fin 3)) ∪ {2}).card = 2 := by decide
      have hc12 : (({1} : Finset (Fin 3)) ∪ {2}).card = 2 := by decide
      have hc012 : (({0} : Finset (Fin 3)) ∪ {1} ∪ {2}).card = 3 := by decide
      have hc2 : ({2} : Finset (Fin 3)).card = 1 := by decide
      rw [hc02, hc12, hc012, hc2]
      norm_num
      ring
    rw [hτ_eq]
    exact Real.log_pos one_lt_two
  exact ⟨hSmarg, hEI, hApp, ⟨hP, isPolymatroidRank_parityMeasure _, hτ_pos⟩⟩

end Witness

end Papers.arxiv_2105_14463

end
