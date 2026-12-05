module

/- Source paper attribution (adapted work):
   Adapted from: Michal Boczek, Ondrej Hutník, Marek Kaluszka,
   "Choquet-Sugeno-like operator based on relation and conditional aggregation operators",
   arXiv:2102.00064 (v1), https://arxiv.org/abs/2102.00064.
   Copyright (c) 2021 Michal Boczek, Ondrej Hutník, Marek Kaluszka,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_2102_00064.Basic
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Chains, Sorting Bijections, Möbius Transform, and Dissimilarities

This module develops shared infrastructure for Sections 3 and 4 of Boczek, Hutník, and
Kaluszka, *Choquet-Sugeno-like operator based on relation and conditional aggregation operators*
(`arXiv:2102.00064v1`), under standard Lean axioms:

- finite-space boundedness of `choquetSugenoTerm` images and upper bounds by `choquetSugenoOp`;
- canonical strictly decreasing enumeration `chainSeq` of finite measurable chains in
  `decompChain X`, uniqueness of `StrictAnti` chain parametrizations, successor/predecessor maps
  `chainNext` and `chainPrev`, and the chain dependence relations `relPlus` ($\mathcal{R}^+$) and
  `relMinus` ($\mathcal{R}^-$);
- sorting bijections `IsSortingEquiv` / `sortingEquiv` on finite spaces, suffix sets
  `suffixSet` ($B_{(i)}$), prefix sets `prefixSet` ($C_{(i)}$), order-statistic identities for
  `infFamily` and `supFamily`, level-set identifications, and the pigeonhole order-statistic
  inequality `infFamily_eval_le_sorted_of_mem_sigma0`;
- the finite-space Möbius transform `mobiusTransform` ($\mathsf{Mob}_\mu$) with Möbius inversion
  `sum_mobiusTransform_powerset`, and dissimilarity functions `IsDissimilarity`.

## Main declarations

- `choquetSugenoTerm_bddAbove_of_finite`, `choquetSugenoTerm_le_choquetSugenoOp_of_finite`:
  finite-space boundedness and supremum bounds for `choquetSugenoOp`.
- `chainLen`, `chainSeq`, `chainNext`, `chainPrev`, `relPlus`, `relMinus`: canonical decreasing
  chain indexing and the relations $\mathcal{R}^+$ and $\mathcal{R}^-$.
- `IsSortingEquiv`, `sortingEquiv`, `suffixSet`, `prefixSet`,
  `infFamily_eval_le_sorted_of_mem_sigma0`: sorting bijections, $B_{(i)}$/$C_{(i)}$ sets, and the
  pigeonhole order-statistic bound.
- `mobiusTransform`, `sum_mobiusTransform_powerset`: the Möbius transform and Möbius inversion
  formula.
- `IsDissimilarity`, `isDissimilarity_abs_sub`: dissimilarity functions on $[0, \infty)^2$.

## Source correspondence

All anchors refer to `main.tex` (`arXiv:2102.00064v1`):

- `\label{ex:3.1}`(c) and Section 4 (`lines 461--469`): `chainLen`, `chainSeq`, `chainNext`,
  `chainPrev`, `relPlus`, `relMinus`, `choquetSugenoTerm_relPlus_eq`,
  `choquetSugenoTerm_relMinus_eq`.
- Section 4 (`lines 479, 581--583, 615--629, 653--655`): `IsSortingEquiv`, `sortingEquiv`,
  `apply_eq_of_isSortingEquiv`, `suffixSet`, `prefixSet`, `infFamily_eval_suffixSet`,
  `supFamily_eval_prefixSet`, `levelSet_eq_univ_of_zero`, `levelSet_eq_suffixSet_of_lt`,
  `infFamily_eval_le_sorted_of_mem_sigma0`.
- `\label{ex:3.6}`: `mobiusTransform`, `mobiusTransform_finset_apply`,
  `sum_mobiusTransform_powerset`.
- `\label{def:dis}`: `IsDissimilarity`, `isDissimilarity_iff`, `isDissimilarity_abs_sub`.

## Formalization notes

None.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2102_00064

/-! ### Finite-space boundedness for `choquetSugenoOp` -/

/-- On a finite space `X`, the set of collection sums of a decomposition system is finite. -/
theorem choquetSugenoTerm_image_finite {X : Type*} [Finite X] [MeasurableSpace X]
    {ℋ : DecompSystem X} (ℛ : RelationFamily ℋ) (L : ℝ → ℝ → ℝ → ℝ → ℝ)
    (𝒜 𝒜hat : CondAggFamily X) (μ : MonotoneMeasure X) (μhat : SignedSetFun X)
    (f : NonnegBddMeasFun X) :
    ((choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat f) '' (ℋ : Set (Set (Set X)))).Finite :=
  (Set.toFinite (ℋ : Set (Set (Set X)))).image _

/-- On a finite space `X`, the set of collection sums of a decomposition system is bounded
above. -/
theorem choquetSugenoTerm_bddAbove_of_finite {X : Type*} [Finite X] [MeasurableSpace X]
    {ℋ : DecompSystem X} (ℛ : RelationFamily ℋ) (L : ℝ → ℝ → ℝ → ℝ → ℝ)
    (𝒜 𝒜hat : CondAggFamily X) (μ : MonotoneMeasure X) (μhat : SignedSetFun X)
    (f : NonnegBddMeasFun X) :
    BddAbove ((choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat f) '' (ℋ : Set (Set (Set X)))) :=
  (choquetSugenoTerm_image_finite ℛ L 𝒜 𝒜hat μ μhat f).bddAbove

/-- On a finite space `X`, every collection sum for `𝒟 ∈ ℋ` is bounded above by
`choquetSugenoOp`. -/
theorem choquetSugenoTerm_le_choquetSugenoOp_of_finite {X : Type*} [Finite X] [MeasurableSpace X]
    {ℋ : DecompSystem X} {ℛ : RelationFamily ℋ} {L : ℝ → ℝ → ℝ → ℝ → ℝ}
    {𝒜 𝒜hat : CondAggFamily X} {μ : MonotoneMeasure X} {μhat : SignedSetFun X}
    {f : NonnegBddMeasFun X} {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ ℋ) :
    choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat f 𝒟 ≤ choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat f :=
  choquetSugenoTerm_le_choquetSugenoOp
    (choquetSugenoTerm_bddAbove_of_finite ℛ L 𝒜 𝒜hat μ μhat f) h𝒟

/-! ### Chain enumeration and dependence relations $\mathcal{R}^+$ and $\mathcal{R}^-$ -/

section Chains

variable {X : Type*} [MeasurableSpace X] [Nonempty X]

/-- Length of a finite nonempty measurable chain `𝒟 ∈ decompChain X`. -/
noncomputable def chainLen {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X) : ℕ :=
  h𝒟.1.toFinset.card

/-- Definitional unfolding of `chainLen`. -/
theorem chainLen_def {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X) :
    chainLen h𝒟 = h𝒟.1.toFinset.card := rfl

/-- Every chain in `decompChain X` has strictly positive length. -/
theorem chainLen_pos {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X) : 0 < chainLen h𝒟 := by
  have hfin : IsFiniteChain 𝒟 := mem_decompChain_iff.mp h𝒟
  have hne : 𝒟.Nonempty := (isFiniteChain_iff.mp hfin).2.1
  exact Finset.card_pos.mpr ((Set.Finite.toFinset_nonempty h𝒟.1).mpr hne)

/-- Unique strictly decreasing enumeration $D_0 \supset D_1 \supset \dots \supset D_{l-1}$ of a
finite chain `𝒟 ∈ decompChain X`. -/
noncomputable def chainSeq {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X)
    (i : Fin (chainLen h𝒟)) : Set X :=
  let hchain : IsChain (· ⊆ ·) 𝒟 :=
    (isFiniteChain_iff.mp (mem_decompChain_iff.mp h𝒟)).2.2.2
  let r : {D : Set X // D ∈ h𝒟.1.toFinset} → {D : Set X // D ∈ h𝒟.1.toFinset} → Prop :=
    fun A B ↦ B.1 ⊆ A.1
  let htrans : IsTrans _ r := ⟨fun _ _ _ h1 h2 ↦ h2.trans h1⟩
  let hant : Std.Antisymm r := ⟨fun _ _ h1 h2 ↦ Subtype.ext (Set.Subset.antisymm h2 h1)⟩
  let htot : Std.Total r :=
    ⟨fun A B ↦ hchain.total (h𝒟.1.mem_toFinset.mp B.2) (h𝒟.1.mem_toFinset.mp A.2)⟩
  let l := @Finset.sort _ h𝒟.1.toFinset.attach r (Classical.decRel r) htrans hant htot
  (l[i.1]'(by rw [Finset.length_sort, Finset.card_attach]; exact i.2)).1

private lemma chainSeq_properties {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X) :
    (∀ i : Fin (chainLen h𝒟), chainSeq h𝒟 i ∈ 𝒟) ∧
      StrictAnti (chainSeq h𝒟) ∧
      Set.range (chainSeq h𝒟) = 𝒟 := by
  have hchain : IsChain (· ⊆ ·) 𝒟 :=
    (isFiniteChain_iff.mp (mem_decompChain_iff.mp h𝒟)).2.2.2
  let r : {D : Set X // D ∈ h𝒟.1.toFinset} → {D : Set X // D ∈ h𝒟.1.toFinset} → Prop :=
    fun A B ↦ B.1 ⊆ A.1
  let hdec : DecidableRel r := Classical.decRel r
  let htrans : IsTrans _ r := ⟨fun _ _ _ h1 h2 ↦ h2.trans h1⟩
  let hant : Std.Antisymm r := ⟨fun _ _ h1 h2 ↦ Subtype.ext (Set.Subset.antisymm h2 h1)⟩
  let htot : Std.Total r :=
    ⟨fun A B ↦ hchain.total (h𝒟.1.mem_toFinset.mp B.2) (h𝒟.1.mem_toFinset.mp A.2)⟩
  let l := @Finset.sort _ h𝒟.1.toFinset.attach r hdec htrans hant htot
  have hlen_l : l.length = chainLen h𝒟 := by
    rw [Finset.length_sort, Finset.card_attach, chainLen_def]
  have hmem : ∀ i : Fin (chainLen h𝒟), chainSeq h𝒟 i ∈ 𝒟 := by
    intro i
    have hi : i.1 < l.length := Nat.lt_of_lt_of_eq i.2 hlen_l.symm
    exact h𝒟.1.mem_toFinset.mp (l[i.1]'hi).2
  refine ⟨hmem, ?_, ?_⟩
  · intro i j hij
    have hi : i.1 < l.length := Nat.lt_of_lt_of_eq i.2 hlen_l.symm
    have hj : j.1 < l.length := Nat.lt_of_lt_of_eq j.2 hlen_l.symm
    have hpair : l.Pairwise r :=
      @Finset.pairwise_sort _ h𝒟.1.toFinset.attach r hdec htrans hant htot
    have hnodup : l.Nodup :=
      @Finset.sort_nodup _ h𝒟.1.toFinset.attach r hdec htrans hant htot
    have hsub : (l[j.1]'hj).1 ⊆ (l[i.1]'hi).1 :=
      (List.pairwise_iff_getElem.mp hpair) i.1 j.1 hi hj hij
    have hne : l[i.1]'hi ≠ l[j.1]'hj := by
      intro heq
      have hidx := (List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨i.1, hi⟩) (a₂ := ⟨j.1, hj⟩) heq
      exact hij.ne (Fin.ext (congrArg (Fin.val : Fin l.length → ℕ) hidx))
    refine ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
    intro heq
    exact hne (Subtype.ext heq.symm)
  · apply Set.Subset.antisymm
    · rintro _ ⟨i, rfl⟩
      exact hmem i
    · intro D hD
      have hmem_l : (⟨D, h𝒟.1.mem_toFinset.mpr hD⟩ : {E : Set X // E ∈ h𝒟.1.toFinset}) ∈ l :=
        (@Finset.mem_sort _ h𝒟.1.toFinset.attach r hdec htrans hant htot _).mpr
          (Finset.mem_attach _ _)
      obtain ⟨k, hk, hlk⟩ := List.mem_iff_getElem.mp hmem_l
      exact ⟨⟨k, Nat.lt_of_lt_of_eq hk hlen_l⟩, congrArg Subtype.val hlk⟩

/-- Every element `chainSeq h𝒟 i` belongs to the chain `𝒟`. -/
theorem chainSeq_mem {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X) (i : Fin (chainLen h𝒟)) :
    chainSeq h𝒟 i ∈ 𝒟 :=
  (chainSeq_properties h𝒟).1 i

/-- Every element `chainSeq h𝒟 i` belongs to $\Sigma_0$. -/
theorem chainSeq_mem_sigma0 {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X)
    (i : Fin (chainLen h𝒟)) : chainSeq h𝒟 i ∈ nonemptyMeasurableSets X :=
  (isFiniteChain_iff.mp (mem_decompChain_iff.mp h𝒟)).2.2.1 (chainSeq_mem h𝒟 i)

/-- Every element `chainSeq h𝒟 i` is nonempty. -/
theorem chainSeq_ne_empty {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X)
    (i : Fin (chainLen h𝒟)) : chainSeq h𝒟 i ≠ ∅ :=
  ((mem_nonemptyMeasurableSets_iff.mp (chainSeq_mem_sigma0 h𝒟 i)).2).ne_empty

/-- `chainSeq h𝒟` is strictly decreasing with respect to set inclusion. -/
theorem chainSeq_strictAnti {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X) :
    StrictAnti (chainSeq h𝒟) :=
  (chainSeq_properties h𝒟).2.1

/-- `chainSeq h𝒟` is antitone with respect to set inclusion. -/
theorem chainSeq_antitone {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X) :
    Antitone (chainSeq h𝒟) :=
  (chainSeq_strictAnti h𝒟).antitone

/-- `chainSeq h𝒟` is injective. -/
theorem chainSeq_injective {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X) :
    Function.Injective (chainSeq h𝒟) :=
  (chainSeq_strictAnti h𝒟).injective

/-- The range of `chainSeq h𝒟` equals `𝒟`. -/
theorem chainSeq_range {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X) :
    Set.range (chainSeq h𝒟) = 𝒟 :=
  (chainSeq_properties h𝒟).2.2

/-- Any strictly decreasing sequence of `m > 0` sets in $\Sigma_0$ has range in `decompChain X`. -/
theorem mem_decompChain_range_of_strictAnti {m : ℕ} (hm : 0 < m) {S : Fin m → Set X}
    (hS_mem : ∀ i, S i ∈ nonemptyMeasurableSets X) (hS_anti : StrictAnti S) :
    Set.range S ∈ decompChain X := by
  rw [mem_decompChain_iff, isFiniteChain_iff]
  refine ⟨Set.finite_range S, ⟨S ⟨0, hm⟩, ⟨⟨0, hm⟩, rfl⟩⟩, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hS_mem i
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    rcases le_total i j with hij | hji
    · exact Or.inr (hS_anti.antitone hij)
    · exact Or.inl (hS_anti.antitone hji)

/-- The length of the chain generated by a strictly decreasing `m`-tuple equals `m`. -/
theorem chainLen_range_of_strictAnti {m : ℕ} (hm : 0 < m) {S : Fin m → Set X}
    (hS_mem : ∀ i, S i ∈ nonemptyMeasurableSets X) (hS_anti : StrictAnti S) :
    chainLen (mem_decompChain_range_of_strictAnti hm hS_mem hS_anti) = m := by
  let h𝒟 := mem_decompChain_range_of_strictAnti hm hS_mem hS_anti
  rw [chainLen_def, ← Set.ncard_eq_toFinset_card _ h𝒟.1,
    Set.ncard_range_of_injective hS_anti.injective, Nat.card_eq_fintype_card, Fintype.card_fin]

omit [MeasurableSpace X] [Nonempty X] in
private lemma strictAnti_eq_of_range_eq {m : ℕ} {f g : Fin m → Set X}
    (hf : StrictAnti f) (hg : StrictAnti g) (hr : Set.range f = Set.range g) : f = g := by
  have haux : ∀ k : ℕ, ∀ hk : k < m, f ⟨k, hk⟩ = g ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hfg : f ⟨k, hk⟩ ∈ Set.range g := hr ▸ ⟨⟨k, hk⟩, rfl⟩
      obtain ⟨a, ha⟩ := hfg
      have hka : k ≤ a.1 := by
        by_contra! hlt
        have heq := ih a.1 hlt a.2
        have hinj := hf.injective (heq.trans ha)
        exact hlt.ne (congrArg Fin.val hinj)
      have hgf : g ⟨k, hk⟩ ∈ Set.range f := hr.symm ▸ ⟨⟨k, hk⟩, rfl⟩
      obtain ⟨b, hb⟩ := hgf
      have hkb : k ≤ b.1 := by
        by_contra! hlt
        have heq := ih b.1 hlt b.2
        have hinj := hg.injective (heq.symm.trans hb)
        exact hlt.ne (congrArg Fin.val hinj)
      exact Set.Subset.antisymm (ha ▸ hg.antitone hka) (hb ▸ hf.antitone hkb)
  funext i
  exact haux i.1 i.2

/-- On the range of a strictly decreasing `m`-tuple `S`, `chainSeq` recovers `S`. -/
theorem chainSeq_range_of_strictAnti {m : ℕ} (hm : 0 < m) {S : Fin m → Set X}
    (hS_mem : ∀ i, S i ∈ nonemptyMeasurableSets X) (hS_anti : StrictAnti S)
    (i : Fin (chainLen (mem_decompChain_range_of_strictAnti hm hS_mem hS_anti))) :
    chainSeq (mem_decompChain_range_of_strictAnti hm hS_mem hS_anti) i =
      S ⟨i.1, Nat.lt_of_lt_of_eq i.2 (chainLen_range_of_strictAnti hm hS_mem hS_anti)⟩ := by
  let h𝒟 := mem_decompChain_range_of_strictAnti hm hS_mem hS_anti
  have hlen : chainLen h𝒟 = m := chainLen_range_of_strictAnti hm hS_mem hS_anti
  let f : Fin m → Set X := fun j ↦ chainSeq h𝒟 ⟨j.1, Nat.lt_of_lt_of_eq j.2 hlen.symm⟩
  have hf_anti : StrictAnti f := fun a b hab ↦
    chainSeq_strictAnti h𝒟 (show (⟨a.1, Nat.lt_of_lt_of_eq a.2 hlen.symm⟩ : Fin (chainLen h𝒟)) <
      ⟨b.1, Nat.lt_of_lt_of_eq b.2 hlen.symm⟩ from hab)
  have hrange : Set.range f = Set.range S := by
    rw [← chainSeq_range h𝒟]
    ext y
    simp only [Set.mem_range, f]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨⟨j.1, Nat.lt_of_lt_of_eq j.2 hlen.symm⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨⟨j.1, Nat.lt_of_lt_of_eq j.2 hlen⟩, rfl⟩
  have hfun : f = S := strictAnti_eq_of_range_eq hf_anti hS_anti hrange
  exact congrFun hfun ⟨i.1, Nat.lt_of_lt_of_eq i.2 hlen⟩

/-- The successor set $D_{i+1}$ along a finite decreasing chain $D_0 \supset \dots \supset D_{l-1}$,
with $D_l = \emptyset$. -/
noncomputable def chainNext {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X)
    (i : Fin (chainLen h𝒟)) : Set X :=
  if h : i.1 + 1 < chainLen h𝒟 then chainSeq h𝒟 ⟨i.1 + 1, h⟩ else ∅

/-- Definitional unfolding of `chainNext`. -/
theorem chainNext_def {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X)
    (i : Fin (chainLen h𝒟)) :
    chainNext h𝒟 i =
      if h : i.1 + 1 < chainLen h𝒟 then chainSeq h𝒟 ⟨i.1 + 1, h⟩ else ∅ := rfl

/-- Evaluation of `chainNext` at a non-terminal index `i.1 + 1 < chainLen h𝒟`. -/
theorem chainNext_of_lt {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X)
    {i : Fin (chainLen h𝒟)} (h : i.1 + 1 < chainLen h𝒟) :
    chainNext h𝒟 i = chainSeq h𝒟 ⟨i.1 + 1, h⟩ := by
  rw [chainNext_def, dite_eq_left_of_eq_true (eq_true h)]

/-- Evaluation of `chainNext` at the last index `i.1 + 1 = chainLen h𝒟`. -/
theorem chainNext_of_eq_last {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X)
    {i : Fin (chainLen h𝒟)} (h : i.1 + 1 = chainLen h𝒟) :
    chainNext h𝒟 i = ∅ := by
  have hnot : ¬ (i.1 + 1 < chainLen h𝒟) := by omega
  rw [chainNext_def, dite_eq_right_of_eq_false (eq_false hnot)]

/-- The successor set `chainNext h𝒟 i` is a subset of `chainSeq h𝒟 i`. -/
theorem chainNext_subset {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X)
    (i : Fin (chainLen h𝒟)) : chainNext h𝒟 i ⊆ chainSeq h𝒟 i := by
  by_cases h : i.1 + 1 < chainLen h𝒟
  · rw [chainNext_of_lt h𝒟 h]
    exact chainSeq_antitone h𝒟 (Nat.le_succ i.1)
  · rw [chainNext_def, dite_eq_right_of_eq_false (eq_false h)]
    exact Set.empty_subset _

/-- Every successor set `chainNext h𝒟 i` is measurable. -/
theorem measurableSet_chainNext {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X)
    (i : Fin (chainLen h𝒟)) : MeasurableSet (chainNext h𝒟 i) := by
  by_cases h : i.1 + 1 < chainLen h𝒟
  · rw [chainNext_of_lt h𝒟 h]
    exact (mem_nonemptyMeasurableSets_iff.mp (chainSeq_mem_sigma0 h𝒟 _)).1
  · rw [chainNext_def, dite_eq_right_of_eq_false (eq_false h)]
    exact MeasurableSet.empty

/-- The predecessor set $D_{i-1}$ along a finite decreasing chain
$D_0 \supset \dots \supset D_{l-1}$, with $D_{-1} = \emptyset$. -/
noncomputable def chainPrev {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X)
    (i : Fin (chainLen h𝒟)) : Set X :=
  if h : 0 < i.1 then chainSeq h𝒟 ⟨i.1 - 1, by omega⟩ else ∅

/-- Definitional unfolding of `chainPrev`. -/
theorem chainPrev_def {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X)
    (i : Fin (chainLen h𝒟)) :
    chainPrev h𝒟 i =
      if h : 0 < i.1 then chainSeq h𝒟 ⟨i.1 - 1, by omega⟩ else ∅ := rfl

/-- Evaluation of `chainPrev` when `i.1 = 0`. -/
theorem chainPrev_of_eq_zero {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X)
    {i : Fin (chainLen h𝒟)} (h : i.1 = 0) : chainPrev h𝒟 i = ∅ := by
  have hnot : ¬ (0 < i.1) := by omega
  rw [chainPrev_def, dite_eq_right_of_eq_false (eq_false hnot)]

/-- Evaluation of `chainPrev` at index `0`. -/
@[simp]
theorem chainPrev_zero {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X) :
    chainPrev h𝒟 ⟨0, chainLen_pos h𝒟⟩ = ∅ :=
  chainPrev_of_eq_zero h𝒟 rfl

/-- Evaluation of `chainPrev` at a positive index `0 < i.1`. -/
theorem chainPrev_of_pos {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X)
    {i : Fin (chainLen h𝒟)} (h : 0 < i.1) :
    chainPrev h𝒟 i = chainSeq h𝒟 ⟨i.1 - 1, by omega⟩ := by
  rw [chainPrev_def, dite_eq_left_of_eq_true (eq_true h)]

/-- For `0 < i.1`, `chainSeq h𝒟 i` is a subset of `chainPrev h𝒟 i`. -/
theorem chainSeq_subset_chainPrev_of_pos {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X)
    {i : Fin (chainLen h𝒟)} (h : 0 < i.1) :
    chainSeq h𝒟 i ⊆ chainPrev h𝒟 i := by
  rw [chainPrev_of_pos h𝒟 h]
  exact chainSeq_antitone h𝒟 (Nat.sub_le i.1 1)

/-- Every predecessor set `chainPrev h𝒟 i` is measurable. -/
theorem measurableSet_chainPrev {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X)
    (i : Fin (chainLen h𝒟)) : MeasurableSet (chainPrev h𝒟 i) := by
  by_cases h : 0 < i.1
  · rw [chainPrev_of_pos h𝒟 h]
    exact (mem_nonemptyMeasurableSets_iff.mp (chainSeq_mem_sigma0 h𝒟 _)).1
  · rw [chainPrev_of_eq_zero h𝒟 (by omega)]
    exact MeasurableSet.empty

end Chains

/-- The successor dependence relation $\mathcal{R}^+$ on `decompChain X`, mapping
$\mathcal{D}_l = \{D_0 \supset \dots \supset D_{l-1}\}$ to
$\{(D_0, D_1), (D_1, D_2), \dots, (D_{l-1}, \emptyset)\}$. -/
noncomputable def relPlus (X : Type*) [MeasurableSpace X] [Nonempty X] :
    RelationFamily (decompChain X) where
  rel 𝒟 := by
    classical
    exact if h𝒟 : 𝒟 ∈ decompChain X then
      Finset.univ.image (fun i : Fin (chainLen h𝒟) ↦ (chainSeq h𝒟 i, chainNext h𝒟 i))
    else ∅
  mem_domain' 𝒟 h𝒟 p hp := by
    classical
    simp only [h𝒟, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and] at hp
    obtain ⟨i, rfl⟩ := hp
    refine ⟨Or.inl (chainSeq_mem h𝒟 i), ?_⟩
    by_cases h : i.1 + 1 < chainLen h𝒟
    · rw [chainNext_of_lt h𝒟 h]
      exact Or.inl (chainSeq_mem h𝒟 _)
    · rw [chainNext_def, dite_eq_right_of_eq_false (eq_false h)]
      exact Or.inr rfl

/-- Evaluation of `(relPlus X).rel 𝒟` on `𝒟 ∈ decompChain X`. -/
theorem relPlus_rel_eq {X : Type*} [MeasurableSpace X] [Nonempty X] {𝒟 : Set (Set X)}
    (h𝒟 : 𝒟 ∈ decompChain X) :
    (relPlus X).rel 𝒟 =
      Finset.univ.image (fun i : Fin (chainLen h𝒟) ↦ (chainSeq h𝒟 i, chainNext h𝒟 i)) := by
  classical
  dsimp only [relPlus]
  rw [dite_eq_left_of_eq_true (eq_true h𝒟)]

/-- Collection sum along `relPlus X` indexed by `Fin (chainLen h𝒟)`. -/
theorem choquetSugenoTerm_relPlus_eq {X : Type*} [MeasurableSpace X] [Nonempty X]
    (L : ℝ → ℝ → ℝ → ℝ → ℝ) (𝒜 𝒜hat : CondAggFamily X) (μ : MonotoneMeasure X)
    (μhat : SignedSetFun X) (f : NonnegBddMeasFun X)
    {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X) :
    choquetSugenoTerm (relPlus X) L 𝒜 𝒜hat μ μhat f 𝒟 =
      ∑ i : Fin (chainLen h𝒟),
        L (𝒜.eval (chainSeq h𝒟 i) f) (𝒜hat.eval (chainNext h𝒟 i) f)
          (μ (chainSeq h𝒟 i)) (μhat (chainNext h𝒟 i)) := by
  rw [choquetSugenoTerm_def, relPlus_rel_eq h𝒟, Finset.sum_image]
  intro i _ j _ hij
  exact chainSeq_injective h𝒟 (congrArg Prod.fst hij)

/-- Evaluation of `choquetSugenoTerm (relPlus X)` on the range of an explicit strictly
decreasing chain `S : Fin m → Set X`. -/
theorem choquetSugenoTerm_relPlus_range_of_strictAnti {X : Type*} [MeasurableSpace X] [Nonempty X]
    (L : ℝ → ℝ → ℝ → ℝ → ℝ) (𝒜 𝒜hat : CondAggFamily X) (μ : MonotoneMeasure X)
    (μhat : SignedSetFun X) (f : NonnegBddMeasFun X) {m : ℕ} (hm : 0 < m)
    {S : Fin m → Set X} (hS_mem : ∀ i, S i ∈ nonemptyMeasurableSets X)
    (hS_anti : StrictAnti S) :
    choquetSugenoTerm (relPlus X) L 𝒜 𝒜hat μ μhat f (Set.range S) =
      ∑ i : Fin m,
        L (𝒜.eval (S i) f)
          (𝒜hat.eval (if h : i.1 + 1 < m then S ⟨i.1 + 1, h⟩ else ∅) f)
          (μ (S i))
          (μhat (if h : i.1 + 1 < m then S ⟨i.1 + 1, h⟩ else ∅)) := by
  let h𝒟 := mem_decompChain_range_of_strictAnti hm hS_mem hS_anti
  have hlen : chainLen h𝒟 = m := chainLen_range_of_strictAnti hm hS_mem hS_anti
  rw [choquetSugenoTerm_relPlus_eq L 𝒜 𝒜hat μ μhat f h𝒟]
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun j ↦ ?_
  have hj : chainSeq h𝒟 j = S (finCongr hlen j) :=
    chainSeq_range_of_strictAnti hm hS_mem hS_anti j
  have hnext : chainNext h𝒟 j =
      if h : (finCongr hlen j).1 + 1 < m then S ⟨(finCongr hlen j).1 + 1, h⟩ else ∅ := by
    change chainNext h𝒟 j = if h : j.1 + 1 < m then S ⟨j.1 + 1, h⟩ else ∅
    by_cases h : j.1 + 1 < m
    · have h' : j.1 + 1 < chainLen h𝒟 := Nat.lt_of_lt_of_eq h hlen.symm
      rw [chainNext_of_lt h𝒟 h', dite_eq_left_of_eq_true (eq_true h)]
      exact chainSeq_range_of_strictAnti hm hS_mem hS_anti ⟨j.1 + 1, h'⟩
    · have hnot : ¬ (j.1 + 1 < chainLen h𝒟) := fun hc ↦ h (Nat.lt_of_lt_of_eq hc hlen)
      rw [chainNext_def, dite_eq_right_of_eq_false (eq_false hnot),
        dite_eq_right_of_eq_false (eq_false h)]
  rw [hj, hnext]

/-- The predecessor dependence relation $\mathcal{R}^-$ on `decompChain X`, mapping
$\mathcal{D}_l = \{D_0 \supset \dots \supset D_{l-1}\}$ to
$\{(D_0, \emptyset), (D_1, D_0), \dots, (D_{l-1}, D_{l-2})\}$. -/
noncomputable def relMinus (X : Type*) [MeasurableSpace X] [Nonempty X] :
    RelationFamily (decompChain X) where
  rel 𝒟 := by
    classical
    exact if h𝒟 : 𝒟 ∈ decompChain X then
      Finset.univ.image (fun i : Fin (chainLen h𝒟) ↦ (chainSeq h𝒟 i, chainPrev h𝒟 i))
    else ∅
  mem_domain' 𝒟 h𝒟 p hp := by
    classical
    simp only [h𝒟, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and] at hp
    obtain ⟨i, rfl⟩ := hp
    refine ⟨Or.inl (chainSeq_mem h𝒟 i), ?_⟩
    by_cases h : 0 < i.1
    · rw [chainPrev_of_pos h𝒟 h]
      exact Or.inl (chainSeq_mem h𝒟 _)
    · rw [chainPrev_of_eq_zero h𝒟 (by omega)]
      exact Or.inr rfl

/-- Evaluation of `(relMinus X).rel 𝒟` on `𝒟 ∈ decompChain X`. -/
theorem relMinus_rel_eq {X : Type*} [MeasurableSpace X] [Nonempty X] {𝒟 : Set (Set X)}
    (h𝒟 : 𝒟 ∈ decompChain X) :
    (relMinus X).rel 𝒟 =
      Finset.univ.image (fun i : Fin (chainLen h𝒟) ↦ (chainSeq h𝒟 i, chainPrev h𝒟 i)) := by
  classical
  dsimp only [relMinus]
  rw [dite_eq_left_of_eq_true (eq_true h𝒟)]

/-- Collection sum along `relMinus X` indexed by `Fin (chainLen h𝒟)`. -/
theorem choquetSugenoTerm_relMinus_eq {X : Type*} [MeasurableSpace X] [Nonempty X]
    (L : ℝ → ℝ → ℝ → ℝ → ℝ) (𝒜 𝒜hat : CondAggFamily X) (μ : MonotoneMeasure X)
    (μhat : SignedSetFun X) (f : NonnegBddMeasFun X)
    {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X) :
    choquetSugenoTerm (relMinus X) L 𝒜 𝒜hat μ μhat f 𝒟 =
      ∑ i : Fin (chainLen h𝒟),
        L (𝒜.eval (chainSeq h𝒟 i) f) (𝒜hat.eval (chainPrev h𝒟 i) f)
          (μ (chainSeq h𝒟 i)) (μhat (chainPrev h𝒟 i)) := by
  rw [choquetSugenoTerm_def, relMinus_rel_eq h𝒟, Finset.sum_image]
  intro i _ j _ hij
  exact chainSeq_injective h𝒟 (congrArg Prod.fst hij)

/-- Evaluation of `choquetSugenoTerm (relMinus X)` on the range of an explicit strictly
decreasing chain `S : Fin m → Set X`. -/
theorem choquetSugenoTerm_relMinus_range_of_strictAnti {X : Type*} [MeasurableSpace X] [Nonempty X]
    (L : ℝ → ℝ → ℝ → ℝ → ℝ) (𝒜 𝒜hat : CondAggFamily X) (μ : MonotoneMeasure X)
    (μhat : SignedSetFun X) (f : NonnegBddMeasFun X) {m : ℕ} (hm : 0 < m)
    {S : Fin m → Set X} (hS_mem : ∀ i, S i ∈ nonemptyMeasurableSets X)
    (hS_anti : StrictAnti S) :
    choquetSugenoTerm (relMinus X) L 𝒜 𝒜hat μ μhat f (Set.range S) =
      ∑ i : Fin m,
        L (𝒜.eval (S i) f)
          (𝒜hat.eval (if h : 0 < i.1 then S ⟨i.1 - 1, by omega⟩ else ∅) f)
          (μ (S i))
          (μhat (if h : 0 < i.1 then S ⟨i.1 - 1, by omega⟩ else ∅)) := by
  let h𝒟 := mem_decompChain_range_of_strictAnti hm hS_mem hS_anti
  have hlen : chainLen h𝒟 = m := chainLen_range_of_strictAnti hm hS_mem hS_anti
  rw [choquetSugenoTerm_relMinus_eq L 𝒜 𝒜hat μ μhat f h𝒟]
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun j ↦ ?_
  have hj : chainSeq h𝒟 j = S (finCongr hlen j) :=
    chainSeq_range_of_strictAnti hm hS_mem hS_anti j
  have hprev : chainPrev h𝒟 j =
      if h : 0 < (finCongr hlen j).1 then S ⟨(finCongr hlen j).1 - 1, by omega⟩ else ∅ := by
    change chainPrev h𝒟 j = if h : 0 < j.1 then S ⟨j.1 - 1, by omega⟩ else ∅
    by_cases h : 0 < j.1
    · rw [chainPrev_of_pos h𝒟 h, dite_eq_left_of_eq_true (eq_true h)]
      exact chainSeq_range_of_strictAnti hm hS_mem hS_anti ⟨j.1 - 1, by omega⟩
    · rw [chainPrev_of_eq_zero h𝒟 (by omega), dite_eq_right_of_eq_false (eq_false h)]
  rw [hj, hprev]

/-! ### Sorting bijections, suffix/prefix sets, and order statistics -/

section Sorting

/-- A bijection `σ : Fin (Fintype.card X) ≃ X` sorts `f` in nondecreasing order:
$f(\sigma(0)) \le f(\sigma(1)) \le \dots \le f(\sigma(n-1))$. -/
def IsSortingEquiv {X : Type*} [Fintype X] [MeasurableSpace X]
    (f : NonnegBddMeasFun X) (σ : Fin (Fintype.card X) ≃ X) : Prop :=
  Monotone (fun i ↦ f (σ i))

/-- Characterization of `IsSortingEquiv`. -/
@[simp, grind =]
theorem isSortingEquiv_iff {X : Type*} [Fintype X] [MeasurableSpace X]
    {f : NonnegBddMeasFun X} {σ : Fin (Fintype.card X) ≃ X} :
    IsSortingEquiv f σ ↔ Monotone (fun i ↦ f (σ i)) := Iff.rfl

/-- Canonical sorting bijection for `f` on a finite measurable space. -/
noncomputable def sortingEquiv {X : Type*} [Fintype X] [MeasurableSpace X]
    (f : NonnegBddMeasFun X) : Fin (Fintype.card X) ≃ X :=
  let e := (Fintype.equivFin X).symm
  (Tuple.sort (fun i ↦ f (e i))).trans e

/-- `sortingEquiv f` is a sorting bijection for `f`. -/
theorem isSortingEquiv_sortingEquiv {X : Type*} [Fintype X] [MeasurableSpace X]
    (f : NonnegBddMeasFun X) : IsSortingEquiv f (sortingEquiv f) := by
  rw [isSortingEquiv_iff]
  exact Tuple.monotone_sort (fun i ↦ f ((Fintype.equivFin X).symm i))

/-- Every nonnegative bounded measurable function on a finite space admits a sorting
bijection. -/
theorem exists_isSortingEquiv {X : Type*} [Fintype X] [MeasurableSpace X]
    (f : NonnegBddMeasFun X) : ∃ σ : Fin (Fintype.card X) ≃ X, IsSortingEquiv f σ :=
  ⟨sortingEquiv f, isSortingEquiv_sortingEquiv f⟩

/-- Any two sorting bijections for `f` yield the same order statistics $f(\sigma_1(i)) =
f(\sigma_2(i))$. -/
theorem apply_eq_of_isSortingEquiv {X : Type*} [Fintype X] [MeasurableSpace X]
    {f : NonnegBddMeasFun X} {σ₁ σ₂ : Fin (Fintype.card X) ≃ X}
    (h₁ : IsSortingEquiv f σ₁) (h₂ : IsSortingEquiv f σ₂) (i : Fin (Fintype.card X)) :
    f (σ₁ i) = f (σ₂ i) := by
  let e := Fintype.equivFin X
  let g : Fin (Fintype.card X) → ℝ := fun k ↦ f (e.symm k)
  have h1' : Monotone (g ∘ ⇑(σ₁.trans e)) := by
    simpa [g, e, Function.comp_def] using isSortingEquiv_iff.mp h₁
  have h2' : Monotone (g ∘ ⇑(σ₂.trans e)) := by
    simpa [g, e, Function.comp_def] using isSortingEquiv_iff.mp h₂
  have heq := Tuple.unique_monotone h1' h2'
  simpa [g, e] using congrFun heq i

/-- The suffix set $B_{(k)} = \{\sigma(j) : k \le j\}$ associated with a bijection `σ` and
cutoff `k : ℕ`. -/
def suffixSet {X : Type*} [Fintype X] (σ : Fin (Fintype.card X) ≃ X) (k : ℕ) : Set X :=
  {x : X | k ≤ (σ.symm x).1}

/-- Definitional unfolding of `suffixSet`. -/
theorem suffixSet_def {X : Type*} [Fintype X] (σ : Fin (Fintype.card X) ≃ X) (k : ℕ) :
    suffixSet σ k = {x : X | k ≤ (σ.symm x).1} := rfl

/-- Membership in `suffixSet σ k`. -/
@[simp, grind =]
theorem mem_suffixSet_iff {X : Type*} [Fintype X] (σ : Fin (Fintype.card X) ≃ X)
    (k : ℕ) (x : X) : x ∈ suffixSet σ k ↔ k ≤ (σ.symm x).1 := Iff.rfl

/-- The prefix set $C_{(k)} = \{\sigma(j) : j < k\}$ associated with a bijection `σ` and
cutoff `k : ℕ`. -/
def prefixSet {X : Type*} [Fintype X] (σ : Fin (Fintype.card X) ≃ X) (k : ℕ) : Set X :=
  {x : X | (σ.symm x).1 < k}

/-- Definitional unfolding of `prefixSet`. -/
theorem prefixSet_def {X : Type*} [Fintype X] (σ : Fin (Fintype.card X) ≃ X) (k : ℕ) :
    prefixSet σ k = {x : X | (σ.symm x).1 < k} := rfl

/-- Membership in `prefixSet σ k`. -/
@[simp, grind =]
theorem mem_prefixSet_iff {X : Type*} [Fintype X] (σ : Fin (Fintype.card X) ≃ X)
    (k : ℕ) (x : X) : x ∈ prefixSet σ k ↔ (σ.symm x).1 < k := Iff.rfl

/-- `suffixSet σ 0` is the whole space `Set.univ`. -/
@[simp]
theorem suffixSet_zero {X : Type*} [Fintype X] (σ : Fin (Fintype.card X) ≃ X) :
    suffixSet σ 0 = Set.univ := by
  ext x
  simp

/-- `suffixSet σ k` is empty whenever `Fintype.card X ≤ k`. -/
theorem suffixSet_of_card_le {X : Type*} [Fintype X] (σ : Fin (Fintype.card X) ≃ X)
    {k : ℕ} (hk : Fintype.card X ≤ k) : suffixSet σ k = ∅ := by
  ext x
  simp only [mem_suffixSet_iff, Set.mem_empty_iff_false, iff_false, not_le]
  exact lt_of_lt_of_le (σ.symm x).2 hk

/-- `prefixSet σ 0` is empty. -/
@[simp]
theorem prefixSet_zero {X : Type*} [Fintype X] (σ : Fin (Fintype.card X) ≃ X) :
    prefixSet σ 0 = ∅ := by
  ext x
  simp

/-- `prefixSet σ (Fintype.card X)` is the whole space `Set.univ`. -/
theorem prefixSet_card {X : Type*} [Fintype X] (σ : Fin (Fintype.card X) ≃ X) :
    prefixSet σ (Fintype.card X) = Set.univ := by
  ext x
  simp only [mem_prefixSet_iff, Set.mem_univ, iff_true]
  exact (σ.symm x).2

/-- The complement of `suffixSet σ k` is `prefixSet σ k`. -/
@[simp]
theorem compl_suffixSet {X : Type*} [Fintype X] (σ : Fin (Fintype.card X) ≃ X) (k : ℕ) :
    (suffixSet σ k)ᶜ = prefixSet σ k := by
  ext x
  simp

/-- The complement of `prefixSet σ k` is `suffixSet σ k`. -/
@[simp]
theorem compl_prefixSet {X : Type*} [Fintype X] (σ : Fin (Fintype.card X) ≃ X) (k : ℕ) :
    (prefixSet σ k)ᶜ = suffixSet σ k := by
  ext x
  simp

/-- `suffixSet σ` is antitone in the cutoff `k`. -/
theorem suffixSet_antitone {X : Type*} [Fintype X] (σ : Fin (Fintype.card X) ≃ X) :
    Antitone (suffixSet σ) := by
  intro j k hjk x hx
  exact hjk.trans hx

/-- `fun i : Fin (Fintype.card X) ↦ suffixSet σ i.1` is strictly decreasing. -/
theorem suffixSet_strictAnti {X : Type*} [Fintype X] (σ : Fin (Fintype.card X) ≃ X) :
    StrictAnti (fun i : Fin (Fintype.card X) ↦ suffixSet σ i.1) := by
  intro i j hij
  refine ssubset_iff_subset_ne.mpr ⟨suffixSet_antitone σ hij.le, ?_⟩
  intro heq
  have hi : σ i ∈ suffixSet σ i.1 := by simp
  dsimp only at heq
  rw [← heq] at hi
  simp only [mem_suffixSet_iff, Equiv.symm_apply_apply] at hi
  exact (lt_of_lt_of_le hij hi).false

/-- Cardinality of `prefixSet σ k` when `k ≤ Fintype.card X`. -/
theorem ncard_prefixSet {X : Type*} [Fintype X] (σ : Fin (Fintype.card X) ≃ X)
    {k : ℕ} (hk : k ≤ Fintype.card X) : (prefixSet σ k).ncard = k := by
  refine Set.ncard_eq_of_bijective (fun i hi ↦ σ ⟨i, lt_of_lt_of_le hi hk⟩) ?_ ?_ ?_
  · intro x hx
    rw [mem_prefixSet_iff] at hx
    exact ⟨(σ.symm x).1, hx, by simp⟩
  · intro i hi
    simp [hi]
  · intro i j hi hj heq
    have hfin := σ.injective heq
    exact congrArg Fin.val hfin

/-- Cardinality of `suffixSet σ k` when `k ≤ Fintype.card X`. -/
theorem ncard_suffixSet {X : Type*} [Fintype X] (σ : Fin (Fintype.card X) ≃ X)
    {k : ℕ} (hk : k ≤ Fintype.card X) : (suffixSet σ k).ncard = Fintype.card X - k := by
  rw [← compl_prefixSet, Set.ncard_compl, Nat.card_eq_fintype_card, ncard_prefixSet σ hk]

/-- Each suffix set `suffixSet σ i.1` belongs to $\Sigma_0$ on a discrete finite space. -/
theorem suffixSet_mem_sigma0 {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (σ : Fin (Fintype.card X) ≃ X)
    (i : Fin (Fintype.card X)) : suffixSet σ i.1 ∈ nonemptyMeasurableSets X :=
  ⟨MeasurableSet.of_discrete, ⟨σ i, by simp⟩⟩

/-- Each prefix set `prefixSet σ (i.1 + 1)` belongs to $\Sigma_0$ on a discrete finite space. -/
theorem prefixSet_mem_sigma0 {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (σ : Fin (Fintype.card X) ≃ X)
    (i : Fin (Fintype.card X)) : prefixSet σ (i.1 + 1) ∈ nonemptyMeasurableSets X :=
  ⟨MeasurableSet.of_discrete, ⟨σ i, by simp⟩⟩

/-- On a finite discrete space, $\mathsf{A}^{\inf}(f \mid B_{(i)}) = f(\sigma(i))$ for any
sorting bijection `σ` of `f`. -/
theorem infFamily_eval_suffixSet {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {f : NonnegBddMeasFun X} {σ : Fin (Fintype.card X) ≃ X}
    (hσ : IsSortingEquiv f σ) (i : Fin (Fintype.card X)) :
    (infFamily X).eval (suffixSet σ i.1) f = f (σ i) := by
  rw [infFamily_eval_of_mem (suffixSet_mem_sigma0 σ i)]
  apply le_antisymm
  · exact csInf_le (f.bddBelow_image _) ⟨σ i, by simp, rfl⟩
  · refine le_csInf ((suffixSet_mem_sigma0 σ i).2.image f) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_suffixSet_iff] at hx
    have hle : f (σ i) ≤ f (σ (σ.symm x)) := (isSortingEquiv_iff.mp hσ) hx
    simpa using hle

/-- On a finite discrete space, $\mathsf{A}^{\sup}(f \mid C_{(i+1)}) = f(\sigma(i))$ for any
sorting bijection `σ` of `f`. -/
theorem supFamily_eval_prefixSet {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {f : NonnegBddMeasFun X} {σ : Fin (Fintype.card X) ≃ X}
    (hσ : IsSortingEquiv f σ) (i : Fin (Fintype.card X)) :
    (supFamily X).eval (prefixSet σ (i.1 + 1)) f = f (σ i) := by
  rw [supFamily_eval_of_mem (prefixSet_mem_sigma0 σ i)]
  apply le_antisymm
  · refine csSup_le ((prefixSet_mem_sigma0 σ i).2.image f) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_prefixSet_iff] at hx
    have hle : f (σ (σ.symm x)) ≤ f (σ i) := (isSortingEquiv_iff.mp hσ) (Nat.lt_succ_iff.mp hx)
    simpa using hle
  · exact le_csSup (f.bddAbove_image _) ⟨σ i, by simp, rfl⟩

/-- At the minimum index `i.1 = 0`, the level set $\{f \ge f(\sigma(i))\}$ is `Set.univ`. -/
theorem levelSet_eq_univ_of_zero {X : Type*} [Fintype X] [MeasurableSpace X]
    {f : NonnegBddMeasFun X} {σ : Fin (Fintype.card X) ≃ X}
    (hσ : IsSortingEquiv f σ) (i : Fin (Fintype.card X)) (hi : i.1 = 0) :
    f.levelSet (f (σ i)) = Set.univ := by
  ext x
  simp only [NonnegBddMeasFun.mem_levelSet_iff, Set.mem_univ, iff_true]
  have hle : i ≤ σ.symm x := by
    change i.1 ≤ (σ.symm x).1
    omega
  simpa using (isSortingEquiv_iff.mp hσ) hle

/-- Whenever $f(\sigma(i-1)) < f(\sigma(i))$, the level set $\{f \ge f(\sigma(i))\}$ equals
the suffix set $B_{(i)}$. -/
theorem levelSet_eq_suffixSet_of_lt {X : Type*} [Fintype X] [MeasurableSpace X]
    {f : NonnegBddMeasFun X} {σ : Fin (Fintype.card X) ≃ X}
    (hσ : IsSortingEquiv f σ) (i : Fin (Fintype.card X)) (hi : 0 < i.1)
    (hlt : f (σ ⟨i.1 - 1, by omega⟩) < f (σ i)) :
    f.levelSet (f (σ i)) = suffixSet σ i.1 := by
  ext x
  simp only [NonnegBddMeasFun.mem_levelSet_iff, mem_suffixSet_iff]
  constructor
  · intro hfx
    by_contra! hlt_idx
    have hle : σ.symm x ≤ ⟨i.1 - 1, by omega⟩ := by
      change (σ.symm x).1 ≤ i.1 - 1
      omega
    have hmono : f (σ (σ.symm x)) ≤ f (σ ⟨i.1 - 1, by omega⟩) :=
      (isSortingEquiv_iff.mp hσ) hle
    simp only [Equiv.apply_symm_apply] at hmono
    linarith
  · intro hle
    have hmono : f (σ i) ≤ f (σ (σ.symm x)) := (isSortingEquiv_iff.mp hσ) hle
    simpa using hmono

/-- Pigeonhole order-statistic inequality: for any $D \in \Sigma_0$ on a finite measurable space
and any sorting bijection `σ` of `f`, setting $k = |X| - |D|$ gives $k < |X|$, $|B_{(k)}| = |D|$,
and $\mathsf{A}^{\inf}(f \mid D) \le f(\sigma(k))$. -/
theorem infFamily_eval_le_sorted_of_mem_sigma0 {X : Type*} [Fintype X] [MeasurableSpace X]
    {f : NonnegBddMeasFun X} {σ : Fin (Fintype.card X) ≃ X}
    (hσ : IsSortingEquiv f σ) {D : Set X} (hD : D ∈ nonemptyMeasurableSets X) :
    ∃ hk : Fintype.card X - D.ncard < Fintype.card X,
      (suffixSet σ (Fintype.card X - D.ncard)).ncard = D.ncard ∧
      (infFamily X).eval D f ≤ f (σ ⟨Fintype.card X - D.ncard, hk⟩) := by
  have hD_pos : 0 < D.ncard := (Set.ncard_pos (Set.toFinite D)).mpr hD.2
  have hD_le : D.ncard ≤ Fintype.card X := by
    simpa [Nat.card_eq_fintype_card] using Set.ncard_le_card D
  have hk : Fintype.card X - D.ncard < Fintype.card X := by omega
  refine ⟨hk, ?_, ?_⟩
  · rw [ncard_suffixSet σ hk.le]
    omega
  · by_contra! hgt
    have hsub : D ⊆ suffixSet σ (Fintype.card X - D.ncard + 1) := by
      intro x hx
      rw [mem_suffixSet_iff]
      by_contra! hlt
      have hle : σ.symm x ≤ ⟨Fintype.card X - D.ncard, hk⟩ := by
        change (σ.symm x).1 ≤ Fintype.card X - D.ncard
        omega
      have hfx : f x ≤ f (σ ⟨Fintype.card X - D.ncard, hk⟩) := by
        simpa using (isSortingEquiv_iff.mp hσ) hle
      have hinf_le : (infFamily X).eval D f ≤ f x := by
        rw [infFamily_eval_of_mem hD]
        exact csInf_le (f.bddBelow_image D) ⟨x, hx, rfl⟩
      linarith
    have hcard_le : D.ncard ≤ (suffixSet σ (Fintype.card X - D.ncard + 1)).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [ncard_suffixSet σ (by omega)] at hcard_le
    omega

end Sorting

/-! ### Möbius transform and dissimilarity functions -/

section MobiusAndDissimilarity

/-- The Möbius transform $\mathsf{Mob}_\mu(D) = \sum_{C \subseteq D} (-1)^{|D \setminus C|} \mu(C)$
of a monotone measure $\mu$ on a finite space `X`, viewed as a signed set function vanishing on
$\emptyset$. -/
noncomputable def mobiusTransform {X : Type*} [Fintype X] [MeasurableSpace X]
    (μ : MonotoneMeasure X) : SignedSetFun X where
  toFun D := by
    classical
    exact ∑ C ∈ D.toFinite.toFinset.powerset,
      (-1 : ℝ) ^ (D.toFinite.toFinset \ C).card * μ (C : Set X)
  map_empty' := by
    classical
    simp

/-- Definitional unfolding of `mobiusTransform`. -/
theorem mobiusTransform_def {X : Type*} [Fintype X] [MeasurableSpace X]
    (μ : MonotoneMeasure X) (D : Set X) :
    mobiusTransform μ D = by
      classical
      exact ∑ C ∈ D.toFinite.toFinset.powerset,
        (-1 : ℝ) ^ (D.toFinite.toFinset \ C).card * μ (C : Set X) := rfl

/-- Evaluation of `mobiusTransform` on a `Finset X`. -/
@[simp, grind =]
theorem mobiusTransform_finset_apply {X : Type*} [Fintype X] [MeasurableSpace X]
    [DecidableEq X] (μ : MonotoneMeasure X) (D : Finset X) :
    mobiusTransform μ (D : Set X) =
      ∑ C ∈ D.powerset, (-1 : ℝ) ^ (D \ C).card * μ (C : Set X) := by
  classical
  rw [mobiusTransform_def]
  simp only [Finset.finite_toSet_toFinset]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  congr 3
  exact Finset.ext fun x ↦ by simp

private lemma sum_powerset_neg_one_pow {X : Type*} [DecidableEq X] (S : Finset X) :
    ∑ B ∈ S.powerset, (-1 : ℝ) ^ B.card = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have himg : ∑ B ∈ S.powerset.image (insert a), (-1 : ℝ) ^ B.card =
          -∑ B ∈ S.powerset, (-1 : ℝ) ^ B.card := by
        rw [Finset.sum_image]
        · simp only [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun B hB ↦ ?_
          have haB : a ∉ B := fun h ↦ ha (Finset.mem_powerset.mp hB h)
          rw [Finset.card_insert_of_notMem haB, pow_succ]
          ring
        · intro B₁ hB₁ B₂ hB₂ heq
          have ha1 : a ∉ B₁ := fun h ↦ ha (Finset.mem_powerset.mp hB₁ h)
          have ha2 : a ∉ B₂ := fun h ↦ ha (Finset.mem_powerset.mp hB₂ h)
          have := congrArg (fun T ↦ T.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      rw [himg, add_neg_cancel, ite_eq_right_iff.mpr]
      intro h
      exact (Finset.insert_ne_empty a S h).elim
    · rw [Finset.disjoint_left]
      intro B hB1 hB2
      rw [Finset.mem_image] at hB2
      obtain ⟨B₀, _, rfl⟩ := hB2
      exact ha (Finset.mem_powerset.mp hB1 (Finset.mem_insert_self a B₀))

/-- Möbius inversion formula: $\sum_{C \subseteq D} \mathsf{Mob}_\mu(C) = \mu(D)$ for every
`D : Finset X`. -/
theorem sum_mobiusTransform_powerset {X : Type*} [Fintype X] [MeasurableSpace X]
    (μ : MonotoneMeasure X) (D : Finset X) :
    ∑ C ∈ D.powerset, mobiusTransform μ (C : Set X) = μ (D : Set X) := by
  classical
  have hterm : ∀ C : Finset X, mobiusTransform μ (C : Set X) =
      ∑ A ∈ C.powerset, (-1 : ℝ) ^ (C \ A).card * μ (A : Set X) :=
    fun C ↦ mobiusTransform_finset_apply μ C
  simp_rw [hterm]
  have hexp : ∀ C ∈ D.powerset,
      (∑ A ∈ C.powerset, (-1 : ℝ) ^ (C \ A).card * μ (A : Set X)) =
      ∑ A ∈ D.powerset, if A ⊆ C then (-1 : ℝ) ^ (C \ A).card * μ (A : Set X) else 0 := by
    intro C hC
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext A
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.trans (Finset.mem_powerset.mp hC), h⟩, fun h ↦ h.2⟩
  calc
    ∑ C ∈ D.powerset, ∑ A ∈ C.powerset, (-1 : ℝ) ^ (C \ A).card * μ (A : Set X)
        = ∑ C ∈ D.powerset, ∑ A ∈ D.powerset,
            if A ⊆ C then (-1 : ℝ) ^ (C \ A).card * μ (A : Set X) else 0 :=
      Finset.sum_congr rfl hexp
    _ = ∑ A ∈ D.powerset, ∑ C ∈ D.powerset,
            if A ⊆ C then (-1 : ℝ) ^ (C \ A).card * μ (A : Set X) else 0 := Finset.sum_comm
    _ = ∑ A ∈ D.powerset, μ (A : Set X) *
            ∑ C ∈ D.powerset.filter (A ⊆ ·), (-1 : ℝ) ^ (C \ A).card := by
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun C _ ↦ mul_comm _ _
    _ = ∑ A ∈ D.powerset, μ (A : Set X) *
            ∑ B ∈ (D \ A).powerset, (-1 : ℝ) ^ B.card := by
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      congr 1
      refine Finset.sum_nbij' (fun C ↦ C \ A) (fun B ↦ A ∪ B) ?_ ?_ ?_ ?_ ?_
      · intro C hC
        simp only [Finset.mem_filter, Finset.mem_powerset] at hC ⊢
        exact Finset.sdiff_subset_sdiff hC.1 Subset.rfl
      · intro B hB
        simp only [Finset.mem_powerset, Finset.mem_filter] at hB ⊢
        exact ⟨Finset.union_subset (Finset.mem_powerset.mp hA) (hB.trans Finset.sdiff_subset),
          Finset.subset_union_left⟩
      · intro C hC
        simp only [Finset.mem_filter] at hC
        exact Finset.union_sdiff_of_subset hC.2
      · intro B hB
        rw [Finset.mem_powerset] at hB
        exact Finset.union_sdiff_cancel_left
          (Finset.disjoint_of_subset_right hB disjoint_sdiff_self_right)
      · intro _ _
        rfl
    _ = ∑ A ∈ D.powerset, if A = D then μ (A : Set X) else 0 := by
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      rw [sum_powerset_neg_one_pow]
      have hAD : A ⊆ D := Finset.mem_powerset.mp hA
      split_ifs with h1 h2 h2
      · exact mul_one _
      · exact (h2 (Finset.Subset.antisymm hAD (Finset.sdiff_eq_empty_iff_subset.mp h1))).elim
      · subst h2
        exact (h1 (Finset.sdiff_self A)).elim
      · exact mul_zero _
    _ = μ (D : Set X) := by
      rw [Finset.sum_ite_eq']
      simp

/-- A *dissimilarity function* on $[0, \infty)^2$: nonnegative, symmetric, definite
($\delta(x, y) = 0 \iff x = y$), and monotone along intervals $0 \le x \le y \le z$. -/
def IsDissimilarity (δ : ℝ → ℝ → ℝ) : Prop :=
  (∀ ⦃x y⦄, 0 ≤ x → 0 ≤ y → 0 ≤ δ x y) ∧
  (∀ ⦃x y⦄, 0 ≤ x → 0 ≤ y → δ x y = δ y x) ∧
  (∀ ⦃x y⦄, 0 ≤ x → 0 ≤ y → (δ x y = 0 ↔ x = y)) ∧
  (∀ ⦃x y z⦄, 0 ≤ x → x ≤ y → y ≤ z → δ x y ≤ δ x z ∧ δ y z ≤ δ x z)

/-- Characterization of `IsDissimilarity`. -/
@[simp, grind =]
theorem isDissimilarity_iff {δ : ℝ → ℝ → ℝ} :
    IsDissimilarity δ ↔
      (∀ ⦃x y⦄, 0 ≤ x → 0 ≤ y → 0 ≤ δ x y) ∧
      (∀ ⦃x y⦄, 0 ≤ x → 0 ≤ y → δ x y = δ y x) ∧
      (∀ ⦃x y⦄, 0 ≤ x → 0 ≤ y → (δ x y = 0 ↔ x = y)) ∧
      (∀ ⦃x y z⦄, 0 ≤ x → x ≤ y → y ≤ z → δ x y ≤ δ x z ∧ δ y z ≤ δ x z) := Iff.rfl

namespace IsDissimilarity

/-- Nonnegativity of a dissimilarity function on $[0, \infty)^2$. -/
theorem nonneg {δ : ℝ → ℝ → ℝ} (hδ : IsDissimilarity δ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ δ x y :=
  hδ.1 hx hy

/-- Symmetry of a dissimilarity function on $[0, \infty)^2$. -/
theorem symm {δ : ℝ → ℝ → ℝ} (hδ : IsDissimilarity δ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : δ x y = δ y x :=
  hδ.2.1 hx hy

/-- Zero-characterization of a dissimilarity function on $[0, \infty)^2$. -/
theorem eq_zero_iff {δ : ℝ → ℝ → ℝ} (hδ : IsDissimilarity δ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : δ x y = 0 ↔ x = y :=
  hδ.2.2.1 hx hy

/-- Self-dissimilarity vanishes on $[0, \infty)$. -/
theorem self {δ : ℝ → ℝ → ℝ} (hδ : IsDissimilarity δ) {x : ℝ} (hx : 0 ≤ x) :
    δ x x = 0 :=
  (hδ.eq_zero_iff hx hx).mpr rfl

/-- Left-subinterval monotonicity: for $0 \le x \le y \le z$, $\delta(x, y) \le \delta(x, z)$. -/
theorem mono_left {δ : ℝ → ℝ → ℝ} (hδ : IsDissimilarity δ) {x y z : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) : δ x y ≤ δ x z :=
  (hδ.2.2.2 hx hxy hyz).1

/-- Right-subinterval monotonicity: for $0 \le x \le y \le z$, $\delta(y, z) \le \delta(x, z)$. -/
theorem mono_right {δ : ℝ → ℝ → ℝ} (hδ : IsDissimilarity δ) {x y z : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) : δ y z ≤ δ x z :=
  (hδ.2.2.2 hx hxy hyz).2

end IsDissimilarity

/-- Absolute difference `fun x y ↦ |x - y|` is a dissimilarity function. -/
theorem isDissimilarity_abs_sub : IsDissimilarity (fun x y ↦ |x - y|) := by
  refine ⟨fun _ _ _ _ ↦ abs_nonneg _, fun x y _ _ ↦ abs_sub_comm x y,
    fun x y _ _ ↦ abs_eq_zero.trans sub_eq_zero, fun x y z _ hxy hyz ↦ ?_⟩
  dsimp only
  rw [abs_of_nonpos (sub_nonpos.mpr hxy), abs_of_nonpos (sub_nonpos.mpr (hxy.trans hyz)),
    abs_of_nonpos (sub_nonpos.mpr hyz)]
  exact ⟨by linarith, by linarith⟩

end MobiusAndDissimilarity

end Papers.arxiv_2102_00064
