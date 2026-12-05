module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Sehrawat, Bikash Bhattacharjya, "RNA
   Number of Some Parity Signed Generalized Petersen Graphs", arXiv:2110.03264,
   https://arxiv.org/abs/2110.03264. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_03264.MainBounds

/-!
# Exact *rna* Number of `P(n, 2)` (`arXiv:2110.03264`, Section 4.2)

This module formalizes Subsection 4.2 of `arXiv:2110.03264` determining the exact *rna* number of
generalized Petersen graphs of step `2`, `SimpleGraph.generalizedPetersenGraph n 2`, under
standard Lean axioms:

1. **Odd step-`2` generalized Petersen graphs (`n = 2 * l + 1`, `l ≥ 3`)**:
   - `Papers.arxiv_2110_03264.gp_odd_step_two_no_equicut_five` and
     `Papers.arxiv_2110_03264.gp_odd_step_two_rnaNumber_ne_five`: no equicut of size `5`, so
     `σ⁻(P(2l + 1, 2)) ≠ 5`.
   - `Papers.arxiv_2110_03264.gpOddStepTwoParityEquiv` and
     `Papers.arxiv_2110_03264.negEdgeCount_paritySignature_gpOddStepTwoParityEquiv`: explicit
     parity vertex labeling achieving `7` negative edges.
   - `Papers.arxiv_2110_03264.rnaNumber_generalizedPetersenGraph_odd_step_two`:
     `σ⁻(P(2l + 1, 2)) = 7`.
2. **Even step-`2` generalized Petersen graphs (`n = 2 * l`, `l ≥ 4`)**:
   - `Papers.arxiv_2110_03264.gp_even_step_two_no_equicut_four`: no equicut of size `4`.
   - `Papers.arxiv_2110_03264.gpEvenStepTwoParityEquiv` and
     `Papers.arxiv_2110_03264.negEdgeCount_paritySignature_gpEvenStepTwoParityEquiv`: explicit
     parity vertex labeling achieving `6` negative edges.
   - `Papers.arxiv_2110_03264.rnaNumber_generalizedPetersenGraph_even_step_two`:
     `σ⁻(P(2l, 2)) = 6`.

## Main declarations

* `Papers.arxiv_2110_03264.gp_odd_step_two_no_equicut_five`
* `Papers.arxiv_2110_03264.gp_odd_step_two_rnaNumber_ne_five`
* `Papers.arxiv_2110_03264.gpOddStepTwoParityEquiv`,
  `Papers.arxiv_2110_03264.gpOddStepTwoParityEquiv_inl_val`,
  `Papers.arxiv_2110_03264.gpOddStepTwoParityEquiv_inr_val`,
  `Papers.arxiv_2110_03264.negEdgeCount_paritySignature_gpOddStepTwoParityEquiv`,
  `Papers.arxiv_2110_03264.rnaNumber_generalizedPetersenGraph_odd_step_two`
* `Papers.arxiv_2110_03264.gp_even_step_two_no_equicut_four`
* `Papers.arxiv_2110_03264.gpEvenStepTwoParityEquiv`,
  `Papers.arxiv_2110_03264.gpEvenStepTwoParityEquiv_inl_val`,
  `Papers.arxiv_2110_03264.gpEvenStepTwoParityEquiv_inr_val`,
  `Papers.arxiv_2110_03264.negEdgeCount_paritySignature_gpEvenStepTwoParityEquiv`,
  `Papers.arxiv_2110_03264.rnaNumber_generalizedPetersenGraph_even_step_two`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.03264`), Subsection 4.2
(L331–426):

* Lemma 5 (``, L344–357):
  `Papers.arxiv_2110_03264.gp_odd_step_two_no_equicut_five`,
  `Papers.arxiv_2110_03264.gp_odd_step_two_rnaNumber_ne_five`.
* Theorem 11 (``, L333–335, L359–379):
  `Papers.arxiv_2110_03264.gpOddStepTwoParityEquiv`,
  `Papers.arxiv_2110_03264.gpOddStepTwoParityEquiv_inl_val`,
  `Papers.arxiv_2110_03264.gpOddStepTwoParityEquiv_inr_val`,
  `Papers.arxiv_2110_03264.negEdgeCount_paritySignature_gpOddStepTwoParityEquiv`,
  `Papers.arxiv_2110_03264.rnaNumber_generalizedPetersenGraph_odd_step_two`.
* Lemma 6 (``, L380–407):
  `Papers.arxiv_2110_03264.gp_even_step_two_no_equicut_four`.
* Theorem 12 (``, L337–339, L409–425):
  `Papers.arxiv_2110_03264.gpEvenStepTwoParityEquiv`,
  `Papers.arxiv_2110_03264.gpEvenStepTwoParityEquiv_inl_val`,
  `Papers.arxiv_2110_03264.gpEvenStepTwoParityEquiv_inr_val`,
  `Papers.arxiv_2110_03264.negEdgeCount_paritySignature_gpEvenStepTwoParityEquiv`,
  `Papers.arxiv_2110_03264.rnaNumber_generalizedPetersenGraph_even_step_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_03264

open SimpleGraph Finset

private lemma zmod_finEquiv_val {n : ℕ} [NeZero n] (i : Fin n) :
    (ZMod.finEquiv n i).val = i.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => rfl

private lemma mem_stepArc_one_zero_iff {n m : ℕ} [NeZero n] (hm : m ≤ n) (x : Fin n) :
    x ∈ stepArc 1 (0 : Fin n) m ↔ x.val < m := by
  rw [mem_stepArc_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp only [stepAdvance_def, Fin.val_zero, zero_add, mul_one]
    rw [Nat.mod_eq_of_lt (by omega)]
    exact ht
  · intro hx
    refine ⟨x.val, hx, ?_⟩
    apply Fin.ext
    simp only [stepAdvance_def, Fin.val_zero, zero_add, mul_one]
    exact Nat.mod_eq_of_lt x.isLt

private lemma card_sdiff_add_card_sdiff_le_spokes {n : ℕ} [NeZero n]
    (A : Finset (ZMod n ⊕ ZMod n)) :
    (gpOuterSet n A \ gpInnerSet n A).card + (gpInnerSet n A \ gpOuterSet n A).card ≤
      (gpSpokeCrossFinset n A).card := by
  let U := gpOuterSet n A
  let V := gpInnerSet n A
  let f : Fin n ↪ ZMod n := (ZMod.finEquiv n).toEquiv.toEmbedding
  have hdisj : Disjoint (U \ V) (V \ U) := by
    rw [Finset.disjoint_left]
    intro x hxU hxV
    exact (Finset.mem_sdiff.mp hxV).2 (Finset.mem_sdiff.mp hxU).1
  have hsub : ((U \ V) ∪ (V \ U)).map f ⊆ gpSpokeCrossFinset n A := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
    rw [mem_gpSpokeCrossFinset_iff]
    rcases Finset.mem_union.mp hx with hxUV | hxVU
    · obtain ⟨hxU, hxV⟩ := Finset.mem_sdiff.mp hxUV
      rw [mem_gpOuterSet_iff] at hxU
      rw [mem_gpInnerSet_iff] at hxV
      exact Or.inl ⟨hxU, hxV⟩
    · obtain ⟨hxV, hxU⟩ := Finset.mem_sdiff.mp hxVU
      rw [mem_gpInnerSet_iff] at hxV
      rw [mem_gpOuterSet_iff] at hxU
      exact Or.inr ⟨hxV, hxU⟩
  calc
    (U \ V).card + (V \ U).card = ((U \ V) ∪ (V \ U)).card :=
      (Finset.card_union_of_disjoint hdisj).symm
    _ = (((U \ V) ∪ (V \ U)).map f).card := (Finset.card_map f).symm
    _ ≤ (gpSpokeCrossFinset n A).card := Finset.card_le_card hsub

private lemma gpOuterSet_eq_gpInnerSet_of_spokes_zero {n : ℕ} [NeZero n]
    {A : Finset (ZMod n ⊕ ZMod n)} (hsp : (gpSpokeCrossFinset n A).card = 0) :
    gpOuterSet n A = gpInnerSet n A := by
  have hsp_empty : gpSpokeCrossFinset n A = ∅ := Finset.card_eq_zero.mp hsp
  ext i
  rw [mem_gpOuterSet_iff, mem_gpInnerSet_iff]
  have hi : ZMod.finEquiv n i ∉ gpSpokeCrossFinset n A := by simp [hsp_empty]
  rw [mem_gpSpokeCrossFinset_iff] at hi
  tauto

/-! ### 1. Odd Step-2 Generalized Petersen Graphs `GP(2 * l + 1, 2)` -/

section OddStepTwo

private lemma gcd_odd_two (l : ℕ) : Nat.gcd (2 * l + 1) 2 = 1 := by
  rw [Nat.gcd_comm, Nat.gcd_rec]
  simp [show (2 * l + 1) % 2 = 1 by omega]

private lemma gp_odd_step_two_no_equicut_five_aux {l : ℕ} (hl : 3 ≤ l)
    {A : Finset (ZMod (2 * l + 1) ⊕ ZMod (2 * l + 1))}
    (hU2 : ((stepGraph (2 * l + 1) 1).edgeBoundaryFinset (gpOuterSet (2 * l + 1) A)).card = 2)
    (hV2 : ((stepGraph (2 * l + 1) 2).edgeBoundaryFinset (gpInnerSet (2 * l + 1) A)).card = 2)
    (hsp1 : (gpSpokeCrossFinset (2 * l + 1) A).card = 1)
    (hUcard : (gpOuterSet (2 * l + 1) A).card = l + 1)
    (hVcard : (gpInnerSet (2 * l + 1) A).card = l) : False := by
  let U := gpOuterSet (2 * l + 1) A
  let V := gpInnerSet (2 * l + 1) A
  have hsp_ge := card_sdiff_add_card_sdiff_le_spokes A
  change (U \ V).card + (V \ U).card ≤ (gpSpokeCrossFinset (2 * l + 1) A).card at hsp_ge
  change U.card = l + 1 at hUcard
  change V.card = l at hVcard
  have hdiffU := Finset.card_sdiff_add_card_inter U V
  have hdiffV := Finset.card_sdiff_add_card_inter V U
  rw [Finset.inter_comm] at hdiffV
  have hVU_empty : V \ U = ∅ := by
    rw [← Finset.card_eq_zero]
    omega
  have hVU : V ⊆ U := Finset.sdiff_eq_empty_iff_subset.mp hVU_empty
  obtain ⟨r, hUeq⟩ := exists_eq_stepArc_of_card_edgeBoundaryFinset_stepGraph_eq_two
    (n := 2 * l + 1) (j := 1) (by omega) (by omega) (Nat.gcd_one_right _) hU2
  change U = stepArc 1 r U.card at hUeq
  rw [hUcard] at hUeq
  let e : Fin (2 * l + 1) ↪ Fin (2 * l + 1) := (Equiv.addRight (-r)).toEmbedding
  let U' : Finset (Fin (2 * l + 1)) := U.map e
  let V' : Finset (Fin (2 * l + 1)) := V.map e
  have hU'_eq : U' = stepArc 1 (0 : Fin (2 * l + 1)) (l + 1) := by
    dsimp only [U']
    rw [hUeq, ← stepArc_zero_map_addRight 1 r (l + 1)]
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_addRight, e]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa [add_assoc] using hz
    · intro hx
      refine ⟨x + r, ⟨x, hx, rfl⟩, ?_⟩
      simp [add_assoc]
  have hVU' : V' ⊆ U' := Finset.map_subset_map.mpr hVU
  have hU'_card : U'.card = l + 1 := (Finset.card_map e).trans hUcard
  have hV'_card : V'.card = l := (Finset.card_map e).trans hVcard
  have hsdiff_card : (U' \ V').card = 1 := by
    have hun : V' ∪ (U' \ V') = U' := Finset.union_sdiff_of_subset hVU'
    have hdisj : Disjoint V' (U' \ V') := Finset.disjoint_left.mpr fun x hxV' hxS ↦
      (Finset.mem_sdiff.mp hxS).2 hxV'
    have hcard := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint hdisj, hV'_card, hU'_card] at hcard
    omega
  obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have hj₀_mem : j₀ ∈ U' \ V' := by simp [hj₀_eq]
  obtain ⟨hj₀U', hj₀V'⟩ := Finset.mem_sdiff.mp hj₀_mem
  have hV'_erase : V' = U'.erase j₀ := by
    ext x
    rw [Finset.mem_erase]
    constructor
    · intro hx
      refine ⟨fun hxj ↦ hj₀V' (hxj ▸ hx), hVU' hx⟩
    · rintro ⟨hne, hxU'⟩
      by_contra hxV'
      have hxs : x ∈ U' \ V' := Finset.mem_sdiff.mpr ⟨hxU', hxV'⟩
      rw [hj₀_eq, Finset.mem_singleton] at hxs
      exact hne hxs
  have hV'_cut : ((stepGraph (2 * l + 1) 2).edgeBoundaryFinset V').card = 2 := by
    dsimp only [V']
    rw [card_edgeBoundaryFinset_stepGraph_map_addRight (-r) V]
    exact hV2
  have hexit_card : (stepExitFinset (2 * l + 1) 2 (by omega) V').card = 1 := by
    have h := card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits (n := 2 * l + 1) (j := 2)
      (by omega) (by omega) V'
    omega
  let Stay : Finset (Fin (2 * l + 1)) :=
    V'.filter fun x ↦ x + ⟨2, by omega⟩ ∈ V'
  have hStay_card : Stay.card = l - 1 := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (fun x : Fin (2 * l + 1) ↦ x + ⟨2, by omega⟩ ∈ V') (s := V')
    have hnot : (V'.filter fun x ↦ ¬ x + ⟨2, by omega⟩ ∈ V') =
        stepExitFinset (2 * l + 1) 2 (by omega) V' := by
      ext x
      simp [stepExitFinset_def]
    rw [hnot, hexit_card, hV'_card] at hsplit
    change Stay.card + 1 = l at hsplit
    omega
  have hU'_iff : ∀ x : Fin (2 * l + 1), x ∈ U' ↔ x.val ≤ l := fun x ↦ by
    rw [hU'_eq, mem_stepArc_one_zero_iff (by omega)]
    omega
  have hj₀_le : j₀.val ≤ l := (hU'_iff j₀).mp hj₀U'
  let target : Finset ℕ :=
    if j₀.val ≤ l - 2 then (Finset.range (l - 1)).erase j₀.val
    else (Finset.range (l - 1)).erase (j₀.val - 2)
  have htarget_card : target.card = l - 2 := by
    dsimp only [target]
    split_ifs with hle
    · rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
      omega
    · rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
      omega
  have hStay_sub : Stay.image Fin.val ⊆ target := by
    intro k hk
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hxV', hx2V'⟩ := Finset.mem_filter.mp hxS
    rw [hV'_erase, Finset.mem_erase, hU'_iff] at hxV' hx2V'
    have hx_le : x.val ≤ l := hxV'.2
    have hadd_val : (x + ⟨2, by omega⟩).val = x.val + 2 := by
      simp only [Fin.val_add]
      exact Nat.mod_eq_of_lt (by omega)
    have hx2_le : x.val + 2 ≤ l := hadd_val ▸ hx2V'.2
    have hne1 : x.val ≠ j₀.val := fun h ↦ hxV'.1 (Fin.ext h)
    have hne2 : x.val + 2 ≠ j₀.val := fun h ↦ hx2V'.1 (Fin.ext (hadd_val.trans h))
    dsimp only [target]
    split_ifs with hle
    · exact Finset.mem_erase.mpr ⟨hne1, Finset.mem_range.mpr (by omega)⟩
    · exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  have hStay_le : Stay.card ≤ l - 2 := by
    calc
      Stay.card = (Stay.image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ target.card := Finset.card_le_card hStay_sub
      _ = l - 2 := htarget_card
  omega

/-- An odd generalized Petersen graph `GP(2 * l + 1, 2)` with `3 ≤ l` has no equal-sided edge
cut of cardinality `5`. -/
theorem gp_odd_step_two_no_equicut_five {l : ℕ} (hl : 3 ≤ l)
    {A : Finset (ZMod (2 * l + 1) ⊕ ZMod (2 * l + 1))} (hA : A.card = 2 * l + 1) :
    ((generalizedPetersenGraph (2 * l + 1) 2).edgeBoundaryFinset A).card ≠ 5 := by
  intro hcut
  have hdecomp := card_edgeBoundaryFinset_generalizedPetersenGraph (n := 2 * l + 1) (k := 2)
    (by omega) (by omega) (by omega) A
  have hsp_lt : (gpSpokeCrossFinset (2 * l + 1) A).card < 2 * l + 1 := by omega
  obtain ⟨hU, hUc, hV, hVc⟩ := gpOuter_inner_proper_nonempty_of_spokes_lt hA hsp_lt
  have hU_ge : 2 ≤ ((stepGraph (2 * l + 1) 1).edgeBoundaryFinset
      (gpOuterSet (2 * l + 1) A)).card :=
    two_le_card_edgeBoundaryFinset_stepGraph_of_coprime (by omega) (by omega)
      (Nat.gcd_one_right _) hU hUc
  have hV_ge : 2 ≤ ((stepGraph (2 * l + 1) 2).edgeBoundaryFinset
      (gpInnerSet (2 * l + 1) A)).card :=
    two_le_card_edgeBoundaryFinset_stepGraph_of_coprime (by omega) (by omega)
      (gcd_odd_two l) hV hVc
  have hsp_mod : (gpSpokeCrossFinset (2 * l + 1) A).card % 2 = 1 := by
    rw [card_gpSpokeCrossFinset_mod_two, hA]
    omega
  have hU2 : ((stepGraph (2 * l + 1) 1).edgeBoundaryFinset
      (gpOuterSet (2 * l + 1) A)).card = 2 := by omega
  have hV2 : ((stepGraph (2 * l + 1) 2).edgeBoundaryFinset
      (gpInnerSet (2 * l + 1) A)).card = 2 := by omega
  have hsp1 : (gpSpokeCrossFinset (2 * l + 1) A).card = 1 := by omega
  have hsum := card_gpOuterSet_add_card_gpInnerSet A
  have hdiff := natAbs_sub_card_gpOuter_inner_le_spokes A
  rw [hA] at hsum
  rw [hsp1] at hdiff
  by_cases hUcard : (gpOuterSet (2 * l + 1) A).card = l + 1
  · have hVcard : (gpInnerSet (2 * l + 1) A).card = l := by omega
    exact gp_odd_step_two_no_equicut_five_aux hl hU2 hV2 hsp1 hUcard hVcard
  · have hUcard_eq : (gpOuterSet (2 * l + 1) A).card = l := by omega
    have hVcard_eq : (gpInnerSet (2 * l + 1) A).card = l + 1 := by omega
    have hUc2 : ((stepGraph (2 * l + 1) 1).edgeBoundaryFinset
        (gpOuterSet (2 * l + 1) Aᶜ)).card = 2 := by
      rw [gpOuterSet_compl, edgeBoundaryFinset_compl]
      exact hU2
    have hVc2 : ((stepGraph (2 * l + 1) 2).edgeBoundaryFinset
        (gpInnerSet (2 * l + 1) Aᶜ)).card = 2 := by
      rw [gpInnerSet_compl, edgeBoundaryFinset_compl]
      exact hV2
    have hspc1 : (gpSpokeCrossFinset (2 * l + 1) Aᶜ).card = 1 := by
      rw [gpSpokeCrossFinset_compl]
      exact hsp1
    have hUccard : (gpOuterSet (2 * l + 1) Aᶜ).card = l + 1 := by
      rw [gpOuterSet_compl, Finset.card_compl, Fintype.card_fin]
      omega
    have hVccard : (gpInnerSet (2 * l + 1) Aᶜ).card = l := by
      rw [gpInnerSet_compl, Finset.card_compl, Fintype.card_fin]
      omega
    exact gp_odd_step_two_no_equicut_five_aux hl hUc2 hVc2 hspc1 hUccard hVccard

/-- For `3 ≤ l`, the *rna* number of `GP(2 * l + 1, 2)` is not equal to `5`. -/
theorem gp_odd_step_two_rnaNumber_ne_five {l : ℕ} (hl : 3 ≤ l) :
    (generalizedPetersenGraph (2 * l + 1) 2).rnaNumber ≠ 5 := by
  obtain ⟨A, hA_half, hA_cut⟩ :=
    exists_card_edgeBoundaryFinset_eq_rnaNumber (generalizedPetersenGraph (2 * l + 1) 2)
  have hcard_half :
      Fintype.card (ZMod (2 * l + 1) ⊕ ZMod (2 * l + 1)) / 2 = 2 * l + 1 := by
    rw [Fintype.card_sum, ZMod.card (2 * l + 1)]
    omega
  have hA : A.card = 2 * l + 1 := hA_half.trans hcard_half
  rw [← hA_cut]
  exact gp_odd_step_two_no_equicut_five hl hA

/-- Explicit `0`-based parity vertex labeling of `GP(2 * l + 1, 2)` attaining seven negative
edges. -/
@[expose] def gpOddStepTwoParityEquiv (l : ℕ) :
    (ZMod (2 * l + 1) ⊕ ZMod (2 * l + 1)) ≃
      Fin (Fintype.card (ZMod (2 * l + 1) ⊕ ZMod (2 * l + 1))) where
  toFun
    | .inl i =>
      ⟨if i.val ≤ l then 2 * i.val else 2 * (i.val - (l + 1)) + 1, by
        have hlt := ZMod.val_lt i
        rw [Fintype.card_sum, ZMod.card (2 * l + 1)]
        split_ifs <;> omega⟩
    | .inr i =>
      ⟨if i.val = 0 then 4 * l + 1
        else if i.val ≤ l then 2 * l + 2 * i.val
        else 2 * i.val - 1, by
        have hlt := ZMod.val_lt i
        rw [Fintype.card_sum, ZMod.card (2 * l + 1)]
        split_ifs <;> omega⟩
  invFun x :=
    if x.val % 2 = 0 then
      if x.val ≤ 2 * l then .inl ((x.val / 2 : ℕ) : ZMod (2 * l + 1))
      else .inr (((x.val - 2 * l) / 2 : ℕ) : ZMod (2 * l + 1))
    else
      if x.val < 2 * l then .inl ((x.val / 2 + (l + 1) : ℕ) : ZMod (2 * l + 1))
      else if x.val = 4 * l + 1 then .inr 0
      else .inr (((x.val + 1) / 2 : ℕ) : ZMod (2 * l + 1))
  left_inv x := by
    cases x with
    | inl i =>
      have hlt := ZMod.val_lt i
      by_cases hi : i.val ≤ l
      · have hmod : (2 * i.val) % 2 = 0 := by omega
        have hle2 : 2 * i.val ≤ 2 * l := by omega
        simp only [hi, ↓reduceIte, hmod, hle2,
          show 2 * i.val / 2 = i.val by omega, ZMod.natCast_zmod_val]
      · have hmod : (2 * (i.val - (l + 1)) + 1) % 2 = 1 := by omega
        have hlt2 : 2 * (i.val - (l + 1)) + 1 < 2 * l := by omega
        simp only [hi, ↓reduceIte, hmod, one_ne_zero, hlt2,
          show (2 * (i.val - (l + 1)) + 1) / 2 + (l + 1) = i.val by omega,
          ZMod.natCast_zmod_val]
    | inr i =>
      have hlt := ZMod.val_lt i
      by_cases hi0 : i.val = 0
      · have hmod : (4 * l + 1) % 2 = 1 := by omega
        have hnot2 : ¬ (4 * l + 1 < 2 * l) := by omega
        simp only [hi0, ↓reduceIte, hmod, one_ne_zero, hnot2]
        apply congrArg Sum.inr
        exact (ZMod.val_eq_zero i).mp hi0 |>.symm
      · by_cases hil : i.val ≤ l
        · have hmod : (2 * l + 2 * i.val) % 2 = 0 := by omega
          have hnot2 : ¬ (2 * l + 2 * i.val ≤ 2 * l) := by omega
          simp only [hi0, ↓reduceIte, hil, hmod, hnot2,
            show (2 * l + 2 * i.val - 2 * l) / 2 = i.val by omega, ZMod.natCast_zmod_val]
        · have hmod : (2 * i.val - 1) % 2 = 1 := by omega
          have hnot2 : ¬ (2 * i.val - 1 < 2 * l) := by omega
          have hnot4 : 2 * i.val - 1 ≠ 4 * l + 1 := by omega
          simp only [hi0, ↓reduceIte, hil, hmod, one_ne_zero, hnot2, hnot4,
            show (2 * i.val - 1 + 1) / 2 = i.val by omega, ZMod.natCast_zmod_val]
  right_inv x := by
    have hcard : Fintype.card (ZMod (2 * l + 1) ⊕ ZMod (2 * l + 1)) = 4 * l + 2 := by
      rw [Fintype.card_sum, ZMod.card (2 * l + 1)]
      omega
    have hx : x.val < 4 * l + 2 := hcard ▸ x.isLt
    by_cases hmod : x.val % 2 = 0
    · by_cases hx2 : x.val ≤ 2 * l
      · simp only [hmod, ↓reduceIte, hx2]
        apply Fin.ext
        dsimp only
        rw [ZMod.val_natCast_of_lt (by omega)]
        have hle_l : x.val / 2 ≤ l := by omega
        simp only [hle_l, ↓reduceIte]
        omega
      · simp only [hmod, ↓reduceIte, hx2]
        apply Fin.ext
        dsimp only
        rw [ZMod.val_natCast_of_lt (by omega)]
        have hne0 : (x.val - 2 * l) / 2 ≠ 0 := by omega
        have hle_l : (x.val - 2 * l) / 2 ≤ l := by omega
        simp only [hne0, ↓reduceIte, hle_l]
        omega
    · by_cases hx2 : x.val < 2 * l
      · simp only [hmod, ↓reduceIte, hx2]
        apply Fin.ext
        dsimp only
        rw [ZMod.val_natCast_of_lt (by omega)]
        have hnot : ¬ (x.val / 2 + (l + 1) ≤ l) := by omega
        simp only [hnot, ↓reduceIte]
        omega
      · by_cases hx4 : x.val = 4 * l + 1
        · have hmod4 : (4 * l + 1) % 2 = 1 := by omega
          have hnot2 : ¬ (4 * l + 1 < 2 * l) := by omega
          apply Fin.ext
          simp [hx4, hmod4, hnot2, ZMod.val_zero]
        · simp only [hmod, ↓reduceIte, hx2, hx4]
          apply Fin.ext
          dsimp only
          rw [ZMod.val_natCast_of_lt (by omega)]
          have hne0 : (x.val + 1) / 2 ≠ 0 := by omega
          have hnot_l : ¬ ((x.val + 1) / 2 ≤ l) := by omega
          simp only [hne0, ↓reduceIte, hnot_l]
          omega

/-- Evaluation of `gpOddStepTwoParityEquiv l` on outer vertices `.inl i`. -/
@[simp, grind =]
theorem gpOddStepTwoParityEquiv_inl_val (l : ℕ) (i : ZMod (2 * l + 1)) :
    (gpOddStepTwoParityEquiv l (.inl i)).val =
      if i.val ≤ l then 2 * i.val else 2 * (i.val - (l + 1)) + 1 := rfl

/-- Evaluation of `gpOddStepTwoParityEquiv l` on inner vertices `.inr i`. -/
@[simp, grind =]
theorem gpOddStepTwoParityEquiv_inr_val (l : ℕ) (i : ZMod (2 * l + 1)) :
    (gpOddStepTwoParityEquiv l (.inr i)).val =
      if i.val = 0 then 4 * l + 1
      else if i.val ≤ l then 2 * l + 2 * i.val
      else 2 * i.val - 1 := rfl

private lemma gpOuterSet_oddParity_oddStepTwo (l : ℕ) :
    gpOuterSet (2 * l + 1) (oddParitySet (gpOddStepTwoParityEquiv l)) =
      stepArc 1 (0 : Fin (2 * l + 1)) (l + 1) := by
  ext i
  rw [mem_gpOuterSet_iff, mem_oddParitySet_iff, gpOddStepTwoParityEquiv_inl_val,
    mem_stepArc_one_zero_iff (by omega), zmod_finEquiv_val]
  split_ifs with hi <;> omega

private lemma mem_gpInnerSet_oddParity_oddStepTwo (l : ℕ) (i : Fin (2 * l + 1)) :
    i ∈ gpInnerSet (2 * l + 1) (oddParitySet (gpOddStepTwoParityEquiv l)) ↔
      1 ≤ i.val ∧ i.val ≤ l := by
  rw [mem_gpInnerSet_iff, mem_oddParitySet_iff, gpOddStepTwoParityEquiv_inr_val,
    zmod_finEquiv_val]
  split_ifs with hi0 hil <;> omega

private lemma card_edgeBoundaryFinset_gpInnerSet_oddStepTwo {l : ℕ} (hl : 3 ≤ l) :
    ((stepGraph (2 * l + 1) 2).edgeBoundaryFinset
      (gpInnerSet (2 * l + 1) (oddParitySet (gpOddStepTwoParityEquiv l)))).card = 4 := by
  rw [card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits (n := 2 * l + 1) (j := 2)
    (by omega) (by omega)]
  have hexit : stepExitFinset (2 * l + 1) 2 (by omega)
      (gpInnerSet (2 * l + 1) (oddParitySet (gpOddStepTwoParityEquiv l))) =
      ({⟨l - 1, by omega⟩, ⟨l, by omega⟩} : Finset (Fin (2 * l + 1))) := by
    ext i
    rw [mem_stepExitFinset_iff, mem_gpInnerSet_oddParity_oddStepTwo,
      mem_gpInnerSet_oddParity_oddStepTwo, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hi1, hil⟩, hnot⟩
      have hadd : (i + ⟨2, by omega⟩).val = i.val + 2 := by
        simp only [Fin.val_add]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hadd] at hnot
      have hcases : i.val = l - 1 ∨ i.val = l := by omega
      rcases hcases with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    · rintro (rfl | rfl)
      · simp only [Fin.val_add]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · simp only [Fin.val_add]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
  have hne : (⟨l - 1, by omega⟩ : Fin (2 * l + 1)) ≠ ⟨l, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega
  rw [hexit, Finset.card_pair hne]

private lemma gpSpokeCrossFinset_oddParity_oddStepTwo (l : ℕ) :
    gpSpokeCrossFinset (2 * l + 1) (oddParitySet (gpOddStepTwoParityEquiv l)) =
      {(0 : ZMod (2 * l + 1))} := by
  ext i
  rw [mem_gpSpokeCrossFinset_iff, mem_oddParitySet_iff, mem_oddParitySet_iff,
    gpOddStepTwoParityEquiv_inl_val, gpOddStepTwoParityEquiv_inr_val, Finset.mem_singleton]
  have hiff : ((if i.val ≤ l then 2 * i.val else 2 * (i.val - (l + 1)) + 1) % 2 = 0 ∧
        (if i.val = 0 then 4 * l + 1 else if i.val ≤ l then 2 * l + 2 * i.val
          else 2 * i.val - 1) % 2 ≠ 0) ∨
      ((if i.val = 0 then 4 * l + 1 else if i.val ≤ l then 2 * l + 2 * i.val
          else 2 * i.val - 1) % 2 = 0 ∧
        (if i.val ≤ l then 2 * i.val else 2 * (i.val - (l + 1)) + 1) % 2 ≠ 0) ↔
      i.val = 0 := by
    split_ifs <;> omega
  rw [hiff, ZMod.val_eq_zero]

/-- The explicit parity signature `gpOddStepTwoParityEquiv l` has `7` negative edges in
`GP(2 * l + 1, 2)` for `3 ≤ l`. -/
theorem negEdgeCount_paritySignature_gpOddStepTwoParityEquiv {l : ℕ} (hl : 3 ≤ l) :
    negEdgeCount
        (paritySignature (G := generalizedPetersenGraph (2 * l + 1) 2)
          (gpOddStepTwoParityEquiv l)) = 7 := by
  rw [paritySignature_eq_switchSet_evenParitySet, negEdgeCount_switchSet_allPositive,
    ← edgeBoundaryFinset_compl, compl_evenParitySet,
    card_edgeBoundaryFinset_generalizedPetersenGraph (by omega) (by omega) (by omega),
    gpOuterSet_oddParity_oddStepTwo l,
    card_edgeBoundaryFinset_stepGraph_stepArc (by omega) (by omega)
      (Nat.gcd_one_right (2 * l + 1)) (by omega) (by omega),
    card_edgeBoundaryFinset_gpInnerSet_oddStepTwo hl,
    gpSpokeCrossFinset_oddParity_oddStepTwo l, Finset.card_singleton]

/-- For `3 ≤ l`, the *rna* number of `GP(2 * l + 1, 2)` is `7`. -/
theorem rnaNumber_generalizedPetersenGraph_odd_step_two {l : ℕ} (hl : 3 ≤ l) :
    (generalizedPetersenGraph (2 * l + 1) 2).rnaNumber = 7 := by
  refine le_antisymm ?_ ?_
  · let A := oddParitySet (gpOddStepTwoParityEquiv l)
    have hA : A.card = 2 * l + 1 := by
      rw [card_oddParitySet, Fintype.card_sum, ZMod.card (2 * l + 1)]
      omega
    calc
      (generalizedPetersenGraph (2 * l + 1) 2).rnaNumber ≤
          ((generalizedPetersenGraph (2 * l + 1) 2).edgeBoundaryFinset A).card :=
        rnaNumber_generalizedPetersenGraph_le_of_set hA
      _ = 7 := by
        rw [card_edgeBoundaryFinset_generalizedPetersenGraph (by omega) (by omega) (by omega),
          gpOuterSet_oddParity_oddStepTwo l,
          card_edgeBoundaryFinset_stepGraph_stepArc (by omega) (by omega)
            (Nat.gcd_one_right (2 * l + 1)) (by omega) (by omega),
          card_edgeBoundaryFinset_gpInnerSet_oddStepTwo hl,
          gpSpokeCrossFinset_oddParity_oddStepTwo l, Finset.card_singleton]
  · have h5 : 5 ≤ (generalizedPetersenGraph (2 * l + 1) 2).rnaNumber :=
      (rnaNumber_generalizedPetersenGraph_bounds_of_coprime (n := 2 * l + 1) (k := 2)
        (by omega) (by omega) (by omega) (gcd_odd_two l)).1
    have hne5 : (generalizedPetersenGraph (2 * l + 1) 2).rnaNumber ≠ 5 :=
      gp_odd_step_two_rnaNumber_ne_five hl
    obtain ⟨S, hS_half, hS_cut⟩ :=
      exists_card_edgeBoundaryFinset_eq_rnaNumber (generalizedPetersenGraph (2 * l + 1) 2)
    have hcard_half :
        Fintype.card (ZMod (2 * l + 1) ⊕ ZMod (2 * l + 1)) / 2 = 2 * l + 1 := by
      rw [Fintype.card_sum, ZMod.card (2 * l + 1)]
      omega
    have hS : S.card = 2 * l + 1 := hS_half.trans hcard_half
    have hodd := gp_odd_equicut_of_odd (n := 2 * l + 1) (k := 2) (by omega) ⟨l, rfl⟩
      (by omega) (by omega) hS
    rw [hS_cut] at hodd
    obtain ⟨m, hm⟩ := hodd
    omega

end OddStepTwo

/-! ### 2. Even Step-2 Generalized Petersen Graphs `GP(2 * l, 2)` -/

section EvenStepTwo

private lemma gcd_even_two (l : ℕ) : Nat.gcd (2 * l) 2 = 2 :=
  Nat.gcd_eq_right ⟨l, rfl⟩

private lemma card_stepCoset_even_two {l r : ℕ} (hl : 1 ≤ l) (hr : r < 2) :
    (stepCoset (2 * l) 2 r).card = l := by
  have hgcd : Nat.gcd (2 * l) 2 = 2 := gcd_even_two l
  let a : Fin (2 * l) := ⟨r, by omega⟩
  have ha : a.val % Nat.gcd (2 * l) 2 = r := by
    rw [hgcd]
    exact Nat.mod_eq_of_lt hr
  have heq : stepCoset (2 * l) 2 r = (Finset.range l).image (stepAdvance 2 a) := by
    ext x
    simp only [mem_stepCoset_iff, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hx
      have hxy : a.val % Nat.gcd (2 * l) 2 = x.val % Nat.gcd (2 * l) 2 := by
        rw [ha, hx]
      obtain ⟨t, ht, rfl⟩ := exists_stepAdvance_eq_of_mod_gcd_eq hxy
      rw [hgcd, show 2 * l / 2 = l by omega] at ht
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      rw [stepAdvance_mod_gcd, ha]
  have hinj : Set.InjOn (stepAdvance 2 a) (Finset.range l : Set ℕ) := by
    simpa [hgcd, show 2 * l / 2 = l by omega] using stepAdvance_injOn_range_div_gcd 2 a
  rw [heq, Finset.card_image_of_injOn hinj, Finset.card_range]

private lemma mem_stepCoset_even_two_iff {l r : ℕ} (x : Fin (2 * l)) :
    x ∈ stepCoset (2 * l) 2 r ↔ x.val % 2 = r := by
  rw [mem_stepCoset_iff, gcd_even_two l]

private lemma eq_stepCoset_of_cut_stepGraph_two_zero {l : ℕ} (hl : 4 ≤ l)
    {V : Finset (Fin (2 * l))} (hV : V.Nonempty) (hVc : Vᶜ.Nonempty)
    (hV0 : ((stepGraph (2 * l) 2).edgeBoundaryFinset V).card = 0) :
    ∃ r < 2, ∀ x : Fin (2 * l), x ∈ V ↔ x.val % 2 = r := by
  have hexit0 : stepExitFinset (2 * l) 2 (by omega) V = ∅ := by
    rw [← Finset.card_eq_zero]
    have h := card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits (n := 2 * l) (j := 2)
      (by omega) (by omega) V
    omega
  have hstep : ∀ x : Fin (2 * l), x ∈ V → x + ⟨2, by omega⟩ ∈ V := fun x hx ↦ by
    by_contra hnot
    have hmem : x ∈ stepExitFinset (2 * l) 2 (by omega) V :=
      mem_stepExitFinset_iff.mpr ⟨hx, hnot⟩
    simp [hexit0] at hmem
  have hadv : ∀ (t : ℕ) (x : Fin (2 * l)), x ∈ V → stepAdvance 2 x t ∈ V := by
    intro t
    induction t with
    | zero =>
      intro x hx
      simpa [stepAdvance_zero] using hx
    | succ t ih =>
      intro x hx
      rw [stepAdvance_succ (by omega)]
      exact hstep _ (ih x hx)
  have hsame : ∀ x y : Fin (2 * l), x.val % 2 = y.val % 2 → (x ∈ V ↔ y ∈ V) := by
    intro x y hmod
    have hgcd : x.val % Nat.gcd (2 * l) 2 = y.val % Nat.gcd (2 * l) 2 := by
      simpa [gcd_even_two l] using hmod
    obtain ⟨t₁, ht₁, hxy⟩ := exists_stepAdvance_eq_of_mod_gcd_eq hgcd
    obtain ⟨t₂, ht₂, hyx⟩ := exists_stepAdvance_eq_of_mod_gcd_eq hgcd.symm
    exact ⟨fun hx ↦ hxy ▸ hadv t₁ x hx, fun hy ↦ hyx ▸ hadv t₂ y hy⟩
  obtain ⟨v, hv⟩ := hV
  obtain ⟨w, hw⟩ := hVc
  rw [Finset.mem_compl] at hw
  refine ⟨v.val % 2, Nat.mod_lt _ (by omega), fun x ↦ ?_⟩
  constructor
  · intro hx
    by_contra hne
    have hvw : v.val % 2 ≠ w.val % 2 := fun h ↦ hw ((hsame v w h).mp hv)
    have hxw : x.val % 2 = w.val % 2 := by omega
    exact hw ((hsame x w hxw).mp hx)
  · intro hx
    exact (hsame v x hx.symm).mp hv

private lemma gp_even_step_two_case_one {l : ℕ} [NeZero (2 * l)] (hl : 4 ≤ l)
    {A : Finset (ZMod (2 * l) ⊕ ZMod (2 * l))} (hA : A.card = 2 * l)
    (hU4 : ((stepGraph (2 * l) 1).edgeBoundaryFinset (gpOuterSet (2 * l) A)).card = 4)
    (hV0 : ((stepGraph (2 * l) 2).edgeBoundaryFinset (gpInnerSet (2 * l) A)).card = 0)
    (hsp0 : (gpSpokeCrossFinset (2 * l) A).card = 0)
    (hV : (gpInnerSet (2 * l) A).Nonempty) (hVc : (gpInnerSet (2 * l) A)ᶜ.Nonempty) : False := by
  let U := gpOuterSet (2 * l) A
  let V := gpInnerSet (2 * l) A
  have hUV : U = V := gpOuterSet_eq_gpInnerSet_of_spokes_zero hsp0
  have hsum := card_gpOuterSet_add_card_gpInnerSet A
  change U.card + V.card = A.card at hsum
  have hUcard : U.card = l := by
    rw [← hUV, hA] at hsum
    omega
  obtain ⟨r, hr, hVcoset⟩ := eq_stepCoset_of_cut_stepGraph_two_zero hl hV hVc hV0
  have hUcoset : ∀ x : Fin (2 * l), x ∈ U ↔ x.val % 2 = r := fun x ↦ by
    rw [hUV]
    exact hVcoset x
  have hexit : stepExitFinset (2 * l) 1 (by omega) U = U := by
    ext x
    rw [mem_stepExitFinset_iff]
    constructor
    · exact And.left
    · intro hx
      refine ⟨hx, ?_⟩
      rw [hUcoset] at hx ⊢
      have hmod : (x + ⟨1, by omega⟩).val % 2 = (x.val + 1) % 2 := by
        rw [Fin.val_add]
        exact Nat.mod_mod_of_dvd _ (dvd_mul_right 2 l)
      omega
  change ((stepGraph (2 * l) 1).edgeBoundaryFinset U).card = 4 at hU4
  have hcut := card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits (n := 2 * l) (j := 1)
    (by omega) (by omega) U
  rw [hexit, hUcard] at hcut
  omega

private lemma gp_even_step_two_case_two {l : ℕ} [NeZero (2 * l)] (hl : 4 ≤ l)
    {A : Finset (ZMod (2 * l) ⊕ ZMod (2 * l))} (hA : A.card = 2 * l)
    (hU2 : ((stepGraph (2 * l) 1).edgeBoundaryFinset (gpOuterSet (2 * l) A)).card = 2)
    (hV0 : ((stepGraph (2 * l) 2).edgeBoundaryFinset (gpInnerSet (2 * l) A)).card = 0)
    (hsp2 : (gpSpokeCrossFinset (2 * l) A).card = 2)
    (hV : (gpInnerSet (2 * l) A).Nonempty) (hVc : (gpInnerSet (2 * l) A)ᶜ.Nonempty) : False := by
  let U := gpOuterSet (2 * l) A
  let V := gpInnerSet (2 * l) A
  obtain ⟨r, hr, hVcoset⟩ := eq_stepCoset_of_cut_stepGraph_two_zero hl hV hVc hV0
  have hV_eq : V = stepCoset (2 * l) 2 r := by
    ext x
    rw [hVcoset x, mem_stepCoset_even_two_iff]
  have hVcard : V.card = l := by
    rw [hV_eq]
    exact card_stepCoset_even_two (by omega) hr
  have hsum := card_gpOuterSet_add_card_gpInnerSet A
  change U.card + V.card = A.card at hsum
  have hUcard : U.card = l := by omega
  obtain ⟨a, hU_arc⟩ := exists_eq_stepArc_of_card_edgeBoundaryFinset_stepGraph_eq_two
    (n := 2 * l) (j := 1) (by omega) (by omega) (Nat.gcd_one_right _) hU2
  change U = stepArc 1 a U.card at hU_arc
  rw [hUcard] at hU_arc
  have hinj : Set.InjOn (stepAdvance 1 a) (Finset.range (2 * l) : Set ℕ) := by
    simpa [Nat.gcd_one_right (2 * l)] using stepAdvance_injOn_range_div_gcd 1 a
  have hmod_adv : ∀ t : ℕ, (stepAdvance 1 a t).val % 2 = (a.val + t) % 2 := fun t ↦ by
    simp only [stepAdvance_def, mul_one]
    exact Nat.mod_mod_of_dvd _ (dvd_mul_right 2 l)
  have hmem_sdiff : ∀ t < l, (a.val + t) % 2 ≠ r → stepAdvance 1 a t ∈ U \ V := by
    intro t ht hne
    rw [Finset.mem_sdiff, hU_arc, mem_stepArc_iff, hVcoset, hmod_adv]
    exact ⟨⟨t, ht, rfl⟩, hne⟩
  have hUV_ge : 2 ≤ (U \ V).card := by
    by_cases ha_par : a.val % 2 = r
    · let x₁ := stepAdvance 1 a 1
      let x₃ := stepAdvance 1 a 3
      have hne : x₁ ≠ x₃ := fun h ↦ by
        have := hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) h
        omega
      have hx₁ : x₁ ∈ U \ V := hmem_sdiff 1 (by omega) (by omega)
      have hx₃ : x₃ ∈ U \ V := hmem_sdiff 3 (by omega) (by omega)
      have hsub : ({x₁, x₃} : Finset (Fin (2 * l))) ⊆ U \ V := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      calc
        2 = ({x₁, x₃} : Finset (Fin (2 * l))).card := (Finset.card_pair hne).symm
        _ ≤ (U \ V).card := Finset.card_le_card hsub
    · let x₀ := stepAdvance 1 a 0
      let x₂ := stepAdvance 1 a 2
      have hne : x₀ ≠ x₂ := fun h ↦ by
        have := hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) h
        omega
      have hx₀ : x₀ ∈ U \ V := hmem_sdiff 0 (by omega) (by omega)
      have hx₂ : x₂ ∈ U \ V := hmem_sdiff 2 (by omega) (by omega)
      have hsub : ({x₀, x₂} : Finset (Fin (2 * l))) ⊆ U \ V := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      calc
        2 = ({x₀, x₂} : Finset (Fin (2 * l))).card := (Finset.card_pair hne).symm
        _ ≤ (U \ V).card := Finset.card_le_card hsub
  have hdiffU := Finset.card_sdiff_add_card_inter U V
  have hdiffV := Finset.card_sdiff_add_card_inter V U
  rw [Finset.inter_comm] at hdiffV
  have hVU_ge : 2 ≤ (V \ U).card := by omega
  have hsp_ge := card_sdiff_add_card_sdiff_le_spokes A
  change (U \ V).card + (V \ U).card ≤ (gpSpokeCrossFinset (2 * l) A).card at hsp_ge
  omega

private lemma gp_even_step_two_case_three {l : ℕ} [NeZero (2 * l)] (hl : 4 ≤ l)
    {A : Finset (ZMod (2 * l) ⊕ ZMod (2 * l))} (hA : A.card = 2 * l)
    (hV2 : ((stepGraph (2 * l) 2).edgeBoundaryFinset (gpInnerSet (2 * l) A)).card = 2)
    (hsp0 : (gpSpokeCrossFinset (2 * l) A).card = 0) : False := by
  let U := gpOuterSet (2 * l) A
  let V := gpInnerSet (2 * l) A
  have hUV : U = V := gpOuterSet_eq_gpInnerSet_of_spokes_zero hsp0
  have hsum := card_gpOuterSet_add_card_gpInnerSet A
  change U.card + V.card = A.card at hsum
  have hVcard : V.card = l := by
    rw [hUV, hA] at hsum
    omega
  change ((stepGraph (2 * l) 2).edgeBoundaryFinset V).card = 2 at hV2
  let S_split := (Finset.range (Nat.gcd (2 * l) 2)).filter fun r ↦
    (V ∩ stepCoset (2 * l) 2 r).Nonempty ∧ (Vᶜ ∩ stepCoset (2 * l) 2 r).Nonempty
  have hsplit_le : 2 * S_split.card ≤ ((stepGraph (2 * l) 2).edgeBoundaryFinset V).card :=
    two_mul_card_split_cosets_le_card_edgeBoundaryFinset_stepGraph (n := 2 * l) (j := 2)
      (by omega) (by omega) V
  have hS_le : S_split.card ≤ 1 := by omega
  have hnot_both : ¬ (0 ∈ S_split ∧ 1 ∈ S_split) := by
    rintro ⟨h0, h1⟩
    have hsub : ({0, 1} : Finset ℕ) ⊆ S_split := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> assumption
    have hle : 2 ≤ S_split.card := by
      calc
        2 = ({0, 1} : Finset ℕ).card := (Finset.card_pair (by omega)).symm
        _ ≤ S_split.card := Finset.card_le_card hsub
    omega
  have hex_unsplit : ∃ r' < 2, r' ∉ S_split := by
    by_cases h0 : 0 ∈ S_split
    · exact ⟨1, by omega, fun h1 ↦ hnot_both ⟨h0, h1⟩⟩
    · exact ⟨0, by omega, h0⟩
  obtain ⟨r', hr', hr'_not⟩ := hex_unsplit
  have hdisj_or_sub :
      (V ∩ stepCoset (2 * l) 2 r' = ∅) ∨ (Vᶜ ∩ stepCoset (2 * l) 2 r' = ∅) := by
    dsimp only [S_split] at hr'_not
    rw [Finset.mem_filter, Finset.mem_range, gcd_even_two l] at hr'_not
    push Not at hr'_not
    by_cases hne1 : (V ∩ stepCoset (2 * l) 2 r').Nonempty
    · exact Or.inr (hr'_not hr' hne1)
    · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne1)
  have hV_eq_coset : ∃ s < 2, V = stepCoset (2 * l) 2 s := by
    rcases hdisj_or_sub with hdisj | hcompl
    · refine ⟨1 - r', by omega, ?_⟩
      refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
      · rw [mem_stepCoset_even_two_iff]
        have hnot : x ∉ stepCoset (2 * l) 2 r' := fun hxc ↦ by
          have := Finset.mem_inter.mpr ⟨hx, hxc⟩
          simp [hdisj] at this
        rw [mem_stepCoset_even_two_iff] at hnot
        have hlt2 : x.val % 2 < 2 := Nat.mod_lt _ (by omega)
        omega
      · rw [card_stepCoset_even_two (by omega) (by omega), hVcard]
    · refine ⟨r', hr', ?_⟩
      refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
      · by_contra hxV
        have := Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hxV, hx⟩
        simp [hcompl] at this
      · rw [card_stepCoset_even_two (by omega) hr', hVcard]
  obtain ⟨s, -, hVs⟩ := hV_eq_coset
  have hexit0 : stepExitFinset (2 * l) 2 (by omega) V = ∅ := by
    ext x
    rw [mem_stepExitFinset_iff, hVs]
    simp only [notMem_empty, iff_false, not_and, not_not]
    exact (mem_stepCoset_add_step_iff (by omega) x).mpr
  have hcut0 := card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits (n := 2 * l) (j := 2)
    (by omega) (by omega) V
  rw [hexit0, Finset.card_empty, mul_zero] at hcut0
  omega

/-- An even generalized Petersen graph `GP(2 * l, 2)` with `4 ≤ l` has no equal-sided edge cut
of cardinality `4`. -/
theorem gp_even_step_two_no_equicut_four {l : ℕ} [NeZero (2 * l)] (hl : 4 ≤ l)
    {A : Finset (ZMod (2 * l) ⊕ ZMod (2 * l))} (hA : A.card = 2 * l) :
    ((generalizedPetersenGraph (2 * l) 2).edgeBoundaryFinset A).card ≠ 4 := by
  intro hcut
  have hdecomp := card_edgeBoundaryFinset_generalizedPetersenGraph (n := 2 * l) (k := 2)
    (by omega) (by omega) (by omega) A
  have hsp_lt : (gpSpokeCrossFinset (2 * l) A).card < 2 * l := by omega
  obtain ⟨hU, hUc, hV, hVc⟩ := gpOuter_inner_proper_nonempty_of_spokes_lt hA hsp_lt
  have hU_ge : 2 ≤ ((stepGraph (2 * l) 1).edgeBoundaryFinset (gpOuterSet (2 * l) A)).card :=
    two_le_card_edgeBoundaryFinset_stepGraph_of_coprime (by omega) (by omega)
      (Nat.gcd_one_right _) hU hUc
  obtain ⟨mU, hmU⟩ := even_card_edgeBoundaryFinset_stepGraph (n := 2 * l) (j := 1)
    (by omega) (by omega) (gpOuterSet (2 * l) A)
  obtain ⟨mV, hmV⟩ := even_card_edgeBoundaryFinset_stepGraph (n := 2 * l) (j := 2)
    (by omega) (by omega) (gpInnerSet (2 * l) A)
  have hsp_mod : (gpSpokeCrossFinset (2 * l) A).card % 2 = 0 := by
    rw [card_gpSpokeCrossFinset_mod_two, hA]
    omega
  have hcases :
      (((stepGraph (2 * l) 1).edgeBoundaryFinset (gpOuterSet (2 * l) A)).card = 4 ∧
        ((stepGraph (2 * l) 2).edgeBoundaryFinset (gpInnerSet (2 * l) A)).card = 0 ∧
        (gpSpokeCrossFinset (2 * l) A).card = 0) ∨
      (((stepGraph (2 * l) 1).edgeBoundaryFinset (gpOuterSet (2 * l) A)).card = 2 ∧
        ((stepGraph (2 * l) 2).edgeBoundaryFinset (gpInnerSet (2 * l) A)).card = 0 ∧
        (gpSpokeCrossFinset (2 * l) A).card = 2) ∨
      (((stepGraph (2 * l) 1).edgeBoundaryFinset (gpOuterSet (2 * l) A)).card = 2 ∧
        ((stepGraph (2 * l) 2).edgeBoundaryFinset (gpInnerSet (2 * l) A)).card = 2 ∧
        (gpSpokeCrossFinset (2 * l) A).card = 0) := by
    omega
  rcases hcases with ⟨hU4, hV0, hsp0⟩ | ⟨hU2, hV0, hsp2⟩ | ⟨_, hV2, hsp0⟩
  · exact gp_even_step_two_case_one hl hA hU4 hV0 hsp0 hV hVc
  · exact gp_even_step_two_case_two hl hA hU2 hV0 hsp2 hV hVc
  · exact gp_even_step_two_case_three hl hA hV2 hsp0

/-- Explicit `0`-based parity vertex labeling of `GP(2 * l, 2)` attaining six negative edges. -/
@[expose] def gpEvenStepTwoParityEquiv (l : ℕ) [NeZero (2 * l)] :
    (ZMod (2 * l) ⊕ ZMod (2 * l)) ≃
      Fin (Fintype.card (ZMod (2 * l) ⊕ ZMod (2 * l))) where
  toFun
    | .inl i =>
      ⟨if i.val < l then 2 * i.val else 2 * (i.val - l) + 1, by
        have hlt := ZMod.val_lt i
        rw [Fintype.card_sum, ZMod.card (2 * l)]
        split_ifs <;> omega⟩
    | .inr i =>
      ⟨if i.val < l then 2 * l + 2 * i.val else 2 * i.val + 1, by
        have hlt := ZMod.val_lt i
        rw [Fintype.card_sum, ZMod.card (2 * l)]
        split_ifs <;> omega⟩
  invFun x :=
    if x.val % 2 = 0 then
      if x.val < 2 * l then .inl ((x.val / 2 : ℕ) : ZMod (2 * l))
      else .inr (((x.val - 2 * l) / 2 : ℕ) : ZMod (2 * l))
    else
      if x.val < 2 * l then .inl ((x.val / 2 + l : ℕ) : ZMod (2 * l))
      else .inr ((x.val / 2 : ℕ) : ZMod (2 * l))
  left_inv x := by
    cases x with
    | inl i =>
      have hlt := ZMod.val_lt i
      by_cases hi : i.val < l
      · have hmod : (2 * i.val) % 2 = 0 := by omega
        have hlt2 : 2 * i.val < 2 * l := by omega
        simp only [hi, ↓reduceIte, hmod, hlt2,
          show 2 * i.val / 2 = i.val by omega, ZMod.natCast_zmod_val]
      · have hmod : (2 * (i.val - l) + 1) % 2 = 1 := by omega
        have hlt2 : 2 * (i.val - l) + 1 < 2 * l := by omega
        simp only [hi, ↓reduceIte, hmod, one_ne_zero, hlt2,
          show (2 * (i.val - l) + 1) / 2 + l = i.val by omega, ZMod.natCast_zmod_val]
    | inr i =>
      have hlt := ZMod.val_lt i
      by_cases hi : i.val < l
      · have hmod : (2 * l + 2 * i.val) % 2 = 0 := by omega
        have hnot : ¬ (2 * l + 2 * i.val < 2 * l) := by omega
        simp only [hi, ↓reduceIte, hmod, hnot,
          show (2 * l + 2 * i.val - 2 * l) / 2 = i.val by omega, ZMod.natCast_zmod_val]
      · have hmod : (2 * i.val + 1) % 2 = 1 := by omega
        have hnot : ¬ (2 * i.val + 1 < 2 * l) := by omega
        simp only [hi, ↓reduceIte, hmod, one_ne_zero, hnot,
          show (2 * i.val + 1) / 2 = i.val by omega, ZMod.natCast_zmod_val]
  right_inv x := by
    have hcard : Fintype.card (ZMod (2 * l) ⊕ ZMod (2 * l)) = 4 * l := by
      rw [Fintype.card_sum, ZMod.card (2 * l)]
      omega
    have hx : x.val < 4 * l := hcard ▸ x.isLt
    by_cases hmod : x.val % 2 = 0
    · by_cases hx2 : x.val < 2 * l
      · simp only [hmod, ↓reduceIte, hx2]
        apply Fin.ext
        dsimp only
        rw [ZMod.val_natCast_of_lt (by omega)]
        have hlt_l : x.val / 2 < l := by omega
        simp only [hlt_l, ↓reduceIte]
        omega
      · simp only [hmod, ↓reduceIte, hx2]
        apply Fin.ext
        dsimp only
        rw [ZMod.val_natCast_of_lt (by omega)]
        have hlt_l : (x.val - 2 * l) / 2 < l := by omega
        simp only [hlt_l, ↓reduceIte]
        omega
    · by_cases hx2 : x.val < 2 * l
      · simp only [hmod, ↓reduceIte, hx2]
        apply Fin.ext
        dsimp only
        rw [ZMod.val_natCast_of_lt (by omega)]
        have hnot : ¬ (x.val / 2 + l < l) := by omega
        simp only [hnot, ↓reduceIte]
        omega
      · simp only [hmod, ↓reduceIte, hx2]
        apply Fin.ext
        dsimp only
        rw [ZMod.val_natCast_of_lt (by omega)]
        have hnot : ¬ (x.val / 2 < l) := by omega
        simp only [hnot, ↓reduceIte]
        omega

/-- Evaluation of `gpEvenStepTwoParityEquiv l` on outer vertices `.inl i`. -/
@[simp, grind =]
theorem gpEvenStepTwoParityEquiv_inl_val (l : ℕ) [NeZero (2 * l)] (i : ZMod (2 * l)) :
    (gpEvenStepTwoParityEquiv l (.inl i)).val =
      if i.val < l then 2 * i.val else 2 * (i.val - l) + 1 := rfl

/-- Evaluation of `gpEvenStepTwoParityEquiv l` on inner vertices `.inr i`. -/
@[simp, grind =]
theorem gpEvenStepTwoParityEquiv_inr_val (l : ℕ) [NeZero (2 * l)] (i : ZMod (2 * l)) :
    (gpEvenStepTwoParityEquiv l (.inr i)).val =
      if i.val < l then 2 * l + 2 * i.val else 2 * i.val + 1 := rfl

private lemma gpOuterSet_oddParity_evenStepTwo (l : ℕ) [NeZero (2 * l)] (hl : 4 ≤ l) :
    gpOuterSet (2 * l) (oddParitySet (gpEvenStepTwoParityEquiv l)) =
      stepArc 1 (0 : Fin (2 * l)) l := by
  ext i
  rw [mem_gpOuterSet_iff, mem_oddParitySet_iff, gpEvenStepTwoParityEquiv_inl_val,
    mem_stepArc_one_zero_iff (by omega), zmod_finEquiv_val]
  split_ifs with hi <;> omega

private lemma gpInnerSet_oddParity_evenStepTwo (l : ℕ) [NeZero (2 * l)] (hl : 4 ≤ l) :
    gpInnerSet (2 * l) (oddParitySet (gpEvenStepTwoParityEquiv l)) =
      stepArc 1 (0 : Fin (2 * l)) l := by
  ext i
  rw [mem_gpInnerSet_iff, mem_oddParitySet_iff, gpEvenStepTwoParityEquiv_inr_val,
    mem_stepArc_one_zero_iff (by omega), zmod_finEquiv_val]
  split_ifs with hi <;> omega

private lemma card_edgeBoundaryFinset_gpInnerSet_evenStepTwo {l : ℕ} [NeZero (2 * l)]
    (hl : 4 ≤ l) :
    ((stepGraph (2 * l) 2).edgeBoundaryFinset
      (gpInnerSet (2 * l) (oddParitySet (gpEvenStepTwoParityEquiv l)))).card = 4 := by
  rw [gpInnerSet_oddParity_evenStepTwo l hl,
    card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits (n := 2 * l) (j := 2)
      (by omega) (by omega)]
  have hexit : stepExitFinset (2 * l) 2 (by omega) (stepArc 1 (0 : Fin (2 * l)) l) =
      ({⟨l - 2, by omega⟩, ⟨l - 1, by omega⟩} : Finset (Fin (2 * l))) := by
    ext i
    rw [mem_stepExitFinset_iff, mem_stepArc_one_zero_iff (by omega),
      mem_stepArc_one_zero_iff (by omega), Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, hnot⟩
      have hadd : (i + ⟨2, by omega⟩).val = i.val + 2 := by
        simp only [Fin.val_add]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hadd] at hnot
      have hcases : i.val = l - 2 ∨ i.val = l - 1 := by omega
      rcases hcases with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    · rintro (rfl | rfl)
      · simp only [Fin.val_add]
        refine ⟨by omega, ?_⟩
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · simp only [Fin.val_add]
        refine ⟨by omega, ?_⟩
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
  have hne : (⟨l - 2, by omega⟩ : Fin (2 * l)) ≠ ⟨l - 1, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega
  rw [hexit, Finset.card_pair hne]

private lemma gpSpokeCrossFinset_oddParity_evenStepTwo (l : ℕ) [NeZero (2 * l)] :
    gpSpokeCrossFinset (2 * l) (oddParitySet (gpEvenStepTwoParityEquiv l)) = ∅ := by
  ext i
  simp only [mem_gpSpokeCrossFinset_iff, mem_oddParitySet_iff, gpEvenStepTwoParityEquiv_inl_val,
    gpEvenStepTwoParityEquiv_inr_val, notMem_empty, iff_false]
  split_ifs <;> omega

/-- The explicit parity signature `gpEvenStepTwoParityEquiv l` has `6` negative edges in
`GP(2 * l, 2)` for `4 ≤ l`. -/
theorem negEdgeCount_paritySignature_gpEvenStepTwoParityEquiv {l : ℕ} [NeZero (2 * l)]
    (hl : 4 ≤ l) :
    negEdgeCount
        (paritySignature (G := generalizedPetersenGraph (2 * l) 2)
          (gpEvenStepTwoParityEquiv l)) = 6 := by
  rw [paritySignature_eq_switchSet_evenParitySet, negEdgeCount_switchSet_allPositive,
    ← edgeBoundaryFinset_compl, compl_evenParitySet,
    card_edgeBoundaryFinset_generalizedPetersenGraph (by omega) (by omega) (by omega),
    gpOuterSet_oddParity_evenStepTwo l hl,
    card_edgeBoundaryFinset_stepGraph_stepArc (by omega) (by omega)
      (Nat.gcd_one_right (2 * l)) (by omega) (by omega),
    card_edgeBoundaryFinset_gpInnerSet_evenStepTwo hl,
    gpSpokeCrossFinset_oddParity_evenStepTwo l, Finset.card_empty]

/-- For `4 ≤ l`, the *rna* number of `GP(2 * l, 2)` is `6`. -/
theorem rnaNumber_generalizedPetersenGraph_even_step_two {l : ℕ} [NeZero (2 * l)] (hl : 4 ≤ l) :
    (generalizedPetersenGraph (2 * l) 2).rnaNumber = 6 := by
  refine le_antisymm ?_ ?_
  · let A := oddParitySet (gpEvenStepTwoParityEquiv l)
    have hA : A.card = 2 * l := by
      rw [card_oddParitySet, Fintype.card_sum, ZMod.card (2 * l)]
      omega
    calc
      (generalizedPetersenGraph (2 * l) 2).rnaNumber ≤
          ((generalizedPetersenGraph (2 * l) 2).edgeBoundaryFinset A).card :=
        rnaNumber_generalizedPetersenGraph_le_of_set hA
      _ = 6 := by
        rw [card_edgeBoundaryFinset_generalizedPetersenGraph (by omega) (by omega) (by omega),
          gpOuterSet_oddParity_evenStepTwo l hl,
          card_edgeBoundaryFinset_stepGraph_stepArc (by omega) (by omega)
            (Nat.gcd_one_right (2 * l)) (by omega) (by omega),
          card_edgeBoundaryFinset_gpInnerSet_evenStepTwo hl,
          gpSpokeCrossFinset_oddParity_evenStepTwo l, Finset.card_empty]
  · have h4 : 4 ≤ (generalizedPetersenGraph (2 * l) 2).rnaNumber :=
      four_le_rnaNumber_generalizedPetersenGraph (n := 2 * l) (k := 2)
        (by omega) (by omega) (by omega)
    obtain ⟨S, hS_half, hS_cut⟩ :=
      exists_card_edgeBoundaryFinset_eq_rnaNumber (generalizedPetersenGraph (2 * l) 2)
    have hcard_half : Fintype.card (ZMod (2 * l) ⊕ ZMod (2 * l)) / 2 = 2 * l := by
      rw [Fintype.card_sum, ZMod.card (2 * l)]
      omega
    have hS : S.card = 2 * l := hS_half.trans hcard_half
    have hne4 : (generalizedPetersenGraph (2 * l) 2).rnaNumber ≠ 4 := by
      rw [← hS_cut]
      exact gp_even_step_two_no_equicut_four hl hS
    have heven := gp_even_equicut_of_even (n := 2 * l) (k := 2) (by omega) ⟨l, by omega⟩
      (by omega) (by omega) hS
    rw [hS_cut] at heven
    obtain ⟨m, hm⟩ := heven
    omega

end EvenStepTwo

end Papers.arxiv_2110_03264
