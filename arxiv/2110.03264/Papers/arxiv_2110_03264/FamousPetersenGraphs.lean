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

public import Papers.arxiv_2110_03264.PetersenStepTwo

/-!
# Famous Generalized Petersen Graphs (`arXiv:2110.03264`, Section 5)

This module formalizes Section 5 of `arXiv:2110.03264`, computing the exact *rna* number
$\sigma^-(P(n, k))$ for six classical generalized Petersen graphs together with the explicit
parity vertex labelings from Figures 1–5, all under standard Lean axioms:

1. **Petersen graph `GP(5, 2)`**: `σ⁻(GP(5, 2)) = 5` using the coprime lower bound and
   `gpUpperParityEquiv 5`.
2. **Dürer graph `GP(6, 2)`**: `σ⁻(GP(6, 2)) = 4` via `durerParityEquiv`.
3. **Möbius–Kantor graph `GP(8, 3)`**: `σ⁻(GP(8, 3)) = 6` via `mobiusKantorParityEquiv`.
4. **Dodecahedron graph `GP(10, 2)`**: `σ⁻(GP(10, 2)) = 6` via `gpEvenStepTwoParityEquiv 5`.
5. **Desargues graph `GP(10, 3)`**: `σ⁻(GP(10, 3)) = 6` via `desarguesParityEquiv`.
6. **Nauru graph `GP(12, 5)`**: `8 ≤ σ⁻(GP(12, 5))` by ruling out equal-sided cuts of size `6`,
   and `σ⁻(GP(12, 5)) = 8` via `nauruParityEquiv`.

## Main declarations

* `Papers.arxiv_2110_03264.negEdgeCount_paritySignature_petersenGraph`,
  `Papers.arxiv_2110_03264.rnaNumber_petersenGraph`
* `Papers.arxiv_2110_03264.durerParityEquiv`,
  `Papers.arxiv_2110_03264.durerParityEquiv_inl_val`,
  `Papers.arxiv_2110_03264.durerParityEquiv_inr_val`,
  `Papers.arxiv_2110_03264.negEdgeCount_paritySignature_durerParityEquiv`,
  `Papers.arxiv_2110_03264.rnaNumber_durerGraph`
* `Papers.arxiv_2110_03264.mobiusKantorParityEquiv`,
  `Papers.arxiv_2110_03264.mobiusKantorParityEquiv_inl_val`,
  `Papers.arxiv_2110_03264.mobiusKantorParityEquiv_inr_val`,
  `Papers.arxiv_2110_03264.negEdgeCount_paritySignature_mobiusKantorParityEquiv`,
  `Papers.arxiv_2110_03264.rnaNumber_mobiusKantorGraph`
* `Papers.arxiv_2110_03264.negEdgeCount_paritySignature_dodecahedron`,
  `Papers.arxiv_2110_03264.rnaNumber_dodecahedronGraph`
* `Papers.arxiv_2110_03264.desarguesParityEquiv`,
  `Papers.arxiv_2110_03264.desarguesParityEquiv_inl_val`,
  `Papers.arxiv_2110_03264.desarguesParityEquiv_inr_val`,
  `Papers.arxiv_2110_03264.negEdgeCount_paritySignature_desarguesParityEquiv`,
  `Papers.arxiv_2110_03264.rnaNumber_desarguesGraph`
* `Papers.arxiv_2110_03264.eight_le_rnaNumber_nauruGraph`
* `Papers.arxiv_2110_03264.nauruParityEquiv`,
  `Papers.arxiv_2110_03264.nauruParityEquiv_inl_val`,
  `Papers.arxiv_2110_03264.nauruParityEquiv_inr_val`,
  `Papers.arxiv_2110_03264.negEdgeCount_paritySignature_nauruParityEquiv`,
  `Papers.arxiv_2110_03264.rnaNumber_nauruGraph`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.03264`), Section 5
(``, L427–909):

* Example 5.1 (``, L431–433):
  `Papers.arxiv_2110_03264.negEdgeCount_paritySignature_petersenGraph`,
  `Papers.arxiv_2110_03264.rnaNumber_petersenGraph`.
* Example 5.2 and Figure 1 (``, ``, L436–507):
  `Papers.arxiv_2110_03264.durerParityEquiv`,
  `Papers.arxiv_2110_03264.durerParityEquiv_inl_val`,
  `Papers.arxiv_2110_03264.durerParityEquiv_inr_val`,
  `Papers.arxiv_2110_03264.negEdgeCount_paritySignature_durerParityEquiv`,
  `Papers.arxiv_2110_03264.rnaNumber_durerGraph`.
* Example 5.3 and Figure 2 (``, ``, L510–591):
  `Papers.arxiv_2110_03264.mobiusKantorParityEquiv`,
  `Papers.arxiv_2110_03264.mobiusKantorParityEquiv_inl_val`,
  `Papers.arxiv_2110_03264.mobiusKantorParityEquiv_inr_val`,
  `Papers.arxiv_2110_03264.negEdgeCount_paritySignature_mobiusKantorParityEquiv`,
  `Papers.arxiv_2110_03264.rnaNumber_mobiusKantorGraph`.
* Example 5.4 and Figure 3 (``, ``, L593–677):
  `Papers.arxiv_2110_03264.negEdgeCount_paritySignature_dodecahedron`,
  `Papers.arxiv_2110_03264.rnaNumber_dodecahedronGraph`.
* Example 5.5 and Figure 4 (``, ``, L680–773):
  `Papers.arxiv_2110_03264.desarguesParityEquiv`,
  `Papers.arxiv_2110_03264.desarguesParityEquiv_inl_val`,
  `Papers.arxiv_2110_03264.desarguesParityEquiv_inr_val`,
  `Papers.arxiv_2110_03264.negEdgeCount_paritySignature_desarguesParityEquiv`,
  `Papers.arxiv_2110_03264.rnaNumber_desarguesGraph`.
* Lemma 7 (``, L873–890):
  `Papers.arxiv_2110_03264.eight_le_rnaNumber_nauruGraph`.
* Example 5.6 and Figure 5 (``, ``, L775–870,
  L893–908):
  `Papers.arxiv_2110_03264.nauruParityEquiv`,
  `Papers.arxiv_2110_03264.nauruParityEquiv_inl_val`,
  `Papers.arxiv_2110_03264.nauruParityEquiv_inr_val`,
  `Papers.arxiv_2110_03264.negEdgeCount_paritySignature_nauruParityEquiv`,
  `Papers.arxiv_2110_03264.rnaNumber_nauruGraph`.

## Formalization Notes

None for Section 5 (Example 5.5 correctly proves σ⁻(P(10, 3)) = 6).
-/

public section

namespace Papers.arxiv_2110_03264

open SimpleGraph Finset

private lemma zmod_finEquiv_val {n : ℕ} [NeZero n] (i : Fin n) :
    (ZMod.finEquiv n i).val = i.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => rfl

private lemma gpOuterSet_eq_gpInnerSet_of_spokes_zero {n : ℕ} [NeZero n]
    {A : Finset (ZMod n ⊕ ZMod n)} (hsp : (gpSpokeCrossFinset n A).card = 0) :
    gpOuterSet n A = gpInnerSet n A := by
  have hsp_empty : gpSpokeCrossFinset n A = ∅ := Finset.card_eq_zero.mp hsp
  ext i
  rw [mem_gpOuterSet_iff, mem_gpInnerSet_iff]
  have hi : ZMod.finEquiv n i ∉ gpSpokeCrossFinset n A := by simp [hsp_empty]
  rw [mem_gpSpokeCrossFinset_iff] at hi
  tauto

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

/-! ### 1. Petersen Graph `GP(5, 2)` -/

section PetersenGraph

/-- The canonical parity signature on the Petersen graph `GP(5, 2)` induced by
`gpUpperParityEquiv 5` has exactly `5` negative edges. -/
theorem negEdgeCount_paritySignature_petersenGraph :
    negEdgeCount
        (paritySignature (G := generalizedPetersenGraph 5 2) (gpUpperParityEquiv 5)) = 5 :=
  negEdgeCount_paritySignature_gpUpperParityEquiv (by decide) (by decide) (by decide)

/-- The *rna* number of the Petersen graph `GP(5, 2)` is `5`. -/
theorem rnaNumber_petersenGraph : (generalizedPetersenGraph 5 2).rnaNumber = 5 := by
  have h := rnaNumber_generalizedPetersenGraph_bounds_of_coprime (n := 5) (k := 2)
    (by decide) (by decide) (by decide) (by decide)
  exact le_antisymm h.2 h.1

end PetersenGraph

/-! ### 2. Dürer Graph `GP(6, 2)` -/

section DurerGraph

/-- Explicit `0`-based parity vertex labeling of the Dürer graph `GP(6, 2)` attaining four
negative edges. -/
@[expose] def durerParityEquiv :
    (ZMod 6 ⊕ ZMod 6) ≃ Fin (Fintype.card (ZMod 6 ⊕ ZMod 6)) where
  toFun
    | .inl i =>
      ⟨if i.val < 3 then 2 * i.val else 2 * (i.val - 3) + 1, by
        have hlt := ZMod.val_lt i
        rw [Fintype.card_sum, ZMod.card 6]
        split_ifs <;> omega⟩
    | .inr i =>
      ⟨i.val + 6, by
        have hlt := ZMod.val_lt i
        rw [Fintype.card_sum, ZMod.card 6]
        omega⟩
  invFun x :=
    if x.val < 6 then
      if x.val % 2 = 0 then .inl ((x.val / 2 : ℕ) : ZMod 6)
      else .inl ((x.val / 2 + 3 : ℕ) : ZMod 6)
    else .inr ((x.val - 6 : ℕ) : ZMod 6)
  left_inv x := by
    cases x with
    | inl i =>
      have hlt := ZMod.val_lt i
      by_cases hi : i.val < 3
      · have hlt6 : 2 * i.val < 6 := by omega
        have hmod : (2 * i.val) % 2 = 0 := by omega
        simp only [hi, ↓reduceIte, hlt6, hmod,
          show 2 * i.val / 2 = i.val by omega, ZMod.natCast_zmod_val]
      · have hlt6 : 2 * (i.val - 3) + 1 < 6 := by omega
        have hmod : (2 * (i.val - 3) + 1) % 2 = 1 := by omega
        simp only [hi, ↓reduceIte, hlt6, hmod, one_ne_zero,
          show (2 * (i.val - 3) + 1) / 2 + 3 = i.val by omega, ZMod.natCast_zmod_val]
    | inr i =>
      have hlt := ZMod.val_lt i
      have hnot : ¬ (i.val + 6 < 6) := by omega
      simp only [hnot, ↓reduceIte, show i.val + 6 - 6 = i.val by omega, ZMod.natCast_zmod_val]
  right_inv x := by
    have hcard : Fintype.card (ZMod 6 ⊕ ZMod 6) = 12 := by
      rw [Fintype.card_sum, ZMod.card 6]
    have hx : x.val < 12 := hcard ▸ x.isLt
    by_cases hx6 : x.val < 6
    · by_cases hmod : x.val % 2 = 0
      · simp only [hx6, ↓reduceIte, hmod]
        apply Fin.ext
        dsimp only
        rw [ZMod.val_natCast_of_lt (by omega)]
        have hlt3 : x.val / 2 < 3 := by omega
        simp only [hlt3, ↓reduceIte]
        omega
      · simp only [hx6, ↓reduceIte, hmod]
        apply Fin.ext
        dsimp only
        rw [ZMod.val_natCast_of_lt (by omega)]
        have hnot : ¬ (x.val / 2 + 3 < 3) := by omega
        simp only [hnot, ↓reduceIte]
        omega
    · simp only [hx6, ↓reduceIte]
      apply Fin.ext
      dsimp only
      rw [ZMod.val_natCast_of_lt (by omega)]
      omega

/-- Evaluation of `durerParityEquiv` on outer vertices `.inl i`. -/
@[simp, grind =]
theorem durerParityEquiv_inl_val (i : ZMod 6) :
    (durerParityEquiv (.inl i)).val =
      if i.val < 3 then 2 * i.val else 2 * (i.val - 3) + 1 := rfl

/-- Evaluation of `durerParityEquiv` on inner vertices `.inr i`. -/
@[simp, grind =]
theorem durerParityEquiv_inr_val (i : ZMod 6) :
    (durerParityEquiv (.inr i)).val = i.val + 6 := rfl

private lemma gpOuterSet_oddParity_durer :
    gpOuterSet 6 (oddParitySet durerParityEquiv) =
      Finset.univ.filter fun i : Fin 6 ↦ i.val < 3 := by
  ext i
  rw [Finset.mem_filter, mem_gpOuterSet_iff, mem_oddParitySet_iff, durerParityEquiv_inl_val,
    zmod_finEquiv_val]
  simp only [Finset.mem_univ, true_and]
  split_ifs with hi <;> omega

private lemma gpInnerSet_oddParity_durer :
    gpInnerSet 6 (oddParitySet durerParityEquiv) =
      Finset.univ.filter fun i : Fin 6 ↦ i.val % 2 = 0 := by
  ext i
  rw [Finset.mem_filter, mem_gpInnerSet_iff, mem_oddParitySet_iff, durerParityEquiv_inr_val,
    zmod_finEquiv_val]
  simp only [Finset.mem_univ, true_and]
  omega

private lemma gpSpokeCrossFinset_oddParity_durer :
    gpSpokeCrossFinset 6 (oddParitySet durerParityEquiv) =
      Finset.univ.filter fun i : ZMod 6 ↦
        ((if i.val < 3 then 2 * i.val else 2 * (i.val - 3) + 1) % 2 = 0) ≠
          ((i.val + 6) % 2 = 0) := by
  ext i
  rw [Finset.mem_filter, mem_gpSpokeCrossFinset_iff, mem_oddParitySet_iff, mem_oddParitySet_iff,
    durerParityEquiv_inl_val, durerParityEquiv_inr_val]
  simp only [Finset.mem_univ, true_and]
  tauto

/-- The explicit parity signature induced by `durerParityEquiv` has exactly `4` negative edges in
the Dürer graph `GP(6, 2)`. -/
theorem negEdgeCount_paritySignature_durerParityEquiv :
    negEdgeCount
        (paritySignature (G := generalizedPetersenGraph 6 2) durerParityEquiv) = 4 := by
  rw [paritySignature_eq_switchSet_evenParitySet, negEdgeCount_switchSet_allPositive,
    ← edgeBoundaryFinset_compl, compl_evenParitySet,
    card_edgeBoundaryFinset_generalizedPetersenGraph (by decide) (by decide) (by decide),
    gpOuterSet_oddParity_durer, gpInnerSet_oddParity_durer, gpSpokeCrossFinset_oddParity_durer,
    card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits (n := 6) (j := 1) (by decide) (by decide),
    card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits (n := 6) (j := 2) (by decide) (by decide)]
  decide

/-- The *rna* number of the Dürer graph `GP(6, 2)` is `4`. -/
theorem rnaNumber_durerGraph : (generalizedPetersenGraph 6 2).rnaNumber = 4 := by
  refine le_antisymm ?_
    (four_le_rnaNumber_generalizedPetersenGraph (n := 6) (k := 2)
      (by decide) (by decide) (by decide))
  let A := oddParitySet durerParityEquiv
  have hA : A.card = 6 := by
    rw [card_oddParitySet, Fintype.card_sum, ZMod.card 6]
  have hcut : ((generalizedPetersenGraph 6 2).edgeBoundaryFinset A).card = 4 := by
    have hneg := negEdgeCount_paritySignature_durerParityEquiv
    rwa [paritySignature_eq_switchSet_evenParitySet, negEdgeCount_switchSet_allPositive,
      ← edgeBoundaryFinset_compl, compl_evenParitySet] at hneg
  calc
    (generalizedPetersenGraph 6 2).rnaNumber ≤
        ((generalizedPetersenGraph 6 2).edgeBoundaryFinset A).card :=
      rnaNumber_generalizedPetersenGraph_le_of_set hA
    _ = 4 := hcut

end DurerGraph

/-! ### 3. Möbius–Kantor Graph `GP(8, 3)` -/

section MobiusKantorGraph

/-- Explicit `0`-based parity vertex labeling of the Möbius–Kantor graph `GP(8, 3)` attaining
six negative edges. -/
@[expose] def mobiusKantorParityEquiv :
    (ZMod 8 ⊕ ZMod 8) ≃ Fin (Fintype.card (ZMod 8 ⊕ ZMod 8)) where
  toFun
    | .inl i =>
      ⟨if i.val < 4 then 2 * i.val else 2 * (i.val - 4) + 1, by
        have hlt := ZMod.val_lt i
        rw [Fintype.card_sum, ZMod.card 8]
        split_ifs <;> omega⟩
    | .inr i =>
      ⟨match i.val with
        | 0 => 8 | 1 => 14 | 2 => 9 | 3 => 10
        | 4 => 11 | 5 => 13 | 6 => 12 | _ => 15, by
        rw [Fintype.card_sum, ZMod.card 8]
        split <;> omega⟩
  invFun x :=
    if x.val < 8 then
      if x.val % 2 = 0 then .inl ((x.val / 2 : ℕ) : ZMod 8)
      else .inl ((x.val / 2 + 4 : ℕ) : ZMod 8)
    else
      match x.val with
      | 8 => .inr 0
      | 9 => .inr 2
      | 10 => .inr 3
      | 11 => .inr 4
      | 12 => .inr 6
      | 13 => .inr 5
      | 14 => .inr 1
      | _ => .inr 7
  left_inv x := by
    cases x with
    | inl i =>
      dsimp only
      revert i
      decide
    | inr i =>
      dsimp only
      revert i
      decide
  right_inv x := by
    have hcard : Fintype.card (ZMod 8 ⊕ ZMod 8) = 16 := by
      rw [Fintype.card_sum, ZMod.card 8]
    have hx : x.val < 16 := hcard ▸ x.isLt
    apply Fin.ext
    dsimp only
    rcases hx_eq : x.val with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
    all_goals first | decide | omega

/-- Evaluation of `mobiusKantorParityEquiv` on outer vertices `.inl i`. -/
@[simp, grind =]
theorem mobiusKantorParityEquiv_inl_val (i : ZMod 8) :
    (mobiusKantorParityEquiv (.inl i)).val =
      if i.val < 4 then 2 * i.val else 2 * (i.val - 4) + 1 := rfl

/-- Evaluation of `mobiusKantorParityEquiv` on inner vertices `.inr i`. -/
@[simp, grind =]
theorem mobiusKantorParityEquiv_inr_val (i : ZMod 8) :
    (mobiusKantorParityEquiv (.inr i)).val =
      match i.val with
      | 0 => 8
      | 1 => 14
      | 2 => 9
      | 3 => 10
      | 4 => 11
      | 5 => 13
      | 6 => 12
      | _ => 15 := rfl

private lemma gpOuterSet_oddParity_mobiusKantor :
    gpOuterSet 8 (oddParitySet mobiusKantorParityEquiv) =
      Finset.univ.filter fun i : Fin 8 ↦ i.val < 4 := by
  ext i
  rw [Finset.mem_filter, mem_gpOuterSet_iff, mem_oddParitySet_iff,
    mobiusKantorParityEquiv_inl_val, zmod_finEquiv_val]
  simp only [Finset.mem_univ, true_and]
  split_ifs with hi <;> omega

private lemma gpInnerSet_oddParity_mobiusKantor :
    gpInnerSet 8 (oddParitySet mobiusKantorParityEquiv) =
      Finset.univ.filter fun i : Fin 8 ↦
        (match i.val with
        | 0 => 8 | 1 => 14 | 2 => 9 | 3 => 10
        | 4 => 11 | 5 => 13 | 6 => 12 | _ => 15) % 2 = 0 := by
  ext i
  rw [Finset.mem_filter, mem_gpInnerSet_iff, mem_oddParitySet_iff,
    mobiusKantorParityEquiv_inr_val, zmod_finEquiv_val]
  simp only [Finset.mem_univ, true_and]

private lemma gpSpokeCrossFinset_oddParity_mobiusKantor :
    gpSpokeCrossFinset 8 (oddParitySet mobiusKantorParityEquiv) =
      Finset.univ.filter fun i : ZMod 8 ↦
        ((if i.val < 4 then 2 * i.val else 2 * (i.val - 4) + 1) % 2 = 0) ≠
          ((match i.val with
            | 0 => 8 | 1 => 14 | 2 => 9 | 3 => 10
            | 4 => 11 | 5 => 13 | 6 => 12 | _ => 15) % 2 = 0) := by
  ext i
  rw [Finset.mem_filter, mem_gpSpokeCrossFinset_iff, mem_oddParitySet_iff, mem_oddParitySet_iff,
    mobiusKantorParityEquiv_inl_val, mobiusKantorParityEquiv_inr_val]
  simp only [Finset.mem_univ, true_and]
  tauto

/-- The explicit parity signature induced by `mobiusKantorParityEquiv` has exactly `6` negative
edges in the Möbius–Kantor graph `GP(8, 3)`. -/
theorem negEdgeCount_paritySignature_mobiusKantorParityEquiv :
    negEdgeCount
        (paritySignature (G := generalizedPetersenGraph 8 3) mobiusKantorParityEquiv) = 6 := by
  rw [paritySignature_eq_switchSet_evenParitySet, negEdgeCount_switchSet_allPositive,
    ← edgeBoundaryFinset_compl, compl_evenParitySet,
    card_edgeBoundaryFinset_generalizedPetersenGraph (by decide) (by decide) (by decide),
    gpOuterSet_oddParity_mobiusKantor, gpInnerSet_oddParity_mobiusKantor,
    gpSpokeCrossFinset_oddParity_mobiusKantor,
    card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits (n := 8) (j := 1) (by decide) (by decide),
    card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits (n := 8) (j := 3) (by decide) (by decide)]
  decide

/-- The *rna* number of the Möbius–Kantor graph `GP(8, 3)` is `6`. -/
theorem rnaNumber_mobiusKantorGraph : (generalizedPetersenGraph 8 3).rnaNumber = 6 := by
  have h6 : 6 ≤ (generalizedPetersenGraph 8 3).rnaNumber :=
    (rnaNumber_generalizedPetersenGraph_bounds_of_even_coprime (n := 8) (k := 3)
      (by decide) ⟨4, rfl⟩ (by decide) (by decide) (by decide)).1
  refine le_antisymm ?_ h6
  let A := oddParitySet mobiusKantorParityEquiv
  have hA : A.card = 8 := by
    rw [card_oddParitySet, Fintype.card_sum, ZMod.card 8]
  have hcut : ((generalizedPetersenGraph 8 3).edgeBoundaryFinset A).card = 6 := by
    have hneg := negEdgeCount_paritySignature_mobiusKantorParityEquiv
    rwa [paritySignature_eq_switchSet_evenParitySet, negEdgeCount_switchSet_allPositive,
      ← edgeBoundaryFinset_compl, compl_evenParitySet] at hneg
  calc
    (generalizedPetersenGraph 8 3).rnaNumber ≤
        ((generalizedPetersenGraph 8 3).edgeBoundaryFinset A).card :=
      rnaNumber_generalizedPetersenGraph_le_of_set hA
    _ = 6 := hcut

end MobiusKantorGraph

/-! ### 4. Dodecahedron Graph `GP(10, 2)` -/

section DodecahedronGraph

/-- The explicit parity signature induced by `gpEvenStepTwoParityEquiv 5` has exactly `6`
negative edges in the dodecahedron graph `GP(10, 2)`. -/
theorem negEdgeCount_paritySignature_dodecahedron :
    negEdgeCount
        (paritySignature (G := generalizedPetersenGraph 10 2)
          (gpEvenStepTwoParityEquiv 5)) = 6 :=
  negEdgeCount_paritySignature_gpEvenStepTwoParityEquiv (l := 5) (by decide)

/-- The *rna* number of the dodecahedron graph `GP(10, 2)` is `6`. -/
theorem rnaNumber_dodecahedronGraph : (generalizedPetersenGraph 10 2).rnaNumber = 6 :=
  rnaNumber_generalizedPetersenGraph_even_step_two (l := 5) (by decide)

end DodecahedronGraph

/-! ### 5. Desargues Graph `GP(10, 3)` -/

section DesarguesGraph

/-- Explicit `0`-based parity vertex labeling of the Desargues graph `GP(10, 3)` attaining six
negative edges. -/
@[expose] def desarguesParityEquiv :
    (ZMod 10 ⊕ ZMod 10) ≃ Fin (Fintype.card (ZMod 10 ⊕ ZMod 10)) where
  toFun
    | .inl i =>
      ⟨if i.val < 5 then 2 * i.val else 2 * (i.val - 5) + 1, by
        have hlt := ZMod.val_lt i
        rw [Fintype.card_sum, ZMod.card 10]
        split_ifs <;> omega⟩
    | .inr i =>
      ⟨match i.val with
        | 0 => 10 | 1 => 12 | 2 => 11 | 3 => 14 | 4 => 16
        | 5 => 13 | 6 => 15 | 7 => 18 | 8 => 17 | _ => 19, by
        rw [Fintype.card_sum, ZMod.card 10]
        split <;> omega⟩
  invFun x :=
    if x.val < 10 then
      if x.val % 2 = 0 then .inl ((x.val / 2 : ℕ) : ZMod 10)
      else .inl ((x.val / 2 + 5 : ℕ) : ZMod 10)
    else
      match x.val with
      | 10 => .inr 0
      | 11 => .inr 2
      | 12 => .inr 1
      | 13 => .inr 5
      | 14 => .inr 3
      | 15 => .inr 6
      | 16 => .inr 4
      | 17 => .inr 8
      | 18 => .inr 7
      | _ => .inr 9
  left_inv x := by
    cases x with
    | inl i =>
      dsimp only
      revert i
      decide
    | inr i =>
      dsimp only
      revert i
      decide
  right_inv x := by
    have hcard : Fintype.card (ZMod 10 ⊕ ZMod 10) = 20 := by
      rw [Fintype.card_sum, ZMod.card 10]
    have hx : x.val < 20 := hcard ▸ x.isLt
    apply Fin.ext
    dsimp only
    rcases hx_eq : x.val with
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
    all_goals first | decide | omega

/-- Evaluation of `desarguesParityEquiv` on outer vertices `.inl i`. -/
@[simp, grind =]
theorem desarguesParityEquiv_inl_val (i : ZMod 10) :
    (desarguesParityEquiv (.inl i)).val =
      if i.val < 5 then 2 * i.val else 2 * (i.val - 5) + 1 := rfl

/-- Evaluation of `desarguesParityEquiv` on inner vertices `.inr i`. -/
@[simp, grind =]
theorem desarguesParityEquiv_inr_val (i : ZMod 10) :
    (desarguesParityEquiv (.inr i)).val =
      match i.val with
      | 0 => 10
      | 1 => 12
      | 2 => 11
      | 3 => 14
      | 4 => 16
      | 5 => 13
      | 6 => 15
      | 7 => 18
      | 8 => 17
      | _ => 19 := rfl

private lemma gpOuterSet_oddParity_desargues :
    gpOuterSet 10 (oddParitySet desarguesParityEquiv) =
      Finset.univ.filter fun i : Fin 10 ↦ i.val < 5 := by
  ext i
  rw [Finset.mem_filter, mem_gpOuterSet_iff, mem_oddParitySet_iff,
    desarguesParityEquiv_inl_val, zmod_finEquiv_val]
  simp only [Finset.mem_univ, true_and]
  split_ifs with hi <;> omega

private lemma gpInnerSet_oddParity_desargues :
    gpInnerSet 10 (oddParitySet desarguesParityEquiv) =
      Finset.univ.filter fun i : Fin 10 ↦
        (match i.val with
        | 0 => 10 | 1 => 12 | 2 => 11 | 3 => 14 | 4 => 16
        | 5 => 13 | 6 => 15 | 7 => 18 | 8 => 17 | _ => 19) % 2 = 0 := by
  ext i
  rw [Finset.mem_filter, mem_gpInnerSet_iff, mem_oddParitySet_iff,
    desarguesParityEquiv_inr_val, zmod_finEquiv_val]
  simp only [Finset.mem_univ, true_and]

private lemma gpSpokeCrossFinset_oddParity_desargues :
    gpSpokeCrossFinset 10 (oddParitySet desarguesParityEquiv) =
      Finset.univ.filter fun i : ZMod 10 ↦
        ((if i.val < 5 then 2 * i.val else 2 * (i.val - 5) + 1) % 2 = 0) ≠
          ((match i.val with
            | 0 => 10 | 1 => 12 | 2 => 11 | 3 => 14 | 4 => 16
            | 5 => 13 | 6 => 15 | 7 => 18 | 8 => 17 | _ => 19) % 2 = 0) := by
  ext i
  rw [Finset.mem_filter, mem_gpSpokeCrossFinset_iff, mem_oddParitySet_iff, mem_oddParitySet_iff,
    desarguesParityEquiv_inl_val, desarguesParityEquiv_inr_val]
  simp only [Finset.mem_univ, true_and]
  tauto

/-- The explicit parity signature induced by `desarguesParityEquiv` has exactly `6` negative edges
in the Desargues graph `GP(10, 3)`. -/
theorem negEdgeCount_paritySignature_desarguesParityEquiv :
    negEdgeCount
        (paritySignature (G := generalizedPetersenGraph 10 3) desarguesParityEquiv) = 6 := by
  rw [paritySignature_eq_switchSet_evenParitySet, negEdgeCount_switchSet_allPositive,
    ← edgeBoundaryFinset_compl, compl_evenParitySet,
    card_edgeBoundaryFinset_generalizedPetersenGraph (by decide) (by decide) (by decide),
    gpOuterSet_oddParity_desargues, gpInnerSet_oddParity_desargues,
    gpSpokeCrossFinset_oddParity_desargues,
    card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits (n := 10) (j := 1) (by decide) (by decide),
    card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits (n := 10) (j := 3) (by decide) (by decide)]
  decide

/-- The *rna* number of the Desargues graph `GP(10, 3)` is `6`. -/
theorem rnaNumber_desarguesGraph : (generalizedPetersenGraph 10 3).rnaNumber = 6 := by
  have h6 : 6 ≤ (generalizedPetersenGraph 10 3).rnaNumber :=
    (rnaNumber_generalizedPetersenGraph_bounds_of_even_coprime (n := 10) (k := 3)
      (by decide) ⟨5, rfl⟩ (by decide) (by decide) (by decide)).1
  refine le_antisymm ?_ h6
  let A := oddParitySet desarguesParityEquiv
  have hA : A.card = 10 := by
    rw [card_oddParitySet, Fintype.card_sum, ZMod.card 10]
  have hcut : ((generalizedPetersenGraph 10 3).edgeBoundaryFinset A).card = 6 := by
    have hneg := negEdgeCount_paritySignature_desarguesParityEquiv
    rwa [paritySignature_eq_switchSet_evenParitySet, negEdgeCount_switchSet_allPositive,
      ← edgeBoundaryFinset_compl, compl_evenParitySet] at hneg
  calc
    (generalizedPetersenGraph 10 3).rnaNumber ≤
        ((generalizedPetersenGraph 10 3).edgeBoundaryFinset A).card :=
      rnaNumber_generalizedPetersenGraph_le_of_set hA
    _ = 6 := hcut

end DesarguesGraph

/-! ### 6. Nauru Graph `GP(12, 5)` -/

section NauruGraph

private lemma mem_stepArc_one_zero_twelve_iff {m : ℕ} (hm : m ≤ 12) (x : Fin 12) :
    x ∈ stepArc 1 (0 : Fin 12) m ↔ x.val < m := by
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

private lemma stepArc_five_map_addRight (s j : Fin 12) (k : ℕ) :
    (stepArc 5 s k).map (Equiv.addRight j).toEmbedding = stepArc 5 (s + j) k := by
  have hshift : ∀ t : ℕ, stepAdvance 5 s t + j = stepAdvance 5 (s + j) t := fun t ↦ by
    apply Fin.ext
    simp only [stepAdvance_def, Fin.val_add, Nat.mod_add_mod]
    congr 1
    ring
  ext v
  simp only [Finset.mem_map_equiv, Equiv.addRight_symm, Equiv.coe_addRight, mem_stepArc_iff]
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  rw [← hshift t]
  exact ⟨fun h ↦ by rw [h, neg_add_cancel_right], fun h ↦ by rw [← h, add_neg_cancel_right]⟩

private lemma card_stepArc_one_inter_five (j r : Fin 12) {m k : ℕ} (hm : m ≤ 12) (hk : k ≤ 12) :
    (stepArc 1 j m ∩ stepArc 5 r k).card =
      ((Finset.range k).filter fun t ↦ ((r - j).val + t * 5) % 12 < m).card := by
  let e : Fin 12 ↪ Fin 12 := (Equiv.addRight j).toEmbedding
  have h1 : (stepArc 1 (0 : Fin 12) m).map e = stepArc 1 j m :=
    stepArc_zero_map_addRight 1 j m
  have h2 : (stepArc 5 (r - j) k).map e = stepArc 5 r k := by
    rw [stepArc_five_map_addRight, sub_add_cancel]
  rw [← h1, ← h2, ← Finset.map_inter, Finset.card_map, Finset.inter_comm,
    ← Finset.filter_mem_eq_inter, stepArc_def (j := 5), Finset.filter_image]
  have hinj : Set.InjOn (stepAdvance 5 (r - j)) (Finset.range k : Set ℕ) := by
    have hbase : Set.InjOn (stepAdvance 5 (r - j)) (Finset.range (12 / Nat.gcd 12 5) : Set ℕ) :=
      stepAdvance_injOn_range_div_gcd 5 (r - j)
    refine hbase.mono fun t ht ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_range] at ht ⊢
    have hgcd : Nat.gcd 12 5 = 1 := by decide
    rw [hgcd, Nat.div_one]
    omega
  rw [Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_range, mem_stepArc_one_zero_twelve_iff hm,
    stepAdvance_def]

private lemma nauru_stepArc_five_six_exits :
    ∀ r : Fin 12, (stepExitFinset 12 1 (by decide) (stepArc 5 r 6)).card ≠ 2 := by
  decide

private lemma nauru_stepArc_one_six_exits :
    ∀ j : Fin 12, (stepExitFinset 12 5 (by decide) (stepArc 1 j 6)).card ≠ 2 := by
  decide

private lemma nauru_filter_seven_five :
    ∀ s : Fin 12, ((Finset.range 5).filter fun t ↦ (s.val + t * 5) % 12 < 7).card ≤ 4 := by
  decide

private lemma nauru_filter_six_six :
    ∀ s : Fin 12, ((Finset.range 6).filter fun t ↦ (s.val + t * 5) % 12 < 6).card ≤ 4 := by
  decide

private lemma gp_nauru_case_two {A : Finset (ZMod 12 ⊕ ZMod 12)} (hA : A.card = 12)
    (hU2 : ((stepGraph 12 1).edgeBoundaryFinset (gpOuterSet 12 A)).card = 2)
    (hV2 : ((stepGraph 12 5).edgeBoundaryFinset (gpInnerSet 12 A)).card = 2)
    (hsp2 : (gpSpokeCrossFinset 12 A).card = 2)
    (hU_ge : 6 ≤ (gpOuterSet 12 A).card) : False := by
  let U := gpOuterSet 12 A
  let V := gpInnerSet 12 A
  have hsum := card_gpOuterSet_add_card_gpInnerSet A
  change U.card + V.card = A.card at hsum
  rw [hA] at hsum
  have hdiff := natAbs_sub_card_gpOuter_inner_le_spokes A
  change Int.natAbs ((U.card : ℤ) - (V.card : ℤ)) ≤ (gpSpokeCrossFinset 12 A).card at hdiff
  rw [hsp2] at hdiff
  change 6 ≤ U.card at hU_ge
  have hsp_ge := card_sdiff_add_card_sdiff_le_spokes A
  change (U \ V).card + (V \ U).card ≤ (gpSpokeCrossFinset 12 A).card at hsp_ge
  rw [hsp2] at hsp_ge
  have hdiffU := Finset.card_sdiff_add_card_inter U V
  have hdiffV := Finset.card_sdiff_add_card_inter V U
  rw [Finset.inter_comm] at hdiffV
  have hinter : 5 ≤ (U ∩ V).card := by omega
  obtain ⟨j, hU_arc⟩ := exists_eq_stepArc_of_card_edgeBoundaryFinset_stepGraph_eq_two
    (n := 12) (j := 1) (by decide) (by decide) (by decide) hU2
  obtain ⟨r, hV_arc⟩ := exists_eq_stepArc_of_card_edgeBoundaryFinset_stepGraph_eq_two
    (n := 12) (j := 5) (by decide) (by decide) (by decide) hV2
  change U = stepArc 1 j U.card at hU_arc
  change V = stepArc 5 r V.card at hV_arc
  have hcases : (U.card = 7 ∧ V.card = 5) ∨ (U.card = 6 ∧ V.card = 6) := by omega
  rcases hcases with ⟨hUc, hVc⟩ | ⟨hUc, hVc⟩
  · rw [hUc] at hU_arc
    rw [hVc] at hV_arc
    have hle : (U ∩ V).card ≤ 4 := by
      rw [hU_arc, hV_arc, card_stepArc_one_inter_five j r (by decide) (by decide)]
      exact nauru_filter_seven_five (r - j)
    omega
  · rw [hUc] at hU_arc
    rw [hVc] at hV_arc
    have hle : (U ∩ V).card ≤ 4 := by
      rw [hU_arc, hV_arc, card_stepArc_one_inter_five j r (by decide) (by decide)]
      exact nauru_filter_six_six (r - j)
    omega

private lemma gp_nauru_no_equicut_six {A : Finset (ZMod 12 ⊕ ZMod 12)} (hA : A.card = 12) :
    ((generalizedPetersenGraph 12 5).edgeBoundaryFinset A).card ≠ 6 := by
  intro hcut
  have hdecomp := card_edgeBoundaryFinset_generalizedPetersenGraph (n := 12) (k := 5)
    (by decide) (by decide) (by decide) A
  have hsp_lt : (gpSpokeCrossFinset 12 A).card < 12 := by omega
  obtain ⟨hU, hUc, hV, hVc⟩ := gpOuter_inner_proper_nonempty_of_spokes_lt hA hsp_lt
  have hU_ge : 2 ≤ ((stepGraph 12 1).edgeBoundaryFinset (gpOuterSet 12 A)).card :=
    two_le_card_edgeBoundaryFinset_stepGraph_of_coprime (by decide) (by decide) (by decide) hU hUc
  have hV_ge : 2 ≤ ((stepGraph 12 5).edgeBoundaryFinset (gpInnerSet 12 A)).card :=
    two_le_card_edgeBoundaryFinset_stepGraph_of_coprime (by decide) (by decide) (by decide) hV hVc
  obtain ⟨mU, hmU⟩ := even_card_edgeBoundaryFinset_stepGraph (n := 12) (j := 1)
    (by decide) (by decide) (gpOuterSet 12 A)
  obtain ⟨mV, hmV⟩ := even_card_edgeBoundaryFinset_stepGraph (n := 12) (j := 5)
    (by decide) (by decide) (gpInnerSet 12 A)
  have hsp_mod : (gpSpokeCrossFinset 12 A).card % 2 = 0 := by
    rw [card_gpSpokeCrossFinset_mod_two, hA]
  have hcases :
      (((stepGraph 12 1).edgeBoundaryFinset (gpOuterSet 12 A)).card = 4 ∧
        ((stepGraph 12 5).edgeBoundaryFinset (gpInnerSet 12 A)).card = 2 ∧
        (gpSpokeCrossFinset 12 A).card = 0) ∨
      (((stepGraph 12 1).edgeBoundaryFinset (gpOuterSet 12 A)).card = 2 ∧
        ((stepGraph 12 5).edgeBoundaryFinset (gpInnerSet 12 A)).card = 4 ∧
        (gpSpokeCrossFinset 12 A).card = 0) ∨
      (((stepGraph 12 1).edgeBoundaryFinset (gpOuterSet 12 A)).card = 2 ∧
        ((stepGraph 12 5).edgeBoundaryFinset (gpInnerSet 12 A)).card = 2 ∧
        (gpSpokeCrossFinset 12 A).card = 2) := by
    omega
  rcases hcases with ⟨hU4, hV2, hsp0⟩ | ⟨hU2, hV4, hsp0⟩ | ⟨hU2, hV2, hsp2⟩
  · have hUV := gpOuterSet_eq_gpInnerSet_of_spokes_zero hsp0
    have hsum := card_gpOuterSet_add_card_gpInnerSet A
    have hVcard : (gpInnerSet 12 A).card = 6 := by
      rw [hUV, hA] at hsum
      omega
    obtain ⟨r, hV_arc⟩ := exists_eq_stepArc_of_card_edgeBoundaryFinset_stepGraph_eq_two
      (n := 12) (j := 5) (by decide) (by decide) (by decide) hV2
    rw [hVcard, ← hUV] at hV_arc
    rw [hV_arc, card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits (n := 12) (j := 1)
      (by decide) (by decide)] at hU4
    exact nauru_stepArc_five_six_exits r (by omega)
  · have hUV := gpOuterSet_eq_gpInnerSet_of_spokes_zero hsp0
    have hsum := card_gpOuterSet_add_card_gpInnerSet A
    have hUcard : (gpOuterSet 12 A).card = 6 := by
      rw [← hUV, hA] at hsum
      omega
    obtain ⟨j, hU_arc⟩ := exists_eq_stepArc_of_card_edgeBoundaryFinset_stepGraph_eq_two
      (n := 12) (j := 1) (by decide) (by decide) (by decide) hU2
    rw [hUcard, hUV] at hU_arc
    rw [hU_arc, card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits (n := 12) (j := 5)
      (by decide) (by decide)] at hV4
    exact nauru_stepArc_one_six_exits j (by omega)
  · by_cases hU_ge6 : 6 ≤ (gpOuterSet 12 A).card
    · exact gp_nauru_case_two hA hU2 hV2 hsp2 hU_ge6
    · have hAc_card : Aᶜ.card = 12 := by
        rw [Finset.card_compl, Fintype.card_sum, ZMod.card 12, hA]
      have hUc2 : ((stepGraph 12 1).edgeBoundaryFinset (gpOuterSet 12 Aᶜ)).card = 2 := by
        rw [gpOuterSet_compl, edgeBoundaryFinset_compl]
        exact hU2
      have hVc2 : ((stepGraph 12 5).edgeBoundaryFinset (gpInnerSet 12 Aᶜ)).card = 2 := by
        rw [gpInnerSet_compl, edgeBoundaryFinset_compl]
        exact hV2
      have hspc2 : (gpSpokeCrossFinset 12 Aᶜ).card = 2 := by
        rw [gpSpokeCrossFinset_compl]
        exact hsp2
      have hUc_ge6 : 6 ≤ (gpOuterSet 12 Aᶜ).card := by
        rw [gpOuterSet_compl, Finset.card_compl, Fintype.card_fin]
        omega
      exact gp_nauru_case_two hAc_card hUc2 hVc2 hspc2 hUc_ge6

/-- The *rna* number of the Nauru graph `GP(12, 5)` is at least `8`. -/
theorem eight_le_rnaNumber_nauruGraph : 8 ≤ (generalizedPetersenGraph 12 5).rnaNumber := by
  have h6 : 6 ≤ (generalizedPetersenGraph 12 5).rnaNumber :=
    (rnaNumber_generalizedPetersenGraph_bounds_of_even_coprime (n := 12) (k := 5)
      (by decide) ⟨6, rfl⟩ (by decide) (by decide) (by decide)).1
  obtain ⟨A, hA_half, hA_cut⟩ :=
    exists_card_edgeBoundaryFinset_eq_rnaNumber (generalizedPetersenGraph 12 5)
  have hcard_half : Fintype.card (ZMod 12 ⊕ ZMod 12) / 2 = 12 := by
    rw [Fintype.card_sum, ZMod.card 12]
  have hA : A.card = 12 := hA_half.trans hcard_half
  have heven := gp_even_equicut_of_even (n := 12) (k := 5) (by decide) ⟨6, rfl⟩
    (by decide) (by decide) hA
  have hne6 := gp_nauru_no_equicut_six hA
  rw [hA_cut] at heven hne6
  obtain ⟨m, hm⟩ := heven
  omega

/-- Explicit `0`-based parity vertex labeling of the Nauru graph `GP(12, 5)` attaining eight
negative edges. -/
@[expose] def nauruParityEquiv :
    (ZMod 12 ⊕ ZMod 12) ≃ Fin (Fintype.card (ZMod 12 ⊕ ZMod 12)) where
  toFun
    | .inl i =>
      ⟨if i.val % 6 < 3 then 2 * i.val else 2 * i.val - 5, by
        have hlt := ZMod.val_lt i
        rw [Fintype.card_sum, ZMod.card 12]
        split_ifs <;> omega⟩
    | .inr i =>
      ⟨if i.val % 6 < 3 then 2 * i.val + 6 else 2 * i.val + 1, by
        have hlt := ZMod.val_lt i
        rw [Fintype.card_sum, ZMod.card 12]
        split_ifs <;> omega⟩
  invFun x :=
    if (x.val / 6) % 2 = 0 then
      .inl ((6 * (x.val / 12) +
        if x.val % 2 = 0 then (x.val % 6) / 2 else (x.val % 6) / 2 + 3 : ℕ) : ZMod 12)
    else
      .inr ((6 * (x.val / 12) +
        if x.val % 2 = 0 then (x.val % 6) / 2 else (x.val % 6) / 2 + 3 : ℕ) : ZMod 12)
  left_inv x := by
    cases x with
    | inl i =>
      dsimp only
      revert i
      decide
    | inr i =>
      dsimp only
      revert i
      decide
  right_inv x := by
    have hcard : Fintype.card (ZMod 12 ⊕ ZMod 12) = 24 := by
      rw [Fintype.card_sum, ZMod.card 12]
    have hx : x.val < 24 := hcard ▸ x.isLt
    by_cases hp : (x.val / 6) % 2 = 0
    · by_cases hmod : x.val % 2 = 0
      · simp only [hp, ↓reduceIte, hmod]
        apply Fin.ext
        dsimp only
        rw [ZMod.val_natCast_of_lt (by omega)]
        have hrem : (6 * (x.val / 12) + (x.val % 6) / 2) % 6 < 3 := by omega
        simp only [hrem, ↓reduceIte]
        omega
      · simp only [hp, ↓reduceIte, hmod]
        apply Fin.ext
        dsimp only
        rw [ZMod.val_natCast_of_lt (by omega)]
        have hrem : ¬ ((6 * (x.val / 12) + ((x.val % 6) / 2 + 3)) % 6 < 3) := by omega
        simp only [hrem, ↓reduceIte]
        omega
    · by_cases hmod : x.val % 2 = 0
      · simp only [hp, ↓reduceIte, hmod]
        apply Fin.ext
        dsimp only
        rw [ZMod.val_natCast_of_lt (by omega)]
        have hrem : (6 * (x.val / 12) + (x.val % 6) / 2) % 6 < 3 := by omega
        simp only [hrem, ↓reduceIte]
        omega
      · simp only [hp, ↓reduceIte, hmod]
        apply Fin.ext
        dsimp only
        rw [ZMod.val_natCast_of_lt (by omega)]
        have hrem : ¬ ((6 * (x.val / 12) + ((x.val % 6) / 2 + 3)) % 6 < 3) := by omega
        simp only [hrem, ↓reduceIte]
        omega

/-- Evaluation of `nauruParityEquiv` on outer vertices `.inl i`. -/
@[simp, grind =]
theorem nauruParityEquiv_inl_val (i : ZMod 12) :
    (nauruParityEquiv (.inl i)).val =
      if i.val % 6 < 3 then 2 * i.val else 2 * i.val - 5 := rfl

/-- Evaluation of `nauruParityEquiv` on inner vertices `.inr i`. -/
@[simp, grind =]
theorem nauruParityEquiv_inr_val (i : ZMod 12) :
    (nauruParityEquiv (.inr i)).val =
      if i.val % 6 < 3 then 2 * i.val + 6 else 2 * i.val + 1 := rfl

private lemma gpOuterSet_oddParity_nauru :
    gpOuterSet 12 (oddParitySet nauruParityEquiv) =
      Finset.univ.filter fun i : Fin 12 ↦ i.val % 6 < 3 := by
  ext i
  rw [Finset.mem_filter, mem_gpOuterSet_iff, mem_oddParitySet_iff, nauruParityEquiv_inl_val,
    zmod_finEquiv_val]
  simp only [Finset.mem_univ, true_and]
  split_ifs with hi <;> omega

private lemma gpInnerSet_oddParity_nauru :
    gpInnerSet 12 (oddParitySet nauruParityEquiv) =
      Finset.univ.filter fun i : Fin 12 ↦ i.val % 6 < 3 := by
  ext i
  rw [Finset.mem_filter, mem_gpInnerSet_iff, mem_oddParitySet_iff, nauruParityEquiv_inr_val,
    zmod_finEquiv_val]
  simp only [Finset.mem_univ, true_and]
  split_ifs with hi <;> omega

private lemma gpSpokeCrossFinset_oddParity_nauru :
    gpSpokeCrossFinset 12 (oddParitySet nauruParityEquiv) = ∅ := by
  ext i
  simp only [mem_gpSpokeCrossFinset_iff, mem_oddParitySet_iff, nauruParityEquiv_inl_val,
    nauruParityEquiv_inr_val, notMem_empty, iff_false]
  split_ifs <;> omega

/-- The explicit parity signature induced by `nauruParityEquiv` has exactly `8` negative edges in
the Nauru graph `GP(12, 5)`. -/
theorem negEdgeCount_paritySignature_nauruParityEquiv :
    negEdgeCount
        (paritySignature (G := generalizedPetersenGraph 12 5) nauruParityEquiv) = 8 := by
  rw [paritySignature_eq_switchSet_evenParitySet, negEdgeCount_switchSet_allPositive,
    ← edgeBoundaryFinset_compl, compl_evenParitySet,
    card_edgeBoundaryFinset_generalizedPetersenGraph (by decide) (by decide) (by decide),
    gpOuterSet_oddParity_nauru, gpInnerSet_oddParity_nauru, gpSpokeCrossFinset_oddParity_nauru,
    card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits (n := 12) (j := 1) (by decide) (by decide),
    card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits (n := 12) (j := 5) (by decide) (by decide),
    Finset.card_empty]
  decide

/-- The *rna* number of the Nauru graph `GP(12, 5)` is `8`. -/
theorem rnaNumber_nauruGraph : (generalizedPetersenGraph 12 5).rnaNumber = 8 := by
  refine le_antisymm ?_ eight_le_rnaNumber_nauruGraph
  let A := oddParitySet nauruParityEquiv
  have hA : A.card = 12 := by
    rw [card_oddParitySet, Fintype.card_sum, ZMod.card 12]
  have hcut : ((generalizedPetersenGraph 12 5).edgeBoundaryFinset A).card = 8 := by
    have hneg := negEdgeCount_paritySignature_nauruParityEquiv
    rwa [paritySignature_eq_switchSet_evenParitySet, negEdgeCount_switchSet_allPositive,
      ← edgeBoundaryFinset_compl, compl_evenParitySet] at hneg
  calc
    (generalizedPetersenGraph 12 5).rnaNumber ≤
        ((generalizedPetersenGraph 12 5).edgeBoundaryFinset A).card :=
      rnaNumber_generalizedPetersenGraph_le_of_set hA
    _ = 8 := hcut

end NauruGraph

end Papers.arxiv_2110_03264
