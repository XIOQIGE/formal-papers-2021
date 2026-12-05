module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "Isochronicity in 1 DOF",
   arXiv:2112.15063, https://arxiv.org/abs/2112.15063, DOI:
   https://doi.org/10.1134/s1560354722020010. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15063.PrepartitionSymmetrization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Papers.arxiv_2112_15063.BirkhoffNormalForm

/-!
# Operator Factorization and Resummation `∑_κ W^b_{n, κ}`

Formalization of Steps 6–7 (§2.7–§2.8) of D. Treschev, *Isochronicity in 1 DOF*
(`arXiv:2112.15063v1`), proved under standard Lean axioms:
- Step 6: block operators `WBlock` (`W^b_{\mathcal{T}}`), scalar coefficients `wCoeffPair` and
  `wCoeff`, the prepartition expansion `WComponent_eq_sum_prepartition_blocks`, and the repaired
  `WSubComponent` decomposition `WComponent_eq_sum_WSubComponent` (with `(1 / n!)` and upper
  bound `|b|`).
- Step 7: explicit factorization `wCoeffPair_eq_sum`, summation identity `sum_wCoeff_eq` (including
  `σ_j = 0`), and `sum_WSubComponent_eq` / `WComponent_eq_sum_pCoeff`.

## Main declarations

- `Papers.arxiv_2112_15063.firstBlockFin`, `Papers.arxiv_2112_15063.secondBlockFin`,
  `Papers.arxiv_2112_15063.wCoeffPair`, `Papers.arxiv_2112_15063.shiftedBlockTupleSet`,
  `Papers.arxiv_2112_15063.WBlock`, `Papers.arxiv_2112_15063.WBlock_eq_wCoeffPair_smul`,
  `Papers.arxiv_2112_15063.wCoeff`, `Papers.arxiv_2112_15063.blockShiftBox`
- `Papers.arxiv_2112_15063.WComponent_eq_sum_prepartition_blocks`,
  `Papers.arxiv_2112_15063.WSubComponent`,
  `Papers.arxiv_2112_15063.WComponent_eq_sum_WSubComponent`
- `Papers.arxiv_2112_15063.wCoeffPair_eq_sum`, `Papers.arxiv_2112_15063.sum_wCoeff_eq`,
  `Papers.arxiv_2112_15063.sum_WSubComponent_eq`,
  `Papers.arxiv_2112_15063.WComponent_eq_sum_pCoeff`

## Source correspondence

From `main.tex` (`arXiv:2112.15063v1`):
- §2.7 (lines 647–722): `WBlock`, `WComponent_eq_sum_prepartition_blocks`,
  `WBlock_eq_wCoeffPair_smul`, `WSubComponent`, `WComponent_eq_sum_WSubComponent`.
- §2.8 (lines 724–758): `wCoeffPair_eq_sum`, `sum_wCoeff_eq`, `sum_WSubComponent_eq`.

## Formalization Notes

See `README.md#formalization-notes` for Step 6 (`1 / n!` in `(Wbnkappa)` and upper bound
`|b| / 2` in `(709)`) and Step 7 (`1 / n!`, `σ_j = 0`, and `p_d` formula in `Prop \ref{lem:sumw}`).
-/

public section

namespace Papers.arxiv_2112_15063

open Finset

/-! ### 1. Block Operators `WBlock`, Scalar Coefficients `wCoeffPair` and `wCoeff` -/

/-- Canonical first block `{j : Fin (κ₁ + κ₂) | j.1 < κ₁}` of size `κ₁`. -/
def firstBlockFin (κ₁ κ₂ : ℕ) : Finset (Fin (κ₁ + κ₂)) :=
  Finset.univ.filter fun j : Fin (κ₁ + κ₂) ↦ j.1 < κ₁

/-- Definitional equation for `firstBlockFin`. -/
theorem firstBlockFin_def (κ₁ κ₂ : ℕ) :
    firstBlockFin κ₁ κ₂ = Finset.univ.filter fun j : Fin (κ₁ + κ₂) ↦ j.1 < κ₁ := by rfl

/-- Membership characterization for `firstBlockFin`. -/
@[simp, grind =]
theorem mem_firstBlockFin_iff {κ₁ κ₂ : ℕ} {j : Fin (κ₁ + κ₂)} :
    j ∈ firstBlockFin κ₁ κ₂ ↔ j.1 < κ₁ := by
  simp [firstBlockFin_def]

/-- Canonical second block `{j : Fin (κ₁ + κ₂) | κ₁ ≤ j.1}` of size `κ₂`. -/
def secondBlockFin (κ₁ κ₂ : ℕ) : Finset (Fin (κ₁ + κ₂)) :=
  Finset.univ.filter fun j : Fin (κ₁ + κ₂) ↦ κ₁ ≤ j.1

/-- Definitional equation for `secondBlockFin`. -/
theorem secondBlockFin_def (κ₁ κ₂ : ℕ) :
    secondBlockFin κ₁ κ₂ = Finset.univ.filter fun j : Fin (κ₁ + κ₂) ↦ κ₁ ≤ j.1 := by rfl

/-- Membership characterization for `secondBlockFin`. -/
@[simp, grind =]
theorem mem_secondBlockFin_iff {κ₁ κ₂ : ℕ} {j : Fin (κ₁ + κ₂)} :
    j ∈ secondBlockFin κ₁ κ₂ ↔ κ₁ ≤ j.1 := by
  simp [secondBlockFin_def]

/-- `firstBlockFin κ₁ κ₂` and `secondBlockFin κ₁ κ₂` are disjoint. -/
theorem disjoint_firstBlockFin_secondBlockFin (κ₁ κ₂ : ℕ) :
    Disjoint (firstBlockFin κ₁ κ₂) (secondBlockFin κ₁ κ₂) :=
  Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    rw [mem_firstBlockFin_iff] at h1; rw [mem_secondBlockFin_iff] at h2; lia

/-- `firstBlockFin κ₁ κ₂ ∪ secondBlockFin κ₁ κ₂` covers `Fin (κ₁ + κ₂)`. -/
@[simp]
theorem firstBlockFin_union_secondBlockFin (κ₁ κ₂ : ℕ) :
    firstBlockFin κ₁ κ₂ ∪ secondBlockFin κ₁ κ₂ = Finset.univ := by
  ext j; simp only [Finset.mem_union, mem_firstBlockFin_iff, mem_secondBlockFin_iff,
    Finset.mem_univ, iff_true]; lia

/-- Cardinality of `firstBlockFin κ₁ κ₂` equals `κ₁`. -/
@[simp]
theorem card_firstBlockFin (κ₁ κ₂ : ℕ) : (firstBlockFin κ₁ κ₂).card = κ₁ := by
  have h : firstBlockFin κ₁ κ₂ = Finset.univ.image (Fin.castAdd κ₂) := by
    ext j; simp only [mem_firstBlockFin_iff, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
  rw [h, Finset.card_image_of_injective _ (Fin.castAdd_injective κ₁ κ₂), Finset.card_univ,
    Fintype.card_fin]

/-- Cardinality of `secondBlockFin κ₁ κ₂` equals `κ₂`. -/
@[simp]
theorem card_secondBlockFin (κ₁ κ₂ : ℕ) : (secondBlockFin κ₁ κ₂).card = κ₂ := by
  have h : secondBlockFin κ₁ κ₂ = Finset.univ.image (Fin.natAdd κ₁) := by
    ext j; simp only [mem_secondBlockFin_iff, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hj ↦ ⟨⟨j.1 - κ₁, by lia⟩, Fin.ext (by simp; lia)⟩,
      fun ⟨i, hi⟩ ↦ by subst hi; simp⟩
  rw [h, Finset.card_image_of_injective _ (Fin.natAdd_injective κ₂ κ₁), Finset.card_univ,
    Fintype.card_fin]

/-- Scalar pair coefficient `w^b(κ₁, κ₂)` for a single resonance block of sizes `(κ₁, κ₂)`. -/
noncomputable def wCoeffPair (H : ℕ × ℕ → ℂ) (b : ℤ × ℤ) (κ₁ κ₂ : ℕ) : ℂ :=
  if κ₁ = 0 then 0
  else
    ((Nat.factorial (κ₁ + κ₂) : ℂ)⁻¹) *
      ∑ β ∈ (shiftedTupleSet b (κ₁ + κ₂)).filter
          (fun β ↦ wedgeInt (1, 1) (shiftedSum β (firstBlockFin κ₁ κ₂)) = 0),
        hProd H β * alphaBlock (firstBlockFin κ₁ κ₂) (secondBlockFin κ₁ κ₂) β

/-- Definitional equation for `wCoeffPair`. -/
theorem wCoeffPair_def (H : ℕ × ℕ → ℂ) (b : ℤ × ℤ) (κ₁ κ₂ : ℕ) :
    wCoeffPair H b κ₁ κ₂ =
      if κ₁ = 0 then 0
      else
        ((Nat.factorial (κ₁ + κ₂) : ℂ)⁻¹) *
          ∑ β ∈ (shiftedTupleSet b (κ₁ + κ₂)).filter
              (fun β ↦ wedgeInt (1, 1) (shiftedSum β (firstBlockFin κ₁ κ₂)) = 0),
            hProd H β * alphaBlock (firstBlockFin κ₁ κ₂) (secondBlockFin κ₁ κ₂) β := by rfl

/-- Vanishing of `wCoeffPair` when the first block size is zero. -/
@[simp]
theorem wCoeffPair_zero_left (H : ℕ × ℕ → ℂ) (b : ℤ × ℤ) (κ₂ : ℕ) :
    wCoeffPair H b 0 κ₂ = 0 := by
  simp [wCoeffPair_def]

/-- Explicit formula for `wCoeffPair` when `κ₁ ≠ 0`. -/
theorem wCoeffPair_of_ne_zero (H : ℕ × ℕ → ℂ) (b : ℤ × ℤ) {κ₁ : ℕ} (hκ₁ : κ₁ ≠ 0) (κ₂ : ℕ) :
    wCoeffPair H b κ₁ κ₂ =
      ((Nat.factorial (κ₁ + κ₂) : ℂ)⁻¹) *
        ∑ β ∈ (shiftedTupleSet b (κ₁ + κ₂)).filter
            (fun β ↦ wedgeInt (1, 1) (shiftedSum β (firstBlockFin κ₁ κ₂)) = 0),
          hProd H β * alphaBlock (firstBlockFin κ₁ κ₂) (secondBlockFin κ₁ κ₂) β := by
  rw [wCoeffPair_def, ite_eq_right_iff.mpr fun h ↦ absurd h hκ₁]

/-- Finite set of higher-order tuples `β : ↥S → ℕ × ℕ` supported on a block `S ⊆ Fin k` with
total shifted multidegree `⟨β⟩_S = b`. -/
def shiftedBlockTupleSet (b : ℤ × ℤ) {k : ℕ} (S : Finset (Fin k)) : Finset (↥S → ℕ × ℕ) :=
  if b.1 + b.2 < 0 then ∅
  else
    let B : ℕ := (b.1 + b.2).toNat + 2
    (Fintype.piFinset fun _ : ↥S ↦ Finset.Iic B ×ˢ Finset.Iic B).filter fun β ↦
      (∀ j : ↥S, 3 ≤ (β j).1 + (β j).2) ∧
      (∑ j : ↥S, (((β j).1 : ℤ) - 1), ∑ j : ↥S, (((β j).2 : ℤ) - 1)) = b

/-- Membership characterization for `shiftedBlockTupleSet`. -/
@[simp, grind =]
theorem mem_shiftedBlockTupleSet_iff {b : ℤ × ℤ} {k : ℕ} {S : Finset (Fin k)}
    {β : ↥S → ℕ × ℕ} :
    β ∈ shiftedBlockTupleSet b S ↔
      (∀ j : ↥S, 3 ≤ (β j).1 + (β j).2) ∧
      (∑ j : ↥S, (((β j).1 : ℤ) - 1), ∑ j : ↥S, (((β j).2 : ℤ) - 1)) = b := by
  unfold shiftedBlockTupleSet
  split_ifs with hneg
  · simp only [Finset.notMem_empty, false_iff]
    rintro ⟨h3, htot⟩
    have hge : (0 : ℤ) ≤ ∑ j : ↥S, ((((β j).1 : ℤ) - 1) + (((β j).2 : ℤ) - 1)) :=
      Finset.sum_nonneg fun j _ ↦ by have := h3 j; lia
    rw [Finset.sum_add_distrib] at hge
    have h1 := congrArg Prod.fst htot; have h2 := congrArg Prod.snd htot; lia
  · simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_product, Finset.mem_Iic,
      and_iff_right_iff_imp]
    rintro ⟨h3, htot⟩ j
    have h1 := congrArg Prod.fst htot; have h2 := congrArg Prod.snd htot
    have hj_le : (((β j).1 : ℤ) - 1) + (((β j).2 : ℤ) - 1) ≤ b.1 + b.2 := by
      rw [← h1, ← h2, ← Finset.sum_add_distrib]
      exact Finset.single_le_sum (f := fun i : ↥S ↦ (((β i).1 : ℤ) - 1) + (((β i).2 : ℤ) - 1))
        (fun i _ ↦ by have := h3 i; lia) (Finset.mem_univ j)
    constructor <;> lia

/-- Single-block operator `W^b_{\{A', A''\}}` defined by summing over higher-order tuples indexed
by `↥(A' ∪ A'')` (extended by `(0, 0)` outside `A' ∪ A''`). -/
noncomputable def WBlock (H : ℕ × ℕ → ℂ) (b : ℤ × ℤ) {k : ℕ} (A' A'' : Finset (Fin k)) :
    Module.End ℂ (MvPowerSeries (Fin 2) ℂ) :=
  let S := A' ∪ A''
  let ext : (↥S → ℕ × ℕ) → (Fin k → ℕ × ℕ) :=
    fun β j ↦ if h : j ∈ S then β ⟨j, h⟩ else (0, 0)
  ((Nat.factorial S.card : ℂ)⁻¹) •
    ∑ β ∈ (shiftedBlockTupleSet b S).filter
        (fun β ↦ wedgeInt (1, 1) (shiftedSum (ext β) A') = 0),
      (∏ j : ↥S, H (β j)) •
        (alphaBlock A' A'' (ext β) • adHam (muShifted (shiftedSum (ext β) S)))

/-- Definitional equation for `WBlock`. -/
theorem WBlock_def (H : ℕ × ℕ → ℂ) (b : ℤ × ℤ) {k : ℕ} (A' A'' : Finset (Fin k)) :
    WBlock H b A' A'' =
      let S := A' ∪ A''
      let ext : (↥S → ℕ × ℕ) → (Fin k → ℕ × ℕ) :=
        fun β j ↦ if h : j ∈ S then β ⟨j, h⟩ else (0, 0)
      ((Nat.factorial S.card : ℂ)⁻¹) •
        ∑ β ∈ (shiftedBlockTupleSet b S).filter
            (fun β ↦ wedgeInt (1, 1) (shiftedSum (ext β) A') = 0),
          (∏ j : ↥S, H (β j)) •
            (alphaBlock A' A'' (ext β) • adHam (muShifted (shiftedSum (ext β) S))) := by
  rfl

private lemma shiftedSum_congr_tuple {k : ℕ} {β₁ β₂ : Fin k → ℕ × ℕ} {K : Finset (Fin k)}
    (h : ∀ j ∈ K, β₁ j = β₂ j) : shiftedSum β₁ K = shiftedSum β₂ K := by
  simp only [shiftedSum_apply]
  exact Prod.ext (Finset.sum_congr rfl fun j hj ↦ by rw [h j hj])
    (Finset.sum_congr rfl fun j hj ↦ by rw [h j hj])

private lemma shiftedSum_congr_equiv {k₁ k₂ : ℕ} {K₁ : Finset (Fin k₁)} {K₂ : Finset (Fin k₂)}
    (e : ↥K₁ ≃ ↥K₂) (β₁ : Fin k₁ → ℕ × ℕ) (β₂ : Fin k₂ → ℕ × ℕ)
    (hβ : ∀ j : ↥K₁, β₁ j.1 = β₂ (e j).1) : shiftedSum β₁ K₁ = shiftedSum β₂ K₂ := by
  simp only [shiftedSum_apply]
  refine Prod.ext ?_ ?_
  · rw [← Finset.sum_coe_sort K₁ (fun j ↦ (((β₁ j).1 : ℤ) - 1)),
      ← Finset.sum_coe_sort K₂ (fun j ↦ (((β₂ j).1 : ℤ) - 1))]
    exact Fintype.sum_equiv e _ _ fun j ↦ by simp [hβ j]
  · rw [← Finset.sum_coe_sort K₁ (fun j ↦ (((β₁ j).2 : ℤ) - 1)),
      ← Finset.sum_coe_sort K₂ (fun j ↦ (((β₂ j).2 : ℤ) - 1))]
    exact Fintype.sum_equiv e _ _ fun j ↦ by simp [hβ j]

private noncomputable def blockEquivCanonical {k : ℕ} {A' A'' : Finset (Fin k)}
    (hdisj : Disjoint A' A'') : ↥(A' ∪ A'') ≃ Fin (A'.card + A''.card) :=
  let eSum : ↥(A' ∪ A'') ≃ ↥A' ⊕ ↥A'' :=
    { toFun := fun j ↦ if h : j.1 ∈ A' then Sum.inl ⟨j.1, h⟩
        else Sum.inr ⟨j.1, (Finset.mem_union.mp j.2).resolve_left h⟩
      invFun := Sum.elim (fun j ↦ ⟨j.1, Finset.mem_union_left A'' j.2⟩)
        (fun j ↦ ⟨j.1, Finset.mem_union_right A' j.2⟩)
      left_inv := fun j ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun x ↦ by
        rcases x with j | j <;> [simp [j.2]; simp [Finset.disjoint_right.mp hdisj j.2]] }
  eSum.trans ((Equiv.sumCongr (Fintype.equivFinOfCardEq (Fintype.card_coe A'))
    (Fintype.equivFinOfCardEq (Fintype.card_coe A''))).trans finSumFinEquiv)

private lemma blockEquivCanonical_mem_left {k : ℕ} {A' A'' : Finset (Fin k)}
    (hdisj : Disjoint A' A'') (j : ↥(A' ∪ A'')) :
    j.1 ∈ A' ↔ blockEquivCanonical hdisj j ∈ firstBlockFin A'.card A''.card := by
  rw [mem_firstBlockFin_iff]
  by_cases h : j.1 ∈ A' <;> simp [blockEquivCanonical, h, finSumFinEquiv_apply_left,
    finSumFinEquiv_apply_right]

/-- **Equation `(W=wmu)` (`(2.14)`).** For disjoint blocks `A', A''` with `A'` nonempty,
`WBlock H b A' A''` equals `wCoeffPair H b A'.card A''.card • adHam (muShifted b)`. -/
theorem WBlock_eq_wCoeffPair_smul (H : ℕ × ℕ → ℂ) (b : ℤ × ℤ) {k : ℕ}
    {A' A'' : Finset (Fin k)} (hdisj : Disjoint A' A'') (hA' : A'.Nonempty) :
    WBlock H b A' A'' = wCoeffPair H b A'.card A''.card • adHam (muShifted b) := by
  rw [WBlock_def, wCoeffPair_of_ne_zero H b hA'.card_pos.ne' A''.card]
  dsimp only
  rw [Finset.card_union_of_disjoint hdisj, ← smul_smul, Finset.sum_smul]
  congr 1
  let e := blockEquivCanonical hdisj
  let eA' : ↥A' ≃ ↥(firstBlockFin A'.card A''.card) :=
    { toFun := fun j ↦ ⟨e ⟨j.1, Finset.mem_union_left A'' j.2⟩,
        (blockEquivCanonical_mem_left hdisj _).mp j.2⟩
      invFun := fun j ↦ ⟨(e.symm j.1).1, (blockEquivCanonical_mem_left hdisj _).mpr (by simp [e])⟩
      left_inv := fun _ ↦ Subtype.ext (by simp [e])
      right_inv := fun _ ↦ Subtype.ext (by simp [e]) }
  refine Finset.sum_bij (fun β _ j ↦ β (e.symm j)) (fun β hβ ↦ ?_)
    (fun _ _ _ _ h ↦ funext fun j ↦ by simpa [e] using congrFun h (e j))
    (fun β' hβ' ↦ ?_) (fun β hβ ↦ ?_)
  · obtain ⟨h3, htot⟩ := mem_shiftedBlockTupleSet_iff.mp (Finset.mem_filter.mp hβ).1
    refine Finset.mem_filter.mpr ⟨mem_shiftedTupleSet_iff.mpr
      ⟨isHigherOrderTuple_iff.mpr fun j ↦ h3 (e.symm j), by
        rw [shiftedTotal_apply, ← htot]
        exact Prod.ext (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl)
          (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl)⟩, ?_⟩
    let extβ : Fin k → ℕ × ℕ := fun j ↦ if h : j ∈ A' ∪ A'' then β ⟨j, h⟩ else (0, 0)
    rw [shiftedSum_congr_equiv eA'.symm (fun j ↦ β (e.symm j)) extβ fun j ↦ by
      dsimp only [extβ]; rw [dite_eq_left (Finset.mem_union_left A'' (eA'.symm j).2)]
      exact congrArg β (Subtype.ext rfl)]
    exact (Finset.mem_filter.mp hβ).2
  · obtain ⟨h3, htot⟩ := mem_shiftedTupleSet_iff.mp (Finset.mem_filter.mp hβ').1
    refine ⟨fun j ↦ β' (e j), Finset.mem_filter.mpr ⟨mem_shiftedBlockTupleSet_iff.mpr
      ⟨fun j ↦ isHigherOrderTuple_iff.mp h3 (e j), by
        rw [← htot, shiftedTotal_apply]
        exact Prod.ext (Fintype.sum_equiv e _ _ fun _ ↦ rfl)
          (Fintype.sum_equiv e _ _ fun _ ↦ rfl)⟩, ?_⟩, funext fun j ↦ by simp [e]⟩
    let extβ' : Fin k → ℕ × ℕ := fun j ↦ if h : j ∈ A' ∪ A'' then β' (e ⟨j, h⟩) else (0, 0)
    rw [shiftedSum_congr_equiv eA' extβ' β' fun j ↦ by
      dsimp only [eA', e, extβ']; rw [dite_eq_left (Finset.mem_union_left A'' j.2)]; rfl]
    exact (Finset.mem_filter.mp hβ').2
  · obtain ⟨_, htot⟩ := mem_shiftedBlockTupleSet_iff.mp (Finset.mem_filter.mp hβ).1
    let extβ : Fin k → ℕ × ℕ := fun j ↦ if h : j ∈ A' ∪ A'' then β ⟨j, h⟩ else (0, 0)
    have hS : shiftedSum extβ (A' ∪ A'') = b := by
      rw [← htot]; simp only [shiftedSum_apply]
      refine Prod.ext ?_ ?_
      · rw [← Finset.sum_coe_sort (A' ∪ A'') (fun j ↦ (((extβ j).1 : ℤ) - 1))]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [extβ]; rw [dite_eq_left j.2]
      · rw [← Finset.sum_coe_sort (A' ∪ A'') (fun j ↦ (((extβ j).2 : ℤ) - 1))]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [extβ]; rw [dite_eq_left j.2]
    have hprod : (∏ j : ↥(A' ∪ A''), H (β j)) = hProd H (fun j ↦ β (e.symm j)) := by
      rw [hProd_apply]; exact (Fintype.prod_equiv e.symm _ (fun j ↦ H (β j)) fun _ ↦ rfl).symm
    have hsumA' : shiftedSum extβ A' =
        shiftedSum (fun j ↦ β (e.symm j)) (firstBlockFin A'.card A''.card) :=
      shiftedSum_congr_equiv eA' extβ _ fun j ↦ by
        change extβ j.1 = β (e.symm (e ⟨j.1, Finset.mem_union_left A'' j.2⟩))
        rw [e.symm_apply_apply]; exact dite_eq_left (Finset.mem_union_left A'' j.2)
    have hK₂ne : (firstBlockFin A'.card A''.card).Nonempty :=
      Finset.card_pos.mp (by rw [card_firstBlockFin]; exact hA'.card_pos)
    have halpha : alphaBlock A' A'' extβ =
        alphaBlock (firstBlockFin A'.card A''.card) (secondBlockFin A'.card A''.card)
          (fun j ↦ β (e.symm j)) := by
      simp only [alphaBlock_def, hA', hK₂ne, hsumA', card_firstBlockFin, card_secondBlockFin]
    change (∏ j : ↥(A' ∪ A''), H (β j)) •
        (alphaBlock A' A'' extβ • adHam (muShifted (shiftedSum extβ (A' ∪ A'')))) = _
    rw [hS, hprod, halpha, smul_smul]

/-- Binomial-weighted block coefficient `w^b(κ) = ∑_{κ'=0}^κ C(κ, κ') w^b(κ', κ - κ')`. -/
noncomputable def wCoeff (H : ℕ × ℕ → ℂ) (b : ℤ × ℤ) (κ : ℕ) : ℂ :=
  ∑ κ' ∈ Finset.range (κ + 1), (Nat.choose κ κ' : ℂ) * wCoeffPair H b κ' (κ - κ')

/-- Definitional equation for `wCoeff`. -/
theorem wCoeff_def (H : ℕ × ℕ → ℂ) (b : ℤ × ℤ) (κ : ℕ) :
    wCoeff H b κ =
      ∑ κ' ∈ Finset.range (κ + 1), (Nat.choose κ κ' : ℂ) * wCoeffPair H b κ' (κ - κ') := by rfl

/-- Vanishing of `wCoeff H b 0`. -/
@[simp]
theorem wCoeff_zero (H : ℕ × ℕ → ℂ) (b : ℤ × ℤ) : wCoeff H b 0 = 0 := by
  simp [wCoeff_def]

/-- Restriction of `wCoeff H b κ` to `1 ≤ κ' ≤ κ`. -/
theorem wCoeff_eq_sum_Icc (H : ℕ × ℕ → ℂ) (b : ℤ × ℤ) (κ : ℕ) :
    wCoeff H b κ =
      ∑ κ' ∈ Finset.Icc 1 κ, (Nat.choose κ κ' : ℂ) * wCoeffPair H b κ' (κ - κ') := by
  rw [wCoeff_def]
  cases κ with
  | zero => simp
  | succ κ =>
    rw [show Finset.range (κ + 1 + 1) = insert 0 (Finset.Icc 1 (κ + 1)) by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; lia]
    rw [Finset.sum_insert (by simp), wCoeffPair_zero_left, mul_zero, zero_add]

/-- Finite box of `n`-tuples `bVec : Fin n → ℤ × ℤ` summing to `b` with coordinates in
`[-M, 2 * M]`. -/
def blockShiftBox (M n : ℕ) (b : ℤ × ℤ) : Finset (Fin n → ℤ × ℤ) :=
  (Fintype.piFinset fun _ : Fin n ↦
    Finset.Icc (-(M : ℤ)) (2 * M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (2 * M : ℤ)).filter
    fun bVec ↦ ∑ s : Fin n, bVec s = b

/-- Definitional equation for `blockShiftBox`. -/
theorem blockShiftBox_def (M n : ℕ) (b : ℤ × ℤ) :
    blockShiftBox M n b =
      (Fintype.piFinset fun _ : Fin n ↦
        Finset.Icc (-(M : ℤ)) (2 * M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (2 * M : ℤ)).filter
        fun bVec ↦ ∑ s : Fin n, bVec s = b := by rfl

/-- Membership characterization for `blockShiftBox`. -/
@[simp, grind =]
theorem mem_blockShiftBox_iff {M n : ℕ} {b : ℤ × ℤ} {bVec : Fin n → ℤ × ℤ} :
    bVec ∈ blockShiftBox M n b ↔
      (∀ s : Fin n, -(M : ℤ) ≤ (bVec s).1 ∧ (bVec s).1 ≤ (2 * M : ℤ) ∧
        -(M : ℤ) ≤ (bVec s).2 ∧ (bVec s).2 ≤ (2 * M : ℤ)) ∧
      ∑ s : Fin n, bVec s = b := by
  simp [blockShiftBox_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_product,
    Finset.mem_Icc, and_assoc]

/-! ### 2. Step 6: Prepartition Block Factorization and `WSubComponent` -/

private lemma list_prod_ofFn_smul_end {n : ℕ} (c : Fin n → ℂ)
    (F : Fin n → Module.End ℂ (MvPowerSeries (Fin 2) ℂ)) :
    (List.ofFn fun i ↦ c i • F i).prod = (∏ i : Fin n, c i) • (List.ofFn F).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun i ↦ c i.succ) (fun i ↦ F i.succ),
      smul_mul_smul_comm, Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons]

private lemma list_prod_ofFn_sum_end {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (f : ∀ i : Fin n, α i → Module.End ℂ (MvPowerSeries (Fin 2) ℂ)) :
    (List.ofFn fun i ↦ ∑ x : α i, f i x).prod =
      ∑ g : (∀ i : Fin n, α i), (List.ofFn fun i ↦ f i (g i)).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun i ↦ f i.succ), Finset.sum_mul]
    simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
    exact Finset.sum_bij (fun q _ ↦ Fin.cons q.1 q.2) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Prod.ext (by simpa using congrFun h 0)
        (funext fun i ↦ by simpa using congrFun h i.succ))
      (fun g _ ↦ ⟨(g 0, fun i ↦ g i.succ), Finset.mem_univ _,
        funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i⟩)
      fun _ _ ↦ by simp [List.ofFn_succ, List.prod_cons]

private lemma symmOp_smul {n : ℕ} (c : Fin n → ℂ)
    (F : Fin n → Module.End ℂ (MvPowerSeries (Fin 2) ℂ)) :
    symmOp (fun s ↦ c s • F s) = (∏ s : Fin n, c s) • symmOp F := by
  rw [symmOp_def, symmOp_def]
  simp_rw [list_prod_ofFn_smul_end, Fintype.prod_equiv _ _ c fun _ ↦ rfl]
  rw [← Finset.smul_sum, smul_comm]

private lemma symmOp_sum {n : ℕ} {ι : Fin n → Type*} (S : ∀ s : Fin n, Finset (ι s))
    (F : ∀ s : Fin n, ι s → Module.End ℂ (MvPowerSeries (Fin 2) ℂ)) :
    symmOp (fun s ↦ ∑ x ∈ S s, F s x) =
      ∑ x ∈ Fintype.piFinset S, symmOp (fun s ↦ F s (x s)) := by
  classical
  rw [symmOp_def]; simp_rw [symmOp_def, ← Finset.smul_sum]; congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hcoe : (fun i : Fin n ↦ ∑ x ∈ S (σ i), F (σ i) x) =
      fun i : Fin n ↦ ∑ x : ↥(S (σ i)), F (σ i) x.1 := funext fun i ↦
    (Finset.sum_coe_sort (S (σ i)) (F (σ i))).symm
  rw [hcoe, list_prod_ofFn_sum_end]
  let e : (∀ i : Fin n, ↥(S (σ i))) ≃ (∀ s : Fin n, ↥(S s)) :=
    Equiv.piCongrLeft (fun s ↦ ↥(S s)) σ
  rw [Fintype.sum_equiv e _
    (fun g : (∀ s : Fin n, ↥(S s)) ↦ (List.ofFn fun i ↦ F (σ i) (g (σ i)).1).prod)
    fun g ↦ by congr 1; ext1; simp [e, Equiv.piCongrLeft_apply_apply]]
  exact Finset.sum_bij (fun g _ s ↦ (g s).1) (fun g _ ↦ Fintype.mem_piFinset.mpr fun s ↦ (g s).2)
    (fun _ _ _ _ h ↦ funext fun s ↦ Subtype.ext (congrFun h s))
    (fun x hx ↦ ⟨fun s ↦ ⟨x s, Fintype.mem_piFinset.mp hx s⟩, Finset.mem_univ _, rfl⟩)
    fun _ _ ↦ rfl

private lemma symmOp_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (F : Fin n → Module.End ℂ (MvPowerSeries (Fin 2) ℂ)) :
    symmOp (fun s ↦ F (σ s)) = symmOp F := by
  rw [symmOp_def, symmOp_def]; congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ ↦ by simp [Equiv.Perm.mul_apply]

private lemma prepartition_biUnion_eq_univ {k n : ℕ}
    {T : Fin n → Finset (Fin k) × Finset (Fin k)} (hT : T ∈ prepartitionSet k n k) :
    (Finset.univ.biUnion fun s : Fin n ↦ (T s).1 ∪ (T s).2) = Finset.univ := by
  refine Finset.eq_univ_of_card _ ?_
  rw [(mem_prepartitionSet_iff.mp hT).2.2.2.1, Fintype.card_fin]

private lemma blockShiftBox_perm_mem {M n : ℕ} {b : ℤ × ℤ} {bVec : Fin n → ℤ × ℤ}
    (hb : bVec ∈ blockShiftBox M n b) (σ : Equiv.Perm (Fin n)) :
    (fun s ↦ bVec (σ s)) ∈ blockShiftBox M n b := by
  rw [mem_blockShiftBox_iff] at hb ⊢
  exact ⟨fun s ↦ hb.1 (σ s), (Fintype.sum_equiv σ _ bVec fun _ ↦ rfl).trans hb.2⟩

/-- **Step 6 (`Wb=sumsum`, `(2.13)`).** Homogeneous component `W^b` expanded over prepartitions
and shifted block tuples in `blockShiftBox (b.1 + b.2).toNat n b`. -/
theorem WComponent_eq_sum_prepartition_blocks (H : ℕ × ℕ → ℂ) (b : ℤ × ℤ) :
    WComponent H b =
      ∑ k ∈ Finset.Icc 1 (b.1 + b.2).toNat,
        ∑ n ∈ Finset.Icc 1 k,
          ∑ T ∈ prepartitionSet k n k,
            ((∏ s : Fin n, ((T s).1.card + (T s).2.card).factorial : ℂ) / (k.factorial : ℂ)) •
              ∑ bVec ∈ blockShiftBox (b.1 + b.2).toNat n b,
                symmOp fun s ↦ WBlock H (bVec s) (T s).1 (T s).2 := by
  classical
  by_cases hb : b.1 + b.2 ≤ 0
  · rw [WComponent_of_nonpos H hb, Int.toNat_of_nonpos hb,
      Finset.Icc_eq_empty_of_lt (by decide), Finset.sum_empty]
  · let M : ℕ := (b.1 + b.2).toNat
    rw [WComponent_eq_symm_psiHatMu]
    change ∑ k ∈ Finset.Icc 1 M, ∑ β ∈ shiftedTupleSet b k,
        (((k.factorial : ℂ)⁻¹ * hProd H β)) • psiHatMu β = _
    have hstep1 : ∀ k ∈ Finset.Icc 1 M,
        (∑ β ∈ shiftedTupleSet b k, (((k.factorial : ℂ)⁻¹ * hProd H β)) • psiHatMu β) =
          ∑ n ∈ Finset.Icc 1 k, ∑ T ∈ prepartitionSet k n k, ((k.factorial : ℂ)⁻¹) •
            ∑ β ∈ (shiftedTupleSet b k).filter (fun β ↦ IsCompatible β T),
              hProd H β • PTuple T β := fun k hk ↦ by
      simp_rw [← smul_smul, ← Finset.smul_sum]; congr 1
      calc
        _ = ∑ β ∈ shiftedTupleSet b k, ∑ n ∈ Finset.Icc 1 k, ∑ T ∈ prepartitionSet k n k,
              if IsCompatible β T then hProd H β • PTuple T β else 0 :=
            Finset.sum_congr rfl fun β hβ ↦ by
              rw [psiHatMu_eq_sum_prepartition (Finset.mem_Icc.mp hk).1
                (mem_shiftedTupleSet_iff.mp hβ).1, Finset.smul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.smul_sum, Finset.sum_filter]
        _ = _ := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_filter]
    rw [Finset.sum_congr rfl hstep1]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n _ ↦
      Finset.sum_congr rfl fun T hT ↦ ?_
    have hT_mem := mem_prepartitionSet_iff.mp hT
    have huniv := prepartition_biUnion_eq_univ hT
    let S : Fin n → Finset (Fin k) := fun s ↦ (T s).1 ∪ (T s).2
    have hex_s : ∀ j : Fin k, ∃ s : Fin n, j ∈ S s := fun j ↦
      Finset.mem_biUnion.mp (huniv ▸ Finset.mem_univ j) |> fun ⟨s, _, hs⟩ ↦ ⟨s, hs⟩
    let blockOf : Fin k → Fin n := fun j ↦ Classical.choose (hex_s j)
    have hblockOf_mem : ∀ j : Fin k, j ∈ S (blockOf j) := fun j ↦ Classical.choose_spec (hex_s j)
    have hblockOf_eq : ∀ {j : Fin k} {s : Fin n}, j ∈ S s → blockOf j = s := fun {j s} hjs ↦ by
      by_contra hne
      exact Finset.disjoint_left.mp (hT_mem.2.2.1 (blockOf j) s hne) (hblockOf_mem j) hjs
    let extB : ∀ s : Fin n, (↥(S s) → ℕ × ℕ) → (Fin k → ℕ × ℕ) :=
      fun s γ j ↦ if h : j ∈ S s then γ ⟨j, h⟩ else (0, 0)
    let F : (Fin n → ℤ × ℤ) → ∀ s : Fin n, Finset (↥(S s) → ℕ × ℕ) := fun bVec s ↦
      (shiftedBlockTupleSet (bVec s) (S s)).filter fun γ ↦
        wedgeInt (1, 1) (shiftedSum (extB s γ) (T s).1) = 0
    let termRHS (bVec : Fin n → ℤ × ℤ) (γs : ∀ s : Fin n, ↥(S s) → ℕ × ℕ) :=
      (∏ s : Fin n, ∏ j : ↥(S s), H (γs s j)) • symmOp fun s ↦
        alphaBlock (T s).1 (T s).2 (extB s (γs s)) •
          adHam (muShifted (shiftedSum (extB s (γs s)) (S s)))
    have hRHS_expand :
        ((∏ s : Fin n, ((T s).1.card + (T s).2.card).factorial : ℂ) / (k.factorial : ℂ)) •
          (∑ bVec ∈ blockShiftBox M n b, symmOp fun s ↦ WBlock H (bVec s) (T s).1 (T s).2) =
        ((k.factorial : ℂ)⁻¹) • ∑ p ∈ (blockShiftBox M n b).sigma
            (fun bVec ↦ Fintype.piFinset (F bVec)), termRHS p.1 p.2 := by
      have hW_eq (bVec : Fin n → ℤ × ℤ) : symmOp (fun s ↦ WBlock H (bVec s) (T s).1 (T s).2) =
          (∏ s : Fin n, ((S s).card.factorial : ℂ)⁻¹) •
            ∑ γs ∈ Fintype.piFinset (F bVec), termRHS bVec γs := by
        change symmOp (fun s ↦ ((S s).card.factorial : ℂ)⁻¹ • ∑ γ ∈ F bVec s,
            (∏ j : ↥(S s), H (γ j)) • (alphaBlock (T s).1 (T s).2 (extB s γ) •
              adHam (muShifted (shiftedSum (extB s γ) (S s))))) = _
        rw [symmOp_smul, symmOp_sum]
        exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ symmOp_smul _ _)
      simp_rw [hW_eq, ← Finset.smul_sum, smul_smul]; rw [← Finset.sum_sigma']; congr 1
      have hcard_eq : (∏ s : Fin n, ((T s).1.card + (T s).2.card).factorial : ℂ) =
          ∏ s : Fin n, ((S s).card.factorial : ℂ) := Finset.prod_congr rfl fun s _ ↦ by
        rw [← Finset.card_union_of_disjoint (hT_mem.2.1 s)]
      rw [hcard_eq, div_eq_mul_inv, mul_right_comm, ← Finset.prod_mul_distrib,
        Finset.prod_eq_one (fun s _ ↦ mul_inv_cancel₀
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))), one_mul]
    rw [hRHS_expand]; congr 1; symm
    let blockCast (g : ∀ s : Fin n, ↥(S s) → ℕ × ℕ) {s₁ s₂ : Fin n} (h : s₁ = s₂)
        {j : Fin k} (h1 : j ∈ S s₁) (h2 : j ∈ S s₂) : g s₁ ⟨j, h1⟩ = g s₂ ⟨j, h2⟩ := by
      subst h; rfl
    let valOf (γs : ∀ s : Fin n, ↥(S s) → ℕ × ℕ) (j : Fin k) : ℕ × ℕ :=
      γs (blockOf j) ⟨j, hblockOf_mem j⟩
    have hvalOf_on (γs : ∀ s : Fin n, ↥(S s) → ℕ × ℕ) (s : Fin n) (j : ↥(S s)) :
        valOf γs j.1 = γs s j := blockCast γs (hblockOf_eq j.2) _ j.2
    have hdisj_S : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n))) S :=
      fun s₁ _ s₂ _ hne ↦ hT_mem.2.2.1 s₁ s₂ hne
    refine Finset.sum_bij (fun p _ ↦ valOf p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      (fun β hβ ↦ ?_) (fun p _ ↦ ?_)
    · obtain ⟨hbVec, hγs⟩ := Finset.mem_sigma.mp hp
      have hbVec_m := mem_blockShiftBox_iff.mp hbVec; have hγs_m := Fintype.mem_piFinset.mp hγs
      have h3 : IsHigherOrderTuple (valOf p.2) := isHigherOrderTuple_iff.mpr fun j ↦
        (mem_shiftedBlockTupleSet_iff.mp (Finset.mem_filter.mp (hγs_m (blockOf j))).1).1
          ⟨j, hblockOf_mem j⟩
      have hsum_s (s : Fin n) : shiftedSum (valOf p.2) (S s) = p.1 s := by
        rw [← (mem_shiftedBlockTupleSet_iff.mp (Finset.mem_filter.mp (hγs_m s)).1).2,
          shiftedSum_apply]
        refine Prod.ext ?_ ?_
        · rw [← Finset.sum_coe_sort (S s) (fun j ↦ (((valOf p.2 j).1 : ℤ) - 1))]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hvalOf_on p.2 s j]
        · rw [← Finset.sum_coe_sort (S s) (fun j ↦ (((valOf p.2 j).2 : ℤ) - 1))]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hvalOf_on p.2 s j]
      have htot : shiftedTotal (valOf p.2) = b := by
        rw [shiftedTotal_def, ← huniv, shiftedSum_apply, Finset.sum_biUnion hdisj_S,
          Finset.sum_biUnion hdisj_S, ← hbVec_m.2]
        refine Prod.ext ?_ ?_
        · dsimp only; rw [Prod.fst_sum]; exact Finset.sum_congr rfl fun s _ ↦ by
            simpa [shiftedSum_apply] using congrArg Prod.fst (hsum_s s)
        · dsimp only; rw [Prod.snd_sum]; exact Finset.sum_congr rfl fun s _ ↦ by
            simpa [shiftedSum_apply] using congrArg Prod.snd (hsum_s s)
      refine Finset.mem_filter.mpr ⟨mem_shiftedTupleSet_iff.mpr ⟨h3, htot⟩,
        isCompatible_iff.mpr fun s ↦ ?_⟩
      rw [← (Finset.mem_filter.mp (hγs_m s)).2]; congr 1
      refine shiftedSum_congr_tuple fun j hj ↦ ?_
      have hjS : j ∈ S s := Finset.mem_union_left _ hj
      simp only [extB, hjS, ↓reduceDIte, hvalOf_on p.2 s ⟨j, hjS⟩]
    · obtain ⟨_, hγ1⟩ := Finset.mem_sigma.mp hp₁; obtain ⟨_, hγ2⟩ := Finset.mem_sigma.mp hp₂
      have hγeq : p₁.2 = p₂.2 := funext fun s ↦ funext fun j ↦
        (hvalOf_on p₁.2 s j).symm.trans ((congrFun heq j.1).trans (hvalOf_on p₂.2 s j))
      have hbeq : p₁.1 = p₂.1 := funext fun s ↦ by
        rw [← (mem_shiftedBlockTupleSet_iff.mp (Finset.mem_filter.mp
            (Fintype.mem_piFinset.mp hγ1 s)).1).2,
          ← (mem_shiftedBlockTupleSet_iff.mp (Finset.mem_filter.mp
            (Fintype.mem_piFinset.mp hγ2 s)).1).2, hγeq]
      exact Sigma.ext hbeq (heq_of_eq hγeq)
    · obtain ⟨hβ_mem, hβ_comp⟩ := Finset.mem_filter.mp hβ
      obtain ⟨h3, htot⟩ := mem_shiftedTupleSet_iff.mp hβ_mem
      let bVec : Fin n → ℤ × ℤ := fun s ↦ shiftedSum β (S s)
      have hbVec_sum : ∑ s : Fin n, bVec s = b := by
        rw [← htot, shiftedTotal_def, ← huniv, shiftedSum_apply, Finset.sum_biUnion hdisj_S,
          Finset.sum_biUnion hdisj_S]
        exact Prod.ext (by simp [bVec, shiftedSum_apply, Prod.fst_sum, Finset.sum_sub_distrib])
          (by simp [bVec, shiftedSum_apply, Prod.snd_sum, Finset.sum_sub_distrib])
      have hpos_s (s : Fin n) : ((S s).card : ℤ) ≤ (bVec s).1 + (bVec s).2 := by
        simp only [bVec, shiftedSum_apply, ← Finset.sum_add_distrib]
        simpa [Finset.sum_const] using Finset.sum_le_sum fun j (_ : j ∈ S s) ↦
          show (1 : ℤ) ≤ (((β j).1 : ℤ) - 1) + (((β j).2 : ℤ) - 1) by
            have := isHigherOrderTuple_iff.mp h3 j; lia
      have hge1 (s : Fin n) : (1 : ℤ) ≤ (bVec s).1 + (bVec s).2 :=
        le_trans (by exact_mod_cast ((hT_mem.1 s).mono Finset.subset_union_left).card_pos)
          (hpos_s s)
      have hleM (s : Fin n) : (bVec s).1 + (bVec s).2 ≤ (M : ℤ) := by
        have hs := Finset.single_le_sum (f := fun t ↦ (bVec t).1 + (bVec t).2)
          (fun t _ ↦ by have := hge1 t; lia) (Finset.mem_univ s)
        have h1 := congrArg Prod.fst hbVec_sum; have h2 := congrArg Prod.snd hbVec_sum
        simp only [Prod.fst_sum, Prod.snd_sum] at h1 h2; rw [Finset.sum_add_distrib] at hs
        dsimp only [M]; lia
      have hbVec_mem : bVec ∈ blockShiftBox M n b := mem_blockShiftBox_iff.mpr ⟨fun s ↦ by
        have hlow1 : -((S s).card : ℤ) ≤ (bVec s).1 := by
          simpa [bVec, shiftedSum_apply] using Finset.sum_le_sum fun j (_ : j ∈ S s) ↦
            show (-1 : ℤ) ≤ ((β j).1 : ℤ) - 1 by lia
        have hlow2 : -((S s).card : ℤ) ≤ (bVec s).2 := by
          simpa [bVec, shiftedSum_apply] using Finset.sum_le_sum fun j (_ : j ∈ S s) ↦
            show (-1 : ℤ) ≤ ((β j).2 : ℤ) - 1 by lia
        have := hpos_s s; have := hleM s; have hM : (M : ℤ) = b.1 + b.2 := by dsimp only [M]; lia
        exact ⟨by lia, by lia, by lia, by lia⟩, hbVec_sum⟩
      let γs : ∀ s : Fin n, ↥(S s) → ℕ × ℕ := fun s j ↦ β j.1
      have hγs_mem : γs ∈ Fintype.piFinset (F bVec) := Fintype.mem_piFinset.mpr fun s ↦
        Finset.mem_filter.mpr ⟨mem_shiftedBlockTupleSet_iff.mpr
          ⟨fun j ↦ isHigherOrderTuple_iff.mp h3 j.1, by
            dsimp only [bVec]; rw [shiftedSum_apply]
            exact Prod.ext (Finset.sum_coe_sort (S s) (fun j ↦ (((β j).1 : ℤ) - 1)))
              (Finset.sum_coe_sort (S s) (fun j ↦ (((β j).2 : ℤ) - 1)))⟩, by
          rw [← isCompatible_iff.mp hβ_comp s]; congr 1
          exact shiftedSum_congr_tuple fun j hj ↦ dite_eq_left (Finset.mem_union_left _ hj)⟩
      exact ⟨⟨bVec, γs⟩, Finset.mem_sigma.mpr ⟨hbVec_mem, hγs_mem⟩, rfl⟩
    · have hprod_eq : (∏ s : Fin n, ∏ j : ↥(S s), H (p.2 s j)) = hProd H (valOf p.2) := by
        rw [hProd_apply, ← huniv, Finset.prod_biUnion hdisj_S]
        refine Finset.prod_congr rfl fun s _ ↦ ?_
        rw [← Finset.prod_coe_sort (S s)]
        exact Finset.prod_congr rfl fun j _ ↦ (congrArg H (hvalOf_on p.2 s j)).symm
      have hP_eq (s : Fin n) : alphaBlock (T s).1 (T s).2 (extB s (p.2 s)) •
            adHam (muShifted (shiftedSum (extB s (p.2 s)) (S s))) =
          PBlock (T s).1 (T s).2 (valOf p.2) := by
        rw [PBlock_def]
        have hA' := shiftedSum_congr_tuple (K := (T s).1) (β₁ := extB s (p.2 s))
          (β₂ := valOf p.2) fun j hj ↦ by
            dsimp only [extB]; rw [dite_eq_left (Finset.mem_union_left (T s).2 hj)]
            exact (hvalOf_on p.2 s _).symm
        have hS' := shiftedSum_congr_tuple (K := S s) (β₁ := extB s (p.2 s)) (β₂ := valOf p.2)
          fun j hj ↦ by dsimp only [extB]; rw [dite_eq_left hj]; exact (hvalOf_on p.2 s _).symm
        rw [show alphaBlock (T s).1 (T s).2 (extB s (p.2 s)) =
          alphaBlock (T s).1 (T s).2 (valOf p.2) by simp only [alphaBlock_def, hA'], hS']
      dsimp only [termRHS]; rw [PTuple_def, hprod_eq]; congr 1; exact congrArg symmOp (funext hP_eq)

/-- Repaired Step 6 subcomponent `W^b_{n, κ}` with the `(1 / n!)` symmetry factor and
`blockShiftBox (b.1 + b.2).toNat n b`. -/
noncomputable def WSubComponent (H : ℕ × ℕ → ℂ) (b : ℤ × ℤ) (n κ : ℕ) :
    Module.End ℂ (MvPowerSeries (Fin 2) ℂ) :=
  let M : ℕ := (b.1 + b.2).toNat
  let κBox : Finset (Fin n → ℕ) :=
    (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 κ).filter
      fun κVec ↦ ∑ s : Fin n, κVec s = κ
  ((Nat.factorial n : ℂ)⁻¹) •
    ∑ κVec ∈ κBox,
      ∑ bVec ∈ blockShiftBox M n b,
        (∏ s : Fin n, wCoeff H (bVec s) (κVec s)) •
          symmOp fun s : Fin n ↦ adHam (muShifted (bVec s))

/-- Definitional equation for `WSubComponent`. -/
theorem WSubComponent_def (H : ℕ × ℕ → ℂ) (b : ℤ × ℤ) (n κ : ℕ) :
    WSubComponent H b n κ =
      let M : ℕ := (b.1 + b.2).toNat
      let κBox : Finset (Fin n → ℕ) :=
        (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 κ).filter
          fun κVec ↦ ∑ s : Fin n, κVec s = κ
      ((Nat.factorial n : ℂ)⁻¹) •
        ∑ κVec ∈ κBox,
          ∑ bVec ∈ blockShiftBox M n b,
            (∏ s : Fin n, wCoeff H (bVec s) (κVec s)) •
              symmOp fun s : Fin n ↦ adHam (muShifted (bVec s)) := by rfl

private noncomputable def orderedPrepartitionFull (κ n : ℕ) :
    Finset (Fin n → Finset (Fin κ) × Finset (Fin κ)) :=
  Finset.univ.filter fun Q ↦
    (∀ s, (Q s).1.Nonempty) ∧ (∀ s, Disjoint (Q s).1 (Q s).2) ∧
    (∀ s₁ s₂, s₁ ≠ s₂ → Disjoint ((Q s₁).1 ∪ (Q s₁).2) ((Q s₂).1 ∪ (Q s₂).2)) ∧
    (Finset.univ.biUnion fun s ↦ (Q s).1 ∪ (Q s).2).card = κ

private lemma strictMono_perm_eq_id {n : ℕ} (τ : Equiv.Perm (Fin n)) (hτ : StrictMono τ) :
    ∀ s : Fin n, τ s = s := fun s ↦ by
  have him : (Finset.Iio s).image τ = Finset.Iio (τ s) := by
    ext x; simp only [Finset.mem_image, Finset.mem_Iio]
    exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ hτ ha,
      fun hx ↦ ⟨τ.symm x, hτ.lt_iff_lt.mp (by simpa using hx), by simp⟩⟩
  have hc := congrArg Finset.card him
  rw [Finset.card_image_of_injective _ τ.injective, Fin.card_Iio, Fin.card_Iio] at hc
  exact Fin.ext hc.symm

private lemma sum_prepartitionSet_eq_ordered {κ n : ℕ} {α : Type*} [AddCommMonoid α] [Module ℂ α]
    (f : (Fin n → ℕ × ℕ) → α)
    (hf : ∀ (σ : Equiv.Perm (Fin n)) (sz : Fin n → ℕ × ℕ), f (fun s ↦ sz (σ s)) = f sz) :
    ∑ T ∈ prepartitionSet κ n κ, f (fun s ↦ ((T s).1.card, (T s).2.card)) =
      ((n.factorial : ℂ)⁻¹) •
        ∑ Q ∈ orderedPrepartitionFull κ n, f (fun s ↦ ((Q s).1.card, (Q s).2.card)) := by
  have hfact : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← one_smul ℂ (∑ T ∈ prepartitionSet κ n κ, _), ← inv_mul_cancel₀ hfact, ← smul_smul]
  congr 1
  rw [Nat.cast_smul_eq_nsmul, show n.factorial = (Finset.univ : Finset (Equiv.Perm (Fin n))).card
      by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin],
    ← Finset.sum_const, Finset.sum_comm, ← Finset.sum_product']
  refine Finset.sum_bij (fun p _ s ↦ p.1 (p.2 s)) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    (fun Q hQ ↦ ?_) (fun p _ ↦ (hf p.2 fun s ↦ ((p.1 s).1.card, (p.1 s).2.card)).symm)
  · have hT := mem_prepartitionSet_iff.mp (Finset.mem_product.mp hp).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ hT.1 _, fun _ ↦ hT.2.1 _,
      fun _ _ hne ↦ hT.2.2.1 _ _ (p.2.injective.ne hne), ?_⟩
    rw [show (Finset.univ.biUnion fun s : Fin n ↦ (p.1 (p.2 s)).1 ∪ (p.1 (p.2 s)).2) =
        Finset.univ.biUnion fun s : Fin n ↦ (p.1 s).1 ∪ (p.1 s).2 by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨s, h⟩ ↦ ⟨p.2 s, h⟩, fun ⟨s, h⟩ ↦ ⟨p.2.symm s, by simpa using h⟩⟩, hT.2.2.2.1]
  · have hT1 := mem_prepartitionSet_iff.mp (Finset.mem_product.mp hp₁).1
    have hT2 := mem_prepartitionSet_iff.mp (Finset.mem_product.mp hp₂).1
    let τ := p₁.2.symm.trans p₂.2
    have h12 : ∀ s, p₁.1 s = p₂.1 (τ s) := fun s ↦ by simpa [τ] using congrFun heq (p₁.2.symm s)
    have hτ : StrictMono τ := fun s₁ s₂ hlt ↦ by
      have hm1 := hT1.2.2.2.2 s₁ s₂ hlt; rw [h12 s₁, h12 s₂] at hm1
      by_contra hle; rcases lt_or_eq_of_le (not_lt.mp hle) with hgt | hτeq
      · exact absurd (hm1.trans (hT2.2.2.2.2 (τ s₂) (τ s₁) hgt)) (lt_irrefl _)
      · exact absurd (τ.injective hτeq) hlt.ne'
    exact Prod.ext (funext fun s ↦ by rw [h12 s, strictMono_perm_eq_id τ hτ s])
      (Equiv.ext fun s ↦ by simpa [τ] using (strictMono_perm_eq_id τ hτ (p₁.2 s)).symm)
  · have hQ' := (Finset.mem_filter.mp hQ).2
    let m (s : Fin n) : WithTop (Fin κ) := ((Q s).1 ∪ (Q s).2).min
    have hm_inj : Function.Injective m := fun s₁ s₂ heq ↦ by_contra fun hne ↦ by
      obtain ⟨a₁, ha₁⟩ := Finset.min_of_nonempty ((hQ'.1 s₁).mono Finset.subset_union_left)
      obtain ⟨a₂, ha₂⟩ := Finset.min_of_nonempty ((hQ'.1 s₂).mono Finset.subset_union_left)
      exact Finset.disjoint_left.mp (hQ'.2.2.1 s₁ s₂ hne) (Finset.mem_of_min ha₁)
        ((WithTop.coe_injective (ha₁.symm.trans (heq.trans ha₂))) ▸ Finset.mem_of_min ha₂)
    let S := Finset.univ.image m
    have hcard : S.card = n := by
      rw [Finset.card_image_of_injective _ hm_inj, Finset.card_univ, Fintype.card_fin]
    let emb := S.orderEmbOfFin hcard
    have hex (i : Fin n) : ∃ s : Fin n, m s = emb i := by
      obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem hcard i); exact ⟨s, hs⟩
    let π := Equiv.ofBijective (fun i ↦ Classical.choose (hex i))
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i₁ i₂ h ↦ emb.injective
        ((Classical.choose_spec (hex i₁)).symm.trans
          (congrArg m h |>.trans (Classical.choose_spec (hex i₂)))), rfl⟩)
    let T := fun i ↦ Q (π i)
    have hT : T ∈ prepartitionSet κ n κ := mem_prepartitionSet_iff.mpr
      ⟨fun _ ↦ hQ'.1 _, fun _ ↦ hQ'.2.1 _, fun _ _ hne ↦ hQ'.2.2.1 _ _ (π.injective.ne hne),
        by rw [show (Finset.univ.biUnion fun i : Fin n ↦ (T i).1 ∪ (T i).2) =
            Finset.univ.biUnion fun s : Fin n ↦ (Q s).1 ∪ (Q s).2 by
          ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, h⟩ ↦ ⟨π i, h⟩, fun ⟨s, h⟩ ↦ ⟨π.symm s, by simpa [T] using h⟩⟩,
          hQ'.2.2.2],
        fun i₁ i₂ hlt ↦ by
          change m (π i₁) < m (π i₂); dsimp only [π, Equiv.coe_ofBijective]
          rw [Classical.choose_spec (hex i₁), Classical.choose_spec (hex i₂)]
          exact emb.strictMono hlt⟩
    exact ⟨(T, π.symm), Finset.mem_product.mpr ⟨hT, Finset.mem_univ _⟩, funext fun s ↦ by simp [T]⟩

private lemma card_orderedPrepartition_fiber {κ n : ℕ} (κ'Vec κ''Vec : Fin n → ℕ)
    (h1 : ∀ s, 1 ≤ κ'Vec s) (hsum : ∑ s : Fin n, (κ'Vec s + κ''Vec s) = κ) :
    ((orderedPrepartitionFull κ n).filter
        (fun Q ↦ (fun s ↦ ((Q s).1.card, (Q s).2.card)) = fun s ↦ (κ'Vec s, κ''Vec s))).card *
        (∏ s : Fin n, (κ'Vec s).factorial * (κ''Vec s).factorial) = κ.factorial := by
  let S := (orderedPrepartitionFull κ n).filter
    fun Q ↦ (fun s ↦ ((Q s).1.card, (Q s).2.card)) = fun s ↦ (κ'Vec s, κ''Vec s)
  let I := Σ s : Fin n, Fin (κ'Vec s) ⊕ Fin (κ''Vec s)
  have hI : Fintype.card I = κ := by
    simp only [I, Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin, hsum]
  let e : I ≃ Fin κ := Fintype.equivFinOfCardEq hI
  let toQ : Equiv.Perm (Fin κ) → (Fin n → Finset (Fin κ) × Finset (Fin κ)) := fun τ s ↦
    (Finset.univ.image (fun i : Fin (κ'Vec s) ↦ τ (e ⟨s, Sum.inl i⟩)),
     Finset.univ.image (fun j : Fin (κ''Vec s) ↦ τ (e ⟨s, Sum.inr j⟩)))
  have htoQ_mem (τ : Equiv.Perm (Fin κ)) : toQ τ ∈ S := by
    have hφ : Function.Injective (fun q : I ↦ τ (e q)) := τ.injective.comp e.injective
    have hc1 (s) : (toQ τ s).1.card = κ'Vec s := by
      rw [Finset.card_image_of_injective _ fun _ _ h ↦
        Sum.inl.inj (eq_of_heq (Sigma.ext_iff.mp (hφ h)).2), Finset.card_univ, Fintype.card_fin]
    have hc2 (s) : (toQ τ s).2.card = κ''Vec s := by
      rw [Finset.card_image_of_injective _ fun _ _ h ↦
        Sum.inr.inj (eq_of_heq (Sigma.ext_iff.mp (hφ h)).2), Finset.card_univ, Fintype.card_fin]
    have hdisj (s) : Disjoint (toQ τ s).1 (toQ τ s).2 := Finset.disjoint_left.mpr fun _ h1' h2' ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1'; obtain ⟨_, _, hj⟩ := Finset.mem_image.mp h2'
      cases eq_of_heq (Sigma.ext_iff.mp (hφ hj)).2
    have hdisj2 (s₁ s₂ : Fin n) (hne : s₁ ≠ s₂) :
        Disjoint ((toQ τ s₁).1 ∪ (toQ τ s₁).2) ((toQ τ s₂).1 ∪ (toQ τ s₂).2) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        have hm (s) (hx : x ∈ (toQ τ s).1 ∪ (toQ τ s).2) :
            ∃ t : Fin (κ'Vec s) ⊕ Fin (κ''Vec s), τ (e ⟨s, t⟩) = x := by
          rcases Finset.mem_union.mp hx with h | h <;> obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
          exacts [⟨Sum.inl i, rfl⟩, ⟨Sum.inr i, rfl⟩]
        obtain ⟨t₁, ht₁⟩ := hm s₁ hx1; obtain ⟨t₂, ht₂⟩ := hm s₂ hx2
        exact hne (congrArg Sigma.fst (hφ (ht₁.trans ht₂.symm)))
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun s ↦ Finset.card_pos.mp (by rw [hc1 s]; exact h1 s), hdisj, hdisj2, ?_⟩,
      funext fun s ↦ Prod.ext (hc1 s) (hc2 s)⟩
    rw [Finset.card_biUnion fun s₁ _ s₂ _ hne ↦ hdisj2 s₁ s₂ hne]
    simp only [Finset.card_union_of_disjoint (hdisj _), hc1, hc2, hsum]
  let P := Σ Q : ↥S, ∀ s : Fin n, (Fin (κ'Vec s) ≃ ↥(Q.1 s).1) × (Fin (κ''Vec s) ≃ ↥(Q.1 s).2)
  let toF (p : P) (q : I) : Fin κ := match q.2 with
    | Sum.inl i => ((p.2 q.1).1 i).1 | Sum.inr j => ((p.2 q.1).2 j).1
  have htoF_inj (p : P) : Function.Injective (toF p) := by
    have hQ' := (Finset.mem_filter.mp (Finset.mem_filter.mp p.1.2).1).2
    rintro ⟨s₁, t₁⟩ ⟨s₂, t₂⟩ heq
    rcases eq_or_ne s₁ s₂ with rfl | hne
    · rcases t₁ with i₁ | j₁ <;> rcases t₂ with i₂ | j₂
      · exact Sigma.ext rfl (heq_of_eq (congrArg Sum.inl ((p.2 s₁).1.injective (Subtype.ext heq))))
      · exact absurd (by
            change toF p ⟨s₁, Sum.inl i₁⟩ ∈ (p.1.1 s₁).2; rw [heq]; exact ((p.2 s₁).2 j₂).2)
          (Finset.disjoint_left.mp (hQ'.2.1 s₁) ((p.2 s₁).1 i₁).2)
      · exact absurd (by
            change toF p ⟨s₁, Sum.inl i₂⟩ ∈ (p.1.1 s₁).2; rw [← heq]; exact ((p.2 s₁).2 j₁).2)
          (Finset.disjoint_left.mp (hQ'.2.1 s₁) ((p.2 s₁).1 i₂).2)
      · exact Sigma.ext rfl (heq_of_eq (congrArg Sum.inr ((p.2 s₁).2.injective (Subtype.ext heq))))
    · have hm (s) (t : Fin (κ'Vec s) ⊕ Fin (κ''Vec s)) :
          toF p ⟨s, t⟩ ∈ (p.1.1 s).1 ∪ (p.1.1 s).2 := by
        rcases t with i | j
        · exact Finset.mem_union_left _ ((p.2 s).1 i).2
        · exact Finset.mem_union_right _ ((p.2 s).2 j).2
      exact absurd (heq ▸ hm s₂ t₂) (Finset.disjoint_left.mp (hQ'.2.2.1 s₁ s₂ hne) (hm s₁ t₁))
  let toPerm (p : P) : Equiv.Perm (Fin κ) := e.symm.trans (Equiv.ofBijective (toF p)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨htoF_inj p, by simp [hI]⟩))
  have hbij : Function.Bijective toPerm := by
    refine ⟨fun ⟨Q₁, g₁⟩ ⟨Q₂, g₂⟩ heq ↦ ?_, fun τ ↦ ?_⟩
    · have hfeq : ∀ q : I, toF ⟨Q₁, g₁⟩ q = toF ⟨Q₂, g₂⟩ q := fun q ↦ by
        simpa [toPerm, Equiv.trans_apply] using DFunLike.congr_fun heq (e q)
      have h1e (s) (i) : ((g₁ s).1 i).1 = ((g₂ s).1 i).1 := hfeq ⟨s, Sum.inl i⟩
      have h2e (s) (j) : ((g₁ s).2 j).1 = ((g₂ s).2 j).1 := hfeq ⟨s, Sum.inr j⟩
      have hQeq : Q₁ = Q₂ := Subtype.ext (funext fun s ↦ Prod.ext
        (Finset.ext fun x ↦ ⟨fun hx ↦ by
            have hx' : ((g₁ s).1 ((g₁ s).1.symm ⟨x, hx⟩)).1 = x :=
              congrArg Subtype.val ((g₁ s).1.apply_symm_apply ⟨x, hx⟩)
            rw [← hx', h1e]; exact ((g₂ s).1 _).2,
          fun hx ↦ by
            have hx' : ((g₂ s).1 ((g₂ s).1.symm ⟨x, hx⟩)).1 = x :=
              congrArg Subtype.val ((g₂ s).1.apply_symm_apply ⟨x, hx⟩)
            rw [← hx', ← h1e]; exact ((g₁ s).1 _).2⟩)
        (Finset.ext fun x ↦ ⟨fun hx ↦ by
            have hx' : ((g₁ s).2 ((g₁ s).2.symm ⟨x, hx⟩)).1 = x :=
              congrArg Subtype.val ((g₁ s).2.apply_symm_apply ⟨x, hx⟩)
            rw [← hx', h2e]; exact ((g₂ s).2 _).2,
          fun hx ↦ by
            have hx' : ((g₂ s).2 ((g₂ s).2.symm ⟨x, hx⟩)).1 = x :=
              congrArg Subtype.val ((g₂ s).2.apply_symm_apply ⟨x, hx⟩)
            rw [← hx', ← h2e]; exact ((g₁ s).2 _).2⟩))
      subst hQeq; congr 1; funext s; ext1 <;> [apply Equiv.ext; apply Equiv.ext] <;>
        intro i <;> apply Subtype.ext
      · exact h1e s i
      · exact h2e s i
    · have hQ := (Finset.mem_filter.mp (htoQ_mem τ)).2
      have hcard1 (s) : (toQ τ s).1.card = κ'Vec s := congrArg Prod.fst (congrFun hQ s)
      have hcard2 (s) : (toQ τ s).2.card = κ''Vec s := congrArg Prod.snd (congrFun hQ s)
      let g : ∀ s : Fin n,
          (Fin (κ'Vec s) ≃ ↥(toQ τ s).1) × (Fin (κ''Vec s) ≃ ↥(toQ τ s).2) := fun s ↦
        (Equiv.ofBijective (fun i ↦ ⟨τ (e ⟨s, Sum.inl i⟩), by
            change τ (e ⟨s, Sum.inl i⟩) ∈ Finset.univ.image _
            exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h ↦ Sum.inl.inj
            (eq_of_heq (Sigma.ext_iff.mp
              (e.injective (τ.injective (congrArg Subtype.val h)))).2), by simp [hcard1 s]⟩),
         Equiv.ofBijective (fun j ↦ ⟨τ (e ⟨s, Sum.inr j⟩), by
            change τ (e ⟨s, Sum.inr j⟩) ∈ Finset.univ.image _
            exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h ↦ Sum.inr.inj
            (eq_of_heq (Sigma.ext_iff.mp
              (e.injective (τ.injective (congrArg Subtype.val h)))).2), by simp [hcard2 s]⟩))
      refine ⟨⟨⟨toQ τ, htoQ_mem τ⟩, g⟩, Equiv.Perm.ext fun x ↦ ?_⟩
      obtain ⟨⟨s, t⟩, rfl⟩ := e.surjective x
      rcases t with i | j <;> simp [toPerm, toF, g]
  have hcardQ (Q : ↥S) :
      Fintype.card (∀ s : Fin n,
        (Fin (κ'Vec s) ≃ ↥(Q.1 s).1) × (Fin (κ''Vec s) ≃ ↥(Q.1 s).2)) =
      ∏ s : Fin n, (κ'Vec s).factorial * (κ''Vec s).factorial := by
    have hQ := (Finset.mem_filter.mp Q.2).2
    rw [Fintype.card_pi]; refine Finset.prod_congr rfl fun s _ ↦ ?_; rw [Fintype.card_prod]
    have e1 : (Fin (κ'Vec s) ≃ ↥(Q.1 s).1) ≃ Equiv.Perm (Fin (κ'Vec s)) :=
      Equiv.equivCongr (Equiv.refl _) (Fintype.equivFinOfCardEq
        (by rw [Fintype.card_coe]; exact congrArg Prod.fst (congrFun hQ s)))
    have e2 : (Fin (κ''Vec s) ≃ ↥(Q.1 s).2) ≃ Equiv.Perm (Fin (κ''Vec s)) :=
      Equiv.equivCongr (Equiv.refl _) (Fintype.equivFinOfCardEq
        (by rw [Fintype.card_coe]; exact congrArg Prod.snd (congrFun hQ s)))
    rw [Fintype.card_congr e1, Fintype.card_congr e2, Fintype.card_perm, Fintype.card_perm,
      Fintype.card_fin, Fintype.card_fin]
  have hP_card :
      Fintype.card P = S.card * ∏ s : Fin n, (κ'Vec s).factorial * (κ''Vec s).factorial := by
    rw [Fintype.card_sigma, Finset.sum_congr rfl fun Q _ ↦ hcardQ Q, Finset.sum_const,
      smul_eq_mul, Finset.card_univ, Fintype.card_coe]
  simpa [hP_card, Fintype.card_perm, Fintype.card_fin] using Fintype.card_of_bijective hbij

/-- **Repaired Step 6 (`Wbnkappa`, `(2.15)`–`(2.16)`).** `WComponent H b` expands over
`1 ≤ n ≤ κ ≤ (b.1 + b.2).toNat` into `WSubComponent H b n κ` for every `b : ℤ × ℤ`. -/
theorem WComponent_eq_sum_WSubComponent (H : ℕ × ℕ → ℂ) (b : ℤ × ℤ) :
    WComponent H b =
      ∑ n ∈ Finset.Icc 1 (b.1 + b.2).toNat,
        ∑ κ ∈ Finset.Icc n (b.1 + b.2).toNat, WSubComponent H b n κ := by
  let M : ℕ := (b.1 + b.2).toNat
  rw [WComponent_eq_sum_prepartition_blocks]
  have hswap :
      (∑ k ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 k,
        ∑ T ∈ prepartitionSet k n k,
          ((∏ s : Fin n, ((T s).1.card + (T s).2.card).factorial : ℂ) / (k.factorial : ℂ)) •
            ∑ bVec ∈ blockShiftBox M n b, symmOp fun s ↦ WBlock H (bVec s) (T s).1 (T s).2) =
      ∑ n ∈ Finset.Icc 1 M, ∑ κ ∈ Finset.Icc n M,
        ∑ T ∈ prepartitionSet κ n κ,
          ((∏ s : Fin n, ((T s).1.card + (T s).2.card).factorial : ℂ) / (κ.factorial : ℂ)) •
            ∑ bVec ∈ blockShiftBox M n b, symmOp fun s ↦ WBlock H (bVec s) (T s).1 (T s).2 := by
    rw [Finset.sum_sigma', eq_comm, Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
      (fun p hp ↦ by
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
        exact ⟨⟨by lia, by lia⟩, ⟨by lia, by lia⟩⟩)
      (fun _ _ _ _ h ↦ Sigma.ext (congrArg Sigma.snd h) (heq_of_eq (congrArg Sigma.fst h)))
      (fun p hp ↦ ⟨⟨p.2, p.1⟩, by
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
        exact ⟨⟨by lia, by lia⟩, ⟨by lia, by lia⟩⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hswap]; refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun κ _ ↦ ?_
  have hW_inner : ∀ T ∈ prepartitionSet κ n κ,
      ∑ bVec ∈ blockShiftBox M n b, symmOp (fun s ↦ WBlock H (bVec s) (T s).1 (T s).2) =
        ∑ bVec ∈ blockShiftBox M n b,
          (∏ s : Fin n, wCoeffPair H (bVec s) (T s).1.card (T s).2.card) •
            symmOp fun s : Fin n ↦ adHam (muShifted (bVec s)) := fun T hT ↦
    Finset.sum_congr rfl fun bVec _ ↦ by
      have hTm := mem_prepartitionSet_iff.mp hT
      have hblk : (fun s : Fin n ↦ WBlock H (bVec s) (T s).1 (T s).2) = fun s ↦
          wCoeffPair H (bVec s) (T s).1.card (T s).2.card • adHam (muShifted (bVec s)) :=
        funext fun s ↦ WBlock_eq_wCoeffPair_smul H (bVec s) (hTm.2.1 s) (hTm.1 s)
      rw [hblk, symmOp_smul]
  rw [Finset.sum_congr rfl (fun T hT ↦ by rw [hW_inner T hT]),
    sum_prepartitionSet_eq_ordered (fun sz : Fin n → ℕ × ℕ ↦
    ((∏ s : Fin n, ((sz s).1 + (sz s).2).factorial : ℂ) / (κ.factorial : ℂ)) •
      ∑ bVec ∈ blockShiftBox M n b, (∏ s : Fin n, wCoeffPair H (bVec s) (sz s).1 (sz s).2) •
        symmOp fun s : Fin n ↦ adHam (muShifted (bVec s))) (fun σ sz ↦ by
    dsimp only; congr 1
    · congr 1; exact_mod_cast Fintype.prod_equiv σ _
        (fun s ↦ ((sz s).1 + (sz s).2).factorial) fun _ ↦ rfl
    · refine Finset.sum_bij (fun bVec _ s ↦ bVec (σ.symm s))
        (fun _ hb ↦ blockShiftBox_perm_mem hb σ.symm)
        (fun _ _ _ _ h ↦ funext fun s ↦ by simpa using congrFun h (σ s))
        (fun bVec hb ↦ ⟨fun s ↦ bVec (σ s), blockShiftBox_perm_mem hb σ,
          funext fun s ↦ by simp⟩) fun bVec _ ↦ congrArg₂ (· • ·)
        (Fintype.prod_equiv σ
          (fun s ↦ wCoeffPair H (bVec s) (sz (σ s)).1 (sz (σ s)).2)
          (fun s ↦ wCoeffPair H (bVec (σ.symm s)) (sz s).1 (sz s).2) fun _ ↦ by simp)
        (symmOp_comp_perm σ.symm (fun s ↦ adHam (muShifted (bVec s)))).symm)]
  rw [WSubComponent_def]; dsimp only; congr 1
  simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]; symm; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun bVec _ ↦ ?_
  rw [← Finset.sum_smul]; symm; rw [← Finset.sum_smul]; congr 1
  let κBox : Finset (Fin n → ℕ) :=
    (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 κ).filter fun κVec ↦ ∑ s : Fin n, κVec s = κ
  let pairBox : Finset (Σ κVec : Fin n → ℕ, Fin n → ℕ) :=
    κBox.sigma fun κVec ↦ Fintype.piFinset fun s : Fin n ↦ Finset.Icc 1 (κVec s)
  have hRHS_pair :
      (∑ κVec ∈ κBox, ∏ s : Fin n, wCoeff H (bVec s) (κVec s)) =
        ∑ p ∈ pairBox, ∏ s : Fin n,
          ((p.1 s).choose (p.2 s) : ℂ) * wCoeffPair H (bVec s) (p.2 s) (p.1 s - p.2 s) := by
    simp_rw [wCoeff_eq_sum_Icc, Finset.prod_univ_sum]
    exact Finset.sum_sigma' κBox (fun κVec ↦ Fintype.piFinset fun s : Fin n ↦ Finset.Icc 1 (κVec s))
      fun κVec κ'Vec ↦ ∏ s : Fin n,
        ((κVec s).choose (κ'Vec s) : ℂ) * wCoeffPair H (bVec s) (κ'Vec s) (κVec s - κ'Vec s)
  rw [hRHS_pair]
  let proj : (Fin n → Finset (Fin κ) × Finset (Fin κ)) → Σ κVec : Fin n → ℕ, Fin n → ℕ :=
    fun Q ↦ ⟨fun s ↦ (Q s).1.card + (Q s).2.card, fun s ↦ (Q s).1.card⟩
  have hproj_mem : ∀ Q ∈ orderedPrepartitionFull κ n, proj Q ∈ pairBox := fun Q hQ ↦ by
    have hQ' := (Finset.mem_filter.mp hQ).2
    have htot : ∑ s : Fin n, ((Q s).1.card + (Q s).2.card) = κ := by
      trans (Finset.univ.biUnion fun s : Fin n ↦ (Q s).1 ∪ (Q s).2).card
      · rw [Finset.card_biUnion fun s₁ _ s₂ _ hne ↦ hQ'.2.2.1 s₁ s₂ hne]
        exact (Finset.sum_congr rfl fun s _ ↦ Finset.card_union_of_disjoint (hQ'.2.1 s)).symm
      · exact hQ'.2.2.2
    have hle (s) : (Q s).1.card + (Q s).2.card ≤ κ := le_trans (Finset.single_le_sum
      (f := fun t ↦ (Q t).1.card + (Q t).2.card) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s))
      htot.le
    exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun s ↦
      Finset.mem_Icc.mpr ⟨le_trans (hQ'.1 s).card_pos (Nat.le_add_right _ _), hle s⟩, htot⟩,
      Fintype.mem_piFinset.mpr fun s ↦ Finset.mem_Icc.mpr
        ⟨(hQ'.1 s).card_pos, Nat.le_add_right _ _⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to hproj_mem]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
  have hp1m := Finset.mem_filter.mp hp1; have hp2m := Fintype.mem_piFinset.mp hp2
  have hfilt_eq : (orderedPrepartitionFull κ n).filter (fun Q ↦ proj Q = p) =
      (orderedPrepartitionFull κ n).filter
        (fun Q ↦ (fun s ↦ ((Q s).1.card, (Q s).2.card)) = fun s ↦ (p.2 s, p.1 s - p.2 s)) := by
    ext Q; simp only [Finset.mem_filter, proj, Sigma.ext_iff, heq_iff_eq]
    exact ⟨fun ⟨hQ, hse, h1e⟩ ↦ ⟨hQ, funext fun s ↦ Prod.ext (congrFun h1e s)
        (by have := congrFun hse s; have := congrFun h1e s; lia)⟩,
      fun ⟨hQ, hpr⟩ ↦ ⟨hQ, funext fun s ↦ by
        have := congrArg Prod.fst (congrFun hpr s); have := congrArg Prod.snd (congrFun hpr s)
        have := (Finset.mem_Icc.mp (hp2m s)).2; lia,
        funext fun s ↦ congrArg Prod.fst (congrFun hpr s)⟩⟩
  have hcongr : ∀ Q ∈ (orderedPrepartitionFull κ n).filter
      (fun Q ↦ (fun s ↦ ((Q s).1.card, (Q s).2.card)) = fun s ↦ (p.2 s, p.1 s - p.2 s)),
      ((∏ s : Fin n, ((Q s).1.card + (Q s).2.card).factorial : ℂ) / (κ.factorial : ℂ)) *
        (∏ s : Fin n, wCoeffPair H (bVec s) (Q s).1.card (Q s).2.card) =
      ((∏ s : Fin n, (p.1 s).factorial : ℂ) / (κ.factorial : ℂ)) *
        (∏ s : Fin n, wCoeffPair H (bVec s) (p.2 s) (p.1 s - p.2 s)) := fun Q hQ ↦ by
    have hsz := (Finset.mem_filter.mp hQ).2
    have h1s (s) : (Q s).1.card = p.2 s := congrArg Prod.fst (congrFun hsz s)
    have h2s (s) : (Q s).2.card = p.1 s - p.2 s := congrArg Prod.snd (congrFun hsz s)
    have hsum_s (s) : (Q s).1.card + (Q s).2.card = p.1 s := by
      have := (Finset.mem_Icc.mp (hp2m s)).2; rw [h1s s, h2s s]; lia
    exact congrArg₂ (· * ·)
      (congrArg (· / _) (by exact_mod_cast Finset.prod_congr rfl fun s _ ↦ by rw [hsum_s s]))
      (Finset.prod_congr rfl fun s _ ↦ by rw [h1s s, h2s s])
  rw [hfilt_eq, Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hfib : (((orderedPrepartitionFull κ n).filter (fun Q ↦
      (fun s ↦ ((Q s).1.card, (Q s).2.card)) = fun s ↦ (p.2 s, p.1 s - p.2 s))).card : ℂ) *
      (∏ s : Fin n, ((p.2 s).factorial : ℂ) * ((p.1 s - p.2 s).factorial : ℂ)) =
      (κ.factorial : ℂ) := by
    exact_mod_cast card_orderedPrepartition_fiber p.2 (fun s ↦ p.1 s - p.2 s)
      (fun s ↦ (Finset.mem_Icc.mp (hp2m s)).1)
      ((Finset.sum_congr rfl fun s _ ↦ by
        have := (Finset.mem_Icc.mp (hp2m s)).2; lia).trans hp1m.2)
  have hκ_nz : (κ.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hden_nz : (∏ s : Fin n, ((p.2 s).factorial : ℂ) * ((p.1 s - p.2 s).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun s _ ↦ mul_ne_zero
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hch_prod : (∏ s : Fin n, ((p.1 s).choose (p.2 s) : ℂ)) =
      (∏ s : Fin n, ((p.1 s).factorial : ℂ)) /
        (∏ s : Fin n, ((p.2 s).factorial : ℂ) * ((p.1 s - p.2 s).factorial : ℂ)) := by
    rw [eq_div_iff hden_nz, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun s _ ↦ by
      rw [← mul_assoc]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial
        (Finset.mem_Icc.mp (hp2m s)).2
  have hLHS_coeff :
      (((orderedPrepartitionFull κ n).filter (fun Q ↦
          (fun s ↦ ((Q s).1.card, (Q s).2.card)) = fun s ↦ (p.2 s, p.1 s - p.2 s))).card : ℂ) *
        ((∏ s : Fin n, ((p.1 s).factorial : ℂ)) / (κ.factorial : ℂ)) =
      (∏ s : Fin n, ((p.1 s).factorial : ℂ)) /
        (∏ s : Fin n, ((p.2 s).factorial : ℂ) * ((p.1 s - p.2 s).factorial : ℂ)) := by
    field_simp [hκ_nz, hden_nz]; rw [← hfib]; ring
  rw [Finset.prod_mul_distrib, hch_prod, ← mul_assoc, hLHS_coeff]

/-! ### 3. Step 7: Resummation `∑_κ W^b_{n, κ}` via `pCoeff` and `sigmaHat` -/

private lemma sum_shiftedTupleSet_hProd (H : ℕ × ℕ → ℂ) (u : ℤ × ℤ) (κ : ℕ) :
    ∑ β ∈ shiftedTupleSet u κ, hProd H β = ((2 * Real.pi : ℝ) : ℂ) ^ κ * sigmaHat H u κ := by
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  cases κ with
  | zero =>
    rw [pow_zero, one_mul, sigmaHat_def]; simp only [↓reduceIte]
    by_cases hu : u = (0, 0)
    · subst hu
      have hset : shiftedTupleSet (0, 0) 0 = {Fin.elim0} := by
        ext β; simp only [mem_shiftedTupleSet_iff, isHigherOrderTuple_iff,
          shiftedTotal_apply, Fin.sum_univ_zero, Finset.mem_singleton]
        exact ⟨fun _ ↦ funext fun j ↦ j.elim0, fun _ ↦ ⟨fun j ↦ j.elim0, by simp⟩⟩
      rw [hset, Finset.sum_singleton, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hProd_apply,
        Fin.prod_univ_zero]
    · have hset : shiftedTupleSet u 0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun β hβ ↦
        hu ((mem_shiftedTupleSet_iff.mp hβ).2.symm.trans (by simp))
      rw [hset, Finset.sum_empty, ite_eq_right_iff.mpr fun h ↦ absurd h hu]
  | succ κ =>
    rw [sigmaHat_of_ne_zero H u (Nat.succ_ne_zero κ), ← mul_assoc, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero _ hpi), one_mul]

private lemma sigmaHat_ne_zero_le {H : ℕ × ℕ → ℂ} {u : ℤ × ℤ} {m : ℕ}
    (h : sigmaHat H u m ≠ 0) : (m : ℤ) ≤ u.1 + u.2 := by
  cases m with
  | zero =>
    by_contra hlt; have hu : u ≠ (0, 0) := fun heq ↦ by subst heq; simp at hlt
    rw [sigmaHat_zero_of_ne H hu] at h; exact h rfl
  | succ m =>
    rw [sigmaHat_of_ne_zero H u (Nat.succ_ne_zero m), mul_ne_zero_iff] at h
    have hne : shiftedTupleSet u (m + 1) ≠ ∅ := fun he ↦ h.2 (by rw [he, Finset.sum_empty])
    obtain ⟨β, hβ⟩ := Finset.nonempty_of_ne_empty hne
    obtain ⟨h3, htot⟩ := mem_shiftedTupleSet_iff.mp hβ
    have hsum : (3 * ((m : ℤ) + 1)) ≤
        ∑ j : Fin (m + 1), (((β j).1 : ℤ) + ((β j).2 : ℤ)) := by
      calc
        (3 * ((m : ℤ) + 1)) = ∑ _j : Fin (m + 1), (3 : ℤ) := by simp; ring
        _ ≤ ∑ j : Fin (m + 1), (((β j).1 : ℤ) + ((β j).2 : ℤ)) :=
          Finset.sum_le_sum fun j _ ↦ by have := isHigherOrderTuple_iff.mp h3 j; lia
    have h1 := congrArg Prod.fst htot; have h2 := congrArg Prod.snd htot
    simp only [shiftedTotal_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at h1 h2
    rw [Finset.sum_add_distrib] at hsum; push_cast at h1 h2; lia

private lemma shiftedSum_firstBlockFin {κ' κ'' : ℕ} (β : Fin (κ' + κ'') → ℕ × ℕ) :
    shiftedSum β (firstBlockFin κ' κ'') = shiftedTotal fun i : Fin κ' ↦ β (Fin.castAdd κ'' i) := by
  have h1 : firstBlockFin κ' κ'' = Finset.univ.image (Fin.castAdd κ'') := by
    ext j; simp only [mem_firstBlockFin_iff, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
  simp only [shiftedSum_apply, shiftedTotal_apply, h1]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castAdd_injective κ' κ'' h),
    Finset.sum_image (fun _ _ _ _ h ↦ Fin.castAdd_injective κ' κ'' h)]

/-- Explicit factorization of `wCoeffPair H b κ' κ''` into diagonal `sigmaHat H (d, d) κ'`
and shifted remainder `sigmaHat H (b - ((d : ℤ), (d : ℤ))) κ''`. -/
theorem wCoeffPair_eq_sum (H : ℕ × ℕ → ℂ) (b : ℤ × ℤ) (κ' κ'' : ℕ) :
    wCoeffPair H b κ' κ'' =
      ((Nat.factorial (κ' + κ'') : ℂ)⁻¹) *
        ∑ d ∈ Finset.Icc 1 ((b.1 + b.2).toNat / 2),
          ((2 * Real.pi : ℝ) : ℂ) * (-1 : ℂ) ^ (κ' - 1) *
            (Nat.descFactorial (d + κ') (κ' + κ'' - 1) : ℂ) *
            sigmaHat H ((d : ℤ), (d : ℤ)) κ' * sigmaHat H (b - ((d : ℤ), (d : ℤ))) κ'' := by
  rcases Nat.eq_zero_or_pos κ' with rfl | hκ'
  · rw [wCoeffPair_zero_left]; symm
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun d hd ↦ ?_)
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [sigmaHat_zero_of_ne H (by intro h; have := congrArg Prod.fst h; simp at this; lia),
      mul_zero, zero_mul]
  rw [wCoeffPair_of_ne_zero H b hκ'.ne' κ'']; congr 1
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  let S_d : Finset ℕ := Finset.Icc 1 ((b.1 + b.2).toNat / 2)
  have hRHS_d (d : ℕ) :
      ((2 * Real.pi : ℝ) : ℂ) * (-1 : ℂ) ^ (κ' - 1) *
          (Nat.descFactorial (d + κ') (κ' + κ'' - 1) : ℂ) *
          sigmaHat H ((d : ℤ), (d : ℤ)) κ' * sigmaHat H (b - ((d : ℤ), (d : ℤ))) κ'' =
        ∑ β₁ ∈ shiftedTupleSet ((d : ℤ), (d : ℤ)) κ',
          ∑ β₂ ∈ shiftedTupleSet (b - ((d : ℤ), (d : ℤ))) κ'',
            (hProd H β₁ * hProd H β₂) *
              (((-1 : ℂ) ^ (κ' - 1)) * (Nat.descFactorial (d + κ') (κ' + κ'' - 1) : ℂ) /
                (((2 * Real.pi : ℝ) : ℂ) ^ (κ' + κ'' - 1))) := by
    symm; simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [← Finset.sum_mul, sum_shiftedTupleSet_hProd, sum_shiftedTupleSet_hProd]
    have hpow : ((2 * Real.pi : ℝ) : ℂ) ^ κ' * ((2 * Real.pi : ℝ) : ℂ) ^ κ'' =
        ((2 * Real.pi : ℝ) : ℂ) ^ (κ' + κ'' - 1) * ((2 * Real.pi : ℝ) : ℂ) := by
      rw [← pow_add, ← pow_succ, show κ' + κ'' - 1 + 1 = κ' + κ'' by lia]
    field_simp [hpi, pow_ne_zero (κ' + κ'' - 1) hpi]
    linear_combination (sigmaHat H ((d : ℤ), (d : ℤ)) κ' *
      sigmaHat H (b - ((d : ℤ), (d : ℤ))) κ'' *
      ((d + κ').descFactorial (κ' + κ'' - 1) : ℂ)) * hpow
  simp_rw [hRHS_d, ← Finset.sum_product']; rw [Finset.sum_sigma']
  have hA1 : (firstBlockFin κ' κ'').Nonempty := ⟨⟨0, by lia⟩, mem_firstBlockFin_iff.mpr hκ'⟩
  refine Finset.sum_bij
    (fun β _ ↦ ⟨(shiftedSum β (firstBlockFin κ' κ'')).1.toNat,
      (fun i ↦ β (Fin.castAdd κ'' i), fun j ↦ β (Fin.natAdd κ' j))⟩)
    (fun β hβ ↦ ?_) (fun β₁ _ β₂ _ heq ↦ ?_) (fun p hp ↦ ?_) (fun β hβ ↦ ?_)
  · obtain ⟨hβ_mem, hres⟩ := Finset.mem_filter.mp hβ
    obtain ⟨h3, htot⟩ := mem_shiftedTupleSet_iff.mp hβ_mem
    obtain ⟨d, ⟨hd1, hdiag⟩, _⟩ := (existsUnique_shiftedSum_eq_diag h3 hA1).mp hres
    have hd_eq : (shiftedSum β (firstBlockFin κ' κ'')).1.toNat = d := by
      have := congrArg Prod.fst hdiag; lia
    let β₁ : Fin κ' → ℕ × ℕ := fun i ↦ β (Fin.castAdd κ'' i)
    let β₂ : Fin κ'' → ℕ × ℕ := fun j ↦ β (Fin.natAdd κ' j)
    have h3_1 : IsHigherOrderTuple β₁ := isHigherOrderTuple_iff.mpr fun i ↦
      isHigherOrderTuple_iff.mp h3 _
    have h3_2 : IsHigherOrderTuple β₂ := isHigherOrderTuple_iff.mpr fun j ↦
      isHigherOrderTuple_iff.mp h3 _
    have htot1 : shiftedTotal β₁ = ((d : ℤ), (d : ℤ)) := by
      rw [← shiftedSum_firstBlockFin, hdiag]
    have hsum12 : shiftedTotal β = shiftedTotal β₁ + shiftedTotal β₂ := by
      simp only [shiftedTotal_apply, Fin.sum_univ_add]; rfl
    have htot2 : shiftedTotal β₂ = b - ((d : ℤ), (d : ℤ)) := by
      rw [← htot, hsum12, htot1]; ext <;> simp
    have h2_nn : (0 : ℤ) ≤ (shiftedTotal β₂).1 + (shiftedTotal β₂).2 := by
      simp only [shiftedTotal_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_nonneg fun j _ ↦ by have := isHigherOrderTuple_iff.mp h3_2 j; lia
    have h12_sum : (shiftedTotal β₂).1 + (shiftedTotal β₂).2 = b.1 + b.2 - 2 * (d : ℤ) := by
      rw [htot2]; simp; ring
    exact Finset.mem_sigma.mpr ⟨hd_eq ▸ Finset.mem_Icc.mpr ⟨hd1, by lia⟩, Finset.mem_product.mpr
      ⟨mem_shiftedTupleSet_iff.mpr ⟨h3_1, hd_eq ▸ htot1⟩,
       mem_shiftedTupleSet_iff.mpr ⟨h3_2, hd_eq ▸ htot2⟩⟩⟩
  · have hpair := eq_of_heq (Sigma.ext_iff.mp heq).2
    funext j; by_cases hj : j.1 < κ'
    · exact congrFun (congrArg Prod.fst hpair) ⟨j.1, hj⟩
    · rw [show j = Fin.natAdd κ' ⟨j.1 - κ', by lia⟩ from Fin.ext (by simp; lia)]
      exact congrFun (congrArg Prod.snd hpair) ⟨j.1 - κ', by lia⟩
  · obtain ⟨hβ1, hβ2⟩ := Finset.mem_product.mp (Finset.mem_sigma.mp hp).2
    obtain ⟨h3_1, htot1⟩ := mem_shiftedTupleSet_iff.mp hβ1
    obtain ⟨h3_2, htot2⟩ := mem_shiftedTupleSet_iff.mp hβ2
    let β : Fin (κ' + κ'') → ℕ × ℕ := Fin.addCases p.2.1 p.2.2
    have h3 : IsHigherOrderTuple β := isHigherOrderTuple_iff.mpr fun j ↦ by
      refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) j
      · simpa [β] using isHigherOrderTuple_iff.mp h3_1 i
      · simpa [β] using isHigherOrderTuple_iff.mp h3_2 k
    have htot1' : shiftedSum β (firstBlockFin κ' κ'') = ((p.1 : ℤ), (p.1 : ℤ)) := by
      rw [shiftedSum_firstBlockFin, ← htot1]; simp [β, shiftedTotal_apply]
    have htot : shiftedTotal β = b := by
      simp only [shiftedTotal_apply, Fin.sum_univ_add, β, Fin.addCases_left, Fin.addCases_right]
      have h1a := congrArg Prod.fst htot1; have h1b := congrArg Prod.snd htot1
      have h2a := congrArg Prod.fst htot2; have h2b := congrArg Prod.snd htot2
      simp only [shiftedTotal_apply] at h1a h1b h2a h2b
      exact Prod.ext (by rw [h1a, h2a]; simp only [Prod.fst_sub, add_sub_cancel])
        (by rw [h1b, h2b]; simp only [Prod.snd_sub, add_sub_cancel])
    refine ⟨β, Finset.mem_filter.mpr ⟨mem_shiftedTupleSet_iff.mpr ⟨h3, htot⟩,
      by rw [htot1', wedgeInt_apply]; ring⟩,
      Sigma.ext (by rw [htot1']; simp) (heq_of_eq (Prod.ext (funext fun _ ↦ by simp [β])
        (funext fun _ ↦ by simp [β])))⟩
  · obtain ⟨h3, _⟩ := mem_shiftedTupleSet_iff.mp (Finset.mem_filter.mp hβ).1
    obtain ⟨d, ⟨_, hdiag⟩, _⟩ :=
      (existsUnique_shiftedSum_eq_diag h3 hA1).mp (Finset.mem_filter.mp hβ).2
    have hd_eq : (shiftedSum β (firstBlockFin κ' κ'')).1.toNat = d := by
      have := congrArg Prod.fst hdiag; lia
    have hprod_eq : hProd H β =
        hProd H (fun i ↦ β (Fin.castAdd κ'' i)) * hProd H (fun j ↦ β (Fin.natAdd κ' j)) := by
      simp only [hProd_apply, Fin.prod_univ_add]
    have halpha : alphaBlock (firstBlockFin κ' κ'') (secondBlockFin κ' κ'') β =
        ((-1 : ℂ) ^ (κ' - 1)) * (Nat.descFactorial (d + κ') (κ' + κ'' - 1) : ℂ) /
          (((2 * Real.pi : ℝ) : ℂ) ^ (κ' + κ'' - 1)) := by
      have h1 := congrArg Prod.fst hdiag; have h2 := congrArg Prod.snd hdiag
      rw [alphaBlock_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hA1, h1.trans h2.symm, by lia⟩ h]
      simp only [hd_eq, card_firstBlockFin, card_secondBlockFin]
    rw [hprod_eq, halpha, hd_eq]

private lemma choose_mul_isochronicityCoeff {d κ' σ : ℕ} (hκ' : 1 ≤ κ') (hσ : σ ≤ d + 1) :
    ((d + 1).choose σ : ℂ) * isochronicityCoeff d κ' =
      (-1 : ℂ) ^ (κ' - 1) * (Nat.descFactorial (d + κ') (κ' + σ - 1) : ℂ) *
        ((κ'.factorial : ℂ)⁻¹ * (σ.factorial : ℂ)⁻¹) := by
  have hfac (m : ℕ) : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hch : ((d + 1).choose σ : ℂ) =
      ((d + 1).factorial : ℂ) / ((σ.factorial : ℂ) * ((d + 1 - σ).factorial : ℂ)) := by
    rw [Nat.choose_eq_factorial_div_factorial hσ,
      Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hσ), Nat.cast_mul]
    exact_mod_cast (Nat.mul_pos (Nat.factorial_pos σ) (Nat.factorial_pos (d + 1 - σ))).ne'
  have hdesc : (Nat.descFactorial (d + κ') (κ' + σ - 1) : ℂ) * ((d + 1 - σ).factorial : ℂ) =
      ((d + κ').factorial : ℂ) := by
    exact_mod_cast (by
      rw [Nat.descFactorial_eq_div (by lia), show (d + κ') - (κ' + σ - 1) = d + 1 - σ by lia]
      exact Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by lia)) :
      Nat.descFactorial (d + κ') (κ' + σ - 1) * (d + 1 - σ).factorial = (d + κ').factorial)
  rw [isochronicityCoeff_def, hch, Nat.cast_mul, ← hdesc]
  field_simp [hfac κ', hfac σ, hfac (d + 1), hfac (d + 1 - σ)]

/-- **Step 7 (`lem:sumw`, scalar version).** Resummation of `∑_{κ=1}^{|b|} w^b(κ)` over
`1 ≤ d ≤ |b|/2` and `0 ≤ σ ≤ d + 1`, including the `σ = 0` term. -/
theorem sum_wCoeff_eq (H : ℕ × ℕ → ℂ) (b : ℤ × ℤ) :
    ∑ κ ∈ Finset.Icc 1 (b.1 + b.2).toNat, wCoeff H b κ =
      ∑ d ∈ Finset.Icc 1 ((b.1 + b.2).toNat / 2),
        ∑ σ ∈ Finset.Icc 0 (d + 1),
          ((2 * Real.pi : ℝ) : ℂ) * ((d + 1).choose σ : ℂ) *
            sigmaHat H (b - ((d : ℤ), (d : ℤ))) σ * pCoeff H d := by
  by_cases hb : b.1 + b.2 ≤ 0
  · rw [Int.toNat_of_nonpos hb, Nat.zero_div, Finset.Icc_eq_empty_of_lt (by decide),
      Finset.sum_empty, Finset.sum_empty]
  let M : ℕ := (b.1 + b.2).toNat
  have hM : (M : ℤ) = b.1 + b.2 := by dsimp only [M]; lia
  let term (d : ℕ) (p : ℕ × ℕ) : ℂ :=
    ((2 * Real.pi : ℝ) : ℂ) * (-1 : ℂ) ^ (p.1 - 1) *
      (Nat.descFactorial (d + p.1) (p.1 + p.2 - 1) : ℂ) *
      ((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) *
      sigmaHat H ((d : ℤ), (d : ℤ)) p.1 * sigmaHat H (b - ((d : ℤ), (d : ℤ))) p.2
  have hLHS : ∑ κ ∈ Finset.Icc 1 M, wCoeff H b κ =
      ∑ d ∈ Finset.Icc 1 (M / 2), ∑ κ ∈ Finset.Icc 1 M, ∑ κ' ∈ Finset.Icc 1 κ,
        term d (κ', κ - κ') := by
    simp_rw [wCoeff_eq_sum_Icc, wCoeffPair_eq_sum]
    have hinner : ∀ κ ∈ Finset.Icc 1 M, ∀ κ' ∈ Finset.Icc 1 κ,
        (κ.choose κ' : ℂ) * (((κ' + (κ - κ')).factorial : ℂ)⁻¹ *
          ∑ d ∈ Finset.Icc 1 (M / 2), ((2 * Real.pi : ℝ) : ℂ) * (-1 : ℂ) ^ (κ' - 1) *
            (Nat.descFactorial (d + κ') (κ' + (κ - κ') - 1) : ℂ) *
            sigmaHat H ((d : ℤ), (d : ℤ)) κ' *
            sigmaHat H (b - ((d : ℤ), (d : ℤ))) (κ - κ')) =
          ∑ d ∈ Finset.Icc 1 (M / 2), term d (κ', κ - κ') := by
      intro κ _ κ' hκ'
      have hle : κ' ≤ κ := (Finset.mem_Icc.mp hκ').2
      have hch : (κ.choose κ' : ℂ) =
          (κ.factorial : ℂ) / ((κ'.factorial : ℂ) * ((κ - κ').factorial : ℂ)) := by
        rw [Nat.choose_eq_factorial_div_factorial hle,
          Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hle), Nat.cast_mul]
        exact_mod_cast (Nat.mul_pos (Nat.factorial_pos κ') (Nat.factorial_pos (κ - κ'))).ne'
      have hc : (κ.choose κ' : ℂ) * (((κ' + (κ - κ')).factorial : ℂ)⁻¹) =
          (κ'.factorial : ℂ)⁻¹ * ((κ - κ').factorial : ℂ)⁻¹ := by
        rw [show κ' + (κ - κ') = κ by lia, hch]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero κ),
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero κ'),
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (κ - κ'))]
      rw [← mul_assoc, hc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ ↦ by dsimp only [term]; ring
    rw [Finset.sum_congr rfl fun κ hκ ↦ Finset.sum_congr rfl fun κ' hκ' ↦ hinner κ hκ κ' hκ']
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  rw [hLHS]; refine Finset.sum_congr rfl fun d hd ↦ ?_
  obtain ⟨hd1, hdM⟩ := Finset.mem_Icc.mp hd
  have h2dM : 2 * d ≤ M := by lia
  have hd1M : d + 1 ≤ M := by lia
  have hterm_zero : ∀ p : ℕ × ℕ, 1 ≤ p.1 →
      (2 * d < p.1 ∨ d + 1 < p.2 ∨ M < p.1 + p.2) → term d p = 0 := fun p hp1 hcond ↦ by
    dsimp only [term]; rcases hcond with h1 | h2 | h3
    · rw [show sigmaHat H ((d : ℤ), (d : ℤ)) p.1 = 0 by
        by_contra hnz; have := sigmaHat_ne_zero_le hnz; simp at this; lia]; ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by lia)]; simp
    · by_cases hnz1 : sigmaHat H ((d : ℤ), (d : ℤ)) p.1 = 0
      · simp [hnz1]
      · by_cases hnz2 : sigmaHat H (b - ((d : ℤ), (d : ℤ))) p.2 = 0
        · simp [hnz2]
        · have hs1 := sigmaHat_ne_zero_le hnz1; have hs2 := sigmaHat_ne_zero_le hnz2
          simp at hs1 hs2; lia
  let box := Finset.Icc 1 M ×ˢ Finset.Icc 0 M
  have h1 : (∑ κ ∈ Finset.Icc 1 M, ∑ κ' ∈ Finset.Icc 1 κ, term d (κ', κ - κ')) =
      ∑ p ∈ box.filter (fun p ↦ p.1 + p.2 ≤ M), term d p := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1 - p.2))
      (fun p hp ↦ by
        simp only [box, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc] at hp ⊢
        exact ⟨⟨⟨by lia, by lia⟩, ⟨by lia, by lia⟩⟩, by lia⟩)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hp₁ hp₂
        have ha := congrArg Prod.fst heq; have hb' := congrArg Prod.snd heq; ext <;> lia)
      (fun p hp ↦ by
        simp only [box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        exact ⟨⟨p.1 + p.2, p.1⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_Icc.mpr ⟨by lia, by lia⟩, Finset.mem_Icc.mpr ⟨by lia, by lia⟩⟩,
          Prod.ext rfl (by simp)⟩) (fun _ _ ↦ rfl)
  have h2 : ∑ p ∈ box.filter (fun p ↦ p.1 + p.2 ≤ M), term d p = ∑ p ∈ box, term d p :=
    Finset.sum_subset_zero_on_sdiff (Finset.filter_subset _ _) (fun p hp ↦ by
      rw [Finset.mem_sdiff, Finset.mem_filter, not_and, not_le] at hp
      exact hterm_zero p (Finset.mem_Icc.mp (Finset.mem_product.mp hp.1).1).1
        (Or.inr (Or.inr (hp.2 hp.1)))) fun _ _ ↦ rfl
  have h3 : (∑ σ ∈ Finset.Icc 0 (d + 1), ((2 * Real.pi : ℝ) : ℂ) * ((d + 1).choose σ : ℂ) *
        sigmaHat H (b - ((d : ℤ), (d : ℤ))) σ * pCoeff H d) =
      ∑ p ∈ Finset.Icc 1 (2 * d) ×ˢ Finset.Icc 0 (d + 1), term d p := by
    simp_rw [pCoeff_def, Finset.mul_sum]; rw [Finset.sum_comm, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    rw [show ((2 * Real.pi : ℝ) : ℂ) * ((d + 1).choose p.2 : ℂ) *
        sigmaHat H (b - ((d : ℤ), (d : ℤ))) p.2 *
        (isochronicityCoeff d p.1 * sigmaHat H ((d : ℤ), (d : ℤ)) p.1) =
        ((2 * Real.pi : ℝ) : ℂ) * (((d + 1).choose p.2 : ℂ) * isochronicityCoeff d p.1) *
          sigmaHat H ((d : ℤ), (d : ℤ)) p.1 * sigmaHat H (b - ((d : ℤ), (d : ℤ))) p.2 by ring,
      choose_mul_isochronicityCoeff (Finset.mem_Icc.mp hp1).1 (Finset.mem_Icc.mp hp2).2]
    dsimp only [term]; ring
  have h4 : ∑ p ∈ Finset.Icc 1 (2 * d) ×ˢ Finset.Icc 0 (d + 1), term d p =
      ∑ p ∈ box, term d p :=
    Finset.sum_subset_zero_on_sdiff
      (fun p hp ↦ by
        simp only [box, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        exact ⟨⟨by lia, by lia⟩, ⟨by lia, by lia⟩⟩)
      (fun p hp ↦ by
        rw [Finset.mem_sdiff, Finset.mem_product, Finset.mem_product, not_and] at hp
        have hp1 := Finset.mem_Icc.mp hp.1.1; have hp2 := Finset.mem_Icc.mp hp.1.2
        refine hterm_zero p hp1.1 ?_
        by_cases hle : p.1 ≤ 2 * d
        · right; left
          have hn2 : ¬ p.2 ∈ Finset.Icc 0 (d + 1) :=
            fun hm ↦ hp.2 (Finset.mem_Icc.mpr ⟨hp1.1, hle⟩) hm
          simp only [Finset.mem_Icc, not_and, not_le] at hn2; exact hn2 hp2.1
        · left; lia) fun _ _ ↦ rfl
  exact h1.trans (h2.trans (h4.symm.trans h3.symm))

private lemma wCoeff_eq_zero_of_lt_two {H : ℕ × ℕ → ℂ} {u : ℤ × ℤ} (hu : u.1 + u.2 < 2)
    (κ : ℕ) : wCoeff H u κ = 0 := by
  rw [wCoeff_eq_sum_Icc]; refine Finset.sum_eq_zero fun κ' _ ↦ ?_
  rw [wCoeffPair_eq_sum]; simp [show (u.1 + u.2).toNat / 2 = 0 by lia]

private lemma wCoeff_eq_zero_of_toNat_lt {H : ℕ × ℕ → ℂ} {u : ℤ × ℤ} {κ : ℕ}
    (hκ : (u.1 + u.2).toNat < κ) : wCoeff H u κ = 0 := by
  by_cases hu : u.1 + u.2 < 2
  · exact wCoeff_eq_zero_of_lt_two hu κ
  · rw [wCoeff_eq_sum_Icc]; refine Finset.sum_eq_zero fun κ' hκ' ↦ ?_
    rw [wCoeffPair_eq_sum]
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun d hd ↦ ?_))
    have hκ'm := Finset.mem_Icc.mp hκ'; have hdm := Finset.mem_Icc.mp hd
    by_cases h1 : sigmaHat H ((d : ℤ), (d : ℤ)) κ' = 0
    · simp [h1]
    · by_cases h2 : sigmaHat H (u - ((d : ℤ), (d : ℤ))) (κ - κ') = 0
      · simp [h2]
      · have hs1 := sigmaHat_ne_zero_le h1; have hs2 := sigmaHat_ne_zero_le h2
        simp at hs1 hs2; lia

/-- **Repaired Step 7 (`Prop \ref{lem:sumw}`).** For every `b : ℤ × ℤ` and `n ≥ 1`, summing
`WSubComponent H b n κ` over `n ≤ κ ≤ |b|` factors into a symmetric product of `pCoeff H d`
sums including the `σ_j = 0` term. -/
theorem sum_WSubComponent_eq (H : ℕ × ℕ → ℂ) (b : ℤ × ℤ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ κ ∈ Finset.Icc n (b.1 + b.2).toNat, WSubComponent H b n κ =
      ((Nat.factorial n : ℂ)⁻¹) •
        ∑ bVec ∈ blockShiftBox (b.1 + b.2).toNat n b,
          (∏ s : Fin n, ∑ d ∈ Finset.Icc 1 (((bVec s).1 + (bVec s).2).toNat / 2),
            ∑ σ ∈ Finset.Icc 0 (d + 1),
              ((2 * Real.pi : ℝ) : ℂ) * ((d + 1).choose σ : ℂ) *
                sigmaHat H (bVec s - ((d : ℤ), (d : ℤ))) σ * pCoeff H d) •
            symmOp fun s : Fin n ↦ adHam (muShifted (bVec s)) := by
  let M : ℕ := (b.1 + b.2).toNat
  simp_rw [WSubComponent_def]; rw [← Finset.smul_sum]; congr 1
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun bVec hbVec ↦ ?_; simp_rw [← Finset.sum_smul]; congr 1
  by_cases hge2 : ∀ s : Fin n, 2 ≤ (bVec s).1 + (bVec s).2
  · have hbVec_sum := (mem_blockShiftBox_iff.mp hbVec).2
    have hM_eq : ∑ s : Fin n, ((bVec s).1 + (bVec s).2).toNat = M := by
      have h1 := congrArg Prod.fst hbVec_sum; have h2 := congrArg Prod.snd hbVec_sum
      simp only [Prod.fst_sum, Prod.snd_sum] at h1 h2
      have htot_ge : (2 * n : ℤ) ≤ b.1 + b.2 := by
        rw [← h1, ← h2, ← Finset.sum_add_distrib]
        calc
          (2 * n : ℤ) = ∑ _s : Fin n, (2 : ℤ) := by simp; ring
          _ ≤ ∑ s : Fin n, ((bVec s).1 + (bVec s).2) := Finset.sum_le_sum fun s _ ↦ hge2 s
      zify; rw [show (M : ℤ) = b.1 + b.2 by dsimp only [M]; lia, ← h1, ← h2,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by have := hge2 s; lia
    let dom := Fintype.piFinset fun s : Fin n ↦ Finset.Icc 1 ((bVec s).1 + (bVec s).2).toNat
    have hRHS : (∏ s : Fin n, ∑ d ∈ Finset.Icc 1 (((bVec s).1 + (bVec s).2).toNat / 2),
          ∑ σ ∈ Finset.Icc 0 (d + 1), ((2 * Real.pi : ℝ) : ℂ) * ((d + 1).choose σ : ℂ) *
            sigmaHat H (bVec s - ((d : ℤ), (d : ℤ))) σ * pCoeff H d) =
        ∑ κVec ∈ dom, ∏ s : Fin n, wCoeff H (bVec s) (κVec s) := by
      dsimp only [dom]; simp_rw [← sum_wCoeff_eq, Finset.prod_univ_sum]
    have hLHS : (∑ κ ∈ Finset.Icc n M,
          ∑ κVec ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 κ).filter
            (fun κVec ↦ ∑ s : Fin n, κVec s = κ), ∏ s : Fin n, wCoeff H (bVec s) (κVec s)) =
        ∑ κVec ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 M).filter
          (fun κVec ↦ ∑ s : Fin n, κVec s ≤ M), ∏ s : Fin n, wCoeff H (bVec s) (κVec s) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ p.2) (fun p hp ↦ by
          obtain ⟨hκ, hκVec⟩ := Finset.mem_sigma.mp hp; have hκm := Finset.mem_Icc.mp hκ
          obtain ⟨hp_mem, hsum⟩ := Finset.mem_filter.mp hκVec
          have hp_m := Fintype.mem_piFinset.mp hp_mem
          exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun s ↦ Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp (hp_m s)).1,
             le_trans (Finset.mem_Icc.mp (hp_m s)).2 hκm.2⟩, hsum.symm ▸ hκm.2⟩)
          (fun p₁ hp₁ p₂ hp₂ heq ↦ Sigma.ext
            ((Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2.symm.trans
              (by rw [heq]; exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2))
            (heq_of_eq heq))
          (fun κVec hκVec ↦ by
            obtain ⟨hκm, hle⟩ := Finset.mem_filter.mp hκVec
            have h1s := fun s ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hκm s)).1
            have hge_n : n ≤ ∑ s : Fin n, κVec s := by
              simpa using Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ h1s s
            exact ⟨⟨∑ s : Fin n, κVec s, κVec⟩, Finset.mem_sigma.mpr
              ⟨Finset.mem_Icc.mpr ⟨hge_n, hle⟩,
               Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun s ↦
                Finset.mem_Icc.mpr ⟨h1s s, Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                  (Finset.mem_univ s)⟩, rfl⟩⟩, rfl⟩) (fun _ _ ↦ rfl)
    rw [hLHS, hRHS]; symm
    exact Finset.sum_subset_zero_on_sdiff (fun κVec hκVec ↦ by
      have hm := Fintype.mem_piFinset.mp hκVec
      have hle_s (s : Fin n) : ((bVec s).1 + (bVec s).2).toNat ≤ M :=
        hM_eq ▸ Finset.single_le_sum (f := fun t ↦ ((bVec t).1 + (bVec t).2).toNat)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)
      exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun s ↦ Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp (hm s)).1, le_trans (Finset.mem_Icc.mp (hm s)).2 (hle_s s)⟩,
        le_trans (Finset.sum_le_sum fun s _ ↦ (Finset.mem_Icc.mp (hm s)).2) hM_eq.le⟩)
      (fun κVec hκVec ↦ by
        obtain ⟨hfilt, hnot⟩ := Finset.mem_sdiff.mp hκVec
        have hm := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hfilt).1
        obtain ⟨s₀, hs₀⟩ : ∃ s : Fin n, ((bVec s).1 + (bVec s).2).toNat < κVec s := by
          by_contra hall; push Not at hall
          exact hnot (Fintype.mem_piFinset.mpr fun s ↦
            Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hm s)).1, hall s⟩)
        exact Finset.prod_eq_zero (Finset.mem_univ s₀) (wCoeff_eq_zero_of_toNat_lt hs₀))
      fun _ _ ↦ rfl
  · push Not at hge2; obtain ⟨s₀, hs₀⟩ := hge2
    rw [Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun κVec _ ↦
        Finset.prod_eq_zero (Finset.mem_univ s₀) (wCoeff_eq_zero_of_lt_two hs₀ (κVec s₀)),
      Finset.prod_eq_zero (Finset.mem_univ s₀) (by
        simp [show ((bVec s₀).1 + (bVec s₀).2).toNat / 2 = 0 by lia])]

/-- Complete expansion of `WComponent H b` (`b : ℤ × ℤ`) in terms of `pCoeff H d` and
`sigmaHat H (bVec s - ((d : ℤ), (d : ℤ))) σ`. -/
theorem WComponent_eq_sum_pCoeff (H : ℕ × ℕ → ℂ) (b : ℤ × ℤ) :
    WComponent H b =
      ∑ n ∈ Finset.Icc 1 (b.1 + b.2).toNat, ((Nat.factorial n : ℂ)⁻¹) •
        ∑ bVec ∈ blockShiftBox (b.1 + b.2).toNat n b,
          (∏ s : Fin n, ∑ d ∈ Finset.Icc 1 (((bVec s).1 + (bVec s).2).toNat / 2),
            ∑ σ ∈ Finset.Icc 0 (d + 1),
              ((2 * Real.pi : ℝ) : ℂ) * ((d + 1).choose σ : ℂ) *
                sigmaHat H (bVec s - ((d : ℤ), (d : ℤ))) σ * pCoeff H d) •
            symmOp fun s : Fin n ↦ adHam (muShifted (bVec s)) := by
  rw [WComponent_eq_sum_WSubComponent H b]
  exact Finset.sum_congr rfl fun n hn ↦ sum_WSubComponent_eq H b (Finset.mem_Icc.mp hn).1

end Papers.arxiv_2112_15063
