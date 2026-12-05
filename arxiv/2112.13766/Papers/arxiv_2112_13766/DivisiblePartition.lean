module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Besfort Shala, "The Probabilistic Zeta
   Function of a Finite Lattice", arXiv:2112.13766, https://arxiv.org/abs/2112.13766, DOI:
   https://doi.org/10.1216/rmj.2024.54.1511. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Order.Partition.Join
public import Mathlib.Data.Fintype.WithTopBot
public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_2112_13766.ProbabilisticZeta

import PaperLib.Order.Partition.Mobius
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Ring
import TauCeti.Order.Partition.Finpartition

/-!
# $d$-Divisible Partition Lattices: Structure and Join-Irreducible Counting

Formalization of the lattice construction and counting formulas in Section 5.2 of Besfort Shala,
*"The Probabilistic Zeta Function of a Finite Lattice"* (Rocky Mountain J. Math. 54 (5),
1511–1526, 2024; `arXiv:2112.13766`):

1. **The $d$-divisible partition lattice `DivisiblePartition d n`** (`paper.tex:275`):
   partitions of `Fin (d * n)` whose blocks all have cardinality divisible by `d`, ordered by
   refinement and equipped with an artificial bottom element `⊥` (`WithBot`), forming a finite
   bounded lattice.
2. **Atoms, atomisticity, and join-irreducible counts** (`paper.tex:277, 281`):
   characterization of atoms (`isAtom_divisiblePartition_iff`), atomisticity for `2 ≤ d`
   (`supIrred_divisiblePartition_iff_isAtom`, `isAtomistic_divisiblePartition`), closed product
   formulas `card_joinIrredsBelow_divisiblePartition` and `card_joinIrreds_divisiblePartition`,
   and multinomial numerator/denominator divisibility (`divisibleFinpartition_prod_factorial_dvd`,
   `divisibleFinpartition_denom_factorial_dvd`).

## Main declarations

- `DivisibleFinpartition`, `DivisiblePartition`
- `isAtom_divisiblePartition_iff`, `supIrred_divisiblePartition_iff_isAtom`,
  `isAtomistic_divisiblePartition`, `factorial_pow_mul_factorial_dvd_mul`
- `card_joinIrredsBelow_divisiblePartition`, `card_joinIrreds_divisiblePartition`
- `divisibleFinpartition_prod_factorial_dvd`, `divisibleFinpartition_denom_factorial_dvd`

## Source correspondence

- `paper.tex`, Section 5.2 (`lines 273–281`):
  - Definition (`paper.tex:275`): `DivisibleFinpartition`, `DivisiblePartition`
  - Join-irreducibles & counts (`paper.tex:277`): `isAtom_divisiblePartition_iff`,
    `supIrred_divisiblePartition_iff_isAtom`, `isAtomistic_divisiblePartition`,
    `card_joinIrredsBelow_divisiblePartition`, `card_joinIrreds_divisiblePartition`
  - Multinomial divisibilities (`paper.tex:281`): `divisibleFinpartition_prod_factorial_dvd`,
    `divisibleFinpartition_denom_factorial_dvd`

## Formalization Notes

None.
-/

namespace Papers.arxiv_2112_13766

open Finset

public section

/-! ### 1. The $d$-Divisible Partition Lattice (`paper.tex:275`) -/

section DivisibleLatticeAPI

/-- A partition of `Fin (d * n)` in which every block has cardinality divisible by `d`. -/
@[ext]
structure DivisibleFinpartition (d n : ℕ) where
  /-- Underlying finite partition of `Finset.univ : Finset (Fin (d * n))`. -/
  val : Finpartition (Finset.univ : Finset (Fin (d * n)))
  /-- Divisibility condition: every block size is a multiple of `d`. -/
  dvd_card : ∀ B ∈ val.parts, d ∣ #B

/-- The $d$-divisible partition lattice `Π_{dn}^d`, formed by adjoining an artificial bottom
element `⊥` to `DivisibleFinpartition d n` (`paper.tex:275`). -/
abbrev DivisiblePartition (d n : ℕ) : Type :=
  WithBot (DivisibleFinpartition d n)

/-- Injectivity of `DivisibleFinpartition.val`. -/
theorem DivisibleFinpartition.val_injective (d n : ℕ) :
    Function.Injective (DivisibleFinpartition.val :
      DivisibleFinpartition d n → Finpartition (Finset.univ : Finset (Fin (d * n)))) :=
  fun _ _ h ↦ DivisibleFinpartition.ext h

/-- Decidable equality on `DivisibleFinpartition d n`. -/
noncomputable instance instDecidableEqDivisibleFinpartition (d n : ℕ) :
    DecidableEq (DivisibleFinpartition d n) :=
  fun P Q ↦ decidable_of_iff (P.val = Q.val) DivisibleFinpartition.ext_iff.symm

/-- Canonical `Fintype` instance on `DivisibleFinpartition d n`. -/
noncomputable instance instFintypeDivisibleFinpartition (d n : ℕ) :
    Fintype (DivisibleFinpartition d n) :=
  let _ : DecidablePred
      (fun P : Finpartition (Finset.univ : Finset (Fin (d * n))) ↦ ∀ B ∈ P.parts, d ∣ #B) :=
    Classical.decPred _
  Fintype.ofEquiv
    {P : Finpartition (Finset.univ : Finset (Fin (d * n))) // ∀ B ∈ P.parts, d ∣ #B}
    { toFun := fun P ↦ ⟨P.1, P.2⟩
      invFun := fun P ↦ ⟨P.val, P.dvd_card⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Refinement partial order on `DivisibleFinpartition d n`, inherited from `Finpartition`. -/
instance instPartialOrderDivisibleFinpartition (d n : ℕ) :
    PartialOrder (DivisibleFinpartition d n) :=
  PartialOrder.lift DivisibleFinpartition.val (DivisibleFinpartition.val_injective d n)

/-- Characterization of `≤` on `DivisibleFinpartition d n`. -/
@[simp]
theorem DivisibleFinpartition.val_le_iff {d n : ℕ} (P Q : DivisibleFinpartition d n) :
    P ≤ Q ↔ P.val ≤ Q.val :=
  Iff.rfl

/-- Characterization of `<` on `DivisibleFinpartition d n`. -/
theorem DivisibleFinpartition.val_lt_iff {d n : ℕ} (P Q : DivisibleFinpartition d n) :
    P < Q ↔ P.val < Q.val :=
  Iff.rfl

/-- Decidable `≤` relation on `DivisibleFinpartition d n`. -/
noncomputable instance instDecidableLEDivisibleFinpartition (d n : ℕ) :
    DecidableLE (DivisibleFinpartition d n) :=
  Classical.decRel _

/-- Decidable `<` relation on `DivisibleFinpartition d n`. -/
noncomputable instance instDecidableLTDivisibleFinpartition (d n : ℕ) :
    DecidableLT (DivisibleFinpartition d n) :=
  Classical.decRel _

/-- Locally finite order on `DivisibleFinpartition d n`. -/
noncomputable instance instLocallyFiniteOrderDivisibleFinpartition (d n : ℕ) :
    LocallyFiniteOrder (DivisibleFinpartition d n) :=
  Fintype.toLocallyFiniteOrder

/-- Locally finite lower-ray instance on `DivisibleFinpartition d n`. -/
noncomputable instance instLocallyFiniteOrderBotDivisibleFinpartition (d n : ℕ) :
    LocallyFiniteOrderBot (DivisibleFinpartition d n) where
  finsetIic P := Finset.univ.filter (· ≤ P)
  finsetIio P := Finset.univ.filter (· < P)
  finset_mem_Iic _ _ := by simp
  finset_mem_Iio _ _ := by simp

/-- Join-semilattice structure on `DivisibleFinpartition d n`, using the `Finpartition` join. -/
noncomputable instance instSemilatticeSupDivisibleFinpartition (d n : ℕ) :
    SemilatticeSup (DivisibleFinpartition d n) where
  sup P Q :=
    ⟨P.val ⊔ Q.val, fun B hB ↦ by
      rw [← P.val.biUnion_subparts_of_le le_sup_left hB, Finset.card_biUnion]
      · exact Finset.dvd_sum fun C hC ↦ P.dvd_card C (P.val.subparts_subset_parts B hC)
      · intro C₁ hC₁ C₂ hC₂ hne
        exact P.val.disjoint (P.val.subparts_subset_parts B hC₁)
          (P.val.subparts_subset_parts B hC₂) hne⟩
  le_sup_left P Q := (DivisibleFinpartition.val_le_iff _ _).mpr le_sup_left
  le_sup_right P Q := (DivisibleFinpartition.val_le_iff _ _).mpr le_sup_right
  sup_le P Q R hPR hQR := (DivisibleFinpartition.val_le_iff _ _).mpr (sup_le hPR hQR)

/-- Underlying partition of the join `P ⊔ Q` in `DivisibleFinpartition d n`. -/
@[simp]
theorem DivisibleFinpartition.val_sup {d n : ℕ} (P Q : DivisibleFinpartition d n) :
    (P ⊔ Q).val = P.val ⊔ Q.val :=
  rfl

/-- Greatest element `⊤` of `DivisibleFinpartition d n`. -/
instance instOrderTopDivisibleFinpartition (d n : ℕ) :
    OrderTop (DivisibleFinpartition d n) where
  top := ⟨⊤, fun B hB ↦ by
    have hsub := Finpartition.parts_top_subset (Finset.univ : Finset (Fin (d * n))) hB
    rw [Finset.mem_singleton.mp hsub, Finset.card_univ, Fintype.card_fin]
    exact dvd_mul_right d n⟩
  le_top P := (DivisibleFinpartition.val_le_iff _ _).mpr le_top

/-- Underlying partition of `⊤` in `DivisibleFinpartition d n`. -/
@[simp]
theorem DivisibleFinpartition.val_top (d n : ℕ) :
    (⊤ : DivisibleFinpartition d n).val = ⊤ :=
  rfl

/-- Lattice structure on `DivisiblePartition d n`, extending `WithBot.semilatticeSup` with the
supremum of all common `d`-divisible refinements (or `⊥` when none exist). -/
noncomputable instance instLatticeDivisiblePartition (d n : ℕ) :
    Lattice (DivisiblePartition d n) :=
  { (inferInstance : SemilatticeSup (WithBot (DivisibleFinpartition d n))) with
    inf := fun x y ↦ match x, y with
      | some P, some Q =>
        let S : Finset (DivisibleFinpartition d n) :=
          Finset.univ.filter (fun R ↦ R ≤ P ∧ R ≤ Q)
        if hS : S.Nonempty then
          ((S.sup' hS id : DivisibleFinpartition d n) : DivisiblePartition d n)
        else ⊥
      | _, _ => ⊥
    inf_le_left := fun x y ↦ by
      cases x with
      | none => exact bot_le
      | some P =>
        cases y with
        | none => exact bot_le
        | some Q =>
          dsimp only
          split_ifs with hS
          · change ((Finset.sup' _ hS id : DivisibleFinpartition d n) : DivisiblePartition d n) ≤
              (P : DivisiblePartition d n)
            rw [WithBot.coe_le_coe]
            exact Finset.sup'_le hS id fun R hR ↦ (Finset.mem_filter.mp hR).2.1
          · exact bot_le
    inf_le_right := fun x y ↦ by
      cases x with
      | none => exact bot_le
      | some P =>
        cases y with
        | none => exact bot_le
        | some Q =>
          dsimp only
          split_ifs with hS
          · change ((Finset.sup' _ hS id : DivisibleFinpartition d n) : DivisiblePartition d n) ≤
              (Q : DivisiblePartition d n)
            rw [WithBot.coe_le_coe]
            exact Finset.sup'_le hS id fun R hR ↦ (Finset.mem_filter.mp hR).2.2
          · exact bot_le
    le_inf := fun z x y hzx hzy ↦ by
      cases z with
      | none => exact bot_le
      | some R =>
        cases x with
        | none => exact absurd hzx (WithBot.not_coe_le_bot R)
        | some P =>
          cases y with
          | none => exact absurd hzy (WithBot.not_coe_le_bot R)
          | some Q =>
            dsimp only
            have hRmem : R ∈ Finset.univ.filter (fun T : DivisibleFinpartition d n ↦
                T ≤ P ∧ T ≤ Q) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ R, WithBot.coe_le_coe.mp hzx,
                WithBot.coe_le_coe.mp hzy⟩
            split_ifs with hneg
            · change (R : DivisiblePartition d n) ≤
                ((Finset.sup' _ hneg id : DivisibleFinpartition d n) : DivisiblePartition d n)
              rw [WithBot.coe_le_coe]
              exact Finset.le_sup' id hRmem
            · exact (hneg ⟨R, hRmem⟩).elim }

/-- Join compatibility for the embedding `DivisibleFinpartition d n → DivisiblePartition d n`. -/
theorem DivisiblePartition.coe_sup {d n : ℕ} (P Q : DivisibleFinpartition d n) :
    (P : DivisiblePartition d n) ⊔ (Q : DivisiblePartition d n) =
      ((P ⊔ Q : DivisibleFinpartition d n) : DivisiblePartition d n) :=
  rfl

/-- `DivisiblePartition d n` is nontrivial for every `d, n : ℕ`. -/
instance instNontrivialDivisiblePartition (d n : ℕ) :
    Nontrivial (DivisiblePartition d n) :=
  ⟨⟨⊥, ⊤, WithBot.bot_ne_coe⟩⟩

/-- Every nonzero element of `DivisiblePartition d n` is the embedding of a
`DivisibleFinpartition d n`. -/
theorem DivisiblePartition.eq_coe_of_ne_bot {d n : ℕ} {x : DivisiblePartition d n}
    (hx : x ≠ ⊥) : ∃ P : DivisibleFinpartition d n, x = (P : DivisiblePartition d n) := by
  cases x with
  | none => exact (hx rfl).elim
  | some P => exact ⟨P, rfl⟩

end DivisibleLatticeAPI

/-! ### 2. Atoms, Atomisticity, and Join-Irreducible Counts (`paper.tex:277–281`) -/

section AtomsAndCounting

private noncomputable def splitBlockPartition {d n : ℕ} (P : DivisibleFinpartition d n)
    {B₀ C : Finset (Fin (d * n))} (hB₀ : B₀ ∈ P.val.parts) (hCB₀ : C ⊆ B₀)
    (hCd : #C = d) (hCne : C.Nonempty) (hdiff : (B₀ \ C).Nonempty) :
    DivisibleFinpartition d n where
  val := P.val.bind fun B _ ↦
    if h : B = B₀ then (Finpartition.splitPartition B₀ C hCne hCB₀).copy h.symm else ⊤
  dvd_card D hD := by
    obtain ⟨B, hB, hDB⟩ := Finpartition.mem_bind.mp hD
    split_ifs at hDB with hBB₀
    · subst hBB₀
      rw [Finpartition.copy_parts, Finpartition.parts_splitPartition hdiff] at hDB
      rcases Finset.mem_insert.mp hDB with rfl | hrest
      · rw [hCd]
      · rw [Finset.mem_singleton.mp hrest, Finset.card_sdiff_of_subset hCB₀, hCd]
        exact Nat.dvd_sub (P.dvd_card B hB) (dvd_refl d)
    · rw [Finpartition.parts_top (P.val.ne_empty hB), Finset.mem_singleton] at hDB
      exact hDB ▸ P.dvd_card B hB

private lemma splitBlockPartition_le {d n : ℕ} (P : DivisibleFinpartition d n)
    {B₀ C : Finset (Fin (d * n))} (hB₀ : B₀ ∈ P.val.parts) (hCB₀ : C ⊆ B₀)
    (hCd : #C = d) (hCne : C.Nonempty) (hdiff : (B₀ \ C).Nonempty) :
    splitBlockPartition P hB₀ hCB₀ hCd hCne hdiff ≤ P :=
  Finpartition.bind_le P.val _

private lemma mem_splitBlockPartition_left {d n : ℕ} (P : DivisibleFinpartition d n)
    {B₀ C : Finset (Fin (d * n))} (hB₀ : B₀ ∈ P.val.parts) (hCB₀ : C ⊆ B₀)
    (hCd : #C = d) (hCne : C.Nonempty) (hdiff : (B₀ \ C).Nonempty) :
    C ∈ (splitBlockPartition P hB₀ hCB₀ hCd hCne hdiff).val.parts := by
  refine Finpartition.mem_bind.mpr ⟨B₀, hB₀, ?_⟩
  split_ifs with h
  · rw [Finpartition.copy_parts, Finpartition.parts_splitPartition hdiff]
    exact Finset.mem_insert_self _ _
  · exact (h rfl).elim

private lemma mem_splitBlockPartition_right {d n : ℕ} (P : DivisibleFinpartition d n)
    {B₀ C : Finset (Fin (d * n))} (hB₀ : B₀ ∈ P.val.parts) (hCB₀ : C ⊆ B₀)
    (hCd : #C = d) (hCne : C.Nonempty) (hdiff : (B₀ \ C).Nonempty) :
    B₀ \ C ∈ (splitBlockPartition P hB₀ hCB₀ hCd hCne hdiff).val.parts := by
  refine Finpartition.mem_bind.mpr ⟨B₀, hB₀, ?_⟩
  split_ifs with h
  · rw [Finpartition.copy_parts, Finpartition.parts_splitPartition hdiff]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · exact (h rfl).elim

private lemma mem_splitBlockPartition_other {d n : ℕ} (P : DivisibleFinpartition d n)
    {B₀ C B : Finset (Fin (d * n))} (hB₀ : B₀ ∈ P.val.parts) (hCB₀ : C ⊆ B₀)
    (hCd : #C = d) (hCne : C.Nonempty) (hdiff : (B₀ \ C).Nonempty)
    (hB : B ∈ P.val.parts) (hne : B ≠ B₀) :
    B ∈ (splitBlockPartition P hB₀ hCB₀ hCd hCne hdiff).val.parts := by
  refine Finpartition.mem_bind.mpr ⟨B, hB, ?_⟩
  split_ifs with h
  · exact (hne h).elim
  · rw [Finpartition.parts_top (P.val.ne_empty hB)]
    exact Finset.mem_singleton_self _

private lemma block_ge_two_mul_of_ne {d m : ℕ} (_hd : 1 ≤ d) (hpos : 0 < m)
    (hdvd : d ∣ m) (hne : m ≠ d) : 2 * d ≤ m := by
  rcases hdvd with ⟨k, rfl⟩
  cases k with
  | zero => simp at hpos
  | succ k =>
    cases k with
    | zero => simp at hne
    | succ k => nlinarith

private lemma split_block_divisible {d n : ℕ} (hd : 1 ≤ d) (P : DivisibleFinpartition d n)
    {B₀ : Finset (Fin (d * n))} (hB₀ : B₀ ∈ P.val.parts) (hne : #B₀ ≠ d) :
    ∃ Q : DivisibleFinpartition d n, Q < P := by
  have hge2d := block_ge_two_mul_of_ne hd (P.val.nonempty_of_mem_parts hB₀).card_pos
    (P.dvd_card B₀ hB₀) hne
  obtain ⟨C, hCB₀, hCd⟩ := Finset.exists_subset_card_eq (by omega : d ≤ #B₀)
  have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hdiff_ne : (B₀ \ C).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hCB₀, hCd]
    omega
  let Q := splitBlockPartition P hB₀ hCB₀ hCd hC_ne hdiff_ne
  have hQ_ne : Q ≠ P := fun heq ↦ by
    have hC_P : C ∈ P.val.parts := (congrArg DivisibleFinpartition.val heq) ▸
      mem_splitBlockPartition_left P hB₀ hCB₀ hCd hC_ne hdiff_ne
    obtain ⟨x, hxC⟩ := hC_ne
    exact hne (P.val.eq_of_mem_parts hC_P hB₀ hxC (hCB₀ hxC) ▸ hCd)
  exact ⟨Q, lt_of_le_of_ne (splitBlockPartition_le P hB₀ hCB₀ hCd hC_ne hdiff_ne) hQ_ne⟩

/-- Characterization of atoms in `DivisiblePartition d n` for `1 ≤ d`: `x` is an atom if and only
if `x = (P : DivisiblePartition d n)` where every block of `P` has size `d` (`paper.tex:277`). -/
theorem isAtom_divisiblePartition_iff {d n : ℕ} (hd : 1 ≤ d) (x : DivisiblePartition d n) :
    IsAtom x ↔
      ∃ P : DivisibleFinpartition d n,
        x = (P : DivisiblePartition d n) ∧ ∀ B ∈ P.val.parts, #B = d := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨P, rfl⟩ := DivisiblePartition.eq_coe_of_ne_bot hx.1
    refine ⟨P, rfl, fun B hB ↦ ?_⟩
    by_contra hne
    obtain ⟨Q, hQP⟩ := split_block_divisible hd P hB hne
    exact WithBot.coe_ne_bot (hx.2 (Q : DivisiblePartition d n) (WithBot.coe_lt_coe.mpr hQP))
  · rintro ⟨P, rfl, hall⟩
    refine ⟨WithBot.coe_ne_bot, fun y hy ↦ ?_⟩
    by_contra hy_ne
    obtain ⟨Q, rfl⟩ := DivisiblePartition.eq_coe_of_ne_bot hy_ne
    have hQP : Q < P := WithBot.coe_lt_coe.mp hy
    have hPQ : P.val ≤ Q.val := fun B hB ↦ by
      obtain ⟨C, hCQ, hCB⟩ := Finpartition.exists_le_of_le hQP.le hB
      have hd_le_C : d ≤ #C :=
        Nat.le_of_dvd (Q.val.nonempty_of_mem_parts hCQ).card_pos (Q.dvd_card C hCQ)
      exact ⟨C, hCQ, (Finset.eq_of_subset_of_card_le hCB (by rw [hall B hB]; exact hd_le_C)).ge⟩
    exact hQP.ne (DivisibleFinpartition.ext (le_antisymm hQP.le hPQ))

/-- For `2 ≤ d`, join-irreducible elements of `DivisiblePartition d n` are precisely its atoms
(`paper.tex:277`). -/
theorem supIrred_divisiblePartition_iff_isAtom {d n : ℕ} (hd : 2 ≤ d)
    (x : DivisiblePartition d n) : SupIrred x ↔ IsAtom x := by
  refine ⟨fun hx ↦ ?_, IsAtom.supIrred⟩
  rw [isAtom_divisiblePartition_iff (by omega : 1 ≤ d)]
  obtain ⟨P, rfl⟩ := DivisiblePartition.eq_coe_of_ne_bot hx.ne_bot
  refine ⟨P, rfl, fun B₀ hB₀ ↦ ?_⟩
  by_contra hne
  have hge2d := block_ge_two_mul_of_ne (by omega : 1 ≤ d)
    (P.val.nonempty_of_mem_parts hB₀).card_pos (P.dvd_card B₀ hB₀) hne
  obtain ⟨C₁, hC₁B₀, hC₁d⟩ := Finset.exists_subset_card_eq (by omega : d ≤ #B₀)
  have hC₁_ne : C₁.Nonempty := Finset.card_pos.mp (by omega)
  have hdiff₁_ne : (B₀ \ C₁).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hC₁B₀, hC₁d]; omega
  have ⟨u, huC₁⟩ := hC₁_ne
  have ⟨w, hw_diff⟩ := hdiff₁_ne
  have hwB₀ : w ∈ B₀ := (Finset.mem_sdiff.mp hw_diff).1
  have hwC₁ : w ∉ C₁ := (Finset.mem_sdiff.mp hw_diff).2
  let C₂ : Finset (Fin (d * n)) := insert w (C₁.erase u)
  have hw_erase : w ∉ C₁.erase u := fun h ↦ hwC₁ (Finset.mem_of_mem_erase h)
  have hC₂d : #C₂ = d := by
    rw [Finset.card_insert_of_notMem hw_erase, Finset.card_erase_of_mem huC₁, hC₁d]; omega
  have hC₂B₀ : C₂ ⊆ B₀ := Finset.insert_subset hwB₀ ((Finset.erase_subset u C₁).trans hC₁B₀)
  have hC₂_ne : C₂.Nonempty := Finset.insert_nonempty _ _
  have hdiff₂_ne : (B₀ \ C₂).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hC₂B₀, hC₂d]; omega
  obtain ⟨z, hz_erase⟩ := (Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem huC₁, hC₁d]; omega) : (C₁.erase u).Nonempty)
  have hzC₁ : z ∈ C₁ := Finset.mem_of_mem_erase hz_erase
  have hzC₂ : z ∈ C₂ := Finset.mem_insert_of_mem hz_erase
  let Q₁ := splitBlockPartition P hB₀ hC₁B₀ hC₁d hC₁_ne hdiff₁_ne
  let Q₂ := splitBlockPartition P hB₀ hC₂B₀ hC₂d hC₂_ne hdiff₂_ne
  have hP_le_sup : P ≤ Q₁ ⊔ Q₂ := by
    change P.val ≤ Q₁.val ⊔ Q₂.val
    rw [Finpartition.le_iff_sameBlock]
    intro a _ b _ hab
    obtain ⟨B, hBP, haB, hbB⟩ := (P.val.sameBlock_iff a b).mp hab
    by_cases hBB₀ : B = B₀
    · subst hBB₀
      have hsame_w : ∀ t ∈ B, (Q₁.val ⊔ Q₂.val).SameBlock t w := fun t htB ↦ by
        by_cases htC₁ : t ∈ C₁
        · have htz : Q₁.val.SameBlock t z := (Q₁.val.sameBlock_iff t z).mpr
            ⟨C₁, mem_splitBlockPartition_left P hBP hC₁B₀ hC₁d hC₁_ne hdiff₁_ne, htC₁, hzC₁⟩
          have hzw : Q₂.val.SameBlock z w := (Q₂.val.sameBlock_iff z w).mpr
            ⟨C₂, mem_splitBlockPartition_left P hBP hC₂B₀ hC₂d hC₂_ne hdiff₂_ne, hzC₂,
              Finset.mem_insert_self _ _⟩
          exact (htz.mono le_sup_left).trans (hzw.mono le_sup_right)
        · have htw : Q₁.val.SameBlock t w := (Q₁.val.sameBlock_iff t w).mpr
            ⟨B \ C₁, mem_splitBlockPartition_right P hBP hC₁B₀ hC₁d hC₁_ne hdiff₁_ne,
              Finset.mem_sdiff.mpr ⟨htB, htC₁⟩, hw_diff⟩
          exact htw.mono le_sup_left
      exact (hsame_w a haB).trans (hsame_w b hbB).symm
    · have hB_Q₁ : B ∈ Q₁.val.parts :=
        mem_splitBlockPartition_other P hB₀ hC₁B₀ hC₁d hC₁_ne hdiff₁_ne hBP hBB₀
      exact ((Q₁.val.sameBlock_iff a b).mpr ⟨B, hB_Q₁, haB, hbB⟩).mono le_sup_left
  have hsup_eq : (Q₁ : DivisiblePartition d n) ⊔ Q₂ = P := by
    rw [DivisiblePartition.coe_sup]
    exact congrArg WithBot.some (le_antisymm (sup_le
      (splitBlockPartition_le P hB₀ hC₁B₀ hC₁d hC₁_ne hdiff₁_ne)
      (splitBlockPartition_le P hB₀ hC₂B₀ hC₂d hC₂_ne hdiff₂_ne)) hP_le_sup)
  have hQ₁_ne : Q₁ ≠ P := fun heq ↦ by
    have hC₁_in : C₁ ∈ P.val.parts := (congrArg DivisibleFinpartition.val heq) ▸
      mem_splitBlockPartition_left P hB₀ hC₁B₀ hC₁d hC₁_ne hdiff₁_ne
    exact hne (P.val.eq_of_mem_parts hC₁_in hB₀ huC₁ (hC₁B₀ huC₁) ▸ hC₁d)
  have hQ₂_ne : Q₂ ≠ P := fun heq ↦ by
    have hC₂_in : C₂ ∈ P.val.parts := (congrArg DivisibleFinpartition.val heq) ▸
      mem_splitBlockPartition_left P hB₀ hC₂B₀ hC₂d hC₂_ne hdiff₂_ne
    exact hne (P.val.eq_of_mem_parts hC₂_in hB₀ (Finset.mem_insert_self _ _) hwB₀ ▸ hC₂d)
  rcases hx.2 hsup_eq with h1 | h2
  · exact hQ₁_ne (WithBot.coe_inj.mp h1)
  · exact hQ₂_ne (WithBot.coe_inj.mp h2)

/-- For `2 ≤ d`, `DivisiblePartition d n` is an atomistic lattice (`paper.tex:277`). -/
theorem isAtomistic_divisiblePartition {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    IsAtomistic (DivisiblePartition d n) :=
  (isAtomistic_iff_forall_supIrred_iff_isAtom (DivisiblePartition d n)).mpr
    (supIrred_divisiblePartition_iff_isAtom hd)

private lemma factorial_equi_step (d k : ℕ) (hd : 1 ≤ d) :
    (d * (k + 1) - 1).choose (d - 1) * (d * k).factorial * (d.factorial * (k + 1)) =
      (d * (k + 1)).factorial := by
  have hsub : d * (k + 1) - 1 - (d - 1) = d * k := by rw [Nat.mul_add_one]; omega
  have hle : d - 1 ≤ d * (k + 1) - 1 := by rw [Nat.mul_add_one]; omega
  have hch := Nat.choose_mul_factorial_mul_factorial hle
  rw [hsub] at hch
  have hd_fac : d * (d - 1).factorial = d.factorial := by
    conv_rhs => rw [show d = (d - 1) + 1 by omega, Nat.factorial_succ, show d - 1 + 1 = d by omega]
  have hdn_pos : 1 ≤ d * (k + 1) := by nlinarith
  have hdn_fac : d * (k + 1) * (d * (k + 1) - 1).factorial = (d * (k + 1)).factorial := by
    conv_rhs =>
      rw [show d * (k + 1) = (d * (k + 1) - 1) + 1 by omega, Nat.factorial_succ,
        show d * (k + 1) - 1 + 1 = d * (k + 1) by omega]
  calc (d * (k + 1) - 1).choose (d - 1) * (d * k).factorial * (d.factorial * (k + 1))
      = (d * (k + 1) - 1).choose (d - 1) * (d * k).factorial *
          ((d * (d - 1).factorial) * (k + 1)) := by rw [hd_fac]
    _ = ((d * (k + 1) - 1).choose (d - 1) * (d - 1).factorial * (d * k).factorial) *
          (d * (k + 1)) := by ring
    _ = (d * (k + 1) - 1).factorial * (d * (k + 1)) := by rw [hch]
    _ = d * (k + 1) * (d * (k + 1) - 1).factorial := by ring
    _ = (d * (k + 1)).factorial := hdn_fac

/-- For `1 ≤ d`, `d! ^ k * k!` divides `(d * k)!`. -/
theorem factorial_pow_mul_factorial_dvd_mul {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    d.factorial ^ k * k.factorial ∣ (d * k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨(d * (k + 1) - 1).choose (d - 1) * q, ?_⟩
    calc (d * (k + 1)).factorial
        = (d * (k + 1) - 1).choose (d - 1) * (d * k).factorial * (d.factorial * (k + 1)) :=
            (factorial_equi_step d k hd).symm
      _ = (d * (k + 1) - 1).choose (d - 1) * ((d.factorial ^ k * k.factorial) * q) *
            (d.factorial * (k + 1)) := by rw [hq]
      _ = d.factorial ^ (k + 1) * (k + 1).factorial *
            ((d * (k + 1) - 1).choose (d - 1) * q) := by
          rw [pow_succ, Nat.factorial_succ]; ring

private lemma sigma_equipart_ext {α : Type*} [DecidableEq α] {s : Finset α}
    {x₀ : α} {d : ℕ}
    {P₁ P₂ : Σ T : (s.erase x₀).powersetCard (d - 1),
      {R : Finpartition (s \ insert x₀ T.1) // ∀ C ∈ R.parts, #C = d}}
    (h1 : P₁.1 = P₂.1) (h2 : P₁.2.1.parts = P₂.2.1.parts) : P₁ = P₂ := by
  rcases P₁ with ⟨T₁, ⟨Q₁, hQ₁⟩⟩
  rcases P₂ with ⟨T₂, ⟨Q₂, hQ₂⟩⟩
  dsimp only at h1 h2
  subst h1
  congr 1
  exact Subtype.ext (Finpartition.ext h2)

private lemma card_equiFinpartition_aux (d : ℕ) (hd : 1 ≤ d) :
    ∀ (k : ℕ) {α : Type*} [DecidableEq α] (s : Finset α), #s = d * k →
      Nat.card {R : Finpartition s // ∀ C ∈ R.parts, #C = d} =
        (d * k).factorial / (d.factorial ^ k * k.factorial) := by
  intro k
  induction k with
  | zero =>
    intro α _ s hs
    have hs_empty : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hs_empty
    let _ : Unique {R : Finpartition (∅ : Finset α) // ∀ C ∈ R.parts, #C = d} :=
      ⟨⟨⟨⊥, fun C hC ↦ by simp at hC⟩⟩, fun ⟨R, _⟩ ↦
        Subtype.ext (Finpartition.ext (by
          change R.parts = (⊥ : Finpartition (∅ : Finset α)).parts
          rw [Finset.eq_empty_iff_forall_notMem.mpr fun C hC ↦
            R.ne_empty hC (Finset.subset_empty.mp (R.le hC)),
            Finpartition.parts_eq_empty_iff.mpr rfl]))⟩
    simp
  | succ k ih =>
    intro α _ s hs
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by rw [hs]; exact Nat.mul_pos hd (Nat.succ_pos k))
    let EquivStep : {R : Finpartition s // ∀ C ∈ R.parts, #C = d} ≃
        Σ T : (s.erase x₀).powersetCard (d - 1),
          {R : Finpartition (s \ insert x₀ T.1) // ∀ C ∈ R.parts, #C = d} :=
      { toFun := fun R ↦
          let B := R.1.part x₀
          have hB : B ∈ R.1.parts := R.1.part_mem.mpr hx₀
          have hx₀B : x₀ ∈ B := R.1.mem_part hx₀
          let T := B.erase x₀
          have hT_mem : T ∈ (s.erase x₀).powersetCard (d - 1) := by
            refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase _ (R.1.le hB), ?_⟩
            rw [Finset.card_erase_of_mem hx₀B, R.2 B hB]
          let Q := (R.1.sdiffParts (Finset.singleton_subset_iff.mpr hB)).copy
            (by simp [Finset.insert_erase hx₀B, T])
          ⟨⟨T, hT_mem⟩, ⟨Q, fun C hC ↦ by
            have hC' : C ∈ R.1.parts \ {B} := by
              simpa [Q, Finpartition.copy_parts, Finpartition.parts_sdiffParts] using hC
            exact R.2 C (Finset.mem_sdiff.mp hC').1⟩⟩
        invFun := fun ⟨T, Q⟩ ↦
          have hT_prop := Finset.mem_powersetCard.mp T.2
          have hx₀T : x₀ ∉ T.1 := fun h ↦ (Finset.mem_erase.mp (hT_prop.1 h)).1 rfl
          have hBs : insert x₀ T.1 ⊆ s :=
            Finset.insert_subset hx₀ (hT_prop.1.trans (Finset.erase_subset _ _))
          have hBd : #(insert x₀ T.1) = d := by
            rw [Finset.card_insert_of_notMem hx₀T, hT_prop.2]; omega
          ⟨Finpartition.disjUnionCompl hBs ⊤ Q.1, fun C hC ↦ by
            rw [Finpartition.parts_disjUnionCompl] at hC
            rcases Finset.mem_union.mp hC with hCB | hCQ
            · rw [Finpartition.parts_top (Finset.insert_nonempty x₀ T.1).ne_empty,
                Finset.mem_singleton] at hCB
              rw [hCB, hBd]
            · exact Q.2 C hCQ⟩
        left_inv := fun R ↦ by
          refine Subtype.ext (Finpartition.ext ?_)
          let B := R.1.part x₀
          have hB : B ∈ R.1.parts := R.1.part_mem.mpr hx₀
          dsimp only
          rw [Finpartition.parts_disjUnionCompl,
            Finpartition.parts_top (Finset.insert_nonempty x₀ (B.erase x₀)).ne_empty,
            Finpartition.copy_parts, Finpartition.parts_sdiffParts,
            Finset.insert_erase (R.1.mem_part hx₀), Finset.singleton_union]
          change insert B (R.1.parts \ {B}) = R.1.parts
          ext C
          by_cases hC : C = B
          · subst hC; simp [hB]
          · simp [hC]
        right_inv := fun ⟨T, Q⟩ ↦ by
          have hT_prop := Finset.mem_powersetCard.mp T.2
          have hx₀T : x₀ ∉ T.1 := fun h ↦ (Finset.mem_erase.mp (hT_prop.1 h)).1 rfl
          have hBs : insert x₀ T.1 ⊆ s :=
            Finset.insert_subset hx₀ (hT_prop.1.trans (Finset.erase_subset _ _))
          let P := Finpartition.disjUnionCompl hBs ⊤ Q.1
          have hP_part : P.part x₀ = insert x₀ T.1 := by
            rw [Finpartition.part_disjUnionCompl_of_mem hBs ⊤ Q.1 (Finset.mem_insert_self x₀ T.1),
              Finpartition.part_top (Finset.mem_insert_self x₀ T.1)]
          refine sigma_equipart_ext (Subtype.ext (by
            change (P.part x₀).erase x₀ = T.1
            rw [hP_part, Finset.erase_insert hx₀T])) ?_
          dsimp only
          rw [Finpartition.copy_parts, Finpartition.parts_sdiffParts,
            Finpartition.parts_disjUnionCompl,
            Finpartition.parts_top (Finset.insert_nonempty x₀ T.1).ne_empty, hP_part]
          have hnot : insert x₀ T.1 ∉ Q.1.parts := fun hmem ↦
            (Finset.mem_sdiff.mp (Q.1.le hmem (Finset.mem_insert_self x₀ T.1))).2
              (Finset.mem_insert_self x₀ T.1)
          ext C
          by_cases hC : C = insert x₀ T.1 <;> simp [hC, hnot] }
    have hcard_eq : Nat.card {R : Finpartition s // ∀ C ∈ R.parts, #C = d} =
        #((s.erase x₀).powersetCard (d - 1)) *
          ((d * k).factorial / (d.factorial ^ k * k.factorial)) := by
      rw [Nat.card_congr EquivStep, Nat.card_sigma]
      have hfib : ∀ T : (s.erase x₀).powersetCard (d - 1),
          Nat.card {R : Finpartition (s \ insert x₀ T.1) // ∀ C ∈ R.parts, #C = d} =
            (d * k).factorial / (d.factorial ^ k * k.factorial) := fun T ↦ by
        have hT_prop := Finset.mem_powersetCard.mp T.2
        have hx₀T : x₀ ∉ T.1 := fun h ↦ (Finset.mem_erase.mp (hT_prop.1 h)).1 rfl
        have hBs : insert x₀ T.1 ⊆ s :=
          Finset.insert_subset hx₀ (hT_prop.1.trans (Finset.erase_subset _ _))
        have hBd : #(insert x₀ T.1) = d := by
          rw [Finset.card_insert_of_notMem hx₀T, hT_prop.2]; omega
        exact ih (s \ insert x₀ T.1)
          (by rw [Finset.card_sdiff_of_subset hBs, hBd, hs, Nat.mul_add_one]; omega)
      simp_rw [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
    have hpow_card : #((s.erase x₀).powersetCard (d - 1)) =
        (d * (k + 1) - 1).choose (d - 1) := by
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem hx₀, hs]
    have hih_dvd := factorial_pow_mul_factorial_dvd_mul hd k
    have hden_pos : 0 < d.factorial ^ (k + 1) * (k + 1).factorial :=
      Nat.mul_pos (pow_pos (Nat.factorial_pos d) _) (Nat.factorial_pos _)
    have hmul : (#((s.erase x₀).powersetCard (d - 1)) *
        ((d * k).factorial / (d.factorial ^ k * k.factorial))) *
        (d.factorial ^ (k + 1) * (k + 1).factorial) = (d * (k + 1)).factorial := by
      rw [hpow_card]
      calc (d * (k + 1) - 1).choose (d - 1) *
            ((d * k).factorial / (d.factorial ^ k * k.factorial)) *
            (d.factorial ^ (k + 1) * (k + 1).factorial)
          = (d * (k + 1) - 1).choose (d - 1) *
              (((d * k).factorial / (d.factorial ^ k * k.factorial)) *
                (d.factorial ^ k * k.factorial)) *
              (d.factorial * (k + 1)) := by rw [pow_succ, Nat.factorial_succ]; ring
        _ = (d * (k + 1) - 1).choose (d - 1) * (d * k).factorial * (d.factorial * (k + 1)) := by
            rw [Nat.div_mul_cancel hih_dvd]
        _ = (d * (k + 1)).factorial := factorial_equi_step d k hd
    rw [hcard_eq]
    exact Nat.eq_div_of_mul_eq_left hden_pos.ne' hmul

private lemma card_joinIrredsBelow_coe_eq {d n : ℕ} (hd : 2 ≤ d)
    (P : DivisibleFinpartition d n) :
    #(joinIrredsBelow (DivisiblePartition d n) (P : DivisiblePartition d n)) =
      Nat.card {Q : Finpartition (Finset.univ : Finset (Fin (d * n))) //
        Q ≤ P.val ∧ ∀ C ∈ Q.parts, #C = d} := by
  classical
  have h1 : #(joinIrredsBelow (DivisiblePartition d n) (P : DivisiblePartition d n)) =
      Nat.card {j : DivisiblePartition d n //
        j ∈ joinIrredsBelow (DivisiblePartition d n) (P : DivisiblePartition d n)} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [h1]
  refine Nat.card_congr ?_
  exact
    { toFun := fun ⟨j, hj⟩ ↦
        have hj' := mem_joinIrredsBelow.mp hj
        let ex := (isAtom_divisiblePartition_iff (by omega) j).mp
          ((supIrred_divisiblePartition_iff_isAtom hd j).mp hj'.1)
        let Q := Classical.choose ex
        have hQ := Classical.choose_spec ex
        ⟨Q.val, (DivisibleFinpartition.val_le_iff Q P).mp (WithBot.coe_le_coe.mp (hQ.1 ▸ hj'.2)),
          hQ.2⟩
      invFun := fun ⟨Q, hQP, hQd⟩ ↦
        let Qd : DivisibleFinpartition d n := ⟨Q, fun C hC ↦ ⟨1, by rw [hQd C hC, mul_one]⟩⟩
        have hQd_atom : IsAtom (Qd : DivisiblePartition d n) :=
          (isAtom_divisiblePartition_iff (by omega) (Qd : DivisiblePartition d n)).mpr
            ⟨Qd, rfl, hQd⟩
        ⟨(Qd : DivisiblePartition d n), mem_joinIrredsBelow.mpr
          ⟨hQd_atom.supIrred, WithBot.coe_le_coe.mpr hQP⟩⟩
      left_inv := fun ⟨j, hj⟩ ↦ Subtype.ext (Classical.choose_spec
        ((isAtom_divisiblePartition_iff (by omega) j).mp
          ((supIrred_divisiblePartition_iff_isAtom hd j).mp (mem_joinIrredsBelow.mp hj).1))).1.symm
      right_inv := fun ⟨Q, hQP, hQd⟩ ↦ by
        apply Subtype.ext; dsimp only
        let Qd : DivisibleFinpartition d n := ⟨Q, fun C hC ↦ ⟨1, by rw [hQd C hC, mul_one]⟩⟩
        have hspec := Classical.choose_spec
          ((isAtom_divisiblePartition_iff (by omega) (Qd : DivisiblePartition d n)).mp
            ((isAtom_divisiblePartition_iff (by omega) (Qd : DivisiblePartition d n)).mpr
              ⟨Qd, rfl, hQd⟩))
        exact congrArg DivisibleFinpartition.val (WithBot.coe_inj.mp hspec.1.symm) }

/-- Counting formula for `|J_P|` in `DivisiblePartition d n` when `2 ≤ d` (`paper.tex:277`):
`#(joinIrredsBelow (DivisiblePartition d n) (P : DivisiblePartition d n))` equals
`∏ B ∈ P.val.parts, (#B)! / (d! ^ (#B / d) * (#B / d)!)`. -/
theorem card_joinIrredsBelow_divisiblePartition {d n : ℕ} (hd : 2 ≤ d)
    (P : DivisibleFinpartition d n) :
    #(joinIrredsBelow (DivisiblePartition d n) (P : DivisiblePartition d n)) =
      ∏ B ∈ P.val.parts, (#B).factorial / (d.factorial ^ (#B / d) * (#B / d).factorial) := by
  rw [card_joinIrredsBelow_coe_eq hd P]
  let EquivPi :
      {Q : Finpartition (Finset.univ : Finset (Fin (d * n))) //
          Q ≤ P.val ∧ ∀ C ∈ Q.parts, #C = d} ≃
        (∀ B : P.val.parts, {R : Finpartition B.1 // ∀ C ∈ R.parts, #C = d}) :=
    { toFun := fun ⟨Q, hQP, hQd⟩ B ↦
        ⟨Q.restrict (P.val.le B.2), fun C hC ↦ by
          rw [← Finpartition.restrictPart_eq_restrict Q hQP B.2,
            Finpartition.parts_restrictPart] at hC
          exact hQd C (Q.subparts_subset_parts B.1 hC)⟩
      invFun := fun f ↦
        ⟨P.val.bind (fun B hB ↦ (f ⟨B, hB⟩).1), P.val.bind_le _, fun C hC ↦ by
          obtain ⟨B, hB, hCB⟩ := Finpartition.mem_bind.mp hC
          exact (f ⟨B, hB⟩).2 C hCB⟩
      left_inv := fun ⟨Q, hQP, _⟩ ↦ Subtype.ext (Finpartition.bind_restrict hQP)
      right_inv := fun f ↦ funext fun B ↦ Subtype.ext (Finpartition.restrict_bind B.2) }
  rw [Nat.card_congr EquivPi, Nat.card_pi]
  have hterm : ∀ B : P.val.parts,
      Nat.card {R : Finpartition B.1 // ∀ C ∈ R.parts, #C = d} =
        (#B.1).factorial / (d.factorial ^ (#B.1 / d) * (#B.1 / d).factorial) := fun B ↦ by
    have h := card_equiFinpartition_aux d (by omega) (#B.1 / d) B.1
      (Nat.mul_div_cancel' (P.dvd_card B.1 B.2)).symm
    rwa [Nat.mul_div_cancel' (P.dvd_card B.1 B.2)] at h
  simp_rw [hterm]
  exact Finset.prod_coe_sort P.val.parts
    (fun B ↦ (#B).factorial / (d.factorial ^ (#B / d) * (#B / d).factorial))

/-- Total number of join-irreducibles `|J|` in `DivisiblePartition d n` when `2 ≤ d`
(`paper.tex:277`): `(d * n)! / (d! ^ n * n!)`. -/
theorem card_joinIrreds_divisiblePartition {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    #(joinIrreds (DivisiblePartition d n)) =
      (d * n).factorial / (d.factorial ^ n * n.factorial) := by
  rw [← joinIrredsBelow_top]
  change #(joinIrredsBelow (DivisiblePartition d n) ((⊤ : DivisibleFinpartition d n) :
    DivisiblePartition d n)) = _
  rw [card_joinIrredsBelow_divisiblePartition hd (⊤ : DivisibleFinpartition d n),
    DivisibleFinpartition.val_top]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : (Finset.univ : Finset (Fin (d * 0))) = ∅ := by simp
    have hparts : (⊤ : Finpartition (Finset.univ : Finset (Fin (d * 0)))).parts = ∅ :=
      Finpartition.parts_eq_empty_iff.mpr hemp
    simp [hparts]
  · have hne : (Finset.univ : Finset (Fin (d * n))).Nonempty :=
      ⟨⟨0, Nat.mul_pos (by omega) hn⟩, Finset.mem_univ _⟩
    rw [Finpartition.parts_top hne.ne_empty, Finset.prod_singleton, Finset.card_univ,
      Fintype.card_fin, Nat.mul_div_cancel_left n (by omega)]

/-- Multinomial numerator divisibility (`paper.tex:281`): if `∑ i, p i = n`, then
`∏ i, (d * p i)! ∣ (d * n)!`. -/
theorem divisibleFinpartition_prod_factorial_dvd (d : ℕ) {k n : ℕ} (p : Fin k → ℕ)
    (hsum : ∑ i, p i = n) :
    (∏ i, (d * p i).factorial) ∣ (d * n).factorial := by
  have hspec := Nat.multinomial_spec Finset.univ (fun i ↦ d * p i)
  rw [show ∑ i : Fin k, d * p i = d * n by rw [← Finset.mul_sum, hsum]] at hspec
  exact ⟨Nat.multinomial Finset.univ (fun i ↦ d * p i), hspec.symm⟩

/-- Multinomial denominator divisibility (`paper.tex:281`): if `∑ i, p i = n`, then
`∏ i, (p i)! ∣ n!`. -/
theorem divisibleFinpartition_denom_factorial_dvd {k n : ℕ} (p : Fin k → ℕ)
    (hsum : ∑ i, p i = n) :
    (∏ i, (p i).factorial) ∣ n.factorial := by
  have hspec := Nat.multinomial_spec Finset.univ p
  rw [hsum] at hspec
  exact ⟨Nat.multinomial Finset.univ p, hspec.symm⟩

end AtomsAndCounting

end

end Papers.arxiv_2112_13766
