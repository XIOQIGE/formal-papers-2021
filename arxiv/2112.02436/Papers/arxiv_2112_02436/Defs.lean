module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cosmin Pohoata, Dmitriy Zakharov, "On the
   number of high-dimensional partitions", arXiv:2112.02436v2 (updated 2024-01-21),
   https://arxiv.org/abs/2112.02436v2, DOI: https://doi.org/10.1112/plms.12586. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Order.Chain.SymmetricChain
public import PaperLib.Order.UpperLower.Antichain
public import Mathlib.Data.SetLike.Fintype

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort

/-!
# High-Dimensional Partitions, Box Antichains, and Graded Box Posets

Foundational definitions, order bijections, exact low-dimensional counts, coordinate-sum grading,
and symmetric-chain / Sperner properties for high-dimensional partitions and finite box posets,
formalizing Section 1 and the opening setup of Section 2 of Pohoata–Zakharov
(`arXiv:2112.02436v2`):

1. **High-dimensional partitions (`HighDimPartition`, `highDimPartitionCount`)**:
   `HighDimPartition d n` models $n \times \dots \times n$ $d$-dimensional partitions with entries
   in $\{0, 1, \dots, n\}$ as coordinatewise antitone functions `(Fin d → Fin n) → Fin (n + 1)`,
   characterized by single-coordinate step inequalities (`antitone_iff_forall_coord_succ`), with
   exact evaluations $P_0(n) = n + 1$, $P_d(0) = 1$, $P_d(1) = 2$, $P_1(n) = \binom{2n}{n}$, and
   $P_2(2) = 20$.
2. **Box posets, down-set bijection, and $P_d(n) = \mathcal{A}_{d+1, n}$
   (`boxAntichainCount`, `oneIndexedBoxOrderIso`, `lowerSetEquivHighDimPartition`,
   `antichainEquivHighDimPartition`)**:
   `oneIndexedBoxOrderIso` identifies the 1-indexed box $\{1, \dots, n\}^D$ with the 0-indexed box
   `Fin D → Fin n` and reconciles their middle-layer equations. `lowerSetEquivHighDimPartition`
   establishes the explicit slice-height bijection between down-sets of `Fin (d + 1) → Fin n` and
   `HighDimPartition d n` (matching both initial-segment cardinality and shifted slice maximum),
   yielding $\mathcal{A}_{d+1, n} = P_d(n)$ via `Order.Antichain.lowerClosureOrderIso`.
3. **Coordinate-sum grading, cover edges, middle layer $N_{n, D}$, and Sperner bounds
   (`boxRank`, `boxLayer`, `boxMiddleLayerCard`)**:
   `boxRank` and `boxLayer` partition `Fin D → Fin n` into antichain level sets $V_0, \dots,
   V_{(n-1)D}$ satisfying strict rank increase, intermediate saturation, single-coordinate cover
   characterization between $V_i$ and $V_{i+1}$, rank symmetry and unimodality up to the middle
   layer $N_{n, D}$, the Sperner bound $|A| \le N_{n, D}$, and $2^{N_{n, D}} \le
   \mathcal{A}_{D, n}$.

## Main declarations

- `Papers.arxiv_2112_02436.HighDimPartition`,
  `Papers.arxiv_2112_02436.HighDimPartition.equivSubtype`,
  `Papers.arxiv_2112_02436.HighDimPartition.orderIsoOrderHom`,
  `Papers.arxiv_2112_02436.HighDimPartition.equivOrderHom`,
  `Papers.arxiv_2112_02436.antitone_iff_forall_coord_succ`
- `Papers.arxiv_2112_02436.highDimPartitionCount`,
  `Papers.arxiv_2112_02436.highDimPartitionCount_zero_dim`,
  `Papers.arxiv_2112_02436.highDimPartitionCount_zero_right`,
  `Papers.arxiv_2112_02436.highDimPartitionCount_one_right`,
  `Papers.arxiv_2112_02436.highDimPartitionCount_one_dim`,
  `Papers.arxiv_2112_02436.highDimPartitionCount_two_two`
- `Papers.arxiv_2112_02436.boxAntichainCount`,
  `Papers.arxiv_2112_02436.boxAntichainCount_eq_card_lowerSet`,
  `Papers.arxiv_2112_02436.oneIndexedBoxOrderIso`,
  `Papers.arxiv_2112_02436.oneIndexedBoxAntichainOrderIso`,
  `Papers.arxiv_2112_02436.sum_oneIndexedBoxOrderIso_symm_eq_middle_iff`
- `Papers.arxiv_2112_02436.lowerSetEquivHighDimPartition`,
  `Papers.arxiv_2112_02436.lowerSetOrderIsoHighDimPartition`,
  `Papers.arxiv_2112_02436.snoc_mem_iff_lt_lowerSetEquivHighDimPartition`,
  `Papers.arxiv_2112_02436.lowerSetEquivHighDimPartition_apply_eq_sup`,
  `Papers.arxiv_2112_02436.val_lowerSetEquivHighDimPartition_apply_eq_sup`,
  `Papers.arxiv_2112_02436.antichainEquivHighDimPartition`,
  `Papers.arxiv_2112_02436.boxAntichainCount_succ_eq_highDimPartitionCount`,
  `Papers.arxiv_2112_02436.boxAntichainCount_one`,
  `Papers.arxiv_2112_02436.boxAntichainCount_two`
- `Papers.arxiv_2112_02436.boxRank`, `Papers.arxiv_2112_02436.boxLayer`,
  `Papers.arxiv_2112_02436.biUnion_boxLayer_eq_univ`,
  `Papers.arxiv_2112_02436.isAntichain_boxLayer`,
  `Papers.arxiv_2112_02436.mem_biUnion_boxLayer_gt_of_lt`,
  `Papers.arxiv_2112_02436.exists_mem_boxLayer_succ_le_of_lt`,
  `Papers.arxiv_2112_02436.exists_mem_boxLayer_succ_between`,
  `Papers.arxiv_2112_02436.lt_and_mem_boxLayer_succ_iff`,
  `Papers.arxiv_2112_02436.existsUnique_coord_ne_of_lt_boxLayer_succ`,
  `Papers.arxiv_2112_02436.existsUnique_coord_eq_succ_of_lt_boxLayer_succ`
- `Papers.arxiv_2112_02436.boxMiddleLayerCard`,
  `Papers.arxiv_2112_02436.boxMiddleLayerCard_zero_dim`,
  `Papers.arxiv_2112_02436.boxMiddleLayerCard_one_dim`,
  `Papers.arxiv_2112_02436.boxMiddleLayerCard_pos`,
  `Papers.arxiv_2112_02436.boxMiddleLayerCard_two_left`,
  `Papers.arxiv_2112_02436.card_boxLayer_symm`,
  `Papers.arxiv_2112_02436.card_boxLayer_mono_le_half`,
  `Papers.arxiv_2112_02436.card_boxLayer_le_boxMiddleLayerCard`,
  `Papers.arxiv_2112_02436.card_antichain_le_boxMiddleLayerCard`,
  `Papers.arxiv_2112_02436.two_pow_boxMiddleLayerCard_le_boxAntichainCount`,
  `Papers.arxiv_2112_02436.two_pow_boxMiddleLayerCard_le_highDimPartitionCount`
- `Papers.arxiv_2112_02436.exists_antitone_and_not_antitone_fin_two_two`

## Source correspondence

Source file: `main.tex`:

- `main.tex:83, 96–102` ($d$-dimensional partitions $P_d(n)$, coordinate step condition,
  $P_1(n) = \binom{2n}{n}$, $P_2(2) = 20$): `Papers.arxiv_2112_02436.HighDimPartition`,
  `Papers.arxiv_2112_02436.antitone_iff_forall_coord_succ`,
  `Papers.arxiv_2112_02436.highDimPartitionCount`,
  `Papers.arxiv_2112_02436.highDimPartitionCount_zero_dim`,
  `Papers.arxiv_2112_02436.highDimPartitionCount_zero_right`,
  `Papers.arxiv_2112_02436.highDimPartitionCount_one_right`,
  `Papers.arxiv_2112_02436.highDimPartitionCount_one_dim`,
  `Papers.arxiv_2112_02436.highDimPartitionCount_two_two`.
- `main.tex:114–117, 133–137, 148` (box poset $[n]^D$, 1-indexed vs 0-indexed translation,
  down-set slice bijection, $\mathcal{A}_{d+1, n} = P_d(n)$):
  `Papers.arxiv_2112_02436.boxAntichainCount`, `Papers.arxiv_2112_02436.oneIndexedBoxOrderIso`,
  `Papers.arxiv_2112_02436.sum_oneIndexedBoxOrderIso_symm_eq_middle_iff`,
  `Papers.arxiv_2112_02436.lowerSetEquivHighDimPartition`,
  `Papers.arxiv_2112_02436.antichainEquivHighDimPartition`,
  `Papers.arxiv_2112_02436.boxAntichainCount_succ_eq_highDimPartitionCount`.
- `main.tex:116, 148, 166–175, 212, 295` (grading $r(x)$, level sets $V_i$, cover edges between
  $V_i$ and $V_{i+1}$, middle-layer width $N_{n, D}$ at integer rank $\lfloor (n-1)D/2 \rfloor$,
  and Sperner bounds): `Papers.arxiv_2112_02436.boxRank`, `Papers.arxiv_2112_02436.boxLayer`,
  `Papers.arxiv_2112_02436.mem_biUnion_boxLayer_gt_of_lt`,
  `Papers.arxiv_2112_02436.exists_mem_boxLayer_succ_between`,
  `Papers.arxiv_2112_02436.lt_and_mem_boxLayer_succ_iff`,
  `Papers.arxiv_2112_02436.boxMiddleLayerCard`, `Papers.arxiv_2112_02436.card_boxLayer_symm`,
  `Papers.arxiv_2112_02436.card_boxLayer_mono_le_half`,
  `Papers.arxiv_2112_02436.card_boxLayer_le_boxMiddleLayerCard`,
  `Papers.arxiv_2112_02436.card_antichain_le_boxMiddleLayerCard`,
  `Papers.arxiv_2112_02436.two_pow_boxMiddleLayerCard_le_boxAntichainCount`.
-/

@[expose] public section

open OrderDual
open scoped Finset

namespace Papers.arxiv_2112_02436

/-! ### 1. High-dimensional partitions and exact low-dimensional counts -/

/-- An $n \times \dots \times n$ $d$-dimensional partition with entries in $\{0, 1, \dots, n\}$,
represented on the 0-indexed box `Fin d → Fin n` as a coordinatewise antitone function taking
values in `Fin (n + 1)`. -/
structure HighDimPartition (d n : ℕ) where
  /-- Underlying tensor entry map `(Fin d → Fin n) → Fin (n + 1)`. -/
  toFun : (Fin d → Fin n) → Fin (n + 1)
  /-- Coordinatewise antitonicity: `x ≤ y → toFun y ≤ toFun x`. -/
  antitone' : Antitone toFun

namespace HighDimPartition

section Basic

variable {d n : ℕ}

/-- Function-like coercion from `HighDimPartition d n` to `(Fin d → Fin n) → Fin (n + 1)`. -/
instance instFunLike : FunLike (HighDimPartition d n) (Fin d → Fin n) (Fin (n + 1)) where
  coe := HighDimPartition.toFun
  coe_injective A B h := by cases A; cases B; congr

/-- Extensionality for high-dimensional partitions via pointwise entry equality. -/
@[ext]
theorem ext {A B : HighDimPartition d n} (h : ∀ x, A x = B x) : A = B :=
  DFunLike.ext A B h

/-- Coercion `⇑A` agrees with `HighDimPartition.toFun`. -/
@[simp]
theorem toFun_eq_coe (A : HighDimPartition d n) : A.toFun = ⇑A := rfl

/-- Coercing `⟨f, hf⟩` to a function recovers `f`. -/
@[simp]
theorem coe_mk (f : (Fin d → Fin n) → Fin (n + 1)) (hf : Antitone f) :
    ⇑(⟨f, hf⟩ : HighDimPartition d n) = f := rfl

/-- Every `HighDimPartition d n` is coordinatewise antitone. -/
protected theorem antitone (A : HighDimPartition d n) : Antitone A :=
  A.antitone'

/-- Pointwise partial order on `HighDimPartition d n`: `A ≤ B ↔ ∀ x, A x ≤ B x`. -/
instance instPartialOrder : PartialOrder (HighDimPartition d n) :=
  PartialOrder.lift (⇑·) DFunLike.coe_injective

/-- Pointwise characterization of `A ≤ B` on `HighDimPartition d n`. -/
theorem le_def {A B : HighDimPartition d n} : A ≤ B ↔ ∀ x, A x ≤ B x := Iff.rfl

/-- Function coercion reflects and preserves `≤` on `HighDimPartition d n`. -/
@[simp, grind =]
theorem coe_le_coe {A B : HighDimPartition d n} :
    (⇑A : (Fin d → Fin n) → Fin (n + 1)) ≤ ⇑B ↔ A ≤ B := Iff.rfl

/-- Least high-dimensional partition with all entries equal to `0`. -/
instance instOrderBot : OrderBot (HighDimPartition d n) where
  bot := ⟨fun _ ↦ 0, antitone_const⟩
  bot_le _ _ := Fin.zero_le _

/-- Greatest high-dimensional partition with all entries equal to `n` (`Fin.last n`). -/
instance instOrderTop : OrderTop (HighDimPartition d n) where
  top := ⟨fun _ ↦ Fin.last n, antitone_const⟩
  le_top _ _ := Fin.le_last _

/-- Default `Inhabited` instance given by the zero partition `⊥`. -/
instance instInhabited : Inhabited (HighDimPartition d n) := ⟨⊥⟩

/-- Explicit constructor formula for `⊥ : HighDimPartition d n`. -/
theorem bot_def : (⊥ : HighDimPartition d n) = ⟨fun _ ↦ 0, antitone_const⟩ := rfl

/-- Evaluating `⊥ : HighDimPartition d n` at any `x` yields `0`. -/
@[simp, grind =]
theorem bot_apply (x : Fin d → Fin n) : (⊥ : HighDimPartition d n) x = 0 := rfl

/-- Explicit constructor formula for `⊤ : HighDimPartition d n`. -/
theorem top_def : (⊤ : HighDimPartition d n) = ⟨fun _ ↦ Fin.last n, antitone_const⟩ := rfl

/-- Evaluating `⊤ : HighDimPartition d n` at any `x` yields `Fin.last n`. -/
@[simp, grind =]
theorem top_apply (x : Fin d → Fin n) : (⊤ : HighDimPartition d n) x = Fin.last n := rfl

/-- Decidable equality on `HighDimPartition d n` induced by function extensionality. -/
instance instDecidableEq : DecidableEq (HighDimPartition d n) :=
  fun A B ↦ decidable_of_iff (⇑A = ⇑B) DFunLike.coe_fn_eq

/-- Canonical equivalence between `HighDimPartition d n` and the subtype of antitone tensors
`(Fin d → Fin n) → Fin (n + 1)`. -/
def equivSubtype (d n : ℕ) :
    HighDimPartition d n ≃ {f : (Fin d → Fin n) → Fin (n + 1) // Antitone f} where
  toFun A := ⟨⇑A, A.antitone⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `HighDimPartition.equivSubtype`. -/
theorem equivSubtype_def (d n : ℕ) :
    equivSubtype d n = ⟨fun A ↦ ⟨⇑A, A.antitone⟩, fun f ↦ ⟨f.1, f.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Underlying function of `equivSubtype d n A`. -/
@[simp]
theorem coe_equivSubtype_apply (A : HighDimPartition d n) :
    ((equivSubtype d n A : {f : (Fin d → Fin n) → Fin (n + 1) // Antitone f}) :
      (Fin d → Fin n) → Fin (n + 1)) = ⇑A := rfl

/-- Pointwise evaluation of `(equivSubtype d n).symm`. -/
@[simp]
theorem equivSubtype_symm_apply (f : {f : (Fin d → Fin n) → Fin (n + 1) // Antitone f})
    (x : Fin d → Fin n) : (equivSubtype d n).symm f x = f.1 x := rfl

/-- Order isomorphism between `HighDimPartition d n` and monotone maps
`(Fin d → Fin n)ᵒᵈ →o Fin (n + 1)`. -/
def orderIsoOrderHom (d n : ℕ) :
    HighDimPartition d n ≃o ((Fin d → Fin n)ᵒᵈ →o Fin (n + 1)) where
  toFun A := ⟨fun x ↦ A (ofDual x), fun _ _ h ↦ A.antitone h⟩
  invFun f := ⟨fun x ↦ f (toDual x), fun _ _ h ↦ f.monotone h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h x ↦ h (toDual x), fun h x ↦ h (ofDual x)⟩

/-- Equivalence between `HighDimPartition d n` and `((Fin d → Fin n)ᵒᵈ →o Fin (n + 1))`. -/
def equivOrderHom (d n : ℕ) : HighDimPartition d n ≃ ((Fin d → Fin n)ᵒᵈ →o Fin (n + 1)) :=
  (orderIsoOrderHom d n).toEquiv

/-- Definitional unfolding of `HighDimPartition.equivOrderHom`. -/
theorem equivOrderHom_def (d n : ℕ) :
    equivOrderHom d n = (orderIsoOrderHom d n).toEquiv := rfl

/-- Pointwise evaluation of `orderIsoOrderHom d n`. -/
@[simp]
theorem orderIsoOrderHom_apply (A : HighDimPartition d n) (x : (Fin d → Fin n)ᵒᵈ) :
    orderIsoOrderHom d n A x = A (ofDual x) := rfl

/-- Pointwise evaluation of `(orderIsoOrderHom d n).symm`. -/
@[simp]
theorem orderIsoOrderHom_symm_apply (f : (Fin d → Fin n)ᵒᵈ →o Fin (n + 1)) (x : Fin d → Fin n) :
    (orderIsoOrderHom d n).symm f x = f (toDual x) := rfl

/-- Pointwise evaluation of `equivOrderHom d n`. -/
@[simp]
theorem equivOrderHom_apply (A : HighDimPartition d n) (x : (Fin d → Fin n)ᵒᵈ) :
    equivOrderHom d n A x = A (ofDual x) := rfl

/-- Pointwise evaluation of `(equivOrderHom d n).symm`. -/
@[simp]
theorem equivOrderHom_symm_apply (f : (Fin d → Fin n)ᵒᵈ →o Fin (n + 1)) (x : Fin d → Fin n) :
    (equivOrderHom d n).symm f x = f (toDual x) := rfl

/-- Computable `Fintype` instance on `HighDimPartition d n` transferred from the subtype of
antitone functions `(Fin d → Fin n) → Fin (n + 1)`. -/
instance instFintype (d n : ℕ) : Fintype (HighDimPartition d n) :=
  let dec : DecidablePred (Antitone : ((Fin d → Fin n) → Fin (n + 1)) → Prop) :=
    fun f ↦ inferInstanceAs (Decidable (∀ a b, a ≤ b → f b ≤ f a))
  @Fintype.ofEquiv _ _ (@Subtype.fintype _ Antitone dec inferInstance) (equivSubtype d n).symm

/-- Whenever `n ≥ 1` (`[NeZero n]`), `HighDimPartition d n` has at least two distinct elements
(`⊥` and `⊤`). -/
instance instNontrivial (d : ℕ) {n : ℕ} [NeZero n] : Nontrivial (HighDimPartition d n) := by
  refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
  have hval := congrArg (fun A : HighDimPartition d n ↦ (A (fun _ ↦ ⟨0, NeZero.pos n⟩) : ℕ)) h
  simp only [bot_apply, Fin.val_zero, top_apply, Fin.val_last] at hval
  exact NeZero.ne n hval.symm

/-- Order isomorphism `HighDimPartition 0 n ≃o Fin (n + 1)` evaluating on the unique empty tuple. -/
def zeroDimOrderIso (n : ℕ) : HighDimPartition 0 n ≃o Fin (n + 1) where
  toFun A := A Fin.elim0
  invFun k := ⟨fun _ ↦ k, antitone_const⟩
  left_inv A := ext fun x ↦ congrArg A (Subsingleton.elim Fin.elim0 x)
  right_inv _ := rfl
  map_rel_iff' :=
    ⟨fun h x ↦ Subsingleton.elim x Fin.elim0 ▸ h, fun h ↦ h Fin.elim0⟩

/-- Unique `HighDimPartition d 0` when the entry range is `{0}` (`Fin 1`). -/
instance instUniqueZeroRight (d : ℕ) : Unique (HighDimPartition d 0) where
  default := ⊥
  uniq A := ext fun x ↦ Fin.ext (by have := (A x).isLt; omega)

/-- Order isomorphism `HighDimPartition d 1 ≃o Fin 2` evaluating on the unique point of
`Fin d → Fin 1`. -/
def oneRightOrderIso (d : ℕ) : HighDimPartition d 1 ≃o Fin 2 where
  toFun A := A 0
  invFun k := ⟨fun _ ↦ k, antitone_const⟩
  left_inv A := ext fun x ↦ congrArg A (Subsingleton.elim 0 x)
  right_inv _ := rfl
  map_rel_iff' :=
    ⟨fun h x ↦ Subsingleton.elim x 0 ▸ h, fun h ↦ h 0⟩

end Basic

end HighDimPartition

/-- Coordinate-step characterization of antitone tensors on `Fin d → Fin n`: a map
`A : (Fin d → Fin n) → α` into any preorder is antitone if and only if incrementing any single
coordinate `t` (when `(x t : ℕ) + 1 < n`) never increases `A`. -/
theorem antitone_iff_forall_coord_succ {α : Type*} [Preorder α] {d n : ℕ}
    {A : (Fin d → Fin n) → α} :
    Antitone A ↔
      ∀ (x : Fin d → Fin n) (t : Fin d) (h : (x t : ℕ) + 1 < n),
        A (Function.update x t ⟨(x t : ℕ) + 1, h⟩) ≤ A x := by
  refine ⟨fun hA x t h ↦ hA fun s ↦ ?_, fun hstep x y hxy ↦ ?_⟩
  · by_cases hst : s = t
    · subst hst; simp only [Function.update_self]; exact Nat.le_succ (x s : ℕ)
    · rw [Function.update_of_ne hst]
  · suffices ∀ k : ℕ, ∀ z : Fin d → Fin n, z ≤ y →
        ∑ s : Fin d, ((y s : ℕ) - (z s : ℕ)) = k → A y ≤ A z from
      this (∑ s : Fin d, ((y s : ℕ) - (x s : ℕ))) x hxy rfl
    intro k
    induction k with
    | zero =>
      intro z hzy hsum
      have heq : z = y := by
        funext s
        have hs0 : (y s : ℕ) - (z s : ℕ) = 0 :=
          Finset.sum_eq_zero_iff.mp hsum s (Finset.mem_univ s)
        have hzs : (z s : ℕ) ≤ (y s : ℕ) := hzy s
        exact Fin.ext (by omega)
      subst heq
      exact le_rfl
    | succ k ih =>
      intro z hzy hsum
      have hex : ∃ t : Fin d, (y t : ℕ) - (z t : ℕ) ≠ 0 := by
        by_contra hall
        push Not at hall
        have hzero : ∑ s : Fin d, ((y s : ℕ) - (z s : ℕ)) = 0 :=
          Finset.sum_eq_zero fun s _ ↦ hall s
        omega
      obtain ⟨t, ht⟩ := hex
      have hzt_lt : (z t : ℕ) < (y t : ℕ) := by omega
      have hlt_n : (z t : ℕ) + 1 < n := lt_of_le_of_lt hzt_lt (y t).isLt
      let z' : Fin d → Fin n := Function.update z t ⟨(z t : ℕ) + 1, hlt_n⟩
      have hz'y : z' ≤ y := fun s ↦ by
        by_cases hst : s = t
        · subst hst; simp only [z', Function.update_self]; exact hzt_lt
        · simp only [z', Function.update_of_ne hst]; exact hzy s
      have hsum' : ∑ s : Fin d, ((y s : ℕ) - (z' s : ℕ)) = k := by
        have h1 := Finset.add_sum_erase Finset.univ (fun s ↦ (y s : ℕ) - (z s : ℕ))
          (Finset.mem_univ t)
        have h2 := Finset.add_sum_erase Finset.univ (fun s ↦ (y s : ℕ) - (z' s : ℕ))
          (Finset.mem_univ t)
        have herase :
            ∑ s ∈ Finset.univ.erase t, ((y s : ℕ) - (z' s : ℕ)) =
              ∑ s ∈ Finset.univ.erase t, ((y s : ℕ) - (z s : ℕ)) :=
          Finset.sum_congr rfl fun s hs ↦ by
            simp only [z', Function.update_of_ne (Finset.ne_of_mem_erase hs)]
        have hzt' : (z' t : ℕ) = (z t : ℕ) + 1 := by simp [z']
        omega
      exact (ih z' hz'y hsum').trans (hstep z t hlt_n)

/-- The number $P_d(n)$ of $n \times \dots \times n$ $d$-dimensional partitions with entries in
$\{0, 1, \dots, n\}$. -/
def highDimPartitionCount (d n : ℕ) : ℕ :=
  Fintype.card (HighDimPartition d n)

/-- Definitional unfolding of `Papers.arxiv_2112_02436.highDimPartitionCount`. -/
theorem highDimPartitionCount_def (d n : ℕ) :
    highDimPartitionCount d n = Fintype.card (HighDimPartition d n) := rfl

/-- `highDimPartitionCount d n` coincides with `Nat.card (HighDimPartition d n)`. -/
theorem highDimPartitionCount_eq_natCard (d n : ℕ) :
    highDimPartitionCount d n = Nat.card (HighDimPartition d n) :=
  Nat.card_eq_fintype_card.symm

/-- Zero-dimensional partitions correspond to a single entry in `{0, …, n}`, so $P_0(n) = n + 1$. -/
@[simp]
theorem highDimPartitionCount_zero_dim (n : ℕ) : highDimPartitionCount 0 n = n + 1 := by
  rw [highDimPartitionCount_def, Fintype.card_congr (HighDimPartition.zeroDimOrderIso n).toEquiv,
    Fintype.card_fin]

/-- With entry range `{0}` (`n = 0`), there is a unique $d$-dimensional partition ($P_d(0) = 1$). -/
@[simp]
theorem highDimPartitionCount_zero_right (d : ℕ) : highDimPartitionCount d 0 = 1 := by
  rw [highDimPartitionCount_def, Fintype.card_unique]

/-- On the $1 \times \dots \times 1$ box (`n = 1`), every $d$-dimensional partition with entries in
`{0, 1}` is determined by its single entry, so $P_d(1) = 2$. -/
@[simp]
theorem highDimPartitionCount_one_right (d : ℕ) : highDimPartitionCount d 1 = 2 := by
  rw [highDimPartitionCount_def, Fintype.card_congr (HighDimPartition.oneRightOrderIso d).toEquiv,
    Fintype.card_fin]

private lemma strictMono_val_sub_of_orderEmb {n : ℕ} (g : Fin n ↪o Fin (2 * n)) :
    (∀ i : Fin n, (i : ℕ) ≤ (g i : ℕ) ∧ (g i : ℕ) ≤ n + (i : ℕ)) ∧
      ∀ ⦃i j : Fin n⦄, i ≤ j → (g i : ℕ) - (i : ℕ) ≤ (g j : ℕ) - (j : ℕ) := by
  let f : ℕ → ℕ := fun m ↦ if hm : m < n then (g ⟨m, hm⟩ : ℕ) else 2 * n + m
  have hf_strict : StrictMono f := fun a b hab ↦ by
    dsimp only [f]
    split_ifs with ha hb hb
    · exact g.strictMono (show (⟨a, ha⟩ : Fin n) < ⟨b, hb⟩ from hab)
    · have hlt := (g ⟨a, ha⟩).isLt; omega
    · omega
    · omega
  have hf_add : ∀ a k : ℕ, f a + k ≤ f (a + k) := by
    intro a k
    induction k with
    | zero => simp
    | succ k ih =>
      have hlt : f (a + k) < f (a + (k + 1)) := hf_strict (Nat.lt_succ_self (a + k))
      omega
  have hf_eq : ∀ i : Fin n, f (i : ℕ) = (g i : ℕ) := fun i ↦ by
    simp [f, i.isLt]
  refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
  · have h0 := hf_add 0 (i : ℕ)
    rw [Nat.zero_add, hf_eq i] at h0
    omega
  · have hn1 : n - 1 < n := Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos
    let topIdx : Fin n := ⟨n - 1, hn1⟩
    have hstep := hf_add (i : ℕ) (n - 1 - (i : ℕ))
    have hsum : (i : ℕ) + (n - 1 - (i : ℕ)) = (topIdx : ℕ) := by
      have hi := i.isLt; dsimp only [topIdx]; omega
    rw [hsum, hf_eq i, hf_eq topIdx] at hstep
    have htop := (g topIdx).isLt
    have hi := i.isLt
    omega
  · have hstep := hf_add (i : ℕ) ((j : ℕ) - (i : ℕ))
    have hij_val : (i : ℕ) ≤ (j : ℕ) := hij
    have hsum : (i : ℕ) + ((j : ℕ) - (i : ℕ)) = (j : ℕ) := Nat.add_sub_of_le hij_val
    rw [hsum, hf_eq i, hf_eq j] at hstep
    have h0 := hf_add 0 (i : ℕ)
    rw [Nat.zero_add, hf_eq i] at h0
    omega

private def oneDimOrderEmbEquiv (n : ℕ) : HighDimPartition 1 n ≃ (Fin n ↪o Fin (2 * n)) where
  toFun A :=
    { toFun := fun i ↦
        ⟨(A (fun _ ↦ i.rev) : ℕ) + (i : ℕ), by
          have hA := (A (fun _ ↦ i.rev)).isLt
          have hi := i.isLt
          omega⟩
      inj' := fun i j hij ↦ by
        have hij_val : (A (fun _ ↦ i.rev) : ℕ) + (i : ℕ) = (A (fun _ ↦ j.rev) : ℕ) + (j : ℕ) :=
          congrArg Fin.val hij
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · have hrev : (fun _ : Fin 1 ↦ j.rev) ≤ fun _ ↦ i.rev :=
            fun _ ↦ (Fin.rev_lt_rev.mpr hlt).le
          have hle : (A (fun _ ↦ i.rev) : ℕ) ≤ (A (fun _ ↦ j.rev) : ℕ) := A.antitone hrev
          have hlt' : (i : ℕ) < (j : ℕ) := hlt
          omega
        · rfl
        · have hrev : (fun _ : Fin 1 ↦ i.rev) ≤ fun _ ↦ j.rev :=
            fun _ ↦ (Fin.rev_lt_rev.mpr hgt).le
          have hle : (A (fun _ ↦ j.rev) : ℕ) ≤ (A (fun _ ↦ i.rev) : ℕ) := A.antitone hrev
          have hgt' : (j : ℕ) < (i : ℕ) := hgt
          omega
      map_rel_iff' := by
        intro i j
        refine ⟨fun h ↦ ?_, fun hij ↦ ?_⟩
        · by_contra hji
          have hgt : j < i := lt_of_not_ge hji
          have hrev : (fun _ : Fin 1 ↦ i.rev) ≤ fun _ ↦ j.rev :=
            fun _ ↦ (Fin.rev_lt_rev.mpr hgt).le
          have hle : (A (fun _ ↦ j.rev) : ℕ) ≤ (A (fun _ ↦ i.rev) : ℕ) := A.antitone hrev
          have hval : (A (fun _ ↦ i.rev) : ℕ) + (i : ℕ) ≤ (A (fun _ ↦ j.rev) : ℕ) + (j : ℕ) := h
          have hgt' : (j : ℕ) < (i : ℕ) := hgt
          omega
        · have hrev : (fun _ : Fin 1 ↦ j.rev) ≤ fun _ ↦ i.rev :=
            fun _ ↦ Fin.rev_anti hij
          have hle : (A (fun _ ↦ i.rev) : ℕ) ≤ (A (fun _ ↦ j.rev) : ℕ) := A.antitone hrev
          have hij' : (i : ℕ) ≤ (j : ℕ) := hij
          change (A (fun _ ↦ i.rev) : ℕ) + (i : ℕ) ≤ (A (fun _ ↦ j.rev) : ℕ) + (j : ℕ)
          omega }
  invFun g :=
    { toFun := fun x ↦
        ⟨(g (x 0).rev : ℕ) - ((x 0).rev : ℕ), by
          have hb := (strictMono_val_sub_of_orderEmb g).1 (x 0).rev
          omega⟩
      antitone' := fun x y hxy ↦ by
        change (g (y 0).rev : ℕ) - ((y 0).rev : ℕ) ≤ (g (x 0).rev : ℕ) - ((x 0).rev : ℕ)
        exact (strictMono_val_sub_of_orderEmb g).2 (Fin.rev_anti (hxy 0)) }
  left_inv A := by
    ext x
    have hx : (fun _ : Fin 1 ↦ (x 0).rev.rev) = x := funext fun i ↦ by
      rw [Subsingleton.elim i 0, Fin.rev_rev]
    change ((A (fun _ ↦ (x 0).rev.rev) : ℕ) + ((x 0).rev : ℕ)) - ((x 0).rev : ℕ) = (A x : ℕ)
    rw [hx]
    omega
  right_inv g := by
    ext i
    have hb := (strictMono_val_sub_of_orderEmb g).1 i
    change ((g i.rev.rev : ℕ) - (i.rev.rev : ℕ)) + (i : ℕ) = (g i : ℕ)
    rw [Fin.rev_rev]
    omega

/-- Exact count of 1-dimensional (line) partitions inside an $n \times n$ Young box:
$P_1(n) = \binom{2n}{n}$. -/
theorem highDimPartitionCount_one_dim (n : ℕ) :
    highDimPartitionCount 1 n = (2 * n).choose n := by
  rw [highDimPartitionCount_def, Fintype.card_congr (oneDimOrderEmbEquiv n), ← Finset.card_univ]
  have hbij :
      #(Finset.univ : Finset (Fin n ↪o Fin (2 * n))) =
        #((Finset.univ : Finset (Fin (2 * n))).powersetCard n) := by
    refine Finset.card_bij (fun g _ ↦ Finset.univ.map g.toEmbedding) ?_ ?_ ?_
    · intro g _
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩
    · intro g₁ _ g₂ _ heq
      have hcard : #(Finset.univ.map g₁.toEmbedding) = n := by
        rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hu₁ : g₁ = (Finset.univ.map g₁.toEmbedding).orderEmbOfFin hcard :=
        DFunLike.coe_injective (Finset.orderEmbOfFin_unique hcard
          (fun i ↦ Finset.mem_map_of_mem _ (Finset.mem_univ i)) g₁.strictMono)
      have hu₂ : g₂ = (Finset.univ.map g₁.toEmbedding).orderEmbOfFin hcard :=
        DFunLike.coe_injective (Finset.orderEmbOfFin_unique hcard
          (fun i ↦ heq ▸ Finset.mem_map_of_mem _ (Finset.mem_univ i)) g₂.strictMono)
      exact hu₁.trans hu₂.symm
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      refine ⟨S.orderEmbOfFin hS.2, Finset.mem_univ _, ?_⟩
      ext x
      simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact evaluation $P_2(2) = 20$ (MacMahon's plane-partition box formula at $n = 2$). -/
theorem highDimPartitionCount_two_two : highDimPartitionCount 2 2 = 20 := by
  decide

/-! ### 2. Box poset, 1-indexed translation, down-sets, and $P_d(n) = \mathcal{A}_{d+1, n}$ -/

/-- The total number $\mathcal{A}_{D, n}$ of antichains in the $D$-dimensional box poset
`Fin D → Fin n`. -/
noncomputable def boxAntichainCount (D n : ℕ) : ℕ :=
  Nat.card (Order.Antichain (Fin D → Fin n))

/-- Definitional unfolding of `Papers.arxiv_2112_02436.boxAntichainCount`. -/
theorem boxAntichainCount_def (D n : ℕ) :
    boxAntichainCount D n = Nat.card (Order.Antichain (Fin D → Fin n)) := rfl

/-- `boxAntichainCount D n` equals `Fintype.card (Order.Antichain (Fin D → Fin n))`. -/
theorem boxAntichainCount_eq_card (D n : ℕ) :
    boxAntichainCount D n = Fintype.card (Order.Antichain (Fin D → Fin n)) := by
  rw [boxAntichainCount_def, Nat.card_eq_fintype_card]

/-- By antichain/down-set duality on finite posets, `boxAntichainCount D n` equals the number of
lower sets (down-sets) in `Fin D → Fin n`. -/
theorem boxAntichainCount_eq_card_lowerSet (D n : ℕ) :
    boxAntichainCount D n = Fintype.card (LowerSet (Fin D → Fin n)) := by
  rw [boxAntichainCount_def, Order.Antichain.natCard_eq_natCard_lowerSet, Nat.card_eq_fintype_card]

/-- Explicit bijection between `Order.Antichain (Fin D → Fin n)` and the subtype of `Finset`
antichains `{A : Finset (Fin D → Fin n) // IsAntichain (· ≤ ·) (A : Set (Fin D → Fin n))}`. -/
noncomputable def antichainEquivFinsetSubtype (D n : ℕ) :
    Order.Antichain (Fin D → Fin n) ≃
      {A : Finset (Fin D → Fin n) // IsAntichain (· ≤ ·) (A : Set (Fin D → Fin n))} where
  toFun A := ⟨(A : Set (Fin D → Fin n)).toFinite.toFinset, by
    rw [Set.Finite.coe_toFinset]; exact A.isAntichain⟩
  invFun A := ⟨(A.1 : Set (Fin D → Fin n)), A.2⟩
  left_inv A := by ext x; simp
  right_inv A := by ext x; simp

/-- Coordinatewise translation order isomorphism `(Fin D → Finset.Icc 1 n) ≃o (Fin D → Fin n)`
identifying the 1-indexed box $\{1, \dots, n\}^D$ with the 0-indexed box $\{0, \dots, n - 1\}^D$
for every `D n : ℕ`. -/
def oneIndexedBoxOrderIso (D n : ℕ) :
    (Fin D → Finset.Icc 1 n) ≃o (Fin D → Fin n) where
  toFun x i := ⟨(x i : ℕ) - 1, by
    have hx := Finset.mem_Icc.mp (x i).2
    omega⟩
  invFun y i := ⟨(y i : ℕ) + 1, Finset.mem_Icc.mpr ⟨by omega, by have := (y i).isLt; omega⟩⟩
  left_inv x := funext fun i ↦ Subtype.ext <| by
    have hx := (Finset.mem_Icc.mp (x i).2).1
    dsimp only
    omega
  right_inv y := funext fun i ↦ Fin.ext <| by
    dsimp only
    omega
  map_rel_iff' := by
    intro x₁ x₂
    refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
    · have hi : (x₁ i : ℕ) - 1 ≤ (x₂ i : ℕ) - 1 := h i
      have hx₁ := (Finset.mem_Icc.mp (x₁ i).2).1
      have hx₂ := (Finset.mem_Icc.mp (x₂ i).2).1
      change (x₁ i : ℕ) ≤ (x₂ i : ℕ)
      omega
    · have hi : (x₁ i : ℕ) ≤ (x₂ i : ℕ) := h i
      change (x₁ i : ℕ) - 1 ≤ (x₂ i : ℕ) - 1
      omega

/-- Forward map of `Papers.arxiv_2112_02436.oneIndexedBoxOrderIso`. -/
theorem oneIndexedBoxOrderIso_def (D n : ℕ) :
    (oneIndexedBoxOrderIso D n : (Fin D → Finset.Icc 1 n) → (Fin D → Fin n)) =
      fun x i ↦ ⟨(x i : ℕ) - 1, by have := Finset.mem_Icc.mp (x i).2; omega⟩ := rfl

/-- Coordinatewise `ℕ`-value of `oneIndexedBoxOrderIso D n x i`. -/
@[simp, grind =]
theorem val_oneIndexedBoxOrderIso_apply (D n : ℕ) (x : Fin D → Finset.Icc 1 n) (i : Fin D) :
    (oneIndexedBoxOrderIso D n x i : ℕ) = (x i : ℕ) - 1 := rfl

/-- Coordinatewise `ℕ`-value of `(oneIndexedBoxOrderIso D n).symm y i`. -/
@[simp, grind =]
theorem val_oneIndexedBoxOrderIso_symm_apply (D n : ℕ) (y : Fin D → Fin n) (i : Fin D) :
    (((oneIndexedBoxOrderIso D n).symm y i : Finset.Icc 1 n) : ℕ) = (y i : ℕ) + 1 := rfl

/-- Induced order isomorphism between antichains of the 1-indexed box $\{1, \dots, n\}^D$ and
antichains of the 0-indexed box `Fin D → Fin n`. -/
def oneIndexedBoxAntichainOrderIso (D n : ℕ) :
    Order.Antichain (Fin D → Finset.Icc 1 n) ≃o Order.Antichain (Fin D → Fin n) :=
  Order.Antichain.mapOrderIso (oneIndexedBoxOrderIso D n)

/-- Definitional unfolding of `Papers.arxiv_2112_02436.oneIndexedBoxAntichainOrderIso`. -/
theorem oneIndexedBoxAntichainOrderIso_def (D n : ℕ) :
    oneIndexedBoxAntichainOrderIso D n =
      Order.Antichain.mapOrderIso (oneIndexedBoxOrderIso D n) := rfl

/-- Antichain count invariance between $\{1, \dots, n\}^D$ and `Fin D → Fin n`. -/
theorem natCard_antichain_oneIndexedBox (D n : ℕ) :
    Nat.card (Order.Antichain (Fin D → Finset.Icc 1 n)) = boxAntichainCount D n :=
  Nat.card_congr (oneIndexedBoxAntichainOrderIso D n).toEquiv

/-- Coordinate-sum shift identity under `oneIndexedBoxOrderIso.symm`: shifting each coordinate from
`{0, …, n - 1}` to `{1, …, n}` adds `D` to the sum of coordinates. -/
theorem sum_oneIndexedBoxOrderIso_symm (D n : ℕ) (y : Fin D → Fin n) :
    ∑ i : Fin D, (((oneIndexedBoxOrderIso D n).symm y i : Finset.Icc 1 n) : ℕ) =
      (∑ i : Fin D, (y i : ℕ)) + D := by
  simp [Finset.sum_add_distrib]

/-- Equivalence of the 1-indexed middle-layer equation $\sum_{i=1}^D x_i = \lfloor D(n+1)/2 \rfloor$
and the 0-indexed equation $\sum_{i=1}^D y_i = \lfloor (n-1)D/2 \rfloor$ for `1 ≤ n`. -/
theorem sum_oneIndexedBoxOrderIso_symm_eq_middle_iff {D n : ℕ} (hn : 1 ≤ n) (y : Fin D → Fin n) :
    ∑ i : Fin D, (((oneIndexedBoxOrderIso D n).symm y i : Finset.Icc 1 n) : ℕ) =
      (D * (n + 1)) / 2 ↔
    ∑ i : Fin D, (y i : ℕ) = ((n - 1) * D) / 2 := by
  rw [sum_oneIndexedBoxOrderIso_symm]
  have hmul : D * (n + 1) = (n - 1) * D + D * 2 := by
    calc D * (n + 1) = D * (n - 1 + 2) := by congr 1; omega
      _ = D * (n - 1) + D * 2 := Nat.mul_add D (n - 1) 2
      _ = (n - 1) * D + D * 2 := by rw [Nat.mul_comm D (n - 1)]
  rw [hmul, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
  omega

private lemma mem_filter_iff_lt_card_of_downward {n : ℕ} {S : Finset (Fin n)}
    (hdown : ∀ s₁ s₂ : Fin n, s₁ ≤ s₂ → s₂ ∈ S → s₁ ∈ S) (s : Fin n) :
    s ∈ S ↔ (s : ℕ) < #S := by
  have hcard_le : #S ≤ n := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S
  have hsub : (Finset.univ.filter fun t : Fin n ↦ (t : ℕ) < #S) ⊆ S := by
    intro s₀ hs₀
    rw [Finset.mem_filter] at hs₀
    by_contra hs₀_not
    have hlt_all : ∀ t ∈ S, (t : ℕ) < (s₀ : ℕ) := fun t ht ↦ by
      by_contra hge
      exact hs₀_not (hdown s₀ t (Nat.not_lt.mp hge) ht)
    have hmap_sub : S.map ⟨Fin.val, Fin.val_injective⟩ ⊆ Finset.range (s₀ : ℕ) := by
      intro m hm
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hm
      exact Finset.mem_range.mpr (hlt_all t ht)
    have hle := Finset.card_le_card hmap_sub
    rw [Finset.card_map, Finset.card_range] at hle
    exact absurd hs₀.2 (not_lt_of_ge hle)
  have hcard_eq : #(Finset.univ.filter fun t : Fin n ↦ (t : ℕ) < #S) = #S := by
    have hbij : (Finset.univ.filter fun t : Fin n ↦ (t : ℕ) < #S).map
        ⟨Fin.val, Fin.val_injective⟩ = Finset.range #S := by
      ext m
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_range]
      exact ⟨fun ⟨t, ht, hm⟩ ↦ hm ▸ ht, fun hm ↦ ⟨⟨m, lt_of_lt_of_le hm hcard_le⟩, hm, rfl⟩⟩
    simpa only [Finset.card_map, Finset.card_range] using congrArg Finset.card hbij
  have heq : S = Finset.univ.filter fun t : Fin n ↦ (t : ℕ) < #S :=
    (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)).symm
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
    iff_of_eq (congrArg (s ∈ ·) heq)

private lemma snoc_mem_iff_lt_natCard_slice {d n : ℕ}
    (B : LowerSet (Fin (d + 1) → Fin n)) (x : Fin d → Fin n) (s : Fin n) :
    Fin.snoc x s ∈ B ↔ (s : ℕ) < Nat.card {t : Fin n // Fin.snoc x t ∈ B} := by
  classical
  have hcard : Nat.card {t : Fin n // Fin.snoc x t ∈ B} =
      #(Finset.univ.filter fun t : Fin n ↦ Fin.snoc x t ∈ B) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard, ← mem_filter_iff_lt_card_of_downward (fun s₁ s₂ hs₁₂ hs₂ ↦ by
    rw [Finset.mem_filter] at hs₂ ⊢
    refine ⟨Finset.mem_univ _, B.lower (fun i ↦ ?_) hs₂.2⟩
    exact Fin.lastCases (by simpa using hs₁₂) (fun j ↦ by simp) i)]
  simp

/-- Explicit slice-height bijection between down-sets `LowerSet (Fin (d + 1) → Fin n)` and
$d$-dimensional partitions `HighDimPartition d n`, sending a down-set `B` to its last-coordinate
slice height `x ↦ #{s : Fin n | Fin.snoc x s ∈ B}` and a partition `A` to
`{z : Fin (d + 1) → Fin n | (z (Fin.last d) : ℕ) < (A (Fin.init z) : ℕ)}`. -/
noncomputable def lowerSetEquivHighDimPartition (d n : ℕ) :
    LowerSet (Fin (d + 1) → Fin n) ≃ HighDimPartition d n where
  toFun B :=
    { toFun := fun x ↦
        ⟨Nat.card {s : Fin n // Fin.snoc x s ∈ B}, by
          have hle : Nat.card {s : Fin n // Fin.snoc x s ∈ B} ≤ Nat.card (Fin n) :=
            Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
          rw [Nat.card_fin] at hle
          omega⟩
      antitone' := fun x y hxy ↦ by
        change Nat.card {s : Fin n // Fin.snoc y s ∈ B} ≤
          Nat.card {s : Fin n // Fin.snoc x s ∈ B}
        refine Nat.card_le_card_of_injective
          (fun s ↦ ⟨s.1, B.lower (fun i ↦ ?_) s.2⟩)
          (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        exact Fin.lastCases (by simp) (fun j ↦ by simpa using hxy j) i }
  invFun A :=
    { carrier := {z : Fin (d + 1) → Fin n | (z (Fin.last d) : ℕ) < (A (Fin.init z) : ℕ)}
      lower' := fun z₁ z₂ hz hz₁ ↦ by
        simp only [Set.mem_ofPred_eq] at hz₁ ⊢
        have hinit : Fin.init z₂ ≤ Fin.init z₁ := fun j ↦ hz j.castSucc
        have hA : (A (Fin.init z₁) : ℕ) ≤ (A (Fin.init z₂) : ℕ) := A.antitone hinit
        have hlast : (z₂ (Fin.last d) : ℕ) ≤ (z₁ (Fin.last d) : ℕ) := hz (Fin.last d)
        omega }
  left_inv B := by
    ext z
    change (z (Fin.last d) : ℕ) < Nat.card {s : Fin n // Fin.snoc (Fin.init z) s ∈ B} ↔ z ∈ B
    rw [← snoc_mem_iff_lt_natCard_slice, Fin.snoc_init_self]
  right_inv A := by
    ext x
    let invA : LowerSet (Fin (d + 1) → Fin n) :=
      { carrier := {z : Fin (d + 1) → Fin n | (z (Fin.last d) : ℕ) < (A (Fin.init z) : ℕ)}
        lower' := fun z₁ z₂ hz hz₁ ↦ by
          simp only [Set.mem_ofPred_eq] at hz₁ ⊢
          have hinit : Fin.init z₂ ≤ Fin.init z₁ := fun j ↦ hz j.castSucc
          have hA : (A (Fin.init z₁) : ℕ) ≤ (A (Fin.init z₂) : ℕ) := A.antitone hinit
          have hlast : (z₂ (Fin.last d) : ℕ) ≤ (z₁ (Fin.last d) : ℕ) := hz (Fin.last d)
          omega }
    change Nat.card {s : Fin n // Fin.snoc x s ∈ invA} = (A x : ℕ)
    have hmem : ∀ s : Fin n, Fin.snoc x s ∈ invA ↔ (s : ℕ) < (A x : ℕ) := fun s ↦ by
      change ((@Fin.snoc d (fun _ ↦ Fin n) x s) (Fin.last d) : ℕ) <
        (A (Fin.init (@Fin.snoc d (fun _ ↦ Fin n) x s)) : ℕ) ↔ (s : ℕ) < (A x : ℕ)
      simp only [Fin.snoc_last, Fin.init_snoc]
    rw [Nat.card_congr (Equiv.subtypeEquivRight hmem), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    have hA_le : (A x : ℕ) ≤ n := Nat.le_of_lt_succ (A x).isLt
    have hbij : (Finset.univ.filter fun s : Fin n ↦ (s : ℕ) < (A x : ℕ)).map
        ⟨Fin.val, Fin.val_injective⟩ = Finset.range (A x : ℕ) := by
      ext m
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_range]
      exact ⟨fun ⟨s, hs, hm⟩ ↦ hm ▸ hs, fun hm ↦ ⟨⟨m, lt_of_lt_of_le hm hA_le⟩, hm, rfl⟩⟩
    simpa only [Finset.card_map, Finset.card_range] using congrArg Finset.card hbij

/-- Slice-cardinality evaluation of `lowerSetEquivHighDimPartition d n B x`. -/
@[simp, grind =]
theorem val_lowerSetEquivHighDimPartition_apply (d n : ℕ)
    (B : LowerSet (Fin (d + 1) → Fin n)) (x : Fin d → Fin n) :
    (lowerSetEquivHighDimPartition d n B x : ℕ) =
      Nat.card {s : Fin n // Fin.snoc x s ∈ B} := rfl

/-- `Finset.filter` cardinality formula for `lowerSetEquivHighDimPartition d n B x`. -/
theorem val_lowerSetEquivHighDimPartition_apply_eq_card_filter (d n : ℕ)
    (B : LowerSet (Fin (d + 1) → Fin n)) [DecidablePred (· ∈ B)] (x : Fin d → Fin n) :
    (lowerSetEquivHighDimPartition d n B x : ℕ) =
      #(Finset.univ.filter fun s : Fin n ↦ Fin.snoc x s ∈ B) := by
  rw [val_lowerSetEquivHighDimPartition_apply, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Membership characterization for `(lowerSetEquivHighDimPartition d n).symm A`. -/
@[simp, grind =]
theorem mem_lowerSetEquivHighDimPartition_symm_iff {d n : ℕ}
    {A : HighDimPartition d n} {z : Fin (d + 1) → Fin n} :
    z ∈ (lowerSetEquivHighDimPartition d n).symm A ↔
      (z (Fin.last d) : ℕ) < (A (Fin.init z) : ℕ) := Iff.rfl

/-- Carrier set of `(lowerSetEquivHighDimPartition d n).symm A`. -/
@[simp]
theorem coe_lowerSetEquivHighDimPartition_symm_apply (d n : ℕ) (A : HighDimPartition d n) :
    (((lowerSetEquivHighDimPartition d n).symm A : LowerSet (Fin (d + 1) → Fin n)) :
        Set (Fin (d + 1) → Fin n)) =
      {z : Fin (d + 1) → Fin n | (z (Fin.last d) : ℕ) < (A (Fin.init z) : ℕ)} := rfl

/-- Initial-segment characterization of the slice bijection: `Fin.snoc x s ∈ B` holds if and only
if `(s : ℕ) < (lowerSetEquivHighDimPartition d n B x : ℕ)`. -/
theorem snoc_mem_iff_lt_lowerSetEquivHighDimPartition {d n : ℕ}
    (B : LowerSet (Fin (d + 1) → Fin n)) (x : Fin d → Fin n) (s : Fin n) :
    Fin.snoc x s ∈ B ↔ (s : ℕ) < (lowerSetEquivHighDimPartition d n B x : ℕ) := by
  conv_lhs => rw [← (lowerSetEquivHighDimPartition d n).symm_apply_apply B]
  rw [mem_lowerSetEquivHighDimPartition_symm_iff, Fin.snoc_last, Fin.init_snoc]

/-- Order isomorphism lifting `lowerSetEquivHighDimPartition`: inclusion of down-sets corresponds
to pointwise inequality of $d$-dimensional partitions. -/
noncomputable def lowerSetOrderIsoHighDimPartition (d n : ℕ) :
    LowerSet (Fin (d + 1) → Fin n) ≃o HighDimPartition d n where
  toEquiv := lowerSetEquivHighDimPartition d n
  map_rel_iff' := by
    intro B₁ B₂
    refine ⟨fun h z hz ↦ ?_, fun h x ↦ ?_⟩
    · have hle : (lowerSetEquivHighDimPartition d n B₁ (Fin.init z) : ℕ) ≤
          (lowerSetEquivHighDimPartition d n B₂ (Fin.init z) : ℕ) := h (Fin.init z)
      have hz₁ : Fin.snoc (Fin.init z) (z (Fin.last d)) ∈ B₁ := by simpa [Fin.snoc_init_self]
      have hlt₁ := (snoc_mem_iff_lt_lowerSetEquivHighDimPartition B₁ (Fin.init z)
        (z (Fin.last d))).mp hz₁
      have hz₂ := (snoc_mem_iff_lt_lowerSetEquivHighDimPartition B₂ (Fin.init z)
        (z (Fin.last d))).mpr (lt_of_lt_of_le hlt₁ hle)
      simpa [Fin.snoc_init_self] using hz₂
    · change (lowerSetEquivHighDimPartition d n B₁ x : ℕ) ≤
        (lowerSetEquivHighDimPartition d n B₂ x : ℕ)
      rw [val_lowerSetEquivHighDimPartition_apply, val_lowerSetEquivHighDimPartition_apply]
      exact Nat.card_le_card_of_injective (fun s ↦ ⟨s.1, h s.2⟩)
        (fun _ _ hab ↦ Subtype.ext (Subtype.mk.inj hab))

/-- `lowerSetOrderIsoHighDimPartition` has `lowerSetEquivHighDimPartition` as its underlying
equivalence. -/
theorem lowerSetOrderIsoHighDimPartition_def (d n : ℕ) :
    (lowerSetOrderIsoHighDimPartition d n).toEquiv = lowerSetEquivHighDimPartition d n := rfl

/-- `lowerSetEquivHighDimPartition` equals `(lowerSetOrderIsoHighDimPartition d n).toEquiv`. -/
theorem lowerSetEquivHighDimPartition_def (d n : ℕ) :
    lowerSetEquivHighDimPartition d n = (lowerSetOrderIsoHighDimPartition d n).toEquiv := rfl

/-- Shifted slice-supremum formula matching $A_{i_1, \dots, i_d} = \max \{s \mid (x, s) \in B\}$
(with empty supremum equal to `⊥ = 0` in `Fin (n + 1)`). -/
theorem lowerSetEquivHighDimPartition_apply_eq_sup (d n : ℕ)
    (B : LowerSet (Fin (d + 1) → Fin n)) [DecidablePred (· ∈ B)] (x : Fin d → Fin n) :
    lowerSetEquivHighDimPartition d n B x =
      (Finset.univ.filter fun s : Fin n ↦ Fin.snoc x s ∈ B).sup Fin.succ := by
  apply le_antisymm
  · rcases eq_or_ne (lowerSetEquivHighDimPartition d n B x : ℕ) 0 with h0 | hpos
    · have hbot : lowerSetEquivHighDimPartition d n B x = 0 := Fin.ext h0
      rw [hbot]
      exact Fin.zero_le _
    · have hlt_n : (lowerSetEquivHighDimPartition d n B x : ℕ) - 1 < n := by
        have := (lowerSetEquivHighDimPartition d n B x).isLt
        omega
      let s₀ : Fin n := ⟨(lowerSetEquivHighDimPartition d n B x : ℕ) - 1, hlt_n⟩
      have hs₀ : s₀ ∈ Finset.univ.filter fun s : Fin n ↦ Fin.snoc x s ∈ B := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, (snoc_mem_iff_lt_lowerSetEquivHighDimPartition B x s₀).mpr ?_⟩
        change (lowerSetEquivHighDimPartition d n B x : ℕ) - 1 <
          (lowerSetEquivHighDimPartition d n B x : ℕ)
        omega
      have hsucc : s₀.succ = lowerSetEquivHighDimPartition d n B x := by
        apply Fin.ext
        change ((lowerSetEquivHighDimPartition d n B x : ℕ) - 1) + 1 =
          (lowerSetEquivHighDimPartition d n B x : ℕ)
        omega
      exact hsucc ▸ Finset.le_sup hs₀
  · refine Finset.sup_le fun s hs ↦ ?_
    rw [Finset.mem_filter] at hs
    have hlt := (snoc_mem_iff_lt_lowerSetEquivHighDimPartition B x s).mp hs.2
    change (s : ℕ) + 1 ≤ (lowerSetEquivHighDimPartition d n B x : ℕ)
    omega

/-- `ℕ`-valued shifted slice-supremum formula `(lowerSetEquivHighDimPartition d n B x : ℕ) =
(Finset.univ.filter ...).sup (fun s ↦ (s : ℕ) + 1)`, evaluating to `0` on an empty slice. -/
theorem val_lowerSetEquivHighDimPartition_apply_eq_sup (d n : ℕ)
    (B : LowerSet (Fin (d + 1) → Fin n)) [DecidablePred (· ∈ B)] (x : Fin d → Fin n) :
    (lowerSetEquivHighDimPartition d n B x : ℕ) =
      (Finset.univ.filter fun s : Fin n ↦ Fin.snoc x s ∈ B).sup fun s ↦ (s : ℕ) + 1 := by
  let S := Finset.univ.filter fun s : Fin n ↦ Fin.snoc x s ∈ B
  rw [congrArg Fin.val (lowerSetEquivHighDimPartition_apply_eq_sup d n B x)]
  rcases S.eq_empty_or_nonempty with hS | hne
  · change ((S.sup Fin.succ : Fin (n + 1)) : ℕ) = S.sup fun s ↦ (s : ℕ) + 1
    rw [hS, Finset.sup_empty, Finset.sup_empty]
    rfl
  · refine le_antisymm ?_ (Finset.sup_le fun s hs ↦ ?_)
    · obtain ⟨s, hs, hmax⟩ := S.exists_mem_eq_sup hne Fin.succ
      change ((S.sup Fin.succ : Fin (n + 1)) : ℕ) ≤ S.sup fun t ↦ (t : ℕ) + 1
      rw [hmax]
      exact Finset.le_sup (f := fun t : Fin n ↦ (t : ℕ) + 1) hs
    · exact Finset.le_sup (f := Fin.succ) hs

/-- Order isomorphism between `Order.Antichain (Fin (d + 1) → Fin n)` and `HighDimPartition d n`
obtained by composing `Order.Antichain.lowerClosureOrderIso` with
`lowerSetOrderIsoHighDimPartition`. -/
noncomputable def antichainOrderIsoHighDimPartition (d n : ℕ) :
    Order.Antichain (Fin (d + 1) → Fin n) ≃o HighDimPartition d n :=
  (Order.Antichain.lowerClosureOrderIso (α := Fin (d + 1) → Fin n)).trans
    (lowerSetOrderIsoHighDimPartition d n)

/-- Bijection between antichains in `Fin (d + 1) → Fin n` and $d$-dimensional partitions
`HighDimPartition d n`. -/
noncomputable def antichainEquivHighDimPartition (d n : ℕ) :
    Order.Antichain (Fin (d + 1) → Fin n) ≃ HighDimPartition d n :=
  (antichainOrderIsoHighDimPartition d n).toEquiv

/-- Definitional unfolding of `Papers.arxiv_2112_02436.antichainEquivHighDimPartition`. -/
theorem antichainEquivHighDimPartition_def (d n : ℕ) :
    antichainEquivHighDimPartition d n =
      (Order.Antichain.lowerClosureOrderIso (α := Fin (d + 1) → Fin n)).toEquiv.trans
        (lowerSetEquivHighDimPartition d n) := rfl

/-- Evaluation of `antichainEquivHighDimPartition` via `lowerClosure`. -/
@[simp]
theorem antichainEquivHighDimPartition_apply (d n : ℕ)
    (A : Order.Antichain (Fin (d + 1) → Fin n)) :
    antichainEquivHighDimPartition d n A =
      lowerSetEquivHighDimPartition d n (lowerClosure (A : Set (Fin (d + 1) → Fin n))) := rfl

/-- Evaluation of `(antichainEquivHighDimPartition d n).symm` via `LowerSet.maximalAntichain`. -/
@[simp]
theorem antichainEquivHighDimPartition_symm_apply (d n : ℕ) (P : HighDimPartition d n) :
    (antichainEquivHighDimPartition d n).symm P =
      ((lowerSetEquivHighDimPartition d n).symm P).maximalAntichain := rfl

/-- Fundamental identity $\mathcal{A}_{d+1, n} = P_d(n)$: the number of antichains in the
$(d+1)$-dimensional box `Fin (d + 1) → Fin n` equals `highDimPartitionCount d n`. -/
@[simp]
theorem boxAntichainCount_succ_eq_highDimPartitionCount (d n : ℕ) :
    boxAntichainCount (d + 1) n = highDimPartitionCount d n := by
  rw [boxAntichainCount_def, highDimPartitionCount_eq_natCard]
  exact Nat.card_congr (antichainEquivHighDimPartition d n)

/-- On the 1-dimensional chain `Fin 1 → Fin n`, there are `n + 1` antichains (`∅` and the `n`
singletons): $\mathcal{A}_{1, n} = n + 1$. -/
theorem boxAntichainCount_one (n : ℕ) : boxAntichainCount 1 n = n + 1 := by
  rw [boxAntichainCount_succ_eq_highDimPartitionCount 0 n, highDimPartitionCount_zero_dim]

/-- On the 2-dimensional box `Fin 2 → Fin n`, the number of antichains equals $\binom{2n}{n}$. -/
theorem boxAntichainCount_two (n : ℕ) : boxAntichainCount 2 n = (2 * n).choose n := by
  rw [boxAntichainCount_succ_eq_highDimPartitionCount 1 n, highDimPartitionCount_one_dim]

/-- Dedekind's number $M(3) = \mathcal{A}_{3, 2} = 20$ via $P_2(2) = 20$. -/
theorem boxAntichainCount_three_two : boxAntichainCount 3 2 = 20 := by
  rw [boxAntichainCount_succ_eq_highDimPartitionCount 2 2, highDimPartitionCount_two_two]

/-! ### 3. Grading $r(x)$, level sets $V_i$, cover edges, middle layer $N_{n, D}$, and Sperner -/

/-- Coordinate-sum rank function $r(x) = \sum_{i=1}^D x_i$ on the 0-indexed box `Fin D → Fin n`. -/
def boxRank {D n : ℕ} (x : Fin D → Fin n) : ℕ :=
  ∑ i : Fin D, (x i : ℕ)

/-- Definitional unfolding of `Papers.arxiv_2112_02436.boxRank`. -/
theorem boxRank_def {D n : ℕ} : (boxRank : (Fin D → Fin n) → ℕ) = fun x ↦ ∑ i, (x i : ℕ) := rfl

/-- Coordinate-sum evaluation of `boxRank x`. -/
@[simp, grind =]
theorem boxRank_apply {D n : ℕ} (x : Fin D → Fin n) : boxRank x = ∑ i : Fin D, (x i : ℕ) := rfl

/-- `boxRank` is monotone with respect to the coordinatewise order on `Fin D → Fin n`. -/
theorem boxRank_mono {D n : ℕ} : Monotone (boxRank : (Fin D → Fin n) → ℕ) :=
  fun _ _ hxy ↦ Finset.sum_le_sum fun i _ ↦ hxy i

/-- `boxRank` is strictly monotone with respect to the strict coordinatewise order `x < y`. -/
theorem boxRank_strictMono {D n : ℕ} : StrictMono (boxRank : (Fin D → Fin n) → ℕ) := by
  intro x y hxy
  rcases Pi.lt_def.mp hxy with ⟨hle, i₀, hi₀⟩
  exact Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩

/-- Every vector `x : Fin D → Fin n` has coordinate-sum rank at most `(n - 1) * D`. -/
theorem boxRank_le_mul {D n : ℕ} (x : Fin D → Fin n) : boxRank x ≤ (n - 1) * D := by
  calc boxRank x = ∑ i : Fin D, (x i : ℕ) := rfl
    _ ≤ ∑ _i : Fin D, (n - 1) := Finset.sum_le_sum fun i _ ↦ Nat.le_sub_one_of_lt (x i).isLt
    _ = D * (n - 1) := by simp
    _ = (n - 1) * D := Nat.mul_comm D (n - 1)

/-- Effect of updating a single coordinate `t` on `boxRank`. -/
theorem boxRank_update {D n : ℕ} (x : Fin D → Fin n) (t : Fin D) (a : Fin n) :
    boxRank (Function.update x t a) + (x t : ℕ) = boxRank x + (a : ℕ) := by
  have h1 := Finset.add_sum_erase Finset.univ (fun s ↦ (Function.update x t a s : ℕ))
    (Finset.mem_univ t)
  have h2 := Finset.add_sum_erase Finset.univ (fun s ↦ (x s : ℕ)) (Finset.mem_univ t)
  have herase :
      ∑ s ∈ Finset.univ.erase t, (Function.update x t a s : ℕ) =
        ∑ s ∈ Finset.univ.erase t, (x s : ℕ) :=
    Finset.sum_congr rfl fun s hs ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
  rw [Function.update_self] at h1
  rw [boxRank_apply, boxRank_apply]
  omega

/-- Incrementing coordinate `t` by `1` increases `boxRank` by `1`. -/
theorem boxRank_update_succ {D n : ℕ} (x : Fin D → Fin n) (t : Fin D) (h : (x t : ℕ) + 1 < n) :
    boxRank (Function.update x t ⟨(x t : ℕ) + 1, h⟩) = boxRank x + 1 := by
  have hup := boxRank_update x t ⟨(x t : ℕ) + 1, h⟩
  dsimp only at hup
  omega

/-- Bridge identifying `boxRank` on `Fin D → Fin (s + 1)` with `Order.chainProdRank`. -/
theorem boxRank_eq_chainProdRank {D s : ℕ} (x : Fin D → Fin (s + 1)) :
    boxRank x = Order.chainProdRank (fun _ : Fin D ↦ s) x := by
  rw [boxRank_apply, Order.chainProdRank_def]

/-- The $i$-th level set $V_i = \{x \in [n]^D \mid r(x) = i\}$ of `Fin D → Fin n`. -/
def boxLayer (D n i : ℕ) : Finset (Fin D → Fin n) :=
  Order.rankLayer boxRank i

/-- Definitional unfolding of `Papers.arxiv_2112_02436.boxLayer`. -/
theorem boxLayer_def (D n i : ℕ) : boxLayer D n i = Order.rankLayer boxRank i := rfl

/-- Membership characterization for `boxLayer D n i`. -/
@[simp, grind =]
theorem mem_boxLayer_iff {D n i : ℕ} {x : Fin D → Fin n} :
    x ∈ boxLayer D n i ↔ boxRank x = i :=
  Order.mem_rankLayer_iff

/-- Distinct level sets $V_i$ and $V_j$ (`i ≠ j`) are disjoint. -/
theorem disjoint_boxLayer (D n : ℕ) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (boxLayer D n i) (boxLayer D n j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  exact hij ((mem_boxLayer_iff.mp hxi).symm.trans (mem_boxLayer_iff.mp hxj))

/-- Level sets `boxLayer D n` form a pairwise-disjoint family over any index set. -/
theorem pairwiseDisjoint_boxLayer (D n : ℕ) (S : Set ℕ) :
    S.PairwiseDisjoint (boxLayer D n) :=
  fun _ _ _ _ hij ↦ disjoint_boxLayer D n hij

/-- Every level set `boxLayer D n i` above `(n - 1) * D` is empty. -/
theorem boxLayer_eq_empty_of_gt {D n i : ℕ} (hi : (n - 1) * D < i) :
    boxLayer D n i = ∅ := by
  ext x
  simp only [mem_boxLayer_iff, Finset.notMem_empty, iff_false]
  have hle := boxRank_le_mul x
  omega

/-- Partition identity $[n]^D = \bigsqcup_{i=0}^{(n-1)D} V_i$: the disjoint union of
`boxLayer D n i` over `i ∈ Finset.range ((n - 1) * D + 1)` equals `Finset.univ`. -/
theorem biUnion_boxLayer_eq_univ (D n : ℕ) :
    (Finset.range ((n - 1) * D + 1)).biUnion (boxLayer D n) = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_boxLayer_iff, Finset.mem_univ, iff_true]
  exact ⟨∑ k : Fin D, (x k : ℕ), Nat.lt_succ_of_le (boxRank_le_mul x), rfl⟩

/-- The sum of the level-set cardinalities `#(boxLayer D n i)` over `0 ≤ i ≤ (n - 1) * D` equals
`n ^ D`. -/
theorem sum_card_boxLayer (D n : ℕ) :
    ∑ i ∈ Finset.range ((n - 1) * D + 1), #(boxLayer D n i) = n ^ D := by
  rw [← Finset.card_biUnion (pairwiseDisjoint_boxLayer D n _), biUnion_boxLayer_eq_univ,
    Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fin]

/-- Every level set $V_i$ (`boxLayer D n i`) is an antichain in `Fin D → Fin n`. -/
theorem isAntichain_boxLayer (D n i : ℕ) :
    IsAntichain (· ≤ ·) (boxLayer D n i : Set (Fin D → Fin n)) :=
  Order.isAntichain_rankLayer (fun _ _ hxy ↦ boxRank_strictMono hxy) i

/-- First grading property: if `x ∈ V_i` and `x < y`, then `y ∈ V_j` for some `j > i`. -/
theorem mem_biUnion_boxLayer_gt_of_lt {D n i : ℕ} {x y : Fin D → Fin n}
    (hx : x ∈ boxLayer D n i) (hxy : x < y) :
    ∃ j > i, y ∈ boxLayer D n j := by
  refine ⟨boxRank y, ?_, mem_boxLayer_iff.mpr rfl⟩
  have hlt := boxRank_strictMono hxy
  have hxi := mem_boxLayer_iff.mp hx
  omega

/-- Single-step upward interpolation: if `x ∈ V_i` and `x < y`, there exists `z ∈ V_{i+1}` with
`x < z` and `z ≤ y`. -/
theorem exists_mem_boxLayer_succ_le_of_lt {D n i : ℕ} {x y : Fin D → Fin n}
    (hx : x ∈ boxLayer D n i) (hxy : x < y) :
    ∃ z ∈ boxLayer D n (i + 1), x < z ∧ z ≤ y := by
  rcases Pi.lt_def.mp hxy with ⟨hle, t, ht⟩
  have ht_val : (x t : ℕ) < (y t : ℕ) := ht
  have hlt_n : (x t : ℕ) + 1 < n := lt_of_le_of_lt ht_val (y t).isLt
  let z : Fin D → Fin n := Function.update x t ⟨(x t : ℕ) + 1, hlt_n⟩
  refine ⟨z, ?_, ?_, ?_⟩
  · rw [mem_boxLayer_iff, boxRank_update_succ x t hlt_n, mem_boxLayer_iff.mp hx]
  · rw [Pi.lt_def]
    refine ⟨fun s ↦ ?_, t, ?_⟩
    · by_cases hst : s = t
      · subst hst; simp only [z, Function.update_self]; exact Nat.le_succ (x s : ℕ)
      · simp only [z, Function.update_of_ne hst]; exact le_rfl
    · simp only [z, Function.update_self]; exact Nat.lt_succ_self (x t : ℕ)
  · intro s
    by_cases hst : s = t
    · subst hst; simp only [z, Function.update_self]; exact ht_val
    · simp only [z, Function.update_of_ne hst]; exact hle s

/-- Second grading property: if `x < y` with `x ∈ V_i`, `y ∈ V_j`, and `i + 1 < j`, then there
exists `z ∈ V_{i+1}` satisfying `x < z < y`. -/
theorem exists_mem_boxLayer_succ_between {D n i j : ℕ} {x y : Fin D → Fin n}
    (hxy : x < y) (hx : x ∈ boxLayer D n i) (hy : y ∈ boxLayer D n j) (hij : i + 1 < j) :
    ∃ z ∈ boxLayer D n (i + 1), x < z ∧ z < y := by
  obtain ⟨z, hz, hxz, hzy⟩ := exists_mem_boxLayer_succ_le_of_lt hx hxy
  refine ⟨z, hz, hxz, lt_of_le_of_ne hzy fun heq ↦ ?_⟩
  have hrz := mem_boxLayer_iff.mp hz
  have hry := mem_boxLayer_iff.mp hy
  rw [heq] at hrz
  omega

/-- Single-coordinate cover characterization between consecutive level sets `V_i` and `V_{i+1}`:
for `v ∈ V_i` and `u ∈ V_{i+1}`, `v < u` holds if and only if `u` increments `v` by `1` in some
coordinate `t : Fin D` and agrees with `v` in all other coordinates. -/
theorem lt_and_mem_boxLayer_succ_iff {D n i : ℕ} {v u : Fin D → Fin n}
    (hv : v ∈ boxLayer D n i) (hu : u ∈ boxLayer D n (i + 1)) :
    v < u ↔ ∃ t : Fin D, (u t : ℕ) = (v t : ℕ) + 1 ∧ ∀ s ≠ t, u s = v s := by
  refine ⟨fun hvu ↦ ?_, fun ⟨t, hut, hother⟩ ↦ ?_⟩
  · rcases Pi.lt_def.mp hvu with ⟨hle, t, ht⟩
    have ht_val : (v t : ℕ) + 1 ≤ (u t : ℕ) := ht
    have hrv : ∑ s : Fin D, (v s : ℕ) = i := mem_boxLayer_iff.mp hv
    have hru : ∑ s : Fin D, (u s : ℕ) = i + 1 := mem_boxLayer_iff.mp hu
    have h1 := Finset.add_sum_erase Finset.univ (fun s ↦ (v s : ℕ)) (Finset.mem_univ t)
    have h2 := Finset.add_sum_erase Finset.univ (fun s ↦ (u s : ℕ)) (Finset.mem_univ t)
    have hsum_le :
        ∑ s ∈ Finset.univ.erase t, (v s : ℕ) ≤ ∑ s ∈ Finset.univ.erase t, (u s : ℕ) :=
      Finset.sum_le_sum fun s _ ↦ hle s
    have hut_eq : (u t : ℕ) = (v t : ℕ) + 1 := by omega
    have hsum_eq :
        ∑ s ∈ Finset.univ.erase t, (u s : ℕ) = ∑ s ∈ Finset.univ.erase t, (v s : ℕ) := by omega
    refine ⟨t, hut_eq, fun s hst ↦ ?_⟩
    by_contra hne
    have hslt : (v s : ℕ) < (u s : ℕ) :=
      lt_of_le_of_ne (hle s) (fun hv_eq ↦ hne (Fin.ext hv_eq.symm))
    have hstrict := Finset.sum_lt_sum (f := fun r : Fin D ↦ (v r : ℕ))
      (g := fun r : Fin D ↦ (u r : ℕ)) (fun r _ ↦ hle r)
      ⟨s, Finset.mem_erase.mpr ⟨hst, Finset.mem_univ s⟩, hslt⟩
    omega
  · rw [Pi.lt_def]
    refine ⟨fun s ↦ ?_, t, ?_⟩
    · by_cases hst : s = t
      · subst hst; change (v s : ℕ) ≤ (u s : ℕ); omega
      · rw [hother s hst]
    · change (v t : ℕ) < (u t : ℕ); omega

/-- For any cover edge `v < u` with `v ∈ V_i` and `u ∈ V_{i+1}`, there is a unique coordinate
`t : Fin D` at which `u t ≠ v t`. -/
theorem existsUnique_coord_ne_of_lt_boxLayer_succ {D n i : ℕ} {v u : Fin D → Fin n}
    (hv : v ∈ boxLayer D n i) (hu : u ∈ boxLayer D n (i + 1)) (hvu : v < u) :
    ∃! t : Fin D, u t ≠ v t := by
  obtain ⟨t, hut, hother⟩ := (lt_and_mem_boxLayer_succ_iff hv hu).mp hvu
  refine ⟨t, fun heq ↦ by have := congrArg Fin.val heq; omega, fun s hs ↦ ?_⟩
  by_contra hst
  exact hs (hother s hst)

/-- For any cover edge `v < u` with `v ∈ V_i` and `u ∈ V_{i+1}`, there is a unique coordinate
`t : Fin D` satisfying `(u t : ℕ) = (v t : ℕ) + 1`. -/
theorem existsUnique_coord_eq_succ_of_lt_boxLayer_succ {D n i : ℕ} {v u : Fin D → Fin n}
    (hv : v ∈ boxLayer D n i) (hu : u ∈ boxLayer D n (i + 1)) (hvu : v < u) :
    ∃! t : Fin D, (u t : ℕ) = (v t : ℕ) + 1 := by
  obtain ⟨t, hut, hother⟩ := (lt_and_mem_boxLayer_succ_iff hv hu).mp hvu
  refine ⟨t, hut, fun s hs ↦ ?_⟩
  by_contra hst
  have hsv := congrArg Fin.val (hother s hst)
  omega

/-- Width $N_{n, D}$ of the middle layer of `[n]^D`, defined as the cardinality of
$V_{\lfloor (n-1)D/2 \rfloor}$. -/
def boxMiddleLayerCard (n D : ℕ) : ℕ :=
  #(boxLayer D n (((n - 1) * D) / 2))

/-- Definitional unfolding of `Papers.arxiv_2112_02436.boxMiddleLayerCard`. -/
theorem boxMiddleLayerCard_def (n D : ℕ) :
    boxMiddleLayerCard n D = #(boxLayer D n (((n - 1) * D) / 2)) := rfl

/-- In dimension `D = 0`, the middle layer consists of the unique empty tuple, so $N_{n, 0} = 1$. -/
@[simp]
theorem boxMiddleLayerCard_zero_dim (n : ℕ) : boxMiddleLayerCard n 0 = 1 := by
  have heq : boxLayer 0 n (((n - 1) * 0) / 2) = {Fin.elim0} := by
    ext x
    simp [Subsingleton.elim x Fin.elim0]
  rw [boxMiddleLayerCard_def, heq, Finset.card_singleton]

/-- In dimension `D = 1` for `1 ≤ n`, each level set is a singleton, so $N_{n, 1} = 1$. -/
@[simp]
theorem boxMiddleLayerCard_one_dim {n : ℕ} (hn : 1 ≤ n) : boxMiddleLayerCard n 1 = 1 := by
  have hlt : (n - 1) / 2 < n := by omega
  have heq : boxLayer 1 n (((n - 1) * 1) / 2) = {fun _ ↦ ⟨(n - 1) / 2, hlt⟩} := by
    ext x
    simp only [Nat.mul_one, mem_boxLayer_iff, boxRank_apply, Fin.sum_univ_one,
      Finset.mem_singleton]
    exact ⟨fun h ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]; exact Fin.ext h,
      fun h ↦ by simp [h]⟩
  rw [boxMiddleLayerCard_def, heq, Finset.card_singleton]

private lemma boxLayer_succ_eq_rankLayer_chainProd (D s k : ℕ) :
    boxLayer D (s + 1) k = Order.rankLayer (Order.chainProdRank (fun _ : Fin D ↦ s)) k := by
  rw [boxLayer_def, funext boxRank_eq_chainProdRank]

/-- Existence of a symmetric chain decomposition of `Fin D → Fin n` with respect to `boxRank` and
top rank `(n - 1) * D` whenever `1 ≤ n`. -/
theorem exists_isSymmetricChainDecomp_boxRank {D n : ℕ} (hn : 1 ≤ n) :
    ∃ 𝒞 : Finset (Finset (Fin D → Fin n)),
      Order.IsSymmetricChainDecomp boxRank ((n - 1) * D) 𝒞 := by
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  obtain ⟨𝒞, h𝒞⟩ := Order.exists_isSymmetricChainDecomp_chainProd (fun _ : Fin D ↦ s)
  have hrank : (Order.chainProdRank (fun _ : Fin D ↦ s)) = boxRank :=
    funext fun x ↦ (boxRank_eq_chainProdRank x).symm
  have htop : (∑ _i : Fin D, s) = (s + 1 - 1) * D := by
    simp [Nat.mul_comm]
  rw [hrank, htop] at h𝒞
  exact ⟨𝒞, h𝒞⟩

/-- Whenever `1 ≤ n`, the middle layer of `[n]^D` is nonempty (`0 < boxMiddleLayerCard n D`). -/
theorem boxMiddleLayerCard_pos {n : ℕ} (hn : 1 ≤ n) (D : ℕ) :
    0 < boxMiddleLayerCard n D := by
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  rw [boxMiddleLayerCard_def, boxLayer_succ_eq_rankLayer_chainProd,
    Order.card_rankLayer_chainProdRank_eq_card_boundedWeakCompositions, Finset.card_pos,
    Combinatorics.boundedWeakCompositions_nonempty_iff]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    add_tsub_cancel_right]
  rw [Nat.mul_comm D s]
  exact Nat.div_le_self (s * D) 2

/-- For `n = 2` (the Boolean hypercube `{0, 1}^D`), the $k$-th level set has cardinality
`D.choose k`. -/
theorem card_boxLayer_two_right (D k : ℕ) :
    #(boxLayer D 2 k) = D.choose k := by
  rw [boxLayer_succ_eq_rankLayer_chainProd D 1 k,
    Order.card_rankLayer_chainProdRank_eq_card_boundedWeakCompositions,
    Combinatorics.card_boundedWeakCompositions_const_one, Fintype.card_fin]

/-- For `n = 2`, the middle-layer width $N_{2, D}$ equals the central binomial coefficient
$\binom{D}{\lfloor D/2 \rfloor}$. -/
theorem boxMiddleLayerCard_two_left (D : ℕ) :
    boxMiddleLayerCard 2 D = D.choose (D / 2) := by
  simpa [boxMiddleLayerCard_def] using card_boxLayer_two_right D (D / 2)

/-- Rank symmetry of box level sets: `#(boxLayer D n ((n - 1) * D - i)) = #(boxLayer D n i)` for
all `i ≤ (n - 1) * D`. -/
theorem card_boxLayer_symm {D n i : ℕ} (hi : i ≤ (n - 1) * D) :
    #(boxLayer D n ((n - 1) * D - i)) = #(boxLayer D n i) := by
  rcases n with _ | s
  · have hi0 : i = 0 := by simpa using hi
    subst hi0
    simp
  · obtain ⟨𝒞, h𝒞⟩ := exists_isSymmetricChainDecomp_boxRank (D := D) (Nat.succ_pos s)
    exact (h𝒞.card_rankLayer_symm hi).symm

/-- Unimodal monotonicity of box level sets up to the middle rank `((n - 1) * D) / 2`. -/
theorem card_boxLayer_mono_le_half {D n i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ ((n - 1) * D) / 2) :
    #(boxLayer D n i) ≤ #(boxLayer D n j) := by
  rcases n with _ | s
  · have hj0 : j = 0 := by simpa using hj
    have hi0 : i = 0 := by omega
    subst hi0 hj0
    exact le_rfl
  · obtain ⟨𝒞, h𝒞⟩ := exists_isSymmetricChainDecomp_boxRank (D := D) (Nat.succ_pos s)
    exact h𝒞.card_rankLayer_mono_le_half hij hj

/-- Unimodal antitonicity of box level sets above the middle rank `((n - 1) * D) / 2`. -/
theorem card_boxLayer_anti_ge_half {D n i j : ℕ} (hi : ((n - 1) * D) / 2 ≤ i)
    (hij : i ≤ j) (hj : j ≤ (n - 1) * D) :
    #(boxLayer D n j) ≤ #(boxLayer D n i) := by
  rcases n with _ | s
  · have hj0 : j = 0 := by simpa using hj
    have hi0 : i = 0 := by omega
    subst hi0 hj0
    exact le_rfl
  · obtain ⟨𝒞, h𝒞⟩ := exists_isSymmetricChainDecomp_boxRank (D := D) (Nat.succ_pos s)
    exact h𝒞.card_rankLayer_anti_ge_half hi hij hj

/-- Every level set $V_i$ has cardinality at most the middle-layer width
`boxMiddleLayerCard n D`. -/
theorem card_boxLayer_le_boxMiddleLayerCard (D n i : ℕ) :
    #(boxLayer D n i) ≤ boxMiddleLayerCard n D := by
  rcases n with _ | s
  · rcases D with _ | D'
    · rcases eq_or_ne i 0 with rfl | hi
      · exact le_rfl
      · rw [boxLayer_eq_empty_of_gt (by omega), Finset.card_empty]
        exact Nat.zero_le _
    · have hempty : IsEmpty (Fin (D' + 1) → Fin 0) := ⟨fun x ↦ Fin.elim0 (x 0)⟩
      simp [Subsingleton.elim (boxLayer (D' + 1) 0 i) ∅, boxMiddleLayerCard_def]
  · obtain ⟨𝒞, h𝒞⟩ := exists_isSymmetricChainDecomp_boxRank (D := D) (Nat.succ_pos s)
    exact h𝒞.card_rankLayer_le_middle i

/-- **Sperner property of the box poset $[n]^D$** (de Bruijn–van Ebbenhorst Tengbergen–Kruyswijk):
every finite antichain `A : Finset (Fin D → Fin n)` has size at most `boxMiddleLayerCard n D`. -/
theorem card_antichain_le_boxMiddleLayerCard {D n : ℕ} {A : Finset (Fin D → Fin n)}
    (hA : IsAntichain (· ≤ ·) (A : Set (Fin D → Fin n))) :
    #A ≤ boxMiddleLayerCard n D := by
  rcases n with _ | s
  · rcases D with _ | D'
    · rw [boxMiddleLayerCard_zero_dim]
      exact le_trans (Finset.card_le_univ A) (by simp)
    · have hempty : IsEmpty (Fin (D' + 1) → Fin 0) := ⟨fun x ↦ Fin.elim0 (x 0)⟩
      rw [Finset.eq_empty_of_isEmpty A, Finset.card_empty]
      exact Nat.zero_le _
  · obtain ⟨𝒞, h𝒞⟩ := exists_isSymmetricChainDecomp_boxRank (D := D) (Nat.succ_pos s)
    exact h𝒞.card_antichain_le hA

/-- Trivial middle-layer subset lower bound $2^{N_{n, D}} \le \mathcal{A}_{D, n}$, valid for all
`D n : ℕ` because every subset of the middle layer `boxLayer D n (((n - 1) * D) / 2)` is an
antichain. -/
theorem two_pow_boxMiddleLayerCard_le_boxAntichainCount (D n : ℕ) :
    2 ^ boxMiddleLayerCard n D ≤ boxAntichainCount D n := by
  let M : Finset (Fin D → Fin n) := boxLayer D n (((n - 1) * D) / 2)
  have hM : IsAntichain (· ≤ ·) (M : Set (Fin D → Fin n)) := isAntichain_boxLayer D n _
  let φ : {S : Finset (Fin D → Fin n) // S ∈ M.powerset} → Order.Antichain (Fin D → Fin n) :=
    fun S ↦ ⟨(S.1 : Set (Fin D → Fin n)),
      hM.subset (Finset.coe_subset.mpr (Finset.mem_powerset.mp S.2))⟩
  have hφ : Function.Injective φ := fun S₁ S₂ h ↦
    Subtype.ext (Finset.coe_injective
      (congrArg (fun A : Order.Antichain (Fin D → Fin n) ↦ (A : Set (Fin D → Fin n))) h))
  have hcard : Nat.card {S : Finset (Fin D → Fin n) // S ∈ M.powerset} =
      2 ^ boxMiddleLayerCard n D := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powerset]
    rfl
  rw [← hcard, boxAntichainCount_def]
  exact Nat.card_le_card_of_injective φ hφ

/-- Lower bound $2^{N_{n, d+1}} \le P_d(n)$ on the number of $d$-dimensional partitions. -/
theorem two_pow_boxMiddleLayerCard_le_highDimPartitionCount (d n : ℕ) :
    2 ^ boxMiddleLayerCard n (d + 1) ≤ highDimPartitionCount d n := by
  rw [← boxAntichainCount_succ_eq_highDimPartitionCount]
  exact two_pow_boxMiddleLayerCard_le_boxAntichainCount (d + 1) n

/-! ### 4. Non-vacuity and separation witnesses on `Fin 2 → Fin 2` -/

/-- Positive and negative witnesses on the nontrivial carrier `(Fin 2 → Fin 2) → Fin 3`:
`x ↦ 2 - (x 0 + x 1)` is a non-constant antitone 2-dimensional partition in `HighDimPartition 2 2`
strictly between `⊥` and `⊤`, whereas `x ↦ x 0 + x 1` violates antitonicity. -/
theorem exists_antitone_and_not_antitone_fin_two_two :
    (∃ A : HighDimPartition 2 2, A ≠ ⊥ ∧ A ≠ ⊤) ∧
      (∃ f : (Fin 2 → Fin 2) → Fin 3, Antitone f) ∧
        (∃ g : (Fin 2 → Fin 2) → Fin 3, ¬ Antitone g) := by
  let f : (Fin 2 → Fin 2) → Fin 3 :=
    fun x ↦ ⟨2 - ((x 0 : ℕ) + (x 1 : ℕ)), by have := (x 0).isLt; have := (x 1).isLt; omega⟩
  have hf : Antitone f := fun x y hxy ↦ by
    have h0 : (x 0 : ℕ) ≤ (y 0 : ℕ) := hxy 0
    have h1 : (x 1 : ℕ) ≤ (y 1 : ℕ) := hxy 1
    change 2 - ((y 0 : ℕ) + (y 1 : ℕ)) ≤ 2 - ((x 0 : ℕ) + (x 1 : ℕ))
    omega
  let A : HighDimPartition 2 2 := ⟨f, hf⟩
  have hAbot : A ≠ ⊥ := fun h ↦ by
    have h0 := congrArg (fun P : HighDimPartition 2 2 ↦ (P ![0, 0] : ℕ)) h
    simp [A, f] at h0
  have hAtop : A ≠ ⊤ := fun h ↦ by
    have h1 := congrArg (fun P : HighDimPartition 2 2 ↦ (P ![1, 1] : ℕ)) h
    simp [A, f] at h1
  let g : (Fin 2 → Fin 2) → Fin 3 :=
    fun x ↦ ⟨(x 0 : ℕ) + (x 1 : ℕ), by have := (x 0).isLt; have := (x 1).isLt; omega⟩
  have hg : ¬ Antitone g := fun hanti ↦ by
    have hle : (![0, 0] : Fin 2 → Fin 2) ≤ ![1, 0] := by decide
    have hval : (g ![1, 0] : ℕ) ≤ (g ![0, 0] : ℕ) := hanti hle
    simp [g] at hval
  exact ⟨⟨A, hAbot, hAtop⟩, ⟨f, hf⟩, ⟨g, hg⟩⟩

end Papers.arxiv_2112_02436
