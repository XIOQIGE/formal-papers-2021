module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel S. Joslin, Paul C. Kainen, Shannon
   Overbay, "On dispersability of some products of cycles", arXiv:2108.11839,
   https://arxiv.org/abs/2108.11839. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MatchingBookEmbedding
public import Papers.arxiv_2108_11839.ExtensibleLayout
public import Mathlib.Combinatorics.SimpleGraph.Prod

import Mathlib.Data.Fin.Rev

/-!
# Seed-Replication Layout, Edge Coloring, and Properness

This module constructs the explicit seed-replicated spine ordering `extendedOrder` and edge
coloring `extendedColoring` of `H □ C_{s+r}` (`r > 0` even) used in the proof of Theorem 1 of
Joslin–Kainen–Overbay (*On dispersability of some products of cycles*, `arXiv:2108.11839`), and
proves its basic block-order and proper-edge-coloring properties.

## Main declarations

- `Papers.arxiv_2108_11839.extendBeforeIdx`, `Papers.arxiv_2108_11839.extendAfterIdx`,
  `Papers.arxiv_2108_11839.extendCopyIdx`, `Papers.arxiv_2108_11839.extendProjBlock`,
  `Papers.arxiv_2108_11839.extendIsReversed`: block reindexing, collapse projection, and
  alternating-orientation predicate for splitting seed `j₀` into `r + 1` copies.
- `Papers.arxiv_2108_11839.extendedOrder`: explicit en-bloc spine bijection
  `V × Fin (s + r) ≃ Fin (Fintype.card (V × Fin (s + r)))` with order-preservation lemmas.
- `Papers.arxiv_2108_11839.extendedColoring`,
  `Papers.arxiv_2108_11839.isProperEdgeColoring_extendedColoring`: `(t + 3)`-page edge coloring
  with alternating monochromatic `β, α` bridge matchings and proof that it is proper.

## Source correspondence

- `MJMS-mbt-prod-odd-cycles_final.tex` (Section 3, proof of
  Theorem 1, lines 208–211).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_11839

open SimpleGraph

/-! ### Cycle arithmetic and edge-set helpers -/

private lemma fin_add_one_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) :
    (a + 1).val = if a.val + 1 < n then a.val + 1 else 0 := by
  have h1 : (1 : Fin n).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have := a.isLt; rw [show a.val + 1 = n by omega, Nat.mod_self]

private lemma fin_sub_one_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) :
    (a - 1).val = if 0 < a.val then a.val - 1 else n - 1 := by
  have h1 : (1 : Fin n).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_sub, h1]
  have ha := a.isLt
  split_ifs with h
  · rw [show n - 1 + a.val = (a.val - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [show a.val = 0 by omega, add_zero, Nat.mod_eq_of_lt (by omega)]

private lemma cycleGraph_adj_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a : Fin n) :
    (cycleGraph n).Adj a (a + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [cycleGraph_adj]; exact Or.inr (by simp [add_sub_cancel_left])

private lemma cycleGraph_adj_sub_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a : Fin n) :
    (cycleGraph n).Adj (a - 1) a := by
  simpa [sub_add_cancel] using cycleGraph_adj_add_one hn (a - 1)

private lemma cycleGraph_adj_iff_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a b : Fin n) :
    (cycleGraph n).Adj a b ↔ b = a + 1 ∨ b = a - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hmem : b ∈ (cycleGraph (m + 3)).neighborSet a ↔ b = a - 1 ∨ b = a + 1 := by
    rw [cycleGraph_neighborSet]; simp [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact hmem.trans or_comm

private lemma fin_add_one_ne_self {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a : Fin n) : a + 1 ≠ a := by
  intro h
  have hv := congrArg Fin.val h
  rw [fin_add_one_val (by omega)] at hv
  split_ifs at hv <;> omega

private lemma fin_add_one_ne_sub_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a : Fin n) :
    a + 1 ≠ a - 1 := by
  intro h
  have hv := congrArg Fin.val h
  rw [fin_add_one_val (by omega), fin_sub_one_val (by omega)] at hv
  have := a.isLt
  split_ifs at hv <;> omega

private lemma edgeSet_mk_eq_of_eq {V : Type*} {G : SimpleGraph V} {u₁ v₁ u₂ v₂ : V}
    (hu : u₁ = u₂) (hv : v₁ = v₂) {h₁ : G.Adj u₁ v₁} {h₂ : G.Adj u₂ v₂} :
    (⟨s(u₁, v₁), h₁⟩ : G.edgeSet) = ⟨s(u₂, v₂), h₂⟩ := by
  subst hu hv; rfl

private lemma edgeSet_mk_swap {V : Type*} {G : SimpleGraph V} {u v : V}
    {h₁ : G.Adj u v} {h₂ : G.Adj v u} :
    (⟨s(u, v), h₁⟩ : G.edgeSet) = ⟨s(v, u), h₂⟩ :=
  Subtype.ext Sym2.eq_swap

/-! ### Block-reindexing maps for seed replication -/

/-- Block inclusion `Fin s → Fin (s + r)` mapping `j₀` to its first copy (`δ = 0`). -/
def extendBeforeIdx (s r : ℕ) (j₀ : Fin s) (k : Fin s) : Fin (s + r) :=
  ⟨if k.val ≤ j₀.val then k.val else k.val + r, by split_ifs <;> omega⟩

/-- Value of `extendBeforeIdx`. -/
@[simp]
theorem extendBeforeIdx_val (s r : ℕ) (j₀ k : Fin s) :
    (extendBeforeIdx s r j₀ k).val = if k.val ≤ j₀.val then k.val else k.val + r := by
  rfl

/-- Block inclusion `Fin s → Fin (s + r)` mapping `j₀` to its last copy (`δ = r`). -/
def extendAfterIdx (s r : ℕ) (j₀ : Fin s) (k : Fin s) : Fin (s + r) :=
  ⟨if k.val < j₀.val then k.val else k.val + r, by split_ifs <;> omega⟩

/-- Value of `extendAfterIdx`. -/
@[simp]
theorem extendAfterIdx_val (s r : ℕ) (j₀ k : Fin s) :
    (extendAfterIdx s r j₀ k).val = if k.val < j₀.val then k.val else k.val + r := by
  rfl

/-- Copy index `δ ↦ j₀ + δ` inside the replicated block interval `[j₀, j₀ + r]`. -/
def extendCopyIdx (s r : ℕ) (j₀ : Fin s) (δ : Fin (r + 1)) : Fin (s + r) :=
  ⟨j₀.val + δ.val, by omega⟩

/-- Value of `extendCopyIdx`. -/
@[simp]
theorem extendCopyIdx_val (s r : ℕ) (j₀ : Fin s) (δ : Fin (r + 1)) :
    (extendCopyIdx s r j₀ δ).val = j₀.val + δ.val := by
  rfl

/-- Projection `Fin (s + r) → Fin s` collapsing the `r + 1` copies `[j₀, j₀ + r]` back to `j₀`. -/
def extendProjBlock {s r : ℕ} (j₀ : Fin s) (k : Fin (s + r)) : Fin s :=
  ⟨if k.val < j₀.val then k.val else if k.val ≤ j₀.val + r then j₀.val else k.val - r,
    by split_ifs <;> omega⟩

/-- Value of `extendProjBlock`. -/
@[simp]
theorem extendProjBlock_val {s r : ℕ} (j₀ : Fin s) (k : Fin (s + r)) :
    (extendProjBlock j₀ k).val =
      if k.val < j₀.val then k.val else if k.val ≤ j₀.val + r then j₀.val else k.val - r := by
  rfl

/-- Whether block `k : Fin (s + r)` is an odd-indexed reversed copy `H_{j₀}^{op}` of `j₀`. -/
def extendIsReversed {s r : ℕ} (j₀ : Fin s) (k : Fin (s + r)) : Bool :=
  decide (j₀.val ≤ k.val ∧ k.val ≤ j₀.val + r ∧ (k.val - j₀.val) % 2 = 1)

/-- Definitional expansion of `extendIsReversed`. -/
theorem extendIsReversed_def {s r : ℕ} (j₀ : Fin s) (k : Fin (s + r)) :
    extendIsReversed j₀ k =
      decide (j₀.val ≤ k.val ∧ k.val ≤ j₀.val + r ∧ (k.val - j₀.val) % 2 = 1) := by
  rfl

/-- Characterization of `extendIsReversed`. -/
@[simp]
theorem extendIsReversed_eq_true {s r : ℕ} (j₀ : Fin s) (k : Fin (s + r)) :
    extendIsReversed j₀ k = true ↔
      j₀.val ≤ k.val ∧ k.val ≤ j₀.val + r ∧ (k.val - j₀.val) % 2 = 1 := by
  simp [extendIsReversed]

/-- `extendBeforeIdx` is strictly monotone on `Fin s`. -/
theorem extendBeforeIdx_strictMono {s r : ℕ} (j₀ : Fin s) :
    StrictMono (extendBeforeIdx s r j₀) := by
  intro a b hab
  change (extendBeforeIdx s r j₀ a).val < (extendBeforeIdx s r j₀ b).val
  simp only [extendBeforeIdx_val]
  have ha : a.val < b.val := hab
  split_ifs <;> omega

/-- `extendAfterIdx` is strictly monotone on `Fin s`. -/
theorem extendAfterIdx_strictMono {s r : ℕ} (j₀ : Fin s) :
    StrictMono (extendAfterIdx s r j₀) := by
  intro a b hab
  change (extendAfterIdx s r j₀ a).val < (extendAfterIdx s r j₀ b).val
  simp only [extendAfterIdx_val]
  have ha : a.val < b.val := hab
  split_ifs <;> omega

/-- Left inverse property of `extendProjBlock` on `extendBeforeIdx`. -/
@[simp]
theorem extendProjBlock_beforeIdx {s r : ℕ} (j₀ k : Fin s) :
    extendProjBlock j₀ (extendBeforeIdx s r j₀ k) = k := by
  ext
  simp only [extendProjBlock_val, extendBeforeIdx_val]
  split_ifs <;> omega

/-- Left inverse property of `extendProjBlock` on `extendAfterIdx`. -/
@[simp]
theorem extendProjBlock_afterIdx {s r : ℕ} (j₀ k : Fin s) :
    extendProjBlock j₀ (extendAfterIdx s r j₀ k) = k := by
  ext
  simp only [extendProjBlock_val, extendAfterIdx_val]
  split_ifs <;> omega

/-- Collapsing any replicated copy index `extendCopyIdx s r j₀ δ` recovers `j₀`. -/
@[simp]
theorem extendProjBlock_copyIdx {s r : ℕ} (j₀ : Fin s) (δ : Fin (r + 1)) :
    extendProjBlock j₀ (extendCopyIdx s r j₀ δ) = j₀ := by
  ext
  simp only [extendProjBlock_val, extendCopyIdx_val]
  have hδ := δ.isLt
  split_ifs <;> omega

/-- Blocks in the image of `extendBeforeIdx` are never reversed. -/
@[simp]
theorem extendIsReversed_beforeIdx {s r : ℕ} (j₀ k : Fin s) :
    extendIsReversed j₀ (extendBeforeIdx s r j₀ k) = false := by
  simp only [Bool.eq_false_iff, ne_eq, extendIsReversed_eq_true, extendBeforeIdx_val]
  split_ifs <;> omega

/-- Blocks in the image of `extendAfterIdx` are never reversed when `r` is even. -/
theorem extendIsReversed_afterIdx {s r : ℕ} (hr : Even r) (j₀ k : Fin s) :
    extendIsReversed j₀ (extendAfterIdx s r j₀ k) = false := by
  obtain ⟨m, rfl⟩ := hr
  simp only [Bool.eq_false_iff, ne_eq, extendIsReversed_eq_true, extendAfterIdx_val]
  split_ifs <;> omega

/-- Replicated copy `δ` is reversed precisely when `δ.val % 2 = 1`. -/
@[simp]
theorem extendIsReversed_copyIdx {s r : ℕ} (j₀ : Fin s) (δ : Fin (r + 1)) :
    extendIsReversed j₀ (extendCopyIdx s r j₀ δ) = decide (δ.val % 2 = 1) := by
  have hδ := δ.isLt
  simp [extendIsReversed, extendCopyIdx_val, show j₀.val + δ.val ≤ j₀.val + r by omega]

/-- Across each new bridge inside `[j₀, j₀ + r)`, block orientation alternates by one flip. -/
theorem extendIsReversed_succ {s r : ℕ} [NeZero (s + r)] {j₀ : Fin s} {k : Fin (s + r)}
    (hlo : j₀.val ≤ k.val) (hhi : k.val < j₀.val + r) :
    extendIsReversed j₀ (k + 1) = !extendIsReversed j₀ k := by
  have hj := j₀.isLt
  have hk1 : (k + 1).val = k.val + 1 := by
    rw [fin_add_one_val (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
  cases hr : extendIsReversed j₀ k
  · rw [Bool.not_false, extendIsReversed_eq_true, hk1]
    have hnot : ¬ (j₀.val ≤ k.val ∧ k.val ≤ j₀.val + r ∧ (k.val - j₀.val) % 2 = 1) := by
      rw [← extendIsReversed_eq_true]; simp [hr]
    omega
  · rw [Bool.not_true, Bool.eq_false_iff, ne_eq, extendIsReversed_eq_true, hk1]
    have hyes : j₀.val ≤ k.val ∧ k.val ≤ j₀.val + r ∧ (k.val - j₀.val) % 2 = 1 :=
      (extendIsReversed_eq_true j₀ k).mp hr
    omega

/-- Outside the replicated bridge interval `[j₀, j₀ + r)`, `extendProjBlock` commutes with
successor `+ 1`. -/
theorem extendProjBlock_succ_of_not_bridge {s r : ℕ} [NeZero (s + r)] [NeZero s]
    (hs : 3 ≤ s) {j₀ : Fin s} {k : Fin (s + r)}
    (hnot : ¬ (j₀.val ≤ k.val ∧ k.val < j₀.val + r)) :
    extendProjBlock j₀ (k + 1) = extendProjBlock j₀ k + 1 := by
  ext
  have hk := k.isLt
  have hj := j₀.isLt
  simp only [extendProjBlock_val]
  rw [fin_add_one_val (by omega), fin_add_one_val (by omega)]
  simp only [extendProjBlock_val]
  split_ifs <;> omega

/-! ### Explicit spine ordering `extendedOrder` -/

private lemma block_lt_mul_add {V : Type*} [Fintype V] {s : ℕ}
    {ω : V × Fin s ≃ Fin (Fintype.card (V × Fin s))}
    (h : ∀ v₁ v₂ : V × Fin s, v₁.2 < v₂.2 → ω v₁ < ω v₂) (x : V) (j : Fin s) :
    (ω (x, j)).val < Fintype.card V * j.val + Fintype.card V := by
  have h2 := (block_interval_of_lt h x j).2
  rwa [Nat.mul_add, Nat.mul_one] at h2

private lemma mul_add_fin_lt {V : Type*} [Fintype V] {n : ℕ} (k : Fin n)
    (q : Fin (Fintype.card V)) :
    Fintype.card V * k.val + q.val < Fintype.card (V × Fin n) := by
  rw [Fintype.card_prod, Fintype.card_fin]
  have hk : k.val + 1 ≤ n := k.isLt
  calc Fintype.card V * k.val + q.val
      < Fintype.card V * k.val + Fintype.card V := Nat.add_lt_add_left q.isLt _
    _ = Fintype.card V * (k.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ Fintype.card V * n := Nat.mul_le_mul_left _ hk

private def blockPosEquiv (V : Type*) [Fintype V] [Nonempty V] (n : ℕ) :
    Fin (Fintype.card V) × Fin n ≃ Fin (Fintype.card (V × Fin n)) where
  toFun p := ⟨Fintype.card V * p.2.val + p.1.val, mul_add_fin_lt p.2 p.1⟩
  invFun i := (⟨i.val % Fintype.card V, Nat.mod_lt _ Fintype.card_pos⟩,
    ⟨i.val / Fintype.card V,
      Nat.div_lt_of_lt_mul (by simpa [Fintype.card_prod] using i.isLt)⟩)
  left_inv p := by
    have hM : 0 < Fintype.card V := Fintype.card_pos
    ext <;> dsimp
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.1.isLt]
    · rw [Nat.mul_add_div hM, Nat.div_eq_of_lt p.1.isLt, add_zero]
  right_inv i := by
    ext; dsimp; exact Nat.div_add_mod i.val (Fintype.card V)

private def layerEquiv {V : Type*} [Fintype V] [Nonempty V] {s : ℕ}
    (ω₀ : V × Fin s ≃ Fin (Fintype.card (V × Fin s)))
    (hord : ∀ v₁ v₂ : V × Fin s, v₁.2 < v₂.2 → ω₀ v₁ < ω₀ v₂) (j : Fin s) :
    V ≃ Fin (Fintype.card V) where
  toFun x := ⟨(ω₀ (x, j)).val - Fintype.card V * j.val, by
    have := (block_interval_of_lt hord x j).1
    have := block_lt_mul_add hord x j
    omega⟩
  invFun q := (ω₀.symm (blockPosEquiv V s (q, j))).1
  left_inv x := by
    have h1 := (block_interval_of_lt hord x j).1
    have hp : blockPosEquiv V s (⟨(ω₀ (x, j)).val - Fintype.card V * j.val, by
        have := block_lt_mul_add hord x j; omega⟩, j) = ω₀ (x, j) := by
      ext; dsimp [blockPosEquiv]; omega
    dsimp
    rw [hp, ω₀.symm_apply_apply]
  right_inv q := by
    let p₀ := blockPosEquiv V s (q, j)
    have hsnd : (ω₀.symm p₀).2 = j := by
      refine symm_snd_of_mem_block_of_lt hord (j := j) (p := p₀)
        (by dsimp [p₀, blockPosEquiv]; omega) ?_
      dsimp [p₀, blockPosEquiv]
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_lt_add_left q.isLt _
    have hω : ω₀ ((ω₀.symm p₀).1, j) = p₀ := by
      have hη : ((ω₀.symm p₀).1, j) = ω₀.symm p₀ := Prod.ext rfl hsnd.symm
      rw [hη, ω₀.apply_symm_apply]
    ext; dsimp; rw [hω]; dsimp [p₀, blockPosEquiv]; omega

/-- Explicit spine ordering of `V × Fin (s + r)` obtained from a linearly block-ordered layout
`ω₀` of `V × Fin s` by replicating block `j₀` into `r + 1` alternating-orientation copies. -/
def extendedOrder {V : Type*} [Fintype V] [Nonempty V] {s : ℕ} (r : ℕ)
    (ω₀ : V × Fin s ≃ Fin (Fintype.card (V × Fin s)))
    (hord : ∀ v₁ v₂ : V × Fin s, v₁.2 < v₂.2 → ω₀ v₁ < ω₀ v₂)
    (j₀ : Fin s) :
    V × Fin (s + r) ≃ Fin (Fintype.card (V × Fin (s + r))) :=
  ({ toFun := fun v ↦
      let q₀ := layerEquiv ω₀ hord (extendProjBlock j₀ v.2) v.1
      (if extendIsReversed (r := r) j₀ v.2 then q₀.rev else q₀, v.2)
     invFun := fun p ↦
      let q₀ := if extendIsReversed (r := r) j₀ p.2 then p.1.rev else p.1
      ((layerEquiv ω₀ hord (extendProjBlock j₀ p.2)).symm q₀, p.2)
     left_inv := fun ⟨x, k⟩ ↦ by cases h : extendIsReversed (r := r) j₀ k <;> simp [h]
     right_inv := fun ⟨q, k⟩ ↦ by cases h : extendIsReversed (r := r) j₀ k <;> simp [h] } :
      V × Fin (s + r) ≃ Fin (Fintype.card V) × Fin (s + r)).trans
    (blockPosEquiv V (s + r))

/-- Coordinate value of `extendedOrder`. -/
@[simp]
theorem extendedOrder_apply_val {V : Type*} [Fintype V] [Nonempty V] {s : ℕ} (r : ℕ)
    (ω₀ : V × Fin s ≃ Fin (Fintype.card (V × Fin s)))
    (hord : ∀ v₁ v₂ : V × Fin s, v₁.2 < v₂.2 → ω₀ v₁ < ω₀ v₂)
    (j₀ : Fin s) (x : V) (k : Fin (s + r)) :
    (extendedOrder r ω₀ hord j₀ (x, k)).val =
      Fintype.card V * k.val +
        if extendIsReversed (r := r) j₀ k then
          Fintype.card V - 1 -
            ((ω₀ (x, extendProjBlock j₀ k)).val -
              Fintype.card V * (extendProjBlock j₀ k).val)
        else
          (ω₀ (x, extendProjBlock j₀ k)).val -
            Fintype.card V * (extendProjBlock j₀ k).val := by
  have h1 := (block_interval_of_lt hord x (extendProjBlock j₀ k)).1
  have h2 := block_lt_mul_add hord x (extendProjBlock j₀ k)
  change Fintype.card V * k.val + (if extendIsReversed (r := r) j₀ k then
      (layerEquiv ω₀ hord (extendProjBlock j₀ k) x).rev else
      layerEquiv ω₀ hord (extendProjBlock j₀ k) x).val = _
  cases extendIsReversed (r := r) j₀ k
  · simp [layerEquiv]
  · simp [layerEquiv]; omega

/-- Block interval bounds for `extendedOrder`. -/
theorem extendedOrder_block_interval {V : Type*} [Fintype V] [Nonempty V] {s : ℕ} (r : ℕ)
    (ω₀ : V × Fin s ≃ Fin (Fintype.card (V × Fin s)))
    (hord : ∀ v₁ v₂ : V × Fin s, v₁.2 < v₂.2 → ω₀ v₁ < ω₀ v₂)
    (j₀ : Fin s) (x : V) (k : Fin (s + r)) :
    Fintype.card V * k.val ≤ (extendedOrder r ω₀ hord j₀ (x, k)).val ∧
      (extendedOrder r ω₀ hord j₀ (x, k)).val < Fintype.card V * (k.val + 1) := by
  have h1 := (block_interval_of_lt hord x (extendProjBlock j₀ k)).1
  have h2 := block_lt_mul_add hord x (extendProjBlock j₀ k)
  have hM : 0 < Fintype.card V := Fintype.card_pos
  rw [extendedOrder_apply_val, Nat.mul_add, Nat.mul_one]
  split_ifs <;> omega

/-- `extendedOrder` places blocks in strictly increasing counterclockwise order. -/
theorem extendedOrder_lt_of_snd_lt {V : Type*} [Fintype V] [Nonempty V] {s : ℕ} (r : ℕ)
    (ω₀ : V × Fin s ≃ Fin (Fintype.card (V × Fin s)))
    (hord : ∀ v₁ v₂ : V × Fin s, v₁.2 < v₂.2 → ω₀ v₁ < ω₀ v₂)
    (j₀ : Fin s) {v₁ v₂ : V × Fin (s + r)} (hv : v₁.2 < v₂.2) :
    extendedOrder r ω₀ hord j₀ v₁ < extendedOrder r ω₀ hord j₀ v₂ := by
  rcases v₁ with ⟨x₁, k₁⟩
  rcases v₂ with ⟨x₂, k₂⟩
  have h₁ := extendedOrder_block_interval r ω₀ hord j₀ x₁ k₁
  have h₂ := extendedOrder_block_interval r ω₀ hord j₀ x₂ k₂
  have hv' : k₁.val + 1 ≤ k₂.val := hv
  have hmul : Fintype.card V * (k₁.val + 1) ≤ Fintype.card V * k₂.val := Nat.mul_le_mul_left _ hv'
  change (extendedOrder r ω₀ hord j₀ (x₁, k₁)).val < (extendedOrder r ω₀ hord j₀ (x₂, k₂)).val
  omega

/-- Within a single block `k`, `extendedOrder` either preserves or reverses the order of `ω₀` on
the projected block `extendProjBlock j₀ k`. -/
theorem extendedOrder_lt_iff_of_snd_eq {V : Type*} [Fintype V] [Nonempty V] {s : ℕ} (r : ℕ)
    (ω₀ : V × Fin s ≃ Fin (Fintype.card (V × Fin s)))
    (hord : ∀ v₁ v₂ : V × Fin s, v₁.2 < v₂.2 → ω₀ v₁ < ω₀ v₂)
    (j₀ : Fin s) (x₁ x₂ : V) (k : Fin (s + r)) :
    (extendedOrder r ω₀ hord j₀ (x₁, k) < extendedOrder r ω₀ hord j₀ (x₂, k)) ↔
      if extendIsReversed (r := r) j₀ k then
        ω₀ (x₂, extendProjBlock j₀ k) < ω₀ (x₁, extendProjBlock j₀ k)
      else
        ω₀ (x₁, extendProjBlock j₀ k) < ω₀ (x₂, extendProjBlock j₀ k) := by
  have h₁a := (block_interval_of_lt hord x₁ (extendProjBlock j₀ k)).1
  have h₁b := block_lt_mul_add hord x₁ (extendProjBlock j₀ k)
  have h₂a := (block_interval_of_lt hord x₂ (extendProjBlock j₀ k)).1
  have h₂b := block_lt_mul_add hord x₂ (extendProjBlock j₀ k)
  change (extendedOrder r ω₀ hord j₀ (x₁, k)).val <
    (extendedOrder r ω₀ hord j₀ (x₂, k)).val ↔ _
  rw [extendedOrder_apply_val, extendedOrder_apply_val]
  cases extendIsReversed (r := r) j₀ k
  · simp only [Bool.false_eq_true, ↓reduceIte, Fin.lt_def]; omega
  · simp only [↓reduceIte, Fin.lt_def]; omega

private lemma extendedOrder_comp_lt_iff {V : Type*} [Fintype V] [Nonempty V] {s : ℕ} (r : ℕ)
    (ω₀ : V × Fin s ≃ Fin (Fintype.card (V × Fin s)))
    (hord : ∀ v₁ v₂ : V × Fin s, v₁.2 < v₂.2 → ω₀ v₁ < ω₀ v₂)
    (j₀ : Fin s) (f : Fin s → Fin (s + r)) (hf_mono : StrictMono f)
    (hf_proj : ∀ k, extendProjBlock j₀ (f k) = k)
    (hf_rev : ∀ k, extendIsReversed (r := r) j₀ (f k) = false)
    (v₁ v₂ : V × Fin s) :
    extendedOrder r ω₀ hord j₀ (v₁.1, f v₁.2) < extendedOrder r ω₀ hord j₀ (v₂.1, f v₂.2) ↔
      ω₀ v₁ < ω₀ v₂ := by
  rcases v₁ with ⟨x₁, k₁⟩
  rcases v₂ with ⟨x₂, k₂⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact ⟨fun _ ↦ hord (x₁, k₁) (x₂, k₂) hlt,
      fun _ ↦ extendedOrder_lt_of_snd_lt r ω₀ hord j₀ (hf_mono hlt)⟩
  · rw [extendedOrder_lt_iff_of_snd_eq r ω₀ hord j₀ x₁ x₂ (f k₁), hf_rev k₁, hf_proj k₁]
    simp
  · exact ⟨fun h ↦ False.elim (lt_asymm (extendedOrder_lt_of_snd_lt r ω₀ hord j₀ (hf_mono hgt)) h),
      fun h ↦ False.elim (lt_asymm (hord (x₂, k₂) (x₁, k₁) hgt) h)⟩

/-- `extendedOrder` pulls back along `extendBeforeIdx` order-isomorphically to `ω₀`. -/
theorem extendedOrder_beforeIdx_lt_iff {V : Type*} [Fintype V] [Nonempty V] {s : ℕ} (r : ℕ)
    (ω₀ : V × Fin s ≃ Fin (Fintype.card (V × Fin s)))
    (hord : ∀ v₁ v₂ : V × Fin s, v₁.2 < v₂.2 → ω₀ v₁ < ω₀ v₂)
    (j₀ : Fin s) (v₁ v₂ : V × Fin s) :
    extendedOrder r ω₀ hord j₀ (v₁.1, extendBeforeIdx s r j₀ v₁.2) <
        extendedOrder r ω₀ hord j₀ (v₂.1, extendBeforeIdx s r j₀ v₂.2) ↔
      ω₀ v₁ < ω₀ v₂ :=
  extendedOrder_comp_lt_iff r ω₀ hord j₀ (extendBeforeIdx s r j₀) (extendBeforeIdx_strictMono j₀)
    (extendProjBlock_beforeIdx j₀) (extendIsReversed_beforeIdx j₀) v₁ v₂

/-- For even `r`, `extendedOrder` pulls back along `extendAfterIdx` order-isomorphically to
`ω₀`. -/
theorem extendedOrder_afterIdx_lt_iff {V : Type*} [Fintype V] [Nonempty V] {s : ℕ} (r : ℕ)
    (hr : Even r) (ω₀ : V × Fin s ≃ Fin (Fintype.card (V × Fin s)))
    (hord : ∀ v₁ v₂ : V × Fin s, v₁.2 < v₂.2 → ω₀ v₁ < ω₀ v₂)
    (j₀ : Fin s) (v₁ v₂ : V × Fin s) :
    extendedOrder r ω₀ hord j₀ (v₁.1, extendAfterIdx s r j₀ v₁.2) <
        extendedOrder r ω₀ hord j₀ (v₂.1, extendAfterIdx s r j₀ v₂.2) ↔
      ω₀ v₁ < ω₀ v₂ :=
  extendedOrder_comp_lt_iff r ω₀ hord j₀ (extendAfterIdx s r j₀) (extendAfterIdx_strictMono j₀)
    (extendProjBlock_afterIdx j₀) (extendIsReversed_afterIdx hr j₀) v₁ v₂

/-- `extendedOrder` is an en-bloc layout on `V × Fin (s + r)`. -/
theorem extendedOrder_isEnBlocLayout {V : Type*} [Fintype V] [Nonempty V] {s : ℕ} (r : ℕ)
    (hs : 0 < s) (ω₀ : V × Fin s ≃ Fin (Fintype.card (V × Fin s)))
    (hord : ∀ v₁ v₂ : V × Fin s, v₁.2 < v₂.2 → ω₀ v₁ < ω₀ v₂) (j₀ : Fin s) :
    IsEnBlocLayout V (s + r) (extendedOrder r ω₀ hord j₀) :=
  IsEnBlocLayout.of_lt (by omega) fun _ _ hv ↦ extendedOrder_lt_of_snd_lt r ω₀ hord j₀ hv

/-! ### Explicit edge coloring `extendedColoring` and properness -/

private def extBridgeCol {V : Type*} {H : SimpleGraph V} {t s : ℕ} (hs : 3 ≤ s) (r : ℕ)
    (c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3))) (j₀ : Fin s) (β α : Fin (t + 3))
    (x : V) (a : Fin (s + r)) : Fin (t + 3) :=
  let _ : NeZero s := ⟨by omega⟩
  if j₀.val ≤ a.val ∧ a.val < j₀.val + r then
    if (a.val - j₀.val) % 2 = 0 then β else α
  else
    c ⟨s((x, extendProjBlock j₀ a), (x, extendProjBlock j₀ a + 1)),
      boxProd_adj_right.mpr (cycleGraph_adj_add_one hs (extendProjBlock j₀ a))⟩

private def extColFn {V : Type*} {H : SimpleGraph V} {t s : ℕ} (hs : 3 ≤ s) (r : ℕ)
    (c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3))) (j₀ : Fin s) (β α : Fin (t + 3))
    (p₁ p₂ : V × Fin (s + r)) (hadj : (H □ cycleGraph (s + r)).Adj p₁ p₂) : Fin (t + 3) :=
  if hk : p₁.2 = p₂.2 then
    let j := extendProjBlock j₀ p₁.2
    have hH : H.Adj p₁.1 p₂.1 :=
      (boxProd_adj.mp hadj).elim And.left fun ⟨hc, _⟩ ↦ absurd hk ((cycleGraph _).ne_of_adj hc)
    c ⟨s((p₁.1, j), (p₂.1, j)), boxProd_adj_left.mpr hH⟩
  else
    let _ : NeZero (s + r) := ⟨by omega⟩
    let a := if p₂.2 = p₁.2 + 1 then p₁.2 else p₂.2
    extBridgeCol hs r c j₀ β α p₁.1 a

private lemma extColFn_symm {V : Type*} {H : SimpleGraph V} {t s : ℕ} (hs : 3 ≤ s) (r : ℕ)
    (c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3))) (j₀ : Fin s) (β α : Fin (t + 3))
    (p₁ p₂ : V × Fin (s + r)) (hadj : (H □ cycleGraph (s + r)).Adj p₁ p₂) :
    extColFn hs r c j₀ β α p₂ p₁ hadj.symm = extColFn hs r c j₀ β α p₁ p₂ hadj := by
  rcases p₁ with ⟨x₁, k₁⟩
  rcases p₂ with ⟨x₂, k₂⟩
  dsimp only [extColFn]
  by_cases hk : k₁ = k₂
  · subst hk; simp only [↓reduceDIte]; congr 1; exact edgeSet_mk_swap
  · have hk' : k₂ ≠ k₁ := Ne.symm hk
    simp only [hk, hk', ↓reduceDIte]
    let _ : NeZero (s + r) := ⟨by omega⟩
    rcases boxProd_adj.mp hadj with ⟨_, heq⟩ | ⟨hcyc, rfl⟩
    · exact absurd heq hk
    · have ha_eq : (if k₁ = k₂ + 1 then k₂ else k₁) = (if k₂ = k₁ + 1 then k₁ else k₂) := by
        rcases (cycleGraph_adj_iff_add_one (by omega) k₁ k₂).mp hcyc with rfl | rfl
        · have hne : k₁ ≠ k₁ + 1 + 1 := fun h ↦
            fin_add_one_ne_sub_one (by omega) k₁ (eq_sub_of_add_eq h.symm)
          simp [hne]
        · have hne : k₁ - 1 ≠ k₁ + 1 := (fin_add_one_ne_sub_one (by omega) k₁).symm
          simp [sub_add_cancel, hne]
      rw [ha_eq]

/-- Explicit `(t + 3)`-page edge coloring of `H □ cycleGraph (s + r)` obtained from `c` by
recoloring the `r` new bridges `j₀ + δ → j₀ + δ + 1` (`0 ≤ δ < r`) alternately with `β, α`. -/
def extendedColoring {V : Type*} {H : SimpleGraph V} {t s : ℕ} (hs : 3 ≤ s) (r : ℕ)
    (c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3)))
    (j₀ : Fin s) (β α : Fin (t + 3)) :
    (H □ cycleGraph (s + r)).EdgeLabeling (Fin (t + 3)) :=
  EdgeLabeling.mk (extColFn hs r c j₀ β α) (extColFn_symm hs r c j₀ β α)

/-- Value of `extendedColoring` on internal edges within block `k`. -/
@[simp]
theorem extendedColoring_internal {V : Type*} {H : SimpleGraph V} {t s : ℕ} (hs : 3 ≤ s) (r : ℕ)
    (c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3))) (j₀ : Fin s) (β α : Fin (t + 3))
    {x₁ x₂ : V} (k : Fin (s + r)) (h : (H □ cycleGraph (s + r)).Adj (x₁, k) (x₂, k)) :
    extendedColoring hs r c j₀ β α ⟨s((x₁, k), (x₂, k)), h⟩ =
      c ⟨s((x₁, extendProjBlock j₀ k), (x₂, extendProjBlock j₀ k)),
        boxProd_adj_left.mpr (boxProd_adj_left.mp h)⟩ := by
  change extColFn hs r c j₀ β α (x₁, k) (x₂, k) h = _
  simp [extColFn]

/-- Value of `extendedColoring` on a new bridge `a → a + 1` (`j₀ ≤ a < j₀ + r`). -/
theorem extendedColoring_newBridge {V : Type*} {H : SimpleGraph V} {t s : ℕ} (hs : 3 ≤ s) (r : ℕ)
    (c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3))) (j₀ : Fin s) (β α : Fin (t + 3))
    [NeZero (s + r)] (x : V) (a : Fin (s + r)) (hb : j₀.val ≤ a.val ∧ a.val < j₀.val + r)
    (h : (H □ cycleGraph (s + r)).Adj (x, a) (x, a + 1)) :
    extendedColoring hs r c j₀ β α ⟨s((x, a), (x, a + 1)), h⟩ =
      if (a.val - j₀.val) % 2 = 0 then β else α := by
  have hne : a ≠ a + 1 := (fin_add_one_ne_self (by omega) a).symm
  change extColFn hs r c j₀ β α (x, a) (x, a + 1) h = _
  simp [extColFn, extBridgeCol, hne, hb]

/-- Value of `extendedColoring` on an original matching edge `a → a + 1`. -/
theorem extendedColoring_oldBridge {V : Type*} {H : SimpleGraph V} {t s : ℕ} (hs : 3 ≤ s) (r : ℕ)
    (c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3))) (j₀ : Fin s) (β α : Fin (t + 3))
    [NeZero (s + r)] [NeZero s] (x : V) (a : Fin (s + r))
    (hnot : ¬ (j₀.val ≤ a.val ∧ a.val < j₀.val + r))
    (h : (H □ cycleGraph (s + r)).Adj (x, a) (x, a + 1))
    (h' : (H □ cycleGraph s).Adj (x, extendProjBlock j₀ a) (x, extendProjBlock j₀ a + 1)) :
    extendedColoring hs r c j₀ β α ⟨s((x, a), (x, a + 1)), h⟩ =
      c ⟨s((x, extendProjBlock j₀ a), (x, extendProjBlock j₀ a + 1)), h'⟩ := by
  have hne : a ≠ a + 1 := (fin_add_one_ne_self (by omega) a).symm
  change extColFn hs r c j₀ β α (x, a) (x, a + 1) h = _
  simp [extColFn, extBridgeCol, hne, hnot]

/-- Under separated unused colors `β ≠ α` at seed `j₀` and even `r > 0`, `extendedColoring` is
a proper edge coloring of `H □ cycleGraph (s + r)`. -/
theorem isProperEdgeColoring_extendedColoring {V : Type*} [Fintype V] {H : SimpleGraph V}
    {t s : ℕ} (hs : 3 ≤ s) (r : ℕ) (hr_pos : 0 < r) (hr_even : Even r)
    {ω₀ : V × Fin s ≃ Fin (Fintype.card (V × Fin s))}
    {c : (H □ cycleGraph s).EdgeLabeling (Fin (t + 3))}
    (hmbe : (H □ cycleGraph s).IsMatchingBookEmbedding (t + 3) ω₀ c)
    {j₀ : Fin s} {β α : Fin (t + 3)} (hβα : β ≠ α)
    (hint : ∀ x₁ x₂ (h : (H □ cycleGraph s).Adj (x₁, j₀) (x₂, j₀)),
      c ⟨s((x₁, j₀), (x₂, j₀)), h⟩ ≠ β ∧ c ⟨s((x₁, j₀), (x₂, j₀)), h⟩ ≠ α)
    (hbef : let _ : NeZero s := ⟨by omega⟩
      ∀ x (h : (H □ cycleGraph s).Adj (x, j₀ - 1) (x, j₀)),
        c ⟨s((x, j₀ - 1), (x, j₀)), h⟩ ≠ β)
    (haft : let _ : NeZero s := ⟨by omega⟩
      ∀ x (h : (H □ cycleGraph s).Adj (x, j₀) (x, j₀ + 1)),
        c ⟨s((x, j₀), (x, j₀ + 1)), h⟩ ≠ α) :
    (H □ cycleGraph (s + r)).IsProperEdgeColoring (extendedColoring hs r c j₀ β α) := by
  let _ : NeZero (s + r) := ⟨by omega⟩
  let _ : NeZero s := ⟨by omega⟩
  have hprop := isProperEdgeColoring_iff_forall_adj.mp hmbe.isProperEdgeColoring
  rw [isProperEdgeColoring_iff_forall_adj]
  rintro ⟨x, k⟩ w₁ w₂ h₁ h₂ hcol
  have hnb : ∀ {w : V × Fin (s + r)}, (H □ cycleGraph (s + r)).Adj (x, k) w →
      (∃ y, H.Adj x y ∧ w = (y, k)) ∨ w = (x, k - 1) ∨ w = (x, k + 1) := by
    intro ⟨y, k'⟩ hw
    rcases boxProd_adj.mp hw with ⟨hy, rfl⟩ | ⟨hk', rfl⟩
    · exact Or.inl ⟨y, hy, rfl⟩
    · rcases (cycleGraph_adj_iff_add_one (by omega) k k').mp hk' with rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
  have hadj_ne_int_bridge : ∀ (y : V) (hy : H.Adj x y) (a : Fin (s + r))
      (ha : (H □ cycleGraph (s + r)).Adj (x, a) (x, a + 1)) (hk_end : k = a ∨ k = a + 1),
      extendedColoring hs r c j₀ β α ⟨s((x, k), (y, k)), boxProd_adj_left.mpr hy⟩ ≠
        extendedColoring hs r c j₀ β α ⟨s((x, a), (x, a + 1)), ha⟩ := by
    intro y hy a ha hk_end
    rw [extendedColoring_internal hs r c j₀ β α k (boxProd_adj_left.mpr hy)]
    by_cases hb : j₀.val ≤ a.val ∧ a.val < j₀.val + r
    · rw [extendedColoring_newBridge hs r c j₀ β α x a hb ha]
      have hk_val : k.val = a.val ∨ k.val = a.val + 1 :=
        hk_end.elim (fun h ↦ Or.inl (congrArg Fin.val h)) fun h ↦ by
          right; have hj := j₀.isLt
          rw [h, fin_add_one_val (by omega),
            ite_eq_left_iff.mpr (fun hlt ↦ absurd (by omega) hlt)]
      have hproj : extendProjBlock j₀ k = j₀ := by
        ext; simp only [extendProjBlock_val]; split_ifs <;> omega
      have hJ : (H □ cycleGraph s).Adj (x, j₀) (y, j₀) := boxProd_adj_left.mpr hy
      rw [edgeSet_mk_eq_of_eq (congrArg (x, ·) hproj) (congrArg (y, ·) hproj) (h₂ := hJ)]
      have hint' := hint x y hJ
      split_ifs <;> [exact hint'.1; exact hint'.2]
    · have hS : (H □ cycleGraph s).Adj (x, extendProjBlock j₀ a) (x, extendProjBlock j₀ a + 1) :=
        boxProd_adj_right.mpr (cycleGraph_adj_add_one hs _)
      rw [extendedColoring_oldBridge hs r c j₀ β α x a hb ha hS]
      have hproj : extendProjBlock j₀ k = extendProjBlock j₀ a ∨
          extendProjBlock j₀ k = extendProjBlock j₀ a + 1 :=
        hk_end.elim (fun h ↦ Or.inl (h ▸ rfl))
          (fun h ↦ Or.inr (h ▸ extendProjBlock_succ_of_not_bridge hs hb))
      intro heq
      rcases hproj with hpk | hpk
      · have h1' : (H □ cycleGraph s).Adj (x, extendProjBlock j₀ a) (y, extendProjBlock j₀ k) := by
          rw [hpk]; exact boxProd_adj_left.mpr hy
        rw [edgeSet_mk_eq_of_eq (congrArg (x, ·) hpk) rfl (h₂ := h1')] at heq
        have hxy := hprop (x, extendProjBlock j₀ a) (y, extendProjBlock j₀ k)
          (x, extendProjBlock j₀ a + 1) h1' hS heq
        exact fin_add_one_ne_self hs (extendProjBlock j₀ a) (hpk ▸ (Prod.mk.inj hxy).2).symm
      · have h1' : (H □ cycleGraph s).Adj (x, extendProjBlock j₀ a + 1)
            (y, extendProjBlock j₀ k) := by
          rw [hpk]; exact boxProd_adj_left.mpr hy
        rw [edgeSet_mk_eq_of_eq (congrArg (x, ·) hpk) rfl (h₂ := h1'),
          edgeSet_mk_swap (h₂ := hS.symm)] at heq
        have hxy := hprop (x, extendProjBlock j₀ a + 1) (y, extendProjBlock j₀ k)
          (x, extendProjBlock j₀ a) h1' hS.symm heq
        exact fin_add_one_ne_self hs (extendProjBlock j₀ a) (hpk ▸ (Prod.mk.inj hxy).2)
  have hadj_bridges : ∀ (h₁' : (H □ cycleGraph (s + r)).Adj (x, k - 1) (x, k))
      (h₂' : (H □ cycleGraph (s + r)).Adj (x, k) (x, k + 1)),
      extendedColoring hs r c j₀ β α ⟨s((x, k - 1), (x, k)), h₁'⟩ ≠
        extendedColoring hs r c j₀ β α ⟨s((x, k), (x, k + 1)), h₂'⟩ := by
    intro h₁' h₂'
    have hk_sub : k = (k - 1) + 1 := (sub_add_cancel k 1).symm
    have h₁'' : (H □ cycleGraph (s + r)).Adj (x, k - 1) (x, (k - 1) + 1) := by
      simpa [← hk_sub] using h₁'
    rw [edgeSet_mk_eq_of_eq rfl (congrArg (x, ·) hk_sub) (h₂ := h₁'')]
    by_cases hb1 : j₀.val ≤ (k - 1).val ∧ (k - 1).val < j₀.val + r <;>
      by_cases hb2 : j₀.val ≤ k.val ∧ k.val < j₀.val + r
    · rw [extendedColoring_newBridge hs r c j₀ β α x (k - 1) hb1 h₁'',
        extendedColoring_newBridge hs r c j₀ β α x k hb2 h₂']
      have hk_val : k.val = (k - 1).val + 1 := by
        have hj := j₀.isLt
        rw [show k.val = ((k - 1) + 1).val from congrArg Fin.val hk_sub,
          fin_add_one_val (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
      split_ifs <;> first | exact absurd ‹_› (by omega) | exact hβα | exact hβα.symm
    · have hS2 : (H □ cycleGraph s).Adj (x, extendProjBlock j₀ k)
          (x, extendProjBlock j₀ k + 1) := boxProd_adj_right.mpr (cycleGraph_adj_add_one hs _)
      rw [extendedColoring_newBridge hs r c j₀ β α x (k - 1) hb1 h₁'',
        extendedColoring_oldBridge hs r c j₀ β α x k hb2 h₂' hS2]
      have hk_val : k.val = (k - 1).val + 1 := by
        have hj := j₀.isLt
        rw [show k.val = ((k - 1) + 1).val from congrArg Fin.val hk_sub,
          fin_add_one_val (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
      obtain ⟨m, rfl⟩ := hr_even
      have hproj_k : extendProjBlock j₀ k = j₀ := by
        ext; simp only [extendProjBlock_val]; split_ifs <;> omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      have hJ : (H □ cycleGraph s).Adj (x, j₀) (x, j₀ + 1) :=
        boxProd_adj_right.mpr (cycleGraph_adj_add_one hs j₀)
      rw [edgeSet_mk_eq_of_eq (congrArg (x, ·) hproj_k)
        (congrArg (x, ·) (congrArg (· + 1) hproj_k)) (h₂ := hJ)]
      intro heq
      exact haft x hJ heq.symm
    · have hS1 : (H □ cycleGraph s).Adj (x, extendProjBlock j₀ (k - 1))
          (x, extendProjBlock j₀ (k - 1) + 1) :=
        boxProd_adj_right.mpr (cycleGraph_adj_add_one hs _)
      rw [extendedColoring_oldBridge hs r c j₀ β α x (k - 1) hb1 h₁'' hS1,
        extendedColoring_newBridge hs r c j₀ β α x k hb2 h₂']
      have hkeq : k.val = j₀.val := by
        rw [fin_sub_one_val (by omega)] at hb1
        split_ifs at hb1 <;> omega
      have hproj_sub : extendProjBlock j₀ (k - 1) = j₀ - 1 := by
        have hsucc := extendProjBlock_succ_of_not_bridge hs hb1
        have hpk : extendProjBlock j₀ k = j₀ := by
          ext; simp only [extendProjBlock_val]; split_ifs <;> omega
        rw [← hk_sub, hpk] at hsucc
        exact eq_sub_of_add_eq hsucc.symm
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by simp [hkeq]) h)]
      have hJ : (H □ cycleGraph s).Adj (x, j₀ - 1) (x, j₀) :=
        boxProd_adj_right.mpr (cycleGraph_adj_sub_one hs j₀)
      rw [edgeSet_mk_eq_of_eq (congrArg (x, ·) hproj_sub)
        (congrArg (x, ·) (by rw [hproj_sub, sub_add_cancel])) (h₂ := hJ)]
      exact hbef x hJ
    · have hS1 : (H □ cycleGraph s).Adj (x, extendProjBlock j₀ (k - 1))
          (x, extendProjBlock j₀ (k - 1) + 1) :=
        boxProd_adj_right.mpr (cycleGraph_adj_add_one hs _)
      have hS2 : (H □ cycleGraph s).Adj (x, extendProjBlock j₀ k)
          (x, extendProjBlock j₀ k + 1) :=
        boxProd_adj_right.mpr (cycleGraph_adj_add_one hs _)
      rw [extendedColoring_oldBridge hs r c j₀ β α x (k - 1) hb1 h₁'' hS1,
        extendedColoring_oldBridge hs r c j₀ β α x k hb2 h₂' hS2]
      have hsucc := extendProjBlock_succ_of_not_bridge hs hb1
      rw [← hk_sub] at hsucc
      intro heq
      have h1' : (H □ cycleGraph s).Adj (x, extendProjBlock j₀ k)
          (x, extendProjBlock j₀ (k - 1)) := by
        rw [hsucc]; exact (boxProd_adj_right.mpr (cycleGraph_adj_add_one hs _)).symm
      rw [edgeSet_mk_eq_of_eq rfl (congrArg (x, ·) hsucc.symm) (h₂ := h1'.symm),
        edgeSet_mk_swap (h₂ := h1')] at heq
      have hxy := hprop (x, extendProjBlock j₀ k) (x, extendProjBlock j₀ (k - 1))
        (x, extendProjBlock j₀ k + 1) h1' hS2 heq
      rw [eq_sub_of_add_eq hsucc.symm] at hxy
      exact (fin_add_one_ne_sub_one hs (extendProjBlock j₀ k)).symm (Prod.mk.inj hxy).2
  rcases hnb h₁ with ⟨y₁, hy₁, rfl⟩ | rfl | rfl <;>
    rcases hnb h₂ with ⟨y₂, hy₂, rfl⟩ | rfl | rfl
  · rw [extendedColoring_internal hs r c j₀ β α k h₁,
      extendedColoring_internal hs r c j₀ β α k h₂] at hcol
    have hxy := hprop (x, extendProjBlock j₀ k) (y₁, extendProjBlock j₀ k)
      (y₂, extendProjBlock j₀ k) (boxProd_adj_left.mpr hy₁) (boxProd_adj_left.mpr hy₂) hcol
    exact Prod.ext (Prod.ext_iff.mp hxy).1 rfl
  · have h2' : (H □ cycleGraph (s + r)).Adj (x, k - 1) (x, (k - 1) + 1) := by
      simpa [sub_add_cancel] using h₂.symm
    rw [edgeSet_mk_swap (h₂ := h₂.symm),
      edgeSet_mk_eq_of_eq rfl (congrArg (x, ·) (sub_add_cancel k 1).symm) (h₂ := h2')] at hcol
    exact False.elim (hadj_ne_int_bridge y₁ hy₁ (k - 1) h2' (Or.inr (sub_add_cancel k 1).symm) hcol)
  · exact False.elim (hadj_ne_int_bridge y₁ hy₁ k h₂ (Or.inl rfl) hcol)
  · have h1' : (H □ cycleGraph (s + r)).Adj (x, k - 1) (x, (k - 1) + 1) := by
      simpa [sub_add_cancel] using h₁.symm
    rw [edgeSet_mk_swap (h₂ := h₁.symm),
      edgeSet_mk_eq_of_eq rfl (congrArg (x, ·) (sub_add_cancel k 1).symm) (h₂ := h1')] at hcol
    exact False.elim (hadj_ne_int_bridge y₂ hy₂ (k - 1) h1'
      (Or.inr (sub_add_cancel k 1).symm) hcol.symm)
  · rfl
  · rw [edgeSet_mk_swap (h₂ := h₁.symm)] at hcol
    exact False.elim (hadj_bridges h₁.symm h₂ hcol)
  · exact False.elim (hadj_ne_int_bridge y₂ hy₂ k h₁ (Or.inl rfl) hcol.symm)
  · rw [edgeSet_mk_swap (h₂ := h₂.symm)] at hcol
    exact False.elim (hadj_bridges h₂.symm h₁ hcol.symm)
  · rfl

end Papers.arxiv_2108_11839
