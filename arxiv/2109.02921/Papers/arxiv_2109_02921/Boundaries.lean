/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Lukoťka, "Circular flow number of
   Goldberg snarks", arXiv:2109.02921, https://arxiv.org/abs/2109.02921, DOI:
   https://doi.org/10.1016/j.disc.2023.113792. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02921.OptimalCut

import Mathlib.Tactic.Ring

/-!
# Left/Right Boundaries and Boundary Uniqueness (`Claim 3`)

This module formalizes left and right boundaries (`IsLeftBoundary`, `IsRightBoundary`) of a cut `S`
in `H_{2k+1}` and proves **`Claim 3`** (`leftBoundary_unique` and
`rightBoundary_unique`) from `goldberg.tex:198-208`.

## Source correspondence (`goldberg.tex`)

* `L198-205`: `BlockComplPath`, `IsLeftBoundary`, `IsRightBoundary`,
  `isRightBoundary_iff_isLeftBoundary_rev`.
* `Claim 3` (`L206-208`): `leftBoundary_unique`, `rightBoundary_unique`.
-/

public section

namespace Papers.arxiv_2109_02921

open Finset Set Graph
open scoped Graph Sym2

section Boundaries

/-- Existence of a `V(H) \ S`-path inside block `i` from `s` to `t`. -/
def BlockComplPath (k : ℕ) (S : Set (ReducedVertex k)) (i : ZMod (2 * k + 1))
    (s t : BlockSlot) : Prop :=
  ∃ w : (reducedGoldbergGraph k).Walk (.block s i) (.block t i),
    ∀ v ∈ w.support, (∃ u : BlockSlot, v = .block u i) ∧ v ∉ S

theorem blockComplPath_def (k : ℕ) (S : Set (ReducedVertex k)) (i : ZMod (2 * k + 1))
    (s t : BlockSlot) :
    BlockComplPath k S i s t ↔
      ∃ w : (reducedGoldbergGraph k).Walk (.block s i) (.block t i),
        ∀ v ∈ w.support, (∃ u : BlockSlot, v = .block u i) ∧ v ∉ S := Iff.rfl

/-- Left boundary predicate on block `i` (`goldberg.tex:198-204`). -/
def IsLeftBoundary (k : ℕ) (S : Set (ReducedVertex k)) (i : ZMod (2 * k + 1)) : Prop :=
  (ReducedVertex.block .a (i + 1) ∉ S ∧ ReducedVertex.block .b i ∈ S ∧
      ReducedVertex.block .f (i + 1) ∈ S) ∨
    (ReducedVertex.block .f (i + 1) ∉ S ∧ ReducedVertex.block .a (i + 1) ∈ S ∧
      ReducedVertex.block .g i ∈ S) ∨
    (ReducedVertex.block .a (i + 1) ∉ S ∧ ReducedVertex.block .f (i + 1) ∉ S ∧
      ReducedVertex.block .b i ∈ S ∧ ReducedVertex.block .g i ∈ S) ∨
    ((ReducedVertex.block .b i ∉ S ∨ ReducedVertex.block .g i ∉ S) ∧
      ¬ ∃ x ∈ ({BlockSlot.b, BlockSlot.g} : Set BlockSlot),
        ∃ y ∈ ({BlockSlot.a, BlockSlot.f} : Set BlockSlot), BlockComplPath k S i x y)

theorem isLeftBoundary_def (k : ℕ) (S : Set (ReducedVertex k)) (i : ZMod (2 * k + 1)) :
    IsLeftBoundary k S i ↔
      (ReducedVertex.block .a (i + 1) ∉ S ∧ ReducedVertex.block .b i ∈ S ∧
          ReducedVertex.block .f (i + 1) ∈ S) ∨
        (ReducedVertex.block .f (i + 1) ∉ S ∧ ReducedVertex.block .a (i + 1) ∈ S ∧
          ReducedVertex.block .g i ∈ S) ∨
        (ReducedVertex.block .a (i + 1) ∉ S ∧ ReducedVertex.block .f (i + 1) ∉ S ∧
          ReducedVertex.block .b i ∈ S ∧ ReducedVertex.block .g i ∈ S) ∨
        ((ReducedVertex.block .b i ∉ S ∨ ReducedVertex.block .g i ∉ S) ∧
          ¬ ∃ x ∈ ({BlockSlot.b, BlockSlot.g} : Set BlockSlot),
            ∃ y ∈ ({BlockSlot.a, BlockSlot.f} : Set BlockSlot), BlockComplPath k S i x y) :=
  Iff.rfl

/-- Right boundary predicate on block `i`, obtained via block reversal (`goldberg.tex:205`). -/
def IsRightBoundary (k : ℕ) (S : Set (ReducedVertex k)) (i : ZMod (2 * k + 1)) : Prop :=
  (ReducedVertex.block .b (i - 1) ∉ S ∧ ReducedVertex.block .a i ∈ S ∧
      ReducedVertex.block .g (i - 1) ∈ S) ∨
    (ReducedVertex.block .g (i - 1) ∉ S ∧ ReducedVertex.block .b (i - 1) ∈ S ∧
      ReducedVertex.block .f i ∈ S) ∨
    (ReducedVertex.block .b (i - 1) ∉ S ∧ ReducedVertex.block .g (i - 1) ∉ S ∧
      ReducedVertex.block .a i ∈ S ∧ ReducedVertex.block .f i ∈ S) ∨
    ((ReducedVertex.block .a i ∉ S ∨ ReducedVertex.block .f i ∉ S) ∧
      ¬ ∃ x ∈ ({BlockSlot.a, BlockSlot.f} : Set BlockSlot),
        ∃ y ∈ ({BlockSlot.b, BlockSlot.g} : Set BlockSlot), BlockComplPath k S i x y)

theorem isRightBoundary_def (k : ℕ) (S : Set (ReducedVertex k)) (i : ZMod (2 * k + 1)) :
    IsRightBoundary k S i ↔
      (ReducedVertex.block .b (i - 1) ∉ S ∧ ReducedVertex.block .a i ∈ S ∧
          ReducedVertex.block .g (i - 1) ∈ S) ∨
        (ReducedVertex.block .g (i - 1) ∉ S ∧ ReducedVertex.block .b (i - 1) ∈ S ∧
          ReducedVertex.block .f i ∈ S) ∨
        (ReducedVertex.block .b (i - 1) ∉ S ∧ ReducedVertex.block .g (i - 1) ∉ S ∧
          ReducedVertex.block .a i ∈ S ∧ ReducedVertex.block .f i ∈ S) ∨
        ((ReducedVertex.block .a i ∉ S ∨ ReducedVertex.block .f i ∉ S) ∧
          ¬ ∃ x ∈ ({BlockSlot.a, BlockSlot.f} : Set BlockSlot),
            ∃ y ∈ ({BlockSlot.b, BlockSlot.g} : Set BlockSlot), BlockComplPath k S i x y) :=
  Iff.rfl

theorem blockComplPath_rev_iff {k : ℕ} (S : Set (ReducedVertex k))
    (i : ZMod (2 * k + 1)) (s t : BlockSlot) :
    BlockComplPath k S i s t ↔
      BlockComplPath k (ReducedVertex.rev ⁻¹' S) (-i) s.rev t.rev := by
  have aux : ∀ {S' : Set (ReducedVertex k)} {i' : ZMod (2 * k + 1)} {s' t' : BlockSlot},
      BlockComplPath k S' i' s' t' →
        BlockComplPath k (ReducedVertex.rev ⁻¹' S') (-i') s'.rev t'.rev := by
    rintro S' i' s' t' ⟨w, hw⟩
    have hmap : ∀ {u v : ReducedVertex k} (p : (reducedGoldbergGraph k).Walk u v),
        (∀ z ∈ p.support, (∃ sl : BlockSlot, z = .block sl i') ∧ z ∉ S') →
        ∃ q : (reducedGoldbergGraph k).Walk u.rev v.rev,
          ∀ y ∈ q.support,
            (∃ sl : BlockSlot, y = .block sl (-i')) ∧ y ∉ (ReducedVertex.rev ⁻¹' S') := by
      intro u v p hp
      induction p with
      | @nil u₀ =>
        refine ⟨.nil, fun y hy ↦ ?_⟩
        rw [Graph.Walk.support_nil, List.mem_singleton] at hy
        subst hy
        obtain ⟨⟨sl, hsl⟩, huS⟩ := hp u₀ (by simp)
        exact ⟨⟨sl.rev, by rw [hsl]; rfl⟩, fun h ↦ huS (by simpa using h)⟩
      | @cons u₀ m z e hlink q_tail ih =>
        have hlink' : (reducedGoldbergGraph k).IsLink
            ((revIso k).edgeEquiv ⟨e, hlink.edge_mem⟩).1 u₀.rev m.rev := by
          simpa using (revIso k).map_isLink hlink
        have htail : ∀ w₀ ∈ q_tail.support,
            (∃ sl : BlockSlot, w₀ = .block sl i') ∧ w₀ ∉ S' := fun w₀ hw₀ ↦
          hp w₀ (by rw [Graph.Walk.support_cons]; exact List.mem_cons_of_mem _ hw₀)
        obtain ⟨q', hq'⟩ := ih htail
        refine ⟨Graph.Walk.cons ((revIso k).edgeEquiv ⟨e, hlink.edge_mem⟩).1 hlink' q',
          fun y hy ↦ ?_⟩
        rw [Graph.Walk.support_cons, List.mem_cons] at hy
        rcases hy with rfl | hy
        · obtain ⟨⟨sl, hsl⟩, huS⟩ := hp u₀ (by simp)
          exact ⟨⟨sl.rev, by rw [hsl]; rfl⟩, fun h ↦ huS (by simpa using h)⟩
        · exact hq' y hy
    obtain ⟨q, hq⟩ := hmap w hw
    have hs_eq : (ReducedVertex.block s' i').rev = .block s'.rev (-i') := rfl
    have ht_eq : (ReducedVertex.block t' i').rev = .block t'.rev (-i') := rfl
    refine ⟨q.copy hs_eq ht_eq, fun y hy ↦ ?_⟩
    rw [Graph.Walk.support_copy] at hy
    exact hq y hy
  constructor
  · exact aux
  · intro h
    have h' := aux h
    have hpre : ReducedVertex.rev ⁻¹' (ReducedVertex.rev ⁻¹' S) = S := by
      ext v; simp
    simpa [hpre, BlockSlot.rev_rev, neg_neg] using h'

theorem isRightBoundary_iff_isLeftBoundary_rev {k : ℕ} (S : Set (ReducedVertex k))
    (i : ZMod (2 * k + 1)) :
    IsRightBoundary k S i ↔ IsLeftBoundary k (ReducedVertex.rev ⁻¹' S) (-i) := by
  have h1 : ∀ s : BlockSlot, ∀ j : ZMod (2 * k + 1),
      (ReducedVertex.block s j ∈ (ReducedVertex.rev ⁻¹' S)) ↔
        ReducedVertex.block s.rev (-j) ∈ S := fun _ _ ↦ Iff.rfl
  simp only [IsRightBoundary, IsLeftBoundary, h1, BlockSlot.rev_a, BlockSlot.rev_b,
    BlockSlot.rev_f, BlockSlot.rev_g]
  have hidx1 : -i + 1 = -(i - 1) := by ring
  rw [hidx1]
  simp only [neg_neg]
  have hpath : (∃ x ∈ ({BlockSlot.a, BlockSlot.f} : Set BlockSlot),
      ∃ y ∈ ({BlockSlot.b, BlockSlot.g} : Set BlockSlot), BlockComplPath k S i x y) ↔
      (∃ x ∈ ({BlockSlot.b, BlockSlot.g} : Set BlockSlot),
        ∃ y ∈ ({BlockSlot.a, BlockSlot.f} : Set BlockSlot),
          BlockComplPath k (ReducedVertex.rev ⁻¹' S) (-i) x y) := by
    constructor
    · rintro ⟨x, hx, y, hy, h⟩
      refine ⟨x.rev, ?_, y.rev, ?_, (blockComplPath_rev_iff S i x y).mp h⟩
      · rcases hx with rfl | rfl <;> simp
      · rcases hy with rfl | rfl <;> simp
    · rintro ⟨x, hx, y, hy, h⟩
      refine ⟨x.rev, ?_, y.rev, ?_, ?_⟩
      · rcases hx with rfl | rfl <;> simp
      · rcases hy with rfl | rfl <;> simp
      · have h' := (blockComplPath_rev_iff (ReducedVertex.rev ⁻¹' S) (-i) x y).mp h
        have hpre : ReducedVertex.rev ⁻¹' (ReducedVertex.rev ⁻¹' S) = S := by ext v; simp
        rwa [hpre, neg_neg] at h'
  rw [hpath]

private theorem zmod_one_ne_zero' {k : ℕ} (hk : 1 ≤ k) : (1 : ZMod (2 * k + 1)) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  change ((1 : ℕ) : ZMod (2 * k + 1)).val = (0 : ZMod (2 * k + 1)).val at hv
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

private def inOpenArc {k : ℕ} (i j m : ZMod (2 * k + 1)) : Prop :=
  0 < (m - i).val ∧ (m - i).val < (j - i).val

private theorem not_inOpenArc_self_left {k : ℕ} (i j : ZMod (2 * k + 1)) :
    ¬ inOpenArc i j i := by
  simp [inOpenArc]

private theorem zmod_sub_val_add {k : ℕ} {x y : ZMod (2 * k + 1)} (hxy : x ≠ y) :
    (x - y).val + (y - x).val = 2 * k + 1 := by
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  have hpos1 : 0 < (x - y).val := by
    by_contra h0
    have hz : (x - y).val = 0 := by omega
    have heq : x - y = 0 := by rw [← ZMod.natCast_zmod_val (x - y), hz]; rfl
    exact hxy (sub_eq_zero.mp heq)
  have hlt1 : (x - y).val < 2 * k + 1 := (x - y).val_lt
  have hlt2 : (y - x).val < 2 * k + 1 := (y - x).val_lt
  have h1 : (x - y) + (y - x) = 0 := by ring
  have hval := congrArg ZMod.val h1
  rw [ZMod.val_zero, ZMod.val_add] at hval
  rcases Nat.dvd_of_mod_eq_zero hval with ⟨t, ht⟩
  have ht0 : t ≠ 0 := fun h0 ↦ by rw [h0, Nat.mul_zero] at ht; omega
  have ht2 : t < 2 := by
    by_contra hge
    have h2 : (2 * k + 1) * 2 ≤ (x - y).val + (y - x).val :=
      ht ▸ Nat.mul_le_mul_left (2 * k + 1) (by omega)
    omega
  have ht1 : t = 1 := by omega
  rw [ht1, Nat.mul_one] at ht
  exact ht

private theorem openArc_partition {k : ℕ} {i j : ZMod (2 * k + 1)} (hij : i ≠ j)
    (m : ZMod (2 * k + 1)) :
    (m = i ∧ ¬ m = j ∧ ¬ inOpenArc i j m ∧ ¬ inOpenArc j i m) ∨
    (¬ m = i ∧ m = j ∧ ¬ inOpenArc i j m ∧ ¬ inOpenArc j i m) ∨
    (¬ m = i ∧ ¬ m = j ∧ inOpenArc i j m ∧ ¬ inOpenArc j i m) ∨
    (¬ m = i ∧ ¬ m = j ∧ ¬ inOpenArc i j m ∧ inOpenArc j i m) := by
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  have hd_pos : 0 < (j - i).val := by
    by_contra h0
    have hz : (j - i).val = 0 := by omega
    have heq : j - i = 0 := by rw [← ZMod.natCast_zmod_val (j - i), hz]; rfl
    exact hij (sub_eq_zero.mp heq).symm
  have hsum_ij : (i - j).val = 2 * k + 1 - (j - i).val := by
    have := zmod_sub_val_add hij.symm
    omega
  by_cases hmi : m = i
  · have hmi0 : (m - i).val = 0 := by subst hmi; simp
    have hmj0 : (m - j).val = 2 * k + 1 - (j - i).val := by subst hmi; exact hsum_ij
    left
    refine ⟨hmi, fun h ↦ hij (hmi.symm.trans h),
      fun h ↦ by simp [inOpenArc, hmi0] at h,
      fun h ↦ by simp [inOpenArc, hmj0, hsum_ij] at h⟩
  · have hmi_pos : 0 < (m - i).val := by
      by_contra h0
      have hz : (m - i).val = 0 := by omega
      have heq : m - i = 0 := by rw [← ZMod.natCast_zmod_val (m - i), hz]; rfl
      exact hmi (sub_eq_zero.mp heq)
    have hmi_lt : (m - i).val < 2 * k + 1 := (m - i).val_lt
    by_cases hmj : m = j
    · right; left
      refine ⟨hmi, hmj, fun h ↦ by subst hmj; simp [inOpenArc] at h,
        fun h ↦ by subst hmj; simp [inOpenArc] at h⟩
    · have hne : (m - i).val ≠ (j - i).val := fun h ↦ hmj (sub_left_inj.mp (by
        rw [← ZMod.natCast_zmod_val (m - i), ← ZMod.natCast_zmod_val (j - i), h]))
      have hmj_val : (m - j).val = if (j - i).val ≤ (m - i).val then
          (m - i).val - (j - i).val else 2 * k + 1 - ((j - i).val - (m - i).val) := by
        have hEq : m - j = (m - i) - (j - i) := by ring
        split_ifs with hle
        · rw [hEq, ZMod.val_sub hle]
        · have hEq2 : j - m = (j - i) - (m - i) := by ring
          have hjm_val : (j - m).val = (j - i).val - (m - i).val := by
            rw [hEq2, ZMod.val_sub (by omega)]
          have hadd := zmod_sub_val_add (x := m) (y := j) hmj
          omega
      by_cases hlt : (m - i).val < (j - i).val
      · right; right; left
        refine ⟨hmi, hmj, ⟨hmi_pos, hlt⟩, fun h ↦ ?_⟩
        rw [inOpenArc, hmj_val, hsum_ij] at h
        split_ifs at h with hle
        · omega
        · omega
      · have hgt : (j - i).val < (m - i).val := by omega
        right; right; right
        refine ⟨hmi, hmj, fun h ↦ by simp [inOpenArc] at h; omega, ?_⟩
        rw [inOpenArc, hmj_val, hsum_ij]
        split_ifs with hle
        · exact ⟨by omega, by omega⟩
        · exfalso; omega

private theorem openArc_step {k : ℕ} (hk : 1 ≤ k) {i j m : ZMod (2 * k + 1)} (hij : i ≠ j)
    (hm_ne_i : m ≠ i) (hm_ne_j : m ≠ j) :
    (inOpenArc i j m ↔ inOpenArc i j (m + 1) ∨ m + 1 = j) := by
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  have h1 : (1 : ZMod (2 * k + 1)).val = 1 := by
    change ((1 : ℕ) : ZMod (2 * k + 1)).val = 1
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hd_pos : 0 < (j - i).val := by
    by_contra h0
    have hz : (j - i).val = 0 := by omega
    have heq : j - i = 0 := by rw [← ZMod.natCast_zmod_val (j - i), hz]; rfl
    exact hij (sub_eq_zero.mp heq).symm
  have hmi_pos : 0 < (m - i).val := by
    by_contra h0
    have hz : (m - i).val = 0 := by omega
    have heq : m - i = 0 := by rw [← ZMod.natCast_zmod_val (m - i), hz]; rfl
    exact hm_ne_i (sub_eq_zero.mp heq)
  have hmi_ne_j : (m - i).val ≠ (j - i).val := fun h ↦ hm_ne_j (sub_left_inj.mp (by
    rw [← ZMod.natCast_zmod_val (m - i), ← ZMod.natCast_zmod_val (j - i), h]))
  have hmi_lt : (m - i).val < 2 * k + 1 := (m - i).val_lt
  have hm1 : (m + 1 - i).val =
      if (m - i).val + 1 = 2 * k + 1 then 0 else (m - i).val + 1 := by
    have hEq : m + 1 - i = (m - i) + 1 := by ring
    rw [hEq, ZMod.val_add, h1]
    split_ifs with htop
    · rw [htop, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hji_lt : (j - i).val < 2 * k + 1 := (j - i).val_lt
  have hm1_eq_j : (m + 1 = j) ↔ (m - i).val + 1 = (j - i).val := by
    have hEq : (m + 1 = j) ↔ (m + 1 - i = j - i) := ⟨fun h ↦ by rw [h], fun h ↦ sub_left_inj.mp h⟩
    rw [hEq]
    constructor
    · intro h
      have hval := congrArg ZMod.val h
      rw [hm1] at hval
      split_ifs at hval with htop <;> omega
    · intro h
      have hv : (m + 1 - i).val = (j - i).val := by
        rw [hm1]
        split_ifs with htop
        · omega
        · exact h
      rw [← ZMod.natCast_zmod_val (m + 1 - i), ← ZMod.natCast_zmod_val (j - i), hv]
  rw [inOpenArc, inOpenArc, hm1_eq_j, hm1]
  split_ifs with htop <;> constructor <;> intro h <;> omega

private theorem openArc_succ_of_left {k : ℕ} (hk : 1 ≤ k) {i j : ZMod (2 * k + 1)} (hij : i ≠ j) :
    inOpenArc i j (i + 1) ∨ i + 1 = j := by
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  have h1 : (1 : ZMod (2 * k + 1)).val = 1 := by
    change ((1 : ℕ) : ZMod (2 * k + 1)).val = 1
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hj_pos : 0 < (j - i).val := by
    by_contra h0
    have hz : (j - i).val = 0 := by omega
    have heq : j - i = 0 := by rw [← ZMod.natCast_zmod_val (j - i), hz]; rfl
    exact hij (sub_eq_zero.mp heq).symm
  have hEq : i + 1 - i = (1 : ZMod (2 * k + 1)) := by ring
  by_cases h : i + 1 = j
  · exact .inr h
  · left
    refine ⟨by rw [hEq, h1]; omega, ?_⟩
    rw [hEq, h1]
    have hne : (j - i).val ≠ 1 := fun hj1 ↦ h (by
      have hsub : j - i = (1 : ZMod (2 * k + 1)) := by
        rw [← ZMod.natCast_zmod_val (j - i), hj1, Nat.cast_one]
      exact ((eq_add_of_sub_eq hsub).trans (add_comm 1 i)).symm)
    omega

private theorem openArc_succ_mem {k : ℕ} (hk : 1 ≤ k) {i j m : ZMod (2 * k + 1)} (hij : i ≠ j)
    (hm : m = i ∨ inOpenArc i j m) : inOpenArc i j (m + 1) ∨ m + 1 = j := by
  rcases hm with rfl | hoa
  · exact openArc_succ_of_left hk hij
  · rcases openArc_partition hij m with ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨hmi, hmj, _, _⟩ |
      ⟨_, _, h1, _⟩
    · exact absurd hoa h1
    · exact absurd hoa h1
    · exact (openArc_step hk hij hmi hmj).mp hoa
    · exact absurd hoa h1

private theorem openArc_not_other {k : ℕ} {i j m : ZMod (2 * k + 1)} (hij : i ≠ j)
    (h1 : inOpenArc i j m ∨ m = j) (h2 : inOpenArc j i m ∨ m = j) : m = j := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact (openArc_partition hij m).elim (fun h ↦ absurd h1 h.2.2.1)
        (fun h ↦ h.elim (fun h' ↦ absurd h1 h'.2.2.1)
          (fun h' ↦ h'.elim (fun h'' ↦ absurd h2 h''.2.2.2) (fun h'' ↦ absurd h1 h''.2.2.1)))
    · rfl
  · rfl

private theorem blockComplPath_step {k : ℕ} {S : Set (ReducedVertex k)} {idx : ZMod (2 * k + 1)}
    {x s t : BlockSlot} (hpath : BlockComplPath k S idx x s)
    (he : ∃ e, (reducedGoldbergGraph k).IsLink e (.block s idx) (.block t idx))
    (htS : ReducedVertex.block t idx ∉ S) :
    BlockComplPath k S idx x t := by
  obtain ⟨w, hw⟩ := hpath
  obtain ⟨e, he_link⟩ := he
  refine ⟨w.append he_link.toWalk, fun v hv ↦ ?_⟩
  rw [Graph.Walk.support_append, List.mem_append] at hv
  rcases hv with hv | hv
  · exact hw v hv
  · rw [Graph.IsLink.support_toWalk] at hv
    simp only [List.tail_cons, List.mem_singleton] at hv
    subst hv
    exact ⟨⟨t, rfl⟩, htS⟩

private theorem isLink_block_block_cases {k : ℕ} {s t : BlockSlot}
    {m n : ZMod (2 * k + 1)} {e : ReducedEdge k}
    (he : (reducedGoldbergGraph k).IsLink e (.block s m) (.block t n)) :
    m = n ∨
    (n = m + 1 ∧ ((s = .b ∧ t = .a) ∨ (s = .g ∧ t = .f))) ∨
    (m = n + 1 ∧ ((t = .b ∧ s = .a) ∨ (t = .g ∧ s = .f))) := by
  rw [isLink_reducedGoldbergGraph_iff] at he
  rcases e with ⟨es, j⟩
  cases es <;> simp only [reducedEnds_ab, reducedEnds_ba, reducedEnds_ae, reducedEnds_bc,
    reducedEnds_cd, reducedEnds_de, reducedEnds_cf, reducedEnds_eg, reducedEnds_fg,
    reducedEnds_gf, reducedEnds_dh, Sym2.eq_iff, ReducedVertex.block.injEq] at he
  · rcases he with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ <;> exact .inl rfl
  · rcases he with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    · exact .inr (.inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩)
    · exact .inr (.inr ⟨rfl, .inl ⟨rfl, rfl⟩⟩)
  · rcases he with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ <;> exact .inl rfl
  · rcases he with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ <;> exact .inl rfl
  · rcases he with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ <;> exact .inl rfl
  · rcases he with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ <;> exact .inl rfl
  · rcases he with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ <;> exact .inl rfl
  · rcases he with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ <;> exact .inl rfl
  · rcases he with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ <;> exact .inl rfl
  · rcases he with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    · exact .inr (.inl ⟨rfl, .inr ⟨rfl, rfl⟩⟩)
    · exact .inr (.inr ⟨rfl, .inr ⟨rfl, rfl⟩⟩)
  · simp at he

/-- **`Claim 3` (left-boundary uniqueness, `goldberg.tex:206-208`)**:
if `center ∈ S` and `H_{2k+1}[V \ S]` is connected, there is at most one left boundary block. -/
theorem leftBoundary_unique {k : ℕ} (hk : 1 ≤ k) {S : Set (ReducedVertex k)}
    (hc : ReducedVertex.center ∈ S)
    (hcompl : ((reducedGoldbergGraph k).induce (V(reducedGoldbergGraph k) \ S)).Connected)
    {i j : ZMod (2 * k + 1)} (hi : IsLeftBoundary k S i) (hj : IsLeftBoundary k S j) :
    i = j := by
  by_contra hij
  let H := reducedGoldbergGraph k
  let U := V(H) \ S
  let ReachBG (idx : ZMod (2 * k + 1)) (s : BlockSlot) : Prop :=
    ∃ x ∈ ({BlockSlot.b, BlockSlot.g} : Set BlockSlot), BlockComplPath k S idx x s
  let HasPath4 (idx : ZMod (2 * k + 1)) : Prop :=
    (ReducedVertex.block .b idx ∉ S ∨ ReducedVertex.block .g idx ∉ S) ∧
      ¬ ∃ x ∈ ({BlockSlot.b, BlockSlot.g} : Set BlockSlot),
        ∃ y ∈ ({BlockSlot.a, BlockSlot.f} : Set BlockSlot), BlockComplPath k S idx x y
  let inRightSide (idx : ZMod (2 * k + 1)) (s : BlockSlot) : Prop :=
    HasPath4 idx ∧ ReachBG idx s
  let inSide (a b : ZMod (2 * k + 1)) (s : BlockSlot) (m : ZMod (2 * k + 1)) : Prop :=
    inOpenArc a b m ∨ (m = a ∧ inRightSide a s) ∨ (m = b ∧ ¬ inRightSide b s)
  let inPart1 : ReducedVertex k → Prop
    | .center => False
    | .block s m => ReducedVertex.block s m ∈ U ∧ inSide i j s m
  let inPart2 : ReducedVertex k → Prop
    | .center => False
    | .block s m => ReducedVertex.block s m ∈ U ∧ inSide j i s m
  have hPart1_sub : ∀ v, inPart1 v → v ∈ U := fun v hv ↦ by
    cases v with | center => exact absurd hv id | block _ _ => exact hv.1
  have hPart2_sub : ∀ v, inPart2 v → v ∈ U := fun v hv ↦ by
    cases v with | center => exact absurd hv id | block _ _ => exact hv.1
  have hcov : ∀ v ∈ U, inPart1 v ∨ inPart2 v := fun v hv ↦ by
    cases v with
    | center => exact absurd hc hv.2
    | block s m =>
      rcases openArc_partition hij m with
        ⟨rfl, -, _, _⟩ | ⟨-, rfl, _, _⟩ | ⟨-, -, h1, _⟩ | ⟨-, -, _, h2⟩
      · by_cases hr : inRightSide m s
        · exact .inl ⟨hv, .inr (.inl ⟨rfl, hr⟩)⟩
        · exact .inr ⟨hv, .inr (.inr ⟨rfl, hr⟩)⟩
      · by_cases hr : inRightSide m s
        · exact .inr ⟨hv, .inr (.inl ⟨rfl, hr⟩)⟩
        · exact .inl ⟨hv, .inr (.inr ⟨rfl, hr⟩)⟩
      · exact .inl ⟨hv, .inl h1⟩
      · exact .inr ⟨hv, .inl h2⟩
  have hdisj : ∀ v, inPart1 v → inPart2 v → False := fun v h1 h2 ↦ by
    cases v with
    | center => exact h1
    | block s m =>
      rcases openArc_partition hij m with
        ⟨rfl, hmj, h1o, h2o⟩ | ⟨hmi, rfl, h1o, h2o⟩ | ⟨hmi, hmj, h1o, h2o⟩ | ⟨hmi, hmj, h1o, h2o⟩
      · rcases h1.2 with h | ⟨_, hr⟩ | ⟨heq, _⟩
        · exact h1o h
        · rcases h2.2 with h | ⟨heq, _⟩ | ⟨_, nhr⟩
          · exact h2o h
          · exact hmj heq
          · exact nhr hr
        · exact hmj heq
      · rcases h2.2 with h | ⟨_, hr⟩ | ⟨heq, _⟩
        · exact h2o h
        · rcases h1.2 with h | ⟨heq, _⟩ | ⟨_, nhr⟩
          · exact h1o h
          · exact hmi heq
          · exact nhr hr
        · exact hmi heq
      · rcases h2.2 with h | ⟨heq, _⟩ | ⟨heq, _⟩
        · exact h2o h
        · exact hmj heq
        · exact hmi heq
      · rcases h1.2 with h | ⟨heq, _⟩ | ⟨heq, _⟩
        · exact h1o h
        · exact hmi heq
        · exact hmj heq
  have hbg_right : ∀ idx s, HasPath4 idx → s ∈ ({BlockSlot.b, BlockSlot.g} : Set BlockSlot) →
      ReducedVertex.block s idx ∈ U → inRightSide idx s := fun idx s hp hs hu ↦
    ⟨hp, s, hs, ⟨.nil, fun v hv ↦ by
      simp only [Graph.Walk.support_nil, List.mem_singleton] at hv
      exact hv ▸ ⟨⟨s, rfl⟩, hu.2⟩⟩⟩
  have haf_not_right : ∀ idx s, s ∈ ({BlockSlot.a, BlockSlot.f} : Set BlockSlot) →
      ¬ inRightSide idx s := fun idx s hs ⟨hp, x, hx, hpath⟩ ↦ hp.2 ⟨x, hx, s, hs, hpath⟩
  have hcross_blocked : ∀ idx : ZMod (2 * k + 1), IsLeftBoundary k S idx → ¬ HasPath4 idx →
      (ReducedVertex.block .b idx ∈ S ∨ ReducedVertex.block .a (idx + 1) ∈ S) ∧
      (ReducedVertex.block .g idx ∈ S ∨ ReducedVertex.block .f (idx + 1) ∈ S) := by
    intro idx hlb hnp
    rcases hlb with ⟨_, hb, hf⟩ | ⟨_, ha, hg⟩ | ⟨_, _, hb, hg⟩ | h4
    · exact ⟨.inl hb, .inr hf⟩
    · exact ⟨.inr ha, .inl hg⟩
    · exact ⟨.inl hb, .inl hg⟩
    · exact absurd h4 hnp
  have side_witness : ∀ idx : ZMod (2 * k + 1), IsLeftBoundary k S idx →
      (∃ s ∈ ({BlockSlot.b, BlockSlot.g} : Set BlockSlot),
        ReducedVertex.block s idx ∈ U ∧ inRightSide idx s) ∨
      (∃ s ∈ ({BlockSlot.a, BlockSlot.f} : Set BlockSlot),
        ReducedVertex.block s (idx + 1) ∈ U) := by
    intro idx hlb
    rcases hlb with ⟨ha, _, _⟩ | ⟨hf, _, _⟩ | ⟨ha, _, _, _⟩ | ⟨hbg, hnp⟩
    · exact .inr ⟨.a, by simp, ⟨by simp [H], ha⟩⟩
    · exact .inr ⟨.f, by simp, ⟨by simp [H], hf⟩⟩
    · exact .inr ⟨.a, by simp, ⟨by simp [H], ha⟩⟩
    · rcases hbg with hb | hg
      · exact .inl ⟨.b, by simp, ⟨by simp [H], hb⟩,
          hbg_right idx .b ⟨.inl hb, hnp⟩ (by simp) ⟨by simp [H], hb⟩⟩
      · exact .inl ⟨.g, by simp, ⟨by simp [H], hg⟩,
          hbg_right idx .g ⟨.inr hg, hnp⟩ (by simp) ⟨by simp [H], hg⟩⟩
  have hex1 : ∃ v, inPart1 v := by
    rcases side_witness i hi with ⟨s, _, hu, hr⟩ | ⟨s, hs, hu⟩
    · exact ⟨.block s i, hu, .inr (.inl ⟨rfl, hr⟩)⟩
    · rcases openArc_succ_of_left hk hij with harc | heq
      · exact ⟨.block s (i + 1), hu, .inl harc⟩
      · exact ⟨.block s (i + 1), hu, .inr (.inr ⟨heq, haf_not_right j s hs⟩)⟩
  have hex2 : ∃ v, inPart2 v := by
    rcases side_witness j hj with ⟨s, _, hu, hr⟩ | ⟨s, hs, hu⟩
    · exact ⟨.block s j, hu, .inr (.inl ⟨rfl, hr⟩)⟩
    · rcases openArc_succ_of_left hk (Ne.symm hij) with harc | heq
      · exact ⟨.block s (j + 1), hu, .inl harc⟩
      · exact ⟨.block s (j + 1), hu, .inr (.inr ⟨heq, haf_not_right i s hs⟩)⟩
  obtain ⟨v₁, hv₁⟩ := hex1
  obtain ⟨v₂, hv₂⟩ := hex2
  have hreach : (H.induce U).Reachable v₁ v₂ :=
    hcompl.reachable (by simpa [H, U] using hPart1_sub v₁ hv₁)
      (by simpa [H, U] using hPart2_sub v₂ hv₂)
  obtain ⟨-, ⟨w⟩⟩ := Graph.reachable_def.mp hreach
  clear hcompl hc hreach side_witness hPart1_sub hPart2_sub
  have hcross_dir : ∀ {a b : ZMod (2 * k + 1)}
      (ha : IsLeftBoundary k S a) (hb : IsLeftBoundary k S b)
      (hab : a ≠ b) {s t : BlockSlot} {m : ZMod (2 * k + 1)},
      ReducedVertex.block s m ∈ U → ReducedVertex.block t (m + 1) ∈ U →
      ((s = .b ∧ t = .a) ∨ (s = .g ∧ t = .f)) →
      inSide a b s m → inSide b a t (m + 1) → False := by
    intro a b ha hb hab s t m hmU hnU hst hA hB
    have ht_af : t ∈ ({BlockSlot.a, BlockSlot.f} : Set BlockSlot) := by
      rcases hst with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    have hs_bg : s ∈ ({BlockSlot.b, BlockSlot.g} : Set BlockSlot) := by
      rcases hst with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    have hnot_B : ¬ (inOpenArc b a (m + 1) ∨ (m + 1 = b ∧ inRightSide b t)) := by
      intro h
      rcases hA with hoa | ⟨hma, _⟩ | ⟨hmb, nhr⟩
      · have hsuc := openArc_succ_mem hk hab (.inr hoa)
        rcases h with hb_oa | ⟨heq, hrt⟩
        · have hm1b := openArc_not_other hab hsuc (.inl hb_oa)
          rw [hm1b] at hb_oa
          exact not_inOpenArc_self_left b a hb_oa
        · exact haf_not_right b t ht_af hrt
      · have hsuc := openArc_succ_mem hk hab (.inl hma)
        rcases h with hb_oa | ⟨_, hrt⟩
        · have hm1b := openArc_not_other hab hsuc (.inl hb_oa)
          rw [hm1b] at hb_oa
          exact not_inOpenArc_self_left b a hb_oa
        · exact haf_not_right b t ht_af hrt
      · by_cases hnp : HasPath4 b
        · rw [hmb] at hmU
          exact nhr (hbg_right b s hnp hs_bg hmU)
        · have hblk := hcross_blocked b hb hnp
          rw [hmb] at hmU hnU
          rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hblk.1.elim hmU.2 hnU.2
          · exact hblk.2.elim hmU.2 hnU.2
    rcases hB with hb_oa | ⟨heq, hrt⟩ | ⟨hm1a, _⟩
    · exact hnot_B (.inl hb_oa)
    · exact hnot_B (.inr ⟨heq, hrt⟩)
    · rcases hA with hoa | ⟨hma, _⟩ | ⟨hmb, nhr⟩
      · have hsuc := openArc_succ_mem hk hab (.inr hoa)
        rw [hm1a] at hsuc
        rcases hsuc with hoa' | heq
        · exact not_inOpenArc_self_left a b hoa'
        · exact hab heq
      · have h1 : (1 : ZMod (2 * k + 1)) = 0 := by
          rw [hma] at hm1a
          exact add_left_cancel (a := a) (by simpa using hm1a)
        exact zmod_one_ne_zero' hk h1
      · by_cases hnp : HasPath4 b
        · rw [hmb] at hmU
          exact nhr (hbg_right b s hnp hs_bg hmU)
        · have hblk := hcross_blocked b hb hnp
          rw [hmb] at hmU hnU
          rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hblk.1.elim hmU.2 hnU.2
          · exact hblk.2.elim hmU.2 hnU.2
  have hno_edge : ∀ u v e, (H.induce U).IsLink e u v → inPart1 u → inPart2 v → False := by
    rintro u v e ⟨hlink, huU, hvU⟩ hu1 hv2
    cases u with
    | center => exact hu1
    | block s m =>
      cases v with
      | center => exact hv2
      | block t n =>
        rcases isLink_block_block_cases hlink with rfl | ⟨rfl, hst⟩ | ⟨rfl, hst⟩
        · rcases openArc_partition hij m with
            ⟨rfl, hmj, h1o, h2o⟩ | ⟨hmi, rfl, h1o, h2o⟩ |
            ⟨hmi, hmj, h1o, h2o⟩ | ⟨hmi, hmj, h1o, h2o⟩
          · rcases hu1.2 with h | ⟨_, hrA⟩ | ⟨heq, _⟩
            · exact h1o h
            · rcases hv2.2 with h | ⟨heq, _⟩ | ⟨_, nhrB⟩
              · exact h2o h
              · exact hmj heq
              · exact nhrB ⟨hrA.1, hrA.2.imp fun x hx ↦
                  ⟨hx.1, blockComplPath_step hx.2 ⟨e, hlink⟩ hvU.2⟩⟩
            · exact hmj heq
          · rcases hu1.2 with h | ⟨heq, _⟩ | ⟨_, nhrA⟩
            · exact h1o h
            · exact hmi heq
            · rcases hv2.2 with h | ⟨_, hrB⟩ | ⟨heq, _⟩
              · exact h2o h
              · exact nhrA ⟨hrB.1, hrB.2.imp fun x hx ↦
                  ⟨hx.1, blockComplPath_step hx.2 ⟨e, hlink.symm⟩ huU.2⟩⟩
              · exact hmi heq
          · rcases hv2.2 with h | ⟨heq, _⟩ | ⟨heq, _⟩
            · exact h2o h
            · exact hmj heq
            · exact hmi heq
          · rcases hu1.2 with h | ⟨heq, _⟩ | ⟨heq, _⟩
            · exact h1o h
            · exact hmi heq
            · exact hmj heq
        · exact hcross_dir hi hj hij huU hvU hst hu1.2 hv2.2
        · exact hcross_dir hj hi (Ne.symm hij) hvU huU hst hv2.2 hu1.2
  induction w with
  | nil => exact hdisj _ hv₁ hv₂
  | @cons u m _ e hlink p ih =>
    rcases hcov m (by simpa [H, U] using hlink.right_mem) with hm1 | hm2
    · exact ih hm1 hv₂
    · exact hno_edge u m e hlink hv₁ hm2

/-- **`Claim 3` (right-boundary uniqueness, `goldberg.tex:206-208`)**:
if `center ∈ S` and `H_{2k+1}[V \ S]` is connected, there is at most one right boundary block. -/
theorem rightBoundary_unique {k : ℕ} (hk : 1 ≤ k) {S : Set (ReducedVertex k)}
    (hc : ReducedVertex.center ∈ S)
    (hcompl : ((reducedGoldbergGraph k).induce (V(reducedGoldbergGraph k) \ S)).Connected)
    {i j : ZMod (2 * k + 1)} (hi : IsRightBoundary k S i) (hj : IsRightBoundary k S j) :
    i = j := by
  let S' : Set (ReducedVertex k) := ReducedVertex.rev ⁻¹' S
  have hc' : ReducedVertex.center ∈ S' := by simpa [S'] using hc
  have hU_eq : V(reducedGoldbergGraph k) \ S' =
      (revIso k).mapVertexSet (V(reducedGoldbergGraph k) \ S) := by
    ext v
    simp only [Set.mem_sdiff, vertexSet_reducedGoldbergGraph, Set.mem_univ, true_and,
      Set.mem_preimage, S', revIso_mem_mapVertexSet_iff]
  have hcompl' : ((reducedGoldbergGraph k).induce (V(reducedGoldbergGraph k) \ S')).Connected := by
    rw [hU_eq]
    exact (iso_induce_connected_comap (revIso k) (vertexSet_reducedGoldbergGraph k) _).mp hcompl
  have hi' := (isRightBoundary_iff_isLeftBoundary_rev S i).mp hi
  have hj' := (isRightBoundary_iff_isLeftBoundary_rev S j).mp hj
  exact neg_inj.mp (leftBoundary_unique hk hc' hcompl' hi' hj')

end Boundaries

end Papers.arxiv_2109_02921
