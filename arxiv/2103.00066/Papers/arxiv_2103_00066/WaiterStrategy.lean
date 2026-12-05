/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtěch Dvořák, "Waiter–Client
   triangle-factor game on the edges of the complete graph", arXiv:2103.00066,
   https://arxiv.org/abs/2103.00066, DOI: https://doi.org/10.1016/j.ejc.2021.103356. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_00066.Defs

/-!
# Waiter's Winning Strategy in the Unbiased Triangle-Factor Game

This module proves that for all sufficiently large `n` divisible by `3` (specifically `n ≥ 1521`),
Waiter (`Picker`) has a winning strategy in the unbiased (`b = 2`) triangle-factor game played on
the edges of the complete graph $K_n$.

The constructive strategy proceeds in five phases:
1. Partition the `n ≥ 1521` vertices into a reservoir `A` of size `511 = 2^9 - 1` and a remainder
   `W₀` of size `n - 511 ≥ 1010`.
2. Using the degree-doubling star pairing lemma on `A`, force a `9`-clique `K ⊆ A` in Client's
   graph while touching only edges inside `A`, leaving `L₀ = A \ K` (`502` vertices) and `W₀`
   completely untouched against `W₀` and `K`.
3. Absorb each vertex of `L₀` into a `3`-clique using two vertices of `W`, maintaining
   `2 * |L| + 6 ≤ |W|` and untouchedness on `W` and between `W` and `K`.
4. While `|W| ≥ 7`, repeatedly form a vertex-disjoint `3`-clique inside `W`, reducing `|W|` by `3`.
5. Since `3 ∣ n` forces `3 ∣ |W|`, finish the remaining cases `|W| = 0`, `|W| = 3`, and `|W| = 6`
   by absorbing vertices and forced disjoint edges of `W` into `K` and partitioning the remaining
   vertices of `K` into triangles.

## Main declarations

* `Papers.«arxiv-2103.00066».pickerWins_triangleFactorFamily_of_large`: Waiter wins the unbiased
  triangle-factor game on $K_n$ whenever `1521 ≤ n` and `3 ∣ n`.
* `Papers.«arxiv-2103.00066».exists_pickerWins_triangleFactorFamily`: existence of a threshold `N₀`
  above which Waiter wins whenever `3 ∣ n`.
* `Papers.«arxiv-2103.00066».pickerWins_triangleFactorFamily_witness`: concrete non-vacuity witness
  at `n = 1521`.

## Source correspondence

Corresponds to Section 1, line 98 of `finalversion.tex`
("It is not hard to verify that for $n$ large enough, Waiter can win this game.").
-/

@[expose] public section

namespace Papers.arxiv_2103_00066

open Combinatorics SimpleGraph

section WaiterHelpers

private def edge {n : ℕ} (u v : Fin n) (h : u ≠ v) : (completeGraph (Fin n)).edgeSet :=
  ⟨s(u, v), h⟩

private lemma edge_ne_of_left {n : ℕ} {u v w : Fin n} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) : edge u v huv ≠ edge u w huw := by
  intro h
  have hs : s(u, v) = s(u, w) := congrArg Subtype.val h
  rw [Sym2.eq_iff] at hs
  rcases hs with ⟨_, rfl⟩ | ⟨huw', _⟩
  · exact hvw rfl
  · exact huw huw'

private lemma clientGraph_adj_of_mem {n : ℕ} {S : Finset (completeGraph (Fin n)).edgeSet}
    {u v : Fin n} (h : u ≠ v) (he : edge u v h ∈ S) : (clientGraph S).Adj u v :=
  (clientGraph_adj S u v).mpr ⟨edge u v h, he, rfl⟩

private lemma singleton_subset_pair_left {α : Type*} [DecidableEq α] (a b : α) :
    ({a} : Finset α) ⊆ {a, b} :=
  Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a {b})

private lemma singleton_subset_pair_right {α : Type*} [DecidableEq α] (a b : α) :
    ({b} : Finset α) ⊆ {a, b} :=
  Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))

private lemma disjoint_pair_right {α : Type*} [DecidableEq α] {X : Finset α} {a b : α}
    (ha : a ∉ X) (hb : b ∉ X) : Disjoint X {a, b} := by
  rw [Finset.disjoint_right]
  intro y hy hyX
  rcases Finset.mem_insert.mp hy with hyEq | hyEq
  · exact ha (hyEq ▸ hyX)
  · exact hb (Finset.mem_singleton.mp hyEq ▸ hyX)

private def UntouchedOn {n : ℕ} (S D : Finset (completeGraph (Fin n)).edgeSet)
    (A : Finset (Fin n)) : Prop :=
  ∀ ⦃u v : Fin n⦄, u ∈ A → v ∈ A → (h : u ≠ v) → edge u v h ∉ S ∪ D

private def UntouchedBetween {n : ℕ} (S D : Finset (completeGraph (Fin n)).edgeSet)
    (A B : Finset (Fin n)) : Prop :=
  ∀ ⦃u v : Fin n⦄, u ∈ A → v ∈ B → (h : u ≠ v) → edge u v h ∉ S ∪ D

private def OnlyEdgesBetween {n : ℕ} (S D S' D' : Finset (completeGraph (Fin n)).edgeSet)
    (A B : Finset (Fin n)) : Prop :=
  S ⊆ S' ∧ D ⊆ D' ∧ ∀ e ∈ S' ∪ D', e ∉ S ∪ D → ∃ a ∈ A, ∃ b ∈ B, e.1 = s(a, b)

private lemma onlyEdgesBetween_refl {n : ℕ} (S D : Finset (completeGraph (Fin n)).edgeSet)
    (A B : Finset (Fin n)) : OnlyEdgesBetween S D S D A B :=
  ⟨Finset.Subset.refl _, Finset.Subset.refl _, fun _ he hne ↦ absurd he hne⟩

private lemma onlyEdgesBetween_trans {n : ℕ}
    {S D S₁ D₁ S₂ D₂ : Finset (completeGraph (Fin n)).edgeSet}
    {A₁ B₁ A₂ B₂ A B : Finset (Fin n)}
    (h₁ : OnlyEdgesBetween S D S₁ D₁ A₁ B₁) (h₂ : OnlyEdgesBetween S₁ D₁ S₂ D₂ A₂ B₂)
    (hA₁ : A₁ ⊆ A) (hB₁ : B₁ ⊆ B) (hA₂ : A₂ ⊆ A) (hB₂ : B₂ ⊆ B) :
    OnlyEdgesBetween S D S₂ D₂ A B := by
  refine ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, fun e he₂ he ↦ ?_⟩
  by_cases he₁ : e ∈ S₁ ∪ D₁
  · obtain ⟨a, ha, b, hb, hs⟩ := h₁.2.2 e he₁ he
    exact ⟨a, hA₁ ha, b, hB₁ hb, hs⟩
  · obtain ⟨a, ha, b, hb, hs⟩ := h₂.2.2 e he₂ he₁
    exact ⟨a, hA₂ ha, b, hB₂ hb, hs⟩

private lemma onlyEdgesBetween_insert_pair {n : ℕ}
    {S D : Finset (completeGraph (Fin n)).edgeSet} {A B : Finset (Fin n)}
    {a b₁ b₂ : Fin n} (ha : a ∈ A) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (h₁ : a ≠ b₁) (h₂ : a ≠ b₂) :
    OnlyEdgesBetween S D (insert (edge a b₁ h₁) S) (insert (edge a b₂ h₂) D) A B := by
  refine ⟨Finset.subset_insert _ _, Finset.subset_insert _ _, fun e he hnot ↦ ?_⟩
  rcases Finset.mem_union.mp he with heS | heD
  · rcases Finset.mem_insert.mp heS with rfl | heS'
    · exact ⟨a, ha, b₁, hb₁, rfl⟩
    · exact absurd (Finset.mem_union_left D heS') hnot
  · rcases Finset.mem_insert.mp heD with rfl | heD'
    · exact ⟨a, ha, b₂, hb₂, rfl⟩
    · exact absurd (Finset.mem_union_right S heD') hnot

private lemma untouchedOn_subset {n : ℕ} {S D : Finset (completeGraph (Fin n)).edgeSet}
    {A A' : Finset (Fin n)} (hUnt : UntouchedOn S D A) (hSub : A' ⊆ A) :
    UntouchedOn S D A' := by
  intro u v hu hv h
  exact hUnt (hSub hu) (hSub hv) h

private lemma untouchedBetween_subset {n : ℕ} {S D : Finset (completeGraph (Fin n)).edgeSet}
    {A B A' B' : Finset (Fin n)} (hUnt : UntouchedBetween S D A B)
    (hA : A' ⊆ A) (hB : B' ⊆ B) : UntouchedBetween S D A' B' := by
  intro u v hu hv h
  exact hUnt (hA hu) (hB hv) h

private lemma untouchedBetween_of_untouchedOn {n : ℕ}
    {S D : Finset (completeGraph (Fin n)).edgeSet} {C A B : Finset (Fin n)}
    (hUnt : UntouchedOn S D C) (hA : A ⊆ C) (hB : B ⊆ C) : UntouchedBetween S D A B := by
  intro u v hu hv h
  exact hUnt (hA hu) (hB hv) h

private lemma untouchedOn_of_onlyEdgesBetween {n : ℕ}
    {S D S' D' : Finset (completeGraph (Fin n)).edgeSet} {C A B : Finset (Fin n)}
    (hUnt : UntouchedOn S D C) (hOnly : OnlyEdgesBetween S D S' D' A B)
    (hDisj : Disjoint C A ∨ Disjoint C B) : UntouchedOn S' D' C := by
  intro u v hu hv huv hmem
  have hnot : edge u v huv ∉ S ∪ D := hUnt hu hv huv
  obtain ⟨a, ha, b, hb, hs⟩ := hOnly.2.2 (edge u v huv) hmem hnot
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hDisj with hCA | hCB
    · exact Finset.disjoint_left.mp hCA hu ha
    · exact Finset.disjoint_left.mp hCB hv hb
  · rcases hDisj with hCA | hCB
    · exact Finset.disjoint_left.mp hCA hv ha
    · exact Finset.disjoint_left.mp hCB hu hb

private lemma untouchedBetween_of_onlyEdgesBetween {n : ℕ}
    {S D S' D' : Finset (completeGraph (Fin n)).edgeSet} {C₁ C₂ A B : Finset (Fin n)}
    (hUnt : UntouchedBetween S D C₁ C₂) (hOnly : OnlyEdgesBetween S D S' D' A B)
    (hNo : ∀ ⦃u v⦄, u ∈ C₁ → v ∈ C₂ → ¬((u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B))) :
    UntouchedBetween S' D' C₁ C₂ := by
  intro u v hu hv huv hmem
  have hnot : edge u v huv ∉ S ∪ D := hUnt hu hv huv
  obtain ⟨a, ha, b, hb, hs⟩ := hOnly.2.2 (edge u v huv) hmem hnot
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hNo hu hv (Or.inl ⟨ha, hb⟩)
  · exact hNo hu hv (Or.inr ⟨ha, hb⟩)

private lemma untouchedBetween_of_onlyEdgesBetween_disjoint_left {n : ℕ}
    {S D S' D' : Finset (completeGraph (Fin n)).edgeSet} {C₁ C₂ A B : Finset (Fin n)}
    (hUnt : UntouchedBetween S D C₁ C₂) (hOnly : OnlyEdgesBetween S D S' D' A B)
    (h₁ : Disjoint C₁ A) (h₂ : Disjoint C₂ A) : UntouchedBetween S' D' C₁ C₂ :=
  untouchedBetween_of_onlyEdgesBetween hUnt hOnly fun _ _ hu hv h ↦ by
    rcases h with ⟨huA, _⟩ | ⟨hvA, _⟩
    · exact Finset.disjoint_left.mp h₁ hu huA
    · exact Finset.disjoint_left.mp h₂ hv hvA

private lemma untouchedBetween_of_onlyEdgesBetween_disjoint_snd {n : ℕ}
    {S D S' D' : Finset (completeGraph (Fin n)).edgeSet} {C₁ C₂ A B : Finset (Fin n)}
    (hUnt : UntouchedBetween S D C₁ C₂) (hOnly : OnlyEdgesBetween S D S' D' A B)
    (h₁ : Disjoint C₂ A) (h₂ : Disjoint C₂ B) : UntouchedBetween S' D' C₁ C₂ :=
  untouchedBetween_of_onlyEdgesBetween hUnt hOnly fun _ _ _ hv h ↦ by
    rcases h with ⟨_, hvB⟩ | ⟨hvA, _⟩
    · exact Finset.disjoint_left.mp h₂ hv hvB
    · exact Finset.disjoint_left.mp h₁ hv hvA

private lemma untouchedBetween_of_onlyEdgesBetween_disjoint_fst {n : ℕ}
    {S D S' D' : Finset (completeGraph (Fin n)).edgeSet} {C₁ C₂ A B : Finset (Fin n)}
    (hUnt : UntouchedBetween S D C₁ C₂) (hOnly : OnlyEdgesBetween S D S' D' A B)
    (h₁ : Disjoint C₁ A) (h₂ : Disjoint C₁ B) : UntouchedBetween S' D' C₁ C₂ :=
  untouchedBetween_of_onlyEdgesBetween hUnt hOnly fun _ _ hu _ h ↦ by
    rcases h with ⟨huA, _⟩ | ⟨_, huB⟩
    · exact Finset.disjoint_left.mp h₁ hu huA
    · exact Finset.disjoint_left.mp h₂ hu huB

private lemma pickerWinsFrom_pair {n : ℕ}
    {ℱ : Set (Finset (completeGraph (Fin n)).edgeSet)}
    {S D : Finset (completeGraph (Fin n)).edgeSet}
    {x y : (completeGraph (Fin n)).edgeSet}
    (hxy : x ≠ y) (hx : x ∉ S ∪ D) (hy : y ∉ S ∪ D)
    (hxWin : PickerWinsFrom 2 ℱ (insert x S) (insert y D))
    (hyWin : PickerWinsFrom 2 ℱ (insert y S) (insert x D)) :
    PickerWinsFrom 2 ℱ S D := by
  refine PickerWinsFrom.step (by omega) (Q := {x, y}) ?_ (Finset.card_pair hxy) ?_
  · intro q hq
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ q, ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqy
    · exact hx
    · rw [Finset.mem_singleton.mp hqy]
      exact hy
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hqy
    · rw [Finset.erase_insert (Finset.notMem_singleton.mpr hxy),
        Finset.union_comm D {y}, ← Finset.insert_eq]
      exact hxWin
    · rw [Finset.mem_singleton.mp hqy, Finset.pair_comm x y,
        Finset.erase_insert (Finset.notMem_singleton.mpr hxy.symm),
        Finset.union_comm D {x}, ← Finset.insert_eq]
      exact hyWin

private lemma pickerWinsFrom_pair_adj {n : ℕ}
    {ℱ : Set (Finset (completeGraph (Fin n)).edgeSet)}
    {S D : Finset (completeGraph (Fin n)).edgeSet}
    {a b₁ b₂ : Fin n} (h₁ : a ≠ b₁) (h₂ : a ≠ b₂) (hb₁₂ : b₁ ≠ b₂)
    (he₁ : edge a b₁ h₁ ∉ S ∪ D) (he₂ : edge a b₂ h₂ ∉ S ∪ D)
    (hCont : ∀ (S' D' : Finset (completeGraph (Fin n)).edgeSet) (w : Fin n),
      (w = b₁ ∨ w = b₂) → (clientGraph S').Adj a w →
      OnlyEdgesBetween S D S' D' {a} {b₁, b₂} → PickerWinsFrom 2 ℱ S' D') :
    PickerWinsFrom 2 ℱ S D := by
  refine pickerWinsFrom_pair (edge_ne_of_left h₁ h₂ hb₁₂) he₁ he₂ ?_ ?_
  · exact hCont _ _ b₁ (Or.inl rfl) (clientGraph_adj_of_mem h₁ (Finset.mem_insert_self _ _))
      (onlyEdgesBetween_insert_pair (Finset.mem_singleton_self a) (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) h₁ h₂)
  · exact hCont _ _ b₂ (Or.inr rfl) (clientGraph_adj_of_mem h₂ (Finset.mem_insert_self _ _))
      (onlyEdgesBetween_insert_pair (Finset.mem_singleton_self a)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Finset.mem_insert_self _ _)
        h₂ h₁)

end WaiterHelpers

section StrategyBuildingBlocks

private lemma pickerWinsFrom_pair_star {n : ℕ}
    {ℱ : Set (Finset (completeGraph (Fin n)).edgeSet)}
    (m : ℕ) {S D : Finset (completeGraph (Fin n)).edgeSet}
    {v : Fin n} {B : Finset (Fin n)} (hvB : v ∉ B) (hm : 2 * m ≤ B.card)
    (hUnt : UntouchedBetween S D {v} B)
    (hCont : ∀ (S' D' : Finset (completeGraph (Fin n)).edgeSet) (Z : Finset (Fin n)),
      Z ⊆ B → Z.card = m → (∀ z ∈ Z, (clientGraph S').Adj v z) →
      OnlyEdgesBetween S D S' D' {v} B → PickerWinsFrom 2 ℱ S' D') :
    PickerWinsFrom 2 ℱ S D := by
  induction m generalizing S D B with
  | zero =>
    exact hCont S D ∅ (Finset.empty_subset B) Finset.card_empty
      (fun _ hz ↦ absurd hz (Finset.notMem_empty _)) (onlyEdgesBetween_refl S D {v} B)
  | succ m ih =>
    obtain ⟨P, hPSub, hPCard⟩ := Finset.exists_subset_card_eq (s := B) (by omega : 2 ≤ B.card)
    obtain ⟨b₁, b₂, hb₁₂, rfl⟩ := Finset.card_eq_two.mp hPCard
    have hb₁B : b₁ ∈ B := hPSub (Finset.mem_insert_self _ _)
    have hb₂B : b₂ ∈ B := hPSub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hv₁ : v ≠ b₁ := fun h ↦ hvB (h ▸ hb₁B)
    have hv₂ : v ≠ b₂ := fun h ↦ hvB (h ▸ hb₂B)
    have he₁ : edge v b₁ hv₁ ∉ S ∪ D := hUnt (Finset.mem_singleton_self v) hb₁B hv₁
    have he₂ : edge v b₂ hv₂ ∉ S ∪ D := hUnt (Finset.mem_singleton_self v) hb₂B hv₂
    refine pickerWinsFrom_pair_adj hv₁ hv₂ hb₁₂ he₁ he₂ fun S₁ D₁ w hw hadj_vw hOnly₁ ↦ ?_
    let B' := (B.erase b₁).erase b₂
    have hvB' : v ∉ B' := fun h ↦ hvB (Finset.erase_subset _ _ (Finset.erase_subset _ _ h))
    have hB'Card : B'.card = B.card - 2 := by
      have hb₂Er : b₂ ∈ B.erase b₁ := Finset.mem_erase.mpr ⟨hb₁₂.symm, hb₂B⟩
      rw [Finset.card_erase_of_mem hb₂Er, Finset.card_erase_of_mem hb₁B]
      omega
    have hDisjB' : Disjoint B' {b₁, b₂} :=
      disjoint_pair_right (fun h ↦ Finset.notMem_erase _ _ (Finset.erase_subset _ _ h))
        (Finset.notMem_erase _ _)
    have hUnt₁ : UntouchedBetween S₁ D₁ {v} B' :=
      untouchedBetween_of_onlyEdgesBetween_disjoint_snd
        (untouchedBetween_subset hUnt (Finset.Subset.refl _)
          ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
        hOnly₁ (Finset.disjoint_singleton_right.mpr hvB') hDisjB'
    refine ih hvB' (by omega) hUnt₁ fun S' D' Z' hZ'Sub hZ'Card hZ'Adj hOnly₂ ↦ ?_
    have hwB : w ∈ B := hw.elim (fun h ↦ h ▸ hb₁B) (fun h ↦ h ▸ hb₂B)
    have hwZ' : w ∉ Z' := fun h ↦ by
      have hwB' := hZ'Sub h
      rcases hw with rfl | rfl
      · exact Finset.notMem_erase _ _ (Finset.erase_subset _ _ hwB')
      · exact Finset.notMem_erase _ _ hwB'
    refine hCont S' D' (insert w Z') (Finset.insert_subset hwB (hZ'Sub.trans
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))))
      (by rw [Finset.card_insert_of_notMem hwZ', hZ'Card]) ?_
      (onlyEdgesBetween_trans hOnly₁ hOnly₂ (Finset.Subset.refl _) hPSub (Finset.Subset.refl _)
        ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact clientGraph_mono hOnly₂.1 hadj_vw
    · exact hZ'Adj z hz'

private lemma pickerWinsFrom_force_clique {n : ℕ}
    {ℱ : Set (Finset (completeGraph (Fin n)).edgeSet)}
    (t : ℕ) {S D : Finset (completeGraph (Fin n)).edgeSet}
    {A : Finset (Fin n)} (hCard : 2 ^ t - 1 ≤ A.card) (hUnt : UntouchedOn S D A)
    (hCont : ∀ (S' D' : Finset (completeGraph (Fin n)).edgeSet) (K : Finset (Fin n)),
      K ⊆ A → K.card = t → (clientGraph S').IsClique (K : Set (Fin n)) →
      OnlyEdgesBetween S D S' D' A A → PickerWinsFrom 2 ℱ S' D') :
    PickerWinsFrom 2 ℱ S D := by
  induction t generalizing S D A with
  | zero =>
    exact hCont S D ∅ (Finset.empty_subset A) Finset.card_empty
      (by simp) (onlyEdgesBetween_refl S D A A)
  | succ t ih =>
    have hPow : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by omega)
    have hPos : 0 < A.card := by
      have hTwo : 2 ^ (t + 1) = 2 * 2 ^ t := pow_succ' 2 t
      omega
    obtain ⟨v, hvA⟩ := Finset.card_pos.mp hPos
    let B := A.erase v
    have hvB : v ∉ B := Finset.notMem_erase v A
    have hBCard : 2 * (2 ^ t - 1) ≤ B.card := by
      have hTwo : 2 ^ (t + 1) = 2 * 2 ^ t := pow_succ' 2 t
      have hEr : B.card = A.card - 1 := Finset.card_erase_of_mem hvA
      omega
    have hUntB : UntouchedBetween S D {v} B :=
      untouchedBetween_of_untouchedOn hUnt (Finset.singleton_subset_iff.mpr hvA)
        (Finset.erase_subset v A)
    refine pickerWinsFrom_pair_star (2 ^ t - 1) hvB hBCard hUntB
      fun S₁ D₁ Z hZSub hZCard hZAdj hOnly₁ ↦ ?_
    have hUntZ : UntouchedOn S₁ D₁ Z :=
      untouchedOn_of_onlyEdgesBetween
        (untouchedOn_subset hUnt (hZSub.trans (Finset.erase_subset v A)))
        hOnly₁ (Or.inl (Finset.disjoint_singleton_right.mpr fun hvZ ↦ hvB (hZSub hvZ)))
    refine ih (hZCard ▸ le_rfl) hUntZ fun S₂ D₂ K' hK'Sub hK'Card hK'Clique hOnly₂ ↦ ?_
    have hvK' : v ∉ K' := fun hv ↦ hvB (hZSub (hK'Sub hv))
    refine hCont S₂ D₂ (insert v K')
      (Finset.insert_subset hvA (hK'Sub.trans (hZSub.trans (Finset.erase_subset v A))))
      (by rw [Finset.card_insert_of_notMem hvK', hK'Card]) ?_
      (onlyEdgesBetween_trans hOnly₁ hOnly₂ (Finset.singleton_subset_iff.mpr hvA)
        (Finset.erase_subset v A) (hZSub.trans (Finset.erase_subset v A))
        (hZSub.trans (Finset.erase_subset v A)))
    rw [Finset.coe_insert]
    exact hK'Clique.insert fun z hz _ ↦ clientGraph_mono hOnly₂.1 (hZAdj z (hK'Sub hz))

private lemma pickerWinsFrom_force_triangle_from_vertex {n : ℕ}
    {ℱ : Set (Finset (completeGraph (Fin n)).edgeSet)}
    {S D : Finset (completeGraph (Fin n)).edgeSet}
    {v : Fin n} {U : Finset (Fin n)} (hvU : v ∉ U) (hCard : 6 ≤ U.card)
    (hBetween : UntouchedBetween S D {v} U) (hOn : UntouchedOn S D U)
    (hCont : ∀ (S' D' : Finset (completeGraph (Fin n)).edgeSet) (x₁ x₂ : Fin n),
      x₁ ∈ U → x₂ ∈ U → x₁ ≠ x₂ → (clientGraph S').IsNClique 3 {v, x₁, x₂} →
      OnlyEdgesBetween S D S' D' {v, x₁} U → PickerWinsFrom 2 ℱ S' D') :
    PickerWinsFrom 2 ℱ S D := by
  refine pickerWinsFrom_pair_star 3 hvU (by omega) hBetween
    fun S₁ D₁ Z hZSub hZCard hZAdj hOnly₁ ↦ ?_
  obtain ⟨x₁, x₂, x₃, h₁₂, h₁₃, h₂₃, rfl⟩ := Finset.card_eq_three.mp hZCard
  have hx₁U : x₁ ∈ U := hZSub (Finset.mem_insert_self _ _)
  have hx₂U : x₂ ∈ U := hZSub (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hx₃U : x₃ ∈ U :=
    hZSub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hOn₁ : UntouchedOn S₁ D₁ U :=
    untouchedOn_of_onlyEdgesBetween hOn hOnly₁ (Or.inl (Finset.disjoint_singleton_right.mpr hvU))
  have he₁₂ : edge x₁ x₂ h₁₂ ∉ S₁ ∪ D₁ := hOn₁ hx₁U hx₂U h₁₂
  have he₁₃ : edge x₁ x₃ h₁₃ ∉ S₁ ∪ D₁ := hOn₁ hx₁U hx₃U h₁₃
  refine pickerWinsFrom_pair_adj h₁₂ h₁₃ h₂₃ he₁₂ he₁₃ fun S₂ D₂ w hw hadj_x₁w hOnly₂ ↦ ?_
  have hwU : w ∈ U := hw.elim (fun h ↦ h ▸ hx₂U) (fun h ↦ h ▸ hx₃U)
  have hx₁w : x₁ ≠ w := hw.elim (fun h ↦ h ▸ h₁₂) (fun h ↦ h ▸ h₁₃)
  have htri : (clientGraph S₂).IsNClique 3 {v, x₁, w} := by
    rw [SimpleGraph.is3Clique_triple_iff]
    refine ⟨clientGraph_mono hOnly₂.1 (hZAdj x₁ (Finset.mem_insert_self _ _)),
      clientGraph_mono hOnly₂.1 (hZAdj w ?_), hadj_x₁w⟩
    rcases hw with rfl | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  exact hCont S₂ D₂ x₁ w hx₁U hwU hx₁w htri
    (onlyEdgesBetween_trans hOnly₁ hOnly₂ (singleton_subset_pair_left v x₁) (Finset.Subset.refl U)
      (singleton_subset_pair_right v x₁)
      (Finset.insert_subset hx₂U (Finset.singleton_subset_iff.mpr hx₃U)))

private lemma pickerWinsFrom_absorb_vertex_into_clique {n : ℕ}
    {ℱ : Set (Finset (completeGraph (Fin n)).edgeSet)}
    {S D : Finset (completeGraph (Fin n)).edgeSet}
    {v : Fin n} {K : Finset (Fin n)} (hvK : v ∉ K) (hCard : 4 ≤ K.card)
    (hClique : (clientGraph S).IsClique (K : Set (Fin n)))
    (hUnt : UntouchedBetween S D {v} K)
    (hCont : ∀ (S' D' : Finset (completeGraph (Fin n)).edgeSet) (u₁ u₂ : Fin n),
      u₁ ∈ K → u₂ ∈ K → u₁ ≠ u₂ → (clientGraph S').IsNClique 3 {v, u₁, u₂} →
      OnlyEdgesBetween S D S' D' {v} K → PickerWinsFrom 2 ℱ S' D') :
    PickerWinsFrom 2 ℱ S D := by
  refine pickerWinsFrom_pair_star 2 hvK (by omega) hUnt
    fun S' D' Z hZSub hZCard hZAdj hOnly ↦ ?_
  obtain ⟨u₁, u₂, hu₁₂, rfl⟩ := Finset.card_eq_two.mp hZCard
  have hu₁K : u₁ ∈ K := hZSub (Finset.mem_insert_self _ _)
  have hu₂K : u₂ ∈ K := hZSub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have htri : (clientGraph S').IsNClique 3 {v, u₁, u₂} := by
    rw [SimpleGraph.is3Clique_triple_iff]
    exact ⟨hZAdj u₁ (Finset.mem_insert_self _ _),
      hZAdj u₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
      clientGraph_mono hOnly.1 (hClique hu₁K hu₂K hu₁₂)⟩
  exact hCont S' D' u₁ u₂ hu₁K hu₂K hu₁₂ htri hOnly

private lemma pickerWinsFrom_absorb_edge_into_clique {n : ℕ}
    {ℱ : Set (Finset (completeGraph (Fin n)).edgeSet)}
    {S D : Finset (completeGraph (Fin n)).edgeSet}
    {p q : Fin n} (hpq : p ≠ q) (hadj : (clientGraph S).Adj p q)
    {K : Finset (Fin n)} (hpK : p ∉ K) (hqK : q ∉ K) (hCard : 4 ≤ K.card)
    (hUnt : UntouchedBetween S D {p, q} K)
    (hCont : ∀ (S' D' : Finset (completeGraph (Fin n)).edgeSet) (u : Fin n),
      u ∈ K → (clientGraph S').IsNClique 3 {p, q, u} →
      OnlyEdgesBetween S D S' D' {p, q} K → PickerWinsFrom 2 ℱ S' D') :
    PickerWinsFrom 2 ℱ S D := by
  have hUntP : UntouchedBetween S D {p} K :=
    untouchedBetween_subset hUnt (singleton_subset_pair_left p q) (Finset.Subset.refl K)
  refine pickerWinsFrom_pair_star 2 hpK (by omega) hUntP
    fun S₁ D₁ Z hZSub hZCard hZAdj hOnly₁ ↦ ?_
  obtain ⟨u₁, u₂, hu₁₂, rfl⟩ := Finset.card_eq_two.mp hZCard
  have hu₁K : u₁ ∈ K := hZSub (Finset.mem_insert_self _ _)
  have hu₂K : u₂ ∈ K := hZSub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hUntQ : UntouchedBetween S₁ D₁ {q} K :=
    untouchedBetween_of_onlyEdgesBetween_disjoint_left
      (untouchedBetween_subset hUnt (singleton_subset_pair_right p q) (Finset.Subset.refl K))
      hOnly₁ (Finset.disjoint_singleton.mpr hpq.symm) (Finset.disjoint_singleton_right.mpr hpK)
  have hqu₁ : q ≠ u₁ := fun h ↦ hqK (h ▸ hu₁K)
  have hqu₂ : q ≠ u₂ := fun h ↦ hqK (h ▸ hu₂K)
  have he₁ : edge q u₁ hqu₁ ∉ S₁ ∪ D₁ := hUntQ (Finset.mem_singleton_self q) hu₁K hqu₁
  have he₂ : edge q u₂ hqu₂ ∉ S₁ ∪ D₁ := hUntQ (Finset.mem_singleton_self q) hu₂K hqu₂
  refine pickerWinsFrom_pair_adj hqu₁ hqu₂ hu₁₂ he₁ he₂ fun S₂ D₂ u hu hadj_qu hOnly₂ ↦ ?_
  have huK : u ∈ K := hu.elim (fun h ↦ h ▸ hu₁K) (fun h ↦ h ▸ hu₂K)
  have htri : (clientGraph S₂).IsNClique 3 {p, q, u} := by
    rw [SimpleGraph.is3Clique_triple_iff]
    refine ⟨clientGraph_mono (hOnly₁.1.trans hOnly₂.1) hadj,
      clientGraph_mono hOnly₂.1 (hZAdj u ?_), hadj_qu⟩
    rcases hu with rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  exact hCont S₂ D₂ u huK htri
    (onlyEdgesBetween_trans hOnly₁ hOnly₂ (singleton_subset_pair_left p q) (Finset.Subset.refl K)
      (singleton_subset_pair_right p q)
      (Finset.insert_subset hu₁K (Finset.singleton_subset_iff.mpr hu₂K)))

private lemma pickerWinsFrom_force_two_disjoint_edges {n : ℕ}
    {ℱ : Set (Finset (completeGraph (Fin n)).edgeSet)}
    {S D : Finset (completeGraph (Fin n)).edgeSet}
    {W : Finset (Fin n)} (hWCard : W.card = 6) (hUnt : UntouchedOn S D W)
    (hCont : ∀ (S' D' : Finset (completeGraph (Fin n)).edgeSet) (a₁ b₁ a₂ b₂ : Fin n),
      a₁ ∈ W → b₁ ∈ W → a₂ ∈ W → b₂ ∈ W → a₁ ≠ b₁ → a₂ ≠ b₂ →
      Disjoint ({a₁, b₁} : Finset (Fin n)) {a₂, b₂} →
      (clientGraph S').Adj a₁ b₁ → (clientGraph S').Adj a₂ b₂ →
      OnlyEdgesBetween S D S' D' W W → PickerWinsFrom 2 ℱ S' D') :
    PickerWinsFrom 2 ℱ S D := by
  obtain ⟨a₁, ha₁W⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
  let U₁ := W.erase a₁
  have hU₁Card : U₁.card = 5 := by rw [Finset.card_erase_of_mem ha₁W, hWCard]
  obtain ⟨P₁, hP₁Sub, hP₁Card⟩ := Finset.exists_subset_card_eq (s := U₁) (by omega : 2 ≤ U₁.card)
  obtain ⟨d₁, d₂, hd₁₂, rfl⟩ := Finset.card_eq_two.mp hP₁Card
  have hd₁U₁ : d₁ ∈ U₁ := hP₁Sub (Finset.mem_insert_self _ _)
  have hd₂U₁ : d₂ ∈ U₁ := hP₁Sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have ha₁d₁ : a₁ ≠ d₁ := (Finset.mem_erase.mp hd₁U₁).1.symm
  have ha₁d₂ : a₁ ≠ d₂ := (Finset.mem_erase.mp hd₂U₁).1.symm
  have hd₁W : d₁ ∈ W := Finset.erase_subset _ _ hd₁U₁
  have hd₂W : d₂ ∈ W := Finset.erase_subset _ _ hd₂U₁
  refine pickerWinsFrom_pair_adj ha₁d₁ ha₁d₂ hd₁₂
    (hUnt ha₁W hd₁W ha₁d₁) (hUnt ha₁W hd₂W ha₁d₂) fun S₁ D₁ b₁ hb₁ hadj₁ hOnly₁ ↦ ?_
  have hb₁U₁ : b₁ ∈ U₁ := hb₁.elim (fun h ↦ h ▸ hd₁U₁) (fun h ↦ h ▸ hd₂U₁)
  have ha₁b₁ : a₁ ≠ b₁ := (Finset.mem_erase.mp hb₁U₁).1.symm
  have hb₁W : b₁ ∈ W := Finset.erase_subset _ _ hb₁U₁
  let W₁ := U₁.erase b₁
  have hW₁Sub : W₁ ⊆ W := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hW₁Card : W₁.card = 4 := by rw [Finset.card_erase_of_mem hb₁U₁, hU₁Card]
  have hUnt₁ : UntouchedOn S₁ D₁ W₁ :=
    untouchedOn_of_onlyEdgesBetween (untouchedOn_subset hUnt hW₁Sub) hOnly₁
      (Or.inl (Finset.disjoint_singleton_right.mpr
        fun h ↦ Finset.notMem_erase _ _ (Finset.erase_subset _ _ h)))
  obtain ⟨a₂, ha₂W₁⟩ := Finset.card_pos.mp (by omega : 0 < W₁.card)
  let U₂ := W₁.erase a₂
  have hU₂Card : U₂.card = 3 := by rw [Finset.card_erase_of_mem ha₂W₁, hW₁Card]
  obtain ⟨P₂, hP₂Sub, hP₂Card⟩ := Finset.exists_subset_card_eq (s := U₂) (by omega : 2 ≤ U₂.card)
  obtain ⟨e₁, e₂, he₁₂, rfl⟩ := Finset.card_eq_two.mp hP₂Card
  have he₁U₂ : e₁ ∈ U₂ := hP₂Sub (Finset.mem_insert_self _ _)
  have he₂U₂ : e₂ ∈ U₂ := hP₂Sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have ha₂e₁ : a₂ ≠ e₁ := (Finset.mem_erase.mp he₁U₂).1.symm
  have ha₂e₂ : a₂ ≠ e₂ := (Finset.mem_erase.mp he₂U₂).1.symm
  have he₁W₁ : e₁ ∈ W₁ := Finset.erase_subset _ _ he₁U₂
  have he₂W₁ : e₂ ∈ W₁ := Finset.erase_subset _ _ he₂U₂
  refine pickerWinsFrom_pair_adj ha₂e₁ ha₂e₂ he₁₂
    (hUnt₁ ha₂W₁ he₁W₁ ha₂e₁) (hUnt₁ ha₂W₁ he₂W₁ ha₂e₂) fun S₂ D₂ b₂ hb₂ hadj₂ hOnly₂ ↦ ?_
  have hb₂U₂ : b₂ ∈ U₂ := hb₂.elim (fun h ↦ h ▸ he₁U₂) (fun h ↦ h ▸ he₂U₂)
  have ha₂b₂ : a₂ ≠ b₂ := (Finset.mem_erase.mp hb₂U₂).1.symm
  have hb₂W₁ : b₂ ∈ W₁ := Finset.erase_subset _ _ hb₂U₂
  have hDisj₁₂ : Disjoint ({a₁, b₁} : Finset (Fin n)) {a₂, b₂} :=
    (disjoint_pair_right (fun h ↦ Finset.notMem_erase _ _ (Finset.erase_subset _ _ h))
      (Finset.notMem_erase _ _)).symm.mono_right
      (Finset.insert_subset ha₂W₁ (Finset.singleton_subset_iff.mpr hb₂W₁))
  exact hCont S₂ D₂ a₁ b₁ a₂ b₂ ha₁W hb₁W (hW₁Sub ha₂W₁) (hW₁Sub hb₂W₁)
    ha₁b₁ ha₂b₂ hDisj₁₂ (clientGraph_mono hOnly₂.1 hadj₁) hadj₂
    (onlyEdgesBetween_trans hOnly₁ hOnly₂ (Finset.singleton_subset_iff.mpr ha₁W)
      (Finset.insert_subset hd₁W (Finset.singleton_subset_iff.mpr hd₂W))
      (Finset.singleton_subset_iff.mpr (hW₁Sub ha₂W₁))
      (Finset.insert_subset (hW₁Sub he₁W₁) (Finset.singleton_subset_iff.mpr (hW₁Sub he₂W₁))))

end StrategyBuildingBlocks

section PartialFactorHelpers

private def PartialFactor {n : ℕ} (S : Finset (completeGraph (Fin n)).edgeSet)
    (T : Finset (Finset (Fin n))) (R : Finset (Fin n)) : Prop :=
  (∀ t ∈ T, (clientGraph S).IsNClique 3 t) ∧
    (T : Set (Finset (Fin n))).PairwiseDisjoint id ∧
    Disjoint (T.biUnion id) R ∧
    T.biUnion id ∪ R = Finset.univ

private lemma partialFactor_mono {n : ℕ} {S S' : Finset (completeGraph (Fin n)).edgeSet}
    (hSub : S ⊆ S') {T : Finset (Finset (Fin n))} {R : Finset (Fin n)}
    (hPF : PartialFactor S T R) : PartialFactor S' T R :=
  ⟨fun t ht ↦ (hPF.1 t ht).mono (clientGraph_mono hSub), hPF.2⟩

private lemma partialFactor_insert {n : ℕ} {S : Finset (completeGraph (Fin n)).edgeSet}
    {T : Finset (Finset (Fin n))} {R t : Finset (Fin n)}
    (hPF : PartialFactor S T R) (htSub : t ⊆ R) (ht : (clientGraph S).IsNClique 3 t) :
    PartialFactor S (insert t T) (R \ t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxT
    · exact ht
    · exact hPF.1 x hxT
  · rw [Finset.coe_insert]
    refine Set.pairwiseDisjoint_insert.mpr ⟨hPF.2.1, fun s hs _ ↦ ?_⟩
    exact (Finset.disjoint_of_subset_left (Finset.subset_biUnion_of_mem id hs)
      hPF.2.2.1).mono_right htSub |>.symm
  · rw [Finset.biUnion_insert, id_eq, Finset.disjoint_union_left]
    exact ⟨disjoint_sdiff_self_right, hPF.2.2.1.mono_right Finset.sdiff_subset⟩
  · rw [Finset.biUnion_insert, id_eq, Finset.union_right_comm, Finset.union_sdiff_of_subset htSub,
      Finset.union_comm, hPF.2.2.2]

private lemma pickerWinsFrom_of_partialFactor_empty {n : ℕ}
    {S D : Finset (completeGraph (Fin n)).edgeSet} {T : Finset (Finset (Fin n))}
    (hPF : PartialFactor S T ∅) :
    PickerWinsFrom 2 (triangleFactorFamily n) S D := by
  have hbi : T.biUnion id = Finset.univ := by simpa using hPF.2.2.2
  have hFac : (clientGraph S).HasTriangleFactor :=
    ⟨T, (SimpleGraph.isTriangleFactor_iff_biUnion (clientGraph S) T).mpr
      ⟨hPF.1, hPF.2.1, hbi⟩⟩
  exact PickerWinsFrom.of_mem (by omega) (isUpperSet_triangleFactorFamily n)
    ((mem_triangleFactorFamily_iff n S).mpr hFac)

private lemma partialFactor_three_dvd_card {n : ℕ}
    {S : Finset (completeGraph (Fin n)).edgeSet}
    {T : Finset (Finset (Fin n))} {R : Finset (Fin n)}
    (hPF : PartialFactor S T R) (hDiv : 3 ∣ n) : 3 ∣ R.card := by
  have hSum : (T.biUnion id).card + R.card = n := by
    rw [← Finset.card_union_of_disjoint hPF.2.2.1, hPF.2.2.2, Finset.card_univ, Fintype.card_fin]
  have hBi : (T.biUnion id).card = 3 * T.card := by
    rw [Finset.card_biUnion (fun t₁ ht₁ t₂ ht₂ hne ↦ hPF.2.1 ht₁ ht₂ hne)]
    have hCon : ∑ t ∈ T, (id t).card = ∑ _t ∈ T, 3 :=
      Finset.sum_congr rfl fun t ht ↦ (hPF.1 t ht).card_eq
    rw [hCon, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

private lemma sdiff_union_one_two {α : Type*} [DecidableEq α] {X Y : Finset α}
    (hDisj : Disjoint X Y) {a u₁ u₂ : α} (ha : a ∈ Y) (hu₁ : u₁ ∈ X) (hu₂ : u₂ ∈ X) :
    ({a, u₁, u₂} : Finset α) ⊆ X ∪ Y ∧
      (X ∪ Y) \ {a, u₁, u₂} = (X.erase u₁).erase u₂ ∪ Y.erase a := by
  refine ⟨Finset.insert_subset (Finset.mem_union_right X ha)
    (Finset.insert_subset (Finset.mem_union_left Y hu₁)
      (Finset.singleton_subset_iff.mpr (Finset.mem_union_left Y hu₂))), ?_⟩
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_erase, not_or]
  have hxa : x ∈ X → x ≠ a := fun hx h ↦ Finset.disjoint_left.mp hDisj hx (h ▸ ha)
  have hxu₁ : x ∈ Y → x ≠ u₁ := fun hy h ↦ Finset.disjoint_left.mp hDisj (h ▸ hu₁) hy
  have hxu₂ : x ∈ Y → x ≠ u₂ := fun hy h ↦ Finset.disjoint_left.mp hDisj (h ▸ hu₂) hy
  tauto

private lemma sdiff_union_two_one {α : Type*} [DecidableEq α] {X Y : Finset α}
    (hDisj : Disjoint X Y) {p q u : α} (hp : p ∈ Y) (hq : q ∈ Y) (hu : u ∈ X) :
    ({p, q, u} : Finset α) ⊆ X ∪ Y ∧
      (X ∪ Y) \ {p, q, u} = X.erase u ∪ (Y.erase p).erase q := by
  have hTriEq : ({p, q, u} : Finset α) = {u, p, q} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  obtain ⟨hSub, hEq⟩ := sdiff_union_one_two hDisj.symm hu hp hq
  rw [Finset.union_comm Y X, ← hTriEq] at hSub hEq
  rw [Finset.union_comm ((Y.erase p).erase q) (X.erase u)] at hEq
  exact ⟨hSub, hEq⟩

private lemma sdiff_three_union_one_two {α : Type*} [DecidableEq α] {K L W : Finset α}
    (hKL : Disjoint K L) (hKW : Disjoint K W) (hLW : Disjoint L W)
    {v x₁ x₂ : α} (hv : v ∈ L) (hx₁ : x₁ ∈ W) (hx₂ : x₂ ∈ W) :
    ({v, x₁, x₂} : Finset α) ⊆ K ∪ L ∪ W ∧
      (K ∪ L ∪ W) \ {v, x₁, x₂} = K ∪ L.erase v ∪ (W.erase x₁).erase x₂ := by
  have hDisj : Disjoint W (K ∪ L) := Finset.disjoint_union_right.mpr ⟨hKW.symm, hLW.symm⟩
  obtain ⟨hSub, hEq⟩ := sdiff_union_one_two hDisj (Finset.mem_union_right K hv) hx₁ hx₂
  rw [Finset.union_comm W (K ∪ L)] at hSub hEq
  refine ⟨hSub, ?_⟩
  rw [hEq, Finset.union_comm ((W.erase x₁).erase x₂)]
  congr 1
  ext y
  simp only [Finset.mem_erase, Finset.mem_union]
  constructor
  · rintro ⟨hyv, hyK | hyL⟩
    · exact Or.inl hyK
    · exact Or.inr ⟨hyv, hyL⟩
  · rintro (hyK | ⟨hyv, hyL⟩)
    · exact ⟨fun h ↦ Finset.disjoint_left.mp hKL hyK (h ▸ hv), Or.inl hyK⟩
    · exact ⟨hyv, Or.inr hyL⟩

private lemma pickerWinsFrom_absorb_vertex_step {n : ℕ}
    {ℱ : Set (Finset (completeGraph (Fin n)).edgeSet)}
    {S D : Finset (completeGraph (Fin n)).edgeSet}
    {T : Finset (Finset (Fin n))} {K R : Finset (Fin n)}
    (hDisj : Disjoint K R) {v : Fin n} (hvR : v ∈ R) (hCard : 4 ≤ K.card)
    (hClique : (clientGraph S).IsClique (K : Set (Fin n)))
    (hUnt : UntouchedBetween S D R K) (hPF : PartialFactor S T (K ∪ R))
    (hCont : ∀ (S' D' : Finset (completeGraph (Fin n)).edgeSet)
      (T' : Finset (Finset (Fin n))) (K' : Finset (Fin n)),
      K' ⊆ K → K'.card = K.card - 2 → (clientGraph S').IsClique (K' : Set (Fin n)) →
      UntouchedBetween S' D' (R.erase v) K' → PartialFactor S' T' (K' ∪ R.erase v) →
      PickerWinsFrom 2 ℱ S' D') :
    PickerWinsFrom 2 ℱ S D := by
  have hvK : v ∉ K := fun h ↦ Finset.disjoint_left.mp hDisj h hvR
  have hUntV : UntouchedBetween S D {v} K :=
    untouchedBetween_subset hUnt (Finset.singleton_subset_iff.mpr hvR) (Finset.Subset.refl K)
  refine pickerWinsFrom_absorb_vertex_into_clique hvK hCard hClique hUntV
    fun S' D' u₁ u₂ hu₁K hu₂K hu₁₂ htri hOnly ↦ ?_
  let K' := (K.erase u₁).erase u₂
  have hK'Sub : K' ⊆ K := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hK'Card : K'.card = K.card - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu₁₂.symm, hu₂K⟩),
      Finset.card_erase_of_mem hu₁K]
    omega
  have hUnt' : UntouchedBetween S' D' (R.erase v) K' :=
    untouchedBetween_of_onlyEdgesBetween_disjoint_left
      (untouchedBetween_subset hUnt (Finset.erase_subset v R) hK'Sub)
      hOnly (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase v R))
      (Finset.disjoint_singleton_right.mpr fun h ↦ hvK (hK'Sub h))
  obtain ⟨hTSub, hTEq⟩ := sdiff_union_one_two hDisj hvR hu₁K hu₂K
  have hPF' : PartialFactor S' (insert {v, u₁, u₂} T) (K' ∪ R.erase v) := by
    rw [← hTEq]
    exact partialFactor_insert (partialFactor_mono hOnly.1 hPF) hTSub htri
  exact hCont S' D' (insert {v, u₁, u₂} T) K' hK'Sub hK'Card
    (hClique.mono (clientGraph_mono hOnly.1) |>.subset hK'Sub) hUnt' hPF'

private lemma pickerWinsFrom_absorb_edge_step {n : ℕ}
    {ℱ : Set (Finset (completeGraph (Fin n)).edgeSet)}
    {S D : Finset (completeGraph (Fin n)).edgeSet}
    {T : Finset (Finset (Fin n))} {K R : Finset (Fin n)}
    (hDisj : Disjoint K R) {p q : Fin n} (hpR : p ∈ R) (hqR : q ∈ R) (hpq : p ≠ q)
    (hadj : (clientGraph S).Adj p q) (hCard : 4 ≤ K.card)
    (hClique : (clientGraph S).IsClique (K : Set (Fin n)))
    (hUnt : UntouchedBetween S D R K) (hPF : PartialFactor S T (K ∪ R))
    (hCont : ∀ (S' D' : Finset (completeGraph (Fin n)).edgeSet)
      (T' : Finset (Finset (Fin n))) (K' : Finset (Fin n)),
      K' ⊆ K → K'.card = K.card - 1 → (clientGraph S').IsClique (K' : Set (Fin n)) →
      S ⊆ S' → UntouchedBetween S' D' ((R.erase p).erase q) K' →
      PartialFactor S' T' (K' ∪ (R.erase p).erase q) → PickerWinsFrom 2 ℱ S' D') :
    PickerWinsFrom 2 ℱ S D := by
  have hpK : p ∉ K := fun h ↦ Finset.disjoint_left.mp hDisj h hpR
  have hqK : q ∉ K := fun h ↦ Finset.disjoint_left.mp hDisj h hqR
  have hUntPQ : UntouchedBetween S D {p, q} K :=
    untouchedBetween_subset hUnt (Finset.insert_subset hpR (Finset.singleton_subset_iff.mpr hqR))
      (Finset.Subset.refl K)
  refine pickerWinsFrom_absorb_edge_into_clique hpq hadj hpK hqK hCard hUntPQ
    fun S' D' u huK htri hOnly ↦ ?_
  let K' := K.erase u
  have hK'Sub : K' ⊆ K := Finset.erase_subset u K
  have hK'Card : K'.card = K.card - 1 := Finset.card_erase_of_mem huK
  have hUnt' : UntouchedBetween S' D' ((R.erase p).erase q) K' :=
    untouchedBetween_of_onlyEdgesBetween_disjoint_left
      (untouchedBetween_subset hUnt ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
        hK'Sub)
      hOnly (disjoint_pair_right (fun h ↦ Finset.notMem_erase p R (Finset.erase_subset q _ h))
        (Finset.notMem_erase q _))
      (disjoint_pair_right (fun h ↦ hpK (hK'Sub h)) (fun h ↦ hqK (hK'Sub h)))
  obtain ⟨hTSub, hTEq⟩ := sdiff_union_two_one hDisj hpR hqR huK
  have hPF' : PartialFactor S' (insert {p, q, u} T) (K' ∪ (R.erase p).erase q) := by
    rw [← hTEq]
    exact partialFactor_insert (partialFactor_mono hOnly.1 hPF) hTSub htri
  exact hCont S' D' (insert {p, q, u} T) K' hK'Sub hK'Card
    (hClique.mono (clientGraph_mono hOnly.1) |>.subset hK'Sub) hOnly.1 hUnt' hPF'

end PartialFactorHelpers

section MainStrategy

private lemma pickerWinsFrom_finish_zero_W {n : ℕ}
    {S D : Finset (completeGraph (Fin n)).edgeSet}
    {T : Finset (Finset (Fin n))} {K : Finset (Fin n)}
    (hPF : PartialFactor S T K) (hKCard : K.card = 9)
    (hKClique : (clientGraph S).IsClique (K : Set (Fin n))) :
    PickerWinsFrom 2 (triangleFactorFamily n) S D := by
  obtain ⟨t₁, ht₁Sub, ht₁Card⟩ := Finset.exists_subset_card_eq (s := K) (by omega : 3 ≤ K.card)
  let K₁ := K \ t₁
  have hK₁Card : K₁.card = 6 := by rw [Finset.card_sdiff_of_subset ht₁Sub, hKCard, ht₁Card]
  obtain ⟨t₂, ht₂Sub, ht₂Card⟩ := Finset.exists_subset_card_eq (s := K₁) (by omega : 3 ≤ K₁.card)
  let t₃ := K₁ \ t₂
  have ht₃Card : t₃.card = 3 := by rw [Finset.card_sdiff_of_subset ht₂Sub, hK₁Card, ht₂Card]
  have ht₁ : (clientGraph S).IsNClique 3 t₁ := ⟨hKClique.subset ht₁Sub, ht₁Card⟩
  have ht₂ : (clientGraph S).IsNClique 3 t₂ :=
    ⟨hKClique.subset (ht₂Sub.trans Finset.sdiff_subset), ht₂Card⟩
  have ht₃ : (clientGraph S).IsNClique 3 t₃ :=
    ⟨hKClique.subset (Finset.sdiff_subset.trans Finset.sdiff_subset), ht₃Card⟩
  have hPF₁ : PartialFactor S (insert t₁ T) K₁ := partialFactor_insert hPF ht₁Sub ht₁
  have hPF₂ : PartialFactor S (insert t₂ (insert t₁ T)) t₃ := partialFactor_insert hPF₁ ht₂Sub ht₂
  have hPF₃ : PartialFactor S (insert t₃ (insert t₂ (insert t₁ T))) ∅ := by
    rw [← Finset.sdiff_self t₃]
    exact partialFactor_insert hPF₂ (Finset.Subset.refl t₃) ht₃
  exact pickerWinsFrom_of_partialFactor_empty hPF₃

private lemma pickerWinsFrom_finish_three_W {n : ℕ}
    {S D : Finset (completeGraph (Fin n)).edgeSet}
    {T : Finset (Finset (Fin n))} {K W : Finset (Fin n)}
    (hPF : PartialFactor S T (K ∪ W)) (hKCard : K.card = 9)
    (hKClique : (clientGraph S).IsClique (K : Set (Fin n)))
    (hDisjKW : Disjoint K W) (hUntWK : UntouchedBetween S D W K)
    (hWCard : W.card = 3) :
    PickerWinsFrom 2 (triangleFactorFamily n) S D := by
  obtain ⟨w₁, hw₁W⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
  refine pickerWinsFrom_absorb_vertex_step hDisjKW hw₁W (by omega) hKClique hUntWK hPF
    fun S₁ D₁ T₁ K₁ hK₁Sub hK₁Card hK₁Clique hUnt₁ hPF₁ ↦ ?_
  let W₁ := W.erase w₁
  have hW₁Card : W₁.card = 2 := by rw [Finset.card_erase_of_mem hw₁W, hWCard]
  have hDisj₁ : Disjoint K₁ W₁ := hDisjKW.mono hK₁Sub (Finset.erase_subset w₁ W)
  obtain ⟨w₂, hw₂W₁⟩ := Finset.card_pos.mp (by omega : 0 < W₁.card)
  refine pickerWinsFrom_absorb_vertex_step hDisj₁ hw₂W₁ (by omega) hK₁Clique hUnt₁ hPF₁
    fun S₂ D₂ T₂ K₂ hK₂Sub hK₂Card hK₂Clique hUnt₂ hPF₂ ↦ ?_
  let W₂ := W₁.erase w₂
  have hW₂Card : W₂.card = 1 := by rw [Finset.card_erase_of_mem hw₂W₁, hW₁Card]
  have hDisj₂ : Disjoint K₂ W₂ := hDisj₁.mono hK₂Sub (Finset.erase_subset w₂ W₁)
  obtain ⟨w₃, hw₃W₂⟩ := Finset.card_pos.mp (by omega : 0 < W₂.card)
  refine pickerWinsFrom_absorb_vertex_step hDisj₂ hw₃W₂ (by omega) hK₂Clique hUnt₂ hPF₂
    fun S₃ _ T₃ K₃ _ hK₃Card hK₃Clique _ hPF₃ ↦ ?_
  have hW₃Empty : W₂.erase w₃ = ∅ :=
    Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem hw₃W₂, hW₂Card])
  rw [hW₃Empty, Finset.union_empty] at hPF₃
  exact pickerWinsFrom_of_partialFactor_empty
    (by rw [← Finset.sdiff_self K₃]
        exact partialFactor_insert hPF₃ (Finset.Subset.refl K₃) ⟨hK₃Clique, by omega⟩)

private lemma pickerWinsFrom_finish_six_W {n : ℕ}
    {S D : Finset (completeGraph (Fin n)).edgeSet}
    {T : Finset (Finset (Fin n))} {K W : Finset (Fin n)}
    (hPF : PartialFactor S T (K ∪ W)) (hKCard : K.card = 9)
    (hKClique : (clientGraph S).IsClique (K : Set (Fin n)))
    (hDisjKW : Disjoint K W) (hUntW : UntouchedOn S D W)
    (hUntWK : UntouchedBetween S D W K) (hWCard : W.card = 6) :
    PickerWinsFrom 2 (triangleFactorFamily n) S D := by
  refine pickerWinsFrom_force_two_disjoint_edges hWCard hUntW
    fun S₁ D₁ a₁ b₁ a₂ b₂ ha₁W hb₁W ha₂W hb₂W ha₁b₁ ha₂b₂ hDisj₁₂ hadj₁ hadj₂ hOnly₁ ↦ ?_
  have hPF₁ : PartialFactor S₁ T (K ∪ W) := partialFactor_mono hOnly₁.1 hPF
  have hUntWK₁ : UntouchedBetween S₁ D₁ W K :=
    untouchedBetween_of_onlyEdgesBetween_disjoint_snd hUntWK hOnly₁ hDisjKW hDisjKW
  refine pickerWinsFrom_absorb_edge_step hDisjKW ha₁W hb₁W ha₁b₁ hadj₁ (by omega)
    (hKClique.mono (clientGraph_mono hOnly₁.1)) hUntWK₁ hPF₁
    fun S₂ D₂ T₂ K₁ hK₁Sub hK₁Card hK₁Clique hS₁₂ hUnt₂ hPF₂ ↦ ?_
  let W₁ := (W.erase a₁).erase b₁
  have hW₁Card : W₁.card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha₁b₁.symm, hb₁W⟩),
      Finset.card_erase_of_mem ha₁W, hWCard]
  have hW₁Sub : W₁ ⊆ W := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hDisj₁ : Disjoint K₁ W₁ := hDisjKW.mono hK₁Sub hW₁Sub
  have ha₂_not := Finset.disjoint_right.mp hDisj₁₂ (Finset.mem_insert_self _ _)
  have hb₂_not := Finset.disjoint_right.mp hDisj₁₂
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha₂_not hb₂_not
  have ha₂W₁ : a₂ ∈ W₁ := Finset.mem_erase.mpr ⟨ha₂_not.2, Finset.mem_erase.mpr ⟨ha₂_not.1, ha₂W⟩⟩
  have hb₂W₁ : b₂ ∈ W₁ := Finset.mem_erase.mpr ⟨hb₂_not.2, Finset.mem_erase.mpr ⟨hb₂_not.1, hb₂W⟩⟩
  refine pickerWinsFrom_absorb_edge_step hDisj₁ ha₂W₁ hb₂W₁ ha₂b₂ (clientGraph_mono hS₁₂ hadj₂)
    (by omega) hK₁Clique hUnt₂ hPF₂
    fun S₃ D₃ T₃ K₂ hK₂Sub hK₂Card hK₂Clique _ hUnt₃ hPF₃ ↦ ?_
  let W₂ := (W₁.erase a₂).erase b₂
  have hW₂Card : W₂.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha₂b₂.symm, hb₂W₁⟩),
      Finset.card_erase_of_mem ha₂W₁, hW₁Card]
  have hDisj₂ : Disjoint K₂ W₂ :=
    hDisj₁.mono hK₂Sub ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  obtain ⟨c₁, hc₁W₂⟩ := Finset.card_pos.mp (by omega : 0 < W₂.card)
  refine pickerWinsFrom_absorb_vertex_step hDisj₂ hc₁W₂ (by omega) hK₂Clique hUnt₃ hPF₃
    fun S₄ D₄ T₄ K₃ hK₃Sub hK₃Card hK₃Clique hUnt₄ hPF₄ ↦ ?_
  let W₃ := W₂.erase c₁
  have hW₃Card : W₃.card = 1 := by rw [Finset.card_erase_of_mem hc₁W₂, hW₂Card]
  have hDisj₃ : Disjoint K₃ W₃ := hDisj₂.mono hK₃Sub (Finset.erase_subset _ _)
  obtain ⟨c₂, hc₂W₃⟩ := Finset.card_pos.mp (by omega : 0 < W₃.card)
  refine pickerWinsFrom_absorb_vertex_step hDisj₃ hc₂W₃ (by omega) hK₃Clique hUnt₄ hPF₄
    fun S₅ _ T₅ K₄ _ hK₄Card hK₄Clique _ hPF₅ ↦ ?_
  have hW₄Empty : W₃.erase c₂ = ∅ :=
    Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem hc₂W₃, hW₃Card])
  rw [hW₄Empty, Finset.union_empty] at hPF₅
  exact pickerWinsFrom_of_partialFactor_empty
    (by rw [← Finset.sdiff_self K₄]
        exact partialFactor_insert hPF₅ (Finset.Subset.refl K₄) ⟨hK₄Clique, by omega⟩)

private lemma pickerWinsFrom_finish_small_W {n : ℕ}
    {S D : Finset (completeGraph (Fin n)).edgeSet}
    {T : Finset (Finset (Fin n))} {K W : Finset (Fin n)}
    (hPF : PartialFactor S T (K ∪ W)) (hKCard : K.card = 9)
    (hKClique : (clientGraph S).IsClique (K : Set (Fin n)))
    (hDisjKW : Disjoint K W) (hUntW : UntouchedOn S D W)
    (hUntWK : UntouchedBetween S D W K) (hWBound : W.card < 7) (hDiv : 3 ∣ n) :
    PickerWinsFrom 2 (triangleFactorFamily n) S D := by
  have hDivKW : 3 ∣ (K ∪ W).card := partialFactor_three_dvd_card hPF hDiv
  rw [Finset.card_union_of_disjoint hDisjKW, hKCard] at hDivKW
  have hCases : W.card = 0 ∨ W.card = 3 ∨ W.card = 6 := by omega
  rcases hCases with h0 | h3 | h6
  · have hWEmpty : W = ∅ := Finset.card_eq_zero.mp h0
    subst hWEmpty
    rw [Finset.union_empty] at hPF
    exact pickerWinsFrom_finish_zero_W hPF hKCard hKClique
  · exact pickerWinsFrom_finish_three_W hPF hKCard hKClique hDisjKW hUntWK h3
  · exact pickerWinsFrom_finish_six_W hPF hKCard hKClique hDisjKW hUntW hUntWK h6

private lemma pickerWinsFrom_reduce_W {n : ℕ} (m : ℕ)
    {S D : Finset (completeGraph (Fin n)).edgeSet}
    {T : Finset (Finset (Fin n))} {K W : Finset (Fin n)}
    (hWCard : W.card = m) (hPF : PartialFactor S T (K ∪ W))
    (hKCard : K.card = 9) (hKClique : (clientGraph S).IsClique (K : Set (Fin n)))
    (hDisjKW : Disjoint K W) (hUntW : UntouchedOn S D W)
    (hUntWK : UntouchedBetween S D W K) (hDiv : 3 ∣ n) :
    PickerWinsFrom 2 (triangleFactorFamily n) S D := by
  induction m using Nat.strong_induction_on generalizing S D T W with
  | ind m ih =>
    by_cases hSmall : W.card < 7
    · exact pickerWinsFrom_finish_small_W hPF hKCard hKClique hDisjKW hUntW hUntWK hSmall hDiv
    · obtain ⟨v, hvW⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
      let U := W.erase v
      have hUCard : 6 ≤ U.card := by rw [Finset.card_erase_of_mem hvW]; omega
      have hvU : v ∉ U := Finset.notMem_erase v W
      have hUSub : U ⊆ W := Finset.erase_subset v W
      have hBetween : UntouchedBetween S D {v} U :=
        untouchedBetween_of_untouchedOn hUntW (Finset.singleton_subset_iff.mpr hvW) hUSub
      have hOnU : UntouchedOn S D U := untouchedOn_subset hUntW hUSub
      refine pickerWinsFrom_force_triangle_from_vertex hvU hUCard hBetween hOnU
        fun S' D' x₁ x₂ hx₁U hx₂U hx₁₂ htri hOnly ↦ ?_
      let W' := (U.erase x₁).erase x₂
      have hW'Sub : W' ⊆ U := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hW'Card : W'.card = W.card - 3 := by
        have hx₂Er : x₂ ∈ U.erase x₁ := Finset.mem_erase.mpr ⟨hx₁₂.symm, hx₂U⟩
        rw [Finset.card_erase_of_mem hx₂Er, Finset.card_erase_of_mem hx₁U,
          Finset.card_erase_of_mem hvW]
        omega
      have hDisjKW' : Disjoint K W' := hDisjKW.mono_right (hW'Sub.trans hUSub)
      have hDisjW'vx : Disjoint W' {v, x₁} :=
        disjoint_pair_right (fun h ↦ hvU (hW'Sub h))
          (fun h ↦ Finset.notMem_erase _ _ (Finset.erase_subset _ _ h))
      have hDisjKvx : Disjoint K {v, x₁} := hDisjKW.mono_right
        (Finset.insert_subset hvW (Finset.singleton_subset_iff.mpr (hUSub hx₁U)))
      have hUntW' : UntouchedOn S' D' W' :=
        untouchedOn_of_onlyEdgesBetween (untouchedOn_subset hUntW (hW'Sub.trans hUSub))
          hOnly (Or.inl hDisjW'vx)
      have hUntWK' : UntouchedBetween S' D' W' K :=
        untouchedBetween_of_onlyEdgesBetween_disjoint_left
          (untouchedBetween_subset hUntWK (hW'Sub.trans hUSub) (Finset.Subset.refl K))
          hOnly hDisjW'vx hDisjKvx
      have hTriW : ({v, x₁, x₂} : Finset (Fin n)) ⊆ W :=
        Finset.insert_subset hvW (Finset.insert_subset (hUSub hx₁U)
          (Finset.singleton_subset_iff.mpr (hUSub hx₂U)))
      have hTEq : (K ∪ W) \ {v, x₁, x₂} = K ∪ W' := by
        rw [Finset.union_sdiff_distrib,
          Finset.sdiff_eq_self_iff_disjoint.mpr (hDisjKW.mono_right hTriW)]
        congr 1
        ext y
        simp only [W', U, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        tauto
      have hPF' : PartialFactor S' (insert {v, x₁, x₂} T) (K ∪ W') := by
        rw [← hTEq]
        exact partialFactor_insert (partialFactor_mono hOnly.1 hPF)
          (hTriW.trans Finset.subset_union_right) htri
      exact ih W'.card (by omega) rfl hPF' (hKClique.mono (clientGraph_mono hOnly.1))
        hDisjKW' hUntW' hUntWK'

private lemma pickerWinsFrom_absorb_L {n : ℕ} (m : ℕ)
    {S D : Finset (completeGraph (Fin n)).edgeSet}
    {T : Finset (Finset (Fin n))} {K L W : Finset (Fin n)}
    (hLCard : L.card = m) (hPF : PartialFactor S T (K ∪ L ∪ W))
    (hKCard : K.card = 9) (hKClique : (clientGraph S).IsClique (K : Set (Fin n)))
    (hDisjKL : Disjoint K L) (hDisjKW : Disjoint K W) (hDisjLW : Disjoint L W)
    (hWSize : 2 * L.card + 6 ≤ W.card)
    (hUntW : UntouchedOn S D W) (hUntLW : UntouchedBetween S D L W)
    (hUntWK : UntouchedBetween S D W K) (hDiv : 3 ∣ n) :
    PickerWinsFrom 2 (triangleFactorFamily n) S D := by
  induction m generalizing S D T L W with
  | zero =>
    have hLEmpty : L = ∅ := Finset.card_eq_zero.mp hLCard
    subst hLEmpty
    rw [Finset.union_empty] at hPF
    exact pickerWinsFrom_reduce_W W.card rfl hPF hKCard hKClique hDisjKW hUntW hUntWK hDiv
  | succ m ih =>
    obtain ⟨v, hvL⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
    have hvW : v ∉ W := fun h ↦ Finset.disjoint_left.mp hDisjLW hvL h
    have hBetween : UntouchedBetween S D {v} W :=
      untouchedBetween_subset hUntLW (Finset.singleton_subset_iff.mpr hvL) (Finset.Subset.refl W)
    refine pickerWinsFrom_force_triangle_from_vertex hvW (by omega) hBetween hUntW
      fun S' D' x₁ x₂ hx₁W hx₂W hx₁₂ htri hOnly ↦ ?_
    let L' := L.erase v
    let W' := (W.erase x₁).erase x₂
    have hL'Sub : L' ⊆ L := Finset.erase_subset v L
    have hW'Sub : W' ⊆ W := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hL'Card : L'.card = m := by rw [Finset.card_erase_of_mem hvL, hLCard]; omega
    have hW'Card : W'.card = W.card - 2 := by
      have hx₂Er : x₂ ∈ W.erase x₁ := Finset.mem_erase.mpr ⟨hx₁₂.symm, hx₂W⟩
      rw [Finset.card_erase_of_mem hx₂Er, Finset.card_erase_of_mem hx₁W]
      omega
    have hDisjKL' : Disjoint K L' := hDisjKL.mono_right hL'Sub
    have hDisjKW' : Disjoint K W' := hDisjKW.mono_right hW'Sub
    have hDisjLW' : Disjoint L' W' := hDisjLW.mono hL'Sub hW'Sub
    have hDisjL'vx : Disjoint L' {v, x₁} :=
      disjoint_pair_right (Finset.notMem_erase v L)
        (fun h ↦ Finset.disjoint_left.mp hDisjLW (hL'Sub h) hx₁W)
    have hDisjW'vx : Disjoint W' {v, x₁} :=
      disjoint_pair_right (fun h ↦ hvW (hW'Sub h))
        (fun h ↦ Finset.notMem_erase _ _ (Finset.erase_subset _ _ h))
    have hDisjKvx : Disjoint K {v, x₁} :=
      disjoint_pair_right (fun h ↦ Finset.disjoint_left.mp hDisjKL h hvL)
        (fun h ↦ Finset.disjoint_left.mp hDisjKW h hx₁W)
    have hUntW' : UntouchedOn S' D' W' :=
      untouchedOn_of_onlyEdgesBetween (untouchedOn_subset hUntW hW'Sub) hOnly (Or.inl hDisjW'vx)
    have hUntLW' : UntouchedBetween S' D' L' W' :=
      untouchedBetween_of_onlyEdgesBetween_disjoint_left
        (untouchedBetween_subset hUntLW hL'Sub hW'Sub) hOnly hDisjL'vx hDisjW'vx
    have hUntWK' : UntouchedBetween S' D' W' K :=
      untouchedBetween_of_onlyEdgesBetween_disjoint_left
        (untouchedBetween_subset hUntWK hW'Sub (Finset.Subset.refl K)) hOnly hDisjW'vx hDisjKvx
    obtain ⟨hTSub, hTEq⟩ := sdiff_three_union_one_two hDisjKL hDisjKW hDisjLW hvL hx₁W hx₂W
    have hPF' : PartialFactor S' (insert {v, x₁, x₂} T) (K ∪ L' ∪ W') := by
      rw [← hTEq]
      exact partialFactor_insert (partialFactor_mono hOnly.1 hPF) hTSub htri
    exact ih hL'Card hPF' (hKClique.mono (clientGraph_mono hOnly.1))
      hDisjKL' hDisjKW' hDisjLW' (by omega) hUntW' hUntLW' hUntWK'

end MainStrategy

section PublicTheorems

/-- Waiter (`Picker`) has a winning strategy in the unbiased (`b = 2`) triangle-factor game on
`K_n` whenever `1521 ≤ n` and `3 ∣ n`. -/
theorem pickerWins_triangleFactorFamily_of_large {n : ℕ} (hLarge : 1521 ≤ n) (hDiv : 3 ∣ n) :
    PickerWins 2 (triangleFactorFamily n) := by
  rw [pickerWins_def]
  obtain ⟨A, hASub, hACard⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (by simpa using (by omega : 511 ≤ n))
  let W₀ : Finset (Fin n) := Finset.univ \ A
  have hDisjAW : Disjoint A W₀ := disjoint_sdiff_self_right
  have hUnionAW : A ∪ W₀ = Finset.univ := Finset.union_sdiff_of_subset hASub
  have hW₀Card : W₀.card = n - 511 := by
    rw [Finset.card_sdiff_of_subset hASub, Finset.card_univ, Fintype.card_fin, hACard]
  have hUntInit : UntouchedOn (∅ : Finset (completeGraph (Fin n)).edgeSet) ∅ A :=
    fun _ _ _ _ _ h ↦ absurd h (by simp)
  refine pickerWinsFrom_force_clique 9 (by omega : 2 ^ 9 - 1 ≤ A.card) hUntInit
    fun S₁ D₁ K hKSub hKCard hKClique hOnly ↦ ?_
  let L₀ : Finset (Fin n) := A \ K
  have hL₀Card : L₀.card = 502 := by
    rw [Finset.card_sdiff_of_subset hKSub, hACard, hKCard]
  have hDisjKL : Disjoint K L₀ := disjoint_sdiff_self_right
  have hDisjKW : Disjoint K W₀ := hDisjAW.mono_left hKSub
  have hDisjLW : Disjoint L₀ W₀ := hDisjAW.mono_left Finset.sdiff_subset
  have hUnionKLW : K ∪ L₀ ∪ W₀ = Finset.univ := by
    rw [Finset.union_sdiff_of_subset hKSub, hUnionAW]
  have hPF₀ : PartialFactor S₁ ∅ (K ∪ L₀ ∪ W₀) :=
    ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), by simp, by simp, by simp [hUnionKLW]⟩
  have hUntW₀ : UntouchedOn S₁ D₁ W₀ :=
    untouchedOn_of_onlyEdgesBetween (fun _ _ _ _ _ h ↦ absurd h (by simp))
      hOnly (Or.inl hDisjAW.symm)
  have hUntLW₀ : UntouchedBetween S₁ D₁ L₀ W₀ :=
    untouchedBetween_of_onlyEdgesBetween_disjoint_snd
      (fun _ _ _ _ _ h ↦ absurd h (by simp)) hOnly hDisjAW.symm hDisjAW.symm
  have hUntWK₀ : UntouchedBetween S₁ D₁ W₀ K :=
    untouchedBetween_of_onlyEdgesBetween_disjoint_fst
      (fun _ _ _ _ _ h ↦ absurd h (by simp)) hOnly hDisjAW.symm hDisjAW.symm
  exact pickerWinsFrom_absorb_L 502 hL₀Card hPF₀ hKCard hKClique hDisjKL hDisjKW hDisjLW
    (by omega) hUntW₀ hUntLW₀ hUntWK₀ hDiv

/-- There exists a threshold `N₀` such that for all `n ≥ N₀` divisible by `3`, Waiter (`Picker`)
wins the unbiased triangle-factor game on `K_n`. -/
theorem exists_pickerWins_triangleFactorFamily :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, 3 ∣ n → PickerWins 2 (triangleFactorFamily n) :=
  ⟨1521, fun _ hn hDiv ↦ pickerWins_triangleFactorFamily_of_large hn hDiv⟩

/-- Concrete non-vacuity witness: Waiter (`Picker`) wins the unbiased triangle-factor game on
`K_1521`. -/
theorem pickerWins_triangleFactorFamily_witness :
    PickerWins 2 (triangleFactorFamily 1521) :=
  pickerWins_triangleFactorFamily_of_large (le_refl 1521) ⟨507, rfl⟩

end PublicTheorems

end Papers.arxiv_2103_00066
