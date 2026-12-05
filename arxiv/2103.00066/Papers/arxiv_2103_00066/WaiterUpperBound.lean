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

public import Papers.arxiv_2103_00066.WaiterStrategy

import Papers.arxiv_2103_00066.ClientStrategy

/-!
# Waiter's Fast Winning Strategy and the Clemens et al. Asymptotic Upper Bound

This module formalizes Waiter's fast winning strategy in the unbiased (`b = 2`) triangle-factor
game played on the edges of $K_n$, proving the linear upper bound
$$\tau_{WC}(\mathcal{F}_{n, K_3\text{-fac}}, 1) \le \frac{7}{6} n + O(1),$$
and combines this with Client's delay lower bound (`Papers.«arxiv-2103.00066».ClientStrategy`) and
Waiter's large-`n` winning strategy (`Papers.«arxiv-2103.00066».WaiterStrategy`) to establish
Theorem 1.1 and the verified conjecture $\tau_{WC} = \frac{7}{6} n + o(n)$.

## Main declarations

* `Papers.«arxiv-2103.00066».waiterClientMinRounds_triangleFactorFamily_le_add`: explicit additive
  upper bound `waiterClientMinRounds 1 (triangleFactorFamily n) ≤ 7 * n / 6 + 1524 * 1524`
  whenever Waiter wins.
* `Papers.«arxiv-2103.00066».clemens_triangleFactorFamily_bounds`: combined two-sided
  Theorem 1.1 (`13 / 12 * n ≤ τ_WC ≤ (7 / 6 + ε) * n` for large `n` divisible by `3`).
* `Papers.«arxiv-2103.00066».isBigO_waiterClientMinRounds_sub_seven_sixths`: `O(1)` bound on
  `τ_WC - (7 / 6) * n` along multiples of `3`.
* `Papers.«arxiv-2103.00066».isLittleO_waiterClientMinRounds_sub_seven_sixths`: verified conjecture
  equality `τ_WC - (7 / 6) * n = o(n)` along multiples of `3`.

## Source correspondence

Corresponds to Section 1 (Theorem 1.1, lines 100–102; Abstract line 79; conjecture
verification line 104) of `finalversion.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2103_00066

open Combinatorics SimpleGraph

/-! ### 1. Edge and Bounded-Round Pairing Combinators -/

section EdgeAndPairingHelpers

private def edge {n : ℕ} (u v : Fin n) (h : u ≠ v) : (completeGraph (Fin n)).edgeSet :=
  ⟨s(u, v), h⟩

private lemma edge_val {n : ℕ} (u v : Fin n) (h : u ≠ v) : (edge u v h).1 = s(u, v) := rfl

private lemma edge_symm {n : ℕ} (u v : Fin n) (h : u ≠ v) : edge u v h = edge v u h.symm :=
  Subtype.ext Sym2.eq_swap

private lemma edge_ne_of_left {n : ℕ} {u v w : Fin n} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) : edge u v huv ≠ edge u w huw := by
  intro h
  have hs : s(u, v) = s(u, w) := congrArg Subtype.val h
  rw [Sym2.eq_iff] at hs
  rcases hs with ⟨_, rfl⟩ | ⟨huw', _⟩
  · exact hvw rfl
  · exact huw huw'

private lemma edge_ne_of_sym2_ne {n : ℕ} {u₁ v₁ u₂ v₂ : Fin n}
    (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) (hne : s(u₁, v₁) ≠ s(u₂, v₂)) :
    edge u₁ v₁ h₁ ≠ edge u₂ v₂ h₂ :=
  fun h ↦ hne (congrArg Subtype.val h)

private lemma sym2_ne_of_left_ne {α : Type*} {x y a b : α} (ha : x ≠ a) (hb : x ≠ b) :
    s(x, y) ≠ s(a, b) := by
  intro h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact ha rfl
  · exact hb rfl

private lemma edge_val_ne_of_left {n : ℕ} {x y a b : Fin n} {h : x ≠ y}
    (hs : (edge x y h).1 = s(a, b)) (ha : x ≠ a) (hb : x ≠ b) : False :=
  sym2_ne_of_left_ne ha hb hs

private lemma edge_val_ne_of_right {n : ℕ} {x y a b : Fin n} {h : x ≠ y}
    (hs : (edge x y h).1 = s(a, b)) (ha : y ≠ a) (hb : y ≠ b) : False :=
  sym2_ne_of_left_ne ha hb (Sym2.eq_swap.symm.trans hs)

private lemma edge_val_ne_of_avoid_left {n : ℕ} {x y a b : Fin n} {h : x ≠ y}
    (hs : (edge x y h).1 = s(a, b)) (hx : a ≠ x) (hy : a ≠ y) : False :=
  sym2_ne_of_left_ne hx hy hs.symm

private lemma clientGraph_adj_of_mem {n : ℕ} {S : Finset (completeGraph (Fin n)).edgeSet}
    {u v : Fin n} (h : u ≠ v) (he : edge u v h ∈ S) : (clientGraph S).Adj u v :=
  (clientGraph_adj S u v).mpr ⟨edge u v h, he, rfl⟩

private lemma pickerWinsWithinFrom_pair {X : Type*} [Fintype X] [DecidableEq X]
    {ℱ : Set (Finset X)} {k : ℕ} {S D : Finset X} {x y : X}
    (hx : x ∈ Finset.univ \ (S ∪ D)) (hy : y ∈ Finset.univ \ (S ∪ D)) (hxy : x ≠ y)
    (hxWin : PickerWinsWithinFrom 2 ℱ k (insert x S) (insert y D))
    (hyWin : PickerWinsWithinFrom 2 ℱ k (insert y S) (insert x D)) :
    PickerWinsWithinFrom 2 ℱ (k + 1) S D := by
  refine PickerWinsWithinFrom.step (by omega) (Q := {x, y}) ?_ (Finset.card_pair hxy) ?_
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hqy
    · exact hx
    · rwa [Finset.mem_singleton.mp hqy]
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hqy
    · rw [Finset.erase_insert (Finset.notMem_singleton.mpr hxy),
        Finset.union_comm D {y}, ← Finset.insert_eq]
      exact hxWin
    · rw [Finset.mem_singleton.mp hqy, Finset.pair_comm x y,
        Finset.erase_insert (Finset.notMem_singleton.mpr hxy.symm),
        Finset.union_comm D {x}, ← Finset.insert_eq]
      exact hyWin

private lemma newEdges_insert_pair {X : Type*} [DecidableEq X] {S D : Finset X} (x y : X)
    {e : X} (he : e ∈ insert x S ∪ insert y D) (hnot : e ∉ S ∪ D) :
    e = x ∨ e = y := by
  rcases Finset.mem_union.mp he with heS | heD
  · rcases Finset.mem_insert.mp heS with rfl | heS'
    · exact Or.inl rfl
    · exact absurd (Finset.mem_union_left D heS') hnot
  · rcases Finset.mem_insert.mp heD with rfl | heD'
    · exact Or.inr rfl
    · exact absurd (Finset.mem_union_right S heD') hnot

private lemma notMem_insert_pair_of_right_ne {n : ℕ}
    {S D : Finset (completeGraph (Fin n)).edgeSet}
    {e₁ e₂ : (completeGraph (Fin n)).edgeSet}
    {a b c d x z : Fin n} (hxz : x ≠ z) (he : edge x z hxz ∉ S ∪ D)
    (he₁ : e₁.1 = s(a, b)) (he₂ : e₂.1 = s(c, d))
    (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c) (hzd : z ≠ d) :
    edge x z hxz ∉ insert e₁ S ∪ insert e₂ D := by
  intro hmem
  rcases newEdges_insert_pair e₁ e₂ hmem he with rfl | rfl
  · exact edge_val_ne_of_right he₁ hza hzb
  · exact edge_val_ne_of_right he₂ hzc hzd

private lemma pickerWinsWithinFrom_pair_adj {n k : ℕ}
    {ℱ : Set (Finset (completeGraph (Fin n)).edgeSet)}
    {S D : Finset (completeGraph (Fin n)).edgeSet}
    {a b₁ b₂ : Fin n} (h₁ : a ≠ b₁) (h₂ : a ≠ b₂) (hb₁₂ : b₁ ≠ b₂)
    (he₁ : edge a b₁ h₁ ∉ S ∪ D) (he₂ : edge a b₂ h₂ ∉ S ∪ D)
    (hCont : ∀ (S' D' : Finset (completeGraph (Fin n)).edgeSet) (w w' : Fin n),
      ((w = b₁ ∧ w' = b₂) ∨ (w = b₂ ∧ w' = b₁)) →
      S ⊆ S' → D ⊆ D' → (clientGraph S').Adj a w →
      (∀ e ∈ S' ∪ D', e ∉ S ∪ D → e.1 = s(a, w) ∨ e.1 = s(a, w')) →
      PickerWinsWithinFrom 2 ℱ k S' D') :
    PickerWinsWithinFrom 2 ℱ (k + 1) S D := by
  refine pickerWinsWithinFrom_pair (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he₁⟩)
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he₂⟩) (edge_ne_of_left h₁ h₂ hb₁₂) ?_ ?_
  · refine hCont _ _ b₁ b₂ (Or.inl ⟨rfl, rfl⟩) (Finset.subset_insert _ _)
      (Finset.subset_insert _ _) (clientGraph_adj_of_mem h₁ (Finset.mem_insert_self _ _))
      fun e he hnot ↦ ?_
    rcases newEdges_insert_pair (edge a b₁ h₁) (edge a b₂ h₂) he hnot with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · refine hCont _ _ b₂ b₁ (Or.inr ⟨rfl, rfl⟩) (Finset.subset_insert _ _)
      (Finset.subset_insert _ _) (clientGraph_adj_of_mem h₂ (Finset.mem_insert_self _ _))
      fun e he hnot ↦ ?_
    rcases newEdges_insert_pair (edge a b₂ h₂) (edge a b₁ h₁) he hnot with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

end EdgeAndPairingHelpers

/-! ### 2. Untouchedness, Partial Triangle Factors, and the 7-Round Macro-Step -/

section StrategyHelpers

private def UntouchedOn {n : ℕ} (S D : Finset (completeGraph (Fin n)).edgeSet)
    (W : Finset (Fin n)) : Prop :=
  ∀ ⦃u v : Fin n⦄, u ∈ W → v ∈ W → (h : u ≠ v) → edge u v h ∉ S ∪ D

private def PartialFactor {n : ℕ} (S : Finset (completeGraph (Fin n)).edgeSet)
    (T : Finset (Finset (Fin n))) (W : Finset (Fin n)) : Prop :=
  (∀ t ∈ T, (clientGraph S).IsNClique 3 t) ∧
    (T : Set (Finset (Fin n))).PairwiseDisjoint id ∧
    T.biUnion id = Finset.univ \ W

private lemma partialFactor_mono {n : ℕ} {S S' : Finset (completeGraph (Fin n)).edgeSet}
    (hSub : S ⊆ S') {T : Finset (Finset (Fin n))} {W : Finset (Fin n)}
    (hPF : PartialFactor S T W) : PartialFactor S' T W :=
  ⟨fun t ht ↦ (hPF.1 t ht).mono (clientGraph_mono hSub), hPF.2⟩

private lemma partialFactor_insert {n : ℕ} {S : Finset (completeGraph (Fin n)).edgeSet}
    {T : Finset (Finset (Fin n))} {W t : Finset (Fin n)}
    (hPF : PartialFactor S T W) (htSub : t ⊆ W) (ht : (clientGraph S).IsNClique 3 t) :
    PartialFactor S (insert t T) (W \ t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxT
    · exact ht
    · exact hPF.1 x hxT
  · rw [Finset.coe_insert]
    refine Set.pairwiseDisjoint_insert.mpr ⟨hPF.2.1, fun s hs _ ↦ ?_⟩
    have hsSub : s ⊆ Finset.univ \ W := by
      rw [← hPF.2.2]
      exact Finset.subset_biUnion_of_mem id hs
    exact (Finset.disjoint_left.mpr fun x hxS hxT ↦
      (Finset.mem_sdiff.mp (hsSub hxS)).2 (htSub hxT)).symm
  · rw [Finset.biUnion_insert, id_eq, hPF.2.2]
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, not_and,
      not_not]
    constructor
    · rintro (hx | hx)
      · exact fun _ ↦ hx
      · exact fun hxW ↦ absurd hxW hx
    · intro h
      by_cases hxW : x ∈ W
      · exact Or.inl (h hxW)
      · exact Or.inr hxW

private lemma sdiff_triple_eq_erase {α : Type*} [DecidableEq α] (W : Finset α) (a b c : α) :
    W \ {a, b, c} = ((W.erase a).erase b).erase c := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
    not_or]
  exact ⟨fun ⟨hW, ha, hb, hc⟩ ↦ ⟨hc, hb, ha, hW⟩, fun ⟨hc, hb, ha, hW⟩ ↦ ⟨hW, ha, hb, hc⟩⟩

private lemma sdiff_triple_swap {α : Type*} [DecidableEq α] {W A B : Finset α}
    (hASub : A ⊆ W) (hBSub : B ⊆ W \ A) : W \ B = A ∪ ((W \ A) \ B) := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union]
  exact ⟨fun ⟨hxW, hxB⟩ ↦ if hxA : x ∈ A then Or.inl hxA else Or.inr ⟨⟨hxW, hxA⟩, hxB⟩,
    fun h ↦ h.elim (fun hxA ↦ ⟨hASub hxA, fun hxB ↦ (Finset.mem_sdiff.mp (hBSub hxB)).2 hxA⟩)
      fun ⟨⟨hxW, _⟩, hxB⟩ ↦ ⟨hxW, hxB⟩⟩

private lemma pickerWinsWithinFrom_cherry {n k : ℕ}
    {ℱ : Set (Finset (completeGraph (Fin n)).edgeSet)}
    {S D : Finset (completeGraph (Fin n)).edgeSet}
    {W : Finset (Fin n)} (hWCard : 5 ≤ W.card) (hUnt : UntouchedOn S D W)
    (hCont : ∀ (S' D' : Finset (completeGraph (Fin n)).edgeSet)
      (v p q p' q' : Fin n),
      v ∈ W → p ∈ W → q ∈ W → p' ∈ W → q' ∈ W →
      v ≠ p → v ≠ q → p ≠ q →
      p' ≠ v → p' ≠ p → p' ≠ q → q' ≠ v → q' ≠ p → q' ≠ q →
      S ⊆ S' → D ⊆ D' →
      (clientGraph S').Adj v p → (clientGraph S').Adj v q →
      (∀ e ∈ S' ∪ D', e ∉ S ∪ D →
        e.1 = s(v, p) ∨ e.1 = s(v, p') ∨ e.1 = s(v, q) ∨ e.1 = s(v, q')) →
      PickerWinsWithinFrom 2 ℱ k S' D') :
    PickerWinsWithinFrom 2 ℱ (k + 2) S D := by
  obtain ⟨v, hvW⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
  let U₁ := W.erase v
  have hU₁Card : 4 ≤ U₁.card := by rw [Finset.card_erase_of_mem hvW]; omega
  obtain ⟨P₁, hP₁Sub, hP₁Card⟩ := Finset.exists_subset_card_eq (s := U₁) (by omega : 2 ≤ U₁.card)
  obtain ⟨a₁, a₂, ha₁₂, rfl⟩ := Finset.card_eq_two.mp hP₁Card
  have ha₁U₁ : a₁ ∈ U₁ := hP₁Sub (Finset.mem_insert_self _ _)
  have ha₂U₁ : a₂ ∈ U₁ := hP₁Sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hva₁ : v ≠ a₁ := (Finset.mem_erase.mp ha₁U₁).1.symm
  have hva₂ : v ≠ a₂ := (Finset.mem_erase.mp ha₂U₁).1.symm
  have ha₁W : a₁ ∈ W := Finset.erase_subset _ _ ha₁U₁
  have ha₂W : a₂ ∈ W := Finset.erase_subset _ _ ha₂U₁
  let U₂ := (U₁.erase a₁).erase a₂
  have hU₂Card : 2 ≤ U₂.card := by
    have ha₂Er : a₂ ∈ U₁.erase a₁ := Finset.mem_erase.mpr ⟨ha₁₂.symm, ha₂U₁⟩
    rw [Finset.card_erase_of_mem ha₂Er, Finset.card_erase_of_mem ha₁U₁]
    omega
  obtain ⟨P₂, hP₂Sub, hP₂Card⟩ := Finset.exists_subset_card_eq (s := U₂) hU₂Card
  obtain ⟨b₁, b₂, hb₁₂, rfl⟩ := Finset.card_eq_two.mp hP₂Card
  have hb₁U₂ : b₁ ∈ U₂ := hP₂Sub (Finset.mem_insert_self _ _)
  have hb₂U₂ : b₂ ∈ U₂ := hP₂Sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hb₁U₁ : b₁ ∈ U₁ := Finset.erase_subset _ _ (Finset.erase_subset _ _ hb₁U₂)
  have hb₂U₁ : b₂ ∈ U₁ := Finset.erase_subset _ _ (Finset.erase_subset _ _ hb₂U₂)
  have hvb₁ : v ≠ b₁ := (Finset.mem_erase.mp hb₁U₁).1.symm
  have hvb₂ : v ≠ b₂ := (Finset.mem_erase.mp hb₂U₁).1.symm
  have hb₁W : b₁ ∈ W := Finset.erase_subset _ _ hb₁U₁
  have hb₂W : b₂ ∈ W := Finset.erase_subset _ _ hb₂U₁
  have hDisjBA : ∀ b ∈ ({b₁, b₂} : Finset (Fin n)), ∀ a ∈ ({a₁, a₂} : Finset (Fin n)), b ≠ a := by
    intro b hb a ha hba
    subst hba
    have hbU₂ : b ∈ U₂ := by
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hb₁U₂
      · rw [Finset.mem_singleton.mp hb]; exact hb₂U₂
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Finset.notMem_erase _ _ (Finset.erase_subset _ _ hbU₂)
    · rw [Finset.mem_singleton.mp ha] at hbU₂; exact Finset.notMem_erase _ _ hbU₂
  refine pickerWinsWithinFrom_pair_adj hva₁ hva₂ ha₁₂
    (hUnt hvW ha₁W hva₁) (hUnt hvW ha₂W hva₂)
    fun S₁ D₁ p p' hpp' hS₀₁ hD₀₁ hadj_vp hNew₁ ↦ ?_
  have hEdgeNotMem : ∀ b : Fin n, ∀ (hvb : v ≠ b),
      b ≠ a₁ → b ≠ a₂ → b ∈ W → edge v b hvb ∉ S₁ ∪ D₁ := by
    intro b hvb hba₁ hba₂ hbW hmem
    by_cases h0 : edge v b hvb ∈ S ∪ D
    · exact hUnt hvW hbW hvb h0
    · rcases hpp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hNew₁ _ hmem h0 with hs | hs
      · exact edge_val_ne_of_right hs hvb.symm hba₁
      · exact edge_val_ne_of_right hs hvb.symm hba₂
      · exact edge_val_ne_of_right hs hvb.symm hba₂
      · exact edge_val_ne_of_right hs hvb.symm hba₁
  have he₁ := hEdgeNotMem b₁ hvb₁
    (hDisjBA b₁ (by simp) a₁ (by simp)) (hDisjBA b₁ (by simp) a₂ (by simp)) hb₁W
  have he₂ := hEdgeNotMem b₂ hvb₂
    (hDisjBA b₂ (by simp) a₁ (by simp)) (hDisjBA b₂ (by simp) a₂ (by simp)) hb₂W
  refine pickerWinsWithinFrom_pair_adj hvb₁ hvb₂ hb₁₂ he₁ he₂
    fun S₂ D₂ q q' hqq' hS₁₂ hD₁₂ hadj_vq hNew₂ ↦ ?_
  have hNew : ∀ e ∈ S₂ ∪ D₂, e ∉ S ∪ D →
      e.1 = s(v, p) ∨ e.1 = s(v, p') ∨ e.1 = s(v, q) ∨ e.1 = s(v, q') := by
    intro e he hnot
    by_cases he₁Mem : e ∈ S₁ ∪ D₁
    · rcases hNew₁ e he₁Mem hnot with hs | hs
      exacts [Or.inl hs, Or.inr (Or.inl hs)]
    · rcases hNew₂ e he he₁Mem with hs | hs
      exacts [Or.inr (Or.inr (Or.inl hs)), Or.inr (Or.inr (Or.inr hs))]
  have hadj_vp' := clientGraph_mono hS₁₂ hadj_vp
  have hS₀₂ := hS₀₁.trans hS₁₂
  have hD₀₂ := hD₀₁.trans hD₁₂
  have hb₁a₁ := hDisjBA b₁ (by simp) a₁ (by simp)
  have hb₁a₂ := hDisjBA b₁ (by simp) a₂ (by simp)
  have hb₂a₁ := hDisjBA b₂ (by simp) a₁ (by simp)
  have hb₂a₂ := hDisjBA b₂ (by simp) a₂ (by simp)
  rcases hpp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hqq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hCont S₂ D₂ v p q p' q' hvW ha₁W hb₁W ha₂W hb₂W hva₁ hvb₁ hb₁a₁.symm hva₂.symm
      ha₁₂.symm hb₁a₂.symm hvb₂.symm hb₂a₁ hb₁₂.symm hS₀₂ hD₀₂ hadj_vp' hadj_vq hNew
  · exact hCont S₂ D₂ v p q p' q' hvW ha₁W hb₂W ha₂W hb₁W hva₁ hvb₂ hb₂a₁.symm hva₂.symm
      ha₁₂.symm hb₂a₂.symm hvb₁.symm hb₁a₁ hb₁₂ hS₀₂ hD₀₂ hadj_vp' hadj_vq hNew
  · exact hCont S₂ D₂ v p q p' q' hvW ha₂W hb₁W ha₁W hb₂W hva₂ hvb₁ hb₁a₂.symm hva₁.symm
      ha₁₂ hb₁a₁.symm hvb₂.symm hb₂a₂ hb₁₂.symm hS₀₂ hD₀₂ hadj_vp' hadj_vq hNew
  · exact hCont S₂ D₂ v p q p' q' hvW ha₂W hb₂W ha₁W hb₁W hva₂ hvb₂ hb₂a₂.symm hva₁.symm
      ha₁₂ hb₂a₁.symm hvb₁.symm hb₁a₂ hb₁₂ hS₀₂ hD₀₂ hadj_vp' hadj_vq hNew

private lemma pickerWinsWithinFrom_complete_cherry {n k : ℕ}
    {S₅ D₅ : Finset (completeGraph (Fin n)).edgeSet}
    {T : Finset (Finset (Fin n))} {W T₁ W₂ : Finset (Fin n)}
    {v p q bad₁ bad₂ : Fin n}
    (hT₁Sub : T₁ ⊆ W) (hT₁Clique : (clientGraph S₅).IsNClique 3 T₁)
    (hvp : v ≠ p) (hvq : v ≠ q) (hpq : p ≠ q)
    (hadj_vp : (clientGraph S₅).Adj v p) (hadj_vq : (clientGraph S₅).Adj v q)
    (hW₂Card : 4 ≤ W₂.card)
    (hvW₂ : v ∉ W₂) (hpW₂ : p ∉ W₂) (hqW₂ : q ∉ W₂)
    (hPart : W \ T₁ = {v, p, q} ∪ W₂)
    (hUntW₂ : UntouchedOn S₅ D₅ W₂)
    (hUntV : ∀ z ∈ (W₂.erase bad₁).erase bad₂, ∀ h : v ≠ z, edge v z h ∉ S₅ ∪ D₅)
    (hUntP : ∀ z ∈ W₂, ∀ h : p ≠ z, edge p z h ∉ S₅ ∪ D₅)
    (hUntQ : ∀ z ∈ W₂, ∀ h : q ≠ z, edge q z h ∉ S₅ ∪ D₅)
    (hPF : PartialFactor S₅ T W)
    (hCont : ∀ (S' D' : Finset (completeGraph (Fin n)).edgeSet)
      (W' : Finset (Fin n)) (T' : Finset (Finset (Fin n))),
      W'.card = W₂.card → UntouchedOn S' D' W' → PartialFactor S' T' W' →
      PickerWinsWithinFrom 2 (triangleFactorFamily n) k S' D') :
    PickerWinsWithinFrom 2 (triangleFactorFamily n) (k + 2) S₅ D₅ := by
  let Z := (W₂.erase bad₁).erase bad₂
  have h1 : W₂.card - 1 ≤ (W₂.erase bad₁).card := Finset.pred_card_le_card_erase
  have h2 : (W₂.erase bad₁).card - 1 ≤ Z.card := Finset.pred_card_le_card_erase
  have hZCard : 2 ≤ Z.card := by omega
  obtain ⟨P, hPSub, hPCard⟩ := Finset.exists_subset_card_eq (s := Z) hZCard
  obtain ⟨z₁, z₂, hz₁₂, rfl⟩ := Finset.card_eq_two.mp hPCard
  have hz₁Z : z₁ ∈ Z := hPSub (Finset.mem_insert_self _ _)
  have hz₂Z : z₂ ∈ Z := hPSub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hz₁W₂ : z₁ ∈ W₂ := Finset.erase_subset _ _ (Finset.erase_subset _ _ hz₁Z)
  have hz₂W₂ : z₂ ∈ W₂ := Finset.erase_subset _ _ (Finset.erase_subset _ _ hz₂Z)
  have hvz₁ : v ≠ z₁ := fun h ↦ hvW₂ (h ▸ hz₁W₂)
  have hvz₂ : v ≠ z₂ := fun h ↦ hvW₂ (h ▸ hz₂W₂)
  refine pickerWinsWithinFrom_pair_adj hvz₁ hvz₂ hz₁₂
    (hUntV z₁ hz₁Z hvz₁) (hUntV z₂ hz₂Z hvz₂)
    fun S₆ D₆ z z' hzz' hS₅₆ _ hadj_vz hNew₆ ↦ ?_
  have hzW₂ : z ∈ W₂ := hzz'.elim (fun h ↦ h.1 ▸ hz₁W₂) (fun h ↦ h.1 ▸ hz₂W₂)
  have hz'W₂ : z' ∈ W₂ := hzz'.elim (fun h ↦ h.2 ▸ hz₂W₂) (fun h ↦ h.2 ▸ hz₁W₂)
  have hzp : z ≠ p := fun h ↦ hpW₂ (h ▸ hzW₂)
  have hzq : z ≠ q := fun h ↦ hqW₂ (h ▸ hzW₂)
  have hz'p : z' ≠ p := fun h ↦ hpW₂ (h ▸ hz'W₂)
  have hz'q : z' ≠ q := fun h ↦ hqW₂ (h ▸ hz'W₂)
  have he_zp : edge z p hzp ∉ S₆ ∪ D₆ := by
    intro hmem
    by_cases h5 : edge z p hzp ∈ S₅ ∪ D₅
    · rw [edge_symm] at h5
      exact hUntP z hzW₂ hzp.symm h5
    · rcases hNew₆ _ hmem h5 with hs | hs
      · exact edge_val_ne_of_right hs hvp.symm hzp.symm
      · exact edge_val_ne_of_right hs hvp.symm hz'p.symm
  have he_zq : edge z q hzq ∉ S₆ ∪ D₆ := by
    intro hmem
    by_cases h5 : edge z q hzq ∈ S₅ ∪ D₅
    · rw [edge_symm] at h5
      exact hUntQ z hzW₂ hzq.symm h5
    · rcases hNew₆ _ hmem h5 with hs | hs
      · exact edge_val_ne_of_right hs hvq.symm hzq.symm
      · exact edge_val_ne_of_right hs hvq.symm hz'q.symm
  refine pickerWinsWithinFrom_pair_adj hzp hzq hpq he_zp he_zq
    fun S₇ D₇ u u' huu' hS₆₇ _ hadj_zu hNew₇ ↦ ?_
  have hT₁Clique' : (clientGraph S₇).IsNClique 3 T₁ :=
    hT₁Clique.mono (clientGraph_mono (hS₅₆.trans hS₆₇))
  have hadj_vu : (clientGraph S₇).Adj v u := by
    have h57 := hS₅₆.trans hS₆₇
    rcases huu' with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact clientGraph_mono h57 hadj_vp
    · exact clientGraph_mono h57 hadj_vq
  have hT₂Clique : (clientGraph S₇).IsNClique 3 {v, u, z} := by
    rw [SimpleGraph.is3Clique_triple_iff]
    exact ⟨hadj_vu, clientGraph_mono hS₆₇ hadj_vz, hadj_zu.symm⟩
  let W' := insert u' (W₂.erase z)
  have hTriEq : ({v, p, q} : Finset (Fin n)) = {v, u, u'} := by
    ext a
    rcases huu' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [or_comm]
  have hvu : v ≠ u := huu'.elim (fun h ↦ h.1 ▸ hvp) (fun h ↦ h.1 ▸ hvq)
  have huu'_ne : u ≠ u' := huu'.elim (fun h ↦ h.1 ▸ h.2 ▸ hpq) (fun h ↦ h.1 ▸ h.2 ▸ hpq.symm)
  have hvu' : v ≠ u' := huu'.elim (fun h ↦ h.2 ▸ hvq) (fun h ↦ h.2 ▸ hvp)
  have huW₂ : u ∉ W₂ := huu'.elim (fun h ↦ h.1 ▸ hpW₂) (fun h ↦ h.1 ▸ hqW₂)
  have hu'W₂' : u' ∉ W₂ := huu'.elim (fun h ↦ h.2 ▸ hqW₂) (fun h ↦ h.2 ▸ hpW₂)
  have hzu : z ≠ u := fun h ↦ huW₂ (h ▸ hzW₂)
  have hT₂Sub : ({v, u, z} : Finset (Fin n)) ⊆ W \ T₁ := by
    rw [hPart, hTriEq]
    refine Finset.insert_subset (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      (Finset.insert_subset (Finset.mem_union_left _ (by simp))
        (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hzW₂)))
  have hW'Eq : (W \ T₁) \ {v, u, z} = W' := by
    rw [hPart, hTriEq]
    ext x
    simp only [W', Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_erase, not_or]
    constructor
    · rintro ⟨((rfl | rfl | rfl) | hxW₂), hxv, hxu, hxz⟩
      · exact absurd rfl hxv
      · exact absurd rfl hxu
      · exact Or.inl rfl
      · exact Or.inr ⟨hxz, hxW₂⟩
    · rintro (rfl | ⟨hxz, hxW₂⟩)
      · exact ⟨Or.inl (Or.inr (Or.inr rfl)), hvu'.symm, huu'_ne.symm,
          fun h ↦ hu'W₂' (h ▸ hzW₂)⟩
      · exact ⟨Or.inr hxW₂, fun h ↦ hvW₂ (h ▸ hxW₂), fun h ↦ huW₂ (h ▸ hxW₂), hxz⟩
  have hPF' : PartialFactor S₇ (insert {v, u, z} (insert T₁ T)) W' := by
    rw [← hW'Eq]
    exact partialFactor_insert
      (partialFactor_insert (partialFactor_mono (hS₅₆.trans hS₆₇) hPF) hT₁Sub hT₁Clique')
      hT₂Sub hT₂Clique
  have hu'W₂ : u' ∉ W₂.erase z := fun h ↦ hu'W₂' (Finset.erase_subset _ _ h)
  have hW'Card : W'.card = W₂.card := by
    rw [Finset.card_insert_of_notMem hu'W₂, Finset.card_erase_of_mem hzW₂]
    omega
  have hUntU' : ∀ y ∈ W₂.erase z, ∀ h : u' ≠ y, edge u' y h ∉ S₇ ∪ D₇ := by
    intro y hy huy hmem
    have hyW₂ : y ∈ W₂ := Finset.erase_subset _ _ hy
    have hyz : y ≠ z := (Finset.mem_erase.mp hy).1
    have hnot5 : edge u' y huy ∉ S₅ ∪ D₅ := by
      rcases huu' with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hUntQ y hyW₂ huy
      · exact hUntP y hyW₂ huy
    have hnot6 : edge u' y huy ∉ S₆ ∪ D₆ := by
      intro hmem6
      rcases hNew₆ _ hmem6 hnot5 with hs | hs
      · exact edge_val_ne_of_left hs hvu'.symm (fun h ↦ hu'W₂' (h ▸ hzW₂))
      · exact edge_val_ne_of_left hs hvu'.symm (fun h ↦ hu'W₂' (h ▸ hz'W₂))
    have hu'z : z ≠ u' := huu'.elim (fun h ↦ h.2 ▸ hzq) (fun h ↦ h.2 ▸ hzp)
    rcases hNew₇ _ hmem hnot6 with hs | hs <;>
      exact edge_val_ne_of_avoid_left hs hu'z hyz.symm
  have hUntW' : UntouchedOn S₇ D₇ W' := by
    intro x y hx hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact absurd rfl hxy
      · exact hUntU' y hy' hxy
    · rcases Finset.mem_insert.mp hy with rfl | hy'
      · intro hmem
        rw [edge_symm] at hmem
        exact hUntU' x hx' hxy.symm hmem
      · intro hmem
        have hxW₂ : x ∈ W₂ := Finset.erase_subset _ _ hx'
        have hyW₂ : y ∈ W₂ := Finset.erase_subset _ _ hy'
        have hxz : x ≠ z := (Finset.mem_erase.mp hx').1
        have hyz : y ≠ z := (Finset.mem_erase.mp hy').1
        have hnot5 : edge x y hxy ∉ S₅ ∪ D₅ := hUntW₂ hxW₂ hyW₂ hxy
        have hnot6 : edge x y hxy ∉ S₆ ∪ D₆ := by
          intro hmem6
          rcases hNew₆ _ hmem6 hnot5 with hs | hs <;>
            exact edge_val_ne_of_avoid_left hs
              (fun h ↦ hvW₂ (h ▸ hxW₂)) (fun h ↦ hvW₂ (h ▸ hyW₂))
        rcases hNew₇ _ hmem hnot6 with hs | hs <;>
          exact edge_val_ne_of_avoid_left hs hxz.symm hyz.symm
  exact hCont S₇ D₇ W' (insert {v, u, z} (insert T₁ T)) hW'Card hUntW' hPF'

private lemma pickerWinsWithinFrom_seven_step {n k : ℕ}
    {S D : Finset (completeGraph (Fin n)).edgeSet}
    {T : Finset (Finset (Fin n))} {W : Finset (Fin n)}
    (hWCard : 10 ≤ W.card) (hUnt : UntouchedOn S D W) (hPF : PartialFactor S T W)
    (hCont : ∀ (S' D' : Finset (completeGraph (Fin n)).edgeSet)
      (W' : Finset (Fin n)) (T' : Finset (Finset (Fin n))),
      W'.card = W.card - 6 → UntouchedOn S' D' W' → PartialFactor S' T' W' →
      PickerWinsWithinFrom 2 (triangleFactorFamily n) k S' D') :
    PickerWinsWithinFrom 2 (triangleFactorFamily n) (k + 7) S D := by
  have hSeven : k + 7 = (k + 2) + 1 + 2 + 2 := by omega
  rw [hSeven]
  refine pickerWinsWithinFrom_cherry (by omega : 5 ≤ W.card) hUnt
    fun S₂ D₂ v₁ p₁ q₁ p₁' q₁' hv₁W hp₁W hq₁W _ _ hv₁p₁ hv₁q₁ hp₁q₁
      hp₁'v₁ hp₁'p₁ hp₁'q₁ hq₁'v₁ hq₁'p₁ hq₁'q₁ hS₀₂ _ hadj_v₁p₁ hadj_v₁q₁ hNew₂ ↦ ?_
  let W₁ := ((W.erase v₁).erase p₁).erase q₁
  have hW₁Eq : W \ {v₁, p₁, q₁} = W₁ := sdiff_triple_eq_erase W v₁ p₁ q₁
  have hW₁Sub : W₁ ⊆ W := hW₁Eq ▸ Finset.sdiff_subset
  have hT₁Sub₁ : ({v₁, p₁, q₁} : Finset (Fin n)) ⊆ W :=
    Finset.insert_subset hv₁W (Finset.insert_subset hp₁W (Finset.singleton_subset_iff.mpr hq₁W))
  have hW₁Card : W₁.card = W.card - 3 := by
    have hC3 : ({v₁, p₁, q₁} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hv₁p₁, hv₁q₁]), Finset.card_pair hp₁q₁]
    rw [← hW₁Eq, Finset.card_sdiff_of_subset hT₁Sub₁, hC3]
  have hv₁W₁ : v₁ ∉ W₁ := fun h ↦ by simp [← hW₁Eq] at h
  have hp₁W₁ : p₁ ∉ W₁ := fun h ↦ by simp [← hW₁Eq] at h
  have hq₁W₁ : q₁ ∉ W₁ := fun h ↦ by simp [← hW₁Eq] at h
  have hUnt₁ : UntouchedOn S₂ D₂ W₁ := by
    intro x y hx hy hxy hmem
    have h0 : edge x y hxy ∉ S ∪ D := hUnt (hW₁Sub hx) (hW₁Sub hy) hxy
    rcases hNew₂ _ hmem h0 with hs | hs | hs | hs <;>
      exact edge_val_ne_of_avoid_left hs (fun h ↦ hv₁W₁ (h ▸ hx)) (fun h ↦ hv₁W₁ (h ▸ hy))
  refine pickerWinsWithinFrom_cherry (by omega : 5 ≤ W₁.card) hUnt₁
    fun S₄ D₄ v₂ p₂ q₂ p₂' q₂' hv₂W₁ hp₂W₁ hq₂W₁ hp₂'W₁ hq₂'W₁ hv₂p₂ hv₂q₂ hp₂q₂
      hp₂'v₂ hp₂'p₂ hp₂'q₂ hq₂'v₂ hq₂'p₂ hq₂'q₂ hS₂₄ _ hadj_v₂p₂ hadj_v₂q₂ hNew₄ ↦ ?_
  let W₂ := ((W₁.erase v₂).erase p₂).erase q₂
  have hW₂Eq : W₁ \ {v₂, p₂, q₂} = W₂ := sdiff_triple_eq_erase W₁ v₂ p₂ q₂
  have hW₂Sub₁ : W₂ ⊆ W₁ := hW₂Eq ▸ Finset.sdiff_subset
  have hW₂Sub : W₂ ⊆ W := hW₂Sub₁.trans hW₁Sub
  have hT₁Sub₂ : ({v₂, p₂, q₂} : Finset (Fin n)) ⊆ W \ {v₁, p₁, q₁} :=
    hW₁Eq ▸ Finset.insert_subset hv₂W₁
      (Finset.insert_subset hp₂W₁ (Finset.singleton_subset_iff.mpr hq₂W₁))
  have hW₂Card : W₂.card = W.card - 6 := by
    have hC3 : ({v₂, p₂, q₂} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hv₂p₂, hv₂q₂]), Finset.card_pair hp₂q₂]
    rw [← hW₂Eq, Finset.card_sdiff_of_subset (hW₁Eq ▸ hT₁Sub₂), hC3, hW₁Card]
    omega
  have hv₂W₂ : v₂ ∉ W₂ := fun h ↦ by simp [← hW₂Eq] at h
  have hp₂W₂ : p₂ ∉ W₂ := fun h ↦ by simp [← hW₂Eq] at h
  have hq₂W₂ : q₂ ∉ W₂ := fun h ↦ by simp [← hW₂Eq] at h
  have hv₁W₂ : v₁ ∉ W₂ := fun h ↦ hv₁W₁ (hW₂Sub₁ h)
  have hp₁W₂ : p₁ ∉ W₂ := fun h ↦ hp₁W₁ (hW₂Sub₁ h)
  have hq₁W₂ : q₁ ∉ W₂ := fun h ↦ hq₁W₁ (hW₂Sub₁ h)
  have hDisj₁₂ : ∀ x ∈ ({v₁, p₁, q₁} : Finset (Fin n)), ∀ y ∈ W₁, x ≠ y := by
    intro x hx y hy hxy
    subst hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> contradiction
  have hp₁v₂ : p₁ ≠ v₂ := hDisj₁₂ p₁ (by simp) v₂ hv₂W₁
  have hp₁p₂ : p₁ ≠ p₂ := hDisj₁₂ p₁ (by simp) p₂ hp₂W₁
  have hp₁q₂ : p₁ ≠ q₂ := hDisj₁₂ p₁ (by simp) q₂ hq₂W₁
  have hp₁p₂' : p₁ ≠ p₂' := hDisj₁₂ p₁ (by simp) p₂' hp₂'W₁
  have hp₁q₂' : p₁ ≠ q₂' := hDisj₁₂ p₁ (by simp) q₂' hq₂'W₁
  have hUntW₂_4 : UntouchedOn S₄ D₄ W₂ := by
    intro x y hx hy hxy hmem
    have h2 : edge x y hxy ∉ S₂ ∪ D₂ := hUnt₁ (hW₂Sub₁ hx) (hW₂Sub₁ hy) hxy
    rcases hNew₄ _ hmem h2 with hs | hs | hs | hs <;>
      exact edge_val_ne_of_avoid_left hs (fun h ↦ hv₂W₂ (h ▸ hx)) (fun h ↦ hv₂W₂ (h ▸ hy))
  have he_p₁q₁ : edge p₁ q₁ hp₁q₁ ∉ S₄ ∪ D₄ := by
    intro hmem
    have hnot0 : edge p₁ q₁ hp₁q₁ ∉ S ∪ D := hUnt hp₁W hq₁W hp₁q₁
    have hnot2 : edge p₁ q₁ hp₁q₁ ∉ S₂ ∪ D₂ := by
      intro hmem2
      rcases hNew₂ _ hmem2 hnot0 with hs | hs | hs | hs <;>
        exact edge_val_ne_of_avoid_left hs hv₁p₁ hv₁q₁
    rcases hNew₄ _ hmem hnot2 with hs | hs | hs | hs
    · exact edge_val_ne_of_left hs hp₁v₂ hp₁p₂
    · exact edge_val_ne_of_left hs hp₁v₂ hp₁p₂'
    · exact edge_val_ne_of_left hs hp₁v₂ hp₁q₂
    · exact edge_val_ne_of_left hs hp₁v₂ hp₁q₂'
  have he_p₂q₂ : edge p₂ q₂ hp₂q₂ ∉ S₄ ∪ D₄ := by
    intro hmem
    have hnot2 : edge p₂ q₂ hp₂q₂ ∉ S₂ ∪ D₂ := hUnt₁ hp₂W₁ hq₂W₁ hp₂q₂
    rcases hNew₄ _ hmem hnot2 with hs | hs | hs | hs <;>
      exact edge_val_ne_of_avoid_left hs hv₂p₂ hv₂q₂
  have hUntFromW₁_4 : ∀ x ∈ W₁, ∀ z ∈ W₂, ∀ h : x ≠ z,
      (x = v₂ → z ≠ p₂' ∧ z ≠ q₂') → x ≠ p₂' → x ≠ q₂' → edge x z h ∉ S₄ ∪ D₄ := by
    intro x hxW₁ z hzW₂ hxz hzx hxp₂' hxq₂' hmem4
    have hnot0 : edge x z hxz ∉ S ∪ D := hUnt (hW₁Sub hxW₁) (hW₂Sub hzW₂) hxz
    have hnot2 : edge x z hxz ∉ S₂ ∪ D₂ := by
      intro hmem2
      have hxv₁ : v₁ ≠ x := hDisj₁₂ v₁ (by simp) x hxW₁
      have hzv₁ : v₁ ≠ z := hDisj₁₂ v₁ (by simp) z (hW₂Sub₁ hzW₂)
      rcases hNew₂ _ hmem2 hnot0 with hs | hs | hs | hs <;>
        exact edge_val_ne_of_avoid_left hs hxv₁ hzv₁
    rcases hNew₄ _ hmem4 hnot2 with hs | hs | hs | hs
    · exact edge_val_ne_of_right hs (fun h ↦ hv₂W₂ (h ▸ hzW₂)) (fun h ↦ hp₂W₂ (h ▸ hzW₂))
    · by_cases hxv₂ : x = v₂
      · exact edge_val_ne_of_right hs (fun h ↦ hv₂W₂ (h ▸ hzW₂)) (hzx hxv₂).1
      · exact edge_val_ne_of_left hs hxv₂ hxp₂'
    · exact edge_val_ne_of_right hs (fun h ↦ hv₂W₂ (h ▸ hzW₂)) (fun h ↦ hq₂W₂ (h ▸ hzW₂))
    · by_cases hxv₂ : x = v₂
      · exact edge_val_ne_of_right hs (fun h ↦ hv₂W₂ (h ▸ hzW₂)) (hzx hxv₂).2
      · exact edge_val_ne_of_left hs hxv₂ hxq₂'
  have hUntFromC₁_4 : ∀ x ∈ ({v₁, p₁, q₁} : Finset (Fin n)), x ∈ W →
      x ≠ p₁' → x ≠ q₁' → ∀ z ∈ W₂, (x = v₁ → z ≠ p₁' ∧ z ≠ q₁') →
      ∀ h : x ≠ z, edge x z h ∉ S₄ ∪ D₄ := by
    intro x hx hxW hxp₁' hxq₁' z hzW₂ hzx hxz hmem4
    have hnot0 : edge x z hxz ∉ S ∪ D := hUnt hxW (hW₂Sub hzW₂) hxz
    have hnot2 : edge x z hxz ∉ S₂ ∪ D₂ := by
      intro hmem2
      rcases hNew₂ _ hmem2 hnot0 with hs | hs | hs | hs
      · exact edge_val_ne_of_right hs (fun h ↦ hv₁W₂ (h ▸ hzW₂)) (fun h ↦ hp₁W₂ (h ▸ hzW₂))
      · by_cases hxv₁ : x = v₁
        · exact edge_val_ne_of_right hs (fun h ↦ hv₁W₂ (h ▸ hzW₂)) (hzx hxv₁).1
        · exact edge_val_ne_of_left hs hxv₁ hxp₁'
      · exact edge_val_ne_of_right hs (fun h ↦ hv₁W₂ (h ▸ hzW₂)) (fun h ↦ hq₁W₂ (h ▸ hzW₂))
      · by_cases hxv₁ : x = v₁
        · exact edge_val_ne_of_right hs (fun h ↦ hv₁W₂ (h ▸ hzW₂)) (hzx hxv₁).2
        · exact edge_val_ne_of_left hs hxv₁ hxq₁'
    rcases hNew₄ _ hmem4 hnot2 with hs | hs | hs | hs
    · exact edge_val_ne_of_left hs (hDisj₁₂ x hx v₂ hv₂W₁) (hDisj₁₂ x hx p₂ hp₂W₁)
    · exact edge_val_ne_of_left hs (hDisj₁₂ x hx v₂ hv₂W₁) (hDisj₁₂ x hx p₂' hp₂'W₁)
    · exact edge_val_ne_of_left hs (hDisj₁₂ x hx v₂ hv₂W₁) (hDisj₁₂ x hx q₂ hq₂W₁)
    · exact edge_val_ne_of_left hs (hDisj₁₂ x hx v₂ hv₂W₁) (hDisj₁₂ x hx q₂' hq₂'W₁)
  have hNeEdges : edge p₁ q₁ hp₁q₁ ≠ edge p₂ q₂ hp₂q₂ :=
    edge_ne_of_sym2_ne hp₁q₁ hp₂q₂ (sym2_ne_of_left_ne hp₁p₂ hp₁q₂)
  have hPart₁ : W \ {v₁, p₁, q₁} = {v₂, p₂, q₂} ∪ W₂ := by
    rw [hW₁Eq, ← hW₂Eq]
    exact (Finset.union_sdiff_of_subset (hW₁Eq ▸ hT₁Sub₂)).symm
  have hPart₂ : W \ {v₂, p₂, q₂} = {v₁, p₁, q₁} ∪ W₂ := by
    rw [← hW₂Eq, ← hW₁Eq]
    exact sdiff_triple_swap hT₁Sub₁ hT₁Sub₂
  have hUnt5 : ∀ {e₁ e₂ : (completeGraph (Fin n)).edgeSet},
      (e₁.1 = s(p₁, q₁) ∧ e₂.1 = s(p₂, q₂)) ∨ (e₁.1 = s(p₂, q₂) ∧ e₂.1 = s(p₁, q₁)) →
      ∀ x z (hxz : x ≠ z), z ∈ W₂ → edge x z hxz ∉ S₄ ∪ D₄ →
        edge x z hxz ∉ insert e₁ S₄ ∪ insert e₂ D₄ := by
    intro e₁ e₂ hPair x z hxz hzW₂ hnot4
    rcases hPair with ⟨he₁, he₂⟩ | ⟨he₁, he₂⟩
    · exact notMem_insert_pair_of_right_ne hxz hnot4 he₁ he₂ (fun h ↦ hp₁W₂ (h ▸ hzW₂))
        (fun h ↦ hq₁W₂ (h ▸ hzW₂)) (fun h ↦ hp₂W₂ (h ▸ hzW₂)) (fun h ↦ hq₂W₂ (h ▸ hzW₂))
    · exact notMem_insert_pair_of_right_ne hxz hnot4 he₁ he₂ (fun h ↦ hp₂W₂ (h ▸ hzW₂))
        (fun h ↦ hq₂W₂ (h ▸ hzW₂)) (fun h ↦ hp₁W₂ (h ▸ hzW₂)) (fun h ↦ hq₁W₂ (h ▸ hzW₂))
  refine pickerWinsWithinFrom_pair (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he_p₁q₁⟩)
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he_p₂q₂⟩) hNeEdges ?_ ?_
  · let S₅ := insert (edge p₁ q₁ hp₁q₁) S₄
    have hT₁Clique : (clientGraph S₅).IsNClique 3 {v₁, p₁, q₁} := by
      rw [SimpleGraph.is3Clique_triple_iff]
      refine ⟨clientGraph_mono (hS₂₄.trans (Finset.subset_insert _ _)) hadj_v₁p₁,
        clientGraph_mono (hS₂₄.trans (Finset.subset_insert _ _)) hadj_v₁q₁,
        clientGraph_adj_of_mem hp₁q₁ (Finset.mem_insert_self _ _)⟩
    have hU5 := hUnt5 (Or.inl ⟨edge_val p₁ q₁ hp₁q₁, edge_val p₂ q₂ hp₂q₂⟩)
    refine pickerWinsWithinFrom_complete_cherry hT₁Sub₁ hT₁Clique hv₂p₂ hv₂q₂ hp₂q₂
      (clientGraph_mono (Finset.subset_insert _ _) hadj_v₂p₂)
      (clientGraph_mono (Finset.subset_insert _ _) hadj_v₂q₂)
      (by omega) hv₂W₂ hp₂W₂ hq₂W₂ hPart₁
      (fun x y hx hy hxy ↦ hU5 x y hxy hy (hUntW₂_4 hx hy hxy))
      (fun z hz hv₂z ↦ by
        have hzq₂' := (Finset.mem_erase.mp hz).1
        have hzp₂' := (Finset.mem_erase.mp (Finset.erase_subset _ _ hz)).1
        have hzW₂ := Finset.erase_subset _ _ (Finset.erase_subset _ _ hz)
        exact hU5 v₂ z hv₂z hzW₂ (hUntFromW₁_4 v₂ hv₂W₁ z hzW₂ hv₂z
          (fun _ ↦ ⟨hzp₂', hzq₂'⟩) hp₂'v₂.symm hq₂'v₂.symm))
      (fun z hz hp₂z ↦ hU5 p₂ z hp₂z hz (hUntFromW₁_4 p₂ hp₂W₁ z hz hp₂z
        (fun h ↦ absurd h hv₂p₂.symm) hp₂'p₂.symm hq₂'p₂.symm))
      (fun z hz hq₂z ↦ hU5 q₂ z hq₂z hz (hUntFromW₁_4 q₂ hq₂W₁ z hz hq₂z
        (fun h ↦ absurd h hv₂q₂.symm) hp₂'q₂.symm hq₂'q₂.symm))
      (partialFactor_mono ((hS₀₂.trans hS₂₄).trans (Finset.subset_insert _ _)) hPF)
      fun S' D' W' T' hW'Card hUnt' hPF' ↦ hCont S' D' W' T' (hW'Card.trans hW₂Card) hUnt' hPF'
  · let S₅ := insert (edge p₂ q₂ hp₂q₂) S₄
    have hT₁Clique : (clientGraph S₅).IsNClique 3 {v₂, p₂, q₂} := by
      rw [SimpleGraph.is3Clique_triple_iff]
      refine ⟨clientGraph_mono (Finset.subset_insert _ _) hadj_v₂p₂,
        clientGraph_mono (Finset.subset_insert _ _) hadj_v₂q₂,
        clientGraph_adj_of_mem hp₂q₂ (Finset.mem_insert_self _ _)⟩
    have hU5 := hUnt5 (Or.inr ⟨edge_val p₂ q₂ hp₂q₂, edge_val p₁ q₁ hp₁q₁⟩)
    refine pickerWinsWithinFrom_complete_cherry (hT₁Sub₂.trans Finset.sdiff_subset) hT₁Clique
      hv₁p₁ hv₁q₁ hp₁q₁
      (clientGraph_mono (hS₂₄.trans (Finset.subset_insert _ _)) hadj_v₁p₁)
      (clientGraph_mono (hS₂₄.trans (Finset.subset_insert _ _)) hadj_v₁q₁)
      (by omega) hv₁W₂ hp₁W₂ hq₁W₂ hPart₂
      (fun x y hx hy hxy ↦ hU5 x y hxy hy (hUntW₂_4 hx hy hxy))
      (fun z hz hv₁z ↦ by
        have hzq₁' := (Finset.mem_erase.mp hz).1
        have hzp₁' := (Finset.mem_erase.mp (Finset.erase_subset _ _ hz)).1
        have hzW₂ := Finset.erase_subset _ _ (Finset.erase_subset _ _ hz)
        exact hU5 v₁ z hv₁z hzW₂
          (hUntFromC₁_4 v₁ (by simp) hv₁W hp₁'v₁.symm hq₁'v₁.symm z hzW₂
            (fun _ ↦ ⟨hzp₁', hzq₁'⟩) hv₁z))
      (fun z hz hp₁z ↦ hU5 p₁ z hp₁z hz
        (hUntFromC₁_4 p₁ (by simp) hp₁W hp₁'p₁.symm hq₁'p₁.symm z hz
          (fun h ↦ absurd h hv₁p₁.symm) hp₁z))
      (fun z hz hq₁z ↦ hU5 q₁ z hq₁z hz
        (hUntFromC₁_4 q₁ (by simp) hq₁W hp₁'q₁.symm hq₁'q₁.symm z hz
          (fun h ↦ absurd h hv₁q₁.symm) hq₁z))
      (partialFactor_mono ((hS₀₂.trans hS₂₄).trans (Finset.subset_insert _ _)) hPF)
      fun S' D' W' T' hW'Card hUnt' hPF' ↦ hCont S' D' W' T' (hW'Card.trans hW₂Card) hUnt' hPF'


end StrategyHelpers

/-! ### 3. Finite Remainder Finish and Iteration -/

section FiniteRemainderFinish

private lemma card_completeGraph_edgeSet_div_two_le {m : ℕ} (hm : m ≤ 1524) :
    Fintype.card (completeGraph (Fin m)).edgeSet / 2 ≤ 1524 * 1524 := by
  classical
  have hEq : Fintype.card (completeGraph (Fin m)).edgeSet = m.choose 2 := by
    rw [SimpleGraph.card_edgeSet]
    exact (SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin m)).trans
      (by rw [Fintype.card_fin])
  rw [hEq, Nat.choose_two_right]
  have hLe1 : m * (m - 1) / 2 ≤ m * m :=
    (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left m (Nat.sub_le m 1))
  have hLe2 : m * m ≤ 1524 * 1524 := Nat.mul_le_mul hm hm
  exact (Nat.div_le_self _ 2).trans (hLe1.trans hLe2)

private lemma pickerWinsWithinFrom_map_embedding {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂]
    [DecidableEq X₁] [DecidableEq X₂] {b k : ℕ} {f : X₁ ↪ X₂}
    {ℱ₁ : Set (Finset X₁)} {ℱ₂ : Set (Finset X₂)}
    {S D : Finset X₂} (hfDisj : ∀ x : X₁, f x ∉ S ∪ D)
    (hWinℱ : ∀ S₁ : Finset X₁, S₁ ∈ ℱ₁ → S ∪ S₁.map f ∈ ℱ₂)
    {S₁ D₁ : Finset X₁} (hWin : PickerWinsWithinFrom b ℱ₁ k S₁ D₁) :
    PickerWinsWithinFrom b ℱ₂ k (S ∪ S₁.map f) (D ∪ D₁.map f) := by
  induction hWin with
  | done hb hS₁ => exact PickerWinsWithinFrom.done hb (hWinℱ _ hS₁)
  | @step k S₁ D₁ Q hb hSub hCard _ ih =>
    refine PickerWinsWithinFrom.step hb (Q := Q.map f) ?_ (Finset.card_map f ▸ hCard) ?_
    · intro y hy
      rw [Finset.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have hxSD := hSub hx
      rw [Finset.mem_sdiff, Finset.mem_union] at hxSD ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hmem
      simp only [Finset.mem_union, Finset.mem_map] at hmem
      rcases hmem with (hxS | ⟨x', hx', hEq⟩) | (hxD | ⟨x', hx', hEq⟩)
      · exact hfDisj x (Finset.mem_union_left D hxS)
      · exact hxSD.2 (Or.inl (f.injective hEq ▸ hx'))
      · exact hfDisj x (Finset.mem_union_right S hxD)
      · exact hxSD.2 (Or.inr (f.injective hEq ▸ hx'))
    · intro y hy
      rw [Finset.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have hS_eq : insert (f x) (S ∪ S₁.map f) = S ∪ (insert x S₁).map f := by
        rw [Finset.map_insert, Finset.union_insert]
      have hD_eq : (D ∪ D₁.map f) ∪ (Q.map f).erase (f x) = D ∪ (D₁ ∪ Q.erase x).map f := by
        have hEr : (Q.map f).erase (f x) = (Q.erase x).map f := by
          ext z
          simp only [Finset.mem_erase, Finset.mem_map]
          constructor
          · rintro ⟨hzfx, w, hw, rfl⟩
            exact ⟨w, ⟨fun h ↦ hzfx (congrArg f h), hw⟩, rfl⟩
          · rintro ⟨w, ⟨hwx, hw⟩, rfl⟩
            exact ⟨fun h ↦ hwx (f.injective h), w, hw, rfl⟩
        rw [hEr, Finset.union_assoc, ← Finset.map_union]
      rw [hS_eq, hD_eq]
      exact ih x hx

private lemma pickerWinsWithinFrom_finish_large_W {n : ℕ}
    {S D : Finset (completeGraph (Fin n)).edgeSet}
    {T : Finset (Finset (Fin n))} {W : Finset (Fin n)}
    (hWLow : 1521 ≤ W.card) (hWHigh : W.card ≤ 1524) (hDivW : 3 ∣ W.card)
    (hUnt : UntouchedOn S D W) (hPF : PartialFactor S T W) :
    PickerWinsWithinFrom 2 (triangleFactorFamily n) (1524 * 1524) S D := by
  let m := W.card
  have hWinM : PickerWins 2 (triangleFactorFamily m) :=
    pickerWins_triangleFactorFamily_of_large hWLow hDivW
  have hWinWithinM :
      PickerWinsWithinFrom 2 (triangleFactorFamily m)
        (Fintype.card (completeGraph (Fin m)).edgeSet / 2) ∅ ∅ :=
    (pickerWinsWithin_def 2 (triangleFactorFamily m) _).mp hWinM.pickerWinsWithin_card_div
  have hCardEq : Fintype.card (Fin m) = Fintype.card W := by simp [m]
  let eV : Fin m ≃ W := Fintype.equivOfCardEq hCardEq
  let ι : Fin m → Fin n := fun i ↦ (eV i).1
  have hInj : Function.Injective ι := fun i j hij ↦ eV.injective (Subtype.ext hij)
  have hSym2Inj : Function.Injective (Sym2.map ι) := by
    intro e₁ e₂ h
    induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ =>
    rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hInj h1, hInj h2]
    · rw [hInj h1, hInj h2, Sym2.eq_swap]
  let embE : (completeGraph (Fin m)).edgeSet ↪ (completeGraph (Fin n)).edgeSet :=
    ⟨fun e ↦ ⟨Sym2.map ι e.1, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with | _ i j =>
        simpa [Sym2.map_mk, Sym2.mk_isDiag_iff] using fun h ↦ he (hInj h)⟩,
      fun e₁ e₂ h ↦ Subtype.ext (hSym2Inj (congrArg Subtype.val h))⟩
  have hfDisj : ∀ e : (completeGraph (Fin m)).edgeSet, embE e ∉ S ∪ D := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ i j =>
    have hij : i ≠ j := by simpa [Sym2.mk_isDiag_iff] using he
    have hι : ι i ≠ ι j := fun h ↦ hij (hInj h)
    exact hUnt (eV i).2 (eV j).2 hι
  have hWinℱ : ∀ S₁ : Finset (completeGraph (Fin m)).edgeSet,
      S₁ ∈ triangleFactorFamily m → S ∪ S₁.map embE ∈ triangleFactorFamily n := by
    intro S₁ hS₁
    rw [mem_triangleFactorFamily_iff] at hS₁ ⊢
    obtain ⟨T_m, hT_m⟩ := hS₁
    rw [SimpleGraph.isTriangleFactor_iff_biUnion] at hT_m
    let T_W : Finset (Finset (Fin n)) := T_m.image (Finset.image ι)
    refine ⟨T ∪ T_W, (SimpleGraph.isTriangleFactor_iff_biUnion _ _).mpr ⟨?_, ?_, ?_⟩⟩
    · intro t ht
      rcases Finset.mem_union.mp ht with htT | htW
      · exact (hPF.1 t htT).mono (clientGraph_mono Finset.subset_union_left)
      · rw [Finset.mem_image] at htW
        obtain ⟨t₀, ht₀, rfl⟩ := htW
        have hCl := hT_m.1 t₀ ht₀
        refine ⟨?_, ?_⟩
        · intro u hu v hv huv
          rw [Finset.mem_coe, Finset.mem_image] at hu hv
          obtain ⟨i, hi, rfl⟩ := hu
          obtain ⟨j, hj, rfl⟩ := hv
          have hij : i ≠ j := fun h ↦ huv (congrArg ι h)
          have hadj : (clientGraph S₁).Adj i j := hCl.1 hi hj hij
          rw [clientGraph_adj] at hadj ⊢
          obtain ⟨e, he, hes⟩ := hadj
          refine ⟨embE e, Finset.mem_union_right S (Finset.mem_map.mpr ⟨e, he, rfl⟩), ?_⟩
          change Sym2.map ι e.1 = s(ι i, ι j)
          rw [hes, Sym2.map_mk]
        · rw [Finset.card_image_of_injective _ hInj, hCl.card_eq]
    · rw [Finset.coe_union]
      refine Set.PairwiseDisjoint.union hPF.2.1 ?_ ?_
      · intro s₁ hs₁ s₂ hs₂ hne
        rw [Finset.mem_coe, Finset.mem_image] at hs₁ hs₂
        obtain ⟨t₁, ht₁, rfl⟩ := hs₁
        obtain ⟨t₂, ht₂, rfl⟩ := hs₂
        have htne : t₁ ≠ t₂ := fun h ↦ hne (congrArg (Finset.image ι) h)
        have hDisj : Disjoint t₁ t₂ := hT_m.2.1 ht₁ ht₂ htne
        dsimp only [Function.onFun, id]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rw [Finset.mem_image] at hx₁ hx₂
        obtain ⟨i, hi, rfl⟩ := hx₁
        obtain ⟨j, hj, hij⟩ := hx₂
        exact Finset.disjoint_left.mp hDisj hi ((hInj hij) ▸ hj)
      · intro s hs t ht _
        have hsSub : s ⊆ Finset.univ \ W := by
          rw [← hPF.2.2]
          exact Finset.subset_biUnion_of_mem id hs
        rw [Finset.mem_coe, Finset.mem_image] at ht
        obtain ⟨t₀, _, rfl⟩ := ht
        dsimp only [Function.onFun, id]
        rw [Finset.disjoint_left]
        intro x hxs hxt
        rw [Finset.mem_image] at hxt
        obtain ⟨i, _, rfl⟩ := hxt
        exact (Finset.mem_sdiff.mp (hsSub hxs)).2 (eV i).2
    · rw [Finset.union_biUnion, hPF.2.2]
      have hTW_bi : T_W.biUnion id = W := by
        ext v
        simp only [T_W, Finset.mem_biUnion, id_eq, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨t₀, _, rfl⟩, hv⟩
          rw [Finset.mem_image] at hv
          obtain ⟨i, _, rfl⟩ := hv
          exact (eV i).2
        · intro hvW
          have hi : eV.symm ⟨v, hvW⟩ ∈ T_m.biUnion id := by
            rw [hT_m.2.2]
            exact Finset.mem_univ _
          rw [Finset.mem_biUnion] at hi
          obtain ⟨t₀, ht₀, hit₀⟩ := hi
          exact ⟨t₀.image ι, ⟨t₀, ht₀, rfl⟩, Finset.mem_image.mpr
            ⟨_, hit₀, congrArg Subtype.val (eV.apply_symm_apply _)⟩⟩
      rw [hTW_bi, Finset.sdiff_union_self_eq_union, Finset.union_eq_left]
      exact Finset.subset_univ W
  have hPush := pickerWinsWithinFrom_map_embedding hfDisj hWinℱ hWinWithinM
  have hEmptyS : S ∪ (∅ : Finset (completeGraph (Fin m)).edgeSet).map embE = S := by simp
  have hEmptyD : D ∪ (∅ : Finset (completeGraph (Fin m)).edgeSet).map embE = D := by simp
  rw [hEmptyS, hEmptyD] at hPush
  exact hPush.mono_rounds (card_completeGraph_edgeSet_div_two_le hWHigh)

private lemma pickerWinsWithinFrom_iterate_seven {n : ℕ} (q : ℕ)
    {S D : Finset (completeGraph (Fin n)).edgeSet}
    {T : Finset (Finset (Fin n))} {W : Finset (Fin n)}
    (hWLow : 1521 + 6 * q ≤ W.card) (hWHigh : W.card ≤ 1524 + 6 * q)
    (hDivW : 3 ∣ W.card) (hUnt : UntouchedOn S D W) (hPF : PartialFactor S T W) :
    PickerWinsWithinFrom 2 (triangleFactorFamily n) (7 * q + 1524 * 1524) S D := by
  induction q generalizing S D T W with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add]
    exact pickerWinsWithinFrom_finish_large_W (by omega) (by omega) hDivW hUnt hPF
  | succ q ih =>
    have hRounds : 7 * (q + 1) + 1524 * 1524 = (7 * q + 1524 * 1524) + 7 := by omega
    rw [hRounds]
    refine pickerWinsWithinFrom_seven_step (by omega) hUnt hPF
      fun S' D' W' T' hW'Card hUnt' hPF' ↦ ?_
    obtain ⟨k, hk⟩ := hDivW
    exact ih (by omega) (by omega) ⟨k - 2, by omega⟩ hUnt' hPF'

end FiniteRemainderFinish

/-! ### 4. Public Upper Bound, Theorem 1.1, and Conjecture Verification -/

section PublicTheorems

/-- Waiter's linear-plus-constant upper bound on the duration of the unbiased triangle-factor
game on `K_n`: whenever Waiter wins on `K_n`, Waiter forces a triangle factor in at most
`7 * n / 6 + 1524 * 1524` rounds. -/
theorem waiterClientMinRounds_triangleFactorFamily_le_add {n : ℕ}
    (hWin : PickerWins 2 (triangleFactorFamily n)) :
    waiterClientMinRounds 1 (triangleFactorFamily n) ≤ 7 * n / 6 + 1524 * 1524 := by
  classical
  rw [waiterClientMinRounds_eq_pickerMinRounds]
  have hEq2 : (1 + 1 : ℕ) = 2 := rfl
  rw [hEq2]
  by_cases hn : n < 1521
  · have hDivCard : pickerMinRounds 2 (triangleFactorFamily n) ≤
        Fintype.card (completeGraph (Fin n)).edgeSet / 2 :=
      pickerMinRounds_le_div_card hWin
    have hCardBound := card_completeGraph_edgeSet_div_two_le (m := n) (by omega)
    omega
  · have hDiv : 3 ∣ n := pickerWins_triangleFactorFamily_three_dvd hWin
    let q := (n - 1521) / 6
    have hqMod : n - 1521 = 6 * q + (n - 1521) % 6 := (Nat.div_add_mod (n - 1521) 6).symm
    have hr : (n - 1521) % 6 < 6 := Nat.mod_lt _ (by omega)
    have hMod3 : (n - 1521) % 6 = 0 ∨ (n - 1521) % 6 = 3 := by
      obtain ⟨k, hk⟩ := hDiv; omega
    have hCardUniv : (Finset.univ : Finset (Fin n)).card = n := by simp
    have hUnt₀ : UntouchedOn (∅ : Finset (completeGraph (Fin n)).edgeSet) ∅ Finset.univ :=
      fun _ _ _ _ _ h ↦ absurd h (by simp)
    have hPF₀ : PartialFactor (∅ : Finset (completeGraph (Fin n)).edgeSet) ∅ Finset.univ :=
      ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), by simp, by simp⟩
    have hStrat := pickerWinsWithinFrom_iterate_seven q (by rw [hCardUniv]; omega)
      (by rw [hCardUniv]; omega) (by simpa [hCardUniv] using hDiv) hUnt₀ hPF₀
    have hMin := pickerMinRounds_le_of_pickerWinsWithin
      ((pickerWinsWithin_def 2 (triangleFactorFamily n) _).mpr hStrat)
    have hqBound : 7 * q ≤ 7 * n / 6 :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    omega

private lemma real_waiterClientMinRounds_triangleFactorFamily_le_add {n : ℕ}
    (hWin : PickerWins 2 (triangleFactorFamily n)) :
    (waiterClientMinRounds 1 (triangleFactorFamily n) : ℝ) ≤
      (7 : ℝ) / 6 * (n : ℝ) + ((1524 * 1524 : ℕ) : ℝ) := by
  have hCastUpper : (waiterClientMinRounds 1 (triangleFactorFamily n) : ℝ) ≤
      ((7 * n / 6 : ℕ) : ℝ) + ((1524 * 1524 : ℕ) : ℝ) := by
    exact_mod_cast waiterClientMinRounds_triangleFactorFamily_le_add hWin
  have hMul : (6 : ℝ) * ((7 * n / 6 : ℕ) : ℝ) ≤ ((7 * n : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_div_le (7 * n) 6
  push_cast at hMul
  linarith

/-- **Theorem 1.1**: for every `ε > 0`, for all sufficiently large `n`
divisible by `3`, Waiter wins the unbiased triangle-factor game on `K_n` and the optimal round
count satisfies
`(13 / 12 : ℝ) * n ≤ waiterClientMinRounds 1 (triangleFactorFamily n) ≤ ((7 / 6 : ℝ) + ε) * n`. -/
theorem clemens_triangleFactorFamily_bounds :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, 3 ∣ n →
      PickerWins 2 (triangleFactorFamily n) ∧
        (13 : ℝ) / 12 * (n : ℝ) ≤ (waiterClientMinRounds 1 (triangleFactorFamily n) : ℝ) ∧
        (waiterClientMinRounds 1 (triangleFactorFamily n) : ℝ) ≤ ((7 : ℝ) / 6 + ε) * (n : ℝ) := by
  intro ε hε
  let C : ℝ := ((1524 * 1524 : ℕ) : ℝ)
  obtain ⟨M, hM⟩ := exists_nat_gt (C / ε)
  refine ⟨max 1521 M, fun n hn hDiv ↦ ?_⟩
  have hWin := pickerWins_triangleFactorFamily_of_large (le_trans (le_max_left 1521 M) hn) hDiv
  have hLower76 := real_le_waiterClientMinRounds_triangleFactorFamily hWin
  have hLower : (13 : ℝ) / 12 * (n : ℝ) ≤
      (waiterClientMinRounds 1 (triangleFactorFamily n) : ℝ) := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hUpperAdd := real_waiterClientMinRounds_triangleFactorFamily_le_add hWin
  have hCLe : C ≤ ε * (n : ℝ) := by
    have hMn : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right 1521 M) hn
    exact (div_lt_iff₀' hε).mp (lt_of_lt_of_le hM hMn) |>.le
  refine ⟨hWin, hLower, ?_⟩
  dsimp only [C] at hCLe
  calc (waiterClientMinRounds 1 (triangleFactorFamily n) : ℝ)
      ≤ (7 : ℝ) / 6 * (n : ℝ) + ((1524 * 1524 : ℕ) : ℝ) := hUpperAdd
    _ ≤ (7 : ℝ) / 6 * (n : ℝ) + ε * (n : ℝ) := add_le_add le_rfl hCLe
    _ = ((7 : ℝ) / 6 + ε) * (n : ℝ) := (add_mul _ _ _).symm

/-- Stronger `O(1)` asymptotic form: along multiples of `3`,
`waiterClientMinRounds 1 (triangleFactorFamily n) - (7 / 6 : ℝ) * n = O(1)`. -/
theorem isBigO_waiterClientMinRounds_sub_seven_sixths :
    (fun n : ℕ ↦ (waiterClientMinRounds 1 (triangleFactorFamily n) : ℝ) - (7 : ℝ) / 6 * (n : ℝ))
      =O[Filter.atTop ⊓ Filter.principal {n : ℕ | 3 ∣ n}] (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound ((1524 * 1524 : ℕ) : ℝ) ?_
  rw [Filter.eventually_inf_principal, Filter.eventually_atTop]
  refine ⟨1521, fun n hn hDiv ↦ ?_⟩
  have hWin := pickerWins_triangleFactorFamily_of_large hn hDiv
  have hLower := real_le_waiterClientMinRounds_triangleFactorFamily hWin
  have hUpperAdd := real_waiterClientMinRounds_triangleFactorFamily_le_add hWin
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hLower),
    abs_of_pos one_pos, mul_one]
  linarith

/-- **Verified conjecture (`\tau_{WC} = \frac{7}{6} n + o(n)`)**: along multiples of `3`,
`waiterClientMinRounds 1 (triangleFactorFamily n) - (7 / 6 : ℝ) * n = o(n)`. -/
theorem isLittleO_waiterClientMinRounds_sub_seven_sixths :
    (fun n : ℕ ↦ (waiterClientMinRounds 1 (triangleFactorFamily n) : ℝ) - (7 : ℝ) / 6 * (n : ℝ))
      =o[Filter.atTop ⊓ Filter.principal {n : ℕ | 3 ∣ n}] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N₀, hBounds⟩ := clemens_triangleFactorFamily_bounds c hc
  rw [Filter.eventually_inf_principal, Filter.eventually_atTop]
  refine ⟨N₀, fun n hn hDiv ↦ ?_⟩
  obtain ⟨hWin, _, hUpper⟩ := hBounds n hn hDiv
  have hLower := real_le_waiterClientMinRounds_triangleFactorFamily hWin
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hLower),
    abs_of_nonneg (Nat.cast_nonneg n)]
  linarith

end PublicTheorems

end Papers.arxiv_2103_00066
