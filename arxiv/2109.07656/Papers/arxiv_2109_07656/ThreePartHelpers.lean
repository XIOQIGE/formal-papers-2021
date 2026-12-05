module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng-Li Zhang, Lihua Feng, Weijun Liu,
   Xiao-Dong Zhang, "The Q-index and connectivity of graphs", arXiv:2109.07656 (v1),
   https://arxiv.org/abs/2109.07656. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_07656.HamiltonianFamilies

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-Part Clique-Deletion Helpers for `arXiv:2109.07656`

This module provides shared three-part embedding and edge-deletion helpers on `A ⊕ (B ⊕ C)` for
the extremal non-Hamiltonian graphs $M_k(n)$ and $L_k(n)$ used across `IntroAdjacencyHamilton`,
`IntroSignlessHamiltonMk`, and `IntroSignlessHamiltonLk` in the formalization of Zhang, Feng, Liu,
and Zhang ("The $Q$-index and connectivity of graphs", `arXiv:2109.07656v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2109_07656

open SimpleGraph Finset

/-! ### Three-part clique-deletion helpers -/

section SharedHelpers

/-- Canonical embedding of the left two summands `A ⊕ B` into `A ⊕ (B ⊕ C)`. -/
@[expose] def threePartLeftEmb {A B C : Type*} : A ⊕ B ↪ A ⊕ (B ⊕ C) where
  toFun
    | .inl a => .inl a
    | .inr b => .inr (.inl b)
  inj' := by
    rintro (a₁ | b₁) (a₂ | b₂) h
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · nomatch h
    · nomatch h
    · exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj h))

/-- Definitional expansion of `threePartLeftEmb` as a function on `A ⊕ B`. -/
theorem threePartLeftEmb_def {A B C : Type*} :
    (threePartLeftEmb (A := A) (B := B) (C := C) : A ⊕ B → A ⊕ (B ⊕ C)) =
      fun x ↦ match x with
        | .inl a => .inl a
        | .inr b => .inr (.inl b) := by
  rfl

/-- Evaluation of `threePartLeftEmb` on a left summand `.inl a`. -/
@[simp]
theorem threePartLeftEmb_inl {A B C : Type*} (a : A) :
    threePartLeftEmb (B := B) (C := C) (.inl a) = .inl a := by
  rfl

/-- Evaluation of `threePartLeftEmb` on a middle summand `.inr b`. -/
@[simp]
theorem threePartLeftEmb_inr {A B C : Type*} (b : B) :
    threePartLeftEmb (A := A) (C := C) (.inr b) = .inr (.inl b) := by
  rfl

/-- Decomposition of a finite sum over `A ⊕ (B ⊕ C)` into `A ⊕ B` and `C`. -/
theorem sum_threePart {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (f : A ⊕ (B ⊕ C) → ℝ) :
    (∑ v : A ⊕ (B ⊕ C), f v) =
      (∑ ab : A ⊕ B, f (threePartLeftEmb ab)) + ∑ c : C, f (.inr (.inr c)) := by
  simp only [Fintype.sum_sum_type, threePartLeftEmb_inl, threePartLeftEmb_inr, add_assoc]

/-- The left two parts `Fin k ⊕ Fin (n - 2 * k)` induce a clique in `graphMk k n`. -/
theorem graphMk_adj_leftEmb {k n : ℕ} (a b : Fin k ⊕ Fin (n - 2 * k)) :
    (graphMk k n).Adj (threePartLeftEmb a) (threePartLeftEmb b) ↔ a ≠ b := by
  rcases a with y₁ | z₁ <;> rcases b with y₂ | z₂ <;> simp

/-- The left two parts `Fin 1 ⊕ Fin (n - k - 1)` induce a clique in `graphLk k n`. -/
theorem graphLk_adj_leftEmb {k n : ℕ} (a b : Fin 1 ⊕ Fin (n - k - 1)) :
    (graphLk k n).Adj (threePartLeftEmb a) (threePartLeftEmb b) ↔ a ≠ b := by
  rcases a with y₁ | z₁ <;> rcases b with y₂ | z₂
  · simp [Subsingleton.elim y₁ y₂]
  · simp
  · simp
  · simp

/-- Arithmetic sandwich `k ^ 2 + 3 ≤ 4 * (k ^ 2 / 4 + 1) ≤ k ^ 2 + 4` for every `k : ℕ`. -/
theorem four_mul_div_four_add_one_bounds (k : ℕ) :
    k ^ 2 + 3 ≤ 4 * (k ^ 2 / 4 + 1) ∧ 4 * (k ^ 2 / 4 + 1) ≤ k ^ 2 + 4 := by
  refine ⟨?_, by omega⟩
  rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have : (r + r) ^ 2 = 4 * (r * r) := by ring
    omega
  · have : (2 * r + 1) ^ 2 = 4 * (r * r + r) + 1 := by ring
    omega

/-- Real shift `k = u + 2` and `n = (u + 2)^4 + (u + 2)^3 + 4*(u + 2)^2 + (u + 2) + 6 + dn`
with `0 ≤ u` and `0 ≤ dn` when `2 ≤ k` and `k ^ 4 + k ^ 3 + 4 * k ^ 2 + k + 6 ≤ n`. -/
theorem exists_shift_deg4 {k n : ℕ} (hk : 2 ≤ k) (hn : k ^ 4 + k ^ 3 + 4 * k ^ 2 + k + 6 ≤ n) :
    ∃ u dn : ℝ, 0 ≤ u ∧ 0 ≤ dn ∧ (k : ℝ) = u + 2 ∧
      (n : ℝ) = (u + 2) ^ 4 + (u + 2) ^ 3 + 4 * (u + 2) ^ 2 + (u + 2) + 6 + dn := by
  refine ⟨(k : ℝ) - 2, (n : ℝ) - ((k : ℝ) ^ 4 + (k : ℝ) ^ 3 + 4 * (k : ℝ) ^ 2 + (k : ℝ) + 6),
    ?_, ?_, by ring, by ring⟩
  · have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  · have : ((k ^ 4 + k ^ 3 + 4 * k ^ 2 + k + 6 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast at this; linarith

/-- Lower bounds on vertex degree and neighbor-weight sum inside the clique `A ⊕ B` after
deleting a finite edge set `E₀` from a three-part graph `M`. -/
theorem yz_degree_and_sum_lower_bound {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {M : SimpleGraph (A ⊕ (B ⊕ C))}
    (hclique : ∀ a b : A ⊕ B, a ≠ b → M.Adj (threePartLeftEmb a) (threePartLeftEmb b))
    (E₀ : Finset (Sym2 (A ⊕ (B ⊕ C))))
    [DecidableRel (M.deleteEdges (E₀ : Set (Sym2 (A ⊕ (B ⊕ C))))).Adj]
    {x : A ⊕ (B ⊕ C) → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx_le : ∀ v, x v ≤ 1) (a : A ⊕ B) :
    ((Fintype.card (A ⊕ B) : ℝ) - 1 - (E₀.card : ℝ) ≤
        ((M.deleteEdges (E₀ : Set (Sym2 (A ⊕ (B ⊕ C))))).degree (threePartLeftEmb a) : ℝ)) ∧
      ((∑ b : A ⊕ B, x (threePartLeftEmb b)) - x (threePartLeftEmb a) - (E₀.card : ℝ) ≤
        ∑ w ∈ (M.deleteEdges (E₀ : Set (Sym2 (A ⊕ (B ⊕ C))))).neighborFinset
          (threePartLeftEmb a), x w) := by
  classical
  let H := M.deleteEdges (E₀ : Set (Sym2 (A ⊕ (B ⊕ C))))
  let nonNbr : Finset (A ⊕ B) :=
    (Finset.univ.erase a).filter fun b ↦ s(threePartLeftEmb a, threePartLeftEmb b) ∈ E₀
  have hnon_card : nonNbr.card ≤ E₀.card := by
    refine Finset.card_le_card_of_injOn (fun b ↦ s(threePartLeftEmb a, threePartLeftEmb b))
      (fun b hb ↦ (mem_filter.mp hb).2) (fun b₁ hb₁ b₂ _ heq ↦ ?_)
    have hne₁ : b₁ ≠ a := ne_of_mem_erase (mem_filter.mp hb₁).1
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact threePartLeftEmb.injective h2
    · exact (hne₁ (threePartLeftEmb.injective h2)).elim
  let good : Finset (A ⊕ B) := (Finset.univ.erase a) \ nonNbr
  have hgood_sub : good.map threePartLeftEmb ⊆ H.neighborFinset (threePartLeftEmb a) := by
    intro w hw
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hw
    obtain ⟨hb_er, hb_not⟩ := mem_sdiff.mp hb
    have hne : a ≠ b := (ne_of_mem_erase hb_er).symm
    have hnotE : s(threePartLeftEmb a, threePartLeftEmb b) ∉ E₀ :=
      fun hm ↦ hb_not (mem_filter.mpr ⟨hb_er, hm⟩)
    rw [mem_neighborFinset]
    exact SimpleGraph.deleteEdges_adj.mpr ⟨hclique a b hne, hnotE⟩
  refine ⟨?_, ?_⟩
  · have hcard_le : good.card ≤ H.degree (threePartLeftEmb a) := by
      rw [← H.card_neighborFinset_eq_degree]
      simpa using card_le_card hgood_sub
    have hgood_ge : Fintype.card (A ⊕ B) - 1 - nonNbr.card ≤ good.card := by
      have hsub_n : nonNbr ⊆ Finset.univ.erase a := filter_subset _ _
      rw [card_sdiff_of_subset hsub_n, card_erase_of_mem (mem_univ a), card_univ]
    have h1 : (Fintype.card (A ⊕ B) : ℝ) - 1 - (nonNbr.card : ℝ) ≤ (good.card : ℝ) := by
      have hpos : 1 ≤ Fintype.card (A ⊕ B) := Fintype.card_pos_iff.mpr ⟨a⟩
      have hsub_n : nonNbr.card ≤ Fintype.card (A ⊕ B) - 1 := by
        simpa [card_erase_of_mem (mem_univ a)] using card_le_card (filter_subset _ (univ.erase a))
      have hcast : ((Fintype.card (A ⊕ B) - 1 - nonNbr.card : ℕ) : ℝ) ≤ (good.card : ℝ) := by
        exact_mod_cast hgood_ge
      rwa [Nat.cast_sub hsub_n, Nat.cast_sub hpos, Nat.cast_one] at hcast
    have h2 : (nonNbr.card : ℝ) ≤ (E₀.card : ℝ) := by exact_mod_cast hnon_card
    have h3 : (good.card : ℝ) ≤ (H.degree (threePartLeftEmb a) : ℝ) := by
      exact_mod_cast hcard_le
    linarith
  · have hsum_ge : ∑ b ∈ good, x (threePartLeftEmb b) ≤
        ∑ w ∈ H.neighborFinset (threePartLeftEmb a), x w := by
      simpa using sum_le_sum_of_subset_of_nonneg hgood_sub fun w _ _ ↦ hx_nn w
    have hsplit : (∑ b ∈ univ.erase a, x (threePartLeftEmb b)) =
        (∑ b ∈ good, x (threePartLeftEmb b)) + (∑ b ∈ nonNbr, x (threePartLeftEmb b)) := by
      rw [← sum_sdiff (show nonNbr ⊆ univ.erase a from filter_subset _ _)]
    have herase : (∑ b ∈ univ.erase a, x (threePartLeftEmb b)) =
        (∑ b : A ⊕ B, x (threePartLeftEmb b)) - x (threePartLeftEmb a) := by
      have := sum_erase_add univ (fun b ↦ x (threePartLeftEmb b)) (mem_univ a)
      linarith
    have hnon_sum : ∑ b ∈ nonNbr, x (threePartLeftEmb b) ≤ (E₀.card : ℝ) := by
      refine (sum_le_sum fun b _ ↦ hx_le _).trans ?_
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hnon_card
    linarith

/-- Lower bound `2 * |E₀| * (4 * xmin ^ 2)` on the ordered-pair quadratic sum over edges `E₀`
contained in the left two parts `A ⊕ B` whenever `x ≥ xmin ≥ 0` on `A ⊕ B`. -/
theorem two_mul_card_mul_four_sq_le_sum_deleted {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {M : SimpleGraph (A ⊕ (B ⊕ C))} {E₀ : Finset (Sym2 (A ⊕ (B ⊕ C)))}
    (hE₀_edges : ∀ e ∈ E₀, e ∈ M.edgeSet ∧ ∀ c : C, .inr (.inr c) ∉ e)
    {x : A ⊕ (B ⊕ C) → ℝ} {xmin : ℝ} (hxmin_nn : 0 ≤ xmin)
    (hxmin_le : ∀ a : A ⊕ B, xmin ≤ x (threePartLeftEmb a)) :
    2 * (E₀.card : ℝ) * (4 * xmin ^ 2) ≤
      ∑ i : A ⊕ (B ⊕ C), ∑ j : A ⊕ (B ⊕ C),
        if s(i, j) ∈ E₀ then (x i + x j) ^ 2 else 0 := by
  let W := A ⊕ (B ⊕ C)
  let P : Finset (W × W) := (univ ×ˢ univ).filter fun p ↦ s(p.1, p.2) ∈ E₀
  have hsum_eq : (∑ i : W, ∑ j : W, if s(i, j) ∈ E₀ then (x i + x j) ^ 2 else 0) =
      ∑ p ∈ P, (x p.1 + x p.2) ^ 2 := by
    rw [sum_filter, sum_product]
  have hP_img : P.image (fun p ↦ s(p.1, p.2)) = E₀ := by
    ext e
    simp only [mem_image, P, mem_filter, mem_product, mem_univ, true_and, Prod.exists]
    refine ⟨fun ⟨u, v, hm, heq⟩ ↦ heq ▸ hm, fun he ↦ ?_⟩
    induction e using Sym2.ind with | _ u v => exact ⟨u, v, he, rfl⟩
  have hP_card : P.card = 2 * E₀.card := by
    rw [card_eq_sum_card_image (fun p : W × W ↦ s(p.1, p.2)), hP_img]
    have hfib : ∀ e ∈ E₀, (P.filter fun p ↦ s(p.1, p.2) = e).card = 2 := by
      intro e he
      induction e using Sym2.ind with | _ u v =>
      have huv : u ≠ v := M.ne_of_adj (hE₀_edges _ he).1
      have hset : (P.filter fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨w₁, w₂⟩
        simp only [P, mem_filter, mem_product, mem_univ, true_and, Sym2.eq_iff, mem_insert,
          mem_singleton, Prod.mk.injEq]
        refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ?_⟩
        have hm' : s(w₁, w₂) ∈ E₀ := by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact he
          · simpa [Sym2.eq_swap] using he
        exact ⟨hm', h⟩
      rw [hset, card_pair (fun h ↦ huv (Prod.mk.inj h).1)]
    rw [sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]
  have hterm_ge : ∀ p ∈ P, 4 * xmin ^ 2 ≤ (x p.1 + x p.2) ^ 2 := by
    rintro ⟨u, v⟩ hp
    have he : s(u, v) ∈ E₀ := (mem_filter.mp hp).2
    obtain ⟨_, hno⟩ := hE₀_edges _ he
    have hu : xmin ≤ x u := by
      rcases u with y | z | c
      · simpa using hxmin_le (.inl y)
      · simpa using hxmin_le (.inr z)
      · exact (hno c (Sym2.mem_mk_left _ _)).elim
    have hv : xmin ≤ x v := by
      rcases v with y | z | c
      · simpa using hxmin_le (.inl y)
      · simpa using hxmin_le (.inr z)
      · exact (hno c (Sym2.mem_mk_right _ _)).elim
    nlinarith
  rw [hsum_eq]
  refine (le_of_eq ?_).trans (sum_le_sum hterm_ge)
  simp only [sum_const, hP_card, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]

end SharedHelpers

end Papers.arxiv_2109_07656
