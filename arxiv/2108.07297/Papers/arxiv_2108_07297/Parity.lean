module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher, "K_4-free graphs have
   sparse halves", arXiv:2108.07297, https://arxiv.org/abs/2108.07297, DOI:
   https://doi.org/10.1112/blms.12782. Original paper copyright (c) 2022 Christian Reiher,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07297.Basic

/-!
# Parity Reduction via 2-Blow-Ups for Sparse-Halves Extremal Graphs

This module formalizes the `2`-blow-up construction `twoBlowup` and the parity
reduction showing that classifying even-order sparse-halves extremal graphs suffices to rule out
all odd-order sparse-halves extremal graphs and establish the sparse halves conjecture for all
finite graphs:

1. **Graph `2`-blow-up and API**: `twoBlowup` on `V × Bool`, with `twoBlowup_def`,
   `twoBlowup_adj`, `instDecidableRelTwoBlowupAdj`, clique-freeness preservation
   (`twoBlowup_cliqueFree`), and exact edge count (`twoBlowup_card_edgeFinset`).
2. **Extremality of the `2`-blow-up for odd-order graphs**: for any odd-order sparse-halves
   extremal graph `G`, `twoBlowup G` is also sparse-halves extremal
   (`IsSparseHalvesExtremal.twoBlowup_of_odd`).
3. **Odd-order impossibility and main parity reduction**: given a classification of even-order
   sparse-halves extremal graphs as tripartite Turán graphs of order divisible by `3`, no
   odd-order graph is sparse-halves extremal (`not_isSparseHalvesExtremal_of_odd`), and every
   finite graph in which every `⌊|V| / 2⌋`-subset induces at least `|V|² / 18` edges either
   contains a `K₄` or is a tripartite Turán graph of order divisible by `6`
   (`sparse_halves_main_of_even`).

## Main declarations

- `twoBlowup`, `twoBlowup_def`, `twoBlowup_adj`,
  `instDecidableRelTwoBlowupAdj`, `twoBlowup_cliqueFree`,
  `twoBlowup_card_edgeFinset`.
- `IsSparseHalvesExtremal.twoBlowup_of_odd`.
- `not_isSparseHalvesExtremal_of_odd`, `sparse_halves_main_of_even`.

## Source correspondence

Corresponds to `main.tex`:
- Subsection `\label{subsec:par}` (lines 282–304): `twoBlowup`,
  `twoBlowup_cliqueFree`, `IsSparseHalvesExtremal.twoBlowup_of_odd`.
- Reduction `\label{p:main}` → `\label{thm:main}` (lines 288–303):
  `not_isSparseHalvesExtremal_of_odd`, `sparse_halves_main_of_even`.

## Formalization Notes

None.
-/

@[expose] public section

open SimpleGraph Finset

namespace Papers.arxiv_2108_07297

/-! ### 1. Graph 2-Blow-Up Construction and API -/

section TwoBlowup

/-- The `2`-blow-up of a simple graph `G` on `V × Bool`: two vertices `(u, b)` and `(v, b')` are
adjacent if and only if `G.Adj u v`. -/
def twoBlowup {V : Type*} (G : SimpleGraph V) : SimpleGraph (V × Bool) where
  Adj p q := G.Adj p.1 q.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun p h ↦ G.loopless.irrefl p.1 h⟩

theorem twoBlowup_def {V : Type*} (G : SimpleGraph V) (p q : V × Bool) :
    (twoBlowup G).Adj p q ↔ G.Adj p.1 q.1 :=
  Iff.rfl

@[simp, grind =]
theorem twoBlowup_adj {V : Type*} {G : SimpleGraph V} {p q : V × Bool} :
    (twoBlowup G).Adj p q ↔ G.Adj p.1 q.1 :=
  Iff.rfl

/-- Decidability of adjacency in `twoBlowup G` inherited from `G`. -/
instance instDecidableRelTwoBlowupAdj {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (twoBlowup G).Adj :=
  fun p q ↦ inferInstanceAs (Decidable (G.Adj p.1 q.1))

/-- The `2`-blow-up preserves `k`-clique-freeness for every `k`. -/
theorem twoBlowup_cliqueFree {V : Type*} {G : SimpleGraph V} {k : ℕ} (hG : G.CliqueFree k) :
    (twoBlowup G).CliqueFree k := by
  classical
  intro s hs
  have hinj : Set.InjOn Prod.fst (s : Set (V × Bool)) := by
    intro p hp q hq hpq
    by_contra hne
    have hadj : G.Adj p.1 q.1 := (twoBlowup_adj.mp (hs.isClique hp hq hne))
    rw [hpq] at hadj
    exact G.loopless.irrefl q.1 hadj
  let t : Finset V := s.image Prod.fst
  have ht_card : t.card = k := by
    rw [Finset.card_image_of_injOn hinj, hs.card_eq]
  have ht_cl : G.IsClique (t : Set V) := by
    intro u hu v hv huv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    have hpq : p ≠ q := fun h ↦ huv (congrArg Prod.fst h)
    exact twoBlowup_adj.mp (hs.isClique hp hq hpq)
  exact hG t ⟨ht_cl, ht_card⟩

/-- The `2`-blow-up of a finite simple graph `G` has `4 * G.edgeFinset.card` edges. -/
theorem twoBlowup_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (twoBlowup G).edgeFinset.card = 4 * G.edgeFinset.card := by
  classical
  have hdeg : ∀ p : V × Bool, (twoBlowup G).degree p = 2 * G.degree p.1 := by
    intro p
    rw [← (twoBlowup G).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    have hnb : (twoBlowup G).neighborFinset p =
        G.neighborFinset p.1 ×ˢ (Finset.univ : Finset Bool) := by
      ext q
      simp [mem_neighborFinset, twoBlowup_adj]
    rw [hnb, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  have hhand := (twoBlowup G).sum_degrees_eq_twice_card_edges
  have hhandG := G.sum_degrees_eq_twice_card_edges
  have hsum : ∑ p : V × Bool, (twoBlowup G).degree p = 4 * ∑ v : V, G.degree v := by
    simp_rw [hdeg]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ v : V, ∑ _b : Bool, 2 * G.degree v = 4 * G.degree v := fun v ↦ by
      rw [Fintype.sum_bool]
      ring
    simp_rw [hinner, ← Finset.mul_sum]
  omega

end TwoBlowup

/-! ### 2. Extremality of the 2-Blow-Up for Odd-Order Graphs -/

section OddBlowupExtremal

private lemma twoBlowup_induce_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset (V × Bool)) :
    let A₂ : Finset V := Finset.univ.filter fun v ↦ (v, false) ∈ S ∧ (v, true) ∈ S
    let A₁ : Finset V := Finset.univ.filter fun v ↦
      ((v, false) ∈ S ∧ (v, true) ∉ S) ∨ ((v, false) ∉ S ∧ (v, true) ∈ S)
    Disjoint A₂ A₁ ∧
      2 * A₂.card + A₁.card = S.card ∧
      ((twoBlowup G).induce (S : Set (V × Bool))).edgeFinset.card =
        4 * (G.induce (A₂ : Set V)).edgeFinset.card +
          2 * G.cutEdgeCount A₂ A₁ +
          (G.induce (A₁ : Set V)).edgeFinset.card := by
  intro A₂ A₁
  let w : V → ℕ := fun v ↦ (if (v, false) ∈ S then 1 else 0) + (if (v, true) ∈ S then 1 else 0)
  have hw : ∀ v : V, w v = (if v ∈ A₂ then 2 else 0) + (if v ∈ A₁ then 1 else 0) := by
    intro v
    by_cases hf : (v, false) ∈ S <;> by_cases ht : (v, true) ∈ S <;>
      simp [w, A₂, A₁, hf, ht]
  have hdisj : Disjoint A₂ A₁ := by
    rw [Finset.disjoint_left]
    intro v hv2 hv1
    simp only [A₂, A₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv2 hv1
    rcases hv1 with ⟨_, hnt⟩ | ⟨hnf, _⟩
    · exact hnt hv2.2
    · exact hnf hv2.1
  have hcard : 2 * A₂.card + A₁.card = S.card := by
    have hS_sum : S.card = ∑ v : V, w v := by
      have h1 : S.card = ∑ p : V × Bool, if p ∈ S then 1 else 0 := by
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [h1, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Fintype.sum_bool, add_comm]
    rw [hS_sum]
    simp_rw [hw, Finset.sum_add_distrib]
    have h2 : (∑ v : V, if v ∈ A₂ then 2 else 0) = 2 * A₂.card := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, smul_eq_mul, mul_comm]
    have h1 : (∑ v : V, if v ∈ A₁ then 1 else 0) = A₁.card := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, smul_eq_mul, mul_one]
    rw [h2, h1]
  have hdeg_in : ∀ p : V × Bool,
      (twoBlowup G).degreeIn S p = 2 * G.degreeIn A₂ p.1 + G.degreeIn A₁ p.1 := by
    intro p
    rw [(twoBlowup G).degreeIn_def, (twoBlowup G).neighborFinsetIn_def, Finset.card_filter]
    have hrew : (∑ q ∈ S, if (twoBlowup G).Adj p q then 1 else 0) =
        ∑ q : V × Bool, if q ∈ S then (if G.Adj p.1 q.1 then 1 else 0) else 0 := by
      conv_rhs => rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rfl
    rw [hrew, Fintype.sum_prod_type]
    have hinner : ∀ u : V,
        (∑ b : Bool, if (u, b) ∈ S then (if G.Adj p.1 u then 1 else 0) else 0) =
          (if u ∈ A₂ ∧ G.Adj p.1 u then 2 else 0) + (if u ∈ A₁ ∧ G.Adj p.1 u then 1 else 0) := by
      intro u
      rw [Fintype.sum_bool]
      by_cases hadj : G.Adj p.1 u
      · have hwu := hw u
        simp only [w] at hwu
        simp only [hadj, ↓reduceIte, and_true]
        omega
      · simp [hadj]
    simp_rw [hinner, Finset.sum_add_distrib]
    have hA2 : (∑ u : V, if u ∈ A₂ ∧ G.Adj p.1 u then 2 else 0) = 2 * G.degreeIn A₂ p.1 := by
      rw [G.degreeIn_def, G.neighborFinsetIn_def, ← Finset.sum_filter, Finset.sum_const,
        smul_eq_mul, mul_comm]
      congr 2
      ext u
      simp
    have hA1 : (∑ u : V, if u ∈ A₁ ∧ G.Adj p.1 u then 1 else 0) = G.degreeIn A₁ p.1 := by
      rw [G.degreeIn_def, G.neighborFinsetIn_def, ← Finset.sum_filter, Finset.sum_const,
        smul_eq_mul, mul_one]
      congr 1
      ext u
      simp
    rw [hA2, hA1]
  have hhand := (twoBlowup G).sum_degreeIn_eq_two_mul_card_edgeFinset_induce S
  have hsum_deg :
      ∑ p ∈ S, (twoBlowup G).degreeIn S p =
        2 * (4 * (G.induce (A₂ : Set V)).edgeFinset.card +
          2 * G.cutEdgeCount A₂ A₁ +
          (G.induce (A₁ : Set V)).edgeFinset.card) := by
    have h1 : (∑ p ∈ S, (twoBlowup G).degreeIn S p) =
        ∑ p : V × Bool, if p ∈ S then (2 * G.degreeIn A₂ p.1 + G.degreeIn A₁ p.1) else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.sum_congr rfl fun p _ ↦ hdeg_in p
    rw [h1, Fintype.sum_prod_type]
    have h2 : ∀ v : V,
        (∑ b : Bool, if (v, b) ∈ S then (2 * G.degreeIn A₂ v + G.degreeIn A₁ v) else 0) =
          (if v ∈ A₂ then 2 * (2 * G.degreeIn A₂ v + G.degreeIn A₁ v) else 0) +
            (if v ∈ A₁ then (2 * G.degreeIn A₂ v + G.degreeIn A₁ v) else 0) := by
      intro v
      rw [Fintype.sum_bool]
      by_cases hf : (v, false) ∈ S <;> by_cases ht : (v, true) ∈ S <;>
        simp [A₂, A₁, hf, ht]; ring
    simp_rw [h2, Finset.sum_add_distrib]
    have hs2 :
        (∑ v : V, if v ∈ A₂ then 2 * (2 * G.degreeIn A₂ v + G.degreeIn A₁ v) else 0) =
          4 * (∑ v ∈ A₂, G.degreeIn A₂ v) + 2 * (∑ v ∈ A₂, G.degreeIn A₁ v) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hpt : ∀ v ∈ A₂, 2 * (2 * G.degreeIn A₂ v + G.degreeIn A₁ v) =
          4 * G.degreeIn A₂ v + 2 * G.degreeIn A₁ v := fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hs1 :
        (∑ v : V, if v ∈ A₁ then (2 * G.degreeIn A₂ v + G.degreeIn A₁ v) else 0) =
          2 * (∑ v ∈ A₁, G.degreeIn A₂ v) + (∑ v ∈ A₁, G.degreeIn A₁ v) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hs2, hs1,
      G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce A₂,
      G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce A₁,
      ← G.cutEdgeCount_eq_sum_degreeIn_left A₂ A₁,
      ← G.cutEdgeCount_eq_sum_degreeIn_right A₂ A₁]
    ring
  refine ⟨hdisj, hcard, ?_⟩
  omega

/-- For any odd-order sparse-halves extremal graph `G`, its `2`-blow-up `twoBlowup G` is also
sparse-halves extremal. -/
theorem IsSparseHalvesExtremal.twoBlowup_of_odd {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSparseHalvesExtremal G) (hodd : Odd (Fintype.card V)) :
    IsSparseHalvesExtremal (twoBlowup G) := by
  classical
  rw [isSparseHalvesExtremal_iff]
  refine ⟨twoBlowup_cliqueFree hG.cliqueFree, fun S hS ↦ ?_⟩
  set n : ℕ := Fintype.card V
  obtain ⟨k, hk⟩ := hodd
  have hcard_prod : Fintype.card (V × Bool) = 2 * n := by
    rw [Fintype.card_prod, Fintype.card_bool, mul_comm]
  have hS_card : S.card = n := by
    rw [hS, hcard_prod]
    omega
  have hdiv : n / 2 = k := by omega
  set A₂ : Finset V := Finset.univ.filter fun v ↦ (v, false) ∈ S ∧ (v, true) ∈ S
  set A₁ : Finset V := Finset.univ.filter fun v ↦
    ((v, false) ∈ S ∧ (v, true) ∉ S) ∨ ((v, false) ∉ S ∧ (v, true) ∈ S)
  obtain ⟨hdisj, hcard_eq, hedge_eq⟩ := twoBlowup_induce_decomp G S
  change Disjoint A₂ A₁ at hdisj
  change 2 * A₂.card + A₁.card = S.card at hcard_eq
  change ((twoBlowup G).induce (S : Set (V × Bool))).edgeFinset.card =
    4 * (G.induce (A₂ : Set V)).edgeFinset.card +
      2 * G.cutEdgeCount A₂ A₁ +
      (G.induce (A₁ : Set V)).edgeFinset.card at hedge_eq
  have hcard_n : 2 * A₂.card + A₁.card = 2 * k + 1 := by omega
  set m : ℕ := A₁.card / 2
  have hA₁_eq : A₁.card = 2 * m + 1 := by omega
  have hA₂_add_m : A₂.card + m = k := by omega
  have hgoal_lhs : (Fintype.card (V × Bool) : ℝ) ^ 2 / 18 = 4 * ((n : ℝ) ^ 2 / 18) := by
    have hprod_r : (Fintype.card (V × Bool) : ℝ) = 2 * (n : ℝ) := by exact_mod_cast hcard_prod
    rw [hprod_r]
    ring
  have hgoal_rhs :
      (((twoBlowup G).induce (S : Set (V × Bool))).edgeFinset.card : ℝ) =
        4 * ((G.induce (A₂ : Set V)).edgeFinset.card : ℝ) +
          2 * (G.cutEdgeCount A₂ A₁ : ℝ) +
          ((G.induce (A₁ : Set V)).edgeFinset.card : ℝ) := by
    exact_mod_cast hedge_eq
  rw [hgoal_lhs, hgoal_rhs]
  have heA₁_nn : (0 : ℝ) ≤ ((G.induce (A₁ : Set V)).edgeFinset.card : ℝ) := Nat.cast_nonneg _
  have hcut_nn : (0 : ℝ) ≤ (G.cutEdgeCount A₂ A₁ : ℝ) := Nat.cast_nonneg _
  have hW : ∀ W ∈ A₁.powersetCard m,
      (n : ℝ) ^ 2 / 18 ≤ ((G.induce ((A₂ ∪ W : Finset V) : Set V)).edgeFinset.card : ℝ) := by
    intro W hW
    obtain ⟨hWA₁, hWcard⟩ := Finset.mem_powersetCard.mp hW
    have hcard_AW : (A₂ ∪ W).card = n / 2 := by
      rw [Finset.card_union_of_disjoint (hdisj.mono_right hWA₁), hWcard, hdiv, hA₂_add_m]
    exact hG.card_edgeFinset_induce_ge hcard_AW
  rcases eq_or_ne m 0 with hm0 | hm_ne
  · have hA₂_half : A₂.card = n / 2 := by omega
    have hge := hG.card_edgeFinset_induce_ge hA₂_half
    linarith
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm_ne
    rcases eq_or_lt_of_le hm1 with hm_eq1 | hm2
    · have h1 := G.le_card_edgeFinset_induce_add_div_cut_of_forall_powersetCard_one hdisj
        (by omega : 1 ≤ A₁.card) (by simpa [← hm_eq1] using hW)
      have hA₁_r : (A₁.card : ℝ) = 3 := by exact_mod_cast (show A₁.card = 3 by omega)
      rw [hA₁_r] at h1
      linarith
    · have h2 := G.le_card_edgeFinset_induce_add_div_mul_cut_of_forall_powersetCard hdisj hm2
        (by omega : m ≤ A₁.card) hW
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hA₁_r : (A₁.card : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hA₁_eq
      rw [hA₁_r] at h2
      have hcoef1 : 4 * ((m : ℝ) / (2 * (m : ℝ) + 1)) ≤ 2 := by
        have hden : (0 : ℝ) < 2 * (m : ℝ) + 1 := by linarith
        rw [mul_div_assoc', div_le_iff₀ hden]
        linarith
      have hcoef2 :
          4 * ((m : ℝ) * ((m : ℝ) - 1) / ((2 * (m : ℝ) + 1) * ((2 * (m : ℝ) + 1) - 1))) ≤ 1 := by
        have hden : (0 : ℝ) < (2 * (m : ℝ) + 1) * ((2 * (m : ℝ) + 1) - 1) :=
          mul_pos (by linarith) (by linarith)
        rw [mul_div_assoc', div_le_iff₀ hden]
        nlinarith
      have hterm1 := mul_le_mul_of_nonneg_right hcoef1 hcut_nn
      have hterm2 := mul_le_mul_of_nonneg_right hcoef2 heA₁_nn
      linarith

end OddBlowupExtremal

/-! ### 3. Odd-Order Impossibility and Main Parity Reduction -/

section ParityReduction

private lemma card_filter_mod_three_eq (q r : ℕ) (hr : r < 3) :
    ((Finset.univ : Finset (Fin (6 * q))).filter fun v ↦ v.1 % 3 = r).card = 2 * q := by
  have hbij :
      ((Finset.univ : Finset (Fin (6 * q))).filter fun v ↦ v.1 % 3 = r).card =
        (Finset.univ : Finset (Fin (2 * q))).card := by
    refine Finset.card_bij (fun v _ ↦ ⟨v.1 / 3, by omega⟩) ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro v₁ hv₁ v₂ hv₂ hdiv
      have hm₁ : v₁.1 % 3 = r := (Finset.mem_filter.mp hv₁).2
      have hm₂ : v₂.1 % 3 = r := (Finset.mem_filter.mp hv₂).2
      have hval : v₁.1 / 3 = v₂.1 / 3 := congrArg Fin.val hdiv
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨3 * j.1 + r, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- **Odd-order impossibility from even-order classification.** Assuming every even-order
sparse-halves extremal graph on `Type u` has order divisible by `3` and is isomorphic to the
tripartite Turán graph, no odd-order graph on `Type u` is sparse-halves extremal. -/
theorem not_isSparseHalvesExtremal_of_odd.{u}
    (h_even : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      IsSparseHalvesExtremal H → Even (Fintype.card W) →
        3 ∣ Fintype.card W ∧ Nonempty (H ≃g turanGraph (Fintype.card W) 3))
    {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hodd : Odd (Fintype.card V)) :
    ¬ IsSparseHalvesExtremal G := by
  classical
  intro hG
  set n : ℕ := Fintype.card V
  have hH : IsSparseHalvesExtremal (twoBlowup G) := hG.twoBlowup_of_odd hodd
  have hcard_prod : Fintype.card (V × Bool) = 2 * n := by
    rw [Fintype.card_prod, Fintype.card_bool, mul_comm]
  have heven2 : Even (Fintype.card (V × Bool)) := ⟨n, by omega⟩
  obtain ⟨h3dvd, ⟨φ⟩⟩ := h_even (twoBlowup G) hH heven2
  have h3n : 3 ∣ n := by
    rw [hcard_prod] at h3dvd
    obtain ⟨t, ht⟩ := h3dvd
    exact ⟨t / 2, by omega⟩
  obtain ⟨q, hq⟩ := h3n
  have hq_odd : Odd q := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨q / 2, by omega⟩
  obtain ⟨r, hr⟩ := hq_odd
  have hN_eq : Fintype.card (V × Bool) = 6 * q := by omega
  have hsame_color : ∀ v : V, (φ (v, false)).1 % 3 = (φ (v, true)).1 % 3 := by
    intro v
    have hnot : ¬ (twoBlowup G).Adj (v, false) (v, true) := by
      rw [twoBlowup_adj]
      exact G.loopless.irrefl v
    have hnot' : ¬ (turanGraph (Fintype.card (V × Bool)) 3).Adj (φ (v, false)) (φ (v, true)) := by
      rwa [φ.map_rel_iff]
    rw [turanGraph_adj] at hnot'
    push Not at hnot'
    exact hnot'
  let c : V → ℕ := fun v ↦ (φ (v, false)).1 % 3
  have hc_eq : ∀ p : V × Bool, (φ p).1 % 3 = c p.1 := by
    rintro ⟨v, b⟩
    cases b with
    | false => rfl
    | true => exact (hsame_color v).symm
  have hadj_iff : ∀ u v : V, G.Adj u v ↔ c u ≠ c v := by
    intro u v
    have h1 : G.Adj u v ↔ (twoBlowup G).Adj (u, false) (v, false) := Iff.rfl
    rw [h1, ← φ.map_rel_iff, turanGraph_adj]
  let C (i : ℕ) : Finset V := Finset.univ.filter fun v ↦ c v = i
  have hC_card : ∀ i < 3, (C i).card = q := by
    intro i hi
    let D : Finset (V × Bool) := Finset.univ.filter fun p ↦ (φ p).1 % 3 = i
    have hD_eq : D = C i ×ˢ (Finset.univ : Finset Bool) := by
      ext ⟨v, b⟩
      simp [D, C, hc_eq]
    have hD_card1 : D.card = (C i).card * 2 := by
      rw [hD_eq, Finset.card_product, Finset.card_univ, Fintype.card_bool]
    let e : Fin (Fintype.card (V × Bool)) ≃ Fin (6 * q) := finCongr hN_eq
    have hD_card2 : D.card = 2 * q := by
      rw [← card_filter_mod_three_eq q i hi]
      refine Finset.card_bij (fun p _ ↦ e (φ p)) ?_ ?_ ?_
      · intro p hp
        have hmod : (φ p).1 % 3 = i := (Finset.mem_filter.mp hp).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, finCongr_apply, Fin.val_cast]
        exact hmod
      · intro p₁ _ p₂ _ heq
        exact φ.injective (e.injective heq)
      · intro x hx
        have hmod : x.1 % 3 = i := (Finset.mem_filter.mp hx).2
        refine ⟨φ.symm (e.symm x), ?_, by simp⟩
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, φ.apply_symm_apply, e,
          finCongr_symm, finCongr_apply, Fin.val_cast]
        exact hmod
    omega
  have hC0_card : (C 0).card = q := hC_card 0 (by norm_num)
  have hC1_card : (C 1).card = q := hC_card 1 (by norm_num)
  have hr_le_C1 : r ≤ (C 1).card := by omega
  obtain ⟨B, hBC1, hBcard⟩ := Finset.exists_subset_card_eq hr_le_C1
  have hdisj : Disjoint (C 0) B := by
    rw [Finset.disjoint_left]
    intro v hv0 hvB
    have h0 : c v = 0 := (Finset.mem_filter.mp hv0).2
    have h1 : c v = 1 := (Finset.mem_filter.mp (hBC1 hvB)).2
    omega
  have hC0_indep : G.IsIndepSet ((C 0 : Finset V) : Set V) := by
    intro u hu v hv _ hadj
    have h0u : c u = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
    have h0v : c v = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
    exact (hadj_iff u v).mp hadj (by omega)
  have hB_indep : G.IsIndepSet (B : Set V) := by
    intro u hu v hv _ hadj
    have h1u : c u = 1 := (Finset.mem_filter.mp (hBC1 (Finset.mem_coe.mp hu))).2
    have h1v : c v = 1 := (Finset.mem_filter.mp (hBC1 (Finset.mem_coe.mp hv))).2
    exact (hadj_iff u v).mp hadj (by omega)
  let X : Finset V := C 0 ∪ B
  have hX_card : X.card = n / 2 := by
    rw [Finset.card_union_of_disjoint hdisj, hC0_card, hBcard]
    omega
  have hX_edges_le : (G.induce (X : Set V)).edgeFinset.card ≤ q * r := by
    rw [G.card_edgeFinset_induce_union_of_isIndepSet hdisj hC0_indep hB_indep,
      G.cutEdgeCount_eq_sum_degreeIn_left]
    calc ∑ u ∈ C 0, G.degreeIn B u
        ≤ ∑ _u ∈ C 0, B.card := Finset.sum_le_sum fun u _ ↦ G.degreeIn_le_card B u
      _ = (C 0).card * B.card := by rw [Finset.sum_const, smul_eq_mul]
      _ = q * r := by rw [hC0_card, hBcard]
  have hX_ge := hG.card_edgeFinset_induce_ge_nat hX_card
  have hn_eq : n = 6 * r + 3 := by omega
  have hq_eq : q = 2 * r + 1 := by omega
  nlinarith

/-- **Main parity reduction.** Assuming every even-order sparse-halves extremal graph on `Type u`
has order divisible by `3` and is isomorphic to the tripartite Turán graph, every finite graph `G`
on `Type u` in which all `⌊|V| / 2⌋`-subsets induce at least `|V|² / 18` edges either contains a
`K₄` or is isomorphic to `turanGraph |V| 3` with `6 ∣ |V|`. -/
theorem sparse_halves_main_of_even.{u}
    (h_even : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      IsSparseHalvesExtremal H → Even (Fintype.card W) →
        3 ∣ Fintype.card W ∧ Nonempty (H ≃g turanGraph (Fintype.card W) 3))
    {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdense : ∀ X : Finset V, X.card = Fintype.card V / 2 →
      (Fintype.card V : ℝ) ^ 2 / 18 ≤ ((G.induce (X : Set V)).edgeFinset.card : ℝ)) :
    ¬ G.CliqueFree 4 ∨
      (6 ∣ Fintype.card V ∧ Nonempty (G ≃g turanGraph (Fintype.card V) 3)) := by
  by_cases hcf : G.CliqueFree 4
  · have hG : IsSparseHalvesExtremal G := isSparseHalvesExtremal_iff.mpr ⟨hcf, hdense⟩
    rcases Nat.even_or_odd (Fintype.card V) with heven | hodd
    · obtain ⟨h3, hiso⟩ := h_even G hG heven
      have h2 : 2 ∣ Fintype.card V := even_iff_two_dvd.mp heven
      have h6 : 6 ∣ Fintype.card V :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) h2 h3
      exact Or.inr ⟨h6, hiso⟩
    · exact (not_isSparseHalvesExtremal_of_odd h_even G hodd hG).elim
  · exact Or.inl hcf

end ParityReduction

end Papers.arxiv_2108_07297
