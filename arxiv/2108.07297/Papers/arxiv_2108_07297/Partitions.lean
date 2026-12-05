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

import PaperLib.Combinatorics.ExtremalGraphTheory.BookGraph
import PaperLib.Combinatorics.RamseyTuran.LocalDensity
import Mathlib.Analysis.Real.Sqrt

/-!
# Partition Edge Lower Bounds for Sparse-Halves Extremal Graphs

This module establishes two partition-based global edge lower bounds for even-order sparse-halves
extremal graphs (`IsSparseHalvesExtremal`):

1. **Three-independent-set partition bound**: if `V = V₁ ⊔ V₂ ⊔ V₃ ⊔ Z` where `V₁, V₂, V₃` are
   independent sets such that `|V| / 2 ≤ |Vᵢ| + |Vⱼ|` for every distinct pair `i, j`, then
   `(|V| * (|V|² + |V| * |Z| + |Z|²)) / (3 * (|V| + 2 * |Z|)) ≤ e(G)`.
2. **Almost-independent three-part partition bound**: if `V = A₁ ⊔ A₂ ⊔ A₃` satisfies
   `e(A₁) + e(A₂) + e(A₃) = ω * |V|²` with `ω ≤ 1 / 60`, then
   `(1 / 3 - (29 / 18) * ω) * |V|² ≤ e(G)`.

## Main declarations

- `IsSparseHalvesExtremal.card_edgeFinset_ge_of_three_indep_partition`: global edge
  lower bound from a partition into three pairwise-large independent sets and a remainder `Z`.
- `IsSparseHalvesExtremal.card_edgeFinset_ge_of_almost_indep_partition`: global edge
  lower bound from a three-part partition with at most `(1 / 60) * |V|²` internal edges.

## Source correspondence

Corresponds to `main.tex`:
- `\label{l:42}`:
  `IsSparseHalvesExtremal.card_edgeFinset_ge_of_three_indep_partition`.
- `\label{l:43}`:
  `IsSparseHalvesExtremal.card_edgeFinset_ge_of_almost_indep_partition`.

## Formalization Notes

None.
-/

@[expose] public section

open SimpleGraph Finset

namespace Papers.arxiv_2108_07297

/-! ### 1. Algebraic Inequalities -/

section AlgebraicHelpers

private lemma sq_sum_le_sum_div_mul_sum_three {x₁ x₂ x₃ d₁ d₂ d₃ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃) :
    (x₁ + x₂ + x₃) ^ 2 ≤ (x₁ ^ 2 / d₁ + x₂ ^ 2 / d₂ + x₃ ^ 2 / d₃) * (d₁ + d₂ + d₃) := by
  have hdiff :
      (x₁ ^ 2 / d₁ + x₂ ^ 2 / d₂ + x₃ ^ 2 / d₃) * (d₁ + d₂ + d₃) - (x₁ + x₂ + x₃) ^ 2 =
        (x₁ * d₂ - x₂ * d₁) ^ 2 / (d₁ * d₂) + (x₂ * d₃ - x₃ * d₂) ^ 2 / (d₂ * d₃) +
          (x₃ * d₁ - x₁ * d₃) ^ 2 / (d₃ * d₁) := by
    field_simp [hd₁.ne', hd₂.ne', hd₃.ne']
    ring
  have h1 : 0 ≤ (x₁ * d₂ - x₂ * d₁) ^ 2 / (d₁ * d₂) :=
    div_nonneg (sq_nonneg _) (mul_pos hd₁ hd₂).le
  have h2 : 0 ≤ (x₂ * d₃ - x₃ * d₂) ^ 2 / (d₂ * d₃) :=
    div_nonneg (sq_nonneg _) (mul_pos hd₂ hd₃).le
  have h3 : 0 ≤ (x₃ * d₁ - x₁ * d₃) ^ 2 / (d₃ * d₁) :=
    div_nonneg (sq_nonneg _) (mul_pos hd₃ hd₁).le
  linarith

private lemma three_indep_rational_identity {x y : ℝ} (hpos : 0 < x + 2 * y) :
    (x - 2 * y) * (x * (x ^ 2 + x * y + y ^ 2) / (3 * (x + 2 * y))) =
      x ^ 2 * (x - y) / 9 + 2 * x ^ 2 * (x - y) ^ 2 / (9 * (x + 2 * y)) - x * (y ^ 2 / 3) := by
  have h3 : 3 * (x + 2 * y) ≠ 0 := by linarith
  have h9 : 9 * (x + 2 * y) ≠ 0 := by linarith
  apply mul_right_cancel₀ h9
  have hl :
      (x - 2 * y) * (x * (x ^ 2 + x * y + y ^ 2) / (3 * (x + 2 * y))) * (9 * (x + 2 * y)) =
        3 * (x - 2 * y) * (x * (x ^ 2 + x * y + y ^ 2)) := by
    rw [mul_assoc, show 9 * (x + 2 * y) = (3 * (x + 2 * y)) * 3 by ring,
      ← mul_assoc _ (3 * (x + 2 * y)) 3, div_mul_cancel₀ _ h3]
    ring
  rw [hl, sub_mul, add_mul, div_mul_cancel₀ _ h9]
  ring

private lemma almost_indep_rational_identity {n a e : ℝ} (hne : n - 2 * a ≠ 0) :
    (n - a) * (n ^ 2 - 18 * e) / (9 * (n - 2 * a)) + e =
      n ^ 2 / 18 + n * ((n ^ 2 - 18 * e) / (n - 2 * a)) / 18 := by
  have h9 : 9 * (n - 2 * a) ≠ 0 := mul_ne_zero (by norm_num) hne
  have h18 : 18 * (n - 2 * a) ≠ 0 := mul_ne_zero (by norm_num) hne
  apply mul_right_cancel₀ h18
  rw [add_mul, add_mul]
  have h1 :
      (n - a) * (n ^ 2 - 18 * e) / (9 * (n - 2 * a)) * (18 * (n - 2 * a)) =
        2 * ((n - a) * (n ^ 2 - 18 * e)) := by
    rw [show 18 * (n - 2 * a) = (9 * (n - 2 * a)) * 2 by ring,
      ← mul_assoc, div_mul_cancel₀ _ h9]
    ring
  have h2 :
      n * ((n ^ 2 - 18 * e) / (n - 2 * a)) / 18 * (18 * (n - 2 * a)) =
        n * (n ^ 2 - 18 * e) := by
    rw [show 18 * (n - 2 * a) = 18 * (n - 2 * a) from rfl,
      ← mul_assoc, div_mul_cancel₀ _ (by norm_num : (18 : ℝ) ≠ 0),
      mul_assoc, div_mul_cancel₀ _ hne]
  rw [h1, h2]
  ring

private lemma one_add_sqrt_sub_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    1 + Real.sqrt (1 - (a + b)) ≤ Real.sqrt (1 - a) + Real.sqrt (1 - b) := by
  have h1a : 0 ≤ 1 - a := by linarith
  have h1b : 0 ≤ 1 - b := by linarith
  have h1ab : 0 ≤ 1 - (a + b) := by linarith
  have hmul : 1 - (a + b) ≤ (1 - a) * (1 - b) := by nlinarith
  have hsqrt : Real.sqrt (1 - (a + b)) ≤ Real.sqrt (1 - a) * Real.sqrt (1 - b) := by
    rw [← Real.sqrt_mul h1a]
    exact Real.sqrt_le_sqrt hmul
  have hsq : (1 + Real.sqrt (1 - (a + b))) ^ 2 ≤ (Real.sqrt (1 - a) + Real.sqrt (1 - b)) ^ 2 := by
    nlinarith [Real.sq_sqrt h1a, Real.sq_sqrt h1b, Real.sq_sqrt h1ab]
  have hrhs_nonneg : 0 ≤ Real.sqrt (1 - a) + Real.sqrt (1 - b) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [sq_nonneg (Real.sqrt (1 - a) + Real.sqrt (1 - b) - (1 + Real.sqrt (1 - (a + b))))]

private lemma two_add_sqrt_sub_three_le {x₁ x₂ x₃ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃) (hsum : x₁ + x₂ + x₃ ≤ 1) :
    2 + Real.sqrt (1 - (x₁ + x₂ + x₃)) ≤
      Real.sqrt (1 - x₁) + Real.sqrt (1 - x₂) + Real.sqrt (1 - x₃) := by
  have h1 := one_add_sqrt_sub_add_le (add_nonneg hx₁ hx₂) hx₃ hsum
  have h2 := one_add_sqrt_sub_add_le hx₁ hx₂ (by linarith)
  linarith

private lemma one_sub_five_ninths_le_sqrt_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 3 / 10) :
    1 - (5 / 9 : ℝ) * x ≤ Real.sqrt (1 - x) := by
  refine Real.le_sqrt (by linarith) (by linarith) |>.mpr ?_
  nlinarith

end AlgebraicHelpers

/-! ### 2. Three-Independent-Set Partition Bound -/

section ThreeIndepPartition

private lemma cliqueFree_three_induce_union_of_isIndepSet {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {A B : Finset V}
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V)) :
    (G.induce ((A ∪ B : Finset V) : Set V)).CliqueFree 3 := by
  intro s hs
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
  have hcl := hs.isClique
  have hadj_uv : G.Adj u.1 v.1 := hcl (by simp) (by simp) huv
  have hadj_uw : G.Adj u.1 w.1 := hcl (by simp) (by simp) huw
  have hadj_vw : G.Adj v.1 w.1 := hcl (by simp) (by simp) hvw
  have hu : u.1 ∈ A ∨ u.1 ∈ B := Finset.mem_union.mp (Finset.mem_coe.mp u.2)
  have hv : v.1 ∈ A ∨ v.1 ∈ B := Finset.mem_union.mp (Finset.mem_coe.mp v.2)
  have hw : w.1 ∈ A ∨ w.1 ∈ B := Finset.mem_union.mp (Finset.mem_coe.mp w.2)
  rcases hu with huA | huB <;> rcases hv with hvA | hvB <;> rcases hw with hwA | hwB
  · exact hA huA hvA (Subtype.coe_ne_coe.mpr huv) hadj_uv
  · exact hA huA hvA (Subtype.coe_ne_coe.mpr huv) hadj_uv
  · exact hA huA hwA (Subtype.coe_ne_coe.mpr huw) hadj_uw
  · exact hB hvB hwB (Subtype.coe_ne_coe.mpr hvw) hadj_vw
  · exact hA hvA hwA (Subtype.coe_ne_coe.mpr hvw) hadj_vw
  · exact hB huB hwB (Subtype.coe_ne_coe.mpr huw) hadj_uw
  · exact hB huB hvB (Subtype.coe_ne_coe.mpr huv) hadj_uv
  · exact hB huB hvB (Subtype.coe_ne_coe.mpr huv) hadj_uv

variable {V : Type*} [Fintype V]

private lemma cutEdgeCount_ge_of_disjoint_isIndepSet_ge_half
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSparseHalvesExtremal G) (heven : Even (Fintype.card V)) (hpos : 0 < Fintype.card V)
    {A B : Finset V} (hAB : Disjoint A B)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (hge : Fintype.card V / 2 ≤ A.card + B.card) :
    (0 : ℝ) < (Fintype.card V : ℝ) - ((A.card : ℝ) + (B.card : ℝ)) ∧
      ((Fintype.card V : ℝ) ^ 2 / 18) *
          (((A.card : ℝ) + (B.card : ℝ)) /
            ((Fintype.card V : ℝ) - ((A.card : ℝ) + (B.card : ℝ)))) ≤
        (G.cutEdgeCount A B : ℝ) := by
  classical
  set n : ℕ := Fintype.card V
  obtain ⟨m, hm⟩ := heven
  have h6 : 6 ≤ n := hG.six_le_card_of_even_pos ⟨m, hm⟩ hpos
  have hm_eq : n = 2 * m := by omega
  have hdiv : n / 2 = m := by omega
  have h3A : 3 * A.card ≤ n := hG.card_le_div_three_of_isIndepSet ⟨m, hm⟩ hA
  have h3B : 3 * B.card ≤ n := hG.card_le_div_three_of_isIndepSet ⟨m, hm⟩ hB
  have hden_pos : (0 : ℝ) < (n : ℝ) - ((A.card : ℝ) + (B.card : ℝ)) := by
    have hlt : A.card + B.card < n := by omega
    have hlt_r : (A.card : ℝ) + (B.card : ℝ) < (n : ℝ) := by exact_mod_cast hlt
    linarith
  let Y : Finset V := A ∪ B
  let H := G.induce (Y : Set V)
  have hY_card : Y.card = A.card + B.card := Finset.card_union_of_disjoint hAB
  have hcard_Y : Fintype.card (Y : Set V) = A.card + B.card := by
    simp [hY_card]
  have hH_cf : H.CliqueFree 3 := cliqueFree_three_induce_union_of_isIndepSet hA hB
  have hdense : ∀ X : Finset (Y : Set V), X.card = m →
      (n : ℝ) ^ 2 / 18 ≤ ((H.induce (X : Set (Y : Set V))).edgeFinset.card : ℝ) := by
    intro X hX
    let X' : Finset V := X.map ⟨Subtype.val, Subtype.val_injective⟩
    have hX'_card : X'.card = n / 2 := by rw [Finset.card_map, hX, hdiv]
    have hX'_mem : ∀ z ∈ X', ∃ hzY : z ∈ Y, (⟨z, hzY⟩ : (Y : Set V)) ∈ X := by
      intro z hz
      obtain ⟨u, huX, rfl⟩ := Finset.mem_map.mp hz
      exact ⟨u.2, huX⟩
    let iso : H.induce (X : Set (Y : Set V)) ≃g G.induce (X' : Set V) :=
      { toFun := fun z ↦ ⟨z.1.1, Finset.mem_map.mpr ⟨z.1, z.2, rfl⟩⟩
        invFun := fun z ↦ ⟨⟨z.1, (hX'_mem z.1 z.2).choose⟩, (hX'_mem z.1 z.2).choose_spec⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    rw [iso.card_edgeFinset_eq]
    exact hG.card_edgeFinset_induce_ge hX'_card
  have hq : (2 / 9 : ℝ) * (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 / 18 := by
    have hnR : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm_eq
    rw [hnR]
    linarith
  have hlm := hH_cf.card_edgeFinset_ge_mul_div_two_mul_sub (m := m) (q := (n : ℝ) ^ 2 / 18)
    (by omega) (by omega) hq hdense
  have hH_edges : H.edgeFinset.card = G.cutEdgeCount A B :=
    G.card_edgeFinset_induce_union_of_isIndepSet hAB hA hB
  have hcard_r : (Fintype.card (Y : Set V) : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast hcard_Y
  have h2m_r : 2 * (m : ℝ) = (n : ℝ) := by exact_mod_cast hm_eq.symm
  rw [hcard_r, h2m_r, hH_edges] at hlm
  refine ⟨hden_pos, ?_⟩
  have heq :
      ((n : ℝ) ^ 2 / 18) *
          (((A.card : ℝ) + (B.card : ℝ)) / ((n : ℝ) - ((A.card : ℝ) + (B.card : ℝ)))) =
        (((A.card : ℝ) + (B.card : ℝ)) * ((n : ℝ) ^ 2 / 18)) /
          ((n : ℝ) - ((A.card : ℝ) + (B.card : ℝ))) := by
    ring
  rwa [heq]

private lemma avg_pair_indep_with_remainder
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSparseHalvesExtremal G) (heven : Even (Fintype.card V))
    {A B Z : Finset V}
    (hAB : Disjoint A B) (hAZ : Disjoint A Z) (hBZ : Disjoint B Z)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (hAZ_le : A.card + Z.card ≤ Fintype.card V / 2)
    (hk_le : Fintype.card V / 2 - A.card - Z.card ≤ B.card) :
    ((Fintype.card V : ℝ) ^ 2 / 18) * (B.card : ℝ) ≤
      (B.card : ℝ) *
          ((G.cutEdgeCount A Z : ℝ) + ((G.induce (Z : Set V)).edgeFinset.card : ℝ)) +
        ((Fintype.card V : ℝ) / 2 - (A.card : ℝ) - (Z.card : ℝ)) *
          ((G.cutEdgeCount A B : ℝ) + (G.cutEdgeCount B Z : ℝ)) := by
  classical
  set n : ℕ := Fintype.card V
  obtain ⟨m, hm⟩ := heven
  have hm_eq : n = 2 * m := by omega
  have hdiv : n / 2 = m := by omega
  let U : Finset V := A ∪ Z
  have hUB : Disjoint U B := Finset.disjoint_union_left.mpr ⟨hAB, hBZ.symm⟩
  have hU_card : U.card = A.card + Z.card := Finset.card_union_of_disjoint hAZ
  have hU_edges : (G.induce (U : Set V)).edgeFinset.card =
      G.cutEdgeCount A Z + (G.induce (Z : Set V)).edgeFinset.card := by
    rw [G.card_edgeFinset_induce_union hAZ,
      G.card_edgeFinset_induce_eq_zero_of_isIndepSet hA, zero_add]
  have hUB_cut : G.cutEdgeCount U B = G.cutEdgeCount A B + G.cutEdgeCount B Z := by
    rw [G.cutEdgeCount_union_left hAZ B, G.cutEdgeCount_comm Z B]
  have hB_edges : (G.induce (B : Set V)).edgeFinset.card = 0 :=
    G.card_edgeFinset_induce_eq_zero_of_isIndepSet hB
  set k : ℕ := m - A.card - Z.card
  have hk_real : (k : ℝ) = (n : ℝ) / 2 - (A.card : ℝ) - (Z.card : ℝ) := by
    have hnR : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm_eq
    have hsub : A.card + Z.card ≤ m := by omega
    have hk_eq : k = m - (A.card + Z.card) := by omega
    have hcast : (k : ℝ) = (m : ℝ) - ((A.card + Z.card : ℕ) : ℝ) := by
      rw [hk_eq]; exact Nat.cast_sub hsub
    push_cast at hcast
    linarith
  have hU_edges_r : ((G.induce (U : Set V)).edgeFinset.card : ℝ) =
      (G.cutEdgeCount A Z : ℝ) + ((G.induce (Z : Set V)).edgeFinset.card : ℝ) := by
    exact_mod_cast hU_edges
  have hUB_cut_r : (G.cutEdgeCount U B : ℝ) =
      (G.cutEdgeCount A B : ℝ) + (G.cutEdgeCount B Z : ℝ) := by
    exact_mod_cast hUB_cut
  have hQ : ∀ Q ∈ B.powersetCard k,
      (n : ℝ) ^ 2 / 18 ≤ ((G.induce ((U ∪ Q : Finset V) : Set V)).edgeFinset.card : ℝ) := by
    intro Q hQ
    obtain ⟨hQB, hQcard⟩ := Finset.mem_powersetCard.mp hQ
    have hcard : (U ∪ Q).card = n / 2 := by
      rw [Finset.card_union_of_disjoint (hUB.mono_right hQB), hU_card, hQcard, hdiv]
      omega
    exact hG.card_edgeFinset_induce_ge hcard
  rw [← hU_edges_r, ← hUB_cut_r, ← hk_real]
  rcases eq_or_ne k 0 with hk0 | hk_ne
  · have hU_half : U.card = n / 2 := by omega
    have hge := hG.card_edgeFinset_induce_ge hU_half
    have hmul := mul_le_mul_of_nonneg_right hge (Nat.cast_nonneg (α := ℝ) B.card)
    rw [hk0, Nat.cast_zero, zero_mul, add_zero]
    linarith
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk_ne
    have hB_pos_nat : 1 ≤ B.card := by omega
    have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB_pos_nat
    rcases eq_or_lt_of_le hk1 with hk_eq1 | hk2
    · have h1 := G.le_card_edgeFinset_induce_add_div_cut_of_forall_powersetCard_one hUB hB_pos_nat
        (by simpa [← hk_eq1] using hQ)
      have hmul := mul_le_mul_of_nonneg_right h1 hB_pos.le
      have hk_r1 : (k : ℝ) = 1 := by exact_mod_cast hk_eq1.symm
      rw [add_mul, div_mul_cancel₀ _ hB_pos.ne'] at hmul
      rw [hk_r1, one_mul]
      linarith
    · have h2 := G.le_card_edgeFinset_induce_add_div_mul_cut_of_forall_powersetCard hUB hk2
        (by omega) hQ
      rw [hB_edges, Nat.cast_zero, mul_zero, add_zero] at h2
      have hmul := mul_le_mul_of_nonneg_right h2 hB_pos.le
      have hcancel : (k : ℝ) / (B.card : ℝ) * (G.cutEdgeCount U B : ℝ) * (B.card : ℝ) =
          (k : ℝ) * (G.cutEdgeCount U B : ℝ) := by
        rw [mul_right_comm, div_mul_cancel₀ _ hB_pos.ne']
      rw [add_mul, hcancel] at hmul
      linarith

private lemma card_edgeFinset_eq_of_four_partition [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {V₁ V₂ V₃ Z : Finset V}
    (h12 : Disjoint V₁ V₂) (h23 : Disjoint V₂ V₃) (h31 : Disjoint V₃ V₁)
    (h1Z : Disjoint V₁ Z) (h2Z : Disjoint V₂ Z) (h3Z : Disjoint V₃ Z)
    (hcover : V₁ ∪ V₂ ∪ V₃ ∪ Z = Finset.univ)
    (hI₁ : G.IsIndepSet (V₁ : Set V)) (hI₂ : G.IsIndepSet (V₂ : Set V))
    (hI₃ : G.IsIndepSet (V₃ : Set V)) :
    G.edgeFinset.card =
      G.cutEdgeCount V₁ V₂ + G.cutEdgeCount V₂ V₃ + G.cutEdgeCount V₃ V₁ +
        G.cutEdgeCount V₁ Z + G.cutEdgeCount V₂ Z + G.cutEdgeCount V₃ Z +
        (G.induce (Z : Set V)).edgeFinset.card := by
  have h12_3 : Disjoint (V₁ ∪ V₂) V₃ := Finset.disjoint_union_left.mpr ⟨h31.symm, h23⟩
  have h123_Z : Disjoint (V₁ ∪ V₂ ∪ V₃) Z :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨h1Z, h2Z⟩, h3Z⟩
  rw [← G.card_edgeFinset_induce_univ, ← hcover,
    G.card_edgeFinset_induce_union h123_Z,
    G.card_edgeFinset_induce_union h12_3,
    G.card_edgeFinset_induce_union_of_isIndepSet h12 hI₁ hI₂,
    G.card_edgeFinset_induce_eq_zero_of_isIndepSet hI₃, add_zero,
    G.cutEdgeCount_union_left h12 V₃,
    G.cutEdgeCount_union_left h12_3 Z,
    G.cutEdgeCount_union_left h12 Z,
    G.cutEdgeCount_comm V₁ V₃]
  omega

/-- **Three-independent-set partition edge lower bound.** Let `G` be an even-order sparse-halves
extremal graph and let `V₁, V₂, V₃, Z` partition `Finset.univ` with `V₁, V₂, V₃` independent and
`Fintype.card V / 2 ≤ |Vᵢ| + |Vⱼ|` for every distinct pair `i, j`. Then
`(|V| * (|V|² + |V| * |Z| + |Z|²)) / (3 * (|V| + 2 * |Z|)) ≤ G.edgeFinset.card`. -/
theorem IsSparseHalvesExtremal.card_edgeFinset_ge_of_three_indep_partition [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSparseHalvesExtremal G) (heven : Even (Fintype.card V))
    {V₁ V₂ V₃ Z : Finset V}
    (hdisj12 : Disjoint V₁ V₂) (hdisj23 : Disjoint V₂ V₃) (hdisj31 : Disjoint V₃ V₁)
    (hdisj1Z : Disjoint V₁ Z) (hdisj2Z : Disjoint V₂ Z) (hdisj3Z : Disjoint V₃ Z)
    (hcover : V₁ ∪ V₂ ∪ V₃ ∪ Z = Finset.univ)
    (hI₁ : G.IsIndepSet (V₁ : Set V)) (hI₂ : G.IsIndepSet (V₂ : Set V))
    (hI₃ : G.IsIndepSet (V₃ : Set V))
    (h12 : Fintype.card V / 2 ≤ V₁.card + V₂.card)
    (h23 : Fintype.card V / 2 ≤ V₂.card + V₃.card)
    (h31 : Fintype.card V / 2 ≤ V₃.card + V₁.card) :
    ((Fintype.card V : ℝ) *
        ((Fintype.card V : ℝ) ^ 2 + (Fintype.card V : ℝ) * (Z.card : ℝ) + (Z.card : ℝ) ^ 2)) /
      (3 * ((Fintype.card V : ℝ) + 2 * (Z.card : ℝ))) ≤
      (G.edgeFinset.card : ℝ) := by
  set n : ℕ := Fintype.card V
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · rw [hn0, Nat.cast_zero, zero_mul, zero_div]
    exact Nat.cast_nonneg _
  · obtain ⟨m, hm⟩ := heven
    have h6 : 6 ≤ n := hG.six_le_card_of_even_pos ⟨m, hm⟩ hn_pos
    have hm_eq : n = 2 * m := by omega
    have hdiv : n / 2 = m := by omega
    have h12_3 : Disjoint (V₁ ∪ V₂) V₃ := Finset.disjoint_union_left.mpr ⟨hdisj31.symm, hdisj23⟩
    have h123_Z : Disjoint (V₁ ∪ V₂ ∪ V₃) Z :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj1Z, hdisj2Z⟩, hdisj3Z⟩
    have hsum_nat : V₁.card + V₂.card + V₃.card + Z.card = n := by
      have hcard := congrArg Finset.card hcover
      rw [Finset.card_union_of_disjoint h123_Z, Finset.card_union_of_disjoint h12_3,
        Finset.card_union_of_disjoint hdisj12, Finset.card_univ] at hcard
      exact hcard
    have h4Z : 4 * Z.card ≤ n := by omega
    have hsum_r : (V₁.card : ℝ) + (V₂.card : ℝ) + (V₃.card : ℝ) + (Z.card : ℝ) = (n : ℝ) := by
      exact_mod_cast hsum_nat
    have hn_r_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hZ_nonneg : (0 : ℝ) ≤ (Z.card : ℝ) := Nat.cast_nonneg _
    have hn_sub_2Z_pos : (0 : ℝ) < (n : ℝ) - 2 * (Z.card : ℝ) := by
      have h4Z_r : 4 * (Z.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4Z
      linarith
    have hn_add_2Z_pos : (0 : ℝ) < (n : ℝ) + 2 * (Z.card : ℝ) := by linarith
    -- Step 1: Liu–Ma bounds on the three bipartite unions `Vᵢ ∪ Vⱼ` and Cauchy–Schwarz.
    obtain ⟨hd₁_pos, hlm₁⟩ := cutEdgeCount_ge_of_disjoint_isIndepSet_ge_half
      hG ⟨m, hm⟩ hn_pos hdisj12 hI₁ hI₂ h12
    obtain ⟨hd₂_pos, hlm₂⟩ := cutEdgeCount_ge_of_disjoint_isIndepSet_ge_half
      hG ⟨m, hm⟩ hn_pos hdisj23 hI₂ hI₃ h23
    obtain ⟨hd₃_pos, hlm₃⟩ := cutEdgeCount_ge_of_disjoint_isIndepSet_ge_half
      hG ⟨m, hm⟩ hn_pos hdisj31 hI₃ hI₁ h31
    set s₁ : ℝ := (V₁.card : ℝ) + (V₂.card : ℝ)
    set s₂ : ℝ := (V₂.card : ℝ) + (V₃.card : ℝ)
    set s₃ : ℝ := (V₃.card : ℝ) + (V₁.card : ℝ)
    set d₁ : ℝ := (n : ℝ) - s₁
    set d₂ : ℝ := (n : ℝ) - s₂
    set d₃ : ℝ := (n : ℝ) - s₃
    have hs₁_nn : 0 ≤ s₁ := add_nonneg (Nat.cast_nonneg V₁.card) (Nat.cast_nonneg V₂.card)
    have hs₂_nn : 0 ≤ s₂ := add_nonneg (Nat.cast_nonneg V₂.card) (Nat.cast_nonneg V₃.card)
    have hs₃_nn : 0 ≤ s₃ := add_nonneg (Nat.cast_nonneg V₃.card) (Nat.cast_nonneg V₁.card)
    have hs₁_ge : ((n : ℝ) ^ 2 / 18) * (s₁ ^ 2 / d₁) ≤ s₁ * (G.cutEdgeCount V₁ V₂ : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hlm₁ hs₁_nn
      have hrew : s₁ * (((n : ℝ) ^ 2 / 18) * (s₁ / d₁)) = ((n : ℝ) ^ 2 / 18) * (s₁ ^ 2 / d₁) := by
        ring
      rwa [hrew] at hmul
    have hs₂_ge : ((n : ℝ) ^ 2 / 18) * (s₂ ^ 2 / d₂) ≤ s₂ * (G.cutEdgeCount V₂ V₃ : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hlm₂ hs₂_nn
      have hrew : s₂ * (((n : ℝ) ^ 2 / 18) * (s₂ / d₂)) = ((n : ℝ) ^ 2 / 18) * (s₂ ^ 2 / d₂) := by
        ring
      rwa [hrew] at hmul
    have hs₃_ge : ((n : ℝ) ^ 2 / 18) * (s₃ ^ 2 / d₃) ≤ s₃ * (G.cutEdgeCount V₃ V₁ : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hlm₃ hs₃_nn
      have hrew : s₃ * (((n : ℝ) ^ 2 / 18) * (s₃ / d₃)) = ((n : ℝ) ^ 2 / 18) * (s₃ ^ 2 / d₃) := by
        ring
      rwa [hrew] at hmul
    have hcs := sq_sum_le_sum_div_mul_sum_three (x₁ := s₁) (x₂ := s₂) (x₃ := s₃)
      hd₁_pos hd₂_pos hd₃_pos
    have hs_sum : s₁ + s₂ + s₃ = 2 * ((n : ℝ) - (Z.card : ℝ)) := by
      simp only [s₁, s₂, s₃]; linarith
    have hd_sum : d₁ + d₂ + d₃ = (n : ℝ) + 2 * (Z.card : ℝ) := by
      simp only [d₁, d₂, d₃, s₁, s₂, s₃]; linarith
    rw [hs_sum, hd_sum] at hcs
    have hcs_bound :
        2 * (n : ℝ) ^ 2 * ((n : ℝ) - (Z.card : ℝ)) ^ 2 / (9 * ((n : ℝ) + 2 * (Z.card : ℝ))) ≤
          s₁ * (G.cutEdgeCount V₁ V₂ : ℝ) + s₂ * (G.cutEdgeCount V₂ V₃ : ℝ) +
            s₃ * (G.cutEdgeCount V₃ V₁ : ℝ) := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 9 * ((n : ℝ) + 2 * (Z.card : ℝ)))]
      have hsum_s :
          ((n : ℝ) ^ 2 / 18) * (s₁ ^ 2 / d₁ + s₂ ^ 2 / d₂ + s₃ ^ 2 / d₃) ≤
            s₁ * (G.cutEdgeCount V₁ V₂ : ℝ) + s₂ * (G.cutEdgeCount V₂ V₃ : ℝ) +
              s₃ * (G.cutEdgeCount V₃ V₁ : ℝ) := by
        linarith
      have hmul1 := mul_le_mul_of_nonneg_right hsum_s hn_add_2Z_pos.le
      have hmul2 := mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 / 18)
      nlinarith
    -- Step 2: Six averaging estimates over subsets of `Vⱼ` added to `Vᵢ ∪ Z`.
    have ha12 := avg_pair_indep_with_remainder hG ⟨m, hm⟩ hdisj12 hdisj1Z hdisj2Z hI₁ hI₂
      (by omega) (by omega)
    have ha21 := avg_pair_indep_with_remainder hG ⟨m, hm⟩ hdisj12.symm hdisj2Z hdisj1Z hI₂ hI₁
      (by omega) (by omega)
    have ha23 := avg_pair_indep_with_remainder hG ⟨m, hm⟩ hdisj23 hdisj2Z hdisj3Z hI₂ hI₃
      (by omega) (by omega)
    have ha32 := avg_pair_indep_with_remainder hG ⟨m, hm⟩ hdisj23.symm hdisj3Z hdisj2Z hI₃ hI₂
      (by omega) (by omega)
    have ha31 := avg_pair_indep_with_remainder hG ⟨m, hm⟩ hdisj31 hdisj3Z hdisj1Z hI₃ hI₁
      (by omega) (by omega)
    have ha13 := avg_pair_indep_with_remainder hG ⟨m, hm⟩ hdisj31.symm hdisj1Z hdisj3Z hI₁ hI₃
      (by omega) (by omega)
    rw [G.cutEdgeCount_comm V₂ V₁] at ha21
    rw [G.cutEdgeCount_comm V₃ V₂] at ha32
    rw [G.cutEdgeCount_comm V₁ V₃] at ha13
    -- Step 3: Combine with total edge decomposition and induced `K₄`-free Turán bound on `Z`.
    have htot_r :
        (G.edgeFinset.card : ℝ) =
          (G.cutEdgeCount V₁ V₂ : ℝ) + (G.cutEdgeCount V₂ V₃ : ℝ) + (G.cutEdgeCount V₃ V₁ : ℝ) +
            (G.cutEdgeCount V₁ Z : ℝ) + (G.cutEdgeCount V₂ Z : ℝ) + (G.cutEdgeCount V₃ Z : ℝ) +
            ((G.induce (Z : Set V)).edgeFinset.card : ℝ) := by
      exact_mod_cast card_edgeFinset_eq_of_four_partition G hdisj12 hdisj23 hdisj31
        hdisj1Z hdisj2Z hdisj3Z hcover hI₁ hI₂ hI₃
    have hturZ : ((G.induce (Z : Set V)).edgeFinset.card : ℝ) ≤ (Z.card : ℝ) ^ 2 / 3 :=
      hG.cliqueFree.card_edgeFinset_induce_le_sq_div_three_real Z
    have hcomb :
        (n : ℝ) ^ 2 * ((n : ℝ) - (Z.card : ℝ)) / 9 +
            2 * (n : ℝ) ^ 2 * ((n : ℝ) - (Z.card : ℝ)) ^ 2 /
              (9 * ((n : ℝ) + 2 * (Z.card : ℝ))) ≤
          ((n : ℝ) - 2 * (Z.card : ℝ)) * (G.edgeFinset.card : ℝ) +
            (n : ℝ) * ((G.induce (Z : Set V)).edgeFinset.card : ℝ) := by
      have hcomb_eq :
          (s₁ * (G.cutEdgeCount V₁ V₂ : ℝ) + s₂ * (G.cutEdgeCount V₂ V₃ : ℝ) +
              s₃ * (G.cutEdgeCount V₃ V₁ : ℝ)) +
          ((V₂.card : ℝ) *
              ((G.cutEdgeCount V₁ Z : ℝ) + ((G.induce (Z : Set V)).edgeFinset.card : ℝ)) +
            ((n : ℝ) / 2 - (V₁.card : ℝ) - (Z.card : ℝ)) *
              ((G.cutEdgeCount V₁ V₂ : ℝ) + (G.cutEdgeCount V₂ Z : ℝ))) +
          ((V₁.card : ℝ) *
              ((G.cutEdgeCount V₂ Z : ℝ) + ((G.induce (Z : Set V)).edgeFinset.card : ℝ)) +
            ((n : ℝ) / 2 - (V₂.card : ℝ) - (Z.card : ℝ)) *
              ((G.cutEdgeCount V₁ V₂ : ℝ) + (G.cutEdgeCount V₁ Z : ℝ))) +
          ((V₃.card : ℝ) *
              ((G.cutEdgeCount V₂ Z : ℝ) + ((G.induce (Z : Set V)).edgeFinset.card : ℝ)) +
            ((n : ℝ) / 2 - (V₂.card : ℝ) - (Z.card : ℝ)) *
              ((G.cutEdgeCount V₂ V₃ : ℝ) + (G.cutEdgeCount V₃ Z : ℝ))) +
          ((V₂.card : ℝ) *
              ((G.cutEdgeCount V₃ Z : ℝ) + ((G.induce (Z : Set V)).edgeFinset.card : ℝ)) +
            ((n : ℝ) / 2 - (V₃.card : ℝ) - (Z.card : ℝ)) *
              ((G.cutEdgeCount V₂ V₃ : ℝ) + (G.cutEdgeCount V₂ Z : ℝ))) +
          ((V₁.card : ℝ) *
              ((G.cutEdgeCount V₃ Z : ℝ) + ((G.induce (Z : Set V)).edgeFinset.card : ℝ)) +
            ((n : ℝ) / 2 - (V₃.card : ℝ) - (Z.card : ℝ)) *
              ((G.cutEdgeCount V₃ V₁ : ℝ) + (G.cutEdgeCount V₁ Z : ℝ))) +
          ((V₃.card : ℝ) *
              ((G.cutEdgeCount V₁ Z : ℝ) + ((G.induce (Z : Set V)).edgeFinset.card : ℝ)) +
            ((n : ℝ) / 2 - (V₁.card : ℝ) - (Z.card : ℝ)) *
              ((G.cutEdgeCount V₃ V₁ : ℝ) + (G.cutEdgeCount V₃ Z : ℝ))) =
          ((n : ℝ) - 2 * (Z.card : ℝ)) * (G.edgeFinset.card : ℝ) +
            (n : ℝ) * ((G.induce (Z : Set V)).edgeFinset.card : ℝ) := by
        rw [htot_r]
        have hv₃ : (V₃.card : ℝ) = (n : ℝ) - (V₁.card : ℝ) - (V₂.card : ℝ) - (Z.card : ℝ) := by
          linarith
        simp only [s₁, s₂, s₃]
        rw [hv₃]
        ring
      have hlhs_eq :
          ((n : ℝ) ^ 2 / 18) * (V₂.card : ℝ) + ((n : ℝ) ^ 2 / 18) * (V₁.card : ℝ) +
            ((n : ℝ) ^ 2 / 18) * (V₃.card : ℝ) + ((n : ℝ) ^ 2 / 18) * (V₂.card : ℝ) +
            ((n : ℝ) ^ 2 / 18) * (V₁.card : ℝ) + ((n : ℝ) ^ 2 / 18) * (V₃.card : ℝ) =
          (n : ℝ) ^ 2 * ((n : ℝ) - (Z.card : ℝ)) / 9 := by
        have hv₃ : (V₃.card : ℝ) = (n : ℝ) - (V₁.card : ℝ) - (V₂.card : ℝ) - (Z.card : ℝ) := by
          linarith
        rw [hv₃]
        ring
      linarith
    have hfinal_mul :
        ((n : ℝ) - 2 * (Z.card : ℝ)) *
            (((n : ℝ) * ((n : ℝ) ^ 2 + (n : ℝ) * (Z.card : ℝ) + (Z.card : ℝ) ^ 2)) /
              (3 * ((n : ℝ) + 2 * (Z.card : ℝ)))) ≤
          ((n : ℝ) - 2 * (Z.card : ℝ)) * (G.edgeFinset.card : ℝ) := by
      have hid := three_indep_rational_identity hn_add_2Z_pos
      have hntur := mul_le_mul_of_nonneg_left hturZ hn_r_pos.le
      linarith
    exact le_of_mul_le_mul_left hfinal_mul hn_sub_2Z_pos

end ThreeIndepPartition

/-! ### 3. Almost-Independent Three-Part Partition Bound -/

section AlmostIndepPartition

variable {V : Type*} [Fintype V]

private lemma card_lt_half_of_card_edgeFinset_induce_le
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSparseHalvesExtremal G) (hpos : 0 < Fintype.card V)
    {A : Finset V}
    (hA : ((G.induce (A : Set V)).edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 60) :
    A.card < Fintype.card V / 2 := by
  by_contra hge
  push Not at hge
  obtain ⟨X, hXA, hXcard⟩ := Finset.exists_subset_card_eq hge
  have hXge := hG.card_edgeFinset_induce_ge hXcard
  have hXle : ((G.induce (X : Set V)).edgeFinset.card : ℝ) ≤
      ((G.induce (A : Set V)).edgeFinset.card : ℝ) :=
    Nat.cast_le.mpr (G.card_edgeFinset_induce_mono hXA)
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hpos
  nlinarith

private lemma avg_pair_almost_indep
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSparseHalvesExtremal G) (heven : Even (Fintype.card V))
    {A B : Finset V} (hAB : Disjoint A B)
    (hA_lt : A.card < Fintype.card V / 2)
    (hk_le : Fintype.card V / 2 - A.card ≤ B.card) :
    (B.card : ℝ) *
        ((Fintype.card V : ℝ) ^ 2 - 18 * ((G.induce (A : Set V)).edgeFinset.card : ℝ)) /
        (9 * ((Fintype.card V : ℝ) - 2 * (A.card : ℝ))) ≤
      (G.cutEdgeCount A B : ℝ) +
        (((Fintype.card V : ℝ) / 2 - (A.card : ℝ)) / (B.card : ℝ)) *
          ((G.induce (B : Set V)).edgeFinset.card : ℝ) := by
  classical
  set n : ℕ := Fintype.card V
  obtain ⟨m, hm⟩ := heven
  have hm_eq : n = 2 * m := by omega
  have hdiv : n / 2 = m := by omega
  set k : ℕ := m - A.card
  have hk_ge1 : 1 ≤ k := by omega
  have hk_le_B : k ≤ B.card := by omega
  have hB_pos_nat : 1 ≤ B.card := le_trans hk_ge1 hk_le_B
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB_pos_nat
  have hk_real : (k : ℝ) = (n : ℝ) / 2 - (A.card : ℝ) := by
    have hnR : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm_eq
    have hcast : (k : ℝ) = (m : ℝ) - (A.card : ℝ) := Nat.cast_sub (by omega)
    linarith
  have hT : ∀ T ∈ B.powersetCard k,
      (n : ℝ) ^ 2 / 18 ≤ ((G.induce ((A ∪ T : Finset V) : Set V)).edgeFinset.card : ℝ) := by
    intro T hT
    obtain ⟨hTB, hTcard⟩ := Finset.mem_powersetCard.mp hT
    have hcard : (A ∪ T).card = n / 2 := by
      rw [Finset.card_union_of_disjoint (hAB.mono_right hTB), hTcard, hdiv]
      omega
    exact hG.card_edgeFinset_induce_ge hcard
  have havg :
      (n : ℝ) ^ 2 / 18 ≤
        ((G.induce (A : Set V)).edgeFinset.card : ℝ) +
          ((k : ℝ) / (B.card : ℝ)) * (G.cutEdgeCount A B : ℝ) +
          ((k : ℝ) / (B.card : ℝ)) ^ 2 * ((G.induce (B : Set V)).edgeFinset.card : ℝ) := by
    rcases eq_or_lt_of_le hk_ge1 with hk1 | hk2
    · have h1 := G.le_card_edgeFinset_induce_add_div_cut_of_forall_powersetCard_one hAB hB_pos_nat
        (by simpa [← hk1] using hT)
      have hk_r1 : (k : ℝ) = 1 := by exact_mod_cast hk1.symm
      have hsq_nonneg : 0 ≤ ((k : ℝ) / (B.card : ℝ)) ^ 2 *
          ((G.induce (B : Set V)).edgeFinset.card : ℝ) :=
        mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
      rw [hk_r1] at hsq_nonneg ⊢
      rw [one_div_mul_eq_div]
      linarith
    · have h2 := G.le_card_edgeFinset_induce_add_div_mul_cut_of_forall_powersetCard hAB hk2
        hk_le_B hT
      have hB1_pos : (0 : ℝ) < (B.card : ℝ) - 1 := by
        have h2B : (2 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast (show 2 ≤ B.card by omega)
        linarith
      have hratio :
          (k : ℝ) * ((k : ℝ) - 1) / ((B.card : ℝ) * ((B.card : ℝ) - 1)) ≤
            ((k : ℝ) / (B.card : ℝ)) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ (mul_pos hB_pos hB1_pos) (sq_pos_of_pos hB_pos)]
        have hkB_r : (k : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hk_le_B
        have hdiff :
            (k : ℝ) ^ 2 * ((B.card : ℝ) * ((B.card : ℝ) - 1)) -
              (k : ℝ) * ((k : ℝ) - 1) * (B.card : ℝ) ^ 2 =
            (k : ℝ) * (B.card : ℝ) * ((B.card : ℝ) - (k : ℝ)) := by ring
        have hnonneg : 0 ≤ (k : ℝ) * (B.card : ℝ) * ((B.card : ℝ) - (k : ℝ)) :=
          mul_nonneg (mul_nonneg hk_pos.le hB_pos.le) (sub_nonneg.mpr hkB_r)
        linarith
      have hmul := mul_le_mul_of_nonneg_right hratio
        (Nat.cast_nonneg ((G.induce (B : Set V)).edgeFinset.card))
      linarith
  have hscaled := mul_le_mul_of_nonneg_left
    (show (n : ℝ) ^ 2 / 18 - ((G.induce (A : Set V)).edgeFinset.card : ℝ) ≤
        ((k : ℝ) / (B.card : ℝ)) * (G.cutEdgeCount A B : ℝ) +
          ((k : ℝ) / (B.card : ℝ)) ^ 2 * ((G.induce (B : Set V)).edgeFinset.card : ℝ) by linarith)
    (div_nonneg hB_pos.le hk_pos.le)
  have hden_pos : (0 : ℝ) < 9 * ((n : ℝ) - 2 * (A.card : ℝ)) := by linarith
  have hlhs :
      (B.card : ℝ) / (k : ℝ) *
          ((n : ℝ) ^ 2 / 18 - ((G.induce (A : Set V)).edgeFinset.card : ℝ)) =
        (B.card : ℝ) * ((n : ℝ) ^ 2 - 18 * ((G.induce (A : Set V)).edgeFinset.card : ℝ)) /
          (9 * ((n : ℝ) - 2 * (A.card : ℝ))) := by
    rw [div_mul_eq_mul_div, div_eq_div_iff hk_pos.ne' hden_pos.ne',
      show (n : ℝ) - 2 * (A.card : ℝ) = 2 * (k : ℝ) by linarith]
    ring
  have hrhs :
      (B.card : ℝ) / (k : ℝ) *
          (((k : ℝ) / (B.card : ℝ)) * (G.cutEdgeCount A B : ℝ) +
            ((k : ℝ) / (B.card : ℝ)) ^ 2 * ((G.induce (B : Set V)).edgeFinset.card : ℝ)) =
        (G.cutEdgeCount A B : ℝ) +
          (((n : ℝ) / 2 - (A.card : ℝ)) / (B.card : ℝ)) *
            ((G.induce (B : Set V)).edgeFinset.card : ℝ) := by
    have hinv : (B.card : ℝ) / (k : ℝ) * ((k : ℝ) / (B.card : ℝ)) = 1 := by
      rw [div_mul_div_comm, mul_comm (B.card : ℝ),
        div_self (mul_ne_zero hk_pos.ne' hB_pos.ne')]
    rw [← hk_real, mul_add, ← mul_assoc, hinv, one_mul, sq, ← mul_assoc, ← mul_assoc, hinv,
      one_mul]
  rwa [hlhs, hrhs] at hscaled

private lemma card_edgeFinset_eq_of_three_partition [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A₁ A₂ A₃ : Finset V}
    (h12 : Disjoint A₁ A₂) (h23 : Disjoint A₂ A₃) (h31 : Disjoint A₃ A₁)
    (hcover : A₁ ∪ A₂ ∪ A₃ = Finset.univ) :
    G.edgeFinset.card =
      (G.induce (A₁ : Set V)).edgeFinset.card + (G.induce (A₂ : Set V)).edgeFinset.card +
        (G.induce (A₃ : Set V)).edgeFinset.card +
        G.cutEdgeCount A₁ A₂ + G.cutEdgeCount A₂ A₃ + G.cutEdgeCount A₃ A₁ := by
  have h12_3 : Disjoint (A₁ ∪ A₂) A₃ := Finset.disjoint_union_left.mpr ⟨h31.symm, h23⟩
  rw [← G.card_edgeFinset_induce_univ, ← hcover,
    G.card_edgeFinset_induce_union h12_3,
    G.card_edgeFinset_induce_union h12,
    G.cutEdgeCount_union_left h12 A₃,
    G.cutEdgeCount_comm A₁ A₃]
  omega

private lemma almost_indep_finish {n e₁ e₂ e₃ d₁ d₂ d₃ ω E : ℝ}
    (hn : 0 < n) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (he₃ : 0 ≤ e₃)
    (hω_eq : e₁ + e₂ + e₃ = ω * n ^ 2) (hω_le : ω ≤ 1 / 60)
    (hd_sum : d₁ + d₂ + d₃ = n)
    (hsum_frac :
      n * ((n ^ 2 - 18 * e₁) / d₁ + (n ^ 2 - 18 * e₂) / d₂ + (n ^ 2 - 18 * e₃) / d₃) ≤
        36 * E - 3 * n ^ 2) :
    ((1 / 3 : ℝ) - (29 / 18 : ℝ) * ω) * n ^ 2 ≤ E := by
  have hn2_pos : 0 < n ^ 2 := sq_pos_of_pos hn
  have hω_nn : 0 ≤ ω := by nlinarith
  have he_le60 : e₁ + e₂ + e₃ ≤ n ^ 2 / 60 := by nlinarith
  have hnn₁ : 0 ≤ n ^ 2 - 18 * e₁ := by nlinarith
  have hnn₂ : 0 ≤ n ^ 2 - 18 * e₂ := by nlinarith
  have hnn₃ : 0 ≤ n ^ 2 - 18 * e₃ := by nlinarith
  have hcs := sq_sum_le_sum_div_mul_sum_three
    (x₁ := Real.sqrt (n ^ 2 - 18 * e₁))
    (x₂ := Real.sqrt (n ^ 2 - 18 * e₂))
    (x₃ := Real.sqrt (n ^ 2 - 18 * e₃))
    hd₁ hd₂ hd₃
  rw [Real.sq_sqrt hnn₁, Real.sq_sqrt hnn₂, Real.sq_sqrt hnn₃, hd_sum] at hcs
  have hcs' :
      (Real.sqrt (n ^ 2 - 18 * e₁) + Real.sqrt (n ^ 2 - 18 * e₂) +
          Real.sqrt (n ^ 2 - 18 * e₃)) ^ 2 ≤
        36 * E - 3 * n ^ 2 := by
    linarith
  have hx_sum : 18 * e₁ / n ^ 2 + 18 * e₂ / n ^ 2 + 18 * e₃ / n ^ 2 = 18 * ω := by
    rw [← add_div, ← add_div, show 18 * e₁ + 18 * e₂ + 18 * e₃ = 18 * (e₁ + e₂ + e₃) by ring,
      hω_eq, show 18 * (ω * n ^ 2) = (18 * ω) * n ^ 2 by ring, mul_div_cancel_right₀ _ hn2_pos.ne']
  have hsubadd := two_add_sqrt_sub_three_le
    (x₁ := 18 * e₁ / n ^ 2) (x₂ := 18 * e₂ / n ^ 2) (x₃ := 18 * e₃ / n ^ 2)
    (div_nonneg (by linarith) hn2_pos.le)
    (div_nonneg (by linarith) hn2_pos.le)
    (div_nonneg (by linarith) hn2_pos.le)
    (by linarith)
  rw [hx_sum] at hsubadd
  have hscale_sqrt : ∀ e : ℝ,
      Real.sqrt (n ^ 2 - 18 * e) = n * Real.sqrt (1 - 18 * e / n ^ 2) := by
    intro e
    have heq : n ^ 2 - 18 * e = n ^ 2 * (1 - 18 * e / n ^ 2) := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hn2_pos.ne']
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn.le]
  have hsqrt_ge :
      (2 + Real.sqrt (1 - 18 * ω)) * n ≤
        Real.sqrt (n ^ 2 - 18 * e₁) + Real.sqrt (n ^ 2 - 18 * e₂) +
          Real.sqrt (n ^ 2 - 18 * e₃) := by
    rw [hscale_sqrt e₁, hscale_sqrt e₂, hscale_sqrt e₃]
    have hmul := mul_le_mul_of_nonneg_left hsubadd hn.le
    linarith
  have hlhs_nn : 0 ≤ (2 + Real.sqrt (1 - 18 * ω)) * n :=
    mul_nonneg (by linarith [Real.sqrt_nonneg (1 - 18 * ω)]) hn.le
  have hsq_ge : ((2 + Real.sqrt (1 - 18 * ω)) * n) ^ 2 ≤ 36 * E - 3 * n ^ 2 := by
    nlinarith
  have hlin := one_sub_five_ninths_le_sqrt_one_sub (x := 18 * ω) (by linarith) (by linarith)
  have h18ω : 0 ≤ 1 - 18 * ω := by linarith
  have hexpand :
      ((2 + Real.sqrt (1 - 18 * ω)) * n) ^ 2 =
        (5 - 18 * ω + 4 * Real.sqrt (1 - 18 * ω)) * n ^ 2 := by
    have hsq : Real.sqrt (1 - 18 * ω) ^ 2 = 1 - 18 * ω := Real.sq_sqrt h18ω
    calc ((2 + Real.sqrt (1 - 18 * ω)) * n) ^ 2
        = (4 + Real.sqrt (1 - 18 * ω) ^ 2 + 4 * Real.sqrt (1 - 18 * ω)) * n ^ 2 := by ring
      _ = (5 - 18 * ω + 4 * Real.sqrt (1 - 18 * ω)) * n ^ 2 := by rw [hsq]; ring
  rw [hexpand] at hsq_ge
  nlinarith

/-- **Almost-independent three-part partition edge lower bound.** Let `G` be an even-order
sparse-halves extremal graph and let `A₁, A₂, A₃` partition `Finset.univ` with
`e(A₁) + e(A₂) + e(A₃) = ω * |V|²` for some `ω ≤ 1 / 60`. Then
`((1 / 3) - (29 / 18) * ω) * |V|² ≤ G.edgeFinset.card`. -/
theorem IsSparseHalvesExtremal.card_edgeFinset_ge_of_almost_indep_partition [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSparseHalvesExtremal G) (heven : Even (Fintype.card V))
    {A₁ A₂ A₃ : Finset V}
    (hdisj12 : Disjoint A₁ A₂) (hdisj23 : Disjoint A₂ A₃) (hdisj31 : Disjoint A₃ A₁)
    (hcover : A₁ ∪ A₂ ∪ A₃ = Finset.univ)
    {ω : ℝ}
    (hω_eq : ((G.induce (A₁ : Set V)).edgeFinset.card : ℝ) +
        ((G.induce (A₂ : Set V)).edgeFinset.card : ℝ) +
        ((G.induce (A₃ : Set V)).edgeFinset.card : ℝ) = ω * (Fintype.card V : ℝ) ^ 2)
    (hω_le : ω ≤ 1 / 60) :
    ((1 / 3 : ℝ) - (29 / 18 : ℝ) * ω) * (Fintype.card V : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) := by
  set n : ℕ := Fintype.card V
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · rw [hn0, Nat.cast_zero, zero_pow (by norm_num), mul_zero]
    exact Nat.cast_nonneg _
  · obtain ⟨m, hm⟩ := heven
    have hm_eq : n = 2 * m := by omega
    have hdiv : n / 2 = m := by omega
    have hn_r_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    set e₁ : ℝ := ((G.induce (A₁ : Set V)).edgeFinset.card : ℝ)
    set e₂ : ℝ := ((G.induce (A₂ : Set V)).edgeFinset.card : ℝ)
    set e₃ : ℝ := ((G.induce (A₃ : Set V)).edgeFinset.card : ℝ)
    have he₁_nn : 0 ≤ e₁ := Nat.cast_nonneg _
    have he₂_nn : 0 ≤ e₂ := Nat.cast_nonneg _
    have he₃_nn : 0 ≤ e₃ := Nat.cast_nonneg _
    have he_le60 : e₁ + e₂ + e₃ ≤ (n : ℝ) ^ 2 / 60 := by nlinarith
    have hA₁_lt : A₁.card < n / 2 :=
      card_lt_half_of_card_edgeFinset_induce_le hG hn_pos (by linarith)
    have hA₂_lt : A₂.card < n / 2 :=
      card_lt_half_of_card_edgeFinset_induce_le hG hn_pos (by linarith)
    have hA₃_lt : A₃.card < n / 2 :=
      card_lt_half_of_card_edgeFinset_induce_le hG hn_pos (by linarith)
    have h12_3 : Disjoint (A₁ ∪ A₂) A₃ := Finset.disjoint_union_left.mpr ⟨hdisj31.symm, hdisj23⟩
    have hsum_nat : A₁.card + A₂.card + A₃.card = n := by
      have hcard := congrArg Finset.card hcover
      rw [Finset.card_union_of_disjoint h12_3, Finset.card_union_of_disjoint hdisj12,
        Finset.card_univ] at hcard
      exact hcard
    have hsum_r : (A₁.card : ℝ) + (A₂.card : ℝ) + (A₃.card : ℝ) = (n : ℝ) := by
      exact_mod_cast hsum_nat
    have hA₁_pos : (0 : ℝ) < (A₁.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hA₂_pos : (0 : ℝ) < (A₂.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hA₃_pos : (0 : ℝ) < (A₃.card : ℝ) := Nat.cast_pos.mpr (by omega)
    set d₁ : ℝ := (n : ℝ) - 2 * (A₁.card : ℝ)
    set d₂ : ℝ := (n : ℝ) - 2 * (A₂.card : ℝ)
    set d₃ : ℝ := (n : ℝ) - 2 * (A₃.card : ℝ)
    have hd₁_pos : 0 < d₁ := by
      have hr : 2 * (A₁.card : ℝ) < (n : ℝ) := by exact_mod_cast (show 2 * A₁.card < n by omega)
      linarith
    have hd₂_pos : 0 < d₂ := by
      have hr : 2 * (A₂.card : ℝ) < (n : ℝ) := by exact_mod_cast (show 2 * A₂.card < n by omega)
      linarith
    have hd₃_pos : 0 < d₃ := by
      have hr : 2 * (A₃.card : ℝ) < (n : ℝ) := by exact_mod_cast (show 2 * A₃.card < n by omega)
      linarith
    -- Six pairwise averaging estimates.
    have hp12 : (A₂.card : ℝ) * ((n : ℝ) ^ 2 - 18 * e₁) / (9 * d₁) ≤
        (G.cutEdgeCount A₁ A₂ : ℝ) + (((n : ℝ) / 2 - (A₁.card : ℝ)) / (A₂.card : ℝ)) * e₂ :=
      avg_pair_almost_indep hG ⟨m, hm⟩ hdisj12 hA₁_lt (by omega)
    have hp21 : (A₁.card : ℝ) * ((n : ℝ) ^ 2 - 18 * e₂) / (9 * d₂) ≤
        (G.cutEdgeCount A₁ A₂ : ℝ) + (((n : ℝ) / 2 - (A₂.card : ℝ)) / (A₁.card : ℝ)) * e₁ := by
      simpa only [G.cutEdgeCount_comm A₂ A₁] using
        avg_pair_almost_indep hG ⟨m, hm⟩ hdisj12.symm hA₂_lt (by omega)
    have hp23 : (A₃.card : ℝ) * ((n : ℝ) ^ 2 - 18 * e₂) / (9 * d₂) ≤
        (G.cutEdgeCount A₂ A₃ : ℝ) + (((n : ℝ) / 2 - (A₂.card : ℝ)) / (A₃.card : ℝ)) * e₃ :=
      avg_pair_almost_indep hG ⟨m, hm⟩ hdisj23 hA₂_lt (by omega)
    have hp32 : (A₂.card : ℝ) * ((n : ℝ) ^ 2 - 18 * e₃) / (9 * d₃) ≤
        (G.cutEdgeCount A₂ A₃ : ℝ) + (((n : ℝ) / 2 - (A₃.card : ℝ)) / (A₂.card : ℝ)) * e₂ := by
      simpa only [G.cutEdgeCount_comm A₃ A₂] using
        avg_pair_almost_indep hG ⟨m, hm⟩ hdisj23.symm hA₃_lt (by omega)
    have hp31 : (A₁.card : ℝ) * ((n : ℝ) ^ 2 - 18 * e₃) / (9 * d₃) ≤
        (G.cutEdgeCount A₃ A₁ : ℝ) + (((n : ℝ) / 2 - (A₃.card : ℝ)) / (A₁.card : ℝ)) * e₁ :=
      avg_pair_almost_indep hG ⟨m, hm⟩ hdisj31 hA₃_lt (by omega)
    have hp13 : (A₃.card : ℝ) * ((n : ℝ) ^ 2 - 18 * e₁) / (9 * d₁) ≤
        (G.cutEdgeCount A₃ A₁ : ℝ) + (((n : ℝ) / 2 - (A₁.card : ℝ)) / (A₃.card : ℝ)) * e₃ := by
      simpa only [G.cutEdgeCount_comm A₁ A₃] using
        avg_pair_almost_indep hG ⟨m, hm⟩ hdisj31.symm hA₁_lt (by omega)
    -- Combine the six estimates with the total edge decomposition and rational identity.
    have htot_r :
        (G.edgeFinset.card : ℝ) =
          e₁ + e₂ + e₃ + (G.cutEdgeCount A₁ A₂ : ℝ) + (G.cutEdgeCount A₂ A₃ : ℝ) +
            (G.cutEdgeCount A₃ A₁ : ℝ) := by
      simp only [e₁, e₂, e₃]
      exact_mod_cast card_edgeFinset_eq_of_three_partition G hdisj12 hdisj23 hdisj31 hcover
    have hl1 :
        (A₂.card : ℝ) * ((n : ℝ) ^ 2 - 18 * e₁) / (9 * d₁) +
          (A₃.card : ℝ) * ((n : ℝ) ^ 2 - 18 * e₁) / (9 * d₁) =
        ((n : ℝ) - (A₁.card : ℝ)) * ((n : ℝ) ^ 2 - 18 * e₁) / (9 * d₁) := by
      rw [← add_div, ← add_mul, show (A₂.card : ℝ) + (A₃.card : ℝ) = (n : ℝ) - (A₁.card : ℝ) by
        linarith]
    have hl2 :
        (A₃.card : ℝ) * ((n : ℝ) ^ 2 - 18 * e₂) / (9 * d₂) +
          (A₁.card : ℝ) * ((n : ℝ) ^ 2 - 18 * e₂) / (9 * d₂) =
        ((n : ℝ) - (A₂.card : ℝ)) * ((n : ℝ) ^ 2 - 18 * e₂) / (9 * d₂) := by
      rw [← add_div, ← add_mul, show (A₃.card : ℝ) + (A₁.card : ℝ) = (n : ℝ) - (A₂.card : ℝ) by
        linarith]
    have hl3 :
        (A₁.card : ℝ) * ((n : ℝ) ^ 2 - 18 * e₃) / (9 * d₃) +
          (A₂.card : ℝ) * ((n : ℝ) ^ 2 - 18 * e₃) / (9 * d₃) =
        ((n : ℝ) - (A₃.card : ℝ)) * ((n : ℝ) ^ 2 - 18 * e₃) / (9 * d₃) := by
      rw [← add_div, ← add_mul, show (A₁.card : ℝ) + (A₂.card : ℝ) = (n : ℝ) - (A₃.card : ℝ) by
        linarith]
    have hc1 :
        (((n : ℝ) / 2 - (A₂.card : ℝ)) / (A₁.card : ℝ)) * e₁ +
          (((n : ℝ) / 2 - (A₃.card : ℝ)) / (A₁.card : ℝ)) * e₁ = e₁ := by
      rw [← add_mul, ← add_div,
        show (n : ℝ) / 2 - (A₂.card : ℝ) + ((n : ℝ) / 2 - (A₃.card : ℝ)) = (A₁.card : ℝ) by
          linarith,
        div_self hA₁_pos.ne', one_mul]
    have hc2 :
        (((n : ℝ) / 2 - (A₁.card : ℝ)) / (A₂.card : ℝ)) * e₂ +
          (((n : ℝ) / 2 - (A₃.card : ℝ)) / (A₂.card : ℝ)) * e₂ = e₂ := by
      rw [← add_mul, ← add_div,
        show (n : ℝ) / 2 - (A₁.card : ℝ) + ((n : ℝ) / 2 - (A₃.card : ℝ)) = (A₂.card : ℝ) by
          linarith,
        div_self hA₂_pos.ne', one_mul]
    have hc3 :
        (((n : ℝ) / 2 - (A₂.card : ℝ)) / (A₃.card : ℝ)) * e₃ +
          (((n : ℝ) / 2 - (A₁.card : ℝ)) / (A₃.card : ℝ)) * e₃ = e₃ := by
      rw [← add_mul, ← add_div,
        show (n : ℝ) / 2 - (A₂.card : ℝ) + ((n : ℝ) / 2 - (A₁.card : ℝ)) = (A₃.card : ℝ) by
          linarith,
        div_self hA₃_pos.ne', one_mul]
    have hsum6 :
        ((n : ℝ) - (A₁.card : ℝ)) * ((n : ℝ) ^ 2 - 18 * e₁) / (9 * d₁) +
          ((n : ℝ) - (A₂.card : ℝ)) * ((n : ℝ) ^ 2 - 18 * e₂) / (9 * d₂) +
          ((n : ℝ) - (A₃.card : ℝ)) * ((n : ℝ) ^ 2 - 18 * e₃) / (9 * d₃) ≤
        2 * ((G.cutEdgeCount A₁ A₂ : ℝ) + (G.cutEdgeCount A₂ A₃ : ℝ) +
            (G.cutEdgeCount A₃ A₁ : ℝ)) + (e₁ + e₂ + e₃) := by
      linarith
    have hi1 :
        ((n : ℝ) - (A₁.card : ℝ)) * ((n : ℝ) ^ 2 - 18 * e₁) / (9 * d₁) + e₁ =
          (n : ℝ) ^ 2 / 18 + (n : ℝ) * (((n : ℝ) ^ 2 - 18 * e₁) / d₁) / 18 :=
      almost_indep_rational_identity hd₁_pos.ne'
    have hi2 :
        ((n : ℝ) - (A₂.card : ℝ)) * ((n : ℝ) ^ 2 - 18 * e₂) / (9 * d₂) + e₂ =
          (n : ℝ) ^ 2 / 18 + (n : ℝ) * (((n : ℝ) ^ 2 - 18 * e₂) / d₂) / 18 :=
      almost_indep_rational_identity hd₂_pos.ne'
    have hi3 :
        ((n : ℝ) - (A₃.card : ℝ)) * ((n : ℝ) ^ 2 - 18 * e₃) / (9 * d₃) + e₃ =
          (n : ℝ) ^ 2 / 18 + (n : ℝ) * (((n : ℝ) ^ 2 - 18 * e₃) / d₃) / 18 :=
      almost_indep_rational_identity hd₃_pos.ne'
    have hsum_frac :
        (n : ℝ) * (((n : ℝ) ^ 2 - 18 * e₁) / d₁ + ((n : ℝ) ^ 2 - 18 * e₂) / d₂ +
            ((n : ℝ) ^ 2 - 18 * e₃) / d₃) ≤
          36 * (G.edgeFinset.card : ℝ) - 3 * (n : ℝ) ^ 2 := by
      linarith
    exact almost_indep_finish hn_r_pos hd₁_pos hd₂_pos hd₃_pos he₁_nn he₂_nn he₃_nn
      hω_eq hω_le (by simp only [d₁, d₂, d₃]; linarith) hsum_frac

end AlmostIndepPartition

end Papers.arxiv_2108_07297
