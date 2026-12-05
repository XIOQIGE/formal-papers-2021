module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueheng Zhang, "On the principal
   eigenvector of a graph", arXiv:2107.14421, https://arxiv.org/abs/2107.14421. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14421.Defs
public import Papers.arxiv_2107_14421.RingConstruction
public import PaperLib.Combinatorics.SpectralGraph.PrincipalRatio
import Papers.arxiv_2107_14421.GraphOperations
import Papers.arxiv_2107_14421.Preliminaries
import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Exponential Principal Ratio Jump via Single-Edge Addition

This module proves Theorem `exponential` from Section 4.1 of Yueheng Zhang's "On the principal
eigenvector of a graph" (`arXiv:2107.14421`) in full generality for every `2 ≤ d` and every
`18 * d ^ 3 < n` with `(d - 1) ∣ n` and `Odd (n / (d - 1))`, all under standard Lean axioms:

- For `d = 2` (`Odd n`, `144 < n`), we use the odd cycle `cycleGraph n` with chord `{0, 2}`,
  establishing `16 / 7 ≤ λ₁` via a 5-vertex test vector and deriving exponential growth of the
  principal eigenvector along the symmetric antipodal path.
- For `3 ≤ d`, we introduce the `4 * (d - 1)`-vertex prism-type gadget `prismGadget d` and
  attach it to `P_{2r+1} □ K_{d-1}` via `ringWithGadget`, producing `(2 * r + 5) * (d - 1)`
  vertices for every `r : ℕ` and applying `ringWithGadget_chebyshev_ratio`,
  `ringWithGadget_addEdge_lambda_gt`, and `chebyshevT_gt_exp_of_lower`.

## Main declarations

- **Degree-2 odd-cycle construction**: `cycleChord_principalRatio_gt_exp`.
- **General prism gadget and ring construction (`3 ≤ d`)**: `prismGadget`, `prismGadget_def`,
  `prismRing`, `prismRing_def`, `prismRing_connected`, `prismRing_isRegularOfDegree`,
  `prismRing_dist_two`, `prismRingAddEdge_principalRatio_gt_exp`.
- **Main theorem (`Theorem exponential`)**:
  `exists_regular_addEdge_dist_two_principalRatio_gt_exp`, `exponential_of_bounded_degree`,
  `exists_exponentialSeq_regular_addEdge`.
-/

public section

namespace Papers.arxiv_2107_14421

open Finset
open scoped Matrix

/-! ### Private `Fin` and Spectral Helpers -/

section Helpers

private lemma fin_val_sub_eq_ite {n : ℕ} (a b : Fin n) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else n - b.val + a.val := by
  have ha := a.isLt; have hb := b.isLt
  split_ifs with h
  · rw [Fin.val_sub, show n - b.val + a.val = (a.val - b.val) + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]

private lemma fin_val_add_eq_ite {n : ℕ} (a b : Fin n) :
    (a + b).val = if a.val + b.val < n then a.val + b.val else a.val + b.val - n := by
  have ha := a.isLt; have hb := b.isLt
  split_ifs with h
  · rw [Fin.val_add, Nat.mod_eq_of_lt h]
  · conv_lhs => rw [Fin.val_add, show a.val + b.val = (a.val + b.val - n) + n by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma fin_val_neg_eq_ite {n : ℕ} [NeZero n] (a : Fin n) :
    (-a).val = if a.val = 0 then 0 else n - a.val := by
  rw [Fin.val_neg]
  by_cases ha : a.val = 0
  · have ha0 : a = 0 := Fin.ext ha
    simp [ha0]
  · have ha0 : a ≠ 0 := fun h ↦ ha (congrArg Fin.val h)
    simp [ha, ha0]

private lemma fin_ne_of_val_ne {n : ℕ} {x y : Fin n} (h : x.val ≠ y.val) : x ≠ y :=
  fun heq ↦ h (congrArg Fin.val heq)

private lemma fin_sub_rev_cancel {n : ℕ} (c x y : Fin n) :
    (c - x) - (c - y) = y - x := by
  apply Fin.ext
  have hc := c.isLt; have hx := x.isLt; have hy := y.isLt
  simp only [fin_val_sub_eq_ite]
  split_ifs <;> omega

private lemma adjSpectralRadius_eq_of_eq {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    (h : G₁ = G₂) [d₁ : DecidableRel G₁.Adj] [d₂ : DecidableRel G₂.Adj] :
    G₁.adjSpectralRadius = G₂.adjSpectralRadius := by
  subst h; exact SimpleGraph.adjSpectralRadius_congr d₁ d₂

private lemma principalRatio_eq_of_eq {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    (h : G₁ = G₂) [d₁ : DecidableRel G₁.Adj] [d₂ : DecidableRel G₂.Adj] :
    G₁.principalRatio = G₂.principalRatio := by
  subst h; exact SimpleGraph.principalRatio_congr d₁ d₂

end Helpers

/-! ### 1. Degree-2 Odd Cycle with a Chord (`d = 2`) -/

section DegreeTwoCycle

private lemma cycleGraph_connected_of_ge {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).Connected := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact SimpleGraph.connected_cycleGraph_add_one

private lemma cycleGraph_two_regular_of_ge {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).IsRegularOfDegree 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact fun _ ↦ SimpleGraph.cycleGraph_degree_three_le

private lemma fin_vals_add_two {m : ℕ} (hm : 3 ≤ m) :
    ((0 : Fin (m + 2))).val = 0 ∧ ((1 : Fin (m + 2))).val = 1 ∧ ((2 : Fin (m + 2))).val = 2 := by
  refine ⟨by change 0 % (m + 2) = 0; simp, ?_, ?_⟩
  · change 1 % (m + 2) = 1; exact Nat.mod_eq_of_lt (by omega)
  · change 2 % (m + 2) = 2; exact Nat.mod_eq_of_lt (by omega)

private lemma cycleGraph_zero_two_not_adj {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    ¬ (SimpleGraph.cycleGraph n).Adj 0 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨h0, h1, h2⟩ := fin_vals_add_two (by omega : 3 ≤ m)
  rw [SimpleGraph.cycleGraph_adj]
  rintro (h | h) <;>
    (have hv := congrArg Fin.val h;
     simp only [fin_val_sub_eq_ite, h0, h1, h2] at hv;
     split_ifs at hv <;> omega)

private lemma cycleGraph_dist_zero_two {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    (SimpleGraph.cycleGraph n).dist 0 2 = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨h0, h1, h2⟩ := fin_vals_add_two (by omega : 3 ≤ m)
  have h01 : (SimpleGraph.cycleGraph (m + 2)).Adj 0 1 := by
    rw [SimpleGraph.cycleGraph_adj]; right; exact sub_zero 1
  have h12 : (SimpleGraph.cycleGraph (m + 2)).Adj 1 2 := by
    rw [SimpleGraph.cycleGraph_adj]; right
    apply Fin.ext; simp only [fin_val_sub_eq_ite, h1, h2]; split_ifs <;> omega
  have hle : (SimpleGraph.cycleGraph (m + 2)).dist 0 2 ≤ 2 :=
    SimpleGraph.dist_le (SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 .nil))
  have hne0 : (SimpleGraph.cycleGraph (m + 2)).dist 0 2 ≠ 0 := by
    intro hd0
    have heq := (SimpleGraph.Reachable.dist_eq_zero_iff
      (SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 .nil)).reachable).mp hd0
    have hv := congrArg Fin.val heq
    rw [h0, h2] at hv; omega
  have hne1 : (SimpleGraph.cycleGraph (m + 2)).dist 0 2 ≠ 1 :=
    mt SimpleGraph.dist_eq_one_iff_adj.mp (cycleGraph_zero_two_not_adj hn)
  omega

private lemma cycleChord_neighborFinset_zero {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    (addEdge (SimpleGraph.cycleGraph n) 0 2).neighborFinset 0 = {2, -1, 1} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨h0, _, h2⟩ := fin_vals_add_two (by omega : 3 ≤ m)
  have h02 : (0 : Fin (m + 2)) ≠ 2 := fin_ne_of_val_ne (by rw [h0, h2]; omega)
  ext y
  rw [SimpleGraph.mem_neighborFinset, addEdge_adj, ← SimpleGraph.mem_neighborFinset,
    SimpleGraph.cycleGraph_neighborFinset, zero_sub, zero_add]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | ⟨_, ⟨_, rfl⟩ | ⟨hzero, _⟩⟩)
    · exact h.elim (fun h1' ↦ Or.inr (Or.inl h1')) (fun h2' ↦ Or.inr (Or.inr h2'))
    · exact Or.inl rfl
    · exact absurd hzero h02
  · rintro (rfl | rfl | rfl)
    · right; exact ⟨h02, Or.inl (by simp)⟩
    · left; exact Or.inl rfl
    · left; exact Or.inr rfl

private lemma cycleChord_neighborFinset_two {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    (addEdge (SimpleGraph.cycleGraph n) 0 2).neighborFinset 2 = {0, 1, 3} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨h0, h1, h2⟩ := fin_vals_add_two (by omega : 3 ≤ m)
  have h3 : ((3 : Fin (m + 2))).val = 3 := by
    change 3 % (m + 2) = 3; exact Nat.mod_eq_of_lt (by omega)
  have h21 : (2 : Fin (m + 2)) - 1 = 1 := by
    apply Fin.ext; simp only [fin_val_sub_eq_ite, h1, h2]; split_ifs <;> omega
  have h23 : (2 : Fin (m + 2)) + 1 = 3 := by
    apply Fin.ext; simp only [fin_val_add_eq_ite, h1, h2, h3]; split_ifs <;> omega
  have h02 : (0 : Fin (m + 2)) ≠ 2 := fin_ne_of_val_ne (by rw [h0, h2]; omega)
  ext y
  rw [SimpleGraph.mem_neighborFinset, addEdge_adj, ← SimpleGraph.mem_neighborFinset,
    SimpleGraph.cycleGraph_neighborFinset, h21, h23]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | ⟨_, ⟨h20, _⟩ | ⟨_, rfl⟩⟩)
    · exact h.elim (fun h1' ↦ Or.inr (Or.inl h1')) (fun h3' ↦ Or.inr (Or.inr h3'))
    · exact absurd h20.symm h02
    · exact Or.inl rfl
  · rintro (rfl | rfl | rfl)
    · right; exact ⟨h02, Or.inr (by simp)⟩
    · left; exact Or.inl rfl
    · left; exact Or.inr rfl

private lemma cycleChord_neighborFinset_of_ne {n : ℕ} [NeZero n] (hn : 5 ≤ n) {x : Fin n}
    (hx0 : x ≠ 0) (hx2 : x ≠ 2) :
    (addEdge (SimpleGraph.cycleGraph n) 0 2).neighborFinset x = {x - 1, x + 1} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  ext y
  rw [SimpleGraph.mem_neighborFinset, addEdge_adj, ← SimpleGraph.mem_neighborFinset,
    SimpleGraph.cycleGraph_neighborFinset]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | ⟨_, ⟨hx, _⟩ | ⟨hx, _⟩⟩)
    · exact h
    · exact absurd hx hx0
    · exact absurd hx hx2
  · exact Or.inl

private lemma sum_five_distinct {n : ℕ} [NeZero n] (hn : 5 ≤ n) (f : Fin n → ℝ)
    (hzero : ∀ i : Fin n, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ -1 → f i = 0) :
    ∑ i : Fin n, f i = f 0 + f 1 + f 2 + f 3 + f (-1) := by
  have h0 : ((0 : Fin n)).val = 0 := by change 0 % n = 0; simp
  have h1 : ((1 : Fin n)).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
  have h2 : ((2 : Fin n)).val = 2 := by change 2 % n = 2; exact Nat.mod_eq_of_lt (by omega)
  have h3 : ((3 : Fin n)).val = 3 := by change 3 % n = 3; exact Nat.mod_eq_of_lt (by omega)
  have hn1 : ((-1 : Fin n)).val = n - 1 := by rw [fin_val_neg_eq_ite, h1]; simp
  have h01 : (0 : Fin n) ≠ 1 := fin_ne_of_val_ne (by rw [h0, h1]; omega)
  have h02 : (0 : Fin n) ≠ 2 := fin_ne_of_val_ne (by rw [h0, h2]; omega)
  have h03 : (0 : Fin n) ≠ 3 := fin_ne_of_val_ne (by rw [h0, h3]; omega)
  have h0m : (0 : Fin n) ≠ -1 := fin_ne_of_val_ne (by rw [h0, hn1]; omega)
  have h12 : (1 : Fin n) ≠ 2 := fin_ne_of_val_ne (by rw [h1, h2]; omega)
  have h13 : (1 : Fin n) ≠ 3 := fin_ne_of_val_ne (by rw [h1, h3]; omega)
  have h1m : (1 : Fin n) ≠ -1 := fin_ne_of_val_ne (by rw [h1, hn1]; omega)
  have h23 : (2 : Fin n) ≠ 3 := fin_ne_of_val_ne (by rw [h2, h3]; omega)
  have h2m : (2 : Fin n) ≠ -1 := fin_ne_of_val_ne (by rw [h2, hn1]; omega)
  have h3m : (3 : Fin n) ≠ -1 := fin_ne_of_val_ne (by rw [h3, hn1]; omega)
  let S : Finset (Fin n) := {0, 1, 2, 3, -1}
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact hzero i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2)]
  have hm0 : (0 : Fin n) ∉ ({1, 2, 3, -1} : Finset (Fin n)) := by simp [h01, h02, h03, h0m]
  have hm1 : (1 : Fin n) ∉ ({2, 3, -1} : Finset (Fin n)) := by simp [h12, h13, h1m]
  have hm2 : (2 : Fin n) ∉ ({3, -1} : Finset (Fin n)) := by simp [h23, h2m]
  have hm3 : (3 : Fin n) ∉ ({-1} : Finset (Fin n)) := by simp [h3m]
  dsimp [S]
  rw [Finset.sum_insert hm0, Finset.sum_insert hm1, Finset.sum_insert hm2,
    Finset.sum_insert hm3, Finset.sum_singleton]
  ring

private lemma cycleChord_lambda_ge {n : ℕ} [NeZero n] (hn : 6 ≤ n) :
    (16 / 7 : ℝ) ≤ (addEdge (SimpleGraph.cycleGraph n) 0 2).adjSpectralRadius := by
  classical
  let G' := addEdge (SimpleGraph.cycleGraph n) 0 2
  let c : Fin n → ℝ := fun i ↦
    if i = 0 ∨ i = 1 ∨ i = 2 then 2 else if i = 3 ∨ i = -1 then 1 else 0
  have hc_ne : c ≠ 0 := fun h ↦ by
    have := congrFun h 0
    simp [c] at this
  have h0 : ((0 : Fin n)).val = 0 := by change 0 % n = 0; simp
  have h1 : ((1 : Fin n)).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
  have h2 : ((2 : Fin n)).val = 2 := by change 2 % n = 2; exact Nat.mod_eq_of_lt (by omega)
  have h3 : ((3 : Fin n)).val = 3 := by change 3 % n = 3; exact Nat.mod_eq_of_lt (by omega)
  have h4 : ((4 : Fin n)).val = 4 := by change 4 % n = 4; exact Nat.mod_eq_of_lt (by omega)
  have hn1 : ((-1 : Fin n)).val = n - 1 := by rw [fin_val_neg_eq_ite, h1]; simp
  have hn2 : ((-2 : Fin n)).val = n - 2 := by rw [fin_val_neg_eq_ite, h2]; simp
  have h30 : (3 : Fin n) ≠ 0 := fin_ne_of_val_ne (by rw [h3, h0]; omega)
  have h31 : (3 : Fin n) ≠ 1 := fin_ne_of_val_ne (by rw [h3, h1]; omega)
  have h32 : (3 : Fin n) ≠ 2 := fin_ne_of_val_ne (by rw [h3, h2]; omega)
  have h0m : (0 : Fin n) ≠ -1 := fin_ne_of_val_ne (by rw [h0, hn1]; omega)
  have h1m : (1 : Fin n) ≠ -1 := fin_ne_of_val_ne (by rw [h1, hn1]; omega)
  have h2m : (2 : Fin n) ≠ -1 := fin_ne_of_val_ne (by rw [h2, hn1]; omega)
  have h40 : (4 : Fin n) ≠ 0 := fin_ne_of_val_ne (by rw [h4, h0]; omega)
  have h41 : (4 : Fin n) ≠ 1 := fin_ne_of_val_ne (by rw [h4, h1]; omega)
  have h42 : (4 : Fin n) ≠ 2 := fin_ne_of_val_ne (by rw [h4, h2]; omega)
  have h43 : (4 : Fin n) ≠ 3 := fin_ne_of_val_ne (by rw [h4, h3]; omega)
  have h4m : (4 : Fin n) ≠ -1 := fin_ne_of_val_ne (by rw [h4, hn1]; omega)
  have hn2_0 : (-2 : Fin n) ≠ 0 := fin_ne_of_val_ne (by rw [hn2, h0]; omega)
  have hn2_1 : (-2 : Fin n) ≠ 1 := fin_ne_of_val_ne (by rw [hn2, h1]; omega)
  have hn2_2 : (-2 : Fin n) ≠ 2 := fin_ne_of_val_ne (by rw [hn2, h2]; omega)
  have hn2_3 : (-2 : Fin n) ≠ 3 := fin_ne_of_val_ne (by rw [hn2, h3]; omega)
  have hn2_m1 : (-2 : Fin n) ≠ -1 := fin_ne_of_val_ne (by rw [hn2, hn1]; omega)
  have hc0 : c 0 = 2 := by simp [c]
  have hc1 : c 1 = 2 := by simp [c]
  have hc2 : c 2 = 2 := by simp [c]
  have hc3 : c 3 = 1 := by simp [c, h30, h31, h32]
  have hcm1 : c (-1) = 1 := by simp [c, h0m.symm, h1m.symm, h2m.symm]
  have hc4 : c 4 = 0 := by simp [c, h40, h41, h42, h43, h4m]
  have hcm2 : c (-2) = 0 := by simp [c, hn2_0, hn2_1, hn2_2, hn2_3, hn2_m1]
  have hdot : c ⬝ᵥ c = 14 := by
    change ∑ i : Fin n, c i * c i = 14
    rw [sum_five_distinct (by omega) (fun i ↦ c i * c i) (fun i h0' h1' h2' h3' hm1' ↦ by
      have hci : c i = 0 := by simp [c, h0', h1', h2', h3', hm1']
      simp [hci])]
    rw [hc0, hc1, hc2, hc3, hcm1]; norm_num
  have h01 : (0 : Fin n) ≠ 1 := fin_ne_of_val_ne (by rw [h0, h1]; omega)
  have h02 : (0 : Fin n) ≠ 2 := fin_ne_of_val_ne (by rw [h0, h2]; omega)
  have h03 : (0 : Fin n) ≠ 3 := fin_ne_of_val_ne (by rw [h0, h3]; omega)
  have h12 : (1 : Fin n) ≠ 2 := fin_ne_of_val_ne (by rw [h1, h2]; omega)
  have h13 : (1 : Fin n) ≠ 3 := fin_ne_of_val_ne (by rw [h1, h3]; omega)
  have hmul0 : (G'.adjMatrix ℝ *ᵥ c) 0 = 5 := by
    rw [adjMatrix_mulVec_apply_sum, cycleChord_neighborFinset_zero (by omega)]
    have h2mem : (2 : Fin n) ∉ ({-1, 1} : Finset (Fin n)) := by simp [h2m, h12.symm]
    rw [Finset.sum_insert h2mem, Finset.sum_pair h1m.symm, hc2, hcm1, hc1]; norm_num
  have hmul1 : (G'.adjMatrix ℝ *ᵥ c) 1 = 4 := by
    have h1m1 : (1 : Fin n) - 1 = 0 :=
      Fin.ext (by simp only [fin_val_sub_eq_ite, h0, h1]; split_ifs <;> omega)
    have h1p1 : (1 : Fin n) + 1 = 2 :=
      Fin.ext (by simp only [fin_val_add_eq_ite, h1, h2]; split_ifs <;> omega)
    rw [adjMatrix_mulVec_apply_sum, cycleChord_neighborFinset_of_ne (by omega) h01.symm h12,
      h1m1, h1p1, Finset.sum_pair h02, hc0, hc2]
    norm_num
  have hmul2 : (G'.adjMatrix ℝ *ᵥ c) 2 = 5 := by
    rw [adjMatrix_mulVec_apply_sum, cycleChord_neighborFinset_two (by omega)]
    have h0mem : (0 : Fin n) ∉ ({1, 3} : Finset (Fin n)) := by simp [h01, h03]
    rw [Finset.sum_insert h0mem, Finset.sum_pair h13, hc0, hc1, hc3]; norm_num
  have hmul3 : (G'.adjMatrix ℝ *ᵥ c) 3 = 2 := by
    have h3m1 : (3 : Fin n) - 1 = 2 :=
      Fin.ext (by simp only [fin_val_sub_eq_ite, h1, h2, h3]; split_ifs <;> omega)
    have h3p1 : (3 : Fin n) + 1 = 4 :=
      Fin.ext (by simp only [fin_val_add_eq_ite, h1, h3, h4]; split_ifs <;> omega)
    rw [adjMatrix_mulVec_apply_sum, cycleChord_neighborFinset_of_ne (by omega) h30 h32,
      h3m1, h3p1, Finset.sum_pair h42.symm, hc2, hc4]
    norm_num
  have hmulm1 : (G'.adjMatrix ℝ *ᵥ c) (-1) = 2 := by
    have hm1m1 : (-1 : Fin n) - 1 = -2 := by
      apply Fin.ext
      simp only [fin_val_sub_eq_ite, hn1, hn2, h1]; split_ifs <;> omega
    have hm1p1 : (-1 : Fin n) + 1 = 0 := by
      apply Fin.ext
      simp only [fin_val_add_eq_ite, hn1, h1, h0]; split_ifs <;> omega
    rw [adjMatrix_mulVec_apply_sum, cycleChord_neighborFinset_of_ne (by omega) h0m.symm h2m.symm,
      hm1m1, hm1p1, Finset.sum_pair hn2_0, hcm2, hc0]
    norm_num
  have hquad : c ⬝ᵥ (G'.adjMatrix ℝ *ᵥ c) = 32 := by
    change ∑ i : Fin n, c i * (G'.adjMatrix ℝ *ᵥ c) i = 32
    rw [sum_five_distinct (by omega) (fun i ↦ c i * (G'.adjMatrix ℝ *ᵥ c) i)
      (fun i h0' h1' h2' h3' hm1' ↦ by
        have hci : c i = 0 := by simp [c, h0', h1', h2', h3', hm1']
        simp [hci])]
    rw [hc0, hc1, hc2, hc3, hcm1, hmul0, hmul1, hmul2, hmul3, hmulm1]; norm_num
  refine SimpleGraph.le_adjSpectralRadius_of_dotProduct_mulVec hc_ne ?_
  rw [hdot, hquad]; norm_num

private def cycleChordReflectIso {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    addEdge (SimpleGraph.cycleGraph n) 0 2 ≃g
      addEdge (SimpleGraph.cycleGraph n) 0 2 where
  toFun i := 2 - i
  invFun i := 2 - i
  left_inv i := by
    have h2 : ((2 : Fin n)).val = 2 := by change 2 % n = 2; exact Nat.mod_eq_of_lt (by omega)
    apply Fin.ext; simp only [fin_val_sub_eq_ite, h2]; split_ifs <;> omega
  right_inv i := by
    have h2 : ((2 : Fin n)).val = 2 := by change 2 % n = 2; exact Nat.mod_eq_of_lt (by omega)
    apply Fin.ext; simp only [fin_val_sub_eq_ite, h2]; split_ifs <;> omega
  map_rel_iff' {x y} := by
    have h0 : ((0 : Fin n)).val = 0 := by change 0 % n = 0; simp
    have h2 : ((2 : Fin n)).val = 2 := by change 2 % n = 2; exact Nat.mod_eq_of_lt (by omega)
    have hs1 : (2 - x) - (2 - y) = y - x := fin_sub_rev_cancel 2 x y
    have hs2 : (2 - y) - (2 - x) = x - y := fin_sub_rev_cancel 2 y x
    have hx0 : (2 : Fin n) - x = 0 ↔ x = 2 := by
      rw [sub_eq_iff_eq_add, zero_add, eq_comm]
    have hx2 : (2 : Fin n) - x = 2 ↔ x = 0 := by
      simp only [Fin.ext_iff, fin_val_sub_eq_ite, h0, h2]
      have hx := x.isLt; split_ifs <;> omega
    have hy0 : (2 : Fin n) - y = 0 ↔ y = 2 := by
      rw [sub_eq_iff_eq_add, zero_add, eq_comm]
    have hy2 : (2 : Fin n) - y = 2 ↔ y = 0 := by
      simp only [Fin.ext_iff, fin_val_sub_eq_ite, h0, h2]
      have hy := y.isLt; split_ifs <;> omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    change (addEdge (SimpleGraph.cycleGraph (m + 2)) 0 2).Adj (2 - x) (2 - y) ↔
      (addEdge (SimpleGraph.cycleGraph (m + 2)) 0 2).Adj x y
    simp only [addEdge_adj, SimpleGraph.cycleGraph_adj, hs1, hs2, hx0, hx2, hy0, hy2]
    exact or_congr or_comm (and_congr Iff.rfl or_comm)

/-- For `d = 2`, `144 < n`, and `Odd n`, `cycleGraph n + {0, 2}` has principal ratio strictly
above `exp (n / 144)`. -/
theorem cycleChord_principalRatio_gt_exp {n : ℕ} (hn : 144 < n) (hodd : Odd n) :
    Real.exp ((n : ℝ) / (18 * (2 : ℝ) ^ 3)) <
      (addEdge (SimpleGraph.cycleGraph n) ⟨0, by omega⟩ ⟨2, by omega⟩).principalRatio := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨m, hm⟩ := hodd
  have hm_ge : 72 ≤ m := by omega
  have h0 : ((0 : Fin n)).val = 0 := by change 0 % n = 0; simp
  have h1 : ((1 : Fin n)).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
  have h2 : ((2 : Fin n)).val = 2 := by change 2 % n = 2; exact Nat.mod_eq_of_lt (by omega)
  have h0eq : (⟨0, by omega⟩ : Fin n) = 0 := Fin.ext (by rw [h0])
  have h2eq : (⟨2, by omega⟩ : Fin n) = 2 := Fin.ext (by rw [h2])
  let G' := addEdge (SimpleGraph.cycleGraph n) 0 2
  have hG'_conn : G'.Connected :=
    Connected.addEdge (cycleGraph_connected_of_ge (by omega)) 0 2
  let q := G'.principalEigenvector
  let lam := G'.adjSpectralRadius
  have hlam : (16 / 7 : ℝ) ≤ lam := by
    simpa [lam, G', SimpleGraph.adjSpectralRadius_congr] using
      cycleChord_lambda_ge (n := n) (by omega)
  let v : ℕ → Fin n := fun k ↦ ⟨(m + 2 + k) % n, Nat.mod_lt _ (by omega)⟩
  let b : ℕ → ℝ := fun k ↦ q (v k)
  have hb_pos : ∀ k, 0 < b k := fun k ↦ hG'_conn.principalEigenvector_pos (v k)
  have hv_val : ∀ {k : ℕ}, k ≤ m - 2 → (v k).val = m + 2 + k := fun {k} hk ↦
    Nat.mod_eq_of_lt (by omega)
  have hv_ne0 : ∀ {k : ℕ}, k ≤ m - 2 → v k ≠ 0 := fun {k} hk h ↦ by
    have hv := congrArg Fin.val h
    rw [hv_val hk, h0] at hv; omega
  have hv_ne2 : ∀ {k : ℕ}, k ≤ m - 2 → v k ≠ 2 := fun {k} hk h ↦ by
    have hv := congrArg Fin.val h
    rw [hv_val hk, h2] at hv; omega
  have hv_succ : ∀ {k : ℕ}, k + 1 ≤ m - 1 → v k + 1 = v (k + 1) := fun {k} hk ↦ by
    apply Fin.ext
    rw [Fin.val_add, h1]
    dsimp [v]
    rw [Nat.mod_add_mod, add_assoc]
  have hv_pred : ∀ {k : ℕ}, 1 ≤ k → k ≤ m - 2 → v k - 1 = v (k - 1) := fun {k} hk1 hk2 ↦ by
    apply Fin.ext
    simp only [fin_val_sub_eq_ite, h1, hv_val hk2, hv_val (k := k - 1) (by omega)]
    split_ifs <;> omega
  have hv_nbr_diff : ∀ x : Fin n, x - 1 ≠ x + 1 := fun x h ↦ by
    have hv := congrArg Fin.val h
    simp only [fin_val_sub_eq_ite, fin_val_add_eq_ite, h1] at hv
    have hx := x.isLt
    split_ifs at hv <;> omega
  have heq_step : ∀ {k : ℕ}, k ≤ m - 2 → lam * b k = q (v k - 1) + q (v k + 1) := by
    intro k hk
    have hsum := hG'_conn.sum_neighborFinset_principalEigenvector (v k)
    have hnb : G'.neighborFinset (v k) = {v k - 1, v k + 1} :=
      cycleChord_neighborFinset_of_ne (by omega) (hv_ne0 hk) (hv_ne2 hk)
    rw [hnb, Finset.sum_pair (hv_nbr_diff (v k))] at hsum
    exact hsum.symm
  have hb0_eq : lam * b 0 = b 0 + b 1 := by
    have h0' := heq_step (k := 0) (by omega)
    let iso : G' ≃g G' := cycleChordReflectIso (by omega : 5 ≤ n)
    have hsym := hG'_conn.principalEigenvector_comp_aut iso (v 0)
    have hiso_v0 : iso (v 0) = v 0 - 1 := by
      change (2 : Fin n) - v 0 = v 0 - 1
      apply Fin.ext
      simp only [fin_val_sub_eq_ite, h1, h2, hv_val (k := 0) (by omega)]
      split_ifs <;> omega
    have hq0 : q (v 0 - 1) = b 0 := by rw [← hiso_v0]; exact hsym
    have hq1 : q (v 0 + 1) = b 1 := by rw [hv_succ (by omega)]
    rw [hq0, hq1] at h0'; exact h0'
  have hb_step : ∀ {k : ℕ}, 1 ≤ k → k ≤ m - 2 → lam * b k = b (k - 1) + b (k + 1) := by
    intro k hk1 hk2
    have hk := heq_step hk2
    rw [hv_pred hk1 hk2, hv_succ (by omega)] at hk
    exact hk
  have hrec : ∀ k : ℕ, k ≤ m - 2 →
      (13 / 21 : ℝ) * (3 / 2 : ℝ) ^ k * b 0 ≤ b (k + 1) - (2 / 3 : ℝ) * b k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [pow_zero, mul_one, zero_add]
      have : b 1 - (2 / 3 : ℝ) * b 0 = (lam - 5 / 3) * b 0 := by linarith
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) (hb_pos 0).le
    | succ k ih =>
      intro hk
      have ihk := ih (by omega)
      have hs := hb_step (k := k + 1) (by omega) hk
      simp only [Nat.add_sub_cancel] at hs
      have hlam_ge : (3 / 2 : ℝ) ≤ lam - 2 / 3 := by linarith
      have hmul : (3 / 2 : ℝ) * b (k + 1) ≤ (lam - 2 / 3) * b (k + 1) :=
        mul_le_mul_of_nonneg_right hlam_ge (hb_pos (k + 1)).le
      have hdiff : (3 / 2 : ℝ) * (b (k + 1) - (2 / 3 : ℝ) * b k) ≤
          b (k + 2) - (2 / 3 : ℝ) * b (k + 1) := by
        linarith
      calc (13 / 21 : ℝ) * (3 / 2 : ℝ) ^ (k + 1) * b 0
          = (3 / 2 : ℝ) * ((13 / 21 : ℝ) * (3 / 2 : ℝ) ^ k * b 0) := by ring
        _ ≤ (3 / 2 : ℝ) * (b (k + 1) - (2 / 3 : ℝ) * b k) :=
            mul_le_mul_of_nonneg_left ihk (by norm_num)
        _ ≤ b (k + 2) - (2 / 3 : ℝ) * b (k + 1) := hdiff
  have hvm1 : v (m - 1) = 0 := by
    apply Fin.ext
    dsimp [v]
    rw [show m + 2 + (m - 1) = n by omega, Nat.mod_self]
  have hlast := hrec (m - 2) le_rfl
  rw [show m - 2 + 1 = m - 1 by omega] at hlast
  have hratio_gt : (13 / 21 : ℝ) * (3 / 2 : ℝ) ^ (m - 2) < G'.principalRatio := by
    have hlt : (13 / 21 : ℝ) * (3 / 2 : ℝ) ^ (m - 2) * b 0 < b (m - 1) := by
      linarith [hb_pos (m - 2)]
    have hdiv : (13 / 21 : ℝ) * (3 / 2 : ℝ) ^ (m - 2) < b (m - 1) / b 0 :=
      (lt_div_iff₀ (hb_pos 0)).mpr hlt
    have hle : b (m - 1) / b 0 ≤ G'.principalRatio := by
      simpa [b, hvm1] using hG'_conn.div_le_principalRatio 0 (v 0)
    exact hdiv.trans_le hle
  have hexp_lt : Real.exp ((n : ℝ) / (18 * (2 : ℝ) ^ 3)) <
      (13 / 21 : ℝ) * (3 / 2 : ℝ) ^ (m - 2) := by
    have hexp1_lt : Real.exp 1 < (27 / 8 : ℝ) :=
      Real.exp_one_lt_d9.trans (by norm_num)
    have hpow : (Real.exp (((m - 2 : ℕ) : ℝ) / 3)) ^ 3 < ((3 / 2 : ℝ) ^ (m - 2)) ^ 3 := by
      calc (Real.exp (((m - 2 : ℕ) : ℝ) / 3)) ^ 3
          = Real.exp (3 * (((m - 2 : ℕ) : ℝ) / 3)) := by rw [← Real.exp_nat_mul]; norm_num
        _ = Real.exp (((m - 2 : ℕ) : ℝ) * 1) := by ring_nf
        _ = (Real.exp 1) ^ (m - 2) := by rw [Real.exp_nat_mul]
        _ < (27 / 8 : ℝ) ^ (m - 2) :=
            pow_lt_pow_left₀ hexp1_lt (Real.exp_pos 1).le (by omega)
        _ = ((3 / 2 : ℝ) ^ 3) ^ (m - 2) := by norm_num
        _ = ((3 / 2 : ℝ) ^ (m - 2)) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]
    have hbase_lt : Real.exp (((m - 2 : ℕ) : ℝ) / 3) < (3 / 2 : ℝ) ^ (m - 2) :=
      lt_of_pow_lt_pow_left₀ 3 (pow_nonneg (by norm_num) _) hpow
    have h2_lt : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
    have hinv_lt : (Real.exp 1)⁻¹ < 13 / 21 := by
      have h := inv_strictAnti₀ two_pos h2_lt
      linarith
    have hconst : Real.exp (((m - 2 : ℕ) : ℝ) / 3 - 1) <
        (13 / 21 : ℝ) * (3 / 2 : ℝ) ^ (m - 2) := by
      rw [Real.exp_sub, div_eq_inv_mul]
      exact mul_lt_mul' hinv_lt.le hbase_lt (Real.exp_pos _).le (by norm_num)
    have harg_lt : (n : ℝ) / (18 * (2 : ℝ) ^ 3) < ((m - 2 : ℕ) : ℝ) / 3 - 1 := by
      have hm_sub : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
      have hn_cast : (n : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
      have hm_real : (72 : ℝ) ≤ m := by exact_mod_cast hm_ge
      rw [hm_sub, hn_cast]; linarith
    exact (Real.exp_lt_exp.mpr harg_lt).trans hconst
  have hG_eq : G' = addEdge (SimpleGraph.cycleGraph n) ⟨0, by omega⟩ ⟨2, by omega⟩ := by
    rw [h0eq, h2eq]
  exact (hexp_lt.trans hratio_gt).trans_eq (principalRatio_eq_of_eq hG_eq)

end DegreeTwoCycle

/-! ### 2. Prism-Type Gadget and Ring Construction (`3 ≤ d`) -/

section PrismRing

/-- Prism-type gadget `G₂` (`3 ≤ d`) on two `(2d - 3)`-vertex circulants `Fin (2d - 3) × Fin 2`
with step width `(d - 1) / 2` and cross-width `(d + 1) % 2`, plus two dangling vertices `Fin 2`.
It has `4 * (d - 1)` vertices total, degree `1` at the dangling vertices, and degree `d`
elsewhere. -/
def prismGadget (d : ℕ) : SimpleGraph ((Fin (2 * d - 3) × Fin 2) ⊕ Fin 2) where
  Adj x y := match x, y with
    | .inl (i, b₁), .inl (j, b₂) =>
      if b₁ = b₂ then i ≠ j ∧ ((j - i).val ≤ (d - 1) / 2 ∨ (i - j).val ≤ (d - 1) / 2)
      else if b₁ = 0 then (j - i).val ≤ (d + 1) % 2 ∧ ¬ (i.val = 0 ∧ j.val = 0)
      else (i - j).val ≤ (d + 1) % 2 ∧ ¬ (j.val = 0 ∧ i.val = 0)
    | .inl (i, b), .inr l => i.val = 0 ∧ b = l
    | .inr l, .inl (i, b) => i.val = 0 ∧ b = l
    | .inr _, .inr _ => False
  symm.symm x y h := by
    rcases x with ⟨i, b₁⟩ | l₁ <;> rcases y with ⟨j, b₂⟩ | l₂
    · dsimp at h ⊢
      fin_cases b₁ <;> fin_cases b₂ <;> simp_all [ne_comm, or_comm]
    · exact h
    · exact h
    · exact h
  loopless.irrefl x h := by
    rcases x with ⟨i, b⟩ | l <;> simp_all

/-- Definitional unfolding of `prismGadget`. -/
theorem prismGadget_def (d : ℕ) :
    prismGadget d =
      { Adj := fun x y ↦ match x, y with
          | .inl (i, b₁), .inl (j, b₂) =>
            if b₁ = b₂ then i ≠ j ∧ ((j - i).val ≤ (d - 1) / 2 ∨ (i - j).val ≤ (d - 1) / 2)
            else if b₁ = 0 then (j - i).val ≤ (d + 1) % 2 ∧ ¬ (i.val = 0 ∧ j.val = 0)
            else (i - j).val ≤ (d + 1) % 2 ∧ ¬ (j.val = 0 ∧ i.val = 0)
          | .inl (i, b), .inr l => i.val = 0 ∧ b = l
          | .inr l, .inl (i, b) => i.val = 0 ∧ b = l
          | .inr _, .inr _ => False
        symm.symm := fun x y h ↦ by
          rcases x with ⟨i, b₁⟩ | l₁ <;> rcases y with ⟨j, b₂⟩ | l₂
          · dsimp at h ⊢; fin_cases b₁ <;> fin_cases b₂ <;> simp_all [ne_comm, or_comm]
          · exact h
          · exact h
          · exact h
        loopless.irrefl := fun x h ↦ by rcases x with ⟨i, b⟩ | l <;> simp_all } := by
  rfl

/-- Adjacency between two layer vertices in `prismGadget d`. -/
@[simp, grind =]
theorem prismGadget_adj_inl_inl {d : ℕ} (a b : Fin (2 * d - 3) × Fin 2) :
    (prismGadget d).Adj (.inl a) (.inl b) ↔
      if a.2 = b.2 then a.1 ≠ b.1 ∧ ((b.1 - a.1).val ≤ (d - 1) / 2 ∨ (a.1 - b.1).val ≤ (d - 1) / 2)
      else if a.2 = 0 then (b.1 - a.1).val ≤ (d + 1) % 2 ∧ ¬ (a.1.val = 0 ∧ b.1.val = 0)
      else (a.1 - b.1).val ≤ (d + 1) % 2 ∧ ¬ (b.1.val = 0 ∧ a.1.val = 0) :=
  Iff.rfl

/-- Adjacency from a layer vertex to a dangling vertex in `prismGadget d`. -/
@[simp, grind =]
theorem prismGadget_adj_inl_inr {d : ℕ} (a : Fin (2 * d - 3) × Fin 2) (l : Fin 2) :
    (prismGadget d).Adj (.inl a) (.inr l) ↔ a.1.val = 0 ∧ a.2 = l :=
  Iff.rfl

/-- Adjacency from a dangling vertex to a layer vertex in `prismGadget d`. -/
@[simp, grind =]
theorem prismGadget_adj_inr_inl {d : ℕ} (l : Fin 2) (a : Fin (2 * d - 3) × Fin 2) :
    (prismGadget d).Adj (.inr l) (.inl a) ↔ a.1.val = 0 ∧ a.2 = l :=
  Iff.rfl

/-- No edges between dangling vertices in `prismGadget d`. -/
@[simp, grind =]
theorem prismGadget_adj_inr_inr {d : ℕ} (l₁ l₂ : Fin 2) :
    (prismGadget d).Adj (.inr l₁) (.inr l₂) ↔ False :=
  Iff.rfl

/-- Decidable adjacency relation for `prismGadget d`. -/
instance instDecidableRelPrismGadgetAdj (d : ℕ) : DecidableRel (prismGadget d).Adj :=
  fun x y ↦ match x, y with
    | .inl a, .inl b => decidable_of_iff' _ (prismGadget_adj_inl_inl a b)
    | .inl a, .inr l => decidable_of_iff' _ (prismGadget_adj_inl_inr a l)
    | .inr l, .inl a => decidable_of_iff' _ (prismGadget_adj_inr_inl l a)
    | .inr l₁, .inr l₂ => isFalse (prismGadget_adj_inr_inr l₁ l₂).mp

/-- Ring graph `prismRing r d` built from `P_{2r+1} □ K_{d-1}` and `prismGadget d`. -/
def prismRing (r d : ℕ) :
    SimpleGraph ((Fin (2 * r + 1) × Fin (d - 1)) ⊕ ((Fin (2 * d - 3) × Fin 2) ⊕ Fin 2)) :=
  ringWithGadget r d (prismGadget d) (.inr 0) (.inr 1)

/-- Definitional unfolding of `prismRing`. -/
theorem prismRing_def (r d : ℕ) :
    prismRing r d = ringWithGadget r d (prismGadget d) (.inr 0) (.inr 1) := by
  rfl

/-- Characterization of adjacency in `prismRing r d`. -/
@[simp, grind =]
theorem prismRing_adj (r d : ℕ)
    {x y : (Fin (2 * r + 1) × Fin (d - 1)) ⊕ ((Fin (2 * d - 3) × Fin 2) ⊕ Fin 2)} :
    (prismRing r d).Adj x y ↔
      (ringWithGadget r d (prismGadget d) (.inr 0) (.inr 1)).Adj x y :=
  Iff.rfl

/-- Decidable adjacency relation for `prismRing r d`. -/
instance instDecidableRelPrismRingAdj (r d : ℕ) : DecidableRel (prismRing r d).Adj :=
  fun _ _ ↦ decidable_of_iff' _ (prismRing_adj r d)

private lemma prism_params_eq {d : ℕ} (hd : 3 ≤ d) :
    2 * ((d - 1) / 2) + (d + 1) % 2 + 1 = d ∧ 1 ≤ (d - 1) / 2 ∧
      2 * ((d - 1) / 2) < 2 * d - 3 ∧ (d + 1) % 2 ≤ 1 := by
  omega

private lemma prismGadget_connected {d : ℕ} (hd : 3 ≤ d) : (prismGadget d).Connected := by
  have : NeZero (2 * d - 3) := ⟨by omega⟩
  have hk1 : 1 ≤ (d - 1) / 2 := (prism_params_eq hd).2.1
  have h1 : ((1 : Fin (2 * d - 3))).val = 1 := by
    change 1 % (2 * d - 3) = 1; exact Nat.mod_eq_of_lt (by omega)
  have : Nonempty ((Fin (2 * d - 3) × Fin 2) ⊕ Fin 2) := ⟨.inl (0, 0)⟩
  refine ⟨fun x y ↦ ?_⟩
  have hstep_b : ∀ (b : Fin 2) (i : Fin (2 * d - 3)),
      (prismGadget d).Adj (.inl (i, b)) (.inl (i + 1, b)) := fun b i ↦ by
    simp only [prismGadget_adj_inl_inl, ↓reduceIte, ne_eq]
    refine ⟨fun h ↦ ?_, Or.inl ?_⟩
    · have hv := congrArg Fin.val h
      simp only [fin_val_add_eq_ite, h1] at hv
      have hi := i.isLt
      split_ifs at hv <;> omega
    · simp only [fin_val_sub_eq_ite, fin_val_add_eq_ite, h1]
      have hi := i.isLt
      split_ifs <;> omega
  have hlayer : ∀ (b : Fin 2) (i : Fin (2 * d - 3)),
      (prismGadget d).Reachable (.inl (0, b)) (.inl (i, b)) := fun b i ↦ by
    obtain ⟨t, ht⟩ := i
    induction t with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ t ih =>
      have hprev := ih (by omega)
      have heq : (⟨t, by omega⟩ : Fin (2 * d - 3)) + 1 = ⟨t + 1, ht⟩ := by
        apply Fin.ext; rw [Fin.val_add, h1]; exact Nat.mod_eq_of_lt ht
      exact hprev.trans (heq ▸ (hstep_b b ⟨t, by omega⟩).reachable)
  have h01_bridge : (prismGadget d).Adj (.inl (1, 0)) (.inl (1, 1)) := by
    simp only [prismGadget_adj_inl_inl]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [h01, ↓reduceIte, sub_self, Fin.val_zero, Nat.zero_le, true_and]
    intro ⟨h, _⟩; rw [h1] at h; omega
  have h0_to_1 : (prismGadget d).Reachable (.inl (0, 0)) (.inl (0, 1)) := by
    have h1eq : (0 : Fin (2 * d - 3)) + 1 = 1 := zero_add 1
    have hstep0 := (hstep_b 0 0).reachable
    have hstep1 := (hstep_b 1 0).symm.reachable
    rw [h1eq] at hstep0 hstep1
    exact (hstep0.trans h01_bridge.reachable).trans hstep1
  have hreach : ∀ z : (Fin (2 * d - 3) × Fin 2) ⊕ Fin 2,
      (prismGadget d).Reachable (.inl (0, 0)) z := by
    rintro (⟨i, b⟩ | l)
    · fin_cases b
      · exact hlayer 0 i
      · exact h0_to_1.trans (hlayer 1 i)
    · fin_cases l
      · exact SimpleGraph.Adj.reachable (by simp)
      · exact h0_to_1.trans (SimpleGraph.Adj.reachable (by simp))
  exact (hreach x).symm.trans (hreach y)

private lemma prismGadget_neighborFinset_w0 {d : ℕ} (hd : 3 ≤ d) :
    (prismGadget d).neighborFinset (.inr 0) = {.inl (⟨0, by omega⟩, 0)} := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
  rcases y with ⟨i, b⟩ | l
  · simp only [prismGadget_adj_inr_inl, Sum.inl.injEq, Prod.ext_iff, Fin.ext_iff]
  · simp

private lemma prismGadget_neighborFinset_w1 {d : ℕ} (hd : 3 ≤ d) :
    (prismGadget d).neighborFinset (.inr 1) = {.inl (⟨0, by omega⟩, 1)} := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
  rcases y with ⟨i, b⟩ | l
  · simp only [prismGadget_adj_inr_inl, Sum.inl.injEq, Prod.ext_iff, Fin.ext_iff]
  · simp

private lemma card_fin_filter_circulant {N k : ℕ} [NeZero N] (hk : 2 * k < N) :
    (Finset.univ.filter fun x : Fin N ↦ x ≠ 0 ∧ (x.val ≤ k ∨ (-x).val ≤ k)).card = 2 * k := by
  have h0 : ((0 : Fin N)).val = 0 := by change 0 % N = 0; simp
  have h1 :
      (Finset.univ.filter fun x : Fin N ↦ x ≠ 0 ∧ (x.val ≤ k ∨ (-x).val ≤ k)).card =
        (Finset.Icc 1 k ∪ Finset.Icc (N - k) (N - 1)).card := by
    refine Finset.card_bij (fun x _ ↦ x.val) (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun t ht ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hx0 : x.val ≠ 0 := fun h ↦ hx.1 (Fin.ext (h.trans h0.symm))
      have hxN := x.isLt
      simp only [Finset.mem_union, Finset.mem_Icc]
      rcases hx.2 with hle | hneg
      · left; exact ⟨by omega, hle⟩
      · right; rw [fin_val_neg_eq_ite] at hneg; split_ifs at hneg <;> omega
    · simp only [Finset.mem_union, Finset.mem_Icc] at ht
      have htN : t < N := by rcases ht with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
      refine ⟨⟨t, htN⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff, h0]
      rcases ht with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact ⟨by omega, Or.inl h2'⟩
      · by_cases hk0 : k = 0
        · subst hk0; omega
        · refine ⟨by omega, Or.inr ?_⟩
          rw [fin_val_neg_eq_ite]; dsimp; split_ifs <;> omega
  have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (N - k) (N - 1)) :=
    Finset.disjoint_left.mpr fun t h1' h2' ↦ by
      simp only [Finset.mem_Icc] at h1' h2'; omega
  rw [h1, Finset.card_union_of_disjoint hdisj, Nat.card_Icc, Nat.card_Icc]
  by_cases hk0 : k = 0
  · subst hk0; simp; omega
  · omega

private lemma card_fin_filter_le_m {N m : ℕ} (hm : m < N) :
    (Finset.univ.filter fun x : Fin N ↦ x.val ≤ m).card = m + 1 := by
  have h1 : (Finset.univ.filter fun x : Fin N ↦ x.val ≤ m).card = (Finset.range (m + 1)).card := by
    refine Finset.card_bij (fun x _ ↦ x.val) (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun t ht ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_range.mpr (by omega)
    · have ht' := Finset.mem_range.mp ht
      refine ⟨⟨t, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact by omega
  rw [h1, Finset.card_range]

private lemma card_fin_filter_pos_le_m {N m : ℕ} (hm : m < N) :
    (Finset.univ.filter fun x : Fin N ↦ x.val ≤ m ∧ x.val ≠ 0).card = m := by
  have h1 :
      (Finset.univ.filter fun x : Fin N ↦ x.val ≤ m ∧ x.val ≠ 0).card = (Finset.Icc 1 m).card := by
    refine Finset.card_bij (fun x _ ↦ x.val) (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun t ht ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_Icc.mpr ⟨by omega, hx.1⟩
    · have ht' := Finset.mem_Icc.mp ht
      refine ⟨⟨t, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, by omega⟩
  rw [h1, Nat.card_Icc]; omega

private lemma prismGadget_degree_other {d : ℕ} (hd : 3 ≤ d)
    (w : (Fin (2 * d - 3) × Fin 2) ⊕ Fin 2)
    (hw0 : w ≠ .inr 0) (hw1 : w ≠ .inr 1) :
    (prismGadget d).degree w = d := by
  have : NeZero (2 * d - 3) := ⟨by omega⟩
  have hneg_nz : ∀ x : Fin (2 * d - 3), (-x).val ≠ 0 ↔ x.val ≠ 0 := fun x ↦ by
    rw [fin_val_neg_eq_ite]; have := x.isLt; split_ifs <;> omega
  obtain ⟨hpar, _, hk2, hm1⟩ := prism_params_eq hd
  rcases w with ⟨i, b⟩ | l
  · have hset : (prismGadget d).neighborFinset (.inl (i, b)) =
        Finset.univ.filter ((prismGadget d).Adj (.inl (i, b))) := by
      ext y; simp [SimpleGraph.mem_neighborFinset]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_filter,
      Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hdan : (∑ l : Fin 2, if (prismGadget d).Adj (.inl (i, b)) (.inr l) then 1 else 0) =
        if i.val = 0 then 1 else 0 := by
      rw [Fin.sum_univ_two]
      fin_cases b <;> by_cases hi : i.val = 0 <;> simp [hi]
    have hlayer_same : ∀ b₀ : Fin 2,
        (∑ j : Fin (2 * d - 3),
          if (prismGadget d).Adj (.inl (i, b₀)) (.inl (j, b₀)) then 1 else 0) =
          2 * ((d - 1) / 2) := by
      intro b₀
      have heq := Fintype.sum_equiv (Equiv.subRight i)
        (fun j ↦ if (prismGadget d).Adj (.inl (i, b₀)) (.inl (j, b₀)) then 1 else 0)
        (fun x ↦ if x ≠ 0 ∧ (x.val ≤ (d - 1) / 2 ∨ (-x).val ≤ (d - 1) / 2) then 1 else 0)
        fun j ↦ by
          simp only [Equiv.subRight_apply, prismGadget_adj_inl_inl, ↓reduceIte, ne_eq,
            sub_eq_zero, neg_sub]
          by_cases hij : j = i
          · subst hij; simp
          · simp [hij, ne_comm.mp hij]
      rw [heq, ← Finset.card_filter, card_fin_filter_circulant hk2]
    have hcross_b0 :
        (∑ j : Fin (2 * d - 3),
          if (prismGadget d).Adj (.inl (i, 0)) (.inl (j, 1)) then 1 else 0) =
          if i.val = 0 then (d + 1) % 2 else (d + 1) % 2 + 1 := by
      have heq := Fintype.sum_equiv (Equiv.subRight i)
        (fun j ↦ if (prismGadget d).Adj (.inl (i, 0)) (.inl (j, 1)) then 1 else 0)
        (fun x ↦ if x.val ≤ (d + 1) % 2 ∧ (i.val = 0 → x.val ≠ 0) then 1 else 0)
        fun j ↦ by
          simp only [Equiv.subRight_apply, prismGadget_adj_inl_inl, show (0 : Fin 2) ≠ 1 by decide,
            ↓reduceIte]
          by_cases hi : i.val = 0
          · have hi0 : i = 0 := Fin.ext hi
            subst hi0
            simp
          · simp [hi]
      rw [heq, ← Finset.card_filter]
      by_cases hi : i.val = 0
      · have hfilt : (Finset.univ.filter fun x : Fin (2 * d - 3) ↦
            x.val ≤ (d + 1) % 2 ∧ (i.val = 0 → x.val ≠ 0)) =
            Finset.univ.filter fun x : Fin (2 * d - 3) ↦ x.val ≤ (d + 1) % 2 ∧ x.val ≠ 0 :=
          Finset.filter_congr fun x _ ↦ by simp [hi]
        rw [hfilt, card_fin_filter_pos_le_m (by omega)]; split_ifs; rfl
      · have hfilt : (Finset.univ.filter fun x : Fin (2 * d - 3) ↦
            x.val ≤ (d + 1) % 2 ∧ (i.val = 0 → x.val ≠ 0)) =
            Finset.univ.filter fun x : Fin (2 * d - 3) ↦ x.val ≤ (d + 1) % 2 :=
          Finset.filter_congr fun x _ ↦ by simp [hi]
        rw [hfilt, card_fin_filter_le_m (by omega)]; split_ifs; rfl
    have hcross_b1 :
        (∑ j : Fin (2 * d - 3),
          if (prismGadget d).Adj (.inl (i, 1)) (.inl (j, 0)) then 1 else 0) =
          if i.val = 0 then (d + 1) % 2 else (d + 1) % 2 + 1 := by
      have heq := Fintype.sum_equiv (Equiv.subLeft i)
        (fun j ↦ if (prismGadget d).Adj (.inl (i, 1)) (.inl (j, 0)) then 1 else 0)
        (fun x ↦ if x.val ≤ (d + 1) % 2 ∧ (i.val = 0 → x.val ≠ 0) then 1 else 0)
        fun j ↦ by
          simp only [Equiv.subLeft_apply, prismGadget_adj_inl_inl, show (1 : Fin 2) ≠ 0 by decide,
            ↓reduceIte]
          by_cases hi : i.val = 0
          · have hi0 : i = 0 := Fin.ext hi
            subst hi0
            simp [hneg_nz]
          · simp [hi]
      rw [heq, ← Finset.card_filter]
      by_cases hi : i.val = 0
      · have hfilt : (Finset.univ.filter fun x : Fin (2 * d - 3) ↦
            x.val ≤ (d + 1) % 2 ∧ (i.val = 0 → x.val ≠ 0)) =
            Finset.univ.filter fun x : Fin (2 * d - 3) ↦ x.val ≤ (d + 1) % 2 ∧ x.val ≠ 0 :=
          Finset.filter_congr fun x _ ↦ by simp [hi]
        rw [hfilt, card_fin_filter_pos_le_m (by omega)]; split_ifs; rfl
      · have hfilt : (Finset.univ.filter fun x : Fin (2 * d - 3) ↦
            x.val ≤ (d + 1) % 2 ∧ (i.val = 0 → x.val ≠ 0)) =
            Finset.univ.filter fun x : Fin (2 * d - 3) ↦ x.val ≤ (d + 1) % 2 :=
          Finset.filter_congr fun x _ ↦ by simp [hi]
        rw [hfilt, card_fin_filter_le_m (by omega)]; split_ifs; rfl
    rw [hdan]
    by_cases hb : b = 0
    · subst hb
      have hs0 : (∑ b₂ : Fin 2, ∑ j : Fin (2 * d - 3),
          if (prismGadget d).Adj (.inl (i, 0)) (.inl (j, b₂)) then 1 else 0) =
          (∑ j : Fin (2 * d - 3),
            if (prismGadget d).Adj (.inl (i, 0)) (.inl (j, 0)) then 1 else 0) +
          (∑ j : Fin (2 * d - 3),
            if (prismGadget d).Adj (.inl (i, 0)) (.inl (j, 1)) then 1 else 0) :=
        Fin.sum_univ_two _
      rw [Finset.sum_comm, hs0, hlayer_same 0, hcross_b0]
      split_ifs <;> omega
    · have hb1 : b = 1 := by fin_cases b <;> simp_all
      subst hb1
      have hs1 : (∑ b₂ : Fin 2, ∑ j : Fin (2 * d - 3),
          if (prismGadget d).Adj (.inl (i, 1)) (.inl (j, b₂)) then 1 else 0) =
          (∑ j : Fin (2 * d - 3),
            if (prismGadget d).Adj (.inl (i, 1)) (.inl (j, 0)) then 1 else 0) +
          (∑ j : Fin (2 * d - 3),
            if (prismGadget d).Adj (.inl (i, 1)) (.inl (j, 1)) then 1 else 0) :=
        Fin.sum_univ_two _
      rw [Finset.sum_comm, hs1, hlayer_same 1, hcross_b1]
      split_ifs <;> omega
  · fin_cases l <;> [exact absurd rfl hw0; exact absurd rfl hw1]

/-- For `3 ≤ d`, `prismRing r d` is connected. -/
theorem prismRing_connected (r : ℕ) {d : ℕ} (hd : 3 ≤ d) : (prismRing r d).Connected :=
  ringWithGadget_connected (prismGadget_connected hd)

/-- For `3 ≤ d`, `prismRing r d` is `d`-regular. -/
theorem prismRing_isRegularOfDegree (r : ℕ) {d : ℕ} (hd : 3 ≤ d) :
    (prismRing r d).IsRegularOfDegree d := by
  have hreg := ringWithGadget_isRegularOfDegree (r := r) (d := d) (G₂ := prismGadget d)
    (v₁ := .inr 0) (v₂ := .inr 1) (by omega) (by simp) ?_ ?_ (prismGadget_degree_other hd)
  · intro x
    have h1 := hreg x
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at h1 ⊢
    have hnf : (prismRing r d).neighborFinset x =
        (ringWithGadget r d (prismGadget d) (.inr 0) (.inr 1)).neighborFinset x := by
      ext y; simp [SimpleGraph.mem_neighborFinset, prismRing_adj]
    rw [hnf, h1]
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, prismGadget_neighborFinset_w0 hd,
      Finset.card_singleton]
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, prismGadget_neighborFinset_w1 hd,
      Finset.card_singleton]

private lemma prism_u_v_nonadj {d : ℕ} (hd : 3 ≤ d) :
    ¬ (prismGadget d).Adj (.inl (⟨d - 1, by omega⟩, 0)) (.inl (⟨d - 2, by omega⟩, 1)) := by
  have hm1 := (prism_params_eq hd).2.2.2
  simp only [prismGadget_adj_inl_inl, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]
  rintro ⟨hle, _⟩
  have hval : ((⟨d - 2, by omega⟩ : Fin (2 * d - 3)) - ⟨d - 1, by omega⟩).val = 2 * d - 4 := by
    simp only [fin_val_sub_eq_ite]; split_ifs <;> omega
  omega

/-- In `prismRing r d` (`3 ≤ d`), the added-edge endpoints in `prismGadget d` are at
distance `2`. -/
theorem prismRing_dist_two (r : ℕ) {d : ℕ} (hd : 3 ≤ d) :
    (prismRing r d).dist (.inr (.inl (⟨d - 1, by omega⟩, 0)))
      (.inr (.inl (⟨d - 2, by omega⟩, 1))) = 2 := by
  have hk1 := (prism_params_eq hd).2.1
  refine ringWithGadget_dist_two_inr (z := .inl (⟨d - 2, by omega⟩, 0))
    (by simp) (prism_u_v_nonadj hd) ?_ ?_
  · simp only [prismGadget_adj_inl_inl, ↓reduceIte, ne_eq, Fin.ext_iff]
    refine ⟨by omega, Or.inr ?_⟩
    simp only [fin_val_sub_eq_ite]; split_ifs <;> omega
  · simp only [prismGadget_adj_inl_inl, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]
    exact ⟨by simp only [fin_val_sub_eq_ite]; split_ifs <;> omega, fun h ↦ by omega⟩

private def prismSwapFun (d : ℕ) :
    ((Fin (2 * d - 3) × Fin 2) ⊕ Fin 2) → ((Fin (2 * d - 3) × Fin 2) ⊕ Fin 2)
  | .inl (i, b) => .inl (-i, 1 - b)
  | .inr l => .inr (1 - l)

private lemma prismSwapFun_invol (d : ℕ) (x : (Fin (2 * d - 3) × Fin 2) ⊕ Fin 2) :
    prismSwapFun d (prismSwapFun d x) = x := by
  rcases x with ⟨i, b⟩ | l
  · dsimp [prismSwapFun]; congr 1; apply Prod.ext
    · exact neg_neg i
    · fin_cases b <;> rfl
  · fin_cases l <;> rfl

private lemma prismGadget_adj_swap {d : ℕ} (hd : 3 ≤ d)
    (x y : (Fin (2 * d - 3) × Fin 2) ⊕ Fin 2) :
    (prismGadget d).Adj (prismSwapFun d x) (prismSwapFun d y) ↔ (prismGadget d).Adj x y := by
  have : NeZero (2 * d - 3) := ⟨by omega⟩
  have h0 : ∀ z : Fin (2 * d - 3), (-z).val = 0 ↔ z.val = 0 := fun z ↦ by
    rw [fin_val_neg_eq_ite]; have := z.isLt; split_ifs <;> omega
  have hneg_sub : ∀ a b : Fin (2 * d - 3), (-a) - (-b) = b - a := fun a b ↦ by
    apply Fin.ext
    have ha := a.isLt; have hb := b.isLt
    simp only [fin_val_sub_eq_ite, fin_val_neg_eq_ite]
    split_ifs <;> omega
  have hfin2 : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun z ↦ by fin_cases z <;> simp
  have h10 : (1 : Fin 2) - 0 = 1 := rfl
  have h11 : (1 : Fin 2) - 1 = 0 := rfl
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10' : (1 : Fin 2) ≠ 0 := by decide
  rcases x with ⟨i, b₁⟩ | l₁ <;> rcases y with ⟨j, b₂⟩ | l₂ <;> dsimp [prismSwapFun]
  · rcases hfin2 b₁ with rfl | rfl <;> rcases hfin2 b₂ with rfl | rfl
    · simp only [prismGadget_adj_inl_inl, ↓reduceIte, neg_inj, hneg_sub, ne_eq]; tauto
    · simp only [prismGadget_adj_inl_inl, h10, h11, h10', h01, ↓reduceIte, hneg_sub, h0]; tauto
    · simp only [prismGadget_adj_inl_inl, h11, h10, h01, h10', ↓reduceIte, hneg_sub, h0]; tauto
    · simp only [prismGadget_adj_inl_inl, ↓reduceIte, neg_inj, hneg_sub, ne_eq]; tauto
  · simp only [prismGadget_adj_inl_inr, h0]
    exact and_congr Iff.rfl (by fin_cases b₁ <;> fin_cases l₂ <;> decide)
  · simp only [prismGadget_adj_inr_inl, h0]
    exact and_congr Iff.rfl (by fin_cases b₂ <;> fin_cases l₁ <;> decide)
  · simp

private def prismGadgetAddEdgeIso {d : ℕ} (hd : 3 ≤ d) :
    addEdge (prismGadget d)
        (.inl (⟨d - 1, by omega⟩, 0)) (.inl (⟨d - 2, by omega⟩, 1)) ≃g
      addEdge (prismGadget d)
        (.inl (⟨d - 1, by omega⟩, 0)) (.inl (⟨d - 2, by omega⟩, 1)) where
  toFun := prismSwapFun d
  invFun := prismSwapFun d
  left_inv := prismSwapFun_invol d
  right_inv := prismSwapFun_invol d
  map_rel_iff' {x y} := by
    have : NeZero (2 * d - 3) := ⟨by omega⟩
    let u_e : (Fin (2 * d - 3) × Fin 2) ⊕ Fin 2 := .inl (⟨d - 1, by omega⟩, 0)
    let v_e : (Fin (2 * d - 3) × Fin 2) ⊕ Fin 2 := .inl (⟨d - 2, by omega⟩, 1)
    have hneg1 : -(⟨d - 1, by omega⟩ : Fin (2 * d - 3)) = ⟨d - 2, by omega⟩ := by
      apply Fin.ext
      simp only [fin_val_neg_eq_ite]
      split_ifs <;> omega
    have hu : prismSwapFun d u_e = v_e := by
      dsimp [u_e, v_e, prismSwapFun]; rw [hneg1]
    have hv : prismSwapFun d v_e = u_e := by
      simpa [hu] using prismSwapFun_invol d u_e
    have h_eq : ∀ z, (prismSwapFun d z = u_e ↔ z = v_e) ∧ (prismSwapFun d z = v_e ↔ z = u_e) :=
      fun z ↦
        ⟨⟨fun hz ↦ by simpa [hu, prismSwapFun_invol d z] using congrArg (prismSwapFun d) hz,
            fun hz ↦ hz ▸ hv⟩,
         ⟨fun hz ↦ by simpa [hv, prismSwapFun_invol d z] using congrArg (prismSwapFun d) hz,
            fun hz ↦ hz ▸ hu⟩⟩
    change (addEdge (prismGadget d) u_e v_e).Adj (prismSwapFun d x) (prismSwapFun d y) ↔
      (addEdge (prismGadget d) u_e v_e).Adj x y
    simp only [addEdge_adj, prismGadget_adj_swap hd, (h_eq x).1, (h_eq x).2, (h_eq y).1,
      (h_eq y).2]
    exact or_congr Iff.rfl (and_congr Iff.rfl or_comm)

/-- Exponential principal ratio lower bound for `prismRing r d + e` (`3 ≤ d`) whenever the
vertex count `(2 * r + 5) * (d - 1)` exceeds `18 * d ^ 3`. -/
theorem prismRingAddEdge_principalRatio_gt_exp {r d : ℕ} (hd : 3 ≤ d)
    (hn : 18 * d ^ 3 < (2 * r + 5) * (d - 1)) :
    Real.exp ((((2 * r + 5) * (d - 1) : ℕ) : ℝ) / (18 * (d : ℝ) ^ 3)) <
      (addEdge (prismRing r d) (.inr (.inl (⟨d - 1, by omega⟩, 0)))
        (.inr (.inl (⟨d - 2, by omega⟩, 1)))).principalRatio := by
  let u_e : (Fin (2 * d - 3) × Fin 2) ⊕ Fin 2 := .inl (⟨d - 1, by omega⟩, 0)
  let v_e : (Fin (2 * d - 3) × Fin 2) ⊕ Fin 2 := .inl (⟨d - 2, by omega⟩, 1)
  let G₂' := addEdge (prismGadget d) u_e v_e
  let G' := ringWithGadget r d G₂' (.inr 0) (.inr 1)
  have hEq : addEdge (prismRing r d) (.inr u_e) (.inr v_e) = G' := by
    rw [prismRing_def, addEdge_ringWithGadget_inr]
  have hG₂_conn : G₂'.Connected := Connected.addEdge (prismGadget_connected hd) _ _
  have hG'_conn : G'.Connected := ringWithGadget_connected hG₂_conn
  have hratio_eq := ringWithGadget_chebyshev_ratio (r := r) (d := d) (G₂ := G₂')
    (v₁ := .inr 0) (v₂ := .inr 1) (by omega) hG'_conn (prismGadgetAddEdgeIso hd) rfl rfl (j := r)
    le_rfl
  have hlam_base := ringWithGadget_addEdge_lambda_gt (r := r) (d := d)
    (G₂ := prismGadget d) (w₁ := .inr 0) (w₂ := .inr 1)
    (u_e := u_e) (v_e := v_e)
    (a₁ := .inl (⟨0, by omega⟩, 0)) (a₂ := .inl (⟨0, by omega⟩, 1))
    hd (prismGadget_connected hd)
    (by simp) (by simp [u_e]) (by simp [v_e]) (by simp [u_e]) (by simp [v_e])
    (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp [u_e, Fin.ext_iff]; omega) (by simp [v_e])
    (by simp [u_e]) (by simp [v_e, Fin.ext_iff]; omega)
    (by simp [u_e, v_e]) (prism_u_v_nonadj hd)
    (prismGadget_neighborFinset_w0 hd) (prismGadget_neighborFinset_w1 hd)
    (prismGadget_degree_other hd)
  have hcardW : ((Fintype.card ((Fin (2 * d - 3) × Fin 2) ⊕ Fin 2) : ℝ) - 2) =
      4 * (d : ℝ) - 6 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h2d : 3 ≤ 2 * d := by omega
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h2d]
    push_cast; ring
  rw [hcardW] at hlam_base
  have hEq2 : addEdge (ringWithGadget r d (prismGadget d) (.inr 0) (.inr 1))
      (.inr u_e) (.inr v_e) = G' := by
    rw [addEdge_ringWithGadget_inr]
  have hlam : (d : ℝ) + 4 / (3 * (d : ℝ) * (4 * (d : ℝ) - 6)) < G'.adjSpectralRadius := by
    rw [← adjSpectralRadius_eq_of_eq hEq2]
    exact hlam_base
  let eps : ℝ := 2 / (3 * (d : ℝ) * (4 * (d : ℝ) - 6))
  have hd_ge3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h4d6 : 0 < 4 * (d : ℝ) - 6 := by linarith
  have heps_pos : 0 < eps := by dsimp [eps]; positivity
  have ht_gt : 1 + eps < (G'.adjSpectralRadius - (d : ℝ) + 2) / 2 := by
    have h42 : 4 / (3 * (d : ℝ) * (4 * (d : ℝ) - 6)) = 2 * eps := by dsimp [eps]; ring
    linarith
  have heps_bound : 1 / (4 * (d : ℝ) ^ 2) < 2 * eps := by
    have h2e : 2 * eps = 4 / (3 * (d : ℝ) * (4 * (d : ℝ) - 6)) := by dsimp [eps]; ring
    rw [h2e, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  let n : ℕ := (2 * r + 5) * (d - 1)
  have hn_le : (n : ℝ) ≤ 2 * ((d : ℝ) - 1) * (r : ℝ) + 5 * (d : ℝ) := by
    have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    dsimp [n]; push_cast; rw [hd1]; nlinarith
  have hexp := chebyshevT_gt_exp_of_lower hd hn hn_le heps_pos heps_bound ht_gt
  rw [← hratio_eq] at hexp
  have hrat_le : G'.principalEigenvector (ringLayerRep r d (by omega) r le_rfl) /
      G'.principalEigenvector (ringLayerRep r d (by omega) 0 (Nat.zero_le r)) ≤
      G'.principalRatio :=
    hG'_conn.div_le_principalRatio _ _
  exact (hexp.trans_le hrat_le).trans_eq (principalRatio_eq_of_eq hEq.symm)

end PrismRing

/-! ### 3. Main Theorem (`Theorem exponential`) -/

section MainTheorem

/-- Theorem `exponential`: for any `2 ≤ d` and `18 * d ^ 3 < n` with `(d - 1) ∣ n` and
`Odd (n / (d - 1))`, there exist a connected `d`-regular graph `G` on `Fin n` and non-adjacent
vertices `u, v : Fin n` at distance `2` such that `exp (n / (18 * d ^ 3)) < γ(G + {u, v})`. -/
theorem exists_regular_addEdge_dist_two_principalRatio_gt_exp
    {d n : ℕ} (hd : 2 ≤ d) (hn : 18 * d ^ 3 < n)
    (hdvd : (d - 1) ∣ n) (hodd : Odd (n / (d - 1))) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (u v : Fin n),
      G.Connected ∧ G.IsRegularOfDegree d ∧
      u ≠ v ∧ ¬ G.Adj u v ∧ G.dist u v = 2 ∧
      Real.exp ((n : ℝ) / (18 * (d : ℝ) ^ 3)) < (addEdge G u v).principalRatio := by
  classical
  by_cases hd2 : d = 2
  · subst hd2
    have : NeZero n := ⟨by omega⟩
    have hodd' : Odd n := by simpa using hodd
    have h2 : ((2 : Fin n)).val = 2 := by change 2 % n = 2; exact Nat.mod_eq_of_lt (by omega)
    have h02 : (0 : Fin n) ≠ 2 := fin_ne_of_val_ne (by rw [Fin.val_zero, h2]; omega)
    have h0eq : (⟨0, by omega⟩ : Fin n) = 0 := rfl
    have h2eq : (⟨2, by omega⟩ : Fin n) = 2 := Fin.ext (by rw [h2])
    have hexp := cycleChord_principalRatio_gt_exp hn hodd'
    rw [h0eq, h2eq] at hexp
    refine ⟨SimpleGraph.cycleGraph n, inferInstance, 0, 2,
      cycleGraph_connected_of_ge (by omega), cycleGraph_two_regular_of_ge (by omega),
      h02, cycleGraph_zero_two_not_adj (by omega),
      cycleGraph_dist_zero_two (by omega), ?_⟩
    exact hexp.trans_eq (SimpleGraph.principalRatio_congr _ _)
  · have hd3 : 3 ≤ d := by omega
    obtain ⟨q, hq⟩ := hdvd
    have hq_eq : n / (d - 1) = q := by
      rw [hq, mul_comm, Nat.mul_div_cancel _ (by omega)]
    rw [hq_eq] at hodd
    have hq_ge5 : 5 ≤ q := by
      by_contra hlt
      have hq_le4 : q ≤ 4 := by omega
      have hmul : (d - 1) * q ≤ d * 4 := Nat.mul_le_mul (Nat.sub_le d 1) hq_le4
      have h3 : 18 * d ^ 3 < d * 4 := by omega
      have : d ≤ d ^ 3 := Nat.le_self_pow (by omega) d
      omega
    obtain ⟨k, hk⟩ := hodd
    let r : ℕ := k - 2
    have hr_eq : 2 * r + 5 = q := by dsimp [r]; omega
    have hn_eq : (2 * r + 5) * (d - 1) = n := by rw [hr_eq, mul_comm, ← hq]
    let V := (Fin (2 * r + 1) × Fin (d - 1)) ⊕ ((Fin (2 * d - 3) × Fin 2) ⊕ Fin 2)
    have hcardV : Fintype.card V = n := by
      dsimp [V]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      have h2d : (2 * d - 3) * 2 + 2 = 4 * (d - 1) := by omega
      rw [h2d, ← add_mul, show (2 * r + 1) + 4 = 2 * r + 5 by omega, hn_eq]
    let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcardV
    let H := prismRing r d
    let G : SimpleGraph (Fin n) := H.comap e.symm
    let u₀ : V := .inr (.inl (⟨d - 1, by omega⟩, 0))
    let v₀ : V := .inr (.inl (⟨d - 2, by omega⟩, 1))
    let eIso : H ≃g G :=
      { toFun := e
        invFun := e.symm
        left_inv := e.symm_apply_apply
        right_inv := e.apply_symm_apply
        map_rel_iff' := by simp [G] }
    have hadd_eq : addEdge G (e u₀) (e v₀) = (addEdge H u₀ v₀).comap e.symm := by
      ext x y
      simp only [addEdge_adj, SimpleGraph.comap_adj, G, e.symm_apply_eq, e.injective.ne_iff]
    let eIsoAdd : addEdge H u₀ v₀ ≃g addEdge G (e u₀) (e v₀) :=
      { toFun := e
        invFun := e.symm
        left_inv := e.symm_apply_apply
        right_inv := e.apply_symm_apply
        map_rel_iff' := fun {a b} ↦ by
          change (addEdge G (e u₀) (e v₀)).Adj (e a) (e b) ↔ (addEdge H u₀ v₀).Adj a b
          rw [hadd_eq]
          simp }
    have hexp := prismRingAddEdge_principalRatio_gt_exp hd3 (hn_eq.symm ▸ hn)
    rw [hn_eq] at hexp
    refine ⟨G, inferInstance, e u₀, e v₀, eIso.connected_iff.mp (prismRing_connected r hd3),
      fun x ↦ ?_, fun h ↦ ?_, ?_, ?_, ?_⟩
    · have hdeg := eIso.degree_eq (e.symm x)
      have heq : eIso (e.symm x) = x := e.apply_symm_apply x
      rw [heq] at hdeg
      exact hdeg.trans (prismRing_isRegularOfDegree r hd3 (e.symm x))
    · have hu0v0 : u₀ = v₀ := e.injective h
      have h01 : (0 : Fin 2) = 1 := congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj hu0v0))
      exact absurd h01 (by decide)
    · simp only [G, SimpleGraph.comap_adj, Equiv.symm_apply_apply, H, prismRing_def,
        u₀, v₀, ringWithGadget_adj_inr_inr]
      exact prism_u_v_nonadj hd3
    · exact (eIso.dist_eq u₀ v₀).trans (prismRing_dist_two r hd3)
    · rw [← eIsoAdd.principalRatio_eq]
      exact hexp.trans_eq (SimpleGraph.principalRatio_congr _ _)

/-- Bounded-degree exponential growth corollary of Theorem `exponential`: for any degree bound
`D₀`, any family of degrees `2 ≤ d i ≤ D₀` and vertex counts `n i > 18 * (d i) ^ 3` satisfying
`(d i - 1) ∣ n i` and `Odd (n i / (d i - 1))` eventually admits `(d i)`-regular graphs `G i` on
`Fin (n i)` with distance-2 non-edges `{u i, v i}` whose perturbed principal ratios grow
exponentially in `n i`. -/
theorem exponential_of_bounded_degree {D₀ : ℕ} (d n : ℕ → ℕ)
    (hd_ge : ∀ i, 2 ≤ d i) (hd_le : ∀ i, d i ≤ D₀)
    (hcond : ∃ N₀ : ℕ, ∀ i, N₀ ≤ i →
      18 * (d i) ^ 3 < n i ∧ (d i - 1) ∣ n i ∧ Odd (n i / (d i - 1))) :
    ∃ (N₀ : ℕ) (G : ∀ i, SimpleGraph (Fin (n i))) (_ : ∀ i, DecidableRel (G i).Adj)
      (u v : ∀ i, N₀ ≤ i → Fin (n i)) (γ : ℕ → ℝ),
      (∀ i (hi : N₀ ≤ i),
        (G i).Connected ∧ (G i).IsRegularOfDegree (d i) ∧
        u i hi ≠ v i hi ∧ ¬ (G i).Adj (u i hi) (v i hi) ∧ (G i).dist (u i hi) (v i hi) = 2 ∧
        γ i = (addEdge (G i) (u i hi) (v i hi)).principalRatio) ∧
      IsExponentialSeq n γ := by
  classical
  have hD₀ : 2 ≤ D₀ := (hd_ge 0).trans (hd_le 0)
  obtain ⟨N₀, hN₀⟩ := hcond
  have hex : ∀ i : ℕ, ∃ (Gi : SimpleGraph (Fin (n i))) (_ : DecidableRel Gi.Adj),
      ∀ hi : N₀ ≤ i, ∃ ui vi : Fin (n i),
        Gi.Connected ∧ Gi.IsRegularOfDegree (d i) ∧
        ui ≠ vi ∧ ¬ Gi.Adj ui vi ∧ Gi.dist ui vi = 2 ∧
        Real.exp ((n i : ℝ) / (18 * (D₀ : ℝ) ^ 3)) < (addEdge Gi ui vi).principalRatio := by
    intro i
    by_cases hi : N₀ ≤ i
    · obtain ⟨hn, hdvd, hodd⟩ := hN₀ i hi
      obtain ⟨Gi, hdGi, ui, vi, hc, hr, hne, hnadj, hdist, hexp⟩ :=
        exists_regular_addEdge_dist_two_principalRatio_gt_exp (hd_ge i) hn hdvd hodd
      refine ⟨Gi, hdGi, fun _ ↦ ⟨ui, vi, hc, hr, hne, hnadj, hdist, ?_⟩⟩
      have hd_pos : (0 : ℝ) < d i := by exact_mod_cast (by have := hd_ge i; omega : 0 < d i)
      have hle : (n i : ℝ) / (18 * (D₀ : ℝ) ^ 3) ≤ (n i : ℝ) / (18 * (d i : ℝ) ^ 3) := by
        refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ?_
        have hdi : (d i : ℝ) ≤ D₀ := by exact_mod_cast hd_le i
        gcongr
      exact (Real.exp_le_exp.mpr hle).trans_lt
        (hexp.trans_eq (SimpleGraph.principalRatio_congr _ _))
    · exact ⟨⊥, inferInstance, fun h ↦ absurd h hi⟩
  choose G hdec huv_ex using hex
  choose u v hprop using huv_ex
  let γ : ℕ → ℝ := fun i ↦
    if hi : N₀ ≤ i then (addEdge (G i) (u i hi) (v i hi)).principalRatio else 0
  refine ⟨N₀, G, hdec, u, v, γ, fun i hi ↦ ?_, ?_⟩
  · obtain ⟨hc, hr, hne, hnadj, hdist, _⟩ := hprop i hi
    exact ⟨hc, hr, hne, hnadj, hdist, by simp [γ, hi]⟩
  · rw [isExponentialSeq_iff]
    refine ⟨Real.exp (1 / (18 * (D₀ : ℝ) ^ 3)), Real.one_lt_exp_iff.mpr (by positivity), N₀,
      fun i hi ↦ ?_⟩
    obtain ⟨_, _, _, _, _, hexp⟩ := hprop i hi
    rw [← Real.exp_nat_mul]
    have hγ : γ i = (addEdge (G i) (u i hi) (v i hi)).principalRatio := by simp [γ, hi]
    rw [hγ]
    refine hexp.le.trans_eq' ?_
    congr 1; ring

/-- Canonical explicit `IsExponentialSeq` witness for any fixed degree `2 ≤ d` along the vertex
sequence `n i = (2 * i + 18 * d ^ 3 + 1) * (d - 1)`. -/
theorem exists_exponentialSeq_regular_addEdge {d : ℕ} (hd : 2 ≤ d) :
    let n : ℕ → ℕ := fun i ↦ (2 * i + 18 * d ^ 3 + 1) * (d - 1)
    ∃ (G : ∀ i, SimpleGraph (Fin (n i))) (_ : ∀ i, DecidableRel (G i).Adj)
      (u v : ∀ i, Fin (n i)),
      (∀ i, (G i).Connected ∧ (G i).IsRegularOfDegree d ∧
        u i ≠ v i ∧ ¬ (G i).Adj (u i) (v i) ∧ (G i).dist (u i) (v i) = 2) ∧
      IsExponentialSeq n (fun i ↦ (addEdge (G i) (u i) (v i)).principalRatio) := by
  classical
  intro n
  have hcond : ∀ i, 18 * d ^ 3 < n i ∧ (d - 1) ∣ n i ∧ Odd (n i / (d - 1)) := fun i ↦ by
    have hgt : 18 * d ^ 3 < n i := by
      dsimp [n]
      have h1 : 1 ≤ d - 1 := by omega
      calc 18 * d ^ 3 < (2 * i + 18 * d ^ 3 + 1) * 1 := by omega
        _ ≤ (2 * i + 18 * d ^ 3 + 1) * (d - 1) := Nat.mul_le_mul_left _ h1
    have hdvd : (d - 1) ∣ n i := ⟨2 * i + 18 * d ^ 3 + 1, by dsimp [n]; ring⟩
    have hodd : Odd (n i / (d - 1)) := by
      rw [show n i / (d - 1) = 2 * i + 18 * d ^ 3 + 1 by
        dsimp [n]; exact Nat.mul_div_cancel _ (by omega)]
      exact ⟨i + 9 * d ^ 3, by ring⟩
    exact ⟨hgt, hdvd, hodd⟩
  have hex : ∀ i : ℕ, ∃ (Gi : SimpleGraph (Fin (n i))) (_ : DecidableRel Gi.Adj)
      (ui vi : Fin (n i)),
      Gi.Connected ∧ Gi.IsRegularOfDegree d ∧
      ui ≠ vi ∧ ¬ Gi.Adj ui vi ∧ Gi.dist ui vi = 2 ∧
      Real.exp ((n i : ℝ) / (18 * (d : ℝ) ^ 3)) < (addEdge Gi ui vi).principalRatio :=
    fun i ↦ exists_regular_addEdge_dist_two_principalRatio_gt_exp hd
      (hcond i).1 (hcond i).2.1 (hcond i).2.2
  choose G hdec u v hprop using hex
  refine ⟨G, hdec, u, v, fun i ↦ ?_, ?_⟩
  · obtain ⟨hc, hr, hne, hnadj, hdist, _⟩ := hprop i
    exact ⟨hc, hr, hne, hnadj, hdist⟩
  · rw [isExponentialSeq_iff]
    refine ⟨Real.exp (1 / (18 * (d : ℝ) ^ 3)), Real.one_lt_exp_iff.mpr (by positivity), 0,
      fun i _ ↦ ?_⟩
    obtain ⟨_, _, _, _, _, hexp⟩ := hprop i
    rw [← Real.exp_nat_mul]
    exact (hexp.le.trans_eq (SimpleGraph.principalRatio_congr _ _)).trans_eq' (by congr 1; ring)

end MainTheorem

end Papers.arxiv_2107_14421
