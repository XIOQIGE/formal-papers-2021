module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li and Yuejian Peng,
   "Sufficient spectral conditions for graphs being k-edge-Hamiltonian or k-Hamiltonian",
   arXiv:2109.01973 (https://arxiv.org/abs/2109.01973; final revised version 2021-12-20;
   published in Linear and Multilinear Algebra 71 (13) (2023), 2093-2113,
   DOI: 10.1080/03081087.2022.2093321). Original paper copyright (c) 2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied.
   See README.md. -/


public import Papers.arxiv_2109_01973.ExtremalFamilies
public import Papers.arxiv_2109_01973.SignlessOperations

import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral Comparisons and Subgraph Spectral Radius Bounds

This module formalizes the spectral radius comparisons between $H_{n,k,\delta}$ and
$L_{n,k,\delta}$ (Section 2.1/2.2 remarks) and Theorem 3.8 from Yongtao Li and
Yuejian Peng, *Sufficient spectral conditions for graphs being $k$-edge-Hamiltonian or
$k$-Hamiltonian* (`arXiv:2109.01973`, final revised version 2021-12-20), proved under standard
Lean axioms inside `namespace Papers.arxiv_2109_01973`.

## Main declarations

* `sub_one_lt_adjSpectralRadius_HGraph`:
  $(n - \delta + k - 1) < \lambda(H_{n,k,\delta})$ for $k < \delta$ and $2\delta \le n + k$.
* `adjSpectralRadius_LGraph_lt_HGraph` and `signlessLapSpectralRadius_LGraph_lt_HGraph`:
  $\lambda(L_{n,k,\delta}) < \lambda(H_{n,k,\delta})$ and
  $q(L_{n,k,\delta}) < q(H_{n,k,\delta})$ for $k + 2 \le \delta$ and $2\delta \le n + k$ via a
  $(\delta - k - 1)$-step Kelmans transformation sequence.
* `adjSpectralRadius_lt_of_isSpanningSubgraphOf_HGraph_or_LGraph`:
  Theorem 3.8, showing $\lambda(G) < n - \delta + k - 1$ for sufficiently large
  $n$ and every spanning subgraph $G$ of $H_{n,k,\delta}$ or $L_{n,k,\delta}$ with
  $\delta(G) \ge \delta$ not isomorphic to $H_{n,k,\delta}$ or $L_{n,k,\delta}$.

## Source correspondence

Corresponds to `Final-Revised-Li-Peng-k-Hamiltonian-2021-12-20.tex`
(`arXiv:2109.01973`, Section 2 remarks and Section 3 Theorem 3.8 `\label{thm35}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_01973

open Finset Function SimpleGraph
open scoped Matrix

/-! ### 1. Strict Spectral Radius Comparisons for `HGraph` and `LGraph` -/

section SpectralComparisons

/-- For `k < δ` and `2 * δ ≤ n + k`, `(n : ℝ) - δ + k - 1 < (HGraph n k δ).adjSpectralRadius`. -/
theorem sub_one_lt_adjSpectralRadius_HGraph {n k δ : ℕ} (hk : k < δ) (hn : 2 * δ ≤ n + k) :
    (n : ℝ) - δ + k - 1 < (HGraph n k δ).adjSpectralRadius := by
  have hδ1 : 1 ≤ δ := by omega
  let H₀ : SimpleGraph (HGraphVert n k δ) :=
    { Adj := fun u v ↦ u ≠ v ∧ u ∉ hPartX n k δ ∧ v ∉ hPartX n k δ
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let _ : DecidableRel H₀.Adj := Classical.decRel H₀.Adj
  have hH₀_le : H₀ ≤ HGraph n k δ := fun u v ⟨_, huX, hvX⟩ ↦ by
    rcases u with y | (z | x) <;> rcases v with y' | (z' | x') <;> simp_all
  have hH₀_lt : H₀ < HGraph n k δ := by
    refine lt_of_le_of_ne hH₀_le fun heq ↦ ?_
    have hadj : (HGraph n k δ).Adj (.inl ⟨0, hδ1⟩) (.inr (.inr ⟨0, by omega⟩)) := by simp
    rw [← heq] at hadj; exact hadj.2.2 (by simp)
  let v : HGraphVert n k δ → ℝ := fun u ↦ if u ∈ hPartX n k δ then 0 else 1
  have hv_ne : v ≠ 0 := Function.ne_iff.mpr ⟨.inl ⟨0, hδ1⟩, by simp [v]⟩
  have heig : H₀.adjMatrix ℝ *ᵥ v = ((n : ℝ) - δ + k - 1) • v := by
    ext u; rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    by_cases huX : u ∈ hPartX n k δ
    · have hnbr : H₀.neighborFinset u = ∅ := by ext w; simp [H₀, mem_neighborFinset, huX]
      have hvu : v u = 0 := ite_eq_left_iff.mpr fun h ↦ absurd huX h
      rw [hnbr, Finset.sum_empty, hvu, mul_zero]
    · have hnbr : H₀.neighborFinset u = (Finset.univ \ hPartX n k δ).erase u := by
        ext w; simp only [H₀, mem_neighborFinset, Finset.mem_erase, Finset.mem_sdiff,
          Finset.mem_univ, true_and]; tauto
      have hcard_nbr : (H₀.neighborFinset u).card = n - δ + k - 1 := by
        rw [hnbr, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huX⟩),
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          card_HGraphVert (by omega) hn, card_hPartX]; omega
      have hconst : ∀ w ∈ H₀.neighborFinset u, v w = 1 := fun w hw ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h ((mem_neighborFinset H₀ u w).mp hw).2.2
      have hvu : v u = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h huX
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one,
        hvu, mul_one, hcard_nbr, Nat.cast_sub (by omega), Nat.cast_add,
        Nat.cast_sub (by omega)]
      push_cast; ring
  exact lt_of_le_of_lt
    ((le_abs_self _).trans (Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul hv_ne heig))
    ((connected_HGraph hδ1).adjSpectralRadius_lt_of_lt_right hH₀_lt)

/-- For `k < δ` and `2 * δ ≤ n + k`,
`2 * ((n : ℝ) - δ + k - 1) < (HGraph n k δ).signlessLapSpectralRadius`. -/
theorem two_mul_sub_one_lt_signlessLapSpectralRadius_HGraph {n k δ : ℕ}
    (hk : k < δ) (hn : 2 * δ ≤ n + k) :
    2 * ((n : ℝ) - δ + k - 1) < (HGraph n k δ).signlessLapSpectralRadius := by
  have hδ1 : 1 ≤ δ := by omega
  let S : Finset (HGraphVert n k δ) := hPartY n k δ ∪ hPartZ n k δ
  have hS_card : S.card = n - δ + k := by
    rw [Finset.card_union_of_disjoint (disjoint_hPartY_hPartZ n k δ), card_hPartY, card_hPartZ]
    omega
  have hSne : S.Nonempty := ⟨.inl ⟨0, hδ1⟩, Finset.mem_union_left _ (by simp)⟩
  have hSlt : S.card < Fintype.card (HGraphVert n k δ) := by
    rw [hS_card, card_HGraphVert (by omega) hn]; omega
  have hdisj : Disjoint S (hPartX n k δ) :=
    Finset.disjoint_union_left.mpr ⟨disjoint_hPartY_hPartX n k δ, disjoint_hPartZ_hPartX n k δ⟩
  have hclique : (HGraph n k δ).IsClique (S : Set (HGraphVert n k δ)) := by
    intro u hu v hv huv
    have huX : u ∉ hPartX n k δ := Finset.disjoint_left.mp hdisj hu
    have hvX : v ∉ hPartX n k δ := Finset.disjoint_left.mp hdisj hv
    rcases u with _ | (_ | _) <;> rcases v with _ | (_ | _) <;> simp_all
  have hlt := Connected.two_mul_card_sub_one_lt_signlessLapSpectralRadius_of_isClique
    (connected_HGraph hδ1) hSne hSlt hclique
  have hcast : (S.card : ℝ) = (n : ℝ) - δ + k := by
    rw [hS_card, Nat.cast_add, Nat.cast_sub (by omega)]
  linarith only [hlt, hcast]

/-- Refined Rayleigh-quotient lower bound on `(HGraph n 0 δ).adjSpectralRadius` at the odd-`δ`
boundary `2 * n = δ ^ 2 + 6 * δ + 3` (`7 ≤ δ`) of Theorem 1.4. -/
theorem sub_one_add_two_div_le_adjSpectralRadius_HGraph_zero {n δ : ℕ}
    (hδ : 7 ≤ δ) (hn : 2 * n = δ ^ 2 + 6 * δ + 3) :
    ((n : ℝ) - δ) - 1 + 2 / ((n : ℝ) - δ) ≤ (HGraph n 0 δ).adjSpectralRadius := by
  classical
  have hn2δ : 2 * δ ≤ n + 0 := by nlinarith
  let M₀ : ℝ := (n : ℝ) - δ
  have h2n : 2 * (n : ℝ) = (δ : ℝ) ^ 2 + 6 * (δ : ℝ) + 3 := by exact_mod_cast hn
  have h2M₀ : 2 * M₀ = (δ : ℝ) ^ 2 + 4 * (δ : ℝ) + 3 := by dsimp [M₀]; linarith only [h2n]
  have hδ7 : (7 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hM₀_pos : 0 < M₀ := by nlinarith only [h2M₀, hδ7]
  let X := hPartX n 0 δ
  let Y := hPartY n 0 δ
  let Z := hPartZ n 0 δ
  let YZ := Y ∪ Z
  let c : HGraphVert n 0 δ → ℝ := fun u ↦ if u ∈ X then (δ : ℝ) else M₀
  have hc_ne : c ≠ 0 := Function.ne_iff.mpr ⟨.inl ⟨0, by omega⟩, by
    have hc0 : c (.inl ⟨0, by omega⟩) = M₀ := by simp [c, X]
    rw [hc0]; exact hM₀_pos.ne'⟩
  have hdisjYZ : Disjoint Y Z := disjoint_hPartY_hPartZ n 0 δ
  have hdisjYX : Disjoint Y X := disjoint_hPartY_hPartX n 0 δ
  have hdisjZX : Disjoint Z X := disjoint_hPartZ_hPartX n 0 δ
  have hdisjYZX : Disjoint YZ X := Finset.disjoint_union_left.mpr ⟨hdisjYX, hdisjZX⟩
  have huniv : YZ ∪ X = Finset.univ := hPartY_union_hPartZ_union_hPartX n 0 δ
  have hY_card : (Y.card : ℝ) = (δ : ℝ) := by rw [card_hPartY]
  have hZ_card : (Z.card : ℝ) = M₀ - (δ : ℝ) := by
    rw [card_hPartZ, Nat.add_zero, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
    dsimp [M₀]; ring
  have hX_card : (X.card : ℝ) = (δ : ℝ) := by rw [card_hPartX, Nat.sub_zero]
  have hYZ_card : (YZ.card : ℝ) = M₀ := by
    rw [Finset.card_union_of_disjoint hdisjYZ, Nat.cast_add, hY_card, hZ_card]; ring
  have hc_dot : c ⬝ᵥ c = M₀ ^ 3 + (δ : ℝ) ^ 3 := by
    rw [dotProduct, ← huniv, Finset.sum_union hdisjYZX]
    have h1 : ∑ u ∈ YZ, c u * c u = M₀ ^ 3 := by
      have hconst : ∀ u ∈ YZ, c u * c u = M₀ ^ 2 := fun u hu ↦ by
        simp only [c, Finset.disjoint_left.mp hdisjYZX hu, ↓reduceIte]; ring
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hYZ_card]; ring
    have h2 : ∑ u ∈ X, c u * c u = (δ : ℝ) ^ 3 := by
      have hconst : ∀ u ∈ X, c u * c u = (δ : ℝ) ^ 2 := fun u hu ↦ by
        simp only [c, hu, ↓reduceIte]; ring
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hX_card]; ring
    rw [h1, h2]
  have hsum_YZ : ∑ u ∈ YZ, c u = M₀ ^ 2 := by
    have hconst : ∀ u ∈ YZ, c u = M₀ := fun u hu ↦ by
      simp [c, Finset.disjoint_left.mp hdisjYZX hu]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hYZ_card]; ring
  have hsum_X : ∑ u ∈ X, c u = (δ : ℝ) ^ 2 := by
    have hconst : ∀ u ∈ X, c u = (δ : ℝ) := fun u hu ↦ by simp [c, hu]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hX_card]; ring
  have hsum_univ : ∑ u : HGraphVert n 0 δ, c u = M₀ ^ 2 + (δ : ℝ) ^ 2 := by
    rw [← huniv, Finset.sum_union hdisjYZX, hsum_YZ, hsum_X]
  have hc_quad : c ⬝ᵥ ((HGraph n 0 δ).adjMatrix ℝ *ᵥ c) =
      M₀ ^ 3 * (M₀ - 1) + 2 * (δ : ℝ) ^ 3 * M₀ := by
    rw [dotProduct, ← huniv, Finset.sum_union hdisjYZX, Finset.sum_union hdisjYZ]
    have hY_sum : ∑ u ∈ Y, c u * ((HGraph n 0 δ).adjMatrix ℝ *ᵥ c) u =
        (δ : ℝ) * (M₀ * (M₀ ^ 2 + (δ : ℝ) ^ 2 - M₀)) := by
      have hconst : ∀ u ∈ Y, c u * ((HGraph n 0 δ).adjMatrix ℝ *ᵥ c) u =
          M₀ * (M₀ ^ 2 + (δ : ℝ) ^ 2 - M₀) := fun u hu ↦ by
        have hcu : c u = M₀ := by simp [c, Finset.disjoint_left.mp hdisjYX hu]
        have hnbr : (HGraph n 0 δ).neighborFinset u = Finset.univ.erase u := by
          rcases mem_hPartY.mp hu with ⟨_, rfl⟩
          ext j; rcases j with _ | (_ | _) <;> simp [HGraph_adj, eq_comm]
        rw [adjMatrix_mulVec_apply, hnbr, Finset.sum_erase_eq_sub (Finset.mem_univ u),
          hsum_univ, hcu]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hY_card]
    have hZ_sum : ∑ u ∈ Z, c u * ((HGraph n 0 δ).adjMatrix ℝ *ᵥ c) u =
        (M₀ - (δ : ℝ)) * (M₀ * (M₀ ^ 2 - M₀)) := by
      have hconst : ∀ u ∈ Z, c u * ((HGraph n 0 δ).adjMatrix ℝ *ᵥ c) u =
          M₀ * (M₀ ^ 2 - M₀) := fun u hu ↦ by
        have hcu : c u = M₀ := by simp [c, Finset.disjoint_left.mp hdisjZX hu]
        have hnbr : (HGraph n 0 δ).neighborFinset u = YZ.erase u := by
          rcases mem_hPartZ.mp hu with ⟨_, rfl⟩
          ext j; rcases j with _ | (_ | _) <;> simp [HGraph_adj, YZ, Y, Z, eq_comm]
        rw [adjMatrix_mulVec_apply, hnbr,
          Finset.sum_erase_eq_sub (Finset.mem_union_right _ hu), hsum_YZ, hcu]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hZ_card]
    have hX_sum : ∑ u ∈ X, c u * ((HGraph n 0 δ).adjMatrix ℝ *ᵥ c) u =
        (δ : ℝ) ^ 3 * M₀ := by
      have hconst : ∀ u ∈ X, c u * ((HGraph n 0 δ).adjMatrix ℝ *ᵥ c) u =
          (δ : ℝ) ^ 2 * M₀ := fun u hu ↦ by
        have hcu : c u = (δ : ℝ) := by simp [c, hu]
        have hnbr : (HGraph n 0 δ).neighborFinset u = Y := by
          rcases mem_hPartX.mp hu with ⟨_, rfl⟩
          ext j; rcases j with _ | (_ | _) <;> simp [HGraph_adj, Y]
        have hsumY : ∑ j ∈ Y, c j = (δ : ℝ) * M₀ := by
          have hcY : ∀ j ∈ Y, c j = M₀ := fun j hj ↦ by
            simp [c, Finset.disjoint_left.mp hdisjYX hj]
          rw [Finset.sum_congr rfl hcY, Finset.sum_const, nsmul_eq_mul, hY_card]
        rw [adjMatrix_mulVec_apply, hnbr, hsumY, hcu]; ring
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hX_card]; ring
    rw [hY_sum, hZ_sum, hX_sum]; ring
  refine (HGraph n 0 δ).le_adjSpectralRadius_of_dotProduct_mulVec hc_ne ?_
  rw [hc_dot, hc_quad]
  set t : ℝ := (δ : ℝ) - 7
  have ht : 0 ≤ t := by dsimp [t]; linarith only [hδ7]
  have hpoly_pos : 0 < 1735336 + 1617732 * t + 635982 * t ^ 2 + 137106 * t ^ 3 +
      17545 * t ^ 4 + 1335 * t ^ 5 + 56 * t ^ 6 + t ^ 7 := by positivity
  have hpoly_eq :
      4 * ((δ : ℝ) ^ 3 * M₀ ^ 2 + (δ : ℝ) ^ 3 * M₀ - 2 * M₀ ^ 3 - 2 * (δ : ℝ) ^ 3) =
      1735336 + 1617732 * t + 635982 * t ^ 2 + 137106 * t ^ 3 +
        17545 * t ^ 4 + 1335 * t ^ 5 + 56 * t ^ 6 + t ^ 7 := by
    have hd_eq : (δ : ℝ) = 7 + t := by dsimp [t]; ring
    have hM_eq : M₀ = ((7 + t) ^ 2 + 4 * (7 + t) + 3) / 2 := by
      linarith only [h2M₀, hd_eq]
    rw [hd_eq, hM_eq]; ring
  have hgap_pos : 0 < (δ : ℝ) ^ 3 * M₀ ^ 2 + (δ : ℝ) ^ 3 * M₀ - 2 * M₀ ^ 3 - 2 * (δ : ℝ) ^ 3 := by
    linarith only [hpoly_pos, hpoly_eq]
  have hdiv_pos :
      0 < ((δ : ℝ) ^ 3 * M₀ ^ 2 + (δ : ℝ) ^ 3 * M₀ - 2 * M₀ ^ 3 - 2 * (δ : ℝ) ^ 3) / M₀ :=
    div_pos hgap_pos hM₀_pos
  have hid : M₀ ^ 3 * (M₀ - 1) + 2 * (δ : ℝ) ^ 3 * M₀ -
      (M₀ - 1 + 2 / M₀) * (M₀ ^ 3 + (δ : ℝ) ^ 3) =
      ((δ : ℝ) ^ 3 * M₀ ^ 2 + (δ : ℝ) ^ 3 * M₀ - 2 * M₀ ^ 3 - 2 * (δ : ℝ) ^ 3) / M₀ := by
    have hne : M₀ ≠ 0 := hM₀_pos.ne'
    field_simp; ring
  linarith only [hdiv_pos, hid]

private def kelmansSeqLGraph (n k δ : ℕ) (hk : k + 2 ≤ δ) (hn : 2 * δ ≤ n + k) :
    ℕ → SimpleGraph (LGraphVert n k δ)
  | 0 => LGraph n k δ
  | t + 1 =>
    if ht : t < δ - k - 1 then
      (kelmansSeqLGraph n k δ hk hn t).kelmans
        (.inr (.inl ⟨t, by omega⟩)) (.inr (.inr ⟨t + 1, by omega⟩))
    else
      kelmansSeqLGraph n k δ hk hn t

private lemma kelmansSeqLGraph_succ_of_lt {n k δ : ℕ} (hk : k + 2 ≤ δ) (hn : 2 * δ ≤ n + k)
    {t : ℕ} (ht : t < δ - k - 1) :
    kelmansSeqLGraph n k δ hk hn (t + 1) =
      (kelmansSeqLGraph n k δ hk hn t).kelmans
        (.inr (.inl ⟨t, by omega⟩)) (.inr (.inr ⟨t + 1, by omega⟩)) := by
  rw [kelmansSeqLGraph]; exact dite_eq_left ht

private def kelmansUpperGraph (n k δ t : ℕ) : SimpleGraph (LGraphVert n k δ) where
  Adj u v :=
    u ≠ v ∧
    (u ∈ lPartY n k δ ∨ v ∈ lPartY n k δ ∨
     (u ∉ lPartX n k δ ∧ v ∉ lPartX n k δ) ∨
     (∃ z : Fin (n - δ - 1), u = .inr (.inl z) ∧ z.val < t) ∨
     (∃ z : Fin (n - δ - 1), v = .inr (.inl z) ∧ z.val < t) ∨
     (∃ x₁ x₂ : Fin (δ - k), u = .inr (.inr x₁) ∧ v = .inr (.inr x₂) ∧
       (x₁.val = 0 ∨ t < x₁.val) ∧ (x₂.val = 0 ∨ t < x₂.val)))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with hY1 | hY2 | h1 | h2 | h3 | ⟨x₁, x₂, rfl, rfl, hx₁, hx₂⟩
    · exact .inr (.inl hY1)
    · exact .inl hY2
    · exact .inr (.inr (.inl ⟨h1.2, h1.1⟩))
    · exact .inr (.inr (.inr (.inr (.inl h2))))
    · exact .inr (.inr (.inr (.inl h3)))
    · exact .inr (.inr (.inr (.inr (.inr ⟨x₂, x₁, rfl, rfl, hx₂, hx₁⟩))))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma kelmansUpperGraph_mono_step {n k δ t : ℕ} (ht : t + 1 < δ - k)
    {a b : LGraphVert n k δ}
    (ha : a ≠ .inr (.inr ⟨t + 1, ht⟩)) (hb : b ≠ .inr (.inr ⟨t + 1, ht⟩))
    (hab : (kelmansUpperGraph n k δ t).Adj a b) :
    (kelmansUpperGraph n k δ (t + 1)).Adj a b := by
  refine ⟨hab.1, ?_⟩
  rcases hab.2 with hY1 | hY2 | h1 | ⟨z, hz1, hz2⟩ | ⟨z, hz1, hz2⟩ | ⟨x₁, x₂, hx₁, hx₂, h1, h2⟩
  · exact .inl hY1
  · exact .inr (.inl hY2)
  · exact .inr (.inr (.inl h1))
  · exact .inr (.inr (.inr (.inl ⟨z, hz1, by omega⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨z, hz1, by omega⟩))))
  · refine .inr (.inr (.inr (.inr (.inr ⟨x₁, x₂, hx₁, hx₂, ?_, ?_⟩))))
    · rcases h1 with h0 | hgt
      · exact .inl h0
      · have hne : x₁.val ≠ t + 1 :=
          fun heq ↦ ha (hx₁.trans (by congr 2; exact Fin.ext heq))
        exact .inr (by omega)
    · rcases h2 with h0 | hgt
      · exact .inl h0
      · have hne : x₂.val ≠ t + 1 :=
          fun heq ↦ hb (hx₂.trans (by congr 2; exact Fin.ext heq))
        exact .inr (by omega)

private lemma kelmansSeqLGraph_le_upper (n k δ : ℕ) (hk : k + 2 ≤ δ) (hn : 2 * δ ≤ n + k) :
    ∀ t ≤ δ - k - 1, kelmansSeqLGraph n k δ hk hn t ≤ kelmansUpperGraph n k δ t
  | 0, _ => fun u v huv ↦ by
    rw [kelmansSeqLGraph] at huv
    refine ⟨(LGraph n k δ).ne_of_adj huv, ?_⟩
    rcases u with y₁ | (z₁ | x₁) <;> rcases v with y₂ | (z₂ | x₂)
    · exact .inl (by simp)
    · exact .inl (by simp)
    · exact .inl (by simp)
    · exact .inr (.inl (by simp))
    · exact .inr (.inr (.inl ⟨by simp, by simp⟩))
    · simp at huv
    · exact .inr (.inl (by simp))
    · simp at huv
    · exact .inr (.inr (.inr (.inr (.inr
        ⟨x₁, x₂, rfl, rfl, Nat.eq_zero_or_pos _, Nat.eq_zero_or_pos _⟩))))
  | t + 1, ht => fun a b hab ↦ by
    rw [kelmansSeqLGraph_succ_of_lt hk hn (by omega), kelmans_adj] at hab
    let v₀ : LGraphVert n k δ := .inr (.inr ⟨t + 1, by omega⟩)
    have ih := kelmansSeqLGraph_le_upper n k δ hk hn t (by omega)
    have h_from_v₀ : ∀ {w : LGraphVert n k δ},
        (kelmansUpperGraph n k δ t).Adj v₀ w →
        (kelmansUpperGraph n k δ t).Adj (.inr (.inl ⟨t, by omega⟩)) w →
        (kelmansUpperGraph n k δ (t + 1)).Adj v₀ w := by
      intro w hw huw
      rcases hw.2 with hvY | hwY | ⟨hvX, _⟩ | ⟨_, hz, _⟩ | ⟨z, hz1, hz2⟩ |
        ⟨_, x₂, _, hx₂, _, _⟩
      · simp [v₀] at hvY
      · exact ⟨hw.1, .inr (.inl hwY)⟩
      · simp [v₀] at hvX
      · simp [v₀] at hz
      · exact ⟨hw.1, .inr (.inr (.inr (.inr (.inl ⟨z, hz1, by omega⟩))))⟩
      · subst hx₂
        simp [kelmansUpperGraph] at huw
    rcases hab with ⟨hab_G, hnot_del⟩ | ⟨rfl, _, hbu, _⟩ | ⟨rfl, _, hau, _⟩
    · have hab_U := ih hab_G
      by_cases hav : a = v₀
      · by_cases hbu_eq : b = .inr (.inl ⟨t, by omega⟩)
        · rw [hav, hbu_eq]
          exact ⟨by intro h; simp [v₀] at h,
            .inr (.inr (.inr (.inr (.inl ⟨⟨t, by omega⟩, rfl, Nat.lt_succ_self t⟩))))⟩
        · have hub : (kelmansSeqLGraph n k δ hk hn t).Adj (.inr (.inl ⟨t, by omega⟩)) b := by
            by_contra hnb
            dsimp only [v₀] at hav
            exact hnot_del (.inl ⟨hav, by rw [← hav]; exact hab_G, hbu_eq, hnb⟩)
          have hub_U := ih hub
          rw [hav] at hab_U ⊢
          exact h_from_v₀ hab_U hub_U
      · by_cases hbv : b = v₀
        · by_cases hau_eq : a = .inr (.inl ⟨t, by omega⟩)
          · rw [hbv, hau_eq]
            exact ⟨by intro h; simp [v₀] at h,
              .inr (.inr (.inr (.inl ⟨⟨t, by omega⟩, rfl, Nat.lt_succ_self t⟩)))⟩
          · have hua : (kelmansSeqLGraph n k δ hk hn t).Adj (.inr (.inl ⟨t, by omega⟩)) a := by
              by_contra hna
              dsimp only [v₀] at hbv
              exact hnot_del (.inr ⟨hbv, by rw [← hbv]; exact hab_G.symm, hau_eq, hna⟩)
            have hua_U := ih hua
            rw [hbv] at hab_U ⊢
            exact ((kelmansUpperGraph n k δ (t + 1)).adj_comm _ _).mp
              (h_from_v₀ hab_U.symm hua_U)
        · exact kelmansUpperGraph_mono_step (by omega) hav hbv hab_U
    · exact ⟨hbu.symm, .inr (.inr (.inr (.inl ⟨⟨t, by omega⟩, rfl, Nat.lt_succ_self t⟩)))⟩
    · exact ⟨hau, .inr (.inr (.inr (.inr (.inl ⟨⟨t, by omega⟩, rfl, Nat.lt_succ_self t⟩))))⟩

private lemma kelmansSeqLGraph_not_adj_z0_x1 (n k δ : ℕ) (hk : k + 2 ≤ δ) (hn : 2 * δ ≤ n + k) :
    ∀ t : ℕ, 1 ≤ t → t ≤ δ - k - 1 →
      ¬ (kelmansSeqLGraph n k δ hk hn t).Adj
        (.inr (.inl ⟨0, by omega⟩)) (.inr (.inr ⟨1, by omega⟩))
  | 0, h1, _ => by omega
  | 1, _, ht => by
    rw [kelmansSeqLGraph_succ_of_lt hk hn (t := 0) (by omega), kelmans_adj_u_v, kelmansSeqLGraph]
    simp
  | t + 2, _, ht => by
    rw [kelmansSeqLGraph_succ_of_lt hk hn (t := t + 1) (by omega), kelmans_adj_of_ne]
    · exact kelmansSeqLGraph_not_adj_z0_x1 n k δ hk hn (t + 1) (by omega) (by omega)
    · simp
    · simp
    · simp
    · simp [Fin.ext_iff]

private def lToHVertEquiv (n k δ : ℕ) (hk : k + 2 ≤ δ) (hn : 2 * δ ≤ n + k) :
    LGraphVert n k δ ≃ HGraphVert n k δ where
  toFun
    | .inl y => .inl ⟨y.val, by omega⟩
    | .inr (.inl z) =>
      if hz : z.val < δ - k - 1 then .inl ⟨k + 1 + z.val, by omega⟩
      else .inr (.inl ⟨z.val - (δ - k - 1), by omega⟩)
    | .inr (.inr x) => .inr (.inr x)
  invFun
    | .inl y =>
      if hy : y.val < k + 1 then .inl ⟨y.val, hy⟩
      else .inr (.inl ⟨y.val - (k + 1), by omega⟩)
    | .inr (.inl z) => .inr (.inl ⟨z.val + (δ - k - 1), by omega⟩)
    | .inr (.inr x) => .inr (.inr x)
  left_inv v := by
    rcases v with y | (z | x)
    · simp [y.isLt]
    · dsimp only; split_ifs with hz
      · simp [show ¬ k + 1 + z.val < k + 1 by omega]
      · simp only [Sum.inr.injEq, Sum.inl.injEq]
        exact Fin.ext (Nat.sub_add_cancel (Nat.le_of_not_lt hz))
    · rfl
  right_inv v := by
    rcases v with y | (z | x)
    · dsimp only; split_ifs with hy
      · simp
      · have hlt : y.val - (k + 1) < δ - k - 1 := by omega
        simp only [hlt, ↓reduceDIte, Sum.inl.injEq, Fin.ext_iff]; omega
    · simp [show ¬ z.val + (δ - k - 1) < δ - k - 1 by omega]
    · rfl

private lemma kelmansUpperGraph_final_le_comap (n k δ : ℕ) (hk : k + 2 ≤ δ) (hn : 2 * δ ≤ n + k) :
    kelmansUpperGraph n k δ (δ - k - 1) ≤
      (HGraph n k δ).comap (lToHVertEquiv n k δ hk hn) := by
  intro u v ⟨hne, h⟩
  have hne' : lToHVertEquiv n k δ hk hn u ≠ lToHVertEquiv n k δ hk hn v :=
    (lToHVertEquiv n k δ hk hn).injective.ne hne
  rw [comap_adj]
  rcases h with huY | hvY | ⟨huX, hvX⟩ | ⟨z, rfl, hz⟩ | ⟨z, rfl, hz⟩ |
    ⟨x₁, x₂, rfl, rfl, h1, h2⟩
  · obtain ⟨y, rfl⟩ := mem_lPartY.mp huY
    have hy' : lToHVertEquiv n k δ hk hn (.inl y) = .inl ⟨y.val, by omega⟩ := rfl
    rw [hy'] at hne' ⊢
    rcases h2 : lToHVertEquiv n k δ hk hn v with y₂ | (z₂ | x₂) <;> simp_all
  · obtain ⟨y, rfl⟩ := mem_lPartY.mp hvY
    have hy' : lToHVertEquiv n k δ hk hn (.inl y) = .inl ⟨y.val, by omega⟩ := rfl
    rw [hy'] at hne' ⊢
    rcases h1 : lToHVertEquiv n k δ hk hn u with y₁ | (z₁ | x₁) <;> simp_all
  · have hu' : lToHVertEquiv n k δ hk hn u ∉ hPartX n k δ := by
      rcases u with y | (z | x)
      · simp [lToHVertEquiv]
      · dsimp [lToHVertEquiv]; split_ifs <;> simp
      · simp at huX
    have hv' : lToHVertEquiv n k δ hk hn v ∉ hPartX n k δ := by
      rcases v with y | (z | x)
      · simp [lToHVertEquiv]
      · dsimp [lToHVertEquiv]; split_ifs <;> simp
      · simp at hvX
    rcases h1 : lToHVertEquiv n k δ hk hn u with y₁ | (z₁ | x₁) <;>
      rcases h2 : lToHVertEquiv n k δ hk hn v with y₂ | (z₂ | x₂) <;> simp_all
  · have hz' :
        lToHVertEquiv n k δ hk hn (.inr (.inl z)) = .inl ⟨k + 1 + z.val, by omega⟩ := by
      simp [lToHVertEquiv, hz]
    rw [hz'] at hne' ⊢
    rcases h2 : lToHVertEquiv n k δ hk hn v with y₂ | (z₂ | x₂) <;> simp_all
  · have hz' :
        lToHVertEquiv n k δ hk hn (.inr (.inl z)) = .inl ⟨k + 1 + z.val, by omega⟩ := by
      simp [lToHVertEquiv, hz]
    rw [hz'] at hne' ⊢
    rcases h1 : lToHVertEquiv n k δ hk hn u with y₁ | (z₁ | x₁) <;> simp_all
  · have h10 : x₁.val = 0 := by have := x₁.isLt; omega
    have h20 : x₂.val = 0 := by have := x₂.isLt; omega
    exact absurd (congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (h10.trans h20.symm))) hne

private lemma kelmansSeqLGraph_comap_lt_HGraph (n k δ : ℕ) (hk : k + 2 ≤ δ) (hn : 2 * δ ≤ n + k) :
    (kelmansSeqLGraph n k δ hk hn (δ - k - 1)).comap
      (lToHVertEquiv n k δ hk hn).symm < HGraph n k δ := by
  let e := lToHVertEquiv n k δ hk hn
  have hle : (kelmansSeqLGraph n k δ hk hn (δ - k - 1)).comap e.symm ≤ HGraph n k δ := by
    intro a b hab; rw [comap_adj] at hab
    simpa [comap_adj, e] using kelmansUpperGraph_final_le_comap n k δ hk hn
      (kelmansSeqLGraph_le_upper n k δ hk hn (δ - k - 1) le_rfl hab)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hadjH : (HGraph n k δ).Adj
      (e (.inr (.inl ⟨0, by omega⟩))) (e (.inr (.inr ⟨1, by omega⟩))) := by
    have hz₀ : e (.inr (.inl ⟨0, by omega⟩)) = .inl ⟨k + 1, by omega⟩ := by
      simp [e, lToHVertEquiv, show 0 < δ - k - 1 by omega]
    rw [hz₀]; simp [e, lToHVertEquiv]
  rw [← heq, comap_adj] at hadjH
  simp only [e, Equiv.symm_apply_apply] at hadjH
  exact kelmansSeqLGraph_not_adj_z0_x1 n k δ hk hn (δ - k - 1) (by omega) le_rfl hadjH

/-- For `k + 2 ≤ δ` and `2 * δ ≤ n + k`, `(LGraph n k δ).adjSpectralRadius <
(HGraph n k δ).adjSpectralRadius`. -/
theorem adjSpectralRadius_LGraph_lt_HGraph {n k δ : ℕ} (hk : k + 2 ≤ δ) (hn : 2 * δ ≤ n + k) :
    (LGraph n k δ).adjSpectralRadius < (HGraph n k δ).adjSpectralRadius := by
  classical
  have hmono : ∀ t ≤ δ - k - 1,
      (LGraph n k δ).adjSpectralRadius ≤
        (kelmansSeqLGraph n k δ hk hn t).adjSpectralRadius := by
    intro t; induction t with
    | zero => intro _; rw [kelmansSeqLGraph]; convert le_refl (LGraph n k δ).adjSpectralRadius
    | succ t ih =>
      intro ht
      rw [kelmansSeqLGraph_succ_of_lt hk hn (t := t) (by omega)]
      exact (ih (by omega)).trans
        ((kelmansSeqLGraph n k δ hk hn t).adjSpectralRadius_le_kelmans _ _)
  let e := lToHVertEquiv n k δ hk hn
  have hiso : (kelmansSeqLGraph n k δ hk hn (δ - k - 1)).adjSpectralRadius =
      ((kelmansSeqLGraph n k δ hk hn (δ - k - 1)).comap e.symm).adjSpectralRadius :=
    (Iso.comap e.symm _).adjSpectralRadius_eq.symm
  exact lt_of_le_of_lt ((hmono (δ - k - 1) le_rfl).trans_eq hiso)
    ((connected_HGraph (by omega)).adjSpectralRadius_lt_of_lt_right
      (kelmansSeqLGraph_comap_lt_HGraph n k δ hk hn))

/-- For `k + 2 ≤ δ` and `2 * δ ≤ n + k`, `(LGraph n k δ).signlessLapSpectralRadius <
(HGraph n k δ).signlessLapSpectralRadius`. -/
theorem signlessLapSpectralRadius_LGraph_lt_HGraph {n k δ : ℕ} (hk : k + 2 ≤ δ)
    (hn : 2 * δ ≤ n + k) :
    (LGraph n k δ).signlessLapSpectralRadius < (HGraph n k δ).signlessLapSpectralRadius := by
  classical
  have hmono : ∀ t ≤ δ - k - 1,
      (LGraph n k δ).signlessLapSpectralRadius ≤
        (kelmansSeqLGraph n k δ hk hn t).signlessLapSpectralRadius := by
    intro t; induction t with
    | zero =>
      intro _; rw [kelmansSeqLGraph]; convert le_refl (LGraph n k δ).signlessLapSpectralRadius
    | succ t ih =>
      intro ht
      rw [kelmansSeqLGraph_succ_of_lt hk hn (t := t) (by omega)]
      exact (ih (by omega)).trans (signlessLapSpectralRadius_le_kelmans _ _ _)
  let e := lToHVertEquiv n k δ hk hn
  have hiso : (kelmansSeqLGraph n k δ hk hn (δ - k - 1)).signlessLapSpectralRadius =
      ((kelmansSeqLGraph n k δ hk hn (δ - k - 1)).comap e.symm).signlessLapSpectralRadius :=
    (Iso.comap e.symm _).signlessLapSpectralRadius_eq.symm
  exact lt_of_le_of_lt ((hmono (δ - k - 1) le_rfl).trans_eq hiso)
    (Connected.signlessLapSpectralRadius_lt_of_lt_right (connected_HGraph (by omega))
      (kelmansSeqLGraph_comap_lt_HGraph n k δ hk hn))

end SpectralComparisons

/-! ### 2. Adjacency Spectral Radius of Proper Spanning Subgraphs (Theorem 3.8) -/

section SubgraphSpectralBound

private lemma adjSpectralRadius_lt_of_pos_mulVec_lt {W : Type*} [Fintype W] [Nonempty W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {w : W → ℝ} (hw : ∀ i, 0 < w i) {M : ℝ}
    (hlt : ∀ i, (G.adjMatrix ℝ *ᵥ w) i < M * w i) :
    G.adjSpectralRadius < M := by
  obtain ⟨v, hv_nn, hv1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
  have hvi₀ : 0 < v i₀ := (hv_nn i₀).lt_of_ne' hi₀
  have hvw_pos : 0 < v ⬝ᵥ w :=
    Finset.sum_pos' (fun i _ ↦ mul_nonneg (hv_nn i) (hw i).le)
      ⟨i₀, Finset.mem_univ i₀, mul_pos hvi₀ (hw i₀)⟩
  have hsym : G.adjSpectralRadius * (v ⬝ᵥ w) = v ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) := by
    have hcomm : (G.adjMatrix ℝ *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) := by
      rw [(G.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm, dotProduct_comm]
    rw [heig, smul_dotProduct, smul_eq_mul] at hcomm
    exact hcomm
  have hstrict : v ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) < M * (v ⬝ᵥ w) := by
    rw [dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · calc v i * (G.adjMatrix ℝ *ᵥ w) i
          ≤ v i * (M * w i) := mul_le_mul_of_nonneg_left (hlt i).le (hv_nn i)
        _ = M * (v i * w i) := by ring
    · have := mul_lt_mul_of_pos_left (hlt i₀) hvi₀; linarith only [this]
  rw [← hsym] at hstrict
  exact lt_of_mul_lt_mul_right hstrict hvw_pos.le

private lemma sum_subset_erase_two_le {W : Type*} [DecidableEq W] {N S : Finset W}
    {w : W → ℝ} (hw : ∀ j, 0 ≤ w j) {u₀ v₀ : W} (hu₀v₀ : u₀ ≠ v₀)
    (hu₀S : u₀ ∈ S) (hv₀S : v₀ ∈ S) (hsub : N ⊆ (S.erase u₀).erase v₀) :
    ∑ j ∈ N, w j ≤ (∑ u ∈ S, w u) - (w u₀ + w v₀) := by
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hw j
  rw [Finset.sum_erase_eq_sub (Finset.mem_erase.mpr ⟨hu₀v₀.symm, hv₀S⟩),
    Finset.sum_erase_eq_sub hu₀S] at hle
  linarith only [hle]

private lemma adjSpectralRadius_threePart_deleteEdges_singleton_lt
    {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] {n k δ : ℕ}
    (hk : k < δ) (hn : 2 * (δ + 1) * (δ * (δ - k) + (δ - k) ^ 2 + 2) + δ + 2 ≤ n)
    (pY pZ pX : Finset W)
    (hYZ : Disjoint pY pZ) (hYX : Disjoint pY pX) (hZX : Disjoint pZ pX)
    (huniv : pY ∪ pZ ∪ pX = Finset.univ)
    (hY_pos : 1 ≤ pY.card) (hY_le : pY.card ≤ δ) (hX_card : pX.card = δ - k)
    (hYZ_card : pY.card + pZ.card = n - δ + k)
    (hY_nbr : ∀ y ∈ pY, ∀ j : W, H.Adj y j ↔ j ≠ y)
    (hZ_nbr : ∀ z ∈ pZ, ∀ j : W, H.Adj z j ↔ j ∈ pY ∪ pZ ∧ j ≠ z)
    (hX_nbr : ∀ x ∈ pX, ∀ j : W, H.Adj x j → j ∈ pY ∪ pX.erase x)
    {u₀ v₀ : W} (hu₀v₀ : u₀ ≠ v₀) (hu₀_notX : u₀ ∉ pX) (hv₀_notX : v₀ ∉ pX) :
    (H.deleteEdges {s(u₀, v₀)}).adjSpectralRadius < (n : ℝ) - δ + k - 1 := by
  classical
  let H' := H.deleteEdges {s(u₀, v₀)}
  have hbound_nat :
      2 * (δ + 1) * (δ * (δ - k) + (δ - k) ^ 2 + 2) + 1 ≤ n - δ + k - 1 := by omega
  let d : ℕ := δ - k
  have hd1 : 1 ≤ d := by omega
  let M : ℝ := (n : ℝ) - δ + k - 1
  let a : ℝ := (pY.card : ℝ)
  let dR : ℝ := (d : ℝ)
  let δR : ℝ := (δ : ℝ)
  have hM_ge : 2 * (δR + 1) * (δR * dR + dR ^ 2 + 2) + 1 ≤ M := by
    have hcast : ((2 * (δ + 1) * (δ * d + d ^ 2 + 2) + 1 : ℕ) : ℝ) ≤
        ((n - δ + k - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hbound_nat
    have hMeq : ((n - δ + k - 1 : ℕ) : ℝ) = M := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega)]; simp [M]
    push_cast at hcast; linarith only [hcast, hMeq]
  have ha1 : (1 : ℝ) ≤ a := Nat.cast_one (R := ℝ) ▸ Nat.cast_le.mpr hY_pos
  have ha_le : a ≤ δR := Nat.cast_le.mpr hY_le
  have hdR1 : (1 : ℝ) ≤ dR := Nat.cast_one (R := ℝ) ▸ Nat.cast_le.mpr hd1
  have hdR_le : dR ≤ δR := Nat.cast_le.mpr (by omega : d ≤ δ)
  have hδR1 : (1 : ℝ) ≤ δR := by linarith only [ha1, ha_le]
  have hM_ge1 : 1 ≤ M := by
    have hpos : 0 ≤ (δR + 1) * (δR * dR + dR ^ 2 + 2) := by positivity
    linarith only [hM_ge, hpos]
  have hM_pos : 0 < M := by linarith only [hM_ge1]
  let pen : W → ℝ := fun u ↦ if u = u₀ ∨ u = v₀ then 1 / 2 else 0
  let w : W → ℝ := fun u ↦
    if u ∈ pX then a + (δR + 1) ^ 2 / M
    else if u ∈ pY then M + (a * dR + 1) / M - pen u
    else M - pen u
  have hw_pos : ∀ i, 0 < w i := fun i ↦ by
    dsimp [w, pen]
    have h1 : 0 ≤ (δR + 1) ^ 2 / M := by positivity
    have h2 : 0 ≤ (a * dR + 1) / M := by positivity
    split_ifs <;> linarith only [ha1, h1, h2, hM_ge1]
  have hmem_YZ : ∀ u : W, u ∉ pX → u ∈ pY ∪ pZ := fun u huX ↦
    (Finset.mem_union.mp (huniv ▸ Finset.mem_univ u)).resolve_right huX
  have hpen_sum : ∑ u ∈ pY ∪ pZ, pen u = 1 := by
    have heq : ∑ u ∈ pY ∪ pZ, pen u = ∑ _u ∈ ({u₀, v₀} : Finset W), (1 / 2 : ℝ) := by
      rw [← Finset.sum_subset (Finset.insert_subset (hmem_YZ u₀ hu₀_notX)
        (Finset.singleton_subset_iff.mpr (hmem_YZ v₀ hv₀_notX)))]
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu; simp [pen, hu]
      · intro u _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot; simp [pen, hnot]
    rw [heq, Finset.sum_pair hu₀v₀]; norm_num
  have hSYZ : ∑ u ∈ pY ∪ pZ, w u = (M + 1) * M + a * (a * dR + 1) / M - 1 := by
    rw [Finset.sum_union hYZ]
    have hY : ∑ u ∈ pY, w u = a * (M + (a * dR + 1) / M) - ∑ u ∈ pY, pen u := by
      have : ∑ u ∈ pY, w u = ∑ u ∈ pY, (M + (a * dR + 1) / M - pen u) :=
        Finset.sum_congr rfl fun u hu ↦ by simp [w, Finset.disjoint_left.mp hYX hu, hu]
      rw [this, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hZ : ∑ u ∈ pZ, w u = (pZ.card : ℝ) * M - ∑ u ∈ pZ, pen u := by
      have : ∑ u ∈ pZ, w u = ∑ u ∈ pZ, (M - pen u) :=
        Finset.sum_congr rfl fun u hu ↦ by
          simp [w, Finset.disjoint_left.mp hZX hu, Finset.disjoint_right.mp hYZ hu]
      rw [this, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsum_cast : a + (pZ.card : ℝ) = M + 1 := by
      have hcast : ((pY.card + pZ.card : ℕ) : ℝ) = ((n - δ + k : ℕ) : ℝ) := by
        exact_mod_cast hYZ_card
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega)] at hcast
      simp only [a, M]; linarith only [hcast]
    have hpen_split : ∑ u ∈ pY, pen u + ∑ u ∈ pZ, pen u = 1 := by
      rw [← Finset.sum_union hYZ, hpen_sum]
    calc ∑ u ∈ pY, w u + ∑ u ∈ pZ, w u
        = (a + (pZ.card : ℝ)) * M + a * (a * dR + 1) / M -
            (∑ u ∈ pY, pen u + ∑ u ∈ pZ, pen u) := by rw [hY, hZ]; ring
      _ = (M + 1) * M + a * (a * dR + 1) / M - 1 := by rw [hsum_cast, hpen_split]
  have hSX : ∑ u ∈ pX, w u = dR * (a + (δR + 1) ^ 2 / M) := by
    have : ∑ u ∈ pX, w u = ∑ _u ∈ pX, (a + (δR + 1) ^ 2 / M) :=
      Finset.sum_congr rfl fun u hu ↦ by simp [w, hu]
    rw [this, Finset.sum_const, hX_card, nsmul_eq_mul]
  have hquad_sum : δR * (δR * dR + 1) + dR * (δR + 1) ^ 2 < M := by
    have h1 : δR * (δR * dR + 1) ≤ (δR + 1) * (δR * dR + dR ^ 2 + 2) := by
      have hnonneg : 0 ≤ (δR + 1) * (dR ^ 2 + 2) := by positivity
      have hdiff : (δR + 1) * (δR * dR + dR ^ 2 + 2) - δR * (δR * dR + 1) =
          δR * (dR - 1) + (δR + 1) * (dR ^ 2 + 2) := by ring
      have hmul_nn : 0 ≤ δR * (dR - 1) := mul_nonneg (by positivity) (by linarith only [hdR1])
      linarith only [hnonneg, hdiff, hmul_nn]
    have h2 : dR * (δR + 1) ^ 2 ≤ (δR + 1) * (δR * dR + dR ^ 2 + 2) := by
      have hring : dR * (δR + 1) ^ 2 = (δR + 1) * (δR * dR + dR) := by ring
      have hsq_nn : 0 ≤ (dR - 1) ^ 2 := sq_nonneg (dR - 1)
      have hsq_exp : (dR - 1) ^ 2 = dR ^ 2 - 2 * dR + 1 := by ring
      have hle_inner : δR * dR + dR ≤ δR * dR + dR ^ 2 + 2 := by
        linarith only [hsq_nn, hsq_exp, hdR1]
      rw [hring]; exact mul_le_mul_of_nonneg_left hle_inner (by linarith only [hδR1])
    linarith only [hM_ge, h1, h2]
  have had_le : a * (a * dR + 1) ≤ δR * (δR * dR + 1) :=
    mul_le_mul ha_le (by nlinarith only [ha_le, hdR1]) (by positivity) (by linarith only [hδR1])
  have hnum1 : a * (a * dR + 1) < M := by
    have hpos : 0 ≤ dR * (δR + 1) ^ 2 := by positivity
    linarith only [had_le, hquad_sum, hpos]
  have hnum2 : (a - 1) * (a * dR + 1) + dR * (δR + 1) ^ 2 < M := by
    have hle : (a - 1) * (a * dR + 1) ≤ δR * (δR * dR + 1) :=
      mul_le_mul (by linarith only [ha_le]) (by nlinarith only [ha_le, hdR1]) (by positivity)
        (by linarith only [hδR1])
    linarith only [hle, hquad_sum]
  have hSX_lt : ∑ u ∈ pX, w u < M / 2 := by
    rw [hSX]
    have hsq : (δR + 1) ^ 2 ≤ dR * (δR + 1) ^ 2 := le_mul_of_one_le_left (by positivity) hdR1
    have hpos1 : 0 ≤ δR * (δR * dR + 1) := by positivity
    have hfrac : (δR + 1) ^ 2 / M ≤ 1 :=
      (div_le_one hM_pos).mpr (by linarith only [hsq, hpos1, hquad_sum])
    have hda : dR * (a + 1) ≤ (δR + 1) * (δR * dR + dR ^ 2 + 2) := by
      have h1 : dR * (a + 1) ≤ (δR + 1) * (δR + 1) :=
        mul_le_mul (by linarith only [hdR_le]) (by linarith only [ha_le])
          (by linarith only [ha1]) (by linarith only [hδR1])
      have hmul1 : δR ≤ δR * dR := le_mul_of_one_le_right (by positivity) hdR1
      have hsq0 : 0 ≤ dR ^ 2 := sq_nonneg dR
      have h2 : δR + 1 ≤ δR * dR + dR ^ 2 + 2 := by linarith only [hmul1, hsq0]
      have h3 : (δR + 1) * (δR + 1) ≤ (δR + 1) * (δR * dR + dR ^ 2 + 2) :=
        mul_le_mul_of_nonneg_left h2 (by linarith only [hδR1])
      linarith only [h1, h3]
    have hmul : dR * (a + (δR + 1) ^ 2 / M) ≤ dR * (a + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hfrac]) (by linarith only [hdR1])
    linarith only [hmul, hda, hM_ge]
  have htot : ∑ u ∈ Finset.univ, w u = (∑ u ∈ pY ∪ pZ, w u) + ∑ u ∈ pX, w u := by
    rw [← huniv, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hYX, hZX⟩)]
  have hpair_ge : w u₀ + w v₀ ≥ 2 * M - 1 := by
    have hw_ge : ∀ u, u ∉ pX → u = u₀ ∨ u = v₀ → M - 1 / 2 ≤ w u := fun u huX hu_ep ↦ by
      have hpos : 0 ≤ (a * dR + 1) / M := by positivity
      dsimp [w, pen]; split_ifs <;> linarith only [hpos]
    linarith only [hw_ge u₀ hu₀_notX (.inl rfl), hw_ge v₀ hv₀_notX (.inr rfl)]
  have : Nonempty W := ⟨u₀⟩
  refine adjSpectralRadius_lt_of_pos_mulVec_lt hw_pos fun i ↦ ?_
  rw [adjMatrix_mulVec_apply]
  change ∑ j ∈ H'.neighborFinset i, w j < M * w i
  by_cases hiX : i ∈ pX
  · have hnbr_sub : H'.neighborFinset i ⊆ pY ∪ pX.erase i := fun j hj ↦
      hX_nbr i hiX j (deleteEdges_le _ ((mem_neighborFinset H' i j).mp hj))
    have hSY_le : ∑ j ∈ pY, w j ≤ a * (M + (a * dR + 1) / M) := by
      have hle : ∑ j ∈ pY, w j ≤ ∑ _j ∈ pY, (M + (a * dR + 1) / M) :=
        Finset.sum_le_sum fun j hj ↦ by
          have hpen_nn : 0 ≤ pen j := by dsimp [pen]; split_ifs <;> norm_num
          simp only [w, Finset.disjoint_left.mp hYX hj, ↓reduceIte, hj]; linarith only [hpen_nn]
      rw [Finset.sum_const, nsmul_eq_mul] at hle; exact hle
    have hwi : w i = a + (δR + 1) ^ 2 / M := by simp [w, hiX]
    have hSX_sub : ∑ j ∈ pX.erase i, w j = (dR - 1) * (a + (δR + 1) ^ 2 / M) := by
      rw [Finset.sum_erase_eq_sub hiX, hSX, hwi]; ring
    have hsum_le : ∑ j ∈ H'.neighborFinset i, w j ≤
        (∑ j ∈ pY, w j) + ∑ j ∈ pX.erase i, w j := by
      rw [← Finset.sum_union (hYX.mono_right (Finset.erase_subset _ _))]
      exact Finset.sum_le_sum_of_subset_of_nonneg hnbr_sub fun j _ _ ↦ (hw_pos j).le
    rw [hwi, mul_add, mul_div_cancel₀ _ hM_pos.ne']
    have hfrac3 : (a * (a * dR + 1) + (dR - 1) * (δR + 1) ^ 2) / M < 1 := by
      refine (div_lt_one hM_pos).mpr ?_
      have h2 : (dR - 1) * (δR + 1) ^ 2 ≤ dR * (δR + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only) (by positivity)
      linarith only [had_le, h2, hquad_sum]
    have hrem : a * (a * dR + 1) / M + (dR - 1) * (δR + 1) ^ 2 / M =
        (a * (a * dR + 1) + (dR - 1) * (δR + 1) ^ 2) / M := by ring
    have hlin : a * (M + (a * dR + 1) / M) + (dR - 1) * (a + (δR + 1) ^ 2 / M) =
        a * M + (dR - 1) * a +
          (a * (a * dR + 1) / M + (dR - 1) * (δR + 1) ^ 2 / M) := by ring
    have hda_sq : (dR - 1) * a + 1 ≤ (δR + 1) ^ 2 := by
      have hmul_le : (dR - 1) * a ≤ δR * δR :=
        mul_le_mul (by linarith only [hdR_le]) ha_le (by linarith only [ha1])
          (by linarith only [hδR1])
      have hδpos : 0 ≤ 2 * δR := by positivity
      have hsq_eq : (δR + 1) ^ 2 = δR * δR + 2 * δR + 1 := by ring
      linarith only [hmul_le, hδpos, hsq_eq]
    linarith only [hsum_le, hSY_le, hSX_sub, hlin, hrem, hfrac3, hda_sq]
  · by_cases hiY : i ∈ pY
    · have hnbrH : H.neighborFinset i = Finset.univ.erase i := by
        ext j; simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
        exact hY_nbr i hiY j
      by_cases hi_ep : i = u₀ ∨ i = v₀
      · have hsum_le := sum_subset_erase_two_le (N := H'.neighborFinset i)
          (fun j ↦ (hw_pos j).le) hu₀v₀
          (Finset.mem_univ u₀) (Finset.mem_univ v₀) fun j hj ↦ by
            simp only [H', mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff,
              Sym2.eq_iff] at hj
            simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            rcases hi_ep with hi_eq | hi_eq
            · rw [hi_eq] at hj; exact ⟨fun h ↦ hj.2 (.inl ⟨rfl, h⟩), hj.1.ne'⟩
            · rw [hi_eq] at hj; exact ⟨hj.1.ne', fun h ↦ hj.2 (.inr ⟨rfl, h⟩)⟩
        have hpen : pen i = 1 / 2 := ite_eq_left_iff.mpr fun h ↦ absurd hi_ep h
        have hwi : w i = M + (a * dR + 1) / M - 1 / 2 := by
          dsimp [w]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiX,
            ite_eq_left_iff.mpr fun h ↦ absurd hiY h, hpen]
        rw [hwi]
        have hMw : M * (M + (a * dR + 1) / M - 1 / 2) = M ^ 2 + (a * dR + 1) - M / 2 := by
          rw [mul_sub, mul_add, mul_div_cancel₀ _ hM_pos.ne']; ring
        have hM_expand : (M + 1) * M = M ^ 2 + M := by ring
        have had_ge1 : 1 ≤ a * dR := one_le_mul_of_one_le_of_one_le ha1 hdR1
        have hfrac1 : a * (a * dR + 1) / M < 1 := (div_lt_one hM_pos).mpr hnum1
        linarith only [hsum_le, htot, hSYZ, hSX_lt, hpair_ge, hMw, hM_expand, had_ge1, hfrac1]
      · have hnbr : H'.neighborFinset i = Finset.univ.erase i := by
          ext j; rw [← hnbrH]
          simp only [H', mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
            and_iff_left_iff_imp]
          push Not at hi_ep; tauto
        have hpen : pen i = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hi_ep
        have hwi : w i = M + (a * dR + 1) / M := by
          dsimp [w]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiX,
            ite_eq_left_iff.mpr fun h ↦ absurd hiY h, hpen, sub_zero]
        have hMw : M * (M + (a * dR + 1) / M) = M ^ 2 + (a * dR + 1) := by
          rw [mul_add, mul_div_cancel₀ _ hM_pos.ne']; ring
        rw [hnbr, Finset.sum_erase_eq_sub (Finset.mem_univ i), htot, hSYZ, hSX, hwi, hMw]
        have hfrac2 : ((a - 1) * (a * dR + 1) + dR * (δR + 1) ^ 2) / M < 1 :=
          (div_lt_one hM_pos).mpr hnum2
        have hrem : (a - 1) * (a * dR + 1) / M + dR * (δR + 1) ^ 2 / M =
            ((a - 1) * (a * dR + 1) + dR * (δR + 1) ^ 2) / M := by ring
        have hlin : (M + 1) * M + a * (a * dR + 1) / M - 1 + dR * (a + (δR + 1) ^ 2 / M) -
            (M + (a * dR + 1) / M) =
            M ^ 2 + dR * a - 1 +
              ((a - 1) * (a * dR + 1) / M + dR * (δR + 1) ^ 2 / M) := by ring
        linarith only [hlin, hrem, hfrac2]
    · have hiZ : i ∈ pZ := (Finset.mem_union.mp (hmem_YZ i hiX)).resolve_left hiY
      have hnbrH : H.neighborFinset i = (pY ∪ pZ).erase i := by
        ext j; simp only [mem_neighborFinset, Finset.mem_erase]
        exact (hZ_nbr i hiZ j).trans and_comm
      by_cases hi_ep : i = u₀ ∨ i = v₀
      · have hsum_le := sum_subset_erase_two_le (N := H'.neighborFinset i)
          (fun j ↦ (hw_pos j).le) hu₀v₀
          (hmem_YZ u₀ hu₀_notX) (hmem_YZ v₀ hv₀_notX) fun j hj ↦ by
            have hjH : j ∈ H.neighborFinset i := by rw [mem_neighborFinset] at hj ⊢; exact hj.1
            rw [hnbrH, Finset.mem_erase] at hjH
            simp only [H', mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff,
              Sym2.eq_iff] at hj
            simp only [Finset.mem_erase]
            rcases hi_ep with hi_eq | hi_eq
            · rw [hi_eq] at hjH hj; exact ⟨fun h ↦ hj.2 (.inl ⟨rfl, h⟩), hjH.1, hjH.2⟩
            · rw [hi_eq] at hjH hj; exact ⟨hjH.1, fun h ↦ hj.2 (.inr ⟨rfl, h⟩), hjH.2⟩
        have hpen : pen i = 1 / 2 := ite_eq_left_iff.mpr fun h ↦ absurd hi_ep h
        have hwi : w i = M - 1 / 2 := by
          dsimp [w]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiX,
            ite_eq_right_iff.mpr fun h ↦ absurd h hiY, hpen]
        rw [hwi]
        have hMw : M * (M - 1 / 2) = M ^ 2 - M / 2 := by ring
        have hM_expand : (M + 1) * M = M ^ 2 + M := by ring
        have hM_gt2 : 2 < M := by
          have hpos : 1 ≤ (δR + 1) * (δR * dR + dR ^ 2 + 2) := by
            have h1 : 0 ≤ δR * dR + dR ^ 2 := by positivity
            nlinarith only [hδR1, h1]
          linarith only [hM_ge, hpos]
        have hfrac1 : a * (a * dR + 1) / M < 1 := (div_lt_one hM_pos).mpr hnum1
        linarith only [hsum_le, hSYZ, hpair_ge, hMw, hM_expand, hfrac1, hM_gt2]
      · have hnbr : H'.neighborFinset i = (pY ∪ pZ).erase i := by
          ext j; rw [← hnbrH]
          simp only [H', mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
            and_iff_left_iff_imp]
          push Not at hi_ep; tauto
        have hpen : pen i = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hi_ep
        have hwi : w i = M := by
          dsimp [w]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiX,
            ite_eq_right_iff.mpr fun h ↦ absurd h hiY, hpen, sub_zero]
        rw [hnbr, Finset.sum_erase_eq_sub (hmem_YZ i hiX), hSYZ, hwi]
        have hfrac1 : a * (a * dR + 1) / M < 1 := (div_lt_one hM_pos).mpr hnum1
        linarith only [hfrac1]

/-- **Theorem 3.8**: for `k < δ` and sufficiently large `n`, any spanning
subgraph `G` of `HGraph n k δ` or `LGraph n k δ` with `δ ≤ G.minDegree` satisfies
`G.adjSpectralRadius < (n : ℝ) - δ + k - 1` unless `G` is isomorphic to `HGraph n k δ` or
`LGraph n k δ`. -/
theorem adjSpectralRadius_lt_of_isSpanningSubgraphOf_HGraph_or_LGraph {n k δ : ℕ}
    (hk : k < δ)
    (hn : 2 * (δ + 1) * (δ * (δ - k) + (δ - k) ^ 2 + 2) + δ + 2 ≤ n)
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hsub : IsSpanningSubgraphOf G (HGraph n k δ) ∨ IsSpanningSubgraphOf G (LGraph n k δ))
    (hmin : δ ≤ G.minDegree)
    (hnot : ¬ (Nonempty (G ≃g HGraph n k δ) ∨ Nonempty (G ≃g LGraph n k δ))) :
    G.adjSpectralRadius < (n : ℝ) - δ + k - 1 := by
  classical
  have hn2δ : 2 * δ ≤ n + k := by
    have hd1 : 1 ≤ δ - k := by omega
    have hmul1 : δ ≤ δ * (δ - k) := Nat.le_mul_of_pos_right δ hd1
    have hmul2 : 2 * δ ≤ 2 * (δ + 1) * (δ * (δ - k) + (δ - k) ^ 2 + 2) := by
      nlinarith only [hmul1]
    omega
  rcases hsub with hH | hL
  · obtain ⟨E', hE', ⟨iso⟩⟩ := exists_iso_deleteEdges_hGraphCoreEdges hH hmin
    have hE'_ne : E'.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hempty ↦ by
      subst hempty; rw [Finset.coe_empty, deleteEdges_empty] at iso; exact hnot (.inl ⟨iso⟩)
    obtain ⟨e₀, he₀⟩ := hE'_ne
    induction e₀ using Sym2.ind with
    | h u₀ v₀ =>
      have hle := deleteEdges_anti (G := HGraph n k δ)
        (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr he₀))
      have ⟨hadj0, hu₀X, hv₀X⟩ := mk_mem_hGraphCoreEdges.mp (hE' he₀)
      refine lt_of_le_of_lt
        (iso.adjSpectralRadius_eq.trans_le (adjSpectralRadius_mono hle)) ?_
      refine adjSpectralRadius_threePart_deleteEdges_singleton_lt (HGraph n k δ) hk hn
        (hPartY n k δ) (hPartZ n k δ) (hPartX n k δ)
        (disjoint_hPartY_hPartZ n k δ) (disjoint_hPartY_hPartX n k δ)
        (disjoint_hPartZ_hPartX n k δ) (hPartY_union_hPartZ_union_hPartX n k δ)
        (by rw [card_hPartY]; omega) (by rw [card_hPartY]) (card_hPartX n k δ)
        (by rw [card_hPartY, card_hPartZ]; omega)
        (fun y hy j ↦ by
          rcases mem_hPartY.mp hy with ⟨_, rfl⟩; rcases j with _ | (_ | _) <;> simp [eq_comm])
        (fun z hz j ↦ by
          rcases mem_hPartZ.mp hz with ⟨_, rfl⟩; rcases j with _ | (_ | _) <;> simp [eq_comm])
        (fun x hx j _ ↦ by
          rcases mem_hPartX.mp hx with ⟨_, rfl⟩; rcases j with _ | (_ | _) <;> simp_all)
        ((HGraph n k δ).ne_of_adj hadj0) hu₀X hv₀X
  · obtain ⟨E', hE', ⟨iso⟩⟩ := exists_iso_deleteEdges_lGraphCoreEdges hL hmin
    have hE'_ne : E'.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hempty ↦ by
      subst hempty; rw [Finset.coe_empty, deleteEdges_empty] at iso; exact hnot (.inr ⟨iso⟩)
    obtain ⟨e₀, he₀⟩ := hE'_ne
    induction e₀ using Sym2.ind with
    | h u₀ v₀ =>
      have hle := deleteEdges_anti (G := LGraph n k δ)
        (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr he₀))
      have ⟨hadj0, hu₀X, hv₀X⟩ := mk_mem_lGraphCoreEdges.mp (hE' he₀)
      refine lt_of_le_of_lt
        (iso.adjSpectralRadius_eq.trans_le (adjSpectralRadius_mono hle)) ?_
      refine adjSpectralRadius_threePart_deleteEdges_singleton_lt (LGraph n k δ) hk hn
        (lPartY n k δ) (lPartZ n k δ) (lPartX n k δ)
        (disjoint_lPartY_lPartZ n k δ) (disjoint_lPartY_lPartX n k δ)
        (disjoint_lPartZ_lPartX n k δ) (lPartY_union_lPartZ_union_lPartX n k δ)
        (by rw [card_lPartY]; omega) (by rw [card_lPartY]; omega) (card_lPartX n k δ)
        (by rw [card_lPartY, card_lPartZ]; omega)
        (fun y hy j ↦ by
          rcases mem_lPartY.mp hy with ⟨_, rfl⟩; rcases j with _ | (_ | _) <;> simp [eq_comm])
        (fun z hz j ↦ by
          rcases mem_lPartZ.mp hz with ⟨_, rfl⟩; rcases j with _ | (_ | _) <;> simp [eq_comm])
        (fun x hx j _ ↦ by
          rcases mem_lPartX.mp hx with ⟨_, rfl⟩
          rcases j with _ | (_ | _) <;> simp_all [eq_comm])
        ((LGraph n k δ).ne_of_adj hadj0) hu₀X hv₀X

private lemma adjSpectralRadius_threePart_poly_lt
    {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (pY pZ pX : Finset W)
    (hYZ : Disjoint pY pZ) (hYX : Disjoint pY pX) (hZX : Disjoint pZ pX)
    (huniv : pY ∪ pZ ∪ pX = Finset.univ)
    (hY_nbr : ∀ y ∈ pY, ∀ j : W, H.Adj y j ↔ j ≠ y)
    (hZ_nbr : ∀ z ∈ pZ, ∀ j : W, H.Adj z j ↔ j ∈ pY ∪ pZ ∧ j ≠ z)
    {u₀ v₀ : W} (hu₀v₀ : u₀ ≠ v₀) (hu₀_notX : u₀ ∉ pX) (hv₀_notX : v₀ ∉ pX)
    {M B A P Xw dX : ℝ} (S_X : W → Finset W)
    (hYZ_card : (pY.card : ℝ) + (pZ.card : ℝ) = M + 1)
    (hXw_pos : 0 < Xw) (hA_nn : 0 ≤ A) (hP_nn : 0 ≤ P) (hBP : P < B)
    (hX_sub : ∀ x ∈ pX, ∀ j : W, H.Adj x j → j ∈ pY ∪ S_X x)
    (hSX_disj : ∀ x ∈ pX, Disjoint pY (S_X x))
    (hSX_X : ∀ x ∈ pX, S_X x ⊆ pX)
    (hSX_card : ∀ x ∈ pX, ((S_X x).card : ℝ) ≤ dX)
    (h1 : (pY.card : ℝ) * (B + A) + dX * Xw < M * Xw)
    (h2 : ((pY.card : ℝ) - 1) * A + (pX.card : ℝ) * Xw < M * A + 2 * P)
    (h3 : (pY.card : ℝ) * A + (pX.card : ℝ) * Xw + M * P < B + M * A)
    (h4 : (pY.card : ℝ) * A < 2 * P)
    (h5 : (pY.card : ℝ) * A + M * P < B) :
    (H.deleteEdges {s(u₀, v₀)}).adjSpectralRadius < M := by
  classical
  let H' := H.deleteEdges {s(u₀, v₀)}
  let pen : W → ℝ := fun u ↦ if u = u₀ ∨ u = v₀ then P else 0
  let w : W → ℝ := fun u ↦
    if u ∈ pX then Xw else if u ∈ pY then B + A - pen u else B - pen u
  have hw_pos : ∀ i, 0 < w i := fun i ↦ by
    dsimp [w, pen]; split_ifs <;> linarith only [hXw_pos, hA_nn, hP_nn, hBP]
  have hmem_YZ : ∀ u : W, u ∉ pX → u ∈ pY ∪ pZ := fun u huX ↦
    (Finset.mem_union.mp (huniv ▸ Finset.mem_univ u)).resolve_right huX
  have hpen_sum : ∑ u ∈ pY ∪ pZ, pen u = 2 * P := by
    have heq : ∑ u ∈ pY ∪ pZ, pen u = ∑ _u ∈ ({u₀, v₀} : Finset W), P := by
      rw [← Finset.sum_subset (Finset.insert_subset (hmem_YZ u₀ hu₀_notX)
        (Finset.singleton_subset_iff.mpr (hmem_YZ v₀ hv₀_notX)))]
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu; simp [pen, hu]
      · intro u _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot; simp [pen, hnot]
    rw [heq, Finset.sum_pair hu₀v₀]; ring
  have hSYZ : ∑ u ∈ pY ∪ pZ, w u = (M + 1) * B + (pY.card : ℝ) * A - 2 * P := by
    rw [Finset.sum_union hYZ]
    have hY : ∑ u ∈ pY, w u = (pY.card : ℝ) * (B + A) - ∑ u ∈ pY, pen u := by
      have : ∑ u ∈ pY, w u = ∑ u ∈ pY, (B + A - pen u) :=
        Finset.sum_congr rfl fun u hu ↦ by simp [w, Finset.disjoint_left.mp hYX hu, hu]
      rw [this, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hZ : ∑ u ∈ pZ, w u = (pZ.card : ℝ) * B - ∑ u ∈ pZ, pen u := by
      have : ∑ u ∈ pZ, w u = ∑ u ∈ pZ, (B - pen u) :=
        Finset.sum_congr rfl fun u hu ↦ by
          simp [w, Finset.disjoint_left.mp hZX hu, Finset.disjoint_right.mp hYZ hu]
      rw [this, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hpen_split : ∑ u ∈ pY, pen u + ∑ u ∈ pZ, pen u = 2 * P := by
      rw [← Finset.sum_union hYZ, hpen_sum]
    calc ∑ u ∈ pY, w u + ∑ u ∈ pZ, w u
        = ((pY.card : ℝ) + (pZ.card : ℝ)) * B + (pY.card : ℝ) * A -
            (∑ u ∈ pY, pen u + ∑ u ∈ pZ, pen u) := by rw [hY, hZ]; ring
      _ = (M + 1) * B + (pY.card : ℝ) * A - 2 * P := by rw [hYZ_card, hpen_split]
  have hSX : ∑ u ∈ pX, w u = (pX.card : ℝ) * Xw := by
    have : ∑ u ∈ pX, w u = ∑ _u ∈ pX, Xw :=
      Finset.sum_congr rfl fun u hu ↦ by simp [w, hu]
    rw [this, Finset.sum_const, nsmul_eq_mul]
  have htot : ∑ u ∈ Finset.univ, w u = (∑ u ∈ pY ∪ pZ, w u) + ∑ u ∈ pX, w u := by
    rw [← huniv, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hYX, hZX⟩)]
  have hpair_ge : 2 * B - 2 * P ≤ w u₀ + w v₀ := by
    have hw_ge : ∀ u, u ∉ pX → u = u₀ ∨ u = v₀ → B - P ≤ w u := fun u huX hu_ep ↦ by
      dsimp [w, pen]; split_ifs <;> linarith only [hA_nn]
    linarith only [hw_ge u₀ hu₀_notX (.inl rfl), hw_ge v₀ hv₀_notX (.inr rfl)]
  have : Nonempty W := ⟨u₀⟩
  refine adjSpectralRadius_lt_of_pos_mulVec_lt hw_pos fun i ↦ ?_
  rw [adjMatrix_mulVec_apply]
  change ∑ j ∈ H'.neighborFinset i, w j < M * w i
  by_cases hiX : i ∈ pX
  · have hwi : w i = Xw := by simp [w, hiX]
    have hnbr_sub : H'.neighborFinset i ⊆ pY ∪ S_X i := fun j hj ↦
      hX_sub i hiX j (deleteEdges_le _ ((mem_neighborFinset H' i j).mp hj))
    have hSY_le : ∑ j ∈ pY, w j ≤ (pY.card : ℝ) * (B + A) := by
      have hle : ∑ j ∈ pY, w j ≤ ∑ _j ∈ pY, (B + A) := Finset.sum_le_sum fun j hj ↦ by
        have hp0 : 0 ≤ pen j := by dsimp [pen]; split_ifs <;> linarith only [hP_nn]
        simp only [w, Finset.disjoint_left.mp hYX hj, ↓reduceIte, hj]; linarith only [hp0]
      rwa [Finset.sum_const, nsmul_eq_mul] at hle
    have hSXi_le : ∑ j ∈ S_X i, w j ≤ dX * Xw := by
      have hc : ∑ j ∈ S_X i, w j = ∑ _j ∈ S_X i, Xw :=
        Finset.sum_congr rfl fun j hj ↦ by simp [w, hSX_X i hiX hj]
      rw [hc, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hSX_card i hiX) hXw_pos.le
    have hle : ∑ j ∈ H'.neighborFinset i, w j ≤ (pY.card : ℝ) * (B + A) + dX * Xw := by
      calc ∑ j ∈ H'.neighborFinset i, w j
          ≤ ∑ j ∈ pY ∪ S_X i, w j :=
            Finset.sum_le_sum_of_subset_of_nonneg hnbr_sub fun j _ _ ↦ (hw_pos j).le
        _ = (∑ j ∈ pY, w j) + ∑ j ∈ S_X i, w j := Finset.sum_union (hSX_disj i hiX)
        _ ≤ (pY.card : ℝ) * (B + A) + dX * Xw := add_le_add hSY_le hSXi_le
    rw [hwi]; linarith only [hle, h1]
  · by_cases hiY : i ∈ pY
    · have hnbrH : H.neighborFinset i = Finset.univ.erase i := by
        ext j; simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
        exact hY_nbr i hiY j
      by_cases hi_ep : i = u₀ ∨ i = v₀
      · have hsum_le := sum_subset_erase_two_le (N := H'.neighborFinset i)
          (fun j ↦ (hw_pos j).le) hu₀v₀
          (Finset.mem_univ u₀) (Finset.mem_univ v₀) fun j hj ↦ by
            simp only [H', mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff,
              Sym2.eq_iff] at hj
            simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            rcases hi_ep with hi_eq | hi_eq
            · rw [hi_eq] at hj; exact ⟨fun h ↦ hj.2 (.inl ⟨rfl, h⟩), hj.1.ne'⟩
            · rw [hi_eq] at hj; exact ⟨hj.1.ne', fun h ↦ hj.2 (.inr ⟨rfl, h⟩)⟩
        have hpen : pen i = P := ite_eq_left_iff.mpr fun h ↦ absurd hi_ep h
        have hwi : w i = B + A - P := by
          dsimp [w]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiX,
            ite_eq_left_iff.mpr fun h ↦ absurd hiY h, hpen]
        rw [hwi]
        have hid : M * (B + A - P) - ((M + 1) * B + (pY.card : ℝ) * A - 2 * P +
            (pX.card : ℝ) * Xw - (2 * B - 2 * P)) =
            B + M * A - ((pY.card : ℝ) * A + (pX.card : ℝ) * Xw + M * P) := by ring
        linarith only [hsum_le, htot, hSYZ, hSX, hpair_ge, hid, h3]
      · have hnbr : H'.neighborFinset i = Finset.univ.erase i := by
          ext j; rw [← hnbrH]
          simp only [H', mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
            and_iff_left_iff_imp]
          push Not at hi_ep; tauto
        have hpen : pen i = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hi_ep
        have hwi : w i = B + A := by
          dsimp [w]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiX,
            ite_eq_left_iff.mpr fun h ↦ absurd hiY h, hpen, sub_zero]
        rw [hnbr, Finset.sum_erase_eq_sub (Finset.mem_univ i), htot, hSYZ, hSX, hwi]
        have hid : M * (B + A) - ((M + 1) * B + (pY.card : ℝ) * A - 2 * P +
            (pX.card : ℝ) * Xw - (B + A)) =
            M * A + 2 * P - (((pY.card : ℝ) - 1) * A + (pX.card : ℝ) * Xw) := by ring
        linarith only [hid, h2]
    · have hiZ : i ∈ pZ := (Finset.mem_union.mp (hmem_YZ i hiX)).resolve_left hiY
      have hnbrH : H.neighborFinset i = (pY ∪ pZ).erase i := by
        ext j; simp only [mem_neighborFinset, Finset.mem_erase]
        exact (hZ_nbr i hiZ j).trans and_comm
      by_cases hi_ep : i = u₀ ∨ i = v₀
      · have hsum_le := sum_subset_erase_two_le (N := H'.neighborFinset i)
          (fun j ↦ (hw_pos j).le) hu₀v₀
          (hmem_YZ u₀ hu₀_notX) (hmem_YZ v₀ hv₀_notX) fun j hj ↦ by
            have hjH : j ∈ H.neighborFinset i := by rw [mem_neighborFinset] at hj ⊢; exact hj.1
            rw [hnbrH, Finset.mem_erase] at hjH
            simp only [H', mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff,
              Sym2.eq_iff] at hj
            simp only [Finset.mem_erase]
            rcases hi_ep with hi_eq | hi_eq
            · rw [hi_eq] at hjH hj; exact ⟨fun h ↦ hj.2 (.inl ⟨rfl, h⟩), hjH.1, hjH.2⟩
            · rw [hi_eq] at hjH hj; exact ⟨hjH.1, fun h ↦ hj.2 (.inr ⟨rfl, h⟩), hjH.2⟩
        have hpen : pen i = P := ite_eq_left_iff.mpr fun h ↦ absurd hi_ep h
        have hwi : w i = B - P := by
          dsimp [w]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiX,
            ite_eq_right_iff.mpr fun h ↦ absurd h hiY, hpen]
        rw [hwi]
        have hid : M * (B - P) - ((M + 1) * B + (pY.card : ℝ) * A - 2 * P - (2 * B - 2 * P)) =
            B - ((pY.card : ℝ) * A + M * P) := by ring
        linarith only [hsum_le, hSYZ, hpair_ge, hid, h5]
      · have hnbr : H'.neighborFinset i = (pY ∪ pZ).erase i := by
          ext j; rw [← hnbrH]
          simp only [H', mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
            and_iff_left_iff_imp]
          push Not at hi_ep; tauto
        have hpen : pen i = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hi_ep
        have hwi : w i = B := by
          dsimp [w]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiX,
            ite_eq_right_iff.mpr fun h ↦ absurd h hiY, hpen, sub_zero]
        rw [hnbr, Finset.sum_erase_eq_sub (hmem_YZ i hiX), hSYZ, hwi]
        have hid : M * B - ((M + 1) * B + (pY.card : ℝ) * A - 2 * P - B) =
            2 * P - (pY.card : ℝ) * A := by ring
        linarith only [hid, h4]

/-- Proper spanning subgraphs of `HGraph n 0 δ` or `LGraph n 0 δ` with minimum degree at least `δ`
satisfy `G.adjSpectralRadius < (n : ℝ) - δ - 1` throughout Nikiforov's cubic regime
`2 ≤ δ` and `δ ^ 3 + δ + 4 ≤ n` (Theorem 1.6). -/
theorem adjSpectralRadius_lt_of_isSpanningSubgraphOf_HGraph_zero_or_LGraph_zero {n δ : ℕ}
    (hδ : 2 ≤ δ) (hn : δ ^ 3 + δ + 4 ≤ n)
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hsub : IsSpanningSubgraphOf G (HGraph n 0 δ) ∨ IsSpanningSubgraphOf G (LGraph n 0 δ))
    (hmin : δ ≤ G.minDegree)
    (hnot : ¬ (Nonempty (G ≃g HGraph n 0 δ) ∨ Nonempty (G ≃g LGraph n 0 δ))) :
    G.adjSpectralRadius < (n : ℝ) - δ - 1 := by
  classical
  have hδ_le_pow : δ ≤ δ ^ 3 := Nat.le_self_pow (by decide) δ
  have hn2δ : 2 * δ ≤ n := by omega
  let M : ℝ := (n : ℝ) - δ - 1
  let d : ℝ := (δ : ℝ)
  have hd2 : 2 ≤ d := by dsimp [d]; exact_mod_cast hδ
  have hM_ge : d ^ 3 + 3 ≤ M := by
    have hnat : δ ^ 3 + 3 ≤ n - δ - 1 := by omega
    have hcast : ((δ ^ 3 + 3 : ℕ) : ℝ) ≤ ((n - δ - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hcast
    push_cast at hcast; exact hcast
  set t : ℝ := d - 2
  set m : ℝ := M - (d ^ 3 + 3)
  have ht : 0 ≤ t := by dsimp [t]; linarith only [hd2]
  have hm : 0 ≤ m := by dsimp [m]; linarith only [hM_ge]
  have hd_eq : d = 2 + t := by dsimp [t]; ring
  have hM_eq : M = (2 + t) ^ 3 + 3 + m := by dsimp [m]; rw [hd_eq]; ring
  have hM11 : 11 ≤ M := by
    have hnn : 0 ≤ 12 * t + 6 * t ^ 2 + t ^ 3 + m := by positivity
    have heq : M = 11 + (12 * t + 6 * t ^ 2 + t ^ 3 + m) := by rw [hM_eq]; ring
    linarith only [hnn, heq]
  rcases hsub with hH | hL
  · obtain ⟨E', hE', ⟨iso⟩⟩ := exists_iso_deleteEdges_hGraphCoreEdges hH hmin
    have hE'_ne : E'.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hempty ↦ by
      subst hempty; rw [Finset.coe_empty, deleteEdges_empty] at iso; exact hnot (.inl ⟨iso⟩)
    obtain ⟨e₀, he₀⟩ := hE'_ne
    induction e₀ using Sym2.ind with
    | h u₀ v₀ =>
      have hle := deleteEdges_anti (G := HGraph n 0 δ)
        (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr he₀))
      have ⟨hadj0, hu₀X, hv₀X⟩ := mk_mem_hGraphCoreEdges.mp (hE' he₀)
      refine lt_of_le_of_lt
        (iso.adjSpectralRadius_eq.trans_le (adjSpectralRadius_mono hle)) ?_
      let B : ℝ := 2 * d * M ^ 2 * (M + 1)
      let P : ℝ := d * M * (M + 1)
      let A : ℝ := M * (2 * M + 1)
      let Xw : ℝ := 2 * d ^ 2 * M * (M + 1) + d * (2 * M + 2)
      have hY_card : ((hPartY n 0 δ).card : ℝ) = d := by rw [card_hPartY]
      have hX_card : ((hPartX n 0 δ).card : ℝ) = d := by rw [card_hPartX, Nat.sub_zero]
      have hYZ_card : ((hPartY n 0 δ).card : ℝ) + ((hPartZ n 0 δ).card : ℝ) = M + 1 := by
        rw [card_hPartY, card_hPartZ, Nat.add_zero]
        have : (δ : ℝ) + ((n - 2 * δ : ℕ) : ℝ) = (n : ℝ) - δ := by
          rw [Nat.cast_sub hn2δ, Nat.cast_mul, Nat.cast_ofNat]; ring
        dsimp [M]; linarith only [this]
      refine adjSpectralRadius_threePart_poly_lt (HGraph n 0 δ)
        (hPartY n 0 δ) (hPartZ n 0 δ) (hPartX n 0 δ)
        (disjoint_hPartY_hPartZ n 0 δ) (disjoint_hPartY_hPartX n 0 δ)
        (disjoint_hPartZ_hPartX n 0 δ) (hPartY_union_hPartZ_union_hPartX n 0 δ)
        (fun y hy j ↦ by
          rcases mem_hPartY.mp hy with ⟨_, rfl⟩
          rcases j with _ | (_ | _) <;> simp [HGraph_adj, eq_comm])
        (fun z hz j ↦ by
          rcases mem_hPartZ.mp hz with ⟨_, rfl⟩
          rcases j with _ | (_ | _) <;> simp [HGraph_adj, eq_comm])
        ((HGraph n 0 δ).ne_of_adj hadj0) hu₀X hv₀X
        (M := M) (B := B) (A := A) (P := P) (Xw := Xw) (dX := 0) (fun _ ↦ ∅) hYZ_card
        (by dsimp [Xw]; rw [hd_eq, hM_eq]; positivity)
        (by dsimp [A]; rw [hM_eq]; positivity)
        (by dsimp [P]; rw [hd_eq, hM_eq]; positivity)
        (by
          have hp : 0 < P := by dsimp [P]; rw [hd_eq, hM_eq]; positivity
          have hdiff : B - P = P * (2 * M - 1) := by dsimp [B, P]; ring
          have : 0 < P * (2 * M - 1) := mul_pos hp (by linarith only [hM11])
          linarith only [hdiff, this])
        (fun x hx j hj ↦ by
          rcases mem_hPartX.mp hx with ⟨_, rfl⟩
          rcases j with _ | (_ | _) <;> simp_all [HGraph_adj])
        (fun _ _ ↦ Finset.disjoint_empty_right _)
        (fun _ _ ↦ Finset.empty_subset _)
        (fun _ _ ↦ by simp)
        (by
          rw [hY_card]
          have hid : M * Xw - (d * (B + A) + 0 * Xw) = d * M := by dsimp [B, A, Xw]; ring
          have hpos : 0 < d * M := by rw [hd_eq, hM_eq]; positivity
          linarith only [hid, hpos])
        (by
          rw [hY_card, hX_card]
          have hid : M * A + 2 * P - ((d - 1) * A + d * Xw) =
              850 + 419 * m + 53 * m ^ 2 + 2 * m ^ 3 + 1775 * t + 713 * t * m +
              48 * t * m ^ 2 + 1830 * t ^ 2 + 646 * t ^ 2 * m + 24 * t ^ 2 * m ^ 2 +
              1097 * t ^ 3 + 348 * t ^ 3 * m + 4 * t ^ 3 * m ^ 2 + 401 * t ^ 4 +
              120 * t ^ 4 * m + 82 * t ^ 5 + 24 * t ^ 5 * m + 7 * t ^ 6 + 2 * t ^ 6 * m := by
            dsimp [A, P, Xw]; rw [hd_eq, hM_eq]; ring
          have hpos : 0 < 850 + 419 * m + 53 * m ^ 2 + 2 * m ^ 3 + 1775 * t + 713 * t * m +
              48 * t * m ^ 2 + 1830 * t ^ 2 + 646 * t ^ 2 * m + 24 * t ^ 2 * m ^ 2 +
              1097 * t ^ 3 + 348 * t ^ 3 * m + 4 * t ^ 3 * m ^ 2 + 401 * t ^ 4 +
              120 * t ^ 4 * m + 82 * t ^ 5 + 24 * t ^ 5 * m + 7 * t ^ 6 + 2 * t ^ 6 * m := by
            positivity
          linarith only [hid, hpos])
        (by
          rw [hY_card, hX_card]
          have hid : B + M * A - (d * A + d * Xw + M * P) =
              2973 + 1052 * m + 115 * m ^ 2 + 4 * m ^ 3 + 10559 * t + 2540 * t * m +
              152 * t * m ^ 2 + t * m ^ 3 + 18624 * t ^ 2 + 3022 * t ^ 2 * m +
              96 * t ^ 2 * m ^ 2 + 20756 * t ^ 3 + 2152 * t ^ 3 * m + 28 * t ^ 3 * m ^ 2 +
              15980 * t ^ 4 + 976 * t ^ 4 * m + 3 * t ^ 4 * m ^ 2 + 8794 * t ^ 5 +
              276 * t ^ 5 * m + 3477 * t ^ 6 + 44 * t ^ 6 * m + 968 * t ^ 7 +
              3 * t ^ 7 * m + 180 * t ^ 8 + 20 * t ^ 9 + t ^ 10 := by
            dsimp [B, A, P, Xw]; rw [hd_eq, hM_eq]; ring
          have hpos : 0 < 2973 + 1052 * m + 115 * m ^ 2 + 4 * m ^ 3 + 10559 * t + 2540 * t * m +
              152 * t * m ^ 2 + t * m ^ 3 + 18624 * t ^ 2 + 3022 * t ^ 2 * m +
              96 * t ^ 2 * m ^ 2 + 20756 * t ^ 3 + 2152 * t ^ 3 * m + 28 * t ^ 3 * m ^ 2 +
              15980 * t ^ 4 + 976 * t ^ 4 * m + 3 * t ^ 4 * m ^ 2 + 8794 * t ^ 5 +
              276 * t ^ 5 * m + 3477 * t ^ 6 + 44 * t ^ 6 * m + 968 * t ^ 7 +
              3 * t ^ 7 * m + 180 * t ^ 8 + 20 * t ^ 9 + t ^ 10 := by positivity
          linarith only [hid, hpos])
        (by
          rw [hY_card]
          have hid : 2 * P - d * A = d * M := by dsimp [P, A]; ring
          have hpos : 0 < d * M := by rw [hd_eq, hM_eq]; positivity
          linarith only [hid, hpos])
        (by
          rw [hY_card]
          have hid : B - (d * A + M * P) = d * M * (M * (M - 1) - 1) := by
            dsimp [B, A, P]; ring
          have hpos : 0 < d * M * (M * (M - 1) - 1) := by
            have hd_pos : 0 < d * M := by rw [hd_eq, hM_eq]; positivity
            exact mul_pos hd_pos (by nlinarith only [hM11])
          linarith only [hid, hpos])
  · obtain ⟨E', hE', ⟨iso⟩⟩ := exists_iso_deleteEdges_lGraphCoreEdges hL hmin
    have hE'_ne : E'.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hempty ↦ by
      subst hempty; rw [Finset.coe_empty, deleteEdges_empty] at iso; exact hnot (.inr ⟨iso⟩)
    obtain ⟨e₀, he₀⟩ := hE'_ne
    induction e₀ using Sym2.ind with
    | h u₀ v₀ =>
      have hle := deleteEdges_anti (G := LGraph n 0 δ)
        (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr he₀))
      have ⟨hadj0, hu₀X, hv₀X⟩ := mk_mem_lGraphCoreEdges.mp (hE' he₀)
      refine lt_of_le_of_lt
        (iso.adjSpectralRadius_eq.trans_le (adjSpectralRadius_mono hle)) ?_
      let B : ℝ := 2 * M * (M - d + 1)
      let P : ℝ := M - d + 1
      let A : ℝ := M - d + 1
      let Xw : ℝ := 2 * M + 2
      have hY_card : ((lPartY n 0 δ).card : ℝ) = 1 := by rw [card_lPartY]; norm_num
      have hX_card : ((lPartX n 0 δ).card : ℝ) = d := by rw [card_lPartX, Nat.sub_zero]
      have hYZ_card : ((lPartY n 0 δ).card : ℝ) + ((lPartZ n 0 δ).card : ℝ) = M + 1 := by
        rw [card_lPartY, card_lPartZ, Nat.add_zero, Nat.cast_one, Nat.cast_sub (by omega),
          Nat.cast_sub (by omega), Nat.cast_one]
        dsimp [M]; ring
      have hP_pos : 0 < M - d + 1 := by
        have : M - d + 1 = 10 + m + 11 * t + 6 * t ^ 2 + t ^ 3 := by rw [hd_eq, hM_eq]; ring
        rw [this]; positivity
      refine adjSpectralRadius_threePart_poly_lt (LGraph n 0 δ)
        (lPartY n 0 δ) (lPartZ n 0 δ) (lPartX n 0 δ)
        (disjoint_lPartY_lPartZ n 0 δ) (disjoint_lPartY_lPartX n 0 δ)
        (disjoint_lPartZ_lPartX n 0 δ) (lPartY_union_lPartZ_union_lPartX n 0 δ)
        (fun y hy j ↦ by
          rcases mem_lPartY.mp hy with ⟨_, rfl⟩
          rcases j with _ | (_ | _) <;> simp [LGraph_adj, eq_comm])
        (fun z hz j ↦ by
          rcases mem_lPartZ.mp hz with ⟨_, rfl⟩
          rcases j with _ | (_ | _) <;> simp [LGraph_adj, eq_comm])
        ((LGraph n 0 δ).ne_of_adj hadj0) hu₀X hv₀X
        (M := M) (B := B) (A := A) (P := P) (Xw := Xw) (dX := d - 1)
        (fun x ↦ (lPartX n 0 δ).erase x) hYZ_card
        (by dsimp [Xw]; rw [hM_eq]; positivity)
        hP_pos.le hP_pos.le
        (by
          have hdiff : B - P = (2 * M - 1) * (M - d + 1) := by dsimp [B, P]; ring
          have : 0 < (2 * M - 1) * (M - d + 1) := mul_pos (by linarith only [hM11]) hP_pos
          linarith only [hdiff, this])
        (fun x hx j hj ↦ by
          rcases mem_lPartX.mp hx with ⟨_, rfl⟩
          rcases j with _ | (_ | _) <;> simp_all [LGraph_adj, eq_comm])
        (fun x _ ↦ (disjoint_lPartY_lPartX n 0 δ).mono_right (Finset.erase_subset _ _))
        (fun x _ ↦ Finset.erase_subset x (lPartX n 0 δ))
        (fun x hx ↦ by
          rw [Finset.card_erase_of_mem hx, Nat.cast_sub (Finset.card_pos.mpr ⟨x, hx⟩),
            hX_card, Nat.cast_one])
        (by
          rw [hY_card]
          have hid : M * Xw - (1 * (B + A) + (d - 1) * Xw) = M - d + 1 := by
            dsimp [B, A, Xw]; ring
          linarith only [hid, hP_pos])
        (by
          rw [hY_card, hX_card]
          have hid : M * A + 2 * P - ((1 - 1) * A + d * Xw) =
              82 + 19 * m + m ^ 2 + 191 * t + 21 * t * m + 222 * t ^ 2 +
              12 * t ^ 2 * m + 145 * t ^ 3 + 2 * t ^ 3 * m + 57 * t ^ 4 +
              12 * t ^ 5 + t ^ 6 := by
            dsimp [A, P, Xw]; rw [hd_eq, hM_eq]; ring
          have hpos : 0 < 82 + 19 * m + m ^ 2 + 191 * t + 21 * t * m + 222 * t ^ 2 +
              12 * t ^ 2 * m + 145 * t ^ 3 + 2 * t ^ 3 * m + 57 * t ^ 4 +
              12 * t ^ 5 + t ^ 6 := by positivity
          linarith only [hid, hpos])
        (by
          rw [hY_card, hX_card]
          have hid : B + M * A - (1 * A + d * Xw + M * P) =
              162 + 37 * m + 2 * m ^ 2 + 399 * t + 44 * t * m + 462 * t ^ 2 +
              24 * t ^ 2 * m + 301 * t ^ 3 + 4 * t ^ 3 * m + 116 * t ^ 4 +
              24 * t ^ 5 + 2 * t ^ 6 := by
            dsimp [B, A, P, Xw]; rw [hd_eq, hM_eq]; ring
          have hpos : 0 < 162 + 37 * m + 2 * m ^ 2 + 399 * t + 44 * t * m + 462 * t ^ 2 +
              24 * t ^ 2 * m + 301 * t ^ 3 + 4 * t ^ 3 * m + 116 * t ^ 4 +
              24 * t ^ 5 + 2 * t ^ 6 := by positivity
          linarith only [hid, hpos])
        (by
          rw [hY_card]
          have hid : 2 * P - 1 * A = M - d + 1 := by dsimp [P, A]; ring
          linarith only [hid, hP_pos])
        (by
          rw [hY_card]
          have hid : B - (1 * A + M * P) = (M - 1) * (M - d + 1) := by dsimp [B, A, P]; ring
          have hpos : 0 < (M - 1) * (M - d + 1) := mul_pos (by linarith only [hM11]) hP_pos
          linarith only [hid, hpos])

end SubgraphSpectralBound


end Papers.arxiv_2109_01973
