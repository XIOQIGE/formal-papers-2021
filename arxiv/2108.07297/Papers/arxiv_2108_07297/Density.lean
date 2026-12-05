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

import PaperLib.Combinatorics.RamseyTuran.LocalDensity
import Mathlib.Algebra.Order.Chebyshev

/-!
# Extremal Graphs for the Sparse Halves Conjecture: Density and Stability Bounds

This module builds on `Papers.arxiv_2108_07297.Basic` and the triangle-free local density
results in `PaperLib.Combinatorics.RamseyTuran.LocalDensity` to establish the neighborhood
density consequences, global edge-density lower bounds, neighborhood stability inequality,
two-independent-set and maximum-degree upper bounds, and three-independent-set stability lower
bound for even-order sparse-halves extremal graphs:

1. **Triangle-free subset and neighborhood local-density consequences**: for an even-order
   sparse-halves extremal graph `G`, every triangle-free induced vertex subset `Y` satisfies
   `3 * |Y| ≤ 2 * |V|` and, when `|V| / 2 ≤ |Y|`,
   `(|V|² / 18) * (|Y| / (|V| - |Y|)) ≤ e(Y)`. In particular, every vertex `x` satisfies
   `3 * d(x) ≤ 2 * |V|`, and whenever `|V| / 2 ≤ d(x)` its neighborhood `N(x)` satisfies the
   same edge lower bound and contains disjoint independent sets `A, B ⊆ N(x)` with
   `0 < t := |A| + |B|`, `d(x) ≤ |V| / 3 + 5 * t / 8 - |V|² / (18 * t)`, and
   `(4 / 3) * d(x) - (2 / 9) * |V| ≤ t`.
2. **Global edge-density lower bounds**: a self-contained proof that every nonempty even-order
   sparse-halves extremal graph satisfies `|V|² / 4 < e(G)`, followed by the sharper bound
   `(7 / 24) * |V|² ≤ e(G)` for all even-order sparse-halves extremal graphs.
3. **Neighborhood edge-count stability inequality**: if `e(G) = γ * |V|²` with `7 / 24 ≤ γ`, then
   every vertex `x` satisfies
   `(d(x) * |V|² / 324) * (((1 + 2 * γ) * d(x) - 8 * γ² * |V|) / (1 - 2 * γ)³) ≤ e(N(x))²`.
4. **Two-independent-set and maximum-degree upper bounds**: if `e(G) = γ * |V|²`, then any two
   disjoint independent sets `A, B` satisfy `|A| + |B| ≤ 2 * γ * |V|`, and every vertex `x`
   satisfies `d(x) ≤ ((3 / 2) * γ + 1 / 6) * |V|`.
5. **Three-independent-set stability bound**: for any even-order sparse-halves extremal graph
   with `e(G) = γ * |V|²`, there exist three pairwise disjoint independent sets `V₁, V₂, V₃`
   satisfying `|V| / (3 * (1 - 2 * γ)) ≤ |V₁| + |V₂| + |V₃|` and its cleared-denominator form
   `|V| ≤ 3 * (1 - 2 * γ) * (|V₁| + |V₂| + |V₃|)` (with `0 < 1 - 2 * γ` whenever `0 < |V|`).

## Main declarations

- **Local density consequences**:
  `IsSparseHalvesExtremal.three_mul_card_le_two_mul_of_cliqueFree_three`,
  `IsSparseHalvesExtremal.card_edgeFinset_induce_ge_of_cliqueFree_three`,
  `IsSparseHalvesExtremal.three_mul_degree_le_two_mul`,
  `IsSparseHalvesExtremal.card_edgeFinset_induce_neighborFinset_ge`,
  `IsSparseHalvesExtremal.exists_disjoint_isIndepSet_subset_neighborFinset`.
- **Global edge density lower bounds**:
  `IsSparseHalvesExtremal.card_edgeFinset_gt_sq_div_four`,
  `isSparseHalvesExtremal_fin_zero_not_gt_sq_div_four`,
  `IsSparseHalvesExtremal.card_edgeFinset_ge_seven_div_24`.
- **Neighborhood stability inequality**:
  `IsSparseHalvesExtremal.sq_card_edgeFinset_induce_neighborFinset_ge`.
- **Two-independent-set and degree bounds**:
  `IsSparseHalvesExtremal.card_add_card_le_two_mul_gamma`,
  `IsSparseHalvesExtremal.degree_le_three_halves_gamma_add_sixth`.
- **Three-independent-set stability bound**:
  `IsSparseHalvesExtremal.exists_three_disjoint_isIndepSet_sum_ge`,
  `IsSparseHalvesExtremal.one_sub_two_mul_gamma_pos`,
  `IsSparseHalvesExtremal.exists_three_disjoint_isIndepSet_mul_ge`.

## Source correspondence

Corresponds to `main.tex`:
- `\label{c:22}`:
  `IsSparseHalvesExtremal.three_mul_card_le_two_mul_of_cliqueFree_three`,
  `IsSparseHalvesExtremal.card_edgeFinset_induce_ge_of_cliqueFree_three`,
  `IsSparseHalvesExtremal.three_mul_degree_le_two_mul`,
  `IsSparseHalvesExtremal.card_edgeFinset_induce_neighborFinset_ge`,
  `IsSparseHalvesExtremal.exists_disjoint_isIndepSet_subset_neighborFinset`.
- `\label{l:2525}`:
  `IsSparseHalvesExtremal.sq_card_edgeFinset_induce_neighborFinset_ge`.
- `\label{l:33}` (together with the cited `e(G) > n² / 4` estimate on line 944, proved
  self-contained here):
  `IsSparseHalvesExtremal.card_edgeFinset_gt_sq_div_four`,
  `isSparseHalvesExtremal_fin_zero_not_gt_sq_div_four`,
  `IsSparseHalvesExtremal.card_edgeFinset_ge_seven_div_24`.
- `\label{l:37}`:
  `IsSparseHalvesExtremal.card_add_card_le_two_mul_gamma`,
  `IsSparseHalvesExtremal.degree_le_three_halves_gamma_add_sixth`.
- `\label{l:41}`:
  `IsSparseHalvesExtremal.exists_three_disjoint_isIndepSet_sum_ge`,
  `IsSparseHalvesExtremal.one_sub_two_mul_gamma_pos`,
  `IsSparseHalvesExtremal.exists_three_disjoint_isIndepSet_mul_ge`.

## Formalization Notes

None. (`IsSparseHalvesExtremal.card_edgeFinset_gt_sq_div_four` makes the standard nonempty-graph
convention `0 < Fintype.card V` explicit, with sharpness at `|V| = 0` witnessed by
`isSparseHalvesExtremal_fin_zero_not_gt_sq_div_four`, while `\label{l:33}` and `\label{l:41}` hold
for all even orders including `|V| = 0`.)
-/

@[expose] public section

open SimpleGraph Finset

namespace Papers.arxiv_2108_07297

/-! ### 1. Local Density Consequences for Triangle-Free Subsets and Neighborhoods -/

section SubgraphHelpers

variable {V : Type*}

private lemma cast_div_two_of_even {n : ℕ} (heven : Even n) :
    ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
  obtain ⟨m, hm⟩ := heven
  have h1 : n / 2 = m := by omega
  have h2 : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (show n = 2 * m by omega)
  rw [h1]; linarith

private lemma sq_div_eighteen_eq_two_ninths_half_sq {n : ℕ} (heven : Even n) :
    (n : ℝ) ^ 2 / 18 = (2 / 9 : ℝ) * ((n / 2 : ℕ) : ℝ) ^ 2 := by
  rw [cast_div_two_of_even heven]; ring

private lemma card_edgeFinset_induce_map_subtype (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (X : Finset (S : Set V)) :
    ((G.induce (S : Set V)).induce (X : Set (S : Set V))).edgeFinset.card =
      (G.induce ((X.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) :
        Set V)).edgeFinset.card := by
  classical
  let X' : Finset V := X.map ⟨Subtype.val, Subtype.val_injective⟩
  have hmem : ∀ z ∈ X', ∃ hzS : z ∈ S, (⟨z, hzS⟩ : (S : Set V)) ∈ X := fun z hz ↦ by
    obtain ⟨u, huX, rfl⟩ := Finset.mem_map.mp hz
    exact ⟨u.2, huX⟩
  let e : (G.induce (S : Set V)).induce (X : Set (S : Set V)) ≃g G.induce (X' : Set V) :=
    { toFun := fun z ↦ ⟨z.1.1, Finset.mem_map.mpr ⟨z.1, z.2, rfl⟩⟩
      invFun := fun z ↦ ⟨⟨z.1, (hmem z.1 z.2).choose⟩, (hmem z.1 z.2).choose_spec⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact e.card_edgeFinset_eq

private lemma induce_union_cliqueFree_three_of_isIndepSet [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V)) :
    (G.induce ((A ∪ B : Finset V) : Set V)).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
  have hadj_ab : G.Adj a.1 b.1 := hs.isClique (by simp) (by simp) hab
  have hadj_ac : G.Adj a.1 c.1 := hs.isClique (by simp) (by simp) hac
  have hadj_bc : G.Adj b.1 c.1 := hs.isClique (by simp) (by simp) hbc
  rcases Finset.mem_union.mp (Finset.mem_coe.mp a.2) with ha | ha <;>
    rcases Finset.mem_union.mp (Finset.mem_coe.mp b.2) with hb | hb <;>
    rcases Finset.mem_union.mp (Finset.mem_coe.mp c.2) with hc | hc
  · exact hA ha hb hadj_ab.ne hadj_ab
  · exact hA ha hb hadj_ab.ne hadj_ab
  · exact hA ha hc hadj_ac.ne hadj_ac
  · exact hB hb hc hadj_bc.ne hadj_bc
  · exact hA hb hc hadj_bc.ne hadj_bc
  · exact hB ha hc hadj_ac.ne hadj_ac
  · exact hB ha hb hadj_ab.ne hadj_ab
  · exact hB ha hb hadj_ab.ne hadj_ab

end SubgraphHelpers

section LocalDensityConsequences

variable {V : Type*} [Fintype V]

private lemma induce_local_density_of_isSparseHalvesExtremal {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSparseHalvesExtremal G) (Y : Finset V) :
    ∀ X : Finset (Y : Set V), X.card = Fintype.card V / 2 →
      (Fintype.card V : ℝ) ^ 2 / 18 ≤
        (((G.induce (Y : Set V)).induce (X : Set (Y : Set V))).edgeFinset.card : ℝ) := by
  intro X hX
  rw [card_edgeFinset_induce_map_subtype]
  exact hG.card_edgeFinset_induce_ge (by rw [Finset.card_map, hX])

private lemma induce_neighborFinset_cliqueFree_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 4) (x : V) :
    (G.induce (G.neighborFinset x : Set V)).CliqueFree 3 := by
  classical
  intro s hs
  let s' : Finset V := s.map ⟨Subtype.val, Subtype.val_injective⟩
  have hx_not : x ∉ s' := fun hx ↦ by
    obtain ⟨u, _, huEq⟩ := Finset.mem_map.mp hx
    exact ((G.mem_neighborFinset x u.1).mp (Finset.mem_coe.mp u.2)).ne huEq.symm
  let K : Finset V := insert x s'
  have hK_card : K.card = 4 := by
    rw [Finset.card_insert_of_notMem hx_not, Finset.card_map, hs.card_eq]
  have hK_cl : G.IsClique (K : Set V) := by
    intro u hu v hv huv
    simp only [K, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, s', Finset.mem_map,
      Function.Embedding.coeFn_mk] at hu hv
    rcases hu with rfl | ⟨u', hu', rfl⟩
    · rcases hv with rfl | ⟨v', _, rfl⟩
      · exact (huv rfl).elim
      · exact (G.mem_neighborFinset u v'.1).mp (Finset.mem_coe.mp v'.2)
    · rcases hv with rfl | ⟨v', hv', rfl⟩
      · exact ((G.mem_neighborFinset v u'.1).mp (Finset.mem_coe.mp u'.2)).symm
      · exact hs.isClique hu' hv' (fun h ↦ huv (congrArg Subtype.val h))
  exact hcf K ⟨hK_cl, hK_card⟩

/-- In an even-order sparse-halves extremal graph `G`, every vertex subset `Y` that induces a
triangle-free subgraph satisfies `3 * Y.card ≤ 2 * Fintype.card V`. -/
theorem IsSparseHalvesExtremal.three_mul_card_le_two_mul_of_cliqueFree_three
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsSparseHalvesExtremal G)
    (heven : Even (Fintype.card V)) {Y : Finset V}
    (hcf : (G.induce (Y : Set V)).CliqueFree 3) :
    3 * Y.card ≤ 2 * Fintype.card V := by
  set n : ℕ := Fintype.card V
  rcases lt_or_ge Y.card (n / 2) with hlt | hge
  · omega
  · rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · have hemp : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
      rw [Finset.eq_empty_of_isEmpty Y, Finset.card_empty]; omega
    · have h6 : 6 ≤ n := hG.six_le_card_of_even_pos heven hn_pos
      have hcardY : Fintype.card (Y : Set V) = Y.card := by simp
      have hdense : ∀ X : Finset (Y : Set V), X.card = n / 2 →
          (2 / 9 : ℝ) * ((n / 2 : ℕ) : ℝ) ^ 2 ≤
            (((G.induce (Y : Set V)).induce (X : Set (Y : Set V))).edgeFinset.card : ℝ) := by
        intro X hX
        rw [← sq_div_eighteen_eq_two_ninths_half_sq heven]
        exact induce_local_density_of_isSparseHalvesExtremal hG Y X hX
      have h34 := hcf.three_mul_card_le_four_mul_of_local_density (by omega) (by omega) hdense
      rw [hcardY] at h34
      obtain ⟨m, hm⟩ := heven
      omega

/-- **Triangle-free induced edge lower bound.** In an even-order sparse-halves extremal graph `G`,
every vertex subset `Y` of size at least `|V| / 2` inducing a triangle-free subgraph satisfies
`(|V|² / 18) * (|Y| / (|V| - |Y|)) ≤ e(Y)`. -/
theorem IsSparseHalvesExtremal.card_edgeFinset_induce_ge_of_cliqueFree_three
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsSparseHalvesExtremal G)
    (heven : Even (Fintype.card V)) {Y : Finset V} (hY : Fintype.card V / 2 ≤ Y.card)
    (hcf : (G.induce (Y : Set V)).CliqueFree 3) :
    ((Fintype.card V : ℝ) ^ 2 / 18) * ((Y.card : ℝ) / ((Fintype.card V : ℝ) - (Y.card : ℝ))) ≤
      ((G.induce (Y : Set V)).edgeFinset.card : ℝ) := by
  set n : ℕ := Fintype.card V
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · rw [hn0]; simp
  · have h6 : 6 ≤ n := hG.six_le_card_of_even_pos heven hn_pos
    have hcardY : Fintype.card (Y : Set V) = Y.card := by simp
    have hbound := hcf.card_edgeFinset_ge_mul_div_two_mul_sub (m := n / 2)
      (q := (n : ℝ) ^ 2 / 18) (by omega) (by omega)
      (sq_div_eighteen_eq_two_ninths_half_sq heven).ge
      (induce_local_density_of_isSparseHalvesExtremal hG Y)
    rw [hcardY, cast_div_two_of_even heven] at hbound
    calc ((n : ℝ) ^ 2 / 18) * ((Y.card : ℝ) / ((n : ℝ) - (Y.card : ℝ)))
        = ((Y.card : ℝ) * ((n : ℝ) ^ 2 / 18)) / (2 * ((n : ℝ) / 2) - (Y.card : ℝ)) := by ring
      _ ≤ ((G.induce (Y : Set V)).edgeFinset.card : ℝ) := hbound

/-- Every vertex `x` in an even-order sparse-halves extremal graph `G` satisfies
`3 * G.degree x ≤ 2 * Fintype.card V`. -/
theorem IsSparseHalvesExtremal.three_mul_degree_le_two_mul {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSparseHalvesExtremal G) (heven : Even (Fintype.card V))
    (x : V) :
    3 * G.degree x ≤ 2 * Fintype.card V := by
  rw [← G.card_neighborFinset_eq_degree]
  exact hG.three_mul_card_le_two_mul_of_cliqueFree_three heven
    (induce_neighborFinset_cliqueFree_three hG.cliqueFree x)

/-- **Neighborhood induced edge lower bound.** In an even-order sparse-halves extremal graph `G`,
every vertex `x` with `Fintype.card V / 2 ≤ G.degree x` satisfies
`(|V|² / 18) * (d(x) / (|V| - d(x))) ≤ e(N(x))`. -/
theorem IsSparseHalvesExtremal.card_edgeFinset_induce_neighborFinset_ge {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSparseHalvesExtremal G) (heven : Even (Fintype.card V))
    {x : V} (hdeg : Fintype.card V / 2 ≤ G.degree x) :
    ((Fintype.card V : ℝ) ^ 2 / 18) *
        ((G.degree x : ℝ) / ((Fintype.card V : ℝ) - (G.degree x : ℝ))) ≤
      ((G.induce (G.neighborFinset x : Set V)).edgeFinset.card : ℝ) := by
  have hcard : (G.neighborFinset x).card = G.degree x := G.card_neighborFinset_eq_degree x
  rw [← hcard]
  exact hG.card_edgeFinset_induce_ge_of_cliqueFree_three heven (by omega)
    (induce_neighborFinset_cliqueFree_three hG.cliqueFree x)

/-- **Two disjoint independent sets inside a large neighborhood.** In an even-order sparse-halves
extremal graph `G`, for every vertex `x` with `Fintype.card V / 2 ≤ G.degree x`, there exist
disjoint independent sets `A, B ⊆ G.neighborFinset x` with `0 < t := A.card + B.card` satisfying
both `d(x) ≤ |V| / 3 + 5 * t / 8 - |V|² / (18 * t)` and
`(4 / 3) * d(x) - (2 / 9) * |V| ≤ t`. -/
theorem IsSparseHalvesExtremal.exists_disjoint_isIndepSet_subset_neighborFinset
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsSparseHalvesExtremal G)
    (heven : Even (Fintype.card V)) {x : V} (hdeg : Fintype.card V / 2 ≤ G.degree x) :
    ∃ A B : Finset V,
      Disjoint A B ∧
      A ⊆ G.neighborFinset x ∧
      B ⊆ G.neighborFinset x ∧
      G.IsIndepSet (A : Set V) ∧
      G.IsIndepSet (B : Set V) ∧
      0 < A.card + B.card ∧
      (G.degree x : ℝ) ≤
        (Fintype.card V : ℝ) / 3 + (5 * ((A.card + B.card : ℕ) : ℝ)) / 8 -
          (Fintype.card V : ℝ) ^ 2 / (18 * ((A.card + B.card : ℕ) : ℝ)) ∧
      (4 / 3 : ℝ) * (G.degree x : ℝ) - (2 / 9 : ℝ) * (Fintype.card V : ℝ) ≤
        ((A.card + B.card : ℕ) : ℝ) := by
  set n : ℕ := Fintype.card V
  have h6 : 6 ≤ n := hG.six_le_card_of_even_pos heven (Fintype.card_pos_iff.mpr ⟨x⟩)
  have hcf := induce_neighborFinset_cliqueFree_three hG.cliqueFree x
  have hcardN : Fintype.card (G.neighborFinset x : Set V) = G.degree x := by
    simp only [Finset.coe_sort_coe, Fintype.card_coe, G.card_neighborFinset_eq_degree]
  have hdense : ∀ X : Finset (G.neighborFinset x : Set V), X.card = n / 2 →
      (2 / 9 : ℝ) * ((n / 2 : ℕ) : ℝ) ^ 2 ≤
        (((G.induce (G.neighborFinset x : Set V)).induce
          (X : Set (G.neighborFinset x : Set V))).edgeFinset.card : ℝ) := by
    intro X hX
    rw [← sq_div_eighteen_eq_two_ninths_half_sq heven]
    exact induce_local_density_of_isSparseHalvesExtremal hG (G.neighborFinset x) X hX
  obtain ⟨A₁, B₁, hdisj₁, hA₁, hB₁, hpos₁, hsharp, hlin⟩ :=
    hcf.exists_disjoint_isIndepSet_local_density (m := n / 2) (by omega) (by omega) hdense
  let f : (G.neighborFinset x : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let A : Finset V := A₁.map f
  let B : Finset V := B₁.map f
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun v hvA hvB ↦ by
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_map.mp hvA
    obtain ⟨u₂, hu₂, hEq⟩ := Finset.mem_map.mp hvB
    exact Finset.disjoint_left.mp hdisj₁ hu₁ ((Subtype.ext hEq) ▸ hu₂)
  have hsub : ∀ S : Finset (G.neighborFinset x : Set V), S.map f ⊆ G.neighborFinset x :=
    fun S v hv ↦ by obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv; exact Finset.mem_coe.mp u.2
  have hind : ∀ S : Finset (G.neighborFinset x : Set V),
      (G.induce (G.neighborFinset x : Set V)).IsIndepSet (S : Set (G.neighborFinset x : Set V)) →
      G.IsIndepSet ((S.map f : Finset V) : Set V) := fun S hS u hu v hv huv hadj ↦ by
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
    exact hS hu' hv' (fun h ↦ huv (congrArg Subtype.val h)) hadj
  have hm_real : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := cast_div_two_of_even heven
  rw [hcardN, hm_real] at hsharp
  rw [hm_real] at hlin
  refine ⟨A, B, hdisj, hsub A₁, hsub B₁, hind A₁ hA₁, hind B₁ hB₁,
    by simpa [A, B] using hpos₁, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_map]
    have hrew : (2 * ((n : ℝ) / 2)) / 3 + (5 * ((A₁.card + B₁.card : ℕ) : ℝ)) / 8 -
          (2 * ((n : ℝ) / 2) ^ 2) / (9 * ((A₁.card + B₁.card : ℕ) : ℝ)) =
        (n : ℝ) / 3 + (5 * ((A₁.card + B₁.card : ℕ) : ℝ)) / 8 -
          (n : ℝ) ^ 2 / (18 * ((A₁.card + B₁.card : ℕ) : ℝ)) := by ring
    linarith
  · rw [Finset.card_map, Finset.card_map]
    linarith

end LocalDensityConsequences

/-! ### 2. Triangle Double-Counting Helpers -/

section DegreeSum

variable {V : Type*} [Fintype V]

private lemma sum_degrees_eq_two_mul_gamma_sq (G : SimpleGraph V) [DecidableRel G.Adj] {γ : ℝ}
    (hγ_eq : (G.edgeFinset.card : ℝ) = γ * (Fintype.card V : ℝ) ^ 2) :
    ∑ x : V, (G.degree x : ℝ) = 2 * γ * (Fintype.card V : ℝ) ^ 2 := by
  have h : (∑ x : V, (G.degree x : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [h, hγ_eq]; ring

end DegreeSum

section TriangleDoubleCounting

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_commonNeighbors_eq_two_mul_card_edgeFinset_induce (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) :
    ∑ y ∈ G.neighborFinset x, (G.neighborFinset x ∩ G.neighborFinset y).card =
      2 * (G.induce (G.neighborFinset x : Set V)).edgeFinset.card := by
  rw [← G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce (G.neighborFinset x)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [G.degreeIn_def, G.neighborFinsetIn_eq_inter, Finset.inter_comm]

private lemma sq_sum_commonNeighbors_le (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ x : V, ∑ y ∈ G.neighborFinset x,
        ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ)) ^ 2 ≤
      (2 * (G.edgeFinset.card : ℝ)) *
        ∑ x : V, ∑ y ∈ G.neighborFinset x,
          ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ) ^ 2 := by
  let S : Finset (Σ _ : V, V) := Finset.univ.sigma fun x : V ↦ G.neighborFinset x
  have hS_card : (S.card : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    have hnat : S.card = 2 * G.edgeFinset.card := by
      rw [Finset.card_sigma, ← G.sum_degrees_eq_twice_card_edges]
      exact Finset.sum_congr rfl fun x _ ↦ G.card_neighborFinset_eq_degree x
    exact_mod_cast hnat
  have hcs := sq_sum_le_card_mul_sum_sq (s := S)
    (f := fun p : Σ _ : V, V ↦ ((G.neighborFinset p.1 ∩ G.neighborFinset p.2).card : ℝ))
  rw [hS_card, Finset.sum_sigma, Finset.sum_sigma] at hcs
  exact hcs

private lemma exists_triangle_commonNeighbors_sum_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : ℝ}
    (hpos : 0 < ∑ x : V, ∑ y ∈ G.neighborFinset x,
      ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ))
    (hle : c * (∑ x : V, ∑ y ∈ G.neighborFinset x,
        ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ)) ≤
      3 * ∑ x : V, ∑ y ∈ G.neighborFinset x,
        ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ) ^ 2) :
    ∃ x y z : V,
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧
      c ≤ ((G.neighborFinset y ∩ G.neighborFinset z).card : ℝ) +
        ((G.neighborFinset z ∩ G.neighborFinset x).card : ℝ) +
        ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ) := by
  let T : Finset (V × V × V) := Finset.univ.filter fun p ↦
    G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.2.2 p.1
  let t : V → V → ℝ := fun u v ↦ ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ)
  have hsum_proj : ∀ f : V → V → ℝ,
      ∑ p ∈ T, f p.1 p.2.1 =
        ∑ x : V, ∑ y ∈ G.neighborFinset x, t x y * f x y := fun f ↦ by
    have h1 : ∑ p ∈ T, f p.1 p.2.1 =
        ∑ x : V, ∑ y : V, ∑ z : V,
          if G.Adj x y ∧ G.Adj y z ∧ G.Adj z x then f x y else 0 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun x _ ↦ Fintype.sum_prod_type _
    rw [h1]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hinner : ∀ y : V,
        (∑ z : V, if G.Adj x y ∧ G.Adj y z ∧ G.Adj z x then f x y else 0) =
          if y ∈ G.neighborFinset x then t x y * f x y else 0 := fun y ↦ by
      by_cases hxy : G.Adj x y
      · have hyN : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
        rw [ite_eq_left_iff.mpr fun h ↦ (h hyN).elim]
        have hfilt : (Finset.univ.filter fun z : V ↦ G.Adj x y ∧ G.Adj y z ∧ G.Adj z x) =
            G.neighborFinset x ∩ G.neighborFinset y := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
            mem_neighborFinset, hxy]
          exact ⟨fun ⟨hyz, hzx⟩ ↦ ⟨hzx.symm, hyz⟩, fun ⟨hxz, hyz⟩ ↦ ⟨hyz, hxz.symm⟩⟩
        rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
      · have hyN : y ∉ G.neighborFinset x := fun h ↦ hxy ((G.mem_neighborFinset x y).mp h)
        rw [ite_eq_right_iff.mpr fun h ↦ (hyN h).elim]
        exact Finset.sum_eq_zero fun z _ ↦ ite_eq_right_iff.mpr fun h ↦ (hxy h.1).elim
    rw [Finset.sum_congr rfl fun y _ ↦ hinner y, ← Finset.sum_filter]
    congr 1; ext y; simp
  have hT_card : (T.card : ℝ) = ∑ x : V, ∑ y ∈ G.neighborFinset x, t x y := by
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum_proj (fun _ _ ↦ (1 : ℝ))
  have hsum_xy : ∑ p ∈ T, t p.1 p.2.1 =
      ∑ x : V, ∑ y ∈ G.neighborFinset x, t x y ^ 2 := by
    simpa [sq] using hsum_proj t
  have hcyc : ∀ g : V × V × V → ℝ,
      ∑ p ∈ T, g (p.2.1, p.2.2, p.1) = ∑ p ∈ T, g p := fun g ↦ by
    refine Finset.sum_bij (fun p _ ↦ (p.2.1, p.2.2, p.1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h3, h1⟩
    · intro ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq; rfl
    · intro q hq
      obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hq).2
      exact ⟨(q.2.2, q.1, q.2.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3, h1, h2⟩, rfl⟩
  have hsum_yz : ∑ p ∈ T, t p.2.1 p.2.2 = ∑ p ∈ T, t p.1 p.2.1 := hcyc (fun p ↦ t p.1 p.2.1)
  have hsum_zx : ∑ p ∈ T, t p.2.2 p.1 = ∑ p ∈ T, t p.1 p.2.1 :=
    (hcyc (fun p ↦ t p.2.1 p.2.2)).trans hsum_yz
  have hsum_all : ∑ p ∈ T, (t p.2.1 p.2.2 + t p.2.2 p.1 + t p.1 p.2.1) =
      3 * ∑ x : V, ∑ y ∈ G.neighborFinset x, t x y ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_yz, hsum_zx, hsum_xy]; ring
  have hT_ne : T.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp (by rw [hT_card]; exact hpos))
  by_contra hnone
  push Not at hnone
  have hlt : ∑ p ∈ T, (t p.2.1 p.2.2 + t p.2.2 p.1 + t p.1 p.2.1) < ∑ _p ∈ T, c := by
    refine Finset.sum_lt_sum_of_nonempty hT_ne fun p hp ↦ ?_
    obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hp).2
    exact hnone p.1 p.2.1 p.2.2 h1 h2 h3
  rw [Finset.sum_const, nsmul_eq_mul, hT_card, hsum_all] at hlt
  linarith

private lemma isIndepSet_inter_neighborFinset_of_cliqueFree_four {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 4) {u v : V} (huv : G.Adj u v) :
    G.IsIndepSet ((G.neighborFinset u ∩ G.neighborFinset v : Finset V) : Set V) := by
  intro a ha b hb hab hadj
  obtain ⟨hau, hav⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp ha)
  obtain ⟨hbu, hbv⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hb)
  have hua : G.Adj u a := (G.mem_neighborFinset u a).mp hau
  have hva : G.Adj v a := (G.mem_neighborFinset v a).mp hav
  have hub : G.Adj u b := (G.mem_neighborFinset u b).mp hbu
  have hvb : G.Adj v b := (G.mem_neighborFinset v b).mp hbv
  let K : Finset V := {u, v, a, b}
  have hK_card : K.card = 4 := by simp [K, huv.ne, hua.ne, hub.ne, hva.ne, hvb.ne, hab]
  have hK_cl : G.IsClique (K : Set V) := by
    intro p hp q hq hpq
    simp only [K, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
      first | exact (hpq rfl).elim | exact huv | exact huv.symm | exact hua | exact hua.symm |
        exact hub | exact hub.symm | exact hva | exact hva.symm | exact hvb | exact hvb.symm |
        exact hadj | exact hadj.symm
  exact hcf K ⟨hK_cl, hK_card⟩

private lemma disjoint_inter_neighborFinset_of_cliqueFree_four {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 4) {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) :
    Disjoint (G.neighborFinset y ∩ G.neighborFinset z)
      (G.neighborFinset z ∩ G.neighborFinset x) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  have hyw : G.Adj y w := (G.mem_neighborFinset y w).mp (Finset.mem_inter.mp hw1).1
  have hzw : G.Adj z w := (G.mem_neighborFinset z w).mp (Finset.mem_inter.mp hw1).2
  have hxw : G.Adj x w := (G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hw2).2
  let K : Finset V := {x, y, z, w}
  have hK_card : K.card = 4 := by simp [K, hxy.ne, hzx.ne', hxw.ne, hyz.ne, hyw.ne, hzw.ne]
  have hK_cl : G.IsClique (K : Set V) := by
    intro p hp q hq hpq
    simp only [K, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
      first | exact (hpq rfl).elim | exact hxy | exact hxy.symm | exact hyz | exact hyz.symm |
        exact hzx | exact hzx.symm | exact hxw | exact hxw.symm | exact hyw | exact hyw.symm |
        exact hzw | exact hzw.symm
  exact hcf K ⟨hK_cl, hK_card⟩

end TriangleDoubleCounting

/-! ### 3. Global Edge Density Lower Bounds -/

section GlobalEdgeDensity

variable {V : Type*} [Fintype V]

private lemma card_le_sub_mul_of_disjoint_isIndepSet_ge_half {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSparseHalvesExtremal G) (heven : Even (Fintype.card V))
    (hpos : 0 < Fintype.card V) {γ : ℝ}
    (hγ_eq : (G.edgeFinset.card : ℝ) = γ * (Fintype.card V : ℝ) ^ 2)
    {A B : Finset V} (hAB : Disjoint A B) (hA : G.IsIndepSet (A : Set V))
    (hB : G.IsIndepSet (B : Set V)) (hge : Fintype.card V / 2 ≤ A.card + B.card) :
    0 < (Fintype.card V : ℝ) - ((A.card + B.card : ℕ) : ℝ) ∧
      (Fintype.card V : ℝ) ≤
        ((Fintype.card V : ℝ) - ((A.card + B.card : ℕ) : ℝ)) * (18 * γ - 3) ∧
      (Fintype.card V : ℝ) ^ 2 / 18 ≤ (G.cutEdgeCount A B : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hpos
  have hn2_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  have hunion_card : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hAB
  have hunion_edges :
      ((G.induce ((A ∪ B : Finset V) : Set V)).edgeFinset.card : ℝ) =
        (G.cutEdgeCount A B : ℝ) := by
    exact_mod_cast G.card_edgeFinset_induce_union_of_isIndepSet hAB hA hB
  have hcf := induce_union_cliqueFree_three_of_isIndepSet hA hB
  have h3t := hG.three_mul_card_le_two_mul_of_cliqueFree_three heven hcf
  rw [hunion_card] at h3t
  have h3t_r : 3 * ((A.card + B.card : ℕ) : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by
    exact_mod_cast h3t
  have hden_pos : (0 : ℝ) < (Fintype.card V : ℝ) - ((A.card + B.card : ℕ) : ℝ) := by linarith
  have hbig := hG.card_edgeFinset_induce_ge_of_cliqueFree_three heven (by rwa [hunion_card]) hcf
  rw [hunion_edges, hunion_card] at hbig
  have hcut_le : (G.cutEdgeCount A B : ℝ) ≤ (γ - 2 / 9) * (Fintype.card V : ℝ) ^ 2 := by
    have h := hG.cutEdgeCount_le_card_edgeFinset_sub heven hAB hA hB
    rw [hγ_eq] at h; linarith
  have hfrac : ((A.card + B.card : ℕ) : ℝ) /
      ((Fintype.card V : ℝ) - ((A.card + B.card : ℕ) : ℝ)) ≤ 18 * γ - 4 := by nlinarith
  have hn_le : (Fintype.card V : ℝ) ≤
      ((Fintype.card V : ℝ) - ((A.card + B.card : ℕ) : ℝ)) * (18 * γ - 3) := by
    rw [div_le_iff₀ hden_pos] at hfrac; linarith
  have hge_r : (Fintype.card V : ℝ) / 2 ≤ ((A.card + B.card : ℕ) : ℝ) := by
    rw [← cast_div_two_of_even heven]; exact Nat.cast_le.mpr hge
  have hfrac_ge : (1 : ℝ) ≤ ((A.card + B.card : ℕ) : ℝ) /
      ((Fintype.card V : ℝ) - ((A.card + B.card : ℕ) : ℝ)) := by
    rw [le_div_iff₀ hden_pos]; linarith
  exact ⟨hden_pos, hn_le, by nlinarith⟩

private lemma false_of_exists_disjoint_isIndepSet_ge_linear {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSparseHalvesExtremal G) (heven : Even (Fintype.card V))
    (hpos : 0 < Fintype.card V) {γ : ℝ}
    (hγ_eq : (G.edgeFinset.card : ℝ) = γ * (Fintype.card V : ℝ) ^ 2)
    (hγ_le : γ ≤ 1 / 4) {A B : Finset V} (hAB : Disjoint A B)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (hL : ((11 / 4 : ℝ) * γ - 1 / 4) * (Fintype.card V : ℝ) ≤ ((A.card + B.card : ℕ) : ℝ)) :
    False := by
  classical
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hpos
  have hn2_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  have hγ_ge : (2 / 9 : ℝ) ≤ γ := by
    have h := hG.card_edgeFinset_ge_two_ninths_sq heven
    rw [hγ_eq] at h; nlinarith
  have hcut_le : (G.cutEdgeCount A B : ℝ) ≤ (γ - 2 / 9) * (Fintype.card V : ℝ) ^ 2 := by
    have h := hG.cutEdgeCount_le_card_edgeFinset_sub heven hAB hA hB
    rw [hγ_eq] at h; linarith
  rcases lt_or_ge (A.card + B.card) (Fintype.card V / 2) with hlt | hge
  · have hunion_card : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hAB
    have hunion_edges :
        ((G.induce ((A ∪ B : Finset V) : Set V)).edgeFinset.card : ℝ) =
          (G.cutEdgeCount A B : ℝ) := by
      exact_mod_cast G.card_edgeFinset_induce_union_of_isIndepSet hAB hA hB
    have hhi : ((A ∪ B).card : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
      rw [hunion_card, ← cast_div_two_of_even heven]
      exact Nat.cast_le.mpr hlt.le
    set L : ℝ := (11 / 4 : ℝ) * γ - 1 / 4 with hL_def
    have hL_gt : (1 / 3 : ℝ) < L := by linarith [hL_def]
    have hlo : (Fintype.card V : ℝ) / 3 ≤ ((A ∪ B).card : ℝ) := by
      rw [hunion_card]; nlinarith
    have hsm := hG.card_edgeFinset_induce_ge_small heven (A ∪ B) hlo hhi
    rw [hunion_edges, hunion_card] at hsm
    have hprod_le : (3 * L - 1) * (6 * L - 1) * (Fintype.card V : ℝ) ^ 2 ≤
        (3 * ((A.card + B.card : ℕ) : ℝ) - (Fintype.card V : ℝ)) *
          (6 * ((A.card + B.card : ℕ) : ℝ) - (Fintype.card V : ℝ)) := by
      have h1 : (3 * L - 1) * (Fintype.card V : ℝ) ≤
          3 * ((A.card + B.card : ℕ) : ℝ) - (Fintype.card V : ℝ) := by linarith
      have h2 : (6 * L - 1) * (Fintype.card V : ℝ) ≤
          6 * ((A.card + B.card : ℕ) : ℝ) - (Fintype.card V : ℝ) := by linarith
      have hp1 : 0 ≤ (3 * L - 1) * (Fintype.card V : ℝ) := by nlinarith
      have hp2 : 0 ≤ (6 * L - 1) * (Fintype.card V : ℝ) := by nlinarith
      linarith [mul_le_mul h1 h2 hp2 (hp1.trans h1)]
    have hpoly : (3 * L - 1) * (6 * L - 1) - 18 * γ + 4 ≤ 0 := by nlinarith
    have hident : 121 * 8 * ((3 * L - 1) * (6 * L - 1) - 18 * γ + 4) =
        (363 * γ - 90) ^ 2 + 7 := by rw [hL_def]; ring
    nlinarith [sq_nonneg (363 * γ - 90)]
  · have hcut_ge :=
      (card_le_sub_mul_of_disjoint_isIndepSet_ge_half hG heven hpos hγ_eq hAB hA hB hge).2.2
    nlinarith

private lemma powersetCard_avg_compl_ge {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (hG : IsSparseHalvesExtremal G) (heven : Even (Fintype.card V)) {N : Finset V}
    (hN : N.card < Fintype.card V / 2) :
    (Fintype.card V : ℝ) ^ 2 / 18 ≤
      ((G.induce (N : Set V)).edgeFinset.card : ℝ) +
        (((Fintype.card V / 2 - N.card : ℕ) : ℝ) / ((Nᶜ).card : ℝ)) * (G.cutEdgeCount N Nᶜ : ℝ) +
        (((Fintype.card V / 2 - N.card : ℕ) : ℝ) / ((Nᶜ).card : ℝ)) ^ 2 *
          ((G.induce ((Nᶜ : Finset V) : Set V)).edgeFinset.card : ℝ) := by
  obtain ⟨m, hm⟩ := heven
  have hdiv : Fintype.card V / 2 = m := by omega
  set k : ℕ := Fintype.card V / 2 - N.card
  set c : ℝ := (k : ℝ) / ((Nᶜ).card : ℝ) with hc_def
  have hk1 : 1 ≤ k := by omega
  have hW_card : (Nᶜ).card = Fintype.card V - N.card := Finset.card_compl N
  have hk_le_W : k ≤ (Nᶜ).card := by omega
  have hW_ge2 : 2 ≤ (Nᶜ).card := by omega
  have hdisj : Disjoint N Nᶜ := disjoint_compl_right
  have hW_pos : (0 : ℝ) < ((Nᶜ).card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNR : ∀ R ∈ (Nᶜ).powersetCard k,
      (Fintype.card V : ℝ) ^ 2 / 18 ≤
        ((G.induce ((N ∪ R : Finset V) : Set V)).edgeFinset.card : ℝ) := fun R hR ↦ by
    obtain ⟨hRW, hRk⟩ := Finset.mem_powersetCard.mp hR
    exact hG.card_edgeFinset_induce_ge
      (by rw [Finset.card_union_of_disjoint (hdisj.mono_right hRW), hRk]; omega)
  rcases eq_or_lt_of_le hk1 with hk_eq1 | hk2
  · have h1 := G.le_card_edgeFinset_induce_add_div_cut_of_forall_powersetCard_one hdisj
      (by omega) (by simpa [← hk_eq1] using hNR)
    have hc_eq : c = 1 / ((Nᶜ).card : ℝ) := by
      have : (k : ℝ) = 1 := by exact_mod_cast hk_eq1.symm
      rw [hc_def, this]
    have hsq : 0 ≤ c ^ 2 * ((G.induce ((Nᶜ : Finset V) : Set V)).edgeFinset.card : ℝ) :=
      mul_nonneg (sq_nonneg c) (Nat.cast_nonneg _)
    have hcut_eq : c * (G.cutEdgeCount N Nᶜ : ℝ) = (G.cutEdgeCount N Nᶜ : ℝ) / ((Nᶜ).card : ℝ) := by
      rw [hc_eq, one_div_mul_eq_div]
    linarith
  · have h2 := G.le_card_edgeFinset_induce_add_div_mul_cut_of_forall_powersetCard hdisj
      hk2 hk_le_W hNR
    have hW1_pos : (0 : ℝ) < ((Nᶜ).card : ℝ) - 1 := by
      have : (2 : ℝ) ≤ ((Nᶜ).card : ℝ) := Nat.cast_le.mpr hW_ge2
      linarith
    have hfrac_le :
        (k : ℝ) * ((k : ℝ) - 1) / (((Nᶜ).card : ℝ) * (((Nᶜ).card : ℝ) - 1)) ≤ c ^ 2 := by
      rw [show c ^ 2 = (k : ℝ) ^ 2 / ((Nᶜ).card : ℝ) ^ 2 by rw [hc_def, div_pow],
        div_le_div_iff₀ (mul_pos hW_pos hW1_pos) (sq_pos_of_pos hW_pos)]
      have hkW : (k : ℝ) ≤ ((Nᶜ).card : ℝ) := Nat.cast_le.mpr hk_le_W
      have hdiff : (k : ℝ) ^ 2 * (((Nᶜ).card : ℝ) * (((Nᶜ).card : ℝ) - 1)) -
          (k : ℝ) * ((k : ℝ) - 1) * ((Nᶜ).card : ℝ) ^ 2 =
          (k : ℝ) * ((Nᶜ).card : ℝ) * (((Nᶜ).card : ℝ) - (k : ℝ)) := by ring
      have hnn : 0 ≤ (k : ℝ) * ((Nᶜ).card : ℝ) * (((Nᶜ).card : ℝ) - (k : ℝ)) :=
        mul_nonneg (mul_nonneg hk_pos.le hW_pos.le) (sub_nonneg.mpr hkW)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hfrac_le
      (Nat.cast_nonneg ((G.induce ((Nᶜ : Finset V) : Set V)).edgeFinset.card))
    linarith

private lemma card_edgeFinset_induce_neighborFinset_ge_of_forall_degree_lt {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSparseHalvesExtremal G) (heven : Even (Fintype.card V))
    (hpos : 0 < Fintype.card V) {γ : ℝ}
    (hγ_eq : (G.edgeFinset.card : ℝ) = γ * (Fintype.card V : ℝ) ^ 2)
    (hdeg_lt : ∀ y : V, G.degree y < Fintype.card V / 2) (x : V) :
    ((2 / 9 : ℝ) * (1 - (G.degree x : ℝ) / (Fintype.card V : ℝ)) ^ 2 -
        γ * (1 - 2 * ((G.degree x : ℝ) / (Fintype.card V : ℝ))) ^ 2 -
        (1 / 2 : ℝ) * ((G.degree x : ℝ) / (Fintype.card V : ℝ)) *
          (1 - 2 * ((G.degree x : ℝ) / (Fintype.card V : ℝ)))) * (Fintype.card V : ℝ) ^ 2 ≤
      ((G.induce (G.neighborFinset x : Set V)).edgeFinset.card : ℝ) := by
  classical
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hpos
  let N : Finset V := G.neighborFinset x
  have hN_card : N.card = G.degree x := G.card_neighborFinset_eq_degree x
  have hN_lt : N.card < n / 2 := by rw [hN_card]; exact hdeg_lt x
  have havg := powersetCard_avg_compl_ge hG heven hN_lt
  set c : ℝ := (((n / 2 - N.card : ℕ) : ℝ) / ((Nᶜ).card : ℝ)) with hc_def
  have hW_card : (Nᶜ).card = n - G.degree x := by rw [Finset.card_compl, hN_card]
  have hW_pos : (0 : ℝ) < ((Nᶜ).card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < c := by
    rw [hc_def]; exact div_pos (Nat.cast_pos.mpr (by omega)) hW_pos
  have hc_lt1 : c < 1 := by
    rw [hc_def, div_lt_one hW_pos]
    exact Nat.cast_lt.mpr (by omega)
  have hbip : IsBipartition N Nᶜ := isBipartition_compl N
  have htot : (G.cutEdgeCount N Nᶜ : ℝ) + ((G.induce (N : Set V)).edgeFinset.card : ℝ) +
      ((G.induce ((Nᶜ : Finset V) : Set V)).edgeFinset.card : ℝ) = (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.cutEdgeCount_add_induce_eq_card_edgeFinset hbip
  have hdeg_sum : (∑ y ∈ N, (G.degree y : ℝ)) =
      2 * ((G.induce (N : Set V)).edgeFinset.card : ℝ) + (G.cutEdgeCount N Nᶜ : ℝ) := by
    have hnat : ∑ y ∈ N, G.degree y =
        2 * (G.induce (N : Set V)).edgeFinset.card + G.cutEdgeCount N Nᶜ := by
      have hpt : ∀ y ∈ N, G.degree y = G.degreeIn N y + G.degreeIn Nᶜ y :=
        fun y _ ↦ (hbip.degreeIn_add_degreeIn y).symm
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib,
        G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce N,
        ← G.cutEdgeCount_eq_sum_degreeIn_left N Nᶜ]
    exact_mod_cast hnat
  have hdeg_sum_le : ∑ y ∈ N, (G.degree y : ℝ) ≤ (G.degree x : ℝ) * ((n : ℝ) / 2) := by
    have hle : ∑ y ∈ N, (G.degree y : ℝ) ≤ ∑ _y ∈ N, ((n : ℝ) / 2) :=
      Finset.sum_le_sum fun y _ ↦ by
        rw [← cast_div_two_of_even heven]; exact Nat.cast_le.mpr (hdeg_lt y).le
    rwa [Finset.sum_const, nsmul_eq_mul, hN_card] at hle
  have hcomb : (n : ℝ) ^ 2 / 18 ≤
      c ^ 2 * (G.edgeFinset.card : ℝ) +
        c * (1 - c) * ((G.degree x : ℝ) * ((n : ℝ) / 2)) +
        (1 - c) ^ 2 * ((G.induce (N : Set V)).edgeFinset.card : ℝ) := by
    have hrew : ((G.induce (N : Set V)).edgeFinset.card : ℝ) +
          c * (G.cutEdgeCount N Nᶜ : ℝ) +
          c ^ 2 * ((G.induce ((Nᶜ : Finset V) : Set V)).edgeFinset.card : ℝ) =
        c ^ 2 * (G.edgeFinset.card : ℝ) +
          c * (1 - c) * (∑ y ∈ N, (G.degree y : ℝ)) +
          (1 - c) ^ 2 * ((G.induce (N : Set V)).edgeFinset.card : ℝ) := by
      have hW_eq : ((G.induce ((Nᶜ : Finset V) : Set V)).edgeFinset.card : ℝ) =
          (G.edgeFinset.card : ℝ) - ((G.induce (N : Set V)).edgeFinset.card : ℝ) -
            (G.cutEdgeCount N Nᶜ : ℝ) := by linarith
      have hcut_eq : (G.cutEdgeCount N Nᶜ : ℝ) =
          (∑ y ∈ N, (G.degree y : ℝ)) - 2 * ((G.induce (N : Set V)).edgeFinset.card : ℝ) := by
        linarith
      rw [hW_eq, hcut_eq]; ring
    have hmul := mul_le_mul_of_nonneg_left hdeg_sum_le
      (mul_nonneg hc_pos.le (sub_nonneg.mpr hc_lt1.le))
    linarith
  set dx : ℝ := (G.degree x : ℝ) / (n : ℝ) with hdx_def
  have hdx_eq : (G.degree x : ℝ) = dx * (n : ℝ) := by rw [hdx_def]; field_simp [hn_pos.ne']
  have hW_real : ((Nᶜ).card : ℝ) = (1 - dx) * (n : ℝ) := by
    rw [hW_card, Nat.cast_sub (by omega), hdx_eq]; ring
  have hk_real : ((n / 2 - N.card : ℕ) : ℝ) = (1 / 2 - dx) * (n : ℝ) := by
    rw [Nat.cast_sub hN_lt.le, cast_div_two_of_even heven, hN_card, hdx_eq]; ring
  have h1mdx_pos : 0 < 1 - dx := by
    have : 0 < (1 - dx) * (n : ℝ) := hW_real ▸ hW_pos
    nlinarith
  have hc_formula : 2 * (1 - dx) * c = 1 - 2 * dx := by
    rw [hc_def, hk_real, hW_real]
    field_simp [h1mdx_pos.ne', hn_pos.ne']
  have h1mc_formula : 2 * (1 - dx) * (1 - c) = 1 := by linarith [hc_formula]
  have hscale := mul_le_mul_of_nonneg_left hcomb
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg (1 - dx)))
  have hrhs_eq : 4 * (1 - dx) ^ 2 *
        (c ^ 2 * (G.edgeFinset.card : ℝ) +
          c * (1 - c) * ((G.degree x : ℝ) * ((n : ℝ) / 2)) +
          (1 - c) ^ 2 * ((G.induce (N : Set V)).edgeFinset.card : ℝ)) =
      (γ * (1 - 2 * dx) ^ 2 + (1 / 2 : ℝ) * dx * (1 - 2 * dx)) * (n : ℝ) ^ 2 +
        ((G.induce (N : Set V)).edgeFinset.card : ℝ) := by
    rw [hγ_eq, hdx_eq]
    calc 4 * (1 - dx) ^ 2 *
            (c ^ 2 * (γ * (n : ℝ) ^ 2) + c * (1 - c) * (dx * (n : ℝ) * ((n : ℝ) / 2)) +
              (1 - c) ^ 2 * ((G.induce (N : Set V)).edgeFinset.card : ℝ))
        = (2 * (1 - dx) * c) ^ 2 * (γ * (n : ℝ) ^ 2) +
            ((2 * (1 - dx) * c) * (2 * (1 - dx) * (1 - c))) * (dx * (n : ℝ) ^ 2 / 2) +
            (2 * (1 - dx) * (1 - c)) ^ 2 * ((G.induce (N : Set V)).edgeFinset.card : ℝ) := by
          ring
      _ = (1 - 2 * dx) ^ 2 * (γ * (n : ℝ) ^ 2) + (1 - 2 * dx) * 1 * (dx * (n : ℝ) ^ 2 / 2) +
            1 ^ 2 * ((G.induce (N : Set V)).edgeFinset.card : ℝ) := by
          rw [hc_formula, h1mc_formula]
      _ = _ := by ring
  rw [hrhs_eq] at hscale
  linarith

private lemma false_of_forall_degree_lt_half {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSparseHalvesExtremal G) (heven : Even (Fintype.card V)) (hpos : 0 < Fintype.card V)
    {γ : ℝ} (hγ_eq : (G.edgeFinset.card : ℝ) = γ * (Fintype.card V : ℝ) ^ 2)
    (hγ_ge : (2 / 9 : ℝ) ≤ γ) (hγ_le : γ ≤ 1 / 4)
    (hmax : ∀ x : V, G.degree x < Fintype.card V / 2) : False := by
  classical
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hpos
  set φ0 : ℝ := (2 - 26 * γ + 116 * γ ^ 2 - 144 * γ ^ 3) / 9 with hφ0_def
  set u : ℝ := 1 / 4 - γ with hu_def
  have hu0 : 0 ≤ u := by linarith [hu_def]
  have hu_hi : u ≤ 1 / 36 := by linarith [hu_def]
  have hγu : γ = 1 / 4 - u := by linarith [hu_def]
  have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu0 3
  have hφ0_pos : 0 < φ0 := by
    have hid : 9 * φ0 = 1 / 2 - 5 * u + 8 * u ^ 2 + 144 * u ^ 3 := by
      rw [hφ0_def, hγu]; ring
    nlinarith [sq_nonneg u]
  have hsum_eN : (n : ℝ) ^ 3 * φ0 ≤
      ∑ x : V, ((G.induce (G.neighborFinset x : Set V)).edgeFinset.card : ℝ) := by
    have hpt : ∀ x : V,
        (φ0 + (4 * γ - 17 / 18 + 2 * (11 / 9 - 4 * γ) * (2 * γ)) *
            ((G.degree x : ℝ) / (n : ℝ) - 2 * γ)) * (n : ℝ) ^ 2 ≤
          ((G.induce (G.neighborFinset x : Set V)).edgeFinset.card : ℝ) := fun x ↦ by
      have hx := card_edgeFinset_induce_neighborFinset_ge_of_forall_degree_lt hG heven hpos
        hγ_eq hmax x
      set dx : ℝ := (G.degree x : ℝ) / (n : ℝ)
      have hquad :
          (2 / 9 : ℝ) * (1 - dx) ^ 2 - γ * (1 - 2 * dx) ^ 2 - (1 / 2 : ℝ) * dx * (1 - 2 * dx) =
            φ0 + (4 * γ - 17 / 18 + 2 * (11 / 9 - 4 * γ) * (2 * γ)) * (dx - 2 * γ) +
              (11 / 9 - 4 * γ) * (dx - 2 * γ) ^ 2 := by rw [hφ0_def]; ring
      have hconv : 0 ≤ (11 / 9 - 4 * γ) * (dx - 2 * γ) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      rw [hquad] at hx; nlinarith [sq_nonneg (n : ℝ)]
    have hsum_le := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hpt x
    have hsum_dx : ∑ x : V, ((G.degree x : ℝ) / (n : ℝ) - 2 * γ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hdiv : ∑ x : V, (G.degree x : ℝ) / (n : ℝ) = (∑ x : V, (G.degree x : ℝ)) / (n : ℝ) := by
        simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
      rw [hdiv, sum_degrees_eq_two_mul_gamma_sq G hγ_eq]
      dsimp only [n]
      field_simp [hn_pos.ne']; ring
    have hsum_lhs : ∑ x : V,
          (φ0 + (4 * γ - 17 / 18 + 2 * (11 / 9 - 4 * γ) * (2 * γ)) *
              ((G.degree x : ℝ) / (n : ℝ) - 2 * γ)) * (n : ℝ) ^ 2 =
        (n : ℝ) ^ 3 * φ0 := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_dx, mul_zero,
        add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    linarith
  set S1 : ℝ := ∑ x : V, ∑ y ∈ G.neighborFinset x,
    ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ)
  set S2 : ℝ := ∑ x : V, ∑ y ∈ G.neighborFinset x,
    ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ) ^ 2
  have hS1_eq :
      S1 = 2 * ∑ x : V, ((G.induce (G.neighborFinset x : Set V)).edgeFinset.card : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦
      by exact_mod_cast sum_commonNeighbors_eq_two_mul_card_edgeFinset_induce G x
  have hS1_ge : 2 * (n : ℝ) ^ 3 * φ0 ≤ S1 := by linarith
  have hS1_pos : 0 < S1 :=
    lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) (pow_pos hn_pos 3)) hφ0_pos) hS1_ge
  have hcs : S1 ^ 2 ≤ (2 * γ * (n : ℝ) ^ 2) * S2 := by
    have h := sq_sum_commonNeighbors_le G; rw [hγ_eq] at h; linarith
  have hγ_pos : 0 < γ := by linarith
  have htri_ineq : (3 * φ0 / γ * (n : ℝ)) * S1 ≤ 3 * S2 := by
    have hden_pos : 0 < 2 * γ * (n : ℝ) ^ 2 :=
      mul_pos (mul_pos (by norm_num) hγ_pos) (sq_pos_of_pos hn_pos)
    have h1 : (2 * γ * (n : ℝ) ^ 2) * ((3 * φ0 / γ * (n : ℝ)) * S1) =
        3 * (2 * (n : ℝ) ^ 3 * φ0) * S1 := by
      field_simp [hγ_pos.ne']
    nlinarith
  obtain ⟨x, y, z, hxy, hyz, hzx, htri⟩ :=
    exists_triangle_commonNeighbors_sum_ge G hS1_pos htri_ineq
  let V₁ : Finset V := G.neighborFinset y ∩ G.neighborFinset z
  let V₂ : Finset V := G.neighborFinset z ∩ G.neighborFinset x
  let V₃ : Finset V := G.neighborFinset x ∩ G.neighborFinset y
  have hpair_ge : 2 * φ0 / γ * (n : ℝ) ≤ ((V₁.card + V₂.card : ℕ) : ℝ) ∨
      2 * φ0 / γ * (n : ℝ) ≤ ((V₂.card + V₃.card : ℕ) : ℝ) ∨
      2 * φ0 / γ * (n : ℝ) ≤ ((V₃.card + V₁.card : ℕ) : ℝ) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨h1, h2, h3⟩ := hlt
    push_cast at h1 h2 h3
    dsimp only [V₁, V₂, V₃] at h1 h2 h3
    have h32 : 3 * (2 * φ0 / γ * (n : ℝ)) = 2 * (3 * φ0 / γ * (n : ℝ)) := by ring
    linarith
  have hφ_gt_L : (11 / 4 : ℝ) * γ - 1 / 4 ≤ 2 * φ0 / γ := by
    rw [le_div_iff₀ hγ_pos]
    have hid : 4 * 9 * (2 * φ0 - ((11 / 4 : ℝ) * γ - 1 / 4) * γ) =
        1 / 16 + (1 / 2 : ℝ) * u - 35 * u ^ 2 + 1152 * u ^ 3 := by
      rw [hφ0_def, hγu]; ring
    have hu2 : u ^ 2 ≤ (1 / 36 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hL_le := mul_le_mul_of_nonneg_right hφ_gt_L hn_pos.le
  rcases hpair_ge with h12 | h23 | h31
  · exact false_of_exists_disjoint_isIndepSet_ge_linear hG heven hpos hγ_eq hγ_le
      (disjoint_inter_neighborFinset_of_cliqueFree_four hG.cliqueFree hxy hyz hzx)
      (isIndepSet_inter_neighborFinset_of_cliqueFree_four hG.cliqueFree hyz)
      (isIndepSet_inter_neighborFinset_of_cliqueFree_four hG.cliqueFree hzx) (hL_le.trans h12)
  · exact false_of_exists_disjoint_isIndepSet_ge_linear hG heven hpos hγ_eq hγ_le
      (disjoint_inter_neighborFinset_of_cliqueFree_four hG.cliqueFree hyz hzx hxy)
      (isIndepSet_inter_neighborFinset_of_cliqueFree_four hG.cliqueFree hzx)
      (isIndepSet_inter_neighborFinset_of_cliqueFree_four hG.cliqueFree hxy) (hL_le.trans h23)
  · exact false_of_exists_disjoint_isIndepSet_ge_linear hG heven hpos hγ_eq hγ_le
      (disjoint_inter_neighborFinset_of_cliqueFree_four hG.cliqueFree hzx hxy hyz)
      (isIndepSet_inter_neighborFinset_of_cliqueFree_four hG.cliqueFree hxy)
      (isIndepSet_inter_neighborFinset_of_cliqueFree_four hG.cliqueFree hyz) (hL_le.trans h31)

/-- **Strict quarter-density lower bound.** Every nonempty even-order sparse-halves extremal
graph `G` has strictly more than `|V|² / 4` edges. -/
theorem IsSparseHalvesExtremal.card_edgeFinset_gt_sq_div_four {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSparseHalvesExtremal G) (heven : Even (Fintype.card V))
    (hpos : 0 < Fintype.card V) :
    (Fintype.card V : ℝ) ^ 2 / 4 < (G.edgeFinset.card : ℝ) := by
  by_contra hle
  push Not at hle
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hpos
  have hn2_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  set γ : ℝ := (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ^ 2 with hγ_def
  have hγ_eq : (G.edgeFinset.card : ℝ) = γ * (Fintype.card V : ℝ) ^ 2 := by
    rw [hγ_def]; field_simp [hn_pos.ne']
  have hγ_le : γ ≤ 1 / 4 := by nlinarith
  have hγ_ge : (2 / 9 : ℝ) ≤ γ := by
    have h := hG.card_edgeFinset_ge_two_ninths_sq heven
    rw [hγ_eq] at h; nlinarith
  by_cases hmax : ∃ x : V, Fintype.card V / 2 ≤ G.degree x
  · obtain ⟨x, hx⟩ := hmax
    obtain ⟨A, B, hAB, _, _, hA, hB, _, _, hlin⟩ :=
      hG.exists_disjoint_isIndepSet_subset_neighborFinset heven hx
    have hx_real : (Fintype.card V : ℝ) / 2 ≤ (G.degree x : ℝ) := by
      rw [← cast_div_two_of_even heven]; exact Nat.cast_le.mpr hx
    have hL : ((11 / 4 : ℝ) * γ - 1 / 4) * (Fintype.card V : ℝ) ≤
        ((A.card + B.card : ℕ) : ℝ) := by nlinarith
    exact false_of_exists_disjoint_isIndepSet_ge_linear hG heven hpos hγ_eq hγ_le hAB hA hB hL
  · push Not at hmax
    exact false_of_forall_degree_lt_half hG heven hpos hγ_eq hγ_ge hγ_le hmax

/-- Boundary counterexample at `n = 0`: the empty graph on `Fin 0` is sparse-halves extremal of
even order `0`, yet fails the strict inequality `|V|² / 4 < |E|`, showing that `0 < Fintype.card V`
is sharp in `IsSparseHalvesExtremal.card_edgeFinset_gt_sq_div_four`. -/
theorem isSparseHalvesExtremal_fin_zero_not_gt_sq_div_four :
    IsSparseHalvesExtremal (⊥ : SimpleGraph (Fin 0)) ∧
      Even (Fintype.card (Fin 0)) ∧
      ¬ ((Fintype.card (Fin 0) : ℝ) ^ 2 / 4 <
        ((⊥ : SimpleGraph (Fin 0)).edgeFinset.card : ℝ)) := by
  refine ⟨isSparseHalvesExtremal_iff.mpr ⟨cliqueFree_bot (by norm_num), fun _ _ ↦ by simp⟩,
    ⟨0, rfl⟩, by simp⟩

/-- **Global edge density lower bound.** Every even-order sparse-halves extremal graph `G` has
at least `(7 / 24) * |V|²` edges. -/
theorem IsSparseHalvesExtremal.card_edgeFinset_ge_seven_div_24 {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSparseHalvesExtremal G) (heven : Even (Fintype.card V)) :
    (7 / 24 : ℝ) * (Fintype.card V : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn0 | hn_pos
  · rw [hn0]; norm_num
  · have hn_r : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn_pos
    have hn2_r : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := sq_pos_of_pos hn_r
    set γ : ℝ := (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ^ 2 with hγ_def
    have hγ_eq : (G.edgeFinset.card : ℝ) = γ * (Fintype.card V : ℝ) ^ 2 := by
      rw [hγ_def]; field_simp [hn_r.ne']
    have hγ_gt : (1 / 4 : ℝ) < γ := by
      have h := hG.card_edgeFinset_gt_sq_div_four heven hn_pos
      rw [hγ_eq] at h; nlinarith
    have hγ_le : γ ≤ 1 / 3 := by
      have h := hG.card_edgeFinset_le_sq_div_three
      rw [hγ_eq] at h; nlinarith
    have hex_deg : ∃ x : V, 2 * γ * (Fintype.card V : ℝ) ≤ (G.degree x : ℝ) := by
      by_contra hlt
      push Not at hlt
      have hne : (Finset.univ : Finset V).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_univ]; exact hn_pos)
      have hsum_lt := Finset.sum_lt_sum_of_nonempty hne fun x _ ↦ hlt x
      rw [sum_degrees_eq_two_mul_gamma_sq G hγ_eq, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul] at hsum_lt
      nlinarith
    obtain ⟨x, hx⟩ := hex_deg
    have hx_ge : Fintype.card V / 2 ≤ G.degree x := by
      have hlt_r : ((Fintype.card V / 2 : ℕ) : ℝ) < (G.degree x : ℝ) := by
        rw [cast_div_two_of_even heven]; nlinarith
      exact (Nat.cast_lt.mp hlt_r).le
    obtain ⟨A, B, hAB, _, _, hA, hB, _, _, hlin⟩ :=
      hG.exists_disjoint_isIndepSet_subset_neighborFinset heven hx_ge
    have ht_ge : ((8 / 3 : ℝ) * γ - 2 / 9) * (Fintype.card V : ℝ) ≤
        ((A.card + B.card : ℕ) : ℝ) := by linarith
    rcases lt_or_ge (A.card + B.card) (Fintype.card V / 2) with hlt | hge
    · exfalso
      have hunion_card : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hAB
      have hunion_edges :
          ((G.induce ((A ∪ B : Finset V) : Set V)).edgeFinset.card : ℝ) =
            (G.cutEdgeCount A B : ℝ) := by
        exact_mod_cast G.card_edgeFinset_induce_union_of_isIndepSet hAB hA hB
      have hhi : ((A ∪ B).card : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
        rw [hunion_card, ← cast_div_two_of_even heven]; exact Nat.cast_le.mpr hlt.le
      have hlo : (Fintype.card V : ℝ) / 3 ≤ ((A ∪ B).card : ℝ) := by
        rw [hunion_card]; nlinarith
      have hsm := hG.card_edgeFinset_induce_ge_small heven (A ∪ B) hlo hhi
      rw [hunion_edges, hunion_card] at hsm
      have hcut_le : (G.cutEdgeCount A B : ℝ) ≤ (γ - 2 / 9) * (Fintype.card V : ℝ) ^ 2 := by
        have h := hG.cutEdgeCount_le_card_edgeFinset_sub heven hAB hA hB
        rw [hγ_eq] at h; linarith
      have hid : 2 * ((3 * ((A.card + B.card : ℕ) : ℝ) - (Fintype.card V : ℝ)) *
            (6 * ((A.card + B.card : ℕ) : ℝ) - (Fintype.card V : ℝ))) =
          (3 * (Fintype.card V : ℝ) - 6 * ((A.card + B.card : ℕ) : ℝ)) ^ 2 +
            (18 * ((A.card + B.card : ℕ) : ℝ) - 7 * (Fintype.card V : ℝ)) *
              (Fintype.card V : ℝ) := by ring
      nlinarith [sq_nonneg (3 * (Fintype.card V : ℝ) - 6 * ((A.card + B.card : ℕ) : ℝ))]
    · have hn_le :=
        (card_le_sub_mul_of_disjoint_isIndepSet_ge_half hG heven hn_pos hγ_eq hAB hA hB hge).2.1
      have h18γ_pos : 0 < 18 * γ - 3 := by linarith
      have h9nt : 9 * ((Fintype.card V : ℝ) - ((A.card + B.card : ℕ) : ℝ)) ≤
          (11 - 24 * γ) * (Fintype.card V : ℝ) := by linarith
      have hpoly_n : 9 * (Fintype.card V : ℝ) ≤
          (11 - 24 * γ) * (18 * γ - 3) * (Fintype.card V : ℝ) := by nlinarith
      have hpoly : 0 ≤ 2 * (1 - 3 * γ) * (24 * γ - 7) := by
        have : 9 ≤ (11 - 24 * γ) * (18 * γ - 3) := by nlinarith
        linarith
      have h724 : (7 / 24 : ℝ) ≤ γ := by
        rcases eq_or_lt_of_le hγ_le with hγ_eq3 | hγ_lt
        · linarith
        · nlinarith
      rw [hγ_eq]; nlinarith

end GlobalEdgeDensity

/-! ### 4. Neighborhood Edge-Count Stability Inequality -/

section NeighborhoodStability

variable {V : Type*} [Fintype V]

/-- **Neighborhood edge-count stability inequality.** In an even-order sparse-halves extremal
graph `G` with `e(G) = γ * |V|²` and `7 / 24 ≤ γ`, every vertex `x` satisfies
`(d(x) * |V|² / 324) * (((1 + 2 * γ) * d(x) - 8 * γ² * |V|) / (1 - 2 * γ)³) ≤ e(N(x))²`. -/
theorem IsSparseHalvesExtremal.sq_card_edgeFinset_induce_neighborFinset_ge
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsSparseHalvesExtremal G)
    (heven : Even (Fintype.card V)) {γ : ℝ}
    (hγ_eq : (G.edgeFinset.card : ℝ) = γ * (Fintype.card V : ℝ) ^ 2)
    (hγ_lo : (7 / 24 : ℝ) ≤ γ) (x : V) :
    ((G.degree x : ℝ) * (Fintype.card V : ℝ) ^ 2 / 324) *
        (((1 + 2 * γ) * (G.degree x : ℝ) - 8 * γ ^ 2 * (Fintype.card V : ℝ)) /
          (1 - 2 * γ) ^ 3) ≤
      ((G.induce (G.neighborFinset x : Set V)).edgeFinset.card : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have hγ_hi : γ ≤ 1 / 3 := by
    have h := hG.card_edgeFinset_le_sq_div_three
    rw [hγ_eq] at h; nlinarith [sq_pos_of_pos hn_pos]
  have h1m2γ_pos : 0 < 1 - 2 * γ := by linarith
  have hden_pos : 0 < (1 - 2 * γ) ^ 3 := pow_pos h1m2γ_pos 3
  have hd_nonneg : (0 : ℝ) ≤ (G.degree x : ℝ) := Nat.cast_nonneg _
  have hpref_nonneg : (0 : ℝ) ≤ (G.degree x : ℝ) * (Fintype.card V : ℝ) ^ 2 / 324 :=
    div_nonneg (mul_nonneg hd_nonneg (sq_nonneg _)) (by norm_num)
  rcases lt_or_ge (G.degree x : ℝ) ((Fintype.card V : ℝ) / 3) with hd_lt | hd_ge
  · have hcoef_neg : 1 + 2 * γ - 24 * γ ^ 2 < 0 := by nlinarith
    have hnum_le : (1 + 2 * γ) * (G.degree x : ℝ) - 8 * γ ^ 2 * (Fintype.card V : ℝ) ≤ 0 := by
      have : (1 + 2 * γ) * (G.degree x : ℝ) ≤ (1 + 2 * γ) * ((Fintype.card V : ℝ) / 3) := by
        nlinarith
      nlinarith
    exact (mul_nonpos_of_nonneg_of_nonpos hpref_nonneg
      (div_nonpos_of_nonpos_of_nonneg hnum_le hden_pos.le)).trans (sq_nonneg _)
  · rcases le_or_gt (G.degree x : ℝ) ((Fintype.card V : ℝ) / 2) with hd_le | hd_gt
    · set ξ : ℝ := (G.degree x : ℝ) / (Fintype.card V : ℝ) with hξ_def
      have hξ_eq : (G.degree x : ℝ) = ξ * (Fintype.card V : ℝ) := by
        rw [hξ_def]; field_simp [hn_pos.ne']
      have hξ_mem : ξ ∈ Set.Icc (1 / 3 : ℝ) (1 / 2) :=
        ⟨by rw [hξ_def, le_div_iff₀ hn_pos]; linarith,
          by rw [hξ_def, div_le_iff₀ hn_pos]; linarith⟩
      have hξ_pos : 0 < ξ := by linarith [hξ_mem.1]
      have hsm := hG.card_edgeFinset_induce_ge_small heven (G.neighborFinset x)
        (by rw [G.card_neighborFinset_eq_degree]; exact hd_ge)
        (by rw [G.card_neighborFinset_eq_degree]; exact hd_le)
      rw [G.card_neighborFinset_eq_degree] at hsm
      have hsm_quad : sparseHalvesQuad ξ * (Fintype.card V : ℝ) ^ 2 / 18 ≤
          ((G.induce (G.neighborFinset x : Set V)).edgeFinset.card : ℝ) := by
        have hid : ((3 * (G.degree x : ℝ) - (Fintype.card V : ℝ)) *
              (6 * (G.degree x : ℝ) - (Fintype.card V : ℝ))) / 18 =
            sparseHalvesQuad ξ * (Fintype.card V : ℝ) ^ 2 / 18 := by
          rw [sparseHalvesQuad_apply, hξ_eq]; ring
        linarith
      have hquad_nonneg : 0 ≤ sparseHalvesQuad ξ * (Fintype.card V : ℝ) ^ 2 / 18 := by
        rw [sparseHalvesQuad_apply]
        exact div_nonneg (mul_nonneg (mul_nonneg (by linarith [hξ_mem.1]) (by linarith [hξ_mem.1]))
          (sq_nonneg _)) (by norm_num)
      have hsq_le : sparseHalvesQuad ξ ^ 2 * (Fintype.card V : ℝ) ^ 4 / 324 ≤
          ((G.induce (G.neighborFinset x : Set V)).edgeFinset.card : ℝ) ^ 2 := by
        have hsq := mul_self_le_mul_self hquad_nonneg hsm_quad
        linarith
      have hscale := mul_le_mul_of_nonneg_left (sparseHalvesQuad_sq_div_ge hξ_mem ⟨hγ_lo, hγ_hi⟩)
        (div_nonneg (mul_nonneg hξ_pos.le (pow_nonneg hn_pos.le 4)) (by norm_num : (0 : ℝ) ≤ 324))
      have hlhs : ξ * (Fintype.card V : ℝ) ^ 4 / 324 *
            ((ξ * (1 + 2 * γ) - 8 * γ ^ 2) / (1 - 2 * γ) ^ 3) =
          ((G.degree x : ℝ) * (Fintype.card V : ℝ) ^ 2 / 324) *
            (((1 + 2 * γ) * (G.degree x : ℝ) - 8 * γ ^ 2 * (Fintype.card V : ℝ)) /
              (1 - 2 * γ) ^ 3) := by rw [hξ_eq]; ring
      have hrhs : ξ * (Fintype.card V : ℝ) ^ 4 / 324 * (sparseHalvesQuad ξ ^ 2 / ξ) =
          sparseHalvesQuad ξ ^ 2 * (Fintype.card V : ℝ) ^ 4 / 324 := by
        field_simp [hξ_pos.ne']
      rw [hlhs, hrhs] at hscale
      exact hscale.trans hsq_le
    · have hdeg_ge : Fintype.card V / 2 ≤ G.degree x := by
        rw [← cast_div_two_of_even heven] at hd_gt
        exact (Nat.cast_lt.mp hd_gt).le
      have h3d_r : 3 * (G.degree x : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by
        exact_mod_cast hG.three_mul_degree_le_two_mul heven x
      have hnd_pos : 0 < (Fintype.card V : ℝ) - (G.degree x : ℝ) := by linarith
      have hcor := hG.card_edgeFinset_induce_neighborFinset_ge heven hdeg_ge
      have hcor_nonneg : 0 ≤ ((Fintype.card V : ℝ) ^ 2 / 18) *
          ((G.degree x : ℝ) / ((Fintype.card V : ℝ) - (G.degree x : ℝ))) :=
        mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (div_nonneg hd_nonneg hnd_pos.le)
      have hsq_cor : ((G.degree x : ℝ) * (Fintype.card V : ℝ) ^ 2 / 324) *
            ((G.degree x : ℝ) * (Fintype.card V : ℝ) ^ 2 /
              ((Fintype.card V : ℝ) - (G.degree x : ℝ)) ^ 2) ≤
          ((G.induce (G.neighborFinset x : Set V)).edgeFinset.card : ℝ) ^ 2 := by
        have hsq := mul_self_le_mul_self hcor_nonneg hcor
        have hid : (((Fintype.card V : ℝ) ^ 2 / 18) *
              ((G.degree x : ℝ) / ((Fintype.card V : ℝ) - (G.degree x : ℝ)))) *
            (((Fintype.card V : ℝ) ^ 2 / 18) *
              ((G.degree x : ℝ) / ((Fintype.card V : ℝ) - (G.degree x : ℝ)))) =
            ((G.degree x : ℝ) * (Fintype.card V : ℝ) ^ 2 / 324) *
              ((G.degree x : ℝ) * (Fintype.card V : ℝ) ^ 2 /
                ((Fintype.card V : ℝ) - (G.degree x : ℝ)) ^ 2) := by
          field_simp [hnd_pos.ne']; ring
        linarith
      have hdiff_eq :
          (G.degree x : ℝ) * (Fintype.card V : ℝ) ^ 2 /
              ((Fintype.card V : ℝ) - (G.degree x : ℝ)) ^ 2 -
              ((1 + 2 * γ) * (G.degree x : ℝ) - 8 * γ ^ 2 * (Fintype.card V : ℝ)) /
                (1 - 2 * γ) ^ 3 =
            ((G.degree x : ℝ) - 2 * γ * (Fintype.card V : ℝ)) ^ 2 *
              (2 * (Fintype.card V : ℝ) - (1 + 2 * γ) * (G.degree x : ℝ)) /
              (((Fintype.card V : ℝ) - (G.degree x : ℝ)) ^ 2 * (1 - 2 * γ) ^ 3) := by
        field_simp [hnd_pos.ne', h1m2γ_pos.ne']; ring
      have hdiff_nonneg : 0 ≤
          (G.degree x : ℝ) * (Fintype.card V : ℝ) ^ 2 /
              ((Fintype.card V : ℝ) - (G.degree x : ℝ)) ^ 2 -
            ((1 + 2 * γ) * (G.degree x : ℝ) - 8 * γ ^ 2 * (Fintype.card V : ℝ)) /
              (1 - 2 * γ) ^ 3 := by
        rw [hdiff_eq]
        have hd_le_n : (G.degree x : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr
          (G.card_neighborFinset_eq_degree x ▸ Finset.card_le_univ (G.neighborFinset x))
        exact div_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith))
          (mul_pos (sq_pos_of_pos hnd_pos) hden_pos).le
      exact (mul_le_mul_of_nonneg_left (sub_nonneg.mp hdiff_nonneg) hpref_nonneg).trans hsq_cor

end NeighborhoodStability

/-! ### 5. Two Independent Sets and Maximum Degree Upper Bounds -/

section TwoIndependentSetsAndDegree

variable {V : Type*} [Fintype V]

/-- **Two disjoint independent sets size bound.** In an even-order sparse-halves extremal graph `G`
with `e(G) = γ * |V|²`, any two disjoint independent sets `A, B` satisfy
`|A| + |B| ≤ 2 * γ * |V|`. -/
theorem IsSparseHalvesExtremal.card_add_card_le_two_mul_gamma {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSparseHalvesExtremal G) (heven : Even (Fintype.card V))
    {γ : ℝ} (hγ_eq : (G.edgeFinset.card : ℝ) = γ * (Fintype.card V : ℝ) ^ 2)
    {A B : Finset V} (hAB : Disjoint A B) (hA : G.IsIndepSet (A : Set V))
    (hB : G.IsIndepSet (B : Set V)) :
    ((A.card + B.card : ℕ) : ℝ) ≤ 2 * γ * (Fintype.card V : ℝ) := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn0 | hn_pos
  · have hemp : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    rw [Finset.eq_empty_of_isEmpty A, Finset.eq_empty_of_isEmpty B, hn0]; simp
  · by_contra hlt
    push Not at hlt
    have hn_r : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn_pos
    have hγ_lo : (7 / 24 : ℝ) ≤ γ := by
      have h := hG.card_edgeFinset_ge_seven_div_24 heven
      rw [hγ_eq] at h; nlinarith [sq_pos_of_pos hn_r]
    have ht_ge : Fintype.card V / 2 ≤ A.card + B.card := by
      have hlt_r : ((Fintype.card V / 2 : ℕ) : ℝ) < ((A.card + B.card : ℕ) : ℝ) := by
        rw [cast_div_two_of_even heven]; nlinarith
      exact (Nat.cast_lt.mp hlt_r).le
    have hn_le :=
      (card_le_sub_mul_of_disjoint_isIndepSet_ge_half hG heven hn_pos hγ_eq hAB hA hB ht_ge).2.1
    have hstrict : (Fintype.card V : ℝ) < (1 - 2 * γ) * (18 * γ - 3) * (Fintype.card V : ℝ) := by
      have h18_pos : 0 < 18 * γ - 3 := by linarith
      have hnt_lt : (Fintype.card V : ℝ) - ((A.card + B.card : ℕ) : ℝ) <
          (1 - 2 * γ) * (Fintype.card V : ℝ) := by linarith
      nlinarith
    have hcontra : 1 < (1 - 2 * γ) * (18 * γ - 3) := by nlinarith
    nlinarith [sq_nonneg (6 * γ - 2)]

/-- **Maximum degree upper bound.** In an even-order sparse-halves extremal graph `G` with
`e(G) = γ * |V|²`, every vertex `x` satisfies `G.degree x ≤ ((3 / 2) * γ + 1 / 6) * |V|`. -/
theorem IsSparseHalvesExtremal.degree_le_three_halves_gamma_add_sixth {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSparseHalvesExtremal G) (heven : Even (Fintype.card V))
    {γ : ℝ} (hγ_eq : (G.edgeFinset.card : ℝ) = γ * (Fintype.card V : ℝ) ^ 2) (x : V) :
    (G.degree x : ℝ) ≤ ((3 / 2 : ℝ) * γ + 1 / 6) * (Fintype.card V : ℝ) := by
  have hn_r : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have hγ_lo : (7 / 24 : ℝ) ≤ γ := by
    have h := hG.card_edgeFinset_ge_seven_div_24 heven
    rw [hγ_eq] at h; nlinarith [sq_pos_of_pos hn_r]
  rcases lt_or_ge (G.degree x) (Fintype.card V / 2) with hlt | hge
  · have hle : (G.degree x : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
      rw [← cast_div_two_of_even heven]; exact Nat.cast_le.mpr hlt.le
    nlinarith
  · obtain ⟨A, B, hAB, _, _, hA, hB, _, _, hlin⟩ :=
      hG.exists_disjoint_isIndepSet_subset_neighborFinset heven hge
    have hle := hG.card_add_card_le_two_mul_gamma heven hγ_eq hAB hA hB
    linarith

end TwoIndependentSetsAndDegree

/-! ### 6. Three Disjoint Independent Sets Stability Bound -/

section ThreeIndependentSets

variable {V : Type*} [Fintype V]

/-- **Three disjoint independent sets stability bound.** In any even-order sparse-halves extremal
graph `G` with `e(G) = γ * |V|²`, there exist three pairwise disjoint independent sets
`V₁, V₂, V₃` satisfying `|V| / (3 * (1 - 2 * γ)) ≤ |V₁| + |V₂| + |V₃|`. -/
theorem IsSparseHalvesExtremal.exists_three_disjoint_isIndepSet_sum_ge
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsSparseHalvesExtremal G)
    (heven : Even (Fintype.card V)) {γ : ℝ}
    (hγ_eq : (G.edgeFinset.card : ℝ) = γ * (Fintype.card V : ℝ) ^ 2) :
    ∃ V₁ V₂ V₃ : Finset V,
      Disjoint V₁ V₂ ∧ Disjoint V₂ V₃ ∧ Disjoint V₃ V₁ ∧
      G.IsIndepSet (V₁ : Set V) ∧ G.IsIndepSet (V₂ : Set V) ∧ G.IsIndepSet (V₃ : Set V) ∧
      (Fintype.card V : ℝ) / (3 * (1 - 2 * γ)) ≤ ((V₁.card + V₂.card + V₃.card : ℕ) : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn0 | hpos
  · refine ⟨∅, ∅, ∅, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      Finset.disjoint_empty_left _, ?_, ?_, ?_, ?_⟩
    · rw [Finset.coe_empty, isIndepSet_iff]; exact Set.pairwise_empty _
    · rw [Finset.coe_empty, isIndepSet_iff]; exact Set.pairwise_empty _
    · rw [Finset.coe_empty, isIndepSet_iff]; exact Set.pairwise_empty _
    · rw [hn0, Nat.cast_zero, zero_div]; simp
  · set n : ℕ := Fintype.card V
    have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hpos
    have hn2_r : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_r
    have hγ_lo : (7 / 24 : ℝ) ≤ γ := by
      have h := hG.card_edgeFinset_ge_seven_div_24 heven
      rw [hγ_eq] at h; nlinarith
    have hγ_hi : γ ≤ 1 / 3 := by
      have h := hG.card_edgeFinset_le_sq_div_three
      rw [hγ_eq] at h; nlinarith
    have h1m2γ_pos : 0 < 1 - 2 * γ := by linarith
    have hden3_pos : 0 < (1 - 2 * γ) ^ 3 := pow_pos h1m2γ_pos 3
    have hvertex_bound : ∀ x : V,
        ((n : ℝ) ^ 2 / 81) *
            (((1 + 2 * γ) * (G.degree x : ℝ) - 8 * γ ^ 2 * (n : ℝ)) / (1 - 2 * γ) ^ 3) ≤
          ∑ y ∈ G.neighborFinset x,
            ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ) ^ 2 := fun x ↦ by
      rcases Nat.eq_zero_or_pos (G.degree x) with hd0 | hd_pos
      · rw [hd0, Nat.cast_zero, mul_zero, zero_sub]
        have hlhs : ((n : ℝ) ^ 2 / 81) * (-(8 * γ ^ 2 * (n : ℝ)) / (1 - 2 * γ) ^ 3) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sq_nonneg _) (by norm_num))
            (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden3_pos.le)
        exact hlhs.trans (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      · have hcs := sq_sum_le_card_mul_sum_sq (s := G.neighborFinset x)
          (f := fun y ↦ ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ))
        have hsum_y : ∑ y ∈ G.neighborFinset x,
              ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ) =
            2 * ((G.induce (G.neighborFinset x : Set V)).edgeFinset.card : ℝ) := by
          exact_mod_cast sum_commonNeighbors_eq_two_mul_card_edgeFinset_induce G x
        rw [hsum_y, G.card_neighborFinset_eq_degree] at hcs
        have hstab := hG.sq_card_edgeFinset_induce_neighborFinset_ge heven hγ_eq hγ_lo x
        have hd_r : (0 : ℝ) < (G.degree x : ℝ) := Nat.cast_pos.mpr hd_pos
        have h4 : 4 * ((G.degree x : ℝ) * (n : ℝ) ^ 2 / 324) *
              (((1 + 2 * γ) * (G.degree x : ℝ) - 8 * γ ^ 2 * (n : ℝ)) / (1 - 2 * γ) ^ 3) =
            (G.degree x : ℝ) * (((n : ℝ) ^ 2 / 81) *
              (((1 + 2 * γ) * (G.degree x : ℝ) - 8 * γ ^ 2 * (n : ℝ)) /
                (1 - 2 * γ) ^ 3)) := by
          ring
        exact le_of_mul_le_mul_left (by nlinarith) hd_r
    set S1 : ℝ := ∑ x : V, ∑ y ∈ G.neighborFinset x,
      ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ)
    set S2 : ℝ := ∑ x : V, ∑ y ∈ G.neighborFinset x,
      ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ) ^ 2
    have hS2_ge : (2 * γ * (n : ℝ) ^ 4) / (81 * (1 - 2 * γ) ^ 2) ≤ S2 := by
      have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hvertex_bound x
      have hlhs : ∑ x : V, ((n : ℝ) ^ 2 / 81) *
            (((1 + 2 * γ) * (G.degree x : ℝ) - 8 * γ ^ 2 * (n : ℝ)) / (1 - 2 * γ) ^ 3) =
          (2 * γ * (n : ℝ) ^ 4) / (81 * (1 - 2 * γ) ^ 2) := by
        rw [← Finset.mul_sum]
        have hdiv : ∑ x : V,
              ((1 + 2 * γ) * (G.degree x : ℝ) - 8 * γ ^ 2 * (n : ℝ)) / (1 - 2 * γ) ^ 3 =
            (∑ x : V, ((1 + 2 * γ) * (G.degree x : ℝ) - 8 * γ ^ 2 * (n : ℝ))) /
              (1 - 2 * γ) ^ 3 := by
          simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
        rw [hdiv, Finset.sum_sub_distrib, ← Finset.mul_sum,
          sum_degrees_eq_two_mul_gamma_sq G hγ_eq, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        field_simp [h1m2γ_pos.ne']; ring
      linarith
    have hS2_pos : 0 < S2 := lt_of_lt_of_le
      (div_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (pow_pos hn_r 4))
        (mul_pos (by norm_num) (sq_pos_of_pos h1m2γ_pos))) hS2_ge
    have hS1_pos : 0 < S1 := by
      by_contra hle
      push Not at hle
      have hS1_zero : S1 = 0 := le_antisymm hle
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      have hS2_zero : S2 = 0 := Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y hy ↦ by
        have hx0 : ∑ y' ∈ G.neighborFinset x,
            ((G.neighborFinset x ∩ G.neighborFinset y').card : ℝ) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)).mp hS1_zero x (Finset.mem_univ x)
        have hxy0 : ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.cast_nonneg _)).mp hx0 y hy
        rw [hxy0, zero_pow (by norm_num)]
      linarith
    have hcs : S1 ^ 2 ≤ (2 * γ * (n : ℝ) ^ 2) * S2 := by
      have h := sq_sum_commonNeighbors_le G; rw [hγ_eq] at h; linarith
    have hS2_ge_S1 : ((n : ℝ) / (9 * (1 - 2 * γ))) * S1 ≤ S2 := by
      have hsq : (((n : ℝ) / (9 * (1 - 2 * γ))) * S1) ^ 2 ≤ S2 ^ 2 := by
        have hcoef : ((n : ℝ) / (9 * (1 - 2 * γ))) ^ 2 * (2 * γ * (n : ℝ) ^ 2) =
            (2 * γ * (n : ℝ) ^ 4) / (81 * (1 - 2 * γ) ^ 2) := by
          field_simp [h1m2γ_pos.ne']; ring
        have h1 : (((n : ℝ) / (9 * (1 - 2 * γ))) * S1) ^ 2 ≤
            ((n : ℝ) / (9 * (1 - 2 * γ))) ^ 2 * ((2 * γ * (n : ℝ) ^ 2) * S2) := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        have h2 : ((n : ℝ) / (9 * (1 - 2 * γ))) ^ 2 * ((2 * γ * (n : ℝ) ^ 2) * S2) =
            ((2 * γ * (n : ℝ) ^ 4) / (81 * (1 - 2 * γ) ^ 2)) * S2 := by
          rw [← mul_assoc, hcoef]
        have h3 : ((2 * γ * (n : ℝ) ^ 4) / (81 * (1 - 2 * γ) ^ 2)) * S2 ≤ S2 ^ 2 :=
          (mul_le_mul_of_nonneg_right hS2_ge hS2_pos.le).trans_eq (sq S2).symm
        linarith
      have hA_nonneg : 0 ≤ ((n : ℝ) / (9 * (1 - 2 * γ))) * S1 :=
        mul_nonneg (div_nonneg hn_r.le (mul_pos (by norm_num) h1m2γ_pos).le) hS1_pos.le
      nlinarith
    have htri_ineq : ((n : ℝ) / (3 * (1 - 2 * γ))) * S1 ≤ 3 * S2 := by
      have h3 : 3 * (((n : ℝ) / (9 * (1 - 2 * γ))) * S1) =
          ((n : ℝ) / (3 * (1 - 2 * γ))) * S1 := by
        field_simp [h1m2γ_pos.ne']; ring
      linarith
    obtain ⟨x, y, z, hxy, hyz, hzx, htri⟩ :=
      exists_triangle_commonNeighbors_sum_ge G hS1_pos htri_ineq
    refine ⟨G.neighborFinset y ∩ G.neighborFinset z,
      G.neighborFinset z ∩ G.neighborFinset x,
      G.neighborFinset x ∩ G.neighborFinset y,
      disjoint_inter_neighborFinset_of_cliqueFree_four hG.cliqueFree hxy hyz hzx,
      disjoint_inter_neighborFinset_of_cliqueFree_four hG.cliqueFree hyz hzx hxy,
      disjoint_inter_neighborFinset_of_cliqueFree_four hG.cliqueFree hzx hxy hyz,
      isIndepSet_inter_neighborFinset_of_cliqueFree_four hG.cliqueFree hyz,
      isIndepSet_inter_neighborFinset_of_cliqueFree_four hG.cliqueFree hzx,
      isIndepSet_inter_neighborFinset_of_cliqueFree_four hG.cliqueFree hxy, ?_⟩
    push_cast
    exact htri

/-- For every nonempty sparse-halves extremal graph `G` with `e(G) = γ * |V|²`, we have
`0 < 1 - 2 * γ` (since `γ ≤ 1 / 3`), guarding the denominator `3 * (1 - 2 * γ)` in
`IsSparseHalvesExtremal.exists_three_disjoint_isIndepSet_sum_ge`. -/
theorem IsSparseHalvesExtremal.one_sub_two_mul_gamma_pos
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsSparseHalvesExtremal G)
    (hpos : 0 < Fintype.card V) {γ : ℝ}
    (hγ_eq : (G.edgeFinset.card : ℝ) = γ * (Fintype.card V : ℝ) ^ 2) :
    0 < 1 - 2 * γ := by
  have hn_r : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hpos
  have hn2_r : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := sq_pos_of_pos hn_r
  have h := hG.card_edgeFinset_le_sq_div_three
  rw [hγ_eq] at h
  nlinarith

/-- **Cleared-denominator three disjoint independent sets stability bound.** In any even-order
sparse-halves extremal graph `G` with `e(G) = γ * |V|²`, there exist three pairwise disjoint
independent sets `V₁, V₂, V₃` satisfying `|V| ≤ 3 * (1 - 2 * γ) * (|V₁| + |V₂| + |V₃|)`. -/
theorem IsSparseHalvesExtremal.exists_three_disjoint_isIndepSet_mul_ge
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsSparseHalvesExtremal G)
    (heven : Even (Fintype.card V)) {γ : ℝ}
    (hγ_eq : (G.edgeFinset.card : ℝ) = γ * (Fintype.card V : ℝ) ^ 2) :
    ∃ V₁ V₂ V₃ : Finset V,
      Disjoint V₁ V₂ ∧ Disjoint V₂ V₃ ∧ Disjoint V₃ V₁ ∧
      G.IsIndepSet (V₁ : Set V) ∧ G.IsIndepSet (V₂ : Set V) ∧ G.IsIndepSet (V₃ : Set V) ∧
      (Fintype.card V : ℝ) ≤
        3 * (1 - 2 * γ) * ((V₁.card + V₂.card + V₃.card : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn0 | hpos
  · refine ⟨∅, ∅, ∅, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      Finset.disjoint_empty_left _, ?_, ?_, ?_, ?_⟩
    · rw [Finset.coe_empty, isIndepSet_iff]; exact Set.pairwise_empty _
    · rw [Finset.coe_empty, isIndepSet_iff]; exact Set.pairwise_empty _
    · rw [Finset.coe_empty, isIndepSet_iff]; exact Set.pairwise_empty _
    · rw [hn0]; simp
  · obtain ⟨V₁, V₂, V₃, h12, h23, h31, hI1, hI2, hI3, hle⟩ :=
      hG.exists_three_disjoint_isIndepSet_sum_ge heven hγ_eq
    have hden : 0 < 3 * (1 - 2 * γ) := by
      have := hG.one_sub_two_mul_gamma_pos hpos hγ_eq
      linarith
    rw [div_le_iff₀ hden] at hle
    exact ⟨V₁, V₂, V₃, h12, h23, h31, hI1, hI2, hI3, by linarith⟩

end ThreeIndependentSets

end Papers.arxiv_2108_07297
