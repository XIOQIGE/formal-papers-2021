module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateja Šajna, Andrew Wagner,
   "$\ell$-covering $k$-hypergraphs are quasi-eulerian", arXiv:2101.11165 (v1),
   https://arxiv.org/abs/2101.11165. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Eulerian
import Papers.arxiv_2101_11165.SmallCasesAndLemmas
import Papers.arxiv_2101_11165.SufficientCondition
import Mathlib.Tactic.Linarith

/-!
# Proof of the Main Result: `ℓ`-Covering `k`-Hypergraphs Are Quasi-Eulerian

This module formalizes Section 5 (together with the top-level theorems from Section 1) of Mateja
Šajna and Andrew Wagner, *"$\ell$-covering $k$-hypergraphs are quasi-eulerian"*
(`arXiv:2101.11165v1`). We prove the base case that every `2`-covering `k`-hypergraph (`4 ≤ k`) with
at least `2` hyperedges is quasi-Eulerian by combining the small-order cases, edge-count lower
bound, binomial-sum maximization, and Lovász relaxation criterion, construct the vertex/hyperedge
shrinkage reduction from `(ℓ + 1)`-covering `(ℓ + 1 + s)`-hypergraphs to `ℓ`-covering
`(ℓ + s)`-hypergraphs, deduce the unconditional `2 ≤ ℓ ≤ k - 2` quasi-Eulerian characterization,
and assemble the full `2 ≤ ℓ < k` characterization assuming
`MultiHypergraph.CoveringHypergraphsEulerianHypothesis` for the `ℓ = k - 1` Euler-tour case.

## Main declarations

* `Papers.arxiv_2101_11165.isQuasiEulerian_of_isLCovering_two`,
  `Papers.arxiv_2101_11165.admitsEulerFamily_of_isLCovering_two`: every `2`-covering
  `k`-hypergraph (`4 ≤ k`) with `2 ≤ #H.edges` is quasi-Eulerian and admits an Euler family.
* `Papers.arxiv_2101_11165.shrunkEdgeInc`, `Papers.arxiv_2101_11165.shrunkHypergraph`,
  `Papers.arxiv_2101_11165.isLCovering_shrunkHypergraph`,
  `Papers.arxiv_2101_11165.isQuasiEulerian_of_shrunkHypergraph`: the vertex-deletion /
  hyperedge-shrinkage construction `H^*` removing `v ∈ H.verts` (and one chosen vertex from each
  hyperedge avoiding `v`), preserving `#H.edges`, reducing `(ℓ + 1)`-covering `(ℓ + 1 + s)` to
  `ℓ`-covering `(ℓ + s)`, and lifting quasi-Eulerianity back to `H`.
* `Papers.arxiv_2101_11165.admitsEulerTour_iff_two_le_card_edges_of_isLCovering_pred`,
  `Papers.arxiv_2101_11165.isEulerian_iff_two_le_card_edges_of_isLCovering_pred`:
  under `CoveringHypergraphsEulerianHypothesis`, a `(k - 1)`-covering `k`-hypergraph (`3 ≤ k`)
  admits an Euler tour (equivalently, is Eulerian) if and only if `2 ≤ #H.edges`.
* `Papers.arxiv_2101_11165.isQuasiEulerian_iff_two_le_card_edges_of_le_sub_two`,
  `Papers.arxiv_2101_11165.admitsEulerFamily_iff_two_le_card_edges_of_le_sub_two`:
  unconditional characterization for `ℓ + 2 ≤ k` (`s ≥ 2`), proved purely under standard Lean axioms
  via Lovász's `(g, f)`-parity factor theorem.
* `Papers.arxiv_2101_11165.admitsEulerFamily_iff_two_le_card_edges`,
  `Papers.arxiv_2101_11165.isQuasiEulerian_iff_two_le_card_edges`: full `2 ≤ ℓ < k`
  characterization combining the unconditional `ℓ + 2 ≤ k` regime with
  `CoveringHypergraphsEulerianHypothesis` for `ℓ = k - 1`.
* `Papers.arxiv_2101_11165.completeFourUniformFiveVerts`,
  `Papers.arxiv_2101_11165.completeFourUniformFiveVerts_isLCovering_and_isQuasiEulerian`:
  explicit non-vacuity witness (`K_5^{(4)}`, a `2`-covering `4`-hypergraph with `5` vertices and
  `5` hyperedges) jointly inhabiting all hypotheses of the `ℓ = 2` and `ℓ + 2 ≤ k` main theorems.

## Source correspondence

* `main.tex` (`arXiv:2101.11165`):
  * `Theorem 1.1` (`main.tex:69-71`, citing `[SW1]` = `arXiv:2101.04561`):
    `admitsEulerTour_iff_two_le_card_edges_of_isLCovering_pred`,
    `isEulerian_iff_two_le_card_edges_of_isLCovering_pred`.
  * `Theorem 5.1` (`main.tex:311-395`):
    `isQuasiEulerian_of_isLCovering_two`, `admitsEulerFamily_of_isLCovering_two`.
  * `Theorem 1.2` (`main.tex:77-79, 399-419`):
    `shrunkHypergraph`, `isLCovering_shrunkHypergraph`, `isQuasiEulerian_of_shrunkHypergraph`,
    `isQuasiEulerian_iff_two_le_card_edges_of_le_sub_two`,
    `admitsEulerFamily_iff_two_le_card_edges_of_le_sub_two`,
    `admitsEulerFamily_iff_two_le_card_edges`, `isQuasiEulerian_iff_two_le_card_edges`.

## Formalization Notes

None in Section 5 (`Corollary 3.4` from Section 3 is invoked at `main.tex:316, 318` only
under the explicit hypothesis `2 ≤ #H.edges` of `Theorem 5.1`).
-/

public section

namespace Papers.arxiv_2101_11165

open MultiHypergraph Graph
open scoped Finset

universe u v

/-! ### Section 5 Base Case: `2`-Covering `k`-Hypergraphs (`4 ≤ k`) -/

section BaseCaseTwoCovering

variable {V : Type u} {E : Type v}

private lemma deleteEdges_isUniform {H : MultiHypergraph V E} {k : ℕ}
    (hunif : H.IsUniform k) (X : Finset E) :
    (H.deleteEdges X).IsUniform k := by
  refine isUniform_iff.mpr fun e he ↦ ?_
  obtain ⟨heH, heX⟩ := mem_deleteEdges_edges_iff.mp he
  rw [deleteEdges_inc_of_notMem heX]
  exact hunif e heH

private lemma componentOf_eq_singleton_of_degree_eq_zero {H' : MultiHypergraph V E} {u : V}
    (huV : u ∈ H'.verts) (hdeg0 : H'.degree u = 0) :
    H'.componentOf u = {u} := by
  refine Finset.Subset.antisymm (fun w hw ↦ ?_)
    (Finset.singleton_subset_iff.mpr (H'.mem_componentOf_self huV))
  obtain ⟨_, _, hrel⟩ := (H'.vertReachable_def u w).mp (H'.mem_componentOf_iff.mp hw)
  have hrec : ∀ {y : V}, Relation.ReflTransGen H'.Adj u y → y = u := by
    intro y hy
    induction hy with
    | refl => rfl
    | @tail a b _ hadj ih =>
      subst ih
      obtain ⟨e, he, ha_inc, _⟩ := (H'.adj_def a b).mp hadj
      have hmem : e ∈ H'.incEdges a := mem_incEdges_iff.mpr ⟨he, ha_inc⟩
      have hpos : 0 < H'.degree a := by
        rw [MultiHypergraph.degree_def]
        exact Finset.card_pos.mpr ⟨e, hmem⟩
      omega
  exact Finset.mem_singleton.mpr (hrec hrel)

private lemma card_component_ge_or_eq_one {H' : MultiHypergraph V E} {k : ℕ}
    (hunif : H'.IsUniform k) {C : Finset V} (hC : C ∈ H'.components) :
    (#C = 1 ∧ ∀ u ∈ C, H'.degree u = 0) ∨ k ≤ #C := by
  by_cases hall : ∀ u ∈ C, H'.degree u = 0
  · obtain ⟨u, huC⟩ := H'.nonempty_of_mem_components hC
    have huV : u ∈ H'.verts := H'.subset_verts_of_mem_components hC huC
    have heq : C = {u} := (H'.componentOf_eq_of_mem_components hC huC).symm.trans
      (componentOf_eq_singleton_of_degree_eq_zero huV (hall u huC))
    exact .inl ⟨by rw [heq, Finset.card_singleton], hall⟩
  · push Not at hall
    obtain ⟨u, huC, hpos⟩ := hall
    have hne : (H'.incEdges u).Nonempty := by
      rw [← Finset.card_pos, ← MultiHypergraph.degree_def]
      exact Nat.pos_of_ne_zero hpos
    obtain ⟨e, he⟩ := hne
    obtain ⟨heH', huinc⟩ := mem_incEdges_iff.mp he
    have hsub : H'.inc e ⊆ C :=
      (H'.componentOf_eq_of_mem_components hC huC) ▸ H'.inc_subset_componentOf heH' huinc
    exact .inr (hunif e heH' ▸ Finset.card_le_card hsub)

private lemma four_mul_inter_sdiff_le_sq {V : Type u} [DecidableEq V] {H : MultiHypergraph V E}
    {k : ℕ} (hunif : H.IsUniform k) {e : E} (he : e ∈ H.edges) (I : Finset V) :
    4 * (#(H.inc e ∩ I) * #(H.inc e ∩ (H.verts \ I))) ≤ k ^ 2 := by
  have heq_sdiff : H.inc e ∩ (H.verts \ I) = H.inc e \ (H.inc e ∩ I) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, not_and]
    exact ⟨fun ⟨hxe, _, hxI⟩ ↦ ⟨hxe, fun _ ↦ hxI⟩,
      fun ⟨hxe, hxnot⟩ ↦ ⟨hxe, H.inc_subset_verts he hxe, hxnot hxe⟩⟩
  set a := #(H.inc e ∩ I)
  have ha_le : a ≤ k :=
    hunif e he ▸ Finset.card_le_card Finset.inter_subset_left
  have hb_eq : #(H.inc e ∩ (H.verts \ I)) = k - a := by
    rw [heq_sdiff, Finset.card_sdiff_of_subset Finset.inter_subset_left, hunif e he]
  rw [hb_eq]
  zify [ha_le]
  nlinarith [sq_nonneg (2 * (a : ℤ) - (k : ℤ))]

private lemma cross_pairs_le_sum_edges {H : MultiHypergraph V E}
    {k : ℕ} (hcov : H.IsLCovering 2 k) {X : Finset E} (hXsub : X ⊆ H.edges)
    {I : Finset V} (hIsub : I ⊆ H.verts)
    (hIiso : ∀ u ∈ I, (H.deleteEdges X).degree u = 0) :
    4 * (#I * (#H.verts - #I)) ≤ #X * k ^ 2 := by
  classical
  let B : Finset V := H.verts \ I
  have hcardB : #B = #H.verts - #I := Finset.card_sdiff_of_subset hIsub
  have hdisj : Disjoint I B := disjoint_sdiff_self_right
  have hsub_prod : I ×ˢ B ⊆ X.biUnion fun e ↦ (H.inc e ∩ I) ×ˢ (H.inc e ∩ B) := by
    rintro ⟨u, v⟩ huv
    obtain ⟨huI, hvB⟩ := Finset.mem_product.mp huv
    dsimp only at huI hvB
    have huV : u ∈ H.verts := hIsub huI
    have hvV : v ∈ H.verts := (Finset.mem_sdiff.mp hvB).1
    have huv_ne : u ≠ v := fun h ↦ Finset.disjoint_left.mp hdisj huI (h ▸ hvB)
    have hpair_sub : ({u, v} : Finset V) ⊆ H.verts := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact huV
      · exact Finset.mem_singleton.mp hz' ▸ hvV
    obtain ⟨e, heH, hpair_e⟩ := hcov.exists_edge_superset hpair_sub (Finset.card_pair huv_ne)
    have hue : u ∈ H.inc e := hpair_e (Finset.mem_insert_self u {v})
    have hve : v ∈ H.inc e := hpair_e (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    have heX : e ∈ X := by
      by_contra henotX
      have he_mem : e ∈ (H.deleteEdges X).incEdges u :=
        mem_incEdges_iff.mpr ⟨mem_deleteEdges_edges_iff.mpr ⟨heH, henotX⟩,
          (deleteEdges_inc_of_notMem henotX).symm ▸ hue⟩
      have hpos : 0 < (H.deleteEdges X).degree u := by
        rw [MultiHypergraph.degree_def]
        exact Finset.card_pos.mpr ⟨e, he_mem⟩
      have h0 := hIiso u huI
      omega
    exact Finset.mem_biUnion.mpr ⟨e, heX, Finset.mem_product.mpr
      ⟨Finset.mem_inter.mpr ⟨hue, huI⟩, Finset.mem_inter.mpr ⟨hve, hvB⟩⟩⟩
  have hcard_prod : #I * #B ≤ ∑ e ∈ X, #(H.inc e ∩ I) * #(H.inc e ∩ B) := by
    calc
      #I * #B = #(I ×ˢ B) := (Finset.card_product I B).symm
      _ ≤ #(X.biUnion fun e ↦ (H.inc e ∩ I) ×ˢ (H.inc e ∩ B)) := Finset.card_le_card hsub_prod
      _ ≤ ∑ e ∈ X, #((H.inc e ∩ I) ×ˢ (H.inc e ∩ B)) := Finset.card_biUnion_le
      _ = ∑ e ∈ X, #(H.inc e ∩ I) * #(H.inc e ∩ B) :=
        Finset.sum_congr rfl fun e _ ↦ Finset.card_product _ _
  rw [← hcardB]
  calc
    4 * (#I * #B) ≤ 4 * ∑ e ∈ X, #(H.inc e ∩ I) * #(H.inc e ∩ B) :=
      Nat.mul_le_mul_left 4 hcard_prod
    _ = ∑ e ∈ X, 4 * (#(H.inc e ∩ I) * #(H.inc e ∩ B)) := Finset.mul_sum _ _ 4
    _ ≤ ∑ _ ∈ X, k ^ 2 := Finset.sum_le_sum fun e heX ↦
      four_mul_inter_sdiff_le_sq hcov.isUniform (hXsub heX) I
    _ = #X * k ^ 2 := by rw [Finset.sum_const, smul_eq_mul]

private lemma case1_algebraic_contradiction {n k q ℓ : ℕ}
    (hk : 4 ≤ k) (hq5 : 5 ≤ q) (hq_ge : 2 * k - 3 ≤ q) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hn0 : ℓ + k * (q - ℓ) ≤ n)
    (hmaster : 4 * ℓ * (n - ℓ) ≤ k * (2 * q + 6 - k)) : False := by
  have hn2 : ℓ + k ≤ n := by
    have h1 : 1 ≤ q - ℓ := by omega
    have hk1 : k ≤ k * (q - ℓ) := by simpa using Nat.mul_le_mul_left k h1
    omega
  have hk_le_2q6 : k ≤ 2 * q + 6 := by omega
  have hℓ_le_n : ℓ ≤ n := by omega
  zify [hℓq.le, hℓ_le_n, hk_le_2q6] at hk hq5 hℓ1 hℓq hn0 hn2 hmaster
  -- Step 1 (`main.tex:355`): `n * (4 * ℓ - 2) ≤ 4 * ℓ ^ 2 - k ^ 2 + 2 * ℓ * k - 2 * ℓ + 6 * k`
  have hstep1 : (n : ℤ) * (4 * ℓ - 2) ≤
      4 * (ℓ : ℤ) ^ 2 - (k : ℤ) ^ 2 + 2 * ℓ * k - 2 * ℓ + 6 * k := by
    nlinarith
  -- Step 2 (`main.tex:356-357`): `2 * ℓ ≤ 8 - k`, forcing `ℓ = 1` or `ℓ = 2`
  have hstep2 : 2 * (ℓ : ℤ) ≤ 8 - k := by nlinarith
  have hℓ12 : (ℓ : ℤ) = 1 ∨ (ℓ : ℤ) = 2 := by omega
  -- Step 3 (`main.tex:360`): `(4 * ℓ - 2) * q - 4 * ℓ ^ 2 ≤ 6 - k ≤ 2`
  have hstep3 : (4 * (ℓ : ℤ) - 2) * q - 4 * (ℓ : ℤ) ^ 2 ≤ 2 := by nlinarith
  -- Step 4 (`main.tex:361`): substituting `ℓ = 1` or `ℓ = 2` gives `q ≤ 3`, contradicting `5 ≤ q`
  rcases hℓ12 with h1 | h2
  · rw [h1] at hstep3; linarith
  · rw [h2] at hstep3; linarith

private lemma choose_two_verts_le_sum_components_add_edges
    {H : MultiHypergraph V E} {k : ℕ} (hcov : H.IsLCovering 2 k)
    {X : Finset E} (hXsub : X ⊆ H.edges) :
    (#H.verts).choose 2 ≤
      (∑ C ∈ (H.deleteEdges X).components, (#C).choose 2) + #X * k.choose 2 := by
  classical
  let H' := H.deleteEdges X
  let intra : Finset (Finset V) := H'.components.biUnion fun C ↦ C.powersetCard 2
  let cross : Finset (Finset V) := X.biUnion fun e ↦ (H.inc e).powersetCard 2
  have hcover : H.verts.powersetCard 2 ⊆ intra ∪ cross := by
    intro P hP
    obtain ⟨hPV, hPcard⟩ := Finset.mem_powersetCard.mp hP
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hPcard
    have huV : u ∈ H.verts := hPV (Finset.mem_insert_self u {v})
    obtain ⟨e, heH, hPe⟩ := hcov.exists_edge_superset hPV (Finset.card_pair huv)
    by_cases heX : e ∈ X
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨e, heX, Finset.mem_powersetCard.mpr ⟨hPe, Finset.card_pair huv⟩⟩)
    · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨H'.componentOf u, ?_, ?_⟩)
      · exact H'.mem_components_iff.mpr ⟨u, H.deleteEdges_verts X ▸ huV, rfl⟩
      · refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair huv⟩
        have heH' : e ∈ H'.edges := mem_deleteEdges_edges_iff.mpr ⟨heH, heX⟩
        have hinc_eq : H'.inc e = H.inc e := deleteEdges_inc_of_notMem heX
        exact Finset.Subset.trans hPe (hinc_eq ▸ H'.inc_subset_componentOf heH'
          (hinc_eq.symm ▸ hPe (Finset.mem_insert_self u {v})))
  have hintra_le : #intra ≤ ∑ C ∈ H'.components, (#C).choose 2 := by
    calc
      #intra ≤ ∑ C ∈ H'.components, #(C.powersetCard 2) := Finset.card_biUnion_le
      _ = ∑ C ∈ H'.components, (#C).choose 2 :=
        Finset.sum_congr rfl fun C _ ↦ Finset.card_powersetCard 2 C
  have hcross_le : #cross ≤ #X * k.choose 2 := by
    calc
      #cross ≤ ∑ e ∈ X, #((H.inc e).powersetCard 2) := Finset.card_biUnion_le
      _ = ∑ e ∈ X, (#(H.inc e)).choose 2 :=
        Finset.sum_congr rfl fun e _ ↦ Finset.card_powersetCard 2 (H.inc e)
      _ = ∑ _ ∈ X, k.choose 2 :=
        Finset.sum_congr rfl fun e heX ↦ by rw [hcov.isUniform e (hXsub heX)]
      _ = #X * k.choose 2 := by rw [Finset.sum_const, smul_eq_mul]
  calc
    (#H.verts).choose 2 = #(H.verts.powersetCard 2) := (Finset.card_powersetCard 2 H.verts).symm
    _ ≤ #(intra ∪ cross) := Finset.card_le_card hcover
    _ ≤ #intra + #cross := Finset.card_union_le intra cross
    _ ≤ (∑ C ∈ H'.components, (#C).choose 2) + #X * k.choose 2 := add_le_add hintra_le hcross_le

private lemma two_mul_nat_choose_two_cast (m : ℕ) :
    2 * ((m.choose 2 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  have hnat : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right]
    rcases Nat.even_mul_pred_self m with ⟨t, ht⟩
    omega
  rcases m with _ | m'
  · simp
  · have hcast : ((2 * (m' + 1).choose 2 : ℕ) : ℤ) = (((m' + 1) * m' : ℕ) : ℤ) :=
      congrArg Nat.cast hnat
    push_cast at hcast ⊢
    linarith

private lemma case2_quad_contradiction {N K X_var M : ℤ}
    (hK : 4 ≤ K) (hX : 4 ≤ X_var) (hN : (X_var + 1) * K ≤ N)
    (hKM : K * M ≤ 2 * X_var + 8 - K)
    (hpoly : N * (N - 1) ≤ X_var * (K * (K - 1)) +
      (N - K * X_var) * (N - K * X_var - 1) + (K * M) * (K - 1)) : False := by
  -- Expand `N(N-1) - X K(K-1) - (N - K X)(N - K X - 1) = 2 K X N - K^2 X^2 - K^2 X`
  have hid1 : N * (N - 1) - X_var * (K * (K - 1)) - (N - K * X_var) * (N - K * X_var - 1) =
      2 * K * X_var * N - K ^ 2 * X_var ^ 2 - K ^ 2 * X_var := by ring
  have hmul_ub : (K * M) * (K - 1) ≤ (2 * X_var + 8 - K) * (K - 1) :=
    mul_le_mul_of_nonneg_right hKM (by linarith)
  have hid2 : (2 * X_var + 8 - K) * (K - 1) =
      (2 * K - 2) * X_var - (K - 8) * (K - 1) := by ring
  -- `main.tex:384`: `2 K X N ≤ K^2 X^2 + (K^2 + 2K - 2) X - (K - 8)(K - 1)`
  have hlin_n : 2 * K * X_var * N ≤
      K ^ 2 * X_var ^ 2 + (K ^ 2 + 2 * K - 2) * X_var - (K - 8) * (K - 1) := by
    linarith
  have h2KX_nonneg : 0 ≤ 2 * K * X_var :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hlow_mul : (2 * K * X_var) * ((X_var + 1) * K) ≤ (2 * K * X_var) * N :=
    mul_le_mul_of_nonneg_left hN h2KX_nonneg
  have hid3 : (2 * K * X_var) * ((X_var + 1) * K) = 2 * K ^ 2 * X_var ^ 2 + 2 * K ^ 2 * X_var := by
    ring
  -- `main.tex:386`: `K^2 X^2 + (K^2 - 2K + 2) X + (K - 8)(K - 1) ≤ 0`
  have hquad_le : K ^ 2 * X_var ^ 2 + (K ^ 2 - 2 * K + 2) * X_var + (K - 8) * (K - 1) ≤ 0 := by
    linarith
  -- `main.tex:387-392`: `16 a + 4 b + c = K (21 K - 17) + 16 > 0` and `f(X) ≥ f(4) > 0`
  have hf4_eq : K ^ 2 * 4 ^ 2 + (K ^ 2 - 2 * K + 2) * 4 + (K - 8) * (K - 1) =
      21 * K * (K - 4) + 67 * K + 16 := by ring
  have hf4_pos : 0 < K ^ 2 * 4 ^ 2 + (K ^ 2 - 2 * K + 2) * 4 + (K - 8) * (K - 1) := by
    have h1 : 0 ≤ (21 * K) * (K - 4) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hdiff_eq :
      (K ^ 2 * X_var ^ 2 + (K ^ 2 - 2 * K + 2) * X_var + (K - 8) * (K - 1)) -
        (K ^ 2 * 4 ^ 2 + (K ^ 2 - 2 * K + 2) * 4 + (K - 8) * (K - 1)) =
      (X_var - 4) * (K ^ 2 * (X_var + 4) + ((K - 1) ^ 2 + 1)) := by ring
  have hslope_pos : 0 ≤ K ^ 2 * (X_var + 4) + ((K - 1) ^ 2 + 1) := by
    have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
    have hKm1 : 0 ≤ (K - 1) ^ 2 := sq_nonneg (K - 1)
    have hK2X : 0 ≤ K ^ 2 * (X_var + 4) := mul_nonneg hK2 (by linarith)
    linarith
  have hdiff_nonneg : 0 ≤ (X_var - 4) * (K ^ 2 * (X_var + 4) + ((K - 1) ^ 2 + 1)) :=
    mul_nonneg (by linarith) hslope_pos
  linarith

private lemma case2_algebraic_contradiction {n k q mX : ℕ}
    (hk : 4 ≤ k) (hq5 : 5 ≤ q) (hq_ge : 2 * k - 3 ≤ q) (hn_qk : q * k ≤ n)
    (hX_ub : k * mX ≤ 2 * q + 6 - k)
    (hchoose : n.choose 2 ≤
      (q - 1) * k.choose 2 + (n - k * (q - 1)).choose 2 + mX * k.choose 2) : False := by
  have hq1 : 1 ≤ q := by omega
  have hk_2q6 : k ≤ 2 * q + 6 := by omega
  have hkq_le_n : k * (q - 1) ≤ n := by
    calc
      k * (q - 1) ≤ k * q := Nat.mul_le_mul_left k (Nat.sub_le q 1)
      _ = q * k := Nat.mul_comm k q
      _ ≤ n := hn_qk
  set x : ℤ := (q : ℤ) - 1
  have hx4 : 4 ≤ x := by omega
  have h2choose : 2 * ((n.choose 2 : ℕ) : ℤ) ≤
      2 * (((q - 1 : ℕ) : ℤ) * ((k.choose 2 : ℕ) : ℤ)) +
        2 * (((n - k * (q - 1)).choose 2 : ℕ) : ℤ) +
        2 * ((mX : ℤ) * ((k.choose 2 : ℕ) : ℤ)) := by
    have hz : ((n.choose 2 : ℕ) : ℤ) ≤
        (((q - 1) * k.choose 2 + (n - k * (q - 1)).choose 2 + mX * k.choose 2 : ℕ) : ℤ) :=
      Nat.cast_le.mpr hchoose
    push_cast at hz
    linarith
  rw [two_mul_nat_choose_two_cast n, two_mul_nat_choose_two_cast (n - k * (q - 1))] at h2choose
  have hrem_cast : ((n - k * (q - 1) : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) * x := by
    rw [Nat.cast_sub hkq_le_n, Nat.cast_mul, Nat.cast_sub hq1]
    rfl
  have hq1_cast : ((q - 1 : ℕ) : ℤ) = x := by
    rw [Nat.cast_sub hq1]
    rfl
  rw [hrem_cast, hq1_cast] at h2choose
  have hterm1 : 2 * (x * ((k.choose 2 : ℕ) : ℤ)) = x * ((k : ℤ) * ((k : ℤ) - 1)) := by
    calc
      2 * (x * ((k.choose 2 : ℕ) : ℤ)) = x * (2 * ((k.choose 2 : ℕ) : ℤ)) := by ring
      _ = x * ((k : ℤ) * ((k : ℤ) - 1)) := by rw [two_mul_nat_choose_two_cast k]
  have hterm3 : 2 * ((mX : ℤ) * ((k.choose 2 : ℕ) : ℤ)) =
      ((k : ℤ) * (mX : ℤ)) * ((k : ℤ) - 1) := by
    calc
      2 * ((mX : ℤ) * ((k.choose 2 : ℕ) : ℤ)) = (mX : ℤ) * (2 * ((k.choose 2 : ℕ) : ℤ)) := by ring
      _ = (mX : ℤ) * ((k : ℤ) * ((k : ℤ) - 1)) := by rw [two_mul_nat_choose_two_cast k]
      _ = ((k : ℤ) * (mX : ℤ)) * ((k : ℤ) - 1) := by ring
  rw [hterm1, hterm3] at h2choose
  have hX_ub_z : (k : ℤ) * (mX : ℤ) ≤ 2 * x + 8 - (k : ℤ) := by
    have hz : ((k * mX : ℕ) : ℤ) ≤ ((2 * q + 6 - k : ℕ) : ℤ) := Nat.cast_le.mpr hX_ub
    rw [Nat.cast_mul, Nat.cast_sub hk_2q6] at hz
    push_cast at hz
    linarith
  have hn_z : (x + 1) * (k : ℤ) ≤ (n : ℤ) := by
    have hz : ((q * k : ℕ) : ℤ) ≤ (n : ℤ) := Nat.cast_le.mpr hn_qk
    push_cast at hz
    linarith
  exact case2_quad_contradiction (Nat.cast_le.mpr hk) hx4 hn_z hX_ub_z h2choose

/-- Every `2`-covering `k`-hypergraph `H` with `4 ≤ k` and `2 ≤ #H.edges` is quasi-Eulerian. -/
theorem isQuasiEulerian_of_isLCovering_two {H : MultiHypergraph V E} {k : ℕ}
    (hk : 4 ≤ k) (hcov : H.IsLCovering 2 k) (hm : 2 ≤ #H.edges) :
    H.IsQuasiEulerian := by
  classical
  set n := #H.verts
  by_cases hn_small1 : n ≤ 2 * k - 3
  · exact (isEulerian_of_isLCovering_two_smallCases hcov hm (.inl hn_small1)).isQuasiEulerian
  · by_cases hn_small2 : 2 * n ≤ 3 * k
    · have hk4 : k = 4 := by omega
      have hn6 : n = 6 := by omega
      exact (isEulerian_of_isLCovering_two_smallCases hcov hm (.inr ⟨hk4, hn6⟩)).isQuasiEulerian
    · have hn_gt : 3 * k < 2 * n := by omega
      have hm_lb : 2 * ((n + 3) / k) ≤ #H.edges :=
        two_mul_div_le_card_edges_of_isLCovering_two hk hcov hn_gt hm
      refine isQuasiEulerian_of_no_cutEdges_of_forall_two_mul_div_le
        (by omega : 3 ≤ k) hcov.isUniform (not_isCutEdge_of_isLCovering_two hcov hm) ?_
      intro X hXsub hX2
      rw [componentCount_augmentedLeviDelete_eq_of_isUniform (by omega) hcov.isUniform X]
      let H' := H.deleteEdges X
      set q := H'.componentCount
      by_contra! hX_lt
      have hdiv_ge2 : 2 ≤ (q + 3) / k := by omega
      have hq_ge : 2 * k - 3 ≤ q := by
        have hmul := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp hdiv_ge2
        omega
      have hq5 : 5 ≤ q := by omega
      have hX_ub : k * #X ≤ 2 * q + 6 - k := by
        have hdiv_bound : k * ((q + 3) / k) ≤ q + 3 := Nat.mul_div_le (q + 3) k
        have h2X : #X + 1 ≤ 2 * ((q + 3) / k) := by omega
        have hkX : k * (#X + 1) ≤ 2 * (k * ((q + 3) / k)) := by
          calc
            k * (#X + 1) ≤ k * (2 * ((q + 3) / k)) := Nat.mul_le_mul_left k h2X
            _ = 2 * (k * ((q + 3) / k)) := Nat.mul_left_comm k 2 _
        have hkX2 : k * #X + k ≤ 2 * q + 6 := by linarith [Nat.mul_add k #X 1]
        omega
      have hunif' : H'.IsUniform k := deleteEdges_isUniform hcov.isUniform X
      let singComps : Finset (Finset V) := H'.components.filter fun C ↦ #C = 1
      let largeComps : Finset (Finset V) := H'.components.filter fun C ↦ #C ≠ 1
      set ℓ_iso := #singComps
      have hcomp_card_union : #singComps + #largeComps = q := by
        simpa [singComps, largeComps, q, MultiHypergraph.componentCount_def] using
          Finset.card_filter_add_card_filter_not (s := H'.components) (fun C ↦ #C = 1)
      have hsum_comps : ∑ C ∈ H'.components, #C = n := by
        have hbi := H'.biUnion_components
        rw [H.deleteEdges_verts X] at hbi
        have hcard_bi := congrArg Finset.card hbi
        rw [Finset.card_biUnion H'.pairwiseDisjoint_components] at hcard_bi
        simpa [n] using hcard_bi
      have hlarge_ge_k : ∀ C ∈ largeComps, k ≤ #C := by
        intro C hC
        obtain ⟨hC_mem, hC_ne1⟩ := Finset.mem_filter.mp hC
        rcases card_component_ge_or_eq_one hunif' hC_mem with ⟨h1, _⟩ | hkC
        · exact False.elim (hC_ne1 h1)
        · exact hkC
      have hsum_split : (∑ C ∈ singComps, #C) + ∑ C ∈ largeComps, #C = n := by
        rw [← hsum_comps]
        exact Finset.sum_filter_add_sum_filter_not H'.components (fun C ↦ #C = 1) Finset.card
      have hsum_sing : ∑ C ∈ singComps, #C = ℓ_iso := by
        calc
          ∑ C ∈ singComps, #C = ∑ _ ∈ singComps, 1 :=
            Finset.sum_congr rfl fun C hC ↦ (Finset.mem_filter.mp hC).2
          _ = ℓ_iso := by simp [ℓ_iso]
      have hsum_large_ge : k * (q - ℓ_iso) ≤ ∑ C ∈ largeComps, #C := by
        have hcard_large : #largeComps = q - ℓ_iso := by omega
        calc
          k * (q - ℓ_iso) = (q - ℓ_iso) * k := Nat.mul_comm k (q - ℓ_iso)
          _ = ∑ _ ∈ largeComps, k := by rw [Finset.sum_const, smul_eq_mul, hcard_large]
          _ ≤ ∑ C ∈ largeComps, #C := Finset.sum_le_sum hlarge_ge_k
      have hn0 : ℓ_iso + k * (q - ℓ_iso) ≤ n := by omega
      by_cases hℓ_pos : 1 ≤ ℓ_iso
      · -- Case 1: `ℓ_iso ≥ 1` (`main.tex:337-362`)
        let I : Finset V := singComps.biUnion id
        have hI_disj : (singComps : Set (Finset V)).PairwiseDisjoint id :=
          H'.pairwiseDisjoint_components.subset fun _ hC ↦ (Finset.mem_filter.mp hC).1
        have hI_card : #I = ℓ_iso := by
          rw [Finset.card_biUnion hI_disj]
          exact hsum_sing
        have hI_sub : I ⊆ H.verts := by
          refine Finset.biUnion_subset.mpr fun C hC ↦ ?_
          have hsub := H'.subset_verts_of_mem_components (Finset.mem_filter.mp hC).1
          rwa [H.deleteEdges_verts X] at hsub
        have hI_iso : ∀ u ∈ I, H'.degree u = 0 := by
          intro u huI
          obtain ⟨C, hCsing, huC⟩ := Finset.mem_biUnion.mp huI
          obtain ⟨hC_mem, hC1⟩ := Finset.mem_filter.mp hCsing
          rcases card_component_ge_or_eq_one hunif' hC_mem with ⟨_, hdeg0⟩ | hkC
          · exact hdeg0 u huC
          · omega
        have hℓ_lt_n : ℓ_iso < n := by
          have hle_n : ℓ_iso ≤ n := by rw [← hI_card]; exact Finset.card_le_card hI_sub
          refine lt_of_le_of_ne hle_n fun heq ↦ ?_
          have hI_eq : I = H.verts := Finset.eq_of_subset_of_card_le hI_sub (by omega)
          have hX_eq : X = H.edges := by
            refine Finset.Subset.antisymm hXsub fun e heH ↦ ?_
            by_contra henotX
            obtain ⟨u, hu_inc⟩ := Finset.card_pos.mp (by rw [hcov.isUniform e heH]; omega)
            have huI : u ∈ I := hI_eq.symm ▸ H.inc_subset_verts heH hu_inc
            have he_mem : e ∈ H'.incEdges u :=
              mem_incEdges_iff.mpr ⟨mem_deleteEdges_edges_iff.mpr ⟨heH, henotX⟩,
                (deleteEdges_inc_of_notMem henotX).symm ▸ hu_inc⟩
            have hpos : 0 < H'.degree u := by
              rw [MultiHypergraph.degree_def]
              exact Finset.card_pos.mpr ⟨e, he_mem⟩
            have h0 := hI_iso u huI
            omega
          have hlarge_le : #largeComps = 0 := by
            by_contra hlarge_ne0
            have h1 : 1 ≤ q - ℓ_iso := by omega
            have hk_le_large : k ≤ k * (q - ℓ_iso) := by
              simpa using Nat.mul_le_mul_left k h1
            omega
          have hq_eq_n : q = n := by omega
          rw [hX_eq, hq_eq_n] at hX_lt
          omega
        have hℓ_lt_q : ℓ_iso < q := by
          by_contra! hq_le_ℓ
          have hlarge_emp : largeComps = ∅ := Finset.card_eq_zero.mp (by omega)
          rw [hlarge_emp, Finset.sum_empty, hsum_sing] at hsum_split
          omega
        have hcross := cross_pairs_le_sum_edges hcov hXsub hI_sub hI_iso
        rw [hI_card] at hcross
        have hmaster_k : k * (4 * ℓ_iso * (n - ℓ_iso)) ≤ k * (k * (2 * q + 6 - k)) := by
          calc
            k * (4 * ℓ_iso * (n - ℓ_iso)) = 4 * (ℓ_iso * (n - ℓ_iso)) * k := by ring
            _ ≤ (#X * k ^ 2) * k := Nat.mul_le_mul_right k hcross
            _ = (k * #X) * k ^ 2 := by ring
            _ ≤ (2 * q + 6 - k) * k ^ 2 := Nat.mul_le_mul_right (k ^ 2) hX_ub
            _ = k * (k * (2 * q + 6 - k)) := by ring
        have hmaster : 4 * ℓ_iso * (n - ℓ_iso) ≤ k * (2 * q + 6 - k) :=
          Nat.le_of_mul_le_mul_left hmaster_k (by omega)
        exact case1_algebraic_contradiction hk hq5 hq_ge hℓ_pos hℓ_lt_q hn0 hmaster
      · -- Case 2: `ℓ_iso = 0` (`main.tex:364-392`)
        have hℓ0 : ℓ_iso = 0 := by omega
        have hsing_emp : singComps = ∅ := Finset.card_eq_zero.mp hℓ0
        have hall_ge_k : ∀ C ∈ H'.components, k ≤ #C := by
          intro C hC
          by_cases h1 : #C = 1
          · exact False.elim (Finset.notMem_empty C (hsing_emp ▸ Finset.mem_filter.mpr ⟨hC, h1⟩))
          · exact hlarge_ge_k C (Finset.mem_filter.mpr ⟨hC, h1⟩)
        have hn_qk : q * k ≤ n := by
          have : k * q ≤ n := by simpa [hℓ0] using hn0
          rwa [Nat.mul_comm] at this
        have heq_card : Fintype.card H'.components = q := by
          rw [Fintype.card_coe]
          rfl
        let eqv : Fin q ≃ H'.components := (Fintype.equivFinOfCardEq heq_card).symm
        let xTuple : Fin q → ℕ := fun i ↦ #(eqv i).1
        have hx_sum : ∑ i, xTuple i = n := by
          calc
            ∑ i, xTuple i = ∑ C : H'.components, #C.1 :=
              Fintype.sum_equiv eqv xTuple (fun C ↦ #C.1) fun _ ↦ rfl
            _ = ∑ C ∈ H'.components, #C := Finset.sum_coe_sort H'.components Finset.card
            _ = n := hsum_comps
        have hx_ge : ∀ i, k ≤ xTuple i := fun i ↦ hall_ge_k (eqv i).1 (eqv i).2
        have hsum_choose_eq : ∑ C ∈ H'.components, (#C).choose 2 = ∑ i, (xTuple i).choose 2 := by
          rw [← Finset.sum_coe_sort H'.components (fun C ↦ (#C).choose 2)]
          exact (Fintype.sum_equiv eqv (fun i ↦ (xTuple i).choose 2)
            (fun C ↦ (#C.1).choose 2) fun _ ↦ rfl).symm
        have hturan : ∑ C ∈ H'.components, (#C).choose 2 ≤
            (q - 1) * k.choose 2 + (n - k * (q - 1)).choose 2 := by
          rw [hsum_choose_eq]
          exact sum_choose_two_le_of_sum_eq_of_forall_ge (by omega) (by omega) hn_qk hx_sum hx_ge
        have hpair_cov := choose_two_verts_le_sum_components_add_edges hcov hXsub
        have hchoose_tot : n.choose 2 ≤
            (q - 1) * k.choose 2 + (n - k * (q - 1)).choose 2 + #X * k.choose 2 :=
          le_trans hpair_cov (Nat.add_le_add_right hturan (#X * k.choose 2))
        exact case2_algebraic_contradiction hk hq5 hq_ge hn_qk hX_ub hchoose_tot

/-- Every `2`-covering `k`-hypergraph `H` with `4 ≤ k` and `2 ≤ #H.edges` admits an Euler family. -/
theorem admitsEulerFamily_of_isLCovering_two {H : MultiHypergraph V E} {k : ℕ}
    (hk : 4 ≤ k) (hcov : H.IsLCovering 2 k) (hm : 2 ≤ #H.edges) :
    H.AdmitsEulerFamily :=
  isQuasiEulerian_iff_admitsEulerFamily.mp (isQuasiEulerian_of_isLCovering_two hk hcov hm)

end BaseCaseTwoCovering

/-! ### Inductive Shrinkage Reduction and Main Theorems -/

section InductiveReductionAndMain

variable {V : Type u} {E : Type v}

/-- Shrunk hyperedge incidence map `φ(e)` used in the inductive step of the main theorem:
for `e ∈ H.edges`, removes `v` if `v ∈ H.inc e`, and otherwise removes one chosen vertex from
`H.inc e` (returning `∅` when `e ∉ H.edges` or `H.inc e` is empty). -/
noncomputable def shrunkEdgeInc (H : MultiHypergraph V E) (v : V) (e : E) : Finset V :=
  @ite _ (v ∈ H.inc e) (Classical.propDecidable _)
    (@Finset.filter V (· ≠ v) (Classical.decPred _) (H.inc e))
    (if hne : (H.inc e).Nonempty then
      @Finset.filter V (· ≠ hne.choose) (Classical.decPred _) (H.inc e)
    else ∅)

/-- The shrunk multi-hypergraph `H^* = (V \ {v}, E, φ)` obtained from `H` by deleting `v` from
`H.verts` and shrinking each hyperedge `e ∈ H.edges` to `shrunkEdgeInc H v e` along a vertex-set
inclusion that preserves the hyperedge-index set `H.edges` bijectively. -/
noncomputable def shrunkHypergraph (H : MultiHypergraph V E) (v : V) : MultiHypergraph V E where
  verts := @Finset.filter V (· ≠ v) (Classical.decPred _) H.verts
  edges := H.edges
  inc := shrunkEdgeInc H v
  inc_subset_verts e he x hx := by
    change x ∈ @Finset.filter V (· ≠ v) (Classical.decPred _) H.verts
    dsimp [shrunkEdgeInc] at hx
    split_ifs at hx with hv hne
    · obtain ⟨hxe, hxne⟩ :=
        (@Finset.mem_filter V (· ≠ v) (Classical.decPred _) (H.inc e) x).mp hx
      exact (@Finset.mem_filter V (· ≠ v) (Classical.decPred _) H.verts x).mpr
        ⟨H.inc_subset_verts he hxe, hxne⟩
    · obtain ⟨hxe, _⟩ :=
        (@Finset.mem_filter V (· ≠ hne.choose) (Classical.decPred _) (H.inc e) x).mp hx
      exact (@Finset.mem_filter V (· ≠ v) (Classical.decPred _) H.verts x).mpr
        ⟨H.inc_subset_verts he hxe, fun hxv ↦ hv (hxv ▸ hxe)⟩
    · exact False.elim (Finset.notMem_empty x hx)
  inc_eq_empty_of_notMem e he := by
    have hemp : H.inc e = ∅ := H.inc_eq_empty_of_notMem he
    simp [shrunkEdgeInc, hemp]

theorem shrunkEdgeInc_def (H : MultiHypergraph V E) (v : V) (e : E) :
    shrunkEdgeInc H v e =
      @ite _ (v ∈ H.inc e) (Classical.propDecidable _)
        (@Finset.filter V (· ≠ v) (Classical.decPred _) (H.inc e))
        (if hne : (H.inc e).Nonempty then
          @Finset.filter V (· ≠ hne.choose) (Classical.decPred _) (H.inc e)
        else ∅) := (rfl)

@[simp, grind =]
theorem shrunkHypergraph_verts (H : MultiHypergraph V E) (v : V) :
    (shrunkHypergraph H v).verts = @Finset.filter V (· ≠ v) (Classical.decPred _) H.verts := (rfl)

@[simp, grind =]
theorem shrunkHypergraph_edges (H : MultiHypergraph V E) (v : V) :
    (shrunkHypergraph H v).edges = H.edges := (rfl)

@[simp, grind =]
theorem shrunkHypergraph_inc (H : MultiHypergraph V E) (v : V) (e : E) :
    (shrunkHypergraph H v).inc e = shrunkEdgeInc H v e := (rfl)

theorem shrunkHypergraph_verts_subset (H : MultiHypergraph V E) (v : V) :
    (shrunkHypergraph H v).verts ⊆ H.verts := fun _ hx ↦
  ((@Finset.mem_filter V (· ≠ v) (Classical.decPred _) H.verts _).mp hx).1

theorem shrunkHypergraph_inc_subset (H : MultiHypergraph V E) (v : V) (e : E) :
    (shrunkHypergraph H v).inc e ⊆ H.inc e := by
  intro x hx
  change x ∈ shrunkEdgeInc H v e at hx
  dsimp [shrunkEdgeInc] at hx
  split_ifs at hx with hv hne
  · exact ((@Finset.mem_filter V (· ≠ v) (Classical.decPred _) (H.inc e) x).mp hx).1
  · exact ((@Finset.mem_filter V (· ≠ hne.choose) (Classical.decPred _) (H.inc e) x).mp hx).1
  · exact False.elim (Finset.notMem_empty x hx)

private lemma card_filter_ne_of_mem {s : Finset V} {a : V} (ha : a ∈ s) :
    #(@Finset.filter V (· ≠ a) (Classical.decPred _) s) = #s - 1 := by
  classical
  have heq : @Finset.filter V (· ≠ a) (Classical.decPred _) s = s.erase a := by
    ext x
    rw [@Finset.mem_filter V (· ≠ a) (Classical.decPred _) s x, Finset.mem_erase, and_comm]
  rw [heq, Finset.card_erase_of_mem ha]

/-- If `H` is an `(ℓ + 1)`-covering `(ℓ + 1 + s)`-hypergraph with `2 ≤ ℓ`, `1 ≤ s`, and
`v ∈ H.verts`, then `shrunkHypergraph H v` is an `ℓ`-covering `(ℓ + s)`-hypergraph with the same
hyperedge-index set `H.edges`. -/
theorem isLCovering_shrunkHypergraph {H : MultiHypergraph V E} {ℓ s : ℕ} {v : V}
    (hℓ : 2 ≤ ℓ) (hs : 1 ≤ s) (hcov : H.IsLCovering (ℓ + 1) (ℓ + 1 + s)) (hv : v ∈ H.verts) :
    (shrunkHypergraph H v).IsLCovering ℓ (ℓ + s) := by
  classical
  refine isLCovering_iff.mpr ⟨hℓ, by omega, hcov.edges_nonempty, ?_, ?_⟩
  · refine isUniform_iff.mpr fun e he ↦ ?_
    have hcard_e : #(H.inc e) = ℓ + 1 + s := hcov.isUniform e he
    have hne : (H.inc e).Nonempty := Finset.card_pos.mp (by omega)
    change #(shrunkEdgeInc H v e) = ℓ + s
    dsimp [shrunkEdgeInc]
    split_ifs with hve
    · rw [card_filter_ne_of_mem hve, hcard_e]; omega
    · rw [card_filter_ne_of_mem hne.choose_spec, hcard_e]; omega
  · intro S hS hScard
    have hvnotS : v ∉ S := fun hvS ↦
      ((@Finset.mem_filter V (· ≠ v) (Classical.decPred _) H.verts v).mp (hS hvS)).2 rfl
    have hSv_sub : insert v S ⊆ H.verts := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact hv
      · exact ((@Finset.mem_filter V (· ≠ v) (Classical.decPred _) H.verts x).mp (hS hxS)).1
    have hSv_card : #(insert v S) = ℓ + 1 := by
      rw [Finset.card_insert_of_notMem hvnotS, hScard]
    obtain ⟨e, he, hsub_e⟩ := hcov.exists_edge_superset hSv_sub hSv_card
    have hve : v ∈ H.inc e := hsub_e (Finset.mem_insert_self v S)
    refine ⟨e, he, fun x hxS ↦ ?_⟩
    change x ∈ shrunkEdgeInc H v e
    dsimp [shrunkEdgeInc]
    split_ifs
    exact (@Finset.mem_filter V (· ≠ v) (Classical.decPred _) (H.inc e) x).mpr
      ⟨hsub_e (Finset.mem_insert_of_mem hxS), fun hxv ↦ hvnotS (hxv ▸ hxS)⟩

/-- Lifting an Euler family from `shrunkHypergraph H v` back to `H` along the edge bijection:
if `shrunkHypergraph H v` is quasi-Eulerian, then `H` is quasi-Eulerian. -/
theorem isQuasiEulerian_of_shrunkHypergraph {H : MultiHypergraph V E} {v : V}
    (hq : (shrunkHypergraph H v).IsQuasiEulerian) :
    H.IsQuasiEulerian :=
  hq.of_inc_subset (shrunkHypergraph_verts_subset H v) (shrunkHypergraph_edges H v)
    fun e _ ↦ shrunkHypergraph_inc_subset H v e

/-- Cited `(k - 1)`-covering `k`-hypergraph Euler-tour theorem (`arXiv:2101.04561`): under
`CoveringHypergraphsEulerianHypothesis`, for every `3 ≤ k` and every `(k - 1)`-covering
`k`-hypergraph `H`, `H` admits an Euler tour if and only if `2 ≤ #H.edges`. -/
theorem admitsEulerTour_iff_two_le_card_edges_of_isLCovering_pred
    (hSW : CoveringHypergraphsEulerianHypothesis.{u, v}) {k : ℕ} {H : MultiHypergraph V E}
    (hk : 3 ≤ k) (hcov : H.IsLCovering (k - 1) k) :
    H.AdmitsEulerTour ↔ 2 ≤ #H.edges :=
  coveringHypergraphsEulerianHypothesis_iff.mp hSW V E k H hk hcov

/-- Under `CoveringHypergraphsEulerianHypothesis`, a `(k - 1)`-covering `k`-hypergraph (`3 ≤ k`) is
Eulerian if and only if `2 ≤ #H.edges`. -/
theorem isEulerian_iff_two_le_card_edges_of_isLCovering_pred
    (hSW : CoveringHypergraphsEulerianHypothesis.{u, v}) {k : ℕ} {H : MultiHypergraph V E}
    (hk : 3 ≤ k) (hcov : H.IsLCovering (k - 1) k) :
    H.IsEulerian ↔ 2 ≤ #H.edges :=
  hSW.isEulerian_iff hk hcov

private lemma two_le_card_edges_of_isLCovering_of_isQuasiEulerian
    {H : MultiHypergraph V E} {ℓ k : ℕ} (hcov : H.IsLCovering ℓ k) (hq : H.IsQuasiEulerian) :
    2 ≤ #H.edges := by
  have hpos : 1 ≤ #H.edges := Finset.card_pos.mpr hcov.edges_nonempty
  by_contra hlt
  have h1 : #H.edges = 1 := by omega
  exact not_isQuasiEulerian_of_card_edges_eq_one h1 hq

private lemma isQuasiEulerian_of_isLCovering_shift (s : ℕ) (hs : 2 ≤ s) :
    ∀ (d : ℕ) {H : MultiHypergraph V E},
      H.IsLCovering (2 + d) (2 + d + s) → 2 ≤ #H.edges → H.IsQuasiEulerian
  | 0, H, hcov, hm =>
    isQuasiEulerian_of_isLCovering_two (by omega : 4 ≤ 2 + 0 + s) hcov hm
  | d + 1, H, hcov, hm => by
    obtain ⟨v, hv⟩ := hcov.verts_nonempty
    have hcov' : H.IsLCovering ((2 + d) + 1) ((2 + d) + 1 + s) := by
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hcov
    have hshrunk_cov : (shrunkHypergraph H v).IsLCovering (2 + d) (2 + d + s) :=
      isLCovering_shrunkHypergraph (by omega) (by omega) hcov' hv
    have hshrunk_q : (shrunkHypergraph H v).IsQuasiEulerian :=
      isQuasiEulerian_of_isLCovering_shift s hs d hshrunk_cov (by simpa using hm)
    exact isQuasiEulerian_of_shrunkHypergraph hshrunk_q

/-- Unconditional main theorem in the `s ≥ 2` (`ℓ + 2 ≤ k`) regime: every `ℓ`-covering
`k`-hypergraph `H` with `ℓ + 2 ≤ k` is quasi-Eulerian if and only if `2 ≤ #H.edges` (proved
without `CoveringHypergraphsEulerianHypothesis`). -/
theorem isQuasiEulerian_iff_two_le_card_edges_of_le_sub_two {ℓ k : ℕ} {H : MultiHypergraph V E}
    (hℓk : ℓ + 2 ≤ k) (hcov : H.IsLCovering ℓ k) :
    H.IsQuasiEulerian ↔ 2 ≤ #H.edges := by
  refine ⟨two_le_card_edges_of_isLCovering_of_isQuasiEulerian hcov, fun hm ↦ ?_⟩
  have hℓ2 : 2 ≤ ℓ := hcov.two_le
  let s := k - ℓ
  let d := ℓ - 2
  have hs2 : 2 ≤ s := by omega
  have hk_eq : 2 + d + s = k := by omega
  have hℓ_eq : 2 + d = ℓ := by omega
  have hcov' : H.IsLCovering (2 + d) (2 + d + s) := by
    rw [hk_eq, hℓ_eq]
    exact hcov
  exact isQuasiEulerian_of_isLCovering_shift s hs2 d hcov' hm

/-- Unconditional Euler-family characterization in the `ℓ + 2 ≤ k` regime: every `ℓ`-covering
`k`-hypergraph `H` with `ℓ + 2 ≤ k` admits an Euler family if and only if `2 ≤ #H.edges`. -/
theorem admitsEulerFamily_iff_two_le_card_edges_of_le_sub_two {ℓ k : ℕ} {H : MultiHypergraph V E}
    (hℓk : ℓ + 2 ≤ k) (hcov : H.IsLCovering ℓ k) :
    H.AdmitsEulerFamily ↔ 2 ≤ #H.edges :=
  isQuasiEulerian_iff_admitsEulerFamily.symm.trans
    (isQuasiEulerian_iff_two_le_card_edges_of_le_sub_two hℓk hcov)

/-- Full quasi-Eulerian characterization: assuming `CoveringHypergraphsEulerianHypothesis` for the
`ℓ = k - 1` Euler-tour case (`arXiv:2101.04561`), every `ℓ`-covering `k`-hypergraph `H`
(`2 ≤ ℓ < k`) is quasi-Eulerian if and only if `2 ≤ #H.edges`. -/
theorem isQuasiEulerian_iff_two_le_card_edges
    (hSW : CoveringHypergraphsEulerianHypothesis.{u, v}) {ℓ k : ℕ} {H : MultiHypergraph V E}
    (hcov : H.IsLCovering ℓ k) :
    H.IsQuasiEulerian ↔ 2 ≤ #H.edges := by
  refine ⟨two_le_card_edges_of_isLCovering_of_isQuasiEulerian hcov, fun hm ↦ ?_⟩
  have hℓ2 : 2 ≤ ℓ := hcov.two_le
  have hlt : ℓ < k := hcov.lt
  by_cases hgap : ℓ + 2 ≤ k
  · exact (isQuasiEulerian_iff_two_le_card_edges_of_le_sub_two hgap hcov).mpr hm
  · have hℓ_pred : ℓ = k - 1 := by omega
    have hk3 : 3 ≤ k := by omega
    have hcov_pred : H.IsLCovering (k - 1) k := hℓ_pred ▸ hcov
    have htour : H.AdmitsEulerTour :=
      (admitsEulerTour_iff_two_le_card_edges_of_isLCovering_pred hSW hk3 hcov_pred).mpr hm
    exact isQuasiEulerian_iff_admitsEulerFamily.mpr htour.admitsEulerFamily

/-- Full Euler-family characterization: assuming `CoveringHypergraphsEulerianHypothesis` for the
`ℓ = k - 1` Euler-tour case (`arXiv:2101.04561`), every `ℓ`-covering `k`-hypergraph `H`
(`2 ≤ ℓ < k`) admits an Euler family if and only if `2 ≤ #H.edges`. -/
theorem admitsEulerFamily_iff_two_le_card_edges
    (hSW : CoveringHypergraphsEulerianHypothesis.{u, v}) {ℓ k : ℕ} {H : MultiHypergraph V E}
    (hcov : H.IsLCovering ℓ k) :
    H.AdmitsEulerFamily ↔ 2 ≤ #H.edges :=
  isQuasiEulerian_iff_admitsEulerFamily.symm.trans (isQuasiEulerian_iff_two_le_card_edges hSW hcov)

end InductiveReductionAndMain

/-! ### Concrete Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- The complete `4`-uniform hypergraph `K_5^{(4)}` on `5` vertices (`Fin 5`), whose `5` hyperedges
are the `4`-element vertex subsets `Finset.univ.erase e` (`e : Fin 5`). -/
def completeFourUniformFiveVerts : MultiHypergraph (Fin 5) (Fin 5) where
  verts := Finset.univ
  edges := Finset.univ
  inc e := Finset.univ.erase e
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

/-- `completeFourUniformFiveVerts` (`K_5^{(4)}`) is a genuine `2`-covering `4`-hypergraph with
`5` vertices and `5 ≥ 2` distinct hyperedges, jointly inhabiting all hypotheses of
`isQuasiEulerian_of_isLCovering_two` and `isQuasiEulerian_iff_two_le_card_edges_of_le_sub_two`, and
therefore admits an Euler family. -/
theorem completeFourUniformFiveVerts_isLCovering_and_isQuasiEulerian :
    completeFourUniformFiveVerts.IsLCovering 2 4 ∧
      #completeFourUniformFiveVerts.verts = 5 ∧
      #completeFourUniformFiveVerts.edges = 5 ∧
      completeFourUniformFiveVerts.IsQuasiEulerian ∧
      completeFourUniformFiveVerts.AdmitsEulerFamily := by
  have hcov : completeFourUniformFiveVerts.IsLCovering 2 4 := by
    refine isLCovering_iff.mpr ⟨by omega, by omega, ⟨0, Finset.mem_univ 0⟩, ?_, ?_⟩
    · refine isUniform_iff.mpr fun e _ ↦ ?_
      change #(Finset.univ.erase e) = 4
      rw [Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ, Fintype.card_fin]
    · intro S _ hScard
      have hlt : #(S) < #(Finset.univ : Finset (Fin 5)) := by simp [hScard]
      obtain ⟨e, _, henotS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      refine ⟨e, Finset.mem_univ e, fun x hxS ↦ ?_⟩
      exact Finset.mem_erase.mpr ⟨fun hxe ↦ henotS (hxe ▸ hxS), Finset.mem_univ x⟩
  have hverts : #completeFourUniformFiveVerts.verts = 5 := by decide
  have hedges : #completeFourUniformFiveVerts.edges = 5 := by decide
  have hq : completeFourUniformFiveVerts.IsQuasiEulerian :=
    (isQuasiEulerian_iff_two_le_card_edges_of_le_sub_two (by omega) hcov).mpr (by omega)
  exact ⟨hcov, hverts, hedges, hq, isQuasiEulerian_iff_admitsEulerFamily.mp hq⟩

end NonVacuityWitness

end Papers.arxiv_2101_11165
