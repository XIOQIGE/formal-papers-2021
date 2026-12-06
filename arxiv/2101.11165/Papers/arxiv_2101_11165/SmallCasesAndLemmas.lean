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
public import Mathlib.Order.Filter.Extr
import Mathlib.Data.Fintype.Pi

/-!
# Technical Lemmas and Small Cases for `2`-Covering `k`-Hypergraphs

This module formalizes all technical lemmas, small-order Eulerian criteria, and the discrete
convexity bound on sums of binomial coefficients from Section 3 of Mateja Šajna and Andrew Wagner,
*"`ℓ`-covering `k`-hypergraphs are quasi-eulerian"* (`arXiv:2101.11165v1`), proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2101_11165.not_isCutEdge_of_isLCovering_two`: every `2`-covering `k`-hypergraph
  with at least `2` hyperedges has no cut edges.
- `Papers.arxiv_2101_11165.choose_two_card_verts_le_card_edges_mul_choose_two`: pair-covering
  double-counting inequality `(#H.verts).choose 2 ≤ #H.edges * k.choose 2`.
- `Papers.arxiv_2101_11165.two_le_degree_of_card_verts_gt`: every vertex of a `2`-covering
  `k`-hypergraph with `k < #H.verts` has degree at least `2`.
- `Papers.arxiv_2101_11165.two_mul_div_le_card_edges_of_isLCovering_two`: lower bound
  `2 * ((#H.verts + 3) / k) ≤ #H.edges` for `2`-covering `k`-hypergraphs with `4 ≤ k`,
  `3 * k < 2 * #H.verts`, and `2 ≤ #H.edges`.
- `Papers.arxiv_2101_11165.admitsEulerTour_of_forall_two_le_inter_of_exists_three_le_inter`,
  `Papers.arxiv_2101_11165.isEulerian_of_forall_two_le_inter_of_exists_three_le_inter`:
  Euler-tour construction when all edge intersections have size at least `2` and two distinct
  hyperedges meet in at least `3` vertices.
- `Papers.arxiv_2101_11165.three_le_card_edges_of_isLCovering_two_four_six`,
  `Papers.arxiv_2101_11165.admitsEulerTour_of_isLCovering_two_smallCases`,
  `Papers.arxiv_2101_11165.isEulerian_of_isLCovering_two_smallCases`,
  `Papers.arxiv_2101_11165.exists_counterexample_smallCases_without_two_le_edges`: small-order
  Eulerian cases (`#H.verts ≤ 2 * k - 3` or `(k, #H.verts) = (4, 6)`) together with the
  single-edge counterexample when `2 ≤ #H.edges` is omitted.
- `Papers.arxiv_2101_11165.extremalTuple`,
  `Papers.arxiv_2101_11165.extremalTuple_sum_and_ge`,
  `Papers.arxiv_2101_11165.sum_choose_two_extremalTuple`,
  `Papers.arxiv_2101_11165.isMaxOn_sum_choose_two_extremalTuple`,
  `Papers.arxiv_2101_11165.sum_choose_two_le_of_sum_eq_of_forall_ge`: maximization of
  `∑ i, (x i).choose 2` over integer tuples with fixed sum `n` and lower bound `k`.

## Source correspondence

- `main.tex` (`arXiv:2101.11165`):
  - `Lemma 3.1` (`main.tex:133-138`): `not_isCutEdge_of_isLCovering_two`
    (established for all `k`, generalizing `4 ≤ k`).
  - `Lemma 3.2` (`main.tex:142-161`):
    `choose_two_card_verts_le_card_edges_mul_choose_two`, `two_le_degree_of_card_verts_gt`,
    `two_mul_div_le_card_edges_of_isLCovering_two`.
  - `Lemma 3.3` (`main.tex:165-176`):
    `admitsEulerTour_of_forall_two_le_inter_of_exists_three_le_inter`,
    `isEulerian_of_forall_two_le_inter_of_exists_three_le_inter`.
  - `Corollary 3.4` (`main.tex:180-187`):
    `three_le_card_edges_of_isLCovering_two_four_six`,
    `admitsEulerTour_of_isLCovering_two_smallCases`,
    `isEulerian_of_isLCovering_two_smallCases`,
    `exists_counterexample_smallCases_without_two_le_edges`.
  - `Lemma 3.5` (`main.tex:192-215`): `extremalTuple`, `extremalTuple_sum_and_ge`,
    `sum_choose_two_extremalTuple`, `isMaxOn_sum_choose_two_extremalTuple`,
    `sum_choose_two_le_of_sum_eq_of_forall_ge`.

## Formalization Notes

- `Corollary 3.4` (`main.tex:180-187`, `arXiv:2101.11165`): the statement of the
  small-order corollary omits the hypothesis `2 ≤ #H.edges`, which is invoked in the proof when
  applying `Lemma 3.3` to the `#H.verts ≤ 2 * k - 3` case. For `k = 4` and
  `#H.verts = 4`, the single-edge `4`-uniform hypergraph on `4` vertices is a `2`-covering
  `4`-hypergraph with `#H.verts = 4 ≤ 2 * 4 - 3 = 5`, yet `#H.edges = 1` so it is not Eulerian
  (`exists_counterexample_smallCases_without_two_le_edges`). By contrast, the
  `(k, #H.verts) = (4, 6)` branch automatically forces `3 ≤ #H.edges`
  (`three_le_card_edges_of_isLCovering_two_four_six`). Note also that in the proof of
  `Lemma 3.1` (`main.tex:137`), a multi-hypergraph with `2 ≤ #H.edges` may still
  satisfy `k = #H.verts` via parallel copies of `H.verts`, in which case a second edge still
  reconnects all vertices after deleting `e`.
-/

public section

namespace Papers.arxiv_2101_11165

open MultiHypergraph
open scoped Finset

universe u v

/-! ### Cut-edge exclusion for `2`-covering `k`-hypergraphs -/

/-- Every `2`-covering `k`-hypergraph with at least `2` hyperedges has no cut edges. -/
theorem not_isCutEdge_of_isLCovering_two {V : Type u} {E : Type v} {H : MultiHypergraph V E}
    {k : ℕ} (hcov : H.IsLCovering 2 k) (hm : 2 ≤ #H.edges) (e : E) :
    ¬ H.IsCutEdge e := by
  classical
  intro hcut
  obtain ⟨he, u, hu, v, hv, hnot⟩ := isCutEdge_iff_exists_not_vertReachable.mp hcut
  by_cases hfull : H.inc e = H.verts
  · obtain ⟨e', he', hne⟩ := Finset.exists_mem_ne (s := H.edges) (by omega) e
    have hcard : #H.verts ≤ #(H.inc e') := by
      rw [← hfull, hcov.isUniform e he, hcov.isUniform e' he']
    have heq : H.inc e' = H.inc e :=
      (Finset.eq_of_subset_of_card_le (H.inc_subset_verts he') hcard).trans hfull.symm
    have he'del : e' ∈ (H.deleteEdges {e}).edges :=
      mem_deleteEdges_edges_iff.mpr ⟨he', Finset.notMem_singleton.mpr hne⟩
    have hinc' : (H.deleteEdges {e}).inc e' = H.inc e :=
      (deleteEdges_inc_of_notMem (Finset.notMem_singleton.mpr hne)).trans heq
    exact hnot (VertReachable.of_mem_inc he'del (hinc' ▸ hu) (hinc' ▸ hv))
  · have hssub : H.inc e ⊂ H.verts := ssubset_iff_subset_ne.mpr ⟨H.inc_subset_verts he, hfull⟩
    obtain ⟨w, hwV, hwe⟩ := Finset.exists_of_ssubset hssub
    have hreach : ∀ {x : V}, x ∈ H.inc e → (H.deleteEdges {e}).VertReachable x w := by
      intro x hx
      have hxw : x ≠ w := fun h ↦ hwe (h ▸ hx)
      have hpair_sub : ({x, w} : Finset V) ⊆ H.verts := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact H.inc_subset_verts he hx
        · exact Finset.mem_singleton.mp hz' ▸ hwV
      obtain ⟨f, hf, hsubf⟩ := hcov.exists_edge_superset hpair_sub (Finset.card_pair hxw)
      have hxf : x ∈ H.inc f := hsubf (Finset.mem_insert_self x {w})
      have hwf : w ∈ H.inc f := hsubf (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
      have hfe : f ≠ e := fun h ↦ hwe (h ▸ hwf)
      have hfdel : f ∈ (H.deleteEdges {e}).edges :=
        mem_deleteEdges_edges_iff.mpr ⟨hf, Finset.notMem_singleton.mpr hfe⟩
      have hincf : (H.deleteEdges {e}).inc f = H.inc f :=
        deleteEdges_inc_of_notMem (Finset.notMem_singleton.mpr hfe)
      exact VertReachable.of_mem_inc hfdel (hincf.symm ▸ hxf) (hincf.symm ▸ hwf)
    exact hnot ((hreach hu).trans (hreach hv).symm)

/-! ### Edge-count lower bound for `2`-covering `k`-hypergraphs -/

/-- In any `2`-covering `k`-hypergraph `H`, double-counting unordered vertex pairs gives
`(#H.verts).choose 2 ≤ #H.edges * k.choose 2`. -/
theorem choose_two_card_verts_le_card_edges_mul_choose_two {V : Type u} {E : Type v}
    {H : MultiHypergraph V E} {k : ℕ} (hcov : H.IsLCovering 2 k) :
    (#H.verts).choose 2 ≤ #H.edges * k.choose 2 := by
  classical
  have hsub : H.verts.powersetCard 2 ⊆ H.edges.biUnion fun e ↦ (H.inc e).powersetCard 2 := by
    intro S hS
    obtain ⟨hSV, hScard⟩ := Finset.mem_powersetCard.mp hS
    obtain ⟨e, he, hSe⟩ := hcov.exists_edge_superset hSV hScard
    exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_powersetCard.mpr ⟨hSe, hScard⟩⟩
  calc
    (#H.verts).choose 2 = #(H.verts.powersetCard 2) := (Finset.card_powersetCard 2 H.verts).symm
    _ ≤ #(H.edges.biUnion fun e ↦ (H.inc e).powersetCard 2) := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ H.edges, #((H.inc e).powersetCard 2) := Finset.card_biUnion_le
    _ = ∑ e ∈ H.edges, (#(H.inc e)).choose 2 :=
      Finset.sum_congr rfl fun e _ ↦ Finset.card_powersetCard 2 (H.inc e)
    _ = ∑ _ ∈ H.edges, k.choose 2 :=
      Finset.sum_congr rfl fun e he ↦ by rw [hcov.isUniform e he]
    _ = #H.edges * k.choose 2 := by rw [Finset.sum_const, smul_eq_mul]

/-- In any `2`-covering `k`-hypergraph `H` with `k < #H.verts`, every vertex `v ∈ H.verts` has
degree at least `2`. -/
theorem two_le_degree_of_card_verts_gt {V : Type u} {E : Type v} {H : MultiHypergraph V E}
    {k : ℕ} (hcov : H.IsLCovering 2 k) (hgt : k < #H.verts) {v : V} (hv : v ∈ H.verts) :
    2 ≤ H.degree v := by
  classical
  have hk2 := hcov.lt
  obtain ⟨u, huV, huv⟩ := Finset.exists_mem_ne (s := H.verts) (by omega) v
  have hvu_sub : ({v, u} : Finset V) ⊆ H.verts := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hv
    · exact Finset.mem_singleton.mp hz' ▸ huV
  obtain ⟨e₁, he₁, hsub₁⟩ := hcov.exists_edge_superset hvu_sub (Finset.card_pair huv.symm)
  have hv₁ : v ∈ H.inc e₁ := hsub₁ (Finset.mem_insert_self v {u})
  have hssub : H.inc e₁ ⊂ H.verts := by
    refine ssubset_iff_subset_ne.mpr ⟨H.inc_subset_verts he₁, fun heq ↦ ?_⟩
    have := hcov.isUniform e₁ he₁
    rw [heq] at this
    omega
  obtain ⟨w, hwV, hwe₁⟩ := Finset.exists_of_ssubset hssub
  have hvw : v ≠ w := fun h ↦ hwe₁ (h ▸ hv₁)
  have hvw_sub : ({v, w} : Finset V) ⊆ H.verts := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hv
    · exact Finset.mem_singleton.mp hz' ▸ hwV
  obtain ⟨e₂, he₂, hsub₂⟩ := hcov.exists_edge_superset hvw_sub (Finset.card_pair hvw)
  have hv₂ : v ∈ H.inc e₂ := hsub₂ (Finset.mem_insert_self v {w})
  have hw₂ : w ∈ H.inc e₂ := hsub₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
  have he₁₂ : e₁ ≠ e₂ := fun h ↦ hwe₁ (h ▸ hw₂)
  have hpair_inc : ({e₁, e₂} : Finset E) ⊆ H.incEdges v := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact mem_incEdges_iff.mpr ⟨he₁, hv₁⟩
    · rw [Finset.mem_singleton.mp he']
      exact mem_incEdges_iff.mpr ⟨he₂, hv₂⟩
  rw [H.degree_def v, ← Finset.card_pair he₁₂]
  exact Finset.card_le_card hpair_inc

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  rcases Nat.even_mul_pred_self m with ⟨t, ht⟩
  omega

/-- For `4 ≤ k`, every `2`-covering `k`-hypergraph `H` with `3 * k < 2 * #H.verts` and
`2 ≤ #H.edges` satisfies `2 * ((#H.verts + 3) / k) ≤ #H.edges`. -/
theorem two_mul_div_le_card_edges_of_isLCovering_two {V : Type u} {E : Type v}
    {H : MultiHypergraph V E} {k : ℕ} (hk : 4 ≤ k) (hcov : H.IsLCovering 2 k)
    (hn : 3 * k < 2 * #H.verts) (hm : 2 ≤ #H.edges) :
    2 * ((#H.verts + 3) / k) ≤ #H.edges := by
  set n := #H.verts
  set m := #H.edges
  by_cases hn1 : n ≤ 2 * k - 4
  · have hdiv : (n + 3) / k < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    omega
  · by_cases hn2 : 3 * k - 3 ≤ n
    · have hpair := choose_two_card_verts_le_card_edges_mul_choose_two hcov
      have hmul : n * (n - 1) ≤ m * (k * (k - 1)) := by
        have h2 := Nat.mul_le_mul_left 2 hpair
        rw [two_mul_choose_two, Nat.mul_left_comm 2 m, two_mul_choose_two] at h2
        exact h2
      have hlow : 3 * (n - 1) * (k - 1) ≤ (m * k) * (k - 1) := by
        calc
          3 * (n - 1) * (k - 1) = (3 * k - 3) * (n - 1) := by
            have hk1 : 3 * (k - 1) = 3 * k - 3 := by omega
            rw [Nat.mul_right_comm, hk1]
          _ ≤ n * (n - 1) := Nat.mul_le_mul_right (n - 1) hn2
          _ ≤ m * (k * (k - 1)) := hmul
          _ = (m * k) * (k - 1) := (Nat.mul_assoc m k (k - 1)).symm
      have h3n : 3 * (n - 1) ≤ m * k := Nat.le_of_mul_le_mul_right hlow (by omega)
      have h2n : k * (2 * ((n + 3) / k)) ≤ k * m := by
        have hdiv_le : k * ((n + 3) / k) ≤ n + 3 := Nat.mul_div_le (n + 3) k
        have hstep : 2 * (n + 3) ≤ 3 * (n - 1) := by omega
        calc
          k * (2 * ((n + 3) / k)) = 2 * (k * ((n + 3) / k)) := Nat.mul_left_comm k 2 _
          _ ≤ 2 * (n + 3) := Nat.mul_le_mul_left 2 hdiv_le
          _ ≤ 3 * (n - 1) := hstep
          _ ≤ m * k := h3n
          _ = k * m := Nat.mul_comm m k
      exact Nat.le_of_mul_le_mul_left h2n (by omega)
    · have hdiv : (n + 3) / k < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      have hm4 : 4 ≤ m := by
        by_contra hm_lt
        have hdeg : ∀ v ∈ H.verts, 2 ≤ H.degree v :=
          fun v hv ↦ two_le_degree_of_card_verts_gt hcov (by omega) hv
        have hsum_low : 2 * n ≤ ∑ v ∈ H.verts, H.degree v := by
          calc
            2 * n = ∑ _ ∈ H.verts, 2 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
            _ ≤ ∑ v ∈ H.verts, H.degree v := Finset.sum_le_sum hdeg
        have hsum_eq : ∑ v ∈ H.verts, H.degree v = m * k := by
          rw [H.sum_degree_eq_sum_card_inc,
            Finset.sum_congr rfl fun e he ↦ hcov.isUniform e he,
            Finset.sum_const, smul_eq_mul]
        have hmk : m * k ≤ 3 * k := Nat.mul_le_mul_right k (by omega)
        omega
      omega

/-! ### Pairwise `2`-intersecting hypergraphs with a `3`-intersection -/

private lemma exists_walk_along_mid {V : Type u} {E : Type v} [DecidableEq V]
    {H : MultiHypergraph V E}
    (h2 : ∀ e ∈ H.edges, ∀ f ∈ H.edges, 2 ≤ #(H.inc e ∩ H.inc f))
    {e_last : E} (he_last : e_last ∈ H.edges) :
    ∀ (mid : List E), (∀ e ∈ mid, e ∈ H.edges) →
      ∀ (x : V), x ∈ H.inc (mid.head?.getD e_last) →
        ∃ z ∈ H.inc e_last, ∃ W : H.Walk x z, W.edges = mid
  | [], _, x, hx =>
    ⟨x, hx, .nil (H.inc_subset_verts he_last hx),
      Walk.edges_nil (H.inc_subset_verts he_last hx)⟩
  | b :: ms, hmid, x, hx => by
    have hb : b ∈ H.edges := hmid b List.mem_cons_self
    have hxb : x ∈ H.inc b := by simpa using hx
    let nextEdge : E := ms.head?.getD e_last
    have hnext : nextEdge ∈ H.edges := by
      cases ms with
      | nil => exact he_last
      | cons c _ => exact hmid c (List.mem_cons_of_mem b List.mem_cons_self)
    have hcard := h2 b hb nextEdge hnext
    obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (s := H.inc b ∩ H.inc nextEdge) (by omega) x
    obtain ⟨hyb, hynext⟩ := Finset.mem_inter.mp hy
    obtain ⟨z, hz, W', hW'⟩ :=
      exists_walk_along_mid h2 he_last ms (fun e he ↦ hmid e (List.mem_cons_of_mem b he)) y hynext
    exact ⟨z, hz, .cons b hb hxb hyb hyx.symm W', by rw [Walk.edges_cons, hW']⟩

/-- Every multi-hypergraph `H` in which every pair of hyperedges meets in at least `2` vertices
and some two distinct hyperedges meet in at least `3` vertices admits an Euler tour. -/
theorem admitsEulerTour_of_forall_two_le_inter_of_exists_three_le_inter {V : Type u} {E : Type v}
    [DecidableEq V] {H : MultiHypergraph V E}
    (h2 : ∀ e ∈ H.edges, ∀ f ∈ H.edges, 2 ≤ #(H.inc e ∩ H.inc f))
    (h3 : ∃ e ∈ H.edges, ∃ f ∈ H.edges, e ≠ f ∧ 3 ≤ #(H.inc e ∩ H.inc f)) :
    H.AdmitsEulerTour := by
  classical
  obtain ⟨e_first, he_first, e_last, he_last, hne_fl, h3_fl⟩ := h3
  let restSet : Finset E := (H.edges.erase e_first).erase e_last
  let mid : List E := restSet.toList
  have hmid_edges : ∀ e ∈ mid, e ∈ H.edges := by
    intro e he
    have hmem := Finset.mem_toList.mp he
    exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem)
  let firstNext : E := mid.head?.getD e_last
  have hnext_edges : firstNext ∈ H.edges := by
    cases hmid_eq : mid with
    | nil => simp [firstNext, hmid_eq, he_last]
    | cons b ms =>
      simp only [firstNext, hmid_eq, List.head?_cons, Option.getD_some]
      exact hmid_edges b (hmid_eq ▸ List.mem_cons_self)
  have hne_v1 : (H.inc e_first ∩ H.inc firstNext).Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (by omega) (h2 e_first he_first firstNext hnext_edges))
  obtain ⟨v₁, hv₁⟩ := hne_v1
  obtain ⟨hv₁_first, hv₁_next⟩ := Finset.mem_inter.mp hv₁
  obtain ⟨v_end, hv_end, W_mid, hW_mid⟩ :=
    exists_walk_along_mid h2 he_last mid hmid_edges v₁ hv₁_next
  let cand : Finset V := (H.inc e_first ∩ H.inc e_last) \ {v₁, v_end}
  have hcand_ne : cand.Nonempty := by
    have hsdiff : #(H.inc e_first ∩ H.inc e_last) ≤ #cand + #({v₁, v_end} : Finset V) :=
      Finset.card_le_card_sdiff_add_card
    have hpair_le : #({v₁, v_end} : Finset V) ≤ 2 := Finset.card_le_two
    exact Finset.card_pos.mp (by omega)
  obtain ⟨v₀, hv₀⟩ := hcand_ne
  obtain ⟨hv₀_inter, hv₀_not⟩ := Finset.mem_sdiff.mp hv₀
  obtain ⟨hv₀_first, hv₀_last⟩ := Finset.mem_inter.mp hv₀_inter
  have hv₀_ne_v₁ : v₀ ≠ v₁ := fun h ↦ hv₀_not (by simp [h])
  have hv₀_ne_end : v₀ ≠ v_end := fun h ↦ hv₀_not (by simp [h])
  have hv₀V : v₀ ∈ H.verts := H.inc_subset_verts he_first hv₀_first
  let W_last : H.Walk v_end v₀ :=
    .cons e_last he_last hv_end hv₀_last hv₀_ne_end.symm (.nil hv₀V)
  let W : H.Walk v₀ v₀ :=
    .cons e_first he_first hv₀_first hv₁_first hv₀_ne_v₁ (W_mid.append W_last)
  have hW_edges : W.edges = e_first :: (mid ++ [e_last]) := by simp [W, W_last, hW_mid]
  have hnot_first_mid : e_first ∉ mid := by
    intro hmem
    have hr := Finset.mem_toList.mp hmem
    exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr)).1 rfl
  have hnot_last_mid : e_last ∉ mid := by
    intro hmem
    exact (Finset.mem_erase.mp (Finset.mem_toList.mp hmem)).1 rfl
  have hnodup_tail : (mid ++ [e_last]).Nodup :=
    List.nodup_append.mpr ⟨Finset.nodup_toList restSet, List.nodup_singleton e_last,
      fun x hx y hy hxy ↦ by
        subst hxy
        rw [List.mem_singleton.mp hy] at hx
        exact hnot_last_mid hx⟩
  have hnodup : W.edges.Nodup := by
    rw [hW_edges]
    refine List.nodup_cons.mpr ⟨?_, hnodup_tail⟩
    intro hmem
    rcases List.mem_append.mp hmem with hm | hl
    · exact hnot_first_mid hm
    · exact hne_fl (List.mem_singleton.mp hl)
  have hlen : 2 ≤ W.length := by
    simp only [W, W_last, Walk.length_cons, Walk.length_append, Walk.length_nil]
    omega
  refine admitsEulerTour_iff.mpr ⟨v₀, W, Walk.isEulerTour_iff.mpr
    ⟨Walk.isClosedTrail_iff.mpr ⟨Walk.isTrail_iff.mpr hnodup, hlen⟩, ?_⟩⟩
  intro e he
  rw [hW_edges]
  by_cases h1 : e = e_first
  · subst h1; exact List.mem_cons_self
  · apply List.mem_cons_of_mem
    rw [List.mem_append]
    by_cases h2' : e = e_last
    · exact Or.inr (List.mem_singleton.mpr h2')
    · refine Or.inl (Finset.mem_toList.mpr ?_)
      exact Finset.mem_erase.mpr ⟨h2', Finset.mem_erase.mpr ⟨h1, he⟩⟩

/-- Every multi-hypergraph `H` in which every pair of hyperedges meets in at least `2` vertices
and some two distinct hyperedges meet in at least `3` vertices is Eulerian. -/
theorem isEulerian_of_forall_two_le_inter_of_exists_three_le_inter {V : Type u} {E : Type v}
    [DecidableEq V] {H : MultiHypergraph V E}
    (h2 : ∀ e ∈ H.edges, ∀ f ∈ H.edges, 2 ≤ #(H.inc e ∩ H.inc f))
    (h3 : ∃ e ∈ H.edges, ∃ f ∈ H.edges, e ≠ f ∧ 3 ≤ #(H.inc e ∩ H.inc f)) :
    H.IsEulerian :=
  isEulerian_iff.mpr
    (Or.inr (admitsEulerTour_of_forall_two_le_inter_of_exists_three_le_inter h2 h3))

/-! ### Small-order cases and single-edge counterexample -/

/-- Every `2`-covering `4`-hypergraph on `6` vertices has at least `3` hyperedges. -/
theorem three_le_card_edges_of_isLCovering_two_four_six {V : Type u} {E : Type v}
    {H : MultiHypergraph V E} (hcov : H.IsLCovering 2 4) (hn : #H.verts = 6) :
    3 ≤ #H.edges := by
  have h := choose_two_card_verts_le_card_edges_mul_choose_two hcov
  have h6 : Nat.choose 6 2 = 15 := by decide
  have h4 : Nat.choose 4 2 = 6 := by decide
  rw [hn, h6, h4] at h
  omega

/-- Every `2`-covering `k`-hypergraph `H` with `2 ≤ #H.edges` such that `#H.verts ≤ 2 * k - 3` or
`k = 4 ∧ #H.verts = 6` admits an Euler tour. -/
theorem admitsEulerTour_of_isLCovering_two_smallCases {V : Type u} {E : Type v}
    {H : MultiHypergraph V E} {k : ℕ} (hcov : H.IsLCovering 2 k) (hm : 2 ≤ #H.edges)
    (hsmall : #H.verts ≤ 2 * k - 3 ∨ k = 4 ∧ #H.verts = 6) :
    H.AdmitsEulerTour := by
  classical
  rcases hsmall with hn_le | ⟨rfl, hn6⟩
  · have hk3 : 3 ≤ k := hcov.lt
    have hinter3 : ∀ e ∈ H.edges, ∀ f ∈ H.edges, 3 ≤ #(H.inc e ∩ H.inc f) := by
      intro e he f hf
      have hcard_u : #(H.inc e ∪ H.inc f) ≤ #H.verts :=
        Finset.card_le_card (Finset.union_subset (H.inc_subset_verts he) (H.inc_subset_verts hf))
      have hadd := Finset.card_union_add_card_inter (H.inc e) (H.inc f)
      rw [hcov.isUniform e he, hcov.isUniform f hf] at hadd
      omega
    obtain ⟨e, he, f, hf, hef⟩ := Finset.one_lt_card.mp (by omega : 1 < #H.edges)
    exact admitsEulerTour_of_forall_two_le_inter_of_exists_three_le_inter
      (fun a ha b hb ↦ le_trans (by omega) (hinter3 a ha b hb))
      ⟨e, he, f, hf, hef, hinter3 e he f hf⟩
  · have h2 : ∀ e ∈ H.edges, ∀ f ∈ H.edges, 2 ≤ #(H.inc e ∩ H.inc f) := by
      intro e he f hf
      have hcard_u : #(H.inc e ∪ H.inc f) ≤ 6 :=
        hn6 ▸ Finset.card_le_card
          (Finset.union_subset (H.inc_subset_verts he) (H.inc_subset_verts hf))
      have hadd := Finset.card_union_add_card_inter (H.inc e) (H.inc f)
      rw [hcov.isUniform e he, hcov.isUniform f hf] at hadd
      omega
    by_cases h3 : ∃ e ∈ H.edges, ∃ f ∈ H.edges, e ≠ f ∧ 3 ≤ #(H.inc e ∩ H.inc f)
    · exact admitsEulerTour_of_forall_two_le_inter_of_exists_three_le_inter h2 h3
    · push Not at h3
      let comp : E → Finset V := fun e ↦ H.verts \ H.inc e
      have hcomp_card : ∀ {e : E}, e ∈ H.edges → #(comp e) = 2 := by
        intro e he
        rw [Finset.card_sdiff_of_subset (H.inc_subset_verts he), hn6, hcov.isUniform e he]
      have hcomp_sub_inc : ∀ {e f : E}, e ∈ H.edges → f ∈ H.edges → e ≠ f → comp e ⊆ H.inc f := by
        intro e f he hf hef x hx
        have hlt : #(H.inc e ∩ H.inc f) < 3 := h3 e he f hf hef
        have hle2 := h2 e he f hf
        have hadd := Finset.card_union_add_card_inter (H.inc e) (H.inc f)
        rw [hcov.isUniform e he, hcov.isUniform f hf] at hadd
        have hunion_card : #H.verts ≤ #(H.inc e ∪ H.inc f) := by omega
        have hunion_eq : H.inc e ∪ H.inc f = H.verts := Finset.eq_of_subset_of_card_le
          (Finset.union_subset (H.inc_subset_verts he) (H.inc_subset_verts hf)) hunion_card
        obtain ⟨hxV, hxe⟩ := Finset.mem_sdiff.mp hx
        exact (Finset.mem_union.mp (hunion_eq.symm ▸ hxV)).resolve_left hxe
      have hdisj : (H.edges : Set E).PairwiseDisjoint comp := by
        intro e he f hf hef
        refine Finset.disjoint_left.mpr fun x hxe hxf ↦ ?_
        exact (Finset.mem_sdiff.mp hxf).2 (hcomp_sub_inc he hf hef hxe)
      have hm_le : #H.edges ≤ 3 := by
        have hbi_sub : H.edges.biUnion comp ⊆ H.verts :=
          Finset.biUnion_subset.mpr fun _ _ ↦ Finset.sdiff_subset
        have hbi_le : #(H.edges.biUnion comp) ≤ 6 := hn6 ▸ Finset.card_le_card hbi_sub
        rw [Finset.card_biUnion hdisj,
          Finset.sum_congr rfl fun e he ↦ hcomp_card he,
          Finset.sum_const, smul_eq_mul] at hbi_le
        omega
      have hm_ge : 3 ≤ #H.edges := three_le_card_edges_of_isLCovering_two_four_six hcov hn6
      have hm_eq : #H.edges = 3 := le_antisymm hm_le hm_ge
      obtain ⟨e₁, e₂, e₃, he₁₂, he₁₃, he₂₃, hedges_eq⟩ := Finset.card_eq_three.mp hm_eq
      have he₁ : e₁ ∈ H.edges := hedges_eq ▸ Finset.mem_insert_self e₁ {e₂, e₃}
      have he₂ : e₂ ∈ H.edges :=
        hedges_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self e₂ {e₃})
      have he₃ : e₃ ∈ H.edges := hedges_eq ▸
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self e₃))
      obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by rw [hcomp_card he₂]; omega)
      obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp (by rw [hcomp_card he₃]; omega)
      obtain ⟨x₃, hx₃⟩ := Finset.card_pos.mp (by rw [hcomp_card he₁]; omega)
      have hx₁_e₁ : x₁ ∈ H.inc e₁ := hcomp_sub_inc he₂ he₁ he₁₂.symm hx₁
      have hx₁_e₃ : x₁ ∈ H.inc e₃ := hcomp_sub_inc he₂ he₃ he₂₃ hx₁
      have hx₂_e₁ : x₂ ∈ H.inc e₁ := hcomp_sub_inc he₃ he₁ he₁₃.symm hx₂
      have hx₂_e₂ : x₂ ∈ H.inc e₂ := hcomp_sub_inc he₃ he₂ he₂₃.symm hx₂
      have hx₃_e₂ : x₃ ∈ H.inc e₂ := hcomp_sub_inc he₁ he₂ he₁₂ hx₃
      have hx₃_e₃ : x₃ ∈ H.inc e₃ := hcomp_sub_inc he₁ he₃ he₁₃ hx₃
      have hx₁₂ : x₁ ≠ x₂ := fun h ↦ (Finset.mem_sdiff.mp hx₁).2 (h ▸ hx₂_e₂)
      have hx₂₃ : x₂ ≠ x₃ := fun h ↦ (Finset.mem_sdiff.mp hx₂).2 (h ▸ hx₃_e₃)
      have hx₃₁ : x₃ ≠ x₁ := fun h ↦ (Finset.mem_sdiff.mp hx₃).2 (h ▸ hx₁_e₁)
      let W : H.Walk x₁ x₁ :=
        .cons e₁ he₁ hx₁_e₁ hx₂_e₁ hx₁₂
          (.cons e₂ he₂ hx₂_e₂ hx₃_e₂ hx₂₃
            (.cons e₃ he₃ hx₃_e₃ hx₁_e₃ hx₃₁ (.nil (H.inc_subset_verts he₁ hx₁_e₁))))
      have hnodup : W.edges.Nodup := by
        simp [W, he₁₂, he₁₃, he₂₃]
      refine admitsEulerTour_iff.mpr ⟨x₁, W, Walk.isEulerTour_iff.mpr
        ⟨Walk.isClosedTrail_iff.mpr ⟨Walk.isTrail_iff.mpr hnodup, by simp [W]⟩, ?_⟩⟩
      intro e he
      rw [hedges_eq] at he
      rcases Finset.mem_insert.mp he with rfl | he'
      · simp [W]
      · rcases Finset.mem_insert.mp he' with rfl | he''
        · simp [W]
        · rw [Finset.mem_singleton.mp he'']
          simp [W]

/-- Every `2`-covering `k`-hypergraph `H` with `2 ≤ #H.edges` such that `#H.verts ≤ 2 * k - 3` or
`k = 4 ∧ #H.verts = 6` is Eulerian. -/
theorem isEulerian_of_isLCovering_two_smallCases {V : Type u} {E : Type v}
    {H : MultiHypergraph V E} {k : ℕ} (hcov : H.IsLCovering 2 k) (hm : 2 ≤ #H.edges)
    (hsmall : #H.verts ≤ 2 * k - 3 ∨ k = 4 ∧ #H.verts = 6) :
    H.IsEulerian :=
  isEulerian_iff.mpr (Or.inr (admitsEulerTour_of_isLCovering_two_smallCases hcov hm hsmall))

private def singleFourEdgeHypergraph : MultiHypergraph (Fin 4) (Fin 1) where
  verts := Finset.univ
  edges := Finset.univ
  inc _ := Finset.univ
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

/-- There exists a `2`-covering `4`-hypergraph on `Fin 4` of order `4 ≤ 2 * 4 - 3` with
`#H.edges = 1` that is not Eulerian, showing that `2 ≤ #H.edges` cannot be omitted in the
`#H.verts ≤ 2 * k - 3` branch of `isEulerian_of_isLCovering_two_smallCases` (whereas the
`(k, #H.verts) = (4, 6)` branch automatically satisfies `3 ≤ #H.edges` by
`three_le_card_edges_of_isLCovering_two_four_six`). -/
theorem exists_counterexample_smallCases_without_two_le_edges :
    ∃ H : MultiHypergraph (Fin 4) (Fin 1),
      H.IsLCovering 2 4 ∧ #H.verts ≤ 2 * 4 - 3 ∧ #H.edges = 1 ∧ ¬ H.IsEulerian := by
  refine ⟨singleFourEdgeHypergraph, isLCovering_iff.mpr ?_, by decide, by decide,
    not_isEulerian_of_card_edges_eq_one (by decide)⟩
  refine ⟨by omega, by omega, ⟨0, Finset.mem_univ 0⟩,
    isUniform_iff.mpr fun _ _ ↦ by simp [singleFourEdgeHypergraph], ?_⟩
  intro S _ _
  exact ⟨0, Finset.mem_univ 0, fun _ _ ↦ Finset.mem_univ _⟩

/-! ### Extremal bound on sums of binomial coefficients -/

/-- The extremal `q`-tuple `(k, …, k, n - k * (q - 1))` assigning `k` to the first `q - 1`
coordinates and `n - k * (q - 1)` to the final coordinate. -/
def extremalTuple (n k q : ℕ) : Fin q → ℕ :=
  fun i ↦ if i.1 + 1 < q then k else n - k * (q - 1)

theorem extremalTuple_def (n k q : ℕ) :
    extremalTuple n k q = fun i ↦ if i.1 + 1 < q then k else n - k * (q - 1) := (rfl)

@[simp, grind =]
theorem extremalTuple_apply (n k q : ℕ) (i : Fin q) :
    extremalTuple n k q i = if i.1 + 1 < q then k else n - k * (q - 1) := (rfl)

/-- For `1 ≤ q` and `q * k ≤ n`, `extremalTuple n k q` has coordinate sum `n` and every coordinate
at least `k`. -/
theorem extremalTuple_sum_and_ge {n k q : ℕ} (hq : 1 ≤ q) (hn : q * k ≤ n) :
    (∑ i, extremalTuple n k q i = n) ∧ ∀ i, k ≤ extremalTuple n k q i := by
  have hk_mul : k * (q - 1) + k = q * k := by
    calc
      k * (q - 1) + k = k * ((q - 1) + 1) := (Nat.mul_succ k (q - 1)).symm
      _ = k * q := by rw [Nat.sub_add_cancel hq]
      _ = q * k := Nat.mul_comm k q
  let last : Fin q := ⟨q - 1, by omega⟩
  constructor
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)]
    have hlast : extremalTuple n k q last = n - k * (q - 1) := by
      simp [last]; omega
    have hrest : ∑ i ∈ Finset.univ.erase last, extremalTuple n k q i = (q - 1) * k := by
      have heq : ∀ i ∈ Finset.univ.erase last, extremalTuple n k q i = k := by
        intro i hi
        have hne : i.1 ≠ q - 1 := fun h ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h)
        have hlt : i.1 + 1 < q := by have := i.2; omega
        exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt)
      rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ, Fintype.card_fin]
    rw [hlast, hrest, Nat.mul_comm (q - 1) k]
    omega
  · intro i
    simp only [extremalTuple_apply]
    split_ifs
    · exact le_rfl
    · omega

/-- For `1 ≤ q`, the sum of `Nat.choose · 2` across `extremalTuple n k q` equals
`(q - 1) * k.choose 2 + (n - k * (q - 1)).choose 2`. -/
theorem sum_choose_two_extremalTuple {n k q : ℕ} (hq : 1 ≤ q) :
    ∑ i, (extremalTuple n k q i).choose 2 =
      (q - 1) * k.choose 2 + (n - k * (q - 1)).choose 2 := by
  let last : Fin q := ⟨q - 1, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)]
  have hlast : (extremalTuple n k q last).choose 2 = (n - k * (q - 1)).choose 2 := by
    congr 1
    simp only [extremalTuple_apply, last]
    exact ite_eq_right_iff.mpr (by omega)
  have hrest : ∑ i ∈ Finset.univ.erase last, (extremalTuple n k q i).choose 2 =
      (q - 1) * k.choose 2 := by
    have heq : ∀ i ∈ Finset.univ.erase last, (extremalTuple n k q i).choose 2 = k.choose 2 := by
      intro i hi
      congr 1
      have hne : i.1 ≠ q - 1 := fun h ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h)
      have hlt : i.1 + 1 < q := by have := i.2; omega
      simpa only [extremalTuple_apply] using ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt)
    rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ, Fintype.card_fin]
  rw [hlast, hrest, Nat.add_comm]

private lemma sum_choose_two_le_aux {n k q : ℕ} (hq : 1 ≤ q) (hn : q * k ≤ n)
    {x : Fin q → ℕ} (hsum : ∑ i, x i = n) (hx : ∀ i, k ≤ x i) :
    ∑ i, (x i).choose 2 ≤ (q - 1) * k.choose 2 + (n - k * (q - 1)).choose 2 := by
  let M : Finset (Fin q → ℕ) :=
    (Fintype.piFinset fun _ : Fin q ↦ Finset.Icc k n).filter fun z ↦ ∑ i, z i = n
  have hmem_M : ∀ {z : Fin q → ℕ}, z ∈ M ↔ (∑ i, z i = n) ∧ ∀ i, k ≤ z i := by
    intro z
    simp only [M, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨fun ⟨hb, hs⟩ ↦ ⟨hs, fun i ↦ (hb i).1⟩, fun ⟨hs, hge⟩ ↦ ⟨fun i ↦ ⟨hge i, ?_⟩, hs⟩⟩
    rw [← hs]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hxM : x ∈ M := hmem_M.mpr ⟨hsum, hx⟩
  obtain ⟨z, hzM, hz_max⟩ :=
    Finset.exists_max_image M (fun w ↦ ∑ i, (w i).choose 2) ⟨x, hxM⟩
  obtain ⟨hz_sum, hz_ge⟩ := hmem_M.mp hzM
  obtain ⟨m, _, hm_max⟩ :=
    Finset.exists_max_image Finset.univ z ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hcard_er : #(Finset.univ.erase m) = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
  have hsum_er_ge : k * (q - 1) ≤ ∑ j ∈ Finset.univ.erase m, z j := by
    calc
      k * (q - 1) = (q - 1) * k := Nat.mul_comm k (q - 1)
      _ = ∑ _ ∈ Finset.univ.erase m, k := by rw [Finset.sum_const, smul_eq_mul, hcard_er]
      _ ≤ ∑ j ∈ Finset.univ.erase m, z j := Finset.sum_le_sum fun j _ ↦ hz_ge j
  have hz_split : z m + ∑ j ∈ Finset.univ.erase m, z j = n := by
    rw [Finset.add_sum_erase Finset.univ z (Finset.mem_univ m), hz_sum]
  have hzm_le : z m ≤ n - k * (q - 1) := by omega
  have hk_q1_le : k * (q - 1) ≤ n := by
    calc
      k * (q - 1) ≤ k * q := Nat.mul_le_mul_left k (Nat.sub_le q 1)
      _ = q * k := Nat.mul_comm k q
      _ ≤ n := hn
  have hzm_eq : z m = n - k * (q - 1) := by
    by_contra hzm_ne
    have hzm_lt : z m < n - k * (q - 1) := lt_of_le_of_ne hzm_le hzm_ne
    have hsum_er_gt : k * (q - 1) < ∑ j ∈ Finset.univ.erase m, z j := by omega
    have hex_i : ∃ i ∈ Finset.univ.erase m, k < z i := by
      by_contra! hall
      have hle : ∑ j ∈ Finset.univ.erase m, z j ≤ k * (q - 1) := by
        calc
          ∑ j ∈ Finset.univ.erase m, z j ≤ ∑ _ ∈ Finset.univ.erase m, k := Finset.sum_le_sum hall
          _ = (q - 1) * k := by rw [Finset.sum_const, smul_eq_mul, hcard_er]
          _ = k * (q - 1) := Nat.mul_comm (q - 1) k
      omega
    obtain ⟨i, hi_mem, hki⟩ := hex_i
    have him : i ≠ m := Finset.ne_of_mem_erase hi_mem
    let y : Fin q → ℕ := Function.update (Function.update z i (z i - 1)) m (z m + 1)
    have hym : y m = z m + 1 := by simp only [y, Function.update_self]
    have hyi : y i = z i - 1 := by
      simp only [y, Function.update_of_ne him, Function.update_self]
    have hy_rest : ∀ j ∈ (Finset.univ.erase m).erase i, y j = z j := by
      intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hjm : j ≠ m := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
      simp only [y, Function.update_of_ne hjm, Function.update_of_ne hji]
    have hsum_R : ∑ j ∈ (Finset.univ.erase m).erase i, y j =
        ∑ j ∈ (Finset.univ.erase m).erase i, z j := Finset.sum_congr rfl hy_rest
    have hy_sum : ∑ j, y j = n := by
      rw [← Finset.add_sum_erase Finset.univ y (Finset.mem_univ m),
        ← Finset.add_sum_erase (Finset.univ.erase m) y hi_mem, hym, hyi, hsum_R]
      have hz_double : z m + (z i + ∑ j ∈ (Finset.univ.erase m).erase i, z j) = n := by
        rw [Finset.add_sum_erase (Finset.univ.erase m) z hi_mem, hz_split]
      omega
    have hy_ge : ∀ j, k ≤ y j := by
      intro j
      by_cases hjm : j = m
      · subst hjm; rw [hym]; exact le_trans (hz_ge j) (Nat.le_succ _)
      · by_cases hji : j = i
        · subst hji; rw [hyi]; omega
        · have hjR : j ∈ (Finset.univ.erase m).erase i :=
            Finset.mem_erase.mpr ⟨hji, Finset.mem_erase.mpr ⟨hjm, Finset.mem_univ j⟩⟩
          rw [hy_rest j hjR]; exact hz_ge j
    have hyM : y ∈ M := hmem_M.mpr ⟨hy_sum, hy_ge⟩
    have hy_choose_gt : ∑ j, (z j).choose 2 < ∑ j, (y j).choose 2 := by
      have hchoose_R : ∑ j ∈ (Finset.univ.erase m).erase i, (y j).choose 2 =
          ∑ j ∈ (Finset.univ.erase m).erase i, (z j).choose 2 :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hy_rest j hj]
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (z j).choose 2) (Finset.mem_univ m),
        ← Finset.add_sum_erase (Finset.univ.erase m) (fun j ↦ (z j).choose 2) hi_mem,
        ← Finset.add_sum_erase Finset.univ (fun j ↦ (y j).choose 2) (Finset.mem_univ m),
        ← Finset.add_sum_erase (Finset.univ.erase m) (fun j ↦ (y j).choose 2) hi_mem,
        hym, hyi, hchoose_R]
      have hcm : (z m + 1).choose 2 = z m + (z m).choose 2 := by
        simpa using Nat.choose_succ_succ (z m) 1
      have hci : (z i).choose 2 = (z i - 1) + (z i - 1).choose 2 := by
        have hzi : z i - 1 + 1 = z i := by omega
        rw [← hzi]
        simpa using Nat.choose_succ_succ (z i - 1) 1
      have hle_im : z i ≤ z m := hm_max i (Finset.mem_univ i)
      omega
    exact absurd (hz_max y hyM) (not_le_of_gt hy_choose_gt)
  have hsum_er_eq : ∑ j ∈ Finset.univ.erase m, z j = k * (q - 1) := by omega
  have hz_other : ∀ j ∈ Finset.univ.erase m, z j = k := by
    intro j hj
    have hz_j := Finset.add_sum_erase (Finset.univ.erase m) z hj
    have hk_j : k + ∑ _ ∈ (Finset.univ.erase m).erase j, k = k * (q - 1) := by
      rw [Finset.add_sum_erase (Finset.univ.erase m) (fun _ ↦ k) hj,
        Finset.sum_const, smul_eq_mul, hcard_er, Nat.mul_comm]
    have hrest_ge : ∑ _ ∈ (Finset.univ.erase m).erase j, k ≤
        ∑ t ∈ (Finset.univ.erase m).erase j, z t :=
      Finset.sum_le_sum fun t _ ↦ hz_ge t
    have hzj_ge : k ≤ z j := hz_ge j
    omega
  calc
    ∑ i, (x i).choose 2 ≤ ∑ i, (z i).choose 2 := hz_max x hxM
    _ = (z m).choose 2 + ∑ j ∈ Finset.univ.erase m, (z j).choose 2 :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ (z i).choose 2) (Finset.mem_univ m)).symm
    _ = (n - k * (q - 1)).choose 2 + ∑ _ ∈ Finset.univ.erase m, k.choose 2 := by
      rw [hzm_eq, Finset.sum_congr rfl fun j hj ↦ by rw [hz_other j hj]]
    _ = (n - k * (q - 1)).choose 2 + (q - 1) * k.choose 2 := by
      rw [Finset.sum_const, smul_eq_mul, hcard_er]
    _ = (q - 1) * k.choose 2 + (n - k * (q - 1)).choose 2 := Nat.add_comm _ _

/-- For `1 ≤ k`, `1 ≤ q`, and `q * k ≤ n`, `extremalTuple n k q` belongs to the feasible set
`{x : Fin q → ℕ | (∀ i, 1 ≤ x i) ∧ ∑ i, x i = n ∧ ∀ i, k ≤ x i}`, attains the value
`(q - 1) * k.choose 2 + (n - k * (q - 1)).choose 2`, and maximizes `fun x ↦ ∑ i, (x i).choose 2`
over that feasible set. -/
theorem isMaxOn_sum_choose_two_extremalTuple {n k q : ℕ}
    (hk : 1 ≤ k) (hq : 1 ≤ q) (hn : q * k ≤ n) :
    extremalTuple n k q ∈
        {x : Fin q → ℕ | (∀ i, 1 ≤ x i) ∧ ∑ i, x i = n ∧ ∀ i, k ≤ x i} ∧
      ∑ i, (extremalTuple n k q i).choose 2 =
        (q - 1) * k.choose 2 + (n - k * (q - 1)).choose 2 ∧
      IsMaxOn (fun x : Fin q → ℕ ↦ ∑ i, (x i).choose 2)
        {x : Fin q → ℕ | (∀ i, 1 ≤ x i) ∧ ∑ i, x i = n ∧ ∀ i, k ≤ x i}
        (extremalTuple n k q) := by
  obtain ⟨hsum_ext, hge_ext⟩ := extremalTuple_sum_and_ge hq hn
  have hval := sum_choose_two_extremalTuple (n := n) (k := k) hq
  refine ⟨⟨fun i ↦ le_trans hk (hge_ext i), hsum_ext, hge_ext⟩, hval, isMaxOn_iff.mpr ?_⟩
  rintro x ⟨_, hx_sum, hx_ge⟩
  rw [hval]
  exact sum_choose_two_le_aux hq hn hx_sum hx_ge

/-- For `1 ≤ k`, `1 ≤ q`, and `q * k ≤ n`, every tuple `x : Fin q → ℕ` with `∑ i, x i = n` and
`∀ i, k ≤ x i` satisfies
`∑ i, (x i).choose 2 ≤ (q - 1) * k.choose 2 + (n - k * (q - 1)).choose 2`. -/
theorem sum_choose_two_le_of_sum_eq_of_forall_ge {n k q : ℕ}
    (hk : 1 ≤ k) (hq : 1 ≤ q) (hn : q * k ≤ n)
    {x : Fin q → ℕ} (hsum : ∑ i, x i = n) (hx : ∀ i, k ≤ x i) :
    ∑ i, (x i).choose 2 ≤ (q - 1) * k.choose 2 + (n - k * (q - 1)).choose 2 := by
  obtain ⟨_, hval, hmax⟩ := isMaxOn_sum_choose_two_extremalTuple hk hq hn
  exact hval ▸ isMaxOn_iff.mp hmax x ⟨fun i ↦ le_trans hk (hx i), hsum, hx⟩

end Papers.arxiv_2101_11165
