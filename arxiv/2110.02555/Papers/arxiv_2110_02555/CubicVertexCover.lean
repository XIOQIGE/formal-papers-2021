module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofia Simola, David Manlove, "Profile-based
   optimal stable matchings in the Roommates problem", arXiv:2110.02555,
   https://arxiv.org/abs/2110.02555. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02555.SubcubicVertexCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-!
# NP-Completeness of Vertex Cover on Cubic Graphs

Step 2 of the reduction (`completeToCubic`: attaching `H⁺` gadgets to achieve exact 3-regularity),
its polynomial-time certificate, and the unconditional NP-completeness theorem
`CubicVertexCover_npComplete` ([GareyJohnsonStockmeyer1976]; [Mohar2001]).

## Main results

* `toCubicVertexCover_isCubic`, `toCubicVertexCover_mem_iff`.
* `computableInPolyTime_toCubicVertexCover`.
* `CubicVertexCover_npHard`, `CubicVertexCover_npComplete`.
-/

public section

namespace Papers.arxiv_2110_02555

open Cslib.Complexity Turing.MultiTapeTM

private theorem completeToCubic_spec {G₁ : Cslib.Complexity.Graph} {B k₁ : ℕ}
    (hV_nodup : G₁.vertices.Nodup)
    (hV_lt : ∀ w ∈ G₁.vertices, w < B)
    (hdeg_le : ∀ w ∈ G₁.vertices, subcubicDeg G₁ w ≤ 3)
    (hE_in : ∀ e ∈ G₁.edges, e.1 ∈ G₁.vertices ∧ e.2 ∈ G₁.vertices)
    (hk₁ : k₁ ≤ G₁.vertices.toFinset.card) :
    IsCubicGraph (completeToCubic G₁ B) ∧
    ((⟨G₁, k₁⟩ : VertexCoverInstance) ∈ VertexCover ↔
      ⟨completeToCubic G₁ B, k₁ + 3 * cubicGadgetCount G₁⟩ ∈ VertexCover) := by
  set G₂ := completeToCubic G₁ B
  have hg_inj : ∀ w₁ c₁ q₁ w₂ c₂ q₂, c₁ < 3 → c₂ < 3 → q₁ < 5 → q₂ < 5 →
      B + 5 * (3 * w₁ + c₁) + q₁ = B + 5 * (3 * w₂ + c₂) + q₂ →
      w₁ = w₂ ∧ c₁ = c₂ ∧ q₁ = q₂ := by
    intro w₁ c₁ q₁ w₂ c₂ q₂ hc₁ hc₂ hq₁ hq₂ hEq
    omega
  have hmem_V2 : ∀ v, v ∈ G₂.vertices ↔
      v ∈ G₁.vertices ∨
      ∃ w ∈ G₁.vertices, ∃ c < 3 - subcubicDeg G₁ w, ∃ q < 5,
        v = B + 5 * (3 * w + c) + q := by
    intro v
    rw [show G₂ = completeToCubic G₁ B from rfl, completeToCubic_vertices_eq]
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro (hv | ⟨w, hw, c, hc, q, hq, rfl⟩)
      · exact Or.inl hv
      · exact Or.inr ⟨w, hw, c, hc, q, hq, rfl⟩
    · rintro (hv | ⟨w, hw, c, hc, q, hq, rfl⟩)
      · exact Or.inl hv
      · exact Or.inr ⟨w, hw, c, hc, q, hq, rfl⟩
  have hV2_nodup : G₂.vertices.Nodup := by
    rw [show G₂ = completeToCubic G₁ B from rfl, completeToCubic_vertices_eq]
    simp only [List.nodup_append]
    refine ⟨hV_nodup, ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun w _ => ?_, ?_⟩
      · rw [List.nodup_flatMap]
        refine ⟨fun c _ => List.nodup_range.map (fun q₁ q₂ h => by omega), ?_⟩
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab v hv1 hv2
        simp only [List.length_range] at ha hb
        simp only [List.getElem_range, List.mem_map, List.mem_range] at hv1 hv2
        obtain ⟨q₁, hq₁, rfl⟩ := hv1
        obtain ⟨q₂, hq₂, hEq⟩ := hv2
        omega
      · rw [List.pairwise_iff_getElem]
        intro a b ha hb hab v hv1 hv2
        simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hv1 hv2
        obtain ⟨c₁, hc₁, q₁, hq₁, rfl⟩ := hv1
        obtain ⟨c₂, hc₂, q₂, hq₂, hEq⟩ := hv2
        have ⟨hw_eq, _, _⟩ := hg_inj _ _ _ _ _ _ (by omega) (by omega) hq₁ hq₂ hEq.symm
        have := (List.Nodup.getElem_inj_iff hV_nodup).mp hw_eq
        omega
    · intro a ha b hb hEq
      subst hEq
      simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hb
      obtain ⟨w, _, c, _, q, _, rfl⟩ := hb
      have := hV_lt _ ha
      omega
  have hdv2_eq : ∀ v, v ∈ G₂.distinctVertices ↔ v ∈ G₂.vertices := fun _ =>
    Graph.mem_distinctVertices
  have hadj2_iff : ∀ u v, G₂.toSimpleGraph.Adj u v ↔
      G₁.toSimpleGraph.Adj u v ∨
      ∃ w ∈ G₁.vertices, ∃ c < 3 - subcubicDeg G₁ w,
        let p := B + 5 * (3 * w + c)
        (u = w ∧ v = p) ∨ (u = p ∧ v = w) ∨
        (u = p ∧ v = p + 1) ∨ (u = p + 1 ∧ v = p) ∨
        (u = p ∧ v = p + 2) ∨ (u = p + 2 ∧ v = p) ∨
        (u = p + 1 ∧ v = p + 3) ∨ (u = p + 3 ∧ v = p + 1) ∨
        (u = p + 1 ∧ v = p + 4) ∨ (u = p + 4 ∧ v = p + 1) ∨
        (u = p + 2 ∧ v = p + 3) ∨ (u = p + 3 ∧ v = p + 2) ∨
        (u = p + 2 ∧ v = p + 4) ∨ (u = p + 4 ∧ v = p + 2) ∨
        (u = p + 3 ∧ v = p + 4) ∨ (u = p + 4 ∧ v = p + 3) := by
    intro u v
    rw [Graph.toSimpleGraph_adj, Graph.toSimpleGraph_adj,
      show G₂ = completeToCubic G₁ B from rfl, completeToCubic_edges_eq]
    simp only [List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro ⟨hne, (h1 | ⟨w, hw, c, hc, h⟩) | (h2 | ⟨w, hw, c, hc, h⟩)⟩
      · exact Or.inl ⟨hne, Or.inl h1⟩
      · right; refine ⟨w, hw, c, hc, ?_⟩
        rcases h with h | h | h | h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl h))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inl h))))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))
      · exact Or.inl ⟨hne, Or.inr h2⟩
      · right; refine ⟨w, hw, c, hc, ?_⟩
        rcases h with h | h | h | h | h | h | h | h
        · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨h.2, h.1⟩)))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inl ⟨h.2, h.1⟩)))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩)))))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩))))))))))))))
    · rintro (⟨hne, h1 | h2⟩ | ⟨w, hw, c, hc, h⟩)
      · exact ⟨hne, Or.inl (Or.inl h1)⟩
      · exact ⟨hne, Or.inr (Or.inl h2)⟩
      · have hwB := hV_lt w hw
        refine ⟨by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ <;> omega, ?_⟩
        rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
        · exact Or.inl (Or.inr ⟨w, hw, c, hc, Or.inl h⟩)
        · exact Or.inr (Or.inr ⟨w, hw, c, hc, Or.inl ⟨h.2, h.1⟩⟩)
        · exact Or.inl (Or.inr ⟨w, hw, c, hc, Or.inr (Or.inl h)⟩)
        · exact Or.inr (Or.inr ⟨w, hw, c, hc, Or.inr (Or.inl ⟨h.2, h.1⟩)⟩)
        · exact Or.inl (Or.inr ⟨w, hw, c, hc, Or.inr (Or.inr (Or.inl h))⟩)
        · exact Or.inr (Or.inr ⟨w, hw, c, hc, Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))⟩)
        · exact Or.inl (Or.inr ⟨w, hw, c, hc, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩)
        · exact Or.inr (Or.inr ⟨w, hw, c, hc, Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩)))⟩)
        · exact Or.inl (Or.inr ⟨w, hw, c, hc, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩)
        · exact Or.inr (Or.inr ⟨w, hw, c, hc,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))))⟩)
        · exact Or.inl (Or.inr ⟨w, hw, c, hc,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))⟩)
        · exact Or.inr (Or.inr ⟨w, hw, c, hc,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩)))))⟩)
        · exact Or.inl (Or.inr ⟨w, hw, c, hc,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))⟩)
        · exact Or.inr (Or.inr ⟨w, hw, c, hc,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))))))⟩)
        · exact Or.inl (Or.inr ⟨w, hw, c, hc,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))⟩)
        · exact Or.inr (Or.inr ⟨w, hw, c, hc,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩))))))⟩)
  -- Part A: Prove `IsCubicGraph G₂` via `length_graphNeighbors_eq_degree`.
  have hcub : IsCubicGraph G₂ := by
    rintro ⟨v, hv_V2⟩
    rw [← length_graphNeighbors_eq_degree]
    dsimp only
    have hnodup_nb : (graphNeighbors G₂ v).Nodup := G₂.nodup_distinctVertices.filter _
    rw [← List.toFinset_card_of_nodup hnodup_nb]
    have hmem_nb : ∀ z, z ∈ (graphNeighbors G₂ v).toFinset ↔
        z ∈ G₂.vertices ∧ G₂.toSimpleGraph.Adj v z := by
      intro z
      rw [List.mem_toFinset, mem_graphNeighbors_iff, Graph.mem_distinctVertices]
    rcases (hmem_V2 v).mp hv_V2 with hv1 | ⟨w, hw, c, hc, q, hq, rfl⟩
    · -- Original vertex `v ∈ G₁.vertices`: neighbors are `G₁`-neighbors (`subcubicDeg G₁ v`)
      -- union `{B + 5*(3*v + c) | c < 3 - subcubicDeg G₁ v}` (disjoint since `< B` vs `≥ B`).
      let N1 : Finset ℕ := (G₁.vertices.filter fun z => G₁.adjBool v z).toFinset
      let N2 : Finset ℕ := (Finset.range (3 - subcubicDeg G₁ v)).image fun c => B + 5 * (3 * v + c)
      have heq_set : (graphNeighbors G₂ v).toFinset = N1 ∪ N2 := by
        ext z
        simp only [N1, N2, hmem_nb, Finset.mem_union, List.mem_toFinset, List.mem_filter,
          Graph.adjBool_eq_true_iff, Finset.mem_image, Finset.mem_range, hadj2_iff]
        have hvB := hV_lt v hv1
        constructor
        · rintro ⟨hzV, hadj1 | ⟨w', hw', c', hc', h⟩⟩
          · left
            have hz1 : z ∈ G₁.vertices := by
              rw [Graph.toSimpleGraph_adj] at hadj1
              rcases hadj1.2 with he | he
              · exact (hE_in _ he).2
              · exact (hE_in _ he).1
            exact ⟨hz1, hadj1⟩
          · right
            have hw'B := hV_lt w' hw'
            rcases h with ⟨rfl, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ |
              ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ |
              ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact ⟨c', hc', rfl⟩
            all_goals omega
        · rintro (⟨hz1, hadj1⟩ | ⟨c', hc', rfl⟩)
          · exact ⟨(hmem_V2 z).mpr (Or.inl hz1), Or.inl hadj1⟩
          · refine ⟨(hmem_V2 _).mpr (Or.inr ⟨v, hv1, c', hc', 0, by omega, by omega⟩),
              Or.inr ⟨v, hv1, c', hc', Or.inl ⟨rfl, rfl⟩⟩⟩
      have hdisj : Disjoint N1 N2 := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rw [List.mem_toFinset, List.mem_filter] at hz1
        obtain ⟨c', _, rfl⟩ := Finset.mem_image.mp hz2
        have := hV_lt _ hz1.1
        omega
      have hN1_card : N1.card = subcubicDeg G₁ v :=
        List.toFinset_card_of_nodup (hV_nodup.filter _)
      have hN2_card : N2.card = 3 - subcubicDeg G₁ v := by
        rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
      rw [heq_set, Finset.card_union_of_disjoint hdisj, hN1_card, hN2_card]
      have := hdeg_le v hv1
      omega
    · -- Gadget vertex `p + q` (`q ∈ {0, 1, 2, 3, 4}`): exact 3-element neighbor set!
      set p := B + 5 * (3 * w + c)
      have hwB := hV_lt w hw
      have hno_G1 : ∀ z, ¬ G₁.toSimpleGraph.Adj (p + q) z := by
        intro z hz
        rw [Graph.toSimpleGraph_adj] at hz
        rcases hz.2 with he | he
        · have := hV_lt _ (hE_in _ he).1; omega
        · have := hV_lt _ (hE_in _ he).2; omega
      have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by omega
      have hnb_eq : ∀ S3 : Finset ℕ, S3.card = 3 →
          (∀ z, z ∈ (graphNeighbors G₂ (p + q)).toFinset ↔ z ∈ S3) →
          (graphNeighbors G₂ (p + q)).toFinset.card = 3 := by
        intro S3 hS3 hiff
        rw [show (graphNeighbors G₂ (p + q)).toFinset = S3 from Finset.ext hiff, hS3]
      rcases hq_cases with rfl | rfl | rfl | rfl | rfl
      · refine hnb_eq {w, p + 1, p + 2} (by
            rw [Finset.card_insert_of_notMem (by simp; omega),
              Finset.card_insert_of_notMem (by simp), Finset.card_singleton]) fun z => ?_
        rw [hmem_nb, hadj2_iff]
        constructor
        · rintro ⟨_, h1 | ⟨w', hw', c', hc', h⟩⟩
          · exact absurd h1 (hno_G1 z)
          · have hw'B := hV_lt w' hw'
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
              ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
              ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            all_goals
              first
              | omega
              | (have ⟨hw_e, hc_e, _⟩ := hg_inj w c 0 w' c' 0 (by omega) (by omega) (by omega)
                    (by omega) (by omega)
                 subst hw_e; subst hc_e; simp [h2, p])
        · intro hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz | hz
          · rw [hz]
            exact ⟨(hmem_V2 w).mpr (Or.inl hw),
              Or.inr ⟨w, hw, c, hc, Or.inr (Or.inl ⟨by omega, rfl⟩)⟩⟩
          · rw [hz]
            exact ⟨(hmem_V2 _).mpr (Or.inr ⟨w, hw, c, hc, 1, by omega, rfl⟩),
              Or.inr ⟨w, hw, c, hc, Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))⟩⟩
          · rw [hz]
            exact ⟨(hmem_V2 _).mpr (Or.inr ⟨w, hw, c, hc, 2, by omega, rfl⟩),
              Or.inr ⟨w, hw, c, hc, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))))⟩⟩
      · refine hnb_eq {p, p + 3, p + 4} (by
            rw [Finset.card_insert_of_notMem (by simp),
              Finset.card_insert_of_notMem (by simp), Finset.card_singleton]) fun z => ?_
        rw [hmem_nb, hadj2_iff]
        constructor
        · rintro ⟨_, h1 | ⟨w', hw', c', hc', h⟩⟩
          · exact absurd h1 (hno_G1 z)
          · have hw'B := hV_lt w' hw'
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
              ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
              ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            all_goals
              first
              | omega
              | (have ⟨hw_e, hc_e, _⟩ := hg_inj w c 1 w' c' 1 (by omega) (by omega) (by omega)
                    (by omega) (by omega)
                 subst hw_e; subst hc_e; simp [h2, p])
        · intro hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact ⟨(hmem_V2 _).mpr (Or.inr ⟨w, hw, c, hc, 0, by omega, by omega⟩),
              Or.inr ⟨w, hw, c, hc, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩⟩
          · exact ⟨(hmem_V2 _).mpr (Or.inr ⟨w, hw, c, hc, 3, by omega, rfl⟩),
              Or.inr ⟨w, hw, c, hc,
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))⟩⟩
          · exact ⟨(hmem_V2 _).mpr (Or.inr ⟨w, hw, c, hc, 4, by omega, rfl⟩),
              Or.inr ⟨w, hw, c, hc,
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inl ⟨rfl, rfl⟩))))))))⟩⟩
      · refine hnb_eq {p, p + 3, p + 4} (by
            rw [Finset.card_insert_of_notMem (by simp),
              Finset.card_insert_of_notMem (by simp), Finset.card_singleton]) fun z => ?_
        rw [hmem_nb, hadj2_iff]
        constructor
        · rintro ⟨_, h1 | ⟨w', hw', c', hc', h⟩⟩
          · exact absurd h1 (hno_G1 z)
          · have hw'B := hV_lt w' hw'
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
              ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
              ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            all_goals
              first
              | omega
              | (have ⟨hw_e, hc_e, _⟩ := hg_inj w c 2 w' c' 2 (by omega) (by omega) (by omega)
                    (by omega) (by omega)
                 subst hw_e; subst hc_e; simp [h2, p])
        · intro hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact ⟨(hmem_V2 _).mpr (Or.inr ⟨w, hw, c, hc, 0, by omega, by omega⟩),
              Or.inr ⟨w, hw, c, hc, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩⟩
          · exact ⟨(hmem_V2 _).mpr (Or.inr ⟨w, hw, c, hc, 3, by omega, rfl⟩),
              Or.inr ⟨w, hw, c, hc,
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inl ⟨rfl, rfl⟩))))))))))⟩⟩
          · exact ⟨(hmem_V2 _).mpr (Or.inr ⟨w, hw, c, hc, 4, by omega, rfl⟩),
              Or.inr ⟨w, hw, c, hc,
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))))⟩⟩
      · refine hnb_eq {p + 1, p + 2, p + 4} (by
            rw [Finset.card_insert_of_notMem (by simp),
              Finset.card_insert_of_notMem (by simp), Finset.card_singleton]) fun z => ?_
        rw [hmem_nb, hadj2_iff]
        constructor
        · rintro ⟨_, h1 | ⟨w', hw', c', hc', h⟩⟩
          · exact absurd h1 (hno_G1 z)
          · have hw'B := hV_lt w' hw'
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
              ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
              ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            all_goals
              first
              | omega
              | (have ⟨hw_e, hc_e, _⟩ := hg_inj w c 3 w' c' 3 (by omega) (by omega) (by omega)
                    (by omega) (by omega)
                 subst hw_e; subst hc_e; simp [h2, p])
        · intro hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact ⟨(hmem_V2 _).mpr (Or.inr ⟨w, hw, c, hc, 1, by omega, rfl⟩),
              Or.inr ⟨w, hw, c, hc,
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inl ⟨rfl, rfl⟩)))))))⟩⟩
          · exact ⟨(hmem_V2 _).mpr (Or.inr ⟨w, hw, c, hc, 2, by omega, rfl⟩),
              Or.inr ⟨w, hw, c, hc,
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))))⟩⟩
          · exact ⟨(hmem_V2 _).mpr (Or.inr ⟨w, hw, c, hc, 4, by omega, rfl⟩),
              Or.inr ⟨w, hw, c, hc,
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))))))⟩⟩
      · refine hnb_eq {p + 1, p + 2, p + 3} (by
            rw [Finset.card_insert_of_notMem (by simp),
              Finset.card_insert_of_notMem (by simp), Finset.card_singleton]) fun z => ?_
        rw [hmem_nb, hadj2_iff]
        constructor
        · rintro ⟨_, h1 | ⟨w', hw', c', hc', h⟩⟩
          · exact absurd h1 (hno_G1 z)
          · have hw'B := hV_lt w' hw'
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
              ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
              ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            all_goals
              first
              | omega
              | (have ⟨hw_e, hc_e, _⟩ := hg_inj w c 4 w' c' 4 (by omega) (by omega) (by omega)
                    (by omega) (by omega)
                 subst hw_e; subst hc_e; simp [h2, p])
        · intro hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact ⟨(hmem_V2 _).mpr (Or.inr ⟨w, hw, c, hc, 1, by omega, rfl⟩),
              Or.inr ⟨w, hw, c, hc,
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inl ⟨rfl, rfl⟩)))))))))⟩⟩
          · exact ⟨(hmem_V2 _).mpr (Or.inr ⟨w, hw, c, hc, 2, by omega, rfl⟩),
              Or.inr ⟨w, hw, c, hc,
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))))))⟩⟩
          · exact ⟨(hmem_V2 _).mpr (Or.inr ⟨w, hw, c, hc, 3, by omega, rfl⟩),
              Or.inr ⟨w, hw, c, hc,
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))))))))))⟩⟩
  refine ⟨hcub, ?_⟩
  -- Part B: Vertex cover equivalence!
  have hcard_V2 :
      G₂.vertices.toFinset.card = G₁.vertices.toFinset.card + 5 * cubicGadgetCount G₁ := by
    rw [List.toFinset_card_of_nodup hV2_nodup, List.toFinset_card_of_nodup hV_nodup,
      show G₂ = completeToCubic G₁ B from rfl, completeToCubic_vertices_eq, cubicGadgetCount_eq_sum]
    simp only [List.length_append, List.length_flatMap, List.length_map, List.length_range]
    have hconst : ∀ m, ((List.range m).map fun _ => (5 : ℕ)).sum = 5 * m := by
      intro m; induction m with
      | zero => simp
      | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp; omega
    have hmul : ∀ (l : List ℕ), (l.map fun w => ((List.range (3 - subcubicDeg G₁ w)).map
        fun _ => 5).sum).sum = 5 * (l.map fun w => 3 - subcubicDeg G₁ w).sum := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih =>
        rw [List.map_cons, List.sum_cons, hconst, List.map_cons, List.sum_cons, ih]
        omega
    exact congrArg (G₁.vertices.length + ·) (hmul G₁.vertices)
  rw [mem_VertexCover_iff_exists_card_le_mk, mem_VertexCover_iff_exists_card_le_mk]
  constructor
  · rintro ⟨_, C₁, hC₁V, hC₁cov, hC₁card⟩
    refine ⟨by omega, ?_⟩
    let gadCover : Finset ℕ := G₁.vertices.toFinset.biUnion fun w =>
      (Finset.range (3 - subcubicDeg G₁ w)).biUnion fun c =>
        let p := B + 5 * (3 * w + c)
        {p, p + 3, p + 4}
    refine ⟨C₁ ∪ gadCover, ?_, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_union.mp hv with h1 | h2
      · exact (hmem_V2 v).mpr (Or.inl (hC₁V v h1))
      · obtain ⟨w, hw, h2⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨c, hc, hv_g⟩ := Finset.mem_biUnion.mp h2
        rw [List.mem_toFinset] at hw
        rw [Finset.mem_range] at hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_g
        rcases hv_g with rfl | rfl | rfl
        · exact (hmem_V2 _).mpr (Or.inr ⟨w, hw, c, hc, 0, by omega, by omega⟩)
        · exact (hmem_V2 _).mpr (Or.inr ⟨w, hw, c, hc, 3, by omega, rfl⟩)
        · exact (hmem_V2 _).mpr (Or.inr ⟨w, hw, c, hc, 4, by omega, rfl⟩)
    · intro u hu v hv huv
      rcases (hadj2_iff u v).mp huv with h1 | ⟨w, hw, c, hc, h⟩
      · have hu1 : u ∈ G₁.vertices := by
          rw [Graph.toSimpleGraph_adj] at h1
          rcases h1.2 with he | he
          · exact (hE_in _ he).1
          · exact (hE_in _ he).2
        have hv1 : v ∈ G₁.vertices := by
          rw [Graph.toSimpleGraph_adj] at h1
          rcases h1.2 with he | he
          · exact (hE_in _ he).2
          · exact (hE_in _ he).1
        rcases hC₁cov u hu1 v hv1 h1 with ha | hb
        · exact Or.inl (Finset.mem_union_left _ ha)
        · exact Or.inr (Finset.mem_union_left _ hb)
      · have hmem_g : ∀ z ∈ ({B + 5 * (3 * w + c), B + 5 * (3 * w + c) + 3,
            B + 5 * (3 * w + c) + 4} : Finset ℕ), z ∈ C₁ ∪ gadCover := fun z hz =>
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, List.mem_toFinset.mpr hw,
            Finset.mem_biUnion.mpr ⟨c, Finset.mem_range.mpr hc, hz⟩⟩)
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (hmem_g _ (by simp))
        · exact Or.inl (hmem_g _ (by simp))
        · exact Or.inl (hmem_g _ (by simp))
        · exact Or.inr (hmem_g _ (by simp))
        · exact Or.inl (hmem_g _ (by simp))
        · exact Or.inr (hmem_g _ (by simp))
        · exact Or.inr (hmem_g _ (by simp))
        · exact Or.inl (hmem_g _ (by simp))
        · exact Or.inr (hmem_g _ (by simp))
        · exact Or.inl (hmem_g _ (by simp))
        · exact Or.inr (hmem_g _ (by simp))
        · exact Or.inl (hmem_g _ (by simp))
        · exact Or.inr (hmem_g _ (by simp))
        · exact Or.inl (hmem_g _ (by simp))
        · exact Or.inl (hmem_g _ (by simp))
        · exact Or.inl (hmem_g _ (by simp))
    · have hgc_le : gadCover.card ≤ 3 * cubicGadgetCount G₁ := by
        calc gadCover.card
            ≤ ∑ w ∈ G₁.vertices.toFinset,
                ((Finset.range (3 - subcubicDeg G₁ w)).biUnion fun c =>
                  ({B + 5 * (3 * w + c), B + 5 * (3 * w + c) + 3,
                    B + 5 * (3 * w + c) + 4} : Finset ℕ)).card := Finset.card_biUnion_le
          _ ≤ ∑ w ∈ G₁.vertices.toFinset, ∑ _c ∈ Finset.range (3 - subcubicDeg G₁ w), 3 :=
              Finset.sum_le_sum fun w _ => le_trans Finset.card_biUnion_le
                (Finset.sum_le_sum fun c _ => by
                  exact le_trans (Finset.card_insert_le _ _)
                    (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp))))
          _ = ∑ w ∈ G₁.vertices.toFinset, 3 * (3 - subcubicDeg G₁ w) := by
              congr 1; ext w; simp [mul_comm]
          _ = 3 * ∑ w ∈ G₁.vertices.toFinset, (3 - subcubicDeg G₁ w) := (Finset.mul_sum _ _ _).symm
          _ = 3 * cubicGadgetCount G₁ := by
              rw [cubicGadgetCount_eq_sum, List.sum_toFinset _ hV_nodup]
      exact le_trans (Finset.card_union_le _ _) (by omega)
  · rintro ⟨_, C₂, hC₂V, hC₂cov, hC₂card⟩
    refine ⟨hk₁, ?_⟩
    let C₁ : Finset ℕ := C₂.filter (· ∈ G₁.vertices)
    refine ⟨C₁, fun v hv => (Finset.mem_filter.mp hv).2, fun u hu v hv huv => ?_, ?_⟩
    · have hu2 : u ∈ G₂.vertices := (hmem_V2 u).mpr (Or.inl hu)
      have hv2 : v ∈ G₂.vertices := (hmem_V2 v).mpr (Or.inl hv)
      have hadj2 : G₂.toSimpleGraph.Adj u v := (hadj2_iff u v).mpr (Or.inl huv)
      rcases hC₂cov u hu2 v hv2 hadj2 with h1 | h2
      · exact Or.inl (Finset.mem_filter.mpr ⟨h1, hu⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨h2, hv⟩)
    · -- Each gadget `(w, c)` contributes at least 3 vertices to `C₂ \ C₁`.
      let Gidx : Finset (ℕ × ℕ) := G₁.vertices.toFinset.biUnion fun w =>
        (Finset.range (3 - subcubicDeg G₁ w)).image fun c => (w, c)
      let Hg (wc : ℕ × ℕ) : Finset ℕ :=
        let p := B + 5 * (3 * wc.1 + wc.2)
        C₂.filter fun v => p ≤ v ∧ v < p + 5
      have hHg_disj : Set.PairwiseDisjoint (↑Gidx) Hg := by
        intro wc₁ h1 wc₂ h2 hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        obtain ⟨w₁, hw₁, h1'⟩ := Finset.mem_biUnion.mp h1
        obtain ⟨c₁, hc₁, hwc1⟩ := Finset.mem_image.mp h1'
        obtain ⟨w₂, hw₂, h2'⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨c₂, hc₂, hwc2⟩ := Finset.mem_image.mp h2'
        rw [Finset.mem_range] at hc₁ hc₂
        have hv1' := (Finset.mem_filter.mp hv1).2
        have hv2' := (Finset.mem_filter.mp hv2).2
        subst hwc1; subst hwc2
        dsimp only at hv1' hv2'
        have ⟨hw_e, hc_e, _⟩ := hg_inj w₁ c₁ (v - (B + 5 * (3 * w₁ + c₁)))
          w₂ c₂ (v - (B + 5 * (3 * w₂ + c₂))) (by omega) (by omega) (by omega) (by omega) (by omega)
        exact hne (Prod.ext hw_e hc_e)
      have hHg_ge3 : ∀ wc ∈ Gidx, 3 ≤ (Hg wc).card := by
        intro wc hwc
        obtain ⟨w, hw, hwc'⟩ := Finset.mem_biUnion.mp hwc
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hwc'
        rw [List.mem_toFinset] at hw
        rw [Finset.mem_range] at hc
        set p := B + 5 * (3 * w + c)
        have hv_mem : ∀ q < 5, p + q ∈ G₂.vertices := fun q hq =>
          (hmem_V2 _).mpr (Or.inr ⟨w, hw, c, hc, q, hq, rfl⟩)
        have hcov_pair : ∀ q₁ q₂, q₁ < 5 → q₂ < 5 → G₂.toSimpleGraph.Adj (p + q₁) (p + q₂) →
            p + q₁ ∈ Hg (w, c) ∨ p + q₂ ∈ Hg (w, c) := by
          intro q₁ q₂ hq₁ hq₂ hadj
          rcases hC₂cov _ (hv_mem q₁ hq₁) _ (hv_mem q₂ hq₂) hadj with h1 | h2
          · exact Or.inl (Finset.mem_filter.mpr ⟨h1, by omega⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨h2, by omega⟩)
        have he13 : p + 1 ∈ Hg (w, c) ∨ p + 3 ∈ Hg (w, c) :=
          hcov_pair 1 3 (by omega) (by omega)
            ((hadj2_iff _ _).mpr (Or.inr ⟨w, hw, c, hc,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))⟩))
        have he23 : p + 2 ∈ Hg (w, c) ∨ p + 3 ∈ Hg (w, c) :=
          hcov_pair 2 3 (by omega) (by omega)
            ((hadj2_iff _ _).mpr (Or.inr ⟨w, hw, c, hc,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inl ⟨rfl, rfl⟩))))))))))⟩))
        have he34 : p + 3 ∈ Hg (w, c) ∨ p + 4 ∈ Hg (w, c) :=
          hcov_pair 3 4 (by omega) (by omega)
            ((hadj2_iff _ _).mpr (Or.inr ⟨w, hw, c, hc,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))))))⟩))
        have he14 : p + 1 ∈ Hg (w, c) ∨ p + 4 ∈ Hg (w, c) :=
          hcov_pair 1 4 (by omega) (by omega)
            ((hadj2_iff _ _).mpr (Or.inr ⟨w, hw, c, hc,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inl ⟨rfl, rfl⟩))))))))⟩))
        have he24 : p + 2 ∈ Hg (w, c) ∨ p + 4 ∈ Hg (w, c) :=
          hcov_pair 2 4 (by omega) (by omega)
            ((hadj2_iff _ _).mpr (Or.inr ⟨w, hw, c, hc,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))))⟩))
        have he01 : p + 0 ∈ Hg (w, c) ∨ p + 1 ∈ Hg (w, c) :=
          hcov_pair 0 1 (by omega) (by omega)
            ((hadj2_iff _ _).mpr (Or.inr ⟨w, hw, c, hc, Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))⟩))
        have h3_of_sub : ∀ a b c' : ℕ, a ≠ b → a ≠ c' → b ≠ c' →
            a ∈ Hg (w, c) → b ∈ Hg (w, c) → c' ∈ Hg (w, c) → 3 ≤ (Hg (w, c)).card := by
          intro a b c' hab hac hbc ha hb hc'
          have hsub : ({a, b, c'} : Finset ℕ) ⊆ Hg (w, c) := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          have hcard3 : ({a, b, c'} : Finset ℕ).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
              Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
          exact hcard3 ▸ Finset.card_le_card hsub
        by_cases h3 : p + 3 ∈ Hg (w, c)
        · by_cases h4 : p + 4 ∈ Hg (w, c)
          · rcases he01 with h0 | h1
            · exact h3_of_sub (p + 0) (p + 3) (p + 4) (by omega) (by omega) (by omega) h0 h3 h4
            · exact h3_of_sub (p + 1) (p + 3) (p + 4) (by omega) (by omega) (by omega) h1 h3 h4
          · exact h3_of_sub (p + 1) (p + 2) (p + 3) (by omega) (by omega) (by omega)
              (he14.resolve_right h4) (he24.resolve_right h4) h3
        · exact h3_of_sub (p + 1) (p + 2) (p + 4) (by omega) (by omega) (by omega)
            (he13.resolve_right h3) (he23.resolve_right h3) (he34.resolve_left h3)
      have hdisj_C1 : Disjoint C₁ (Gidx.biUnion Hg) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        obtain ⟨wc, _, hvwc⟩ := Finset.mem_biUnion.mp hv2
        have hlt := hV_lt v (Finset.mem_filter.mp hv1).2
        have hge := (Finset.mem_filter.mp hvwc).2.1
        omega
      have hsub_C2 : C₁ ∪ Gidx.biUnion Hg ⊆ C₂ := by
        intro v hv
        rcases Finset.mem_union.mp hv with h1 | h2
        · exact (Finset.mem_filter.mp h1).1
        · obtain ⟨_, _, hvm⟩ := Finset.mem_biUnion.mp h2
          exact (Finset.mem_filter.mp hvm).1
      have hGidx_card : Gidx.card = cubicGadgetCount G₁ := by
        have hdisj_w : Set.PairwiseDisjoint (↑G₁.vertices.toFinset)
            (fun w => (Finset.range (3 - subcubicDeg G₁ w)).image fun c => (w, c)) := by
          intro w₁ _ w₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp hp1
          obtain ⟨c₂, _, hEq⟩ := Finset.mem_image.mp hp2
          exact hne (Prod.mk.inj hEq).1.symm
        rw [Finset.card_biUnion hdisj_w]
        have h1 : ∀ w ∈ G₁.vertices.toFinset,
            ((Finset.range (3 - subcubicDeg G₁ w)).image fun c => (w, c)).card =
              3 - subcubicDeg G₁ w := fun w _ => by
          rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), Finset.card_range]
        rw [Finset.sum_congr rfl h1, cubicGadgetCount_eq_sum, List.sum_toFinset _ hV_nodup]
      have hcard_all : C₁.card + 3 * cubicGadgetCount G₁ ≤ C₂.card := by
        have h1 := Finset.card_le_card hsub_C2
        rw [Finset.card_union_of_disjoint hdisj_C1, Finset.card_biUnion hHg_disj] at h1
        have h2 : 3 * Gidx.card ≤ ∑ wc ∈ Gidx, (Hg wc).card := by
          have := Finset.sum_le_sum hHg_ge3
          simpa [mul_comm] using this
        rw [hGidx_card] at h2
        omega
      omega

private theorem subcubicGraph_edges_mem (G : Cslib.Complexity.Graph) :
    ∀ e ∈ (subcubicGraph G).edges,
      e.1 ∈ (subcubicGraph G).vertices ∧ e.2 ∈ (subcubicGraph G).vertices := by
  intro e he
  rw [subcubicGraph_edges_eq] at he
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with ⟨i, hi, t, ht, rfl | rfl⟩ | ⟨i, hi, j, hj, h⟩
  · exact ⟨mem_subcubicGraph_vertices_iff.mpr ⟨i, hi, 2 * t, by omega, rfl⟩,
      mem_subcubicGraph_vertices_iff.mpr ⟨i, hi, 2 * t + 1, by omega, rfl⟩⟩
  · exact ⟨mem_subcubicGraph_vertices_iff.mpr ⟨i, hi, 2 * t + 1, by omega, rfl⟩,
      mem_subcubicGraph_vertices_iff.mpr ⟨i, hi, 2 * t + 2, by omega, rfl⟩⟩
  · split_ifs at h with hij
    · simp only [List.mem_singleton] at h; subst h
      have hj_lt : j < G.distinctVertices.length := (mem_nbrsIdx_iff.mp hj).1
      have hi_in : i ∈ nbrsIdx G j :=
        mem_nbrsIdx_iff.mpr ⟨hi, (mem_nbrsIdx_iff.mp hj).2.symm⟩
      have ht1 := List.idxOf_lt_length_of_mem hj
      have ht2 := List.idxOf_lt_length_of_mem hi_in
      have hbl1 : (nbrsIdx G i).length ≤ blockLen G i := le_max_right 1 _
      have hbl2 : (nbrsIdx G j).length ≤ blockLen G j := le_max_right 1 _
      exact ⟨mem_subcubicGraph_vertices_iff.mpr ⟨i, hi, 2 * (nbrsIdx G i).idxOf j,
          by omega, rfl⟩,
        mem_subcubicGraph_vertices_iff.mpr ⟨j, hj_lt, 2 * (nbrsIdx G j).idxOf i,
          by omega, rfl⟩⟩
    · simp at h

private theorem subcubicGraph_budget_le_card {G : Cslib.Complexity.Graph} {k : ℕ}
    (hk_le : k ≤ G.distinctVertices.length) :
    k + subcubicDelta G ≤ (subcubicGraph G).vertices.toFinset.card := by
  rw [List.toFinset_card_of_nodup (subcubicGraph_vertices_nodup G),
    subcubicGraph_vertices_eq, subcubicDelta_eq_sum]
  simp only [List.length_flatMap, List.length_map, List.length_range]
  have h1 : ∀ m, m + ((List.range m).map fun i => blockLen G i - 1).sum ≤
      ((List.range m).map fun i => 2 * blockLen G i - 1).sum := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append]
      simp only [List.map_singleton, List.sum_singleton]
      have hbl1 : 1 ≤ blockLen G m := le_max_left 1 _
      omega
  have := h1 G.distinctVertices.length
  omega

/-- `toCubicVertexCover x` always produces a cubic (3-regular) graph. -/
theorem toCubicVertexCover_isCubic (x : VertexCoverInstance) :
    IsCubicGraph (toCubicVertexCover x).graph := by
  by_cases h0 : x.graph.distinctVertices.length = 0
  · rw [toCubicVertexCover_of_empty h0]; split_ifs <;> exact k4Graph_isCubic
  · by_cases hlt : x.graph.distinctVertices.length < x.k
    · rw [toCubicVertexCover_of_gt h0 hlt]; exact k4Graph_isCubic
    · have hk_le : x.k ≤ x.graph.distinctVertices.length := by omega
      rw [toCubicVertexCover_of_le h0 hk_le]
      exact (completeToCubic_spec (subcubicGraph_vertices_nodup x.graph)
        (fun _ hw => subcubicGraph_vertices_lt hw) (fun _ hw => subcubicDeg_le_three hw)
        (subcubicGraph_edges_mem x.graph) (subcubicGraph_budget_le_card hk_le)).1

/-- **Correctness of `toCubicVertexCover`**: `toCubicVertexCover x ∈ CubicVertexCover` iff
`x ∈ VertexCover`. -/
theorem toCubicVertexCover_mem_iff (x : VertexCoverInstance) :
    toCubicVertexCover x ∈ CubicVertexCover ↔ x ∈ VertexCover := by
  have hcub := toCubicVertexCover_isCubic x
  by_cases h0 : x.graph.distinctVertices.length = 0
  · rw [toCubicVertexCover_of_empty h0]
    by_cases h0k : x.k = 0
    · simp only [h0k, ↓reduceIte, k4Yes_mem, true_iff]
      rw [mem_VertexCover_iff_exists_card_le, ← Graph.length_distinctVertices, h0, h0k]
      exact ⟨le_rfl, ∅, by simp, fun u hu => by
        have := Graph.mem_distinctVertices.mpr hu
        have hnil : x.graph.distinctVertices = [] := List.eq_nil_of_length_eq_zero h0
        rw [hnil] at this; simp at this, le_rfl⟩
    · simp only [h0k, ↓reduceIte]
      constructor
      · intro h; exact absurd h.2 k4No_not_mem
      · intro hvc
        obtain ⟨hk_le, _⟩ := mem_VertexCover_iff_exists_card_le.mp hvc
        rw [← Graph.length_distinctVertices, h0] at hk_le; omega
  · by_cases hlt : x.graph.distinctVertices.length < x.k
    · rw [toCubicVertexCover_of_gt h0 hlt]
      constructor
      · intro h; exact absurd h.2 k4No_not_mem
      · intro hvc
        obtain ⟨hk_le, _⟩ := mem_VertexCover_iff_exists_card_le.mp hvc
        rw [← Graph.length_distinctVertices] at hk_le; omega
    · have hk_le : x.k ≤ x.graph.distinctVertices.length := by omega
      have hspec := (completeToCubic_spec (subcubicGraph_vertices_nodup x.graph)
        (fun _ hw => subcubicGraph_vertices_lt hw) (fun _ hw => subcubicDeg_le_three hw)
        (subcubicGraph_edges_mem x.graph) (subcubicGraph_budget_le_card hk_le)).2
      constructor
      · intro h
        rw [toCubicVertexCover_of_le h0 hk_le] at h
        exact (subcubicGraph_vc_iff hk_le).mpr (hspec.mpr h.2)
      · intro hvc
        refine ⟨hcub, ?_⟩
        rw [toCubicVertexCover_of_le h0 hk_le]
        exact hspec.mp ((subcubicGraph_vc_iff hk_le).mp hvc)


private theorem computableInPolyTime_subcubicDeg :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => subcubicDeg p.1 p.2)
      (encPair encGraph encNat) encUnary := by
  let E := encPair encGraph encNat
  have hG : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1) E encGraph :=
    ComputableInPolyTime.fst _ _
  have hw : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.2) E encNat :=
    ComputableInPolyTime.snd _ _
  have hvs := encGraph_vertices_polyTime hG
  have hfilt := ComputableInPolyTime.filterWithInput
    (test := fun (p : Cslib.Complexity.Graph × ℕ) (z : ℕ) => p.1.adjBool p.2 z)
    hvs
    (Graph.computableInPolyTime_adjBool_comp
      (hG.comp (ComputableInPolyTime.fst E encNat))
      (hw.comp (ComputableInPolyTime.fst E encNat))
      (ComputableInPolyTime.snd E encNat))
  exact poly_congr_cvc ((ComputableInPolyTime.length_list encNat).comp hfilt) fun _ => rfl

private theorem computableInPolyTime_completeToCubic :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => completeToCubic p.1 p.2)
      (encPair encGraph encNat) encGraph := by
  let E := encPair encGraph encNat
  have hG : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1) E encGraph :=
    ComputableInPolyTime.fst _ _
  have hB : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.2) E encNat :=
    ComputableInPolyTime.snd _ _
  have hvs := encGraph_vertices_polyTime hG
  have hes := encGraph_edges_polyTime hG
  have hnewV : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ =>
        p.1.vertices.flatMap fun w =>
          (List.range (3 - subcubicDeg p.1 w)).flatMap fun c =>
            (List.range 5).map fun q => p.2 + 5 * (3 * w + c) + q)
      E (encList encNat) := by
    have hinner1 : ComputableInPolyTime
        (fun r : (Cslib.Complexity.Graph × ℕ) × ℕ =>
          (List.range (3 - subcubicDeg r.1.1 r.2)).flatMap fun c =>
            (List.range 5).map fun q => r.1.2 + 5 * (3 * r.2 + c) + q)
        (encPair E encNat) (encList encNat) := by
      let E2 := encPair E encNat
      have hrc : ComputableInPolyTime
          (fun r : (Cslib.Complexity.Graph × ℕ) × ℕ => List.range (3 - subcubicDeg r.1.1 r.2))
          E2 (encList encUnary) :=
        ComputableInPolyTime.range.comp
          (ComputableInPolyTime.unary_sub' (ComputableInPolyTime.const 3)
            (computableInPolyTime_subcubicDeg.comp
              ((hG.comp (ComputableInPolyTime.fst E encNat)).prod
                (ComputableInPolyTime.snd E encNat))))
      have hinner2 : ComputableInPolyTime
          (fun s : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ =>
            (List.range 5).map fun q => s.1.1.2 + 5 * (3 * s.1.2 + s.2) + q)
          (encPair E2 encUnary) (encList encNat) := by
        let E3 := encPair E2 encUnary
        have hmap : ComputableInPolyTime
            (fun t : (((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ) × ℕ =>
              t.1.1.1.2 + 5 * (3 * t.1.1.2 + t.1.2) + t.2)
            (encPair E3 encUnary) encNat := by
          let E4 := encPair E3 encUnary
          have hB4 := hB.comp ((ComputableInPolyTime.fst E encNat).comp
            ((ComputableInPolyTime.fst E2 encUnary).comp (ComputableInPolyTime.fst E3 encUnary)))
          have hw4 := (ComputableInPolyTime.snd E encNat).comp
            ((ComputableInPolyTime.fst E2 encUnary).comp (ComputableInPolyTime.fst E3 encUnary))
          have hc4 := ComputableInPolyTime.unary_to_binary.comp
            ((ComputableInPolyTime.snd E2 encUnary).comp (ComputableInPolyTime.fst E3 encUnary))
          have hq4 := ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.snd E3 encUnary)
          exact ComputableInPolyTime.binary_add'
            (ComputableInPolyTime.binary_add' hB4
              (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 5)
                (ComputableInPolyTime.binary_add'
                  (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3) hw4) hc4)))
            hq4
        exact ComputableInPolyTime.mapWith hmap ComputableInPolyTime.id'
          (ComputableInPolyTime.const (List.range 5))
      exact ComputableInPolyTime.flatMapWith hinner2 ComputableInPolyTime.id' hrc
    exact ComputableInPolyTime.flatMapWith hinner1 ComputableInPolyTime.id' hvs
  have hnewE : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ =>
        p.1.vertices.flatMap fun w =>
          (List.range (3 - subcubicDeg p.1 w)).flatMap fun c =>
            let q := p.2 + 5 * (3 * w + c)
            [(w, q), (q, q + 1), (q, q + 2), (q + 1, q + 3), (q + 1, q + 4),
             (q + 2, q + 3), (q + 2, q + 4), (q + 3, q + 4)])
      E (encList (encPair encNat encNat)) := by
    have hinner1 : ComputableInPolyTime
        (fun r : (Cslib.Complexity.Graph × ℕ) × ℕ =>
          (List.range (3 - subcubicDeg r.1.1 r.2)).flatMap fun c =>
            let q := r.1.2 + 5 * (3 * r.2 + c)
            [(r.2, q), (q, q + 1), (q, q + 2), (q + 1, q + 3), (q + 1, q + 4),
             (q + 2, q + 3), (q + 2, q + 4), (q + 3, q + 4)])
        (encPair E encNat) (encList (encPair encNat encNat)) := by
      let E2 := encPair E encNat
      have hrc : ComputableInPolyTime
          (fun r : (Cslib.Complexity.Graph × ℕ) × ℕ => List.range (3 - subcubicDeg r.1.1 r.2))
          E2 (encList encUnary) :=
        ComputableInPolyTime.range.comp
          (ComputableInPolyTime.unary_sub' (ComputableInPolyTime.const 3)
            (computableInPolyTime_subcubicDeg.comp
              ((hG.comp (ComputableInPolyTime.fst E encNat)).prod
                (ComputableInPolyTime.snd E encNat))))
      have h8 : ComputableInPolyTime
          (fun s : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ =>
            let q := s.1.1.2 + 5 * (3 * s.1.2 + s.2)
            [(s.1.2, q), (q, q + 1), (q, q + 2), (q + 1, q + 3), (q + 1, q + 4),
             (q + 2, q + 3), (q + 2, q + 4), (q + 3, q + 4)])
          (encPair E2 encUnary) (encList (encPair encNat encNat)) := by
        let E3 := encPair E2 encUnary
        have hB3 := hB.comp ((ComputableInPolyTime.fst E encNat).comp
          (ComputableInPolyTime.fst E2 encUnary))
        have hw3 := (ComputableInPolyTime.snd E encNat).comp
          (ComputableInPolyTime.fst E2 encUnary)
        have hc3 := ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.snd E2 encUnary)
        have hq0 := ComputableInPolyTime.binary_add' hB3
          (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 5)
            (ComputableInPolyTime.binary_add'
              (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3) hw3) hc3))
        have hq1 := ComputableInPolyTime.binary_add' hq0 (ComputableInPolyTime.const 1)
        have hq2 := ComputableInPolyTime.binary_add' hq0 (ComputableInPolyTime.const 2)
        have hq3 := ComputableInPolyTime.binary_add' hq0 (ComputableInPolyTime.const 3)
        have hq4 := ComputableInPolyTime.binary_add' hq0 (ComputableInPolyTime.const 4)
        exact ComputableInPolyTime.cons' (hw3.prod hq0)
          (ComputableInPolyTime.cons' (hq0.prod hq1)
            (ComputableInPolyTime.cons' (hq0.prod hq2)
              (ComputableInPolyTime.cons' (hq1.prod hq3)
                (ComputableInPolyTime.cons' (hq1.prod hq4)
                  (ComputableInPolyTime.cons' (hq2.prod hq3)
                    (ComputableInPolyTime.cons' (hq2.prod hq4)
                      (ComputableInPolyTime.cons' (hq3.prod hq4)
                        (ComputableInPolyTime.const []))))))))
      exact ComputableInPolyTime.flatMapWith h8 ComputableInPolyTime.id' hrc
    exact ComputableInPolyTime.flatMapWith hinner1 ComputableInPolyTime.id' hvs
  exact poly_congr_cvc (encGraph_mk_polyTime
    (ComputableInPolyTime.listAppend' hvs hnewV)
    (ComputableInPolyTime.listAppend' hes hnewE)) fun _ => rfl

private theorem computableInPolyTime_cubicGadgetCount :
    ComputableInPolyTime cubicGadgetCount encGraph encUnary := by
  have hvs := encGraph_vertices_polyTime (ComputableInPolyTime.id' (encIn := encGraph))
  have hmap := ComputableInPolyTime.mapWith
    (f := fun p : Cslib.Complexity.Graph × ℕ => 3 - subcubicDeg p.1 p.2)
    (ComputableInPolyTime.unary_sub' (ComputableInPolyTime.const 3)
      computableInPolyTime_subcubicDeg)
    ComputableInPolyTime.id' hvs
  exact poly_congr_cvc (computableInPolyTime_listSum_unary.comp hmap) fun _ => rfl

/-- **Polynomial-time certificate for `toCubicVertexCover`**. -/
@[fun_prop]
theorem computableInPolyTime_toCubicVertexCover :
    ComputableInPolyTime toCubicVertexCover encVertexCoverInstance encVertexCoverInstance := by
  have hG := encVertexCoverInstance_graph_polyTime .id'
  have hk := encVertexCoverInstance_k_polyTime .id'
  have hn_u : ComputableInPolyTime
      (fun x : VertexCoverInstance => x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hn_b := ComputableInPolyTime.unary_to_binary.comp hn_u
  have hG1 : ComputableInPolyTime
      (fun x : VertexCoverInstance => subcubicGraph x.graph)
      encVertexCoverInstance encGraph :=
    poly_congr_cvc (computableInPolyTime_subcubicGraph.comp hG)
      fun _ => by dsimp only [Function.comp_def]
  have hB : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        2 * x.graph.distinctVertices.length * x.graph.distinctVertices.length)
      encVertexCoverInstance encNat :=
    ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hn_b) hn_b
  have hG2 : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        completeToCubic (subcubicGraph x.graph)
          (2 * x.graph.distinctVertices.length * x.graph.distinctVertices.length))
      encVertexCoverInstance encGraph :=
    poly_congr_cvc (computableInPolyTime_completeToCubic.comp (hG1.prod hB))
      fun _ => by dsimp only [Function.comp_def]
  have hk2 : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        x.k + subcubicDelta x.graph + 3 * cubicGadgetCount (subcubicGraph x.graph))
      encVertexCoverInstance encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add' hk
        (poly_congr_cvc
          (ComputableInPolyTime.unary_to_binary.comp (computableInPolyTime_subcubicDelta.comp hG))
          fun _ => by dsimp only [Function.comp_def]))
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3)
        (poly_congr_cvc
          (ComputableInPolyTime.unary_to_binary.comp
            (computableInPolyTime_cubicGadgetCount.comp hG1))
          fun _ => by dsimp only [Function.comp_def]))
  have hmain := encVertexCoverInstance_mk_polyTime hG2 hk2
  have hbr0 : ComputableInPolyTime
      (fun x : VertexCoverInstance => if decide (x.k = 0) then k4Yes else k4No)
      encVertexCoverInstance encVertexCoverInstance :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.decide_eq' hk (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const k4Yes) (ComputableInPolyTime.const k4No)
  have hbr1 : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        if decide (x.graph.distinctVertices.length < x.k) then k4No
        else ⟨completeToCubic (subcubicGraph x.graph)
            (2 * x.graph.distinctVertices.length * x.graph.distinctVertices.length),
          x.k + subcubicDelta x.graph + 3 * cubicGadgetCount (subcubicGraph x.graph)⟩)
      encVertexCoverInstance encVertexCoverInstance :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.binary_lt' hn_b hk)
      (ComputableInPolyTime.const k4No) hmain
  have hall := ComputableInPolyTime.ite'
    (ComputableInPolyTime.decide_eq' hn_b (ComputableInPolyTime.const 0)) hbr0 hbr1
  exact poly_congr_cvc hall fun x => by
    dsimp only [Function.comp_def]
    by_cases h0 : x.graph.distinctVertices.length = 0
    · rw [toCubicVertexCover_of_empty h0]; by_cases h0k : x.k = 0 <;> simp [h0, h0k]
    · by_cases hlt : x.graph.distinctVertices.length < x.k
      · rw [toCubicVertexCover_of_gt h0 hlt]; simp [h0, hlt]
      · rw [toCubicVertexCover_of_le h0 (by omega)]; simp [h0, hlt]

/-- `VertexCover` reduces in polynomial time to `CubicVertexCover`. -/
theorem polyTimeReducible_VertexCover_CubicVertexCover :
    PolyTimeReducible encVertexCoverInstance encVertexCoverInstance
      VertexCover CubicVertexCover :=
  ⟨toCubicVertexCover, computableInPolyTime_toCubicVertexCover, fun x =>
    (toCubicVertexCover_mem_iff x).symm⟩

/-- **NP-hardness of Vertex Cover on cubic graphs** ([GareyJohnsonStockmeyer1976]). -/
theorem CubicVertexCover_npHard : NPHard encVertexCoverInstance CubicVertexCover :=
  VertexCover_npComplete.2.trans polyTimeReducible_VertexCover_CubicVertexCover

/-- **NP-completeness of Vertex Cover on cubic graphs** ([GareyJohnsonStockmeyer1976]). -/
theorem CubicVertexCover_npComplete : NPComplete encVertexCoverInstance CubicVertexCover :=
  ⟨CubicVertexCover_mem_NP, CubicVertexCover_npHard⟩

end Papers.arxiv_2110_02555
