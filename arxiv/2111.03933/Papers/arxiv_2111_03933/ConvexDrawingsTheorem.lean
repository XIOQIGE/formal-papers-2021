module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Cranston, Jiaxi Nie, Jacques
   Verstraëte, Alexandra Wesolek, "On Asymptotic Packing of Geometric Graphs", arXiv:2111.03933,
   https://arxiv.org/abs/2111.03933. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03933.ThreeArmDrawing

/-!
# Theorem 3: Geometric Nonpackability of Plane Convex Drawings `P*(G)`

Formalizes Theorem 3 (``) from Section 1.1 and Section 3
(``) of Cranston, Nie, Verstraëte, and Wesolek (*On Asymptotic Packing of
Geometric Graphs*, `arXiv:2111.03933`) under standard Lean axioms, building on the three-arm
configuration `threeArmPos` and crossing bounds in `ThreeArmDrawing.lean`:

- **Theorem 3 (`convex_geometric_graphs_packable_iff`)**: For any Hamiltonian graph `G` on `k ≥ 3`
  vertices, `P*(G)` is geometric-packable if and only if `G` is isomorphic to `C_3`.

## Source correspondence

- Section 1.1 (``) and Section 3 (``) of
  `On_Asymptotic_Packing_of_Geometric_Graphs.tex`
  (`arXiv:2111.03933`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_03933

open Set Filter Topology
open scoped Real InnerProductSpace EuclideanSpace

/-! ### Theorem 3 (`thm:ConvexGeometricGraphs`) -/

section TheoremTwo

private lemma exists_candidate_of_isGeometricPackable_planeConvexDrawings {k e : ℕ}
    (hk : 3 ≤ k) {G : SimpleGraph (Fin k)}
    (hham : ∃ σ : Fin k ≃ Fin k, convexCycle k ≤ G.comap σ)
    (hpack : IsGeometricPackable (planeConvexDrawings G) e) :
    Nonempty (G ≃g convexCycle 3) ∨
    Nonempty (G ≃g convexCycle 4) ∨
    Nonempty (G ≃g theta1) ∨
    Nonempty (G ≃g theta2) ∨
    Nonempty (G ≃g theta3) ∨
    Nonempty (G ≃g theta4) := by
  let H : ∀ n : ℕ, GeometricGraph n :=
    fun n ↦ GeometricGraph.complete (parabolicPos n) (inGeneralPosition_parabolicPos n)
  obtain ⟨he_conv, he_pos, hlim⟩ := hpack H (fun _ ↦ rfl)
  have hconv_ne : (planeConvexDrawings G).Nonempty := by
    by_contra hnot
    rw [Set.not_nonempty_iff_eq_empty] at hnot
    have hzero : ∀ n : ℕ, geometricPackingNum (H n) (planeConvexDrawings G) = 0 := by
      intro n
      apply Nat.eq_zero_of_le_zero
      apply csSup_le ⟨0, isGeometricPackingSize_zero _ _⟩
      rintro s ⟨c, hmem, _⟩
      by_contra hs0
      obtain ⟨D, hD, _⟩ := hmem ⟨0, by omega⟩
      rw [hnot] at hD
      exact hD
    exact not_asymptoticallyPackedBy_of_le_const (c := 0) (by norm_num)
      (eventually_atTop.mpr ⟨0, fun m _ ↦ by rw [hzero m]; simp⟩)
      (hpack H (fun _ ↦ rfl))
  obtain ⟨D₀, hD₀⟩ := hconv_ne
  have hplane_ne : (planeDrawings G).Nonempty :=
    ⟨D₀, planeConvexDrawings_subset_planeDrawings G hD₀⟩
  have he_plane : ∀ D ∈ planeDrawings G, D.edgeCount = e := fun D hD ↦ by
    rw [edgeCount_eq_edgeCount_of_mem_planeDrawings hD
      (planeConvexDrawings_subset_planeDrawings G hD₀)]
    exact he_conv D₀ hD₀
  have hpack_plane : IsGeometricPackable (planeDrawings G) e := by
    intro F hF
    refine ⟨he_plane, he_pos, ?_⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hpack F hF).2.2 tendsto_const_nhds
        (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
        (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
      · have hpos : (0 : ℝ) < ((F n).edgeCount : ℝ) := by
          rw [(F n).edgeCount_eq_choose_two_of_graph_eq_top (hF n)]
          exact_mod_cast Nat.choose_pos hn
        refine div_le_div_of_nonneg_right ?_ hpos.le
        have hnum_le : geometricPackingNum (F n) (planeConvexDrawings G) ≤
            geometricPackingNum (F n) (planeDrawings G) := by
          apply csSup_le ⟨0, isGeometricPackingSize_zero _ _⟩
          rintro s ⟨c, hmem, hdisj⟩
          exact le_csSup (bddAbove_isGeometricPackingSize (F n)
            fun D hD ↦ (he_plane D hD) ▸ he_pos)
            ⟨c, fun i ↦ by
              obtain ⟨D, hD, hcong⟩ := hmem i
              exact ⟨D, planeConvexDrawings_subset_planeDrawings G hD, hcong⟩, hdisj⟩
        exact_mod_cast Nat.mul_le_mul_right e hnum_le
      · have hpos : (0 : ℝ) < ((F n).edgeCount : ℝ) := by
          rw [(F n).edgeCount_eq_choose_two_of_graph_eq_top (hF n)]
          exact_mod_cast Nat.choose_pos hn
        refine div_le_one_of_le₀ ?_ hpos.le
        rw [(F n).edgeCount_eq_choose_two_of_graph_eq_top (hF n)]
        have hle_top : geometricPackingNum (F n) (planeDrawings G) * e ≤ (F n).edgeCount := by
          apply Nat.mul_le_of_le_div
          apply csSup_le ⟨0, isGeometricPackingSize_zero _ _⟩
          rintro s ⟨c, hmem, hdisj⟩
          classical
          have hsub : Finset.univ.biUnion (fun i : Fin s ↦ (c i).edgeFinset) ⊆
              (F n).graph.edgeFinset := by
            intro edge hedge
            rcases Finset.mem_biUnion.mp hedge with ⟨i, _, hi⟩
            exact (c i).edgeFinset_subset hi
          have hcard_i : ∀ i : Fin s, (c i).edgeFinset.card = e := by
            intro i
            obtain ⟨D, hD, hcong⟩ := hmem i
            rw [(c i).card_edgeFinset, hcong.edgeCount_eq,
              edgeCount_eq_edgeCount_of_mem_planeDrawings hD
                (planeConvexDrawings_subset_planeDrawings G hD₀), he_conv D₀ hD₀]
          have hsum : s * e ≤ (F n).edgeCount := by
            calc s * e = ∑ _i : Fin s, e := by simp
              _ = ∑ i : Fin s, (c i).edgeFinset.card := by simp [hcard_i]
              _ = (Finset.univ.biUnion (fun i : Fin s ↦ (c i).edgeFinset)).card :=
                  (Finset.card_biUnion (fun i _ j _ hij ↦ hdisj hij)).symm
              _ ≤ (F n).graph.edgeFinset.card := Finset.card_le_card hsub
              _ = (F n).edgeCount := ((F n).edgeCount_eq_card_edgeFinset).symm
          exact Nat.le_div_iff_mul_le he_pos |>.mpr hsum
        rw [← (F n).edgeCount_eq_choose_two_of_graph_eq_top (hF n)]
        exact_mod_cast hle_top
  exact geometric_graphs_packable_classification hk hplane_ne hham hpack_plane

private lemma c4_two_coloring_intra_count {a b : Fin 3} (hab : a ≠ b)
    (c0 c1 c2 c3 : Fin 3)
    (hc0 : c0 = a ∨ c0 = b) (hc1 : c1 = a ∨ c1 = b)
    (hc2 : c2 = a ∨ c2 = b) (hc3 : c3 = a ∨ c3 = b)
    (h_le1 : (if c0 = c1 then 1 else 0) + (if c1 = c2 then 1 else 0) +
      (if c2 = c3 then 1 else 0) + (if c3 = c0 then 1 else 0) ≤ 1) :
    c0 ≠ c1 ∧ c1 ≠ c2 ∧ c2 ≠ c3 ∧ c3 ≠ c0 := by
  rcases hc0 with rfl | rfl <;> rcases hc1 with h1 | h1 <;>
  rcases hc2 with h2 | h2 <;> rcases hc3 with h3 | h3 <;>
  simp only [h1, h2, h3, ↓reduceIte, hab, hab.symm] at h_le1 ⊢ <;> omega

private lemma sym2_mk_out {α : Type*} (e : Sym2 α) : s(e.out.1, e.out.2) = e :=
  Quot.out_eq e

private lemma sym2_out_fst_mem {α : Type*} (e : Sym2 α) : e.out.1 ∈ e := by
  have h : e.out.1 ∈ s(e.out.1, e.out.2) := Sym2.mem_mk_left _ _
  rwa [sym2_mk_out] at h

private lemma sym2_out_snd_mem {α : Type*} (e : Sym2 α) : e.out.2 ∈ e := by
  have h : e.out.2 ∈ s(e.out.1, e.out.2) := Sym2.mem_mk_right _ _
  rwa [sym2_mk_out] at h

/-- **Theorem 3 (`thm:ConvexGeometricGraphs`)**: If `G` is a Hamiltonian graph on `k ≥ 3`
vertices, then `P*(G)` is geometric-packable if and only if `G` is isomorphic to `C_3`. -/
theorem convex_geometric_graphs_packable_iff {k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin k))
    (hham : ∃ σ : Fin k ≃ Fin k, convexCycle k ≤ G.comap σ) :
    (∃ e : ℕ, IsGeometricPackable (planeConvexDrawings G) e) ↔ Nonempty (G ≃g convexCycle 3) := by
  classical
  constructor
  · rintro ⟨e, hpack⟩
    rcases exists_candidate_of_isGeometricPackable_planeConvexDrawings hk hham hpack with
      h3 | hcand
    · exact h3
    · exfalso
      have hprop : 4 ≤ k ∧ 4 ≤ e ∧ 3 * e ≤ 8 * (if e = 4 then 2 else e - (k - 1)) ∧
          2 ≤ (if e = 4 then 2 else e - (k - 1)) ∧
          (e = 4 → Nonempty (G ≃g convexCycle 4)) := by
        rcases hcand with ⟨⟨iso⟩⟩ | ⟨⟨iso⟩⟩ | ⟨⟨iso⟩⟩ | ⟨⟨iso⟩⟩ | ⟨⟨iso⟩⟩
        · have hk4 : k = 4 := by simpa using Fintype.card_congr iso.toEquiv
          subst hk4
          have he4 : e = 4 := by
            let D4 : GeometricGraph 4 :=
              ⟨parabolicPos 4, inGeneralPosition_parabolicPos 4, convexCycle 4⟩
            have hc4 := cgg_mem_planeConvexDrawings_of_isPlaneCGG (isPlaneCGG_convexCycle 4)
            have hmem4 : D4 ∈ planeConvexDrawings G := ⟨hc4.1, hc4.2.1, ⟨iso.symm⟩⟩
            have he := (hpack (fun n ↦ GeometricGraph.complete (parabolicPos n)
              (inGeneralPosition_parabolicPos n)) (fun _ ↦ rfl)).1 D4 hmem4
            have hc4_e : D4.edgeCount = 4 := by
              rw [D4.edgeCount_eq_card_edgeFinset]
              exact cggEdgeCount_convexCycle (by omega)
            exact he.symm.trans hc4_e
          subst he4
          refine ⟨by omega, by omega, by decide, by decide, fun _ ↦ ⟨iso⟩⟩
        · have hk4 : k = 4 := by simpa using Fintype.card_congr iso.toEquiv
          subst hk4
          have he5 : e = 5 := by
            let D4 : GeometricGraph 4 :=
              ⟨parabolicPos 4, inGeneralPosition_parabolicPos 4, theta1⟩
            have hth1 := cgg_mem_planeConvexDrawings_of_isPlaneCGG isPlaneCGG_theta1
            have hmem4 : D4 ∈ planeConvexDrawings G := ⟨hth1.1, hth1.2.1, ⟨iso.symm⟩⟩
            have he := (hpack (fun n ↦ GeometricGraph.complete (parabolicPos n)
              (inGeneralPosition_parabolicPos n)) (fun _ ↦ rfl)).1 D4 hmem4
            have hth1_e : D4.edgeCount = 5 := by
              rw [D4.edgeCount_eq_card_edgeFinset]
              exact cggEdgeCount_theta1
            exact he.symm.trans hth1_e
          subst he5
          refine ⟨by omega, by omega, by decide, by decide, fun h ↦ by omega⟩
        · have hk5 : k = 5 := by simpa using Fintype.card_congr iso.toEquiv
          subst hk5
          have he7 : e = 7 := by
            let D5 : GeometricGraph 5 :=
              ⟨parabolicPos 5, inGeneralPosition_parabolicPos 5, theta2⟩
            have hth2 := cgg_mem_planeConvexDrawings_of_isPlaneCGG isPlaneCGG_theta2
            have hmem5 : D5 ∈ planeConvexDrawings G := ⟨hth2.1, hth2.2.1, ⟨iso.symm⟩⟩
            have he := (hpack (fun n ↦ GeometricGraph.complete (parabolicPos n)
              (inGeneralPosition_parabolicPos n)) (fun _ ↦ rfl)).1 D5 hmem5
            have hth2_e : D5.edgeCount = 7 := by
              rw [D5.edgeCount_eq_card_edgeFinset]
              exact cggEdgeCount_theta2
            exact he.symm.trans hth2_e
          subst he7
          refine ⟨by omega, by omega, by decide, by decide, fun h ↦ by omega⟩
        · have hk6 : k = 6 := by simpa using Fintype.card_congr iso.toEquiv
          subst hk6
          have he9 : e = 9 := by
            let D6 : GeometricGraph 6 :=
              ⟨parabolicPos 6, inGeneralPosition_parabolicPos 6, theta3⟩
            have hth3 := cgg_mem_planeConvexDrawings_of_isPlaneCGG isPlaneCGG_theta3
            have hmem6 : D6 ∈ planeConvexDrawings G := ⟨hth3.1, hth3.2.1, ⟨iso.symm⟩⟩
            have he := (hpack (fun n ↦ GeometricGraph.complete (parabolicPos n)
              (inGeneralPosition_parabolicPos n)) (fun _ ↦ rfl)).1 D6 hmem6
            have hth3_e : D6.edgeCount = 9 := by
              rw [D6.edgeCount_eq_card_edgeFinset]
              exact cggEdgeCount_theta3
            exact he.symm.trans hth3_e
          subst he9
          refine ⟨by omega, by omega, by decide, by decide, fun h ↦ by omega⟩
        · have hk6 : k = 6 := by simpa using Fintype.card_congr iso.toEquiv
          subst hk6
          have he9 : e = 9 := by
            let D6 : GeometricGraph 6 :=
              ⟨parabolicPos 6, inGeneralPosition_parabolicPos 6, theta4⟩
            have hth4 := cgg_mem_planeConvexDrawings_of_isPlaneCGG isPlaneCGG_theta4
            have hmem6 : D6 ∈ planeConvexDrawings G := ⟨hth4.1, hth4.2.1, ⟨iso.symm⟩⟩
            have he := (hpack (fun n ↦ GeometricGraph.complete (parabolicPos n)
              (inGeneralPosition_parabolicPos n)) (fun _ ↦ rfl)).1 D6 hmem6
            have hth4_e : D6.edgeCount = 9 := by
              rw [D6.edgeCount_eq_card_edgeFinset]
              exact cggEdgeCount_theta4
            exact he.symm.trans hth4_e
          subst he9
          refine ⟨by omega, by omega, by decide, by decide, fun h ↦ by omega⟩
      obtain ⟨hk4, he4_ge, hratio_nat, hmin_ge2, hc4_iso⟩ := hprop
      obtain ⟨he_conv, he_pos, _⟩ := hpack (fun n ↦ GeometricGraph.complete (parabolicPos n)
        (inGeneralPosition_parabolicPos n)) (fun _ ↦ rfl)
      set minIntra := if e = 4 then 2 else e - (k - 1)
      let H_arm : ∀ m : ℕ, GeometricGraph (3 * (m + 1)) :=
        fun m ↦ GeometricGraph.complete (threeArmPos (m + 1))
          (inGeneralPosition_threeArmPos (m + 1))
      have hbound : ∀ m : ℕ, 1 ≤ m →
          ((geometricPackingNum (H_arm m) (planeConvexDrawings G) * e : ℕ) : ℝ) /
            ((H_arm m).edgeCount : ℝ) ≤ 8 / 9 := by
        intro m hm1
        have hnum_le : geometricPackingNum (H_arm m) (planeConvexDrawings G) * e ≤
            8 * (m + 1).choose 2 := by
          have hs_le : ∀ s : ℕ,
              IsGeometricPackingSize (H_arm m) (planeConvexDrawings G) s →
              s * e ≤ 8 * (m + 1).choose 2 := by
            rintro s ⟨c, hmem, hdisj⟩
            let isIntra : Sym2 (Fin (3 * (m + 1))) → Prop :=
              Sym2.lift ⟨fun x y ↦ armIdx x = armIdx y, fun _ _ ↦ propext eq_comm⟩
            let isInter : Sym2 (Fin (3 * (m + 1))) → Prop :=
              Sym2.lift ⟨fun x y ↦ armIdx x ≠ armIdx y, fun _ _ ↦ propext ne_comm⟩
            let intraOf : Fin s → Finset (Sym2 (Fin (3 * (m + 1)))) :=
              fun i ↦ (c i).edgeFinset.filter isIntra
            have hintra_ge : ∀ i : Fin s, minIntra ≤ (intraOf i).card := by
              intro i
              obtain ⟨D, hD, hcong⟩ := hmem i
              have hS_plane : (c i).toGeometricGraph.IsPlane := hcong.isPlane_iff.mpr hD.1
              have hS_conv : InStrictlyConvexPosition (c i).toGeometricGraph.pos :=
                hcong.inStrictlyConvexPosition_iff.mpr hD.2.1
              have he_ci : (c i).edgeFinset.card = e := by
                rw [(c i).card_edgeFinset, hcong.edgeCount_eq, he_conv D hD]
              have hnot_all3 : ¬ (∀ a : Fin 3, ∃ v : Fin k, armIdx ((c i).emb v) = a) := by
                intro hall3
                obtain ⟨v0, hv0⟩ := hall3 0
                obtain ⟨v1, hv1⟩ := hall3 1
                obtain ⟨v2, hv2⟩ := hall3 2
                have hv01 : v0 ≠ v1 := fun h ↦ by rw [h, hv1] at hv0; exact absurd hv0 (by decide)
                have hv02 : v0 ≠ v2 := fun h ↦ by rw [h, hv2] at hv0; exact absurd hv0 (by decide)
                have hv12 : v1 ≠ v2 := fun h ↦ by rw [h, hv2] at hv1; exact absurd hv1 (by decide)
                have hdiff_ne : (Finset.univ \ ({v0, v1, v2} : Finset (Fin k))).Nonempty := by
                  rw [← Finset.card_pos, Finset.card_sdiff]
                  have hsub3 : ({v0, v1, v2} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
                  rw [Finset.inter_eq_left.mpr hsub3, Finset.card_univ, Fintype.card_fin]
                  have hcard3 : ({v0, v1, v2} : Finset (Fin k)).card ≤ 3 :=
                    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
                      ((Finset.card_insert_le _ _).trans (by simp)))
                  omega
                obtain ⟨v3, hv3⟩ := hdiff_ne
                simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                  Finset.mem_singleton, true_and, not_or] at hv3
                let vs : Fin 4 → Fin k := ![v0, v1, v2, v3]
                have hvs_inj : Function.Injective vs := by
                  intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all [vs]
                let f4 : Fin 4 → Fin (3 * (m + 1)) := fun j ↦ (c i).emb (vs j)
                have hf4_inj : Function.Injective f4 := (c i).emb.injective.comp hvs_inj
                have hf4_3 : ∀ a : Fin 3, ∃ j : Fin 4, armIdx (f4 j) = a := fun a ↦ by
                  fin_cases a
                  · exact ⟨0, by simp [f4, vs, hv0]⟩
                  · exact ⟨1, by simp [f4, vs, hv1]⟩
                  · exact ⟨2, by simp [f4, vs, hv2]⟩
                have hvec_eq : (threeArmPos (m + 1) ∘ f4) =
                    (c i).toGeometricGraph.pos ∘ vs := rfl
                exact not_inStrictlyConvexPosition_of_three_arms hf4_inj hf4_3
                  (hvec_eq ▸ hS_conv.comp_injective hvs_inj)
              push Not at hnot_all3
              obtain ⟨a_miss, ha_miss⟩ := hnot_all3
              let a : Fin 3 := a_miss + 1
              let b : Fin 3 := a_miss + 2
              have hab_ne : a ≠ b := by fin_cases a_miss <;> decide
              have h2arms : ∀ v : Fin k, armIdx ((c i).emb v) = a ∨ armIdx ((c i).emb v) = b := by
                intro v
                have hne := ha_miss v
                generalize armIdx ((c i).emb v) = armv at hne ⊢
                fin_cases a_miss <;> fin_cases armv <;> simp_all [a, b]
              let interOf := (c i).edgeFinset.filter isInter
              have hpart : (intraOf i).card + interOf.card = e := by
                have h1 := Finset.card_filter_add_card_filter_not
                  (s := (c i).edgeFinset) isIntra
                have hneg : (c i).edgeFinset.filter (fun x ↦ ¬ isIntra x) = interOf := by
                  ext edge
                  induction edge using Sym2.ind with
                  | _ x y => simp [isIntra, isInter, interOf]
                rw [hneg, he_ci] at h1
                exact h1
              have hinter_le : interOf.card ≤ k - 1 := by
                let toPair : Sym2 (Fin (3 * (m + 1))) → ℕ × ℕ := fun edge ↦
                  if armIdx edge.out.1 = a then (armRank edge.out.1, armRank edge.out.2)
                  else (armRank edge.out.2, armRank edge.out.1)
                have hedge_arms : ∀ edge ∈ interOf,
                    (armIdx edge.out.1 = a ∧ armIdx edge.out.2 = b) ∨
                    (armIdx edge.out.1 = b ∧ armIdx edge.out.2 = a) := by
                  intro edge hedge
                  simp only [interOf, Finset.mem_filter, GeometricSubgraph.edgeFinset_def,
                    Finset.mem_image] at hedge
                  rcases hedge with ⟨⟨e', _, he'_eq⟩, hinter⟩
                  have hout : s(edge.out.1, edge.out.2) = edge := sym2_mk_out edge
                  have hinter' : armIdx edge.out.1 ≠ armIdx edge.out.2 := by
                    rw [← hout] at hinter; exact hinter
                  have hmem_emb : ∀ z, z ∈ edge → ∃ v : Fin k, (c i).emb v = z := by
                    intro z hz
                    rw [← he'_eq] at hz
                    induction e' using Sym2.ind with
                    | _ u v =>
                      simp only [Sym2.map_mk, Sym2.mem_iff] at hz
                      rcases hz with rfl | rfl
                      · exact ⟨u, rfl⟩
                      · exact ⟨v, rfl⟩
                  obtain ⟨v1, hv1⟩ := hmem_emb edge.out.1 (sym2_out_fst_mem edge)
                  obtain ⟨v2, hv2⟩ := hmem_emb edge.out.2 (sym2_out_snd_mem edge)
                  have h1 := hv1 ▸ h2arms v1
                  have h2 := hv2 ▸ h2arms v2
                  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
                  · exact absurd (h1.trans h2.symm) hinter'
                  · exact Or.inl ⟨h1, h2⟩
                  · exact Or.inr ⟨h1, h2⟩
                  · exact absurd (h1.trans h2.symm) hinter'
                have hinj_pair : Set.InjOn toPair interOf := by
                  intro e1 he1 e2 he2 hpeq
                  dsimp [toPair] at hpeq
                  rcases hedge_arms e1 he1 with ⟨h1a, h1b⟩ | ⟨h1b, h1a⟩ <;>
                  rcases hedge_arms e2 he2 with ⟨h2a, h2b⟩ | ⟨h2b, h2a⟩ <;>
                  simp only [h1a, h1b, h2a, h2b, hab_ne.symm, ↓reduceIte,
                    Prod.mk.injEq] at hpeq
                  · rw [← sym2_mk_out e1, ← sym2_mk_out e2,
                      armIdx_armRank_inj (h1a.trans h2a.symm) hpeq.1,
                      armIdx_armRank_inj (h1b.trans h2b.symm) hpeq.2]
                  · rw [← sym2_mk_out e1, ← sym2_mk_out e2, Sym2.eq_swap,
                      armIdx_armRank_inj (h1a.trans h2a.symm) hpeq.1,
                      armIdx_armRank_inj (h1b.trans h2b.symm) hpeq.2]
                  · rw [← sym2_mk_out e1, ← sym2_mk_out e2, Sym2.eq_swap,
                      armIdx_armRank_inj (h1a.trans h2a.symm) hpeq.1,
                      armIdx_armRank_inj (h1b.trans h2b.symm) hpeq.2]
                  · rw [← sym2_mk_out e1, ← sym2_mk_out e2,
                      armIdx_armRank_inj (h1a.trans h2a.symm) hpeq.1,
                      armIdx_armRank_inj (h1b.trans h2b.symm) hpeq.2]
                let E_pairs := interOf.image toPair
                have hE_card : E_pairs.card = interOf.card := Finset.card_image_of_injOn hinj_pair
                have hverts_le :
                    (E_pairs.image Prod.fst).card + (E_pairs.image Prod.snd).card ≤ k := by
                  let Va := Finset.univ.filter (fun v : Fin k ↦ armIdx ((c i).emb v) = a)
                  let Vb := Finset.univ.filter (fun v : Fin k ↦ armIdx ((c i).emb v) = b)
                  have hsub_fst : E_pairs.image Prod.fst ⊆
                      Va.image (fun v ↦ armRank ((c i).emb v)) := by
                    intro r hr
                    rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
                    rcases Finset.mem_image.mp hp with ⟨edge, hedge, rfl⟩
                    have hedge_mem : edge ∈ (c i).edgeFinset := (Finset.mem_filter.mp hedge).1
                    simp only [GeometricSubgraph.edgeFinset_def, Finset.mem_image] at hedge_mem
                    rcases hedge_mem with ⟨e', _, he'_eq⟩
                    have hmem_v : ∀ z, z ∈ edge → ∃ v : Fin k, (c i).emb v = z := by
                      intro z hz; rw [← he'_eq] at hz
                      induction e' using Sym2.ind with
                      | _ u v =>
                        simp only [Sym2.map_mk, Sym2.mem_iff] at hz
                        rcases hz with rfl | rfl
                        · exact ⟨u, rfl⟩
                        · exact ⟨v, rfl⟩
                    dsimp [toPair]
                    rcases hedge_arms edge hedge with ⟨ha1, _⟩ | ⟨hb1, ha2⟩
                    · simp only [ha1, ↓reduceIte]
                      obtain ⟨v, hv⟩ := hmem_v edge.out.1 (sym2_out_fst_mem edge)
                      exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
                        ⟨Finset.mem_univ _, hv.symm ▸ ha1⟩, congrArg armRank hv⟩
                    · simp only [hb1, hab_ne.symm, ↓reduceIte]
                      obtain ⟨v, hv⟩ := hmem_v edge.out.2 (sym2_out_snd_mem edge)
                      exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
                        ⟨Finset.mem_univ _, hv.symm ▸ ha2⟩, congrArg armRank hv⟩
                  have hsub_snd : E_pairs.image Prod.snd ⊆
                      Vb.image (fun v ↦ armRank ((c i).emb v)) := by
                    intro r hr
                    rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
                    rcases Finset.mem_image.mp hp with ⟨edge, hedge, rfl⟩
                    have hedge_mem : edge ∈ (c i).edgeFinset := (Finset.mem_filter.mp hedge).1
                    simp only [GeometricSubgraph.edgeFinset_def, Finset.mem_image] at hedge_mem
                    rcases hedge_mem with ⟨e', _, he'_eq⟩
                    have hmem_v : ∀ z, z ∈ edge → ∃ v : Fin k, (c i).emb v = z := by
                      intro z hz; rw [← he'_eq] at hz
                      induction e' using Sym2.ind with
                      | _ u v =>
                        simp only [Sym2.map_mk, Sym2.mem_iff] at hz
                        rcases hz with rfl | rfl
                        · exact ⟨u, rfl⟩
                        · exact ⟨v, rfl⟩
                    dsimp [toPair]
                    rcases hedge_arms edge hedge with ⟨ha1, hb2⟩ | ⟨hb1, _⟩
                    · simp only [ha1, ↓reduceIte]
                      obtain ⟨v, hv⟩ := hmem_v edge.out.2 (sym2_out_snd_mem edge)
                      exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
                        ⟨Finset.mem_univ _, hv.symm ▸ hb2⟩, congrArg armRank hv⟩
                    · simp only [hb1, hab_ne.symm, ↓reduceIte]
                      obtain ⟨v, hv⟩ := hmem_v edge.out.1 (sym2_out_fst_mem edge)
                      exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
                        ⟨Finset.mem_univ _, hv.symm ▸ hb1⟩, congrArg armRank hv⟩
                  have hdisj_ab : Disjoint Va Vb := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
                    hab_ne (h1.symm.trans h2)
                  have hsum_ab : Va.card + Vb.card ≤ k := by
                    rw [← Finset.card_union_of_disjoint hdisj_ab]
                    exact (Finset.card_le_univ _).trans (by simp)
                  have c1 := (Finset.card_le_card hsub_fst).trans Finset.card_image_le
                  have c2 := (Finset.card_le_card hsub_snd).trans Finset.card_image_le
                  omega
                have hanti_pairs :
                    ∀ p q, p ∈ E_pairs → q ∈ E_pairs → ¬ (p.1 < q.1 ∧ q.2 < p.2) := by
                  intro p q hp hq ⟨hpq1, hpq2⟩
                  rcases Finset.mem_image.mp hp with ⟨e1, he1, rfl⟩
                  rcases Finset.mem_image.mp hq with ⟨e2, he2, rfl⟩
                  have hex_uv : ∀ edge ∈ interOf,
                      ∃ u v : Fin k, (c i).graph.Adj u v ∧
                        armIdx ((c i).emb u) = a ∧ armIdx ((c i).emb v) = b ∧
                        toPair edge = (armRank ((c i).emb u), armRank ((c i).emb v)) := by
                    intro edge hedge
                    have hedge_mem := (Finset.mem_filter.mp hedge).1
                    simp only [GeometricSubgraph.edgeFinset_def, Finset.mem_image,
                      SimpleGraph.mem_edgeFinset] at hedge_mem
                    rcases hedge_mem with ⟨e', he'_adj, he'_eq⟩
                    induction e' using Sym2.ind with
                    | _ u0 v0 =>
                      simp only [Sym2.map_mk] at he'_eq
                      have hadj0 : (c i).graph.Adj u0 v0 := he'_adj
                      have hne_arm : armIdx ((c i).emb u0) ≠ armIdx ((c i).emb v0) := by
                        have hinter := (Finset.mem_filter.mp hedge).2
                        rw [← he'_eq] at hinter; exact hinter
                      have helper : ∀ u v, (c i).graph.Adj u v →
                          armIdx ((c i).emb u) = a → armIdx ((c i).emb v) = b →
                          s((c i).emb u, (c i).emb v) = edge →
                          ∃ u' v' : Fin k, (c i).graph.Adj u' v' ∧
                            armIdx ((c i).emb u') = a ∧ armIdx ((c i).emb v') = b ∧
                            toPair edge = (armRank ((c i).emb u'), armRank ((c i).emb v')) := by
                        intro u v hadj hu hv hs
                        have hout_eq :
                            (edge.out.1 = (c i).emb u ∧ edge.out.2 = (c i).emb v) ∨
                            (edge.out.1 = (c i).emb v ∧ edge.out.2 = (c i).emb u) := by
                          have h := (sym2_mk_out edge).trans hs.symm
                          rwa [Sym2.eq_iff] at h
                        refine ⟨u, v, hadj, hu, hv, ?_⟩
                        dsimp [toPair]
                        rcases hout_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                        · simp [h1, h2, hu]
                        · simp [h1, h2, hv, hab_ne.symm]
                      rcases h2arms u0 with hu0 | hu0 <;> rcases h2arms v0 with hv0 | hv0
                      · exact absurd (hu0.trans hv0.symm) hne_arm
                      · exact helper u0 v0 hadj0 hu0 hv0 he'_eq
                      · exact helper v0 u0 hadj0.symm hv0 hu0 (Sym2.eq_swap.trans he'_eq)
                      · exact absurd (hu0.trans hv0.symm) hne_arm
                  obtain ⟨u1, v1, hadj1, hu1a, hv1b, hp1⟩ := hex_uv e1 he1
                  obtain ⟨u2, v2, hadj2, hu2a, hv2b, hp2⟩ := hex_uv e2 he2
                  rw [hp1] at hpq1 hpq2; rw [hp2] at hpq1 hpq2
                  have hcr := cross_inter_arm (by omega : 1 ≤ m + 1)
                    (hu1a.trans hu2a.symm) (hv1b.trans hv2b.symm)
                    (by rw [hu1a, hv1b]; exact hab_ne) hpq1 hpq2
                  have hne_s : s(u1, v1) ≠ s(u2, v2) := by
                    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨rfl, _⟩ | ⟨h', _⟩
                    · exact lt_irrefl _ hpq1
                    · rw [h'] at hu1a; exact hab_ne (hu1a.symm.trans hv2b)
                  exact hS_plane hadj1 hadj2 hne_s hcr
                rw [← hE_card]
                exact antitone_bipartite_edge_bound k E_pairs hanti_pairs hverts_le
              by_cases he4 : e = 4
              · subst he4
                obtain ⟨iso_G4⟩ := hc4_iso rfl
                have hk4 : k = 4 := by simpa using Fintype.card_congr iso_G4.toEquiv
                subst hk4
                dsimp [minIntra]
                by_contra hlt2
                have hle1 : (intraOf i).card ≤ 1 := by omega
                obtain ⟨iso_cD⟩ := hcong.nonempty_iso
                obtain ⟨iso_DG⟩ := hD.2.2
                let iso4 : convexCycle 4 ≃g (c i).graph :=
                  iso_G4.symm.trans (iso_DG.symm.trans iso_cD.symm)
                let w : Fin 4 → Fin (3 * (m + 1)) := fun t ↦ (c i).emb (iso4 t)
                have hw_adj : ∀ t : Fin 4, (c i).graph.Adj (iso4 t) (iso4 (t + 1)) := fun t ↦ by
                  rw [iso4.map_rel_iff, convexCycle_four_adj_iff]
                  fin_cases t <;> simp
                have hw_mem : ∀ t : Fin 4, s(w t, w (t + 1)) ∈ (c i).edgeFinset := fun t ↦ by
                  simp only [GeometricSubgraph.edgeFinset_def, Finset.mem_image,
                    SimpleGraph.mem_edgeFinset]
                  exact ⟨s(iso4 t, iso4 (t + 1)), hw_adj t, by simp [w]⟩
                have hw_inj : ∀ t₁ t₂ : Fin 4,
                    s(w t₁, w (t₁ + 1)) = s(w t₂, w (t₂ + 1)) → t₁ = t₂ := by
                  intro t₁ t₂ heq
                  rw [Sym2.eq_iff] at heq
                  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact iso4.injective ((c i).emb.injective h1)
                  · exfalso
                    have h1' := iso4.injective ((c i).emb.injective h1)
                    have h2' := iso4.injective ((c i).emb.injective h2)
                    fin_cases t₁ <;> fin_cases t₂ <;> simp at h1' h2'
                let edgeSet4 : Finset (Sym2 (Fin (3 * (m + 1)))) :=
                  Finset.univ.image (fun t : Fin 4 ↦ s(w t, w (t + 1)))
                have hedgeSet4_sub : edgeSet4 ⊆ (c i).edgeFinset := by
                  intro edge hedge
                  rcases Finset.mem_image.mp hedge with ⟨t, _, rfl⟩
                  exact hw_mem t
                have hsum_le1 : (if armIdx (w 0) = armIdx (w 1) then 1 else 0) +
                    (if armIdx (w 1) = armIdx (w 2) then 1 else 0) +
                    (if armIdx (w 2) = armIdx (w 3) then 1 else 0) +
                    (if armIdx (w 3) = armIdx (w 0) then 1 else 0) ≤ 1 := by
                  let subIntra := edgeSet4.filter isIntra
                  have hsub_intra : subIntra ⊆ intraOf i :=
                    Finset.filter_subset_filter isIntra hedgeSet4_sub
                  have hcard_sub : subIntra.card =
                      (if armIdx (w 0) = armIdx (w 1) then 1 else 0) +
                      (if armIdx (w 1) = armIdx (w 2) then 1 else 0) +
                      (if armIdx (w 2) = armIdx (w 3) then 1 else 0) +
                      (if armIdx (w 3) = armIdx (w 0) then 1 else 0) := by
                    have himg : subIntra = (Finset.univ.filter
                        (fun t : Fin 4 ↦ armIdx (w t) = armIdx (w (t + 1)))).image
                        (fun t : Fin 4 ↦ s(w t, w (t + 1))) := by
                      ext edge; simp only [subIntra, edgeSet4, Finset.mem_filter, Finset.mem_image,
                        Finset.mem_univ, true_and]
                      constructor
                      · rintro ⟨⟨t, rfl⟩, ht⟩; exact ⟨t, ht, rfl⟩
                      · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, rfl⟩, ht⟩
                    rw [himg, Finset.card_image_of_injective _ (fun t₁ t₂ h ↦ hw_inj t₁ t₂ h),
                      Finset.card_filter, Fin.sum_univ_four]
                    simp [add_assoc]
                  have := Finset.card_le_card hsub_intra
                  omega
                obtain ⟨hne01, hne12, hne23, hne30⟩ := c4_two_coloring_intra_count hab_ne
                  (armIdx (w 0)) (armIdx (w 1)) (armIdx (w 2)) (armIdx (w 3))
                  (h2arms (iso4 0)) (h2arms (iso4 1)) (h2arms (iso4 2)) (h2arms (iso4 3)) hsum_le1
                have hall_inter : edgeSet4 ⊆ interOf := by
                  intro edge hedge
                  rcases Finset.mem_image.mp hedge with ⟨t, _, rfl⟩
                  refine Finset.mem_filter.mpr ⟨hw_mem t, ?_⟩
                  fin_cases t <;> simp [isInter, hne01, hne12, hne23, hne30]
                have hcard_e4 : edgeSet4.card = 4 := by
                  rw [Finset.card_image_of_injective _ (fun t₁ t₂ h ↦ hw_inj t₁ t₂ h),
                    Finset.card_fin]
                have := Finset.card_le_card hall_inter
                omega
              · dsimp [minIntra]; simp only [he4, ↓reduceIte]; omega
            have hdisj_intra : Pairwise (fun i j ↦ Disjoint (intraOf i) (intraOf j)) :=
              fun i j hij ↦ Finset.disjoint_filter_filter (hdisj hij)
            have hsub_all : Finset.univ.biUnion intraOf ⊆
                (⊤ : SimpleGraph (Fin (3 * (m + 1)))).edgeFinset.filter isIntra := by
              intro edge hedge
              rcases Finset.mem_biUnion.mp hedge with ⟨i, _, hi⟩
              simp only [intraOf, Finset.mem_filter] at hi ⊢
              have hmem_top := (c i).edgeFinset_subset hi.1
              rw [SimpleGraph.mem_edgeFinset] at hmem_top ⊢
              exact ⟨hmem_top, hi.2⟩
            have hsum_intra : s * minIntra ≤ 3 * (m + 1).choose 2 := by
              calc s * minIntra = ∑ _i : Fin s, minIntra := by simp
                _ ≤ ∑ i : Fin s, (intraOf i).card := Finset.sum_le_sum fun i _ ↦ hintra_ge i
                _ = (Finset.univ.biUnion intraOf).card :=
                    (Finset.card_biUnion (fun i _ j _ hij ↦ hdisj_intra hij)).symm
                _ ≤ ((⊤ : SimpleGraph (Fin (3 * (m + 1)))).edgeFinset.filter isIntra).card :=
                    Finset.card_le_card hsub_all
                _ ≤ 3 * (m + 1).choose 2 := card_intraArmEdges_le
            have hmul_bound : minIntra * (s * e) * 3 ≤ minIntra * (8 * (m + 1).choose 2) * 3 := by
              calc minIntra * (s * e) * 3 = (s * minIntra) * (3 * e) := by ring
                _ ≤ (3 * (m + 1).choose 2) * (8 * minIntra) :=
                    Nat.mul_le_mul hsum_intra hratio_nat
                _ = minIntra * (8 * (m + 1).choose 2) * 3 := by ring
            have hpos_m : 0 < minIntra := by omega
            have h1 : s * e * 3 ≤ 8 * (m + 1).choose 2 * 3 := by
              nlinarith
            omega
          by_cases hnum0 : geometricPackingNum (H_arm m) (planeConvexDrawings G) = 0
          · simp [hnum0]
          · have hmem_sup : geometricPackingNum (H_arm m) (planeConvexDrawings G) ∈
                {s | IsGeometricPackingSize (H_arm m) (planeConvexDrawings G) s} :=
              Nat.sSup_mem ⟨0, isGeometricPackingSize_zero _ _⟩
                (bddAbove_isGeometricPackingSize _ fun D hD ↦ (he_conv D hD) ▸ he_pos)
            exact hs_le _ hmem_sup
        have hden_ge : 9 * (m + 1).choose 2 ≤ (H_arm m).edgeCount := by
          rw [(H_arm m).edgeCount_eq_choose_two_of_graph_eq_top rfl,
            Nat.choose_two_right, Nat.choose_two_right]
          have h1 : 9 * ((m + 1) * m / 2) ≤ (9 * ((m + 1) * m)) / 2 := by omega
          have h2 : 9 * ((m + 1) * m) ≤ 3 * (m + 1) * (3 * (m + 1) - 1) := by
            have : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
            rw [this]; nlinarith
          exact h1.trans (Nat.div_le_div_right h2)
        have hden_pos : (0 : ℝ) < ((H_arm m).edgeCount : ℝ) := by
          rw [(H_arm m).edgeCount_eq_choose_two_of_graph_eq_top rfl]
          exact_mod_cast Nat.choose_pos (by omega : 2 ≤ 3 * (m + 1))
        rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 9)]
        have h1 : ((geometricPackingNum (H_arm m) (planeConvexDrawings G) * e : ℕ) : ℝ) ≤
            ((8 * (m + 1).choose 2 : ℕ) : ℝ) := by exact_mod_cast hnum_le
        have h2 : ((9 * (m + 1).choose 2 : ℕ) : ℝ) ≤ ((H_arm m).edgeCount : ℝ) := by
          exact_mod_cast hden_ge
        push_cast at h1 h2 ⊢
        linarith
      let posSeq : ∀ n : ℕ, Fin n → EuclideanSpace ℝ (Fin 2) := fun n i ↦
        if h : n = 3 * (n / 3) then threeArmPos (n / 3) (Fin.cast h i)
        else parabolicPos n i
      have hgp_seq : ∀ n : ℕ, EuclideanSpace.InGeneralPosition (posSeq n) := fun n ↦ by
        by_cases h : n = 3 * (n / 3)
        · have hfun : posSeq n = threeArmPos (n / 3) ∘ Fin.cast h := by
            funext i; dsimp only [posSeq]; split_ifs; rfl
          rw [hfun]
          exact (inGeneralPosition_threeArmPos (n / 3)).comp_injective
            fun _ _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)
        · have hfun : posSeq n = parabolicPos n := by
            funext i; dsimp only [posSeq]; split_ifs; rfl
          rw [hfun]
          exact inGeneralPosition_parabolicPos n
      let H_seq : ∀ n : ℕ, GeometricGraph n :=
        fun n ↦ GeometricGraph.complete (posSeq n) (hgp_seq n)
      have hH_seq_eq : ∀ m : ℕ, H_seq (3 * (m + 1)) = H_arm m := fun m ↦ by
        refine GeometricGraph.ext ?_ rfl
        funext i
        have hdiv : 3 * (m + 1) = 3 * ((3 * (m + 1)) / 3) := by omega
        have hdm : (3 * (m + 1)) / 3 = m + 1 := by omega
        dsimp only [H_seq, H_arm, GeometricGraph.complete_pos, posSeq]
        split_ifs
        generalize (3 * (m + 1)) / 3 = q at hdiv hdm ⊢
        subst hdm
        rfl
      have hsub_tend : Tendsto (fun m : ℕ ↦ 3 * (m + 1)) atTop atTop :=
        tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩
      have hlim_arm :
          Tendsto (fun m : ℕ ↦
            ((geometricPackingNum (H_arm m) (planeConvexDrawings G) * e : ℕ) : ℝ) /
              ((H_arm m).edgeCount : ℝ)) atTop (nhds 1) := by
        simpa only [Function.comp_def, hH_seq_eq] using
          (hpack H_seq (fun _ ↦ rfl)).2.2.comp hsub_tend
      have hle_one : (1 : ℝ) ≤ 8 / 9 :=
        le_of_tendsto hlim_arm (eventually_atTop.mpr ⟨1, fun m hm ↦ hbound m hm⟩)
      norm_num at hle_one
  · rintro ⟨iso⟩
    have hk3 : k = 3 := by simpa using Fintype.card_congr iso.toEquiv
    subst hk3
    refine ⟨3, ?_⟩
    have heq : planeConvexDrawings G = planeConvexDrawings (convexCycle 3) := by
      ext D; simp only [planeConvexDrawings_def, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hp, hc, ⟨i⟩⟩ ↦ ⟨hp, hc, ⟨i.trans iso⟩⟩,
        fun ⟨hp, hc, ⟨i⟩⟩ ↦ ⟨hp, hc, ⟨i.trans iso.symm⟩⟩⟩
    rw [heq]
    exact isGeometricPackable_planeConvexDrawings_C3

end TheoremTwo

end Papers.arxiv_2111_03933

