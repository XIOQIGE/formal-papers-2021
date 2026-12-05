module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Krzyziński, Paweł Rzążewski, Szymon
   Tur, "Coloring squares of planar graphs with small maximum degree", arXiv:2105.11235,
   https://arxiv.org/abs/2105.11235. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.WegnerConjecture
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
public import Papers.arxiv_2105_11235.Defs
public import Papers.arxiv_2105_11235.Discharging
public import Papers.arxiv_2105_11235.ForbiddenConfigs

import PaperLib.Combinatorics.GraphMinor.Contraction
import PaperLib.Combinatorics.SimpleGraph.Brooks
import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Papers.arxiv_2105_11235.PlanarSurgery
import Papers.arxiv_2105_11235.Recoloring

/-!
# Main Theorem: Distance-2 Coloring of Planar Graphs (`arXiv:2105.11235v1`)

Combines the forbidden-configuration lemmas (`ForbiddenConfigs`) and discharging analysis
(`Discharging`) to refute minimal counterexamples for `6 ≤ Δ`, together with unconditional
under standard Lean axioms arguments for the low-degree regimes (`Δ ≤ 3` via the squared-degree
greedy bound,
`Δ = 4` via Brooks' theorem and the triangle-free Euler planar bound, and `Δ = 5` via reducible
configurations and modified discharging), establishing Theorem 1 of Mateusz Krzyziński, Paweł
Rzążewski, and Szymon Tur (`arXiv:2105.11235v1`) for every maximum degree `Δ : ℕ` under standard
Lean axioms:

$$\chi_2(G) \le 3\Delta(G) + 4.$$

## Main declarations

* `no_isMinimalCounterexample_of_six_le`, `colorable_graphPower_two_of_isWagnerPlanar_of_six_le`.
* `colorable_graphPower_two_of_le_three`, `colorable_graphPower_two_of_eq_four`,
  `no_isMinimalCounterexample_of_eq_five`, `colorable_graphPower_two_of_eq_five`.
* `colorable_graphPower_two_of_isWagnerPlanar`,
  `chromaticNumber_graphPower_two_le_of_isWagnerPlanar`,
  `colorable_graphPower_two_of_isTopologicallyPlanar`,
  `chromaticNumber_graphPower_two_le_of_isTopologicallyPlanar`,
  `chromaticNumber_graphPower_two_le_of_isKuratowskiPlanar`,
  `chromaticNumber_graphPower_two_le_of_isStraightLinePlanar`,
  `main_theorem`.
-/

public section

namespace Papers.arxiv_2105_11235

open Equiv Equiv.Perm Finset SimpleGraph

/-! ### 1. Shared Minimal-Counterexample Helpers -/

section Helpers

private theorem colorable_graphPower_two_of_no_minimalCounterexample {Δ : ℕ}
    (hno : ∀ {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      ¬ IsMinimalCounterexample Δ H)
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsWagnerPlanar) (hΔ : G.maxDegree ≤ Δ) :
    (G.graphPower 2).Colorable (3 * Δ + 4) := by
  classical
  have aux : ∀ (n : ℕ) {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W + H.edgeFinset.card = n →
      H.IsWagnerPlanar → H.maxDegree ≤ Δ → (H.graphPower 2).Colorable (3 * Δ + 4) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro W _ H _ hn hH hHΔ
      by_contra hnc
      exact hno H ⟨hH, hHΔ, hnc, fun W' _ H' _ hH' hH'Δ hlt ↦
        ih _ (hn ▸ hlt) H' rfl hH' hH'Δ⟩
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  have hIso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by simp [G'] }
  obtain ⟨c'⟩ := aux _ G' rfl (hIso.isWagnerPlanar_iff.mp hG)
    (by rw [← hIso.maxDegree_eq]; exact hΔ)
  exact ⟨c'.comp (SimpleGraph.Iso.graphPower hIso 2).toHom⟩

private theorem not_sphere_lt_of_punctured {Δ : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinimalCounterexample Δ G)
    {v : V} (G' : SimpleGraph ({v}ᶜ : Set V)) (hpl : G'.IsWagnerPlanar)
    (hmax : ∀ [Fintype ({v}ᶜ : Set V)] [DecidableRel G'.Adj], G'.maxDegree ≤ Δ)
    (hlt : ∀ [Fintype ({v}ᶜ : Set V)] [DecidableRel G'.Adj],
      Fintype.card ({v}ᶜ : Set V) + G'.edgeFinset.card < Fintype.card V + G.edgeFinset.card)
    (hdist : ∀ ⦃x y : ({v}ᶜ : Set V)⦄, x ≠ y → distLeTwo G x.1 y.1 → distLeTwo G' x y)
    (hsphere : (distTwoSphere G v).card < 3 * Δ + 4) : False := by
  classical
  exact hG.2.2.1
    (exists_colorable_of_punctured_graph G' (hG.colorable_of_lt hpl hmax hlt) hdist hsphere)

private theorem colorable_deleteEdge {Δ : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinimalCounterexample Δ G) {u v : V}
    (huv : G.Adj u v) :
    ((G.deleteEdges ({s(u, v)} : Set (Sym2 V))).graphPower 2).Colorable (3 * Δ + 4) := by
  classical
  exact hG.colorable_of_lt (isWagnerPlanar_deleteEdges hG.1 _)
    ((maxDegree_deleteEdges_le G _).trans hG.2.1) (card_add_edgeFinset_deleteEdge_lt huv)

private theorem exists_eq_pair_of_card_two {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s.card = 2) : ∃ a b : α, a ≠ b ∧ s = {a, b} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs; exact ⟨a, b, hab, rfl⟩

private theorem sum_ite_const {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P]
    (c : ℚ) : ∑ x ∈ s, (if P x then c else 0) = ((s.filter P).card : ℚ) * c := by
  rw [← Finset.sum_filter_add_sum_filter_not s P]
  have h0 : ∑ x ∈ s.filter (fun x ↦ ¬ P x), (if P x then c else 0) = 0 := Finset.sum_eq_zero
    fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ False.elim ((Finset.mem_filter.mp hx).2 h)
  have h1 : ∑ x ∈ s.filter P, (if P x then c else 0) = ∑ _ ∈ s.filter P, c := Finset.sum_congr
    rfl fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_filter.mp hx).2)
  rw [h0, add_zero, h1, Finset.sum_const, nsmul_eq_mul]

private theorem card_filter_cyclic_nonconsec_le_half {m : ℕ} (hm : 2 ≤ m)
    (P : Fin m → Prop) [DecidablePred P]
    (hno : ∀ i : Fin m, P i → ¬ P ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) :
    2 * (Finset.univ.filter P).card ≤ m := by
  let shift : Fin m ↪ Fin m := ⟨fun i ↦ ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩, fun i j hij ↦ by
    have heq : (i.1 + 1) % m = (j.1 + 1) % m := congrArg Fin.val hij
    have hi := i.2; have hj := j.2
    by_cases hi1 : i.1 + 1 < m <;> by_cases hj1 : j.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at heq; exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt hi1, (by omega : j.1 + 1 = m), Nat.mod_self] at heq; omega
    · rw [(by omega : i.1 + 1 = m), Nat.mod_self, Nat.mod_eq_of_lt hj1] at heq; omega
    · exact Fin.ext (by omega)⟩
  let A := Finset.univ.filter P
  have hdisj : Disjoint A (A.map shift) := Finset.disjoint_left.mpr fun x hxA hxMap ↦ by
    obtain ⟨i, hiA, rfl⟩ := Finset.mem_map.mp hxMap
    exact hno i (Finset.mem_filter.mp hiA).2 (Finset.mem_filter.mp hxA).2
  have hunion := (Finset.card_union_of_disjoint hdisj).symm.trans_le
    (Finset.card_le_univ (A ∪ A.map shift))
  rw [Finset.card_map, Fintype.card_fin] at hunion; simpa only [A, two_mul] using hunion

end Helpers

/-! ### 2. The `6 ≤ Δ` Regime via Forbidden Configurations and Discharging -/

section SixLeRegime

/-- **No Minimal Counterexample for `6 ≤ Δ`.** Combining all 14 forbidden-configuration claims
with final-charge non-negativity across all vertices and faces contradicts total charge `-8`. -/
theorem no_isMinimalCounterexample_of_six_le {Δ : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hΔ6 : 6 ≤ Δ)
    (hG : IsMinimalCounterexample Δ G) : False := by
  classical
  have h2 := hG.isVertexConnected_two
  obtain ⟨P, _⟩ := exists_planarRotation_of_isWagnerPlanar hG.1 h2
  refine false_of_forall_finalCharge_nonneg P h2 (fun v ↦ ?_) (fun f ↦ ?_)
  · have hmin := hG.three_le_degree v
    rcases (by omega :
        G.degree v = 3 ∨ G.degree v = 4 ∨ G.degree v = 5 ∨
        G.degree v = 6 ∨ G.degree v = 7 ∨ 8 ≤ G.degree v) with
      h3 | h4 | h5 | h6 | h7 | h8
    · exact finalChargeV_nonneg_of_degree_three P h2 h3
        (fun _ hd ↦ hG.not_three_vertex_incident_three_face hd)
        (fun _ _ hd₁ hd₂ hne hf₁ hf₂ ↦
          hG.not_three_vertex_incident_two_four_faces hd₁ hd₂ hne hf₁ hf₂)
    · exact finalChargeV_nonneg_of_degree_four P h4
    · exact finalChargeV_nonneg_of_degree_five P h2 h5
        (fun hall ↦ hG.five_vertex_five_three_faces_neighbors h5 hall)
        (fun _ hd h4p h3o ↦ hG.five_vertex_four_three_faces_neighbors h5 hd h4p h3o)
    · exact finalChargeV_nonneg_of_degree_six P h2 h6
        (fun hall _ hd ↦ hG.no_weird_face_of_all_three_faces (by omega) (by omega) hall hd)
        (fun _ h3a h3b hu ↦ hG.four_vertex_shared_three_face_eight_plus h3a h3b hu)
    · exact finalChargeV_nonneg_of_degree_seven P h2 h7
        (fun hall _ hd ↦ hG.no_weird_face_of_all_three_faces (by omega) (by omega) hall hd)
        (fun _ h3a h3b hu ↦ hG.four_vertex_shared_three_face_eight_plus h3a h3b hu)
        (fun _ _ hv₁ hv₂ ↦ hG.very_bad_neighbors_nonadj hv₁ hv₂)
        (fun _ _ hv₁ hv₂ ↦ hG.very_bad_bad_neighbors_nonadj (by omega) hv₁ hv₂)
        (fun _ _ hv₁ hv₂ ↦ hG.bad_neighbors_nonadj_of_seven h7 hv₁ hv₂)
    · exact finalChargeV_nonneg_of_eight_le_degree P h2 h8
  · have h3 := three_le_faceOrbitLen P h2 f
    rcases (by omega :
        faceOrbitLen P f = 3 ∨ faceOrbitLen P f = 4 ∨ 5 ≤ faceOrbitLen P f) with
      hf3 | hf4 | hf5
    · exact finalChargeF_nonneg_of_three P hf3 hG.three_le_degree
        (fun _ hd ↦ hG.not_three_vertex_incident_three_face hd)
        (fun _ hd h4 ↦ hG.four_vertex_three_face_six_plus hΔ6 hd h4)
    · exact finalChargeF_nonneg_of_four P hf4
    · exact finalChargeF_nonneg_of_five_le P hf5
        (fun _ _ huv hu ↦ hG.not_adj_three_vertices huv hu)

/-- **Distance-2 `(3Δ + 4)`-Colorability for `6 ≤ Δ`.** Every finite Wagner-planar graph `G`
with `G.maxDegree ≤ Δ` (`6 ≤ Δ`) has a `(3 * Δ + 4)`-coloring of `G.graphPower 2`. -/
theorem colorable_graphPower_two_of_isWagnerPlanar_of_six_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ6 : 6 ≤ Δ)
    (hG : G.IsWagnerPlanar) (hΔ : G.maxDegree ≤ Δ) :
    (G.graphPower 2).Colorable (3 * Δ + 4) :=
  colorable_graphPower_two_of_no_minimalCounterexample
    (fun _ _ hH ↦ no_isMinimalCounterexample_of_six_le hΔ6 hH) hG hΔ

end SixLeRegime

/-! ### 3. Low-Degree Regimes (`Δ ≤ 3`, `Δ = 4`, `Δ = 5`) -/

section LowDegreeRegimes

/-- **`Δ ≤ 3` Regime.** For `Δ ≤ 3`, `G.maxDegree ^ 2 + 1 ≤ 3 * Δ + 4`, so the greedy
squared-degree bound yields `(3 * Δ + 4)`-colorability of `G.graphPower 2` unconditionally. -/
theorem colorable_graphPower_two_of_le_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ3 : Δ ≤ 3) (hΔ : G.maxDegree ≤ Δ) :
    (G.graphPower 2).Colorable (3 * Δ + 4) := by
  classical
  rw [← SimpleGraph.chromaticNumber_le_iff_colorable]
  refine (PaperLib.SimpleGraph.chromaticNumber_graphPower_two_le_sq_add_one G).trans ?_
  have hle : G.maxDegree ^ 2 + 1 ≤ 3 * Δ + 4 := by nlinarith
  exact_mod_cast hle

/-- **`Δ = 4` Regime.** Every Wagner-planar graph with `G.maxDegree ≤ 4` has `16`-colorable
square, via Brooks' theorem (`k = 16`): any `17`-clique `S` in `G.graphPower 2` forces `G[S]` to
be `4`-regular and triangle-free with `34` edges on `17` vertices, contradicting Euler's bound. -/
theorem colorable_graphPower_two_of_eq_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsWagnerPlanar) (hΔ : G.maxDegree ≤ 4) :
    (G.graphPower 2).Colorable (3 * 4 + 4) := by
  classical
  refine SimpleGraph.colorable_of_maxDegree_le_of_cliqueFree (k := 16) (by decide) ?_ ?_
  · have hsq := PaperLib.SimpleGraph.maxDegree_graphPower_two_le_sq G
    nlinarith
  · intro S hS
    have hS_card : S.card = 17 := hS.2
    have hv_props : ∀ v ∈ S,
        G.degree v = 4 ∧ (distTwoSphere G v).card = 16 ∧ distTwoSphere G v = S.erase v := by
      intro v hv
      have hsub : S.erase v ⊆ distTwoSphere G v := fun u hu ↦ by
        obtain ⟨huv, huS⟩ := Finset.mem_erase.mp hu
        exact (mem_distTwoSphere G).mpr ⟨huv,
          ((graphPower_two_adj_iff_distLeTwo G v u).mp (hS.1 hv huS huv.symm)).2⟩
      have he_card : (S.erase v).card = 16 := by rw [Finset.card_erase_of_mem hv, hS_card]
      have hc_le : (S.erase v).card ≤ (distTwoSphere G v).card := Finset.card_le_card hsub
      have hsp := card_distTwoSphere_le_degree_mul hΔ v
      have hdv : G.degree v ≤ 4 := (G.degree_le_maxDegree v).trans hΔ
      have hdv_eq : G.degree v = 4 := by omega
      have hsp_eq : (distTwoSphere G v).card = 16 := by omega
      exact ⟨hdv_eq, hsp_eq, (Finset.eq_of_subset_of_card_le hsub (by omega)).symm⟩
    let H := G.induce (S : Set V)
    have hH_reg : ∀ v : (S : Set V), H.degree v = 4 := fun v ↦ by
      obtain ⟨hdv, _, hsp_eq⟩ := hv_props v.1 v.2
      have hnbr : ∀ w : V, G.Adj v.1 w → w ∈ S := fun w hvw ↦ by
        have hw_sp : w ∈ distTwoSphere G v.1 :=
          (mem_distTwoSphere G).mpr ⟨hvw.ne.symm, Or.inr (Or.inl hvw)⟩
        rw [hsp_eq] at hw_sp
        exact Finset.mem_of_mem_erase hw_sp
      have hsub_inj : (H.neighborFinset v).image Subtype.val = G.neighborFinset v.1 := by
        ext w
        simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Subtype.exists]
        exact ⟨fun ⟨a, ha, hadj, haw⟩ ↦ haw ▸ hadj,
          fun hadj ↦ ⟨w, hnbr w hadj, hadj, rfl⟩⟩
      rw [← H.card_neighborFinset_eq_degree,
        ← Finset.card_image_of_injective _ Subtype.val_injective,
        hsub_inj, G.card_neighborFinset_eq_degree, hdv]
    have hH_cf : H.CliqueFree 3 := by
      intro t ht
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht.2
      have h_ab : G.Adj a.1 b.1 := ht.1 (by simp) (by simp) hab
      have h_ac : G.Adj a.1 c.1 := ht.1 (by simp) (by simp) hac
      have h_bc : G.Adj b.1 c.1 := ht.1 (by simp) (by simp) hbc
      have hsp_tri := card_distTwoSphere_with_adj_pair h_ab h_ac h_bc
      have hsum : ∑ u ∈ G.neighborFinset a.1, G.degree u ≤ G.degree a.1 * 4 := by
        simpa [G.card_neighborFinset_eq_degree] using
          Finset.sum_le_sum fun u (_ : u ∈ G.neighborFinset a.1) ↦
            (G.degree_le_maxDegree u).trans hΔ
      obtain ⟨hda, hspa, _⟩ := hv_props a.1 a.2
      omega
    have hH_wag : H.IsWagnerPlanar := hG.of_isMinor (G.isMinor_induce (S : Set V))
    have hH_top : H.IsTopologicallyPlanar :=
      (SimpleGraph.isTopologicallyPlanar_iff_isWagnerPlanar H).mpr hH_wag
    have hcard_S : Nat.card (S : Set V) = 17 := by
      rw [Nat.card_eq_fintype_card]; simp [hS_card]
    have hshake := H.sum_degrees_eq_twice_card_edges
    have hsum_deg : ∑ v : (S : Set V), H.degree v = 68 := by
      simp [hH_reg, hS_card]
    have hedge : H.edgeSet.ncard = 34 := by
      rw [← H.coe_edgeFinset, Set.ncard_coe_finset]; omega
    have heuler := hH_top.ncard_edgeSet_add_four_le_of_cliqueFree (by omega) hH_cf
    omega

/-! #### `Δ = 5` Structural Lemmas and Modified Discharging -/

private theorem four_vertex_three_face_five_of_eq_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinimalCounterexample 5 G)
    {P : PlanarRotation G} {d : G.Dart} (h3 : IsThreeFace P d) (hv : G.degree d.fst = 4) :
    G.degree (P.facePerm d).fst = 5 ∧ G.degree (P.facePerm (P.facePerm d)).fst = 5 := by
  classical
  obtain ⟨_, _, _, hv₁, h12_adj, hv₂⟩ := three_face_triangle P h3
  have key : ∀ {a b : V}, G.Adj d.fst a → G.Adj d.fst b → G.Adj a b → G.degree a = 5 := by
    intro a b hva hvb hab
    by_contra hne5
    have ha_le : G.degree a ≤ 5 := (G.degree_le_maxDegree a).trans hG.2.1
    have ha_le4 : G.degree a ≤ 4 := by omega
    have hpair : ({a, b} : Finset V) ⊆ G.neighborFinset d.fst :=
      Finset.insert_subset_iff.mpr ⟨(G.mem_neighborFinset _ _).mpr hva,
        Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr hvb)⟩
    have hrem : (G.neighborFinset d.fst \ {a, b}).card = 2 := by
      rw [Finset.card_sdiff_of_subset hpair, G.card_neighborFinset_eq_degree, hv,
        Finset.card_pair hab.ne]
    obtain ⟨v₃, v₄, _, hrem_eq⟩ := exists_eq_pair_of_card_two hrem
    have hv₃ : G.Adj d.fst v₃ := (G.mem_neighborFinset _ _).mp
      (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_self v₃ {v₄})).1
    have hv₄ : G.Adj d.fst v₄ := (G.mem_neighborFinset _ _).mp
      (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₄))).1
    let G' := starAddEdgesGraph G d.fst a {v₃, v₄}
    have hdist : ∀ ⦃x y : ({d.fst}ᶜ : Set V)⦄, x ≠ y → distLeTwo G x.1 y.1 → distLeTwo G' x y :=
      fun _ _ _ hd ↦ distLeTwo_starAddEdgesGraph_of_forall_adj_or_mem hva
        (fun y hvy hya ↦ if hyb : y = b then Or.inl (hyb ▸ hab) else Or.inr (by
          have hy_rem : y ∈ G.neighborFinset d.fst \ {a, b} :=
            Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset d.fst y).mpr hvy, by simp [hya, hyb]⟩
          rwa [hrem_eq] at hy_rem)) hd
    have hsum : ∑ x ∈ G.neighborFinset d.fst, G.degree x ≤ 20 := by
      have hs := Finset.sum_le_sum fun x (_ : x ∈ G.neighborFinset d.fst) ↦
        (G.degree_le_maxDegree x).trans hG.2.1
      rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hv, smul_eq_mul] at hs
      exact hs
    have hb_sp := card_distTwoSphere_with_adj_pair hva hvb hab
    exact not_sphere_lt_of_punctured hG G'
      (isWagnerPlanar_deleteVertex_addTwoEdges hG.1 hva hv₃ hv₄)
      (maxDegree_deleteVertex_addTwoEdges_le hG.2.1 hva hv₃ hv₄ (by omega))
      (card_add_edgeFinset_starAddEdgesGraph_lt G d.fst a {v₃, v₄}
        (Finset.card_le_two.trans (by omega)))
      hdist (by omega)
  exact ⟨key hv₁ hv₂ h12_adj, key hv₂ hv₁ h12_adj.symm⟩

private theorem twice_card_threeFace_darts_le_sum_inter {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (P : PlanarRotation G) {v : V}
    (hdeg3 : 3 ≤ G.degree v)
    [DecidablePred (fun d : G.Dart ↦ d.fst = v ∧ IsThreeFace P d)] :
    2 * (Finset.univ.filter fun d : G.Dart ↦ d.fst = v ∧ IsThreeFace P d).card ≤
      ∑ w ∈ G.neighborFinset v, (G.neighborFinset w ∩ G.neighborFinset v).card := by
  let D3 := Finset.univ.filter fun d : G.Dart ↦ d.fst = v ∧ IsThreeFace P d
  let T : Finset (V × V) := (G.neighborFinset v).biUnion fun w ↦
    (G.neighborFinset w ∩ G.neighborFinset v).image fun z ↦ (w, z)
  have hT_disj : (G.neighborFinset v : Set V).PairwiseDisjoint
      (fun w ↦ (G.neighborFinset w ∩ G.neighborFinset v).image fun z ↦ (w, z)) := by
    intro w₁ _ w₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ ha hb
    rcases Finset.mem_image.mp ha with ⟨_, _, h1⟩
    rcases Finset.mem_image.mp hb with ⟨_, _, h2⟩
    exact hne ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)
  have hT_card : T.card =
      ∑ w ∈ G.neighborFinset v, (G.neighborFinset w ∩ G.neighborFinset v).card := by
    rw [Finset.card_biUnion hT_disj]
    exact Finset.sum_congr rfl fun w _ ↦ Finset.card_image_of_injective _ fun _ _ h ↦
      (Prod.mk.inj h).2
  let φ : G.Dart × Bool → V × V := fun x ↦
    if x.2 then ((P.rot x.1).snd, x.1.snd) else (x.1.snd, (P.rot x.1).snd)
  have hmem_T : ∀ x ∈ D3 ×ˢ (Finset.univ : Finset Bool), φ x ∈ T := by
    rintro ⟨d, b⟩ hx
    obtain ⟨hd_mem, _⟩ := Finset.mem_product.mp hx
    obtain ⟨hd_fst, hd3⟩ := (Finset.mem_filter.mp hd_mem).2
    have hadj_vw : G.Adj v d.snd := hd_fst ▸ d.adj
    have hadj_vz : G.Adj v (P.rot d).snd := by
      have h := (P.rot d).adj
      rwa [P.fst_rot d, hd_fst] at h
    have hadj_wz : G.Adj d.snd (P.rot d).snd := adj_snd_rot_snd_of_isThreeFace hd3
    cases b <;> refine Finset.mem_biUnion.mpr ⟨_, (G.mem_neighborFinset v _).mpr ?_,
      Finset.mem_image.mpr ⟨_, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr ?_, (G.mem_neighborFinset v _).mpr ?_⟩, rfl⟩⟩
    · exact hadj_vw
    · exact hadj_wz
    · exact hadj_vz
    · exact hadj_vz
    · exact hadj_wz.symm
    · exact hadj_vw
  have hinj_φ : Set.InjOn φ (D3 ×ˢ (Finset.univ : Finset Bool) : Finset (G.Dart × Bool)) := by
    rintro ⟨d₁, b₁⟩ h1 ⟨d₂, b₂⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_product] at h1 h2
    obtain ⟨hd₁_fst, _⟩ := (Finset.mem_filter.mp h1.1).2
    obtain ⟨hd₂_fst, _⟩ := (Finset.mem_filter.mp h2.1).2
    have no_swap : ∀ a b : G.Dart, a.fst = v → b.fst = v →
        a.snd = (P.rot b).snd → (P.rot a).snd = b.snd → False := by
      intro a b ha hb h12 h21
      have ha_eq : a = P.rot b :=
        Dart.ext _ _ (Prod.ext (ha.trans ((P.fst_rot b).trans hb).symm) h12)
      have hb_eq : P.rot a = b :=
        Dart.ext _ _ (Prod.ext ((P.fst_rot a).trans (ha.trans hb.symm)) h21)
      have h2pt : Function.IsPeriodicPt P.rot 2 b := by
        change P.rot (P.rot b) = b
        rw [← ha_eq, hb_eq]
      have hle2 := h2pt.minimalPeriod_le (by decide)
      rw [minimalPeriod_rot_eq_degree, hb] at hle2
      omega
    cases b₁ <;> cases b₂
    · simp only [φ, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
      exact Prod.ext (Dart.ext _ _ (Prod.ext (hd₁_fst.trans hd₂_fst.symm) heq.1)) rfl
    · simp only [φ, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
      exact (no_swap d₁ d₂ hd₁_fst hd₂_fst heq.1 heq.2).elim
    · simp only [φ, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
      exact (no_swap d₂ d₁ hd₂_fst hd₁_fst heq.1.symm heq.2.symm).elim
    · simp only [φ, ↓reduceIte, Prod.mk.injEq] at heq
      exact Prod.ext (P.rot.injective (Dart.ext _ _ (Prod.ext
        ((P.fst_rot d₁).trans (hd₁_fst.trans (hd₂_fst.symm.trans (P.fst_rot d₂).symm))) heq.1)))
        rfl
  have hcard := Finset.card_le_card_of_injOn φ hmem_T hinj_φ
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, hT_card] at hcard
  dsimp only [D3] at hcard
  omega

private theorem five_vertex_three_threeFaces_no_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinimalCounterexample 5 G)
    {P : PlanarRotation G} {v : V} (hv : G.degree v = 5)
    [DecidablePred (fun d : G.Dart ↦ d.fst = v ∧ IsThreeFace P d)]
    (hcard3 : (Finset.univ.filter fun d : G.Dart ↦ d.fst = v ∧ IsThreeFace P d).card = 3)
    {u z : V} (hvu : G.Adj v u) (hvz : G.Adj v z) (huz : G.Adj u z) :
    G.degree u ≠ 4 := by
  classical
  intro hu4
  have hsave := twice_card_threeFace_darts_le_sum_inter P (by omega : 3 ≤ G.degree v)
  rw [hcard3] at hsave
  have hsum_v : ∑ w ∈ G.neighborFinset v, G.degree w ≤ 24 := by
    have hs := (Finset.sum_sdiff (Finset.singleton_subset_iff.mpr
      ((G.mem_neighborFinset v u).mpr hvu)) (f := fun w ↦ G.degree w)).symm
    have hrem : ∑ w ∈ G.neighborFinset v \ {u}, G.degree w ≤
        (G.neighborFinset v \ {u}).card * 5 := by
      simpa using Finset.sum_le_sum fun w (_ : w ∈ G.neighborFinset v \ {u}) ↦
        (G.degree_le_maxDegree w).trans hG.2.1
    rw [Finset.card_sdiff_of_subset
      (Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset v u).mpr hvu)),
      G.card_neighborFinset_eq_degree, hv, Finset.card_singleton] at hrem
    rw [Finset.sum_singleton, hu4] at hs
    omega
  have hsv := card_distTwoSphere_add_sum_inter_le G v
  have hs_v_lt : (distTwoSphere G v).card - 1 < 3 * 5 + 4 := by omega
  have hsum_u : ∑ w ∈ G.neighborFinset u, G.degree w ≤ 20 := by
    have hs := Finset.sum_le_sum fun w (_ : w ∈ G.neighborFinset u) ↦
      (G.degree_le_maxDegree w).trans hG.2.1
    rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hu4, smul_eq_mul] at hs
    exact hs
  have hsu := card_distTwoSphere_with_adj_pair hvu.symm huz hvz
  have hs_u_lt : (distTwoSphere G u).card < 3 * 5 + 4 := by omega
  exact hG.2.2.1
    (exists_colorable_of_deleteEdge_sphere_lt hvu (colorable_deleteEdge hG hvu) hs_v_lt hs_u_lt)

private def hasFourVertex {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : PlanarRotation G) (f : FaceOrbit P) : Prop :=
  ∃ u : V, IncidentVF P u f ∧ G.degree u = 4

private noncomputable def transferVF5 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : PlanarRotation G) (u : V) (f : FaceOrbit P) : ℚ := by
  classical
  exact if IncidentVF P u f ∧ G.degree u = 5 ∧ faceOrbitLen P f = 3 then
    if hasFourVertex G P f then 1 / 2 else 1 / 3
  else 0

private noncomputable def transferFV5 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : PlanarRotation G) (f : FaceOrbit P) (u : V) : ℚ := by
  classical
  exact if IncidentVF P u f ∧ 5 ≤ faceOrbitLen P f ∧ G.degree u = 3 then 1 / 2 else 0

private noncomputable def finalChargeV5 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : PlanarRotation G) (v : V) : ℚ := by
  classical
  let _ : Fintype (FaceOrbit P) := Fintype.ofFinite _
  exact initChargeV G v + (∑ f : FaceOrbit P, transferFV5 G P f v) -
    (∑ f : FaceOrbit P, transferVF5 G P v f)

private noncomputable def finalChargeF5 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : PlanarRotation G) (f : FaceOrbit P) : ℚ := by
  classical
  exact initChargeF P f + (∑ u : V, transferVF5 G P u f) - (∑ u : V, transferFV5 G P f u)

private theorem transferVF5_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : PlanarRotation G) (u : V) (f : FaceOrbit P) :
    0 ≤ transferVF5 G P u f := by
  classical unfold transferVF5; split_ifs <;> norm_num

private theorem transferFV5_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : PlanarRotation G) (f : FaceOrbit P) (u : V) :
    0 ≤ transferFV5 G P f u := by
  classical unfold transferFV5; split_ifs <;> norm_num

private theorem finalChargeV5_nonneg_of_eq_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinimalCounterexample 5 G)
    (P : PlanarRotation G) (h2 : G.IsVertexConnected 2) (v : V) :
    0 ≤ finalChargeV5 G P v := by
  classical
  let _ : Fintype (FaceOrbit P) := Fintype.ofFinite _
  have hmin := hG.three_le_degree v
  have hmax := (G.degree_le_maxDegree v).trans hG.2.1
  have hFV_eq : ∀ u : V, ∑ f : FaceOrbit P, transferFV5 G P f u =
      ∑ f ∈ Finset.univ.filter (IncidentVF P u), transferFV5 G P f u := fun u ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (IncidentVF P u)]
    have h0 : ∑ f ∈ Finset.univ.filter (fun f ↦ ¬ IncidentVF P u f), transferFV5 G P f u = 0 :=
      Finset.sum_eq_zero fun f hf ↦ by
        unfold transferFV5
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (Finset.mem_filter.mp hf).2
    linarith
  have hVF_eq : ∀ u : V, ∑ f : FaceOrbit P, transferVF5 G P u f =
      ∑ f ∈ Finset.univ.filter (IncidentVF P u), transferVF5 G P u f := fun u ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (IncidentVF P u)]
    have h0 : ∑ f ∈ Finset.univ.filter (fun f ↦ ¬ IncidentVF P u f), transferVF5 G P u f = 0 :=
      Finset.sum_eq_zero fun f hf ↦ by
        unfold transferVF5
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (Finset.mem_filter.mp hf).2
    linarith
  let D_v := Finset.univ.filter (fun d : G.Dart ↦ d.fst = v)
  rcases (by omega : G.degree v = 3 ∨ G.degree v = 4 ∨ G.degree v = 5) with h3 | h4 | h5
  · have hVF0 : ∑ f : FaceOrbit P, transferVF5 G P v f = 0 := Finset.sum_eq_zero fun f _ ↦ by
      unfold transferVF5; exact ite_eq_right_iff.mpr fun h ↦ by omega
    have hFV_sum : ∑ f : FaceOrbit P, transferFV5 G P f v =
        ∑ d ∈ D_v, (if 5 ≤ faceLen P d then (1 / 2 : ℚ) else 0) := by
      rw [hFV_eq, sum_incidentVF_eq_sum_dart_fst P h2 v]
      refine Finset.sum_congr (by ext d; simp [D_v]) fun d hd ↦ ?_
      have hinc : IncidentVF P v (Quotient.mk (SameCycle.setoid P.facePerm) d) :=
        ⟨d, (Finset.mem_filter.mp hd).2, rfl⟩
      unfold transferFV5; simp [hinc, h3]
    have hle1 : (D_v.filter (fun d ↦ ¬ 5 ≤ faceLen P d)).card ≤ 1 :=
      Finset.card_le_one.mpr fun d₁ hd₁ d₂ hd₂ ↦ by
        obtain ⟨hd₁v, hn5₁⟩ := Finset.mem_filter.mp hd₁
        obtain ⟨hd₂v, hn5₂⟩ := Finset.mem_filter.mp hd₂
        have h1 := (Finset.mem_filter.mp hd₁v).2; have h2' := (Finset.mem_filter.mp hd₂v).2
        have hl1 := three_le_faceLen P h2 d₁; have hl2 := three_le_faceLen P h2 d₂
        have hne3₁ : faceLen P d₁ ≠ 3 := fun h3d ↦
          hG.not_three_vertex_incident_three_face h3d (h1 ▸ h3)
        have hne3₂ : faceLen P d₂ ≠ 3 := fun h3d ↦
          hG.not_three_vertex_incident_three_face h3d (h2' ▸ h3)
        by_contra hne
        exact hG.not_three_vertex_incident_two_four_faces h1 h2'
          (fun hsc ↦ P.fst_ne_of_sameCycle_facePerm h2 hne hsc (h1.trans h2'.symm))
          (by change faceLen P d₁ = 4; omega) (by change faceLen P d₂ = 4; omega) h3
    have hD_card : D_v.card = 3 := (card_dart_fst_eq_degree G v).trans h3
    have hpart := Finset.card_filter_add_card_filter_not (s := D_v) (p := fun d ↦ 5 ≤ faceLen P d)
    have hge2_q : (2 : ℚ) ≤ ((D_v.filter (fun d ↦ 5 ≤ faceLen P d)).card : ℚ) := by
      exact_mod_cast (by omega : 2 ≤ (D_v.filter (fun d ↦ 5 ≤ faceLen P d)).card)
    rw [sum_ite_const] at hFV_sum
    have hinit : initChargeV G v = -1 := by
      change (G.degree v : ℚ) - 4 = -1; rw [h3]; norm_num
    change 0 ≤ initChargeV G v + _ - _
    rw [hFV_sum, hVF0]
    linarith
  · have hVF0 : ∑ f : FaceOrbit P, transferVF5 G P v f = 0 := Finset.sum_eq_zero fun f _ ↦ by
      unfold transferVF5; exact ite_eq_right_iff.mpr fun h ↦ by omega
    have hFV0 : ∑ f : FaceOrbit P, transferFV5 G P f v = 0 := Finset.sum_eq_zero fun f _ ↦ by
      unfold transferFV5; exact ite_eq_right_iff.mpr fun h ↦ by omega
    have hinit : initChargeV G v = 0 := by change (G.degree v : ℚ) - 4 = 0; rw [h4]; norm_num
    change 0 ≤ initChargeV G v + _ - _; linarith
  · have hFV0 : ∑ f : FaceOrbit P, transferFV5 G P f v = 0 := Finset.sum_eq_zero fun f _ ↦ by
      unfold transferFV5; exact ite_eq_right_iff.mpr fun h ↦ by omega
    have hinit : initChargeV G v = 1 := by change (G.degree v : ℚ) - 4 = 1; rw [h5]; norm_num
    have hVF_sum : ∑ f : FaceOrbit P, transferVF5 G P v f =
        ∑ d ∈ D_v, (if IsThreeFace P d then
          (if hasFourVertex G P (Quotient.mk _ d) then (1 / 2 : ℚ) else (1 / 3 : ℚ)) else 0) := by
      rw [hVF_eq, sum_incidentVF_eq_sum_dart_fst P h2 v]
      refine Finset.sum_congr (by ext d; simp [D_v]) fun d hd ↦ ?_
      have hinc : IncidentVF P v (Quotient.mk (SameCycle.setoid P.facePerm) d) :=
        ⟨d, (Finset.mem_filter.mp hd).2, rfl⟩
      unfold transferVF5
      have hiff : faceOrbitLen P (Quotient.mk (SameCycle.setoid P.facePerm) d) = 3 ↔
          IsThreeFace P d := Iff.rfl
      simp only [hinc, h5, true_and, hiff]
    have hD_card : D_v.card = 5 := (card_dart_fst_eq_degree G v).trans h5
    have hpart := Finset.card_filter_add_card_filter_not (s := D_v) (p := IsThreeFace P)
    by_cases hk2 : (D_v.filter (IsThreeFace P)).card ≤ 2
    · have hle : ∑ d ∈ D_v, (if IsThreeFace P d then
          (if hasFourVertex G P (Quotient.mk _ d) then (1 / 2 : ℚ) else (1 / 3 : ℚ)) else 0) ≤
          ∑ d ∈ D_v, (if IsThreeFace P d then (1 / 2 : ℚ) else 0) :=
        Finset.sum_le_sum fun d _ ↦ by split_ifs <;> norm_num
      rw [sum_ite_const] at hle
      have hk2_q : ((D_v.filter (IsThreeFace P)).card : ℚ) ≤ 2 := by exact_mod_cast hk2
      change 0 ≤ initChargeV G v + _ - _; linarith
    · by_cases hk3 : (D_v.filter (IsThreeFace P)).card = 3
      · have hfilt_eq : D_v.filter (IsThreeFace P) =
            Finset.univ.filter (fun d : G.Dart ↦ d.fst = v ∧ IsThreeFace P d) := by
          ext d; simp [D_v]
        have hno4 : ∀ d ∈ D_v.filter (IsThreeFace P),
            ¬ hasFourVertex G P (Quotient.mk (SameCycle.setoid P.facePerm) d) := by
          intro d hd ⟨u, ⟨d', hd'_fst, hd'_orb⟩, hu4⟩
          have hd_fst : d.fst = v := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2
          have hd3 : IsThreeFace P d := (Finset.mem_filter.mp hd).2
          obtain ⟨n, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq (Quotient.exact hd'_orb).symm
          have hmod := Function.iterate_mod_minimalPeriod_eq (f := P.facePerm) (x := d) (n := n)
          rw [← faceLen_def, hd3] at hmod
          have hd'_eq : ((P.facePerm ^ n) d) = ((P.facePerm ^ (n % 3)) d) := by
            simpa only [Perm.coe_pow] using hmod.symm
          have hu_eq : u = ((P.facePerm ^ (n % 3)) d).fst :=
            hd'_fst.symm.trans (congrArg (fun d : G.Dart ↦ d.fst) hd'_eq)
          obtain ⟨_, _, _, hv₁, h12_adj, hv₂⟩ := three_face_triangle P hd3
          rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with hr | hr | hr <;>
            rw [hr] at hu_eq
          · simp only [pow_zero, Perm.one_apply, hd_fst] at hu_eq; subst hu_eq; omega
          · simp only [pow_one] at hu_eq
            exact five_vertex_three_threeFaces_no_four hG h5 (hfilt_eq ▸ hk3)
              (hd_fst ▸ hv₁) (hd_fst ▸ hv₂) h12_adj (hu_eq ▸ hu4)
          · simp only [pow_two, Perm.mul_apply] at hu_eq
            exact five_vertex_three_threeFaces_no_four hG h5 (hfilt_eq ▸ hk3)
              (hd_fst ▸ hv₂) (hd_fst ▸ hv₁) h12_adj.symm (hu_eq ▸ hu4)
        have hsum_3 : ∑ d ∈ D_v, (if IsThreeFace P d then
            (if hasFourVertex G P (Quotient.mk _ d) then (1 / 2 : ℚ) else (1 / 3 : ℚ)) else 0) =
            ∑ d ∈ D_v, (if IsThreeFace P d then (1 / 3 : ℚ) else 0) :=
          Finset.sum_congr rfl fun d hd ↦ by
            by_cases h3d : IsThreeFace P d
            · simp [h3d, hno4 d (Finset.mem_filter.mpr ⟨hd, h3d⟩)]
            · simp [h3d]
        rw [hsum_3, sum_ite_const, hk3] at hVF_sum
        change 0 ≤ initChargeV G v + _ - _; linarith
      · by_cases hk4 : (D_v.filter (IsThreeFace P)).card = 4
        · obtain ⟨d, hd_sing⟩ := Finset.card_eq_one.mp (by omega :
            (D_v.filter (fun d ↦ ¬ IsThreeFace P d)).card = 1)
          obtain ⟨hd_Dv, hd_not3⟩ := Finset.mem_filter.mp (hd_sing ▸ Finset.mem_singleton_self d)
          have hd_fst : d.fst = v := (Finset.mem_filter.mp hd_Dv).2
          have hd4 : IsFourPlusFace P d := (isFourPlusFace_iff_not_isThreeFace P h2 d).mpr hd_not3
          have hd_other : ∀ d' : G.Dart, d'.fst = v → ¬ P.facePerm.SameCycle d' d →
              IsThreeFace P d' := fun d' hd'_fst hnsc ↦ by
            by_contra hn3'
            have heq : d' = d := Finset.mem_singleton.mp (hd_sing ▸ Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd'_fst⟩, hn3'⟩)
            exact hnsc (heq ▸ Perm.SameCycle.refl _ _)
          rcases hG.five_vertex_four_three_faces_neighbors h5 hd_fst hd4 hd_other with
            ⟨h6, _⟩ | h7 | h7
          · have := (G.degree_le_maxDegree (P.facePerm d).fst).trans hG.2.1; omega
          · have := (G.degree_le_maxDegree (P.facePerm d).fst).trans hG.2.1; omega
          · have := (G.degree_le_maxDegree (P.facePerm⁻¹ d).fst).trans hG.2.1; omega
        · have hk5 : (D_v.filter (IsThreeFace P)).card = 5 := by omega
          have hall : ∀ d : G.Dart, d.fst = v → IsThreeFace P d := fun d hd_fst ↦ by
            have heq : D_v.filter (IsThreeFace P) = D_v :=
              Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
            have hmem : d ∈ D_v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_fst⟩
            rw [← heq] at hmem; exact (Finset.mem_filter.mp hmem).2
          have h4n := hG.five_vertex_five_three_faces_neighbors h5 hall
          obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega :
            0 < ((G.neighborFinset v).filter fun u ↦ 7 ≤ G.degree u).card)
          have hu7 := (Finset.mem_filter.mp hu).2
          have := (G.degree_le_maxDegree u).trans hG.2.1
          omega

private theorem finalChargeF5_nonneg_of_eq_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinimalCounterexample 5 G)
    (P : PlanarRotation G) (h2 : G.IsVertexConnected 2) (f : FaceOrbit P) :
    0 ≤ finalChargeF5 G P f := by
  classical
  have hf_ge3 := three_le_faceOrbitLen P h2 f
  obtain ⟨d, rfl⟩ := Quotient.exists_rep f
  rw [faceOrbitLen_mk] at hf_ge3
  rcases (by omega : faceLen P d = 3 ∨ faceLen P d = 4 ∨ 5 ≤ faceLen P d) with
    hf3 | hf4 | hf5
  · have hFV0 : ∑ u : V, transferFV5 G P (Quotient.mk _ d) u = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by unfold transferFV5; rw [faceOrbitLen_mk, hf3]; simp
    have hinit : initChargeF P (Quotient.mk _ d) = -1 := by
      change (faceOrbitLen P (Quotient.mk _ d) : ℚ) - 4 = -1
      rw [faceOrbitLen_mk, hf3]; norm_num
    have h1_le : (1 : ℚ) ≤ ∑ u : V, transferVF5 G P u (Quotient.mk _ d) := by
      by_cases h4f : hasFourVertex G P (Quotient.mk _ d)
      · obtain ⟨u₀, ⟨d₀, hd₀_fst, hd₀_orb⟩, hu₀4⟩ := h4f
        have hd₀_3 : IsThreeFace P d₀ := by
          change faceLen P d₀ = 3
          rw [← faceOrbitLen_mk P d₀, Quotient.sound (Quotient.exact hd₀_orb)]
          exact hf3
        have h455 := four_vertex_three_face_five_of_eq_five hG hd₀_3 (hd₀_fst.symm ▸ hu₀4)
        let u₁ := (P.facePerm d₀).fst
        let u₂ := (P.facePerm (P.facePerm d₀)).fst
        obtain ⟨_, _, hne12, _⟩ := three_face_triangle P hd₀_3
        have hinc₁ : IncidentVF P u₁ (Quotient.mk _ d) :=
          ⟨P.facePerm d₀, rfl, (Quotient.sound (Perm.SameCycle.symm ⟨1, by simp⟩)).trans hd₀_orb⟩
        have hinc₂ : IncidentVF P u₂ (Quotient.mk _ d) :=
          ⟨P.facePerm (P.facePerm d₀), rfl,
            (Quotient.sound (Perm.SameCycle.symm ⟨2, by simp [sq]⟩)).trans hd₀_orb⟩
        have ht₁ : transferVF5 G P u₁ (Quotient.mk _ d) = 1 / 2 := by
          unfold transferVF5
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hinc₁, h455.1, hf3⟩ h),
            ite_eq_left_iff.mpr (fun h ↦ absurd ⟨u₀, ⟨d₀, hd₀_fst, hd₀_orb⟩, hu₀4⟩ h)]
        have ht₂ : transferVF5 G P u₂ (Quotient.mk _ d) = 1 / 2 := by
          unfold transferVF5
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hinc₂, h455.2, hf3⟩ h),
            ite_eq_left_iff.mpr (fun h ↦ absurd ⟨u₀, ⟨d₀, hd₀_fst, hd₀_orb⟩, hu₀4⟩ h)]
        have hle := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({u₁, u₂} : Finset V))
          fun x _ _ ↦ transferVF5_nonneg G P x (Quotient.mk _ d)
        rw [Finset.sum_pair hne12, ht₁, ht₂] at hle
        linarith
      · let u₀ := d.fst
        let u₁ := (P.facePerm d).fst
        let u₂ := (P.facePerm (P.facePerm d)).fst
        obtain ⟨hne01, hne02, hne12, _⟩ := three_face_triangle P hf3
        have h3_1 : IsThreeFace P (P.facePerm d) := by
          change faceLen P _ = 3; rwa [faceLen_facePerm]
        have h3_2 : IsThreeFace P (P.facePerm (P.facePerm d)) := by
          change faceLen P _ = 3; rwa [faceLen_facePerm, faceLen_facePerm]
        have hinc₀ : IncidentVF P u₀ (Quotient.mk _ d) := ⟨d, rfl, rfl⟩
        have hinc₁ : IncidentVF P u₁ (Quotient.mk _ d) :=
          ⟨P.facePerm d, rfl, Quotient.sound (Perm.SameCycle.symm ⟨1, by simp⟩)⟩
        have hinc₂ : IncidentVF P u₂ (Quotient.mk _ d) :=
          ⟨P.facePerm (P.facePerm d), rfl, Quotient.sound (Perm.SameCycle.symm ⟨2, by simp [sq]⟩)⟩
        have hdeg5 : ∀ u : V, IncidentVF P u (Quotient.mk _ d) → G.degree u = 5 := fun u hinc ↦ by
          obtain ⟨d', hd'_fst, hd'_orb⟩ := hinc
          have hd'3 : IsThreeFace P d' := by
            change faceLen P d' = 3
            rw [← faceOrbitLen_mk P d', hd'_orb]; exact hf3
          have hmin := hG.three_le_degree u
          have hmax := (G.degree_le_maxDegree u).trans hG.2.1
          have hne3 : G.degree u ≠ 3 := hd'_fst ▸ hG.not_three_vertex_incident_three_face hd'3
          have hne4 : G.degree u ≠ 4 := fun h4 ↦ h4f ⟨u, ⟨d', hd'_fst, hd'_orb⟩, h4⟩
          omega
        have hu₀5 : G.degree u₀ = 5 := hdeg5 u₀ hinc₀
        have hu₁5 : G.degree u₁ = 5 := hdeg5 u₁ hinc₁
        have hu₂5 : G.degree u₂ = 5 := hdeg5 u₂ hinc₂
        have ht : ∀ u : V, IncidentVF P u (Quotient.mk _ d) → G.degree u = 5 →
            transferVF5 G P u (Quotient.mk _ d) = 1 / 3 := fun u hinc hu5 ↦ by
          unfold transferVF5
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hinc, hu5, hf3⟩ h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h4f)]
        have hle := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({u₀, u₁, u₂} : Finset V))
          fun x _ _ ↦ transferVF5_nonneg G P x (Quotient.mk _ d)
        have hnot : u₀ ∉ ({u₁, u₂} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne01, hne02⟩
        rw [Finset.sum_insert hnot, Finset.sum_pair hne12,
          ht u₀ hinc₀ hu₀5, ht u₁ hinc₁ hu₁5, ht u₂ hinc₂ hu₂5] at hle
        linarith
    change 0 ≤ initChargeF P (Quotient.mk _ d) + _ - _; linarith
  · have hVF0 : ∑ u : V, transferVF5 G P u (Quotient.mk _ d) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by unfold transferVF5; rw [faceOrbitLen_mk, hf4]; simp
    have hFV0 : ∑ u : V, transferFV5 G P (Quotient.mk _ d) u = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by unfold transferFV5; rw [faceOrbitLen_mk, hf4]; simp
    have hinit : initChargeF P (Quotient.mk _ d) = 0 := by
      change (faceOrbitLen P (Quotient.mk _ d) : ℚ) - 4 = 0
      rw [faceOrbitLen_mk, hf4]; norm_num
    change 0 ≤ initChargeF P (Quotient.mk _ d) + _ - _; linarith
  · let m := faceLen P d
    have hm5 : 5 ≤ m := hf5
    have hVF_nn : (0 : ℚ) ≤ ∑ u : V, transferVF5 G P u (Quotient.mk _ d) :=
      Finset.sum_nonneg fun u _ ↦ transferVF5_nonneg G P u (Quotient.mk _ d)
    let cyc : Fin m → V := fun i ↦ ((P.facePerm ^ i.1) d).fst
    have hcyc_adj : ∀ i : Fin m, G.Adj (cyc i) (cyc ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) :=
      fun i ↦ by
        have hadj : G.Adj ((P.facePerm ^ i.1) d).fst (P.facePerm ((P.facePerm ^ i.1) d)).fst :=
          P.facePerm_snd _ ▸ (P.facePerm _).adj.symm
        have hfp_eq : P.facePerm ((P.facePerm ^ i.1) d) = (P.facePerm ^ ((i.1 + 1) % m)) d := by
          rw [← Perm.mul_apply, ← pow_succ']
          have hmod :=
            Function.iterate_mod_minimalPeriod_eq (f := P.facePerm) (x := d) (n := i.1 + 1)
          rw [← faceLen_def] at hmod; simpa only [Perm.coe_pow] using hmod.symm
        simpa only [cyc, hfp_eq] using hadj
    have h2card := card_filter_cyclic_nonconsec_le_half (by omega : 2 ≤ m)
      (fun i : Fin m ↦ G.degree (cyc i) = 3)
      (fun i hi hi1 ↦ hG.not_adj_three_vertices (hcyc_adj i) hi hi1)
    let S3 := Finset.univ.filter (fun u : V ↦ IncidentVF P u (Quotient.mk _ d) ∧ G.degree u = 3)
    have hsub : S3 ⊆ (Finset.univ.filter (fun i : Fin m ↦ G.degree (cyc i) = 3)).image cyc := by
      intro u hu; obtain ⟨⟨d', hd'_fst, hd'_orb⟩, hu3⟩ := (Finset.mem_filter.mp hu).2
      obtain ⟨n, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq (Quotient.exact hd'_orb).symm
      have hmod := Function.iterate_mod_minimalPeriod_eq (f := P.facePerm) (x := d) (n := n)
      rw [← faceLen_def] at hmod
      have hidx : cyc ⟨n % m, Nat.mod_lt _ (by omega)⟩ = ((P.facePerm ^ n) d).fst :=
        congrArg (fun x : G.Dart ↦ x.fst) (by simpa only [Perm.coe_pow] using hmod)
      exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [hidx, hd'_fst]; exact hu3⟩, hidx.trans hd'_fst⟩
    have hcard_u : 2 * S3.card ≤ m := by
      have hc := (Finset.card_le_card hsub).trans Finset.card_image_le; omega
    have hFV_eq : ∑ u : V, transferFV5 G P (Quotient.mk _ d) u = (S3.card : ℚ) * (1 / 2 : ℚ) := by
      have heq : ∀ u : V, transferFV5 G P (Quotient.mk _ d) u =
          if IncidentVF P u (Quotient.mk _ d) ∧ G.degree u = 3 then (1 / 2 : ℚ) else 0 :=
        fun u ↦ by
          unfold transferFV5; rw [faceOrbitLen_mk]
          exact if_congr ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hm5, h3⟩⟩ rfl rfl
      simp_rw [heq, sum_ite_const]; rfl
    have hinit : initChargeF P (Quotient.mk _ d) = (m : ℚ) - 4 := rfl
    change 0 ≤ initChargeF P (Quotient.mk _ d) + _ - _
    by_cases hm5_eq : m = 5
    · have hq : (S3.card : ℚ) ≤ 2 := by exact_mod_cast (by omega : S3.card ≤ 2)
      rw [hm5_eq] at hinit; norm_num at hinit; linarith
    · have h2u_q : 2 * (S3.card : ℚ) ≤ (m : ℚ) := by exact_mod_cast hcard_u
      have hm6_q : (6 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (by omega : 6 ≤ m)
      linarith

/-- **No Minimal Counterexample for `Δ = 5`.** Modified discharging rules at `Δ = 5` yield
non-negative final charges everywhere, contradicting total initial charge `-8`. -/
theorem no_isMinimalCounterexample_of_eq_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinimalCounterexample 5 G) : False := by
  classical
  have h2 := hG.isVertexConnected_two
  obtain ⟨P, _⟩ := exists_planarRotation_of_isWagnerPlanar hG.1 h2
  let _ : Fintype (FaceOrbit P) := Fintype.ofFinite _
  have hsum_V : ∑ v : V, finalChargeV5 G P v =
      (∑ v : V, initChargeV G v) + (∑ v : V, ∑ f : FaceOrbit P, transferFV5 G P f v) -
        (∑ v : V, ∑ f : FaceOrbit P, transferVF5 G P v f) := by
    have hc : ∀ g : FaceOrbit P → ℚ,
        ∑ f ∈ (@Finset.univ (FaceOrbit P) (Fintype.ofFinite _)), g f = ∑ f : FaceOrbit P, g f :=
      fun g ↦ Finset.sum_congr (by ext f; simp [@Finset.mem_univ _ (Fintype.ofFinite _)])
        fun _ _ ↦ rfl
    have heq : ∀ v : V, finalChargeV5 G P v =
        initChargeV G v + (∑ f : FaceOrbit P, transferFV5 G P f v) -
          (∑ f : FaceOrbit P, transferVF5 G P v f) := fun v ↦ by
      change initChargeV G v +
        (∑ f ∈ (@Finset.univ (FaceOrbit P) (Fintype.ofFinite _)), transferFV5 G P f v) -
        (∑ f ∈ (@Finset.univ (FaceOrbit P) (Fintype.ofFinite _)), transferVF5 G P v f) = _
      rw [hc (transferFV5 G P · v), hc (transferVF5 G P v ·)]
    simp_rw [heq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hsum_F : ∑ f : FaceOrbit P, finalChargeF5 G P f =
      (∑ f : FaceOrbit P, initChargeF P f) + (∑ f : FaceOrbit P, ∑ u : V, transferVF5 G P u f) -
        (∑ f : FaceOrbit P, ∑ u : V, transferFV5 G P f u) := by
    have heq : ∀ f : FaceOrbit P, finalChargeF5 G P f =
        initChargeF P f + (∑ u : V, transferVF5 G P u f) -
          (∑ u : V, transferFV5 G P f u) := fun _ ↦ rfl
    simp_rw [heq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hFV_comm : ∑ v : V, ∑ f : FaceOrbit P, transferFV5 G P f v =
      ∑ f : FaceOrbit P, ∑ v : V, transferFV5 G P f v := Finset.sum_comm
  have hVF_comm : ∑ v : V, ∑ f : FaceOrbit P, transferVF5 G P v f =
      ∑ f : FaceOrbit P, ∑ v : V, transferVF5 G P v f := Finset.sum_comm
  have hinit := sum_initCharge_eq_neg_eight P h2
  have hV_nn : (0 : ℚ) ≤ ∑ v : V, finalChargeV5 G P v :=
    Finset.sum_nonneg fun v _ ↦ finalChargeV5_nonneg_of_eq_five hG P h2 v
  have hF_nn : (0 : ℚ) ≤ ∑ f : FaceOrbit P, finalChargeF5 G P f :=
    Finset.sum_nonneg fun f _ ↦ finalChargeF5_nonneg_of_eq_five hG P h2 f
  linarith

/-- **`Δ = 5` Regime.** Every finite Wagner-planar graph `G` with `G.maxDegree ≤ 5` admits a
`(3 * 5 + 4)`-coloring of `G.graphPower 2`. -/
theorem colorable_graphPower_two_of_eq_five {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsWagnerPlanar) (hΔ : G.maxDegree ≤ 5) :
    (G.graphPower 2).Colorable (3 * 5 + 4) :=
  colorable_graphPower_two_of_no_minimalCounterexample
    (fun _ _ hH ↦ no_isMinimalCounterexample_of_eq_five hH) hG hΔ

end LowDegreeRegimes

/-! ### 4. Main Theorems (`Theorem 1`) -/

section MainTheorems

/-- **Main Coloring Theorem (Wagner-planar form).** For every finite Wagner-planar simple
graph `G` with `G.maxDegree ≤ Δ`, the square `G.graphPower 2` is `(3 * Δ + 4)`-colorable under
standard Lean axioms. -/
theorem colorable_graphPower_two_of_isWagnerPlanar {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hG : G.IsWagnerPlanar) (hΔ : G.maxDegree ≤ Δ) :
    (G.graphPower 2).Colorable (3 * Δ + 4) := by
  rcases (by omega : Δ ≤ 3 ∨ Δ = 4 ∨ Δ = 5 ∨ 6 ≤ Δ) with h3 | rfl | rfl | h6
  · exact colorable_graphPower_two_of_le_three h3 hΔ
  · exact colorable_graphPower_two_of_eq_four hG hΔ
  · exact colorable_graphPower_two_of_eq_five hG hΔ
  · exact colorable_graphPower_two_of_isWagnerPlanar_of_six_le h6 hG hΔ

/-- **Chromatic Number Bound (Wagner-planar form).** For every finite Wagner-planar simple
graph `G` with `G.maxDegree ≤ Δ`, `(G.graphPower 2).chromaticNumber ≤ (3 * Δ + 4 : ℕ)`. -/
theorem chromaticNumber_graphPower_two_le_of_isWagnerPlanar {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hG : G.IsWagnerPlanar) (hΔ : G.maxDegree ≤ Δ) :
    (G.graphPower 2).chromaticNumber ≤ (3 * Δ + 4 : ℕ) :=
  (colorable_graphPower_two_of_isWagnerPlanar hG hΔ).chromaticNumber_le

/-- **Main Coloring Theorem (topologically planar form).** For every finite topologically planar
simple graph `G` with `G.maxDegree ≤ Δ`, `G.graphPower 2` is `(3 * Δ + 4)`-colorable. -/
theorem colorable_graphPower_two_of_isTopologicallyPlanar {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hG : G.IsTopologicallyPlanar) (hΔ : G.maxDegree ≤ Δ) :
    (G.graphPower 2).Colorable (3 * Δ + 4) :=
  colorable_graphPower_two_of_isWagnerPlanar
    ((SimpleGraph.isTopologicallyPlanar_iff_isWagnerPlanar G).mp hG) hΔ

/-- **Chromatic Number Bound (topologically planar form).** For every finite topologically planar
simple graph `G` with `G.maxDegree ≤ Δ`, `(G.graphPower 2).chromaticNumber ≤ (3 * Δ + 4 : ℕ)`. -/
theorem chromaticNumber_graphPower_two_le_of_isTopologicallyPlanar {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hG : G.IsTopologicallyPlanar) (hΔ : G.maxDegree ≤ Δ) :
    (G.graphPower 2).chromaticNumber ≤ (3 * Δ + 4 : ℕ) :=
  (colorable_graphPower_two_of_isTopologicallyPlanar hG hΔ).chromaticNumber_le

/-- **Chromatic Number Bound (Kuratowski-planar form).** For every finite Kuratowski-planar simple
graph `G` with `G.maxDegree ≤ Δ`, `(G.graphPower 2).chromaticNumber ≤ (3 * Δ + 4 : ℕ)`. -/
theorem chromaticNumber_graphPower_two_le_of_isKuratowskiPlanar {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hG : G.IsKuratowskiPlanar) (hΔ : G.maxDegree ≤ Δ) :
    (G.graphPower 2).chromaticNumber ≤ (3 * Δ + 4 : ℕ) :=
  chromaticNumber_graphPower_two_le_of_isWagnerPlanar hG.isWagnerPlanar hΔ

/-- **Chromatic Number Bound (straight-line planar form).** For every finite straight-line planar
simple graph `G` with `G.maxDegree ≤ Δ`, `(G.graphPower 2).chromaticNumber ≤ (3 * Δ + 4 : ℕ)`. -/
theorem chromaticNumber_graphPower_two_le_of_isStraightLinePlanar {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hG : G.IsStraightLinePlanar) (hΔ : G.maxDegree ≤ Δ) :
    (G.graphPower 2).chromaticNumber ≤ (3 * Δ + 4 : ℕ) :=
  chromaticNumber_graphPower_two_le_of_isTopologicallyPlanar hG.isTopologicallyPlanar hΔ

/-- **Main Square-Coloring Theorem (`Theorem 1` of `arXiv:2105.11235v1`).** Every
finite topologically planar graph `G` satisfies
`(G.graphPower 2).chromaticNumber ≤ (3 * G.maxDegree + 4 : ℕ)`, formalized unconditionally under
standard Lean axioms (`[propext, Classical.choice, Quot.sound]`). -/
theorem main_theorem :
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTopologicallyPlanar →
        (G.graphPower 2).chromaticNumber ≤ (3 * G.maxDegree + 4 : ℕ) :=
  fun _ _ hG ↦ chromaticNumber_graphPower_two_le_of_isTopologicallyPlanar hG le_rfl

end MainTheorems

end Papers.arxiv_2105_11235
