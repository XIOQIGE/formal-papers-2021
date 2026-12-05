module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Mari E. Ortega, Rolito G. Eballe,
   "Harmonic Centrality in Some Graph Families", arXiv:2111.12239 (v2),
   https://arxiv.org/abs/2111.12239, DOI: https://doi.org/10.5281/zenodo.6396942. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2111_12239.Defs

import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Harmonic Centrality in Star, Book, and Helm Graphs

This file formalizes the closed-form unnormalized and normalized harmonic centrality formulas for
star graphs $S_m$, square book graphs $B_m = S_m \square P_2$, and helm graphs $H_m$ ($m \ge 3$),
together with the $m = 2$ boundary sharpness witnesses on $H_2$, under standard Lean axioms.

## Main declarations

- **Star graphs**: `rawHarmonic_starGraph_center`, `rawHarmonic_starGraph_leaf`,
  `harmonicCentrality_starGraph_center_univ`, `harmonicCentrality_starGraph_leaf_univ`,
  `rawHarmonic_starGraph_option_center`, `rawHarmonic_starGraph_option_leaf`,
  `harmonicCentrality_starGraph_center`, `harmonicCentrality_starGraph_leaf`,
  `harmonicCentrality_starGraph_option_of_one_le`, `harmonicCentrality_starGraph_option`.
- **Book graphs**: `rawHarmonic_squareBookGraph_spine`, `rawHarmonic_squareBookGraph_page`,
  `harmonicCentrality_squareBookGraph_spine`, `harmonicCentrality_squareBookGraph_page`,
  `harmonicCentrality_squareBookGraph`, `harmonicCentrality_starGraph_boxProd_pathGraph_two`.
- **Helm graphs**: `rawHarmonic_helmGraph_hub`, `rawHarmonic_helmGraph_rim`,
  `rawHarmonic_helmGraph_pendant`, `harmonicCentrality_helmGraph_hub`,
  `harmonicCentrality_helmGraph_rim`, `harmonicCentrality_helmGraph_pendant`,
  `harmonicCentrality_helmGraph`, `harmonicCentrality_helmGraph_two_rim`,
  `harmonicCentrality_helmGraph_two_rim_ne`, `harmonicCentrality_helmGraph_two_pendant`,
  `harmonicCentrality_helmGraph_two_pendant_ne`.

## Source correspondence

- Theorem 3.12: `harmonicCentrality_starGraph_center`, `harmonicCentrality_starGraph_leaf`,
  and unified `harmonicCentrality_starGraph_option` on `starGraph (none : Option (Fin m))`
  (plus general `1 ≤ m` and arbitrary finite-type `starGraph r` formulations).
- Theorem 3.13: `harmonicCentrality_squareBookGraph_spine`,
  `harmonicCentrality_squareBookGraph_page`, `harmonicCentrality_squareBookGraph` on
  `squareBookGraph m`, and `harmonicCentrality_starGraph_boxProd_pathGraph_two` on
  `starGraph (none : Option (Fin m)) □ pathGraph 2`.
- Theorem 3.14: `harmonicCentrality_helmGraph_hub`, `harmonicCentrality_helmGraph_rim`,
  `harmonicCentrality_helmGraph_pendant`, and unified `harmonicCentrality_helmGraph` on
  `helmGraph m` for `3 ≤ m`, together with `m = 2` sharpness witnesses
  `harmonicCentrality_helmGraph_two_rim_ne` and `harmonicCentrality_helmGraph_two_pendant_ne`.
-/

public section

namespace Papers.arxiv_2111_12239

open SimpleGraph

/-! ### Star Graphs $S_m$ -/

/-- On any finite vertex type `V`, the center `r` of `starGraph r` has unnormalized harmonic
centrality `|V| - 1`. -/
theorem rawHarmonic_starGraph_center {V : Type*} [Fintype V] (r : V) :
    (starGraph r).rawHarmonic r = (Fintype.card V : ℝ) - 1 :=
  (rawHarmonic_eq_card_sub_one_iff_isUniversal (starGraph r) r).mpr isUniversal_starGraph_self

/-- On any finite vertex type `V`, every non-center leaf `u ≠ r` of `starGraph r` has unnormalized
harmonic centrality `1 + (|V| - 2) / 2 = |V| / 2`, corresponding to distance `1` to `r` and
distance `2` to the remaining `|V| - 2` leaves. -/
theorem rawHarmonic_starGraph_leaf {V : Type*} [Fintype V] {r u : V} (hu : u ≠ r) :
    (starGraph r).rawHarmonic u = (Fintype.card V : ℝ) / 2 := by
  classical
  have hcard : 2 ≤ Fintype.card V := by
    have : Nontrivial V := ⟨u, r, hu⟩
    exact Fintype.one_lt_card
  rw [(starGraph r).rawHarmonic_eq_of_isUniversal_neighbor isUniversal_starGraph_self hu,
    degree_starGraph_of_ne_center hu]
  have hsub : Fintype.card V - 1 - 1 = Fintype.card V - 2 := by omega
  rw [hsub, Nat.cast_one, Nat.cast_sub hcard]
  norm_num
  ring

/-- On any nontrivial finite vertex type `V`, the center `r` of `starGraph r` has normalized
harmonic centrality `1`. -/
theorem harmonicCentrality_starGraph_center_univ {V : Type*} [Fintype V] [Nontrivial V] (r : V) :
    (starGraph r).harmonicCentrality r = 1 :=
  (harmonicCentrality_eq_one_iff_isUniversal (starGraph r) r).mpr isUniversal_starGraph_self

/-- On any finite vertex type `V`, every non-center leaf `u ≠ r` of `starGraph r` has normalized
harmonic centrality `|V| / (2 * (|V| - 1))`. -/
theorem harmonicCentrality_starGraph_leaf_univ {V : Type*} [Fintype V] {r u : V} (hu : u ≠ r) :
    (starGraph r).harmonicCentrality u =
      (Fintype.card V : ℝ) / (2 * ((Fintype.card V : ℝ) - 1)) := by
  classical
  have : Nontrivial V := ⟨u, r, hu⟩
  rw [(starGraph r).harmonicCentrality_eq_of_isUniversal_neighbor isUniversal_starGraph_self hu,
    degree_starGraph_of_ne_center hu, Nat.cast_one]
  ring

/-- In the star graph `starGraph (none : Option (Fin m))` of order `m + 1`, the center `none` has
unnormalized harmonic centrality `m`. -/
theorem rawHarmonic_starGraph_option_center (m : ℕ) :
    (starGraph (none : Option (Fin m))).rawHarmonic none = (m : ℝ) := by
  rw [rawHarmonic_starGraph_center]
  simp

/-- In the star graph `starGraph (none : Option (Fin m))` of order `m + 1`, every leaf `some i`
has unnormalized harmonic centrality `(m + 1) / 2`. -/
theorem rawHarmonic_starGraph_option_leaf {m : ℕ} (i : Fin m) :
    (starGraph (none : Option (Fin m))).rawHarmonic (some i) = ((m : ℝ) + 1) / 2 := by
  rw [rawHarmonic_starGraph_leaf (Option.some_ne_none i)]
  simp

/-- For `1 ≤ m`, the center vertex `none` ($u_0$) of the star graph
`starGraph (none : Option (Fin m))` has normalized harmonic centrality `1`. -/
theorem harmonicCentrality_starGraph_center {m : ℕ} (hm : 1 ≤ m) :
    (starGraph (none : Option (Fin m))).harmonicCentrality none = 1 := by
  have : Nontrivial (Option (Fin m)) := ⟨none, some ⟨0, by omega⟩, by simp⟩
  exact harmonicCentrality_starGraph_center_univ none

/-- Every leaf vertex `some i` ($u_{i+1}$) of the star graph
`starGraph (none : Option (Fin m))` has normalized harmonic centrality `(m + 1) / (2 * m)`. -/
theorem harmonicCentrality_starGraph_leaf {m : ℕ} (i : Fin m) :
    (starGraph (none : Option (Fin m))).harmonicCentrality (some i) =
      ((m : ℝ) + 1) / (2 * (m : ℝ)) := by
  rw [harmonicCentrality_starGraph_leaf_univ (Option.some_ne_none i)]
  simp

/-- Unified piecewise harmonic centrality formula for every vertex `u` of the star graph
`starGraph (none : Option (Fin m))` for `1 ≤ m`. -/
theorem harmonicCentrality_starGraph_option_of_one_le {m : ℕ} (hm : 1 ≤ m)
    (u : Option (Fin m)) :
    (starGraph (none : Option (Fin m))).harmonicCentrality u =
      match u with
      | none => 1
      | some _ => ((m : ℝ) + 1) / (2 * (m : ℝ)) := by
  cases u with
  | none => exact harmonicCentrality_starGraph_center hm
  | some i => exact harmonicCentrality_starGraph_leaf i

/-- Unified piecewise harmonic centrality formula for every vertex `u` of the star graph $S_m$
(`starGraph (none : Option (Fin m))`) of order `m + 1` with `1 < m`: `1` at the center `none`
and `(m + 1) / (2 * m)` at each leaf `some i`. -/
theorem harmonicCentrality_starGraph_option {m : ℕ} (hm : 1 < m) (u : Option (Fin m)) :
    (starGraph (none : Option (Fin m))).harmonicCentrality u =
      match u with
      | none => 1
      | some _ => ((m : ℝ) + 1) / (2 * (m : ℝ)) :=
  harmonicCentrality_starGraph_option_of_one_le (by omega) u

/-! ### Square Book Graphs $B_m = S_m \square P_2$ -/

private theorem erase_none_eq_image_some (m : ℕ) :
    (Finset.univ.erase (none : Option (Fin m))) = Finset.univ.image some := by
  ext x
  cases x <;> simp

private theorem erase_some_eq_insert_none_image_erase {m : ℕ} (i : Fin m) :
    (Finset.univ.erase (some i : Option (Fin m))) =
      insert none ((Finset.univ.erase i).image some) := by
  ext x
  cases x with
  | none => simp
  | some k => simp

/-- Every spine vertex `(none, j)` ($u_0 v_{j+1}$) of the book graph `squareBookGraph m` has
unnormalized harmonic centrality `(3 * m + 2) / 2`, arising from `m + 1` neighbors at distance `1`
and `m` opposite-page vertices at distance `2`. -/
theorem rawHarmonic_squareBookGraph_spine (m : ℕ) (j : Fin 2) :
    (squareBookGraph m).rawHarmonic (none, j) = (3 * (m : ℝ) + 2) / 2 := by
  rw [squareBookGraph_def,
    rawHarmonic_boxProd_fin_two (connected_starGraph (none : Option (Fin m))) none j,
    rawHarmonic_starGraph_option_center, erase_none_eq_image_some,
    Finset.sum_image (fun _ _ _ _ h ↦ Option.some_injective _ h)]
  have hsum :
      (∑ k : Fin m,
        ((((starGraph (none : Option (Fin m))).dist (some k) none + 1 : ℕ) : ℝ)⁻¹)) =
        (m : ℝ) * (2 : ℝ)⁻¹ := by
    have hterm : ∀ k : Fin m,
        ((((starGraph (none : Option (Fin m))).dist (some k) none + 1 : ℕ) : ℝ)⁻¹) =
          (2 : ℝ)⁻¹ := fun k ↦ by
      rw [dist_starGraph]
      simp
    simp_rw [hterm]
    simp
  rw [hsum]
  ring

/-- Every page vertex `(some i, j)` ($u_{i+1} v_{j+1}$) of the book graph `squareBookGraph m` has
unnormalized harmonic centrality `(5 * m + 10) / 6`, arising from `2` neighbors at distance `1`,
`m` vertices at distance `2`, and `m - 1` vertices at distance `3`. -/
theorem rawHarmonic_squareBookGraph_page (m : ℕ) (i : Fin m) (j : Fin 2) :
    (squareBookGraph m).rawHarmonic (some i, j) = (5 * (m : ℝ) + 10) / 6 := by
  have hm1 : 1 ≤ m := Nat.one_le_of_lt i.pos
  rw [squareBookGraph_def,
    rawHarmonic_boxProd_fin_two (connected_starGraph (none : Option (Fin m))) (some i) j,
    rawHarmonic_starGraph_option_leaf, erase_some_eq_insert_none_image_erase]
  have hnotmem : (none : Option (Fin m)) ∉ (Finset.univ.erase i).image some := by simp
  rw [Finset.sum_insert hnotmem,
    Finset.sum_image (fun _ _ _ _ h ↦ Option.some_injective _ h)]
  have hnone :
      ((((starGraph (none : Option (Fin m))).dist none (some i) + 1 : ℕ) : ℝ)⁻¹) =
        (2 : ℝ)⁻¹ := by
    rw [dist_starGraph]
    simp
  have hrest :
      (∑ k ∈ Finset.univ.erase i,
        ((((starGraph (none : Option (Fin m))).dist (some k) (some i) + 1 : ℕ) : ℝ)⁻¹)) =
        ((m : ℝ) - 1) * (3 : ℝ)⁻¹ := by
    have hcongr :
        (∑ k ∈ Finset.univ.erase i,
          ((((starGraph (none : Option (Fin m))).dist (some k) (some i) + 1 : ℕ) : ℝ)⁻¹)) =
          ∑ _k ∈ Finset.univ.erase i, (3 : ℝ)⁻¹ := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      rw [dist_starGraph]
      simp [hki]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hm1, Nat.cast_one]
  rw [hnone, hrest]
  ring

/-- Every spine vertex `(none, j)` ($u_0 v_{j+1}$) of the book graph `squareBookGraph m` of order
`2 * (m + 1)` has normalized harmonic centrality `(3 * m + 2) / (4 * m + 2)`. -/
theorem harmonicCentrality_squareBookGraph_spine (m : ℕ) (j : Fin 2) :
    (squareBookGraph m).harmonicCentrality (none, j) =
      (3 * (m : ℝ) + 2) / (4 * (m : ℝ) + 2) := by
  rw [harmonicCentrality_def, rawHarmonic_squareBookGraph_spine, card_squareBookGraph_verts]
  have hden : ((2 * m + 2 : ℕ) : ℝ) - 1 = 2 * (m : ℝ) + 1 := by
    push_cast
    ring
  have hpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < 4 * (m : ℝ) + 2 := by positivity
  rw [hden]
  field_simp
  ring

/-- Every page vertex `(some i, j)` ($u_{i+1} v_{j+1}$) of the book graph `squareBookGraph m` of
order `2 * (m + 1)` has normalized harmonic centrality `5 * (m + 2) / (6 * (2 * m + 1))`. -/
theorem harmonicCentrality_squareBookGraph_page (m : ℕ) (i : Fin m) (j : Fin 2) :
    (squareBookGraph m).harmonicCentrality (some i, j) =
      5 * ((m : ℝ) + 2) / (6 * (2 * (m : ℝ) + 1)) := by
  rw [harmonicCentrality_def, rawHarmonic_squareBookGraph_page, card_squareBookGraph_verts]
  have hden : ((2 * m + 2 : ℕ) : ℝ) - 1 = 2 * (m : ℝ) + 1 := by
    push_cast
    ring
  have hpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  rw [hden]
  field_simp
  ring

/-- Unified piecewise harmonic centrality formula for every vertex `v = (u, j)` of the book graph
$B_m$ (`squareBookGraph m`) of order `2 * (m + 1)`: `(3 * m + 2) / (4 * m + 2)` on the spine
`v.1 = none` and `5 * (m + 2) / (6 * (2 * m + 1))` on the pages `v.1 = some i`. -/
theorem harmonicCentrality_squareBookGraph (m : ℕ) (v : Option (Fin m) × Fin 2) :
    (squareBookGraph m).harmonicCentrality v =
      match v.1 with
      | none => (3 * (m : ℝ) + 2) / (4 * (m : ℝ) + 2)
      | some _ => 5 * ((m : ℝ) + 2) / (6 * (2 * (m : ℝ) + 1)) := by
  rcases v with ⟨_ | i, j⟩
  · exact harmonicCentrality_squareBookGraph_spine m j
  · exact harmonicCentrality_squareBookGraph_page m i j

/-- Unified piecewise harmonic centrality formula stated directly on the Cartesian product
`starGraph (none : Option (Fin m)) □ pathGraph 2`. -/
theorem harmonicCentrality_starGraph_boxProd_pathGraph_two (m : ℕ)
    (v : Option (Fin m) × Fin 2) :
    (starGraph (none : Option (Fin m)) □ pathGraph 2).harmonicCentrality v =
      match v.1 with
      | none => (3 * (m : ℝ) + 2) / (4 * (m : ℝ) + 2)
      | some _ => 5 * ((m : ℝ) + 2) / (6 * (2 * (m : ℝ) + 1)) := by
  rw [← squareBookGraph_eq_starGraph_boxProd_pathGraph_two]
  exact harmonicCentrality_squareBookGraph m v

/-! ### Helm Graphs $H_m$ -/

private theorem edist_helmGraph_inr_eq (m : ℕ) (k : Fin m) {x : Option (Fin m) ⊕ Fin m}
    (hx : x ≠ .inr k) :
    (helmGraph m).edist (.inr k) x = (helmGraph m).edist (.inl (some k)) x + 1 := by
  refine le_antisymm ?_ ?_
  · calc (helmGraph m).edist (.inr k) x
        ≤ (helmGraph m).edist (.inr k) (.inl (some k)) +
            (helmGraph m).edist (.inl (some k)) x := (helmGraph m).edist_triangle
      _ = 1 + (helmGraph m).edist (.inl (some k)) x := by
          rw [edist_eq_one_iff_adj.mpr (by simp)]
      _ = (helmGraph m).edist (.inl (some k)) x + 1 := add_comm _ _
  · refine le_iInf fun w ↦ ?_
    cases w with
    | nil => exact (hx rfl).elim
    | @cons _ v _ hadj w' =>
      rcases v with (_ | j) | j
      · exact False.elim (helmGraph_adj_inr_inl_none m k hadj)
      · have hkj : k = j := (helmGraph_adj_inr_inl_some m k j).mp hadj
        subst hkj
        simpa [Walk.length_cons, add_comm] using add_le_add_right (edist_le w') 1
      · exact False.elim (helmGraph_adj_inr_inr m k j hadj)

private theorem dist_helmGraph_inr_of_ne (m : ℕ) (k : Fin m) {x : Option (Fin m) ⊕ Fin m}
    (hx : x ≠ .inr k) :
    (helmGraph m).dist (.inr k) x = (helmGraph m).dist (.inl (some k)) x + 1 := by
  have h1 : (((helmGraph m).dist (.inr k) x : ℕ) : ℕ∞) = (helmGraph m).edist (.inr k) x :=
    ((connected_helmGraph m).preconnected _ _).coe_dist_eq_edist
  have h2 : (((helmGraph m).dist (.inl (some k)) x : ℕ) : ℕ∞) =
      (helmGraph m).edist (.inl (some k)) x :=
    ((connected_helmGraph m).preconnected _ _).coe_dist_eq_edist
  apply ENat.natCast_inj.mp
  rw [h1, edist_helmGraph_inr_eq m k hx, Nat.cast_add, h2, Nat.cast_one]

private theorem dist_helmGraph_to_inr_of_ne (m : ℕ) (k : Fin m) {x : Option (Fin m) ⊕ Fin m}
    (hx : x ≠ .inr k) :
    (helmGraph m).dist x (.inr k) = (helmGraph m).dist x (.inl (some k)) + 1 := by
  rw [dist_comm, dist_helmGraph_inr_of_ne m k hx, dist_comm]

private theorem dist_helmGraph_inl_some_inl_none (m : ℕ) (k : Fin m) :
    (helmGraph m).dist (.inl (some k)) (.inl none) = 1 :=
  dist_eq_one_iff_adj.mpr (by simp)

private theorem dist_helmGraph_inl_none_inl_some (m : ℕ) (k : Fin m) :
    (helmGraph m).dist (.inl none) (.inl (some k)) = 1 :=
  dist_eq_one_iff_adj.mpr (by simp)

private theorem dist_helmGraph_inr_inl_none (m : ℕ) (k : Fin m) :
    (helmGraph m).dist (.inr k) (.inl none) = 2 := by
  rw [dist_helmGraph_inr_of_ne m k Sum.inl_ne_inr, dist_helmGraph_inl_some_inl_none]

private theorem dist_helmGraph_inl_some_inl_some (m : ℕ) (k i : Fin m) :
    (helmGraph m).dist (.inl (some k)) (.inl (some i)) =
      if k = i then 0 else if (cycleGraph m).Adj k i then 1 else 2 := by
  split_ifs with hki hadj
  · subst hki
    exact dist_self
  · exact dist_eq_one_iff_adj.mpr (by simp [hadj])
  · have hne : (Sum.inl (some k) : Option (Fin m) ⊕ Fin m) ≠ .inl (some i) := by simp [hki]
    have hnadj : ¬ (helmGraph m).Adj (.inl (some k)) (.inl (some i)) := by simp [hadj]
    have hgt : 1 < (helmGraph m).dist (.inl (some k)) (.inl (some i)) :=
      ((connected_helmGraph m).preconnected _ _).one_lt_dist_of_ne_of_not_adj hne hnadj
    have h1 : (helmGraph m).Adj (.inl (some k)) (.inl none) := by simp
    have h2 : (helmGraph m).Adj (.inl none) (.inl (some i)) := by simp
    have hle : (helmGraph m).dist (.inl (some k)) (.inl (some i)) ≤ 2 := by
      simpa using dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
    omega

private theorem dist_helmGraph_inr_inl_some (m : ℕ) (k i : Fin m) :
    (helmGraph m).dist (.inr k) (.inl (some i)) =
      if k = i then 1 else if (cycleGraph m).Adj k i then 2 else 3 := by
  rw [dist_helmGraph_inr_of_ne m k Sum.inl_ne_inr, dist_helmGraph_inl_some_inl_some]
  split_ifs <;> rfl

private theorem dist_helmGraph_inr_inr (m : ℕ) (k j : Fin m) :
    (helmGraph m).dist (.inr k) (.inr j) =
      if k = j then 0 else if (cycleGraph m).Adj k j then 3 else 4 := by
  split_ifs with hkj hadj
  · subst hkj
    exact dist_self
  · have hne : (Sum.inr k : Option (Fin m) ⊕ Fin m) ≠ .inr j := by simp [hkj]
    rw [dist_helmGraph_to_inr_of_ne m j hne, dist_helmGraph_inr_inl_some,
      ite_eq_right_iff.mpr fun h ↦ (hkj h).elim, ite_eq_left_iff.mpr fun h ↦ (h hadj).elim]
  · have hne : (Sum.inr k : Option (Fin m) ⊕ Fin m) ≠ .inr j := by simp [hkj]
    rw [dist_helmGraph_to_inr_of_ne m j hne, dist_helmGraph_inr_inl_some,
      ite_eq_right_iff.mpr fun h ↦ (hkj h).elim, ite_eq_right_iff.mpr fun h ↦ (hadj h).elim]

private theorem sum_fin_by_cycleGraph_adj {m : ℕ} (hm : 3 ≤ m) (i : Fin m) (a b c : ℝ) :
    (∑ k : Fin m, (if k = i then a else if (cycleGraph m).Adj k i then b else c)) =
      a + 2 * b + ((m : ℝ) - 3) * c := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  have herase :
      (∑ k ∈ Finset.univ.erase i,
        (if k = i then a else if (cycleGraph (n + 3)).Adj k i then b else c)) =
        ∑ k ∈ Finset.univ.erase i, (if (cycleGraph (n + 3)).Adj k i then b else c) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    exact ite_eq_right_iff.mpr fun h ↦ (hki h).elim
  rw [herase, Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  have hfilt_pos :
      (Finset.univ.erase i).filter (fun k ↦ (cycleGraph (n + 3)).Adj k i) =
        (cycleGraph (n + 3)).neighborFinset i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true,
      mem_neighborFinset]
    exact ⟨fun ⟨_, hadj⟩ ↦ hadj.symm, fun hadj ↦ ⟨hadj.symm.ne, hadj.symm⟩⟩
  have hcard_pos :
      ((Finset.univ.erase i).filter (fun k ↦ (cycleGraph (n + 3)).Adj k i)).card = 2 := by
    rw [hfilt_pos, card_neighborFinset_eq_degree, cycleGraph_degree_three_le]
  have hcard_tot : (Finset.univ.erase i).card = n + 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have hpart :=
    Finset.card_filter_add_card_filter_not (s := Finset.univ.erase i)
      (fun k ↦ (cycleGraph (n + 3)).Adj k i)
  have hcard_neg :
      ((Finset.univ.erase i).filter (fun k ↦ ¬ (cycleGraph (n + 3)).Adj k i)).card = n := by
    omega
  rw [hcard_pos, hcard_neg, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- The apex vertex `.inl none` ($u_0$) of the helm graph `helmGraph m` has unnormalized harmonic
centrality `3 * m / 2`, arising from `m` rim vertices at distance `1` and `m` pendant vertices at
distance `2`. -/
theorem rawHarmonic_helmGraph_hub (m : ℕ) :
    (helmGraph m).rawHarmonic (.inl none) = 3 * (m : ℝ) / 2 := by
  rw [rawHarmonic_def, Fintype.sum_sum_type, Fintype.sum_option]
  simp only [dist_self, Nat.cast_zero, inv_zero, dist_helmGraph_inl_some_inl_none, Nat.cast_one,
    inv_one, dist_helmGraph_inr_inl_none, Nat.cast_ofNat, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- For `3 ≤ m`, every rim vertex `.inl (some i)` ($u_{i+1}$) of `helmGraph m` has unnormalized
harmonic centrality `(5 * m + 15) / 6`, arising from `4` neighbors at distance `1`, `m - 1`
vertices at distance `2`, and `m - 3` pendant vertices at distance `3`. -/
theorem rawHarmonic_helmGraph_rim {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (helmGraph m).rawHarmonic (.inl (some i)) = (5 * (m : ℝ) + 15) / 6 := by
  rw [rawHarmonic_def, Fintype.sum_sum_type, Fintype.sum_option, dist_helmGraph_inl_none_inl_some]
  have hrim :
      (∑ k : Fin m, (((helmGraph m).dist (.inl (some k)) (.inl (some i)) : ℝ))⁻¹) =
        0 + 2 * 1 + ((m : ℝ) - 3) * (2 : ℝ)⁻¹ := by
    have hcongr :
        (∑ k : Fin m, (((helmGraph m).dist (.inl (some k)) (.inl (some i)) : ℝ))⁻¹) =
          ∑ k : Fin m,
            (if k = i then (0 : ℝ) else if (cycleGraph m).Adj k i then 1 else (2 : ℝ)⁻¹) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dist_helmGraph_inl_some_inl_some]
      split_ifs <;> simp
    rw [hcongr, sum_fin_by_cycleGraph_adj hm i 0 1 (2 : ℝ)⁻¹]
  have hpend :
      (∑ k : Fin m, (((helmGraph m).dist (.inr k) (.inl (some i)) : ℝ))⁻¹) =
        1 + 2 * (2 : ℝ)⁻¹ + ((m : ℝ) - 3) * (3 : ℝ)⁻¹ := by
    have hcongr :
        (∑ k : Fin m, (((helmGraph m).dist (.inr k) (.inl (some i)) : ℝ))⁻¹) =
          ∑ k : Fin m,
            (if k = i then (1 : ℝ)
              else if (cycleGraph m).Adj k i then (2 : ℝ)⁻¹ else (3 : ℝ)⁻¹) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dist_helmGraph_inr_inl_some]
      split_ifs <;> simp
    rw [hcongr, sum_fin_by_cycleGraph_adj hm i 1 (2 : ℝ)⁻¹ (3 : ℝ)⁻¹]
  rw [hrim, hpend]
  norm_num
  ring

/-- For `3 ≤ m`, every pendant vertex `.inr j` ($v_{j+1}$) of `helmGraph m` has unnormalized
harmonic centrality `(7 * m + 17) / 12`, arising from `1` neighbor at distance `1`, `3` vertices
at distance `2`, `m - 1` vertices at distance `3`, and `m - 3` pendant vertices at distance `4`. -/
theorem rawHarmonic_helmGraph_pendant {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    (helmGraph m).rawHarmonic (.inr j) = (7 * (m : ℝ) + 17) / 12 := by
  rw [rawHarmonic_def, Fintype.sum_sum_type, Fintype.sum_option]
  have hhub : ((helmGraph m).dist (.inl none) (.inr j) : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [dist_comm, dist_helmGraph_inr_inl_none]
    norm_num
  have hrim :
      (∑ k : Fin m, (((helmGraph m).dist (.inl (some k)) (.inr j) : ℝ))⁻¹) =
        1 + 2 * (2 : ℝ)⁻¹ + ((m : ℝ) - 3) * (3 : ℝ)⁻¹ := by
    have hcongr :
        (∑ k : Fin m, (((helmGraph m).dist (.inl (some k)) (.inr j) : ℝ))⁻¹) =
          ∑ k : Fin m,
            (if k = j then (1 : ℝ)
              else if (cycleGraph m).Adj k j then (2 : ℝ)⁻¹ else (3 : ℝ)⁻¹) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dist_helmGraph_to_inr_of_ne m j Sum.inl_ne_inr, dist_helmGraph_inl_some_inl_some]
      split_ifs <;> simp
    rw [hcongr, sum_fin_by_cycleGraph_adj hm j 1 (2 : ℝ)⁻¹ (3 : ℝ)⁻¹]
  have hpend :
      (∑ k : Fin m, (((helmGraph m).dist (.inr k) (.inr j) : ℝ))⁻¹) =
        0 + 2 * (3 : ℝ)⁻¹ + ((m : ℝ) - 3) * (4 : ℝ)⁻¹ := by
    have hcongr :
        (∑ k : Fin m, (((helmGraph m).dist (.inr k) (.inr j) : ℝ))⁻¹) =
          ∑ k : Fin m,
            (if k = j then (0 : ℝ)
              else if (cycleGraph m).Adj k j then (3 : ℝ)⁻¹ else (4 : ℝ)⁻¹) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dist_helmGraph_inr_inr]
      split_ifs <;> simp
    rw [hcongr, sum_fin_by_cycleGraph_adj hm j 0 (3 : ℝ)⁻¹ (4 : ℝ)⁻¹]
  rw [hhub, hrim, hpend]
  ring

/-- For `1 ≤ m`, the apex vertex `.inl none` ($u_0$) of the helm graph `helmGraph m` of order
`2 * m + 1` has normalized harmonic centrality `3 / 4`. -/
theorem harmonicCentrality_helmGraph_hub {m : ℕ} (hm : 1 ≤ m) :
    (helmGraph m).harmonicCentrality (.inl none) = 3 / 4 := by
  rw [harmonicCentrality_def, rawHarmonic_helmGraph_hub, card_helmGraph_verts]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp
  ring

/-- For `3 ≤ m`, every rim vertex `.inl (some i)` ($u_{i+1}$) of the helm graph `helmGraph m` of
order `2 * m + 1` has normalized harmonic centrality `(5 * m + 15) / (12 * m)`. -/
theorem harmonicCentrality_helmGraph_rim {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (helmGraph m).harmonicCentrality (.inl (some i)) =
      (5 * (m : ℝ) + 15) / (12 * (m : ℝ)) := by
  rw [harmonicCentrality_def, rawHarmonic_helmGraph_rim hm i, card_helmGraph_verts]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp
  ring

/-- For `3 ≤ m`, every pendant vertex `.inr j` ($v_{j+1}$) of the helm graph `helmGraph m` of
order `2 * m + 1` has normalized harmonic centrality `(7 * m + 17) / (24 * m)`. -/
theorem harmonicCentrality_helmGraph_pendant {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    (helmGraph m).harmonicCentrality (.inr j) =
      (7 * (m : ℝ) + 17) / (24 * (m : ℝ)) := by
  rw [harmonicCentrality_def, rawHarmonic_helmGraph_pendant hm j, card_helmGraph_verts]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp
  ring

/-- Unified piecewise harmonic centrality formula for every vertex `w` of the helm graph $H_m$
(`helmGraph m`) of order `2 * m + 1` with `3 ≤ m`: `3 / 4` at the apex `.inl none`,
`(5 * m + 15) / (12 * m)` at each rim vertex `.inl (some i)`, and `(7 * m + 17) / (24 * m)` at
each pendant vertex `.inr j`. -/
theorem harmonicCentrality_helmGraph {m : ℕ} (hm : 3 ≤ m) (w : Option (Fin m) ⊕ Fin m) :
    (helmGraph m).harmonicCentrality w =
      match w with
      | .inl none => 3 / 4
      | .inl (some _) => (5 * (m : ℝ) + 15) / (12 * (m : ℝ))
      | .inr _ => (7 * (m : ℝ) + 17) / (24 * (m : ℝ)) := by
  rcases w with (_ | i) | j
  · exact harmonicCentrality_helmGraph_hub (by omega)
  · exact harmonicCentrality_helmGraph_rim hm i
  · exact harmonicCentrality_helmGraph_pendant hm j

/-! ### Degenerate `m = 2` Boundary Witnesses on `helmGraph 2` -/

/-- At `m = 2`, the rim vertex `.inl (some 0)` of `helmGraph 2` has only `1` cycle neighbor in
`cycleGraph 2` (so degree `3` rather than `4`) and normalized harmonic centrality `7 / 8`. -/
theorem harmonicCentrality_helmGraph_two_rim :
    (helmGraph 2).harmonicCentrality (.inl (some 0)) = 7 / 8 := by
  have hadj10 : (cycleGraph 2).Adj 1 0 := by
    rw [cycleGraph_two_eq_top]
    decide
  rw [harmonicCentrality_def, rawHarmonic_def, Fintype.sum_sum_type, Fintype.sum_option,
    Fin.sum_univ_two, Fin.sum_univ_two, card_helmGraph_verts, dist_helmGraph_inl_none_inl_some,
    dist_helmGraph_inl_some_inl_some, dist_helmGraph_inl_some_inl_some,
    dist_helmGraph_inr_inl_some, dist_helmGraph_inr_inl_some]
  simp [hadj10]
  norm_num

/-- Sharpness of `3 ≤ m` for rim vertices of `helmGraph m`: at `m = 2`, the rim formula
`(5 * m + 15) / (12 * m)` evaluates to `25 / 24`, differing from the actual value `7 / 8`. -/
theorem harmonicCentrality_helmGraph_two_rim_ne :
    (helmGraph 2).harmonicCentrality (.inl (some 0)) ≠
      (5 * (2 : ℝ) + 15) / (12 * (2 : ℝ)) := by
  rw [harmonicCentrality_helmGraph_two_rim]
  norm_num

/-- At `m = 2`, the pendant vertex `.inr 0` of `helmGraph 2` has normalized harmonic centrality
`7 / 12`. -/
theorem harmonicCentrality_helmGraph_two_pendant :
    (helmGraph 2).harmonicCentrality (.inr 0) = 7 / 12 := by
  have hadj10 : (cycleGraph 2).Adj 1 0 := by
    rw [cycleGraph_two_eq_top]
    decide
  have hhub : ((helmGraph 2).dist (.inl none) (.inr 0) : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [dist_comm, dist_helmGraph_inr_inl_none]
    norm_num
  have h00 : (helmGraph 2).dist (.inl (some 0)) (.inr 0) = 1 := by
    rw [dist_helmGraph_to_inr_of_ne 2 0 Sum.inl_ne_inr, dist_helmGraph_inl_some_inl_some]
    simp
  have h10 : (helmGraph 2).dist (.inl (some 1)) (.inr 0) = 2 := by
    rw [dist_helmGraph_to_inr_of_ne 2 0 Sum.inl_ne_inr, dist_helmGraph_inl_some_inl_some]
    simp [hadj10]
  rw [harmonicCentrality_def, rawHarmonic_def, Fintype.sum_sum_type, Fintype.sum_option,
    Fin.sum_univ_two, Fin.sum_univ_two, card_helmGraph_verts, hhub, h00, h10,
    dist_helmGraph_inr_inr, dist_helmGraph_inr_inr]
  simp [hadj10]
  norm_num

/-- Sharpness of `3 ≤ m` for pendant vertices of `helmGraph m`: at `m = 2`, the pendant formula
`(7 * m + 17) / (24 * m)` evaluates to `31 / 48`, differing from the actual value `7 / 12`. -/
theorem harmonicCentrality_helmGraph_two_pendant_ne :
    (helmGraph 2).harmonicCentrality (.inr 0) ≠
      (7 * (2 : ℝ) + 17) / (24 * (2 : ℝ)) := by
  rw [harmonicCentrality_helmGraph_two_pendant]
  norm_num

end Papers.arxiv_2111_12239
