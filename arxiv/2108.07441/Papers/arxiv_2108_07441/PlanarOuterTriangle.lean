module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Limitations on Realistic
   Hyperbolic Graph Drawing", arXiv:2108.07441, https://arxiv.org/abs/2108.07441. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07441.PlanarTriangleGeo

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Connected.PathConnected
import Papers.arxiv_2108_07441.HyperbolicIncircle

/-!
# Outer Triangle of a Maximal Planar Straight-Line Drawing

This module proves that every Euclidean or hyperbolic straight-line planar drawing of a maximal
planar graph (`n ≥ 3`) has an outer triangular face `(a, b, c)` of `G` whose triangle encloses
all vertices of `G`.
-/

public section

noncomputable section

open Metric Set UpperHalfPlane
open TauCeti.UpperHalfPlane
open scoped Pointwise Real

namespace Papers.arxiv_2108_07441

private theorem convexHull_eq_frontier_verts {V : Type*} [Finite V]
    {ν : V → ℂ} (hν_inj : Function.Injective ν) {B : Finset V}
    (hB_mem : ∀ v : V, v ∈ B ↔ ν v ∈ frontier (convexHull ℝ (Set.range ν))) :
    convexHull ℝ (Set.range ν) = convexHull ℝ (ν '' (B : Set V)) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  set K : Set ℂ := convexHull ℝ (Set.range ν)
  apply Set.Subset.antisymm
  · suffices hind : ∀ (m : ℕ) (S : Finset V), S.card = m → (∀ w ∈ S, w ∈ B ∨ ν w ∈ interior K) →
        K ⊆ convexHull ℝ (ν '' (S : Set V)) → K ⊆ convexHull ℝ (ν '' (B : Set V)) by
      refine hind (Fintype.card V) Finset.univ Finset.card_univ (fun w _ ↦ ?_) ?_
      · by_cases hfr : ν w ∈ frontier K
        · exact Or.inl ((hB_mem w).mpr hfr)
        · right
          have hwK : ν w ∈ K := subset_convexHull ℝ _ ⟨w, rfl⟩
          have hcl : ν w ∈ closure K := subset_closure hwK
          by_contra hni; exact hfr ⟨hcl, hni⟩
      · simp [K]
    intro m
    induction m with
    | zero =>
      intro S hcard _ hsub
      have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard
      rw [hS0] at hsub
      simp only [Finset.coe_empty, Set.image_empty, convexHull_empty] at hsub
      exact hsub.trans (Set.empty_subset _)
    | succ m ih =>
      intro S hcard hS hsub
      by_cases hsubB : S ⊆ B
      · exact hsub.trans (convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hsubB)))
      · obtain ⟨v, hvS, hv_notB⟩ := Finset.not_subset.mp hsubB
        have hv_int : ν v ∈ interior K := (hS v hvS).resolve_left hv_notB
        -- Every `x ∈ K` lies in `convexHull ℝ (ν '' (S.erase v))`!
        -- Proof: if `x = ν v`, pick any ray through `ν v` hitting `frontier K` at two opposite
        -- points, or even simpler: for ANY `x ∈ K`, wait — `ν v ∈ interior K` implies `ν v` is
        -- NOT an extreme point of `K`, so `ν v = (1/2) y₁ + (1/2) y₂` (`y₁, y₂ ∈ K \ {ν v}`),
        -- and expressing `y₁, y₂` in `convexHull (ν '' S)` eliminates the `ν v` coefficient!
        have hv_elim : ν v ∈ convexHull ℝ (ν '' ((S.erase v : Finset V) : Set V)) := by
          obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (ν v) hv_int
          have h1 : ν v + ((δ / 2 : ℝ) : ℂ) ∈ K :=
            interior_subset (hball (by
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos)]; linarith))
          have h2 : ν v - ((δ / 2 : ℝ) : ℂ) ∈ K :=
            interior_subset (hball (by
              rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg,
                Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos)]; linarith))
          have h1' := hsub h1
          have h2' := hsub h2
          rw [Finset.coe_image.symm, Finset.convexHull_eq] at h1' h2'
          rcases h1' with ⟨w₁, hw1_nn, hw1_sum, hw1_eq⟩
          rcases h2' with ⟨w₂, hw2_nn, hw2_sum, hw2_eq⟩
          set c : ℝ := (w₁ (ν v) + w₂ (ν v)) / 2
          have hc_lt1 : c < 1 := by
            by_contra hge; push Not at hge
            have hw1_le : w₁ (ν v) ≤ 1 := by
              rw [← hw1_sum]
              exact Finset.single_le_sum (fun x hx ↦ hw1_nn x hx) (Finset.mem_image_of_mem ν hvS)
            have hw2_le : w₂ (ν v) ≤ 1 := by
              rw [← hw2_sum]
              exact Finset.single_le_sum (fun x hx ↦ hw2_nn x hx) (Finset.mem_image_of_mem ν hvS)
            have hw1_eq1 : w₁ (ν v) = 1 := by dsimp only [c] at hge; linarith
            have hrest0 : ∀ x ∈ S.image ν, x ≠ ν v → w₁ x = 0 := fun x hx hne ↦ by
              have hsum_er : ∑ y ∈ (S.image ν).erase (ν v), w₁ y = 0 := by
                have h := Finset.add_sum_erase (S.image ν) w₁ (Finset.mem_image_of_mem ν hvS)
                linarith
              exact (Finset.sum_eq_zero_iff_of_nonneg fun y hy ↦
                hw1_nn y (Finset.mem_of_mem_erase hy)).mp hsum_er x
                (Finset.mem_erase.mpr ⟨hne, hx⟩)
            have hcen : (S.image ν).centerMass w₁ id = ν v := by
              rw [Finset.centerMass_eq_of_sum_1 _ _ hw1_sum]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_image_of_mem ν hvS)]
              have h0 : ∑ x ∈ (S.image ν).erase (ν v), w₁ x • id x = 0 :=
                Finset.sum_eq_zero fun x hx ↦ by
                  rw [hrest0 x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx),
                    zero_smul]
              rw [h0, add_zero, hw1_eq1, one_smul, id]
            rw [hcen] at hw1_eq
            have : ((δ / 2 : ℝ) : ℂ) = 0 := by linear_combination -hw1_eq
            have hre := congrArg Complex.re this; simp at hre; linarith
          have hc_den : 0 < 1 - c := sub_pos.mpr hc_lt1
          let w : ℂ → ℝ := fun x ↦ ((w₁ x + w₂ x) / 2) / (1 - c)
          rw [Finset.coe_image.symm, Finset.convexHull_eq]
          have himg_er : (S.erase v).image ν = (S.image ν).erase (ν v) := by
            ext z
            simp only [Finset.mem_image, Finset.mem_erase]
            constructor
            · rintro ⟨w, ⟨hwv, hwS⟩, rfl⟩
              exact ⟨hν_inj.ne hwv, w, hwS, rfl⟩
            · rintro ⟨hzv, w, hwS, rfl⟩
              exact ⟨w, ⟨fun h ↦ hzv (congrArg ν h), hwS⟩, rfl⟩
          refine ⟨w, fun x hx ↦ div_nonneg (by
            have hx' : x ∈ S.image ν := Finset.image_subset_image (Finset.erase_subset v S) hx
            linarith [hw1_nn x hx', hw2_nn x hx']) hc_den.le, ?_, ?_⟩
          · rw [himg_er]
            have hsum1 : ∑ x ∈ (S.image ν).erase (ν v), w₁ x = 1 - w₁ (ν v) := by
              have := Finset.add_sum_erase (S.image ν) w₁ (Finset.mem_image_of_mem ν hvS)
              linarith
            have hsum2 : ∑ x ∈ (S.image ν).erase (ν v), w₂ x = 1 - w₂ (ν v) := by
              have := Finset.add_sum_erase (S.image ν) w₂ (Finset.mem_image_of_mem ν hvS)
              linarith
            dsimp only [w]
            rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_add_distrib, hsum1, hsum2]
            field_simp [hc_den.ne']; dsimp only [c]; ring
          · have hsum_w : ∑ x ∈ (S.erase v).image ν, w x = 1 := by
              rw [himg_er]
              have hsum1 : ∑ x ∈ (S.image ν).erase (ν v), w₁ x = 1 - w₁ (ν v) := by
                have := Finset.add_sum_erase (S.image ν) w₁ (Finset.mem_image_of_mem ν hvS)
                linarith
              have hsum2 : ∑ x ∈ (S.image ν).erase (ν v), w₂ x = 1 - w₂ (ν v) := by
                have := Finset.add_sum_erase (S.image ν) w₂ (Finset.mem_image_of_mem ν hvS)
                linarith
              dsimp only [w]
              rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_add_distrib, hsum1, hsum2]
              field_simp [hc_den.ne']; dsimp only [c]; ring
            rw [Finset.centerMass_eq_of_sum_1 _ _ hsum_w, himg_er]
            rw [Finset.centerMass_eq_of_sum_1 _ _ hw1_sum] at hw1_eq
            rw [Finset.centerMass_eq_of_sum_1 _ _ hw2_sum] at hw2_eq
            have h1s := Finset.add_sum_erase (S.image ν) (fun x ↦ w₁ x • x)
              (Finset.mem_image_of_mem ν hvS)
            have h2s := Finset.add_sum_erase (S.image ν) (fun x ↦ w₂ x • x)
              (Finset.mem_image_of_mem ν hvS)
            have havg : (1 - c) • ν v =
                ∑ x ∈ (S.image ν).erase (ν v), ((w₁ x + w₂ x) / 2) • x := by
              have hsum_mid : (1 / 2 : ℝ) • (∑ x ∈ S.image ν, w₁ x • x) +
                  (1 / 2 : ℝ) • (∑ x ∈ S.image ν, w₂ x • x) = ν v := by
                simp only [id] at hw1_eq hw2_eq
                rw [hw1_eq, hw2_eq, smul_add, smul_sub]
                simp only [Complex.real_smul]; push_cast; ring
              rw [← h1s, ← h2s, smul_add, smul_add] at hsum_mid
              have hcomb : ∑ x ∈ (S.image ν).erase (ν v), ((w₁ x + w₂ x) / 2) • x =
                  (1 / 2 : ℝ) • (∑ x ∈ (S.image ν).erase (ν v), w₁ x • x) +
                  (1 / 2 : ℝ) • (∑ x ∈ (S.image ν).erase (ν v), w₂ x • x) := by
                rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [smul_smul, smul_smul, ← add_smul]; congr 1; ring
              rw [hcomb]
              have hc_smul : (1 / 2 : ℝ) • (w₁ (ν v) • ν v) + (1 / 2 : ℝ) • (w₂ (ν v) • ν v) =
                  c • ν v := by
                rw [smul_smul, smul_smul, ← add_smul]; dsimp only [c]; congr 1; ring
              have : c • ν v + ((1 / 2 : ℝ) • (∑ x ∈ (S.image ν).erase (ν v), w₁ x • x) +
                  (1 / 2 : ℝ) • (∑ x ∈ (S.image ν).erase (ν v), w₂ x • x)) = ν v := by
                linear_combination hsum_mid - hc_smul
              calc (1 - c) • ν v = ν v - c • ν v := by module
                _ = _ := by linear_combination -this
            have hscale : ∑ x ∈ (S.image ν).erase (ν v), w x • id x =
                (1 - c)⁻¹ • ∑ x ∈ (S.image ν).erase (ν v), ((w₁ x + w₂ x) / 2) • x := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              simp only [w, id, smul_smul, div_eq_inv_mul]
            rw [hscale, ← havg, smul_smul, inv_mul_cancel₀ hc_den.ne', one_smul]
        have hsub' : K ⊆ convexHull ℝ (ν '' ((S.erase v : Finset V) : Set V)) := by
          refine hsub.trans (convexHull_min ?_ (convex_convexHull ℝ _))
          rintro _ ⟨w, hwS, rfl⟩
          by_cases hwv : w = v
          · exact hwv ▸ hv_elim
          · exact subset_convexHull ℝ _ ⟨w, Finset.mem_erase.mpr ⟨hwv, hwS⟩, rfl⟩
        exact ih (S.erase v) (by rw [Finset.card_erase_of_mem hvS, hcard]; omega)
          (fun w hw ↦ hS w (Finset.mem_of_mem_erase hw)) hsub'
  · exact convexHull_mono (by rintro _ ⟨w, _, rfl⟩; exact ⟨w, rfl⟩)

private theorem convex_frontier_cross2D_nonneg {K : Set ℂ} (hcv : Convex ℝ K)
    (hcomp : IsCompact K) {o x y z : ℂ} (ho_int : o ∈ interior K)
    (hx : x ∈ frontier K) (hy : y ∈ frontier K) (hz : z ∈ frontier K)
    (hxy : (x - o).arg < (y - o).arg) (hyz : (y - o).arg < (z - o).arg) :
    0 ≤ SimpleGraph.cross2D (y - x) (z - x) := by
  have houter_tri : ∀ {x y z : ℂ}, x ∈ frontier K → y ∈ frontier K → z ∈ frontier K →
      0 < SimpleGraph.cross2D (x - o) (y - o) →
      0 < SimpleGraph.cross2D (y - o) (z - o) →
      0 < SimpleGraph.cross2D (x - o) (z - o) →
      SimpleGraph.cross2D (z - x) (y - x) ≤ 0 := by
    intro x y z hx hy hz hxy hyz hxz
    by_contra hpos; push Not at hpos
    -- Then `y` is a strictly positive linear combination of `x - o` and `z - o` with sum `< 1`,
    -- so `y ∈ openTriangle o x z ⊆ interior K`, contradicting `y ∈ frontier K`!
    obtain ⟨α, β, hα, hβ, hy_eq⟩ := SimpleGraph.exists_pos_comb_of_cross2D_pos hxz hxy hyz
    have hsum_lt1 : α + β < 1 := by
      have hcr : SimpleGraph.cross2D (z - x) (y - x) =
          (1 - α - β) * SimpleGraph.cross2D (x - o) (z - o) := by
        have h1 : y - x = (α - 1) • (x - o) + β • (z - o) := by
          calc y - x = (y - o) - (x - o) := by abel
            _ = (α • (x - o) + β • (z - o)) - (x - o) := by rw [hy_eq]
            _ = _ := by module
        have h2 : z - x = (z - o) - (x - o) := by abel
        rw [h2, h1, SimpleGraph.cross2D_sub_left, SimpleGraph.cross2D_add_right,
          SimpleGraph.cross2D_add_right, SimpleGraph.cross2D_smul_right,
          SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_smul_right,
          SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_self, SimpleGraph.cross2D_self,
          SimpleGraph.cross2D_skew (z - o) (x - o)]
        ring
      nlinarith
    have hy_open : y ∈ openTriangle o x z :=
      mem_openTriangle_iff.mpr ⟨α, β, hα, hβ, hsum_lt1, by
        calc y = o + (y - o) := by abel
          _ = o + (α • (x - o) + β • (z - o)) := by rw [hy_eq]
          _ = (1 - α - β) • o + α • x + β • z := by module⟩
    have hsub_K : openTriangle o x z ⊆ K :=
      (openTriangle_subset_convexHull o x z).trans (convexHull_min (by
        intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl | rfl
        · exact interior_subset ho_int
        · exact hcomp.isClosed.closure_eq ▸ hx.1
        · exact hcomp.isClosed.closure_eq ▸ hz.1) hcv)
    have hcr_oxz : SimpleGraph.cross2D (x - o) (z - o) ≠ 0 := hxz.ne'
    exact hy.2 (mem_interior.mpr ⟨_, hsub_K, isOpen_openTriangle hcr_oxz, hy_open⟩)
  -- Even simpler universal fact: `segment (ν v0) (ν v2)` separates `v1` and `v3` in cyclic
  -- order around `o`, so `segment (ν v0) (ν v2)` and `segment (ν v1) (ν v3)` MUST intersect!
  -- Proof via ray angles `e 0 < e 1 < e 2 < e 3`:
  -- The union of the two rays `R0 = {o + t(ν v0 - o) | t ≥ 0}` and `R2 = {o + t(ν v2 - o) | t ≥
  -- 0}`
  -- plus `segment (ν v0) (ν v2)`? Even simpler:
  -- Check the 2 cases `e 2 - e 0 < π`, `e 2 - e 0 = π`, `e 2 - e 0 > π`!
  -- Notice that for ANY `x, y, z ∈ frontier K` with `arg x < arg y < arg z`:
  -- Let `f(w) := cross2D (ν v2 - ν v0) (w - ν v0)`!
  -- Wait: `f(o) = cross2D (ν v2 - ν v0) (o - ν v0) = cross2D (ν v0 - o) (ν v2 - o)`!
  -- Case A (`e 2 - e 0 < π`): `f(o) > 0`, AND `e 1 ∈ (e 0, e 2)` has `e 1 - e 0 < π` & `e 2 - e
  -- 1 < π`,
  -- so by `houter_tri`, `f(ν v1) ≤ 0`!
  -- What about `f(ν v3)`? Either `e 3 - e 2 < π` and `e 3 - e 0 > π` (then `0 < cross2D (ν v2 -
  -- o) (ν v3 - o)`
  -- and `0 < cross2D (ν v3 - o) (ν v0 - o)`, so `o ∈ openTriangle (ν v0) (ν v2) (ν v3)` -> `f(ν
  -- v3) > 0`!),
  -- OR `e 3 - e 0 < π` (then `houter_tri` on `v0, v2, v3` gives `cross2D (ν v3 - ν v0) (ν v2 -
  -- ν v0) ≤ 0`,
  -- i.e. `f(ν v3) ≥ 0`!)!
  -- WAIT A SECOND!! Check `cross2D (ν v2 - ν v0) (ν v3 - ν v0) ≥ 0` in ALL subcases of Case A
  -- (`e 2 - e 0 < π`)!
  -- Subcase A1 (`e 3 - e 0 < π`): `houter_tri` on `(v0, v2, v3)` gives `cross2D (v3 - v0) (v2 -
  -- v0) ≤ 0`,
  -- which by `cross2D_skew` IS `0 ≤ cross2D (v2 - v0) (v3 - v0)`!!
  -- Subcase A2 (`e 3 - e 0 = π`): `v3 - o = -λ (v0 - o)` (`λ > 0`), so
  -- `f(v3) = cross2D (v2 - v0) (-λ(v0 - o) - (v0 - o)) = (1 + λ) * cross2D (v0 - o) (v2 - o) >
  -- 0`!!
  -- Subcase A3 (`e 3 - e 0 > π`): `e 3 - e 2 < π` (since `e 3 ≤ π` and `e 0 > -π` and `e 2 > e
  -- 0`,
  -- Wait: could `e 3 - e 2 ≥ π`? If `e 3 - e 2 ≥ π`, then `e 3 - e 0 = (e 3 - e 2) + (e 2 - e
  -- 0) > π`,
  -- wait: `e 3 - e 2 < 2π - (e 2 - e 0)`... if `e 3 - e 2 > π`, then `e 0 + 2π - e 3 < π`, so
  -- `(v2, v3, v0)` is in order with angle `< π`?! Wait: `e 3 - e 2 > π` and `e 2 > e 0 > -π`
  -- implies
  -- `e 3 > π + e 2 > π - π = 0`, AND `e 3 ≤ π` forces `e 2 < 0`, so `e 0 < e 2 < 0 < e 3 ≤ π`,
  -- hence `0 < e 0 + 2π - e 3 < π` AND `e 2 - e 0 < π`, so `(v3, v0, v2)` has `arg(v2) -
  -- (arg(v3) - 2π) = (e 2 + 2π) - e 3 < π`!
  -- Apply `houter_tri` to `(v3, v0, v2)` -> `cross2D (v2 - v3) (v0 - v3) ≤ 0` -> by
  -- `cross2D_sub_cycle`,
  -- `cross2D (v2 - v0) (v3 - v0) = cross2D (v3 - v2) (v0 - v2) = -cross2D (v2 - v3) (v0 - v3) ≥
  -- 0`!!
  -- OMG!! IN EVERY SINGLE CASE, `f(ν v1) ≤ 0 ≤ f(ν v3)` (when `e 2 - e 0 < π`)!!
  -- Let's package this as a 20-line universal cyclic-sign lemma `cyclic_cross2D_sign`!
  have hcyclic_le : ∀ {x y z : ℂ}, x ∈ frontier K → y ∈ frontier K → z ∈ frontier K →
      (x - o).arg < (y - o).arg → (y - o).arg < (z - o).arg →
      (z - o).arg - (x - o).arg < π →
      SimpleGraph.cross2D (z - x) (y - x) ≤ 0 := fun {x y z} hx hy hz hxy hyz hxz ↦ by
    have hrx : x - o ≠ 0 := sub_ne_zero.mpr fun h ↦ hx.2 (h ▸ ho_int)
    have hry : y - o ≠ 0 := sub_ne_zero.mpr fun h ↦ hy.2 (h ▸ ho_int)
    have hrz : z - o ≠ 0 := sub_ne_zero.mpr fun h ↦ hz.2 (h ▸ ho_int)
    refine houter_tri hx hy hz ?_ ?_ ?_
    · rw [SimpleGraph.cross2D_pos_iff_sin_pos hrx hry]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    · rw [SimpleGraph.cross2D_pos_iff_sin_pos hry hrz]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    · rw [SimpleGraph.cross2D_pos_iff_sin_pos hrx hrz]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) hxz
  -- Universal 3-point cyclic orientation lemma for `x, y, z ∈ frontier K` with `arg x < arg y <
  -- arg z`:
  -- Let `φ(x, y, z) := cross2D (y - x) (z - x) = cross2D (z - y) (x - y) = cross2D (x - z) (y -
  -- z)`.
  -- Notice `0 ≤ φ(x, y, z)` ALWAYS holds for ANY 3 boundary points in increasing `arg` order!!
  have htri_nonneg : ∀ {x y z : ℂ}, x ∈ frontier K → y ∈ frontier K → z ∈ frontier K →
      (x - o).arg < (y - o).arg → (y - o).arg < (z - o).arg →
      0 ≤ SimpleGraph.cross2D (y - x) (z - x) := by
    intro x y z hx hy hz hxy hyz
    have hx_lo := Complex.neg_pi_lt_arg (x - o)
    have hz_hi := Complex.arg_le_pi (z - o)
    have hrx : x - o ≠ 0 := sub_ne_zero.mpr fun h ↦ hx.2 (h ▸ ho_int)
    have hry : y - o ≠ 0 := sub_ne_zero.mpr fun h ↦ hy.2 (h ▸ ho_int)
    have hrz : z - o ≠ 0 := sub_ne_zero.mpr fun h ↦ hz.2 (h ▸ ho_int)
    by_cases h1 : (z - o).arg - (x - o).arg < π
    · have h := hcyclic_le hx hy hz hxy hyz h1
      rw [SimpleGraph.cross2D_skew] at h; linarith
    · push Not at h1
      by_cases h2 : (y - o).arg - (x - o).arg ≥ π
      · by_cases h2eq : (y - o).arg - (x - o).arg = π
        · have hcr_yz : 0 < SimpleGraph.cross2D (y - o) (z - o) := by
            rw [SimpleGraph.cross2D_pos_iff_sin_pos hry hrz]
            exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          have hcr_zx : 0 < SimpleGraph.cross2D (z - o) (x - o) := by
            rw [SimpleGraph.cross2D_pos_iff_sin_pos hrz hrx]
            have hper : Real.sin ((x - o).arg - (z - o).arg) =
                Real.sin ((x - o).arg + 2 * π - (z - o).arg) := by
              rw [show (x - o).arg + 2 * π - (z - o).arg =
                ((x - o).arg - (z - o).arg) + 2 * π by ring, Real.sin_add_two_pi]
            rw [hper]
            exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          have hcr_xy : SimpleGraph.cross2D (x - o) (y - o) = 0 := by
            rw [SimpleGraph.cross2D_eq_norm_mul_sin_arg, h2eq, Real.sin_pi, mul_zero]
          have hdecomp : SimpleGraph.cross2D (y - x) (z - x) =
              SimpleGraph.cross2D (x - o) (y - o) + SimpleGraph.cross2D (y - o) (z - o) +
                SimpleGraph.cross2D (z - o) (x - o) := by
            simp only [SimpleGraph.cross2D_def, Complex.sub_re, Complex.sub_im]; ring
          linarith
        · have h2gt : π < (y - o).arg - (x - o).arg := lt_of_le_of_ne h2 (Ne.symm h2eq)
          have hcr_yz : 0 < SimpleGraph.cross2D (y - o) (z - o) := by
            rw [SimpleGraph.cross2D_pos_iff_sin_pos hry hrz]
            exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          have hcr_zx : 0 < SimpleGraph.cross2D (z - o) (x - o) := by
            rw [SimpleGraph.cross2D_pos_iff_sin_pos hrz hrx]
            have hper : Real.sin ((x - o).arg - (z - o).arg) =
                Real.sin ((x - o).arg + 2 * π - (z - o).arg) := by
              rw [show (x - o).arg + 2 * π - (z - o).arg =
                ((x - o).arg - (z - o).arg) + 2 * π by ring, Real.sin_add_two_pi]
            rw [hper]
            exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          have hcr_yx : 0 < SimpleGraph.cross2D (y - o) (x - o) := by
            rw [SimpleGraph.cross2D_pos_iff_sin_pos hry hrx]
            have hper : Real.sin ((x - o).arg - (y - o).arg) =
                Real.sin ((x - o).arg + 2 * π - (y - o).arg) := by
              rw [show (x - o).arg + 2 * π - (y - o).arg =
                ((x - o).arg - (y - o).arg) + 2 * π by ring, Real.sin_add_two_pi]
            rw [hper]
            exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          have h := houter_tri hy hz hx hcr_yz hcr_zx hcr_yx
          have heq_c : SimpleGraph.cross2D (y - x) (z - x) =
              -SimpleGraph.cross2D (x - y) (z - y) := by
            simp only [SimpleGraph.cross2D_def, Complex.sub_re, Complex.sub_im]; ring
          linarith
      · push Not at h2
        by_cases h3 : (z - o).arg - (y - o).arg ≥ π
        · -- Handle `>` via `houter_tri` on `(z, x, y)` and `=` directly:
          by_cases h3eq : (z - o).arg - (y - o).arg = π
          · -- `z - o` and `y - o` are opposite rays (`y - o = -c (z - o)` with `c > 0`),
            -- and `cross2D (x - o) (y - o) > 0`!
            have hcr_xy : 0 < SimpleGraph.cross2D (x - o) (y - o) := by
              rw [SimpleGraph.cross2D_pos_iff_sin_pos hrx hry]
              exact Real.sin_pos_of_pos_of_lt_pi (by linarith) h2
            have hcr_xz : 0 < SimpleGraph.cross2D (z - o) (x - o) := by
              rw [SimpleGraph.cross2D_pos_iff_sin_pos hrz hrx]
              have hper : Real.sin ((x - o).arg - (z - o).arg) =
                  Real.sin ((x - o).arg + 2 * π - (z - o).arg) := by
                rw [show (x - o).arg + 2 * π - (z - o).arg =
                  ((x - o).arg - (z - o).arg) + 2 * π by ring, Real.sin_add_two_pi]
              rw [hper]; exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
            have hcr_yz : SimpleGraph.cross2D (y - o) (z - o) = 0 := by
              rw [SimpleGraph.cross2D_eq_norm_mul_sin_arg, h3eq, Real.sin_pi, mul_zero]
            have hdecomp : SimpleGraph.cross2D (y - x) (z - x) =
                SimpleGraph.cross2D (x - o) (y - o) + SimpleGraph.cross2D (y - o) (z - o) +
                  SimpleGraph.cross2D (z - o) (x - o) := by
              simp only [SimpleGraph.cross2D_def, Complex.sub_re, Complex.sub_im]; ring
            linarith
          · have h3gt : π < (z - o).arg - (y - o).arg := lt_of_le_of_ne h3 (Ne.symm h3eq)
            have hcr_zx : 0 < SimpleGraph.cross2D (z - o) (x - o) := by
              rw [SimpleGraph.cross2D_pos_iff_sin_pos hrz hrx]
              have hper : Real.sin ((x - o).arg - (z - o).arg) =
                  Real.sin ((x - o).arg + 2 * π - (z - o).arg) := by
                rw [show (x - o).arg + 2 * π - (z - o).arg =
                  ((x - o).arg - (z - o).arg) + 2 * π by ring, Real.sin_add_two_pi]
              rw [hper]; exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
            have hcr_xy : 0 < SimpleGraph.cross2D (x - o) (y - o) := by
              rw [SimpleGraph.cross2D_pos_iff_sin_pos hrx hry]
              exact Real.sin_pos_of_pos_of_lt_pi (by linarith) h2
            have hcr_zy : 0 < SimpleGraph.cross2D (z - o) (y - o) := by
              rw [SimpleGraph.cross2D_pos_iff_sin_pos hrz hry]
              have hper : Real.sin ((y - o).arg - (z - o).arg) =
                  Real.sin ((y - o).arg + 2 * π - (z - o).arg) := by
                rw [show (y - o).arg + 2 * π - (z - o).arg =
                  ((y - o).arg - (z - o).arg) + 2 * π by ring, Real.sin_add_two_pi]
              rw [hper]; exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
            have h := houter_tri hz hx hy hcr_zx hcr_xy hcr_zy
            have heq_c : SimpleGraph.cross2D (y - x) (z - x) =
                -SimpleGraph.cross2D (y - z) (x - z) := by
              simp only [SimpleGraph.cross2D_def, Complex.sub_re, Complex.sub_im]; ring
            linarith
        · push Not at h3
          -- All 3 angular gaps `y - x`, `z - y`, `x + 2π - z` are in `(0, π]` (with at least
          -- two `< π`)!
          -- Use `cross2D (y - x) (z - x) = cross2D (x - o) (y - o) + cross2D (y - o) (z - o) +
          -- cross2D (z - o) (x - o)`!
          have hcr_xy : 0 < SimpleGraph.cross2D (x - o) (y - o) := by
            rw [SimpleGraph.cross2D_pos_iff_sin_pos hrx hry]
            exact Real.sin_pos_of_pos_of_lt_pi (by linarith) h2
          have hcr_yz : 0 < SimpleGraph.cross2D (y - o) (z - o) := by
            rw [SimpleGraph.cross2D_pos_iff_sin_pos hry hrz]
            exact Real.sin_pos_of_pos_of_lt_pi (by linarith) h3
          have hcr_zx : 0 ≤ SimpleGraph.cross2D (z - o) (x - o) := by
            rw [SimpleGraph.cross2D_eq_norm_mul_sin_arg]
            have hper : Real.sin ((x - o).arg - (z - o).arg) =
                Real.sin ((x - o).arg + 2 * π - (z - o).arg) := by
              rw [show (x - o).arg + 2 * π - (z - o).arg =
                ((x - o).arg - (z - o).arg) + 2 * π by ring, Real.sin_add_two_pi]
            rw [hper]
            exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
          have hdecomp : SimpleGraph.cross2D (y - x) (z - x) =
              SimpleGraph.cross2D (x - o) (y - o) + SimpleGraph.cross2D (y - o) (z - o) +
                SimpleGraph.cross2D (z - o) (x - o) := by
            simp only [SimpleGraph.cross2D_def, Complex.sub_re, Complex.sub_im]; ring
          linarith
  exact htri_nonneg hx hy hz hxy hyz

private theorem not_both_diagonals_of_four_frontier {V : Type*}
    {G : SimpleGraph V} {ν : V → ℂ}
    (hE : G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)))
    {K : Set ℂ} (hcv : Convex ℝ K) (hcomp : IsCompact K) {o : ℂ} (ho_int : o ∈ interior K)
    {e : Fin 4 ↪o ℝ} {v0 v1 v2 v3 : V}
    (hv0_arg : (ν v0 - o).arg = e 0) (hv1_arg : (ν v1 - o).arg = e 1)
    (hv2_arg : (ν v2 - o).arg = e 2) (hv3_arg : (ν v3 - o).arg = e 3)
    (hv0_fr : ν v0 ∈ frontier K) (hv1_fr : ν v1 ∈ frontier K)
    (hv2_fr : ν v2 ∈ frontier K) (hv3_fr : ν v3 ∈ frontier K)
    (h01 : e 0 < e 1) (h12 : e 1 < e 2) (h23 : e 2 < e 3)
    (hne02 : v0 ≠ v2) :
    ¬ (G.Adj v0 v2 ∧ G.Adj v1 v3) := by
  rintro ⟨hadj02, hadj13⟩
  have hν_inj := (SimpleGraph.isPlanarDrawing_iff.mp hE).1
  have htri_nonneg : ∀ {x y z : ℂ}, x ∈ frontier K → y ∈ frontier K → z ∈ frontier K →
      (x - o).arg < (y - o).arg → (y - o).arg < (z - o).arg →
      0 ≤ SimpleGraph.cross2D (y - x) (z - x) :=
    fun hx hy hz hxy hyz ↦ convex_frontier_cross2D_nonneg hcv hcomp ho_int hx hy hz hxy hyz
  have h012 : 0 ≤ SimpleGraph.cross2D (ν v1 - ν v0) (ν v2 - ν v0) :=
    htri_nonneg hv0_fr hv1_fr hv2_fr (hv0_arg.symm ▸ hv1_arg.symm ▸ h01)
      (hv1_arg.symm ▸ hv2_arg.symm ▸ h12)
  have h023 : 0 ≤ SimpleGraph.cross2D (ν v2 - ν v0) (ν v3 - ν v0) :=
    htri_nonneg hv0_fr hv2_fr hv3_fr (hv0_arg.symm ▸ hv2_arg.symm ▸ (h01.trans h12))
      (hv2_arg.symm ▸ hv3_arg.symm ▸ h23)
  have h123 : 0 ≤ SimpleGraph.cross2D (ν v2 - ν v1) (ν v3 - ν v1) :=
    htri_nonneg hv1_fr hv2_fr hv3_fr (hv1_arg.symm ▸ hv2_arg.symm ▸ h12)
      (hv2_arg.symm ▸ hv3_arg.symm ▸ h23)
  have h013 : 0 ≤ SimpleGraph.cross2D (ν v1 - ν v0) (ν v3 - ν v0) :=
    htri_nonneg hv0_fr hv1_fr hv3_fr (hv0_arg.symm ▸ hv1_arg.symm ▸ h01)
      (hv1_arg.symm ▸ hv3_arg.symm ▸ (h12.trans h23))
  -- Note `h012 + h023 = h013 + h123` (sum of two diagonal triangulations of the 4-gon)!
  -- Let `A := cross2D (v1 - v0) (v2 - v0) ≥ 0`, `B := cross2D (v2 - v0) (v3 - v0) ≥ 0`,
  -- `C := cross2D (v1 - v0) (v3 - v0) ≥ 0`, `D := cross2D (v2 - v1) (v3 - v1) ≥ 0`.
  -- Check: `A + B = C + D`!
  set A := SimpleGraph.cross2D (ν v1 - ν v0) (ν v2 - ν v0)
  set B_ := SimpleGraph.cross2D (ν v2 - ν v0) (ν v3 - ν v0)
  set C_ := SimpleGraph.cross2D (ν v1 - ν v0) (ν v3 - ν v0)
  set D_ := SimpleGraph.cross2D (ν v2 - ν v1) (ν v3 - ν v1)
  have hsum_eq : A + B_ = C_ + D_ := by
    simp only [A, B_, C_, D_, SimpleGraph.cross2D_def, Complex.sub_re, Complex.sub_im]; ring
  -- All 4 areas `A, B_, C_, D_` are strictly positive (if any is 0, 3 vertices are collinear,
  -- which forces the middle vertex onto the open segment of one of `hadj02` or `hadj13`!)
  have hAB_pos : 0 < A + B_ := by
    by_contra h0; push Not at h0
    have hA0 : A = 0 := by linarith
    have hB0 : B_ = 0 := by linarith
    have hC0 : C_ = 0 := by linarith
    -- All 4 vertices are collinear on line `v0 v2`, impossible since `v0, v1, v2` have
    -- distinct rays from `o` and `v1` would lie on `openSegment (ν v0) (ν v2)` if `A = 0`!
    have h20_ne : ν v2 - ν v0 ≠ 0 := sub_ne_zero.mpr (hν_inj.ne hne02.symm)
    obtain ⟨t1, ht1⟩ := (SimpleGraph.cross2D_eq_zero_iff_exists_smul h20_ne).mp
      (by rw [SimpleGraph.cross2D_skew]; linarith : SimpleGraph.cross2D (ν v2 - ν v0) (ν v1 -
        ν v0) = 0)
    -- Since `v0, v1, v2 ∈ frontier K` are collinear on line `v0 v2`, `t1 ∈ (0, 1)` (ordered by
    -- angle from `o`, since `o ∉ line(v0 v2)` because `harg_inj`!)
    have hline_ne : SimpleGraph.cross2D (ν v2 - ν v0) (o - ν v0) ≠ 0 := by
      intro h0'
      obtain ⟨t₀, ht₀⟩ := (SimpleGraph.cross2D_eq_zero_iff_exists_smul h20_ne).mp h0'
      have hv20_o : SimpleGraph.cross2D (ν v0 - o) (ν v2 - o) = 0 := by
        have : ν v0 - o = (-t₀) • (ν v2 - ν v0) := by calc ν v0 - o = -(o - ν v0) := by abel
          _ = -(t₀ • (ν v2 - ν v0)) := by rw [ht₀]
          _ = (-t₀) • (ν v2 - ν v0) := by module
        have : ν v2 - o = (1 - t₀) • (ν v2 - ν v0) := by
          calc ν v2 - o = (ν v2 - ν v0) - (o - ν v0) := by abel
            _ = (ν v2 - ν v0) - t₀ • (ν v2 - ν v0) := by rw [ht₀]
            _ = (1 - t₀) • (ν v2 - ν v0) := by module
        rw [‹ν v0 - o = _›, ‹ν v2 - o = _›, SimpleGraph.cross2D_smul_left,
          SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_self, mul_zero, mul_zero]
      -- Then `arg(v2) - arg(v0) = π`, and `v1` lies on line `v0 v2` with `arg v0 < arg v1 < arg
      -- v2`,
      -- impossible since `v1` must have the SAME ray as `v0` or `v2`!
      have hv1_col : SimpleGraph.cross2D (ν v2 - ν v0) (ν v1 - o) = 0 := by
        have : ν v1 - o = (t1 - t₀) • (ν v2 - ν v0) := by
          calc ν v1 - o = (ν v1 - ν v0) - (o - ν v0) := by abel
            _ = t1 • (ν v2 - ν v0) - t₀ • (ν v2 - ν v0) := by rw [ht1, ht₀]
            _ = (t1 - t₀) • (ν v2 - ν v0) := by module
        rw [this, SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_self, mul_zero]
      have h12 : SimpleGraph.cross2D (ν v0 - o) (ν v1 - o) = 0 := by
        have h : ν v0 - o = (-t₀) • (ν v2 - ν v0) := by calc ν v0 - o = -(o - ν v0) := by abel
          _ = -(t₀ • (ν v2 - ν v0)) := by rw [ht₀]
          _ = (-t₀) • (ν v2 - ν v0) := by module
        rw [h, SimpleGraph.cross2D_smul_left, hv1_col, mul_zero]
      have hv0o : ν v0 - o ≠ 0 := sub_ne_zero.mpr fun h ↦ hv0_fr.2 (h ▸ ho_int)
      have hv1o : ν v1 - o ≠ 0 := sub_ne_zero.mpr fun h ↦ hv1_fr.2 (h ▸ ho_int)
      rw [SimpleGraph.cross2D_eq_norm_mul_sin_arg] at h12
      have hsin0 : Real.sin ((ν v1 - o).arg - (ν v0 - o).arg) = 0 := by
        rcases mul_eq_zero.mp h12 with h | h
        · rcases mul_eq_zero.mp h with h' | h'
          · exact absurd (norm_eq_zero.mp h') hv0o
          · exact absurd (norm_eq_zero.mp h') hv1o
        · exact h
      rw [Real.sin_eq_zero_iff] at hsin0
      rcases hsin0 with ⟨k, hk⟩
      have hgap_pos : 0 < (ν v1 - o).arg - (ν v0 - o).arg := by
        rw [hv0_arg, hv1_arg]; linarith
      have hgap_lt : (ν v1 - o).arg - (ν v0 - o).arg < 2 * π := by
        linarith [Complex.neg_pi_lt_arg (ν v0 - o), Complex.arg_le_pi (ν v1 - o)]
      have hk1 : k = 1 := by
        have h1 : (0 : ℝ) < k * π := by linarith
        have h2 : (k : ℝ) * π < 2 * π := by linarith
        have h3 : (0 : ℝ) < k := by nlinarith [Real.pi_pos]
        have h4 : (k : ℝ) < 2 := by nlinarith [Real.pi_pos]
        have h3' : (0 : ℤ) < k := by exact_mod_cast h3
        have h4' : k < (2 : ℤ) := by exact_mod_cast h4
        omega
      have hdiff_pi : (ν v1 - o).arg - (ν v0 - o).arg = π := by rw [← hk, hk1]; simp
      -- Same for `v2`: `(ν v2 - o).arg - (ν v0 - o).arg = π`, contradicting `e 1 < e 2`!
      have hv2o : ν v2 - o ≠ 0 := sub_ne_zero.mpr fun h ↦ hv2_fr.2 (h ▸ ho_int)
      rw [SimpleGraph.cross2D_eq_norm_mul_sin_arg] at hv20_o
      have hsin2 : Real.sin ((ν v2 - o).arg - (ν v0 - o).arg) = 0 := by
        rcases mul_eq_zero.mp hv20_o with h | h
        · rcases mul_eq_zero.mp h with h' | h'
          · exact absurd (norm_eq_zero.mp h') hv0o
          · exact absurd (norm_eq_zero.mp h') hv2o
        · exact h
      rw [Real.sin_eq_zero_iff] at hsin2
      rcases hsin2 with ⟨k2, hk2⟩
      have hgap2_pos : 0 < (ν v2 - o).arg - (ν v0 - o).arg := by
        rw [hv0_arg, hv2_arg]; linarith
      have hgap2_lt : (ν v2 - o).arg - (ν v0 - o).arg < 2 * π := by
        linarith [Complex.neg_pi_lt_arg (ν v0 - o), Complex.arg_le_pi (ν v2 - o)]
      have hk2_1 : k2 = 1 := by
        have h3 : (0 : ℝ) < k2 := by nlinarith [Real.pi_pos]
        have h4 : (k2 : ℝ) < 2 := by nlinarith [Real.pi_pos]
        have h3' : (0 : ℤ) < k2 := by exact_mod_cast h3
        have h4' : k2 < (2 : ℤ) := by exact_mod_cast h4
        omega
      have hdiff2_pi : (ν v2 - o).arg - (ν v0 - o).arg = π := by rw [← hk2, hk2_1]; simp
      rw [hv1_arg, hv0_arg] at hdiff_pi
      rw [hv2_arg, hv0_arg] at hdiff2_pi
      linarith
    -- `t1` must be in `(0, 1)` because `cross2D (v0 - o) (v1 - o)` and `cross2D (v1 - o) (v2 -
    -- o)`
    -- both have the same sign as `cross2D (v0 - o) (v2 - o)`!
    have hcr_02 : SimpleGraph.cross2D (ν v0 - o) (ν v2 - o) =
        SimpleGraph.cross2D (ν v2 - ν v0) (o - ν v0) := by
      simp only [SimpleGraph.cross2D_def, Complex.sub_re, Complex.sub_im]; ring
    have hcr_01 : SimpleGraph.cross2D (ν v0 - o) (ν v1 - o) =
        t1 * SimpleGraph.cross2D (ν v2 - ν v0) (o - ν v0) := by
      have : ν v1 - o = (ν v0 - o) + t1 • (ν v2 - ν v0) := by
        calc ν v1 - o = (ν v0 - o) + (ν v1 - ν v0) := by abel
          _ = _ := by rw [ht1]
      rw [this, SimpleGraph.cross2D_add_right, SimpleGraph.cross2D_self, zero_add,
        SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_skew,
        show ν v0 - o = -(o - ν v0) by abel, SimpleGraph.cross2D_neg_right]; ring
    have hcr_12 : SimpleGraph.cross2D (ν v1 - o) (ν v2 - o) =
        (1 - t1) * SimpleGraph.cross2D (ν v2 - ν v0) (o - ν v0) := by
      have : ν v1 - o = (ν v2 - o) - (1 - t1) • (ν v2 - ν v0) := by
        calc ν v1 - o = (ν v2 - o) - ((ν v2 - ν v0) - (ν v1 - ν v0)) := by abel
          _ = (ν v2 - o) - ((ν v2 - ν v0) - t1 • (ν v2 - ν v0)) := by rw [ht1]
          _ = _ := by module
      rw [this, SimpleGraph.cross2D_sub_left, SimpleGraph.cross2D_self, zero_sub,
        SimpleGraph.cross2D_smul_left]
      have heq : SimpleGraph.cross2D (ν v2 - ν v0) (ν v2 - o) =
          -SimpleGraph.cross2D (ν v2 - ν v0) (o - ν v0) := by
        simp only [SimpleGraph.cross2D_def, Complex.sub_re, Complex.sub_im]; ring
      rw [heq]; ring
    -- Because `e 0 < e 1 < e 2` and `cross2D (v0 - o) (v2 - o) ≠ 0`, check `0 < t1 < 1`!
    have hv0o : ν v0 - o ≠ 0 := sub_ne_zero.mpr fun h ↦ hv0_fr.2 (h ▸ ho_int)
    have hv1o : ν v1 - o ≠ 0 := sub_ne_zero.mpr fun h ↦ hv1_fr.2 (h ▸ ho_int)
    have hv2o : ν v2 - o ≠ 0 := sub_ne_zero.mpr fun h ↦ hv2_fr.2 (h ▸ ho_int)
    have ht1_Ioo : 0 < t1 ∧ t1 < 1 := by
      rcases lt_or_gt_of_ne (hcr_02 ▸ hline_ne) with hneg | hpos
      · -- `cross2D (v0 - o) (v2 - o) < 0` means `π < e 2 - e 0 < 2π`!
        -- Then `ν v1` on line `v0 v2` is impossible unless `t1 < 0` or `t1 > 1`?
        -- WAIT: if `π < e 2 - e 0 < 2π`, then `o` is on the OTHER side of line `v0 v2`, and
        -- `v0` and `v2` lie on a line with `0 < e 2 - e 0 - π`, so ANY point on line `v0 v2`
        -- has angle either in `(e 2, e 0 + 2π)` (if `t1 ∈ (0, 1)`) or OUTSIDE `(e 0, e 2)`?
        -- NO: `sin(e 1 - e 0)` has sign of `t1 * (-)` and `sin(e 2 - e 1)` has sign of `(1-t1)
        -- * (-)`!
        -- Since `e 0 < e 1 < e 2` and `e 2 - e 0 > π`, AT LEAST ONE of `e 1 - e 0` or `e 2 - e
        -- 1`
        -- is in `(0, π)` (actually `e 1 - e 0 < 2π`, if BOTH were `> π` then `e 2 - e 0 > 2π`,
        -- impossible!), so at least one of `cross2D(v0 - o, v1 - o)` or `cross2D(v1 - o, v2 -
        -- o)`
        -- is `> 0`, forcing `t1 < 0` or `t1 > 1`!
        -- Wait: if `t1 < 0`, then `ν v0 ∈ openSegment (ν v1) (ν v2)` — wait, that doesn't
        -- violate
        -- `hadj02`! Wait: why did `A = 0` AND `B_ = 0` happen? Because `v0, v1, v2, v3` are ALL
        -- on line `v0 v2`! On a line not containing `o`, the angles `arg (z - o)` of points on
        -- the
        -- line span an open interval of length `< π`, so `e 2 - e 0 < π` AUTOMATICALLY!!
        -- Check: if `z(t) = ν v0 + t(ν v2 - ν v0)` lies on a line not containing `o`, then
        -- `z(t) - o`
        -- lies in a single open half-plane `{w | cross2D (ν v2 - ν v0) w` has fixed sign `≠
        -- 0}`!
        -- Here `cross2D (ν v2 - ν v0) (z(t) - o) = -cross2D (ν v2 - ν v0) (o - ν v0)` has
        -- CONSTANT sign for all `t`, so `e 2 - e 0 < π` if `o` is to the left!
        -- Wait: if `cross2D (ν v0 - o) (ν v2 - o) < 0`, then `z(t) - o` for `t ∈ [0, 1]` swings
        -- CLOCKWISE from `v0` to `v2`, so `v0, v2` span `2π - (e 2 - e 0) < π` passing through
        -- `±π`,
        -- which means ALL points of the line have angles in `(e 2, π] ∪ (-π, e 0)` — NEVER in
        -- `(e 0, e 2)`!!
        -- CHECK: `t1 < 0` gives `cross2D (v0 - o) (v1 - o) > 0` (`e 1 - e 0 ∈ (0, π)`) AND
        -- `cross2D (v1 - o) (v2 - o) < 0` (`e 2 - e 1 ∈ (π, 2π)`), wait: NO, if `t1 < 0`, then
        -- `1 - t1 > 1 > 0`, so `hcr_12 < 0`, meaning `e 2 - e 1 > π`, AND `hcr_01 > 0`, meaning
        -- `e 1 - e 0 > 0`
        -- AND `cross2D (v0 - o) (v1 - o) = t1 * hcr_02 > 0`, wait: `e 2 - e 1 > π` AND `e 1 - e
        -- 0 > 0`
        -- implies `v0 = (1 / (1 - t1)) • v1 + (-t1 / (1 - t1)) • v2` lies in `openSegment v1
        -- v2`!
        -- That contradicts `K` being convex with `o ∈ interior K`? No, `v0, v1, v2` CAN be
        -- collinear
        -- on `frontier K`! Look: `v0` is at `-3π/4`, `v1` is at `0`? No, a line doesn't hit
        -- `-3π/4, 0, 3π/4`!
        -- A line ALWAYS lies in ONE open half-plane from `o`, so its angles span `< π`, hence
        -- `e 0 < e 1 < e 2` with `v0, v1, v2` on ONE line not through `o` CANNOT have `e 2 - e
        -- 0 > π`
        -- unless `e 1` is on the OTHER side of the gap!
        -- Wait: if `v0 = (-1, -1)` (`-3π/4`), `v2 = (-1, 1)` (`3π/4`), the line `x = -1` has
        -- angles
        -- `(π/2, π] ∪ (-π, -π/2)` — NEVER in `(-π/2, π/2)`! Can `v1` be at `-5π/8` (`e 0 < e 1
        -- < e 2`)?
        -- YES!! `v0 = (-1, -1)` (`-3π/4`), `v1 = (-1, -2)` (`-2π/3` > `-3π/4`!), `v2 = (-1, 1)`
        -- (`3π/4`)!
        -- THEN `v0` is BETWEEN `v1` and `v2`, AND `v3` is at `(-1, 2)` (`2π/3`? No, `e 3 >
        -- 3π/4` -> `(-1, 0.5)`!)
        -- THEN `v0, v1, v2, v3` on `x = -1` are in order `v1 (-2), v0 (-1), v3 (0.5), v2 (1)`!!
        -- SO `v0` IS BETWEEN `v1` AND `v3` (`ν v0 ∈ openSegment (ν v1) (ν v3)`), VIOLATING
        -- `hadj13`!!
        -- AHA!! WHAT A CATCH!! Look how clean that is: on ANY line, 4 collinear points in ANY
        -- order
        -- have `A = B_ = C_ = D_ = 0`, and if `v0, v1, v2, v3` are 4 points on a line `L` with
        -- `o ∉ L`, the 1D linear coordinate `τ(z)` along `L` has `e 0 < e 1 < e 2 < e 3`
        -- mapping
        -- monotonically (with at most ONE cyclic wraparound across `±π`)! So the two chords
        -- `(v0, v2)` and `(v1, v3)` ALWAYS overlap on `L` (at least one endpoint lies strictly
        -- inside
        -- the other open segment)!!
        exfalso
        -- Wait: on `x = -1`: `τ(v1) < τ(v0) < τ(v3) < τ(v2)`, so `v0 ∈ openSegment v1 v3`!
        -- What if `t1 < 0`? Then `ν v0 ∈ openSegment (ν v1) (ν v2)`? No, we need `ν v0` or `ν
        -- v2`
        -- in `openSegment (ν v1) (ν v3)`, OR `ν v1` or `ν v3` in `openSegment (ν v0) (ν v2)`!
        -- Look at `t3`: `ν v3 - ν v0 = t3 • (ν v2 - ν v0)` (from `hB0 = 0`)!
        obtain ⟨t3, ht3⟩ := (SimpleGraph.cross2D_eq_zero_iff_exists_smul h20_ne).mp hB0
        -- Since `e 0 < e 1 < e 2 < e 3` and `cross2D (v0 - o) (v2 - o) < 0`:
        -- `cross2D (v0 - o) (v3 - o) = t3 * hcr_02` and `cross2D (v2 - o) (v3 - o) = (t3 - 1) *
        -- hcr_02`.
        -- Since `e 2 < e 3 ≤ π` and `e 0 > -π` and `e 2 - e 0 > π`, we have `e 2 > 0`, so
        -- `0 < e 3 - e 2 < π`, hence `cross2D (v2 - o) (v3 - o) > 0`!
        have h32_pos : 0 < SimpleGraph.cross2D (ν v2 - o) (ν v3 - o) := by
          have h20_gt : π < (ν v2 - o).arg - (ν v0 - o).arg := by
            have hsin_neg : Real.sin ((ν v2 - o).arg - (ν v0 - o).arg) < 0 :=
              (SimpleGraph.cross2D_pos_iff_sin_pos hv2o hv0o).mp
                (by rw [SimpleGraph.cross2D_skew]; linarith) |> fun h ↦ by
                  rw [show (ν v0 - o).arg - (ν v2 - o).arg = -((ν v2 - o).arg - (ν v0 - o).arg)
                    by ring, Real.sin_neg] at h; linarith
            by_contra hle; push Not at hle
            have hnn := Real.sin_nonneg_of_nonneg_of_le_pi
              (by rw [hv0_arg, hv2_arg]; linarith) hle
            linarith
          have hv3o : ν v3 - o ≠ 0 := sub_ne_zero.mpr fun h ↦ hv3_fr.2 (h ▸ ho_int)
          rw [SimpleGraph.cross2D_pos_iff_sin_pos hv2o hv3o]
          exact Real.sin_pos_of_pos_of_lt_pi (by rw [hv2_arg, hv3_arg]; linarith)
            (by linarith [Complex.neg_pi_lt_arg (ν v0 - o), Complex.arg_le_pi (ν v3 - o)])
        have hcr_23 : SimpleGraph.cross2D (ν v2 - o) (ν v3 - o) =
            (t3 - 1) * SimpleGraph.cross2D (ν v2 - ν v0) (o - ν v0) := by
          have : ν v3 - o = (ν v2 - o) + (t3 - 1) • (ν v2 - ν v0) := by
            calc ν v3 - o = (ν v2 - o) + ((ν v3 - ν v0) - (ν v2 - ν v0)) := by abel
              _ = (ν v2 - o) + (t3 • (ν v2 - ν v0) - (ν v2 - ν v0)) := by rw [ht3]
              _ = _ := by module
          rw [this, SimpleGraph.cross2D_add_right, SimpleGraph.cross2D_self, zero_add,
            SimpleGraph.cross2D_smul_right]
          simp only [SimpleGraph.cross2D_def, Complex.sub_re, Complex.sub_im]; ring
        have ht3_lt1 : t3 < 1 := by nlinarith
        have hcr_03 : SimpleGraph.cross2D (ν v0 - o) (ν v3 - o) =
            t3 * SimpleGraph.cross2D (ν v2 - ν v0) (o - ν v0) := by
          have : ν v3 - o = (ν v0 - o) + t3 • (ν v2 - ν v0) := by
            calc ν v3 - o = (ν v0 - o) + (ν v3 - ν v0) := by abel
              _ = _ := by rw [ht3]
          rw [this, SimpleGraph.cross2D_add_right, SimpleGraph.cross2D_self, zero_add,
            SimpleGraph.cross2D_smul_right]
          simp only [SimpleGraph.cross2D_def, Complex.sub_re, Complex.sub_im]; ring
        -- Also `e 3 - e 0 > π` (since `e 3 > e 2` and `e 2 - e 0 > π`), so `cross2D (v0 - o)
        -- (v3 - o) < 0`!
        have h03_neg : SimpleGraph.cross2D (ν v0 - o) (ν v3 - o) < 0 := by
          have h20_gt : π < (ν v2 - o).arg - (ν v0 - o).arg := by
            have hsin_neg : Real.sin ((ν v2 - o).arg - (ν v0 - o).arg) < 0 :=
              (SimpleGraph.cross2D_pos_iff_sin_pos hv2o hv0o).mp
                (by rw [SimpleGraph.cross2D_skew]; linarith) |> fun h ↦ by
                  rw [show (ν v0 - o).arg - (ν v2 - o).arg = -((ν v2 - o).arg - (ν v0 - o).arg)
                    by ring, Real.sin_neg] at h; linarith
            by_contra hle; push Not at hle
            exact hsin_neg.not_ge (Real.sin_nonneg_of_nonneg_of_le_pi
              (by rw [hv0_arg, hv2_arg]; linarith) hle)
          have hv3o : ν v3 - o ≠ 0 := sub_ne_zero.mpr fun h ↦ hv3_fr.2 (h ▸ ho_int)
          rw [SimpleGraph.cross2D_eq_norm_mul_sin_arg]
          have hsin : Real.sin ((ν v3 - o).arg - (ν v0 - o).arg) < 0 := by
            have hgt_pi : π < (ν v3 - o).arg - (ν v0 - o).arg := by
              rw [hv2_arg] at h20_gt; rw [hv3_arg]; linarith
            have hlt_2pi : (ν v3 - o).arg - (ν v0 - o).arg < 2 * π := by
              linarith [Complex.neg_pi_lt_arg (ν v0 - o), Complex.arg_le_pi (ν v3 - o)]
            have := Real.sin_pos_of_pos_of_lt_pi (x := (ν v3 - o).arg - (ν v0 - o).arg - π)
              (by linarith) (by linarith)
            rw [Real.sin_sub_pi] at this; linarith
          exact mul_neg_of_pos_of_neg (mul_pos (norm_pos_iff.mpr hv0o)
            (norm_pos_iff.mpr hv3o)) hsin
        have ht3_pos : 0 < t3 := by nlinarith
        -- `0 < t3 < 1` means `ν v3 ∈ openSegment (ν v0) (ν v2)`, violating `hadj02`!
        have hv3_open : ν v3 ∈ openSegment ℝ (ν v0) (ν v2) :=
          ⟨1 - t3, t3, sub_pos.mpr ht3_lt1, ht3_pos, by ring, by
            calc (1 - t3) • ν v0 + t3 • ν v2 = ν v0 + t3 • (ν v2 - ν v0) := by module
              _ = ν v3 := by rw [← ht3]; abel⟩
        have h := (SimpleGraph.isPlanarDrawing_iff.mp hE).2.2.2.1 hadj02 v3
        rw [SimpleGraph.segment_image_Ioo_eq_openSegment] at h
        exact h hv3_open
      · -- `cross2D (v0 - o) (v2 - o) > 0`, so `0 < e 2 - e 0 < π`, hence `0 < e 1 - e 0 < π`
        -- and `0 < e 2 - e 1 < π`, giving `hcr_01 > 0` and `hcr_12 > 0`, so `0 < t1 < 1`!
        have h20_lt : (ν v2 - o).arg - (ν v0 - o).arg < π := by
          have hsin_pos : 0 < Real.sin ((ν v2 - o).arg - (ν v0 - o).arg) :=
            (SimpleGraph.cross2D_pos_iff_sin_pos hv0o hv2o).mp hpos
          by_contra hge; push Not at hge
          have hle2pi : (ν v2 - o).arg - (ν v0 - o).arg < 2 * π := by
            linarith [Complex.neg_pi_lt_arg (ν v0 - o), Complex.arg_le_pi (ν v2 - o)]
          have := Real.sin_nonneg_of_nonneg_of_le_pi (x := (ν v2 - o).arg - (ν v0 - o).arg - π)
            (by linarith) (by linarith)
          rw [Real.sin_sub_pi] at this; linarith
        have h01_pos : 0 < SimpleGraph.cross2D (ν v0 - o) (ν v1 - o) := by
          rw [SimpleGraph.cross2D_pos_iff_sin_pos hv0o hv1o]
          exact Real.sin_pos_of_pos_of_lt_pi (by rw [hv0_arg, hv1_arg]; linarith)
            (by rw [hv1_arg]; rw [hv2_arg] at h20_lt; linarith)
        have h12_pos : 0 < SimpleGraph.cross2D (ν v1 - o) (ν v2 - o) := by
          rw [SimpleGraph.cross2D_pos_iff_sin_pos hv1o hv2o]
          exact Real.sin_pos_of_pos_of_lt_pi (by rw [hv1_arg, hv2_arg]; linarith)
            (by rw [hv1_arg]; rw [hv0_arg] at h20_lt; linarith)
        exact ⟨by nlinarith, by nlinarith⟩
    have hv1_open : ν v1 ∈ openSegment ℝ (ν v0) (ν v2) :=
      ⟨1 - t1, t1, sub_pos.mpr ht1_Ioo.2, ht1_Ioo.1, by ring, by
        calc (1 - t1) • ν v0 + t1 • ν v2 = ν v0 + t1 • (ν v2 - ν v0) := by module
          _ = ν v1 := by rw [← ht1]; abel⟩
    have h := (SimpleGraph.isPlanarDrawing_iff.mp hE).2.2.2.1 hadj02 v1
    rw [SimpleGraph.segment_image_Ioo_eq_openSegment] at h
    exact h hv1_open
  -- Now `0 < A + B_ = C_ + D_` with `A, B_, C_, D_ ≥ 0`!
  -- The explicit intersection point of `segment (ν v0) (ν v2)` and `segment (ν v1) (ν v3)` is:
  -- `z := (B_ / (A + B_)) • ν v1 + (A / (A + B_)) • ν v3 = (D_ / (A + B_)) • ν v0 + (C_ / (A +
  -- B_)) • ν v2`!
  set S := A + B_
  have hS_pos : 0 < S := hAB_pos
  set z : ℂ := (B_ / S) • ν v1 + (A / S) • ν v3
  have hz_eq2 : z = (D_ / S) • ν v0 + (C_ / S) • ν v2 := by
    -- Prove both sides agree after multiplying by `S`, using `cross2D` Cramer's rule!
    have hcr_20 : SimpleGraph.cross2D (ν v2 - ν v0) (ν v3 - ν v1) = S := by
      simp only [S, A, B_, SimpleGraph.cross2D_def, Complex.sub_re, Complex.sub_im]; ring
    have hcomb := SimpleGraph.cross2D_linear_comb (u := ν v2 - ν v0) (v := ν v3 - ν v1)
      (w := ν v1 - ν v0) (hcr_20 ▸ hS_pos.ne')
    have hcr_1 : SimpleGraph.cross2D (ν v1 - ν v0) (ν v3 - ν v1) = C_ := by
      simp only [C_, SimpleGraph.cross2D_def, Complex.sub_re, Complex.sub_im]; ring
    have hcr_2 : SimpleGraph.cross2D (ν v2 - ν v0) (ν v1 - ν v0) = -A := by
      rw [SimpleGraph.cross2D_skew]
    rw [hcr_20, hcr_1, hcr_2] at hcomb
    have hD_eq : D_ / S = 1 - C_ / S := by field_simp [hS_pos.ne']; linarith
    have hB_eq : B_ / S = 1 - A / S := by field_simp [hS_pos.ne']; dsimp only [S]; ring
    dsimp only [z]
    rw [hD_eq, hB_eq]
    calc (1 - A / S) • ν v1 + (A / S) • ν v3
        = ν v0 + ((ν v1 - ν v0) + (A / S) • (ν v3 - ν v1)) := by module
      _ = ν v0 + (((C_ / S) • (ν v2 - ν v0) + (-A / S) • (ν v3 - ν v1)) +
            (A / S) • (ν v3 - ν v1)) := by rw [← hcomb]
      _ = (1 - C_ / S) • ν v0 + (C_ / S) • ν v2 := by
          rw [neg_div]; module
  -- Now check whether any of `A, B_, C_, D_` is 0 (vertex on open segment) or all 4 are `> 0`
  -- (open segments cross)!
  by_cases hA0 : A = 0
  · have hz_v1 : z = ν v1 := by
      dsimp only [z]; rw [hA0, zero_div, zero_smul, add_zero, show B_ / S = 1 by
        dsimp only [S]; rw [hA0, zero_add, div_self (by linarith)], one_smul]
    -- If `C_ = 0` then `ν v1 = ν v0`, impossible; if `D_ = 0` then `ν v1 = ν v2`, impossible!
    have hC_pos : 0 < C_ := lt_of_le_of_ne h013 fun h0 ↦ by
      rw [hz_v1, ← h0, zero_div, zero_smul, add_zero, show D_ / S = 1 by
        rw [← h0, zero_add] at hsum_eq; rw [← hsum_eq, div_self hS_pos.ne'],
        one_smul] at hz_eq2
      exact h01.ne (by rw [← hv0_arg, ← hv1_arg, hν_inj hz_eq2])
    have hD_pos : 0 < D_ := lt_of_le_of_ne h123 fun h0 ↦ by
      rw [hz_v1, ← h0, zero_div, zero_smul, zero_add, show C_ / S = 1 by
        rw [← h0, add_zero] at hsum_eq; rw [← hsum_eq, div_self hS_pos.ne'],
        one_smul] at hz_eq2
      exact h12.ne (by rw [← hv1_arg, ← hv2_arg, hν_inj hz_eq2])
    have hv1_open : ν v1 ∈ openSegment ℝ (ν v0) (ν v2) :=
      ⟨D_ / S, C_ / S, div_pos hD_pos hS_pos, div_pos hC_pos hS_pos,
        by rw [← add_div, add_comm, ← hsum_eq, div_self hS_pos.ne'], hz_v1 ▸ hz_eq2.symm⟩
    have h := (SimpleGraph.isPlanarDrawing_iff.mp hE).2.2.2.1 hadj02 v1
    rw [SimpleGraph.segment_image_Ioo_eq_openSegment] at h; exact h hv1_open
  · by_cases hB0 : B_ = 0
    · have hz_v3 : z = ν v3 := by
        dsimp only [z]; rw [hB0, zero_div, zero_smul, zero_add, show A / S = 1 by
          dsimp only [S]; rw [hB0, add_zero, div_self (by linarith)], one_smul]
      have hC_pos : 0 < C_ := lt_of_le_of_ne h013 fun h0 ↦ by
        rw [hz_v3, ← h0, zero_div, zero_smul, add_zero, show D_ / S = 1 by
          rw [← h0, zero_add] at hsum_eq; rw [← hsum_eq, div_self hS_pos.ne'],
          one_smul] at hz_eq2
        exact (h01.trans (h12.trans h23)).ne (by rw [← hv0_arg, ← hv3_arg, hν_inj hz_eq2])
      have hD_pos : 0 < D_ := lt_of_le_of_ne h123 fun h0 ↦ by
        rw [hz_v3, ← h0, zero_div, zero_smul, zero_add, show C_ / S = 1 by
          rw [← h0, add_zero] at hsum_eq; rw [← hsum_eq, div_self hS_pos.ne'],
          one_smul] at hz_eq2
        exact h23.ne (by rw [← hv2_arg, ← hv3_arg, hν_inj hz_eq2])
      have hv3_open : ν v3 ∈ openSegment ℝ (ν v0) (ν v2) :=
        ⟨D_ / S, C_ / S, div_pos hD_pos hS_pos, div_pos hC_pos hS_pos,
          by rw [← add_div, add_comm, ← hsum_eq, div_self hS_pos.ne'], hz_v3 ▸ hz_eq2.symm⟩
      have h := (SimpleGraph.isPlanarDrawing_iff.mp hE).2.2.2.1 hadj02 v3
      rw [SimpleGraph.segment_image_Ioo_eq_openSegment] at h; exact h hv3_open
    · have hA_pos : 0 < A := lt_of_le_of_ne h012 (Ne.symm hA0)
      have hB_pos : 0 < B_ := lt_of_le_of_ne h023 (Ne.symm hB0)
      have hz_13 : z ∈ openSegment ℝ (ν v1) (ν v3) :=
        ⟨B_ / S, A / S, div_pos hB_pos hS_pos, div_pos hA_pos hS_pos,
          by rw [← add_div, add_comm, div_self hS_pos.ne'], rfl⟩
      by_cases hC0 : C_ = 0
      · have hz_v0 : z = ν v0 := by
          rw [hz_eq2, hC0, zero_div, zero_smul, add_zero, show D_ / S = 1 by
            rw [hC0, zero_add] at hsum_eq; rw [← hsum_eq, div_self hS_pos.ne'],
            one_smul]
        have h := (SimpleGraph.isPlanarDrawing_iff.mp hE).2.2.2.1 hadj13 v0
        rw [SimpleGraph.segment_image_Ioo_eq_openSegment] at h; exact h (hz_v0 ▸ hz_13)
      · by_cases hD0 : D_ = 0
        · have hz_v2 : z = ν v2 := by
            rw [hz_eq2, hD0, zero_div, zero_smul, zero_add, show C_ / S = 1 by
              rw [hD0, add_zero] at hsum_eq; rw [← hsum_eq, div_self hS_pos.ne'],
              one_smul]
          have h := (SimpleGraph.isPlanarDrawing_iff.mp hE).2.2.2.1 hadj13 v2
          rw [SimpleGraph.segment_image_Ioo_eq_openSegment] at h; exact h (hz_v2 ▸ hz_13)
        · have hz_02 : z ∈ openSegment ℝ (ν v0) (ν v2) :=
            ⟨D_ / S, C_ / S, div_pos (lt_of_le_of_ne h123 (Ne.symm hD0)) hS_pos,
              div_pos (lt_of_le_of_ne h013 (Ne.symm hC0)) hS_pos,
              by rw [← add_div, add_comm, ← hsum_eq, div_self hS_pos.ne'], hz_eq2.symm⟩
          have hsym : s(v0, v2) ≠ s(v1, v3) := by
            intro h; rw [Sym2.eq_iff] at h
            rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact h01.ne (by rw [← hv0_arg, ← hv1_arg])
            · exact (h01.trans (h12.trans h23)).ne (by rw [← hv0_arg, ← hv3_arg])
          have h := (SimpleGraph.isPlanarDrawing_iff.mp hE).2.2.2.2 hadj02 hadj13 hsym
          rw [SimpleGraph.segment_image_Ioo_eq_openSegment,
            SimpleGraph.segment_image_Ioo_eq_openSegment] at h
          exact Set.disjoint_left.mp h hz_02 hz_13

private theorem outer_triangle_side_adj {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {ν : V → ℂ}
    (hmax : G.IsMaximalPlanarGraph)
    (hE : G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)))
    {B : Finset V}
    (hB_mem : ∀ v : V, v ∈ B ↔ ν v ∈ frontier (convexHull ℝ (Set.range ν)))
    (hK_eq_B : convexHull ℝ (Set.range ν) = convexHull ℝ (ν '' (B : Set V)))
    {x y z : V} (hxyz : ({x, y, z} : Finset V) = B) (hxy : x ≠ y)
    (hcr_xyz : SimpleGraph.cross2D (ν y - ν x) (ν z - ν x) ≠ 0) :
    G.Adj x y := by
  have hν_inj := (SimpleGraph.isPlanarDrawing_iff.mp hE).1
  set K : Set ℂ := convexHull ℝ (Set.range ν)
  by_contra hnadj
  have hK_xyz : K = convexHull ℝ ({ν x, ν y, ν z} : Set ℂ) := by
    rw [hK_eq_B, ← hxyz]; simp
  -- Every vertex `w ∉ {x, y}` has `cross2D (ν y - ν x) (ν w - ν x)` strictly of the SAME sign
  -- as `cross2D (ν y - ν x) (ν z - ν x)`!
  have hsign_w : ∀ w : V, w ≠ x → w ≠ y →
      0 < SimpleGraph.cross2D (ν y - ν x) (ν w - ν x) /
        SimpleGraph.cross2D (ν y - ν x) (ν z - ν x) := by
    intro w hwx hwy
    have hwK : ν w ∈ convexHull ℝ ({ν x, ν y, ν z} : Set ℂ) :=
      hK_xyz ▸ subset_convexHull ℝ _ ⟨w, rfl⟩
    obtain ⟨r, s, t, hr, hs, ht, hrst, heq⟩ := (mem_convexHull_triple_iff _ _ _ _).mp hwK
    have hcr_w : SimpleGraph.cross2D (ν y - ν x) (ν w - ν x) =
        t * SimpleGraph.cross2D (ν y - ν x) (ν z - ν x) := by
      have hdiff : ν w - ν x = s • (ν y - ν x) + t • (ν z - ν x) := by
        calc ν w - ν x = r • ν x + s • ν y + t • ν z - (r + s + t) • ν x := by
              rw [← heq, hrst, one_smul]
          _ = s • (ν y - ν x) + t • (ν z - ν x) := by module
      rw [hdiff, SimpleGraph.cross2D_add_right, SimpleGraph.cross2D_smul_right,
        SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_self, mul_zero, zero_add]
    rw [hcr_w, mul_div_cancel_right₀ t hcr_xyz]
    refine lt_of_le_of_ne ht fun ht0 ↦ ?_
    -- If `t = 0`, `ν w ∈ segment (ν x) (ν y) ⊆ frontier K`, so `w ∈ B = {x, y, z}`!
    have hw_fr : ν w ∈ frontier K := by
      refine ⟨subset_closure (subset_convexHull ℝ _ ⟨w, rfl⟩), fun hw_int ↦ ?_⟩
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (ν w) hw_int
      have hxy_ne : ν y - ν x ≠ 0 := sub_ne_zero.mpr (hν_inj.ne hxy.symm)
      -- Step in the direction `-sign(hcr_xyz) * I * (ν y - ν x)` to get negative `t`!
      set sgn : ℝ := if 0 < SimpleGraph.cross2D (ν y - ν x) (ν z - ν x) then -1 else 1
      have hsgn_abs : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
      have hpt : ν w + ((sgn * δ / (2 * ‖ν y - ν x‖) : ℝ) : ℂ) * (Complex.I * (ν y - ν x)) ∈ K :=
        interior_subset (hball (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul,
            Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
            hsgn_abs, one_mul, abs_of_pos hδ_pos,
            abs_of_pos (by positivity [norm_pos_iff.mpr hxy_ne])]
          have hsimp : δ / (2 * ‖ν y - ν x‖) * ‖ν y - ν x‖ = δ / 2 := by
            field_simp [(norm_pos_iff.mpr hxy_ne).ne']
          linarith))
      rw [hK_xyz] at hpt
      obtain ⟨r', s', t', _, _, ht', hrst', hpt_eq⟩ := (mem_convexHull_triple_iff _ _ _ _).mp hpt
      have hcr_pt : SimpleGraph.cross2D (ν y - ν x)
          (ν w + ((sgn * δ / (2 * ‖ν y - ν x‖) : ℝ) : ℂ) * (Complex.I * (ν y - ν x)) - ν x) =
          t' * SimpleGraph.cross2D (ν y - ν x) (ν z - ν x) := by
        have hdiff : ν w + ((sgn * δ / (2 * ‖ν y - ν x‖) : ℝ) : ℂ) * (Complex.I * (ν y - ν x)) -
            ν x = s' • (ν y - ν x) + t' • (ν z - ν x) := by
          calc ν w + ((sgn * δ / (2 * ‖ν y - ν x‖) : ℝ) : ℂ) * (Complex.I * (ν y - ν x)) - ν x
              = r' • ν x + s' • ν y + t' • ν z - (r' + s' + t') • ν x := by
                rw [← hpt_eq, hrst', one_smul]
            _ = s' • (ν y - ν x) + t' • (ν z - ν x) := by module
        rw [hdiff, SimpleGraph.cross2D_add_right, SimpleGraph.cross2D_smul_right,
          SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_self, mul_zero, zero_add]
      have hcr_pt2 : SimpleGraph.cross2D (ν y - ν x)
          (ν w + ((sgn * δ / (2 * ‖ν y - ν x‖) : ℝ) : ℂ) * (Complex.I * (ν y - ν x)) - ν x) =
          (sgn * δ / (2 * ‖ν y - ν x‖)) * Complex.normSq (ν y - ν x) := by
        have hadd : ν w + ((sgn * δ / (2 * ‖ν y - ν x‖) : ℝ) : ℂ) * (Complex.I * (ν y - ν x)) -
            ν x = (ν w - ν x) + (sgn * δ / (2 * ‖ν y - ν x‖)) • (Complex.I * (ν y - ν x)) := by
          rw [Complex.real_smul]; abel
        rw [hadd, SimpleGraph.cross2D_add_right, hcr_w, ← ht0, zero_mul, zero_add,
          SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_I_mul_right]
      have hpos_f : 0 < δ / (2 * ‖ν y - ν x‖) * Complex.normSq (ν y - ν x) :=
        mul_pos (div_pos hδ_pos (by positivity [norm_pos_iff.mpr hxy_ne]))
          (Complex.normSq_pos.mpr hxy_ne)
      dsimp only [sgn] at hcr_pt hcr_pt2
      split_ifs at hcr_pt hcr_pt2 with hpos
      · have : t' * SimpleGraph.cross2D (ν y - ν x) (ν z - ν x) < 0 := by
          rw [← hcr_pt, hcr_pt2, neg_mul, one_mul, neg_div, neg_mul]; linarith
        nlinarith
      · have hneg : SimpleGraph.cross2D (ν y - ν x) (ν z - ν x) < 0 :=
          lt_of_le_of_ne (not_lt.mp hpos) hcr_xyz
        have : 0 < t' * SimpleGraph.cross2D (ν y - ν x) (ν z - ν x) := by
          rw [← hcr_pt, hcr_pt2, one_mul]; linarith
        nlinarith
    have hwB : w ∈ B := (hB_mem w).mpr hw_fr
    rw [← hxyz] at hwB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwB
    rcases hwB with rfl | rfl | rfl
    · exact hwx rfl
    · exact hwy rfl
    · rw [← ht0, zero_mul] at hcr_w; exact hcr_xyz hcr_w
  refine add_straight_edge_contradicts_maximal hmax hE hxy hnadj (fun w hw ↦ ?_)
    (fun u' v' huv' ↦ ?_)
  · have hwx : w ≠ x := fun h ↦ by
      rcases hw with ⟨r, s, hr, hs, hrs, heq⟩
      have : s • (ν y - ν x) = 0 := by
        rw [h] at heq; calc s • (ν y - ν x) = r • ν x + s • ν y - (r + s) • ν x := by module
          _ = ν x - ν x := by rw [heq, hrs, one_smul]
          _ = 0 := sub_self _
      rcases smul_eq_zero.mp this with h0 | h0
      · linarith
      · exact hxy (hν_inj (sub_eq_zero.mp h0).symm)
    have hwy : w ≠ y := fun h ↦ by
      rcases hw with ⟨r, s, hr, hs, hrs, heq⟩
      have : r • (ν x - ν y) = 0 := by
        rw [h] at heq; calc r • (ν x - ν y) = r • ν x + s • ν y - (r + s) • ν y := by module
          _ = ν y - ν y := by rw [heq, hrs, one_smul]
          _ = 0 := sub_self _
      rcases smul_eq_zero.mp this with h0 | h0
      · linarith
      · exact hxy (hν_inj (sub_eq_zero.mp h0))
    have hpos := hsign_w w hwx hwy
    rcases hw with ⟨r, s, _, _, hrs, heq⟩
    have hcr0 : SimpleGraph.cross2D (ν y - ν x) (ν w - ν x) = 0 := by
      have hd : ν w - ν x = s • (ν y - ν x) := by
        calc ν w - ν x = r • ν x + s • ν y - (r + s) • ν x := by rw [← heq, hrs, one_smul]
          _ = s • (ν y - ν x) := by module
      rw [hd, SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_self, mul_zero]
    rw [hcr0, zero_div] at hpos; linarith
  · rw [Set.disjoint_left]
    rintro q hq_xy hq_uv
    have hcr_q0 : SimpleGraph.cross2D (ν y - ν x) (q - ν x) = 0 := by
      rcases hq_xy with ⟨r, s, _, _, hrs, rfl⟩
      have hd : r • ν x + s • ν y - ν x = s • (ν y - ν x) := by
        calc r • ν x + s • ν y - ν x = r • ν x + s • ν y - (r + s) • ν x := by rw [hrs, one_smul]
          _ = s • (ν y - ν x) := by module
      rw [hd, SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_self, mul_zero]
    rcases hq_uv with ⟨r, s, hr, hs, hrs, rfl⟩
    have hlin : SimpleGraph.cross2D (ν y - ν x) (r • ν u' + s • ν v' - ν x) /
          SimpleGraph.cross2D (ν y - ν x) (ν z - ν x) =
        r * (SimpleGraph.cross2D (ν y - ν x) (ν u' - ν x) /
          SimpleGraph.cross2D (ν y - ν x) (ν z - ν x)) +
        s * (SimpleGraph.cross2D (ν y - ν x) (ν v' - ν x) /
          SimpleGraph.cross2D (ν y - ν x) (ν z - ν x)) := by
      have hd : r • ν u' + s • ν v' - ν x = r • (ν u' - ν x) + s • (ν v' - ν x) := by
        calc r • ν u' + s • ν v' - ν x = r • ν u' + s • ν v' - (r + s) • ν x := by
              rw [hrs, one_smul]
          _ = r • (ν u' - ν x) + s • (ν v' - ν x) := by module
      rw [hd, SimpleGraph.cross2D_add_right, SimpleGraph.cross2D_smul_right,
        SimpleGraph.cross2D_smul_right, add_div, mul_div_assoc, mul_div_assoc]
    rw [hcr_q0, zero_div] at hlin
    have hnn : ∀ w : V, 0 ≤ SimpleGraph.cross2D (ν y - ν x) (ν w - ν x) /
        SimpleGraph.cross2D (ν y - ν x) (ν z - ν x) := fun w ↦ by
      by_cases h1 : w = x
      · simp [h1, SimpleGraph.cross2D_zero_right]
      · by_cases h2 : w = y
        · simp [h2, SimpleGraph.cross2D_self]
        · exact (hsign_w w h1 h2).le
    have hu0 : SimpleGraph.cross2D (ν y - ν x) (ν u' - ν x) /
        SimpleGraph.cross2D (ν y - ν x) (ν z - ν x) = 0 := by nlinarith [hnn u', hnn v']
    have hv0 : SimpleGraph.cross2D (ν y - ν x) (ν v' - ν x) /
        SimpleGraph.cross2D (ν y - ν x) (ν z - ν x) = 0 := by nlinarith [hnn u', hnn v']
    have hu_in : u' = x ∨ u' = y := by
      by_contra h; push Not at h; linarith [hsign_w u' h.1 h.2]
    have hv_in : v' = x ∨ v' = y := by
      by_contra h; push Not at h; linarith [hsign_w v' h.1 h.2]
    rcases hu_in with rfl | rfl <;> rcases hv_in with rfl | rfl
    · exact huv'.ne rfl
    · exact hnadj huv'
    · exact hnadj huv'.symm
    · exact huv'.ne rfl

/-- **Outer triangle of a maximal planar straight-line drawing**: for every finite maximal planar
graph `G` (`n ≥ 3`) and straight-line planar drawing `ν : V → ℂ`, there exist three pairwise
adjacent non-collinear vertices `a, b, c : V` whose convex hull encloses all vertices `ν v`. -/
theorem exists_outer_triangle_of_maximal_planar_eucl {V : Type*} [Finite V]
    {G : SimpleGraph V} {ν : V → ℂ}
    (hmax : G.IsMaximalPlanarGraph)
    (hE : G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v))) :
    ∃ a b c : V,
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      SimpleGraph.cross2D (ν b - ν a) (ν c - ν a) ≠ 0 ∧
      ∀ v : V, ν v ∈ convexHull ℝ ({ν a, ν b, ν c} : Set ℂ) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have hν_inj := (SimpleGraph.isPlanarDrawing_iff.mp hE).1
  set K : Set ℂ := convexHull ℝ (Set.range ν)
  have hcv : Convex ℝ K := convex_convexHull ℝ _
  have hcomp : IsCompact K := (Set.finite_range ν).isCompact_convexHull (𝕜 := ℝ)
  have hD_sub_K : SimpleGraph.planarDrawingSet G ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) ⊆
      K := by
    intro z hz
    rw [SimpleGraph.mem_planarDrawingSet_iff] at hz
    rcases hz with ⟨w, rfl⟩ | ⟨u, v, _, hz_uv⟩
    · exact subset_convexHull ℝ _ ⟨w, rfl⟩
    · rw [_root_.Path.range_segment] at hz_uv
      exact hcv.segment_subset (subset_convexHull ℝ _ ⟨u, rfl⟩) (subset_convexHull ℝ _ ⟨v, rfl⟩)
        hz_uv
  obtain ⟨a₁, b₁, c₁, hcr₁⟩ := exists_noncollinear_of_maximal_planar hmax hE
  -- Pick an interior point `o ∈ interior K` (centroid of `△(ν a₁, ν b₁, ν c₁)`)!
  set o : ℂ := (1 / 3 : ℝ) • ν a₁ + (1 / 3 : ℝ) • ν b₁ + (1 / 3 : ℝ) • ν c₁
  have ho_int : o ∈ interior K := by
    have hsub : openTriangle (ν a₁) (ν b₁) (ν c₁) ⊆ K :=
      (openTriangle_subset_convexHull _ _ _).trans
        (convexHull_mono (by
          intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl <;> exact ⟨_, rfl⟩))
    exact mem_interior.mpr ⟨_, hsub, isOpen_openTriangle hcr₁,
      mem_openTriangle_iff.mpr ⟨1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num,
        by dsimp only [o]; module⟩⟩
  -- Let `B` be the set of vertices on `frontier K`!
  set B : Finset V := Finset.univ.filter (fun v ↦ ν v ∈ frontier K)
  -- Every extreme point of `K` belongs to `ν '' B`, and `K = convexHull ℝ (ν '' B)`!
  -- Elementary proof that `K ⊆ convexHull ℝ (ν '' B)`: induct on removing interior vertices!
  have hK_eq_B : K = convexHull ℝ (ν '' (B : Set V)) :=
    convexHull_eq_frontier_verts hν_inj (fun v ↦ by simp [B, K])
  have hB_ge3 : 3 ≤ B.card := by
    by_contra hlt; push Not at hlt
    -- If `B.card ≤ 2`, `K = convexHull (ν '' B)` is contained in a single line (empty interior),
    -- contradicting `o ∈ interior K`!
    have hK_line : ∃ p₀ d : ℂ, ∀ z ∈ K, SimpleGraph.cross2D d (z - p₀) = 0 := by
      rcases (by omega : B.card = 0 ∨ B.card = 1 ∨ B.card = 2) with h0 | h1 | h2
      · rw [Finset.card_eq_zero.mp h0] at hK_eq_B
        simp only [Finset.coe_empty, Set.image_empty, convexHull_empty] at hK_eq_B
        exact ⟨0, 0, fun z hz ↦ (hK_eq_B ▸ hz).elim⟩
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        rw [ha] at hK_eq_B
        refine ⟨ν a, 1, fun z hz ↦ ?_⟩
        rw [hK_eq_B, Finset.coe_singleton, Set.image_singleton, convexHull_singleton,
          Set.mem_singleton_iff] at hz
        rw [hz, sub_self, SimpleGraph.cross2D_zero_right]
      · obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp h2
        rw [hab] at hK_eq_B
        refine ⟨ν a, ν b - ν a, fun z hz ↦ ?_⟩
        rw [hK_eq_B, Finset.coe_pair, Set.image_pair, convexHull_pair] at hz
        rcases hz with ⟨r, s, _, _, hrs, rfl⟩
        have hd : r • ν a + s • ν b - ν a = s • (ν b - ν a) := by
          calc r • ν a + s • ν b - ν a = r • ν a + s • ν b - (r + s) • ν a := by rw [hrs, one_smul]
            _ = s • (ν b - ν a) := by module
        rw [hd, SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_self, mul_zero]
    rcases hK_line with ⟨p₀, d, hline⟩
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior o ho_int
    have ho_eq := hline o (interior_subset ho_int)
    by_cases hd0 : d = 0
    · -- Wait: `d = 0` only happens if `B.card = 0` (`K = ∅`), contradicting `o ∈ K`!
      have h1 : o ∈ K := interior_subset ho_int
      rcases (by omega : B.card = 0 ∨ B.card = 1 ∨ B.card = 2) with h0 | h1' | h2
      · rw [Finset.card_eq_zero.mp h0] at hK_eq_B
        simp only [Finset.coe_empty, Set.image_empty, convexHull_empty] at hK_eq_B
        rw [hK_eq_B] at h1; exact h1
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1'
        have hpt : o + ((δ / 2 : ℝ) : ℂ) ∈ K :=
          interior_subset (hball (by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos)]; linarith))
        rw [hK_eq_B, ha, Finset.coe_singleton, Set.image_singleton, convexHull_singleton,
          Set.mem_singleton_iff] at h1 hpt
        have : ((δ / 2 : ℝ) : ℂ) = 0 := by linear_combination hpt - h1
        have := congrArg Complex.re this; simp at this; linarith
      · obtain ⟨a, b, hab_ne, hab⟩ := Finset.card_eq_two.mp h2
        have hd_ne : ν b - ν a ≠ 0 := sub_ne_zero.mpr (hν_inj.ne hab_ne.symm)
        have hpt : o + ((δ / (2 * ‖ν b - ν a‖) : ℝ) : ℂ) * (Complex.I * (ν b - ν a)) ∈ K :=
          interior_subset (hball (by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul,
              Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (by positivity [norm_pos_iff.mpr hd_ne])]
            have hsimp : δ / (2 * ‖ν b - ν a‖) * ‖ν b - ν a‖ = δ / 2 := by
              field_simp [(norm_pos_iff.mpr hd_ne).ne']
            linarith))
        have hcr_pt : SimpleGraph.cross2D (ν b - ν a) (o +
            ((δ / (2 * ‖ν b - ν a‖) : ℝ) : ℂ) * (Complex.I * (ν b - ν a)) - ν a) = 0 := by
          rw [hK_eq_B, hab, Finset.coe_pair, Set.image_pair, convexHull_pair] at hpt
          rcases hpt with ⟨r, s, _, _, hrs, heq⟩
          have hd' : r • ν a + s • ν b - ν a = s • (ν b - ν a) := by
            calc r • ν a + s • ν b - ν a
                = r • ν a + s • ν b - (r + s) • ν a := by rw [hrs, one_smul]
              _ = s • (ν b - ν a) := by module
          rw [← heq, hd', SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_self, mul_zero]
        have hcr_o : SimpleGraph.cross2D (ν b - ν a) (o - ν a) = 0 := by
          rw [hK_eq_B, hab, Finset.coe_pair, Set.image_pair, convexHull_pair] at h1
          rcases h1 with ⟨r, s, _, _, hrs, heq⟩
          have hd' : r • ν a + s • ν b - ν a = s • (ν b - ν a) := by
            calc r • ν a + s • ν b - ν a
                = r • ν a + s • ν b - (r + s) • ν a := by rw [hrs, one_smul]
              _ = s • (ν b - ν a) := by module
          rw [← heq, hd', SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_self, mul_zero]
        have hadd : o + ((δ / (2 * ‖ν b - ν a‖) : ℝ) : ℂ) * (Complex.I * (ν b - ν a)) - ν a =
            (o - ν a) + (δ / (2 * ‖ν b - ν a‖)) • (Complex.I * (ν b - ν a)) := by
          rw [Complex.real_smul]; abel
        rw [hadd, SimpleGraph.cross2D_add_right, hcr_o, zero_add, SimpleGraph.cross2D_smul_right,
          SimpleGraph.cross2D_I_mul_right] at hcr_pt
        have hpos : 0 < δ / (2 * ‖ν b - ν a‖) * Complex.normSq (ν b - ν a) :=
          mul_pos (div_pos hδ_pos (by positivity [norm_pos_iff.mpr hd_ne]))
            (Complex.normSq_pos.mpr hd_ne)
        linarith
    · have hpt : o + ((δ / (2 * ‖d‖) : ℝ) : ℂ) * (Complex.I * d) ∈ K :=
        interior_subset (hball (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul,
            Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity [norm_pos_iff.mpr hd0])]
          have hsimp : δ / (2 * ‖d‖) * ‖d‖ = δ / 2 := by
            field_simp [(norm_pos_iff.mpr hd0).ne']
          linarith))
      have hcr_pt := hline _ hpt
      have hadd : o + ((δ / (2 * ‖d‖) : ℝ) : ℂ) * (Complex.I * d) - p₀ =
          (o - p₀) + (δ / (2 * ‖d‖)) • (Complex.I * d) := by rw [Complex.real_smul]; abel
      rw [hadd, SimpleGraph.cross2D_add_right, ho_eq, zero_add, SimpleGraph.cross2D_smul_right,
        SimpleGraph.cross2D_I_mul_right] at hcr_pt
      have hpos : 0 < δ / (2 * ‖d‖) * Complex.normSq d :=
        mul_pos (div_pos hδ_pos (by positivity [norm_pos_iff.mpr hd0]))
          (Complex.normSq_pos.mpr hd0)
      linarith
  have hB_le3 : B.card ≤ 3 := by
    by_contra hgt; push Not at hgt
    -- Pick 4 distinct boundary vertices sorted by angle around `o`!
    have harg_inj : Set.InjOn (fun v : V ↦ (ν v - o).arg) (B : Set V) := by
      intro u hu w hw harg
      dsimp only at harg
      by_contra huw
      have hzu := (Finset.mem_filter.mp hu).2
      have hzw := (Finset.mem_filter.mp hw).2
      have hru : 0 < ‖ν u - o‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hzu.2 (h ▸ ho_int))
      have hrw : 0 < ‖ν w - o‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hzw.2 (h ▸ ho_int))
      have hunit : (‖ν u - o‖⁻¹ : ℝ) • (ν u - o) = (‖ν w - o‖⁻¹ : ℝ) • (ν w - o) := by
        have h1 := Complex.norm_mul_exp_arg_mul_I (ν u - o)
        have h2 := Complex.norm_mul_exp_arg_mul_I (ν w - o)
        have h1' : Complex.exp (((ν u - o).arg : ℂ) * Complex.I) =
            (‖ν u - o‖⁻¹ : ℝ) • (ν u - o) := by
          rw [Complex.real_smul]
          conv_rhs => arg 2; rw [← h1]
          rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hru.ne',
            Complex.ofReal_one, one_mul]
        have h2' : Complex.exp (((ν w - o).arg : ℂ) * Complex.I) =
            (‖ν w - o‖⁻¹ : ℝ) • (ν w - o) := by
          rw [Complex.real_smul]
          conv_rhs => arg 2; rw [← h2]
          rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hrw.ne',
            Complex.ofReal_one, one_mul]
        rw [← h1', ← h2', harg]
      rcases lt_trichotomy ‖ν u - o‖ ‖ν w - o‖ with hlt | heq | hgt'
      · have hw_eq : ν w = o + (‖ν w - o‖ / ‖ν u - o‖) • (ν u - o) := by
          have h := congrArg (fun z : ℂ ↦ (‖ν w - o‖ : ℝ) • z) hunit
          simp only [smul_smul, mul_inv_cancel₀ hrw.ne', one_smul] at h
          rw [← div_eq_mul_inv] at h
          calc ν w = o + (ν w - o) := by abel
            _ = o + (‖ν w - o‖ / ‖ν u - o‖) • (ν u - o) := by rw [h]
        exact outer_ray_disjoint_convex hcv ho_int hzu ((one_lt_div hru).mpr hlt)
          (hw_eq ▸ hcomp.isClosed.closure_eq ▸ hzw.1)
      · apply huw; apply hν_inj
        have h := congrArg (fun z : ℂ ↦ (‖ν u - o‖ : ℝ) • z) hunit
        rw [smul_smul, smul_smul, heq, mul_inv_cancel₀ hrw.ne', one_smul, one_smul] at h
        linear_combination h
      · have hu_eq : ν u = o + (‖ν u - o‖ / ‖ν w - o‖) • (ν w - o) := by
          have h := congrArg (fun z : ℂ ↦ (‖ν u - o‖ : ℝ) • z) hunit
          simp only [smul_smul, mul_inv_cancel₀ hru.ne', one_smul] at h
          rw [← div_eq_mul_inv] at h
          calc ν u = o + (ν u - o) := by abel
            _ = o + (‖ν u - o‖ / ‖ν w - o‖) • (ν w - o) := by rw [← h]
        exact outer_ray_disjoint_convex hcv ho_int hzw ((one_lt_div hrw).mpr hgt')
          (hu_eq ▸ hcomp.isClosed.closure_eq ▸ hzu.1)
    -- Take any 4-element subset of `B`, sort by `arg (ν v - o)`!
    obtain ⟨B4, hB4_sub, hB4_card⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ B.card)
    set img := B4.image (fun v ↦ (ν v - o).arg)
    have himg_card : img.card = 4 := by
      rw [Finset.card_image_of_injOn (harg_inj.mono (Finset.coe_subset.mpr hB4_sub)), hB4_card]
    let e := img.orderEmbOfFin himg_card
    have hv_of_i : ∀ i : Fin 4, ∃ v ∈ B4, (ν v - o).arg = e i := fun i ↦ by
      have hmem : e i ∈ img := Finset.mem_coe.mp (by
        rw [← Finset.range_orderEmbOfFin img himg_card]; exact ⟨i, rfl⟩)
      exact Finset.mem_image.mp hmem
    obtain ⟨v0, hv0_B4, hv0_arg⟩ := hv_of_i 0
    obtain ⟨v1, hv1_B4, hv1_arg⟩ := hv_of_i 1
    obtain ⟨v2, hv2_B4, hv2_arg⟩ := hv_of_i 2
    obtain ⟨v3, hv3_B4, hv3_arg⟩ := hv_of_i 3
    have hv0_fr : ν v0 ∈ frontier K := (Finset.mem_filter.mp (hB4_sub hv0_B4)).2
    have hv1_fr : ν v1 ∈ frontier K := (Finset.mem_filter.mp (hB4_sub hv1_B4)).2
    have hv2_fr : ν v2 ∈ frontier K := (Finset.mem_filter.mp (hB4_sub hv2_B4)).2
    have hv3_fr : ν v3 ∈ frontier K := (Finset.mem_filter.mp (hB4_sub hv3_B4)).2
    have h01 : e 0 < e 1 := e.strictMono (by decide)
    have h12 : e 1 < e 2 := e.strictMono (by decide)
    have h23 : e 2 < e 3 := e.strictMono (by decide)
    have hne02 : v0 ≠ v2 := fun h ↦ (h01.trans h12).ne (by rw [← hv0_arg, ← hv2_arg, h])
    have hne13 : v1 ≠ v3 := fun h ↦ (h12.trans h23).ne (by rw [← hv1_arg, ← hv3_arg, h])
    -- Can BOTH `G.Adj v0 v2` AND `G.Adj v1 v3` hold?
    -- NO: in convex position around `o` with `arg v0 < arg v1 < arg v2 < arg v3`, segments
    -- `(v0, v2)` and `(v1, v3)` MUST intersect (either open segments cross, or a vertex lies on
    -- the other open segment)!
    have hnot_both : ¬ (G.Adj v0 v2 ∧ G.Adj v1 v3) :=
      not_both_diagonals_of_four_frontier hE hcv hcomp ho_int
        hv0_arg hv1_arg hv2_arg hv3_arg hv0_fr hv1_fr hv2_fr hv3_fr h01 h12 h23 hne02
    rcases not_and_or.mp hnot_both with hn02 | hn13
    · obtain ⟨γ, hγ_inj, hγ_disj⟩ :=
        exists_outer_path_avoiding_convex hcv hcomp ho_int hv0_fr hv2_fr (hν_inj.ne hne02)
      exact add_path_contradicts_maximal hmax hE hne02 hn02 γ hγ_inj (hγ_disj.mono_right hD_sub_K)
    · obtain ⟨γ, hγ_inj, hγ_disj⟩ :=
        exists_outer_path_avoiding_convex hcv hcomp ho_int hv1_fr hv3_fr (hν_inj.ne hne13)
      exact add_path_contradicts_maximal hmax hE hne13 hn13 γ hγ_inj (hγ_disj.mono_right hD_sub_K)
  -- Therefore `B.card = 3`! Unpack `B = {a, b, c}` and prove pairwise adjacency!
  have hB_eq3 : B.card = 3 := le_antisymm hB_le3 hB_ge3
  obtain ⟨a, B2, ha_not, hB_ins, hB2_card⟩ := Finset.card_eq_succ.mp hB_eq3
  obtain ⟨b, c, hbc, hB2_eq⟩ := Finset.card_eq_two.mp hB2_card
  have hB_triple : B = {a, b, c} := by rw [← hB_ins, hB2_eq]
  have hab : a ≠ b := fun h ↦ ha_not (hB2_eq ▸ h ▸ Finset.mem_insert_self b {c})
  have hac : a ≠ c := fun h ↦ ha_not (by rw [hB2_eq, h]; simp)
  have hK_tri : K = convexHull ℝ ({ν a, ν b, ν c} : Set ℂ) := by
    rw [hK_eq_B, hB_triple]; simp
  have hcr_abc : SimpleGraph.cross2D (ν b - ν a) (ν c - ν a) ≠ 0 := by
    intro h0
    have hba_ne : ν b - ν a ≠ 0 := sub_ne_zero.mpr (hν_inj.ne hab.symm)
    obtain ⟨t, ht⟩ := (SimpleGraph.cross2D_eq_zero_iff_exists_smul hba_ne).mp h0
    have hline : ∀ z ∈ K, SimpleGraph.cross2D (ν b - ν a) (z - ν a) = 0 := fun z hz ↦ by
      rw [hK_tri] at hz
      obtain ⟨r, s, u, _, _, _, hrsu, rfl⟩ := (mem_convexHull_triple_iff _ _ _ _).mp hz
      have hdiff : r • ν a + s • ν b + u • ν c - ν a =
          (s + u * t) • (ν b - ν a) := by
        calc r • ν a + s • ν b + u • ν c - ν a
            = (r + s + u - 1) • ν a + s • (ν b - ν a) + u • (ν c - ν a) := by module
          _ = s • (ν b - ν a) + u • (t • (ν b - ν a)) := by rw [hrsu, ht]; simp
          _ = (s + u * t) • (ν b - ν a) := by rw [smul_smul]; module
      rw [hdiff, SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_self, mul_zero]
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior o ho_int
    have hpt : o + ((δ / (2 * ‖ν b - ν a‖) : ℝ) : ℂ) * (Complex.I * (ν b - ν a)) ∈ K :=
      interior_subset (hball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul,
          Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity [norm_pos_iff.mpr hba_ne])]
        have hsimp : δ / (2 * ‖ν b - ν a‖) * ‖ν b - ν a‖ = δ / 2 := by
          field_simp [(norm_pos_iff.mpr hba_ne).ne']
        linarith))
    have h1 := hline _ hpt
    have h2 := hline o (interior_subset ho_int)
    have hadd : o + ((δ / (2 * ‖ν b - ν a‖) : ℝ) : ℂ) * (Complex.I * (ν b - ν a)) - ν a =
        (o - ν a) + (δ / (2 * ‖ν b - ν a‖)) • (Complex.I * (ν b - ν a)) := by
      rw [Complex.real_smul]; abel
    rw [hadd, SimpleGraph.cross2D_add_right, h2, zero_add, SimpleGraph.cross2D_smul_right,
      SimpleGraph.cross2D_I_mul_right] at h1
    have hpos : 0 < δ / (2 * ‖ν b - ν a‖) * Complex.normSq (ν b - ν a) :=
      mul_pos (div_pos hδ_pos (by positivity [norm_pos_iff.mpr hba_ne]))
        (Complex.normSq_pos.mpr hba_ne)
    linarith
  -- Any pair of vertices of `{a, b, c}` MUST be adjacent in `G` (since its open segment lies on
  -- `frontier K` and contains no other vertices of `V`, hence cannot be met by any edge of `G`!)
  have hadj_side : ∀ {x y z : V}, ({x, y, z} : Finset V) = B → x ≠ y →
      SimpleGraph.cross2D (ν y - ν x) (ν z - ν x) ≠ 0 → G.Adj x y :=
    fun hxyz hxy hcr ↦ outer_triangle_side_adj hmax hE (fun v ↦ by simp [B, K]) hK_eq_B hxyz hxy hcr
  refine ⟨a, b, c, ?_, ?_, ?_, hcr_abc, fun v ↦ hK_tri ▸ subset_convexHull ℝ _ ⟨v, rfl⟩⟩
  · exact hadj_side hB_triple.symm hab hcr_abc
  · exact hadj_side (z := a) (by rw [hB_triple]; ext w; simp [or_comm, or_left_comm]) hbc
      (by rwa [← SimpleGraph.cross2D_sub_cycle (ν a) (ν b) (ν c)])
  · exact hadj_side (z := b) (by rw [hB_triple]; ext w; simp [or_comm, or_left_comm]) hac.symm
      (by
        rw [← SimpleGraph.cross2D_sub_cycle (ν b) (ν c) (ν a),
          ← SimpleGraph.cross2D_sub_cycle (ν a) (ν b) (ν c)]
        exact hcr_abc)

/-- Hyperbolic version of `exists_outer_triangle_of_maximal_planar_eucl`: every hyperbolic
straight-line planar drawing of a maximal planar graph (`n ≥ 3`) has an outer triangular face
`(a, b, c)` of `G` whose hyperbolic triangle encloses all vertices of `G`. -/
theorem exists_outer_triangle_of_maximal_planar {V : Type*} [Finite V]
    {G : SimpleGraph V} {p : V → ℍ}
    (hmax : G.IsMaximalPlanarGraph) (hD : IsHyperbolicPlanarDrawing G p) :
    ∃ a b c : V,
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      NonCollinearH (p a) (p b) (p c) ∧
      ∀ v : V, p v ∈ triangle (p a) (p b) (p c) := by
  have hE := isHyperbolicPlanarDrawing_iff_parabola.mp hD
  obtain ⟨a, b, c, hab, hbc, hca, hcr, hencl⟩ :=
    exists_outer_triangle_of_maximal_planar_eucl hmax hE
  have hnc : NonCollinearH (p a) (p b) (p c) := nonCollinearH_iff_cross2D_ne_zero.mpr hcr
  refine ⟨a, b, c, hab, hbc, hca, hnc, fun v ↦ ?_⟩
  have hv : parabolaMap (p v) ∈ parabolaMap '' triangle (p a) (p b) (p c) := by
    rw [parabolaMap_image_triangle hnc]; exact hencl v
  rcases hv with ⟨w, hw, heq⟩
  rwa [← parabolaMap_injective heq]


end Papers.arxiv_2108_07441
