module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Inkulu, A. Singh, "Vertex Fault-Tolerant
   Spanners for Weighted Points in Polygonal Domains", arXiv:2103.05931,
   https://arxiv.org/abs/2103.05931. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05931.DomainSpannerBase
public import Papers.arxiv_2103_05931.SimplePolygonSpanner

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2103_05931.PlanarSeparator

/-!
# Lemma 3 (`lem17`) & Theorem 3 (`thm:polydom`): Geodesic VFTSWP in Polygonal Domains

This module proves **Lemma 3** (`\label{lem17}`, `main.tex` lines 533–646) and **Theorem 3**
(`\label{thm:polydom}`, `main.tex` lines 648–660) unconditionally under standard Lean axioms
(zero megatheorems):

1. `polygonalDomain_vftswp_generic`: **Lemma 3 (`lem17`)** and repaired **Algorithm 3** on every
   generic polygonal domain via boundary-isolated planar-separator recursion (`DomainPieceDecomp` +
   Theorem 2 `planar_weighted_separator_of_isWagnerPlanar`), `(8 / ε)`-SSPD portal spanners
   (`metric_geodesic_sspd_stretch`), and `TrapTreeRegion.exists_vftswp` on separator pieces `r ∈ R`.
2. `polygonalDomain_vftswp` and `polygonalDomain_vftswp_of_pos` (**Theorem 3**): removes the
   generic-vertices assumption via `PolygonalDomain.exists_generic_rotation`, yielding a geodesic
   `(k, 6 + ε, w)`-VFTSWP on every polygonal domain `P` with `h = P.numHoles` holes and at most
   `300000 * (1 / ε) * (k + 1) * |S| * √(h + 1) * (Real.log |S| + 1)^2` edges.
3. `polygonalDomain_vftswp_witness`: concrete non-degenerate joint witness on a triangle with a
   strictly enclosed triangular hole (`P.numHoles = 1`, `4` weighted points, `k = 1`, `ε = 1 / 2`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2103_05931

/-! ### 1. Factored Spanner-Construction Helpers for Algorithm 3 -/

section GenericDomainHelpers

private lemma portal_sspd_graph_exists (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (S_W : Finset ↥P.freeSpace) (w_W : ↥S_W → ℝ) (hw_W : ∀ x : ↥S_W, 0 ≤ w_W x)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) (uv : P.ActiveTrap hgen × P.ActiveTrap hgen) :
    ∃ G_uv : SimpleGraph ↥S_W,
      (∀ (_huv : P.trapRightAdj hgen uv.1 uv.2) (F : Finset ↥S_W), F.card ≤ k →
        ∀ (p q : ↥(F : Set ↥S_W)ᶜ), p ≠ q →
          ∀ r_pt : ↥P.freeSpace, r_pt.1 ∈ P.closedPortal hgen uv.1 uv.2 →
            geodesicDist P.freeSpace p.1.1 r_pt + geodesicDist P.freeSpace r_pt q.1.1 =
              geodesicDist P.freeSpace p.1.1 q.1.1 →
            (G_uv.induce (F : Set ↥S_W)ᶜ).Reachable p q ∧
              graphWeightedDist (G_uv.induce (F : Set ↥S_W)ᶜ)
                (weightedPointDist
                  (fun a b : ↥(F : Set ↥S_W)ᶜ ↦ geodesicDist P.freeSpace a.1.1 b.1.1)
                  (fun a ↦ w_W a.1)) p q ≤
                (6 + ε) * weightedPointDist
                  (fun a b : ↥S_W ↦ geodesicDist P.freeSpace a.1 b.1) w_W p.1 q.1) ∧
      ∀ [Fintype G_uv.edgeSet],
        (G_uv.edgeFinset.card : ℝ) ≤
          ((k + 1 : ℕ) : ℝ) * (2 * ((Nat.ceil (12 * max (8 / ε) 1) : ℝ) + 2)) *
            (S_W.card : ℝ) * (2 * (Nat.log 2 S_W.card : ℝ) + 1) := by
  classical
  by_cases huv : P.trapRightAdj hgen uv.1 uv.2
  · let L_uv : Set ↥P.freeSpace := {z | z.1 ∈ P.closedPortal hgen uv.1 uv.2}
    let proj : ↥S_W → ↥P.freeSpace := fun x ↦
      (exists_geodesicProjection_closedPortal P hgen huv x.1).choose
    have hproj : ∀ x : ↥S_W, IsGeodesicProjection P.freeSpace L_uv x.1 (proj x) :=
      fun x ↦ (exists_geodesicProjection_closedPortal P hgen huv x.1).choose_spec
    let coord : ↥S_W → ℝ := fun x ↦ (proj x).1.im
    obtain ⟨𝒮, hSSPD, hweight⟩ :=
      exists_oneDim_sspd coord (Finset.univ : Finset ↥S_W) (s := 8 / ε) (by positivity)
    let w' : ↥S_W → ℝ := fun x ↦ w_W x + geodesicDist P.freeSpace x.1 (proj x)
    let G_uv := includeEdgesUsingSSPD k w' 𝒮
    refine ⟨G_uv, ?_, ?_⟩
    · intro _ F hF p q hpq r_pt hr_pt hr_geo
      exact metric_geodesic_sspd_stretch
        (d := geodesicDist P.freeSpace)
        (geodesicDist_self P.freeSpace) (geodesicDist_nonneg P.freeSpace)
        (geodesicDist_comm P.freeSpace)
        (fun a b c ↦ geodesicDist_triangle (P.intrinsicEDist_ne_top a b)
          (P.intrinsicEDist_ne_top b c))
        hw_W
        (fun x y ↦ geodesicDist_eq_abs_im_on_portal P hgen huv
          (isGeodesicProjection_iff.mp (hproj x)).1
          (isGeodesicProjection_iff.mp (hproj y)).1)
        hε hSSPD hF hpq hr_geo
        ((isGeodesicProjection_iff.mp (hproj p.1)).2 r_pt hr_pt)
        ((isGeodesicProjection_iff.mp (hproj q.1)).2 r_pt hr_pt)
    · intro _
      have hcard_e := card_edgeFinset_includeEdgesUsingSSPD_le k w' 𝒮
      have hcard_u : (Finset.univ : Finset ↥S_W).card = S_W.card := Fintype.card_coe S_W
      rw [hcard_u] at hweight
      have h1 : (G_uv.edgeFinset.card : ℝ) ≤
          ((k + 1 : ℕ) : ℝ) * (sspdWeight 𝒮 : ℝ) := by exact_mod_cast hcard_e
      have h2 : (sspdWeight 𝒮 : ℝ) ≤
          (2 * ((Nat.ceil (12 * max (8 / ε) 1) : ℝ) + 2)) * (S_W.card : ℝ) *
            (2 * (Nat.log 2 S_W.card : ℝ) + 1) := by
        have h2' : (sspdWeight 𝒮 : ℝ) ≤
            (2 * (Nat.ceil (12 * max (8 / ε) 1) + 2) * S_W.card *
              (2 * Nat.log 2 S_W.card + 1) : ℕ) := by exact_mod_cast hweight
        push_cast at h2'
        linarith
      have hk_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) := by positivity
      calc (G_uv.edgeFinset.card : ℝ)
          ≤ ((k + 1 : ℕ) : ℝ) * (sspdWeight 𝒮 : ℝ) := h1
        _ ≤ ((k + 1 : ℕ) : ℝ) *
              ((2 * ((Nat.ceil (12 * max (8 / ε) 1) : ℝ) + 2)) * (S_W.card : ℝ) *
                (2 * (Nat.log 2 S_W.card : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left h2 hk_nn
        _ = ((k + 1 : ℕ) : ℝ) * (2 * ((Nat.ceil (12 * max (8 / ε) 1) : ℝ) + 2)) *
              (S_W.card : ℝ) * (2 * (Nat.log 2 S_W.card : ℝ) + 1) := by ring
  · refine ⟨⊥, fun h ↦ (huv h).elim, ?_⟩
    intro _
    have hemp : (⊥ : SimpleGraph ↥S_W).edgeFinset = ∅ := by
      ext e; simp [SimpleGraph.mem_edgeFinset]
    rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity

private lemma separator_piece_graph_exists {P : PolygonalDomain} {hgen : P.HasGenericVertices}
    (D : DomainPieceDecomp P hgen) (S_W : Finset ↥P.freeSpace) (w_W : ↥S_W → ℝ)
    (hw_W : ∀ x : ↥S_W, 0 ≤ w_W x) (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (r : Fin D.numPieces) (S_r : Finset ↥P.freeSpace)
    (hSr_sub : S_r ⊆ S_W) (hSr_reg : ∀ x ∈ S_r, x.1 ∈ D.region r) :
    ∃ G_r : SimpleGraph ↥S_W,
      (∀ (F : Finset ↥S_W), F.card ≤ k →
        ∀ (p q : ↥(F : Set ↥S_W)ᶜ), p ≠ q →
          p.1.1 ∈ S_r → q.1.1 ∈ S_r →
          (∃ γ : ℝ → ↥P.freeSpace,
            γ 0 = p.1.1 ∧ γ 1 = q.1.1 ∧ ContinuousOn γ (Set.Icc 0 1) ∧
            eVariationOn γ (Set.Icc 0 1) = TauCeti.intrinsicEDist p.1.1 q.1.1 ∧
            ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).1 ∈ D.region r) →
          (G_r.induce (F : Set ↥S_W)ᶜ).Reachable p q ∧
            graphWeightedDist (G_r.induce (F : Set ↥S_W)ᶜ)
              (weightedPointDist
                (fun a b : ↥(F : Set ↥S_W)ᶜ ↦ geodesicDist P.freeSpace a.1.1 b.1.1)
                (fun a ↦ w_W a.1)) p q ≤
              (6 + ε) * weightedPointDist
                (fun a b : ↥S_W ↦ geodesicDist P.freeSpace a.1 b.1) w_W p.1 q.1) ∧
      ∀ [Fintype G_r.edgeSet],
        (G_r.edgeFinset.card : ℝ) ≤
          1800 * (1 / ε) * ((k + 1 : ℕ) : ℝ) * (S_r.card : ℝ) *
            (Real.log (S_W.card : ℝ) + 1) ^ 2 := by
  classical
  let R_r : TrapTreeRegion := (D.piece_clean r).toTrapTreeRegion
  have hRr_eq : R_r.region = D.region r := by
    rw [D.region_eq]; exact (D.piece_clean r).toTrapTreeRegion_region
  let embR : ↥S_r ↪ ↥S_W :=
    { toFun := fun x ↦ ⟨x.1, hSr_sub x.2⟩
      inj' := fun a b h ↦ Subtype.ext (congrArg (fun z : ↥S_W ↦ z.1) h) }
  have hmem_Rr : ∀ x : ↥S_r, x.1.1 ∈ R_r.region := fun x ↦ hRr_eq.symm ▸ hSr_reg x.1 x.2
  let φR : ↥S_r ↪ ↥R_r.region :=
    { toFun := fun x ↦ ⟨x.1.1, hmem_Rr x⟩
      inj' := fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : ↥R_r.region ↦ z.1) h)) }
  let S_Rr : Finset ↥R_r.region := (Finset.univ : Finset ↥S_r).map φR
  have hSRr_card : S_Rr.card = S_r.card := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_coe]
  let eR : ↥S_r ≃ ↥S_Rr :=
    { toFun := fun x ↦ ⟨φR x, Finset.mem_map_of_mem φR (Finset.mem_univ x)⟩
      invFun := fun y ↦ (Finset.mem_map.mp y.2).choose
      left_inv := fun x ↦
        φR.injective
          (Finset.mem_map.mp (Finset.mem_map_of_mem φR (Finset.mem_univ x))).choose_spec.2
      right_inv := fun y ↦ Subtype.ext (Finset.mem_map.mp y.2).choose_spec.2 }
  let w_Rr : ↥S_Rr → ℝ := fun y ↦ w_W (embR (eR.symm y))
  have hw_Rr : ∀ y : ↥S_Rr, 0 ≤ w_Rr y := fun y ↦ hw_W _
  obtain ⟨G_Rr, hGRr_vft, hGRr_card⟩ := R_r.exists_vftswp S_Rr w_Rr hw_Rr k hε hε1
  let fEmb : ↥S_Rr ↪ ↥S_W := eR.symm.toEmbedding.trans embR
  let G_r : SimpleGraph ↥S_W := mapGraph fEmb G_Rr
  refine ⟨G_r, ?_, ?_⟩
  · intro F hF p q hpq hp_Sr hq_Sr ⟨γ, hγ0, hγ1, hγ_cont, hγ_var, hγ_in⟩
    let pR : ↥S_Rr := eR ⟨p.1.1, hp_Sr⟩
    let qR : ↥S_Rr := eR ⟨q.1.1, hq_Sr⟩
    let F_R : Finset ↥S_Rr := Finset.univ.filter fun y ↦ fEmb y ∈ F
    have hFR_card : F_R.card ≤ k := by
      have hsub : F_R.image fEmb ⊆ F := fun z hz ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz; exact (Finset.mem_filter.mp hy).2
      calc F_R.card = (F_R.image fEmb).card :=
            (Finset.card_image_of_injective F_R fEmb.injective).symm
        _ ≤ F.card := Finset.card_le_card hsub
        _ ≤ k := hF
    have hp_emb : fEmb pR = p.1 := by
      apply Subtype.ext
      change (embR (eR.symm (eR ⟨p.1.1, hp_Sr⟩))).1 = p.1.1
      rw [eR.symm_apply_apply]; rfl
    have hq_emb : fEmb qR = q.1 := by
      apply Subtype.ext
      change (embR (eR.symm (eR ⟨q.1.1, hq_Sr⟩))).1 = q.1.1
      rw [eR.symm_apply_apply]; rfl
    have hpR_notF : pR ∉ F_R := fun h ↦ p.2 (hp_emb ▸ (Finset.mem_filter.mp h).2)
    have hqR_notF : qR ∉ F_R := fun h ↦ q.2 (hq_emb ▸ (Finset.mem_filter.mp h).2)
    have hspan := (isVFTSWP_iff.mp hGRr_vft) F_R hFR_card
    obtain ⟨hreach_R, _, hdist_R⟩ := (isWeightedTSpanner_iff.mp hspan) ⟨pR, hpR_notF⟩ ⟨qR, hqR_notF⟩
    let liftV : ↥(F_R : Set ↥S_Rr)ᶜ → ↥(F : Set ↥S_W)ᶜ :=
      fun y ↦ ⟨fEmb y.1, fun h ↦ y.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
    let homR : G_Rr.induce (F_R : Set ↥S_Rr)ᶜ →g G_r.induce (F : Set ↥S_W)ᶜ :=
      { toFun := liftV
        map_rel' := fun {a b} hab ↦ (mapGraph_adj_iff fEmb G_Rr _ _).mpr ⟨a.1, b.1, hab, rfl, rfl⟩ }
    have hlift_p : liftV ⟨pR, hpR_notF⟩ = p := Subtype.ext hp_emb
    have hlift_q : liftV ⟨qR, hqR_notF⟩ = q := Subtype.ext hq_emb
    have hreach_W : (G_r.induce (F : Set ↥S_W)ᶜ).Reachable p q := by
      rw [← hlift_p, ← hlift_q]
      obtain ⟨walkR⟩ := hreach_R
      exact ⟨walkR.map homR⟩
    refine ⟨hreach_W, ?_⟩
    have hedge_le : ∀ a b : ↥(F_R : Set ↥S_Rr)ᶜ,
        weightedPointDist
          (fun x y : ↥(F : Set ↥S_W)ᶜ ↦ geodesicDist P.freeSpace x.1.1 y.1.1)
          (fun x ↦ w_W x.1) (liftV a) (liftV b) ≤
        weightedPointDist
          (fun x y : ↥(F_R : Set ↥S_Rr)ᶜ ↦ geodesicDist R_r.region x.1.1 y.1.1)
          (fun x ↦ w_Rr x.1) a b := by
      intro a b
      by_cases hab : a = b
      · subst hab; rw [weightedPointDist_self, weightedPointDist_self]
      · have hne_l : liftV a ≠ liftV b := fun h ↦
          hab (Subtype.ext (fEmb.injective (congrArg (fun z : ↥(F : Set ↥S_W)ᶜ ↦ z.1) h)))
        rw [weightedPointDist_of_ne hne_l, weightedPointDist_of_ne hab]
        have hwa : w_W (liftV a).1 = w_Rr a.1 := rfl
        have hwb : w_W (liftV b).1 = w_Rr b.1 := rfl
        have hda : (liftV a).1.1.1 = a.1.1.1 := by
          have h1 := (Finset.mem_map.mp a.1.2).choose_spec.2
          exact congrArg (fun z : ↥R_r.region ↦ z.1) h1
        have hdb : (liftV b).1.1.1 = b.1.1.1 := by
          have h1 := (Finset.mem_map.mp b.1.2).choose_spec.2
          exact congrArg (fun z : ↥R_r.region ↦ z.1) h1
        have hd_le : geodesicDist P.freeSpace (liftV a).1.1 (liftV b).1.1 ≤
            geodesicDist R_r.region a.1.1 b.1.1 := by
          have hRr_sub : R_r.region = P.subRegion hgen (D.piece r) :=
            (D.piece_clean r).toTrapTreeRegion_region
          let a' : ↥(P.subRegion hgen (D.piece r)) := ⟨a.1.1.1, hRr_sub ▸ a.1.1.2⟩
          let b' : ↥(P.subRegion hgen (D.piece r)) := ⟨b.1.1.1, hRr_sub ▸ b.1.1.2⟩
          have hfin_ab : TauCeti.intrinsicEDist a' b' ≠ ⊤ :=
            P.intrinsicEDist_ne_top_subRegion hgen (D.piece_clean r).isTree.1 a' b'
          have hle1 := geodesicDist_freeSpace_le_subRegion P hgen a' b' hfin_ab
          have hEq_reg : geodesicDist (P.subRegion hgen (D.piece r)) a' b' =
              geodesicDist R_r.region a.1.1 b.1.1 := geodesicDist_eq_of_eq hRr_sub.symm a' b'
          have hle1' : geodesicDist P.freeSpace (liftV a).1.1 (liftV b).1.1 ≤
              geodesicDist (P.subRegion hgen (D.piece r)) a' b' := by
            convert hle1 using 1
            congr 1
            · exact Subtype.ext hda
            · exact Subtype.ext hdb
          linarith
        linarith
    have hwalk_le : ∀ {u v : ↥(F_R : Set ↥S_Rr)ᶜ}
        (walkR : (G_Rr.induce (F_R : Set ↥S_Rr)ᶜ).Walk u v),
        walkWeight (weightedPointDist
          (fun x y : ↥(F : Set ↥S_W)ᶜ ↦ geodesicDist P.freeSpace x.1.1 y.1.1)
          (fun x ↦ w_W x.1)) (walkR.map homR) ≤
        walkWeight (weightedPointDist
          (fun x y : ↥(F_R : Set ↥S_Rr)ᶜ ↦ geodesicDist R_r.region x.1.1 y.1.1)
          (fun x ↦ w_Rr x.1)) walkR := by
      intro u v walkR
      induction walkR with
      | nil => simp [SimpleGraph.Walk.map_nil, walkWeight_nil]
      | @cons a b c hab rest ih =>
        rw [SimpleGraph.Walk.map_cons, walkWeight_cons, walkWeight_cons]
        exact add_le_add (hedge_le a b) ih
    have hgwd_le : graphWeightedDist (G_r.induce (F : Set ↥S_W)ᶜ)
          (weightedPointDist
            (fun x y : ↥(F : Set ↥S_W)ᶜ ↦ geodesicDist P.freeSpace x.1.1 y.1.1)
            (fun x ↦ w_W x.1)) p q ≤
        graphWeightedDist (G_Rr.induce (F_R : Set ↥S_Rr)ᶜ)
          (weightedPointDist
            (fun x y : ↥(F_R : Set ↥S_Rr)ᶜ ↦ geodesicDist R_r.region x.1.1 y.1.1)
            (fun x ↦ w_Rr x.1)) ⟨pR, hpR_notF⟩ ⟨qR, hqR_notF⟩ := by
      rw [← hlift_p, ← hlift_q]
      refine le_graphWeightedDist hreach_R fun wR ↦ ?_
      exact (graphWeightedDist_le_walkWeight
        (fun x y _ ↦ weightedPointDist_nonneg (fun a b ↦ geodesicDist_nonneg _ _ _)
          (fun a ↦ hw_W a.1) x y) (wR.map homR)).trans (hwalk_le wR)
    have hd_pq_le : geodesicDist R_r.region pR.1 qR.1 ≤ geodesicDist P.freeSpace p.1.1 q.1.1 := by
      have hRr_sub : R_r.region = P.subRegion hgen (D.piece r) :=
        (D.piece_clean r).toTrapTreeRegion_region
      let p' : ↥(P.subRegion hgen (D.piece r)) := ⟨p.1.1.1, hRr_sub ▸ pR.1.2⟩
      let q' : ↥(P.subRegion hgen (D.piece r)) := ⟨q.1.1.1, hRr_sub ▸ qR.1.2⟩
      have hEq_reg : geodesicDist (P.subRegion hgen (D.piece r)) p' q' =
          geodesicDist R_r.region pR.1 qR.1 := geodesicDist_eq_of_eq hRr_sub.symm p' q'
      have hγ_in' : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).1 ∈ P.subRegion hgen (D.piece r) :=
        fun t ht ↦ D.region_eq r ▸ hγ_in t ht
      have hγ_var' : eVariationOn γ (Set.Icc 0 1) = TauCeti.intrinsicEDist (γ 0) (γ 1) := by
        rwa [hγ0, hγ1]
      have hle1 := geodesicDist_subRegion_le_of_curve_in P hgen (p := p') (q := q') (γ := γ)
        (congrArg Subtype.val hγ0) (congrArg Subtype.val hγ1) hγ_cont hγ_var' hγ_in'
      rw [hγ0, hγ1] at hle1
      linarith
    have hdw_le : weightedPointDist (fun a b : ↥S_Rr ↦ geodesicDist R_r.region a.1 b.1) w_Rr pR qR ≤
        weightedPointDist (fun a b : ↥S_W ↦ geodesicDist P.freeSpace a.1 b.1) w_W p.1 q.1 := by
      have hpqR : pR ≠ qR := fun h ↦ hpq (Subtype.ext (by rw [← hp_emb, ← hq_emb, h]))
      have hpq' : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
      rw [weightedPointDist_of_ne hpqR, weightedPointDist_of_ne hpq']
      have hwp : w_Rr pR = w_W p.1 := congrArg w_W hp_emb
      have hwq : w_Rr qR = w_W q.1 := congrArg w_W hq_emb
      linarith
    have hsqrt10_lt : Real.sqrt 10 ≤ 6 := by
      calc Real.sqrt 10 ≤ Real.sqrt (6 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 6 := Real.sqrt_sq (by norm_num)
    have hdw_nn : 0 ≤ weightedPointDist (fun a b : ↥S_W ↦ geodesicDist P.freeSpace a.1 b.1)
        w_W p.1 q.1 :=
      weightedPointDist_nonneg (fun a b ↦ geodesicDist_nonneg _ _ _) hw_W p.1 q.1
    have h1 := hgwd_le.trans hdist_R
    have hpqR : pR ≠ qR := fun h ↦ hpq (Subtype.ext (by rw [← hp_emb, ← hq_emb, h]))
    have heq_w : weightedPointDist
          (fun x y : ↥(F_R : Set ↥S_Rr)ᶜ ↦ geodesicDist R_r.region x.1.1 y.1.1)
          (fun x ↦ w_Rr x.1) ⟨pR, hpR_notF⟩ ⟨qR, hqR_notF⟩ =
        weightedPointDist (fun a b : ↥S_Rr ↦ geodesicDist R_r.region a.1 b.1) w_Rr pR qR := by
      rw [weightedPointDist_of_ne (fun h ↦ hpqR (congrArg Subtype.val h)),
        weightedPointDist_of_ne hpqR]
    rw [heq_w] at h1
    have h2 : (Real.sqrt 10 + ε) *
          weightedPointDist (fun a b : ↥S_Rr ↦ geodesicDist R_r.region a.1 b.1) w_Rr pR qR ≤
        (Real.sqrt 10 + ε) *
          weightedPointDist (fun a b : ↥S_W ↦ geodesicDist P.freeSpace a.1 b.1) w_W p.1 q.1 :=
      mul_le_mul_of_nonneg_left hdw_le (by positivity)
    nlinarith
  · intro _
    have h1 : (G_r.edgeFinset.card : ℝ) ≤ (G_Rr.edgeFinset.card : ℝ) := by
      exact_mod_cast card_edgeFinset_mapGraph_le fEmb G_Rr
    have h2 := hGRr_card
    rw [hSRr_card] at h2
    by_cases hr0 : S_r.card = 0
    · rw [hr0, Nat.cast_zero] at h2 ⊢
      simp only [mul_zero, zero_mul] at h2 ⊢
      exact h1.trans h2
    · have hr1 : 1 ≤ S_r.card := Nat.one_le_iff_ne_zero.mpr hr0
      have hr_le_W : S_r.card ≤ S_W.card := Finset.card_le_card hSr_sub
      have hlog_le : Real.log (S_r.card : ℝ) + 1 ≤ Real.log (S_W.card : ℝ) + 1 := by
        have h := Real.log_le_log (by positivity : (0 : ℝ) < (S_r.card : ℝ))
          (by exact_mod_cast hr_le_W : (S_r.card : ℝ) ≤ (S_W.card : ℝ))
        linarith
      have hlog_nn : 0 ≤ Real.log (S_r.card : ℝ) + 1 := by
        have := Real.log_nonneg (by exact_mod_cast hr1 : (1 : ℝ) ≤ (S_r.card : ℝ))
        linarith
      have hsq : (Real.log (S_r.card : ℝ) + 1) ^ 2 ≤ (Real.log (S_W.card : ℝ) + 1) ^ 2 :=
        pow_le_pow_left₀ hlog_nn hlog_le 2
      have hpre_nn : 0 ≤ 1800 * (1 / ε) * ((k + 1 : ℕ) : ℝ) * (S_r.card : ℝ) := by positivity
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hsq hpre_nn))

private lemma lift_child_spanner {P : PolygonalDomain} {S_W S_c : Finset ↥P.freeSpace}
    {w_W : ↥S_W → ℝ} (hw_W : ∀ x : ↥S_W, 0 ≤ w_W x) {ε : ℝ}
    (embC : ↥S_c ↪ ↥S_W) (hval : ∀ x : ↥S_c, (embC x).1 = x.1)
    {G_c : SimpleGraph ↥S_c} {G_W : SimpleGraph ↥S_W} (hle : mapGraph embC G_c ≤ G_W)
    {F : Finset ↥S_W} {p q : ↥(F : Set ↥S_W)ᶜ} (hpC : p.1.1 ∈ S_c) (hqC : q.1.1 ∈ S_c) :
    let Fc : Finset ↥S_c := Finset.univ.filter fun y ↦ embC y ∈ F
    let pc : ↥(Fc : Set ↥S_c)ᶜ := ⟨⟨p.1.1, hpC⟩, fun h ↦ p.2 (by
      have hm := (Finset.mem_filter.mp h).2
      have heq : embC ⟨p.1.1, hpC⟩ = p.1 := Subtype.ext (hval ⟨p.1.1, hpC⟩)
      rwa [heq] at hm)⟩
    let qc : ↥(Fc : Set ↥S_c)ᶜ := ⟨⟨q.1.1, hqC⟩, fun h ↦ q.2 (by
      have hm := (Finset.mem_filter.mp h).2
      have heq : embC ⟨q.1.1, hqC⟩ = q.1 := Subtype.ext (hval ⟨q.1.1, hqC⟩)
      rwa [heq] at hm)⟩
    ((G_c.induce (Fc : Set ↥S_c)ᶜ).Reachable pc qc ∧
      graphWeightedDist (G_c.induce (Fc : Set ↥S_c)ᶜ)
        (weightedPointDist
          (fun a b : ↥(Fc : Set ↥S_c)ᶜ ↦ geodesicDist P.freeSpace a.1.1 b.1.1)
          (fun a ↦ w_W (embC a.1))) pc qc ≤
        (6 + ε) * weightedPointDist
          (fun a b : ↥S_c ↦ geodesicDist P.freeSpace a.1 b.1)
          (fun a ↦ w_W (embC a)) pc.1 qc.1) →
    (G_W.induce (F : Set ↥S_W)ᶜ).Reachable p q ∧
      graphWeightedDist (G_W.induce (F : Set ↥S_W)ᶜ)
        (weightedPointDist
          (fun a b : ↥(F : Set ↥S_W)ᶜ ↦ geodesicDist P.freeSpace a.1.1 b.1.1)
          (fun a ↦ w_W a.1)) p q ≤
        (6 + ε) * weightedPointDist
          (fun a b : ↥S_W ↦ geodesicDist P.freeSpace a.1 b.1) w_W p.1 q.1 := by
  classical
  intro Fc pc qc ⟨hrc, hdist_c⟩
  let liftV : ↥(Fc : Set ↥S_c)ᶜ → ↥(F : Set ↥S_W)ᶜ :=
    fun y ↦ ⟨embC y.1, fun h ↦ y.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
  let homC : G_c.induce (Fc : Set ↥S_c)ᶜ →g G_W.induce (F : Set ↥S_W)ᶜ :=
    { toFun := liftV
      map_rel' := fun {a b} hab ↦ hle ((mapGraph_adj_iff embC G_c _ _).mpr
        ⟨a.1, b.1, hab, rfl, rfl⟩) }
  have hlp : liftV pc = p := Subtype.ext (Subtype.ext (hval pc.1))
  have hlq : liftV qc = q := Subtype.ext (Subtype.ext (hval qc.1))
  have hreach : (G_W.induce (F : Set ↥S_W)ᶜ).Reachable p q := by
    rw [← hlp, ← hlq]; obtain ⟨wc⟩ := hrc; exact ⟨wc.map homC⟩
  refine ⟨hreach, ?_⟩
  have hwalk_eq : ∀ {u v : ↥(Fc : Set ↥S_c)ᶜ} (wc : (G_c.induce (Fc : Set ↥S_c)ᶜ).Walk u v),
      walkWeight (weightedPointDist
        (fun x y : ↥(F : Set ↥S_W)ᶜ ↦ geodesicDist P.freeSpace x.1.1 y.1.1)
        (fun x ↦ w_W x.1)) (wc.map homC) =
      walkWeight (weightedPointDist
        (fun x y : ↥(Fc : Set ↥S_c)ᶜ ↦ geodesicDist P.freeSpace x.1.1 y.1.1)
        (fun x ↦ w_W (embC x.1))) wc := by
    intro u v wc
    induction wc with
    | nil => simp [SimpleGraph.Walk.map_nil, walkWeight_nil]
    | @cons a b c hab rest ih =>
      rw [SimpleGraph.Walk.map_cons, walkWeight_cons, walkWeight_cons, ih]
      congr 1
      by_cases h : a = b
      · subst h; simp [weightedPointDist_self]
      · have hl : liftV a ≠ liftV b := fun he ↦
          h (Subtype.ext (embC.injective (congrArg (fun z : ↥(F : Set ↥S_W)ᶜ ↦ z.1) he)))
        change weightedPointDist _ _ (liftV a) (liftV b) = _
        rw [weightedPointDist_of_ne hl, weightedPointDist_of_ne h]
        have ha : (liftV a).1.1 = a.1.1 := hval a.1
        have hb : (liftV b).1.1 = b.1.1 := hval b.1
        rw [ha, hb]
  have hgwd : graphWeightedDist (G_W.induce (F : Set ↥S_W)ᶜ)
        (weightedPointDist
          (fun x y : ↥(F : Set ↥S_W)ᶜ ↦ geodesicDist P.freeSpace x.1.1 y.1.1)
          (fun x ↦ w_W x.1)) p q ≤
      graphWeightedDist (G_c.induce (Fc : Set ↥S_c)ᶜ)
        (weightedPointDist
          (fun x y : ↥(Fc : Set ↥S_c)ᶜ ↦ geodesicDist P.freeSpace x.1.1 y.1.1)
          (fun x ↦ w_W (embC x.1))) pc qc := by
    rw [← hlp, ← hlq]
    refine le_graphWeightedDist hrc fun wc ↦ ?_
    exact (graphWeightedDist_le_walkWeight
      (fun x y _ ↦ weightedPointDist_nonneg (fun a b ↦ geodesicDist_nonneg _ _ _)
        (fun a ↦ hw_W a.1) x y) (wc.map homC)).trans_eq (hwalk_eq wc)
  have hdw_eq : weightedPointDist (fun a b : ↥S_c ↦ geodesicDist P.freeSpace a.1 b.1)
        (fun a ↦ w_W (embC a)) pc.1 qc.1 =
      weightedPointDist (fun a b : ↥S_W ↦ geodesicDist P.freeSpace a.1 b.1) w_W p.1 q.1 := by
    by_cases h : pc.1 = qc.1
    · have hpq : p.1 = q.1 := Subtype.ext (congrArg (fun z : ↥S_c ↦ z.1) h)
      rw [h, hpq, weightedPointDist_self, weightedPointDist_self]
    · have hpq : p.1 ≠ q.1 := fun he ↦
        h (Subtype.ext (congrArg (fun z : ↥S_W ↦ z.1) he))
      rw [weightedPointDist_of_ne h, weightedPointDist_of_ne hpq]
      have hep : embC pc.1 = p.1 := Subtype.ext (hval pc.1)
      have heq : embC qc.1 = q.1 := Subtype.ext (hval qc.1)
      rw [hep, heq]
  exact hgwd.trans (hdist_c.trans_eq (by rw [hdw_eq]))

private lemma mono_sub_spanner {P : PolygonalDomain} {S_W : Finset ↥P.freeSpace}
    {w_W : ↥S_W → ℝ} (hw_W : ∀ x : ↥S_W, 0 ≤ w_W x) {ε : ℝ}
    {H G_W : SimpleGraph ↥S_W} (hle : H ≤ G_W)
    {F : Finset ↥S_W} {p q : ↥(F : Set ↥S_W)ᶜ}
    (hH : (H.induce (F : Set ↥S_W)ᶜ).Reachable p q ∧
      graphWeightedDist (H.induce (F : Set ↥S_W)ᶜ)
        (weightedPointDist
          (fun a b : ↥(F : Set ↥S_W)ᶜ ↦ geodesicDist P.freeSpace a.1.1 b.1.1)
          (fun a ↦ w_W a.1)) p q ≤
        (6 + ε) * weightedPointDist
          (fun a b : ↥S_W ↦ geodesicDist P.freeSpace a.1 b.1) w_W p.1 q.1) :
    (G_W.induce (F : Set ↥S_W)ᶜ).Reachable p q ∧
      graphWeightedDist (G_W.induce (F : Set ↥S_W)ᶜ)
        (weightedPointDist
          (fun a b : ↥(F : Set ↥S_W)ᶜ ↦ geodesicDist P.freeSpace a.1.1 b.1.1)
          (fun a ↦ w_W a.1)) p q ≤
        (6 + ε) * weightedPointDist
          (fun a b : ↥S_W ↦ geodesicDist P.freeSpace a.1 b.1) w_W p.1 q.1 := by
  obtain ⟨hrH, hdH⟩ := hH
  let hom : H.induce (F : Set ↥S_W)ᶜ →g G_W.induce (F : Set ↥S_W)ᶜ :=
    { toFun := id, map_rel' := fun hab ↦ hle hab }
  have hreach : (G_W.induce (F : Set ↥S_W)ᶜ).Reachable p q := by
    obtain ⟨wH⟩ := hrH; exact ⟨wH.map hom⟩
  refine ⟨hreach, ?_⟩
  have hwalk_eq : ∀ {u v : ↥(F : Set ↥S_W)ᶜ} (wH : (H.induce (F : Set ↥S_W)ᶜ).Walk u v),
      walkWeight (weightedPointDist
        (fun a b : ↥(F : Set ↥S_W)ᶜ ↦ geodesicDist P.freeSpace a.1.1 b.1.1)
        (fun a ↦ w_W a.1)) (wH.map hom) =
      walkWeight (weightedPointDist
        (fun a b : ↥(F : Set ↥S_W)ᶜ ↦ geodesicDist P.freeSpace a.1.1 b.1.1)
        (fun a ↦ w_W a.1)) wH := by
    intro u v wH
    induction wH with
    | nil => simp [SimpleGraph.Walk.map_nil, walkWeight_nil]
    | @cons a b c hab rest ih =>
      rw [SimpleGraph.Walk.map_cons, walkWeight_cons, walkWeight_cons, ih]
      rfl
  have hgwd : graphWeightedDist (G_W.induce (F : Set ↥S_W)ᶜ)
        (weightedPointDist
          (fun a b : ↥(F : Set ↥S_W)ᶜ ↦ geodesicDist P.freeSpace a.1.1 b.1.1)
          (fun a ↦ w_W a.1)) p q ≤
      graphWeightedDist (H.induce (F : Set ↥S_W)ᶜ)
        (weightedPointDist
          (fun a b : ↥(F : Set ↥S_W)ᶜ ↦ geodesicDist P.freeSpace a.1.1 b.1.1)
          (fun a ↦ w_W a.1)) p q := by
    refine le_graphWeightedDist hrH fun wH ↦ ?_
    exact (graphWeightedDist_le_walkWeight
      (fun x y _ ↦ weightedPointDist_nonneg (fun a b ↦ geodesicDist_nonneg _ _ _)
        (fun a ↦ hw_W a.1) x y) (wH.map hom)).trans_eq (hwalk_eq wH)
  exact hgwd.trans hdH

private lemma curve_stays_in_piece_of_avoids_portals {P : PolygonalDomain}
    {hgen : P.HasGenericVertices} (D : DomainPieceDecomp P hgen) (r : Fin D.numPieces)
    {γ : ℝ → ↥P.freeSpace} (hγ_cont : ContinuousOn γ (Set.Icc 0 1))
    (hγ0 : (γ 0).1 ∈ D.region r)
    (havoid : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ uv ∈ D.boundaryPortals r, (γ t).1 ∉ P.closedPortal hgen uv.1 uv.2) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).1 ∈ D.region r := by
  intro t ht
  by_contra hnot
  have ht_pos : 0 < t := by
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · exact (hnot hγ0).elim
    · exact hpos
  let A_r : Set ↥P.freeSpace := {z | z.1 ∈ D.region r}
  let B_r : Set ↥P.freeSpace := {z | ∃ β ≠ r, z.1 ∈ D.region β}
  let L_r : Set ↥P.freeSpace :=
    {z | ∃ uv ∈ D.boundaryPortals r, z.1 ∈ P.closedPortal hgen uv.1 uv.2}
  have hAr_cl : IsClosed A_r := by
    have hEq : A_r = Subtype.val ⁻¹' D.region r := rfl
    rw [hEq, D.region_eq]
    exact (P.isCompact_subRegion hgen (D.piece r)).isClosed.preimage continuous_subtype_val
  have hBr_cl : IsClosed B_r := by
    have hEq : B_r = ⋃ β ∈ ((Finset.univ.erase r : Finset _) : Set (Fin D.numPieces)),
        (Subtype.val ⁻¹' D.region β) := by
      ext z; simp [B_r]
    rw [hEq]
    exact (Finset.univ.erase r).finite_toSet.isClosed_biUnion fun β _ ↦ by
      rw [D.region_eq]
      exact (P.isCompact_subRegion hgen (D.piece β)).isClosed.preimage continuous_subtype_val
  have hcov_r : A_r ∪ B_r = Set.univ := by
    ext z; simp only [Set.mem_union, Set.mem_univ, iff_true, A_r, B_r]
    have hfree : z.1 ∈ P.subRegion hgen Set.univ := by rw [P.subRegion_univ hgen]; exact z.2
    obtain ⟨τ, _, hτ⟩ := (P.mem_subRegion_iff hgen Set.univ z.1).mp hfree
    obtain ⟨β, hβ, -⟩ := D.existsUnique_piece τ
    have hzβ : z.1 ∈ D.region β := by
      rw [D.region_eq]; exact (P.mem_subRegion_iff hgen _ _).mpr ⟨τ, hβ, hτ⟩
    by_cases hβr : β = r
    · exact Or.inl (hβr ▸ hzβ)
    · exact Or.inr ⟨β, hβr, hzβ⟩
  have hinter_r : A_r ∩ B_r ⊆ L_r := by
    rintro z ⟨hzr, β, hβr, hzβ⟩
    exact D.inter_region_subset_portals hβr.symm hzr hzβ
  let γ_sub : ℝ → ↥P.freeSpace := fun s ↦ γ (s * t)
  have hcont_sub : ContinuousOn γ_sub (Set.Icc 0 1) := by
    refine hγ_cont.comp (continuous_id.mul continuous_const).continuousOn fun s hs ↦ ?_
    exact ⟨mul_nonneg hs.1 ht.1, by nlinarith [hs.2, ht.2]⟩
  have h0_in : γ_sub 0 ∈ A_r := by simpa [γ_sub, A_r] using hγ0
  have h1_in : γ_sub 1 ∈ B_r := by
    have hfree : (γ t).1 ∈ P.subRegion hgen Set.univ := by rw [P.subRegion_univ hgen]; exact (γ t).2
    obtain ⟨τ, _, hτ⟩ := (P.mem_subRegion_iff hgen Set.univ _).mp hfree
    obtain ⟨β, hβ, -⟩ := D.existsUnique_piece τ
    have hzβ : (γ t).1 ∈ D.region β := by
      rw [D.region_eq]; exact (P.mem_subRegion_iff hgen _ _).mpr ⟨τ, hβ, hτ⟩
    have hβr : β ≠ r := fun h ↦ hnot (h ▸ hzβ)
    simpa [γ_sub, B_r] using ⟨β, hβr, hzβ⟩
  obtain ⟨s, hs, uv, huv, hz⟩ :=
    exists_mem_separator_of_closed_cover hAr_cl hBr_cl hcov_r hinter_r hcont_sub h0_in h1_in
  exact havoid (s * t) ⟨mul_nonneg hs.1 ht.1, by nlinarith [hs.2, ht.2]⟩ uv huv hz

private lemma domain_edge_telescope {k m nW nP nQ nR : ℕ} {ε M eW eH eR eP eQ : ℝ}
    (hε : 0 < ε) (hM : 0 ≤ M) (hn2 : 2 ≤ nW)
    (hpart : nP + nQ + nR = nW)
    (hP_frac : (nP : ℝ) ≤ (2 / 3 : ℝ) * (nW : ℝ))
    (hQ_frac : (nQ : ℝ) ≤ (2 / 3 : ℝ) * (nW : ℝ))
    (htot : eW ≤ eH + eR + eP + eQ)
    (hH : eH ≤ ((k + 1 : ℕ) : ℝ) *
      (32 * Real.sqrt (m : ℝ) * M * (2 * (Nat.log 2 nW : ℝ) + 1)) * (nW : ℝ))
    (hR : eR ≤ ((k + 1 : ℕ) : ℝ) * (1800 * (1 / ε) * (Real.log (nW : ℝ) + 1) ^ 2) * (nR : ℝ))
    (hP : eP ≤ ((k + 1 : ℕ) : ℝ) *
      (32 * Real.sqrt (m : ℝ) * M * (2 * (Nat.log 2 nP : ℝ) + 1) * domainDepthBound nP +
        1800 * (1 / ε) * (Real.log (nP : ℝ) + 1) ^ 2) * (nP : ℝ))
    (hQ : eQ ≤ ((k + 1 : ℕ) : ℝ) *
      (32 * Real.sqrt (m : ℝ) * M * (2 * (Nat.log 2 nQ : ℝ) + 1) * domainDepthBound nQ +
        1800 * (1 / ε) * (Real.log (nQ : ℝ) + 1) ^ 2) * (nQ : ℝ)) :
    eW ≤ ((k + 1 : ℕ) : ℝ) *
      (32 * Real.sqrt (m : ℝ) * M * (2 * (Nat.log 2 nW : ℝ) + 1) * domainDepthBound nW +
        1800 * (1 / ε) * (Real.log (nW : ℝ) + 1) ^ 2) * (nW : ℝ) := by
  set A_c : ℝ := 32 * Real.sqrt (m : ℝ) * M * (2 * (Nat.log 2 nW : ℝ) + 1)
  set B_c : ℝ := 1800 * (1 / ε) * (Real.log (nW : ℝ) + 1) ^ 2
  have hAc_nn : 0 ≤ A_c := by dsimp only [A_c]; positivity
  have hchild : ∀ (nc : ℕ) (ec : ℝ), (nc : ℝ) ≤ (2 / 3 : ℝ) * (nW : ℝ) →
      ec ≤ ((k + 1 : ℕ) : ℝ) *
        (32 * Real.sqrt (m : ℝ) * M * (2 * (Nat.log 2 nc : ℝ) + 1) * domainDepthBound nc +
          1800 * (1 / ε) * (Real.log (nc : ℝ) + 1) ^ 2) * (nc : ℝ) →
      ec ≤ ((k + 1 : ℕ) : ℝ) * (A_c * (domainDepthBound nW - 1) + B_c) * (nc : ℝ) := by
    intro nc ec hfrac hec
    by_cases hc0 : nc = 0
    · rw [hc0, Nat.cast_zero] at hec ⊢; simpa using hec
    · have hc1 : 1 ≤ nc := Nat.one_le_iff_ne_zero.mpr hc0
      have hc_le : nc ≤ nW := by
        have : (nc : ℝ) ≤ (nW : ℝ) := by linarith
        exact_mod_cast this
      have hdb_c := domainDepthBound_two_thirds_le hc1 hfrac
      have hlog2_c : (Nat.log 2 nc : ℝ) ≤ (Nat.log 2 nW : ℝ) := by
        exact_mod_cast Nat.log_mono_right hc_le
      have hlog_c : Real.log (nc : ℝ) + 1 ≤ Real.log (nW : ℝ) + 1 := by
        have h := Real.log_le_log (by positivity : (0 : ℝ) < (nc : ℝ))
          (by exact_mod_cast hc_le : (nc : ℝ) ≤ (nW : ℝ))
        linarith
      have hlog_c_nn : 0 ≤ Real.log (nc : ℝ) + 1 := by
        linarith [Real.log_nonneg (by exact_mod_cast hc1 : (1 : ℝ) ≤ (nc : ℝ))]
      have h1 : 32 * Real.sqrt (m : ℝ) * M * (2 * (Nat.log 2 nc : ℝ) + 1) *
            domainDepthBound nc ≤ A_c * (domainDepthBound nW - 1) := by
        have hA1 : 32 * Real.sqrt (m : ℝ) * M * (2 * (Nat.log 2 nc : ℝ) + 1) ≤ A_c := by
          dsimp only [A_c]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        exact mul_le_mul hA1 hdb_c (domainDepthBound_nonneg nc) hAc_nn
      have h2 : 1800 * (1 / ε) * (Real.log (nc : ℝ) + 1) ^ 2 ≤ B_c := by
        dsimp only [B_c]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_c_nn hlog_c 2) (by positivity)
      exact hec.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)) (by positivity))
  have hP_le := hchild nP eP hP_frac hP
  have hQ_le := hchild nQ eQ hQ_frac hQ
  have hsum_r : (nP : ℝ) + (nQ : ℝ) + (nR : ℝ) = (nW : ℝ) := by exact_mod_cast hpart
  have hPQ_le : (nP : ℝ) + (nQ : ℝ) ≤ (nW : ℝ) := by
    have : (0 : ℝ) ≤ (nR : ℝ) := Nat.cast_nonneg _
    linarith
  have hdb_sub_nn : 0 ≤ domainDepthBound nW - 1 := by
    have hfrac1 : ((1 : ℕ) : ℝ) ≤ (2 / 3 : ℝ) * (nW : ℝ) := by
      have : (2 : ℝ) ≤ (nW : ℝ) := by exact_mod_cast hn2
      push_cast; linarith
    exact (domainDepthBound_nonneg 1).trans (domainDepthBound_two_thirds_le le_rfl hfrac1)
  have hA_comb : ((k + 1 : ℕ) : ℝ) * (A_c * (domainDepthBound nW - 1)) * ((nP : ℝ) + (nQ : ℝ)) ≤
      ((k + 1 : ℕ) : ℝ) * (A_c * (domainDepthBound nW - 1)) * (nW : ℝ) :=
    mul_le_mul_of_nonneg_left hPQ_le (by positivity)
  have hB_comb : ((k + 1 : ℕ) : ℝ) * B_c * (nP : ℝ) + ((k + 1 : ℕ) : ℝ) * B_c * (nQ : ℝ) +
      ((k + 1 : ℕ) : ℝ) * B_c * (nR : ℝ) = ((k + 1 : ℕ) : ℝ) * B_c * (nW : ℝ) := by
    rw [← mul_add, ← mul_add, hsum_r]
  have hsplit_P : ((k + 1 : ℕ) : ℝ) * (A_c * (domainDepthBound nW - 1) + B_c) * (nP : ℝ) =
      ((k + 1 : ℕ) : ℝ) * (A_c * (domainDepthBound nW - 1)) * (nP : ℝ) +
      ((k + 1 : ℕ) : ℝ) * B_c * (nP : ℝ) := by ring
  have hsplit_Q : ((k + 1 : ℕ) : ℝ) * (A_c * (domainDepthBound nW - 1) + B_c) * (nQ : ℝ) =
      ((k + 1 : ℕ) : ℝ) * (A_c * (domainDepthBound nW - 1)) * (nQ : ℝ) +
      ((k + 1 : ℕ) : ℝ) * B_c * (nQ : ℝ) := by ring
  have hsplit_sum : ((k + 1 : ℕ) : ℝ) * (A_c * (domainDepthBound nW - 1)) * (nP : ℝ) +
      ((k + 1 : ℕ) : ℝ) * (A_c * (domainDepthBound nW - 1)) * (nQ : ℝ) =
      ((k + 1 : ℕ) : ℝ) * (A_c * (domainDepthBound nW - 1)) * ((nP : ℝ) + (nQ : ℝ)) := by ring
  have hsplit_W : ((k + 1 : ℕ) : ℝ) * A_c * (nW : ℝ) +
      ((k + 1 : ℕ) : ℝ) * (A_c * (domainDepthBound nW - 1)) * (nW : ℝ) +
      ((k + 1 : ℕ) : ℝ) * B_c * (nW : ℝ) =
      ((k + 1 : ℕ) : ℝ) * (A_c * domainDepthBound nW + B_c) * (nW : ℝ) := by ring
  linarith

end GenericDomainHelpers

/-! ### 2. Repaired Algorithm 3 and Lemma 3 (`lem17`) on Generic Polygonal Domains -/

section GenericDomainSpanner

/-- **Repaired Algorithm 3 + Lemma 3 (`lem17`) on any generic polygonal domain `P`**:
constructs a geodesic `(k, 6 + ε, w)`-VFTSWP with at most
`300000 * (1 / ε) * (k + 1) * S.card * √(P.numHoles + 1) * (Real.log S.card + 1) ^ 2` edges. -/
theorem polygonalDomain_vftswp_generic (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (S : Finset ↥P.freeSpace) (w : ↥S → ℝ) (hw : ∀ x : ↥S, 0 ≤ w x)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ G : SimpleGraph ↥S,
      IsVFTSWP G (fun a b ↦ geodesicDist P.freeSpace a.1 b.1) w k (6 + ε) ∧
      ∀ [Fintype G.edgeSet],
        (G.edgeFinset.card : ℝ) ≤
          300000 * (1 / ε) * ((k + 1 : ℕ) : ℝ) * (S.card : ℝ) *
            Real.sqrt ((P.numHoles + 1 : ℕ) : ℝ) * (Real.log (S.card : ℝ) + 1) ^ 2 := by
  classical
  obtain ⟨D⟩ := P.exists_pieceDecomp hgen
  let m : ℕ := D.numPieces
  let M : ℝ := 2 * ((Nat.ceil (12 * max (8 / ε) 1) : ℝ) + 2)
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  -- Strong induction on `n = S_W.card` over boundary-isolated piece subsets `(W, R_past)`.
  have hind : ∀ (n : ℕ) (W R_past : Finset (Fin D.numPieces))
      (_hdisj : Disjoint W R_past)
      (_hiso : ∀ α ∈ W, ∀ β : Fin D.numPieces, D.quotGraph.Adj α β → β ∈ W ∨ β ∈ R_past)
      (S_W : Finset ↥P.freeSpace)
      (_hS_in : ∀ x ∈ S_W, ∃ α ∈ W, x.1 ∈ D.region α)
      (w_W : ↥S_W → ℝ) (_hw_W : ∀ x : ↥S_W, 0 ≤ w_W x) (_hcard : S_W.card = n),
      ∃ G_W : SimpleGraph ↥S_W,
        (∀ (F : Finset ↥S_W), F.card ≤ k →
          ∀ (p q : ↥(F : Set ↥S_W)ᶜ), p ≠ q →
            (∃ γ : ℝ → ↥P.freeSpace,
              γ 0 = p.1.1 ∧ γ 1 = q.1.1 ∧ ContinuousOn γ (Set.Icc 0 1) ∧
              (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
                geodesicDist P.freeSpace (γ s) (γ t) =
                  |t - s| * geodesicDist P.freeSpace p.1.1 q.1.1) ∧
              eVariationOn γ (Set.Icc 0 1) = TauCeti.intrinsicEDist p.1.1 q.1.1 ∧
              (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ R_past, ∀ uv ∈ D.boundaryPortals r,
                (γ t).1 ∉ P.closedPortal hgen uv.1 uv.2)) →
            (G_W.induce (F : Set ↥S_W)ᶜ).Reachable p q ∧
              graphWeightedDist (G_W.induce (F : Set ↥S_W)ᶜ)
                (weightedPointDist
                  (fun a b : ↥(F : Set ↥S_W)ᶜ ↦ geodesicDist P.freeSpace a.1.1 b.1.1)
                  (fun a ↦ w_W a.1)) p q ≤
                (6 + ε) * weightedPointDist
                  (fun a b : ↥S_W ↦ geodesicDist P.freeSpace a.1 b.1) w_W p.1 q.1) ∧
        ∀ [Fintype G_W.edgeSet],
          (G_W.edgeFinset.card : ℝ) ≤
            ((k + 1 : ℕ) : ℝ) *
              (32 * Real.sqrt (m : ℝ) * M * (2 * (Nat.log 2 S_W.card : ℝ) + 1) *
                  domainDepthBound S_W.card +
                1800 * (1 / ε) * (Real.log (S_W.card : ℝ) + 1) ^ 2) * (S_W.card : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro W R_past hdisj hiso S_W hS_in w_W hw_W hcard
      by_cases hn1 : S_W.card ≤ 1
      · refine ⟨⊥, ?_, ?_⟩
        · intro F _ p q hpq _
          exfalso
          have hsub : ({p.1, q.1} : Finset ↥S_W).card ≤ S_W.card := by
            calc ({p.1, q.1} : Finset ↥S_W).card ≤ (Finset.univ : Finset ↥S_W).card :=
                  Finset.card_le_univ _
              _ = S_W.card := Fintype.card_coe S_W
          have hne : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
          rw [Finset.card_pair hne] at hsub
          omega
        · intro _
          have hemp : (⊥ : SimpleGraph ↥S_W).edgeFinset = ∅ := by
            ext e; simp [SimpleGraph.mem_edgeFinset]
          rw [hemp, Finset.card_empty, Nat.cast_zero]
          have hdb := domainDepthBound_nonneg S_W.card
          positivity
      · have hn2 : 2 ≤ S_W.card := by omega
        let owner : ↥S_W → Fin D.numPieces := fun x ↦ (hS_in x.1 x.2).choose
        have howner_W : ∀ x : ↥S_W, owner x ∈ W := fun x ↦ (hS_in x.1 x.2).choose_spec.1
        have howner_reg : ∀ x : ↥S_W, x.1.1 ∈ D.region (owner x) :=
          fun x ↦ (hS_in x.1 x.2).choose_spec.2
        let wt : ↥(W : Set (Fin D.numPieces)) → ℝ :=
          fun α ↦ ((Finset.univ.filter fun x : ↥S_W ↦ owner x = α.1).card : ℝ)
        have hwt_nn : ∀ α : ↥(W : Set (Fin D.numPieces)), 0 ≤ wt α := fun _ ↦ Nat.cast_nonneg _
        have hwt_sum : ∑ α : ↥(W : Set (Fin D.numPieces)), wt α = (S_W.card : ℝ) := by
          have hnat : ∑ α : ↥(W : Set (Fin D.numPieces)),
              (Finset.univ.filter fun x : ↥S_W ↦ owner x = α.1).card = S_W.card := by
            rw [← Finset.card_biUnion]
            · have hall : (Finset.univ.biUnion fun α : ↥(W : Set (Fin D.numPieces)) ↦
                  Finset.univ.filter fun x : ↥S_W ↦ owner x = α.1) = Finset.univ := by
                ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter,
                  true_and, iff_true]
                exact ⟨⟨owner x, howner_W x⟩, rfl⟩
              rw [hall, Finset.card_univ, Fintype.card_coe]
            · intro a _ b _ hab
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro x h1 h2
              exact hab (Subtype.ext
                ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
          dsimp only [wt]; exact_mod_cast hnat
        obtain ⟨P_sub, Q_sub, R_sub, hPQ_d, hPR_d, hQR_d, hPQR_u, hR_card_sub, hPQ_nadj,
            hP_wt, hQ_wt⟩ :=
          planar_weighted_separator_of_isWagnerPlanar (D.quotGraph.induce (W : Set _))
            (D.quotGraph_induce_wagnerPlanar (W : Set _)) wt hwt_nn
        let P_W : Finset (Fin D.numPieces) := P_sub.image Subtype.val
        let Q_W : Finset (Fin D.numPieces) := Q_sub.image Subtype.val
        let R_W : Finset (Fin D.numPieces) := R_sub.image Subtype.val
        have hPW_sub : P_W ⊆ W := fun α h ↦ by
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h; exact a.2
        have hQW_sub : Q_W ⊆ W := fun α h ↦ by
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h; exact a.2
        have hRW_sub : R_W ⊆ W := fun α h ↦ by
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h; exact a.2
        have hPQ_W : Disjoint P_W Q_W := by
          rw [Finset.disjoint_left]
          intro α h1 h2
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp h2
          exact Finset.disjoint_left.mp hPQ_d ha (Subtype.ext hba ▸ hb)
        have hPR_W : Disjoint P_W R_W := by
          rw [Finset.disjoint_left]
          intro α h1 h2
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp h2
          exact Finset.disjoint_left.mp hPR_d ha (Subtype.ext hba ▸ hb)
        have hQR_W : Disjoint Q_W R_W := by
          rw [Finset.disjoint_left]
          intro α h1 h2
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp h2
          exact Finset.disjoint_left.mp hQR_d ha (Subtype.ext hba ▸ hb)
        have hPQR_W : P_W ∪ Q_W ∪ R_W = W := by
          ext α
          constructor
          · intro h
            simp only [Finset.mem_union] at h
            rcases h with (h | h) | h
            · exact hPW_sub h
            · exact hQW_sub h
            · exact hRW_sub h
          · intro hα
            have hm : (⟨α, hα⟩ : ↥(W : Set (Fin D.numPieces))) ∈ P_sub ∪ Q_sub ∪ R_sub := by
              rw [hPQR_u]; exact Finset.mem_univ _
            simp only [Finset.mem_union] at hm ⊢
            rcases hm with (h | h) | h
            · exact Or.inl (Or.inl (Finset.mem_image.mpr ⟨⟨α, hα⟩, h, rfl⟩))
            · exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨⟨α, hα⟩, h, rfl⟩))
            · exact Or.inr (Finset.mem_image.mpr ⟨⟨α, hα⟩, h, rfl⟩)
        have hPQ_W_nadj : ∀ α ∈ P_W, ∀ β ∈ Q_W, ¬ D.quotGraph.Adj α β := by
          intro α hα β hβ hadj
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hα
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hβ
          exact hPQ_nadj a ha b hb hadj
        have hRW_card : (R_W.card : ℝ) ≤ 8 * Real.sqrt (m : ℝ) := by
          have h1 : R_W.card = R_sub.card :=
            Finset.card_image_of_injective R_sub Subtype.val_injective
          have h2 : Fintype.card ↥(W : Set (Fin D.numPieces)) ≤ m := by
            have hle : Fintype.card ↥(W : Set (Fin D.numPieces)) ≤ Fintype.card (Fin D.numPieces) :=
              Fintype.card_subtype_le _
            simpa [m] using hle
          have h3 : Real.sqrt (Fintype.card ↥(W : Set (Fin D.numPieces)) : ℝ) ≤ Real.sqrt (m : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast h2)
          rw [h1]; linarith
        let S_of (A : Finset (Fin D.numPieces)) : Finset ↥P.freeSpace :=
          (Finset.univ.filter fun x : ↥S_W ↦ owner x ∈ A).image Subtype.val
        let S_P := S_of P_W
        let S_Q := S_of Q_W
        let S_r (r : Fin D.numPieces) : Finset ↥P.freeSpace := S_of {r}
        have hS_of_card : ∀ A : Finset (Fin D.numPieces),
            (S_of A).card = (Finset.univ.filter fun x : ↥S_W ↦ owner x ∈ A).card := fun A ↦
          Finset.card_image_of_injective _ Subtype.val_injective
        have hS_of_sub : ∀ A : Finset (Fin D.numPieces), S_of A ⊆ S_W := fun A z hz ↦ by
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz; exact x.2
        have hS_of_sum : ∀ A_sub : Finset ↥(W : Set (Fin D.numPieces)),
            ((S_of (A_sub.image Subtype.val)).card : ℝ) = ∑ α ∈ A_sub, wt α := by
          intro A_sub
          rw [hS_of_card]
          have hnat : (Finset.univ.filter fun x : ↥S_W ↦ owner x ∈ A_sub.image Subtype.val).card =
              ∑ α ∈ A_sub, (Finset.univ.filter fun x : ↥S_W ↦ owner x = α.1).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_biUnion]
              constructor
              · rintro ⟨α, hα, hEq⟩; exact ⟨α, hα, hEq.symm⟩
              · rintro ⟨α, hα, hEq⟩; exact ⟨α, hα, hEq.symm⟩
            · intro a _ b _ hab
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro x h1 h2
              exact hab (Subtype.ext
                ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
          dsimp only [wt]; exact_mod_cast hnat
        have hSP_le : (S_P.card : ℝ) ≤ (2 / 3 : ℝ) * (S_W.card : ℝ) := by
          dsimp only [S_P, P_W]; rw [hS_of_sum P_sub, ← hwt_sum]; exact hP_wt
        have hSQ_le : (S_Q.card : ℝ) ≤ (2 / 3 : ℝ) * (S_W.card : ℝ) := by
          dsimp only [S_Q, Q_W]; rw [hS_of_sum Q_sub, ← hwt_sum]; exact hQ_wt
        have hSP_lt : S_P.card < n := by
          have : (S_P.card : ℝ) < (S_W.card : ℝ) := by
            have : (2 : ℝ) ≤ (S_W.card : ℝ) := by exact_mod_cast hn2
            linarith
          rw [← hcard]; exact_mod_cast this
        have hSQ_lt : S_Q.card < n := by
          have : (S_Q.card : ℝ) < (S_W.card : ℝ) := by
            have : (2 : ℝ) ≤ (S_W.card : ℝ) := by exact_mod_cast hn2
            linarith
          rw [← hcard]; exact_mod_cast this
        have hcard_part : S_P.card + S_Q.card + ∑ r ∈ R_W, (S_r r).card = S_W.card := by
          have hR_sum : ∑ r ∈ R_W, (S_r r).card = (S_of R_W).card := by
            rw [hS_of_card]
            have h1 : ∀ r ∈ R_W, (S_r r).card =
                (Finset.univ.filter fun x : ↥S_W ↦ owner x = r).card := fun r _ ↦ by
              rw [hS_of_card]; congr 1; ext x; simp
            rw [Finset.sum_congr rfl h1, ← Finset.card_biUnion]
            · congr 1; ext x; simp [Finset.mem_biUnion]
            · intro r₁ _ r₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro x h1 h2
              exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          rw [hR_sum, hS_of_card, hS_of_card, hS_of_card]
          have hdisj_f : ∀ A B : Finset (Fin D.numPieces), Disjoint A B →
              Disjoint (Finset.univ.filter fun x : ↥S_W ↦ owner x ∈ A)
                (Finset.univ.filter fun x : ↥S_W ↦ owner x ∈ B) := by
            intro A B hAB
            rw [Finset.disjoint_left]
            intro x h1 h2
            exact Finset.disjoint_left.mp hAB (Finset.mem_filter.mp h1).2
              (Finset.mem_filter.mp h2).2
          rw [← Finset.card_union_of_disjoint (hdisj_f P_W Q_W hPQ_W),
            ← Finset.card_union_of_disjoint (by
              rw [Finset.disjoint_union_left]
              exact ⟨hdisj_f P_W R_W hPR_W, hdisj_f Q_W R_W hQR_W⟩)]
          have hall : (Finset.univ.filter fun x : ↥S_W ↦ owner x ∈ P_W) ∪
              (Finset.univ.filter fun x : ↥S_W ↦ owner x ∈ Q_W) ∪
              (Finset.univ.filter fun x : ↥S_W ↦ owner x ∈ R_W) = Finset.univ := by
            ext x
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            have hm : owner x ∈ P_W ∪ Q_W ∪ R_W := hPQR_W.symm ▸ howner_W x
            simpa only [Finset.mem_union] using hm
          rw [hall, Finset.card_univ, Fintype.card_coe]
        -- 3. Collect boundary portals `H_W` of `R_W` and build `(8 / ε)`-SSPD graphs `G_uv`.
        let H_W : Finset (P.ActiveTrap hgen × P.ActiveTrap hgen) := R_W.biUnion D.boundaryPortals
        have hHW_card : (H_W.card : ℝ) ≤ 32 * Real.sqrt (m : ℝ) := by
          have h1 : H_W.card ≤ 4 * R_W.card := by
            calc H_W.card ≤ ∑ r ∈ R_W, (D.boundaryPortals r).card := Finset.card_biUnion_le
              _ ≤ ∑ _r ∈ R_W, 4 := Finset.sum_le_sum fun r _ ↦ D.card_boundaryPortals_le r
              _ = 4 * R_W.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          have h1r : (H_W.card : ℝ) ≤ 4 * (R_W.card : ℝ) := by exact_mod_cast h1
          linarith
        have hHW_adj : ∀ uv ∈ H_W, P.trapRightAdj hgen uv.1 uv.2 := by
          intro uv huv
          obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp huv
          exact ((D.mem_boundaryPortals_iff r uv).mp hr).1
        let G_uv_fn (uv : P.ActiveTrap hgen × P.ActiveTrap hgen) : SimpleGraph ↥S_W :=
          (portal_sspd_graph_exists P hgen S_W w_W hw_W k hε uv).choose
        let G_H : SimpleGraph ↥S_W := H_W.sup G_uv_fn
        have hGH_card : ∀ [Fintype G_H.edgeSet],
            (G_H.edgeFinset.card : ℝ) ≤
              ((k + 1 : ℕ) : ℝ) * (32 * Real.sqrt (m : ℝ) * M *
                (2 * (Nat.log 2 S_W.card : ℝ) + 1)) * (S_W.card : ℝ) := by
          intro _
          have h1 := card_edgeFinset_finsetSup_le H_W G_uv_fn
          have h1r : (G_H.edgeFinset.card : ℝ) ≤
              ∑ uv ∈ H_W, ((G_uv_fn uv).edgeFinset.card : ℝ) := by exact_mod_cast h1
          have h2 : ∑ uv ∈ H_W, ((G_uv_fn uv).edgeFinset.card : ℝ) ≤
              ∑ _uv ∈ H_W, ((k + 1 : ℕ) : ℝ) * M * (S_W.card : ℝ) *
                (2 * (Nat.log 2 S_W.card : ℝ) + 1) :=
            Finset.sum_le_sum fun uv _ ↦
              (portal_sspd_graph_exists P hgen S_W w_W hw_W k hε uv).choose_spec.2
          rw [Finset.sum_const, nsmul_eq_mul] at h2
          have h3 : (H_W.card : ℝ) * (((k + 1 : ℕ) : ℝ) * M * (S_W.card : ℝ) *
                (2 * (Nat.log 2 S_W.card : ℝ) + 1)) ≤
              (32 * Real.sqrt (m : ℝ)) * (((k + 1 : ℕ) : ℝ) * M * (S_W.card : ℝ) *
                (2 * (Nat.log 2 S_W.card : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hHW_card (by positivity)
          linarith
        -- 4. For each `r ∈ R_W`, build a `TrapTreeRegion` spanner `G_r` on `S_r`, lift to `S_W`.
        have hSr_reg : ∀ r : Fin D.numPieces, ∀ x ∈ S_r r, x.1 ∈ D.region r := fun r x hx ↦ by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          have hyr : owner y = r := by simpa using (Finset.mem_filter.mp hy).2
          exact hyr ▸ howner_reg y
        let G_r_fn (r : Fin D.numPieces) : SimpleGraph ↥S_W :=
          (separator_piece_graph_exists D S_W w_W hw_W k hε hε1 r (S_r r) (hS_of_sub {r})
            (hSr_reg r)).choose
        let G_R : SimpleGraph ↥S_W := R_W.sup G_r_fn
        have hGR_card : ∀ [Fintype G_R.edgeSet],
            (G_R.edgeFinset.card : ℝ) ≤
              ((k + 1 : ℕ) : ℝ) * (1800 * (1 / ε) * (Real.log (S_W.card : ℝ) + 1) ^ 2) *
                (∑ r ∈ R_W, ((S_r r).card : ℝ)) := by
          intro _
          have h1 := card_edgeFinset_finsetSup_le R_W G_r_fn
          have h1r : (G_R.edgeFinset.card : ℝ) ≤
              ∑ r ∈ R_W, ((G_r_fn r).edgeFinset.card : ℝ) := by exact_mod_cast h1
          have h2 : ∑ r ∈ R_W, ((G_r_fn r).edgeFinset.card : ℝ) ≤
              ∑ r ∈ R_W, 1800 * (1 / ε) * ((k + 1 : ℕ) : ℝ) * ((S_r r).card : ℝ) *
                (Real.log (S_W.card : ℝ) + 1) ^ 2 :=
            Finset.sum_le_sum fun r _ ↦
              (separator_piece_graph_exists D S_W w_W hw_W k hε hε1 r (S_r r) (hS_of_sub {r})
                (hSr_reg r)).choose_spec.2
          have hfac : ∑ r ∈ R_W, (1800 * (1 / ε) * ((k + 1 : ℕ) : ℝ) * ((S_r r).card : ℝ) *
                (Real.log (S_W.card : ℝ) + 1) ^ 2) =
              ((k + 1 : ℕ) : ℝ) * (1800 * (1 / ε) * (Real.log (S_W.card : ℝ) + 1) ^ 2) *
                (∑ r ∈ R_W, ((S_r r).card : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
          linarith
        -- 5. Recurse on `(P_W, R_past ∪ R_W, S_P)` and `(Q_W, R_past ∪ R_W, S_Q)`.
        have hiso_P : ∀ α ∈ P_W, ∀ β : Fin D.numPieces,
            D.quotGraph.Adj α β → β ∈ P_W ∨ β ∈ R_past ∪ R_W := by
          intro α hα β hadj
          rcases hiso α (hPW_sub hα) β hadj with hβW | hβR
          · rw [← hPQR_W] at hβW
            simp only [Finset.mem_union] at hβW ⊢
            rcases hβW with (h | h) | h
            · exact Or.inl h
            · exact (hPQ_W_nadj α hα β h hadj).elim
            · exact Or.inr (Or.inr h)
          · exact Or.inr (Finset.mem_union_left _ hβR)
        have hiso_Q : ∀ α ∈ Q_W, ∀ β : Fin D.numPieces,
            D.quotGraph.Adj α β → β ∈ Q_W ∨ β ∈ R_past ∪ R_W := by
          intro α hα β hadj
          rcases hiso α (hQW_sub hα) β hadj with hβW | hβR
          · rw [← hPQR_W] at hβW
            simp only [Finset.mem_union] at hβW ⊢
            rcases hβW with (h | h) | h
            · exact (hPQ_W_nadj β h α hα hadj.symm).elim
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
          · exact Or.inr (Finset.mem_union_left _ hβR)
        have hdisj_P : Disjoint P_W (R_past ∪ R_W) :=
          Finset.disjoint_union_right.mpr ⟨hdisj.mono_left hPW_sub, hPR_W⟩
        have hdisj_Q : Disjoint Q_W (R_past ∪ R_W) :=
          Finset.disjoint_union_right.mpr ⟨hdisj.mono_left hQW_sub, hQR_W⟩
        have hSP_in : ∀ x ∈ S_P, ∃ α ∈ P_W, x.1 ∈ D.region α := by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          exact ⟨owner y, (Finset.mem_filter.mp hy).2, howner_reg y⟩
        have hSQ_in : ∀ x ∈ S_Q, ∃ α ∈ Q_W, x.1 ∈ D.region α := by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          exact ⟨owner y, (Finset.mem_filter.mp hy).2, howner_reg y⟩
        let embP : ↥S_P ↪ ↥S_W :=
          { toFun := fun x ↦ ⟨x.1, hS_of_sub P_W x.2⟩
            inj' := fun a b h ↦ Subtype.ext (congrArg (fun z : ↥S_W ↦ z.1) h) }
        let embQ : ↥S_Q ↪ ↥S_W :=
          { toFun := fun x ↦ ⟨x.1, hS_of_sub Q_W x.2⟩
            inj' := fun a b h ↦ Subtype.ext (congrArg (fun z : ↥S_W ↦ z.1) h) }
        obtain ⟨G_P, hGP_vft, hGP_card⟩ :=
          ih S_P.card hSP_lt P_W (R_past ∪ R_W) hdisj_P hiso_P S_P hSP_in
            (fun x ↦ w_W (embP x)) (fun x ↦ hw_W _) rfl
        obtain ⟨G_Q, hGQ_vft, hGQ_card⟩ :=
          ih S_Q.card hSQ_lt Q_W (R_past ∪ R_W) hdisj_Q hiso_Q S_Q hSQ_in
            (fun x ↦ w_W (embQ x)) (fun x ↦ hw_W _) rfl
        let G_W : SimpleGraph ↥S_W := G_H ⊔ G_R ⊔ mapGraph embP G_P ⊔ mapGraph embQ G_Q
        refine ⟨G_W, ?_, ?_⟩
        · -- **Stretch verification** (Lemma 3 `lem17`).
          intro F hF p q hpq ⟨γ, hγ0, hγ1, hγ_cont, hγ_dist, hγ_var, hγ_av_past⟩
          by_cases hhit : ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ uv ∈ H_W,
              (γ t).1 ∈ P.closedPortal hgen uv.1 uv.2
          · obtain ⟨t, ht, uv, huv_H, hγt⟩ := hhit
            have hr_geo : geodesicDist P.freeSpace p.1.1 (γ t) +
                geodesicDist P.freeSpace (γ t) q.1.1 =
                geodesicDist P.freeSpace p.1.1 q.1.1 := by
              have h1 := hγ_dist 0 (Set.left_mem_Icc.mpr zero_le_one) t ht
              have h2 := hγ_dist t ht 1 (Set.right_mem_Icc.mpr zero_le_one)
              rw [hγ0] at h1; rw [hγ1] at h2
              rw [sub_zero, abs_of_nonneg ht.1] at h1
              rw [abs_of_nonneg (sub_nonneg.mpr ht.2)] at h2
              linarith
            have hle_G : G_uv_fn uv ≤ G_W :=
              (Finset.le_sup (f := G_uv_fn) huv_H).trans
                (le_sup_left.trans (le_sup_left.trans le_sup_left))
            exact mono_sub_spanner hw_W hle_G
              ((portal_sspd_graph_exists P hgen S_W w_W hw_W k hε uv).choose_spec.1
                (hHW_adj uv huv_H) F hF p q hpq (γ t) hγt hr_geo)
          · push Not at hhit
            have hγ_av_all : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ R_past ∪ R_W,
                ∀ uv ∈ D.boundaryPortals r, (γ t).1 ∉ P.closedPortal hgen uv.1 uv.2 := by
              intro t ht r hr uv huv
              rcases Finset.mem_union.mp hr with hr_p | hr_W
              · exact hγ_av_past t ht r hr_p uv huv
              · exact hhit t ht uv (Finset.mem_biUnion.mpr ⟨r, hr_W, huv⟩)
            have hown_p_W : owner p.1 ∈ P_W ∪ Q_W ∪ R_W := hPQR_W.symm ▸ howner_W p.1
            simp only [Finset.mem_union] at hown_p_W
            rcases hown_p_W with (hpP | hpQ) | hpR
            · have hγ_inP := curve_stays_in_pieces_of_avoids_past D hiso_P hγ_cont
                ⟨owner p.1, hpP, hγ0.symm ▸ howner_reg p.1⟩ hγ_av_all
              obtain ⟨β_q, hβq_P, hq_reg⟩ := hγ_inP 1 (Set.right_mem_Icc.mpr zero_le_one)
              rw [hγ1] at hq_reg
              have hqP : owner q.1 ∈ P_W := by
                by_contra hnot
                obtain ⟨r, hr, uv, huv, hz⟩ := region_frontier_subset_past_portals D hiso_P
                  hβq_P hnot hq_reg (howner_reg q.1)
                exact hγ_av_all 1 (Set.right_mem_Icc.mpr zero_le_one) r hr uv huv (hγ1.symm ▸ hz)
              have hp_SP : p.1.1 ∈ S_P := Finset.mem_image.mpr
                ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpP⟩, rfl⟩
              have hq_SP : q.1.1 ∈ S_P := Finset.mem_image.mpr
                ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqP⟩, rfl⟩
              have hle_P : mapGraph embP G_P ≤ G_W := le_sup_right.trans le_sup_left
              refine lift_child_spanner hw_W embP (fun _ ↦ rfl) hle_P hp_SP hq_SP ?_
              let F_P : Finset ↥S_P := Finset.univ.filter fun y ↦ embP y ∈ F
              have hFP_card : F_P.card ≤ k := by
                have hsub : F_P.image embP ⊆ F := fun z hz ↦ by
                  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz; exact (Finset.mem_filter.mp hy).2
                calc F_P.card = (F_P.image embP).card :=
                      (Finset.card_image_of_injective F_P embP.injective).symm
                  _ ≤ F.card := Finset.card_le_card hsub
                  _ ≤ k := hF
              exact hGP_vft F_P hFP_card _ _
                (fun h ↦ hpq (Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.1.1) h))))
                ⟨γ, hγ0, hγ1, hγ_cont, hγ_dist, hγ_var, hγ_av_all⟩
            · have hγ_inQ := curve_stays_in_pieces_of_avoids_past D hiso_Q hγ_cont
                ⟨owner p.1, hpQ, hγ0.symm ▸ howner_reg p.1⟩ hγ_av_all
              obtain ⟨β_q, hβq_Q, hq_reg⟩ := hγ_inQ 1 (Set.right_mem_Icc.mpr zero_le_one)
              rw [hγ1] at hq_reg
              have hqQ : owner q.1 ∈ Q_W := by
                by_contra hnot
                obtain ⟨r, hr, uv, huv, hz⟩ := region_frontier_subset_past_portals D hiso_Q
                  hβq_Q hnot hq_reg (howner_reg q.1)
                exact hγ_av_all 1 (Set.right_mem_Icc.mpr zero_le_one) r hr uv huv (hγ1.symm ▸ hz)
              have hp_SQ : p.1.1 ∈ S_Q := Finset.mem_image.mpr
                ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpQ⟩, rfl⟩
              have hq_SQ : q.1.1 ∈ S_Q := Finset.mem_image.mpr
                ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqQ⟩, rfl⟩
              refine lift_child_spanner hw_W embQ (fun _ ↦ rfl) le_sup_right hp_SQ hq_SQ ?_
              let F_Q : Finset ↥S_Q := Finset.univ.filter fun y ↦ embQ y ∈ F
              have hFQ_card : F_Q.card ≤ k := by
                have hsub : F_Q.image embQ ⊆ F := fun z hz ↦ by
                  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz; exact (Finset.mem_filter.mp hy).2
                calc F_Q.card = (F_Q.image embQ).card :=
                      (Finset.card_image_of_injective F_Q embQ.injective).symm
                  _ ≤ F.card := Finset.card_le_card hsub
                  _ ≤ k := hF
              exact hGQ_vft F_Q hFQ_card _ _
                (fun h ↦ hpq (Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.1.1) h))))
                ⟨γ, hγ0, hγ1, hγ_cont, hγ_dist, hγ_var, hγ_av_all⟩
            · set r := owner p.1
              have hγ_in_r : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).1 ∈ D.region r :=
                curve_stays_in_piece_of_avoids_portals D r hγ_cont (hγ0.symm ▸ howner_reg p.1)
                  fun t ht uv huv ↦ hhit t ht uv (Finset.mem_biUnion.mpr ⟨r, hpR, huv⟩)
              have hq_own : owner q.1 = r := by
                by_contra hne
                have hqr : q.1.1.1 ∈ D.region r :=
                  hγ1 ▸ hγ_in_r 1 (Set.right_mem_Icc.mpr zero_le_one)
                obtain ⟨uv, huv, hz⟩ := D.inter_region_subset_portals (Ne.symm hne) hqr
                  (howner_reg q.1)
                exact hhit 1 (Set.right_mem_Icc.mpr zero_le_one) uv
                  (Finset.mem_biUnion.mpr ⟨r, hpR, huv⟩) (hγ1.symm ▸ hz)
              have hp_Sr : p.1.1 ∈ S_r r := Finset.mem_image.mpr
                ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [r]⟩, rfl⟩
              have hq_Sr : q.1.1 ∈ S_r r := Finset.mem_image.mpr
                ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hq_own]⟩, rfl⟩
              have hle_r : G_r_fn r ≤ G_W :=
                (Finset.le_sup (f := G_r_fn) hpR).trans
                  (le_sup_right.trans (le_sup_left.trans le_sup_left))
              exact mono_sub_spanner hw_W hle_r
                ((separator_piece_graph_exists D S_W w_W hw_W k hε hε1 r (S_r r) (hS_of_sub {r})
                  (hSr_reg r)).choose_spec.1 F hF p q hpq hp_Sr hq_Sr
                  ⟨γ, hγ0, hγ1, hγ_cont, hγ_var, hγ_in_r⟩)
        · -- **Edge-count telescoping**.
          intro _
          have hsup1 := card_edgeFinset_sup_le (G_H ⊔ G_R ⊔ mapGraph embP G_P) (mapGraph embQ G_Q)
          have hsup2 := card_edgeFinset_sup_le (G_H ⊔ G_R) (mapGraph embP G_P)
          have hsup3 := card_edgeFinset_sup_le G_H G_R
          have hmapP := card_edgeFinset_mapGraph_le embP G_P
          have hmapQ := card_edgeFinset_mapGraph_le embQ G_Q
          have htot_nat : G_W.edgeFinset.card ≤ G_H.edgeFinset.card + G_R.edgeFinset.card +
              G_P.edgeFinset.card + G_Q.edgeFinset.card := by
            change (G_H ⊔ G_R ⊔ mapGraph embP G_P ⊔ mapGraph embQ G_Q).edgeFinset.card ≤ _
            omega
          have htot : (G_W.edgeFinset.card : ℝ) ≤ (G_H.edgeFinset.card : ℝ) +
              (G_R.edgeFinset.card : ℝ) + (G_P.edgeFinset.card : ℝ) +
              (G_Q.edgeFinset.card : ℝ) := by exact_mod_cast htot_nat
          have hGR' : (G_R.edgeFinset.card : ℝ) ≤
              ((k + 1 : ℕ) : ℝ) * (1800 * (1 / ε) * (Real.log (S_W.card : ℝ) + 1) ^ 2) *
                ((∑ r ∈ R_W, (S_r r).card : ℕ) : ℝ) := by
            rw [Nat.cast_sum]; exact hGR_card
          exact domain_edge_telescope hε hM_nn hn2 hcard_part hSP_le hSQ_le htot hGH_card hGR'
            hGP_card hGQ_card
  -- Instantiate at the top level `W = Finset.univ`, `R_past = ∅`.
  have hS_in_univ : ∀ x ∈ S, ∃ α ∈ (Finset.univ : Finset (Fin D.numPieces)), x.1 ∈ D.region α := by
    intro x _
    have hfree : x.1 ∈ P.subRegion hgen Set.univ := by rw [P.subRegion_univ hgen]; exact x.2
    obtain ⟨τ, _, hτ⟩ := (P.mem_subRegion_iff hgen Set.univ x.1).mp hfree
    obtain ⟨α, hα, -⟩ := D.existsUnique_piece τ
    refine ⟨α, Finset.mem_univ _, ?_⟩
    rw [D.region_eq]
    exact (P.mem_subRegion_iff hgen _ _).mpr ⟨τ, hα, hτ⟩
  obtain ⟨G, hG_cond, hG_card⟩ := hind S.card Finset.univ ∅ (Finset.disjoint_empty_right _)
    (fun _ _ β _ ↦ Or.inl (Finset.mem_univ β)) S hS_in_univ w hw rfl
  refine ⟨G, ?_, ?_⟩
  · rw [isVFTSWP_iff]
    intro F hF
    refine isWeightedTSpanner_of_upper (fun x ↦ geodesicDist_self P.freeSpace x.1.1)
      (fun x y ↦ geodesicDist_nonneg P.freeSpace x.1.1 y.1.1)
      (fun x y z ↦ geodesicDist_triangle (P.intrinsicEDist_ne_top x.1.1 y.1.1)
        (P.intrinsicEDist_ne_top y.1.1 z.1.1))
      (fun x ↦ hw x.1) fun p q hpq ↦ ?_
    obtain ⟨γ, hγ0, hγ1, hγ_cont, hγ_dist, hγ_var⟩ := P.exists_geodesicCurve p.1.1 q.1.1
    obtain ⟨hreach, hle⟩ := hG_cond F hF p q hpq
      ⟨γ, hγ0, hγ1, hγ_cont, hγ_dist, hγ_var, fun _ _ _ hr ↦ absurd hr (Finset.notMem_empty _)⟩
    refine ⟨hreach, hle.trans_eq ?_⟩
    have hpq' : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
    rw [weightedPointDist_of_ne hpq, weightedPointDist_of_ne hpq']
  · intro _
    have h1 := hG_card
    by_cases h0 : S.card = 0
    · rw [h0, Nat.cast_zero] at h1 ⊢
      simp only [mul_zero, zero_mul] at h1 ⊢
      exact h1
    · have hn1 : 1 ≤ S.card := Nat.one_le_iff_ne_zero.mpr h0
      have hM_le : M ≤ 200 / ε := sspdConst_le hε hε1
      have hW_le := natLog2_mul_two_add_one_le S.card hn1
      have hD_le := domainDepthBound_le_three_mul_log_add_one S.card hn1
      have hm_le : (m : ℝ) ≤ 20 * ((P.numHoles + 1 : ℕ) : ℝ) := by
        have : m ≤ 20 * (P.numHoles + 1) := by have := D.numPieces_le; omega
        exact_mod_cast this
      have hsqrt_m : Real.sqrt (m : ℝ) ≤ 5 * Real.sqrt ((P.numHoles + 1 : ℕ) : ℝ) := by
        have h20 : Real.sqrt 20 ≤ 5 := by
          calc Real.sqrt 20 ≤ Real.sqrt (5 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
            _ = 5 := Real.sqrt_sq (by norm_num)
        calc Real.sqrt (m : ℝ)
            ≤ Real.sqrt (20 * ((P.numHoles + 1 : ℕ) : ℝ)) := Real.sqrt_le_sqrt hm_le
          _ = Real.sqrt 20 * Real.sqrt ((P.numHoles + 1 : ℕ) : ℝ) := Real.sqrt_mul (by norm_num) _
          _ ≤ 5 * Real.sqrt ((P.numHoles + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right h20 (Real.sqrt_nonneg _)
      have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt ((P.numHoles + 1 : ℕ) : ℝ) := by
        have hge : (1 : ℝ) ≤ ((P.numHoles + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos _)
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt ((P.numHoles + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt hge
      have hlog_nn : 0 ≤ Real.log (S.card : ℝ) + 1 := by
        linarith [Real.log_nonneg (by exact_mod_cast hn1 : (1 : ℝ) ≤ (S.card : ℝ))]
      have hstepA : 32 * Real.sqrt (m : ℝ) * M * (2 * (Nat.log 2 S.card : ℝ) + 1) *
            domainDepthBound S.card ≤
          288000 * (1 / ε) * Real.sqrt ((P.numHoles + 1 : ℕ) : ℝ) *
            (Real.log (S.card : ℝ) + 1) ^ 2 := by
        have ha : 32 * Real.sqrt (m : ℝ) * M ≤
            32 * (5 * Real.sqrt ((P.numHoles + 1 : ℕ) : ℝ)) * (200 / ε) := by
          have ha1 : 32 * Real.sqrt (m : ℝ) ≤ 32 * (5 * Real.sqrt ((P.numHoles + 1 : ℕ) : ℝ)) := by
            linarith
          exact mul_le_mul ha1 hM_le hM_nn (by positivity)
        have hb : (2 * (Nat.log 2 S.card : ℝ) + 1) * domainDepthBound S.card ≤
            (3 * (Real.log (S.card : ℝ) + 1)) * (3 * (Real.log (S.card : ℝ) + 1)) :=
          mul_le_mul hW_le hD_le (domainDepthBound_nonneg S.card) (by positivity)
        have hprod_nn : 0 ≤ (2 * (Nat.log 2 S.card : ℝ) + 1) * domainDepthBound S.card :=
          mul_nonneg (by positivity) (domainDepthBound_nonneg S.card)
        have hc := mul_le_mul ha hb hprod_nn (by positivity)
        have heq : 32 * (5 * Real.sqrt ((P.numHoles + 1 : ℕ) : ℝ)) * (200 / ε) *
            ((3 * (Real.log (S.card : ℝ) + 1)) * (3 * (Real.log (S.card : ℝ) + 1))) =
            288000 * (1 / ε) * Real.sqrt ((P.numHoles + 1 : ℕ) : ℝ) *
              (Real.log (S.card : ℝ) + 1) ^ 2 := by ring
        linarith
      have hstepB : 1800 * (1 / ε) * (Real.log (S.card : ℝ) + 1) ^ 2 ≤
          1800 * (1 / ε) * Real.sqrt ((P.numHoles + 1 : ℕ) : ℝ) *
            (Real.log (S.card : ℝ) + 1) ^ 2 := by
        have h1 : 1800 * (1 / ε) ≤ 1800 * (1 / ε) * Real.sqrt ((P.numHoles + 1 : ℕ) : ℝ) := by
          have : 0 ≤ 1800 * (1 / ε) := by positivity
          nlinarith
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      have hkn_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) := by positivity
      have hsn_nn : 0 ≤ (S.card : ℝ) := by positivity
      have hsum_le :
          32 * Real.sqrt (m : ℝ) * M * (2 * (Nat.log 2 S.card : ℝ) + 1) *
              domainDepthBound S.card +
            1800 * (1 / ε) * (Real.log (S.card : ℝ) + 1) ^ 2 ≤
          300000 * (1 / ε) * Real.sqrt ((P.numHoles + 1 : ℕ) : ℝ) *
            (Real.log (S.card : ℝ) + 1) ^ 2 := by
        have : 0 ≤ (1 / ε) * Real.sqrt ((P.numHoles + 1 : ℕ) : ℝ) *
            (Real.log (S.card : ℝ) + 1) ^ 2 := by positivity
        linarith
      have hfinal := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le hkn_nn) hsn_nn
      calc (G.edgeFinset.card : ℝ)
          ≤ ((k + 1 : ℕ) : ℝ) *
              (32 * Real.sqrt (m : ℝ) * M * (2 * (Nat.log 2 S.card : ℝ) + 1) *
                  domainDepthBound S.card +
                1800 * (1 / ε) * (Real.log (S.card : ℝ) + 1) ^ 2) * (S.card : ℝ) := h1
        _ ≤ ((k + 1 : ℕ) : ℝ) *
              (300000 * (1 / ε) * Real.sqrt ((P.numHoles + 1 : ℕ) : ℝ) *
                (Real.log (S.card : ℝ) + 1) ^ 2) * (S.card : ℝ) := hfinal
        _ = 300000 * (1 / ε) * ((k + 1 : ℕ) : ℝ) * (S.card : ℝ) *
              Real.sqrt ((P.numHoles + 1 : ℕ) : ℝ) * (Real.log (S.card : ℝ) + 1) ^ 2 := by ring

end GenericDomainSpanner

/-! ### 3. Theorem 3 (`thm:polydom`): General Polygonal Domain VFTSWP & Concrete Witness -/

section Theorem3

/-- **Theorem 3 (`thm:polydom`, `main.tex` lines 648–660)**: for EVERY polygonal domain `P` with
`h = P.numHoles` holes, finite point set `S ⊆ P.freeSpace`, nonnegative weight function
`w : ↥S → ℝ`, fault tolerance `k : ℕ`, and `0 < ε ≤ 1`, there exists a geodesic `(k, 6 + ε, w)`-
VFTSWP on `↥S` with at most
`300000 * (1 / ε) * (k + 1) * S.card * √(P.numHoles + 1) * (Real.log S.card + 1) ^ 2` edges. -/
theorem polygonalDomain_vftswp (P : PolygonalDomain) (S : Finset ↥P.freeSpace)
    (w : ↥S → ℝ) (hw : ∀ x : ↥S, 0 ≤ w x) (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ G : SimpleGraph ↥S,
      IsVFTSWP G (fun a b ↦ geodesicDist P.freeSpace a.1 b.1) w k (6 + ε) ∧
      ∀ [Fintype G.edgeSet],
        (G.edgeFinset.card : ℝ) ≤
          300000 * (1 / ε) * ((k + 1 : ℕ) : ℝ) * (S.card : ℝ) *
            Real.sqrt ((P.numHoles + 1 : ℕ) : ℝ) * (Real.log (S.card : ℝ) + 1) ^ 2 := by
  classical
  obtain ⟨u, hu, hgen⟩ := P.exists_generic_rotation
  let e := rotAffEquiv u hu
  let he := isometry_rotAffEquiv u hu
  let P' := P.mapIso e he
  have himg : e '' P.freeSpace = P'.freeSpace := (P.mapIso_freeSpace e he).symm
  let φ : ↥P.freeSpace ↪ ↥P'.freeSpace :=
    { toFun := fun p ↦ ⟨e p.1, himg ▸ Set.mem_image_of_mem e p.2⟩
      inj' := fun a b hab ↦ Subtype.ext (e.injective (congrArg Subtype.val hab)) }
  let S' : Finset ↥P'.freeSpace := S.map φ
  have hS'_card : S'.card = S.card := Finset.card_map φ
  let eS : ↥S ≃ ↥S' :=
    { toFun := fun x ↦ ⟨φ x.1, Finset.mem_map_of_mem φ x.2⟩
      invFun := fun y ↦
        ⟨⟨e.symm y.1.1, by
          obtain ⟨a, _, ha⟩ := Finset.mem_map.mp y.2
          have ha' : e a.1 = y.1.1 := congrArg Subtype.val ha
          rw [← ha', e.symm_apply_apply]; exact a.2⟩, by
          obtain ⟨a, haS, ha⟩ := Finset.mem_map.mp y.2
          have ha' : e a.1 = y.1.1 := congrArg Subtype.val ha
          have hsub_eq : (⟨e.symm y.1.1, by
            obtain ⟨a', _, ha'2⟩ := Finset.mem_map.mp y.2
            have ha'3 : e a'.1 = y.1.1 := congrArg Subtype.val ha'2
            rw [← ha'3, e.symm_apply_apply]; exact a'.2⟩ : ↥P.freeSpace) = a := by
            apply Subtype.ext
            change e.symm y.1.1 = a.1
            rw [← ha', e.symm_apply_apply]
          rwa [hsub_eq]⟩
      left_inv := fun x ↦ Subtype.ext (Subtype.ext (e.symm_apply_apply x.1.1))
      right_inv := fun y ↦ Subtype.ext (Subtype.ext (e.apply_symm_apply y.1.1)) }
  let w' : ↥S' → ℝ := fun y ↦ w (eS.symm y)
  have hw' : ∀ y : ↥S', 0 ≤ w' y := fun y ↦ hw (eS.symm y)
  obtain ⟨G', hG'_vft, hG'_card⟩ := polygonalDomain_vftswp_generic P' hgen S' w' hw' k hε hε1
  have hd_eq : ∀ x y : ↥S,
      geodesicDist P'.freeSpace (eS x).1 (eS y).1 = geodesicDist P.freeSpace x.1 y.1 :=
    fun x y ↦ geodesicDist_mapIso e he himg x.1 y.1
  have hw_eq : ∀ x : ↥S, w' (eS x) = w x := fun x ↦ by
    dsimp only [w']; rw [eS.symm_apply_apply]
  obtain ⟨G, hG_vft, hG_le⟩ := exists_vftswp_of_equiv eS
    (fun x ↦ geodesicDist_self P.freeSpace x.1)
    (fun x y ↦ geodesicDist_nonneg P.freeSpace x.1 y.1)
    (fun x y z ↦ geodesicDist_triangle (P.intrinsicEDist_ne_top x.1 y.1)
      (P.intrinsicEDist_ne_top y.1 z.1))
    hw hd_eq hw_eq hG'_vft
  refine ⟨G, hG_vft, ?_⟩
  intro _
  have h1 : (G.edgeFinset.card : ℝ) ≤ (G'.edgeFinset.card : ℝ) := by exact_mod_cast hG_le
  have h2 := hG'_card
  rw [hS'_card, P.mapIso_numHoles e he] at h2
  exact h1.trans h2

/-- Positive-`k` form of **Theorem 3 (`thm:polydom`, `main.tex` line 650)**: for `k ≥ 1`, the edge
count is at most
`600000 * (1 / ε) * k * S.card * √(P.numHoles + 1) * (Real.log S.card + 1) ^ 2`. -/
theorem polygonalDomain_vftswp_of_pos (P : PolygonalDomain) (S : Finset ↥P.freeSpace)
    (w : ↥S → ℝ) (hw : ∀ x : ↥S, 0 ≤ w x) {k : ℕ} (hk : 1 ≤ k)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ G : SimpleGraph ↥S,
      IsVFTSWP G (fun a b ↦ geodesicDist P.freeSpace a.1 b.1) w k (6 + ε) ∧
      ∀ [Fintype G.edgeSet],
        (G.edgeFinset.card : ℝ) ≤
          600000 * (1 / ε) * (k : ℝ) * (S.card : ℝ) *
            Real.sqrt ((P.numHoles + 1 : ℕ) : ℝ) * (Real.log (S.card : ℝ) + 1) ^ 2 := by
  obtain ⟨G, hGvft, hGcard⟩ := polygonalDomain_vftswp P S w hw k hε hε1
  refine ⟨G, hGvft, ?_⟩
  intro _
  refine hGcard.trans ?_
  have hk2 : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
    have : k + 1 ≤ 2 * k := by omega
    exact_mod_cast this
  have hnn : 0 ≤ (1 / ε) * (S.card : ℝ) * Real.sqrt ((P.numHoles + 1 : ℕ) : ℝ) *
      (Real.log (S.card : ℝ) + 1) ^ 2 := by positivity
  nlinarith

/-- Concrete non-degenerate joint witness for Theorem 3 (`polygonalDomain_vftswp`): outer right
triangle `(0, 10, 10 I)` with one strictly enclosed triangular hole `(1 + I, 2 + I, 1 + 2 I)`
(`P.numHoles = 1`), four distinct weighted points in `P.freeSpace`, `k = 1`, `ε = 1 / 2`. -/
theorem polygonalDomain_vftswp_witness :
    ∃ (P : PolygonalDomain) (S : Finset ↥P.freeSpace) (w : ↥S → ℝ) (G : SimpleGraph ↥S),
      P.numHoles = 1 ∧
      S.card = 4 ∧
      (∀ x : ↥S, 0 ≤ w x) ∧
      IsVFTSWP G (fun a b ↦ geodesicDist P.freeSpace a.1 b.1) w 1 (6 + 1 / 2) ∧
      ∀ [Fintype G.edgeSet],
        (G.edgeFinset.card : ℝ) ≤
          300000 * (1 / (1 / 2 : ℝ)) * ((1 + 1 : ℕ) : ℝ) * (4 : ℝ) *
            Real.sqrt ((1 + 1 : ℕ) : ℝ) * (Real.log 4 + 1) ^ 2 := by
  classical
  obtain ⟨P, S, hholes, hcard⟩ := exists_triangleWithHole_domain
  let w : ↥S → ℝ := fun x ↦ |x.1.1.re| + |x.1.1.im| + 1
  have hw : ∀ x : ↥S, 0 ≤ w x := fun x ↦ by dsimp only [w]; positivity
  obtain ⟨G, hGvft, hGcard⟩ :=
    polygonalDomain_vftswp P S w hw 1 (ε := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨P, S, w, G, hholes, hcard, hw, hGvft, ?_⟩
  intro _
  have h1 := hGcard
  rw [hcard, hholes] at h1
  simpa using h1

end Theorem3

end Papers.arxiv_2103_05931
