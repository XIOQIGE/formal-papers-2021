module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel W. Cranston, Jiaxi Nie, Jacques Verstraëte, and Alexandra Wesolek, "On Asymptotic Packing
of Geometric Graphs", arXiv:2111.03933, https://arxiv.org/abs/2111.03933. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2111_03933.GeometricPacking
public import Papers.arxiv_2111_03933.PlanarCGGClassification
public import PaperLib.Combinatorics.BlockDesign.SteinerTripleExistence

import Mathlib.Data.Finset.Sort

/-!
# Canonical Plane CGG Realizations and Geometric Packing of `C_3` and `C_4`

Formalizes the canonical strictly convex realization of plane CGGs and the geometric packing
constructions for `P*(C_3)`, `P(C_3)`, and `P(C_4)` from Section 3 (`sec:geometric`) of
Cranston, Nie, Verstraëte, and Wesolek (*On Asymptotic Packing of Geometric Graphs*,
`arXiv:2111.03933`) under standard Lean axioms:

- `parabolicPos` and `cgg_mem_planeConvexDrawings_of_isPlaneCGG`: placement `(i, -i^2)` in `P*(G)`.
- `isGeometricPackable_planeConvexDrawings_C3` and `isGeometricPackable_planeDrawings_C3`:
  packability of `P*(C_3)` and `P(C_3)` via Bose's Steiner triple systems of order `6k + 3`.
- `isGeometricPackable_planeDrawings_C4`: packability of `P(C_4)` via clockwise radial sorting
  around an extreme vertex and iterative 2-vertex deletion.

## Source correspondence
- Section 1.2 and Section 3 (`sec:geometric`) of `arXiv:2111.03933`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2111_03933

open Set Filter Topology
open scoped Real InnerProductSpace
/-! ### Section 1: Canonical Strictly Convex Realization of Plane CGGs -/

section ParabolicRealization

/-- Canonical strictly clockwise convex placement of `Fin m` on the downward-opening parabola
`t ↦ (t, -t^2)` in `ℝ²`. -/
def parabolicPos (m : ℕ) (i : Fin m) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(i.val : ℝ), -((i.val : ℝ) ^ 2)]

@[simp]
theorem parabolicPos_apply_zero (m : ℕ) (i : Fin m) : parabolicPos m i 0 = (i.val : ℝ) := rfl

@[simp]
theorem parabolicPos_apply_one (m : ℕ) (i : Fin m) : parabolicPos m i 1 = -((i.val : ℝ) ^ 2) := rfl
private lemma planarCross_parabolicPos {m : ℕ} (a b c : Fin m) :
    EuclideanGeometry.planarCross (parabolicPos m b - parabolicPos m a)
      (parabolicPos m c - parabolicPos m a) =
      ((b.val : ℝ) - (a.val : ℝ)) * ((c.val : ℝ) - (b.val : ℝ)) *
        ((a.val : ℝ) - (c.val : ℝ)) := by
  rw [EuclideanGeometry.planarCross_def]
  simp only [PiLp.sub_apply, parabolicPos_apply_zero, parabolicPos_apply_one]; ring
private lemma not_segmentsCross_of_inGeneralPosition_eq {n : ℕ}
    {pos : Fin n → EuclideanSpace ℝ (Fin 2)} (hgp : EuclideanSpace.InGeneralPosition pos)
    {u v x y : Fin n} (huv : u ≠ v) (hxy : x ≠ y) (hne : s(u, v) ≠ s(x, y))
    (hshare : u = x ∨ u = y ∨ v = x ∨ v = y) :
    ¬ SegmentsCross (pos u) (pos v) (pos x) (pos y) := by
  have hsh : ∀ {a b c : Fin n}, a ≠ b → a ≠ c → b ≠ c →
      ¬ SegmentsCross (pos a) (pos b) (pos a) (pos c) := fun hab hac hbc ↦ by
    rw [SegmentsCross_def, openSegment_inter_openSegment_eq_empty_of_affineIndependent
      ((EuclideanGeometry.planarCross_ne_zero_iff_affineIndependent _ _ _).mp
        (planarCross_ne_zero_of_inGeneralPosition hgp hab hac hbc))]; simp
  rcases hshare with rfl | rfl | rfl | rfl
  · exact hsh huv hxy (fun h ↦ hne (h ▸ rfl))
  · rw [segmentsCross_comm_right]; exact hsh huv hxy.symm (fun h ↦ hne (h ▸ Sym2.eq_swap))
  · rw [segmentsCross_comm_left]; exact hsh huv.symm hxy (fun h ↦ hne (h ▸ Sym2.eq_swap))
  · rw [segmentsCross_comm_left, segmentsCross_comm_right]
    exact hsh huv.symm hxy.symm (fun h ↦ hne (h ▸ rfl))
private lemma parabolicPos_affineIndependent {m : ℕ} {a b c : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    AffineIndependent ℝ ![parabolicPos m a, parabolicPos m b, parabolicPos m c] := by
  rw [← EuclideanGeometry.planarCross_ne_zero_iff_affineIndependent, planarCross_parabolicPos]
  have hab' : (a.val : ℝ) ≠ (b.val : ℝ) :=
    (Nat.cast_injective (R := ℝ)).ne (Fin.val_ne_of_ne hab)
  have hac' : (a.val : ℝ) ≠ (c.val : ℝ) :=
    (Nat.cast_injective (R := ℝ)).ne (Fin.val_ne_of_ne hac)
  have hbc' : (b.val : ℝ) ≠ (c.val : ℝ) :=
    (Nat.cast_injective (R := ℝ)).ne (Fin.val_ne_of_ne hbc)
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab'.symm) (sub_ne_zero.mpr hbc'.symm))
    (sub_ne_zero.mpr hac')

/-- The canonical parabolic placement `parabolicPos m` is in general position in `ℝ²`. -/
theorem inGeneralPosition_parabolicPos (m : ℕ) :
    EuclideanSpace.InGeneralPosition (parabolicPos m) := by
  intro s hs
  by_cases hs2 : s.card ≤ 2
  · by_cases hs0 : s = ∅
    · subst hs0; exact affineIndependent_of_subsingleton ℝ _
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hs0
      have hsub : Subsingleton {x : s // x ≠ ⟨a, ha⟩} := ⟨fun x y ↦ Subtype.ext <| Subtype.ext <|
        Finset.card_le_one.mp (show (s.erase a).card ≤ 1 by rw [Finset.card_erase_of_mem ha]; omega)
          _ (Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr x.2, x.1.2⟩)
          _ (Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr y.2, y.1.2⟩)⟩
      rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (⟨a, ha⟩ : s)]
      refine linearIndependent_iff'.mpr fun t g hg i hi ↦ ?_
      have herase : t.erase i = ∅ := Finset.eq_empty_of_forall_notMem fun j hj ↦
        (Finset.ne_of_mem_erase hj) (Subsingleton.elim j i)
      rw [← Finset.add_sum_erase t _ hi, herase, Finset.sum_empty, add_zero, smul_eq_zero] at hg
      refine hg.resolve_right (sub_ne_zero.mpr fun h ↦ i.2 (Subtype.ext ?_))
      have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
      simp only [parabolicPos_apply_zero, Nat.cast_inj, Fin.val_eq_val] at h0
      exact h0
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (show s.card = 3 by omega)
    let f : ({a, b, c} : Finset (Fin m)) → Fin 3 :=
      fun x ↦ if x.1 = a then 0 else if x.1 = b then 1 else 2
    have hfinj : Function.Injective f := fun ⟨x, hx⟩ ⟨y, hy⟩ hxy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy; dsimp only [f] at hxy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        simp [hab.symm, hac.symm, hbc.symm] at hxy ⊢
    have hcomp : (fun x : ({a, b, c} : Finset (Fin m)) ↦ parabolicPos m x.1) =
        ![parabolicPos m a, parabolicPos m b, parabolicPos m c] ∘ f := by
      ext ⟨x, hx⟩ j
      simp only [Finset.mem_insert, Finset.mem_singleton, Function.comp_apply, f] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> simp [hab.symm, hac.symm, hbc.symm]
    rw [hcomp]; exact (parabolicPos_affineIndependent hab hac hbc).comp_embedding ⟨f, hfinj⟩

/-- The canonical parabolic placement `parabolicPos m` is in strictly convex position. -/
theorem inStrictlyConvexPosition_parabolicPos (m : ℕ) :
    InStrictlyConvexPosition (parabolicPos m) := by
  refine ⟨inGeneralPosition_parabolicPos m, fun i hmem ↦ ?_⟩
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 * (i.val : ℝ), (1 : ℝ)]
  have hinner : ∀ j : Fin m,
      inner ℝ u (parabolicPos m j) = (i.val : ℝ) ^ 2 - ((j.val : ℝ) - (i.val : ℝ)) ^ 2 := fun j ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [u, parabolicPos_apply_zero, parabolicPos_apply_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, star_trivial]; ring
  rw [convexHull_eq] at hmem; rcases hmem with ⟨ι, t, w, z, hw0, hw1, hz, hcomb⟩
  have hlt : ∀ k ∈ t, inner ℝ u (z k) < (i.val : ℝ) ^ 2 := fun k hk ↦ by
    rcases hz k hk with ⟨j, hj, hzj⟩; rw [← hzj, hinner]
    have := sq_pos_of_ne_zero
      (sub_ne_zero.mpr ((Nat.cast_injective (R := ℝ)).ne (Fin.val_ne_of_ne hj)))
    linarith
  obtain ⟨k₀, hk₀, hwk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by linarith : ∑ k ∈ t, w k ≠ 0)
  have hsum_lt : ∑ k ∈ t, w k * inner ℝ u (z k) < ∑ k ∈ t, w k * (i.val : ℝ) ^ 2 :=
    Finset.sum_lt_sum (fun k hk ↦ mul_le_mul_of_nonneg_left (hlt k hk).le (hw0 k hk))
      ⟨k₀, hk₀, mul_lt_mul_of_pos_left (hlt k₀ hk₀) (lt_of_le_of_ne (hw0 k₀ hk₀) hwk₀.symm)⟩
  have hlin : inner ℝ u (t.centerMass w z) = ∑ k ∈ t, w k * inner ℝ u (z k) := by
    rw [Finset.centerMass_eq_of_sum_1 t z hw1, inner_sum]
    exact Finset.sum_congr rfl fun k _ ↦ real_inner_smul_right _ _ _
  rw [← Finset.sum_mul, hw1, one_mul] at hsum_lt
  rw [hcomb, hinner i, sub_self, zero_pow (by decide), sub_zero] at hlin; linarith
private lemma between_lt_iff_mul_pos {m : ℕ} {u v x : Fin m} :
    ((u < x ∧ x < v) ∨ (v < x ∧ x < u)) ↔
      0 < ((x.val : ℝ) - (v.val : ℝ)) * ((u.val : ℝ) - (x.val : ℝ)) := by
  simp only [Fin.lt_def]; constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      have := Nat.cast_lt (α := ℝ).mpr h1 <;> have := Nat.cast_lt (α := ℝ).mpr h2
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · exact mul_pos (by linarith) (by linarith)
  · intro hpos; rcases mul_pos_iff.mp hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨Nat.cast_lt (α := ℝ).mp (by linarith), Nat.cast_lt (α := ℝ).mp (by linarith)⟩
    · exact Or.inl ⟨Nat.cast_lt (α := ℝ).mp (by linarith), Nat.cast_lt (α := ℝ).mp (by linarith)⟩

/-- Every plane CGG `G` on `Fin m` is realized as a plane convex geometric graph in `P*(G)` via
`parabolicPos m`. -/
theorem cgg_mem_planeConvexDrawings_of_isPlaneCGG {m : ℕ} {G : SimpleGraph (Fin m)}
    (hplane : IsPlaneCGG G) :
    (⟨parabolicPos m, inGeneralPosition_parabolicPos m, G⟩ : GeometricGraph m) ∈
      planeConvexDrawings G := by
  refine ⟨?_, inStrictlyConvexPosition_parabolicPos m, ⟨SimpleGraph.Iso.refl⟩⟩
  intro u v x y huv hxy hne hcross; dsimp only at huv hxy hcross
  have huv_ne : u ≠ v := G.ne_of_adj huv; have hxy_ne : x ≠ y := G.ne_of_adj hxy
  by_cases hshare : u = x ∨ u = y ∨ v = x ∨ v = y
  · exact not_segmentsCross_of_inGeneralPosition_eq (inGeneralPosition_parabolicPos m)
      huv_ne hxy_ne hne hshare hcross
  push Not at hshare; obtain ⟨hux, huy, hvx, hvy⟩ := hshare
  have hgp4 := inGeneralPosition_fin_four_of_affineIndependent
    (parabolicPos_affineIndependent huv_ne hux hvx) (parabolicPos_affineIndependent huv_ne huy hvy)
    (parabolicPos_affineIndependent hux huy hxy_ne) (parabolicPos_affineIndependent hvx hvy hxy_ne)
  obtain ⟨hneg, _⟩ := (segmentsCross_iff_planarCross_neg hgp4).mp hcross
  rw [planarCross_parabolicPos, planarCross_parabolicPos] at hneg
  set px := ((x.val : ℝ) - (v.val : ℝ)) * ((u.val : ℝ) - (x.val : ℝ))
  set py := ((y.val : ℝ) - (v.val : ℝ)) * ((u.val : ℝ) - (y.val : ℝ))
  have hvu_sq : 0 < ((v.val : ℝ) - (u.val : ℝ)) ^ 2 := sq_pos_of_ne_zero
    (sub_ne_zero.mpr ((Nat.cast_injective (R := ℝ)).ne (Fin.val_ne_of_ne huv_ne.symm)))
  have hpxy : px * py < 0 := by
    have : ((v.val : ℝ) - (u.val : ℝ)) ^ 2 * (px * py) < 0 := by
      convert hneg using 1; dsimp [px, py]; ring
    nlinarith
  have hxor : ((u < x ∧ x < v) ∨ (v < x ∧ x < u)) ↔ ¬ ((u < y ∧ y < v) ∨ (v < y ∧ y < u)) := by
    rw [between_lt_iff_mul_pos, between_lt_iff_mul_pos]; change 0 < px ↔ ¬ (0 < py)
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hpxy.ne) with hpx_neg | hpx_pos
    · exact ⟨fun h ↦ absurd h (not_lt_of_gt hpx_neg), fun h ↦ absurd (by nlinarith : 0 < py) h⟩
    · exact ⟨fun _ ↦ not_lt_of_gt (by nlinarith : py < 0), fun _ ↦ hpx_pos⟩
  refine hplane huv hxy ?_; rw [CyclicCrosses_def]
  rw [inOpenCwArc_iff_lt, inOpenCwArc_iff_lt, inOpenCwArc_iff_lt, inOpenCwArc_iff_lt] at *
  have := Fin.val_ne_of_ne huv_ne; have := Fin.val_ne_of_ne hux; have := Fin.val_ne_of_ne huy
  have := Fin.val_ne_of_ne hvx; have := Fin.val_ne_of_ne hvy
  simp only [Fin.lt_def] at hxor ⊢; omega

end ParabolicRealization
theorem tendsto_linear_div_choose_two (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (c * (n : ℝ)) / ((Nat.choose n 2 : ℕ) : ℝ)) atTop (nhds 0) := by
  refine Tendsto.congr' ?_
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
      Tendsto (fun n : ℕ ↦ (2 * c) / ((n : ℝ) - 1)) atTop (nhds 0))
  rw [Filter.EventuallyEq, eventually_atTop]; refine ⟨2, fun n hn ↦ ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
  rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num),
    Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]; field_simp [hn0, hn1]; ring
theorem isGeometricPackable_of_uncovered_nat {d e : ℕ} {F : Set (GeometricGraph d)}
    (hF : ∀ G' ∈ F, G'.edgeCount = e) (he : 0 < e) {r : ℕ → ℝ}
    (hr : Tendsto (fun n : ℕ ↦ r n / ((n.choose 2 : ℕ) : ℝ)) atTop (nhds 0))
    (hpack : ∀ (n : ℕ) (G : GeometricGraph n), G.graph = ⊤ →
      ∃ k : ℕ, IsGeometricPackingSize G F k ∧ (G.edgeCount : ℝ) ≤ (k * e : ℝ) + r n) :
    IsGeometricPackable F e := by
  intro H htop
  refine asymptoticallyPackedBy_of_uncovered_bound hF he
    (eventually_atTop.mpr ⟨2, fun n hn ↦ by
      rw [(H n).edgeCount_eq_choose_two_of_graph_eq_top (htop n)]; exact Nat.choose_pos hn⟩)
    (eventually_atTop.mpr ⟨0, fun n _ ↦ by
      obtain ⟨k, hpack_k, hbound⟩ := hpack n (H n) (htop n)
      have hle : ((geometricPackingNum (H n) F * e : ℕ) : ℝ) ≥ (k * e : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right e
          (le_geometricPackingNum (fun G' hG' ↦ hF G' hG' ▸ he) hpack_k)
      linarith⟩)
    (hr.congr' (Filter.EventuallyEq.symm (eventually_atTop.mpr
      ⟨0, fun n _ ↦ by simp only [(H _).edgeCount_eq_choose_two_of_graph_eq_top (htop _)]⟩)))
theorem exists_emb_of_card_ge {n m : ℕ} {S : Finset (Fin n)} (hcard : m ≤ S.card) :
    ∃ v : Fin m ↪ Fin n, ∀ j : Fin m, v j ∈ S := by
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin m ≃ T := (Fintype.equivFinOfCardEq (by simp [hT_card])).symm
  exact ⟨⟨fun j ↦ (e j).1, fun a b h ↦ e.injective (Subtype.ext h)⟩, fun j ↦ hT_sub (e j).2⟩

/-! ### Section 2: Geometric Packability of `P*(C_3)` and `P(C_3)` -/

section PackableC3
private lemma edgeCount_eq_three_of_mem_planeDrawings_C3 {D : GeometricGraph 3}
    (hD : D ∈ planeDrawings (convexCycle 3)) : D.edgeCount = 3 := by
  classical
  rw [edgeCount_eq_of_mem_planeDrawings hD, ← cggEdgeCount_eq_card_edgeFinset,
    cggEdgeCount_convexCycle (by omega)]
private lemma isPlane_of_graph_eq_convexCycle_three {G : GeometricGraph 3}
    (hG : G.graph = convexCycle 3) : G.IsPlane := by
  rw [G.isPlane_iff_disjoint_segment]; intro u v x y _ _ hux huy hvx hvy
  exfalso; fin_cases u <;> fin_cases v <;> fin_cases x <;> fin_cases y <;> simp_all
private lemma isGeometricPackingSize_C3_of_steiner {n m : ℕ} (H : GeometricGraph n)
    (htop : H.graph = ⊤) (hmn : m ≤ n) {blocks : Finset (Finset (Fin m))}
    [hS : IsSteinerTriple blocks] :
    IsGeometricPackingSize H (planeConvexDrawings (convexCycle 3)) blocks.card := by
  let bEquiv : Fin blocks.card ≃ blocks := (Fintype.equivFinOfCardEq (Fintype.card_coe blocks)).symm
  let eB : ∀ idx : Fin blocks.card, Fin 3 ≃ (bEquiv idx).1 := fun idx ↦
    (Fintype.equivFinOfCardEq (by simp [SteinerTriple.card_of_mem (bEquiv idx).2])).symm
  let emb : Fin blocks.card → (Fin 3 ↪ Fin n) := fun idx ↦
    ⟨fun j ↦ ⟨(eB idx j).1.val, Nat.lt_of_lt_of_le (eB idx j).1.isLt hmn⟩,
     fun j₁ j₂ h ↦ (eB idx).injective (Subtype.ext (Fin.ext (Fin.mk.inj h)))⟩
  let copies : Fin blocks.card → GeometricSubgraph H 3 := fun idx ↦
    ⟨emb idx, convexCycle 3, fun {u v} huv ↦ by rw [htop]; exact (emb idx).injective.ne huv.2.1⟩
  refine ⟨copies, fun idx ↦ ⟨(copies idx).toGeometricGraph,
    ⟨isPlane_of_graph_eq_convexCycle_three rfl,
     inStrictlyConvexPosition_of_fin_three (copies idx).toGeometricGraph.inGeneralPosition,
     ⟨SimpleGraph.Iso.refl⟩⟩, GeometricGraph.Congruent.refl _⟩, ?_⟩
  intro idx₁ idx₂ hne; rw [Finset.disjoint_left]; intro e he₁ he₂; classical
  simp only [GeometricSubgraph.edgeFinset_def, Finset.mem_image] at he₁ he₂
  rcases he₁ with ⟨e₁, he₁, rfl⟩; rcases he₂ with ⟨e₂, he₂, heq⟩
  rw [SimpleGraph.mem_edgeFinset] at he₁ he₂
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ => induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      dsimp only [copies] at heq; rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at heq
      have hmem₂ : ∀ {w : Fin 3}, (emb idx₁ w = emb idx₂ u₂ ∨ emb idx₁ w = emb idx₂ v₂) →
          (eB idx₁ w).1 ∈ (bEquiv idx₂).1 := fun hw ↦ hw.elim
        (fun h ↦ (Fin.ext (Fin.mk.inj h) : (eB idx₁ _).1 = (eB idx₂ u₂).1) ▸ (eB idx₂ u₂).2)
        (fun h ↦ (Fin.ext (Fin.mk.inj h) : (eB idx₁ _).1 = (eB idx₂ v₂).1) ▸ (eB idx₂ v₂).2)
      exact hne (bEquiv.injective (Subtype.ext (SteinerTriple.eq_of_mem_of_mem
        (bEquiv idx₁).2 (bEquiv idx₂).2 (Subtype.coe_ne_coe.mpr ((eB idx₁).injective.ne he₁.2.1))
        (eB idx₁ u₁).2 (eB idx₁ v₁).2
        (hmem₂ (heq.elim (fun h ↦ Or.inl h.1.symm) (fun h ↦ Or.inr h.2.symm)))
        (hmem₂ (heq.elim (fun h ↦ Or.inr h.2.symm) (fun h ↦ Or.inl h.1.symm))))))

/-- The family `P*(C_3)` of plane convex triangles is geometric-packable. -/
theorem isGeometricPackable_planeConvexDrawings_C3 :
    IsGeometricPackable (planeConvexDrawings (convexCycle 3)) 3 := by
  refine isGeometricPackable_of_uncovered_nat
    (fun _ hG' ↦ edgeCount_eq_three_of_mem_planeDrawings_C3
      (planeConvexDrawings_subset_planeDrawings _ hG'))
    (by decide) (tendsto_linear_div_choose_two 5) fun n G htop ↦ ?_
  by_cases hn3 : n < 3
  · refine ⟨0, isGeometricPackingSize_zero G _, ?_⟩
    rw [G.edgeCount_eq_choose_two_of_graph_eq_top htop]
    simp only [CharP.cast_eq_zero, Nat.cast_ofNat, zero_mul, zero_add]
    exact_mod_cast (by interval_cases n <;> decide : n.choose 2 ≤ 5 * n)
  let m : ℕ := 6 * ((n - 3) / 6) + 3
  obtain ⟨blocks, hS⟩ := SteinerTriple.exists_isSteinerTriple_fin_of_mod_six_eq_three
    (show m % 6 = 3 by omega)
  refine ⟨blocks.card, isGeometricPackingSize_C3_of_steiner G htop (by omega), ?_⟩
  have hblocks_mul : 3 * blocks.card = m.choose 2 := by
    simpa using SteinerTriple.three_mul_card_blocks blocks
  have hchoose_diff : n.choose 2 ≤ m.choose 2 + 5 * n := by
    rw [Nat.choose_two_right, Nat.choose_two_right]
    have hpoly : ∀ x y : ℤ, 0 ≤ x → x ≤ y → y ≤ x + 5 →
        y * (y - 1) ≤ x * (x - 1) + 10 * y := fun x y hx hxy hyx ↦ by nlinarith
    have hsub : n * (n - 1) ≤ m * (m - 1) + 10 * n := by
      zify [show 1 ≤ n by omega, show 1 ≤ m by omega]
      exact hpoly (m : ℤ) (n : ℤ) (Nat.cast_nonneg m)
        (by exact_mod_cast (show m ≤ n by dsimp [m]; omega))
        (by exact_mod_cast (show n ≤ m + 5 by dsimp [m]; omega))
    exact Nat.div_le_of_le_mul (by
      have := Nat.div_mul_le_self (m * (m - 1)) 2
      have := (Nat.even_mul_pred_self m).two_dvd; omega)
  rw [G.edgeCount_eq_choose_two_of_graph_eq_top htop]
  exact_mod_cast (by omega : n.choose 2 ≤ blocks.card * 3 + 5 * n)

/-- The family `P(C_3)` of plane triangles is geometric-packable. -/
theorem isGeometricPackable_planeDrawings_C3 :
    IsGeometricPackable (planeDrawings (convexCycle 3)) 3 :=
  isGeometricPackable_planeConvexDrawings_C3.mono
    (planeConvexDrawings_subset_planeDrawings (convexCycle 3))
    (fun _ hG' ↦ edgeCount_eq_three_of_mem_planeDrawings_C3 hG')

end PackableC3

/-! ### Section 3: Geometric Packability of `P(C_4)` -/

section PackableC4
private lemma edgeCount_eq_four_of_mem_planeDrawings_C4 {D : GeometricGraph 4}
    (hD : D ∈ planeDrawings (convexCycle 4)) : D.edgeCount = 4 := by
  classical
  rw [edgeCount_eq_of_mem_planeDrawings hD, ← cggEdgeCount_eq_card_edgeFinset,
    cggEdgeCount_convexCycle (by omega)]
theorem convexCycle_four_adj_iff (u v : Fin 4) :
    (convexCycle 4).Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨
      (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 2) := by
  fin_cases u <;> fin_cases v <;>
    simp [convexCycle_adj_iff, IsExtremalPair_def, cyclicLen_def, cwDist_def]
private lemma mem_planeDrawings_C4_of_cross_signs
    {p : Fin 4 → EuclideanSpace ℝ (Fin 2)} (hgp : EuclideanSpace.InGeneralPosition p)
    (hbc : EuclideanGeometry.planarCross (p 1 - p 0) (p 2 - p 0) < 0)
    (hbd : EuclideanGeometry.planarCross (p 1 - p 0) (p 3 - p 0) < 0)
    (hcd : EuclideanGeometry.planarCross (p 2 - p 0) (p 3 - p 0) < 0) :
    (⟨p, hgp, convexCycle 4⟩ : GeometricGraph 4) ∈ planeDrawings (convexCycle 4) := by
  refine ⟨?_, ⟨SimpleGraph.Iso.refl⟩⟩
  intro u v x y huv hxy hne; dsimp only at huv hxy ⊢
  by_cases hshare : u = x ∨ u = y ∨ v = x ∨ v = y
  · exact not_segmentsCross_of_inGeneralPosition_eq hgp huv.ne hxy.ne hne hshare
  have hnc0123 : ¬ SegmentsCross (p 0) (p 1) (p 2) (p 3) := by
    let u₀ := EuclideanGeometry.rot90 (p 1 - p 0); let c₀ := inner ℝ u₀ (p 0)
    have hval : ∀ q, inner ℝ u₀ q - c₀ = EuclideanGeometry.planarCross (p 1 - p 0) (q - p 0) :=
      fun q ↦ by
        dsimp [u₀, c₀]; rw [← inner_sub_right, EuclideanGeometry.planarCross_eq_inner_rot90]
    have h1 : inner ℝ u₀ (p 1) = c₀ := by
      have := hval (p 1); rw [EuclideanGeometry.planarCross_self] at this; linarith
    have h2 : inner ℝ u₀ (p 2) < c₀ := by linarith [hval (p 2)]
    have h3 : inner ℝ u₀ (p 3) < c₀ := by linarith [hval (p 3)]
    rw [segmentsCross_symm]
    exact not_segmentsCross_of_separating_line (c := c₀) h2.le h3.le (le_refl c₀) h1.ge (Or.inl h2)
  have hnc1230 : ¬ SegmentsCross (p 1) (p 2) (p 3) (p 0) := by
    have hcb : 0 < EuclideanGeometry.planarCross (p 2 - p 0) (p 1 - p 0) := by
      rw [EuclideanGeometry.planarCross_antisymm]; linarith
    have hopp := (not_segmentsCross_of_opposite_sides_line hcb hcd).2
    rwa [segmentsCross_symm, segmentsCross_comm_left, segmentsCross_comm_right] at hopp
  have hL : ∀ {a b c d : Fin 4}, ¬ SegmentsCross (p a) (p b) (p c) (p d) →
      ¬ SegmentsCross (p b) (p a) (p c) (p d) := fun h ↦ by rwa [segmentsCross_comm_left]
  have hR : ∀ {a b c d : Fin 4}, ¬ SegmentsCross (p a) (p b) (p c) (p d) →
      ¬ SegmentsCross (p a) (p b) (p d) (p c) := fun h ↦ by rwa [segmentsCross_comm_right]
  have hS : ∀ {a b c d : Fin 4}, ¬ SegmentsCross (p a) (p b) (p c) (p d) →
      ¬ SegmentsCross (p c) (p d) (p a) (p b) := fun h ↦ by rwa [segmentsCross_symm]
  rw [convexCycle_four_adj_iff] at huv hxy
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first
    | exact absurd (by decide) hshare | exact hnc0123 | exact hnc1230
    | exact hR hnc0123 | exact hL hnc0123 | exact hL (hR hnc0123) | exact hS hnc0123
    | exact hR (hS hnc0123) | exact hL (hS hnc0123) | exact hL (hR (hS hnc0123))
    | exact hR hnc1230 | exact hL hnc1230 | exact hL (hR hnc1230) | exact hS hnc1230
    | exact hR (hS hnc1230) | exact hL (hS hnc1230) | exact hL (hR (hS hnc1230))
private lemma plucker_fst (va vb vc : EuclideanSpace ℝ (Fin 2)) :
    vb 0 * EuclideanGeometry.planarCross va vc =
      va 0 * EuclideanGeometry.planarCross vb vc + vc 0 * EuclideanGeometry.planarCross va vb := by
  rw [EuclideanGeometry.planarCross_def, EuclideanGeometry.planarCross_def,
    EuclideanGeometry.planarCross_def]; ring
private lemma exists_extreme_and_cw_order {n : ℕ} (hn : 1 ≤ n)
    {pos : Fin n → EuclideanSpace ℝ (Fin 2)} (hgp : EuclideanSpace.InGeneralPosition pos) :
    ∃ (v₁ : Fin n) (w : Fin (n - 1) ↪ Fin n), (∀ i : Fin (n - 1), w i ≠ v₁) ∧
      ∀ {i j : Fin (n - 1)}, i < j →
        EuclideanGeometry.planarCross (pos (w i) - pos v₁) (pos (w j) - pos v₁) < 0 := by
  let S : Finset (ℝ ×ₗ ℝ) := Finset.univ.image fun i : Fin n ↦ toLex (pos i 0, pos i 1)
  obtain ⟨v₁, _, hv₁_eq⟩ := Finset.mem_image.mp (S.min'_mem
    ⟨toLex (pos ⟨0, hn⟩ 0, pos ⟨0, hn⟩ 1), Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩)
  have hv₁_min : ∀ j : Fin n, j ≠ v₁ →
      0 < (pos j - pos v₁) 0 ∨ ((pos j - pos v₁) 0 = 0 ∧ 0 < (pos j - pos v₁) 1) := fun j hj ↦ by
    have hle : toLex (pos v₁ 0, pos v₁ 1) ≤ toLex (pos j 0, pos j 1) :=
      hv₁_eq ▸ S.min'_le _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    have hne : toLex (pos v₁ 0, pos v₁ 1) ≠ toLex (pos j 0, pos j 1) := fun heq ↦ hj <| by
      apply hgp.injective (by decide); ext k; fin_cases k
      · exact (congr_arg (fun z : ℝ ×ₗ ℝ ↦ (ofLex z).1) heq).symm
      · exact (congr_arg (fun z : ℝ ×ₗ ℝ ↦ (ofLex z).2) heq).symm
    have hlt := lt_of_le_of_ne hle hne
    rw [Prod.Lex.lt_iff] at hlt; simp only [ofLex_toLex, PiLp.sub_apply] at hlt ⊢
    exact hlt.imp (fun h ↦ by linarith) (fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩)
  let Rem := {j : Fin n // j ≠ v₁}
  let cwLe : Rem → Rem → Prop := fun a b ↦
    0 ≤ EuclideanGeometry.planarCross (pos b.1 - pos v₁) (pos a.1 - pos v₁)
  have hfst_ne_zero : ∀ {x y : Rem}, x ≠ y → (pos x.1 - pos v₁) 0 = 0 → 0 < (pos y.1 - pos v₁) 0 :=
    fun {x y} hxy hx0 ↦ (hv₁_min y.1 y.2).resolve_right fun ⟨hy0, _⟩ ↦
      planarCross_ne_zero_of_inGeneralPosition hgp x.2.symm y.2.symm (Subtype.coe_ne_coe.mpr hxy)
        (by rw [EuclideanGeometry.planarCross_def, hx0, hy0]; ring)
  have hcw_trans : IsTrans Rem cwLe := ⟨fun a b c hab hbc ↦ by
    dsimp [cwLe] at hab hbc ⊢
    by_cases hab_eq : a = b; · subst hab_eq; exact hbc
    by_cases hbc_eq : b = c; · subst hbc_eq; exact hab
    by_cases hac_eq : a = c; · subst hac_eq; simp
    have hab_pos := lt_of_le_of_ne hab (planarCross_ne_zero_of_inGeneralPosition hgp b.2.symm
      a.2.symm (Subtype.coe_ne_coe.mpr (Ne.symm hab_eq))).symm
    have hbc_pos := lt_of_le_of_ne hbc (planarCross_ne_zero_of_inGeneralPosition hgp c.2.symm
      b.2.symm (Subtype.coe_ne_coe.mpr (Ne.symm hbc_eq))).symm
    have ha0 : 0 ≤ (pos a.1 - pos v₁) 0 := by rcases hv₁_min a.1 a.2 with h | ⟨h, _⟩ <;> linarith
    have hc0 : 0 ≤ (pos c.1 - pos v₁) 0 := by rcases hv₁_min c.1 c.2 with h | ⟨h, _⟩ <;> linarith
    have hb0_pos : 0 < (pos b.1 - pos v₁) 0 := (hv₁_min b.1 b.2).resolve_right fun ⟨hb0', _⟩ ↦ by
      rw [EuclideanGeometry.planarCross_def, hb0'] at hab_pos; nlinarith
    have hpl := plucker_fst (pos c.1 - pos v₁) (pos b.1 - pos v₁) (pos a.1 - pos v₁)
    have hprod : 0 < (pos b.1 - pos v₁) 0 *
        EuclideanGeometry.planarCross (pos c.1 - pos v₁) (pos a.1 - pos v₁) := by
      have := mul_nonneg ha0 hbc_pos.le; have := mul_nonneg hc0 hab_pos.le
      rcases eq_or_lt_of_le ha0 with ha0_eq | ha0_pos
      · have := mul_pos (hfst_ne_zero hac_eq ha0_eq.symm) hab_pos; linarith
      · have := mul_pos ha0_pos hbc_pos; linarith
    exact (mul_pos_iff_of_pos_left hb0_pos).mp hprod |>.le⟩
  have hcw_antisymm : Std.Antisymm cwLe := ⟨fun a b hab hba ↦ by_contra fun hne ↦ by
    have := lt_of_le_of_ne hab (planarCross_ne_zero_of_inGeneralPosition hgp b.2.symm a.2.symm
      (Subtype.coe_ne_coe.mpr (Ne.symm hne))).symm
    dsimp [cwLe] at hba; rw [EuclideanGeometry.planarCross_antisymm] at hba; linarith⟩
  have hcw_total : Std.Total cwLe := ⟨fun a b ↦ by
    dsimp [cwLe]; rw [EuclideanGeometry.planarCross_antisymm (pos b.1 - pos v₁)]
    exact (le_total 0 _).symm.imp (fun h ↦ by linarith) id⟩
  let l : List Rem := Finset.univ.sort cwLe
  have hl_len : l.length = n - 1 := by simp [l, Rem]
  let w : Fin (n - 1) ↪ Fin n :=
    ⟨fun i ↦ (l.get (i.cast hl_len.symm)).1, fun i j hij ↦ Fin.cast_injective hl_len.symm <|
      (List.nodup_iff_injective_get.mp (Finset.sort_nodup _ _)) (Subtype.ext hij)⟩
  refine ⟨v₁, w, fun i ↦ (l.get (i.cast hl_len.symm)).2, fun {i j} hij ↦ ?_⟩
  have hle : cwLe (l.get (i.cast hl_len.symm)) (l.get (j.cast hl_len.symm)) :=
    (Finset.pairwise_sort _ _).rel_get_of_lt (show i.cast hl_len.symm < j.cast hl_len.symm from hij)
  have hcr_ne := planarCross_ne_zero_of_inGeneralPosition hgp
    (l.get (i.cast hl_len.symm)).2.symm (l.get (j.cast hl_len.symm)).2.symm (w.injective.ne hij.ne)
  dsimp [cwLe] at hle; rw [EuclideanGeometry.planarCross_antisymm] at hle
  simp only [w, Function.Embedding.coeFn_mk, List.get_eq_getElem, Fin.val_cast] at hle hcr_ne ⊢
  exact lt_of_le_of_ne (by linarith) hcr_ne
/-- Lift a `4`-vertex geometric subgraph of an induced sub-configuration along `f : Fin m ↪ Fin n`
into a complete geometric graph `H` on `Fin n`. -/
def liftSubgraph {n m : ℕ} (H : GeometricGraph n) (htop : H.graph = ⊤) (f : Fin m ↪ Fin n)
    (c : GeometricSubgraph
      (⟨H.pos ∘ f, H.inGeneralPosition.comp_injective f.injective, ⊤⟩ : GeometricGraph m) 4) :
    GeometricSubgraph H 4 :=
  ⟨c.emb.trans f, c.graph, fun {u v} huv ↦ by
    rw [htop]; exact (c.emb.trans f).injective.ne (c.graph.ne_of_adj huv)⟩

theorem liftSubgraph_def {n m : ℕ} (H : GeometricGraph n) (htop : H.graph = ⊤)
    (f : Fin m ↪ Fin n) (c : GeometricSubgraph
      (⟨H.pos ∘ f, H.inGeneralPosition.comp_injective f.injective, ⊤⟩ : GeometricGraph m) 4) :
    liftSubgraph H htop f c = ⟨c.emb.trans f, c.graph, fun {u v} huv ↦ by
      rw [htop]; exact (c.emb.trans f).injective.ne (c.graph.ne_of_adj huv)⟩ :=
  rfl

theorem liftSubgraph_toGeometricGraph {n m : ℕ} (H : GeometricGraph n) (htop : H.graph = ⊤)
    (f : Fin m ↪ Fin n) (c : GeometricSubgraph
      (⟨H.pos ∘ f, H.inGeneralPosition.comp_injective f.injective, ⊤⟩ : GeometricGraph m) 4) :
    (liftSubgraph H htop f c).toGeometricGraph = c.toGeometricGraph := by ext <;> rfl
theorem liftSubgraph_disjoint_of_disjoint {n m : ℕ} (H : GeometricGraph n)
    (htop : H.graph = ⊤) (f : Fin m ↪ Fin n) {c₁ c₂ : GeometricSubgraph
      (⟨H.pos ∘ f, H.inGeneralPosition.comp_injective f.injective, ⊤⟩ : GeometricGraph m) 4}
    (hd : Disjoint c₁.edgeFinset c₂.edgeFinset) :
    Disjoint (liftSubgraph H htop f c₁).edgeFinset (liftSubgraph H htop f c₂).edgeFinset := by
  classical
  rw [Finset.disjoint_left] at hd ⊢; intro e he₁ he₂
  simp only [liftSubgraph, GeometricSubgraph.edgeFinset_def, Finset.mem_image] at he₁ he₂
  rcases he₁ with ⟨e₁, he₁, rfl⟩; rcases he₂ with ⟨e₂, he₂, heq⟩
  have hmap : Sym2.map c₁.emb e₁ = Sym2.map c₂.emb e₂ :=
    Sym2.map.injective f.injective (by simpa [Sym2.map_map] using heq.symm)
  exact hd (Finset.mem_image.mpr ⟨e₁, he₁, rfl⟩) (Finset.mem_image.mpr ⟨e₂, he₂, hmap.symm⟩)
private lemma mem_c4_edgeFinset_iff {n : ℕ} {H : GeometricGraph n} (emb : Fin 4 ↪ Fin n)
    (hadj : ∀ ⦃u v : Fin 4⦄, (convexCycle 4).Adj u v → H.graph.Adj (emb u) (emb v))
    (e : Sym2 (Fin n)) :
    e ∈ (⟨emb, convexCycle 4, hadj⟩ : GeometricSubgraph H 4).edgeFinset ↔
      e = s(emb 0, emb 1) ∨ e = s(emb 1, emb 2) ∨
      e = s(emb 2, emb 3) ∨ e = s(emb 3, emb 0) := by
  classical
  simp only [GeometricSubgraph.edgeFinset_def, Finset.mem_image, SimpleGraph.mem_edgeFinset]
  constructor
  · rintro ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ u v =>
      change (convexCycle 4).Adj u v at he'
      rw [convexCycle_four_adj_iff] at he'
      rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
      · exact Or.inl Sym2.eq_swap
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨s(0, 1), (convexCycle_four_adj_iff 0 1).mpr (Or.inl ⟨rfl, rfl⟩), rfl⟩
    · exact ⟨s(1, 2),
        (convexCycle_four_adj_iff 1 2).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))), rfl⟩
    · exact ⟨s(2, 3), (convexCycle_four_adj_iff 2 3).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))), rfl⟩
    · exact ⟨s(3, 0), (convexCycle_four_adj_iff 3 0).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))), rfl⟩

private lemma exists_C4_packing_uncovered_le :
    ∀ (n : ℕ) (H : GeometricGraph n), H.graph = ⊤ →
      ∃ k : ℕ, IsGeometricPackingSize H (planeDrawings (convexCycle 4)) k ∧
        H.edgeCount ≤ k * 4 + 3 * n := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro H htop
    by_cases hn4 : n < 4
    · refine ⟨0, isGeometricPackingSize_zero H _, ?_⟩
      rw [H.edgeCount_eq_choose_two_of_graph_eq_top htop, zero_mul, zero_add, Nat.choose_two_right]
      exact Nat.div_le_of_le_mul (by
        have := Nat.mul_le_mul_left n (by omega : n - 1 ≤ 6); linarith)
    have hn : 4 ≤ n := by omega
    obtain ⟨v₁, w, hw_ne, hw_cw⟩ := exists_extreme_and_cw_order (by omega) H.inGeneralPosition
    let m : ℕ := (n - 1) / 2; let vm : Fin n := w ⟨m, by omega⟩
    have hv₁m : v₁ ≠ vm := (hw_ne ⟨m, by omega⟩).symm
    obtain ⟨remEmb, hrem_mem⟩ := exists_emb_of_card_ge
      (S := Finset.univ \ ({v₁, vm} : Finset (Fin n))) (m := n - 2) (by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
          Finset.card_pair hv₁m]; simp)
    have hrem_ne : ∀ i : Fin (n - 2), remEmb i ≠ v₁ ∧ remEmb i ≠ vm := fun i ↦ by
      have h := (Finset.mem_sdiff.mp (hrem_mem i)).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
    obtain ⟨k', ⟨copies', hcong', hdisj'⟩, hbound'⟩ := ih (n - 2) (by omega)
      ⟨H.pos ∘ remEmb, H.inGeneralPosition.comp_injective remEmb.injective, ⊤⟩ rfl
    let newEmb : Fin (m - 1) → (Fin 4 ↪ Fin n) := fun t ↦
      let i : Fin (n - 1) := ⟨t.val + 1, by omega⟩
      let j : Fin (n - 1) := ⟨m, by omega⟩; let l : Fin (n - 1) := ⟨m + (t.val + 1), by omega⟩
      ⟨![v₁, w i, w j, w l], fun a b hab ↦ by
        have hij : i < j := Fin.lt_def.mpr (by dsimp [i, j]; omega)
        have hjl : j < l := Fin.lt_def.mpr (by dsimp [j, l]; omega)
        have hil : i < l := lt_trans hij hjl; fin_cases a <;> fin_cases b <;> dsimp at hab
        all_goals first
          | rfl | exact absurd hab (hw_ne _) | exact absurd hab (hw_ne _).symm
          | exact absurd (w.injective hab) hij.ne | exact absurd (w.injective hab) hij.ne'
          | exact absurd (w.injective hab) hil.ne | exact absurd (w.injective hab) hil.ne'
          | exact absurd (w.injective hab) hjl.ne | exact absurd (w.injective hab) hjl.ne'⟩
    let newCopies : Fin (m - 1) → GeometricSubgraph H 4 := fun t ↦
      ⟨newEmb t, convexCycle 4, fun {u v} huv ↦ by rw [htop]; exact (newEmb t).injective.ne huv.2.1⟩
    let allCopies : Fin ((m - 1) + k') → GeometricSubgraph H 4 :=
      Fin.addCases newCopies (fun idx ↦ liftSubgraph H htop remEmb (copies' idx))
    have hnew_edge_hub : ∀ (t : Fin (m - 1)) (e : Sym2 (Fin n)), e ∈ (newCopies t).edgeFinset →
        ∃ (hub mid : Fin n), (hub = v₁ ∨ hub = vm) ∧
          (mid = w ⟨t.val + 1, by omega⟩ ∨ mid = w ⟨m + (t.val + 1), by omega⟩) ∧
          e = s(hub, mid) := by
      intro t e he
      rw [mem_c4_edgeFinset_iff] at he
      dsimp only [newEmb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact ⟨_, _, Or.inl rfl, Or.inl rfl, rfl⟩
      · exact ⟨_, _, Or.inr rfl, Or.inl rfl, Sym2.eq_swap⟩
      · exact ⟨_, _, Or.inr rfl, Or.inr rfl, rfl⟩
      · exact ⟨_, _, Or.inl rfl, Or.inr rfl, Sym2.eq_swap⟩
    have hnew_lift_disj : ∀ (t : Fin (m - 1)) (j : Fin k'),
        Disjoint (newCopies t).edgeFinset (liftSubgraph H htop remEmb (copies' j)).edgeFinset := by
      intro t j
      classical
      rw [Finset.disjoint_left]; intro e he₁ he₂
      obtain ⟨hub, _, hhub, _, rfl⟩ := hnew_edge_hub t e he₁
      simp only [liftSubgraph, GeometricSubgraph.edgeFinset_def, Finset.mem_image] at he₂
      rcases he₂ with ⟨e', _, heq⟩; induction e' using Sym2.ind with
      | _ u v =>
        rw [Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · rcases hhub with rfl | rfl
          · exact (hrem_ne ((copies' j).emb u)).1 h1
          · exact (hrem_ne ((copies' j).emb u)).2 h1
        · rcases hhub with rfl | rfl
          · exact (hrem_ne ((copies' j).emb v)).1 h2
          · exact (hrem_ne ((copies' j).emb v)).2 h2
    refine ⟨(m - 1) + k', ⟨allCopies, Fin.addCases (fun t ↦ by
        simp only [allCopies, Fin.addCases_left]
        exact ⟨(newCopies t).toGeometricGraph, mem_planeDrawings_C4_of_cross_signs
          (newCopies t).toGeometricGraph.inGeneralPosition
          (hw_cw (Fin.lt_def.mpr (by dsimp; omega))) (hw_cw (Fin.lt_def.mpr (by dsimp; omega)))
          (hw_cw (Fin.lt_def.mpr (by dsimp; omega))), GeometricGraph.Congruent.refl _⟩)
        (fun j ↦ by
          simpa only [allCopies, Fin.addCases_right, liftSubgraph_toGeometricGraph] using hcong' j),
      Fin.addCases (fun t₁ ↦ Fin.addCases (fun t₂ hne ↦ by
          simp only [allCopies, Fin.addCases_left]; rw [Finset.disjoint_left]; intro e he₁ he₂
          obtain ⟨hub₁, mid₁, hhub₁, hmid₁, rfl⟩ := hnew_edge_hub t₁ e he₁
          obtain ⟨hub₂, mid₂, hhub₂, hmid₂, heq⟩ := hnew_edge_hub t₂ _ he₂
          have hmid_eq : mid₁ = mid₂ := by
            rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact h2
            · exfalso; rcases hhub₁ with rfl | rfl <;> rcases hmid₂ with rfl | rfl <;>
                first | exact hw_ne _ h1.symm | (have := Fin.mk.inj (w.injective h1); omega)
          exact hne (congrArg (Fin.castAdd k') (Fin.ext (by
            rcases hmid₁ with rfl | rfl <;> rcases hmid₂ with rfl | rfl <;>
              have := Fin.mk.inj (w.injective hmid_eq) <;> omega))))
        (fun j₂ _ ↦ by simpa only [allCopies, Fin.addCases_left, Fin.addCases_right] using
          hnew_lift_disj t₁ j₂))
        (fun j₁ ↦ Fin.addCases
          (fun t₂ _ ↦ by simpa only [allCopies, Fin.addCases_left, Fin.addCases_right] using
            (hnew_lift_disj t₂ j₁).symm)
          (fun j₂ ↦ by
            intro hne
            simp only [allCopies, Fin.addCases_right]
            exact liftSubgraph_disjoint_of_disjoint H htop remEmb
              (hdisj' (fun h ↦ hne (congrArg (Fin.natAdd (m - 1)) h)))))⟩, ?_⟩
    rw [H.edgeCount_eq_choose_two_of_graph_eq_top htop]
    rw [GeometricGraph.edgeCount_eq_choose_two_of_graph_eq_top
      (G := ⟨H.pos ∘ remEmb, H.inGeneralPosition.comp_injective remEmb.injective, ⊤⟩) rfl]
      at hbound'
    have hc : ∀ k : ℕ, 2 * k.choose 2 = k * (k - 1) := fun k ↦ by
      rw [Nat.choose_two_right]; exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self k)
    have hc_n := hc n; have hc_n2 := hc (n - 2); have hm_def : m = (n - 1) / 2 := rfl
    have hstep : n * (n - 1) = (n - 2) * (n - 2 - 1) + 2 * (2 * n - 3) := by
      zify [show 1 ≤ n by omega, show 2 ≤ n by omega, show 1 ≤ n - 2 by omega,
        show 3 ≤ 2 * n by omega]
      ring
    omega

/-- The family `P(C_4)` of plane 4-cycles is geometric-packable. -/
theorem isGeometricPackable_planeDrawings_C4 :
    IsGeometricPackable (planeDrawings (convexCycle 4)) 4 :=
  isGeometricPackable_of_uncovered_nat
    (fun _ hG' ↦ edgeCount_eq_four_of_mem_planeDrawings_C4 hG') (by decide)
    (tendsto_linear_div_choose_two 3) fun n G htop ↦ by
      obtain ⟨k, hp, hb⟩ := exists_C4_packing_uncovered_le n G htop
      exact ⟨k, hp, by exact_mod_cast hb⟩

end PackableC4


end Papers.arxiv_2111_03933
