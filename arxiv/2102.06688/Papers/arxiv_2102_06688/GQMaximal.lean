module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Metsch, "The chromatic number of a
   two families of generalized Kneser graphs related to finite generalized quadrangles and
   finite projective 3-spaces", arXiv:2102.06688, https://arxiv.org/abs/2102.06688. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06688.GQDefs
public import PaperLib.Combinatorics.BlockDesign.GeneralizedQuadrangleTwo
public import PaperLib.Combinatorics.BlockDesign.SymplecticQuadrangle

import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

/-!
# Maximal Independent Sets of Chambers in Finite Generalized Quadrangles

This module formalizes Example 1.2 (hyperbolic `Q⁺(3, 2)` grid chamber sets in `Q(4, 2)` and
abstract `3 × 3` grids in any `GQ(2, 2)`, together with their isomorphism transport and
self-duality) and Theorem 2.1 (classification and Hilton-Milner bound for maximal independent sets
in the chamber opposition graph of a finite thick generalized quadrangle `GQ(s, t)`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_06688

open BlockIncidence

section GridChambers

/-- The chamber set associated to a subset `T` of points: all chambers `(p, l)` with `p ∈ T` and
`blocks l ⊈ T`. For a `3 × 3` grid `T` in a `GQ(2, 2)`, this is the `9`-element maximal
independent set of Example 1.2. -/
def gqGridChamberSet {P L : Type*} (blocks : L → Finset P) (T : Finset P) :
    Set (GQChamber blocks) :=
  {c | c.point ∈ T ∧ ¬ blocks c.line ⊆ T}

/-- Definitional unfolding of `gqGridChamberSet`. -/
theorem gqGridChamberSet_def {P L : Type*} (blocks : L → Finset P) (T : Finset P) :
    gqGridChamberSet blocks T = {c | c.point ∈ T ∧ ¬ blocks c.line ⊆ T} := by rfl

/-- Membership characterization for `gqGridChamberSet`. -/
@[simp] theorem mem_gqGridChamberSet {P L : Type*} (blocks : L → Finset P) (T : Finset P)
    (c : GQChamber blocks) :
    c ∈ gqGridChamberSet blocks T ↔ c.point ∈ T ∧ ¬ blocks c.line ⊆ T := by rfl

/-- The `9`-chamber set of Example 1.2 arising from a hyperbolic hyperplane section
`Q⁺(3, 2) ⊆ Q(4, 2)` given by `H ≤ (Fin 5 → ZMod 2)`. -/
noncomputable def parabolicQ42GridChamberSet (H : Submodule (ZMod 2) (Fin 5 → ZMod 2)) :
    Set (GQChamber parabolicQ42Lines) :=
  gqGridChamberSet parabolicQ42Lines
    (@Finset.filter ParabolicQ42Point (fun p ↦ p.val ∈ H)
      (fun _ ↦ Classical.propDecidable _) Finset.univ)

/-- Definitional unfolding of `parabolicQ42GridChamberSet`. -/
theorem parabolicQ42GridChamberSet_def (H : Submodule (ZMod 2) (Fin 5 → ZMod 2)) :
    parabolicQ42GridChamberSet H =
      gqGridChamberSet parabolicQ42Lines
        (@Finset.filter ParabolicQ42Point (fun p ↦ p.val ∈ H)
          (fun _ ↦ Classical.propDecidable _) Finset.univ) := by rfl

/-- Membership characterization for `parabolicQ42GridChamberSet`. -/
@[simp] theorem mem_parabolicQ42GridChamberSet (H : Submodule (ZMod 2) (Fin 5 → ZMod 2))
    (c : GQChamber parabolicQ42Lines) :
    c ∈ parabolicQ42GridChamberSet H ↔
      c.point.val ∈ H ∧ ¬ ∀ p ∈ parabolicQ42Lines c.line, p.val ∈ H := by
  rw [parabolicQ42GridChamberSet_def, mem_gqGridChamberSet]
  simp [Finset.subset_iff]

/-- For any `3 × 3` grid `T` in a `GQ(2, 2)`, `gqGridChamberSet blocks T` is an independent set
in `gqOppGraph blocks`. -/
theorem isIndepSet_gqGridChamberSet {P L : Type*} [Fintype L] {blocks : L → Finset P}
    [IsGeneralizedQuadrangle blocks 2 2] {T : Finset P} (hT : IsThreeByThreeGrid blocks T) :
    (gqOppGraph blocks).IsIndepSet (gqGridChamberSet blocks T) := by
  intro c₁ hc₁ c₂ hc₂ _ hadj
  rw [gqOppGraph_adj] at hadj
  rcases hT.external_chambers_non_opposite hc₁.1 c₁.mem hc₁.2 hc₂.1 c₂.mem hc₂.2 with
    hcol | ⟨z, hz₁, hz₂⟩
  · exact hadj.2 hcol
  · exact Finset.disjoint_left.mp hadj.1 hz₁ hz₂

/-- For any `3 × 3` grid `T` in a `GQ(2, 2)`, `gqGridChamberSet blocks T` has cardinality `9`. -/
theorem ncard_gqGridChamberSet {P L : Type*} [Fintype L] {blocks : L → Finset P}
    [IsGeneralizedQuadrangle blocks 2 2] {T : Finset P} (hT : IsThreeByThreeGrid blocks T) :
    (gqGridChamberSet blocks T).ncard = 9 := by
  let e : gqGridChamberSet blocks T ≃
      {c : P × L // c.1 ∈ T ∧ c.1 ∈ blocks c.2 ∧ ¬ blocks c.2 ⊆ T} :=
    { toFun := fun c ↦ ⟨(c.1.point, c.1.line), c.2.1, c.1.mem, c.2.2⟩
      invFun := fun x ↦ ⟨⟨x.1.1, x.1.2, x.2.2.1⟩, x.2.1, x.2.2.2⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, hT.card_external_chambers_eq_nine]

private lemma card_grid_collinear_of_not_mem {P L : Type*} [Fintype L] [DecidableEq P]
    {blocks : L → Finset P} [hQ : IsGeneralizedQuadrangle blocks 2 2]
    {T : Finset P} (hT : IsThreeByThreeGrid blocks T) {x : P} (hx : x ∉ T) :
    (T.filter (fun q ↦ Collinear blocks x q)).card ≤ 3 := by
  classical
  let f : L → Finset P := fun k ↦ T ∩ blocks k
  have hsub : T.filter (fun q ↦ Collinear blocks x q) ⊆ (pointPencil blocks x).biUnion f := by
    intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨k, hxk, hqk⟩ := hq.2
    exact Finset.mem_biUnion.mpr
      ⟨k, (mem_pointPencil blocks).mpr hxk, Finset.mem_inter.mpr ⟨hq.1, hqk⟩⟩
  have h1 : ∀ k ∈ pointPencil blocks x, (f k).card = 1 := fun k hk ↦ by
    obtain ⟨p, ⟨hpT, hpk⟩, huniq⟩ :=
      (hT.external_point_lines_meet_grid hx).1 k ((mem_pointPencil blocks).mp hk)
    refine Finset.card_eq_one.mpr ⟨p, ?_⟩
    ext q; simp only [f, Finset.mem_inter, Finset.mem_singleton]
    exact ⟨fun hq ↦ huniq q hq, fun hq ↦ hq ▸ ⟨hpT, hpk⟩⟩
  calc
    (T.filter (fun q ↦ Collinear blocks x q)).card
      ≤ ∑ k ∈ pointPencil blocks x, (f k).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ = ∑ _k ∈ pointPencil blocks x, 1 := Finset.sum_congr rfl h1
    _ = 3 := by simp [hQ.card_pointPencil x]

/-- For any `3 × 3` grid `T` in a `GQ(2, 2)`, `gqGridChamberSet blocks T` is a maximal independent
set in `gqOppGraph blocks`. -/
theorem maximal_isIndepSet_gqGridChamberSet {P L : Type*} [Fintype L] {blocks : L → Finset P}
    [hQ : IsGeneralizedQuadrangle blocks 2 2] {T : Finset P} (hT : IsThreeByThreeGrid blocks T) :
    Maximal (gqOppGraph blocks).IsIndepSet (gqGridChamberSet blocks T) := by
  classical
  have hT9 : T.card = 9 := ((isThreeByThreeGrid_iff blocks T).mp hT).1
  refine ⟨isIndepSet_gqGridChamberSet hT, ?_⟩
  intro S hS hsub c hcS
  by_contra hc_not
  rw [mem_gqGridChamberSet] at hc_not
  by_cases hpT : c.point ∈ T
  · have hl_sub : blocks c.line ⊆ T := by tauto
    let inT : Finset L := Finset.univ.filter (fun k : L ↦ c.point ∈ blocks k ∧ blocks k ⊆ T)
    have hinT_card : inT.card = 2 := ((isThreeByThreeGrid_iff_card blocks T).mp hT).2 c.point hpT
    let colSet : Finset P := T.filter (fun q ↦ Collinear blocks c.point q)
    have hcol_sub : colSet ⊆ inT.biUnion blocks := by
      intro q hq
      rw [Finset.mem_filter] at hq
      obtain ⟨k, hpk, hqk⟩ := hq.2
      by_cases hkT : blocks k ⊆ T
      · exact Finset.mem_biUnion.mpr
          ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpk, hkT⟩, hqk⟩
      · have hqp : q = c.point := hT.eq_of_mem_external_line hpT hpk hkT hq.1 hqk
        exact Finset.mem_biUnion.mpr
          ⟨c.line, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.mem, hl_sub⟩, hqp ▸ c.mem⟩
    have hcol_le : colSet.card ≤ 6 := by
      calc
        colSet.card ≤ ∑ k ∈ inT, (blocks k).card :=
          (Finset.card_le_card hcol_sub).trans Finset.card_biUnion_le
        _ = ∑ _k ∈ inT, 3 := Finset.sum_congr rfl (fun k _ ↦ hQ.card_lines k)
        _ = 6 := by simp [hinT_card]
    have hcol_subT : colSet ⊆ T := Finset.filter_subset _ T
    obtain ⟨q, hq⟩ := Finset.card_pos.mp
      (by have := Finset.card_sdiff_add_card_eq_card hcol_subT; omega : 0 < (T \ colSet).card)
    rw [Finset.mem_sdiff] at hq
    have hncol : ¬ Collinear blocks c.point q := fun hc' ↦
      hq.2 (Finset.mem_filter.mpr ⟨hq.1, hc'⟩)
    obtain ⟨lq, ⟨hqlq, hlq_not⟩, _⟩ := hT.existsUnique_external_line hq.1
    have hdisj : Disjoint (blocks c.line) (blocks lq) := Finset.disjoint_left.mpr fun z hzl hzlq ↦
      hncol ⟨c.line, c.mem, (hT.eq_of_mem_external_line hq.1 hqlq hlq_not (hl_sub hzl) hzlq) ▸ hzl⟩
    have hadj : (gqOppGraph blocks).Adj c ⟨q, lq, hqlq⟩ :=
      (gqOppGraph_adj blocks c ⟨q, lq, hqlq⟩).mpr ⟨hdisj, hncol⟩
    exact hS hcS (hsub ⟨hq.1, hlq_not⟩) hadj.ne hadj
  · obtain ⟨a, ⟨haT, hal⟩, ha_uniq⟩ := (hT.external_point_lines_meet_grid hpT).1 c.line c.mem
    have hrem_card : (((blocks c.line).erase a).erase c.point).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun (h : c.point = a) ↦ hpT (h ▸ haT),
        c.mem⟩), Finset.card_erase_of_mem hal, hQ.card_lines c.line]
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hrem_card
    have hx_mem : x ∈ ((blocks c.line).erase a).erase c.point := hx_eq ▸ Finset.mem_singleton_self x
    rw [Finset.mem_erase, Finset.mem_erase] at hx_mem
    have hxT : x ∉ T := fun hx_in ↦ hx_mem.2.1 (ha_uniq x ⟨hx_in, hx_mem.2.2⟩)
    let bad : Finset P :=
      T.filter (fun q ↦ Collinear blocks c.point q) ∪ T.filter (fun q ↦ Collinear blocks x q)
    have hbad_le : bad.card ≤ 6 := (Finset.card_union_le _ _).trans (by
      have h1 := card_grid_collinear_of_not_mem hT hpT
      have h2 := card_grid_collinear_of_not_mem hT hxT; omega)
    have hbad_sub : bad ⊆ T :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    obtain ⟨q, hq⟩ := Finset.card_pos.mp
      (by have := Finset.card_sdiff_add_card_eq_card hbad_sub; omega : 0 < (T \ bad).card)
    rw [Finset.mem_sdiff] at hq
    have hncol_p : ¬ Collinear blocks c.point q := fun h ↦
      hq.2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq.1, h⟩))
    have hncol_x : ¬ Collinear blocks x q := fun h ↦
      hq.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq.1, h⟩))
    have hqa : q ≠ a := fun h ↦ hncol_p ⟨c.line, c.mem, h ▸ hal⟩
    obtain ⟨lq, ⟨hqlq, hlq_not⟩, _⟩ := hT.existsUnique_external_line hq.1
    have hdisj : Disjoint (blocks c.line) (blocks lq) :=
      Finset.disjoint_left.mpr fun z hzl hzlq ↦ by
      by_cases hza : z = a
      · exact hqa (hT.eq_of_mem_external_line hq.1 hqlq hlq_not haT (hza ▸ hzlq)).symm
      · by_cases hzp : z = c.point
        · exact hncol_p ⟨lq, hzp ▸ hzlq, hqlq⟩
        · exact hncol_x ⟨lq, (Finset.mem_singleton.mp (hx_eq ▸
            Finset.mem_erase.mpr ⟨hzp, Finset.mem_erase.mpr ⟨hza, hzl⟩⟩)) ▸ hzlq, hqlq⟩
    have hadj : (gqOppGraph blocks).Adj c ⟨q, lq, hqlq⟩ :=
      (gqOppGraph_adj blocks c ⟨q, lq, hqlq⟩).mpr ⟨hdisj, hncol_p⟩
    exact hS hcS (hsub ⟨hq.1, hlq_not⟩) hadj.ne hadj

/-- `gqOppGraphIsoOfIso` maps `gqGridChamberSet blocks₁ T` to
`gqGridChamberSet blocks₂ (T.map e.pointEquiv.toEmbedding)`. -/
theorem gqOppGraphIsoOfIso_image_gqGridChamberSet {P₁ L₁ P₂ L₂ : Type*}
    {blocks₁ : L₁ → Finset P₁} {blocks₂ : L₂ → Finset P₂}
    (e : BlockIncidence.Iso blocks₁ blocks₂) (T : Finset P₁) :
    gqOppGraphIsoOfIso e '' gqGridChamberSet blocks₁ T =
      gqGridChamberSet blocks₂ (T.map e.pointEquiv.toEmbedding) := by
  have hsub_iff : ∀ l : L₁,
      blocks₂ (Iso.blockEquiv e l) ⊆ T.map e.pointEquiv.toEmbedding ↔ blocks₁ l ⊆ T := by
    intro l
    constructor
    · intro h p hp
      obtain ⟨p', hp', heq⟩ := Finset.mem_map.mp (h ((Iso.mem_blocks_iff e p l).mpr hp))
      exact (e.pointEquiv.injective heq) ▸ hp'
    · intro h q hq
      refine Finset.mem_map.mpr ⟨e.pointEquiv.symm q, h ?_, e.pointEquiv.apply_symm_apply q⟩
      rw [← Iso.mem_blocks_iff e, e.pointEquiv.apply_symm_apply]; exact hq
  ext d
  constructor
  · rintro ⟨c, ⟨hcT, hcn⟩, rfl⟩
    refine ⟨Finset.mem_map.mpr ⟨c.point, hcT, by simp⟩, ?_⟩
    simpa [hsub_iff c.line] using hcn
  · rintro ⟨hdT, hdn⟩
    refine ⟨(gqOppGraphIsoOfIso e).symm d, ?_, (gqOppGraphIsoOfIso e).apply_symm_apply d⟩
    rw [mem_gqGridChamberSet, gqOppGraphIsoOfIso_symm_point, gqOppGraphIsoOfIso_symm_line]
    obtain ⟨p, hpT, hpq⟩ := Finset.mem_map.mp hdT
    have hpt : e.pointEquiv.symm d.point = p := by
      rw [← hpq]; exact e.pointEquiv.symm_apply_apply p
    refine ⟨hpt ▸ hpT, fun hsub ↦ hdn ?_⟩
    simpa using (hsub_iff ((Iso.blockEquiv e).symm d.line)).mpr hsub

/-- Every `3 × 3` grid chamber set in an abstract `GQ(2, 2)` is carried by an incidence
isomorphism to a hyperbolic section `Q⁺(3, 2) ⊆ Q(4, 2)` chamber set of Example 1.2. -/
theorem exists_iso_parabolicQ42_gqGridChamberSet {P L : Type*} [Fintype L]
    {blocks : L → Finset P} [IsGeneralizedQuadrangle blocks 2 2]
    {T : Finset P} (hT : IsThreeByThreeGrid blocks T) :
    ∃ (e : BlockIncidence.Iso blocks parabolicQ42Lines)
      (H : Submodule (ZMod 2) (Fin 5 → ZMod 2)),
      IsHyperbolicSectionQ42 H ∧
        gqOppGraphIsoOfIso e '' gqGridChamberSet blocks T = parabolicQ42GridChamberSet H := by
  obtain ⟨e⟩ := IsGeneralizedQuadrangle.nonempty_iso_parabolicQ42 (blocks := blocks)
  have hT' : IsThreeByThreeGrid parabolicQ42Lines (T.map e.pointEquiv.toEmbedding) :=
    (e.isThreeByThreeGrid_map_iff T).mpr hT
  obtain ⟨H, hH, hHT⟩ := (isThreeByThreeGrid_parabolicQ42_iff_hyperbolicSection _).mp hT'
  refine ⟨e, H, hH, ?_⟩
  rw [gqOppGraphIsoOfIso_image_gqGridChamberSet, parabolicQ42GridChamberSet_def]
  congr 1; ext p; rw [hHT]; simp

/-- Example 1.2: for every hyperbolic hyperplane section `H` of `Q(4, 2)`,
`parabolicQ42GridChamberSet H` is a maximal independent set of cardinality `9` in
`gqOppGraph parabolicQ42Lines`. -/
theorem example_1_2_parabolicQ42 {H : Submodule (ZMod 2) (Fin 5 → ZMod 2)}
    (hH : IsHyperbolicSectionQ42 H) :
    Maximal (gqOppGraph parabolicQ42Lines).IsIndepSet (parabolicQ42GridChamberSet H) ∧
      (parabolicQ42GridChamberSet H).ncard = 9 := by
  let T : Finset ParabolicQ42Point :=
    @Finset.filter ParabolicQ42Point (fun p ↦ p.val ∈ H)
      (fun _ ↦ Classical.propDecidable _) Finset.univ
  have hT : IsThreeByThreeGrid parabolicQ42Lines T :=
    (isThreeByThreeGrid_parabolicQ42_iff_hyperbolicSection T).mpr
      ⟨H, hH, fun p ↦ by simp [T]⟩
  rw [parabolicQ42GridChamberSet_def]
  exact ⟨maximal_isIndepSet_gqGridChamberSet hT, ncard_gqGridChamberSet hT⟩

/-- Self-duality of `3 × 3` grid chamber sets in `GQ(2, 2)` (remark in Section 2): under
`gqOppGraphDualIso`, the image of `gqGridChamberSet blocks T` is
`gqGridChamberSet (pointPencil blocks) T'` for a `3 × 3` grid `T'` in the dual `GQ(2, 2)`. -/
theorem gqOppGraphDualIso_image_gqGridChamberSet {P L : Type*} [Fintype L]
    {blocks : L → Finset P} [hQ : IsGeneralizedQuadrangle blocks 2 2]
    {T : Finset P} (hT : IsThreeByThreeGrid blocks T) :
    ∃ T' : Finset L,
      IsThreeByThreeGrid (pointPencil blocks) T' ∧
        gqOppGraphDualIso blocks '' gqGridChamberSet blocks T =
          gqGridChamberSet (pointPencil blocks) T' := by
  classical
  let _ : Finite P := IsGeneralizedQuadrangle.finite_points (blocks := blocks) (s := 2) (t := 2)
  let _ : Fintype P := Fintype.ofFinite P
  let _ : IsGeneralizedQuadrangle (pointPencil blocks) 2 2 := PaperLib.IsGeneralizedQuadrangle.dual
  have hT9 : T.card = 9 := ((isThreeByThreeGrid_iff blocks T).mp hT).1
  let T' : Finset L := Finset.univ.filter (fun l : L ↦ ¬ blocks l ⊆ T)
  have h_ext_card : T'.card = 9 := by
    let inT : Finset L := Finset.univ.filter (fun l : L ↦ blocks l ⊆ T)
    have hinT_card : inT.card * 3 = 18 := by
      have hsum : ∑ l ∈ inT, (blocks l).card = ∑ p ∈ T,
          (Finset.univ.filter (fun l : L ↦ p ∈ blocks l ∧ blocks l ⊆ T)).card := by
        have hL : ∑ l ∈ inT, (blocks l).card =
            ∑ l ∈ inT, ∑ p ∈ T, if p ∈ blocks l then 1 else 0 := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hlsub : blocks l ⊆ T := (Finset.mem_filter.mp hl).2
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hlsub,
            Finset.sum_const, smul_eq_mul, mul_one]
        have hR : ∑ p ∈ T,
            (Finset.univ.filter (fun l : L ↦ p ∈ blocks l ∧ blocks l ⊆ T)).card =
            ∑ p ∈ T, ∑ l ∈ inT, if p ∈ blocks l then 1 else 0 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1; ext l; simp only [inT, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        rw [hL, hR, Finset.sum_comm]
      have h1 : ∑ l ∈ inT, (blocks l).card = inT.card * 3 := by
        rw [Finset.sum_congr rfl (fun l _ ↦ hQ.card_lines l)]; simp
      have h2 : ∑ p ∈ T,
          (Finset.univ.filter (fun l : L ↦ p ∈ blocks l ∧ blocks l ⊆ T)).card = 18 := by
        rw [Finset.sum_congr rfl (fun p hp ↦ ((isThreeByThreeGrid_iff_card blocks T).mp hT).2 p hp)]
        simp [hT9]
      omega
    have hsplit : inT.card + T'.card = Fintype.card L := by
      simpa [inT, T'] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset L))
          (fun l : L ↦ blocks l ⊆ T)
    have hL15 : Fintype.card L = 15 :=
      IsGeneralizedQuadrangle.card_lines_eq (blocks := blocks) (s := 2) (t := 2)
    omega
  have hsub_iff : ∀ p : P, pointPencil blocks p ⊆ T' ↔ p ∉ T := by
    intro p
    constructor
    · intro hsub hpT
      have h2 := ((isThreeByThreeGrid_iff_card blocks T).mp hT).2 p hpT
      obtain ⟨l, hl⟩ := Finset.card_pos.mp (by omega : 0 <
        (Finset.univ.filter (fun l : L ↦ p ∈ blocks l ∧ blocks l ⊆ T)).card)
      rw [Finset.mem_filter] at hl
      exact (Finset.mem_filter.mp (hsub ((mem_pointPencil blocks).mpr hl.2.1))).2 hl.2.2
    · intro hpT l hl
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun hsub ↦ hpT (hsub ((mem_pointPencil blocks).mp hl))⟩
  have hT'_grid : IsThreeByThreeGrid (pointPencil blocks) T' := by
    rw [isThreeByThreeGrid_iff_card]
    refine ⟨h_ext_card, fun l hlT' ↦ ?_⟩
    obtain ⟨x, hxl, hxT⟩ := Finset.not_subset.mp (Finset.mem_filter.mp hlT').2
    obtain ⟨p₀, ⟨hp₀T, hp₀l⟩, hp₀_uniq⟩ := (hT.external_point_lines_meet_grid hxT).1 l hxl
    have hflt : Finset.univ.filter (fun p : P ↦ l ∈ pointPencil blocks p ∧
        pointPencil blocks p ⊆ T') = (blocks l).erase p₀ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_pointPencil, hsub_iff,
        Finset.mem_erase]
      exact ⟨fun ⟨hpl, hpT⟩ ↦ ⟨fun h ↦ hpT (h ▸ hp₀T), hpl⟩,
        fun ⟨hne, hpl⟩ ↦ ⟨hpl, fun hpT ↦ hne (hp₀_uniq p ⟨hpT, hpl⟩)⟩⟩
    rw [hflt, Finset.card_erase_of_mem hp₀l, hQ.card_lines l]
  refine ⟨T', hT'_grid, ?_⟩
  ext d
  constructor
  · rintro ⟨c, ⟨hcT, hcn⟩, rfl⟩
    rw [mem_gqGridChamberSet, gqOppGraphDualIso_point, gqOppGraphDualIso_line]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcn⟩, by rw [hsub_iff]; exact not_not.mpr hcT⟩
  · rintro ⟨hdT', hdn⟩
    refine ⟨(gqOppGraphDualIso blocks).symm d, ?_, (gqOppGraphDualIso blocks).apply_symm_apply d⟩
    rw [mem_gqGridChamberSet, gqOppGraphDualIso_symm_point, gqOppGraphDualIso_symm_line]
    rw [hsub_iff, not_not] at hdn
    exact ⟨hdn, (Finset.mem_filter.mp hdT').2⟩

end GridChambers

section Theorem21Helpers

private lemma maximal_isIndepSet_image_of_iso {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂)
    {X : Set V₁} (hX : Maximal G₁.IsIndepSet X) :
    Maximal G₂.IsIndepSet (e '' X) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hadj
    exact hX.1 hx hy (fun h ↦ hne (congrArg e h)) (e.map_rel_iff.mp hadj)
  · intro S hS hsub y hyS
    have hpre_ind : G₁.IsIndepSet (e.symm '' S) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne hadj
      exact hS ha hb (fun h ↦ hne (congrArg e.symm h)) (e.symm.map_rel_iff.mp hadj)
    have hpre_sub : X ⊆ e.symm '' S := fun x hx ↦
      ⟨e x, hsub ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
    exact ⟨e.symm y, hX.2 hpre_ind hpre_sub ⟨y, hyS, rfl⟩, e.apply_symm_apply y⟩

private lemma collinear_of_disjoint_mem_indep {P L : Type*} {blocks : L → Finset P}
    {X : Set (GQChamber blocks)} (hX : (gqOppGraph blocks).IsIndepSet X)
    {a b : GQChamber blocks} (ha : a ∈ X) (hb : b ∈ X)
    (hdisj : Disjoint (blocks a.line) (blocks b.line)) :
    Collinear blocks a.point b.point := by
  by_contra hnc
  exact hX ha hb (fun h ↦ Finset.disjoint_left.mp hdisj a.mem (h ▸ b.mem))
    ((gqOppGraph_adj blocks a b).mpr ⟨hdisj, hnc⟩)

private lemma not_disjoint_of_not_collinear_mem_indep {P L : Type*} {blocks : L → Finset P}
    {X : Set (GQChamber blocks)} (hX : (gqOppGraph blocks).IsIndepSet X)
    {a b : GQChamber blocks} (ha : a ∈ X) (hb : b ∈ X)
    (hnc : ¬ Collinear blocks a.point b.point) :
    ¬ Disjoint (blocks a.line) (blocks b.line) := fun hdisj ↦
  hnc (collinear_of_disjoint_mem_indep hX ha hb hdisj)

private lemma ncard_le_finset_of_injOn {α β : Type*} (S : Set α) (A : Finset β) (f : α → β)
    (hinj : Set.InjOn f S) (hmap : ∀ x ∈ S, f x ∈ A) :
    S.ncard ≤ A.card := by
  have hsub : f '' S ⊆ (A : Set β) := by
    rintro _ ⟨x, hx, rfl⟩; exact Finset.mem_coe.mpr (hmap x hx)
  calc
    S.ncard = (f '' S).ncard := hinj.ncard_image.symm
    _ ≤ (A : Set β).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = A.card := Set.ncard_coe_finset A

end Theorem21Helpers

section Theorem21Proof

variable {P L : Type*} [Fintype L] {blocks : L → Finset P} {s t : ℕ}

private lemma nonempty_of_maximal_isIndepSet [hQ : IsGeneralizedQuadrangle blocks s t]
    {X : Set (GQChamber blocks)} (hX : Maximal (gqOppGraph blocks).IsIndepSet X) :
    X.Nonempty := by
  obtain ⟨l₀, _⟩ := hQ.lines_nonempty
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by rw [hQ.card_lines l₀]; omega)
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  subst hemp
  have hind : (gqOppGraph blocks).IsIndepSet ({⟨p₀, l₀, hp₀⟩} : Set (GQChamber blocks)) := by
    intro a ha b hb hne
    rw [Set.mem_singleton_iff] at ha hb
    exact (hne (ha.trans hb.symm)).elim
  exact Set.notMem_empty _ (hX.2 hind (Set.empty_subset _) (Set.mem_singleton _))

private lemma disjoint_of_meet_distinct_points [IsGeneralizedQuadrangle blocks s t]
    {l₀ h₁ h₂ : L} {q₁ q₂ : P}
    (h1 : h₁ ≠ l₀) (h2 : h₂ ≠ l₀) (hq10 : q₁ ∈ blocks l₀) (hq11 : q₁ ∈ blocks h₁)
    (hq20 : q₂ ∈ blocks l₀) (hq22 : q₂ ∈ blocks h₂) (hne : q₁ ≠ q₂) :
    Disjoint (blocks h₁) (blocks h₂) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  obtain ⟨m, hmq1, hmq2, hmz⟩ := no_triangle (blocks := blocks) (s := s) (t := t)
    ⟨l₀, hq10, hq20⟩ ⟨h₂, hq22, hz2⟩ ⟨h₁, hq11, hz1⟩
  have hm : m = l₀ := IsGeneralizedQuadrangle.line_eq_of_mem (s := s) (t := t)
    hne hmq1 hmq2 hq10 hq20
  have hzl₀ : z ∈ blocks l₀ := hm ▸ hmz
  have hzq1 : z = q₁ := (eq_or_eq_of_mem_inter (blocks := blocks) (s := s) (t := t)
    hz1 hq11 hzl₀ hq10).resolve_right h1
  have hzq2 : z = q₂ := (eq_or_eq_of_mem_inter (blocks := blocks) (s := s) (t := t)
    hz2 hq22 hzl₀ hq20).resolve_right h2
  exact hne (hzq1.symm.trans hzq2)

private lemma not_disjoint_of_two_chambers_on_line [IsGeneralizedQuadrangle blocks s t]
    {X : Set (GQChamber blocks)} (hX : (gqOppGraph blocks).IsIndepSet X)
    {l₀ : L} {c₀ c₀' : GQChamber blocks}
    (hc₀ : c₀ ∈ X) (hc₀' : c₀' ∈ X) (hl₀ : c₀.line = l₀) (hl₀' : c₀'.line = l₀)
    (hne : c₀ ≠ c₀') {c : GQChamber blocks} (hc : c ∈ X) :
    ¬ Disjoint (blocks c.line) (blocks l₀) := by
  intro hdisj
  have hp_not : c.point ∉ blocks l₀ := Finset.disjoint_left.mp hdisj c.mem
  have hpeq : c₀.point = c₀'.point :=
    (exists_unique_collinear_on_line (blocks := blocks) (s := s) (t := t) hp_not).unique
      ⟨hl₀ ▸ c₀.mem, collinear_of_disjoint_mem_indep hX hc hc₀ (hl₀ ▸ hdisj)⟩
      ⟨hl₀' ▸ c₀'.mem, collinear_of_disjoint_mem_indep hX hc hc₀' (hl₀' ▸ hdisj)⟩
  exact hne (GQChamber.ext hpeq (hl₀.trans hl₀'.symm))

/-- Shared three-transversals lemma (used in both Case 1b and Case 3 `n₂ ≥ 3`): if chambers
`c₁, c₂, c₃ ∈ S ⊆ X` meet `l₀` at three distinct points `X₁, X₂, X₃` with `c₁.point ∉ blocks l₀`,
and every `c ∈ S` has `c.line ≠ l₀` meeting `l₀`, then there is a line `g` disjoint from `l₀`
containing `c.point` for every `c ∈ S`. -/
private lemma exists_skew_line_of_three_transversals [IsGeneralizedQuadrangle blocks s t]
    {X S : Set (GQChamber blocks)} (hX : (gqOppGraph blocks).IsIndepSet X) (hSX : S ⊆ X)
    {l₀ : L} (hS : ∀ c ∈ S, c.line ≠ l₀ ∧ ¬ Disjoint (blocks c.line) (blocks l₀))
    {c₁ c₂ c₃ : GQChamber blocks} {X₁ X₂ X₃ : P}
    (hc₁ : c₁ ∈ S) (hc₂ : c₂ ∈ S) (hc₃ : c₃ ∈ S) (hc₁_not : c₁.point ∉ blocks l₀)
    (hX₁l : X₁ ∈ blocks l₀) (hX₁c : X₁ ∈ blocks c₁.line)
    (hX₂l : X₂ ∈ blocks l₀) (hX₂c : X₂ ∈ blocks c₂.line)
    (hX₃l : X₃ ∈ blocks l₀) (hX₃c : X₃ ∈ blocks c₃.line)
    (h12 : X₁ ≠ X₂) (h13 : X₁ ≠ X₃) (h23 : X₂ ≠ X₃) :
    ∃ g : L, Disjoint (blocks g) (blocks l₀) ∧ ∀ c ∈ S, c.point ∈ blocks g := by
  have hd12 := disjoint_of_meet_distinct_points (s := s) (t := t)
    (hS c₁ hc₁).1 (hS c₂ hc₂).1 hX₁l hX₁c hX₂l hX₂c h12
  have hd13 := disjoint_of_meet_distinct_points (s := s) (t := t)
    (hS c₁ hc₁).1 (hS c₃ hc₃).1 hX₁l hX₁c hX₃l hX₃c h13
  have hd23 := disjoint_of_meet_distinct_points (s := s) (t := t)
    (hS c₂ hc₂).1 (hS c₃ hc₃).1 hX₂l hX₂c hX₃l hX₃c h23
  obtain ⟨g, hg1, hg2, hg3⟩ := no_triangle (blocks := blocks) (s := s) (t := t)
    (collinear_of_disjoint_mem_indep hX (hSX hc₁) (hSX hc₂) hd12)
    (collinear_of_disjoint_mem_indep hX (hSX hc₂) (hSX hc₃) hd23)
    (collinear_of_disjoint_mem_indep hX (hSX hc₁) (hSX hc₃) hd13)
  have hc₂_not : c₂.point ∉ blocks l₀ := fun hc₂_on ↦ by
    have hc₂X₂ : c₂.point = X₂ := (eq_or_eq_of_mem_inter (blocks := blocks) (s := s) (t := t)
      c₂.mem hX₂c hc₂_on hX₂l).resolve_right (hS c₂ hc₂).1
    obtain ⟨m, hm1, hm2, hm3⟩ := no_triangle (blocks := blocks) (s := s) (t := t)
      ⟨l₀, hX₁l, hX₂l⟩ ⟨g, hc₂X₂ ▸ hg2, hg1⟩ ⟨c₁.line, hX₁c, c₁.mem⟩
    have hm : m = l₀ := IsGeneralizedQuadrangle.line_eq_of_mem (s := s) (t := t)
      h12 hm1 hm2 hX₁l hX₂l
    exact hc₁_not (hm ▸ hm3)
  have hg_disj : Disjoint (blocks g) (blocks l₀) := by
    rw [Finset.disjoint_left]
    intro z hzg hzl₀
    by_cases hz1 : z = X₁
    · obtain ⟨m, hm1, hm2, hm3⟩ := no_triangle (blocks := blocks) (s := s) (t := t)
        ⟨l₀, hX₂l, hzl₀⟩ ⟨g, hzg, hg2⟩ ⟨c₂.line, hX₂c, c₂.mem⟩
      have hm : m = l₀ := IsGeneralizedQuadrangle.line_eq_of_mem (s := s) (t := t)
        (hz1 ▸ h12.symm) hm1 hm2 hX₂l hzl₀
      exact hc₂_not (hm ▸ hm3)
    · obtain ⟨m, hm1, hm2, hm3⟩ := no_triangle (blocks := blocks) (s := s) (t := t)
        ⟨l₀, hX₁l, hzl₀⟩ ⟨g, hzg, hg1⟩ ⟨c₁.line, hX₁c, c₁.mem⟩
      have hm : m = l₀ := IsGeneralizedQuadrangle.line_eq_of_mem (s := s) (t := t)
        (Ne.symm hz1) hm1 hm2 hX₁l hzl₀
      exact hc₁_not (hm ▸ hm3)
  have hp12 : c₁.point ≠ c₂.point := fun h ↦ Finset.disjoint_left.mp hd12 c₁.mem (h ▸ c₂.mem)
  have hp13 : c₁.point ≠ c₃.point := fun h ↦ Finset.disjoint_left.mp hd13 c₁.mem (h ▸ c₃.mem)
  have hp23 : c₂.point ≠ c₃.point := fun h ↦ Finset.disjoint_left.mp hd23 c₂.mem (h ▸ c₃.mem)
  refine ⟨g, hg_disj, fun c hc ↦ ?_⟩
  obtain ⟨q, hqc, hql₀⟩ := Finset.not_disjoint_iff.mp (hS c hc).2
  have hcol_of : ∀ (d : GQChamber blocks) (Xd : P),
      d ∈ S → Xd ∈ blocks l₀ → Xd ∈ blocks d.line → q ≠ Xd →
      Collinear blocks c.point d.point := fun d Xd hd hXdl₀ hXdd hqne ↦
    collinear_of_disjoint_mem_indep hX (hSX hc) (hSX hd)
      (disjoint_of_meet_distinct_points (s := s) (t := t)
        (hS c hc).1 (hS d hd).1 hql₀ hqc hXdl₀ hXdd hqne)
  by_cases hq1 : q = X₁
  · exact IsGeneralizedQuadrangle.mem_line_of_collinear_of_collinear (s := s) (t := t)
      hp23 hg2 hg3 (hcol_of c₂ X₂ hc₂ hX₂l hX₂c (hq1 ▸ h12))
      (hcol_of c₃ X₃ hc₃ hX₃l hX₃c (hq1 ▸ h13))
  · by_cases hq2 : q = X₂
    · exact IsGeneralizedQuadrangle.mem_line_of_collinear_of_collinear (s := s) (t := t)
        hp13 hg1 hg3 (hcol_of c₁ X₁ hc₁ hX₁l hX₁c hq1)
        (hcol_of c₃ X₃ hc₃ hX₃l hX₃c (hq2 ▸ h23))
    · exact IsGeneralizedQuadrangle.mem_line_of_collinear_of_collinear (s := s) (t := t)
        hp12 hg1 hg2 (hcol_of c₁ X₁ hc₁ hX₁l hX₁c hq1)
        (hcol_of c₂ X₂ hc₂ hX₂l hX₂c hq2)

/-- Case 1 (repeated line): if some line `l₀` occurs in two distinct chambers of a maximal
independent set `X`, then `X` is a point star, a line star, or satisfies
`X.ncard ≤ max (1 + s + 2 * t) (1 + t + 2 * s)`. -/
private lemma case1_repeated_line [hQ : IsGeneralizedQuadrangle blocks s t]
    (ht : 2 ≤ t) {X : Set (GQChamber blocks)} (hX : Maximal (gqOppGraph blocks).IsIndepSet X)
    {l₀ : L} {c₀ c₀' : GQChamber blocks}
    (hc₀ : c₀ ∈ X) (hc₀' : c₀' ∈ X) (hl₀ : c₀.line = l₀) (hl₀' : c₀'.line = l₀)
    (hne : c₀ ≠ c₀') :
    (∃ p : P, X = gqPointStar blocks p) ∨
    (∃ l : L, X = gqLineStar blocks l) ∨
    X.ncard ≤ max (1 + s + 2 * t) (1 + t + 2 * s) := by
  classical
  have hmeet_l₀ : ∀ c ∈ X, ¬ Disjoint (blocks c.line) (blocks l₀) := fun c hc ↦
    not_disjoint_of_two_chambers_on_line (s := s) (t := t) hX.1 hc₀ hc₀' hl₀ hl₀' hne hc
  by_cases h1a : ∃ h : L, h ≠ l₀ ∧
      ∃ d₁ ∈ X, ∃ d₂ ∈ X, d₁.line = h ∧ d₂.line = h ∧ d₁ ≠ d₂
  · obtain ⟨h, hne_l₀, d₁, hd₁, d₂, hd₂, hdl₁, hdl₂, hdne⟩ := h1a
    obtain ⟨Q, hQh, hQl₀⟩ := Finset.not_disjoint_iff.mp (hdl₁ ▸ hmeet_l₀ d₁ hd₁)
    have hsub : X ⊆ gqPointStar blocks Q := fun c hc ↦ by
      rw [mem_gqPointStar]
      by_cases hcl₀ : c.line = l₀
      · exact hcl₀ ▸ hQl₀
      · by_cases hch : c.line = h
        · exact hch ▸ hQh
        · obtain ⟨q₁, hq₁c, hq₁l₀⟩ := Finset.not_disjoint_iff.mp (hmeet_l₀ c hc)
          obtain ⟨q₂, hq₂c, hq₂h⟩ := Finset.not_disjoint_iff.mp
            (not_disjoint_of_two_chambers_on_line (s := s) (t := t) hX.1 hd₁ hd₂ hdl₁ hdl₂ hdne hc)
          by_cases hq₁Q : q₁ = Q
          · exact hq₁Q ▸ hq₁c
          · obtain ⟨m, hmq₁, hmQ, hmq₂⟩ := no_triangle (blocks := blocks) (s := s) (t := t)
              ⟨l₀, hq₁l₀, hQl₀⟩ ⟨h, hQh, hq₂h⟩ ⟨c.line, hq₁c, hq₂c⟩
            have hm : m = l₀ := IsGeneralizedQuadrangle.line_eq_of_mem (s := s) (t := t)
              hq₁Q hmq₁ hmQ hq₁l₀ hQl₀
            have hq₂Q : q₂ = Q := (eq_or_eq_of_mem_inter (blocks := blocks) (s := s) (t := t)
              hq₂h hQh (hm ▸ hmq₂) hQl₀).resolve_right hne_l₀
            exact hq₂Q ▸ hq₂c
    exact Or.inl ⟨Q, Set.Subset.antisymm hsub (hX.2 (isIndepSet_gqPointStar blocks Q) hsub)⟩
  · have huniq_line : ∀ c₁ ∈ X, ∀ c₂ ∈ X, c₁.line ≠ l₀ → c₁.line = c₂.line → c₁ = c₂ :=
      fun c₁ hc₁ c₂ hc₂ hne_l heq ↦ by
        by_contra hcne; exact h1a ⟨c₁.line, hne_l, c₁, hc₁, c₂, hc₂, rfl, heq.symm, hcne⟩
    by_cases hall_on : ∀ c ∈ X, c.point ∈ blocks l₀
    · have hsub : X ⊆ gqLineStar blocks l₀ :=
        fun c hc ↦ (mem_gqLineStar blocks l₀ c).mpr (hall_on c hc)
      exact Or.inr (Or.inl ⟨l₀,
        Set.Subset.antisymm hsub (hX.2 (isIndepSet_gqLineStar blocks l₀) hsub)⟩)
    · right; right
      push Not at hall_on
      obtain ⟨c₁, hc₁X, hc₁_not⟩ := hall_on
      have hc₁_ne : c₁.line ≠ l₀ := fun h ↦ hc₁_not (h ▸ c₁.mem)
      obtain ⟨X₁, hX₁c₁, hX₁l₀⟩ := Finset.not_disjoint_iff.mp (hmeet_l₀ c₁ hc₁X)
      let Xon : Set (GQChamber blocks) := {c ∈ X | c.line = l₀}
      let Xoff : Set (GQChamber blocks) := {c ∈ X | c.line ≠ l₀}
      have htot : X.ncard ≤ Xon.ncard + Xoff.ncard :=
        (Set.ncard_le_ncard
          (fun c hc ↦ if hl : c.line = l₀ then Or.inl ⟨hc, hl⟩ else Or.inr ⟨hc, hl⟩)
          (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      have hXon_le : Xon.ncard ≤ s + 1 := by
        have h := ncard_le_finset_of_injOn Xon (blocks l₀) GQChamber.point
          (fun a ha b hb hpeq ↦ GQChamber.ext hpeq (ha.2.trans hb.2.symm))
          (fun a ha ↦ ha.2 ▸ a.mem)
        rwa [hQ.card_lines l₀] at h
      let I : Finset P := (blocks l₀).filter (fun q ↦ ∃ c ∈ Xoff, q ∈ blocks c.line)
      have hX₁I : X₁ ∈ I := Finset.mem_filter.mpr ⟨hX₁l₀, c₁, ⟨hc₁X, hc₁_ne⟩, hX₁c₁⟩
      by_cases hIcard : I.card ≤ 2
      · let Lset : Finset L := I.biUnion (fun q ↦ (pointPencil blocks q).erase l₀)
        have hXoff_le : Xoff.ncard ≤ Lset.card :=
          ncard_le_finset_of_injOn Xoff Lset GQChamber.line
            (fun a ha b hb hle ↦ huniq_line a ha.1 b hb.1 ha.2 hle) fun c ⟨hcX, hcl⟩ ↦ by
              obtain ⟨q, hqc, hql₀⟩ := Finset.not_disjoint_iff.mp (hmeet_l₀ c hcX)
              exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨hql₀, c, ⟨hcX, hcl⟩, hqc⟩,
                Finset.mem_erase.mpr ⟨hcl, (mem_pointPencil blocks).mpr hqc⟩⟩
        have hLcard : Lset.card ≤ 2 * t := Finset.card_biUnion_le.trans <| by
          rw [Finset.sum_congr rfl fun q hq ↦ by
            rw [Finset.card_erase_of_mem ((mem_pointPencil blocks).mpr (Finset.mem_filter.mp hq).1),
              hQ.card_pointPencil q, Nat.add_sub_cancel]]
          simpa using Nat.mul_le_mul_right t hIcard
        omega
      · obtain ⟨X₂, hX₂e, X₃, hX₃e, hX₂₃⟩ := Finset.one_lt_card.mp
          (by rw [Finset.card_erase_of_mem hX₁I]; omega : 1 < (I.erase X₁).card)
        rw [Finset.mem_erase] at hX₂e hX₃e
        obtain ⟨hX₂l₀, c₂, hc₂, hX₂c₂⟩ := Finset.mem_filter.mp hX₂e.2
        obtain ⟨hX₃l₀, c₃, hc₃, hX₃c₃⟩ := Finset.mem_filter.mp hX₃e.2
        obtain ⟨g, hg_disj, hall_on_g⟩ := exists_skew_line_of_three_transversals
          (S := Xoff) (l₀ := l₀) (s := s) (t := t) hX.1 (fun _ hc ↦ hc.1)
          (fun c hc ↦ ⟨hc.2, hmeet_l₀ c hc.1⟩) ⟨hc₁X, hc₁_ne⟩ hc₂ hc₃ hc₁_not
          hX₁l₀ hX₁c₁ hX₂l₀ hX₂c₂ hX₃l₀ hX₃c₃ hX₂e.1.symm hX₃e.1.symm hX₂₃
        have hXoff_le : Xoff.ncard ≤ s + 1 := by
          have h := ncard_le_finset_of_injOn Xoff (blocks g) GQChamber.point
            (fun a ha b hb hpeq ↦ GQChamber.ext hpeq
              ((exists_unique_line_meeting_line (blocks := blocks) (s := s) (t := t)
                (Finset.disjoint_left.mp hg_disj (hall_on_g a ha))).unique
                ⟨a.mem, hmeet_l₀ a ha.1⟩ ⟨hpeq ▸ b.mem, hmeet_l₀ b hb.1⟩))
            hall_on_g
          rwa [hQ.card_lines g] at h
        omega

/-- Case 2: every point and every line occurs in at most one chamber of `X`, and there exist two
distinct chambers `c₁, c₂ ∈ X` with `c₁.point ∈ blocks c₂.line`. Then `X.ncard ≤ 2 * s + 1`. -/
private lemma case2_incident_pair [hQ : IsGeneralizedQuadrangle blocks s t]
    (hs : 2 ≤ s) {X : Set (GQChamber blocks)} (hX : Maximal (gqOppGraph blocks).IsIndepSet X)
    (hpt : ∀ a ∈ X, ∀ b ∈ X, a.point = b.point → a = b)
    (hln : ∀ a ∈ X, ∀ b ∈ X, a.line = b.line → a = b)
    {c₁ c₂ : GQChamber blocks} (hc₁ : c₁ ∈ X) (hc₂ : c₂ ∈ X)
    (hc12 : c₁ ≠ c₂) (hP₁l₂ : c₁.point ∈ blocks c₂.line) :
    X.ncard ≤ 2 * s + 1 := by
  classical
  have hP12 : c₁.point ≠ c₂.point := fun h ↦ hc12 (hpt c₁ hc₁ c₂ hc₂ h)
  have hl12 : c₁.line ≠ c₂.line := fun h ↦ hc12 (hln c₁ hc₁ c₂ hc₂ h)
  have hnot_both_skew : ∀ c ∈ X,
      ¬ (Disjoint (blocks c.line) (blocks c₁.line) ∧
        Disjoint (blocks c.line) (blocks c₂.line)) := by
    rintro c hc ⟨hd1, hd2⟩
    exact Finset.disjoint_left.mp hd2 c.mem
      (IsGeneralizedQuadrangle.mem_line_of_collinear_of_collinear (s := s) (t := t)
        hP12 hP₁l₂ c₂.mem (collinear_of_disjoint_mem_indep hX.1 hc hc₁ hd1)
        (collinear_of_disjoint_mem_indep hX.1 hc hc₂ hd2))
  have hskew_on_l₂ : ∀ c ∈ X, Disjoint (blocks c.line) (blocks c₁.line) →
      c.point ∈ blocks c₂.line ∧ c.point ≠ c₁.point ∧ c.point ≠ c₂.point := by
    intro c hc hdisj
    obtain ⟨z, hzc, hzl₂⟩ := Finset.not_disjoint_iff.mp
      (fun hd2 ↦ hnot_both_skew c hc ⟨hdisj, hd2⟩)
    have hcz : c.point = z := by
      by_contra hne
      obtain ⟨m, hmc, hmz, hm1⟩ := no_triangle (blocks := blocks) (s := s) (t := t)
        ⟨c.line, c.mem, hzc⟩ ⟨c₂.line, hzl₂, hP₁l₂⟩
        (collinear_of_disjoint_mem_indep hX.1 hc hc₁ hdisj)
      have hm : m = c.line := IsGeneralizedQuadrangle.line_eq_of_mem (s := s) (t := t)
        hne hmc hmz c.mem hzc
      exact Finset.disjoint_left.mp hdisj (hm ▸ hm1) c₁.mem
    exact ⟨hcz ▸ hzl₂,
      fun h ↦ Finset.disjoint_left.mp hdisj (h ▸ c.mem) c₁.mem,
      fun h ↦ Finset.disjoint_left.mp hdisj ((hpt c hc c₂ hc₂ h) ▸ hP₁l₂) c₁.mem⟩
  obtain ⟨P₁', hP₁'⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem c₁.mem, hQ.card_lines c₁.line]; omega :
      0 < ((blocks c₁.line).erase c₁.point).card)
  rw [Finset.mem_erase] at hP₁'
  let c₁' : GQChamber blocks := ⟨P₁', c₁.line, hP₁'.2⟩
  have hc₁'_not : c₁' ∉ X := fun hmem ↦ hP₁'.1 (congrArg GQChamber.point (hln c₁' hmem c₁ hc₁ rfl))
  have hex_opp : ∃ c₀ ∈ X, (gqOppGraph blocks).Adj c₁' c₀ := by
    by_contra hall
    push Not at hall
    have hind : (gqOppGraph blocks).IsIndepSet (insert c₁' X) := by
      intro a ha b hb hne hadj
      rcases Set.mem_insert_iff.mp ha with rfl | haX
      · rcases Set.mem_insert_iff.mp hb with rfl | hbX
        · exact hne rfl
        · exact hall b hbX hadj
      · rcases Set.mem_insert_iff.mp hb with rfl | hbX
        · exact hall a haX hadj.symm
        · exact hX.1 haX hbX hne hadj
    exact hc₁'_not (hX.2 hind (Set.subset_insert _ _) (Set.mem_insert _ _))
  obtain ⟨c₀, hc₀X, hc₀_adj⟩ := hex_opp
  have hc₀_disj : Disjoint (blocks c₀.line) (blocks c₁.line) :=
    ((gqOppGraph_adj blocks c₁' c₀).mp hc₀_adj).1.symm
  obtain ⟨hQl₂, _, hQP₂⟩ := hskew_on_l₂ c₀ hc₀X hc₀_disj
  let Sskew : Set (GQChamber blocks) := {c ∈ X | Disjoint (blocks c.line) (blocks c₁.line)}
  let Smeet : Set (GQChamber blocks) :=
    {c ∈ X | ¬ Disjoint (blocks c.line) (blocks c₁.line) ∧ c ≠ c₁ ∧ c ≠ c₂}
  have hSskew_le : Sskew.ncard ≤ s - 1 := by
    have h := ncard_le_finset_of_injOn Sskew (((blocks c₂.line).erase c₁.point).erase c₂.point)
      GQChamber.point (fun a ha b hb h ↦ hpt a ha.1 b hb.1 h) fun a ⟨haX, had⟩ ↦ by
        obtain ⟨h1, h2, h3⟩ := hskew_on_l₂ a haX had
        exact Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, h1⟩⟩
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hP12.symm, c₂.mem⟩),
      Finset.card_erase_of_mem hP₁l₂, hQ.card_lines c₂.line] at h
    omega
  have hSmeet_prop : ∀ c ∈ Smeet,
      ∃ U ∈ (blocks c₁.line).erase c₁.point,
        U ∈ blocks c.line ∧ ¬ Disjoint (blocks c.line) (blocks c₀.line) := by
    rintro c ⟨hcX, hmeet1, hnc1, hnc2⟩
    obtain ⟨U, hUc, hUl₁⟩ := Finset.not_disjoint_iff.mp hmeet1
    have hRP₁ : c.point ≠ c₁.point := fun h ↦ hnc1 (hpt c hcX c₁ hc₁ h)
    have hgl₂ : c.line ≠ c₂.line := fun h ↦ hnc2 (hln c hcX c₂ hc₂ h)
    have hUP₁ : U ≠ c₁.point := fun hUeq ↦ by
      have hP₁c : c₁.point ∈ blocks c.line := hUeq ▸ hUc
      have hdisj_gh : Disjoint (blocks c.line) (blocks c₀.line) := by
        by_contra hnd
        exact hgl₂ ((exists_unique_line_meeting_line (blocks := blocks) (s := s) (t := t)
          (Finset.disjoint_right.mp hc₀_disj c₁.mem)).unique ⟨hP₁c, hnd⟩
          ⟨hP₁l₂, Finset.not_disjoint_iff.mpr ⟨c₀.point, hQl₂, c₀.mem⟩⟩)
      obtain ⟨m, hmR, hmP₁, hmQ⟩ := no_triangle (blocks := blocks) (s := s) (t := t)
        ⟨c.line, c.mem, hP₁c⟩ ⟨c₂.line, hP₁l₂, hQl₂⟩
        (collinear_of_disjoint_mem_indep hX.1 hcX hc₀X hdisj_gh)
      have hm : m = c.line := IsGeneralizedQuadrangle.line_eq_of_mem (s := s) (t := t)
        hRP₁ hmR hmP₁ c.mem hP₁c
      exact Finset.disjoint_left.mp hdisj_gh (hm ▸ hmQ) c₀.mem
    have hdisj_gl₂ : Disjoint (blocks c.line) (blocks c₂.line) := by
      rw [Finset.disjoint_left]
      intro z hzc hzl₂
      obtain ⟨m, hmU, hmP₁, hmz⟩ := no_triangle (blocks := blocks) (s := s) (t := t)
        ⟨c₁.line, hUl₁, c₁.mem⟩ ⟨c₂.line, hP₁l₂, hzl₂⟩ ⟨c.line, hUc, hzc⟩
      have hm : m = c₁.line := IsGeneralizedQuadrangle.line_eq_of_mem (s := s) (t := t)
        hUP₁ hmU hmP₁ hUl₁ c₁.mem
      have hzP₁ : z = c₁.point := (eq_or_eq_of_mem_inter (blocks := blocks) (s := s) (t := t)
        (hm ▸ hmz) c₁.mem hzl₂ hP₁l₂).resolve_right hl12
      exact hUP₁ ((eq_or_eq_of_mem_inter (blocks := blocks) (s := s) (t := t)
        hUc (hzP₁ ▸ hzc) hUl₁ c₁.mem).resolve_right (fun h ↦ hnc1 (hln c hcX c₁ hc₁ h)))
    have hncolRQ : ¬ Collinear blocks c.point c₀.point := fun hcolRQ ↦
      hQP₂ ((exists_unique_collinear_on_line (blocks := blocks) (s := s) (t := t)
        (Finset.disjoint_left.mp hdisj_gl₂ c.mem)).unique
        ⟨hQl₂, hcolRQ⟩ ⟨c₂.mem, collinear_of_disjoint_mem_indep hX.1 hcX hc₂ hdisj_gl₂⟩)
    exact ⟨U, Finset.mem_erase.mpr ⟨hUP₁, hUl₁⟩, hUc,
      not_disjoint_of_not_collinear_mem_indep hX.1 hcX hc₀X hncolRQ⟩
  have hSmeet_le : Smeet.ncard ≤ s := by
    choose fU hfU using fun c : Smeet ↦ hSmeet_prop c.1 c.2
    have hinj : Function.Injective fU := fun a b heq ↦ by
      have hleq : a.1.line = b.1.line :=
        (exists_unique_line_meeting_line (blocks := blocks) (s := s) (t := t)
          (Finset.disjoint_right.mp hc₀_disj (Finset.mem_erase.mp (hfU a).1).2)).unique
          ⟨(hfU a).2.1, (hfU a).2.2⟩ ⟨heq ▸ (hfU b).2.1, (hfU b).2.2⟩
      exact Subtype.ext (hln a.1 a.2.1 b.1 b.2.1 hleq)
    have hsub : Set.range fU ⊆ ((blocks c₁.line).erase c₁.point : Set P) := by
      rintro _ ⟨a, rfl⟩; exact Finset.mem_coe.mpr (hfU a).1
    calc
      Smeet.ncard = Nat.card Smeet := (Nat.card_coe_set_eq Smeet).symm
      _ = (Set.range fU).ncard := by
        rw [← Nat.card_coe_set_eq]; exact Nat.card_congr (Equiv.ofInjective fU hinj)
      _ ≤ (((blocks c₁.line).erase c₁.point : Finset P) : Set P).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = ((blocks c₁.line).erase c₁.point).card := Set.ncard_coe_finset _
      _ = s := by rw [Finset.card_erase_of_mem c₁.mem, hQ.card_lines c₁.line]; omega
  have hX_sub : X ⊆ ({c₁, c₂} : Set (GQChamber blocks)) ∪ (Sskew ∪ Smeet) := by
    intro c hc
    by_cases h1 : c = c₁
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : c = c₂
      · exact Or.inl (Or.inr h2)
      · by_cases hd : Disjoint (blocks c.line) (blocks c₁.line)
        · exact Or.inr (Or.inl ⟨hc, hd⟩)
        · exact Or.inr (Or.inr ⟨hc, hd, h1, h2⟩)
  have h1 : X.ncard ≤ ({c₁, c₂} : Set (GQChamber blocks)).ncard + (Sskew ∪ Smeet).ncard :=
    (Set.ncard_le_ncard hX_sub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  have h2 : ({c₁, c₂} : Set (GQChamber blocks)).ncard ≤ 2 :=
    (Set.ncard_insert_le _ _).trans (by simp)
  have h3 : (Sskew ∪ Smeet).ncard ≤ Sskew.ncard + Smeet.ncard := Set.ncard_union_le _ _
  omega

private lemma case3_partition [IsGeneralizedQuadrangle blocks s t]
    {X : Set (GQChamber blocks)} (hX : (gqOppGraph blocks).IsIndepSet X)
    (hno : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → a.point ∉ blocks b.line)
    {c₀ : GQChamber blocks} (hc₀ : c₀ ∈ X) :
    let X₁ : Set (GQChamber blocks) :=
      {c ∈ X | Disjoint (blocks c.line) (blocks c₀.line) ∧ Collinear blocks c.point c₀.point}
    let X₂ : Set (GQChamber blocks) :=
      {c ∈ X | ¬ Disjoint (blocks c.line) (blocks c₀.line) ∧ ¬ Collinear blocks c.point c₀.point}
    X = insert c₀ (X₁ ∪ X₂) ∧ c₀ ∉ X₁ ∪ X₂ ∧ Disjoint X₁ X₂ := by
  intro X₁ X₂
  have hc₀_not : c₀ ∉ X₁ ∪ X₂ := by
    rintro (h1 | h2)
    · exact Finset.disjoint_left.mp h1.2.1 c₀.mem c₀.mem
    · exact h2.2.2 ⟨c₀.line, c₀.mem, c₀.mem⟩
  have hdisj : Disjoint X₁ X₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2.2 h1.2.2
  have heq : X = insert c₀ (X₁ ∪ X₂) := by
    ext c
    constructor
    · intro hc
      by_cases hceq : c = c₀
      · exact Or.inl hceq
      · right
        by_cases hd : Disjoint (blocks c.line) (blocks c₀.line)
        · exact Or.inl ⟨hc, hd, collinear_of_disjoint_mem_indep hX hc hc₀ hd⟩
        · right
          refine ⟨hc, hd, fun hcol ↦ ?_⟩
          obtain ⟨z, hzc, hzl₀⟩ := Finset.not_disjoint_iff.mp hd
          have hz_ne_P : z ≠ c₀.point := fun h ↦ hno c₀ hc₀ c hc (Ne.symm hceq) (h ▸ hzc)
          obtain ⟨m, hm1, hm2, hm3⟩ := no_triangle (blocks := blocks) (s := s) (t := t)
            ⟨c₀.line, hzl₀, c₀.mem⟩ hcol.symm ⟨c.line, hzc, c.mem⟩
          have hm : m = c₀.line := IsGeneralizedQuadrangle.line_eq_of_mem (s := s) (t := t)
            hz_ne_P hm1 hm2 hzl₀ c₀.mem
          exact hno c hc c₀ hc₀ hceq (hm ▸ hm3)
    · rintro (rfl | h1 | h2)
      · exact hc₀
      · exact h1.1
      · exact h2.1
  exact ⟨heq, hc₀_not, hdisj⟩

private lemma case3_dual_images {X : Set (GQChamber blocks)} {c₀ : GQChamber blocks} :
    let e := gqOppGraphDualIso blocks
    e '' {d ∈ X | Disjoint (blocks d.line) (blocks c₀.line) ∧
      Collinear blocks d.point c₀.point} =
      {d ∈ e '' X | ¬ Disjoint (pointPencil blocks d.line) (pointPencil blocks (e c₀).line) ∧
        ¬ Collinear (pointPencil blocks) d.point (e c₀).point} ∧
    e '' {d ∈ X | ¬ Disjoint (blocks d.line) (blocks c₀.line) ∧
      ¬ Collinear blocks d.point c₀.point} =
      {d ∈ e '' X | Disjoint (pointPencil blocks d.line) (pointPencil blocks (e c₀).line) ∧
        Collinear (pointPencil blocks) d.point (e c₀).point} := by
  intro e
  constructor
  · ext y; constructor
    · rintro ⟨d, ⟨hdX, hdisj, ⟨m, hmd, hmc⟩⟩, rfl⟩
      refine ⟨⟨d, hdX, rfl⟩, ?_, ?_⟩
      · simp only [e, gqOppGraphDualIso_line]
        exact Finset.not_disjoint_iff.mpr
          ⟨m, (mem_pointPencil blocks).mpr hmd, (mem_pointPencil blocks).mpr hmc⟩
      · rintro ⟨q, hqd, hqc⟩
        simp only [e, gqOppGraphDualIso_point, mem_pointPencil] at hqd hqc
        exact Finset.disjoint_left.mp hdisj hqd hqc
    · rintro ⟨⟨d, hdX, rfl⟩, hnd, hnc⟩
      simp only [e, gqOppGraphDualIso_line, gqOppGraphDualIso_point] at hnd hnc
      obtain ⟨m, hmd, hmc⟩ := Finset.not_disjoint_iff.mp hnd
      refine ⟨d, ⟨hdX, ?_, ⟨m, (mem_pointPencil blocks).mp hmd, (mem_pointPencil blocks).mp hmc⟩⟩,
        rfl⟩
      exact Finset.disjoint_left.mpr fun q hqd hqc ↦
        hnc ⟨q, (mem_pointPencil blocks).mpr hqd, (mem_pointPencil blocks).mpr hqc⟩
  · ext y; constructor
    · rintro ⟨d, ⟨hdX, hnd, hnc⟩, rfl⟩
      obtain ⟨q, hqd, hqc⟩ := Finset.not_disjoint_iff.mp hnd
      refine ⟨⟨d, hdX, rfl⟩, ?_, ?_⟩
      · simp only [e, gqOppGraphDualIso_line]
        exact Finset.disjoint_left.mpr fun m hmd hmc ↦
          hnc ⟨m, (mem_pointPencil blocks).mp hmd, (mem_pointPencil blocks).mp hmc⟩
      · simp only [e, gqOppGraphDualIso_point]
        exact ⟨q, (mem_pointPencil blocks).mpr hqd, (mem_pointPencil blocks).mpr hqc⟩
    · rintro ⟨⟨d, hdX, rfl⟩, hdisj, ⟨q, hqd, hqc⟩⟩
      simp only [e, gqOppGraphDualIso_line] at hdisj
      simp only [e, gqOppGraphDualIso_point, mem_pointPencil] at hqd hqc
      exact ⟨d, ⟨hdX, Finset.not_disjoint_iff.mpr ⟨q, hqd, hqc⟩, fun ⟨m, hmd, hmc⟩ ↦
        Finset.disjoint_left.mp hdisj
          ((mem_pointPencil blocks).mpr hmd) ((mem_pointPencil blocks).mpr hmc)⟩, rfl⟩

/-- Core bound on `X₂` in Case 3 (`main.tex` lines 137–146):
`X₂.ncard ≤ max (2 * t) s`, and if `X₁.Nonempty`, then `X₂.ncard ≤ max (t + 1) (max 4 s)`. -/
private lemma case3_X2_bounds [hQ : IsGeneralizedQuadrangle blocks s t]
    {X : Set (GQChamber blocks)} (hX : (gqOppGraph blocks).IsIndepSet X)
    (hno : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → a.point ∉ blocks b.line)
    {c₀ : GQChamber blocks} (_hc₀ : c₀ ∈ X) :
    let X₁ : Set (GQChamber blocks) :=
      {c ∈ X | Disjoint (blocks c.line) (blocks c₀.line) ∧ Collinear blocks c.point c₀.point}
    let X₂ : Set (GQChamber blocks) :=
      {c ∈ X | ¬ Disjoint (blocks c.line) (blocks c₀.line) ∧ ¬ Collinear blocks c.point c₀.point}
    X₂.ncard ≤ max (2 * t) s ∧ (X₁.Nonempty → X₂.ncard ≤ max (t + 1) (max 4 s)) := by
  classical
  intro X₁ X₂
  have hpt : ∀ a ∈ X, ∀ b ∈ X, a.point = b.point → a = b := fun a ha b hb h ↦ by
    by_contra hne; exact hno a ha b hb hne (h ▸ b.mem)
  have hln : ∀ a ∈ X, ∀ b ∈ X, a.line = b.line → a = b := fun a ha b hb h ↦ by
    by_contra hne; exact hno a ha b hb hne (h ▸ a.mem)
  let I₂ : Finset P := (blocks c₀.line).filter (fun H ↦ ∃ c ∈ X₂, H ∈ blocks c.line)
  let F : P → Set (GQChamber blocks) := fun H ↦ {c ∈ X₂ | H ∈ blocks c.line}
  have hF_le_t : ∀ H ∈ I₂, (F H).ncard ≤ t := fun H hH ↦ by
    have h := ncard_le_finset_of_injOn (F H) ((pointPencil blocks H).erase c₀.line)
      GQChamber.line (fun a ha b hb h ↦ hln a ha.1.1 b hb.1.1 h) fun a ⟨haX₂, hHa⟩ ↦
        Finset.mem_erase.mpr ⟨fun h ↦ haX₂.2.2 ⟨c₀.line, h ▸ a.mem, c₀.mem⟩,
          (mem_pointPencil blocks).mpr hHa⟩
    rw [Finset.card_erase_of_mem ((mem_pointPencil blocks).mpr (Finset.mem_filter.mp hH).1),
      hQ.card_pointPencil H] at h; omega
  have hX₂_sum_le : X₂.ncard ≤ ∑ H ∈ I₂, (F H).ncard := by
    have hsub : X₂ ⊆ ⋃ H ∈ (I₂ : Set P), F H := fun c hc ↦ by
      obtain ⟨H, hHc, hHl₀⟩ := Finset.not_disjoint_iff.mp hc.2.1
      exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hHl₀, c, hc, hHc⟩))
        ⟨hc, hHc⟩
    have h2 : (⋃ H ∈ (I₂ : Set P), F H).ncard ≤ ∑ H ∈ I₂, (F H).ncard := by
      induction I₂ using Finset.induction_on with
      | empty => simp
      | @insert H S hHS ih =>
        rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert hHS]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans h2
  have hge3 : 3 ≤ I₂.card → X₂.ncard ≤ s := fun h3 ↦ by
    obtain ⟨H₁, hH₁⟩ := Finset.card_pos.mp (by omega : 0 < I₂.card)
    obtain ⟨H₂, hH₂e, H₃, hH₃e, h23⟩ := Finset.one_lt_card.mp
      (by rw [Finset.card_erase_of_mem hH₁]; omega : 1 < (I₂.erase H₁).card)
    rw [Finset.mem_erase] at hH₂e hH₃e
    obtain ⟨hH₁l, d₁, hd₁, hH₁d₁⟩ := Finset.mem_filter.mp hH₁
    obtain ⟨hH₂l, d₂, hd₂, hH₂d₂⟩ := Finset.mem_filter.mp hH₂e.2
    obtain ⟨hH₃l, d₃, hd₃, hH₃d₃⟩ := Finset.mem_filter.mp hH₃e.2
    obtain ⟨g, hg_disj, hall_g⟩ := exists_skew_line_of_three_transversals (S := X₂)
      (l₀ := c₀.line) (s := s) (t := t) hX (fun _ hd ↦ hd.1)
      (fun d hd ↦ ⟨fun h ↦ hd.2.2 ⟨c₀.line, h ▸ d.mem, c₀.mem⟩, hd.2.1⟩)
      hd₁ hd₂ hd₃ (fun h ↦ hd₁.2.2 ⟨c₀.line, h, c₀.mem⟩)
      hH₁l hH₁d₁ hH₂l hH₂d₂ hH₃l hH₃d₃ hH₂e.1.symm hH₃e.1.symm h23
    obtain ⟨Qstar, ⟨hQstar_g, hQstar_col⟩, _⟩ :=
      exists_unique_collinear_on_line (blocks := blocks) (s := s) (t := t)
        (Finset.disjoint_right.mp hg_disj c₀.mem)
    have h := ncard_le_finset_of_injOn X₂ ((blocks g).erase Qstar) GQChamber.point
      (fun a ha b hb h ↦ hpt a ha.1 b hb.1 h) fun d hd ↦
        Finset.mem_erase.mpr ⟨fun heq ↦ hd.2.2 (heq ▸ hQstar_col.symm), hall_g d hd⟩
    rw [Finset.card_erase_of_mem hQstar_g, hQ.card_lines g] at h; omega
  have hpart1 : X₂.ncard ≤ max (2 * t) s := by
    by_cases h3 : 3 ≤ I₂.card
    · exact (hge3 h3).trans (le_max_right _ _)
    · have hle2t : X₂.ncard ≤ 2 * t :=
        hX₂_sum_le.trans ((Finset.sum_le_sum hF_le_t).trans
          (by simpa using Nat.mul_le_mul_right t (by omega : I₂.card ≤ 2)))
      exact hle2t.trans (le_max_left _ _)
  refine ⟨hpart1, fun ⟨r, hrX₁⟩ ↦ ?_⟩
  by_cases h3 : 3 ≤ I₂.card
  · exact (hge3 h3).trans ((le_max_right 4 s).trans (le_max_right _ _))
  · by_cases h1 : I₂.card ≤ 1
    · have hlet : X₂.ncard ≤ t :=
        hX₂_sum_le.trans ((Finset.sum_le_sum hF_le_t).trans
          (by simpa using Nat.mul_le_mul_right t h1))
      exact (hlet.trans (Nat.le_succ t)).trans (le_max_left _ _)
    · obtain ⟨H₁, H₂, hH12, hI₂_eq⟩ := Finset.card_eq_two.mp (by omega : I₂.card = 2)
      have hH₁I : H₁ ∈ I₂ := hI₂_eq ▸ Finset.mem_insert_self _ _
      have hH₂I : H₂ ∈ I₂ := hI₂_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hH₁l : H₁ ∈ blocks c₀.line := (Finset.mem_filter.mp hH₁I).1
      have hH₂l : H₂ ∈ blocks c₀.line := (Finset.mem_filter.mp hH₂I).1
      have hsum2 : X₂.ncard ≤ (F H₁).ncard + (F H₂).ncard := by
        rw [hI₂_eq, Finset.sum_pair hH12] at hX₂_sum_le; exact hX₂_sum_le
      have hc1_le : (F H₁).ncard ≤ t := hF_le_t H₁ hH₁I
      have hc2_le : (F H₂).ncard ≤ t := hF_le_t H₂ hH₂I
      have hno_3_2 : ∀ Ha Hb : P, Ha ∈ blocks c₀.line → Hb ∈ blocks c₀.line → Ha ≠ Hb →
          ¬ (3 ≤ (F Ha).ncard ∧ 2 ≤ (F Hb).ncard) := by
        rintro Ha Hb hHal hHbl hHab ⟨h3a, h2b⟩
        have hbad_le : ∀ H' ∈ blocks c₀.line,
            ({d ∈ F H' | ¬ Disjoint (blocks d.line) (blocks r.line)} :
              Set (GQChamber blocks)).ncard ≤ 1 := fun H' hH'l ↦
          (Set.ncard_le_one (Set.toFinite _)).mpr fun a ha b hb ↦ hln a ha.1.1.1 b hb.1.1.1
            ((exists_unique_line_meeting_line (blocks := blocks) (s := s) (t := t)
              (Finset.disjoint_right.mp hrX₁.2.1 hH'l)).unique ⟨ha.1.2, ha.2⟩ ⟨hb.1.2, hb.2⟩)
        let badA : Set (GQChamber blocks) := {d ∈ F Ha | ¬ Disjoint (blocks d.line) (blocks r.line)}
        let badB : Set (GQChamber blocks) := {d ∈ F Hb | ¬ Disjoint (blocks d.line) (blocks r.line)}
        have hbadA_le : badA.ncard ≤ 1 := hbad_le Ha hHal
        have hbadB_le : badB.ncard ≤ 1 := hbad_le Hb hHbl
        have hA_diff := Set.ncard_sdiff_add_ncard_of_subset (s := badA) (t := F Ha)
          (fun _ hd ↦ hd.1) (Set.toFinite _)
        have hB_diff := Set.ncard_sdiff_add_ncard_of_subset (s := badB) (t := F Hb)
          (fun _ hd ↦ hd.1) (Set.toFinite _)
        obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ :=
          (Set.one_lt_ncard (Set.toFinite _)).mp (by omega : 1 < (F Ha \ badA).ncard)
        obtain ⟨b, hb⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (F Hb \ badB).ncard ≠ 0)
        have hcol_r : ∀ {H' : P} {d : GQChamber blocks},
            d ∈ F H' \ {e ∈ F H' | ¬ Disjoint (blocks e.line) (blocks r.line)} →
            Collinear blocks r.point d.point := fun {H'} {d} hd ↦ by
          have hdisj : Disjoint (blocks d.line) (blocks r.line) := by
            by_contra h; exact hd.2 ⟨hd.1, h⟩
          exact collinear_of_disjoint_mem_indep hX hrX₁.1 hd.1.1.1 hdisj.symm
        have hdl_a1 : a₁.line ≠ c₀.line := fun h ↦ ha₁.1.1.2.2 ⟨c₀.line, h ▸ a₁.mem, c₀.mem⟩
        have hdl_a2 : a₂.line ≠ c₀.line := fun h ↦ ha₂.1.1.2.2 ⟨c₀.line, h ▸ a₂.mem, c₀.mem⟩
        have hdl_b : b.line ≠ c₀.line := fun h ↦ hb.1.1.2.2 ⟨c₀.line, h ▸ b.mem, c₀.mem⟩
        have hcol_a1b := collinear_of_disjoint_mem_indep hX ha₁.1.1.1 hb.1.1.1
          (disjoint_of_meet_distinct_points (s := s) (t := t)
            hdl_a1 hdl_b hHal ha₁.1.2 hHbl hb.1.2 hHab)
        have hcol_a2b := collinear_of_disjoint_mem_indep hX ha₂.1.1.1 hb.1.1.1
          (disjoint_of_meet_distinct_points (s := s) (t := t)
            hdl_a2 hdl_b hHal ha₂.1.2 hHbl hb.1.2 hHab)
        have hrb_ne : r.point ≠ b.point := fun h ↦ hb.1.1.2.2 (h ▸ hrX₁.2.2)
        obtain ⟨m₁, hmr1, hmb1, hma1⟩ := no_triangle (blocks := blocks) (s := s) (t := t)
          (hcol_r hb) hcol_a1b.symm (hcol_r ha₁)
        obtain ⟨m₂, hmr2, hmb2, hma2⟩ := no_triangle (blocks := blocks) (s := s) (t := t)
          (hcol_r hb) hcol_a2b.symm (hcol_r ha₂)
        have hm12 : m₁ = m₂ := IsGeneralizedQuadrangle.line_eq_of_mem (s := s) (t := t)
          hrb_ne hmr1 hmb1 hmr2 hmb2
        have ha1_ne_Ha : a₁.point ≠ Ha := fun h ↦ ha₁.1.1.2.2 ⟨c₀.line, h ▸ hHal, c₀.mem⟩
        obtain ⟨k, hka1, hkHa, hka2⟩ := no_triangle (blocks := blocks) (s := s) (t := t)
          ⟨a₁.line, a₁.mem, ha₁.1.2⟩ ⟨a₂.line, ha₂.1.2, a₂.mem⟩ ⟨m₁, hma1, hm12 ▸ hma2⟩
        have hk : k = a₁.line := IsGeneralizedQuadrangle.line_eq_of_mem (s := s) (t := t)
          ha1_ne_Ha hka1 hkHa a₁.mem ha₁.1.2
        exact hno a₂ ha₂.1.1.1 a₁ ha₁.1.1.1 ha12.symm (hk ▸ hka2)
      have hbad1 := hno_3_2 H₁ H₂ hH₁l hH₂l hH12
      have hbad2 := hno_3_2 H₂ H₁ hH₂l hH₁l hH12.symm
      omega

/-- In `GQ(2, 2)`, for any chamber `c₀ ∈ X` in a Case 3 independent set with `|X₁(c₀)| = 4`, the
points of `X₁(c₀)` are precisely the `4` points collinear with `c₀.point` off `c₀.line`. -/
private lemma case3_two_two_X1_image_eq [hQ : IsGeneralizedQuadrangle blocks 2 2]
    [DecidableEq P] [DecidableEq L]
    {X : Set (GQChamber blocks)} (hno : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → a.point ∉ blocks b.line)
    {c₀ : GQChamber blocks} (hc₀ : c₀ ∈ X)
    (hX1_4 : ({d ∈ X | Disjoint (blocks d.line) (blocks c₀.line) ∧
      Collinear blocks d.point c₀.point} : Set (GQChamber blocks)).ncard = 4) :
    let X₁ : Set (GQChamber blocks) :=
      {d ∈ X | Disjoint (blocks d.line) (blocks c₀.line) ∧ Collinear blocks d.point c₀.point}
    GQChamber.point '' X₁ =
      (((pointPencil blocks c₀.point).erase c₀.line).biUnion
        (fun g ↦ (blocks g).erase c₀.point) : Set P) := by
  classical
  intro X₁
  have hpt : ∀ a ∈ X, ∀ b ∈ X, a.point = b.point → a = b := fun a ha b hb h ↦ by
    by_contra hne; exact hno a ha b hb hne (h ▸ b.mem)
  let Scol : Finset P :=
    ((pointPencil blocks c₀.point).erase c₀.line).biUnion (fun g ↦ (blocks g).erase c₀.point)
  have hScol_card : Scol.card = 4 := by
    have hdisj : Set.PairwiseDisjoint
        (((pointPencil blocks c₀.point).erase c₀.line : Finset L) : Set L)
        (fun g ↦ (blocks g).erase c₀.point) := by
      intro g₁ hg₁ g₂ hg₂ hne
      change Disjoint ((blocks g₁).erase c₀.point) ((blocks g₂).erase c₀.point)
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      rw [Finset.mem_erase] at hq1 hq2
      rw [Finset.mem_coe, Finset.mem_erase, mem_pointPencil] at hg₁ hg₂
      exact hne ((eq_or_eq_of_mem_inter (blocks := blocks) (s := 2) (t := 2)
        hq1.2 hg₁.2 hq2.2 hg₂.2).resolve_left hq1.1)
    have hsum : ∑ g ∈ (pointPencil blocks c₀.point).erase c₀.line,
        ((blocks g).erase c₀.point).card =
        ∑ _g ∈ (pointPencil blocks c₀.point).erase c₀.line, 2 :=
      Finset.sum_congr rfl fun g hg ↦ by
        rw [Finset.mem_erase, mem_pointPencil] at hg
        rw [Finset.card_erase_of_mem hg.2, hQ.card_lines g]
    rw [Finset.card_biUnion hdisj, hsum, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem ((mem_pointPencil blocks).mpr c₀.mem),
      hQ.card_pointPencil c₀.point]
  have hsub : GQChamber.point '' X₁ ⊆ (Scol : Set P) := by
    rintro _ ⟨d, ⟨hdX, hdisj, ⟨g, hdg, hcg⟩⟩, rfl⟩
    have hne_dc : d ≠ c₀ := fun h ↦ Finset.disjoint_left.mp hdisj d.mem (h ▸ c₀.mem)
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨g, Finset.mem_erase.mpr ⟨fun h ↦ hno d hdX c₀ hc₀ hne_dc (h ▸ hdg),
          (mem_pointPencil blocks).mpr hcg⟩,
        Finset.mem_erase.mpr ⟨fun h ↦ hne_dc (hpt d hdX c₀ hc₀ h), hdg⟩⟩)
  refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)
  rw [(show Set.InjOn GQChamber.point X₁ from fun a ha b hb h ↦ hpt a ha.1 b hb.1 h).ncard_image,
    hX1_4, Set.ncard_coe_finset, hScol_card]

/-- In Case 3 for `GQ(2, 2)`, if `X.ncard = 9` then `X = gqGridChamberSet blocks T` for a `3 × 3`
grid `T` (`main.tex` line 148). -/
private lemma case3_two_two_ncard_nine [hQ : IsGeneralizedQuadrangle blocks 2 2]
    {X : Set (GQChamber blocks)} (hX : Maximal (gqOppGraph blocks).IsIndepSet X)
    (hno : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → a.point ∉ blocks b.line)
    (hcard : X.ncard = 9) :
    ∃ T : Finset P, IsThreeByThreeGrid blocks T ∧ X = gqGridChamberSet blocks T := by
  classical
  let _ : Finite P := IsGeneralizedQuadrangle.finite_points (blocks := blocks) (s := 2) (t := 2)
  let _ : Fintype P := Fintype.ofFinite P
  let _ : IsGeneralizedQuadrangle (pointPencil blocks) 2 2 := PaperLib.IsGeneralizedQuadrangle.dual
  have hpt : ∀ a ∈ X, ∀ b ∈ X, a.point = b.point → a = b := fun a ha b hb h ↦ by
    by_contra hne; exact hno a ha b hb hne (h ▸ b.mem)
  have hX1_eq4 : ∀ c ∈ X,
      ({d ∈ X | Disjoint (blocks d.line) (blocks c.line) ∧
        Collinear blocks d.point c.point} : Set (GQChamber blocks)).ncard = 4 := by
    intro c hc
    obtain ⟨heq, hnot, hdisj⟩ := case3_partition (s := 2) (t := 2) hX.1 hno hc
    have hsplit : X.ncard = 1 +
        ({d ∈ X | Disjoint (blocks d.line) (blocks c.line) ∧
          Collinear blocks d.point c.point} : Set (GQChamber blocks)).ncard +
        ({d ∈ X | ¬ Disjoint (blocks d.line) (blocks c.line) ∧
          ¬ Collinear blocks d.point c.point} : Set (GQChamber blocks)).ncard := by
      conv_lhs => rw [heq]
      rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _),
        Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
      omega
    have hX2_le : ({d ∈ X | ¬ Disjoint (blocks d.line) (blocks c.line) ∧
        ¬ Collinear blocks d.point c.point} : Set (GQChamber blocks)).ncard ≤ 4 :=
      (case3_X2_bounds (blocks := blocks) (s := 2) (t := 2) hX.1 hno hc).1
    let e := gqOppGraphDualIso blocks
    have hno' : ∀ a ∈ e '' X, ∀ b ∈ e '' X, a ≠ b → a.point ∉ pointPencil blocks b.line := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne hmem
      rw [gqOppGraphDualIso_point, gqOppGraphDualIso_line, mem_pointPencil] at hmem
      exact hno b hb a ha (fun h ↦ hne (congrArg e h.symm)) hmem
    have hX1_le : ({d ∈ X | Disjoint (blocks d.line) (blocks c.line) ∧
        Collinear blocks d.point c.point} : Set (GQChamber blocks)).ncard ≤ 4 := by
      rw [← Set.ncard_image_of_injective _ e.injective,
        (case3_dual_images (blocks := blocks) (X := X) (c₀ := c)).1]
      exact (case3_X2_bounds (blocks := pointPencil blocks) (s := 2) (t := 2)
        (maximal_isIndepSet_image_of_iso e hX).1 hno' ⟨c, hc, rfl⟩).1
    omega
  let T : Finset P := X.toFinset.image GQChamber.point
  have hT_card : T.card = 9 := by
    rw [Finset.card_image_of_injOn (fun a ha b hb h ↦
      hpt a ((Set.mem_toFinset).mp ha) b ((Set.mem_toFinset).mp hb) h),
      ← Set.ncard_coe_finset, Set.coe_toFinset, hcard]
  have hT_not_line : ∀ c ∈ X, ¬ blocks c.line ⊆ T := by
    intro c hc hsub
    obtain ⟨q, hq⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem c.mem, hQ.card_lines c.line]; omega :
        0 < ((blocks c.line).erase c.point).card)
    rw [Finset.mem_erase] at hq
    obtain ⟨d, hd, hdp⟩ := Finset.mem_image.mp (hsub hq.2)
    have hne : d ≠ c := fun h ↦ hq.1 (hdp.symm.trans (congrArg GQChamber.point h))
    exact hno d ((Set.mem_toFinset).mp hd) c hc hne (hdp.symm ▸ hq.2)
  have hT_grid : IsThreeByThreeGrid blocks T := by
    rw [isThreeByThreeGrid_iff_card]
    refine ⟨hT_card, fun p hpT ↦ ?_⟩
    obtain ⟨c, hc_fin, hcp⟩ := Finset.mem_image.mp hpT
    have hcX : c ∈ X := (Set.mem_toFinset).mp hc_fin
    subst hcp
    have hX1_eq_Scol := case3_two_two_X1_image_eq hno hcX (hX1_eq4 c hcX)
    have hScol_sub_T : ((pointPencil blocks c.point).erase c.line).biUnion
        (fun g ↦ (blocks g).erase c.point) ⊆ T := fun q hq ↦ by
      obtain ⟨d, hd, rfl⟩ : q ∈ GQChamber.point '' _ := hX1_eq_Scol ▸ Finset.mem_coe.mpr hq
      exact Finset.mem_image.mpr ⟨d, (Set.mem_toFinset).mpr hd.1, rfl⟩
    have hflt : Finset.univ.filter (fun g : L ↦ c.point ∈ blocks g ∧ blocks g ⊆ T) =
        (pointPencil blocks c.point).erase c.line := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, mem_pointPencil]
      refine ⟨fun ⟨hcg, hgT⟩ ↦ ⟨fun heq ↦ hT_not_line c hcX (heq ▸ hgT), hcg⟩,
        fun ⟨hne, hcg⟩ ↦ ⟨hcg, fun q hqg ↦ ?_⟩⟩
      by_cases hqp : q = c.point
      · exact hqp ▸ hpT
      · exact hScol_sub_T (Finset.mem_biUnion.mpr
          ⟨g, Finset.mem_erase.mpr ⟨hne, (mem_pointPencil blocks).mpr hcg⟩,
            Finset.mem_erase.mpr ⟨hqp, hqg⟩⟩)
    rw [hflt, Finset.card_erase_of_mem ((mem_pointPencil blocks).mpr c.mem),
      hQ.card_pointPencil c.point]
  refine ⟨T, hT_grid, ?_⟩
  have hsub : X ⊆ gqGridChamberSet blocks T := fun c hc ↦
    ⟨Finset.mem_image.mpr ⟨c, (Set.mem_toFinset).mpr hc, rfl⟩, hT_not_line c hc⟩
  exact Set.Subset.antisymm hsub (hX.2 (isIndepSet_gqGridChamberSet hT_grid) hsub)

/-- Exclusion of `|X| = 8` in Case 3 for `GQ(2, 2)`: if `c₀ ∈ X` has `|X₁(c₀)| = 4` and
`|X₂(c₀)| = 3`, we exhibit a 9th chamber `(U, h₂₂) ∉ X` non-opposite to every chamber of `X`,
contradicting maximality. -/
private lemma case3_two_two_not_four_three [hQ : IsGeneralizedQuadrangle blocks 2 2]
    {X : Set (GQChamber blocks)} (hX : Maximal (gqOppGraph blocks).IsIndepSet X)
    (hno : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → a.point ∉ blocks b.line)
    {c₀ : GQChamber blocks} (hc₀ : c₀ ∈ X)
    (hX1_4 : ({d ∈ X | Disjoint (blocks d.line) (blocks c₀.line) ∧
      Collinear blocks d.point c₀.point} : Set (GQChamber blocks)).ncard = 4)
    (hX2_3 : ({d ∈ X | ¬ Disjoint (blocks d.line) (blocks c₀.line) ∧
      ¬ Collinear blocks d.point c₀.point} : Set (GQChamber blocks)).ncard = 3) :
    False := by
  classical
  have hln : ∀ a ∈ X, ∀ b ∈ X, a.line = b.line → a = b := fun a ha b hb h ↦ by
    by_contra hne; exact hno a ha b hb hne (h ▸ a.mem)
  let X₁ : Set (GQChamber blocks) :=
    {d ∈ X | Disjoint (blocks d.line) (blocks c₀.line) ∧ Collinear blocks d.point c₀.point}
  let X₂ : Set (GQChamber blocks) :=
    {d ∈ X | ¬ Disjoint (blocks d.line) (blocks c₀.line) ∧ ¬ Collinear blocks d.point c₀.point}
  have hX1_eq_Scol := case3_two_two_X1_image_eq hno hc₀ hX1_4
  have hl0_rem : ((blocks c₀.line).erase c₀.point).card = 2 := by
    rw [Finset.card_erase_of_mem c₀.mem, hQ.card_lines c₀.line]
  obtain ⟨Ha, Hb, hHab, hl0_eq⟩ := Finset.card_eq_two.mp hl0_rem
  have hHal : Ha ∈ blocks c₀.line :=
    (Finset.mem_erase.mp (hl0_eq ▸ Finset.mem_insert_self _ _)).2
  have hHbl : Hb ∈ blocks c₀.line :=
    (Finset.mem_erase.mp (hl0_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
  have hHaP : Ha ≠ c₀.point :=
    (Finset.mem_erase.mp (hl0_eq ▸ Finset.mem_insert_self _ _)).1
  have hHbP : Hb ≠ c₀.point :=
    (Finset.mem_erase.mp (hl0_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
  let F : P → Set (GQChamber blocks) := fun H ↦ {d ∈ X₂ | H ∈ blocks d.line}
  have hF_le2 : ∀ H ∈ blocks c₀.line, (F H).ncard ≤ 2 := fun H hHl ↦ by
    have h := ncard_le_finset_of_injOn (F H) ((pointPencil blocks H).erase c₀.line)
      GQChamber.line (fun a ha b hb h ↦ hln a ha.1.1 b hb.1.1 h) fun a ⟨haX₂, hHa⟩ ↦
        Finset.mem_erase.mpr ⟨fun h ↦ haX₂.2.2 ⟨c₀.line, h ▸ a.mem, c₀.mem⟩,
          (mem_pointPencil blocks).mpr hHa⟩
    rwa [Finset.card_erase_of_mem ((mem_pointPencil blocks).mpr hHl), hQ.card_pointPencil H] at h
  have hX2_eq_union : X₂ = F Ha ∪ F Hb := by
    ext d
    refine ⟨fun hd ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    obtain ⟨H, hHd, hHl⟩ := Finset.not_disjoint_iff.mp hd.2.1
    have hne_dc : d ≠ c₀ := fun h ↦ hd.2.2 (by rw [h]; exact ⟨c₀.line, c₀.mem, c₀.mem⟩)
    have hH_in : H ∈ ({Ha, Hb} : Finset P) :=
      hl0_eq ▸ Finset.mem_erase.mpr ⟨fun h ↦ hno c₀ hc₀ d hd.1 (Ne.symm hne_dc) (h ▸ hHd), hHl⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hH_in
    rcases hH_in with rfl | rfl
    · exact Or.inl ⟨hd, hHd⟩
    · exact Or.inr ⟨hd, hHd⟩
  have hF_disj : Disjoint (F Ha) (F Hb) := Set.disjoint_left.mpr fun d ha hb ↦
    hHab ((eq_or_eq_of_mem_inter (blocks := blocks) (s := 2) (t := 2)
      ha.2 hb.2 hHal hHbl).resolve_right (fun h ↦ ha.1.2.2 ⟨c₀.line, h ▸ d.mem, c₀.mem⟩))
  have hsum_F : (F Ha).ncard + (F Hb).ncard = 3 := by
    rw [← Set.ncard_union_eq hF_disj (Set.toFinite _) (Set.toFinite _), ← hX2_eq_union, hX2_3]
  have hFa_le := hF_le2 Ha hHal; have hFb_le := hF_le2 Hb hHbl
  obtain ⟨H₁, H₂, hH12, hH₁l, hH₂l, hH₁P, hH₂P, hF1, hF2, hX2_split⟩ :
      ∃ H₁ H₂ : P, H₁ ≠ H₂ ∧ H₁ ∈ blocks c₀.line ∧ H₂ ∈ blocks c₀.line ∧
        H₁ ≠ c₀.point ∧ H₂ ≠ c₀.point ∧ (F H₁).ncard = 2 ∧ (F H₂).ncard = 1 ∧
        X₂ = F H₁ ∪ F H₂ := by
    by_cases h : (F Ha).ncard = 2
    · exact ⟨Ha, Hb, hHab, hHal, hHbl, hHaP, hHbP, h, by omega, hX2_eq_union⟩
    · exact ⟨Hb, Ha, hHab.symm, hHbl, hHal, hHbP, hHaP, by omega, by omega,
        hX2_eq_union.trans (Set.union_comm (F Ha) (F Hb))⟩
  obtain ⟨d₁₁, hd₁₁, d₁₂, hd₁₂, hd112⟩ :=
    (Set.one_lt_ncard (Set.toFinite _)).mp (by omega : 1 < (F H₁).ncard)
  obtain ⟨d₂₁, hd₂₁⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (F H₂).ncard ≠ 0)
  have hdl11 : d₁₁.line ≠ c₀.line := fun h ↦ hd₁₁.1.2.2 ⟨c₀.line, h ▸ d₁₁.mem, c₀.mem⟩
  have hdl21 : d₂₁.line ≠ c₀.line := fun h ↦ hd₂₁.1.2.2 ⟨c₀.line, h ▸ d₂₁.mem, c₀.mem⟩
  have hncol112 : ¬ Collinear blocks d₁₁.point d₁₂.point := fun hcol ↦ by
    have hne1 : d₁₁.point ≠ H₁ := fun h ↦ hd₁₁.1.2.2 ⟨c₀.line, h ▸ hH₁l, c₀.mem⟩
    obtain ⟨k, hk1, hkH, hk2⟩ := no_triangle (blocks := blocks) (s := 2) (t := 2)
      ⟨d₁₁.line, d₁₁.mem, hd₁₁.2⟩ ⟨d₁₂.line, hd₁₂.2, d₁₂.mem⟩ hcol
    have hk : k = d₁₁.line := IsGeneralizedQuadrangle.line_eq_of_mem (s := 2) (t := 2)
      hne1 hk1 hkH d₁₁.mem hd₁₁.2
    exact hno d₁₂ hd₁₂.1.1 d₁₁ hd₁₁.1.1 hd112.symm (hk ▸ hk2)
  have hdisj_11_21 := disjoint_of_meet_distinct_points (s := 2) (t := 2)
    hdl11 hdl21 hH₁l hd₁₁.2 hH₂l hd₂₁.2 hH12
  obtain ⟨k₁, hk1_11, hk1_21⟩ := collinear_of_disjoint_mem_indep hX.1 hd₁₁.1.1 hd₂₁.1.1 hdisj_11_21
  have hk1_ne : k₁ ≠ d₁₁.line := fun h ↦ Finset.disjoint_left.mp hdisj_11_21 (h ▸ hk1_21) d₂₁.mem
  have hrem_k : (((pointPencil blocks d₁₁.point).erase d₁₁.line).erase k₁).card = 1 := by
    rw [Finset.card_erase_of_mem
        (Finset.mem_erase.mpr ⟨hk1_ne, (mem_pointPencil blocks).mpr hk1_11⟩),
      Finset.card_erase_of_mem ((mem_pointPencil blocks).mpr d₁₁.mem),
      hQ.card_pointPencil d₁₁.point]
  obtain ⟨k₂, hk2_eq⟩ := Finset.card_eq_one.mp hrem_k
  have hk2_mem : k₂ ∈ ((pointPencil blocks d₁₁.point).erase d₁₁.line).erase k₁ :=
    hk2_eq ▸ Finset.mem_singleton_self k₂
  rw [Finset.mem_erase, Finset.mem_erase, mem_pointPencil] at hk2_mem
  have hk2_11 : d₁₁.point ∈ blocks k₂ := hk2_mem.2.2
  obtain ⟨U, ⟨hUk2, hU_col12⟩, _⟩ :=
    exists_unique_collinear_on_line (blocks := blocks) (s := 2) (t := 2)
      (fun h ↦ hncol112 ⟨k₂, hk2_11, h⟩)
  have hU_col11 : Collinear blocks U d₁₁.point := ⟨k₂, hUk2, hk2_11⟩
  have hU_ne_11 : U ≠ d₁₁.point := fun h ↦ hncol112 (h ▸ hU_col12.symm)
  have hU_ne_12 : U ≠ d₁₂.point := fun h ↦ hncol112 (h ▸ hU_col11.symm)
  have hU_ne_H1 : U ≠ H₁ := fun h ↦ hk2_mem.2.1
    ((eq_or_eq_of_mem_inter (blocks := blocks) (s := 2) (t := 2)
      (h ▸ hUk2) hk2_11 hd₁₁.2 d₁₁.mem).resolve_left (h ▸ hU_ne_11))
  have hU_ne_21 : U ≠ d₂₁.point := fun h ↦ hk2_mem.1
    ((eq_or_eq_of_mem_inter (blocks := blocks) (s := 2) (t := 2)
      (h ▸ hUk2) hk2_11 hk1_21 hk1_11).resolve_left (h ▸ hU_ne_11))
  have hU_not_l0 : U ∉ blocks c₀.line := fun hUl0 ↦
    hU_ne_H1 ((exists_unique_collinear_on_line (blocks := blocks) (s := 2) (t := 2)
      (fun h ↦ hd₁₁.1.2.2 ⟨c₀.line, h, c₀.mem⟩)).unique
      ⟨hUl0, hU_col11.symm⟩ ⟨hH₁l, ⟨d₁₁.line, d₁₁.mem, hd₁₁.2⟩⟩)
  have hU_ncol_P : ¬ Collinear blocks U c₀.point := fun ⟨gU, hUgU, hPgU⟩ ↦ by
    have hUP : U ≠ c₀.point := fun h ↦ hd₁₁.1.2.2 (h ▸ hU_col11.symm)
    have hU_Scol : U ∈ ((pointPencil blocks c₀.point).erase c₀.line).biUnion
        (fun g ↦ (blocks g).erase c₀.point) := Finset.mem_biUnion.mpr
      ⟨gU, Finset.mem_erase.mpr ⟨fun h ↦ hU_not_l0 (h ▸ hUgU), (mem_pointPencil blocks).mpr hPgU⟩,
        Finset.mem_erase.mpr ⟨hUP, hUgU⟩⟩
    obtain ⟨dU, hdU, hdUp⟩ : U ∈ GQChamber.point '' X₁ := hX1_eq_Scol ▸ Finset.mem_coe.mpr hU_Scol
    obtain ⟨k₄, hk4_12, hk4_U⟩ := hU_col12
    have h1 : gU ≠ k₂ := fun h ↦ hd₁₁.1.2.2 ⟨gU, h ▸ hk2_11, hPgU⟩
    have h2 : gU ≠ k₄ := fun h ↦ hd₁₂.1.2.2 ⟨gU, h ▸ hk4_12, hPgU⟩
    have h3 : k₂ ≠ k₄ := fun h ↦ hncol112 ⟨k₂, hk2_11, h ▸ hk4_12⟩
    have h3lines : ({gU, k₂, k₄} : Finset L) = pointPencil blocks U :=
      Finset.eq_of_subset_of_card_le
        (fun m hm ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rw [mem_pointPencil]; rcases hm with rfl | rfl | rfl <;> assumption)
        (by rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
          Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton,
          hQ.card_pointPencil U])
    have hdUl : dU.line ∈ ({gU, k₂, k₄} : Finset L) :=
      h3lines.symm ▸ (mem_pointPencil blocks).mpr (hdUp ▸ dU.mem)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdUl
    rcases hdUl with heq | heq | heq
    · exact hno c₀ hc₀ dU hdU.1 (fun h ↦ hUP (hdUp.symm.trans (congrArg GQChamber.point h.symm)))
        (heq ▸ hPgU)
    · exact hno d₁₁ hd₁₁.1.1 dU hdU.1
        (fun h ↦ hU_ne_11 (hdUp.symm.trans (congrArg GQChamber.point h.symm))) (heq ▸ hk2_11)
    · exact hno d₁₂ hd₁₂.1.1 dU hdU.1
        (fun h ↦ hU_ne_12 (hdUp.symm.trans (congrArg GQChamber.point h.symm))) (heq ▸ hk4_12)
  obtain ⟨Hu, ⟨hHul0, hU_col_Hu⟩, _⟩ :=
    exists_unique_collinear_on_line (blocks := blocks) (s := 2) (t := 2) hU_not_l0
  have hHu_eq_H2 : Hu = H₂ := by
    have hHuP : Hu ≠ c₀.point := fun h ↦ hU_ncol_P (h ▸ hU_col_Hu)
    have hHuH1 : Hu ≠ H₁ := fun heq ↦ by
      subst heq
      obtain ⟨m, hm1, hm2, hm3⟩ := no_triangle (blocks := blocks) (s := 2) (t := 2)
        hU_col_Hu ⟨d₁₁.line, hd₁₁.2, d₁₁.mem⟩ hU_col11
      have h11_ne_H1 : d₁₁.point ≠ Hu := fun h ↦ hd₁₁.1.2.2 ⟨c₀.line, h ▸ hH₁l, c₀.mem⟩
      have hm : m = d₁₁.line := IsGeneralizedQuadrangle.line_eq_of_mem (s := 2) (t := 2)
        h11_ne_H1 hm3 hm2 d₁₁.mem hd₁₁.2
      exact hU_ne_H1 ((exists_unique_collinear_on_line (blocks := blocks) (s := 2) (t := 2)
        (fun h ↦ hncol112 ⟨d₁₁.line, d₁₁.mem, h⟩)).unique
        ⟨hm ▸ hm1, hU_col12⟩ ⟨hd₁₁.2, ⟨d₁₂.line, d₁₂.mem, hd₁₂.2⟩⟩)
    have h12_eq : ({H₁, H₂} : Finset P) = (blocks c₀.line).erase c₀.point :=
      Finset.eq_of_subset_of_card_le
        (fun x hx ↦ by
          rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact Finset.mem_erase.mpr ⟨by assumption, by assumption⟩)
        (by rw [hl0_rem, Finset.card_pair hH12])
    have h_in : Hu ∈ ({H₁, H₂} : Finset P) := h12_eq.symm ▸ Finset.mem_erase.mpr ⟨hHuP, hHul0⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at h_in
    exact h_in.resolve_left hHuH1
  obtain ⟨h22, hUh22, hH2h22⟩ := hHu_eq_H2 ▸ hU_col_Hu
  have hh22_ne_l0 : h22 ≠ c₀.line := fun h ↦ hU_not_l0 (h ▸ hUh22)
  let cstar : GQChamber blocks := ⟨U, h22, hUh22⟩
  have hF1_eq : F H₁ = {d₁₁, d₁₂} := (Set.eq_of_subset_of_ncard_le
    (fun x hx ↦ by rcases hx with rfl | rfl <;> assumption)
    (by rw [hF1, Set.ncard_pair hd112]) (Set.toFinite _)).symm
  have hF2_eq : F H₂ = {d₂₁} := (Set.eq_of_subset_of_ncard_le
    (fun x hx ↦ by rw [Set.mem_singleton_iff] at hx; exact hx ▸ hd₂₁)
    (by rw [hF2, Set.ncard_singleton]) (Set.toFinite _)).symm
  obtain ⟨heq_X, _, _⟩ := case3_partition (s := 2) (t := 2) hX.1 hno hc₀
  have hcstar_not : cstar ∉ X := fun hcX ↦ by
    rcases (heq_X ▸ hcX : cstar ∈ insert c₀ (X₁ ∪ X₂)) with h | h1 | h2
    · exact hU_ncol_P ⟨c₀.line, by
        have hU : U = c₀.point := congrArg GQChamber.point h
        rw [hU]; exact c₀.mem, c₀.mem⟩
    · exact hU_ncol_P h1.2.2
    · change cstar ∈ X₂ at h2; rw [hX2_split, hF1_eq, hF2_eq] at h2
      rcases h2 with (h | h) | h
      · exact hU_ne_11 (congrArg GQChamber.point h)
      · exact hU_ne_12 (congrArg GQChamber.point h)
      · exact hU_ne_21 (congrArg GQChamber.point h)
  have hnon_opp : ∀ d ∈ X, ¬ (gqOppGraph blocks).Adj cstar d := by
    intro d hd hadj
    rw [gqOppGraph_adj] at hadj
    rcases (heq_X ▸ hd : d ∈ insert c₀ (X₁ ∪ X₂)) with rfl | hd1 | hd2
    · exact Finset.disjoint_left.mp hadj.1 hH2h22 hH₂l
    · obtain ⟨gR, hRgR, hPgR⟩ := hd1.2.2
      have hgR_ne_l0 : gR ≠ c₀.line := fun h ↦
        hno d hd c₀ hc₀ (fun heq ↦ Finset.disjoint_left.mp hd1.2.1 d.mem (heq ▸ c₀.mem)) (h ▸ hRgR)
      have hgR_disj : Disjoint (blocks gR) (blocks h22) :=
        disjoint_of_meet_distinct_points (s := 2) (t := 2)
          hgR_ne_l0 hh22_ne_l0 c₀.mem hPgR hH₂l hH2h22 hH₂P.symm
      obtain ⟨m, ⟨hRm, hm_nd⟩, _⟩ := exists_unique_line_meeting_line (blocks := blocks)
        (s := 2) (t := 2) (fun h ↦ hadj.2 ⟨h22, hUh22, h⟩)
      obtain ⟨z, hzm, hzh22⟩ := Finset.not_disjoint_iff.mp hm_nd
      have hm_ne_gR : m ≠ gR := fun h ↦ Finset.disjoint_left.mp hgR_disj (h ▸ hzm) hzh22
      have hm_ne_g : m ≠ d.line := fun h ↦ Finset.disjoint_right.mp hadj.1 (h ▸ hzm) hzh22
      have hgR_ne_g : gR ≠ d.line := fun h ↦ Finset.disjoint_left.mp hd1.2.1 (h ▸ hPgR) c₀.mem
      have h3R : ({gR, d.line, m} : Finset L) = pointPencil blocks d.point :=
        Finset.eq_of_subset_of_card_le
          (fun k hk ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rw [mem_pointPencil]
            rcases hk with rfl | rfl | rfl <;> [exact hRgR; exact d.mem; exact hRm])
          (by rw [Finset.card_insert_of_notMem (by simp [hgR_ne_g, hm_ne_gR.symm]),
            Finset.card_insert_of_notMem (by simp [hm_ne_g.symm]), Finset.card_singleton,
            hQ.card_pointPencil d.point])
      have hex_disj : Disjoint (blocks d.line) (blocks d₁₁.line) ∨
          Disjoint (blocks d.line) (blocks d₁₂.line) := by
        by_contra hboth; push Not at hboth
        exact hd112 (hln d₁₁ hd₁₁.1.1 d₁₂ hd₁₂.1.1
          ((exists_unique_line_meeting_line (blocks := blocks) (s := 2) (t := 2)
            (Finset.disjoint_right.mp hd1.2.1 hH₁l)).unique
            ⟨hd₁₁.2, fun h ↦ hboth.1 h.symm⟩ ⟨hd₁₂.2, fun h ↦ hboth.2 h.symm⟩))
      have hfinish : ∀ di ∈ F H₁, Disjoint (blocks d.line) (blocks di.line) →
          Collinear blocks U di.point → False := fun di hdi hdisj hUdi ↦ by
        obtain ⟨k, hRk, hdi_k⟩ := collinear_of_disjoint_mem_indep hX.1 hd hdi.1.1 hdisj
        have hk_in : k ∈ ({gR, d.line, m} : Finset L) := h3R.symm ▸ (mem_pointPencil blocks).mpr hRk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk_in
        have hk_ne_gR : k ≠ gR := fun h ↦ hdi.1.2.2 ⟨gR, h ▸ hdi_k, hPgR⟩
        have hk_ne_g : k ≠ d.line := fun h ↦
          hno di hdi.1.1 d hd (fun heq ↦ Finset.disjoint_left.mp hdisj d.mem (heq ▸ di.mem))
            (h ▸ hdi_k)
        have hkm : k = m := (hk_in.resolve_left hk_ne_gR).resolve_left hk_ne_g
        have hdi_l : di.line ≠ c₀.line := fun h ↦ hdi.1.2.2 ⟨c₀.line, h ▸ di.mem, c₀.mem⟩
        have hdi_disj_h22 := disjoint_of_meet_distinct_points (s := 2) (t := 2)
          hdi_l hh22_ne_l0 hH₁l hdi.2 hH₂l hH2h22 hH12
        have hz_eq_U : z = U :=
          (exists_unique_collinear_on_line (blocks := blocks) (s := 2) (t := 2)
            (Finset.disjoint_left.mp hdi_disj_h22 di.mem)).unique
            ⟨hzh22, ⟨m, hkm ▸ hdi_k, hzm⟩⟩ ⟨hUh22, hUdi.symm⟩
        have hUm : U ∈ blocks m := hz_eq_U ▸ hzm
        exact hadj.2 ⟨m, hUm, hRm⟩
      rcases hex_disj with h1 | h2
      · exact hfinish d₁₁ hd₁₁ h1 hU_col11
      · exact hfinish d₁₂ hd₁₂ h2 hU_col12.symm
    · change d ∈ X₂ at hd2; rw [hX2_split, hF1_eq, hF2_eq] at hd2
      rcases hd2 with (rfl | rfl) | rfl
      · exact hadj.2 hU_col11
      · exact hadj.2 hU_col12.symm
      · exact Finset.disjoint_left.mp hadj.1 hH2h22 hd₂₁.2
  have hind : (gqOppGraph blocks).IsIndepSet (insert cstar X) := fun a ha b hb hne hadj ↦ by
    rcases Set.mem_insert_iff.mp ha with rfl | haX <;>
      rcases Set.mem_insert_iff.mp hb with rfl | hbX
    · exact hne rfl
    · exact hnon_opp b hbX hadj
    · exact hnon_opp a haX hadj.symm
    · exact hX.1 haX hbX hne hadj
  exact hcstar_not (hX.2 hind (Set.subset_insert _ _) (Set.mem_insert _ _))

/-- Case 3: for any two distinct chambers `a, b ∈ X`, `a.point ∉ blocks b.line`. -/
private lemma case3_no_incident_pair [hQ : IsGeneralizedQuadrangle blocks s t]
    (hs : 2 ≤ s) (ht : 2 ≤ t)
    {X : Set (GQChamber blocks)} (hX : Maximal (gqOppGraph blocks).IsIndepSet X)
    (hno : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → a.point ∉ blocks b.line) :
    (s = 2 ∧ t = 2 ∧ ∃ T : Finset P,
      IsThreeByThreeGrid blocks T ∧ X = gqGridChamberSet blocks T) ∨
    X.ncard ≤ max (1 + s + 2 * t) (1 + t + 2 * s) := by
  classical
  let _ : Finite P := IsGeneralizedQuadrangle.finite_points (blocks := blocks) (s := s) (t := t)
  let _ : Fintype P := Fintype.ofFinite P
  let _ : IsGeneralizedQuadrangle (pointPencil blocks) t s := PaperLib.IsGeneralizedQuadrangle.dual
  obtain ⟨c₀, hc₀⟩ := nonempty_of_maximal_isIndepSet (blocks := blocks) (s := s) (t := t) hX
  obtain ⟨heq, hnot, hdisj⟩ := case3_partition (s := s) (t := t) hX.1 hno hc₀
  let X₁ : Set (GQChamber blocks) :=
    {c ∈ X | Disjoint (blocks c.line) (blocks c₀.line) ∧ Collinear blocks c.point c₀.point}
  let X₂ : Set (GQChamber blocks) :=
    {c ∈ X | ¬ Disjoint (blocks c.line) (blocks c₀.line) ∧ ¬ Collinear blocks c.point c₀.point}
  have hsplit : X.ncard = 1 + X₁.ncard + X₂.ncard := by
    have h := congrArg Set.ncard heq
    rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _),
      Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)] at h
    dsimp only [X₁, X₂]; omega
  obtain ⟨hX2_base', hX2_ne'⟩ := case3_X2_bounds (blocks := blocks) (s := s) (t := t) hX.1 hno hc₀
  have hX2_base : X₂.ncard ≤ max (2 * t) s := hX2_base'
  have hX2_ne : X₁.Nonempty → X₂.ncard ≤ max (t + 1) (max 4 s) := hX2_ne'
  let e := gqOppGraphDualIso blocks
  have hX'_max := maximal_isIndepSet_image_of_iso e hX
  have hno' : ∀ a ∈ e '' X, ∀ b ∈ e '' X, a ≠ b → a.point ∉ pointPencil blocks b.line := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne hmem
    rw [gqOppGraphDualIso_point, gqOppGraphDualIso_line, mem_pointPencil] at hmem
    exact hno b hb a ha (fun h ↦ hne (congrArg e h.symm)) hmem
  obtain ⟨hX1_img, hX2_img⟩ := case3_dual_images (blocks := blocks) (X := X) (c₀ := c₀)
  obtain ⟨hX1_base', hX1_ne'⟩ :=
    case3_X2_bounds (blocks := pointPencil blocks) (s := t) (t := s) hX'_max.1 hno' ⟨c₀, hc₀, rfl⟩
  have hX1_base : X₁.ncard ≤ max (2 * s) t := by
    dsimp only [X₁]; rw [← Set.ncard_image_of_injective _ e.injective, hX1_img]; exact hX1_base'
  have hX1_ne : X₂.Nonempty → X₁.ncard ≤ max (s + 1) (max 4 t) := fun h2 ↦ by
    dsimp only [X₁]; rw [← Set.ncard_image_of_injective _ e.injective, hX1_img]
    exact hX1_ne' (hX2_img ▸ h2.image e)
  by_cases h1e : X₁ = ∅
  · right; have : X₁.ncard = 0 := by rw [h1e, Set.ncard_empty]
    omega
  · by_cases h2e : X₂ = ∅
    · right; have : X₂.ncard = 0 := by rw [h2e, Set.ncard_empty]
      omega
    · have hX1_bound := hX1_ne (Set.nonempty_iff_ne_empty.mpr h2e)
      have hX2_bound := hX2_ne (Set.nonempty_iff_ne_empty.mpr h1e)
      by_cases h22 : s = 2 ∧ t = 2
      · obtain ⟨rfl, rfl⟩ := h22
        by_cases hle7 : X.ncard ≤ 7
        · right; omega
        · by_cases h9 : X.ncard = 9
          · exact Or.inl ⟨rfl, rfl, case3_two_two_ncard_nine hX hno h9⟩
          · exfalso
            by_cases h43 : X₁.ncard = 4 ∧ X₂.ncard = 3
            · exact case3_two_two_not_four_three hX hno hc₀ h43.1 h43.2
            · have h34 : X₁.ncard = 3 ∧ X₂.ncard = 4 := by omega
              exact case3_two_two_not_four_three hX'_max hno' ⟨c₀, hc₀, rfl⟩
                (by rw [← hX2_img, Set.ncard_image_of_injective _ e.injective]; exact h34.2)
                (by rw [← hX1_img, Set.ncard_image_of_injective _ e.injective]; exact h34.1)
      · right; omega

/-- **Theorem 2.1**: Classification and Hilton-Milner bound for maximal independent sets in the
chamber opposition graph of a finite thick generalized quadrangle `GQ(s, t)` (`s, t ≥ 2`). -/
theorem theorem_2_1_gq_maximal [IsGeneralizedQuadrangle blocks s t]
    (hs : 2 ≤ s) (ht : 2 ≤ t)
    {X : Set (GQChamber blocks)} (hX : Maximal (gqOppGraph blocks).IsIndepSet X) :
    X.ncard ≤ (t + 1) * (s + 1) ∧
    (X.ncard = (t + 1) * (s + 1) →
      (∃ p : P, X = gqPointStar blocks p) ∨
      (∃ l : L, X = gqLineStar blocks l) ∨
      (s = 2 ∧ t = 2 ∧ ∃ T : Finset P,
        IsThreeByThreeGrid blocks T ∧ X = gqGridChamberSet blocks T)) ∧
    (X.ncard ≠ (t + 1) * (s + 1) →
      X.ncard ≤ max (1 + s + 2 * t) (1 + t + 2 * s)) := by
  have hclass : (∃ p : P, X = gqPointStar blocks p) ∨ (∃ l : L, X = gqLineStar blocks l) ∨
      (s = 2 ∧ t = 2 ∧ ∃ T : Finset P, IsThreeByThreeGrid blocks T ∧
        X = gqGridChamberSet blocks T) ∨ X.ncard ≤ max (1 + s + 2 * t) (1 + t + 2 * s) := by
    by_cases hln_rep : ∃ c₁ ∈ X, ∃ c₂ ∈ X, c₁.line = c₂.line ∧ c₁ ≠ c₂
    · obtain ⟨c₁, hc₁, c₂, hc₂, hl, hne⟩ := hln_rep
      rcases case1_repeated_line (blocks := blocks) (s := s) (t := t) ht hX hc₁ hc₂ rfl hl.symm hne
        with hp | hline | hbd
      · exact Or.inl hp
      · exact Or.inr (Or.inl hline)
      · exact Or.inr (Or.inr (Or.inr hbd))
    · by_cases hpt_rep : ∃ c₁ ∈ X, ∃ c₂ ∈ X, c₁.point = c₂.point ∧ c₁ ≠ c₂
      · let _ : Finite P :=
          IsGeneralizedQuadrangle.finite_points (blocks := blocks) (s := s) (t := t)
        let _ : Fintype P := Fintype.ofFinite P
        let _ : IsGeneralizedQuadrangle (pointPencil blocks) t s :=
          PaperLib.IsGeneralizedQuadrangle.dual
        let e := gqOppGraphDualIso blocks
        obtain ⟨c₁, hc₁, c₂, hc₂, hp, hne⟩ := hpt_rep
        have hle2 : (e c₂).line = (e c₁).line := by
          simp only [e, gqOppGraphDualIso_line]; exact hp.symm
        rcases case1_repeated_line (blocks := pointPencil blocks) (s := t) (t := s) hs
            (maximal_isIndepSet_image_of_iso e hX) ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩ rfl hle2
            (fun h ↦ hne (e.injective h)) with ⟨l, hl⟩ | ⟨p, hp'⟩ | hbd
        · exact Or.inr (Or.inl ⟨l, e.injective.image_injective
            (by rwa [gqOppGraphDualIso_image_gqLineStar])⟩)
        · exact Or.inl ⟨p, e.injective.image_injective
            (by rwa [gqOppGraphDualIso_image_gqPointStar])⟩
        · rw [Set.ncard_image_of_injective _ e.injective] at hbd
          exact Or.inr (Or.inr (Or.inr (by omega)))
      · have hln : ∀ a ∈ X, ∀ b ∈ X, a.line = b.line → a = b := fun a ha b hb hl ↦
          by_contra fun hne ↦ hln_rep ⟨a, ha, b, hb, hl, hne⟩
        have hpt : ∀ a ∈ X, ∀ b ∈ X, a.point = b.point → a = b := fun a ha b hb hp ↦
          by_contra fun hne ↦ hpt_rep ⟨a, ha, b, hb, hp, hne⟩
        by_cases hinc : ∃ c₁ ∈ X, ∃ c₂ ∈ X, c₁ ≠ c₂ ∧ c₁.point ∈ blocks c₂.line
        · obtain ⟨c₁, hc₁, c₂, hc₂, hne, hmem⟩ := hinc
          have hbd := case2_incident_pair (blocks := blocks) (s := s) (t := t)
            hs hX hpt hln hc₁ hc₂ hne hmem
          exact Or.inr (Or.inr (Or.inr (by omega)))
        · rcases case3_no_incident_pair (blocks := blocks) (s := s) (t := t) hs ht hX
              (fun a ha b hb hne hmem ↦ hinc ⟨a, ha, b, hb, hne, hmem⟩) with hgrid | hbd
          · exact Or.inr (Or.inr (Or.inl hgrid))
          · exact Or.inr (Or.inr (Or.inr hbd))
  have hlt : max (1 + s + 2 * t) (1 + t + 2 * s) < (t + 1) * (s + 1) :=
    max_lt (by nlinarith) (by nlinarith)
  rcases hclass with ⟨p, rfl⟩ | ⟨l, rfl⟩ | ⟨rfl, rfl, T, hT, rfl⟩ | hbd
  · have hc : (gqPointStar blocks p).ncard = (t + 1) * (s + 1) := by
      rw [ncard_gqPointStar (blocks := blocks) (s := s) (t := t) p, Nat.mul_comm]
    exact ⟨hc.le, fun _ ↦ Or.inl ⟨p, rfl⟩, fun hne ↦ (hne hc).elim⟩
  · have hc : (gqLineStar blocks l).ncard = (t + 1) * (s + 1) := by
      rw [ncard_gqLineStar (blocks := blocks) (s := s) (t := t) l, Nat.mul_comm]
    exact ⟨hc.le, fun _ ↦ Or.inr (Or.inl ⟨l, rfl⟩), fun hne ↦ (hne hc).elim⟩
  · have hc : (gqGridChamberSet blocks T).ncard = (2 + 1) * (2 + 1) := ncard_gqGridChamberSet hT
    exact ⟨hc.le, fun _ ↦ Or.inr (Or.inr ⟨rfl, rfl, T, hT, rfl⟩), fun hne ↦ (hne hc).elim⟩
  · exact ⟨hbd.trans hlt.le, fun heq ↦ by omega, fun _ ↦ hbd⟩

end Theorem21Proof
end Papers.arxiv_2102_06688
