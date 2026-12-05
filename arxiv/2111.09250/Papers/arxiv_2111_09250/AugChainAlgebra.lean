module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09250.RibbonShapeBridge

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Augmented Ribbon Composition, Chain Expansion, and Excess Accounting

Algebraic foundation for `lem:intersection-terms` (`psdness.tex` §6.8):

- `AugRibbon.transpose`, `AugRibbon.comp`, `AugRibbon.subMatrix_transpose`,
  `AugRibbon.subMatrix_mul`.
- `sparseAugChainMat_mul_pi` and `sparseAugDecompF_mul_pi`: two-sided `π`-invariance.
- `chainCondWeight`, `augChainRibbon`, `augChainOfSk`, `sparseAugChainMat_eq_sum_augChain`,
  `chainCondWeight_mapPerm`, `augChainOfSk_mapPerm`.
- `chainPairVertSum`, `chainPairBdSum`, `validMidIntChainSk_bd_mono`, `chainVertexExcessSum`,
  `chainVertexExcessSum_eq`, `chainVertexExcessSum_ge_half_depth`,
  and `chainRibbon_card_V_le_three_mul`.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Augmented Ribbon Composition and Transpose -/

namespace AugRibbon

/-- Transpose of an augmented ribbon (swapping left boundary `A` and right boundary `B`). -/
@[expose, simps]
def transpose {n : ℕ} (R : AugRibbon n) : AugRibbon n where
  V := R.V
  A := R.B
  B := R.A
  E := R.E
  F_miss := R.F_miss
  Q_quasi := R.Q_quasi
  hA := R.hB
  hB := R.hA
  hE := R.hE
  hF := R.hF
  hQ := R.hQ

/-- Composition of two composable augmented ribbons (`R₁.B = R₂.A`). -/
@[expose]
def comp {n : ℕ} (R₁ R₂ : AugRibbon n) (_h : R₁.B = R₂.A) : AugRibbon n where
  V := R₁.V ∪ R₂.V
  A := R₁.A
  B := R₂.B
  E := R₁.E + R₂.E
  F_miss := R₁.F_miss ∪ R₂.F_miss
  Q_quasi := R₁.Q_quasi + R₂.Q_quasi
  hA := R₁.hA.trans Finset.subset_union_left
  hB := R₂.hB.trans Finset.subset_union_right
  hE := fun e he v hv ↦ by
    rcases Multiset.mem_add.mp he with h1 | h2
    · exact Finset.mem_union_left _ (R₁.hE e h1 v hv)
    · exact Finset.mem_union_right _ (R₂.hE e h2 v hv)
  hF := fun e he v hv ↦ by
    rcases Finset.mem_union.mp he with h1 | h2
    · exact Finset.mem_union_left _ (R₁.hF e h1 v hv)
    · exact Finset.mem_union_right _ (R₂.hF e h2 v hv)
  hQ := fun S hS e he v hv ↦ by
    rcases Multiset.mem_add.mp hS with h1 | h2
    · exact Finset.mem_union_left _ (R₁.hQ S h1 e he v hv)
    · exact Finset.mem_union_right _ (R₂.hQ S h2 e he v hv)

/-- `(R.subMatrix d p ω)ᵀ = R.transpose.subMatrix d p ω`. -/
theorem subMatrix_transpose {n : ℕ} (d : ℕ) (p : ℝ) (R : AugRibbon n)
    (ω : NonDiagEdge n → Bool) :
    (R.subMatrix d p ω)ᵀ = R.transpose.subMatrix d p ω := by
  ext I J
  change (if J.1 = R.A ∧ I.1 = R.B then
      pBiasedCharMultiset p R.E ω * indSetIndicator R.F_miss ω *
        (R.Q_quasi.map fun S ↦ quasiIndicator p S ω).prod else 0) =
    (if I.1 = R.B ∧ J.1 = R.A then
      pBiasedCharMultiset p R.E ω * indSetIndicator R.F_miss ω *
        (R.Q_quasi.map fun S ↦ quasiIndicator p S ω).prod else 0)
  by_cases h : J.1 = R.A ∧ I.1 = R.B
  · simp [h]
  · have h' : ¬(I.1 = R.B ∧ J.1 = R.A) := fun ⟨h1, h2⟩ ↦ h ⟨h2, h1⟩
    simp [h, h']

/-- Matrix multiplication of composable augmented ribbons (`R₁.B = R₂.A`, `|R₁.B| ≤ d`). -/
theorem subMatrix_mul {n : ℕ} (d : ℕ) (p : ℝ) (R₁ R₂ : AugRibbon n) (h : R₁.B = R₂.A)
    (hBd : R₁.B.card ≤ d) (ω : NonDiagEdge n → Bool) :
    R₁.subMatrix d p ω * R₂.subMatrix d p ω = (R₁.comp R₂ h).subMatrix d p ω := by
  ext I J
  simp only [Matrix.mul_apply, AugRibbon.subMatrix_apply, comp]
  let K₀ : SubsetsLe n d := ⟨R₁.B, hBd⟩
  rw [Finset.sum_eq_single K₀]
  · simp only [K₀, h, and_true, true_and]
    by_cases hI : I.1 = R₁.A <;> by_cases hJ : J.1 = R₂.B
    · simp only [hI, hJ, and_self, ↓reduceIte, pBiasedCharMultiset_add, ← indSetIndicator_union,
        Multiset.map_add, Multiset.prod_add]
      ring
    · simp [hI, hJ]
    · simp [hI, hJ]
    · simp [hI, hJ]
  · intro K _ hne
    have hK : K.1 ≠ R₁.B := fun hEq ↦ hne (Subtype.ext hEq)
    simp [hK]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- `transpose` commutes with `mapPerm`. -/
theorem transpose_mapPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : AugRibbon n) :
    (R.transpose).mapPerm σ = (R.mapPerm σ).transpose :=
  rfl

/-- `comp` commutes with `mapPerm`. -/
theorem comp_mapPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (R₁ R₂ : AugRibbon n) (h : R₁.B = R₂.A) :
    (R₁.comp R₂ h).mapPerm σ =
      (R₁.mapPerm σ).comp (R₂.mapPerm σ) (by simp [mapPerm, h]) := by
  apply AugRibbon.ext <;>
    simp [comp, Finset.map_union, Multiset.map_add]

/-- `transpose` preserves `IsPermissible`. -/
theorem isPermissible_transpose {n : ℕ} {R : AugRibbon n} (h : R.IsPermissible) :
    R.transpose.IsPermissible := by
  have hG : R.transpose.toRibbon.simpleGraph = R.toRibbon.simpleGraph := by
    ext x y; simp [Ribbon.simpleGraph_adj, AugRibbon.transpose]
  refine ⟨fun v hv ↦ ?_, h.2.2.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩
  obtain ⟨u, hu, hr⟩ := h.1 v hv
  exact ⟨u, Finset.union_comm R.A R.B ▸ hu, hG ▸ hr⟩

/-- `transpose` preserves `IsSparse`. -/
theorem isSparse_transpose {n C' : ℕ} {R : AugRibbon n} :
    R.transpose.IsSparse C' ↔ R.IsSparse C' := by
  have hnab : R.transpose.nonABVerts = R.nonABVerts := by
    simp [AugRibbon.nonABVerts_eq, AugRibbon.transpose, Finset.inter_comm]
  have hnabE : R.transpose.nonABEdges = R.nonABEdges := by
    simp only [AugRibbon.nonABEdges_eq]
    rw [hnab]
    rfl
  simp only [AugRibbon.isSparse_iff, hnab, hnabE]

end AugRibbon

/-- `ofRibbon (augLeftOfMid L₀).transpose` is a permissible shape with `disconnComps = ∅`. -/
theorem ofRibbon_isPermissibleShape_of_left_transpose {n d D_V : ℕ} {L₀ : Ribbon n}
    (hL₀ : L₀ ∈ validLeftMidSkeletons n d D_V) :
    (AugShape.ofRibbon (augLeftOfMid L₀).transpose).IsPermissibleShape d ∧
    (AugShape.ofRibbon (augLeftOfMid L₀).transpose).disconnComps = ∅ := by
  classical
  have hL := ofRibbon_isPermissibleShape_of_left hL₀
  set R := augLeftOfMid L₀
  set α := AugShape.ofRibbon R
  set β := AugShape.ofRibbon R.transpose
  have hVeq : R.transpose.V = R.V := rfl
  have hemb_eq : ∀ i : Fin β.v, ∃ j : Fin α.v, ofRibbonEmbed R j = ofRibbonEmbed R.transpose i := by
    intro i
    have hm : ofRibbonEmbed R.transpose i ∈ R.V :=
      hVeq ▸ (ofRibbon_map_univ R.transpose ▸ Finset.mem_map_of_mem _ (Finset.mem_univ i))
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp ((ofRibbon_map_univ R).symm ▸ hm)
    exact ⟨j, hj⟩
  let f : Fin β.v → Fin α.v := fun i ↦ Classical.choose (hemb_eq i)
  have hf : ∀ i, ofRibbonEmbed R (f i) = ofRibbonEmbed R.transpose i := fun i ↦
    Classical.choose_spec (hemb_eq i)
  have hfinj : Function.Injective f := fun i₁ i₂ h ↦
    (ofRibbonEmbed R.transpose).injective (by rw [← hf i₁, ← hf i₂, h])
  have hfsurj : Function.Surjective f := fun j ↦ by
    have hm : ofRibbonEmbed R j ∈ R.transpose.V :=
      hVeq.symm ▸ (ofRibbon_map_univ R ▸ Finset.mem_map_of_mem _ (Finset.mem_univ j))
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp ((ofRibbon_map_univ R.transpose).symm ▸ hm)
    exact ⟨i, (ofRibbonEmbed R).injective ((hf i).trans hi)⟩
  let g : Fin β.v ≃ Fin α.v := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
  have hcomp : g.toEmbedding.trans (ofRibbonEmbed R) = ofRibbonEmbed R.transpose :=
    Function.Embedding.ext hf
  have hU_g : β.U.map g.toEmbedding = α.V := by
    apply Finset.map_injective (ofRibbonEmbed R)
    rw [Finset.map_map, hcomp, (ofRibbon_map_fields R.transpose).2.1,
      (ofRibbon_map_fields R).2.2.1]; rfl
  have hV_g : β.V.map g.toEmbedding = α.U := by
    apply Finset.map_injective (ofRibbonEmbed R)
    rw [Finset.map_map, hcomp, (ofRibbon_map_fields R.transpose).2.2.1,
      (ofRibbon_map_fields R).2.1]; rfl
  have hE_g : β.E.map (mapNonDiagEdge g.toEmbedding) = α.E := by
    have hinj := Multiset.map_injective (mapNonDiagEdge_injective (ofRibbonEmbed R))
    apply hinj
    rw [Multiset.map_map]
    have hfn : mapNonDiagEdge (ofRibbonEmbed R) ∘ mapNonDiagEdge g.toEmbedding =
        mapNonDiagEdge (ofRibbonEmbed R.transpose) := by
      funext e; rw [Function.comp_apply, ← mapNonDiagEdge_trans, hcomp]
    rw [hfn, (ofRibbon_map_fields R.transpose).2.2.2.1, (ofRibbon_map_fields R).2.2.2.1]; rfl
  have hF_g : β.F_miss.map (mapNonDiagEdgeEmb g.toEmbedding) = α.F_miss := by
    apply Finset.map_injective (mapNonDiagEdgeEmb (ofRibbonEmbed R))
    rw [Finset.map_map, mapNonDiagEdgeEmb_trans, hcomp,
      (ofRibbon_map_fields R.transpose).2.2.2.2.1, (ofRibbon_map_fields R).2.2.2.2.1]; rfl
  have hQ_g : β.Q_quasi = 0 := by
    have h1 := (ofRibbon_map_fields R.transpose).2.2.2.2.2
    have h0 : R.transpose.Q_quasi = 0 := rfl
    rw [h0] at h1
    exact Multiset.map_eq_zero.mp h1
  -- Transport `α.transpose` (which is isomorphic to `β` via `g`)!
  have hUV_g : (β.U ∩ β.V).map g.toEmbedding = α.U ∩ α.V := by
    ext y; simp only [Finset.mem_map, Finset.mem_inter, Equiv.coe_toEmbedding]
    rw [← hU_g, ← hV_g]; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨x, h2, rfl⟩, ⟨x, h1, rfl⟩⟩
    · rintro ⟨⟨x1, h1, hEq1⟩, ⟨x2, h2, hEq2⟩⟩
      exact ⟨x1, ⟨g.injective (hEq1.trans hEq2.symm) ▸ h2, h1⟩, hEq1⟩
  have hnab_g : β.nonABVerts.map g.toEmbedding = α.nonABVerts := by
    ext y; simp only [AugShape.nonABVerts_eq, Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Equiv.coe_toEmbedding]
    rw [← hUV_g]; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩ ⟨x', hx', hEq⟩; exact hx (g.injective hEq ▸ hx')
    · intro hy; exact ⟨g.symm y, fun h ↦ hy ⟨_, h, g.apply_symm_apply y⟩, g.apply_symm_apply y⟩
  have hsupp_g : β.edgeSupport.map (mapNonDiagEdgeEmb g.toEmbedding) = α.edgeSupport := by
    ext e; simp only [AugShape.edgeSupport_eq, Finset.mem_map, Multiset.mem_toFinset, ← hE_g,
      Multiset.mem_map]; rfl
  have hmap_ei : ∀ S : Finset (Fin β.v),
      (edgesInside S).map (mapNonDiagEdgeEmb g.toEmbedding) =
        edgesInside (S.map g.toEmbedding) := by
    intro S; ext ed; simp only [Finset.mem_map, mem_edgesInside]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩ y hy
      obtain ⟨x, hx, rfl⟩ := (mem_mapNonDiagEdge_iff g.toEmbedding e₀ y).mp hy
      exact ⟨x, he₀ x hx, rfl⟩
    · intro hed
      have hg_inv : g.symm.toEmbedding.trans g.toEmbedding = Function.Embedding.refl _ := by
        ext x; simp
      let e₀ := mapNonDiagEdge g.symm.toEmbedding ed
      have he₀ : mapNonDiagEdge g.toEmbedding e₀ = ed := by
        simp only [e₀, ← mapNonDiagEdge_trans, hg_inv, mapNonDiagEdge_refl]
      refine ⟨e₀, fun x hx ↦ ?_, he₀⟩
      obtain ⟨y, hy, rfl⟩ := (mem_mapNonDiagEdge_iff g.symm.toEmbedding ed x).mp hx
      obtain ⟨x', hx', hEq⟩ := hed y hy
      exact (show g.symm y = x' by rw [← hEq]; simp).symm ▸ hx'
  have hmap_cr : ∀ S T : Finset (Fin β.v),
      (crossEdges S T).map (mapNonDiagEdgeEmb g.toEmbedding) =
        crossEdges (S.map g.toEmbedding) (T.map g.toEmbedding) := by
    intro S T; ext ed; simp only [Finset.mem_map, mem_crossEdges]
    constructor
    · rintro ⟨e₀, ⟨⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩, rfl⟩
      exact ⟨⟨g a, ⟨a, ha, rfl⟩, (mem_mapNonDiagEdge_iff g.toEmbedding e₀ (g a)).mpr ⟨a, hae, rfl⟩⟩,
        ⟨g b, ⟨b, hb, rfl⟩, (mem_mapNonDiagEdge_iff g.toEmbedding e₀ (g b)).mpr ⟨b, hbe, rfl⟩⟩⟩
    · rintro ⟨⟨a', ⟨a, ha, rfl⟩, hae⟩, ⟨b', ⟨b, hb, rfl⟩, hbe⟩⟩
      have hg_inv : g.symm.toEmbedding.trans g.toEmbedding = Function.Embedding.refl _ := by
        ext x; simp
      let e₀ := mapNonDiagEdge g.symm.toEmbedding ed
      have he₀ : mapNonDiagEdge g.toEmbedding e₀ = ed := by
        simp only [e₀, ← mapNonDiagEdge_trans, hg_inv, mapNonDiagEdge_refl]
      refine ⟨e₀, ⟨⟨a, ha, ?_⟩, ⟨b, hb, ?_⟩⟩, he₀⟩
      · exact (mem_mapNonDiagEdge_iff g.symm.toEmbedding ed a).mpr ⟨g a, hae, by simp⟩
      · exact (mem_mapNonDiagEdge_iff g.symm.toEmbedding ed b).mpr ⟨g b, hbe, by simp⟩
  have hnabE_g : β.nonABEdges.map (mapNonDiagEdgeEmb g.toEmbedding) = α.nonABEdges := by
    simp only [AugShape.nonABEdges_eq]; rw [← hsupp_g, ← hnab_g, ← hmap_ei]
    ext ed; simp only [Finset.mem_map, Finset.mem_inter]
    constructor
    · rintro ⟨e₀, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨e₀, h1, rfl⟩, ⟨e₀, h2, rfl⟩⟩
    · rintro ⟨⟨e₁, h1, hEq1⟩, ⟨e₂, h2, hEq2⟩⟩
      exact ⟨e₁, ⟨h1, (mapNonDiagEdgeEmb g.toEmbedding).injective (hEq1.trans hEq2.symm) ▸ h2⟩,
        hEq1⟩
  have hreach_g : ∀ x y : Fin β.v,
      α.nonABGraph.Reachable (g x) (g y) ↔ β.nonABGraph.Reachable x y := fun x y ↦ by
    have hadj : ∀ a b : Fin β.v, α.nonABGraph.Adj (g a) (g b) ↔ β.nonABGraph.Adj a b := by
      intro a b; simp only [AugShape.nonABGraph_adj, ← hnabE_g, Finset.mem_map]
      constructor
      · rintro ⟨hne, e₀, he₀, hEq⟩
        refine ⟨fun h ↦ hne (congrArg g h), ?_⟩
        have h1 := mapNonDiagEdge_mk g.toEmbedding (fun h ↦ hne (congrArg g h))
        exact (mapNonDiagEdge_injective g.toEmbedding (hEq.trans h1.symm)) ▸ he₀
      · rintro ⟨hne, he⟩
        exact ⟨fun h ↦ hne (g.injective h), ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩, he,
          mapNonDiagEdge_mk g.toEmbedding hne⟩
    let isoG : β.nonABGraph ≃g α.nonABGraph :=
      { toEquiv := g, map_rel_iff' := by intro a b; exact hadj a b }
    exact ⟨fun hr ↦ by have := hr.map isoG.symm.toHom; simpa [isoG] using this,
      fun hr ↦ hr.map isoG.toHom⟩
  have hconn_g : β.connFromOuter.map g.toEmbedding = α.connFromOuter := by
    have houter : ((β.U ∪ β.V) \ (β.U ∩ β.V)).map g.toEmbedding = (α.U ∪ α.V) \ (α.U ∩ α.V) := by
      rw [← hUV_g, ← hV_g, ← hU_g, Finset.union_comm (β.V.map g.toEmbedding)]
      ext y; simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_union, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, ⟨hx1 | hx2, hx3⟩, rfl⟩
        · exact ⟨Or.inl ⟨x, hx1, rfl⟩, fun ⟨x', hx', hEq⟩ ↦ hx3 (g.injective hEq ▸ hx')⟩
        · exact ⟨Or.inr ⟨x, hx2, rfl⟩, fun ⟨x', hx', hEq⟩ ↦ hx3 (g.injective hEq ▸ hx')⟩
      · rintro ⟨⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩, hnot⟩
        · exact ⟨x, ⟨Or.inl hx, fun h ↦ hnot ⟨x, h, rfl⟩⟩, rfl⟩
        · exact ⟨x, ⟨Or.inr hx, fun h ↦ hnot ⟨x, h, rfl⟩⟩, rfl⟩
    ext y; simp only [AugShape.connFromOuter_eq, Finset.mem_map, Finset.mem_filter,
      Equiv.coe_toEmbedding]
    rw [← hnab_g, ← houter]; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, ⟨hx, u, hu, hr⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, g u, ⟨u, hu, rfl⟩, (hreach_g u x).mpr hr⟩
    · rintro ⟨⟨x, hx, rfl⟩, _, ⟨u, hu, rfl⟩, hr⟩
      exact ⟨x, ⟨hx, u, hu, (hreach_g u x).mp hr⟩, rfl⟩
  have hdisc_α : α.disconnComps = ∅ := by
    have h0 : α.Q_quasi = 0 := Multiset.map_eq_zero.mp (by
      have := (ofRibbon_map_fields R).2.2.2.2.2
      have hRQ : R.Q_quasi = 0 := rfl
      rwa [hRQ] at this)
    have hq := hL.2.2.2.2.2.2
    rw [h0] at hq
    exact Finset.val_eq_zero.mp (Multiset.map_eq_zero.mp hq.symm)
  have hdisc_β : β.disconnComps = ∅ := by
    have hdv_α : α.disconnVerts = ∅ := by
      ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
      obtain ⟨K, hK, _⟩ := α.disconnComps_props.2.2 x hx
      rw [hdisc_α] at hK; exact Finset.notMem_empty _ hK
    have hdv_β : β.disconnVerts = ∅ := by
      ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
      have h1 : g x ∈ α.disconnVerts := by
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hx
        refine Finset.mem_sdiff.mpr ⟨hnab_g ▸ Finset.mem_map_of_mem _ h1, fun hc ↦ h2 ?_⟩
        rw [← hconn_g] at hc
        obtain ⟨x', hx', hEq⟩ := Finset.mem_map.mp hc
        exact (g.injective hEq) ▸ hx'
      rw [hdv_α] at h1; exact Finset.notMem_empty _ h1
    simp [AugShape.disconnComps_eq, hdv_β]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hdisc_β⟩
  · have hnd := hL.1; rw [← hE_g] at hnd; exact (Multiset.nodup_map_iff_of_injective
      (mapNonDiagEdge_injective g.toEmbedding)).mp hnd
  · rw [← Finset.card_map g.toEmbedding, hU_g]; exact hL.2.2.1
  · rw [← Finset.card_map g.toEmbedding, hV_g]; exact hL.2.1
  · intro e he
    have hmap_e : mapNonDiagEdgeEmb g.toEmbedding e ∈ α.edgeSupport \ α.nonABEdges := by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp he
      refine Finset.mem_sdiff.mpr ⟨hsupp_g ▸ Finset.mem_map_of_mem _ h1, fun hm ↦ h2 ?_⟩
      rw [← hnabE_g] at hm
      obtain ⟨e', he', hEq⟩ := Finset.mem_map.mp hm
      exact ((mapNonDiagEdgeEmb g.toEmbedding).injective hEq) ▸ he'
    obtain ⟨K, hK, _⟩ := hL.2.2.2.1 _ hmap_e
    rw [hdisc_α] at hK; exact (Finset.notMem_empty _ hK).elim
  · intro K hK; rw [hdisc_β] at hK; exact (Finset.notMem_empty _ hK).elim
  · apply Finset.map_injective (mapNonDiagEdgeEmb g.toEmbedding)
    rw [hF_g, hL.2.2.2.2.2.1, Finset.map_union, Finset.map_union, hmap_ei, hmap_ei, hmap_cr,
      hU_g, hV_g, hUV_g, hconn_g, Finset.union_comm (edgesInside α.V)]
  · rw [hQ_g, hdisc_β]; simp

/-! ### Projection Invariance & Chain-to-Tuple Expansion -/

/-- `sparseAugChainMat` is invariant under left and right multiplication by `π`. -/
theorem sparseAugChainMat_mul_pi {n d D_V C : ℕ} (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    ∀ (ps : List (Ribbon n × Ribbon n)) (T₀ : Ribbon n),
      T₀.IsMidSkeleton →
      (∀ q ∈ ps, q.1.IsLeft ∧ q.1.IsMidSkeleton ∧ q.2.IsLeft ∧ q.2.IsMidSkeleton) →
      indepProjMatrix n d ω * sparseAugChainMat n d D_V C k p ω ps T₀ =
        sparseAugChainMat n d D_V C k p ω ps T₀ ∧
      sparseAugChainMat n d D_V C k p ω ps T₀ * indepProjMatrix n d ω =
        sparseAugChainMat n d D_V C k p ω ps T₀
  | [], T₀, hT₀sk, _ => by
      classical
      simp only [sparseAugChainMat]
      constructor
      · rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun U hU ↦ ?_
        have hperm := mem_permMiddleOfMidSet_isPermissible hT₀sk (Finset.mem_filter.mp hU).1
        rw [Matrix.mul_smul, (AugRibbon.permissible_has_pi p hperm ω).1]
      · rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun U hU ↦ ?_
        have hperm := mem_permMiddleOfMidSet_isPermissible hT₀sk (Finset.mem_filter.mp hU).1
        rw [Matrix.smul_mul, (AugRibbon.permissible_has_pi p hperm ω).2]
  | (G₀, G'₀) :: rest₀, T₀, _, hps => by
      obtain ⟨hG₀L, hG₀sk, hG'₀L, hG'₀sk⟩ := hps (G₀, G'₀) (List.mem_cons_self ..)
      have hG₀p := augLeftOfMid_isPermissible hG₀L hG₀sk
      have hG'₀p := augLeftOfMid_isPermissible hG'₀L hG'₀sk
      simp only [sparseAugChainMat_cons]
      constructor
      · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_smul,
          (AugRibbon.permissible_has_pi p hG₀p ω).1]
      · have hR : (augLeftOfMid G'₀).transpose.subMatrix d p ω * indepProjMatrix n d ω =
            (augLeftOfMid G'₀).transpose.subMatrix d p ω :=
          (AugRibbon.permissible_has_pi (d := d) p (AugRibbon.isPermissible_transpose hG'₀p) ω).2
        rw [Matrix.mul_assoc]
        congr 1
        rw [Matrix.transpose_smul, AugRibbon.subMatrix_transpose, Matrix.smul_mul, hR]

/-- `sparseAugDecompF` is invariant under left and right multiplication by `π`. -/
theorem sparseAugDecompF_mul_pi (n d D_V C j : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    indepProjMatrix n d ω * sparseAugDecompF n d D_V C j k p ω =
      sparseAugDecompF n d D_V C j k p ω ∧
    sparseAugDecompF n d D_V C j k p ω * indepProjMatrix n d ω =
      sparseAugDecompF n d D_V C j k p ω := by
  classical
  simp only [sparseAugDecompF_eq_sum]
  constructor
  · rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun c₀ hc₀ ↦ ?_
    have hp := isValidMidIntChainSk_pieces (mem_validMidIntChainsSk.mp (Finset.mem_filter.mp hc₀).1)
    exact (sparseAugChainMat_mul_pi k p ω c₀.1 c₀.2 hp.1 hp.2).1
  · rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun c₀ hc₀ ↦ ?_
    have hp := isValidMidIntChainSk_pieces (mem_validMidIntChainsSk.mp (Finset.mem_filter.mp hc₀).1)
    exact (sparseAugChainMat_mul_pi k p ω c₀.1 c₀.2 hp.1 hp.2).2

/-- Product of conditioned weights along a middle-intersection skeleton chain `(ps, T₀)` and middle
augmented ribbon `U`. -/
@[expose]
noncomputable def chainCondWeight (n d D_V C : ℕ) (k p : ℝ) :
    List (Ribbon n × Ribbon n) → Ribbon n → AugRibbon n → ℝ
  | [], _, U => middleCondWeight n d D_V C k p U
  | (G₀, G'₀) :: rest₀, T₀, U =>
      let Tk := chainRibbon rest₀ T₀
      midIntCondWeight n d D_V C (leftIntersectVerts G₀ Tk G'₀) k p (augLeftOfMid G₀) *
        chainCondWeight n d D_V C k p rest₀ T₀ U *
        midIntCondWeight n d D_V C (rightIntersectVerts G₀ Tk G'₀) k p (augLeftOfMid G'₀)

/-- Empty-chain equation for `chainCondWeight`. -/
@[simp] theorem chainCondWeight_nil (n d D_V C : ℕ) (k p : ℝ) (T₀ : Ribbon n) (U : AugRibbon n) :
    chainCondWeight n d D_V C k p [] T₀ U = middleCondWeight n d D_V C k p U := rfl

/-- Step equation for `chainCondWeight`. -/
@[simp] theorem chainCondWeight_cons (n d D_V C : ℕ) (k p : ℝ)
    (G₀ G'₀ : Ribbon n) (rest₀ : List (Ribbon n × Ribbon n)) (T₀ : Ribbon n) (U : AugRibbon n) :
    chainCondWeight n d D_V C k p ((G₀, G'₀) :: rest₀) T₀ U =
      midIntCondWeight n d D_V C (leftIntersectVerts G₀ (chainRibbon rest₀ T₀) G'₀) k p
          (augLeftOfMid G₀) *
        chainCondWeight n d D_V C k p rest₀ T₀ U *
        midIntCondWeight n d D_V C (rightIntersectVerts G₀ (chainRibbon rest₀ T₀) G'₀) k p
          (augLeftOfMid G'₀) := rfl

/-- Composed augmented ribbon `G_j ∘ ⋯ ∘ G_1 ∘ U ∘ G'_1ᵀ ∘ ⋯ ∘ G'_jᵀ`. -/
@[expose]
def augChainRibbon {n : ℕ} : List (AugRibbon n × AugRibbon n) → AugRibbon n → AugRibbon n
  | [], U => U
  | (G, G') :: rest, U =>
      let T := augChainRibbon rest U
      { V := G.V ∪ T.V ∪ G'.V
        A := G.A
        B := G'.A
        E := G.E + T.E + G'.E
        F_miss := G.F_miss ∪ T.F_miss ∪ G'.F_miss
        Q_quasi := G.Q_quasi + T.Q_quasi + G'.Q_quasi
        hA := G.hA.trans (Finset.subset_union_left.trans Finset.subset_union_left)
        hB := G'.hA.trans Finset.subset_union_right
        hE := fun e he v hv ↦ by
          rcases Multiset.mem_add.mp he with h12 | h3
          · rcases Multiset.mem_add.mp h12 with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (G.hE e h1 v hv))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (T.hE e h2 v hv))
          · exact Finset.mem_union_right _ (G'.hE e h3 v hv)
        hF := fun e he v hv ↦ by
          rcases Finset.mem_union.mp he with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (G.hF e h1 v hv))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (T.hF e h2 v hv))
          · exact Finset.mem_union_right _ (G'.hF e h3 v hv)
        hQ := fun S hS e he v hv ↦ by
          rcases Multiset.mem_add.mp hS with h12 | h3
          · rcases Multiset.mem_add.mp h12 with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (G.hQ S h1 e he v hv))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (T.hQ S h2 e he v hv))
          · exact Finset.mem_union_right _ (G'.hQ S h3 e he v hv) }

/-- Composed augmented ribbon from a mid-skeleton pair list `ps` and middle `U`. -/
@[expose]
def augChainOfSk {n : ℕ} (ps : List (Ribbon n × Ribbon n)) (U : AugRibbon n) : AugRibbon n :=
  augChainRibbon (ps.map fun q ↦ (augLeftOfMid q.1, augLeftOfMid q.2)) U

/-- Empty-chain equation for `augChainRibbon`. -/
@[simp] theorem augChainRibbon_nil {n : ℕ} (U : AugRibbon n) :
    augChainRibbon [] U = U := rfl

/-- Step vertex-set projection for `augChainRibbon`. -/
@[simp] theorem augChainRibbon_cons_V {n : ℕ} (G G' : AugRibbon n)
    (rest : List (AugRibbon n × AugRibbon n)) (U : AugRibbon n) :
    (augChainRibbon ((G, G') :: rest) U).V = G.V ∪ (augChainRibbon rest U).V ∪ G'.V := rfl

/-- Step left-boundary projection for `augChainRibbon`. -/
@[simp] theorem augChainRibbon_cons_A {n : ℕ} (G G' : AugRibbon n)
    (rest : List (AugRibbon n × AugRibbon n)) (U : AugRibbon n) :
    (augChainRibbon ((G, G') :: rest) U).A = G.A := rfl

/-- Step right-boundary projection for `augChainRibbon`. -/
@[simp] theorem augChainRibbon_cons_B {n : ℕ} (G G' : AugRibbon n)
    (rest : List (AugRibbon n × AugRibbon n)) (U : AugRibbon n) :
    (augChainRibbon ((G, G') :: rest) U).B = G'.A := rfl

/-- Step edge-multiset projection for `augChainRibbon`. -/
@[simp] theorem augChainRibbon_cons_E {n : ℕ} (G G' : AugRibbon n)
    (rest : List (AugRibbon n × AugRibbon n)) (U : AugRibbon n) :
    (augChainRibbon ((G, G') :: rest) U).E = G.E + (augChainRibbon rest U).E + G'.E := rfl

/-- Step missing-edge projection for `augChainRibbon`. -/
@[simp] theorem augChainRibbon_cons_F_miss {n : ℕ} (G G' : AugRibbon n)
    (rest : List (AugRibbon n × AugRibbon n)) (U : AugRibbon n) :
    (augChainRibbon ((G, G') :: rest) U).F_miss =
      G.F_miss ∪ (augChainRibbon rest U).F_miss ∪ G'.F_miss := rfl

/-- Step quasi-missing-edge projection for `augChainRibbon`. -/
@[simp] theorem augChainRibbon_cons_Q_quasi {n : ℕ} (G G' : AugRibbon n)
    (rest : List (AugRibbon n × AugRibbon n)) (U : AugRibbon n) :
    (augChainRibbon ((G, G') :: rest) U).Q_quasi =
      G.Q_quasi + (augChainRibbon rest U).Q_quasi + G'.Q_quasi := rfl

/-- Expansion formula for `augChainOfSk`. -/
theorem augChainOfSk_eq {n : ℕ} (ps : List (Ribbon n × Ribbon n)) (U : AugRibbon n) :
    augChainOfSk ps U = augChainRibbon (ps.map fun q ↦ (augLeftOfMid q.1, augLeftOfMid q.2)) U :=
  rfl

/-- `augChainOfSk ps U` has the same `(V, A, B)` as `chainRibbon ps T₀` whenever `U` has the same
`(V, A, B)` as `T₀`. -/
theorem augChainOfSk_vab {n : ℕ} (ps : List (Ribbon n × Ribbon n)) {T₀ : Ribbon n}
    {U : AugRibbon n} (hV : U.V = T₀.V) (hA : U.A = T₀.A) (hB : U.B = T₀.B) :
    (augChainOfSk ps U).V = (chainRibbon ps T₀).V ∧
    (augChainOfSk ps U).A = (chainRibbon ps T₀).A ∧
    (augChainOfSk ps U).B = (chainRibbon ps T₀).B := by
  induction ps with
  | nil => exact ⟨hV, hA, hB⟩
  | cons q rest ih =>
    refine ⟨?_, rfl, rfl⟩
    change q.1.V ∪ (augChainOfSk rest U).V ∪ q.2.V = q.1.V ∪ (chainRibbon rest T₀).V ∪ q.2.V
    rw [ih.1]

/-- `augChainOfSk ps U` has `.toRibbon = chainRibbon ps U.toRibbon`. -/
theorem augChainOfSk_toRibbon {n : ℕ} (ps : List (Ribbon n × Ribbon n)) (U : AugRibbon n) :
    (augChainOfSk ps U).toRibbon = chainRibbon ps U.toRibbon := by
  induction ps with
  | nil => rfl
  | cons q rest ih =>
    apply Ribbon.ext
    · change q.1.V ∪ (augChainOfSk rest U).V ∪ q.2.V =
        q.1.V ∪ (chainRibbon rest U.toRibbon).V ∪ q.2.V
      rw [← congrArg Ribbon.V ih]; rfl
    · change q.1.E + (augChainOfSk rest U).E + q.2.E =
        q.1.E + (chainRibbon rest U.toRibbon).E + q.2.E
      rw [← congrArg Ribbon.E ih]; rfl
    · rfl
    · rfl

/-- Exact expansion of `sparseAugChainMat` into composed augmented ribbons. -/
theorem sparseAugChainMat_eq_sum_augChain {n d D_V C : ℕ} (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    ∀ {j : ℕ} {ps : List (Ribbon n × Ribbon n)} {T₀ : Ribbon n},
      IsValidMidIntChainSk n d D_V C j ps T₀ →
      sparseAugChainMat n d D_V C k p ω ps T₀ =
        ∑ U ∈ @Finset.filter _ (AugRibbon.IsSparse 10) (Classical.decPred _)
            (permMiddleOfMidSet T₀),
          chainCondWeight n d D_V C k p ps T₀ U • (augChainOfSk ps U).subMatrix d p ω
  | 0, ps, T₀, hval => by
      classical
      obtain ⟨rfl, _, _⟩ := hval
      rw [sparseAugChainMat_nil]
      exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
  | j + 1, ps, T₀, hval => by
      classical
      obtain ⟨G₀, G'₀, rest₀, rfl, hrest, hG₀, hG'₀, hmid, _, _, _, _⟩ := hval
      have hih := sparseAugChainMat_eq_sum_augChain k p ω hrest
      have hT₀sk := (isValidMidIntChainSk_pieces hrest).1
      have hG₀B : G₀.B.card ≤ d :=
        (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hG₀).1).1).2.2.1
      have hG'₀B : G'₀.B.card ≤ d :=
        (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hG'₀).1).1).2.2.1
      simp only [sparseAugChainMat_cons, hih, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun U hU ↦ ?_
      have hsk := (mem_permMiddleOfMidSet_props hT₀sk (Finset.mem_filter.mp hU).1).2.1
      have hvab := augChainOfSk_vab rest₀ (congrArg Ribbon.V hsk) (congrArg Ribbon.A hsk)
        (congrArg Ribbon.B hsk)
      have h1 : (augLeftOfMid G₀).B = (augChainOfSk rest₀ U).A := hmid.2.2.1.trans hvab.2.1.symm
      have h2 : (augChainOfSk rest₀ U).B = (augLeftOfMid G'₀).transpose.A :=
        hvab.2.2.trans hmid.2.2.2.1
      have hmul1 := AugRibbon.subMatrix_mul d p (augLeftOfMid G₀) (augChainOfSk rest₀ U) h1 hG₀B ω
      have hmul2 := AugRibbon.subMatrix_mul d p ((augLeftOfMid G₀).comp (augChainOfSk rest₀ U) h1)
        (augLeftOfMid G'₀).transpose h2 (h2.symm ▸ hG'₀B) ω
      have hcomp_eq : ((augLeftOfMid G₀).comp (augChainOfSk rest₀ U) h1).comp
          (augLeftOfMid G'₀).transpose h2 = augChainOfSk ((G₀, G'₀) :: rest₀) U := by
        apply AugRibbon.ext <;> rfl
      rw [Matrix.transpose_smul, AugRibbon.subMatrix_transpose]
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hmul1, hmul2, hcomp_eq]
      congr 1
      simp only [chainCondWeight]; ring

/-- Length of `ps` in a valid depth-`j` mid-skeleton chain is `j`. -/
theorem isValidMidIntChainSk_length {n d D_V C : ℕ} :
    ∀ {j : ℕ} {ps : List (Ribbon n × Ribbon n)} {T₀ : Ribbon n},
      IsValidMidIntChainSk n d D_V C j ps T₀ → ps.length = j
  | 0, _, _, ⟨rfl, _, _⟩ => rfl
  | _ + 1, _, _, ⟨_, _, _, rfl, hrest, _, _, _, _, _, _, _⟩ => by
      simp [isValidMidIntChainSk_length hrest]

/-- `chainRibbon` commutes with `mapPerm`. -/
theorem chainRibbon_mapPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (ps : List (Ribbon n × Ribbon n))
    (T₀ : Ribbon n) :
    chainRibbon (ps.map fun q ↦ (q.1.mapPerm σ, q.2.mapPerm σ)) (T₀.mapPerm σ) =
      (chainRibbon ps T₀).mapPerm σ := by
  induction ps with
  | nil => rfl
  | cons q rest ih =>
    apply Ribbon.ext
    · change q.1.V.map σ.toEmbedding ∪
        (chainRibbon (rest.map fun q ↦ (q.1.mapPerm σ, q.2.mapPerm σ)) (T₀.mapPerm σ)).V ∪
        q.2.V.map σ.toEmbedding =
        (q.1.V ∪ (chainRibbon rest T₀).V ∪ q.2.V).map σ.toEmbedding
      rw [ih]; simp [Finset.map_union]
    · change q.1.E.map (permEdgeEmb σ) +
        (chainRibbon (rest.map fun q ↦ (q.1.mapPerm σ, q.2.mapPerm σ)) (T₀.mapPerm σ)).E +
        q.2.E.map (permEdgeEmb σ) =
        (q.1.E + (chainRibbon rest T₀).E + q.2.E).map (permEdgeEmb σ)
      rw [ih]; simp [Multiset.map_add]
    · rfl
    · rfl

/-- `chainCondWeight` is `Equiv.Perm (Fin n)`-invariant. -/
theorem chainCondWeight_mapPerm {n d D_V C : ℕ} (σ : Equiv.Perm (Fin n)) (k p : ℝ)
    (ps : List (Ribbon n × Ribbon n)) (T₀ : Ribbon n) (U : AugRibbon n) :
    chainCondWeight n d D_V C k p (ps.map fun q ↦ (q.1.mapPerm σ, q.2.mapPerm σ))
        (T₀.mapPerm σ) (U.mapPerm σ) =
      chainCondWeight n d D_V C k p ps T₀ U := by
  have hIL_map : ∀ (G T G' : Ribbon n),
      leftIntersectVerts (G.mapPerm σ) (T.mapPerm σ) (G'.mapPerm σ) =
        (leftIntersectVerts G T G').map σ.toEmbedding := fun G T G' ↦ by
    ext y
    simp only [leftIntersectVerts_eq, Ribbon.mapPerm_V,
      Ribbon.mapPerm_B, Finset.mem_inter, Finset.mem_sdiff,
      Finset.mem_union, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨⟨⟨x, hx, rfl⟩, hnotB⟩, ⟨x', hx', hEq⟩ | ⟨x', hx', hEq⟩⟩
      · exact ⟨x, ⟨⟨hx, fun hB ↦ hnotB ⟨x, hB, rfl⟩⟩, Or.inl (σ.injective hEq ▸ hx')⟩, rfl⟩
      · exact ⟨x, ⟨⟨hx, fun hB ↦ hnotB ⟨x, hB, rfl⟩⟩, Or.inr (σ.injective hEq ▸ hx')⟩, rfl⟩
    · rintro ⟨x, ⟨⟨hx, hnotB⟩, hT | hG'⟩, rfl⟩
      · exact ⟨⟨⟨x, hx, rfl⟩, fun ⟨x', hx', hEq⟩ ↦ hnotB (σ.injective hEq ▸ hx')⟩,
          Or.inl ⟨x, hT, rfl⟩⟩
      · exact ⟨⟨⟨x, hx, rfl⟩, fun ⟨x', hx', hEq⟩ ↦ hnotB (σ.injective hEq ▸ hx')⟩,
          Or.inr ⟨x, hG', rfl⟩⟩
  have hIR_map : ∀ (G T G' : Ribbon n),
      rightIntersectVerts (G.mapPerm σ) (T.mapPerm σ) (G'.mapPerm σ) =
        (rightIntersectVerts G T G').map σ.toEmbedding := fun G T G' ↦ by
    ext y
    simp only [rightIntersectVerts_eq, Ribbon.mapPerm_V,
      Ribbon.mapPerm_B, Finset.mem_inter, Finset.mem_sdiff,
      Finset.mem_union, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨⟨⟨x, hx, rfl⟩, hnotB⟩, ⟨x', hx', hEq⟩ | ⟨x', hx', hEq⟩⟩
      · exact ⟨x, ⟨⟨hx, fun hB ↦ hnotB ⟨x, hB, rfl⟩⟩, Or.inl (σ.injective hEq ▸ hx')⟩, rfl⟩
      · exact ⟨x, ⟨⟨hx, fun hB ↦ hnotB ⟨x, hB, rfl⟩⟩, Or.inr (σ.injective hEq ▸ hx')⟩, rfl⟩
    · rintro ⟨x, ⟨⟨hx, hnotB⟩, hG | hT⟩, rfl⟩
      · exact ⟨⟨⟨x, hx, rfl⟩, fun ⟨x', hx', hEq⟩ ↦ hnotB (σ.injective hEq ▸ hx')⟩,
          Or.inl ⟨x, hG, rfl⟩⟩
      · exact ⟨⟨⟨x, hx, rfl⟩, fun ⟨x', hx', hEq⟩ ↦ hnotB (σ.injective hEq ▸ hx')⟩,
          Or.inr ⟨x, hT, rfl⟩⟩
  induction ps with
  | nil => exact middleCondWeight_mapPerm σ k p U
  | cons q rest ih =>
    simp only [List.map_cons, chainCondWeight, chainRibbon_mapPerm, hIL_map, hIR_map,
      augLeftOfMid_mapPerm σ, midIntCondWeight_mapPerm, ih]

/-- `augChainOfSk` commutes with `mapPerm`. -/
theorem augChainOfSk_mapPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (ps : List (Ribbon n × Ribbon n))
    (U : AugRibbon n) :
    augChainOfSk (ps.map fun q ↦ (q.1.mapPerm σ, q.2.mapPerm σ)) (U.mapPerm σ) =
      (augChainOfSk ps U).mapPerm σ := by
  induction ps with
  | nil => rfl
  | cons q rest ih =>
    apply AugRibbon.ext
    · change (augLeftOfMid (q.1.mapPerm σ)).V ∪
        (augChainOfSk (rest.map fun q ↦ (q.1.mapPerm σ, q.2.mapPerm σ)) (U.mapPerm σ)).V ∪
        (augLeftOfMid (q.2.mapPerm σ)).V =
        ((augLeftOfMid q.1).V ∪ (augChainOfSk rest U).V ∪ (augLeftOfMid q.2).V).map σ.toEmbedding
      rw [ih, augLeftOfMid_mapPerm σ, augLeftOfMid_mapPerm σ]
      simp [Finset.map_union]
    · rfl
    · rfl
    · change (augLeftOfMid (q.1.mapPerm σ)).E +
        (augChainOfSk (rest.map fun q ↦ (q.1.mapPerm σ, q.2.mapPerm σ)) (U.mapPerm σ)).E +
        (augLeftOfMid (q.2.mapPerm σ)).E =
        ((augLeftOfMid q.1).E + (augChainOfSk rest U).E + (augLeftOfMid q.2).E).map (permEdgeEmb σ)
      rw [ih, augLeftOfMid_mapPerm σ, augLeftOfMid_mapPerm σ]
      simp [Multiset.map_add]
    · change (augLeftOfMid (q.1.mapPerm σ)).F_miss ∪
        (augChainOfSk (rest.map fun q ↦ (q.1.mapPerm σ, q.2.mapPerm σ)) (U.mapPerm σ)).F_miss ∪
        (augLeftOfMid (q.2.mapPerm σ)).F_miss =
        ((augLeftOfMid q.1).F_miss ∪ (augChainOfSk rest U).F_miss ∪
          (augLeftOfMid q.2).F_miss).map (permEdgeEmb σ)
      rw [ih, augLeftOfMid_mapPerm σ, augLeftOfMid_mapPerm σ]
      simp [Finset.map_union]
    · change (augLeftOfMid (q.1.mapPerm σ)).Q_quasi +
        (augChainOfSk (rest.map fun q ↦ (q.1.mapPerm σ, q.2.mapPerm σ)) (U.mapPerm σ)).Q_quasi +
        (augLeftOfMid (q.2.mapPerm σ)).Q_quasi =
        ((augLeftOfMid q.1).Q_quasi + (augChainOfSk rest U).Q_quasi +
          (augLeftOfMid q.2).Q_quasi).map (fun S ↦ S.map (permEdgeEmb σ))
      rw [ih, augLeftOfMid_mapPerm σ, augLeftOfMid_mapPerm σ]
      simp

/-! ### Excess Accounting, Monotonicity, and `3 * D_V` Vertex Bound -/

/-- Sum of `|V(G)| + |V(G')|` over all pairs in a mid-skeleton chain list `ps`. -/
@[expose]
def chainPairVertSum {n : ℕ} : List (Ribbon n × Ribbon n) → ℕ
  | [] => 0
  | (G₀, G'₀) :: rest => chainPairVertSum rest + G₀.V.card + G'₀.V.card

/-- Empty-list equation for `chainPairVertSum`. -/
@[simp] theorem chainPairVertSum_nil {n : ℕ} :
    chainPairVertSum ([] : List (Ribbon n × Ribbon n)) = 0 := rfl

/-- Cons equation for `chainPairVertSum`. -/
@[simp] theorem chainPairVertSum_cons {n : ℕ} (G₀ G'₀ : Ribbon n)
    (rest : List (Ribbon n × Ribbon n)) :
    chainPairVertSum ((G₀, G'₀) :: rest) = chainPairVertSum rest + G₀.V.card + G'₀.V.card := rfl

/-- Sum of `|A_G| + |A_{G'}|` over all pairs in a mid-skeleton chain list `ps`. -/
@[expose]
def chainPairBdSum {n : ℕ} : List (Ribbon n × Ribbon n) → ℕ
  | [] => 0
  | (G₀, G'₀) :: rest => chainPairBdSum rest + G₀.A.card + G'₀.A.card

/-- Empty-list equation for `chainPairBdSum`. -/
@[simp] theorem chainPairBdSum_nil {n : ℕ} :
    chainPairBdSum ([] : List (Ribbon n × Ribbon n)) = 0 := rfl

/-- Cons equation for `chainPairBdSum`. -/
@[simp] theorem chainPairBdSum_cons {n : ℕ} (G₀ G'₀ : Ribbon n)
    (rest : List (Ribbon n × Ribbon n)) :
    chainPairBdSum ((G₀, G'₀) :: rest) = chainPairBdSum rest + G₀.A.card + G'₀.A.card := rfl

/-- Monotonicity of boundary sizes along a valid middle-intersection chain:
`|T₀.A| = |T₀.B|`, `|T₀.A| ≤ |(chainRibbon ps T₀).A|`, and `|T₀.A| ≤ |(chainRibbon ps T₀).B|`. -/
theorem validMidIntChainSk_bd_mono {n d D_V C : ℕ} :
    ∀ {j : ℕ} {ps : List (Ribbon n × Ribbon n)} {T₀ : Ribbon n},
      IsValidMidIntChainSk n d D_V C j ps T₀ →
      T₀.A.card = T₀.B.card ∧ T₀.A.card ≤ (chainRibbon ps T₀).A.card ∧
        T₀.A.card ≤ (chainRibbon ps T₀).B.card
  | 0, _, T₀, ⟨rfl, hT₀v, _⟩ => by
      classical
      have hmid := (Finset.mem_filter.mp hT₀v).2.1
      have hEq : T₀.A.card = T₀.B.card := by rw [hmid.1.1.2, hmid.2.1.2, mvsCard_comm]
      exact ⟨hEq, le_rfl, hEq.le⟩
  | _ + 1, _, T₀, ⟨G₀, G'₀, rest, rfl, hrest, _, _, hmid, _, _, _, _⟩ => by
      obtain ⟨hEq, hA, hB⟩ := validMidIntChainSk_bd_mono hrest
      have hGA : G₀.B.card ≤ G₀.A.card := by
        have hmvs := (hmid.1.2.1 G₀.B G₀.hB).mpr rfl
        rw [hmvs.2]; exact mvsCard_le_left _ _ _
      have hG'A : G'₀.B.card ≤ G'₀.A.card := by
        have hmvs := (hmid.2.1.2.1 G'₀.B G'₀.hB).mpr rfl
        rw [hmvs.2]; exact mvsCard_le_left _ _ _
      simp only [chainRibbon_cons_A,
        chainRibbon_cons_B]
      rw [hmid.2.2.1] at hGA
      rw [← hmid.2.2.2.1] at hG'A
      exact ⟨hEq, hA.trans hGA, hB.trans hG'A⟩

/-- Sum of `vertexExcess` over all `2j + 1` factors of a valid chain `(ps, T₀)`. -/
@[expose]
noncomputable def chainVertexExcessSum {n : ℕ} :
    List (Ribbon n × Ribbon n) → Ribbon n → ℝ
  | [], T₀ => (T₀.V.card : ℝ) - ((T₀.A.card + T₀.B.card : ℕ) : ℝ) / 2
  | (G₀, G'₀) :: rest, T₀ =>
      ((G₀.V.card : ℝ) - ((G₀.A.card + G₀.B.card : ℕ) : ℝ) / 2) +
        chainVertexExcessSum rest T₀ +
        ((G'₀.V.card : ℝ) - ((G'₀.A.card + G'₀.B.card : ℕ) : ℝ) / 2)

/-- Empty-list equation for `chainVertexExcessSum`. -/
@[simp] theorem chainVertexExcessSum_nil {n : ℕ} (T₀ : Ribbon n) :
    chainVertexExcessSum [] T₀ = (T₀.V.card : ℝ) - ((T₀.A.card + T₀.B.card : ℕ) : ℝ) / 2 := rfl

/-- Cons equation for `chainVertexExcessSum`. -/
@[simp] theorem chainVertexExcessSum_cons {n : ℕ} (G₀ G'₀ : Ribbon n)
    (rest : List (Ribbon n × Ribbon n)) (T₀ : Ribbon n) :
    chainVertexExcessSum ((G₀, G'₀) :: rest) T₀ =
      ((G₀.V.card : ℝ) - ((G₀.A.card + G₀.B.card : ℕ) : ℝ) / 2) +
        chainVertexExcessSum rest T₀ +
        ((G'₀.V.card : ℝ) - ((G'₀.A.card + G'₀.B.card : ℕ) : ℝ) / 2) := rfl

/-- Exact identity relating `chainVertexExcessSum` to `chainPairVertSum`, `chainPairBdSum`, and
the boundary sizes of `T₀` and `chainRibbon ps T₀`. -/
theorem chainVertexExcessSum_eq {n d D_V C : ℕ} :
    ∀ {j : ℕ} {ps : List (Ribbon n × Ribbon n)} {T₀ : Ribbon n},
      IsValidMidIntChainSk n d D_V C j ps T₀ →
      chainVertexExcessSum ps T₀ =
        ((T₀.V.card + chainPairVertSum ps : ℕ) : ℝ) -
          ((chainPairBdSum ps + T₀.A.card : ℕ) : ℝ) +
          (((chainRibbon ps T₀).A.card + (chainRibbon ps T₀).B.card : ℕ) : ℝ) / 2 -
          (T₀.A.card : ℝ)
  | 0, _, T₀, ⟨rfl, hT₀v, _⟩ => by
      classical
      have hmid := (Finset.mem_filter.mp hT₀v).2.1
      have hEq : T₀.A.card = T₀.B.card := by rw [hmid.1.1.2, hmid.2.1.2, mvsCard_comm]
      simp only [chainVertexExcessSum, chainPairVertSum, chainPairBdSum, chainRibbon_nil,
        hEq]
      push_cast; ring
  | _ + 1, _, T₀, ⟨G₀, G'₀, rest, rfl, hrest, _, _, hmid, _, _, _, _⟩ => by
      have hih := chainVertexExcessSum_eq hrest
      simp only [chainVertexExcessSum, chainPairVertSum, chainPairBdSum,
        chainRibbon_cons_A, chainRibbon_cons_B] at hih ⊢
      rw [hih, hmid.2.2.1, ← hmid.2.2.2.1]
      push_cast; ring

/-- At every depth `j`, each middle-intersection step adds `≥ 1/2` to `chainVertexExcessSum`,
so `(j : ℝ) / 2 ≤ chainVertexExcessSum ps T₀`. -/
theorem chainVertexExcessSum_ge_half_depth {n d D_V C : ℕ} :
    ∀ {j : ℕ} {ps : List (Ribbon n × Ribbon n)} {T₀ : Ribbon n},
      IsValidMidIntChainSk n d D_V C j ps T₀ →
      (j : ℝ) / 2 ≤ chainVertexExcessSum ps T₀
  | 0, _, T₀, ⟨rfl, _, _⟩ => by
      have hA : T₀.A.card ≤ T₀.V.card := Finset.card_le_card T₀.hA
      have hB : T₀.B.card ≤ T₀.V.card := Finset.card_le_card T₀.hB
      have hR : ((T₀.A.card + T₀.B.card : ℕ) : ℝ) ≤ 2 * (T₀.V.card : ℝ) := by
        exact_mod_cast (show T₀.A.card + T₀.B.card ≤ 2 * T₀.V.card by omega)
      simp only [chainVertexExcessSum, Nat.cast_zero, zero_div]
      linarith
  | j + 1, _, T₀, ⟨G₀, G'₀, rest, rfl, hrest, _, _, hmid, _, _, _, _⟩ => by
      have hih := chainVertexExcessSum_ge_half_depth hrest
      have hstep_ge : (1 / 2 : ℝ) ≤
          ((G₀.V.card : ℝ) - ((G₀.A.card + G₀.B.card : ℕ) : ℝ) / 2) +
          ((G'₀.V.card : ℝ) - ((G'₀.A.card + G'₀.B.card : ℕ) : ℝ) / 2) := by
        have hGA : G₀.A.card ≤ G₀.V.card := Finset.card_le_card G₀.hA
        have hGB : G₀.B.card ≤ G₀.V.card := Finset.card_le_card G₀.hB
        have hG'A : G'₀.A.card ≤ G'₀.V.card := Finset.card_le_card G'₀.hA
        have hG'B : G'₀.B.card ≤ G'₀.V.card := Finset.card_le_card G'₀.hB
        have hne : (G₀.V \ G₀.B).Nonempty ∨ (G'₀.V \ G'₀.B).Nonempty := by
          rcases hmid.2.2.2.2.2.2 with ⟨x, hx⟩ | ⟨x, hx⟩
          · exact Or.inl ⟨x, (Finset.mem_inter.mp hx).1⟩
          · exact Or.inr ⟨x, (Finset.mem_inter.mp hx).1⟩
        have hstrict : G₀.A.card + G₀.B.card + G'₀.A.card + G'₀.B.card + 1 ≤
            2 * G₀.V.card + 2 * G'₀.V.card := by
          rcases hne with ⟨x, hx⟩ | ⟨x, hx⟩
          · have hlt : G₀.B.card < G₀.V.card :=
              Finset.card_lt_card (Finset.ssubset_iff_of_subset G₀.hB |>.mpr
                ⟨x, (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩)
            omega
          · have hlt : G'₀.B.card < G'₀.V.card :=
              Finset.card_lt_card (Finset.ssubset_iff_of_subset G'₀.hB |>.mpr
                ⟨x, (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩)
            omega
        have hR : ((G₀.A.card + G₀.B.card + G'₀.A.card + G'₀.B.card + 1 : ℕ) : ℝ) ≤
            ((2 * G₀.V.card + 2 * G'₀.V.card : ℕ) : ℝ) := by exact_mod_cast hstrict
        push_cast at hR ⊢
        linarith
      simp only [chainVertexExcessSum, Nat.cast_add, Nat.cast_one]
      push_cast at hstep_ge
      linarith

/-- Total vertex count of `(chainRibbon ps T₀).V` is bounded by `3 * D_V` on any valid chain. -/
theorem chainRibbon_card_V_le_three_mul {n d D_V C j : ℕ} {ps : List (Ribbon n × Ribbon n)}
    {T₀ : Ribbon n} (hval : IsValidMidIntChainSk n d D_V C j ps T₀) :
    (chainRibbon ps T₀).V.card ≤ 3 * D_V := by
  classical
  have hunion_le : ∀ (L : List (Ribbon n)),
      (∀ (i : ℕ) (hi : i + 1 < L.length), (L[i]'(by omega)).B = (L[i + 1]'hi).A) →
      (L.foldr (fun (R : Ribbon n) (acc : Finset (Fin n)) ↦ R.V ∪ acc) ∅).card ≤
        properVertsList L := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons R rest ih =>
      intro hbd
      cases rest with
      | nil => simp
      | cons R₂ rs =>
        have hih := ih fun i hi ↦ hbd (i + 1) (by simpa using hi)
        have hRB : R.B = R₂.A := hbd 0 (by simp)
        have hBsub : R.B ⊆ R₂.V ∪
            rs.foldr (fun (R : Ribbon n) (acc : Finset (Fin n)) ↦ R.V ∪ acc) ∅ :=
          (hRB ▸ R₂.hA).trans Finset.subset_union_left
        have hU : R.V ∪ (R₂.V ∪
              rs.foldr (fun (R : Ribbon n) (acc : Finset (Fin n)) ↦ R.V ∪ acc) ∅) =
            (R.V \ R.B) ∪ (R₂.V ∪
              rs.foldr (fun (R : Ribbon n) (acc : Finset (Fin n)) ↦ R.V ∪ acc) ∅) := by
          ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro (h1 | h2)
            · by_cases hB : x ∈ R.B
              · exact Or.inr (Finset.mem_union.mp (hBsub hB))
              · exact Or.inl ⟨h1, hB⟩
            · exact Or.inr h2
          · rintro (⟨h1, _⟩ | h2)
            · exact Or.inl h1
            · exact Or.inr h2
        have hsdiff : (R.V \ R.B).card = R.V.card - R.B.card := Finset.card_sdiff_of_subset R.hB
        calc ((R :: R₂ :: rs).foldr
              (fun (R : Ribbon n) (acc : Finset (Fin n)) ↦ R.V ∪ acc) ∅).card
            = ((R.V \ R.B) ∪ (R₂.V ∪
                rs.foldr (fun (R : Ribbon n) (acc : Finset (Fin n)) ↦ R.V ∪ acc) ∅)).card := by
                simp only [List.foldr_cons]; rw [hU]
          _ ≤ (R.V \ R.B).card + (R₂.V ∪
                rs.foldr (fun (R : Ribbon n) (acc : Finset (Fin n)) ↦ R.V ∪ acc) ∅).card :=
                Finset.card_union_le _ _
          _ ≤ (R.V.card - R.B.card) + properVertsList (R₂ :: rs) := by
                rw [hsdiff]; exact Nat.add_le_add_left hih _
          _ = properVertsList (R :: R₂ :: rs) := rfl
  have haux : ∀ {m : ℕ} {qs : List (Ribbon n × Ribbon n)},
      IsValidMidIntChainSk n d D_V C m qs T₀ →
      (chainRibbon qs T₀).V ⊆
        (qs.map Prod.fst).foldr (fun (R : Ribbon n) (acc : Finset (Fin n)) ↦ R.V ∪ acc) ∅ ∪
        T₀.V ∪
        (qs.map Prod.snd).foldr (fun (R : Ribbon n) (acc : Finset (Fin n)) ↦ R.V ∪ acc) ∅ ∧
      (∀ (i : ℕ) (hi : i + 1 < (qs.map Prod.fst).length),
        ((qs.map Prod.fst)[i]'(by omega)).B = ((qs.map Prod.fst)[i + 1]'hi).A) ∧
      (∀ (i : ℕ) (hi : i + 1 < (qs.map Prod.snd).length),
        ((qs.map Prod.snd)[i]'(by omega)).B = ((qs.map Prod.snd)[i + 1]'hi).A) ∧
      properVertsList (qs.map Prod.fst) ≤ D_V ∧
      properVertsList (qs.map Prod.snd) ≤ D_V ∧
      T₀.V.card ≤ D_V := by
    intro m
    induction m with
    | zero =>
      intro qs hq
      obtain ⟨rfl, hT₀v, _⟩ := hq
      have hTV : T₀.V.card ≤ D_V := (mem_properRibbonsLe.mp (Finset.mem_filter.mp hT₀v).1).2.2.2
      refine ⟨by
        intro x hx
        simp only [List.map_nil, List.foldr_nil, Finset.empty_union, Finset.union_empty]
        exact hx, by simp, by simp, by simp,
        by simp, hTV⟩
    | succ m ih =>
      intro qs hq
      obtain ⟨G₀, G'₀, rest, rfl, hrest, _, _, hmid, hV1, hV2, _, _⟩ := hq
      obtain ⟨hsub, hbd1, hbd2, _, _, hTV⟩ := ih hrest
      refine ⟨?_, ?_, ?_, hV1, hV2, hTV⟩
      · intro x hx
        simp only [chainRibbon_cons_V,
          List.map_cons, List.foldr_cons, Finset.mem_union] at hx ⊢
        rcases hx with (hG | hT) | hG'
        · exact Or.inl (Or.inl (Or.inl hG))
        · rcases Finset.mem_union.mp (hsub hT) with h1 | h2
          · rcases Finset.mem_union.mp h1 with h1a | h1b
            · exact Or.inl (Or.inl (Or.inr h1a))
            · exact Or.inl (Or.inr h1b)
          · exact Or.inr (Or.inr h2)
        · exact Or.inr (Or.inl hG')
      · intro i hi
        cases i with
        | zero =>
          cases rest with
          | nil => simp at hi
          | cons q rs => exact hmid.2.2.1
        | succ i' => exact hbd1 i' (by simpa using hi)
      · intro i hi
        cases i with
        | zero =>
          cases rest with
          | nil => simp at hi
          | cons q rs => exact hmid.2.2.2.1.symm
        | succ i' => exact hbd2 i' (by simpa using hi)
  obtain ⟨hsub, hbd1, hbd2, hV1, hV2, hTV⟩ := haux hval
  have hc1 := (hunion_le (ps.map Prod.fst) hbd1).trans hV1
  have hc2 := (hunion_le (ps.map Prod.snd) hbd2).trans hV2
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le
    ((ps.map Prod.fst).foldr (fun R acc ↦ R.V ∪ acc) ∅ ∪ T₀.V)
    ((ps.map Prod.snd).foldr (fun R acc ↦ R.V ∪ acc) ∅)
  have h3 := Finset.card_union_le
    ((ps.map Prod.fst).foldr (fun R acc ↦ R.V ∪ acc) ∅) T₀.V
  omega

end Papers.arxiv_2111_09250
