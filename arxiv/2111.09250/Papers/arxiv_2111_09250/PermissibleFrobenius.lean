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

public import Papers.arxiv_2111_09250.FrobeniusBounds
public import Papers.arxiv_2111_09250.TailBound

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Permissible-Shape Frobenius Bound

Eliminates the `v^v` factor from `frobenius_bound_disjoint_missing` for proper permissible shapes
`α` with `α.isolatedVerts = ∅` and `∀ e ∈ α.E, e ∉ α.F_miss`:

- `frobenius_permissible_bound`:
  `E[tr(M_α M_αᵀ)] ≤ (2 D_SoS)^{|V(α) \ (U_α ∪ V_α)|} * |Aut(α)| * n^{|V(α)|}`.
- `frobenius_permissible_decay`: sharp Frobenius decay bound with zero `v^v` or `D_V^v` factor.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Sharp permissible-shape Frobenius bound (eliminating `v^v`) -/

/-- Helper: trace of `M_α M_αᵀ` expanded as a double sum over embeddings
under `bernoulliAverage`. -/
private lemma bernoulliAverage_trace_subGraphMatrix' (α : AugShape) (n d : ℕ) (p : ℝ) :
    Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace (α.subGraphMatrix n d p ω * (α.subGraphMatrix n d p ω)ᵀ)) =
      ∑ φ₁ : Fin α.v ↪ Fin n, ∑ φ₂ : Fin α.v ↪ Fin n,
        if α.U.card ≤ d ∧ α.V.card ≤ d ∧
            α.U.map φ₁ = α.U.map φ₂ ∧ α.V.map φ₁ = α.V.map φ₂ then
          Cslib.BitString.bernoulliAverage p (fun ω ↦
            (α.embed φ₁).weight p ω * (α.embed φ₂).weight p ω)
        else 0 := by
  classical
  have htr : ∀ ω : NonDiagEdge n → Bool,
      Matrix.trace (α.subGraphMatrix n d p ω * (α.subGraphMatrix n d p ω)ᵀ) =
      ∑ φ₁ : Fin α.v ↪ Fin n, ∑ φ₂ : Fin α.v ↪ Fin n,
        if α.U.card ≤ d ∧ α.V.card ≤ d ∧
            α.U.map φ₁ = α.U.map φ₂ ∧ α.V.map φ₁ = α.V.map φ₂ then
          (α.embed φ₁).weight p ω * (α.embed φ₂).weight p ω
        else 0 := fun ω ↦ by
    rw [trace_mul_transpose_eq_sum]
    have hstep : ∀ I J : SubsetsLe n d,
        α.subGraphMatrix n d p ω I J =
          ∑ φ : Fin α.v ↪ Fin n,
            if I.1 = α.U.map φ ∧ J.1 = α.V.map φ then (α.embed φ).weight p ω else 0 := fun I J ↦ by
      simp only [AugShape.subGraphMatrix_eq_sum, Matrix.sum_apply,
        AugRibbon.subMatrix_apply_eq]; rfl
    simp_rw [hstep]
    have hexp : ∀ I J : SubsetsLe n d,
        (∑ φ : Fin α.v ↪ Fin n,
          if I.1 = α.U.map φ ∧ J.1 = α.V.map φ then (α.embed φ).weight p ω else 0) *
        (∑ φ : Fin α.v ↪ Fin n,
          if I.1 = α.U.map φ ∧ J.1 = α.V.map φ then (α.embed φ).weight p ω else 0) =
        ∑ φ₁ : Fin α.v ↪ Fin n, ∑ φ₂ : Fin α.v ↪ Fin n,
          (if I.1 = α.U.map φ₁ ∧ J.1 = α.V.map φ₁ ∧ I.1 = α.U.map φ₂ ∧ J.1 = α.V.map φ₂ then
            (α.embed φ₁).weight p ω * (α.embed φ₂).weight p ω else 0) := fun I J ↦ by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun φ₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun φ₂ _ ↦ ?_
      by_cases h1 : I.1 = α.U.map φ₁ ∧ J.1 = α.V.map φ₁ <;>
        by_cases h2 : I.1 = α.U.map φ₂ ∧ J.1 = α.V.map φ₂ <;> simp [h1, h2]
    simp_rw [hexp]
    calc ∑ I : SubsetsLe n d, ∑ J : SubsetsLe n d,
          ∑ φ₁ : Fin α.v ↪ Fin n, ∑ φ₂ : Fin α.v ↪ Fin n,
            (if I.1 = α.U.map φ₁ ∧ J.1 = α.V.map φ₁ ∧ I.1 = α.U.map φ₂ ∧ J.1 = α.V.map φ₂ then
              (α.embed φ₁).weight p ω * (α.embed φ₂).weight p ω else 0)
        = ∑ φ₁ : Fin α.v ↪ Fin n, ∑ φ₂ : Fin α.v ↪ Fin n,
            ∑ I : SubsetsLe n d, ∑ J : SubsetsLe n d,
              (if I.1 = α.U.map φ₁ ∧ J.1 = α.V.map φ₁ ∧ I.1 = α.U.map φ₂ ∧ J.1 = α.V.map φ₂ then
                (α.embed φ₁).weight p ω * (α.embed φ₂).weight p ω else 0) := by
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext J; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun φ₁ _ ↦ ?_
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext I; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = _ := by
          refine Finset.sum_congr rfl fun φ₁ _ ↦ Finset.sum_congr rfl fun φ₂ _ ↦ ?_
          by_cases hcond : α.U.card ≤ d ∧ α.V.card ≤ d ∧
              α.U.map φ₁ = α.U.map φ₂ ∧ α.V.map φ₁ = α.V.map φ₂
          · rw [ite_eq_left hcond]
            let I₀ : SubsetsLe n d := ⟨α.U.map φ₁, by simpa using hcond.1⟩
            let J₀ : SubsetsLe n d := ⟨α.V.map φ₁, by simpa using hcond.2.1⟩
            rw [Finset.sum_eq_single I₀]
            · rw [Finset.sum_eq_single J₀]
              · simp [I₀, J₀, hcond.2.2.1, hcond.2.2.2]
              · intro J _ hne; exact ite_eq_right fun h ↦ hne (Subtype.ext h.2.1)
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro I _ hne
              exact Finset.sum_eq_zero fun J _ ↦ ite_eq_right fun h ↦ hne (Subtype.ext h.1)
            · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [ite_eq_right hcond]
            refine Finset.sum_eq_zero fun I _ ↦ Finset.sum_eq_zero fun J _ ↦ ite_eq_right fun h ↦ ?_
            have hU : α.U.card ≤ d := by
              have := I.2; rw [h.1, Finset.card_map] at this; exact this
            have hV : α.V.card ≤ d := by
              have := J.2; rw [h.2.1, Finset.card_map] at this; exact this
            exact hcond ⟨hU, hV, h.1.symm.trans h.2.2.1, h.2.1.symm.trans h.2.2.2⟩
  simp_rw [htr]
  unfold Cslib.BitString.bernoulliAverage
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun φ₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun φ₂ _ ↦ ?_
  split_ifs <;> simp

/-- Helper: counting permutations fixing `(U, V, nonABEdges)` of a permissible shape `α` is
bounded by `(2 * D_SoS) ^ |V \ (U ∪ V)| * |Aut(α)|`. -/
private lemma card_core_perm_le {D_SoS : ℕ} (hDS : 1 ≤ D_SoS) {α : AugShape}
    (hperm : α.IsPermissibleShape D_SoS) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin α.v) ↦
      α.U.map σ.toEmbedding = α.U ∧ α.V.map σ.toEmbedding = α.V ∧
      α.nonABEdges.map (mapNonDiagEdgeEmb σ.toEmbedding) = α.nonABEdges).card ≤
      (2 * D_SoS) ^ (Finset.univ \ (α.U ∪ α.V)).card * Fintype.card α.autGroup := by
  classical
  let Gcore : Finset (Equiv.Perm (Fin α.v)) := Finset.univ.filter fun σ ↦
    α.U.map σ.toEmbedding = α.U ∧ α.V.map σ.toEmbedding = α.V ∧
    α.nonABEdges.map (mapNonDiagEdgeEmb σ.toEmbedding) = α.nonABEdges
  let A : Finset (NonDiagEdge α.v) := α.edgeSupport \ α.nonABEdges
  let f : Equiv.Perm (Fin α.v) → Finset (NonDiagEdge α.v) :=
    fun σ ↦ A.map (mapNonDiagEdgeEmb σ.toEmbedding)
  let Img := Gcore.image f
  -- 1. Every `σ ∈ Gcore` preserves `U ∩ V`, `connFromOuter`, and `disconnComps`:
  have hmap_edgesInside : ∀ (σ : Equiv.Perm (Fin α.v)) (S : Finset (Fin α.v)),
      (edgesInside S).map (mapNonDiagEdgeEmb σ.toEmbedding) =
        edgesInside (S.map σ.toEmbedding) := fun σ S ↦ by
    have hinv : σ.symm.toEmbedding.trans σ.toEmbedding = Function.Embedding.refl _ := by
      ext x; simp
    ext ed; simp only [Finset.mem_map, mem_edgesInside]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩ y hy
      obtain ⟨x, hx, rfl⟩ := (mem_mapNonDiagEdge_iff σ.toEmbedding e₀ y).mp hy
      exact ⟨x, he₀ x hx, rfl⟩
    · intro hed
      let e₀ := mapNonDiagEdge σ.symm.toEmbedding ed
      have he₀ : mapNonDiagEdge σ.toEmbedding e₀ = ed := by
        simp only [e₀, ← mapNonDiagEdge_trans, hinv, mapNonDiagEdge_refl]
      refine ⟨e₀, fun x hx ↦ ?_, he₀⟩
      obtain ⟨y, hy, rfl⟩ := (mem_mapNonDiagEdge_iff σ.symm.toEmbedding ed x).mp hx
      obtain ⟨x', hx', hEq⟩ := hed y hy
      exact (show σ.symm y = x' by rw [← hEq]; simp).symm ▸ hx'
  have hmap_cross : ∀ (σ : Equiv.Perm (Fin α.v)) (S T : Finset (Fin α.v)),
      (crossEdges S T).map (mapNonDiagEdgeEmb σ.toEmbedding) =
        crossEdges (S.map σ.toEmbedding) (T.map σ.toEmbedding) := fun σ S T ↦ by
    have hinv : σ.symm.toEmbedding.trans σ.toEmbedding = Function.Embedding.refl _ := by
      ext x; simp
    ext ed; simp only [Finset.mem_map, mem_crossEdges]
    constructor
    · rintro ⟨e₀, ⟨⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩, rfl⟩
      exact ⟨⟨σ a, ⟨a, ha, rfl⟩,
          (mem_mapNonDiagEdge_iff σ.toEmbedding e₀ (σ a)).mpr ⟨a, hae, rfl⟩⟩,
        ⟨σ b, ⟨b, hb, rfl⟩,
          (mem_mapNonDiagEdge_iff σ.toEmbedding e₀ (σ b)).mpr ⟨b, hbe, rfl⟩⟩⟩
    · rintro ⟨⟨a', ⟨a, ha, rfl⟩, hae⟩, ⟨b', ⟨b, hb, rfl⟩, hbe⟩⟩
      let e₀ := mapNonDiagEdge σ.symm.toEmbedding ed
      have he₀ : mapNonDiagEdge σ.toEmbedding e₀ = ed := by
        simp only [e₀, ← mapNonDiagEdge_trans, hinv, mapNonDiagEdge_refl]
      refine ⟨e₀, ⟨⟨a, ha, ?_⟩, ⟨b, hb, ?_⟩⟩, he₀⟩
      · exact (mem_mapNonDiagEdge_iff σ.symm.toEmbedding ed a).mpr ⟨σ a, hae, by simp⟩
      · exact (mem_mapNonDiagEdge_iff σ.symm.toEmbedding ed b).mpr ⟨σ b, hbe, by simp⟩
  have hpres_comp : ∀ σ ∈ Gcore,
      (α.U ∩ α.V).map σ.toEmbedding = α.U ∩ α.V ∧
      α.connFromOuter.map σ.toEmbedding = α.connFromOuter ∧
      α.disconnComps.image (fun K ↦ K.map σ.toEmbedding) = α.disconnComps := by
    intro σ hσ
    obtain ⟨hU, hV, hnabE⟩ := (Finset.mem_filter.mp hσ).2
    have hUV : (α.U ∩ α.V).map σ.toEmbedding = α.U ∩ α.V := by
      ext y; simp only [Finset.mem_map, Finset.mem_inter, Equiv.coe_toEmbedding]
      conv_rhs => rw [← hU, ← hV]
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩; exact ⟨⟨x, hx1, rfl⟩, ⟨x, hx2, rfl⟩⟩
      · rintro ⟨⟨x1, hx1, h1⟩, ⟨x2, hx2, h2⟩⟩
        exact ⟨x1, ⟨hx1, σ.injective (h1.trans h2.symm) ▸ hx2⟩, h1⟩
    have hnab : α.nonABVerts.map σ.toEmbedding = α.nonABVerts := by
      ext y; simp only [AugShape.nonABVerts_eq, Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ,
        true_and, Equiv.coe_toEmbedding]
      conv_rhs => rw [← hUV]
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, hx, rfl⟩ ⟨x', hx', hEq⟩; exact hx (σ.injective hEq ▸ hx')
      · intro hy; exact ⟨σ.symm y, fun h ↦ hy ⟨_, h, σ.apply_symm_apply y⟩, σ.apply_symm_apply y⟩
    have hadj : ∀ x y : Fin α.v, α.nonABGraph.Adj (σ x) (σ y) ↔ α.nonABGraph.Adj x y := by
      intro x y; simp only [AugShape.nonABGraph_adj]
      conv_lhs => rw [← hnabE]
      simp only [Finset.mem_map]
      constructor
      · rintro ⟨hne, e₀, he₀, hEq⟩
        refine ⟨fun h ↦ hne (congrArg σ h), ?_⟩
        have h1 : mapNonDiagEdge σ.toEmbedding ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr
            (fun h ↦ hne (congrArg σ h))⟩ = ⟨s(σ x, σ y), Sym2.mk_isDiag_iff.not.mpr hne⟩ :=
          mapNonDiagEdge_mk σ.toEmbedding (fun h ↦ hne (congrArg σ h))
        exact (mapNonDiagEdge_injective σ.toEmbedding (hEq.trans h1.symm)) ▸ he₀
      · rintro ⟨hne, he⟩
        exact ⟨fun h ↦ hne (σ.injective h), ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hne⟩, he,
          mapNonDiagEdge_mk σ.toEmbedding hne⟩
    have hreach : ∀ x y : Fin α.v,
        α.nonABGraph.Reachable (σ x) (σ y) ↔ α.nonABGraph.Reachable x y := fun x y ↦ by
      let isoG : α.nonABGraph ≃g α.nonABGraph :=
        { toEquiv := σ, map_rel_iff' := fun {a b} ↦ hadj a b }
      exact ⟨fun hr ↦ by have := hr.map isoG.symm.toHom; simpa [isoG] using this,
        fun hr ↦ hr.map isoG.toHom⟩
    have houter : ((α.U ∪ α.V) \ (α.U ∩ α.V)).map σ.toEmbedding = (α.U ∪ α.V) \ (α.U ∩ α.V) := by
      have hU' : (α.U ∪ α.V).map σ.toEmbedding = α.U ∪ α.V := by rw [Finset.map_union, hU, hV]
      conv_rhs => rw [← hU', ← hUV]
      ext y; simp only [Finset.mem_map, Finset.mem_sdiff, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, ⟨hx1, hx3⟩, rfl⟩
        exact ⟨⟨x, hx1, rfl⟩, fun ⟨x', hx', hEq⟩ ↦ hx3 (σ.injective hEq ▸ hx')⟩
      · rintro ⟨⟨x, hx, rfl⟩, hnot⟩
        exact ⟨x, ⟨hx, fun h ↦ hnot ⟨x, h, rfl⟩⟩, rfl⟩
    have hconn : α.connFromOuter.map σ.toEmbedding = α.connFromOuter := by
      ext y; simp only [AugShape.connFromOuter_eq, Finset.mem_map, Finset.mem_filter,
        Equiv.coe_toEmbedding]
      conv_rhs => rw [← hnab, ← houter]
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, ⟨hx, u, hu, hr⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, σ u, ⟨u, hu, rfl⟩, (hreach u x).mpr hr⟩
      · rintro ⟨⟨x, hx, rfl⟩, _, ⟨u, hu, rfl⟩, hr⟩
        exact ⟨x, ⟨hx, u, hu, (hreach u x).mp hr⟩, rfl⟩
    have hdisconnV : α.disconnVerts.map σ.toEmbedding = α.disconnVerts := by
      simp only [AugShape.disconnVerts_eq]
      conv_rhs => rw [← hnab, ← hconn]
      ext y; simp only [Finset.mem_map, Finset.mem_sdiff, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, ⟨hx, hnc⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, fun ⟨x', hx', hEq⟩ ↦ hnc (σ.injective hEq ▸ hx')⟩
      · rintro ⟨⟨x, hx, rfl⟩, hnc⟩; exact ⟨x, ⟨hx, fun hc ↦ hnc ⟨x, hc, rfl⟩⟩, rfl⟩
    refine ⟨hUV, hconn, ?_⟩
    ext K'; simp only [AugShape.disconnComps_eq]
    conv_rhs => rw [← hdisconnV, ← hnab]
    simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨σ x, ⟨x, hx, rfl⟩, ?_⟩
      ext y; simp only [Finset.mem_map, Finset.mem_filter, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hr⟩; exact ⟨z, ⟨hz, (hreach x z).mp hr⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hr⟩, rfl⟩; exact ⟨⟨z, hz, rfl⟩, (hreach x z).mpr hr⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
      ext y; simp only [Finset.mem_map, Finset.mem_filter, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨z, ⟨hz, hr⟩, rfl⟩; exact ⟨⟨z, hz, rfl⟩, (hreach x z).mpr hr⟩
      · rintro ⟨⟨z, hz, rfl⟩, hr⟩; exact ⟨z, ⟨hz, (hreach x z).mp hr⟩, rfl⟩
  -- 2. Every fiber `Gcore.filter (f · = I)` has size `≤ |Aut(α)|`:
  have hfiber_le : ∀ I ∈ Img, (Gcore.filter fun σ ↦ f σ = I).card ≤ Fintype.card α.autGroup := by
    intro I hI
    obtain ⟨σ₀, hσ₀G, hσ₀I⟩ := Finset.mem_image.mp hI
    obtain ⟨hU0, hV0, hnab0⟩ := (Finset.mem_filter.mp hσ₀G).2
    have hcomp_inv : ∀ (g : Equiv.Perm (Fin α.v)),
        g.toEmbedding.trans g.symm.toEmbedding = Function.Embedding.refl _ := fun g ↦ by
      ext x; simp
    have hU0i : α.U.map σ₀.symm.toEmbedding = α.U := by
      conv_lhs => rw [← hU0]
      rw [Finset.map_map, hcomp_inv σ₀, Finset.map_refl]
    have hV0i : α.V.map σ₀.symm.toEmbedding = α.V := by
      conv_lhs => rw [← hV0]
      rw [Finset.map_map, hcomp_inv σ₀, Finset.map_refl]
    have hnab0i : α.nonABEdges.map (mapNonDiagEdgeEmb σ₀.symm.toEmbedding) = α.nonABEdges := by
      conv_lhs => rw [← hnab0]
      rw [Finset.map_map, mapNonDiagEdgeEmb_trans, hcomp_inv σ₀, mapNonDiagEdgeEmb_refl,
        Finset.map_refl]
    have hmem_aut : ∀ σ ∈ Gcore.filter (fun σ ↦ f σ = I), σ₀⁻¹ * σ ∈ α.autGroup := by
      intro σ hσ
      obtain ⟨hσG, hσI⟩ := Finset.mem_filter.mp hσ
      obtain ⟨hU, hV, hnab⟩ := (Finset.mem_filter.mp hσG).2
      let τ : Equiv.Perm (Fin α.v) := σ₀⁻¹ * σ
      have hτemb : τ.toEmbedding = σ.toEmbedding.trans σ₀.symm.toEmbedding := by ext x; rfl
      have hτU : α.U.map τ.toEmbedding = α.U := by
        rw [hτemb, ← Finset.map_map, hU, hU0i]
      have hτV : α.V.map τ.toEmbedding = α.V := by
        rw [hτemb, ← Finset.map_map, hV, hV0i]
      have hτnab : α.nonABEdges.map (mapNonDiagEdgeEmb τ.toEmbedding) = α.nonABEdges := by
        rw [hτemb, ← mapNonDiagEdgeEmb_trans, ← Finset.map_map, hnab, hnab0i]
      have hτA : A.map (mapNonDiagEdgeEmb τ.toEmbedding) = A := by
        rw [hτemb, ← mapNonDiagEdgeEmb_trans, ← Finset.map_map]
        change (f σ).map (mapNonDiagEdgeEmb σ₀.symm.toEmbedding) = A
        rw [hσI, ← hσ₀I]
        simp only [f, Finset.map_map, mapNonDiagEdgeEmb_trans, hcomp_inv σ₀,
          mapNonDiagEdgeEmb_refl, Finset.map_refl]
      have hτsupp : α.edgeSupport.map (mapNonDiagEdgeEmb τ.toEmbedding) = α.edgeSupport := by
        have hpart : α.nonABEdges ∪ A = α.edgeSupport :=
          Finset.union_sdiff_of_subset Finset.inter_subset_left
        rw [← hpart, Finset.map_union, hτnab, hτA]
      have hτE : α.E.map (mapNonDiagEdge τ.toEmbedding) = α.E := by
        have hnd1 : (α.E.map (mapNonDiagEdge τ.toEmbedding)).Nodup :=
          hperm.1.map (mapNonDiagEdge_injective _)
        rw [Multiset.Nodup.ext hnd1 hperm.1]
        intro ed
        have h1 : ed ∈ α.E.map (mapNonDiagEdge τ.toEmbedding) ↔
            ed ∈ α.edgeSupport.map (mapNonDiagEdgeEmb τ.toEmbedding) := by
          simp [AugShape.edgeSupport_eq]
        rw [h1, hτsupp]; exact Multiset.mem_toFinset
      have hτG : τ ∈ Gcore := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτU, hτV, hτnab⟩
      obtain ⟨hτUV, hτconn, hτDC⟩ := hpres_comp τ hτG
      have hτF : α.F_miss.map (mapNonDiagEdgeEmb τ.toEmbedding) = α.F_miss := by
        rw [hperm.2.2.2.2.2.1, Finset.map_union, Finset.map_union, hmap_edgesInside τ,
          hmap_edgesInside τ, hmap_cross τ, hτU, hτV, hτUV, hτconn]
      have hτQ : α.Q_quasi.map (fun S ↦ S.map (mapNonDiagEdgeEmb τ.toEmbedding)) = α.Q_quasi := by
        rw [hperm.2.2.2.2.2.2]
        conv_rhs => rw [← hτDC]
        have hmap_val : (α.disconnComps.image fun K ↦ K.map τ.toEmbedding).val =
            α.disconnComps.val.map fun K ↦ K.map τ.toEmbedding := by
          rw [Finset.image_val_of_injOn]
          intro K₁ _ K₂ _ hEq; exact Finset.map_injective τ.toEmbedding hEq
        rw [hmap_val, Multiset.map_map, Multiset.map_map]
        refine Multiset.map_congr rfl fun K _ ↦ ?_
        change (crossEdges (α.U ∩ α.V) K \ α.edgeSupport).map (mapNonDiagEdgeEmb τ.toEmbedding) =
          crossEdges (α.U ∩ α.V) (K.map τ.toEmbedding) \ α.edgeSupport
        conv_rhs => rw [← hτUV, ← hmap_cross τ, ← hτsupp]
        ext ed; simp only [Finset.mem_map, Finset.mem_sdiff]
        constructor
        · rintro ⟨e₀, ⟨h1, h2⟩, rfl⟩
          exact ⟨⟨e₀, h1, rfl⟩, fun ⟨e', he', hEq⟩ ↦
            h2 ((mapNonDiagEdgeEmb τ.toEmbedding).injective hEq ▸ he')⟩
        · rintro ⟨⟨e₀, h1, rfl⟩, hnot⟩
          exact ⟨e₀, ⟨h1, fun h2 ↦ hnot ⟨e₀, h2, rfl⟩⟩, rfl⟩
      exact ⟨hτU, hτV, hτE, hτF, hτQ⟩
    let enc : {σ // σ ∈ Gcore.filter (fun σ ↦ f σ = I)} → α.autGroup :=
      fun ⟨σ, hσ⟩ ↦ ⟨σ₀⁻¹ * σ, hmem_aut σ hσ⟩
    have hinj : Function.Injective enc := fun ⟨σ₁, _⟩ ⟨σ₂, _⟩ hEq ↦ by
      have h1 : σ₀⁻¹ * σ₁ = σ₀⁻¹ * σ₂ := congrArg Subtype.val hEq
      exact Subtype.ext (mul_left_cancel h1)
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective enc hinj
  -- 3. Bound `Img.card ≤ (2 * D_SoS) ^ |V \ (U ∪ V)|`:
  have hImg_le : Img.card ≤ (2 * D_SoS) ^ (Finset.univ \ (α.U ∪ α.V)).card := by
    have hI_props : ∀ I ∈ Img,
        (I = α.disconnComps.biUnion fun K' ↦ I ∩ crossEdges (α.U ∩ α.V) K') ∧
        (∀ K' ∈ α.disconnComps, (I ∩ crossEdges (α.U ∩ α.V) K').card = 1) := by
      intro I hI
      obtain ⟨σ, hσG, rfl⟩ := Finset.mem_image.mp hI
      obtain ⟨hUV, _, hDC⟩ := hpres_comp σ hσG
      have hA_cross : ∀ K ∈ α.disconnComps,
          A ∩ crossEdges (α.U ∩ α.V) K = α.edgeSupport ∩ crossEdges (α.U ∩ α.V) K := fun K _ ↦ by
        ext e; simp only [A, Finset.mem_inter, Finset.mem_sdiff]
        refine ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun henab ↦ ?_⟩, h2⟩⟩
        obtain ⟨⟨u, hu, hue⟩, _⟩ := mem_crossEdges.mp h2
        exact (Finset.mem_sdiff.mp (mem_edgesInside.mp (Finset.mem_inter.mp henab).2 u hue)).2 hu
      have hcard1 : ∀ K' ∈ α.disconnComps, (f σ ∩ crossEdges (α.U ∩ α.V) K').card = 1 := by
        intro K' hK'
        rw [← hDC] at hK'
        obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hK'
        have heq : f σ ∩ crossEdges (α.U ∩ α.V) (K.map σ.toEmbedding) =
            (A ∩ crossEdges (α.U ∩ α.V) K).map (mapNonDiagEdgeEmb σ.toEmbedding) := by
          conv_lhs => rw [← hUV, ← hmap_cross σ (α.U ∩ α.V) K]
          ext e; simp only [f, Finset.mem_inter, Finset.mem_map]
          constructor
          · rintro ⟨⟨e₁, he₁, rfl⟩, ⟨e₂, he₂, hEq⟩⟩
            exact ⟨e₁, ⟨he₁, ((mapNonDiagEdgeEmb σ.toEmbedding).injective hEq) ▸ he₂⟩, rfl⟩
          · rintro ⟨e₁, ⟨he₁, he₂⟩, rfl⟩
            exact ⟨⟨e₁, he₁, rfl⟩, ⟨e₁, he₂, rfl⟩⟩
        rw [heq, Finset.card_map, hA_cross K hK]
        exact hperm.2.2.2.2.1 K hK
      refine ⟨?_, hcard1⟩
      ext e; simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · intro he
        obtain ⟨e₀, he₀A, rfl⟩ := Finset.mem_map.mp he
        obtain ⟨K, hK, he₀K⟩ := hperm.2.2.2.1 e₀ he₀A
        refine ⟨K.map σ.toEmbedding, hDC ▸ Finset.mem_image_of_mem _ hK, he, ?_⟩
        rw [← hUV, ← hmap_cross σ]
        exact Finset.mem_map_of_mem _ he₀K
      · rintro ⟨_, _, he, _⟩; exact he
    let Target := ∀ K' : α.disconnComps, crossEdges (α.U ∩ α.V) K'.1
    have hex_uniq : ∀ (I : Img) (K' : α.disconnComps),
        ∃ e : crossEdges (α.U ∩ α.V) K'.1, I.1 ∩ crossEdges (α.U ∩ α.V) K'.1 = {e.1} := by
      intro ⟨I, hI⟩ ⟨K', hK'⟩
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp ((hI_props I hI).2 K' hK')
      have he_mem : e ∈ crossEdges (α.U ∩ α.V) K' :=
        (Finset.mem_inter.mp (he ▸ Finset.mem_singleton_self e)).2
      exact ⟨⟨e, he_mem⟩, he⟩
    let encI : Img → Target := fun I K' ↦ Classical.choose (hex_uniq I K')
    have hencI_inj : Function.Injective encI := fun ⟨I₁, h₁⟩ ⟨I₂, h₂⟩ hEq ↦ by
      apply Subtype.ext
      change I₁ = I₂
      rw [(hI_props I₁ h₁).1, (hI_props I₂ h₂).1]
      refine Finset.biUnion_congr rfl fun K' hK' ↦ ?_
      have hs1 := Classical.choose_spec (hex_uniq ⟨I₁, h₁⟩ ⟨K', hK'⟩)
      have hs2 := Classical.choose_spec (hex_uniq ⟨I₂, h₂⟩ ⟨K', hK'⟩)
      have hKeq := congrFun hEq ⟨K', hK'⟩
      rw [hs1, hs2]; exact congrArg (fun x : crossEdges (α.U ∩ α.V) K' ↦ ({x.1} : Finset _)) hKeq
    have hprops := AugShape.disconnComps_props α
    have hcross_card : ∀ K' ∈ α.disconnComps,
        (crossEdges (α.U ∩ α.V) K').card ≤ D_SoS * K'.card := by
      intro K' hK'
      have hdisjK : Disjoint (α.U ∩ α.V) K' := Finset.disjoint_left.mpr fun u hu hK ↦
        (Finset.mem_sdiff.mp ((hprops.1 K' hK').2.2 hK)).2
          (Finset.mem_union_left _ (Finset.mem_inter.mp hu).1)
      have hpair : ∀ e ∈ crossEdges (α.U ∩ α.V) K',
          ∃ p : ↥(α.U ∩ α.V) × ↥K', e.1 = s(p.1.1, p.2.1) := by
        intro e he
        obtain ⟨⟨u, hu, hue⟩, ⟨x, hx, hxe⟩⟩ := mem_crossEdges.mp he
        have hne : u ≠ x := fun hEq ↦ Finset.disjoint_left.mp hdisjK hu (hEq ▸ hx)
        refine ⟨(⟨u, hu⟩, ⟨x, hx⟩), ?_⟩
        rcases e with ⟨ed, _⟩
        induction ed using Sym2.ind with
        | _ a b =>
          simp only [Sym2.mem_iff] at hue hxe
          rcases hue with rfl | rfl <;> rcases hxe with rfl | rfl
          · exact (hne rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (hne rfl).elim
      let encE : ↥(crossEdges (α.U ∩ α.V) K') → ↥(α.U ∩ α.V) × ↥K' :=
        fun ⟨e, he⟩ ↦ Classical.choose (hpair e he)
      have hencE_inj : Function.Injective encE := fun ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ hEq ↦ by
        apply Subtype.ext; apply Subtype.ext
        rw [Classical.choose_spec (hpair e₁ h₁), Classical.choose_spec (hpair e₂ h₂)]
        exact congrArg (fun p : ↥(α.U ∩ α.V) × ↥K' ↦ s(p.1.1, p.2.1)) hEq
      have hle := Fintype.card_le_of_injective encE hencE_inj
      simp only [Fintype.card_coe, Fintype.card_prod] at hle
      have hUV_le : (α.U ∩ α.V).card ≤ D_SoS :=
        (Finset.card_le_card Finset.inter_subset_left).trans hperm.2.1
      exact hle.trans (Nat.mul_le_mul_right _ hUV_le)
    have hsum_K : ∑ K' ∈ α.disconnComps, K'.card ≤ (Finset.univ \ (α.U ∪ α.V)).card := by
      rw [← Finset.card_biUnion (fun K₁ h₁ K₂ h₂ hne ↦ hprops.2.1 K₁ h₁ K₂ h₂ hne)]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun K hK ↦ (hprops.1 K hK).2.2)
    calc Img.card ≤ Fintype.card Target := by
          simpa only [Fintype.card_coe] using Fintype.card_le_of_injective encI hencI_inj
      _ = ∏ K' : α.disconnComps, (crossEdges (α.U ∩ α.V) K'.1).card := by
          simp only [Target, Fintype.card_pi, Fintype.card_coe]
      _ = ∏ K' ∈ α.disconnComps, (crossEdges (α.U ∩ α.V) K').card :=
          Finset.prod_coe_sort α.disconnComps fun K' ↦ (crossEdges (α.U ∩ α.V) K').card
      _ ≤ ∏ K' ∈ α.disconnComps, (D_SoS * K'.card) :=
          Finset.prod_le_prod fun K' hK' ↦ hcross_card K' hK'
      _ ≤ ∏ K' ∈ α.disconnComps, (D_SoS * 2 ^ K'.card) :=
          Finset.prod_le_prod fun K' _ ↦
            Nat.mul_le_mul_left _ (Nat.lt_two_pow_self).le
      _ = D_SoS ^ α.disconnComps.card * 2 ^ (∑ K' ∈ α.disconnComps, K'.card) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
      _ ≤ D_SoS ^ (Finset.univ \ (α.U ∪ α.V)).card * 2 ^ (Finset.univ \ (α.U ∪ α.V)).card :=
          Nat.mul_le_mul (Nat.pow_le_pow_right hDS α.card_disconnComps_le_interior)
            (Nat.pow_le_pow_right (by norm_num) hsum_K)
      _ = (2 * D_SoS) ^ (Finset.univ \ (α.U ∪ α.V)).card := by
          rw [← mul_pow, mul_comm 2 D_SoS]
  -- Combine image count and fiber size:
  calc Gcore.card = ∑ I ∈ Img, (Gcore.filter fun σ ↦ f σ = I).card :=
        Finset.card_eq_sum_card_fiberwise fun σ hσ ↦ Finset.mem_image_of_mem f hσ
    _ ≤ ∑ _I ∈ Img, Fintype.card α.autGroup := Finset.sum_le_sum hfiber_le
    _ = Img.card * Fintype.card α.autGroup := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (2 * D_SoS) ^ (Finset.univ \ (α.U ∪ α.V)).card * Fintype.card α.autGroup :=
        Nat.mul_le_mul_right _ hImg_le

/-- **Sharp Frobenius bound for permissible shapes (zero `v^v` factor)**:
for any proper permissible shape `α` with `α.isolatedVerts = ∅` and `∀ e ∈ α.E, e ∉ α.F_miss`,
`E[tr(M_α M_αᵀ)] ≤ (2 D_SoS)^{|V \ (U ∪ V)|} * |Aut(α)| * n^{|V(α)|}`. -/
theorem frobenius_permissible_bound {n d D_SoS : ℕ} {p : ℝ}
    (hDS : 1 ≤ D_SoS) (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    (α : AugShape) (hperm : α.IsPermissibleShape D_SoS)
    (hF : ∀ e ∈ α.E, e ∉ α.F_miss) (hiso : α.isolatedVerts = ∅) :
    Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace (α.subGraphMatrix n d p ω * (α.subGraphMatrix n d p ω)ᵀ)) ≤
      ((2 * D_SoS : ℕ) : ℝ) ^ (Finset.univ \ (α.U ∪ α.V)).card *
        (Fintype.card α.autGroup : ℝ) * (n : ℝ) ^ α.v := by
  classical
  have hp1 : p < 1 := by linarith
  let B : ℝ := ((2 * D_SoS : ℕ) : ℝ) ^ (Finset.univ \ (α.U ∪ α.V)).card *
    (Fintype.card α.autGroup : ℝ) * (n : ℝ) ^ α.v
  have hB_nn : 0 ≤ B := by positivity
  -- Step 1: Bound `α.withMissingOnly (α.F_miss ∪ H)` for any `H ⊆ ⋃ Q_quasi`:
  have hbound_H : ∀ (H : Finset (NonDiagEdge α.v)),
      (∀ e ∈ H, ∃ T ∈ α.Q_quasi, e ∈ T) →
      Cslib.BitString.bernoulliAverage p (fun ω ↦
          Matrix.trace ((α.withMissingOnly (α.F_miss ∪ H)).subGraphMatrix n d p ω *
            ((α.withMissingOnly (α.F_miss ∪ H)).subGraphMatrix n d p ω)ᵀ)) ≤ B := by
    intro H hHsub
    let β := α.withMissingOnly (α.F_miss ∪ H)
    have hFH_disj : ∀ e ∈ α.edgeSupport, e ∉ α.F_miss ∪ H := fun e he hmem ↦ by
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact hF e (Multiset.mem_toFinset.mp he) h1
      · obtain ⟨T, hTQ, heT⟩ := hHsub e h2
        rw [hperm.2.2.2.2.2.2] at hTQ
        obtain ⟨K, _, rfl⟩ := Multiset.mem_map.mp hTQ
        exact (Finset.mem_sdiff.mp heT).2 he
    have hFH_loc : ∀ e ∈ α.F_miss ∪ H,
        e ∈ edgesInside α.U ∨ e ∈ edgesInside α.V ∨ ∃ u ∈ α.U ∩ α.V, u ∈ e.1 := fun e he ↦ by
      rcases Finset.mem_union.mp he with h1 | h2
      · rw [hperm.2.2.2.2.2.1] at h1
        rcases Finset.mem_union.mp h1 with hUV | hcr
        · rcases Finset.mem_union.mp hUV with hU | hV
          · exact Or.inl hU
          · exact Or.inr (Or.inl hV)
        · obtain ⟨⟨u, hu, hue⟩, _⟩ := mem_crossEdges.mp hcr
          exact Or.inr (Or.inr ⟨u, hu, hue⟩)
      · obtain ⟨T, hTQ, heT⟩ := hHsub e h2
        rw [hperm.2.2.2.2.2.2] at hTQ
        obtain ⟨K, _, rfl⟩ := Multiset.mem_map.mp hTQ
        obtain ⟨⟨u, hu, hue⟩, _⟩ := mem_crossEdges.mp (Finset.mem_sdiff.mp heT).1
        exact Or.inr (Or.inr ⟨u, hu, hue⟩)
    rw [bernoulliAverage_trace_subGraphMatrix']
    have hcard_emb : Fintype.card (Fin α.v ↪ Fin n) ≤ n ^ α.v := by
      have := Fintype.card_le_of_injective (fun φ : Fin α.v ↪ Fin n ↦ (φ : Fin α.v → Fin n))
        (fun _ _ h ↦ Function.Embedding.ext (congrFun h))
      simpa [Fintype.card_fun] using this
    let Gcore : Finset (Equiv.Perm (Fin α.v)) := Finset.univ.filter fun σ ↦
      α.U.map σ.toEmbedding = α.U ∧ α.V.map σ.toEmbedding = α.V ∧
      α.nonABEdges.map (mapNonDiagEdgeEmb σ.toEmbedding) = α.nonABEdges
    have hinner : ∀ φ₁ : Fin α.v ↪ Fin n,
        ∑ φ₂ : Fin α.v ↪ Fin n,
          (if β.U.card ≤ d ∧ β.V.card ≤ d ∧
              β.U.map φ₁ = β.U.map φ₂ ∧ β.V.map φ₁ = β.V.map φ₂ then
            Cslib.BitString.bernoulliAverage p (fun ω ↦
              (β.embed φ₁).weight p ω * (β.embed φ₂).weight p ω) else 0) ≤
        ((2 * D_SoS : ℕ) : ℝ) ^ (Finset.univ \ (α.U ∪ α.V)).card *
          (Fintype.card α.autGroup : ℝ) := by
      intro φ₁
      let Mset := Finset.univ.filter fun φ₂ : Fin α.v ↪ Fin n ↦
        ∃ σ ∈ Gcore, φ₂ = σ.toEmbedding.trans φ₁
      have hterm : ∀ φ₂ : Fin α.v ↪ Fin n,
          (if β.U.card ≤ d ∧ β.V.card ≤ d ∧
              β.U.map φ₁ = β.U.map φ₂ ∧ β.V.map φ₁ = β.V.map φ₂ then
            Cslib.BitString.bernoulliAverage p (fun ω ↦
              (β.embed φ₁).weight p ω * (β.embed φ₂).weight p ω) else 0) ≤
          if φ₂ ∈ Mset then 1 else 0 := by
        intro φ₂
        have hw : ∀ φ : Fin α.v ↪ Fin n, ∀ ω,
            (β.embed φ).weight p ω =
              pBiasedCharSet p (α.edgeSupport.map (mapNonDiagEdgeEmb φ)) ω *
                indSetIndicator ((α.F_miss ∪ H).map (mapNonDiagEdgeEmb φ)) ω := fun φ ω ↦ by
          rw [AugRibbon.weight_eq]
          change pBiasedCharMultiset p (α.E.map (mapNonDiagEdge φ)) ω *
              indSetIndicator ((α.F_miss ∪ H).map (mapNonDiagEdgeEmb φ)) ω *
              ((0 : Multiset (Finset (NonDiagEdge n))).map
                (fun S ↦ quasiIndicator p S ω)).prod = _
          simp only [Multiset.map_zero, Multiset.prod_zero, mul_one]
          congr 1
          have hEq : α.E.map (mapNonDiagEdge φ) =
            (α.edgeSupport.map (mapNonDiagEdgeEmb φ)).val := by
            have h1 : α.E = α.edgeSupport.val :=
              (Multiset.dedup_eq_self.mpr hperm.1).symm.trans (Multiset.toFinset_val _).symm
            rw [h1, Finset.map_val]; rfl
          rw [hEq]; exact pBiasedCharMultiset_val_eq_set _ _ _
        have hpair := bernoulliAverage_pair_proper_bound hp0 hp1
          (α.edgeSupport.map (mapNonDiagEdgeEmb φ₁)) ((α.F_miss ∪ H).map (mapNonDiagEdgeEmb φ₁))
          (α.edgeSupport.map (mapNonDiagEdgeEmb φ₂)) ((α.F_miss ∪ H).map (mapNonDiagEdgeEmb φ₂))
        by_cases hcond : β.U.card ≤ d ∧ β.V.card ≤ d ∧
            β.U.map φ₁ = β.U.map φ₂ ∧ β.V.map φ₁ = β.V.map φ₂
        · rw [ite_eq_left hcond]
          have hrew : (fun ω ↦ (β.embed φ₁).weight p ω * (β.embed φ₂).weight p ω) =
              (fun ω ↦ pBiasedCharSet p (α.edgeSupport.map (mapNonDiagEdgeEmb φ₁)) ω *
                indSetIndicator ((α.F_miss ∪ H).map (mapNonDiagEdgeEmb φ₁)) ω *
                (pBiasedCharSet p (α.edgeSupport.map (mapNonDiagEdgeEmb φ₂)) ω *
                  indSetIndicator ((α.F_miss ∪ H).map (mapNonDiagEdgeEmb φ₂)) ω)) :=
            funext fun ω ↦ by rw [hw φ₁ ω, hw φ₂ ω]
          rw [hrew]
          by_cases hM : φ₂ ∈ Mset
          · simp only [hM, ↓reduceIte]; exact le_trans (le_abs_self _) hpair.1
          · simp only [hM, ↓reduceIte]
            have hUeq : α.U.map φ₁ = α.U.map φ₂ := hcond.2.2.1
            have hVeq : α.V.map φ₁ = α.V.map φ₂ := hcond.2.2.2
            have hUVeq : (α.U ∩ α.V).map φ₁ = (α.U ∩ α.V).map φ₂ := by
              ext z; simp only [Finset.mem_map, Finset.mem_inter]
              constructor
              · rintro ⟨x, ⟨hxU, hxV⟩, rfl⟩
                obtain ⟨y₁, hy₁, h1⟩ := Finset.mem_map.mp (hUeq ▸ Finset.mem_map_of_mem φ₁ hxU)
                obtain ⟨y₂, hy₂, h2⟩ := Finset.mem_map.mp (hVeq ▸ Finset.mem_map_of_mem φ₁ hxV)
                exact ⟨y₁, ⟨hy₁, φ₂.injective (h1.trans h2.symm) ▸ hy₂⟩, h1⟩
              · rintro ⟨x, ⟨hxU, hxV⟩, rfl⟩
                obtain ⟨y₁, hy₁, h1⟩ := Finset.mem_map.mp (hUeq.symm ▸ Finset.mem_map_of_mem φ₂ hxU)
                obtain ⟨y₂, hy₂, h2⟩ := Finset.mem_map.mp (hVeq.symm ▸ Finset.mem_map_of_mem φ₂ hxV)
                exact ⟨y₁, ⟨hy₁, φ₁.injective (h1.trans h2.symm) ▸ hy₂⟩, h1⟩
            -- Helper: if `e ∈ α.nonABEdges`, then `φ₁(e) ∉ (F_miss ∪ H).map φ₂` (and symmetrically)
            have hnab_not_FH : ∀ (ψ₁ ψ₂ : Fin α.v ↪ Fin n),
                α.U.map ψ₁ = α.U.map ψ₂ → α.V.map ψ₁ = α.V.map ψ₂ →
                (α.U ∩ α.V).map ψ₁ = (α.U ∩ α.V).map ψ₂ →
                ∀ e ∈ α.nonABEdges,
                  mapNonDiagEdgeEmb ψ₁ e ∉ (α.F_miss ∪ H).map (mapNonDiagEdgeEmb ψ₂) := by
              intro ψ₁ ψ₂ hU12 hV12 hUV12 e he hmem
              obtain ⟨e', he'FH, hEq⟩ := Finset.mem_map.mp hmem
              have heS : e ∈ α.edgeSupport := (Finset.mem_inter.mp he).1
              have heN : e ∈ edgesInside α.nonABVerts := (Finset.mem_inter.mp he).2
              rcases hFH_loc e' he'FH with hU' | hV' | ⟨u', hu', hu'e⟩
              · have heU : e ∈ edgesInside α.U := mem_edgesInside.mpr fun x hx ↦ by
                  have h1 : ψ₁ x ∈ (mapNonDiagEdge ψ₁ e).1 :=
                    (mem_mapNonDiagEdge_iff ψ₁ e (ψ₁ x)).mpr ⟨x, hx, rfl⟩
                  have h2 : ψ₁ x ∈ (mapNonDiagEdge ψ₂ e').1 := by
                    have : mapNonDiagEdge ψ₂ e' = mapNonDiagEdge ψ₁ e := hEq; rwa [this]
                  obtain ⟨y, hy, hyEq⟩ := (mem_mapNonDiagEdge_iff ψ₂ e' (ψ₁ x)).mp h2
                  have hmemU : ψ₁ x ∈ α.U.map ψ₁ :=
                    hU12.symm ▸ hyEq ▸ Finset.mem_map_of_mem ψ₂ (mem_edgesInside.mp hU' y hy)
                  obtain ⟨z, hz, hzEq⟩ := Finset.mem_map.mp hmemU
                  exact ψ₁.injective hzEq ▸ hz
                exact hFH_disj e heS (Finset.mem_union_left _ (by
                  rw [hperm.2.2.2.2.2.1]
                  exact Finset.mem_union_left _ (Finset.mem_union_left _ heU)))
              · have heV : e ∈ edgesInside α.V := mem_edgesInside.mpr fun x hx ↦ by
                  have h1 : ψ₁ x ∈ (mapNonDiagEdge ψ₁ e).1 :=
                    (mem_mapNonDiagEdge_iff ψ₁ e (ψ₁ x)).mpr ⟨x, hx, rfl⟩
                  have h2 : ψ₁ x ∈ (mapNonDiagEdge ψ₂ e').1 := by
                    have : mapNonDiagEdge ψ₂ e' = mapNonDiagEdge ψ₁ e := hEq; rwa [this]
                  obtain ⟨y, hy, hyEq⟩ := (mem_mapNonDiagEdge_iff ψ₂ e' (ψ₁ x)).mp h2
                  have hmemV : ψ₁ x ∈ α.V.map ψ₁ :=
                    hV12.symm ▸ hyEq ▸ Finset.mem_map_of_mem ψ₂ (mem_edgesInside.mp hV' y hy)
                  obtain ⟨z, hz, hzEq⟩ := Finset.mem_map.mp hmemV
                  exact ψ₁.injective hzEq ▸ hz
                exact hFH_disj e heS (Finset.mem_union_left _ (by
                  rw [hperm.2.2.2.2.2.1]
                  exact Finset.mem_union_left _ (Finset.mem_union_right _ heV)))
              · have h1 : ψ₂ u' ∈ (mapNonDiagEdge ψ₂ e').1 :=
                  (mem_mapNonDiagEdge_iff ψ₂ e' (ψ₂ u')).mpr ⟨u', hu'e, rfl⟩
                have h2 : ψ₂ u' ∈ (mapNonDiagEdge ψ₁ e).1 := by
                  have : mapNonDiagEdge ψ₂ e' = mapNonDiagEdge ψ₁ e := hEq; rwa [← this]
                obtain ⟨x, hx, hxEq⟩ := (mem_mapNonDiagEdge_iff ψ₁ e (ψ₂ u')).mp h2
                have hmemUV : ψ₁ x ∈ (α.U ∩ α.V).map ψ₁ :=
                  hUV12.symm ▸ hxEq.symm ▸ Finset.mem_map_of_mem ψ₂ hu'
                obtain ⟨z, hz, hzEq⟩ := Finset.mem_map.mp hmemUV
                exact (Finset.mem_sdiff.mp (mem_edgesInside.mp heN x hx)).2 (ψ₁.injective hzEq ▸ hz)
            -- Case split on whether `Im(φ₂) ⊆ Im(φ₁)`:
            by_cases hall_im : ∀ x : Fin α.v, φ₂ x ∈ Finset.univ.map φ₁
            · -- Build `σ : Equiv.Perm (Fin α.v)` with `φ₂ = σ.toEmbedding.trans φ₁`:
              have hpre : ∀ x : Fin α.v, ∃ y : Fin α.v, φ₁ y = φ₂ x := fun x ↦ by
                obtain ⟨y, _, hEq⟩ := Finset.mem_map.mp (hall_im x); exact ⟨y, hEq⟩
              let σFun : Fin α.v → Fin α.v := fun x ↦ Classical.choose (hpre x)
              have hσspec : ∀ x, φ₁ (σFun x) = φ₂ x := fun x ↦ Classical.choose_spec (hpre x)
              have hσbij : Function.Bijective σFun :=
                (Fintype.bijective_iff_injective_and_card σFun).mpr
                  ⟨fun x₁ x₂ hEq ↦ φ₂.injective
                    ((hσspec x₁).symm.trans ((congrArg φ₁ hEq).trans (hσspec x₂))), rfl⟩
              let σ : Equiv.Perm (Fin α.v) := Equiv.ofBijective σFun hσbij
              have hφ2_eq : φ₂ = σ.toEmbedding.trans φ₁ :=
                Function.Embedding.ext fun x ↦ (hσspec x).symm
              have hσU : α.U.map σ.toEmbedding = α.U :=
                Finset.map_injective φ₁ (by rw [Finset.map_map, ← hφ2_eq, hUeq])
              have hσV : α.V.map σ.toEmbedding = α.V :=
                Finset.map_injective φ₁ (by rw [Finset.map_map, ← hφ2_eq, hVeq])
              -- Since `φ₂ ∉ Mset`, `σ ∉ Gcore`, so `α.nonABEdges.map φ₁ ≠ α.nonABEdges.map φ₂`!
              have hne_nab : α.nonABEdges.map (mapNonDiagEdgeEmb φ₁) ≠
                  α.nonABEdges.map (mapNonDiagEdgeEmb φ₂) := by
                intro hEq
                have hσnab : α.nonABEdges.map (mapNonDiagEdgeEmb σ.toEmbedding) = α.nonABEdges :=
                  Finset.map_injective (mapNonDiagEdgeEmb φ₁)
                    (by rw [Finset.map_map, mapNonDiagEdgeEmb_trans, ← hφ2_eq, hEq])
                exact hM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσU, hσV, hσnab⟩, hφ2_eq⟩)
              -- Find an edge in symmetric difference of `nonABEdges.map φ₁` and `nonABEdges.map
              -- φ₂`:
              have hsym_ex : (∃ e ∈ α.nonABEdges,
                    mapNonDiagEdgeEmb φ₁ e ∉ α.edgeSupport.map (mapNonDiagEdgeEmb φ₂)) ∨
                  (∃ e ∈ α.nonABEdges,
                    mapNonDiagEdgeEmb φ₂ e ∉ α.edgeSupport.map (mapNonDiagEdgeEmb φ₁)) := by
                by_contra hno; push Not at hno
                apply hne_nab; ext ed; simp only [Finset.mem_map]
                constructor
                · rintro ⟨e, he, rfl⟩
                  obtain ⟨e₂, he₂S, hEq⟩ := Finset.mem_map.mp (hno.1 e he)
                  refine ⟨e₂, Finset.mem_inter.mpr ⟨he₂S, mem_edgesInside.mpr fun x hx ↦
                    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxUV ↦ ?_⟩⟩, hEq⟩
                  have h1 : φ₂ x ∈ (mapNonDiagEdge φ₁ e).1 := by
                    have : mapNonDiagEdge φ₂ e₂ = mapNonDiagEdge φ₁ e := hEq
                    rw [← this]; exact (mem_mapNonDiagEdge_iff φ₂ e₂ (φ₂ x)).mpr ⟨x, hx, rfl⟩
                  obtain ⟨y, hy, hyEq⟩ := (mem_mapNonDiagEdge_iff φ₁ e (φ₂ x)).mp h1
                  have hmemUV : φ₁ y ∈ (α.U ∩ α.V).map φ₁ :=
                    hUVeq.symm ▸ hyEq.symm ▸ Finset.mem_map_of_mem φ₂ hxUV
                  obtain ⟨z, hz, hzEq⟩ := Finset.mem_map.mp hmemUV
                  exact (Finset.mem_sdiff.mp
                    (mem_edgesInside.mp (Finset.mem_inter.mp he).2 y hy)).2 (φ₁.injective hzEq ▸ hz)
                · rintro ⟨e, he, rfl⟩
                  obtain ⟨e₁, he₁S, hEq⟩ := Finset.mem_map.mp (hno.2 e he)
                  refine ⟨e₁, Finset.mem_inter.mpr ⟨he₁S, mem_edgesInside.mpr fun x hx ↦
                    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxUV ↦ ?_⟩⟩, hEq⟩
                  have h1 : φ₁ x ∈ (mapNonDiagEdge φ₂ e).1 := by
                    have : mapNonDiagEdge φ₁ e₁ = mapNonDiagEdge φ₂ e := hEq
                    rw [← this]; exact (mem_mapNonDiagEdge_iff φ₁ e₁ (φ₁ x)).mpr ⟨x, hx, rfl⟩
                  obtain ⟨y, hy, hyEq⟩ := (mem_mapNonDiagEdge_iff φ₂ e (φ₁ x)).mp h1
                  have hmemUV : φ₂ y ∈ (α.U ∩ α.V).map φ₂ :=
                    hUVeq ▸ hyEq.symm ▸ Finset.mem_map_of_mem φ₁ hxUV
                  obtain ⟨z, hz, hzEq⟩ := Finset.mem_map.mp hmemUV
                  exact (Finset.mem_sdiff.mp
                    (mem_edgesInside.mp (Finset.mem_inter.mp he).2 y hy)).2 (φ₂.injective hzEq ▸ hz)
              rcases hsym_ex with ⟨e, he, hnot2⟩ | ⟨e, he, hnot1⟩
              · have heS : e ∈ α.edgeSupport := (Finset.mem_inter.mp he).1
                have hnotF1 : mapNonDiagEdgeEmb φ₁ e ∉
                    (α.F_miss ∪ H).map (mapNonDiagEdgeEmb φ₁) := fun hm ↦ by
                  obtain ⟨e', he', hEq⟩ := Finset.mem_map.mp hm
                  exact hFH_disj e heS (((mapNonDiagEdgeEmb φ₁).injective hEq) ▸ he')
                exact (hpair.2 ⟨mapNonDiagEdgeEmb φ₁ e,
                  Or.inl ⟨Finset.mem_map_of_mem _ heS, hnot2⟩, hnotF1,
                  hnab_not_FH φ₁ φ₂ hUeq hVeq hUVeq e he⟩).le
              · have heS : e ∈ α.edgeSupport := (Finset.mem_inter.mp he).1
                have hnotF2 : mapNonDiagEdgeEmb φ₂ e ∉
                    (α.F_miss ∪ H).map (mapNonDiagEdgeEmb φ₂) := fun hm ↦ by
                  obtain ⟨e', he', hEq⟩ := Finset.mem_map.mp hm
                  exact hFH_disj e heS (((mapNonDiagEdgeEmb φ₂).injective hEq) ▸ he')
                exact (hpair.2 ⟨mapNonDiagEdgeEmb φ₂ e,
                  Or.inr ⟨Finset.mem_map_of_mem _ heS, hnot1⟩,
                  hnab_not_FH φ₂ φ₁ hUeq.symm hVeq.symm hUVeq.symm e he, hnotF2⟩).le
            · -- Some `x` has `φ₂ x ∉ Im(φ₁)`: since `isolatedVerts = ∅`, `x` has an edge `e ∈ α.E`
              push Not at hall_im
              obtain ⟨x, hxout⟩ := hall_im
              have hxU : x ∉ α.U := fun h ↦ hxout (by
                obtain ⟨y, _, hEq⟩ := Finset.mem_map.mp (hUeq.symm ▸ Finset.mem_map_of_mem φ₂ h)
                exact Finset.mem_map.mpr ⟨y, Finset.mem_univ _, hEq⟩)
              have hxV : x ∉ α.V := fun h ↦ hxout (by
                obtain ⟨y, _, hEq⟩ := Finset.mem_map.mp (hVeq.symm ▸ Finset.mem_map_of_mem φ₂ h)
                exact Finset.mem_map.mpr ⟨y, Finset.mem_univ _, hEq⟩)
              have hexE : ∃ e ∈ α.E, x ∈ e.1 := by
                by_contra hno; push Not at hno
                have hxI : x ∈ α.isolatedVerts :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxU, hxV, hno⟩
                rw [hiso] at hxI; exact Finset.notMem_empty _ hxI
              obtain ⟨e, heE, hxe⟩ := hexE
              let e2 := mapNonDiagEdgeEmb φ₂ e
              have hnot_in_φ1 : ∀ S : Finset (NonDiagEdge α.v),
                  e2 ∉ S.map (mapNonDiagEdgeEmb φ₁) := fun S hm ↦ by
                obtain ⟨e₁, _, hEq⟩ := Finset.mem_map.mp hm
                have hmem1 : φ₂ x ∈ (mapNonDiagEdge φ₁ e₁).1 := by
                  have hEq' : mapNonDiagEdge φ₁ e₁ = e2 := hEq
                  rw [hEq']; exact (mem_mapNonDiagEdge_iff φ₂ e (φ₂ x)).mpr ⟨x, hxe, rfl⟩
                obtain ⟨y, _, hyEq⟩ := (mem_mapNonDiagEdge_iff φ₁ e₁ (φ₂ x)).mp hmem1
                exact hxout (Finset.mem_map.mpr ⟨y, Finset.mem_univ _, hyEq⟩)
              have hnotF2 : e2 ∉ (α.F_miss ∪ H).map (mapNonDiagEdgeEmb φ₂) := fun hm ↦ by
                obtain ⟨e', he', hEq⟩ := Finset.mem_map.mp hm
                exact hFH_disj e (Multiset.mem_toFinset.mpr heE)
                  (((mapNonDiagEdgeEmb φ₂).injective hEq) ▸ he')
              exact (hpair.2 ⟨e2,
                Or.inr ⟨Finset.mem_map_of_mem _ (Multiset.mem_toFinset.mpr heE),
                  hnot_in_φ1 α.edgeSupport⟩,
                hnot_in_φ1 (α.F_miss ∪ H), hnotF2⟩).le
        · rw [ite_eq_right hcond]; split_ifs <;> norm_num
      have hM_card : Mset.card ≤ Gcore.card := by
        have hsub : Mset ⊆ Gcore.image (fun σ ↦ σ.toEmbedding.trans φ₁) := fun φ₂ hφ₂ ↦ by
          obtain ⟨σ, hσ, rfl⟩ := (Finset.mem_filter.mp hφ₂).2
          exact Finset.mem_image_of_mem _ hσ
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      calc _ ≤ ∑ φ₂ : Fin α.v ↪ Fin n, (if φ₂ ∈ Mset then (1 : ℝ) else 0) :=
              Finset.sum_le_sum fun φ₂ _ ↦ hterm φ₂
        _ = (Mset.card : ℝ) := by simp
        _ ≤ (Gcore.card : ℝ) := by exact_mod_cast hM_card
        _ ≤ ((2 * D_SoS : ℕ) : ℝ) ^ (Finset.univ \ (α.U ∪ α.V)).card *
              (Fintype.card α.autGroup : ℝ) := by
            exact_mod_cast card_core_perm_le hDS hperm
    calc ∑ φ₁ : Fin α.v ↪ Fin n, _
        ≤ ∑ _φ₁ : Fin α.v ↪ Fin n,
            (((2 * D_SoS : ℕ) : ℝ) ^ (Finset.univ \ (α.U ∪ α.V)).card *
              (Fintype.card α.autGroup : ℝ)) := Finset.sum_le_sum fun φ₁ _ ↦ hinner φ₁
      _ = (Fintype.card (Fin α.v ↪ Fin n) : ℝ) *
            (((2 * D_SoS : ℕ) : ℝ) ^ (Finset.univ \ (α.U ∪ α.V)).card *
              (Fintype.card α.autGroup : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ((n : ℝ) ^ α.v) * (((2 * D_SoS : ℕ) : ℝ) ^ (Finset.univ \ (α.U ∪ α.V)).card *
            (Fintype.card α.autGroup : ℝ)) := by
          gcongr; exact_mod_cast hcard_emb
      _ = B := by dsimp only [B]; ring
  -- Step 2: Expand `α.Q_quasi` into convex combination and apply `frobenius_trick_second_part`:
  obtain ⟨κ, w, hw_nn, hw_sum, hw_sub, hw_eq⟩ :=
    quasiIndicator_multiset_convex_comb (ι := NonDiagEdge α.v) hp0 hp12 α.Q_quasi
  let matH : Finset (NonDiagEdge α.v) → (NonDiagEdge n → Bool) →
      Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ := fun H ω ↦
    w H • (α.withMissingOnly (α.F_miss ∪ H)).subGraphMatrix n d p ω
  have hdecomp : ∀ ω : NonDiagEdge n → Bool,
      α.subGraphMatrix n d p ω = ∑ H ∈ κ, matH H ω := fun ω ↦ by
    ext I J
    have hL : α.subGraphMatrix n d p ω I J =
        ∑ φ : Fin α.v ↪ Fin n,
          if I.1 = α.U.map φ ∧ J.1 = α.V.map φ then (α.embed φ).weight p ω else 0 := by
      simp only [AugShape.subGraphMatrix_eq_sum, Matrix.sum_apply,
        AugRibbon.subMatrix_apply_eq]; rfl
    have hR : (∑ H ∈ κ, matH H ω) I J =
        ∑ H ∈ κ, ∑ φ : Fin α.v ↪ Fin n,
          w H * (if I.1 = α.U.map φ ∧ J.1 = α.V.map φ then
            ((α.withMissingOnly (α.F_miss ∪ H)).embed φ).weight p ω else 0) := by
      simp only [Matrix.sum_apply, matH, Matrix.smul_apply, smul_eq_mul,
        AugShape.subGraphMatrix_eq_sum,
        AugRibbon.subMatrix_apply_eq]
      refine Finset.sum_congr rfl fun H _ ↦ ?_
      rw [Finset.mul_sum]; rfl
    rw [hL, hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    by_cases hIJ : I.1 = α.U.map φ ∧ J.1 = α.V.map φ
    · simp only [hIJ, and_self, ↓reduceIte, AugRibbon.weight_eq,
        AugShape.embed_E, AugShape.embed_F_miss, AugShape.embed_Q_quasi]
      let ωφ : NonDiagEdge α.v → Bool := fun e ↦ ω (mapNonDiagEdge φ e)
      have hQ_pull : ((α.Q_quasi.map fun S ↦ S.map (mapNonDiagEdgeEmb φ)).map
            fun S ↦ quasiIndicator p S ω).prod =
          (α.Q_quasi.map fun S ↦ quasiIndicator p S ωφ).prod := by
        rw [Multiset.map_map]; congr 1
        exact Multiset.map_congr rfl fun S _ ↦ quasiIndicator_map p (mapNonDiagEdgeEmb φ) S ω
      rw [hQ_pull, hw_eq ωφ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun H _ ↦ ?_
      have hind_eq : indSetIndicator ((α.F_miss ∪ H).map (mapNonDiagEdgeEmb φ)) ω =
          indSetIndicator (α.F_miss.map (mapNonDiagEdgeEmb φ)) ω * indSetIndicator H ωφ := by
        rw [Finset.map_union, indSetIndicator_eq_ite, indSetIndicator_eq_ite,
          indSetIndicator_eq_ite]
        have hH_iff : (∀ ed ∈ H.map (mapNonDiagEdgeEmb φ), ω ed = false) ↔
            (∀ e ∈ H, ωφ e = false) := by
          simp only [Finset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]; rfl
        by_cases h1 : ∀ ed ∈ α.F_miss.map (mapNonDiagEdgeEmb φ), ω ed = false <;>
          by_cases h2 : ∀ e ∈ H, ωφ e = false
        · rw [ite_eq_left h1, ite_eq_left h2,
            ite_eq_left (fun ed hed ↦ (Finset.mem_union.mp hed).elim (h1 ed) ((hH_iff.mpr h2) ed)),
            mul_one]
        · rw [ite_eq_left h1, ite_eq_right h2,
            ite_eq_right (fun h ↦ h2 (hH_iff.mp fun ed hed ↦ h ed (Finset.mem_union_right _ hed))),
            mul_zero]
        · rw [ite_eq_right h1, ite_eq_left h2,
            ite_eq_right (fun h ↦ h1 fun ed hed ↦ h ed (Finset.mem_union_left _ hed)), zero_mul]
        · rw [ite_eq_right h1, ite_eq_right h2,
            ite_eq_right (fun h ↦ h1 fun ed hed ↦ h ed (Finset.mem_union_left _ hed)), zero_mul]
      change _ = w H * (pBiasedCharMultiset p (α.E.map (mapNonDiagEdge φ)) ω *
          indSetIndicator ((α.F_miss ∪ H).map (mapNonDiagEdgeEmb φ)) ω *
          ((0 : Multiset (Finset (NonDiagEdge n))).map
            (fun S ↦ quasiIndicator p S ω)).prod)
      simp only [Multiset.map_zero, Multiset.prod_zero, mul_one]
      rw [hind_eq]; ring
    · simp [hIJ]
  have hrew_tr : (fun ω ↦ Matrix.trace (α.subGraphMatrix n d p ω * (α.subGraphMatrix n d p ω)ᵀ)) =
      (fun ω ↦ Matrix.trace ((∑ H ∈ κ, matH H ω) * (∑ H ∈ κ, matH H ω)ᵀ)) :=
    funext fun ω ↦ by rw [hdecomp ω]
  rw [hrew_tr]
  have hfrob2 := frobenius_trick_second_part (Ω := NonDiagEdge n → Bool)
    (w := fun ω ↦ Cslib.BitString.bernoulliWeight p ω)
    (fun ω ↦ by
      unfold Cslib.BitString.bernoulliWeight
      exact Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith)
    κ matH
  have hH_le : ∀ H ∈ κ,
      Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace (matH H ω * (matH H ω)ᵀ))) ≤ w H * Real.sqrt B := by
    intro H hH
    have htr_smul : ∀ ω, Matrix.trace (matH H ω * (matH H ω)ᵀ) =
        (w H) ^ 2 * Matrix.trace ((α.withMissingOnly (α.F_miss ∪ H)).subGraphMatrix n d p ω *
          ((α.withMissingOnly (α.F_miss ∪ H)).subGraphMatrix n d p ω)ᵀ) := fun ω ↦ by
      simp only [matH, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.trace_smul, smul_eq_mul, sq]
    have havg_smul : Cslib.BitString.bernoulliAverage p (fun ω ↦
          Matrix.trace (matH H ω * (matH H ω)ᵀ)) =
        (w H) ^ 2 * Cslib.BitString.bernoulliAverage p (fun ω ↦
          Matrix.trace ((α.withMissingOnly (α.F_miss ∪ H)).subGraphMatrix n d p ω *
            ((α.withMissingOnly (α.F_miss ∪ H)).subGraphMatrix n d p ω)ᵀ)) := by
      simp_rw [htr_smul]; unfold Cslib.BitString.bernoulliAverage
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [havg_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hw_nn H hH)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hbound_H H (hw_sub H hH))) (hw_nn H hH)
  have hsum_le : ∑ H ∈ κ, Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace (matH H ω * (matH H ω)ᵀ))) ≤ Real.sqrt B := by
    calc ∑ H ∈ κ, _
        ≤ ∑ H ∈ κ, w H * Real.sqrt B := Finset.sum_le_sum hH_le
      _ = (∑ H ∈ κ, w H) * Real.sqrt B := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * Real.sqrt B := mul_le_mul_of_nonneg_right hw_sum (Real.sqrt_nonneg _)
      _ = Real.sqrt B := one_mul _
  calc Cslib.BitString.bernoulliAverage p (fun ω ↦
          Matrix.trace ((∑ H ∈ κ, matH H ω) * (∑ H ∈ κ, matH H ω)ᵀ))
      ≤ (∑ H ∈ κ, Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
          Matrix.trace (matH H ω * (matH H ω)ᵀ)))) ^ 2 := hfrob2
    _ ≤ (Real.sqrt B) ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
        hsum_le 2
    _ = B := Real.sq_sqrt hB_nn

/-- **Sharp permissible-shape Frobenius decay corollary (`cor:frobenius-norm-trick`, no `v^v`)**:
for any proper permissible shape `α` with `α.isolatedVerts = ∅` and `∀ e ∈ α.E, e ∉ α.F_miss`,
`((k / n)^{w(α)} * (√(p / (1 - p)))^{|E(α)|}) * √(E[tr(M_α M_αᵀ)]) / |Aut(α)| ≤
  (k * √(n * p) / n)^{w(α)} * (√(n * p))^{(|U| + |V|) / 2} *
  (√(p / (1 - p)))^{|E(α)| - |V(α)|} * (√2)^{|V(α)|} * (√(2 D_SoS))^{|V \ (U ∪ V)|}`. -/
theorem frobenius_permissible_decay {n d D_SoS : ℕ} {p k : ℝ}
    (hn : 1 ≤ n) (hDS : 1 ≤ D_SoS) (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hk : 0 ≤ k)
    (α : AugShape) (hperm : α.IsPermissibleShape D_SoS)
    (hF : ∀ e ∈ α.E, e ∉ α.F_miss) (hiso : α.isolatedVerts = ∅) :
    ((k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card) *
      Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace (α.subGraphMatrix n d p ω * (α.subGraphMatrix n d p ω)ᵀ))) /
        (Fintype.card α.autGroup : ℝ) ≤
      (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)) ^ α.vertexExcess *
        (Real.sqrt ((n : ℝ) * p)) ^ (((α.U.card + α.V.card : ℕ) : ℝ) / 2) *
        (Real.sqrt (p / (1 - p))) ^ ((α.E.card : ℤ) - (α.v : ℤ)) *
        (Real.sqrt 2) ^ α.v *
        (Real.sqrt ((2 * D_SoS : ℕ) : ℝ)) ^ (Finset.univ \ (α.U ∪ α.V)).card := by
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have haut_ge1 : (1 : ℝ) ≤ (Fintype.card α.autGroup : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(1 : α.autGroup)⟩
  have haut_pos : (0 : ℝ) < (Fintype.card α.autGroup : ℝ) := by linarith
  have hfrob := frobenius_permissible_bound (n := n) (d := d) hDS hp0 hp12 α hperm hF hiso
  have hsqrt_aut : Real.sqrt (Fintype.card α.autGroup : ℝ) / (Fintype.card α.autGroup : ℝ) ≤ 1 := by
    rw [div_le_one haut_pos]
    exact (Real.sqrt_le_left haut_pos.le).mpr (by nlinarith)
  have hsqrt_pow : ∀ (x : ℝ) (m : ℕ), 0 ≤ x → Real.sqrt (x ^ m) = (Real.sqrt x) ^ m := by
    intro x m hx
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx _), ih, pow_succ]
  have hsqrt_frob : Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace (α.subGraphMatrix n d p ω * (α.subGraphMatrix n d p ω)ᵀ))) /
        (Fintype.card α.autGroup : ℝ) ≤
      (Real.sqrt (n : ℝ)) ^ α.v *
        (Real.sqrt ((2 * D_SoS : ℕ) : ℝ)) ^ (Finset.univ \ (α.U ∪ α.V)).card := by
    have h1 := Real.sqrt_le_sqrt hfrob
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      hsqrt_pow _ _ (Nat.cast_nonneg _), hsqrt_pow _ _ (Nat.cast_nonneg _)] at h1
    calc Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
            Matrix.trace (α.subGraphMatrix n d p ω * (α.subGraphMatrix n d p ω)ᵀ))) /
            (Fintype.card α.autGroup : ℝ)
        ≤ (Real.sqrt ((2 * D_SoS : ℕ) : ℝ) ^ (Finset.univ \ (α.U ∪ α.V)).card *
            Real.sqrt (Fintype.card α.autGroup : ℝ) * (Real.sqrt (n : ℝ)) ^ α.v) /
            (Fintype.card α.autGroup : ℝ) := div_le_div_of_nonneg_right h1 haut_pos.le
      _ = (Real.sqrt (n : ℝ)) ^ α.v *
            (Real.sqrt ((2 * D_SoS : ℕ) : ℝ)) ^ (Finset.univ \ (α.U ∪ α.V)).card *
            (Real.sqrt (Fintype.card α.autGroup : ℝ) / (Fintype.card α.autGroup : ℝ)) := by ring
      _ ≤ (Real.sqrt (n : ℝ)) ^ α.v *
            (Real.sqrt ((2 * D_SoS : ℕ) : ℝ)) ^ (Finset.univ \ (α.U ∪ α.V)).card * 1 :=
          mul_le_mul_of_nonneg_left hsqrt_aut (by positivity)
      _ = _ := mul_one _
  have hbase_pos : 0 < Real.sqrt (p / (1 - p)) := Real.sqrt_pos.mpr (div_pos hp0 h1p)
  have hinv1p : Real.sqrt (p / (1 - p)) ≤ Real.sqrt p * Real.sqrt 2 := by
    rw [← Real.sqrt_mul hp0.le]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ h1p]; nlinarith
  have hE_split : (Real.sqrt (p / (1 - p))) ^ α.E.card =
      (Real.sqrt (p / (1 - p))) ^ α.v *
        (Real.sqrt (p / (1 - p))) ^ ((α.E.card : ℤ) - (α.v : ℤ)) := by
    rw [← zpow_natCast, ← zpow_natCast _ α.v, ← zpow_add₀ hbase_pos.ne']
    congr 1; ring
  have hnp_split : (Real.sqrt (n : ℝ)) ^ α.v * (Real.sqrt p) ^ α.v =
      (Real.sqrt ((n : ℝ) * p)) ^ α.vertexExcess *
        (Real.sqrt ((n : ℝ) * p)) ^ (((α.U.card + α.V.card : ℕ) : ℝ) / 2) := by
    rw [← mul_pow, ← Real.sqrt_mul hn_pos.le, ← Real.rpow_natCast,
      ← Real.rpow_add (Real.sqrt_pos.mpr (mul_pos hn_pos hp0))]
    congr 1; simp only [AugShape.vertexExcess_eq]; ring
  have hk_comb : (k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt ((n : ℝ) * p)) ^ α.vertexExcess =
      (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)) ^ α.vertexExcess := by
    rw [← Real.mul_rpow (div_nonneg hk hn_pos.le) (Real.sqrt_nonneg _)]
    congr 1; ring
  calc ((k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card) *
        Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
          Matrix.trace (α.subGraphMatrix n d p ω * (α.subGraphMatrix n d p ω)ᵀ))) /
          (Fintype.card α.autGroup : ℝ)
      = ((k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card) *
          (Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
            Matrix.trace (α.subGraphMatrix n d p ω * (α.subGraphMatrix n d p ω)ᵀ))) /
            (Fintype.card α.autGroup : ℝ)) := by ring
    _ ≤ ((k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card) *
          ((Real.sqrt (n : ℝ)) ^ α.v *
            (Real.sqrt ((2 * D_SoS : ℕ) : ℝ)) ^ (Finset.univ \ (α.U ∪ α.V)).card) :=
        mul_le_mul_of_nonneg_left hsqrt_frob (by positivity)
    _ = (k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (n : ℝ)) ^ α.v *
          (Real.sqrt (p / (1 - p))) ^ α.v *
          (Real.sqrt (p / (1 - p))) ^ ((α.E.card : ℤ) - (α.v : ℤ)) *
          (Real.sqrt ((2 * D_SoS : ℕ) : ℝ)) ^ (Finset.univ \ (α.U ∪ α.V)).card := by
        rw [hE_split]; ring
    _ ≤ (k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (n : ℝ)) ^ α.v *
          (Real.sqrt p * Real.sqrt 2) ^ α.v *
          (Real.sqrt (p / (1 - p))) ^ ((α.E.card : ℤ) - (α.v : ℤ)) *
          (Real.sqrt ((2 * D_SoS : ℕ) : ℝ)) ^ (Finset.univ \ (α.U ∪ α.V)).card := by
        have hv_le := pow_le_pow_left₀ (Real.sqrt_nonneg _) hinv1p α.v
        gcongr
    _ = ((k / (n : ℝ)) ^ α.vertexExcess * ((Real.sqrt (n : ℝ)) ^ α.v * (Real.sqrt p) ^ α.v)) *
          (Real.sqrt (p / (1 - p))) ^ ((α.E.card : ℤ) - (α.v : ℤ)) *
          (Real.sqrt 2) ^ α.v *
          (Real.sqrt ((2 * D_SoS : ℕ) : ℝ)) ^ (Finset.univ \ (α.U ∪ α.V)).card := by
        rw [mul_pow]; ring
    _ = (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)) ^ α.vertexExcess *
          (Real.sqrt ((n : ℝ) * p)) ^ (((α.U.card + α.V.card : ℕ) : ℝ) / 2) *
          (Real.sqrt (p / (1 - p))) ^ ((α.E.card : ℤ) - (α.v : ℤ)) *
          (Real.sqrt 2) ^ α.v *
          (Real.sqrt ((2 * D_SoS : ℕ) : ℝ)) ^ (Finset.univ \ (α.U ∪ α.V)).card := by
        rw [hnp_split, ← mul_assoc, hk_comb]

end Papers.arxiv_2111_09250
