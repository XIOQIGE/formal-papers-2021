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

public import Papers.arxiv_2111_09250.ShapeCounting
public import Papers.arxiv_2111_09250.BFSOrder

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BFS Shape Counting Bound (`psdness.tex:1188-1203`)

Formalization of `shape_count_bound_bfs` (`psdness.tex:1188-1203`): distance-layered BFS
spanning-forest encoding bounding pairwise non-isomorphic permissible shapes with parameters
`(v, e, k)`.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix
open scoped BigOperators

/-! ### Lemma 2: BFS shape count (`psdness.tex:1188-1203`) -/

/-- Source vertex index decoded for edge `t` from the stars-and-bars `degCode`. -/
private noncomputable def decodeBFSSrc {v e : ℕ}
    (degCode : Fin (v + e - 1) → Bool)
    (htp : (Finset.univ.filter fun p ↦ degCode p = true).card = e) (t : Fin e) : ℕ :=
  ((Finset.univ.filter fun p ↦ degCode p = true).orderIsoOfFin htp t).1.1 - t.1

/-- Destination vertex index decoded for edge `t` from `(s₀, specialDest, isTree, earlyDest,
lateDest)`. -/
private noncomputable def decodeBFSDst {D_SoS v e k C : ℕ} (s₀ : ℕ)
    (specialDest : Finset (Fin v)) (isTree : Fin e → Bool)
    (earlyDest : Fin ((C + 2) * D_SoS) → Fin ((C + 4) * D_SoS))
    (lateDest : Fin (e + k - v - C * D_SoS) → Fin v) (t : Fin e) : ℕ := by
  classical
  let specOrd : Fin specialDest.card ≃o specialDest := specialDest.orderIsoOfFin rfl
  let treeCnt : ℕ := (Finset.univ.filter fun t' : Fin e ↦ t'.1 < t.1 ∧ isTree t' = true).card
  let ntCnt : ℕ := (Finset.univ.filter fun t' : Fin e ↦ t'.1 < t.1 ∧ isTree t' = false).card
  exact if isTree t then s₀ + treeCnt
    else if hnt : ntCnt < (C + 2) * D_SoS then
      let idx := (earlyDest ⟨ntCnt, hnt⟩).1
      if hidx : idx < specialDest.card then (specOrd ⟨idx, hidx⟩).1.1 else 0
    else if hlate : ntCnt - (C + 2) * D_SoS < e + k - v - C * D_SoS then
      (lateDest ⟨ntCnt - (C + 2) * D_SoS, hlate⟩).1
    else 0

/-- Closed-form decoder for the BFS shape code (`psdness.tex:1188-1203`): reconstructs `(U, V, E)`
on `Fin (r + v)` from `(u₁, v₁, attach, specialDest, degCode, isTree, earlyDest, lateDest)`. -/
private noncomputable def decodeBFSShape {D_SoS v e k C : ℕ} (r : ℕ)
    (u₁ v₁ : ℕ) (attach : Fin k → Fin (D_SoS + 1))
    (specialDest : Finset (Fin v))
    (degCode : Fin (v + e - 1) → Bool)
    (isTree : Fin e → Bool)
    (earlyDest : Fin ((C + 2) * D_SoS) → Fin ((C + 4) * D_SoS))
    (lateDest : Fin (e + k - v - C * D_SoS) → Fin v) :
    Finset (Fin (r + v)) × Finset (Fin (r + v)) × Multiset (NonDiagEdge (r + v)) := by
  classical
  let s₀ : ℕ := u₁ + v₁ + k
  let inAB : Finset (Fin (r + v)) := Finset.univ.filter fun x : Fin (r + v) ↦ x.1 < r
  let liftV : Fin v ↪ Fin (r + v) :=
    ⟨fun j ↦ ⟨r + j.1, by omega⟩, fun j₁ j₂ h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp only at this; omega)⟩
  let uNonAB : Finset (Fin (r + v)) :=
    (Finset.univ.filter fun j : Fin v ↦ j.1 < u₁).map liftV
  let vNonAB : Finset (Fin (r + v)) :=
    (Finset.univ.filter fun j : Fin v ↦ u₁ ≤ j.1 ∧ j.1 < u₁ + v₁).map liftV
  let incEdges : Finset (NonDiagEdge (r + v)) :=
    (Finset.univ : Finset (Fin k)).biUnion fun t ↦
      if ht : (attach t).1 < r ∧ u₁ + v₁ + t.1 < v then
        let a0 : Fin (r + v) := ⟨(attach t).1, by omega⟩
        let w0 : Fin (r + v) := liftV ⟨u₁ + v₁ + t.1, ht.2⟩
        have hne : a0 ≠ w0 := fun hEq ↦ by
          have := congrArg Fin.val hEq
          change (attach t).1 = r + (u₁ + v₁ + t.1) at this; omega
        {⟨s(a0, w0), Sym2.mk_isDiag_iff.not.mpr hne⟩}
      else ∅
  let truePos : Finset (Fin (v + e - 1)) := Finset.univ.filter fun p ↦ degCode p = true
  let nabEdges : Finset (NonDiagEdge (r + v)) :=
    if htp : truePos.card = e then
      (Finset.univ : Finset (Fin e)).biUnion fun t ↦
        let srcNat : ℕ := decodeBFSSrc degCode htp t
        let dstNat : ℕ := decodeBFSDst s₀ specialDest isTree earlyDest lateDest t
        if hok : srcNat < v ∧ dstNat < v ∧ srcNat ≠ dstNat then
          let u0 : Fin (r + v) := liftV ⟨srcNat, hok.1⟩
          let w0 : Fin (r + v) := liftV ⟨dstNat, hok.2.1⟩
          have hne : u0 ≠ w0 := fun hEq ↦ hok.2.2 (by
            have := congrArg Fin.val hEq
            change r + srcNat = r + dstNat at this; omega)
          {⟨s(u0, w0), Sym2.mk_isDiag_iff.not.mpr hne⟩}
        else ∅
    else ∅
  exact (inAB ∪ uNonAB, inAB ∪ vNonAB, (incEdges ∪ nabEdges).val)

/-- **Lemma (`psdness.tex:1188-1203`)**:
BFS / distance-layered spanning-forest shape count bound: for all `D_SoS ≥ 1`, `v ≥ 1`, and
`e, k, C : ℕ`, any finite set `𝒮` of pairwise non-isomorphic permissible shapes of degree `≤ D_SoS`
with `|nonABVerts| = v`, `|nonABEdges| = e`, `|disconnComps| = k` has cardinality at most
`2 * (D_SoS + 1) ^ (k + 1) * 8 ^ v * 4 ^ e * ((C + 4) * D_SoS) ^ ((C + 2) * D_SoS) *
  v ^ (e + k - v - C * D_SoS)`. -/
theorem shape_count_bound_bfs {D_SoS v e k C : ℕ} (hD : 1 ≤ D_SoS) (hv : 1 ≤ v)
    (𝒮 : Finset AugShape)
    (hperm : ∀ α ∈ 𝒮, α.IsPermissibleShape D_SoS)
    (hnoniso : ∀ α ∈ 𝒮, ∀ β ∈ 𝒮, α.IsIso β → α = β)
    (hpar : ∀ α ∈ 𝒮, α.nonABVerts.card = v ∧ α.nonABEdges.card = e ∧ α.disconnComps.card = k) :
    𝒮.card ≤
      2 * (D_SoS + 1) ^ (k + 1) * 8 ^ v * 4 ^ e *
        ((C + 4) * D_SoS) ^ ((C + 2) * D_SoS) * v ^ (e + k - v - C * D_SoS) := by
  classical
  let UVPairs := Finset.univ.filter fun p : Fin (v + 1) × Fin (v + 1) ↦ p.1.1 + p.2.1 ≤ v
  let Code := Fin (D_SoS + 1) × UVPairs × (Fin k → Fin (D_SoS + 1)) × Finset (Fin v) ×
    (Fin (v + e - 1) → Bool) × (Fin e → Bool) ×
    (Fin ((C + 2) * D_SoS) → Fin ((C + 4) * D_SoS)) ×
    (Fin (e + k - v - C * D_SoS) → Fin v)
  have hcard_code : Fintype.card Code ≤
      2 * (D_SoS + 1) ^ (k + 1) * 8 ^ v * 4 ^ e *
        ((C + 4) * D_SoS) ^ ((C + 2) * D_SoS) * v ^ (e + k - v - C * D_SoS) := by
    simp only [Code, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_pi,
      Fintype.card_finset, Fintype.card_bool, Finset.prod_const, Finset.card_univ]
    have huv := card_uvPairs_le hv
    have h2ve : 2 ^ (v + e - 1) ≤ 2 ^ v * 2 ^ e := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h8v : 2 ^ v * 2 ^ v * 2 ^ v = 8 ^ v := by
      rw [← mul_pow, ← mul_pow]; norm_num
    have h4e : 2 ^ e * 2 ^ e = 4 ^ e := by
      rw [← mul_pow]; norm_num
    calc (D_SoS + 1) * (UVPairs.card * ((D_SoS + 1) ^ k * (2 ^ v *
            (2 ^ (v + e - 1) * (2 ^ e * (((C + 4) * D_SoS) ^ ((C + 2) * D_SoS) *
              v ^ (e + k - v - C * D_SoS)))))))
        ≤ (D_SoS + 1) * ((2 * 2 ^ v) * ((D_SoS + 1) ^ k * (2 ^ v *
            ((2 ^ v * 2 ^ e) * (2 ^ e * (((C + 4) * D_SoS) ^ ((C + 2) * D_SoS) *
              v ^ (e + k - v - C * D_SoS))))))) := by gcongr
      _ = 2 * ((D_SoS + 1) * (D_SoS + 1) ^ k) * (2 ^ v * 2 ^ v * 2 ^ v) * (2 ^ e * 2 ^ e) *
            ((C + 4) * D_SoS) ^ ((C + 2) * D_SoS) * v ^ (e + k - v - C * D_SoS) := by ring
      _ = _ := by rw [← pow_succ', h8v, h4e]
  -- Encode each `α ∈ 𝒮` into `Code`!
  have henc : ∀ α ∈ 𝒮, ∃ c : Code,
      let r := c.1.1
      let u₁ := c.2.1.1.1.1
      let v₁ := c.2.1.1.2.1
      let dec := decodeBFSShape (D_SoS := D_SoS) (v := v) (e := e) (k := k) (C := C)
        r u₁ v₁ c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2
      ∃ eα : Fin α.v ≃ Fin (r + v),
        α.U.map eα.toEmbedding = dec.1 ∧
        α.V.map eα.toEmbedding = dec.2.1 ∧
        α.E.map (mapNonDiagEdge eα.toEmbedding) = dec.2.2 := by
    intro α hα
    have hp := hperm α hα
    obtain ⟨hvα, heα, hkα⟩ := hpar α hα
    have hprops := AugShape.disconnComps_props α
    set r := (α.U ∩ α.V).card
    have hr_le : r ≤ D_SoS := (Finset.card_le_card Finset.inter_subset_left).trans hp.2.1
    let eAB : ↥(α.U ∩ α.V) ≃ Fin r := (α.U ∩ α.V).equivFin
    -- Index `α.nonABVerts` arbitrarily by `Fin v` first to build `G_v` on `Fin v`.
    let eNab0 : Fin v ≃ α.nonABVerts := (α.nonABVerts.equivFin.trans (finCongr hvα)).symm
    let Gv : SimpleGraph (Fin v) :=
      { Adj := fun a b ↦ α.nonABGraph.Adj (eNab0 a).1 (eNab0 b).1
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun a h ↦ α.nonABGraph.ne_of_adj h rfl⟩ }
    -- Root set `R₀` in `Fin v`: images of `U \ V`, `V \ U`, and `W_attach = {wVert t | t : Fin k}`!
    let compEquiv : Fin k ≃ α.disconnComps :=
      (α.disconnComps.equivFin.trans (finCongr hkα)).symm
    let aVert : Fin k → Fin α.v := fun t ↦
      Classical.choose (hp.exists_unique_attach (compEquiv t).2)
    let wVert : Fin k → Fin α.v := fun t ↦
      Classical.choose (Classical.choose_spec (hp.exists_unique_attach (compEquiv t).2)).2
    have ha_mem : ∀ t, aVert t ∈ α.U ∩ α.V := fun t ↦
      (Classical.choose_spec (hp.exists_unique_attach (compEquiv t).2)).1
    have hw_mem : ∀ t, wVert t ∈ (compEquiv t).1 := fun t ↦
      (Classical.choose_spec (Classical.choose_spec
        (hp.exists_unique_attach (compEquiv t).2)).2).1
    have hattach_eq : ∀ t, ∃ hne : aVert t ≠ wVert t,
        α.edgeSupport ∩ crossEdges (α.U ∩ α.V) (compEquiv t).1 =
          {⟨s(aVert t, wVert t), Sym2.mk_isDiag_iff.not.mpr hne⟩} := fun t ↦
      (Classical.choose_spec (Classical.choose_spec
        (hp.exists_unique_attach (compEquiv t).2)).2).2
    let uSet : Finset (Fin v) := Finset.univ.filter fun x ↦ (eNab0 x).1 ∈ α.U \ α.V
    let vSet : Finset (Fin v) := Finset.univ.filter fun x ↦ (eNab0 x).1 ∈ α.V \ α.U
    let wFun : Fin k → Fin v := fun t ↦
      eNab0.symm ⟨wVert t, ((hprops.1 _ (compEquiv t).2).2.1.trans Finset.sdiff_subset) (hw_mem t)⟩
    have hw_inj : Function.Injective wFun := fun t₁ t₂ h ↦ by
      have hw12 : wVert t₁ = wVert t₂ := congrArg Subtype.val (eNab0.symm.injective h)
      by_contra hne
      have hneK : (compEquiv t₁).1 ≠ (compEquiv t₂).1 := fun hK ↦
        hne (compEquiv.injective (Subtype.ext hK))
      exact Finset.disjoint_left.mp (hprops.2.1 _ (compEquiv t₁).2 _ (compEquiv t₂).2 hneK)
        (hw_mem t₁) (hw12 ▸ hw_mem t₂)
    let wSet : Finset (Fin v) := Finset.univ.image wFun
    have hdisj_uv : Disjoint uSet vSet := Finset.disjoint_left.mpr fun x h1 h2 ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).2).2
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).2).1
    have hdisj_uw : Disjoint uSet wSet := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h2
      have h1' : wVert t ∈ α.U \ α.V := by simpa [wFun] using (Finset.mem_filter.mp h1).2
      exact (Finset.mem_sdiff.mp ((hprops.1 _ (compEquiv t).2).2.2 (hw_mem t))).2
        (Finset.mem_union_left _ (Finset.mem_sdiff.mp h1').1)
    have hdisj_vw : Disjoint vSet wSet := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h2
      have h1' : wVert t ∈ α.V \ α.U := by simpa [wFun] using (Finset.mem_filter.mp h1).2
      exact (Finset.mem_sdiff.mp ((hprops.1 _ (compEquiv t).2).2.2 (hw_mem t))).2
        (Finset.mem_union_right _ (Finset.mem_sdiff.mp h1').1)
    let R₀ : Finset (Fin v) := uSet ∪ vSet ∪ wSet
    set u₁ := uSet.card
    set v₁ := vSet.card
    have hw_card : wSet.card = k := by
      rw [Finset.card_image_of_injective _ hw_inj, Finset.card_univ, Fintype.card_fin]
    have hR₀_card : R₀.card = u₁ + v₁ + k := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_uw, hdisj_vw⟩),
        Finset.card_union_of_disjoint hdisj_uv, hw_card]
    have hs₀_le_v : u₁ + v₁ + k ≤ v := by
      rw [← hR₀_card]; simpa using Finset.card_le_card (Finset.subset_univ R₀)
    have hu₁_le_D : u₁ ≤ D_SoS := by
      have : u₁ = (α.U \ α.V).card := by
        refine Finset.card_bij (fun x _ ↦ (eNab0 x).1)
          (fun x hx ↦ (Finset.mem_filter.mp hx).2)
          (fun x₁ _ x₂ _ h ↦ eNab0.injective (Subtype.ext h)) (fun y hy ↦ ?_)
        have hynab : y ∈ α.nonABVerts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun h ↦ (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp h).2⟩
        exact ⟨eNab0.symm ⟨y, hynab⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩,
          by simp⟩
      rw [this]; exact (Finset.card_le_card Finset.sdiff_subset).trans hp.2.1
    have hv₁_le_D : v₁ ≤ D_SoS := by
      have : v₁ = (α.V \ α.U).card := by
        refine Finset.card_bij (fun x _ ↦ (eNab0 x).1)
          (fun x hx ↦ (Finset.mem_filter.mp hx).2)
          (fun x₁ _ x₂ _ h ↦ eNab0.injective (Subtype.ext h)) (fun y hy ↦ ?_)
        have hynab : y ∈ α.nonABVerts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun h ↦ (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp h).1⟩
        exact ⟨eNab0.symm ⟨y, hynab⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩,
          by simp⟩
      rw [this]; exact (Finset.card_le_card Finset.sdiff_subset).trans hp.2.2.1
    -- Build prefix bijection `ordR₀ : Fin R₀.card ≃ R₀` placing `uSet`, `vSet`, `wSet` in order!
    let eU0 : Fin u₁ ≃ uSet := uSet.equivFin.symm
    let eV0 : Fin v₁ ≃ vSet := vSet.equivFin.symm
    let ordR₀_fn : Fin R₀.card → R₀ := fun i ↦
      if h1 : i.1 < u₁ then ⟨(eU0 ⟨i.1, h1⟩).1, Finset.mem_union_left _
        (Finset.mem_union_left _ (eU0 _).2)⟩
      else if h2 : i.1 < u₁ + v₁ then ⟨(eV0 ⟨i.1 - u₁, by omega⟩).1, Finset.mem_union_left _
        (Finset.mem_union_right _ (eV0 _).2)⟩
      else ⟨wFun ⟨i.1 - (u₁ + v₁), by omega⟩, Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
    have hordR₀_inj : Function.Injective ordR₀_fn := fun i₁ i₂ hEq ↦ by
      have hval := congrArg Subtype.val hEq
      dsimp only [ordR₀_fn] at hval
      by_cases a1 : i₁.1 < u₁ <;> by_cases a2 : i₂.1 < u₁
      · simp only [a1, a2, ↓reduceDIte] at hval
        have := congrArg Fin.val (eU0.injective (Subtype.ext hval))
        exact Fin.ext this
      · by_cases b2 : i₂.1 < u₁ + v₁
        · simp only [a1, a2, b2, ↓reduceDIte] at hval
          exact (Finset.disjoint_left.mp hdisj_uv (eU0 _).2 (hval ▸ (eV0 _).2)).elim
        · simp only [a1, a2, b2, ↓reduceDIte] at hval
          exact (Finset.disjoint_left.mp hdisj_uw (eU0 _).2
            (hval ▸ Finset.mem_image_of_mem wFun (Finset.mem_univ _))).elim
      · by_cases b1 : i₁.1 < u₁ + v₁
        · simp only [a1, a2, b1, ↓reduceDIte] at hval
          exact (Finset.disjoint_left.mp hdisj_uv (eU0 _).2 (hval.symm ▸ (eV0 _).2)).elim
        · simp only [a1, a2, b1, ↓reduceDIte] at hval
          exact (Finset.disjoint_left.mp hdisj_uw (eU0 _).2
            (hval.symm ▸ Finset.mem_image_of_mem wFun (Finset.mem_univ _))).elim
      · by_cases b1 : i₁.1 < u₁ + v₁ <;> by_cases b2 : i₂.1 < u₁ + v₁
        · simp only [a1, a2, b1, b2, ↓reduceDIte] at hval
          have := congrArg Fin.val (eV0.injective (Subtype.ext hval))
          dsimp only at this; exact Fin.ext (by omega)
        · simp only [a1, a2, b1, b2, ↓reduceDIte] at hval
          exact (Finset.disjoint_left.mp hdisj_vw (eV0 _).2
            (hval ▸ Finset.mem_image_of_mem wFun (Finset.mem_univ _))).elim
        · simp only [a1, a2, b1, b2, ↓reduceDIte] at hval
          exact (Finset.disjoint_left.mp hdisj_vw (eV0 _).2
            (hval.symm ▸ Finset.mem_image_of_mem wFun (Finset.mem_univ _))).elim
        · simp only [a1, a2, b1, b2, ↓reduceDIte] at hval
          have := congrArg Fin.val (hw_inj hval)
          dsimp only at this; exact Fin.ext (by omega)
    let ordR₀ : Fin R₀.card ≃ R₀ := Equiv.ofBijective ordR₀_fn
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hordR₀_inj, by simp [Fintype.card_coe]⟩)
    -- Every `x : Fin v` is reachable in `Gv` from `R₀`!
    have hGv_reach : ∀ x : Fin v, ∃ r₀ ∈ R₀, Gv.Reachable r₀ x := fun x ↦ by
      have hlift : ∀ {a b : Fin v}, α.nonABGraph.Reachable (eNab0 a).1 (eNab0 b).1 →
          Gv.Reachable a b := by
        intro a b ⟨p⟩
        suffices ∀ (u w : Fin α.v) (q : α.nonABGraph.Walk u w),
            (∀ z ∈ q.support, z ∈ α.nonABVerts) →
            ∀ (hu : u ∈ α.nonABVerts) (hw : w ∈ α.nonABVerts),
              Gv.Reachable (eNab0.symm ⟨u, hu⟩) (eNab0.symm ⟨w, hw⟩) by
          have hadj_in : ∀ {p₁ p₂ : Fin α.v}, α.nonABGraph.Adj p₁ p₂ →
              p₁ ∈ α.nonABVerts ∧ p₂ ∈ α.nonABVerts := fun h ↦ by
            obtain ⟨_, he⟩ := h
            have hins := mem_edgesInside.mp (Finset.mem_inter.mp he).2
            exact ⟨hins _ (Sym2.mem_mk_left _ _), hins _ (Sym2.mem_mk_right _ _)⟩
          have hwalk_in : ∀ {s₁ s₂ : Fin α.v} (w : α.nonABGraph.Walk s₁ s₂),
              s₁ ∈ α.nonABVerts → ∀ z ∈ w.support, z ∈ α.nonABVerts := by
            intro s₁ s₂ w hs₁ z hz
            induction w with
            | nil => simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
                     exact hz ▸ hs₁
            | cons h' _ ih =>
              rcases List.mem_cons.mp hz with rfl | htl
              · exact hs₁
              · exact ih (hadj_in h').2 htl
          have hall : ∀ z ∈ p.support, z ∈ α.nonABVerts := hwalk_in p (eNab0 a).2
          simpa using this (eNab0 a).1 (eNab0 b).1 p hall (eNab0 a).2 (eNab0 b).2
        intro u w q hq hu hw
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons u₁ v₁ w₁ hadj q₁ ih =>
          have hv₁ : v₁ ∈ α.nonABVerts :=
            hq v₁ (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
          have hstep : Gv.Adj (eNab0.symm ⟨u₁, hu⟩) (eNab0.symm ⟨v₁, hv₁⟩) := by
            change α.nonABGraph.Adj _ _; simpa using hadj
          exact hstep.reachable.trans (ih (fun z hz ↦ hq z (List.mem_cons_of_mem _ hz)) hv₁ hw)
      by_cases hxc : (eNab0 x).1 ∈ α.connFromOuter
      · obtain ⟨_, u, hu, hru⟩ := Finset.mem_filter.mp hxc
        have hunab : u ∈ α.nonABVerts :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hu).2⟩
        let r₀ := eNab0.symm ⟨u, hunab⟩
        have hr₀ : r₀ ∈ R₀ := by
          obtain ⟨huUV, huNotAB⟩ := Finset.mem_sdiff.mp hu
          rcases Finset.mem_union.mp huUV with huU | huV
          · refine Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩))
            simpa [r₀] using Finset.mem_sdiff.mpr ⟨huU, fun hV ↦ huNotAB (Finset.mem_inter.mpr ⟨huU,
              hV⟩)⟩
          · refine Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩))
            simpa [r₀] using Finset.mem_sdiff.mpr ⟨huV, fun hU ↦ huNotAB (Finset.mem_inter.mpr ⟨hU,
              huV⟩)⟩
        exact ⟨r₀, hr₀, hlift (by simpa [r₀] using hru)⟩
      · obtain ⟨K, hK, hxK⟩ := hprops.2.2 (eNab0 x).1 (Finset.mem_sdiff.mpr ⟨(eNab0 x).2, hxc⟩)
        let t := compEquiv.symm ⟨K, hK⟩
        have htK : (compEquiv t).1 = K := congrArg Subtype.val (compEquiv.apply_symm_apply _)
        -- `wVert t` and `(eNab0 x).1` both lie in component `K`, so they are reachable in
        -- `α.nonABGraph`!
        obtain ⟨z₀, _, hKz₀⟩ := Finset.mem_image.mp hK
        have h1 : α.nonABGraph.Reachable z₀ (wVert t) :=
          (Finset.mem_filter.mp (hKz₀ ▸ (htK.symm ▸ hw_mem t))).2
        have h2 : α.nonABGraph.Reachable z₀ (eNab0 x).1 :=
          (Finset.mem_filter.mp (hKz₀ ▸ hxK)).2
        refine ⟨wFun t, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)),
          ?_⟩
        exact hlift (by simpa [wFun] using h1.symm.trans h2)
    -- Apply our distance-layered spanning forest lemma!
    obtain ⟨ord, par, hord_prefix, hpar_adj, hpar_mono⟩ :=
      exists_monotone_parent_order Gv R₀ ordR₀ hGv_reach
    -- Final vertex bijection `eNab : Fin v ≃ α.nonABVerts` and `eα : Fin α.v ≃ Fin (r + v)`!
    let eNab : Fin v ≃ α.nonABVerts := ord.trans eNab0
    have heNab_adj : ∀ a b : Fin v, α.nonABGraph.Adj (eNab a).1 (eNab b).1 ↔
      Gv.Adj (ord a) (ord b) :=
      fun _ _ ↦ Iff.rfl
    let eα : Fin α.v ≃ Fin (r + v) :=
      Equiv.ofBijective (fun x : Fin α.v ↦
          if hx : x ∈ α.U ∩ α.V then ⟨(eAB ⟨x, hx⟩).1, by omega⟩
          else ⟨r + (eNab.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1, by omega⟩)
        (by
          have hinj : Function.Injective (fun x : Fin α.v ↦
              if hx : x ∈ α.U ∩ α.V then (⟨(eAB ⟨x, hx⟩).1, by omega⟩ : Fin (r + v))
              else ⟨r + (eNab.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1,
                by omega⟩) := by
            intro x₁ x₂ hEq
            by_cases h1 : x₁ ∈ α.U ∩ α.V <;> by_cases h2 : x₂ ∈ α.U ∩ α.V
            · simp only [h1, h2, ↓reduceDIte] at hEq
              have hv12 := congrArg Fin.val hEq; dsimp only at hv12
              exact congrArg Subtype.val (eAB.injective (Fin.ext hv12))
            · simp only [h1, h2, ↓reduceDIte] at hEq
              have := congrArg Fin.val hEq; dsimp only at this
              have := (eAB ⟨x₁, h1⟩).2; omega
            · simp only [h1, h2, ↓reduceDIte] at hEq
              have := congrArg Fin.val hEq; dsimp only at this
              have := (eAB ⟨x₂, h2⟩).2; omega
            · simp only [h1, h2, ↓reduceDIte] at hEq
              have hv12 := congrArg Fin.val hEq; dsimp only at hv12
              have hval : (eNab.symm ⟨x₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩⟩).1 =
                  (eNab.symm ⟨x₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩⟩).1 := by omega
              exact congrArg Subtype.val (eNab.symm.injective (Fin.ext hval))
          have hcard : α.v = r + v := by
            have h1 : α.nonABVerts.card = α.v - r := by
              simp [AugShape.nonABVerts_eq, r, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
            have h2 : r ≤ α.v := by
              simpa [r] using Finset.card_le_card (Finset.subset_univ (α.U ∩ α.V))
            omega
          exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [hcard]⟩)
    have heα_AB : ∀ (x : Fin α.v) (hx : x ∈ α.U ∩ α.V),
        eα x = ⟨(eAB ⟨x, hx⟩).1, by omega⟩ := fun x hx ↦ by
      simp only [eα, Equiv.ofBijective_apply, hx, ↓reduceDIte]
    have heα_nab : ∀ (j : Fin v), eα (eNab j).1 = ⟨r + j.1, by omega⟩ := fun j ↦ by
      have hnot : (eNab j).1 ∉ α.U ∩ α.V := (Finset.mem_sdiff.mp (eNab j).2).2
      simp only [eα, Equiv.ofBijective_apply, hnot, ↓reduceDIte]
      apply Fin.ext; dsimp only; congr 1
      have hsub : (⟨(eNab j).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩⟩ : α.nonABVerts) =
          eNab j := Subtype.ext rfl
      exact congrArg Fin.val (by rw [hsub, Equiv.symm_apply_apply])
    -- Build the oriented edge list of `α.nonABEdges` in `Fin v × Fin v` (`i < j`):
    -- Partition into tree edges `(par j, j)` (`j ≥ R₀.card`) and non-tree edges, ordered by
    -- `(i, !isTree, j)` so that at each source `i`, tree edges come first (strictly increasing
    -- `j`),
    -- followed by non-tree edges!
    let edgePairs : Finset (Fin v × Fin v) :=
      Finset.univ.filter fun p : Fin v × Fin v ↦ p.1.1 < p.2.1 ∧ Gv.Adj (ord p.1) (ord p.2)
    have hedgePairs_card : edgePairs.card = e := by
      rw [← heα]
      refine Finset.card_bij (fun p hp ↦
          let hne : (eNab p.1).1 ≠ (eNab p.2).1 := fun hEq ↦
            Nat.ne_of_lt (Finset.mem_filter.mp hp).2.1
              (congrArg Fin.val (eNab.injective (Subtype.ext hEq)))
          ⟨s((eNab p.1).1, (eNab p.2).1), Sym2.mk_isDiag_iff.not.mpr hne⟩) ?_ ?_ ?_
      · intro p hp
        obtain ⟨_, hadj⟩ := (Finset.mem_filter.mp hp).2
        obtain ⟨hne, he⟩ := hadj
        exact he
      · intro p₁ h₁ p₂ h₂ hEq
        have hlt1 := (Finset.mem_filter.mp h₁).2.1
        have hlt2 := (Finset.mem_filter.mp h₂).2.1
        have hsym := congrArg Subtype.val hEq
        rcases Sym2.eq_iff.mp hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Prod.ext (eNab.injective (Subtype.ext ha)) (eNab.injective (Subtype.ext hb))
        · have e1 := congrArg Fin.val (eNab.injective (Subtype.ext ha))
          have e2 := congrArg Fin.val (eNab.injective (Subtype.ext hb))
          omega
      · intro ed hed
        rcases hed' : ed with ⟨s2, hnd⟩
        induction s2 using Sym2.ind with
        | _ x y =>
          have hx : x ∈ α.nonABVerts :=
            mem_edgesInside.mp (Finset.mem_inter.mp (hed' ▸ hed)).2 x (Sym2.mem_mk_left x y)
          have hy : y ∈ α.nonABVerts :=
            mem_edgesInside.mp (Finset.mem_inter.mp (hed' ▸ hed)).2 y (Sym2.mem_mk_right x y)
          let a := eNab.symm ⟨x, hx⟩
          let b := eNab.symm ⟨y, hy⟩
          have hab : a ≠ b := fun hEq ↦ Sym2.mk_isDiag_iff.not.mp hnd
            (congrArg Subtype.val (eNab.symm.injective hEq))
          have hadj_xy : α.nonABGraph.Adj x y := ⟨Sym2.mk_isDiag_iff.not.mp hnd, hed' ▸ hed⟩
          rcases lt_or_gt_of_ne (fun h ↦ hab (Fin.ext h)) with hlt | hgt
          · refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩, ?_⟩
            · change α.nonABGraph.Adj (eNab a).1 (eNab b).1; simpa [a, b] using hadj_xy
            · apply Subtype.ext; simp [a, b]
          · refine ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, ?_⟩, ?_⟩
            · change α.nonABGraph.Adj (eNab b).1 (eNab a).1; simpa [a, b] using hadj_xy.symm
            · apply Subtype.ext; simp [a, b, Sym2.eq_swap]
    let isTreePair : Fin v × Fin v → Bool := fun p ↦ decide (R₀.card ≤ p.2.1 ∧ par p.2 = p.1)
    let pairKey : Fin v × Fin v → ℕ × ℕ × ℕ := fun p ↦
      (p.1.1, if isTreePair p then 0 else 1, p.2.1)
    let pairRel : Fin v × Fin v → Fin v × Fin v → Prop := fun p q ↦
      p.1.1 < q.1.1 ∨ (p.1.1 = q.1.1 ∧
        ((if isTreePair p then 0 else 1) < (if isTreePair q then 0 else 1) ∨
         ((if isTreePair p then 0 else 1) = (if isTreePair q then 0 else 1) ∧ p.2.1 ≤ q.2.1)))
    have : IsTrans (Fin v × Fin v) pairRel := ⟨fun a b c h1 h2 ↦ by
      rcases h1 with h1 | ⟨e1, h1' | ⟨e1', l1⟩⟩ <;> rcases h2 with h2 | ⟨e2, h2' | ⟨e2', l2⟩⟩
      all_goals first
        | exact Or.inl (by omega)
        | exact Or.inr ⟨by omega, Or.inl (by omega)⟩
        | exact Or.inr ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩⟩
    have : Std.Antisymm pairRel := ⟨fun a b h1 h2 ↦ Prod.ext
      (Fin.ext (by rcases h1 with h1 | ⟨e1, _⟩ <;> rcases h2 with h2 | ⟨e2, _⟩ <;> omega))
      (Fin.ext (by
        rcases h1 with h1 | ⟨e1, h1' | ⟨e1', l1⟩⟩ <;> rcases h2 with h2 | ⟨e2, h2' | ⟨e2', l2⟩⟩
        all_goals omega))⟩
    have : Std.Total pairRel := ⟨fun a b ↦ by
      rcases lt_trichotomy a.1.1 b.1.1 with h1 | e1 | h1
      · exact Or.inl (Or.inl h1)
      · rcases lt_trichotomy (if isTreePair a then 0 else 1) (if isTreePair b then 0 else 1)
          with h2 | e2 | h2
        · exact Or.inl (Or.inr ⟨e1, Or.inl h2⟩)
        · rcases le_total a.2.1 b.2.1 with h3 | h3
          · exact Or.inl (Or.inr ⟨e1, Or.inr ⟨e2, h3⟩⟩)
          · exact Or.inr (Or.inr ⟨e1.symm, Or.inr ⟨e2.symm, h3⟩⟩)
        · exact Or.inr (Or.inr ⟨e1.symm, Or.inl h2⟩)
      · exact Or.inr (Or.inl h1)⟩
    let sortedPairs : List (Fin v × Fin v) := edgePairs.sort pairRel
    have hsp_len : sortedPairs.length = e := by rw [Finset.length_sort, hedgePairs_card]
    have hsp_nodup : sortedPairs.Nodup := Finset.sort_nodup edgePairs pairRel
    have hsp_mem : ∀ p, p ∈ sortedPairs ↔ p ∈ edgePairs := fun _ ↦ Finset.mem_sort pairRel
    have hsp_pw : sortedPairs.Pairwise pairRel := Finset.pairwise_sort edgePairs pairRel
    let edgeAt : Fin e → Fin v × Fin v := fun t ↦ sortedPairs[t.1]'(hsp_len.symm ▸ t.2)
    have hedgeAt_mem : ∀ t : Fin e, edgeAt t ∈ edgePairs := fun t ↦
      (hsp_mem _).mp (List.getElem_mem _)
    have hedgeAt_mono_src : ∀ t₁ t₂ : Fin e, t₁.1 ≤ t₂.1 → (edgeAt t₁).1.1 ≤ (edgeAt t₂).1.1 := by
      intro t₁ t₂ hle
      rcases Nat.eq_or_lt_of_le hle with hEq | hlt
      · have : t₁ = t₂ := Fin.ext hEq; subst this; exact le_rfl
      · have hr := (List.pairwise_iff_getElem.mp hsp_pw) t₁.1 t₂.1 (hsp_len ▸ t₁.2)
          (hsp_len ▸ t₂.2) hlt
        change pairRel (edgeAt t₁) (edgeAt t₂) at hr
        rcases hr with h | ⟨h, _⟩ <;> omega
    -- Tree edges in `edgeAt` appear in EXACT strictly increasing order of `p.2 = R₀.card, ..., v -
    -- 1`!
    have htree_count_eq : (Finset.univ.filter fun t : Fin e ↦ isTreePair (edgeAt t) = true).card =
        v - R₀.card := by
      have hbij : (Finset.univ.filter fun t : Fin e ↦ isTreePair (edgeAt t) = true).card =
          (Finset.univ.filter fun j : Fin v ↦ R₀.card ≤ j.1).card := by
        refine Finset.card_bij (fun t _ ↦ (edgeAt t).2) ?_ ?_ ?_
        · intro t ht
          have htr := of_decide_eq_true (Finset.mem_filter.mp ht).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr.1⟩
        · intro t₁ h₁ t₂ h₂ hEq
          have ht1 := of_decide_eq_true (Finset.mem_filter.mp h₁).2
          have ht2 := of_decide_eq_true (Finset.mem_filter.mp h₂).2
          have hpEq : edgeAt t₁ = edgeAt t₂ := Prod.ext (by rw [← ht1.2, ← ht2.2, hEq]) hEq
          exact Fin.ext ((List.Nodup.getElem_inj_iff hsp_nodup).mp hpEq)
        · intro j hj
          have hjge := (Finset.mem_filter.mp hj).2
          have hmem : (par j, j) ∈ edgePairs :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpar_adj j hjge).1, (hpar_adj j hjge).2⟩
          have hmemL : (par j, j) ∈ sortedPairs := (hsp_mem _).mpr hmem
          let idx := sortedPairs.idxOf (par j, j)
          have hidx_len : idx < sortedPairs.length := List.idxOf_lt_length_iff.mpr hmemL
          have hidx_lt : idx < e := hsp_len ▸ hidx_len
          have hget : edgeAt ⟨idx, hidx_lt⟩ = (par j, j) := List.getElem_idxOf hidx_len
          refine ⟨⟨idx, hidx_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by rw [hget]⟩
          rw [hget]; exact decide_eq_true ⟨hjge, rfl⟩
      rw [hbij]
      have hcompl : (Finset.univ.filter fun j : Fin v ↦ R₀.card ≤ j.1).card +
          (Finset.univ.filter fun j : Fin v ↦ j.1 < R₀.card).card = v := by
        have hd : Disjoint (Finset.univ.filter fun j : Fin v ↦ R₀.card ≤ j.1)
            (Finset.univ.filter fun j : Fin v ↦ j.1 < R₀.card) :=
          Finset.disjoint_left.mpr fun j h1 h2 ↦
            not_lt_of_ge (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hu : (Finset.univ.filter fun j : Fin v ↦ R₀.card ≤ j.1) ∪
            (Finset.univ.filter fun j : Fin v ↦ j.1 < R₀.card) = Finset.univ := by
          ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]
          exact le_or_gt R₀.card j.1
        rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
      have hlt_card : (Finset.univ.filter fun j : Fin v ↦ j.1 < R₀.card).card = R₀.card := by
        have hR₀_le_v : R₀.card ≤ v := by omega
        refine Finset.card_bij (fun j _ ↦ j.1)
          (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ h ↦ Fin.ext h) (fun a ha ↦ ⟨⟨a,
            lt_of_lt_of_le (Finset.mem_range.mp ha) hR₀_le_v⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩) |>.trans
          (Finset.card_range R₀.card)
      omega
    have htree_dest_eq : ∀ t : Fin e, isTreePair (edgeAt t) = true →
        (edgeAt t).2.1 = R₀.card +
          (Finset.univ.filter fun t' : Fin e ↦ t'.1 < t.1 ∧
            isTreePair (edgeAt t') = true).card := by
      intro t ht
      have ht_p := of_decide_eq_true ht
      have hbij : (Finset.univ.filter fun t' : Fin e ↦ t'.1 < t.1 ∧
        isTreePair (edgeAt t') = true).card =
          (Finset.Ico R₀.card (edgeAt t).2.1).card := by
        refine Finset.card_bij (fun t' _ ↦ (edgeAt t').2.1) ?_ ?_ ?_
        · intro t' ht'
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp ht').2
          have ht'_p := of_decide_eq_true h2
          have hr := (List.pairwise_iff_getElem.mp hsp_pw) t'.1 t.1 (hsp_len ▸ t'.2)
            (hsp_len ▸ t.2) h1
          have hlt2 : (edgeAt t').2.1 < (edgeAt t).2.1 := by
            -- By weak monotonicity of `par`, if `(edgeAt t).2.1 ≤ (edgeAt t').2.1`, then
            -- `(edgeAt t).1.1 = (par (edgeAt t).2).1 ≤ (par (edgeAt t').2).1 = (edgeAt t').1.1`!
            by_contra hge
            have hpar_le := hpar_mono (edgeAt t).2 (edgeAt t').2 ht_p.1 (by omega)
            rw [ht_p.2, ht'_p.2] at hpar_le
            change pairRel (edgeAt t') (edgeAt t) at hr
            rcases hr with hsrc_lt | ⟨hsrc_eq, hflg_lt | ⟨_, hdst_le⟩⟩
            · omega
            · simp [ht, h2] at hflg_lt
            · have h2eq : (edgeAt t').2 = (edgeAt t).2 := Fin.ext (by omega)
              have hpEq : edgeAt t' = edgeAt t :=
                Prod.ext (by rw [← ht'_p.2, ← ht_p.2, h2eq]) h2eq
              have := (List.Nodup.getElem_inj_iff hsp_nodup).mp hpEq
              omega
          exact Finset.mem_Ico.mpr ⟨ht'_p.1, hlt2⟩
        · intro t₁ h₁ t₂ h₂ hEq
          have ht1 := of_decide_eq_true (Finset.mem_filter.mp h₁).2.2
          have ht2 := of_decide_eq_true (Finset.mem_filter.mp h₂).2.2
          have h2eq : (edgeAt t₁).2 = (edgeAt t₂).2 := Fin.ext hEq
          have hpEq : edgeAt t₁ = edgeAt t₂ := Prod.ext (by rw [← ht1.2, ← ht2.2, h2eq]) h2eq
          exact Fin.ext ((List.Nodup.getElem_inj_iff hsp_nodup).mp hpEq)
        · intro b hb
          obtain ⟨hb1, hb2⟩ := Finset.mem_Ico.mp hb
          let j : Fin v := ⟨b, lt_trans hb2 (edgeAt t).2.2⟩
          have hmem : (par j, j) ∈ edgePairs :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpar_adj j hb1).1, (hpar_adj j hb1).2⟩
          have hmemL : (par j, j) ∈ sortedPairs := (hsp_mem _).mpr hmem
          let idx := sortedPairs.idxOf (par j, j)
          have hidx_len : idx < sortedPairs.length := List.idxOf_lt_length_iff.mpr hmemL
          have hidx_lt : idx < e := hsp_len ▸ hidx_len
          have hget : edgeAt ⟨idx, hidx_lt⟩ = (par j, j) := List.getElem_idxOf hidx_len
          have htr_idx : isTreePair (edgeAt ⟨idx, hidx_lt⟩) = true := by
            rw [hget]; exact decide_eq_true ⟨hb1, rfl⟩
          have hidx_lt_t : idx < t.1 := by
            by_contra hge
            rcases Nat.eq_or_lt_of_le (show t.1 ≤ idx by omega) with hEq | hlt
            · have : (⟨idx, hidx_lt⟩ : Fin e) = t := Fin.ext hEq.symm
              rw [this] at hget
              have := congrArg (fun p : Fin v × Fin v ↦ p.2.1) hget
              dsimp only [j] at this; omega
            · have hr := (List.pairwise_iff_getElem.mp hsp_pw) t.1 idx (hsp_len ▸ t.2)
                (hsp_len ▸ hidx_lt) hlt
              have hpar_le := hpar_mono j (edgeAt t).2 hb1 hb2.le
              rw [ht_p.2] at hpar_le
              change pairRel (edgeAt t) (edgeAt ⟨idx, hidx_lt⟩) at hr
              rw [hget] at hr
              rcases hr with hsrc_lt | ⟨hsrc_eq, hflg_lt | ⟨_, hdst_le⟩⟩
              · dsimp only at hsrc_lt; omega
              · have htr_p : isTreePair (par j, j) = true := hget ▸ htr_idx
                simp [ht, htr_p] at hflg_lt
              · dsimp only [j] at hdst_le; omega
          refine ⟨⟨idx, hidx_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_lt_t, htr_idx⟩, ?_⟩
          rw [hget]
      rw [hbij, Nat.card_Ico]; omega
    -- Stars-and-bars `degCode : Fin (v + e - 1) → Bool`: `true` at positions `t.1 + (edgeAt
    -- t).1.1`!
    let truePosFn : Fin e → Fin (v + e - 1) := fun t ↦
      ⟨t.1 + (edgeAt t).1.1, by
        have ht := t.2
        have hs := (edgeAt t).1.2
        omega⟩
    have htruePos_strict : StrictMono truePosFn := fun t₁ t₂ hlt ↦ by
      change t₁.1 + (edgeAt t₁).1.1 < t₂.1 + (edgeAt t₂).1.1
      have hm := hedgeAt_mono_src t₁ t₂ hlt.le
      omega
    let degCode : Fin (v + e - 1) → Bool := fun p ↦ decide (∃ t : Fin e, truePosFn t = p)
    have htruePos_card : (Finset.univ.filter fun p ↦ degCode p = true).card = e := by
      have hEq : (Finset.univ.filter fun p ↦ degCode p = true) = Finset.univ.image truePosFn := by
        ext p; simp [degCode]
      rw [hEq, Finset.card_image_of_injective _ htruePos_strict.injective, Finset.card_univ,
        Fintype.card_fin]
    have htrueOrd_val : ∀ t : Fin e,
        ((Finset.univ.filter fun p ↦ degCode p = true).orderIsoOfFin htruePos_card t).1.1 =
          t.1 + (edgeAt t).1.1 := by
      let S := Finset.univ.filter fun p ↦ degCode p = true
      have hS_eq : S = Finset.univ.image truePosFn := by ext p; simp [S, degCode]
      let g : Fin e → Fin e := fun t ↦
        (S.orderIsoOfFin htruePos_card).symm
          ⟨truePosFn t, hS_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩
      have hg_mono : StrictMono g := fun t₁ t₂ h ↦
        (S.orderIsoOfFin htruePos_card).symm.strictMono (htruePos_strict h)
      have hg_ge : ∀ t : Fin e, t.1 ≤ (g t).1 := by
        intro ⟨i, hi⟩
        induction i with
        | zero => exact Nat.zero_le _
        | succ i ih =>
          have h1 := ih (by omega); dsimp only at h1
          have h2 : (g ⟨i, by omega⟩).1 < (g ⟨i + 1, hi⟩).1 := hg_mono (by change i < i + 1; omega)
          dsimp only; omega
      have hg_le : ∀ d : ℕ, ∀ (hd : d < e), (g ⟨e - 1 - d, by omega⟩).1 ≤ e - 1 - d := by
        intro d
        induction d with
        | zero => intro hd; have := (g ⟨e - 1 - 0, by omega⟩).2; omega
        | succ d ih =>
          intro hd
          have h1 := ih (by omega)
          have h2 : (g ⟨e - 1 - (d + 1), by omega⟩).1 < (g ⟨e - 1 - d, by omega⟩).1 :=
            hg_mono (by change e - 1 - (d + 1) < e - 1 - d; omega)
          omega
      have hg_id : ∀ t : Fin e, g t = t := fun t ↦ by
        have ht2 := t.2
        have h1 := hg_ge t
        have h2 := hg_le (e - 1 - t.1) (by omega)
        have hmk : (⟨e - 1 - (e - 1 - t.1), by omega⟩ : Fin e) = t := by
          apply Fin.ext; dsimp only; omega
        rw [hmk] at h2
        exact Fin.ext (by omega)
      intro t
      have h1 := congrArg (fun x : Fin e ↦ ((S.orderIsoOfFin htruePos_card x).1).1) (hg_id t)
      have h2 : ((S.orderIsoOfFin htruePos_card (g t)).1).1 = (truePosFn t).1 := by
        dsimp only [g]; rw [(S.orderIsoOfFin htruePos_card).apply_symm_apply]
      rw [← h1, h2]
    -- Non-tree edge encoding (`specialDest`, `earlyDest`, `lateDest`)!
    let M := (C + 2) * D_SoS
    let ntIdx : Fin e → ℕ := fun t ↦
      (Finset.univ.filter fun t' : Fin e ↦ t'.1 < t.1 ∧ isTreePair (edgeAt t') = false).card
    have hnt_total : (Finset.univ.filter fun t : Fin e ↦ isTreePair (edgeAt t) = false).card ≤
        e + k - v + 2 * D_SoS := by
      have hd : Disjoint (Finset.univ.filter fun t : Fin e ↦ isTreePair (edgeAt t) = true)
          (Finset.univ.filter fun t : Fin e ↦ isTreePair (edgeAt t) = false) :=
        Finset.disjoint_left.mpr fun t h1 h2 ↦ by
          have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2
          rw [a] at b; cases b
      have hu : (Finset.univ.filter fun t : Fin e ↦ isTreePair (edgeAt t) = true) ∪
          (Finset.univ.filter fun t : Fin e ↦ isTreePair (edgeAt t) = false) = Finset.univ := by
        ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases isTreePair (edgeAt t) <;> simp
      have hsum : (Finset.univ.filter fun t : Fin e ↦ isTreePair (edgeAt t) = true).card +
          (Finset.univ.filter fun t : Fin e ↦ isTreePair (edgeAt t) = false).card = e := by
        rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
      rw [htree_count_eq, hR₀_card] at hsum; omega
    let earlySet : Finset (Fin e) :=
      Finset.univ.filter fun t : Fin e ↦ isTreePair (edgeAt t) = false ∧ ntIdx t < M
    let specialDest : Finset (Fin v) := earlySet.image fun t ↦ (edgeAt t).2
    have hspec_card_le : specialDest.card ≤ M := by
      calc specialDest.card
          ≤ earlySet.card := Finset.card_image_le
        _ ≤ M := by
            have hinj : ∀ t₁ ∈ earlySet, ∀ t₂ ∈ earlySet, ntIdx t₁ = ntIdx t₂ → t₁ = t₂ := by
              intro t₁ h₁ t₂ h₂ hEq
              by_contra hne
              rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
              · have hss : (Finset.univ.filter fun t' : Fin e ↦ t'.1 < t₁.1 ∧
                isTreePair (edgeAt t') = false) ⊂
                    Finset.univ.filter fun t' : Fin e ↦ t'.1 < t₂.1 ∧
                      isTreePair (edgeAt t') = false := by
                  rw [Finset.ssubset_iff_subset_ne]
                  refine ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      lt_trans (Finset.mem_filter.mp hx).2.1 hlt, (Finset.mem_filter.mp hx).2.2⟩,
                    fun hE ↦ ?_⟩
                  have hm : t₁ ∈ Finset.univ.filter fun t' : Fin e ↦ t'.1 < t₂.1 ∧
                    isTreePair (edgeAt t') = false :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, (Finset.mem_filter.mp h₁).2.1⟩
                  rw [← hE] at hm; exact lt_irrefl _ (Finset.mem_filter.mp hm).2.1
                exact Nat.ne_of_lt (Finset.card_lt_card hss) hEq
              · have hss : (Finset.univ.filter fun t' : Fin e ↦ t'.1 < t₂.1 ∧
                isTreePair (edgeAt t') = false) ⊂
                    Finset.univ.filter fun t' : Fin e ↦ t'.1 < t₁.1 ∧
                      isTreePair (edgeAt t') = false := by
                  rw [Finset.ssubset_iff_subset_ne]
                  refine ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      lt_trans (Finset.mem_filter.mp hx).2.1 hgt, (Finset.mem_filter.mp hx).2.2⟩,
                    fun hE ↦ ?_⟩
                  have hm : t₂ ∈ Finset.univ.filter fun t' : Fin e ↦ t'.1 < t₁.1 ∧
                    isTreePair (edgeAt t') = false :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, (Finset.mem_filter.mp h₂).2.1⟩
                  rw [← hE] at hm; exact lt_irrefl _ (Finset.mem_filter.mp hm).2.1
                exact Nat.ne_of_gt (Finset.card_lt_card hss) hEq
            calc earlySet.card
                = (earlySet.image ntIdx).card := (Finset.card_image_of_injOn hinj).symm
              _ ≤ (Finset.range M).card := Finset.card_le_card (Finset.image_subset_iff.mpr
                    fun t ht ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ht).2.2)
              _ = M := Finset.card_range M
    have hnt_inj : ∀ t₁ t₂ : Fin e, isTreePair (edgeAt t₁) = false →
        isTreePair (edgeAt t₂) = false → ntIdx t₁ = ntIdx t₂ → t₁ = t₂ := by
      intro t₁ t₂ h₁ h₂ hEq
      by_contra hne
      rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
      · have hss : (Finset.univ.filter fun t' : Fin e ↦ t'.1 < t₁.1 ∧
        isTreePair (edgeAt t') = false) ⊂
            Finset.univ.filter fun t' : Fin e ↦ t'.1 < t₂.1 ∧ isTreePair (edgeAt t') = false := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lt_trans (Finset.mem_filter.mp hx).2.1 hlt, (Finset.mem_filter.mp hx).2.2⟩,
            fun hE ↦ ?_⟩
          have hm : t₁ ∈ Finset.univ.filter fun t' : Fin e ↦ t'.1 < t₂.1 ∧
            isTreePair (edgeAt t') = false :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, h₁⟩
          rw [← hE] at hm; exact lt_irrefl _ (Finset.mem_filter.mp hm).2.1
        exact Nat.ne_of_lt (Finset.card_lt_card hss) hEq
      · have hss : (Finset.univ.filter fun t' : Fin e ↦ t'.1 < t₂.1 ∧
        isTreePair (edgeAt t') = false) ⊂
            Finset.univ.filter fun t' : Fin e ↦ t'.1 < t₁.1 ∧ isTreePair (edgeAt t') = false := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lt_trans (Finset.mem_filter.mp hx).2.1 hgt, (Finset.mem_filter.mp hx).2.2⟩,
            fun hE ↦ ?_⟩
          have hm : t₂ ∈ Finset.univ.filter fun t' : Fin e ↦ t'.1 < t₁.1 ∧
            isTreePair (edgeAt t') = false :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, h₂⟩
          rw [← hE] at hm; exact lt_irrefl _ (Finset.mem_filter.mp hm).2.1
        exact Nat.ne_of_gt (Finset.card_lt_card hss) hEq
    let specOrd : Fin specialDest.card ≃o specialDest := specialDest.orderIsoOfFin rfl
    let earlyDest : Fin M → Fin ((C + 4) * D_SoS) := fun idx ↦
      if h : ∃ t : Fin e, isTreePair (edgeAt t) = false ∧ ntIdx t = idx.1 then
        let t := Classical.choose h
        have ht : t ∈ earlySet := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Classical.choose_spec h).1, (Classical.choose_spec h).2 ▸ idx.2⟩
        let pos := specOrd.symm ⟨(edgeAt t).2, Finset.mem_image_of_mem _ ht⟩
        ⟨pos.1, lt_of_lt_of_le pos.2 (hspec_card_le.trans (by
          change (C + 2) * D_SoS ≤ (C + 4) * D_SoS; nlinarith))⟩
      else ⟨0, by positivity⟩
    let lateDest : Fin (e + k - v - C * D_SoS) → Fin v := fun idx ↦
      if h : ∃ t : Fin e, isTreePair (edgeAt t) = false ∧ ntIdx t = M + idx.1 then
        (edgeAt (Classical.choose h)).2
      else ⟨0, hv⟩
    let isTree : Fin e → Bool := fun t ↦ isTreePair (edgeAt t)
    let attach : Fin k → Fin (D_SoS + 1) := fun t ↦
      ⟨(eAB ⟨aVert t, ha_mem t⟩).1, lt_of_lt_of_le (eAB ⟨aVert t, ha_mem t⟩).2 (by omega)⟩
    let uvCode : UVPairs := ⟨(⟨u₁, by omega⟩, ⟨v₁, by omega⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩
    let rCode : Fin (D_SoS + 1) := ⟨r, by omega⟩
    -- Helper: characterize `U \ V`, `V \ U`, and `wVert t` under `eNab`!
    have heNab_u : ∀ j : Fin v, (eNab j).1 ∈ α.U \ α.V ↔ j.1 < u₁ := fun j ↦ by
      constructor
      · intro hj
        have hord_in : ord j ∈ uSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        let idx := eU0.symm ⟨ord j, hord_in⟩
        have hidx_lt : idx.1 < R₀.card := by rw [hR₀_card]; omega
        have hpre := hord_prefix ⟨idx.1, hidx_lt⟩
        have hfn : (ordR₀ ⟨idx.1, hidx_lt⟩).1 = ord j := by
          change (ordR₀_fn ⟨idx.1, hidx_lt⟩).1 = ord j
          simp [ordR₀_fn, idx.2, idx]
        have hj_eq : j = ⟨idx.1, lt_of_lt_of_le hidx_lt (by omega)⟩ :=
          ord.injective (hpre.trans hfn).symm
        rw [hj_eq]; exact idx.2
      · intro hj
        have hltR : j.1 < R₀.card := by rw [hR₀_card]; omega
        have hpre := hord_prefix ⟨j.1, hltR⟩
        have hj_eq : (⟨j.1, lt_of_lt_of_le hltR (by omega)⟩ : Fin v) = j := Fin.ext rfl
        rw [hj_eq] at hpre
        have hfn : (ordR₀ ⟨j.1, hltR⟩).1 = (eU0 ⟨j.1, hj⟩).1 := by
          change (ordR₀_fn ⟨j.1, hltR⟩).1 = _; simp [ordR₀_fn, hj]
        have hmem : ord j ∈ uSet := by rw [hpre, hfn]; exact (eU0 ⟨j.1, hj⟩).2
        exact (Finset.mem_filter.mp hmem).2
    have heNab_v : ∀ j : Fin v, (eNab j).1 ∈ α.V \ α.U ↔ u₁ ≤ j.1 ∧ j.1 < u₁ + v₁ := fun j ↦ by
      constructor
      · intro hj
        have hord_in : ord j ∈ vSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        let idx := eV0.symm ⟨ord j, hord_in⟩
        have hidx_lt : u₁ + idx.1 < R₀.card := by rw [hR₀_card]; omega
        have hpre := hord_prefix ⟨u₁ + idx.1, hidx_lt⟩
        have hfn : (ordR₀ ⟨u₁ + idx.1, hidx_lt⟩).1 = ord j := by
          change (ordR₀_fn ⟨u₁ + idx.1, hidx_lt⟩).1 = ord j
          have hnot1 : ¬ u₁ + idx.1 < u₁ := by omega
          have hlt2 : u₁ + idx.1 < u₁ + v₁ := by omega
          simp only [ordR₀_fn, hnot1, hlt2, ↓reduceDIte, Nat.add_sub_cancel_left]
          exact congrArg Subtype.val (eV0.apply_symm_apply _)
        have hj_eq : j = ⟨u₁ + idx.1, lt_of_lt_of_le hidx_lt (by omega)⟩ :=
          ord.injective (hpre.trans hfn).symm
        rw [hj_eq]; change u₁ ≤ u₁ + idx.1 ∧ u₁ + idx.1 < u₁ + v₁; omega
      · rintro ⟨h1, h2⟩
        have hltR : j.1 < R₀.card := by rw [hR₀_card]; omega
        have hpre := hord_prefix ⟨j.1, hltR⟩
        have hj_eq : (⟨j.1, lt_of_lt_of_le hltR (by omega)⟩ : Fin v) = j := Fin.ext rfl
        rw [hj_eq] at hpre
        have hfn : (ordR₀ ⟨j.1, hltR⟩).1 = (eV0 ⟨j.1 - u₁, by omega⟩).1 := by
          change (ordR₀_fn ⟨j.1, hltR⟩).1 = _
          have hnot1 : ¬ j.1 < u₁ := by omega
          simp only [ordR₀_fn, hnot1, h2, ↓reduceDIte]
        have hmem : ord j ∈ vSet := by rw [hpre, hfn]; exact (eV0 ⟨j.1 - u₁, by omega⟩).2
        exact (Finset.mem_filter.mp hmem).2
    have heNab_w : ∀ t : Fin k,
        (eNab ⟨u₁ + v₁ + t.1, by omega⟩).1 = wVert t := fun t ↦ by
      have hltR : u₁ + v₁ + t.1 < R₀.card := by rw [hR₀_card]; omega
      have hpre := hord_prefix ⟨u₁ + v₁ + t.1, hltR⟩
      have hfn : (ordR₀ ⟨u₁ + v₁ + t.1, hltR⟩).1 = wFun t := by
        change (ordR₀_fn ⟨u₁ + v₁ + t.1, hltR⟩).1 = wFun t
        have hnot1 : ¬ u₁ + v₁ + t.1 < u₁ := by omega
        have hnot2 : ¬ u₁ + v₁ + t.1 < u₁ + v₁ := by omega
        simp only [ordR₀_fn, hnot1, hnot2, ↓reduceDIte]
        congr 1; apply Fin.ext; change u₁ + v₁ + t.1 - (u₁ + v₁) = t.1; omega
      change (eNab0 (ord ⟨u₁ + v₁ + t.1, by omega⟩)).1 = wVert t
      rw [hpre, hfn]; simp [wFun]
    -- Verify `U`, `V`, `E`!
    have hU_ok : α.U.map eα.toEmbedding =
        (decodeBFSShape (D_SoS := D_SoS) (v := v) (e := e) (k := k) (C := C)
          rCode.1 uvCode.1.1.1 uvCode.1.2.1 attach specialDest degCode isTree
          earlyDest lateDest).1 := by
      ext y
      simp only [decodeBFSShape, rCode, uvCode, Finset.mem_map, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, hxU, rfl⟩
        by_cases hxV : x ∈ α.V
        · left; rw [heα_AB x (Finset.mem_inter.mpr ⟨hxU, hxV⟩)]; exact (eAB _).2
        · right
          have hxnab : x ∈ α.nonABVerts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            fun h ↦ hxV (Finset.mem_inter.mp h).2⟩
          let j := eNab.symm ⟨x, hxnab⟩
          have hjU : (eNab j).1 ∈ α.U \ α.V := by
            simpa [j] using Finset.mem_sdiff.mpr ⟨hxU, hxV⟩
          refine ⟨j, (heNab_u j).mp hjU, ?_⟩
          change (⟨r + j.1, by omega⟩ : Fin (r + v)) = eα x
          have := heα_nab j; simpa [j] using this.symm
      · rintro (hy_lt | ⟨j, hjlt, rfl⟩)
        · let a := eAB.symm ⟨y.1, hy_lt⟩
          refine ⟨a.1, (Finset.mem_inter.mp a.2).1, ?_⟩
          rw [heα_AB a.1 a.2]; apply Fin.ext; simp [a]
        · exact ⟨(eNab j).1, (Finset.mem_sdiff.mp ((heNab_u j).mpr hjlt)).1, heα_nab j⟩
    have hV_ok : α.V.map eα.toEmbedding =
        (decodeBFSShape (D_SoS := D_SoS) (v := v) (e := e) (k := k) (C := C)
          rCode.1 uvCode.1.1.1 uvCode.1.2.1 attach specialDest degCode isTree
          earlyDest lateDest).2.1 := by
      ext y
      simp only [decodeBFSShape, rCode, uvCode, Finset.mem_map, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, hxV, rfl⟩
        by_cases hxU : x ∈ α.U
        · left; rw [heα_AB x (Finset.mem_inter.mpr ⟨hxU, hxV⟩)]; exact (eAB _).2
        · right
          have hxnab : x ∈ α.nonABVerts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            fun h ↦ hxU (Finset.mem_inter.mp h).1⟩
          let j := eNab.symm ⟨x, hxnab⟩
          have hjV : (eNab j).1 ∈ α.V \ α.U := by
            simpa [j] using Finset.mem_sdiff.mpr ⟨hxV, hxU⟩
          refine ⟨j, (heNab_v j).mp hjV, ?_⟩
          change (⟨r + j.1, by omega⟩ : Fin (r + v)) = eα x
          have := heα_nab j; simpa [j] using this.symm
      · rintro (hy_lt | ⟨j, hjlt, rfl⟩)
        · let a := eAB.symm ⟨y.1, hy_lt⟩
          refine ⟨a.1, (Finset.mem_inter.mp a.2).2, ?_⟩
          rw [heα_AB a.1 a.2]; apply Fin.ext; simp [a]
        · exact ⟨(eNab j).1, (Finset.mem_sdiff.mp ((heNab_v j).mpr hjlt)).1, heα_nab j⟩
    have hE_ok : α.E.map (mapNonDiagEdge eα.toEmbedding) =
        (decodeBFSShape (D_SoS := D_SoS) (v := v) (e := e) (k := k) (C := C)
          rCode.1 uvCode.1.1.1 uvCode.1.2.1 attach specialDest degCode isTree
          earlyDest lateDest).2.2 := by
      have hnodupL : (α.E.map (mapNonDiagEdge eα.toEmbedding)).Nodup :=
        Multiset.Nodup.map (mapNonDiagEdge_injective eα.toEmbedding) hp.1
      have hnodupR : (decodeBFSShape (D_SoS := D_SoS) (v := v) (e := e) (k := k) (C := C)
          rCode.1 uvCode.1.1.1 uvCode.1.2.1 attach specialDest degCode isTree
          earlyDest lateDest).2.2.Nodup := by
        unfold decodeBFSShape; dsimp only; exact Finset.nodup _
      rw [Multiset.Nodup.ext hnodupL hnodupR]
      intro ed
      -- Check each decoded edge `t : Fin e` recovers `(edgeAt t).1` and `(edgeAt t).2`!
      have hdec_t : ∀ t : Fin e,
          decodeBFSSrc degCode htruePos_card t = (edgeAt t).1.1 ∧
          decodeBFSDst (u₁ + v₁ + k) specialDest isTree earlyDest lateDest t = (edgeAt t).2.1 := by
        intro t
        refine ⟨by unfold decodeBFSSrc; rw [htrueOrd_val t]; omega, ?_⟩
        unfold decodeBFSDst
        dsimp only
        by_cases ht : isTree t = true
        · simp only [ht, ↓reduceIte]
          rw [← hR₀_card]
          exact (htree_dest_eq t ht).symm
        · have htf : isTree t = false := Bool.eq_false_iff.mpr ht
          simp only [htf, Bool.false_eq_true, ↓reduceIte]
          by_cases hnt : ntIdx t < M
          · have hnt' : ntIdx t < (C + 2) * D_SoS := hnt
            simp only [show (Finset.univ.filter fun t' : Fin e ↦ t'.1 < t.1 ∧
              isTree t' = false).card =
                  ntIdx t from rfl, hnt', ↓reduceDIte]
            have hex : ∃ t' : Fin e, isTreePair (edgeAt t') = false ∧ ntIdx t' = ntIdx t :=
              ⟨t, htf, rfl⟩
            have hch : Classical.choose hex = t :=
              hnt_inj _ t (Classical.choose_spec hex).1 htf (Classical.choose_spec hex).2
            dsimp only [earlyDest]
            simp only [hex, ↓reduceDIte]
            have hpos_lt : (specOrd.symm ⟨(edgeAt (Classical.choose hex)).2,
                Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, (Classical.choose_spec hex).1,
                    (Classical.choose_spec hex).2.symm ▸ hnt⟩)⟩).1 < specialDest.card :=
              (specOrd.symm _).2
            simp only [hpos_lt, ↓reduceDIte]
            have hval := congrArg (fun x : specialDest ↦ x.1.1) (specOrd.apply_symm_apply
              ⟨(edgeAt (Classical.choose hex)).2, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Classical.choose_spec hex).1,
                  (Classical.choose_spec hex).2.symm ▸ hnt⟩)⟩)
            dsimp only at hval
            rw [Fin.eta]
            rw [hval, hch]
          · have hnt' : ¬ ntIdx t < (C + 2) * D_SoS := hnt
            simp only [show (Finset.univ.filter fun t' : Fin e ↦ t'.1 < t.1 ∧
              isTree t' = false).card =
                  ntIdx t from rfl, hnt', ↓reduceDIte]
            -- Bound `ntIdx t < (Finset.univ.filter (isTree = false)).card ≤ e + k - v + 2 D_SoS`!
            have hnt_lt_tot : ntIdx t <
                (Finset.univ.filter fun t' : Fin e ↦ isTreePair (edgeAt t') = false).card := by
              have hss : (Finset.univ.filter fun t' : Fin e ↦ t'.1 < t.1 ∧
                isTreePair (edgeAt t') = false) ⊂
                  Finset.univ.filter fun t' : Fin e ↦ isTreePair (edgeAt t') = false := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (Finset.mem_filter.mp hx).2.2⟩,
                  fun hE ↦ ?_⟩
                have hm : t ∈ Finset.univ.filter fun t' : Fin e ↦ isTreePair (edgeAt t') = false :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, htf⟩
                rw [← hE] at hm; exact lt_irrefl _ (Finset.mem_filter.mp hm).2.1
              exact Finset.card_lt_card hss
            have hlate : ntIdx t - (C + 2) * D_SoS < e + k - v - C * D_SoS := by
              have hM : (C + 2) * D_SoS = C * D_SoS + 2 * D_SoS := by ring
              have hnt_ge : (C + 2) * D_SoS ≤ ntIdx t := Nat.le_of_not_lt hnt'
              omega
            simp only [hlate, ↓reduceDIte]
            have hex : ∃ t' : Fin e, isTreePair (edgeAt t') = false ∧
              ntIdx t' = M + (ntIdx t - (C + 2) * D_SoS) :=
              ⟨t, htf, by dsimp only [M]; omega⟩
            have hch : Classical.choose hex = t :=
              hnt_inj _ t (Classical.choose_spec hex).1 htf (by
                have := (Classical.choose_spec hex).2; dsimp only [M] at this ⊢; omega)
            dsimp only [lateDest]
            simp only [hex, ↓reduceDIte, hch]
      -- Finish `ed ∈ LHS ↔ ed ∈ RHS`!
      simp only [Multiset.mem_map, decodeBFSShape, rCode, uvCode, Finset.mem_val, Finset.mem_union,
        htruePos_card, ↓reduceDIte, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e₀, he₀, rfl⟩
        have he₀_supp : e₀ ∈ α.edgeSupport := Multiset.mem_toFinset.mpr he₀
        by_cases he₀_nab : e₀ ∈ α.nonABEdges
        · right
          -- Find `t : Fin e` with `edgeAt t` corresponding to `e₀`!
          have hex_p : ∃ t : Fin e,
              e₀.1 = s((eNab (edgeAt t).1).1, (eNab (edgeAt t).2).1) := by
            rcases hed0 : e₀ with ⟨s2, hnd⟩
            induction s2 using Sym2.ind with
            | _ x y =>
              have hx : x ∈ α.nonABVerts :=
                mem_edgesInside.mp (Finset.mem_inter.mp (hed0 ▸ he₀_nab)).2 x (Sym2.mem_mk_left x y)
              have hy : y ∈ α.nonABVerts :=
                mem_edgesInside.mp (Finset.mem_inter.mp (hed0 ▸ he₀_nab)).2 y
                  (Sym2.mem_mk_right x y)
              let a := eNab.symm ⟨x, hx⟩
              let b := eNab.symm ⟨y, hy⟩
              have hab : a ≠ b := fun hEq ↦ Sym2.mk_isDiag_iff.not.mp hnd
                (congrArg Subtype.val (eNab.symm.injective hEq))
              have hadj_xy : α.nonABGraph.Adj x y := ⟨Sym2.mk_isDiag_iff.not.mp hnd, hed0 ▸ he₀_nab⟩
              rcases lt_or_gt_of_ne (fun h ↦ hab (Fin.ext h)) with hlt | hgt
              · have hm : (a, b) ∈ sortedPairs := (hsp_mem _).mpr
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, by
                    change α.nonABGraph.Adj (eNab a).1 (eNab b).1; simpa [a, b] using hadj_xy⟩)
                let idx := sortedPairs.idxOf (a, b)
                have hlt_len : idx < sortedPairs.length := List.idxOf_lt_length_iff.mpr hm
                have hlt_e : idx < e := hsp_len ▸ hlt_len
                refine ⟨⟨idx, hlt_e⟩, ?_⟩
                have hget : edgeAt ⟨idx, hlt_e⟩ = (a, b) := List.getElem_idxOf hlt_len
                rw [hget]; simp [a, b]
              · have hm : (b, a) ∈ sortedPairs := (hsp_mem _).mpr
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, by
                    change α.nonABGraph.Adj (eNab b).1 (eNab a).1; simpa [a, b] using hadj_xy.symm⟩)
                let idx := sortedPairs.idxOf (b, a)
                have hlt_len : idx < sortedPairs.length := List.idxOf_lt_length_iff.mpr hm
                have hlt_e : idx < e := hsp_len ▸ hlt_len
                refine ⟨⟨idx, hlt_e⟩, ?_⟩
                have hget : edgeAt ⟨idx, hlt_e⟩ = (b, a) := List.getElem_idxOf hlt_len
                rw [hget]; simp [a, b, Sym2.eq_swap]
          obtain ⟨t, ht_eq⟩ := hex_p
          obtain ⟨hsrc, hdst⟩ := hdec_t t
          have hlt_st : (edgeAt t).1.1 < (edgeAt t).2.1 :=
            (Finset.mem_filter.mp (hedgeAt_mem t)).2.1
          have hok : decodeBFSSrc degCode htruePos_card t < v ∧
              decodeBFSDst (u₁ + v₁ + k) specialDest isTree earlyDest lateDest t < v ∧
              decodeBFSSrc degCode htruePos_card t ≠
                decodeBFSDst (u₁ + v₁ + k) specialDest isTree earlyDest lateDest t :=
            ⟨hsrc ▸ (edgeAt t).1.2, hdst ▸ (edgeAt t).2.2, by rw [hsrc, hdst]; omega⟩
          refine ⟨t, ?_⟩
          rw [dite_eq_left_of_eq_true (eq_true hok), Finset.mem_singleton]
          have hne_ab : (eNab (edgeAt t).1).1 ≠ (eNab (edgeAt t).2).1 := fun hEq ↦ by
            have := congrArg Fin.val (eNab.injective (Subtype.ext hEq)); omega
          have he₀_mk : e₀ = ⟨s((eNab (edgeAt t).1).1, (eNab (edgeAt t).2).1),
              Sym2.mk_isDiag_iff.not.mpr hne_ab⟩ := Subtype.ext ht_eq
          rw [he₀_mk, mapNonDiagEdge_mk eα.toEmbedding hne_ab]
          apply Subtype.ext
          change s(eα (eNab (edgeAt t).1).1, eα (eNab (edgeAt t).2).1) = _
          rw [heα_nab, heα_nab]
          congr 1
          · apply Fin.ext; exact congrArg (r + ·) hsrc.symm
          · apply Fin.ext; exact congrArg (r + ·) hdst.symm
        · left
          obtain ⟨K, hK, heK⟩ := hp.2.2.2.1 e₀ (Finset.mem_sdiff.mpr ⟨he₀_supp, he₀_nab⟩)
          let t := compEquiv.symm ⟨K, hK⟩
          have htK : (compEquiv t).1 = K := congrArg Subtype.val (compEquiv.apply_symm_apply _)
          obtain ⟨hne_aw, hsing⟩ := hattach_eq t
          have he₀_in : e₀ ∈ α.edgeSupport ∩ crossEdges (α.U ∩ α.V) (compEquiv t).1 :=
            Finset.mem_inter.mpr ⟨he₀_supp, htK.symm ▸ heK⟩
          rw [hsing, Finset.mem_singleton] at he₀_in
          have hcond : (attach t).1 < r ∧ u₁ + v₁ + t.1 < v :=
            ⟨(eAB ⟨aVert t, ha_mem t⟩).2, by omega⟩
          refine ⟨t, ?_⟩
          rw [dite_eq_left_of_eq_true (eq_true hcond), Finset.mem_singleton]
          rw [he₀_in, mapNonDiagEdge_mk eα.toEmbedding hne_aw]
          apply Subtype.ext
          change s(eα (aVert t), eα (wVert t)) = _
          rw [heα_AB (aVert t) (ha_mem t), ← heNab_w t, heα_nab]; rfl
      · rintro (⟨t, ht⟩ | ⟨t, ht⟩)
        · have hcond : (attach t).1 < r ∧ u₁ + v₁ + t.1 < v :=
            ⟨(eAB ⟨aVert t, ha_mem t⟩).2, by omega⟩
          rw [dite_eq_left_of_eq_true (eq_true hcond), Finset.mem_singleton] at ht
          obtain ⟨hne_aw, hsing⟩ := hattach_eq t
          let e₀ : NonDiagEdge α.v := ⟨s(aVert t, wVert t), Sym2.mk_isDiag_iff.not.mpr hne_aw⟩
          have he₀_mem : e₀ ∈ α.edgeSupport :=
            (Finset.mem_inter.mp (hsing ▸ Finset.mem_singleton_self e₀)).1
          refine ⟨e₀, Multiset.mem_toFinset.mp he₀_mem, ?_⟩
          rw [ht, mapNonDiagEdge_mk eα.toEmbedding hne_aw]
          apply Subtype.ext
          change s(eα (aVert t), eα (wVert t)) = _
          rw [heα_AB (aVert t) (ha_mem t), ← heNab_w t, heα_nab]; rfl
        · obtain ⟨hsrc, hdst⟩ := hdec_t t
          have hlt_st : (edgeAt t).1.1 < (edgeAt t).2.1 :=
            (Finset.mem_filter.mp (hedgeAt_mem t)).2.1
          have hok : decodeBFSSrc degCode htruePos_card t < v ∧
              decodeBFSDst (u₁ + v₁ + k) specialDest isTree earlyDest lateDest t < v ∧
              decodeBFSSrc degCode htruePos_card t ≠
                decodeBFSDst (u₁ + v₁ + k) specialDest isTree earlyDest lateDest t :=
            ⟨hsrc ▸ (edgeAt t).1.2, hdst ▸ (edgeAt t).2.2, by rw [hsrc, hdst]; omega⟩
          rw [dite_eq_left_of_eq_true (eq_true hok), Finset.mem_singleton] at ht
          obtain ⟨hne_ab, he_nab⟩ := (Finset.mem_filter.mp (hedgeAt_mem t)).2.2
          have hne_ab' : (eNab (edgeAt t).1).1 ≠ (eNab (edgeAt t).2).1 := hne_ab
          let e₀ : NonDiagEdge α.v := ⟨s((eNab (edgeAt t).1).1, (eNab (edgeAt t).2).1),
            Sym2.mk_isDiag_iff.not.mpr hne_ab'⟩
          have he₀_mem : e₀ ∈ α.E := Multiset.mem_toFinset.mp (Finset.mem_inter.mp he_nab).1
          refine ⟨e₀, he₀_mem, ?_⟩
          dsimp only [e₀]
          rw [ht, mapNonDiagEdge_mk eα.toEmbedding hne_ab']
          apply Subtype.ext
          change s(eα (eNab (edgeAt t).1).1, eα (eNab (edgeAt t).2).1) = _
          rw [heα_nab, heα_nab]
          congr 1
          · apply Fin.ext; exact congrArg (r + ·) hsrc.symm
          · apply Fin.ext; exact congrArg (r + ·) hdst.symm
    exact ⟨(rCode, uvCode, attach, specialDest, degCode, isTree, earlyDest, lateDest),
      eα, hU_ok, hV_ok, hE_ok⟩
  -- Inject `𝒮` into `Code`!
  let enc : {α // α ∈ 𝒮} → Code := fun ⟨α, hα⟩ ↦ Classical.choose (henc α hα)
  have henc_inj : Function.Injective enc := fun ⟨α₁, h₁⟩ ⟨α₂, h₂⟩ hEq ↦ by
    apply Subtype.ext
    apply hnoniso α₁ h₁ α₂ h₂
    obtain ⟨e₁, hU₁, hV₁, hE₁⟩ := Classical.choose_spec (henc α₁ h₁)
    obtain ⟨e₂, hU₂, hV₂, hE₂⟩ := Classical.choose_spec (henc α₂ h₂)
    have hiso : ∀ {x y : Code} (_ : x = y)
        (f₁ : Fin α₁.v ≃ Fin (x.1.1 + v)) (f₂ : Fin α₂.v ≃ Fin (y.1.1 + v)),
        α₁.U.map f₁.toEmbedding =
          (decodeBFSShape (D_SoS := D_SoS) (v := v) (e := e) (k := k) (C := C)
            x.1.1 x.2.1.1.1.1 x.2.1.1.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
            x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2).1 →
        α₁.V.map f₁.toEmbedding =
          (decodeBFSShape (D_SoS := D_SoS) (v := v) (e := e) (k := k) (C := C)
            x.1.1 x.2.1.1.1.1 x.2.1.1.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
            x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2).2.1 →
        α₁.E.map (mapNonDiagEdge f₁.toEmbedding) =
          (decodeBFSShape (D_SoS := D_SoS) (v := v) (e := e) (k := k) (C := C)
            x.1.1 x.2.1.1.1.1 x.2.1.1.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
            x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2).2.2 →
        α₂.U.map f₂.toEmbedding =
          (decodeBFSShape (D_SoS := D_SoS) (v := v) (e := e) (k := k) (C := C)
            y.1.1 y.2.1.1.1.1 y.2.1.1.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1
            y.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2).1 →
        α₂.V.map f₂.toEmbedding =
          (decodeBFSShape (D_SoS := D_SoS) (v := v) (e := e) (k := k) (C := C)
            y.1.1 y.2.1.1.1.1 y.2.1.1.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1
            y.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2).2.1 →
        α₂.E.map (mapNonDiagEdge f₂.toEmbedding) =
          (decodeBFSShape (D_SoS := D_SoS) (v := v) (e := e) (k := k) (C := C)
            y.1.1 y.2.1.1.1.1 y.2.1.1.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1
            y.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2).2.2 →
        α₁.IsIso α₂ := by
      rintro c _ rfl f₁ f₂ h1U h1V h1E h2U h2V h2E
      let g : Fin α₁.v ≃ Fin α₂.v := f₁.trans f₂.symm
      have hc1 : g.toEmbedding = f₁.toEmbedding.trans f₂.symm.toEmbedding := by ext x; rfl
      have hc2 : f₂.toEmbedding.trans f₂.symm.toEmbedding = Function.Embedding.refl _ := by
        ext x; simp
      have hgU : α₁.U.map g.toEmbedding = α₂.U := by
        rw [hc1, ← Finset.map_map, h1U, ← h2U, Finset.map_map, hc2, Finset.map_refl]
      have hgV : α₁.V.map g.toEmbedding = α₂.V := by
        rw [hc1, ← Finset.map_map, h1V, ← h2V, Finset.map_map, hc2, Finset.map_refl]
      have hgE : α₁.E.map (mapNonDiagEdge g.toEmbedding) = α₂.E := by
        have hm1 : mapNonDiagEdge g.toEmbedding =
            mapNonDiagEdge f₂.symm.toEmbedding ∘ mapNonDiagEdge f₁.toEmbedding := by
          funext ed; rw [hc1]; exact mapNonDiagEdge_trans _ _ ed
        have hm2 : mapNonDiagEdge f₂.symm.toEmbedding ∘ mapNonDiagEdge f₂.toEmbedding = id := by
          funext ed; simp only [Function.comp_apply, id_eq, ← mapNonDiagEdge_trans, hc2,
            mapNonDiagEdge_refl]
        rw [hm1, ← Multiset.map_map, h1E, ← h2E, Multiset.map_map, hm2, Multiset.map_id]
      exact ⟨(hperm α₁ h₁).isoOfCoreEquiv (hperm α₂ h₂) g hgU hgV hgE⟩
    exact hiso hEq e₁ e₂ hU₁ hV₁ hE₁ hU₂ hV₂ hE₂
  calc 𝒮.card
      ≤ Fintype.card Code := by
        have := Fintype.card_le_of_injective enc henc_inj
        simp only [Fintype.card_coe] at this; exact this
    _ ≤ _ := hcard_code


end Papers.arxiv_2111_09250
