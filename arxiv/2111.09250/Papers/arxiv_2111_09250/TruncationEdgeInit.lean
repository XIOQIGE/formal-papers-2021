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

public import Papers.arxiv_2111_09250.TruncationEdgeCond

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Initial Edge-Truncation Error Bound (`augTEdgeInitAll`, `psdness.tex` §6.7)

Establishes the sparse conditioning identity `augTEdgeInitAll_eq_sparse` and the high-probability
operator-norm bound `augTEdgeInitAll_bound` via `propCompTriple_frob_bound`, splitting sparse
triples into high-edge (Piece A, `|E(U_T)| > |V(U_T)| + (C / 2) * d`) and excess-conditioned
(Piece B, `|E(U_T)| ≤ |V(U_T)| + (C / 2) * d`) regimes.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Section 1: Excess middle family, conditioned weights & sparse reduction -/

/-- Excess-edge middle augmented ribbons (`|midEdges| > |V| + C d`). -/
@[expose] noncomputable def augMiddleExcessSet (n d D_V C : ℕ) : Finset (AugRibbon n) := by
  classical
  exact ((validMiddleMidSkeletons n d D_V).filter fun T₀ ↦
    T₀.V.card + C * d < T₀.midEdges.card).biUnion permMiddleOfMidSet

/-- Every excess-edge middle ribbon belongs to `augMiddleSet n d D_V (D_V ^ 2)` (for `1 ≤ d`). -/
theorem augMiddleExcessSet_subset {n d D_V C : ℕ} (hd : 1 ≤ d) :
    augMiddleExcessSet n d D_V C ⊆ augMiddleSet n d D_V (D_V ^ 2) := by
  classical
  intro R hR
  obtain ⟨T₀, hT₀, hRp⟩ := Finset.mem_biUnion.mp hR
  obtain ⟨hT₀v, _⟩ := Finset.mem_filter.mp hT₀
  have hTV : T₀.V.card ≤ D_V := (mem_properRibbonsLe.mp (Finset.mem_filter.mp hT₀v).1).2.2.2
  have hle : T₀.midEdges.card ≤ T₀.V.card + D_V ^ 2 * d := by
    have h1 := properRibbon_midEdges_le_sq hTV
    have h2 : D_V ^ 2 ≤ D_V ^ 2 * d := Nat.le_mul_of_pos_right _ hd
    omega
  exact Finset.mem_biUnion.mpr ⟨T₀, Finset.mem_filter.mpr ⟨hT₀v, hle⟩, hRp⟩

/-- `augMiddleExcessSet` is invariant under `AugRibbon.mapPerm`. -/
theorem mem_augMiddleExcessSet_mapPerm {n d D_V C : ℕ} (σ : Equiv.Perm (Fin n)) (R : AugRibbon n) :
    R.mapPerm σ ∈ augMiddleExcessSet n d D_V C ↔ R ∈ augMiddleExcessSet n d D_V C := by
  classical
  have hbase : ∀ T₀ : Ribbon n,
      (T₀.mapPerm σ ∈ validMiddleMidSkeletons n d D_V ∧
        (T₀.mapPerm σ).V.card + C * d < (T₀.mapPerm σ).midEdges.card) ↔
      (T₀ ∈ validMiddleMidSkeletons n d D_V ∧ T₀.V.card + C * d < T₀.midEdges.card) := by
    intro T₀
    have h1 : T₀.mapPerm σ ∈ validMiddleMidSkeletons n d D_V ↔
        T₀ ∈ validMiddleMidSkeletons n d D_V := by
      simp only [mem_validMiddleMidSkeletons, mem_properRibbonsLe,
        Ribbon.mapPerm_isProper, Ribbon.mapPerm_isMiddle, Ribbon.mapPerm_isMidSkeleton]
      simp
    have h2 : (T₀.mapPerm σ).V.card + C * d < (T₀.mapPerm σ).midEdges.card ↔
        T₀.V.card + C * d < T₀.midEdges.card := by
      rw [Ribbon.mapPerm_midEdges, Finset.card_map]; simp
    exact and_congr h1 h2
  unfold augMiddleExcessSet
  simp only [Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨T₁, hT₁, hR₁⟩
    have hinv := Ribbon.mapPerm_inv_cancel σ T₁
    refine ⟨T₁.mapPerm σ⁻¹, (hbase (T₁.mapPerm σ⁻¹)).mp (by rw [hinv]; exact hT₁),
      (mem_permMiddleOfMidSet_mapPerm σ (T₁.mapPerm σ⁻¹) R).mp (by rw [hinv]; exact hR₁)⟩
  · rintro ⟨T₀, hT₀, hR₀⟩
    exact ⟨T₀.mapPerm σ, (hbase T₀).mpr hT₀, (mem_permMiddleOfMidSet_mapPerm σ T₀ R).mpr hR₀⟩

/-- Conditioned weight on `10`-sparse middle ribbons coming from `augMiddleExcessSet`. -/
noncomputable def middleExcessCondWeight (n d D_V C : ℕ) (k p : ℝ) (U : AugRibbon n) : ℝ :=
  condWeight 7 3 KeepMiddle p (augMiddleExcessSet n d D_V C) (stdWeight k p) U

/-- `middleExcessCondWeight` is `Equiv.Perm (Fin n)`-invariant. -/
theorem middleExcessCondWeight_mapPerm {n d D_V C : ℕ} (σ : Equiv.Perm (Fin n)) (k p : ℝ)
    (U : AugRibbon n) :
    middleExcessCondWeight n d D_V C k p (U.mapPerm σ) =
      middleExcessCondWeight n d D_V C k p U :=
  condWeight_mapPerm 7 3 p σ (KeepMiddle_mapPerm σ) (mem_augMiddleExcessSet_mapPerm σ)
    (fun R _ ↦ stdWeight_mapPerm σ k p R) U

/-- General `≤ 2 * |stdWeight|` bound for `middleExcessCondWeight`. -/
theorem middleExcessCondWeight_abs_le_two {n d D_V C : ℕ} {k p : ℝ} (hd : 1 ≤ d)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hsmall : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    {U : AugRibbon n} (hU : U ∈ augMiddleSet n d D_V (D_V ^ 2)) (hUsp : U.IsSparse 10) :
    |middleExcessCondWeight n d D_V C k p U| ≤ 2 * |stdWeight k p U| :=
  condWeight_sub_abs_le_two hp0 hp12 hsmall (augMiddleExcessSet_subset hd) hUsp
    (augMiddleSet_valid hU).2.1
    (fun _ hR ↦ ⟨(augMiddleSet_valid hR).1, (augMiddleSet_valid hR).2.2.1,
      fun F hF ↦ ((augMiddleSet_valid hR).2.2.2 F hF).1⟩)

/-- Excess decay bound for `middleExcessCondWeight` when `U.E.card ≤ U.V.card + (C / 2) * d`. -/
theorem middleExcessCondWeight_excess_abs_le {n d D_V C : ℕ} {k p : ℝ} (hd : 1 ≤ d) (hC : 2 ≤ C)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hsmall : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    {U : AugRibbon n} (hU : U ∈ augMiddleSet n d D_V (D_V ^ 2))
    (hUcap : U.E.card ≤ U.V.card + (C / 2) * d) :
    |middleExcessCondWeight n d D_V C k p U| ≤
      2 * (4 * (D_V : ℝ) ^ 4 * p) ^ ((C / 2) * d) * |stdWeight k p U| := by
  classical
  have hm : 1 ≤ (C / 2) * d := Nat.mul_pos (by omega) hd
  refine condWeight_sub_excess_abs_le hm hp0 hp12 hsmall (augMiddleExcessSet_subset hd)
    (augMiddleSet_valid hU).2.1
    (fun _ hR ↦ ⟨(augMiddleSet_valid hR).1, (augMiddleSet_valid hR).2.2.1,
      fun F hF ↦ ((augMiddleSet_valid hR).2.2.2 F hF).1⟩) ?_
  intro R hRm hsubR
  obtain ⟨T₀, hT₀, hRperm⟩ := Finset.mem_biUnion.mp hRm
  obtain ⟨hT₀v, hT₀gt⟩ := Finset.mem_filter.mp hT₀
  have hT₀sk := (Finset.mem_filter.mp hT₀v).2.2
  have hsk_eq := (mem_permMiddleOfMidSet_props hT₀sk hRperm).2.1
  have hRV : R.V = T₀.V := congrArg Ribbon.V hsk_eq
  have hRmid : T₀.midEdges ⊆ R.toRibbon.edgeSupport := by
    have h1 : T₀.midEdges = R.toRibbon.midEdges := by
      rw [← hT₀sk.2, ← hsk_eq]; ext e
      simp [Ribbon.edgeSupport_eq]
    rw [h1]; exact Finset.filter_subset _ _
  have hRE_gt : U.V.card + C * d < R.toRibbon.edgeSupport.card := by
    rw [hsubR.1, hRV]
    exact lt_of_lt_of_le hT₀gt (Finset.card_le_card hRmid)
  have hUE_eq : U.toRibbon.edgeSupport.card = U.E.card :=
    Multiset.toFinset_card_of_nodup (Ribbon.isProper_iff.mp hsubR.2.2.2.2.2.1)
  have hCd : (C / 2) * d + (C / 2) * d ≤ C * d := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right d (by omega)
  omega

/-- Fiberwise conditioning of `augMiddleExcessSet` for fixed `vab`. -/
private lemma middleExcess_vab_cond_eq {n d D_V C : ℕ} {k p : ℝ} (hd : 1 ≤ d)
    (hp0 : 0 < p) (hp1 : p < 1) {ω : NonDiagEdge n → Bool}
    (hsparse : IsLocallySparse D_V 7 ω) (vT : Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) :
    ∑ U ∈ (augMiddleExcessSet n d D_V C).filter (fun U ↦ U.vab = vT),
        stdWeight k p U • U.subMatrix d p ω =
      ∑ U ∈ (@Finset.filter _ (AugRibbon.IsSparse 10) (Classical.decPred _)
            (augMiddleSet n d D_V (D_V ^ 2))).filter
          (fun U ↦ U.vab = vT),
        middleExcessCondWeight n d D_V C k p U • U.subMatrix d p ω := by
  classical
  set 𝒮 := (augMiddleSet n d D_V (D_V ^ 2)).filter fun R ↦ R.vab = vT
  set 𝒮_sub := (augMiddleExcessSet n d D_V C).filter fun R ↦ R.vab = vT
  have hsub : 𝒮_sub ⊆ 𝒮 := Finset.filter_subset_filter _ (augMiddleExcessSet_subset hd)
  have hvalid : ∀ R ∈ 𝒮, R.toRibbon.IsProper ∧ R.V.card ≤ D_V ∧
      (validResFinset KeepMiddle R).Nonempty ∧
      ∀ F ∈ validResFinset KeepMiddle R,
        (F.card ≤ 3 * R.nonABVerts.card ∧
          R.toRibbon.edgeSupport \ F ⊆ edgesInside R.nonABVerts) ∧
        ∀ (E' : Finset (NonDiagEdge n)) (hE' : E' ⊆ R.toRibbon.edgeSupport),
          F ⊆ E' → R.withEdges E' hE' ∈ 𝒮 := by
    intro R hR
    obtain ⟨hRm, hRv⟩ := Finset.mem_filter.mp hR
    obtain ⟨hp, hV, hne, hres⟩ := augMiddleSet_valid hRm
    exact ⟨hp, hV, hne, fun F hF ↦ ⟨(hres F hF).1, fun E' hE' hFE' ↦
      Finset.mem_filter.mpr ⟨(hres F hF).2 E' hE' hFE', hRv⟩⟩⟩
  rw [condition_subfamily_eq (d := d) (s_base := 7) (s_res := 3) (Keep := KeepMiddle)
    hp0 hp1 hsparse hsub (stdWeight k p) hvalid]
  have hfilt : 𝒮.filter (AugRibbon.IsSparse 10) =
      ((augMiddleSet n d D_V (D_V ^ 2)).filter (AugRibbon.IsSparse 10)).filter
        (fun U ↦ U.vab = vT) := by
    ext U; simp only [𝒮, Finset.mem_filter]; tauto
  rw [hfilt]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  have hUv : U.vab = vT := (Finset.mem_filter.mp hU).2
  congr 1
  exact condWeight_filter_vab 7 3 KeepMiddle p (augMiddleExcessSet n d D_V C) (stdWeight k p)
    (fun R hR ↦ (augMiddleSet_valid (augMiddleExcessSet_subset hd hR)).1) vT hUv

/-- All sparse properly-composable `(left, middle, left)` triples. -/
@[expose] noncomputable def validTEdgeInitItems (n d D_V : ℕ) :
    Finset ((AugRibbon n × AugRibbon n) × AugRibbon n) := by
  classical
  let Ls := (augLeftSet n d D_V).filter (AugRibbon.IsSparse 9)
  let Ms := (augMiddleSet n d D_V (D_V ^ 2)).filter (AugRibbon.IsSparse 10)
  exact ((Ls ×ˢ Ms) ×ˢ Ls).filter fun x ↦
    IsProperlyComposableTriple x.1.1.toRibbon x.1.2.toRibbon x.2.toRibbon

/-- Conditioned weight product on `validTEdgeInitItems` for `augTEdgeInitAll`. -/
noncomputable def tEdgeInitWeight (n d D_V C : ℕ) (k p : ℝ)
    (x : (AugRibbon n × AugRibbon n) × AugRibbon n) : ℝ :=
  leftCondWeight n d D_V k p x.1.1 *
    middleExcessCondWeight n d D_V C k p x.1.2 *
    leftCondWeight n d D_V k p x.2

/-- Sparse conditioned expansion of `augTEdgeInitAll`. -/
@[expose] noncomputable def sparseAugTEdgeInitAll (n d D_V C : ℕ) (k p : ℝ)
    (ω : NonDiagEdge n → Bool) : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  ∑ x ∈ validTEdgeInitItems n d D_V,
    tEdgeInitWeight n d D_V C k p x •
      (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω * (x.2.subMatrix d p ω)ᵀ)

/-- `validTEdgeInitItems` is invariant under `tripleMapPerm`. -/
theorem mem_validTEdgeInitItems_mapPerm {n d D_V : ℕ} (σ : Equiv.Perm (Fin n))
    (x : (AugRibbon n × AugRibbon n) × AugRibbon n) :
    tripleMapPerm σ x ∈ validTEdgeInitItems n d D_V ↔ x ∈ validTEdgeInitItems n d D_V := by
  have hsp : ∀ s (R : AugRibbon n), (R.mapPerm σ).IsSparse s ↔ R.IsSparse s := fun s R ↦ by
    simp only [AugRibbon.isSparse_iff, AugRibbon.mapPerm_nonABEdges, AugRibbon.mapPerm_nonABVerts,
      Finset.card_map]
  have hpc : IsProperlyComposableTriple (x.1.1.mapPerm σ).toRibbon (x.1.2.mapPerm σ).toRibbon
        (x.2.mapPerm σ).toRibbon ↔
      IsProperlyComposableTriple x.1.1.toRibbon x.1.2.toRibbon x.2.toRibbon := by
    have h1 : (x.1.1.mapPerm σ).toRibbon.B = (x.1.2.mapPerm σ).toRibbon.A ↔
        x.1.1.toRibbon.B = x.1.2.toRibbon.A := by simp
    have h2 : (x.1.2.mapPerm σ).toRibbon.B = (x.2.mapPerm σ).toRibbon.B ↔
        x.1.2.toRibbon.B = x.2.toRibbon.B := by simp
    have hL : leftIntersectVerts (x.1.1.mapPerm σ).toRibbon (x.1.2.mapPerm σ).toRibbon
          (x.2.mapPerm σ).toRibbon =
        (leftIntersectVerts x.1.1.toRibbon x.1.2.toRibbon x.2.toRibbon).map σ.toEmbedding := by
      simp only [leftIntersectVerts_eq, AugRibbon.mapPerm_toRibbon, Ribbon.mapPerm_V,
        Ribbon.mapPerm_B,
        ← Finset.map_sdiff, ← Finset.map_union, ← Finset.map_inter]
    have hR : rightIntersectVerts (x.1.1.mapPerm σ).toRibbon (x.1.2.mapPerm σ).toRibbon
          (x.2.mapPerm σ).toRibbon =
        (rightIntersectVerts x.1.1.toRibbon x.1.2.toRibbon x.2.toRibbon).map σ.toEmbedding := by
      simp only [rightIntersectVerts_eq, AugRibbon.mapPerm_toRibbon, Ribbon.mapPerm_V,
        Ribbon.mapPerm_B,
        ← Finset.map_sdiff, ← Finset.map_union, ← Finset.map_inter]
    simp only [isProperlyComposableTriple_eq, h1, h2, hL, hR, Finset.map_eq_empty]
  simp only [validTEdgeInitItems, tripleMapPerm_eq, Finset.mem_filter, Finset.mem_product,
    mem_augLeftSet_mapPerm, mem_augMiddleSet_mapPerm, hsp, hpc]

/-- `tEdgeInitWeight` is invariant under `tripleMapPerm`. -/
theorem tEdgeInitWeight_mapPerm {n d D_V C : ℕ} (σ : Equiv.Perm (Fin n)) (k p : ℝ)
    (x : (AugRibbon n × AugRibbon n) × AugRibbon n) :
    tEdgeInitWeight n d D_V C k p (tripleMapPerm σ x) = tEdgeInitWeight n d D_V C k p x := by
  simp only [tEdgeInitWeight, tripleMapPerm_eq, leftCondWeight_mapPerm,
    middleExcessCondWeight_mapPerm]

/-- Raw triple expansion of `augTEdgeInitAll` over
`augLeftSet × augMiddleExcessSet × augLeftSet`. -/
private lemma augTEdgeInitAll_eq_raw {n d D_V C : ℕ} {k p : ℝ} (ω : NonDiagEdge n → Bool) :
    augTEdgeInitAll n d D_V C k p ω =
      ∑ x ∈ @Finset.filter _
          (fun x : (AugRibbon n × AugRibbon n) × AugRibbon n ↦
            IsProperlyComposableTriple x.1.1.toRibbon x.1.2.toRibbon x.2.toRibbon)
          (Classical.decPred _)
          ((augLeftSet n d D_V ×ˢ augMiddleExcessSet n d D_V C) ×ˢ augLeftSet n d D_V),
        (stdWeight k p x.1.1 * stdWeight k p x.1.2 * stdWeight k p x.2) •
          (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω * (x.2.subMatrix d p ω)ᵀ) := by
  classical
  let rawSet : Finset ((AugRibbon n × AugRibbon n) × AugRibbon n) :=
    ((augLeftSet n d D_V ×ˢ augMiddleExcessSet n d D_V C) ×ˢ augLeftSet n d D_V).filter fun x ↦
      IsProperlyComposableTriple x.1.1.toRibbon x.1.2.toRibbon x.2.toRibbon
  change augTEdgeInitAll n d D_V C k p ω = ∑ x ∈ rawSet, _
  simp only [augTEdgeInitAll_eq]
  let lefts := validLeftMidSkeletons n d D_V
  let mids := validMiddleMidSkeletons n d D_V
  let bad := ((lefts ×ˢ mids) ×ˢ lefts).filter fun x₀ ↦
    IsProperlyComposableTriple x₀.1.1 x₀.1.2 x₀.2 ∧ x₀.1.2.V.card + C * d < x₀.1.2.midEdges.card
  let skOf : (AugRibbon n × AugRibbon n) × AugRibbon n → (Ribbon n × Ribbon n) × Ribbon n :=
    fun x ↦ ((x.1.1.toRibbon, x.1.2.toRibbon.midSkeleton), x.2.toRibbon)
  have hmaps : ∀ x ∈ rawSet, skOf x ∈ bad := by
    intro ⟨⟨U1, U2⟩, U3⟩ hx
    obtain ⟨hprod, hpc⟩ := Finset.mem_filter.mp hx
    obtain ⟨h12, h3m⟩ := Finset.mem_product.mp hprod
    obtain ⟨h1m, h2m⟩ := Finset.mem_product.mp h12
    obtain ⟨L1, hL1, rfl⟩ := Finset.mem_image.mp h1m
    obtain ⟨T0, hT0, hU2⟩ := Finset.mem_biUnion.mp h2m
    obtain ⟨L3, hL3, rfl⟩ := Finset.mem_image.mp h3m
    obtain ⟨hT0v, hT0gt⟩ := Finset.mem_filter.mp hT0
    have hsk2 : U2.toRibbon.midSkeleton = T0 :=
      (mem_permMiddleOfMidSet_props (Finset.mem_filter.mp hT0v).2.2 hU2).2.1
    have h1r : (augLeftOfMid L1).toRibbon = L1 := rfl
    have h3r : (augLeftOfMid L3).toRibbon = L3 := rfl
    have hV2 : U2.toRibbon.V = T0.V := by rw [← hsk2]; simp
    have hA2 : U2.toRibbon.A = T0.A := by rw [← hsk2]; simp
    have hB2 : U2.toRibbon.B = T0.B := by rw [← hsk2]; simp
    have hpc0 : IsProperlyComposableTriple L1 T0 L3 := by
      simpa only [isProperlyComposableTriple_eq, leftIntersectVerts_eq, rightIntersectVerts_eq,
        h1r, h3r, hV2, hA2, hB2] using hpc
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hL1, ?_⟩, hL3⟩,
      ?_, ?_⟩
    · change U2.toRibbon.midSkeleton ∈ mids; rw [hsk2]; exact hT0v
    · change IsProperlyComposableTriple (augLeftOfMid L1).toRibbon U2.toRibbon.midSkeleton
        (augLeftOfMid L3).toRibbon
      rw [h1r, h3r, hsk2]; exact hpc0
    · change U2.toRibbon.midSkeleton.V.card + C * d < U2.toRibbon.midSkeleton.midEdges.card
      rw [hsk2]; exact hT0gt
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr (by ext x; simp [bad, lefts, mids]) fun ⟨⟨L₀, T₀⟩, L'₀⟩ hx₀ ↦ ?_
  obtain ⟨hprod₀, hpc₀, hgt₀⟩ := Finset.mem_filter.mp hx₀
  obtain ⟨hLT₀, hL'₀⟩ := Finset.mem_product.mp hprod₀
  obtain ⟨hL₀, hT₀⟩ := Finset.mem_product.mp hLT₀
  have hT₀sk := (Finset.mem_filter.mp hT₀).2.2
  have hT₀ex : T₀ ∈ (validMiddleMidSkeletons n d D_V).filter
      (fun T ↦ T.V.card + C * d < T.midEdges.card) :=
    Finset.mem_filter.mpr ⟨hT₀, hgt₀⟩
  have hfib : rawSet.filter (fun x ↦ skOf x = ((L₀, T₀), L'₀)) =
      (permMiddleOfMidSet T₀).image fun U_T ↦ ((augLeftOfMid L₀, U_T), augLeftOfMid L'₀) := by
    ext ⟨⟨U1, U2⟩, U3⟩
    simp only [rawSet, skOf, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, ⟨hsk1, hsk2⟩, hsk3⟩
      obtain ⟨L1, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨L3, _, rfl⟩ := Finset.mem_image.mp h3
      have hL1eq : L1 = L₀ := hsk1
      have hL3eq : L3 = L'₀ := hsk3
      subst hL1eq; subst hL3eq
      obtain ⟨T1, hT1, hU2⟩ := Finset.mem_biUnion.mp h2
      have hT1eq : T1 = T₀ :=
        (mem_permMiddleOfMidSet_props (Finset.mem_filter.mp
          (Finset.mem_filter.mp hT1).1).2.2 hU2).2.1.symm.trans hsk2
      subst hT1eq
      exact ⟨U2, hU2, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨U_T, hUT, ⟨rfl, rfl⟩, rfl⟩
      have hsk2 : U_T.toRibbon.midSkeleton = T₀ :=
        (mem_permMiddleOfMidSet_props hT₀sk hUT).2.1
      have h1r : (augLeftOfMid L₀).toRibbon = L₀ := rfl
      have h3r : (augLeftOfMid L'₀).toRibbon = L'₀ := rfl
      have hV2 : U_T.toRibbon.V = T₀.V := by
        rw [← hsk2]; simp
      have hA2 : U_T.toRibbon.A = T₀.A := by
        rw [← hsk2]; simp
      have hB2 : U_T.toRibbon.B = T₀.B := by
        rw [← hsk2]; simp
      have hpcU : IsProperlyComposableTriple (augLeftOfMid L₀).toRibbon U_T.toRibbon
          (augLeftOfMid L'₀).toRibbon := by
        simpa only [isProperlyComposableTriple_eq, leftIntersectVerts_eq, rightIntersectVerts_eq,
          h1r, h3r, hV2, hA2, hB2] using hpc₀
      exact ⟨⟨⟨⟨Finset.mem_image_of_mem _ hL₀,
        Finset.mem_biUnion.mpr ⟨T₀, hT₀ex, hUT⟩⟩,
        Finset.mem_image_of_mem _ hL'₀⟩, hpcU⟩, ⟨rfl, hsk2⟩, rfl⟩
  rw [hfib, Finset.sum_image (by intro a _ b _ h; simpa using h)]
  simp only [augChainMat_nil, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun U_T _ ↦ ?_
  simp only [stdWeight_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, smul_smul]
  congr 1
  rw [show (augLeftOfMid L₀).toRibbon = L₀ from rfl,
    show (augLeftOfMid L'₀).toRibbon = L'₀ from rfl]
  ring

/-- Helper: triple matrix-sum distributivity. -/
private lemma triple_mat_sum_mul {n d : ℕ}
    (s1 s2 s3 : Finset (AugRibbon n)) (w1 w2 w3 : AugRibbon n → ℝ) (p : ℝ)
    (ω : NonDiagEdge n → Bool) :
    ∑ x ∈ (s1 ×ˢ s2) ×ˢ s3,
        (w1 x.1.1 * w2 x.1.2 * w3 x.2) •
          (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω * (x.2.subMatrix d p ω)ᵀ) =
      (∑ U1 ∈ s1, w1 U1 • U1.subMatrix d p ω) *
      (∑ U2 ∈ s2, w2 U2 • U2.subMatrix d p ω) *
      (∑ U3 ∈ s3, w3 U3 • U3.subMatrix d p ω)ᵀ := by
  rw [Matrix.transpose_sum, Finset.sum_product, Finset.sum_product]
  symm
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun U1 _ ↦ ?_
  have h12 : (w1 U1 • U1.subMatrix d p ω) * (∑ U2 ∈ s2, w2 U2 • U2.subMatrix d p ω) =
      ∑ U2 ∈ s2, (w1 U1 • U1.subMatrix d p ω) * (w2 U2 • U2.subMatrix d p ω) :=
    Finset.mul_sum ..
  rw [h12, Finset.sum_mul]
  refine Finset.sum_congr rfl fun U2 _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun U3 _ ↦ ?_
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1; ring

/-- **Exact sparse conditioning identity for `augTEdgeInitAll`**: on any locally `7`-sparse graph
`ω`, `augTEdgeInitAll = sparseAugTEdgeInitAll`. -/
theorem augTEdgeInitAll_eq_sparse {n d D_V C : ℕ} {k p : ℝ} (hd : 1 ≤ d)
    (hp0 : 0 < p) (hp1 : p < 1) {ω : NonDiagEdge n → Bool}
    (hsparse : IsLocallySparse D_V 7 ω) :
    augTEdgeInitAll n d D_V C k p ω = sparseAugTEdgeInitAll n d D_V C k p ω := by
  classical
  rw [augTEdgeInitAll_eq_raw ω]
  unfold sparseAugTEdgeInitAll validTEdgeInitItems
  dsimp only
  let rawSet := ((augLeftSet n d D_V ×ˢ augMiddleExcessSet n d D_V C) ×ˢ
      augLeftSet n d D_V).filter fun x ↦
    IsProperlyComposableTriple x.1.1.toRibbon x.1.2.toRibbon x.2.toRibbon
  let spSet := (((augLeftSet n d D_V).filter (AugRibbon.IsSparse 9) ×ˢ
      (augMiddleSet n d D_V (D_V ^ 2)).filter (AugRibbon.IsSparse 10)) ×ˢ
      (augLeftSet n d D_V).filter (AugRibbon.IsSparse 9)).filter fun x ↦
    IsProperlyComposableTriple x.1.1.toRibbon x.1.2.toRibbon x.2.toRibbon
  change ∑ x ∈ rawSet, _ = ∑ x ∈ spSet, _
  let vabOf : (AugRibbon n × AugRibbon n) × AugRibbon n →
      (Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) ×
      (Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) ×
      (Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) :=
    fun x ↦ (x.1.1.vab, x.1.2.vab, x.2.vab)
  let V := rawSet.image vabOf ∪ spSet.image vabOf
  rw [← Finset.sum_fiberwise_of_maps_to (g := vabOf) (t := V)
      (fun x hx ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)),
    ← Finset.sum_fiberwise_of_maps_to (g := vabOf) (t := V)
      (fun x hx ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))]
  refine Finset.sum_congr rfl fun ⟨v1, v2, v3⟩ _ ↦ ?_
  have hpc_vab : ∀ x : (AugRibbon n × AugRibbon n) × AugRibbon n, vabOf x = (v1, v2, v3) →
      (IsProperlyComposableTriple x.1.1.toRibbon x.1.2.toRibbon x.2.toRibbon ↔
        v1.2.2 = v2.2.1 ∧ v2.2.2 = v3.2.2 ∧
        ((v1.1 \ v1.2.2) ∩ (v2.1 ∪ v3.1)) = ∅ ∧ ((v3.1 \ v3.2.2) ∩ (v1.1 ∪ v2.1)) = ∅) := by
    intro x hv
    have h1 := congrArg Prod.fst hv
    have h2 := congrArg (fun z ↦ z.2.1) hv
    have h3 := congrArg (fun z ↦ z.2.2) hv
    have hV1 : x.1.1.toRibbon.V = v1.1 := congrArg Prod.fst h1
    have hB1 : x.1.1.toRibbon.B = v1.2.2 := congrArg (fun z ↦ z.2.2) h1
    have hV2 : x.1.2.toRibbon.V = v2.1 := congrArg Prod.fst h2
    have hA2 : x.1.2.toRibbon.A = v2.2.1 := congrArg (fun z ↦ z.2.1) h2
    have hB2 : x.1.2.toRibbon.B = v2.2.2 := congrArg (fun z ↦ z.2.2) h2
    have hV3 : x.2.toRibbon.V = v3.1 := congrArg Prod.fst h3
    have hB3 : x.2.toRibbon.B = v3.2.2 := congrArg (fun z ↦ z.2.2) h3
    simp only [isProperlyComposableTriple_eq, leftIntersectVerts_eq, rightIntersectVerts_eq,
      hV1, hB1, hV2, hA2, hB2, hV3, hB3]
  by_cases hcond : v1.2.2 = v2.2.1 ∧ v2.2.2 = v3.2.2 ∧
      ((v1.1 \ v1.2.2) ∩ (v2.1 ∪ v3.1)) = ∅ ∧ ((v3.1 \ v3.2.2) ∩ (v1.1 ∪ v2.1)) = ∅
  · have hLfib : rawSet.filter (fun x ↦ vabOf x = (v1, v2, v3)) =
        (((augLeftSet n d D_V).filter fun U ↦ U.vab = v1) ×ˢ
          ((augMiddleExcessSet n d D_V C).filter fun U ↦ U.vab = v2)) ×ˢ
          ((augLeftSet n d D_V).filter fun U ↦ U.vab = v3) := by
      ext x; simp only [rawSet, Finset.mem_filter, Finset.mem_product, vabOf, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, hv1, hv2, hv3⟩
        exact ⟨⟨⟨h1, hv1⟩, ⟨h2, hv2⟩⟩, ⟨h3, hv3⟩⟩
      · rintro ⟨⟨⟨h1, hv1⟩, ⟨h2, hv2⟩⟩, ⟨h3, hv3⟩⟩
        have hvv : vabOf x = (v1, v2, v3) := Prod.ext hv1 (Prod.ext hv2 hv3)
        exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, (hpc_vab x hvv).mpr hcond⟩, hv1, hv2, hv3⟩
    have hRfib : spSet.filter (fun x ↦ vabOf x = (v1, v2, v3)) =
        ((((augLeftSet n d D_V).filter (AugRibbon.IsSparse 9)).filter fun U ↦ U.vab = v1) ×ˢ
          (((augMiddleSet n d D_V (D_V ^ 2)).filter (AugRibbon.IsSparse 10)).filter
            fun U ↦ U.vab = v2)) ×ˢ
          (((augLeftSet n d D_V).filter (AugRibbon.IsSparse 9)).filter fun U ↦ U.vab = v3) := by
      ext x; simp only [spSet, Finset.mem_filter, Finset.mem_product, vabOf, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨⟨⟨h1, h1s⟩, ⟨h2, h2s⟩⟩, ⟨h3, h3s⟩⟩, _⟩, hv1, hv2, hv3⟩
        exact ⟨⟨⟨⟨h1, h1s⟩, hv1⟩, ⟨⟨h2, h2s⟩, hv2⟩⟩, ⟨⟨h3, h3s⟩, hv3⟩⟩
      · rintro ⟨⟨⟨⟨h1, h1s⟩, hv1⟩, ⟨⟨h2, h2s⟩, hv2⟩⟩, ⟨⟨h3, h3s⟩, hv3⟩⟩
        have hvv : vabOf x = (v1, v2, v3) := Prod.ext hv1 (Prod.ext hv2 hv3)
        exact ⟨⟨⟨⟨⟨h1, h1s⟩, ⟨h2, h2s⟩⟩, ⟨h3, h3s⟩⟩, (hpc_vab x hvv).mpr hcond⟩, hv1, hv2, hv3⟩
    have hRprod : ∑ x ∈ ((((augLeftSet n d D_V).filter (AugRibbon.IsSparse 9)).filter
            fun U ↦ U.vab = v1) ×ˢ
          (((augMiddleSet n d D_V (D_V ^ 2)).filter (AugRibbon.IsSparse 10)).filter
            fun U ↦ U.vab = v2)) ×ˢ
          (((augLeftSet n d D_V).filter (AugRibbon.IsSparse 9)).filter fun U ↦ U.vab = v3),
        tEdgeInitWeight n d D_V C k p x •
          (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω * (x.2.subMatrix d p ω)ᵀ) =
        (∑ U ∈ ((augLeftSet n d D_V).filter (AugRibbon.IsSparse 9)).filter fun U ↦ U.vab = v1,
            leftCondWeight n d D_V k p U • U.subMatrix d p ω) *
        (∑ U ∈ ((augMiddleSet n d D_V (D_V ^ 2)).filter (AugRibbon.IsSparse 10)).filter
            fun U ↦ U.vab = v2,
            middleExcessCondWeight n d D_V C k p U • U.subMatrix d p ω) *
        (∑ U ∈ ((augLeftSet n d D_V).filter (AugRibbon.IsSparse 9)).filter fun U ↦ U.vab = v3,
            leftCondWeight n d D_V k p U • U.subMatrix d p ω)ᵀ := by
      simp only [tEdgeInitWeight]
      exact triple_mat_sum_mul _ _ _ (leftCondWeight n d D_V k p)
        (middleExcessCondWeight n d D_V C k p) (leftCondWeight n d D_V k p) p ω
    rw [hLfib, hRfib,
      triple_mat_sum_mul _ _ _ (stdWeight k p) (stdWeight k p) (stdWeight k p) p ω, hRprod,
      left_vab_cond_eq hp0 hp1 hsparse v1,
      middleExcess_vab_cond_eq hd hp0 hp1 hsparse v2,
      left_vab_cond_eq hp0 hp1 hsparse v3]
    have hsw : ∀ v : Finset (Fin n) × Finset (Fin n) × Finset (Fin n),
        ((augLeftSet n d D_V).filter fun U ↦ U.vab = v).filter (AugRibbon.IsSparse 9) =
          ((augLeftSet n d D_V).filter (AugRibbon.IsSparse 9)).filter fun U ↦ U.vab = v :=
      fun v ↦ by ext U; simp only [Finset.mem_filter]; tauto
    rw [hsw v1, hsw v3]
  · have hL0 : rawSet.filter (fun x ↦ vabOf x = (v1, v2, v3)) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        hcond ((hpc_vab x (Finset.mem_filter.mp hx).2).mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2)
    have hR0 : spSet.filter (fun x ↦ vabOf x = (v1, v2, v3)) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        hcond ((hpc_vab x (Finset.mem_filter.mp hx).2).mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2)
    rw [hL0, hR0, Finset.sum_empty, Finset.sum_empty]

/-! ### Section 2: Piece A + Piece B Frobenius bounds and `augTEdgeInitAll_bound` -/

/-- Pure scalar assembly for initial edge-truncation single-triple bounds (Piece A and Piece B). -/
private lemma edgeInit_scalar_assemble {n d D_V r_tot r_eff : ℕ}
    {k p M_m B_c E_sum F : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V)
    (hp0 : 0 < p) (hk : 0 ≤ k) (hMm_ge1 : 1 ≤ M_m) (hBc_ge1 : 1 ≤ B_c)
    (hE_nn : 0 ≤ E_sum)
    (hr_bd : (8 * (D_V : ℝ)) ^ r_tot * (Real.sqrt (2 * p)) ^ r_eff ≤ F)
    (hdecay : M_m ^ 2 * B_c * (3 * (D_V : ℝ)) *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) ≤ 1) :
    (3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) *
      ((40 : ℝ) ^ 3 * B_c ^ E_sum * (8 * (D_V : ℝ)) ^ r_tot) *
      (8 * M_m ^ (2 * E_sum) * (k / (n : ℝ)) ^ E_sum) *
      (Real.sqrt (d.factorial : ℝ) * ((3 * (D_V : ℝ)) ^ E_sum * (3 * (D_V : ℝ)) ^ d) *
        ((Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum * (Real.sqrt (2 * p)) ^ r_eff *
          (2 * (n : ℝ)) ^ (4 * d))) ≤
    F * (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4) ^ d := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1_le_d : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdec_pow : (M_m ^ 2 * B_c * (3 * (D_V : ℝ)) *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ^ E_sum ≤ 1 :=
    Real.rpow_le_one (by positivity) hdecay hE_nn
  have hdec_exp : M_m ^ (2 * E_sum) * B_c ^ E_sum * (3 * (D_V : ℝ)) ^ E_sum *
        (k / (n : ℝ)) ^ E_sum * (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum ≤ 1 := by
    have hM : M_m ^ (2 * E_sum) = (M_m ^ 2) ^ E_sum := by
      rw [← Real.rpow_natCast M_m 2, ← Real.rpow_mul (by positivity)]; push_cast; rfl
    have hkn : (k / (n : ℝ)) ^ E_sum * (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum =
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) ^ E_sum := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
    calc M_m ^ (2 * E_sum) * B_c ^ E_sum * (3 * (D_V : ℝ)) ^ E_sum *
          (k / (n : ℝ)) ^ E_sum * (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum
        = (M_m ^ 2) ^ E_sum * B_c ^ E_sum * (3 * (D_V : ℝ)) ^ E_sum *
            ((k / (n : ℝ)) ^ E_sum * (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum) := by
          rw [hM]; ring
      _ = (M_m ^ 2 * B_c * (3 * (D_V : ℝ)) *
            (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ^ E_sum := by
          rw [hkn, ← Real.mul_rpow (by positivity) (by positivity),
            ← Real.mul_rpow (by positivity) (by positivity),
            ← Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ 1 := hdec_pow
  have hfac_le : (d.factorial : ℝ) ≤ (d : ℝ) ^ d := by exact_mod_cast Nat.factorial_le_pow d
  have hsqrt_fac : Real.sqrt (d.factorial : ℝ) ≤ (d : ℝ) ^ d :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by
      calc (d.factorial : ℝ) ≤ (d : ℝ) ^ d := hfac_le
        _ ≤ (d : ℝ) ^ d * (d : ℝ) ^ d :=
            le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1_le_d)
        _ = ((d : ℝ) ^ d) ^ 2 := (sq _).symm⟩
  have hpref : (3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) * (40 : ℝ) ^ 3 * 8 *
        Real.sqrt (d.factorial : ℝ) * (3 * (D_V : ℝ)) ^ d * (2 * (n : ℝ)) ^ (4 * d) ≤
      (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4) ^ d := by
    have hnum : (3 : ℝ) ^ 3 * (40 : ℝ) ^ 3 * 8 ≤ (2 : ℝ) ^ 24 := by norm_num
    have h24 : (2 : ℝ) ^ 24 * (3 : ℝ) ^ d * (2 : ℝ) ^ (4 * d) ≤ ((2 : ℝ) ^ 30) ^ d := by
      have h3le : (3 : ℝ) ^ d ≤ (4 : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
      have h4_eq : (4 : ℝ) ^ d = (2 : ℝ) ^ (2 * d) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
      calc (2 : ℝ) ^ 24 * (3 : ℝ) ^ d * (2 : ℝ) ^ (4 * d)
          ≤ (2 : ℝ) ^ 24 * (2 : ℝ) ^ (2 * d) * (2 : ℝ) ^ (4 * d) := by rw [← h4_eq]; gcongr
        _ = (2 : ℝ) ^ (24 + 6 * d) := by
            rw [← pow_add, ← pow_add, show 24 + 2 * d + 4 * d = 24 + 6 * d by omega]
        _ ≤ (2 : ℝ) ^ (30 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = ((2 : ℝ) ^ 30) ^ d := by rw [pow_mul]
    have hd_pow : (d : ℝ) ^ 3 * ((d : ℝ) ^ d) ^ 2 * (d : ℝ) ^ d ≤ ((d : ℝ) ^ 6) ^ d := by
      have hre : (d : ℝ) ^ 3 * ((d : ℝ) ^ d) ^ 2 * (d : ℝ) ^ d = (d : ℝ) ^ (3 * d + 3) := by
        rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
      rw [hre, ← pow_mul]
      exact pow_le_pow_right₀ h1_le_d (by omega)
    calc (3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) * (40 : ℝ) ^ 3 * 8 *
          Real.sqrt (d.factorial : ℝ) * (3 * (D_V : ℝ)) ^ d * (2 * (n : ℝ)) ^ (4 * d)
        ≤ (3 * (d : ℝ)) ^ 3 * (((d : ℝ) ^ d) ^ 2) * (40 : ℝ) ^ 3 * 8 *
            (d : ℝ) ^ d * (3 * (D_V : ℝ)) ^ d * (2 * (n : ℝ)) ^ (4 * d) := by gcongr
      _ = ((3 : ℝ) ^ 3 * (40 : ℝ) ^ 3 * 8) *
            ((d : ℝ) ^ 3 * ((d : ℝ) ^ d) ^ 2 * (d : ℝ) ^ d) *
            ((3 : ℝ) ^ d * (2 : ℝ) ^ (4 * d)) *
            ((D_V : ℝ) ^ d * ((n : ℝ) ^ 4) ^ d) := by
          rw [mul_pow, mul_pow, mul_pow,
            show (n : ℝ) ^ (4 * d) = ((n : ℝ) ^ 4) ^ d by rw [pow_mul]]
          ring
      _ ≤ (2 : ℝ) ^ 24 * ((d : ℝ) ^ 6) ^ d * ((3 : ℝ) ^ d * (2 : ℝ) ^ (4 * d)) *
            ((D_V : ℝ) ^ d * ((n : ℝ) ^ 4) ^ d) := by gcongr
      _ = ((2 : ℝ) ^ 24 * (3 : ℝ) ^ d * (2 : ℝ) ^ (4 * d)) *
            (((d : ℝ) ^ 6) ^ d * (D_V : ℝ) ^ d * ((n : ℝ) ^ 4) ^ d) := by ring
      _ ≤ ((2 : ℝ) ^ 30) ^ d * (((d : ℝ) ^ 6) ^ d * (D_V : ℝ) ^ d * ((n : ℝ) ^ 4) ^ d) := by gcongr
      _ = (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4) ^ d := by simp only [mul_pow]; ring
  calc (3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) *
        ((40 : ℝ) ^ 3 * B_c ^ E_sum * (8 * (D_V : ℝ)) ^ r_tot) *
        (8 * M_m ^ (2 * E_sum) * (k / (n : ℝ)) ^ E_sum) *
        (Real.sqrt (d.factorial : ℝ) * ((3 * (D_V : ℝ)) ^ E_sum * (3 * (D_V : ℝ)) ^ d) *
          ((Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum * (Real.sqrt (2 * p)) ^ r_eff *
            (2 * (n : ℝ)) ^ (4 * d)))
      = ((3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) * (40 : ℝ) ^ 3 * 8 *
          Real.sqrt (d.factorial : ℝ) * (3 * (D_V : ℝ)) ^ d * (2 * (n : ℝ)) ^ (4 * d)) *
        (M_m ^ (2 * E_sum) * B_c ^ E_sum * (3 * (D_V : ℝ)) ^ E_sum *
          (k / (n : ℝ)) ^ E_sum * (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum) *
        ((8 * (D_V : ℝ)) ^ r_tot * (Real.sqrt (2 * p)) ^ r_eff) := by ring
    _ ≤ (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4) ^ d * 1 * F := by
        have h1 := mul_le_mul hpref hdec_exp (by positivity) (by positivity)
        exact mul_le_mul h1 hr_bd (by positivity) (by positivity)
    _ = F * (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4) ^ d := by ring

/-- High-edge triples in `validTEdgeInitItems` (`|E(U_T)| > |V(U_T)| + (C / 2) * d`). -/
private noncomputable def validTEdgeInitA (n d D_V C : ℕ) :
    Finset ((AugRibbon n × AugRibbon n) × AugRibbon n) := by
  classical
  exact (validTEdgeInitItems n d D_V).filter fun x ↦ x.1.2.V.card + (C / 2) * d < x.1.2.E.card

/-- Excess-conditioned triples in `validTEdgeInitItems` (`|E(U_T)| ≤ |V(U_T)| + (C / 2) * d`). -/
private noncomputable def validTEdgeInitB (n d D_V C : ℕ) :
    Finset ((AugRibbon n × AugRibbon n) × AugRibbon n) := by
  classical
  exact (validTEdgeInitItems n d D_V).filter fun x ↦ x.1.2.E.card ≤ x.1.2.V.card + (C / 2) * d

/-- Common single-triple Frobenius bound for `x ∈ validTEdgeInitItems` parameterized by an
arbitrary `cFunction` threshold `C_cf ≥ 4`, excess edge parameter `r_eff`, and weight multiplier
`mult ≥ 0` on `|middleExcessCondWeight|`. -/
private lemma tEdgeInit_single_core {n d D_V C C_cf : ℕ} {k p M_m mult F : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hC_cf : 4 ≤ C_cf)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hk : 0 ≤ k) (h8 : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (hmult_nn : 0 ≤ mult)
    (hdecay : M_m ^ 2 * cBase d C_cf * (3 * (D_V : ℝ)) *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) ≤ 1)
    {x : (AugRibbon n × AugRibbon n) × AugRibbon n}
    (hx : x ∈ validTEdgeInitItems n d D_V)
    (hwT_bd : |middleExcessCondWeight n d D_V C k p x.1.2| ≤ mult * stdWeight k p x.1.2)
    (r_eff : ℕ)
    (hr_eff_le : r_eff ≤ (AugShape.ofRibbon (tVertInitComp x)).E.card)
    (hedge_lb : (AugShape.ofRibbon (tVertInitComp x)).v + r_eff ≤
      (AugShape.ofRibbon (tVertInitComp x)).E.card + 6 * d)
    (hr_bd :
      let rOf : AugShape → ℕ := fun α ↦
        if C_cf * d < α.nonABVerts.card ∧ α.nonABVerts.card + C_cf * d < α.E.card
        then α.E.card - α.nonABVerts.card - C_cf * d else 0
      (8 * (D_V : ℝ)) ^ (rOf (AugShape.ofRibbon x.1.1) + rOf (AugShape.ofRibbon x.1.2) +
          rOf (AugShape.ofRibbon x.2)) * (Real.sqrt (2 * p)) ^ r_eff ≤ F) :
    |tEdgeInitWeight n d D_V C k p x| *
        Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
          Matrix.trace ((AugShape.ofRibbon (tVertInitComp x)).subGraphMatrix n d p ω *
            ((AugShape.ofRibbon (tVertInitComp x)).subGraphMatrix n d p ω)ᵀ)) ≤
      ((3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) *
        cFunction d D_V C_cf 10 (AugShape.ofRibbon x.1.1) *
        cFunction d D_V C_cf 10 (AugShape.ofRibbon x.1.2) *
        cFunction d D_V C_cf 10 (AugShape.ofRibbon x.2))⁻¹ *
      ((mult / 2) * F * (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4) ^ d) := by
  classical
  let αL := AugShape.ofRibbon x.1.1
  let αT := AugShape.ofRibbon x.1.2
  let αL' := AugShape.ofRibbon x.2
  let τ := AugShape.ofRibbon (tVertInitComp x)
  have hp1 : p < 1 := by linarith
  have hBc_ge1 : (1 : ℝ) ≤ cBase d C_cf := cBase_ge_one hd hC_cf
  have hBc_pos : 0 < cBase d C_cf := by linarith
  obtain ⟨hprod, hpc⟩ := Finset.mem_filter.mp hx
  obtain ⟨hLT, hL'f⟩ := Finset.mem_product.mp hprod
  obtain ⟨hLf, hTf⟩ := Finset.mem_product.mp hLT
  obtain ⟨hLm, hLsp⟩ := Finset.mem_filter.mp hLf
  obtain ⟨hTm, hTsp⟩ := Finset.mem_filter.mp hTf
  obtain ⟨hL'm, hL'sp⟩ := Finset.mem_filter.mp hL'f
  obtain ⟨L₀, hL₀, hLeq⟩ := Finset.mem_image.mp hLm
  obtain ⟨L'₀, hL'₀, hL'eq⟩ := Finset.mem_image.mp hL'm
  obtain ⟨T₀, hT₀, hUT⟩ := Finset.mem_biUnion.mp hTm
  have hαL_perm : αL.IsPermissibleShape d := by
    dsimp only [αL]; rw [← hLeq]; exact ofRibbon_isPermissibleShape_of_left hL₀
  have hαL'_perm : αL'.IsPermissibleShape d := by
    dsimp only [αL']; rw [← hL'eq]; exact ofRibbon_isPermissibleShape_of_left hL'₀
  have hαT_perm : αT.IsPermissibleShape d :=
    ofRibbon_isPermissibleShape_of_middle (Finset.mem_filter.mp hT₀).1 hUT
  have hαL_sp10 : αL.IsSparse 10 := by
    have h9 := (ofRibbon_isSparse (s := 9) x.1.1).mpr hLsp
    change αL.IsSparse 9 at h9; simp only [AugShape.isSparse_iff] at h9 ⊢; omega
  have hαT_sp10 : αT.IsSparse 10 := (ofRibbon_isSparse (s := 10) x.1.2).mpr hTsp
  have hαL'_sp10 : αL'.IsSparse 10 := by
    have h9 := (ofRibbon_isSparse (s := 9) x.2).mpr hL'sp
    change αL'.IsSparse 9 at h9; simp only [AugShape.isSparse_iff] at h9 ⊢; omega
  obtain ⟨hτ_nodup, hτ_disjF, hτ_disjQ, hτ_iso, hτ_vle, hτ_Ule, hτ_Vle, hτ_Ecard, _, hτ_w⟩ :=
    propCompTriple_props hLm hTm hL'm hpc
  let E_sum : ℝ := αL.vertexExcess + αT.vertexExcess + αL'.vertexExcess
  have hE_nn : 0 ≤ E_sum := by
    have h1 : (0 : ℝ) ≤ αL.vertexExcess :=
      le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num)) αL.vertexExcess_ge.2
    have h2 : (0 : ℝ) ≤ αT.vertexExcess :=
      le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num)) αT.vertexExcess_ge.2
    have h3 : (0 : ℝ) ≤ αL'.vertexExcess :=
      le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num)) αL'.vertexExcess_ge.2
    dsimp only [E_sum]; linarith
  have hv_le : (τ.v : ℝ) ≤ E_sum + (d : ℝ) := by
    have hτ_w' : τ.vertexExcess = E_sum := hτ_w
    rw [← hτ_w']; simp only [AugShape.vertexExcess_eq]
    have h2 : ((τ.U.card + τ.V.card : ℕ) : ℝ) / 2 ≤ (d : ℝ) := by
      have hU : τ.U.card ≤ d := hτ_Ule
      have hV : τ.V.card ≤ d := hτ_Vle
      have : τ.U.card + τ.V.card ≤ 2 * d := by omega
      have hR : ((τ.U.card + τ.V.card : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast this
      linarith
    linarith
  let rOf : AugShape → ℕ := fun α ↦
    if C_cf * d < α.nonABVerts.card ∧ α.nonABVerts.card + C_cf * d < α.E.card
    then α.E.card - α.nonABVerts.card - C_cf * d else 0
  let r_tot : ℕ := rOf αL + rOf αT + rOf αL'
  have hc_of : ∀ α : AugShape, α.IsPermissibleShape d → α.IsSparse 10 →
      cFunction d D_V C_cf 10 α ≤
        40 * (cBase d C_cf) ^ α.vertexExcess * (8 * (D_V : ℝ)) ^ rOf α := by
    intro α hp hs; dsimp only [rOf]
    split_ifs with hhi
    · exact cFunction_le_high hd hC_cf hp hhi.1 hhi.2
    · rw [pow_zero, mul_one]
      have hcore : α.nonABVerts.card ≤ C_cf * d ∨ α.E.card ≤ α.nonABVerts.card + C_cf * d := by
        by_contra h; push Not at h; exact hhi ⟨h.1, h.2⟩
      exact cFunction_le_core_or_triv hd hC_cf hp hs hcore
  have h1s := stdWeight_nonneg_and_le hp0 hp1 hk hMm_ge1 hMm
    (ofRibbon_U_card x.1.1 ▸ hαL_perm.2.1) (ofRibbon_V_card x.1.1 ▸ hαL_perm.2.2.1)
  have h2s := stdWeight_nonneg_and_le hp0 hp1 hk hMm_ge1 hMm
    (ofRibbon_U_card x.1.2 ▸ hαT_perm.2.1) (ofRibbon_V_card x.1.2 ▸ hαT_perm.2.2.1)
  have h3s := stdWeight_nonneg_and_le hp0 hp1 hk hMm_ge1 hMm
    (ofRibbon_U_card x.2 ▸ hαL'_perm.2.1) (ofRibbon_V_card x.2 ▸ hαL'_perm.2.2.1)
  have hcond_2 : ∀ {a b : ℝ}, 0 ≤ b → |a - b| ≤ 8 * (D_V : ℝ) ^ 4 * p * |b| → |a| ≤ 2 * b := by
    intro a b hb hsub
    rw [abs_of_nonneg hb] at hsub
    have hmul : 8 * (D_V : ℝ) ^ 4 * p * b ≤ 1 * b := mul_le_mul_of_nonneg_right h8 hb
    have htri := abs_sub_abs_le_abs_sub a b
    rw [abs_of_nonneg hb] at htri
    linarith
  have hwL : |leftCondWeight n d D_V k p x.1.1| ≤ 2 * stdWeight k p x.1.1 :=
    hcond_2 h1s.1 (leftCondWeight_sub_abs_le (k := k) hp0 hp12 h8 hLm hLsp)
  have hwL' : |leftCondWeight n d D_V k p x.2| ≤ 2 * stdWeight k p x.2 :=
    hcond_2 h3s.1 (leftCondWeight_sub_abs_le (k := k) hp0 hp12 h8 hL'm hL'sp)
  have hw_tot : |tEdgeInitWeight n d D_V C k p x| ≤
      (mult / 2) * (8 * M_m ^ (2 * E_sum) * (k / (n : ℝ)) ^ E_sum *
        (Real.sqrt (p / (1 - p))) ^ τ.E.card) := by
    have hM_pos : 0 < M_m := by linarith
    have hM_prod : M_m ^ (2 * αL.vertexExcess) * M_m ^ (2 * αT.vertexExcess) *
        M_m ^ (2 * αL'.vertexExcess) = M_m ^ (2 * E_sum) := by
      rw [← Real.rpow_add hM_pos, ← Real.rpow_add hM_pos]; congr 1; dsimp only [E_sum]; ring
    have hk_prod : (k / (n : ℝ)) ^ αL.vertexExcess * (k / (n : ℝ)) ^ αT.vertexExcess *
        (k / (n : ℝ)) ^ αL'.vertexExcess = (k / (n : ℝ)) ^ E_sum := by
      by_cases hk0 : k = 0
      · subst hk0
        have hpos_v : ∀ α : AugShape, 0 ≤ α.vertexExcess := fun α ↦
          le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num)) α.vertexExcess_ge.2
        have h0 : (0 : ℝ) / (n : ℝ) = 0 := zero_div _
        rw [h0]
        by_cases hE0 : E_sum = 0
        · have hL0 : αL.vertexExcess = 0 := by
            have := hpos_v αL; have := hpos_v αT; have := hpos_v αL'
            dsimp only [E_sum] at hE0; linarith
          have hT0 : αT.vertexExcess = 0 := by
            have := hpos_v αL; have := hpos_v αT; have := hpos_v αL'
            dsimp only [E_sum] at hE0; linarith
          have hL'0 : αL'.vertexExcess = 0 := by
            have := hpos_v αL; have := hpos_v αT; have := hpos_v αL'
            dsimp only [E_sum] at hE0; linarith
          rw [hL0, hT0, hL'0, hE0, Real.rpow_zero, mul_one, mul_one]
        · rw [Real.zero_rpow hE0]
          by_cases h1 : αL.vertexExcess = 0
          · by_cases h2 : αT.vertexExcess = 0
            · have h3 : αL'.vertexExcess ≠ 0 := by
                intro h3; apply hE0; dsimp only [E_sum]; rw [h1, h2, h3]; ring
              rw [Real.zero_rpow h3, mul_zero]
            · rw [Real.zero_rpow h2, mul_zero, zero_mul]
          · rw [Real.zero_rpow h1, zero_mul, zero_mul]
      · have hkn_pos : 0 < k / (n : ℝ) := div_pos (lt_of_le_of_ne hk (Ne.symm hk0)) (by positivity)
        rw [← Real.rpow_add hkn_pos, ← Real.rpow_add hkn_pos]
    have hE_prod : (Real.sqrt (p / (1 - p))) ^ x.1.1.E.card *
        (Real.sqrt (p / (1 - p))) ^ x.1.2.E.card *
        (Real.sqrt (p / (1 - p))) ^ x.2.E.card = (Real.sqrt (p / (1 - p))) ^ τ.E.card := by
      rw [← pow_add, ← pow_add, hτ_Ecard]
    have h1b : |leftCondWeight n d D_V k p x.1.1| ≤ 2 * (M_m ^ (2 * αL.vertexExcess) *
        ((k / (n : ℝ)) ^ αL.vertexExcess * (Real.sqrt (p / (1 - p))) ^ x.1.1.E.card)) :=
      hwL.trans (mul_le_mul_of_nonneg_left h1s.2 (by norm_num))
    have h2b : |middleExcessCondWeight n d D_V C k p x.1.2| ≤
        mult * (M_m ^ (2 * αT.vertexExcess) *
          ((k / (n : ℝ)) ^ αT.vertexExcess * (Real.sqrt (p / (1 - p))) ^ x.1.2.E.card)) :=
      hwT_bd.trans (mul_le_mul_of_nonneg_left h2s.2 hmult_nn)
    have h3b : |leftCondWeight n d D_V k p x.2| ≤ 2 * (M_m ^ (2 * αL'.vertexExcess) *
        ((k / (n : ℝ)) ^ αL'.vertexExcess * (Real.sqrt (p / (1 - p))) ^ x.2.E.card)) :=
      hwL'.trans (mul_le_mul_of_nonneg_left h3s.2 (by norm_num))
    calc |tEdgeInitWeight n d D_V C k p x|
        = |leftCondWeight n d D_V k p x.1.1| * |middleExcessCondWeight n d D_V C k p x.1.2| *
            |leftCondWeight n d D_V k p x.2| := by rw [tEdgeInitWeight, abs_mul, abs_mul]
      _ ≤ (2 * (M_m ^ (2 * αL.vertexExcess) *
              ((k / (n : ℝ)) ^ αL.vertexExcess * (Real.sqrt (p / (1 - p))) ^ x.1.1.E.card))) *
          (mult * (M_m ^ (2 * αT.vertexExcess) *
              ((k / (n : ℝ)) ^ αT.vertexExcess * (Real.sqrt (p / (1 - p))) ^ x.1.2.E.card))) *
          (2 * (M_m ^ (2 * αL'.vertexExcess) *
              ((k / (n : ℝ)) ^ αL'.vertexExcess * (Real.sqrt (p / (1 - p))) ^ x.2.E.card))) :=
          mul_le_mul (mul_le_mul h1b h2b (abs_nonneg _) (by positivity)) h3b
            (abs_nonneg _) (by positivity)
      _ = (mult / 2) * (8 * (M_m ^ (2 * αL.vertexExcess) * M_m ^ (2 * αT.vertexExcess) *
              M_m ^ (2 * αL'.vertexExcess)) *
            ((k / (n : ℝ)) ^ αL.vertexExcess * (k / (n : ℝ)) ^ αT.vertexExcess *
              (k / (n : ℝ)) ^ αL'.vertexExcess) *
            ((Real.sqrt (p / (1 - p))) ^ x.1.1.E.card *
              (Real.sqrt (p / (1 - p))) ^ x.1.2.E.card *
              (Real.sqrt (p / (1 - p))) ^ x.2.E.card)) := by ring
      _ = (mult / 2) * (8 * M_m ^ (2 * E_sum) * (k / (n : ℝ)) ^ E_sum *
            (Real.sqrt (p / (1 - p))) ^ τ.E.card) := by rw [hM_prod, hk_prod, hE_prod]
  have htr_le := proper_composite_frob_sqrt_le hn hDV hp0 hp12 hE_nn hτ_nodup hτ_disjF hτ_disjQ
    hτ_iso hτ_vle hτ_Ule hv_le
  have hden_pos : 0 < (3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) *
      cFunction d D_V C_cf 10 αL * cFunction d D_V C_cf 10 αT * cFunction d D_V C_cf 10 αL' := by
    have h1 : 0 < cFunction d D_V C_cf 10 αL := cFunction_pos hd hDV (by omega) αL
    have h2 : 0 < cFunction d D_V C_cf 10 αT := cFunction_pos hd hDV (by omega) αT
    have h3 : 0 < cFunction d D_V C_cf 10 αL' := cFunction_pos hd hDV (by omega) αL'
    have hfac : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
    positivity
  have hc_prod : cFunction d D_V C_cf 10 αL * cFunction d D_V C_cf 10 αT *
      cFunction d D_V C_cf 10 αL' ≤
      (40 : ℝ) ^ 3 * (cBase d C_cf) ^ E_sum * (8 * (D_V : ℝ)) ^ r_tot := by
    have hcL := hc_of αL hαL_perm hαL_sp10
    have hcT := hc_of αT hαT_perm hαT_sp10
    have hcL' := hc_of αL' hαL'_perm hαL'_sp10
    have h1 : 0 < cFunction d D_V C_cf 10 αL := cFunction_pos hd hDV (by omega) αL
    have h2 : 0 < cFunction d D_V C_cf 10 αT := cFunction_pos hd hDV (by omega) αT
    have h3 : 0 < cFunction d D_V C_cf 10 αL' := cFunction_pos hd hDV (by omega) αL'
    calc cFunction d D_V C_cf 10 αL * cFunction d D_V C_cf 10 αT * cFunction d D_V C_cf 10 αL'
        ≤ (40 * (cBase d C_cf) ^ αL.vertexExcess * (8 * (D_V : ℝ)) ^ rOf αL) *
          (40 * (cBase d C_cf) ^ αT.vertexExcess * (8 * (D_V : ℝ)) ^ rOf αT) *
          (40 * (cBase d C_cf) ^ αL'.vertexExcess * (8 * (D_V : ℝ)) ^ rOf αL') :=
          mul_le_mul (mul_le_mul hcL hcT h2.le (by positivity)) hcL' h3.le (by positivity)
      _ = (40 : ℝ) ^ 3 * ((cBase d C_cf) ^ αL.vertexExcess * (cBase d C_cf) ^ αT.vertexExcess *
            (cBase d C_cf) ^ αL'.vertexExcess) *
          ((8 * (D_V : ℝ)) ^ rOf αL * (8 * (D_V : ℝ)) ^ rOf αT * (8 * (D_V : ℝ)) ^ rOf αL') := by
          ring
      _ = (40 : ℝ) ^ 3 * (cBase d C_cf) ^ E_sum * (8 * (D_V : ℝ)) ^ r_tot := by
          rw [← Real.rpow_add hBc_pos, ← Real.rpow_add hBc_pos, ← pow_add, ← pow_add]
  have hpn := init_pn_bound hn hp0 hp12 hnp_ge1 hr_eff_le hedge_lb hv_le
  have hmain : (3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) *
      cFunction d D_V C_cf 10 αL * cFunction d D_V C_cf 10 αT * cFunction d D_V C_cf 10 αL' *
      (|tEdgeInitWeight n d D_V C k p x| *
        Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
          Matrix.trace (τ.subGraphMatrix n d p ω * (τ.subGraphMatrix n d p ω)ᵀ))) ≤
      (mult / 2) * F * (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4) ^ d := by
    have hstep1 : (3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) *
          cFunction d D_V C_cf 10 αL * cFunction d D_V C_cf 10 αT *
          cFunction d D_V C_cf 10 αL' ≤
        (3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) *
          ((40 : ℝ) ^ 3 * (cBase d C_cf) ^ E_sum * (8 * (D_V : ℝ)) ^ r_tot) := by
      have hlhs : (3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) *
            cFunction d D_V C_cf 10 αL * cFunction d D_V C_cf 10 αT *
            cFunction d D_V C_cf 10 αL' =
          ((3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2)) *
            (cFunction d D_V C_cf 10 αL * cFunction d D_V C_cf 10 αT *
              cFunction d D_V C_cf 10 αL') := by ring
      rw [hlhs]; exact mul_le_mul_of_nonneg_left hc_prod (by positivity)
    have hstep2 : |tEdgeInitWeight n d D_V C k p x| *
          Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
            Matrix.trace (τ.subGraphMatrix n d p ω * (τ.subGraphMatrix n d p ω)ᵀ)) ≤
        ((mult / 2) * (8 * M_m ^ (2 * E_sum) * (k / (n : ℝ)) ^ E_sum *
            (Real.sqrt (p / (1 - p))) ^ τ.E.card)) *
          (Real.sqrt (d.factorial : ℝ) * ((3 * (D_V : ℝ)) ^ E_sum * (3 * (D_V : ℝ)) ^ d) *
            (Real.sqrt (n : ℝ)) ^ τ.v) :=
      mul_le_mul hw_tot htr_le (Real.sqrt_nonneg _) (by positivity)
    have hsc := edgeInit_scalar_assemble hn hd hDV hp0 hk hMm_ge1 hBc_ge1 hE_nn hr_bd hdecay
    calc (3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) *
          cFunction d D_V C_cf 10 αL * cFunction d D_V C_cf 10 αT * cFunction d D_V C_cf 10 αL' *
          (|tEdgeInitWeight n d D_V C k p x| *
            Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
              Matrix.trace (τ.subGraphMatrix n d p ω * (τ.subGraphMatrix n d p ω)ᵀ)))
        ≤ ((3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) *
            ((40 : ℝ) ^ 3 * (cBase d C_cf) ^ E_sum * (8 * (D_V : ℝ)) ^ r_tot)) *
          (((mult / 2) * (8 * M_m ^ (2 * E_sum) * (k / (n : ℝ)) ^ E_sum *
              (Real.sqrt (p / (1 - p))) ^ τ.E.card)) *
            (Real.sqrt (d.factorial : ℝ) * ((3 * (D_V : ℝ)) ^ E_sum * (3 * (D_V : ℝ)) ^ d) *
              (Real.sqrt (n : ℝ)) ^ τ.v)) :=
          mul_le_mul hstep1 hstep2 (by positivity) (by positivity)
      _ = (mult / 2) * ((3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) *
            ((40 : ℝ) ^ 3 * (cBase d C_cf) ^ E_sum * (8 * (D_V : ℝ)) ^ r_tot) *
            (8 * M_m ^ (2 * E_sum) * (k / (n : ℝ)) ^ E_sum) *
            (Real.sqrt (d.factorial : ℝ) * ((3 * (D_V : ℝ)) ^ E_sum * (3 * (D_V : ℝ)) ^ d) *
              ((Real.sqrt (p / (1 - p))) ^ τ.E.card * (Real.sqrt (n : ℝ)) ^ τ.v))) := by ring
      _ ≤ (mult / 2) * ((3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) *
            ((40 : ℝ) ^ 3 * (cBase d C_cf) ^ E_sum * (8 * (D_V : ℝ)) ^ r_tot) *
            (8 * M_m ^ (2 * E_sum) * (k / (n : ℝ)) ^ E_sum) *
            (Real.sqrt (d.factorial : ℝ) * ((3 * (D_V : ℝ)) ^ E_sum * (3 * (D_V : ℝ)) ^ d) *
              ((Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum * (Real.sqrt (2 * p)) ^ r_eff *
                (2 * (n : ℝ)) ^ (4 * d)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpn (by positivity))
              (by positivity)) (by positivity)
      _ ≤ (mult / 2) * (F * (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4) ^ d) :=
          mul_le_mul_of_nonneg_left hsc (by positivity)
      _ = (mult / 2) * F * (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4) ^ d := by ring
  rw [← div_eq_inv_mul, le_div_iff₀' hden_pos]
  exact hmain

/-- Helper: `v + rOf ≤ E + 2 * d` for any ribbon with `|V| ≤ |E| + 2 * d` and `|A| ≤ d`. -/
private lemma augRibbon_v_add_rOf_le {n d C_cf : ℕ} (hC : 4 ≤ C_cf) {U : AugRibbon n}
    (hVE : U.V.card ≤ U.E.card + 2 * d) (hAd : U.A.card ≤ d) :
    U.V.card +
      (if C_cf * d < (AugShape.ofRibbon U).nonABVerts.card ∧
          (AugShape.ofRibbon U).nonABVerts.card + C_cf * d < (AugShape.ofRibbon U).E.card
       then (AugShape.ofRibbon U).E.card - (AugShape.ofRibbon U).nonABVerts.card - C_cf * d
       else 0) ≤ U.E.card + 2 * d := by
  have hE : (AugShape.ofRibbon U).E.card = U.E.card := ofRibbon_E_card U
  have hnab : U.V.card ≤ (AugShape.ofRibbon U).nonABVerts.card + d := by
    rw [ofRibbon_nonABVerts_card]
    have hsub : U.A ∩ U.B ⊆ U.V := Finset.inter_subset_left.trans U.hA
    have hcs := Finset.card_sdiff_add_card_eq_card hsub
    have hab : (U.A ∩ U.B).card ≤ U.A.card := Finset.card_le_card Finset.inter_subset_left
    change U.V.card ≤ (U.V \ (U.A ∩ U.B)).card + d
    omega
  have hCd : d ≤ C_cf * d := Nat.le_mul_of_pos_left d (by omega)
  split_ifs with h <;> omega

/-- **High-probability operator-norm bound for `augTEdgeInitAll`** (when `24 ≤ C`):
on locally `7`-sparse graphs, `matOpNorm (augTEdgeInitAll n d D_V C k p ω)` exceeds
`(2 / ε) * (((8 * D_V * √(2 p))^(C/4) + (4 * D_V^4 * p)^(C/2)) * (2^30 * d^6 * D_V * n^4))^d`
with probability `< ε`. -/
theorem augTEdgeInitAll_bound {n d D_V C : ℕ} {k p ε M_m : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hC : 24 ≤ C)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hk : 0 ≤ k) (hε : 0 < ε)
    (h8 : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (h8_sqrt : 8 * (D_V : ℝ) * Real.sqrt (2 * p) ≤ 1)
    (hdecay : M_m ^ 2 * cBase d C * (3 * (D_V : ℝ)) *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) ≤ 1) :
    Cslib.BitString.bernoulliAverage p (fun ω ↦
        @ite ℝ (IsLocallySparse D_V 7 ω ∧
            (2 / ε) * (((8 * (D_V : ℝ) * Real.sqrt (2 * p)) ^ (C / 4) *
                (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4)) ^ d +
              ((4 * (D_V : ℝ) ^ 4 * p) ^ (C / 2) *
                (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4)) ^ d) <
              matOpNorm (augTEdgeInitAll n d D_V C k p ω))
          (Classical.propDecidable _) (1 : ℝ) 0) < ε := by
  classical
  have hp1 : p < 1 := by linarith
  have hC_cf : 4 ≤ C / 4 := by omega
  have hdecay_cf : M_m ^ 2 * cBase d (C / 4) * (3 * (D_V : ℝ)) *
      (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) ≤ 1 := by
    have hBc := cBase_mono_C (d := d) (by omega : C / 4 ≤ C)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hBc (by positivity)) (by positivity)) (by positivity)).trans hdecay
  have hS_sub_base : ∀ x ∈ validTEdgeInitItems n d D_V,
      x.1.1 ∈ augLeftSet n d D_V ∧ x.1.2 ∈ augMiddleSet n d D_V (D_V ^ 2) ∧
      x.2 ∈ augLeftSet n d D_V ∧
      IsProperlyComposableTriple x.1.1.toRibbon x.1.2.toRibbon x.2.toRibbon := by
    intro x hx
    obtain ⟨hprod, hpc⟩ := Finset.mem_filter.mp hx
    obtain ⟨hLT, hL'f⟩ := Finset.mem_product.mp hprod
    obtain ⟨hLf, hTf⟩ := Finset.mem_product.mp hLT
    exact ⟨(Finset.mem_filter.mp hLf).1, (Finset.mem_filter.mp hTf).1,
      (Finset.mem_filter.mp hL'f).1, hpc⟩
  have hAd_of_left : ∀ U ∈ augLeftSet n d D_V, U.A.card ≤ d := fun U hU ↦ by
    obtain ⟨L₀, hL₀, rfl⟩ := Finset.mem_image.mp hU
    exact (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hL₀).1).1).2.1
  have hAd_of_mid : ∀ U ∈ augMiddleSet n d D_V (D_V ^ 2), U.A.card ≤ d := fun U hU ↦ by
    obtain ⟨T₀, hT₀, hUT⟩ := Finset.mem_biUnion.mp hU
    have hsk := (mem_permMiddleOfMidSet_props
      (Finset.mem_filter.mp (Finset.mem_filter.mp hT₀).1).2.2 hUT).2.1
    rw [show U.A = T₀.A from congrArg Ribbon.A hsk]
    exact (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT₀).1).1).2.1
  -- Piece A Frobenius bound (`C_cf := C / 4`):
  set BA : ℝ := ((8 * (D_V : ℝ) * Real.sqrt (2 * p)) ^ (C / 4) *
    (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4)) ^ d
  have hBA_pos : 0 < BA := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have : (0 : ℝ) < (D_V : ℝ) := by exact_mod_cast hDV
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  have hfrobA : Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
        Matrix.trace ((∑ x ∈ validTEdgeInitA n d D_V C,
            tEdgeInitWeight n d D_V C k p x •
              (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω * (x.2.subMatrix d p ω)ᵀ)) *
          (∑ x ∈ validTEdgeInitA n d D_V C,
            tEdgeInitWeight n d D_V C k p x •
              (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω *
                (x.2.subMatrix d p ω)ᵀ))ᵀ)) ≤ BA := by
    refine propCompTriple_frob_bound (C := C / 4) hd hDV hC_cf hp0 hp12 hBA_pos.le
      (validTEdgeInitA n d D_V C) (tEdgeInitWeight n d D_V C k p)
      (fun x hx ↦ hS_sub_base x (Finset.mem_filter.mp hx).1)
      (fun σ x ↦ by
        simp only [validTEdgeInitA, Finset.mem_filter, mem_validTEdgeInitItems_mapPerm]
        refine and_congr_right fun _ ↦ ?_
        simp [tripleMapPerm_eq])
      (fun σ x ↦ tEdgeInitWeight_mapPerm σ k p x)
      (fun x hx ↦ ?_)
    obtain ⟨hxv, hEgt⟩ := Finset.mem_filter.mp hx
    obtain ⟨hLm, hTm, hL'm, hpc⟩ := hS_sub_base x hxv
    have hTsp : x.1.2.IsSparse 10 :=
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp
        (Finset.mem_filter.mp hxv).1).1).2).2
    have hwT_bd : |middleExcessCondWeight n d D_V C k p x.1.2| ≤ 2 * stdWeight k p x.1.2 := by
      have h1 := middleExcessCondWeight_abs_le_two (C := C) (k := k) hd hp0 hp12 h8 hTm hTsp
      rwa [abs_of_nonneg (stdWeight_nonneg hp0 hp1 hk x.1.2)] at h1
    let rOf : AugShape → ℕ := fun α ↦
      if (C / 4) * d < α.nonABVerts.card ∧ α.nonABVerts.card + (C / 4) * d < α.E.card
      then α.E.card - α.nonABVerts.card - (C / 4) * d else 0
    have hr_le_E : ∀ U : AugRibbon n, rOf (AugShape.ofRibbon U) ≤ U.E.card := fun U ↦ by
      have hE := ofRibbon_E_card U
      dsimp only [rOf]; split_ifs <;> omega
    obtain ⟨_, _, _, _, _, _, _, hτ_Ecard, hv_sum, _⟩ := propCompTriple_props hLm hTm hL'm hpc
    have hvrL := augRibbon_v_add_rOf_le hC_cf (augLeftSet_V_le_E_add_2d hLm) (hAd_of_left _ hLm)
    have hvrT := augRibbon_v_add_rOf_le hC_cf (augMiddleSet_V_le_E_add_2d hTm) (hAd_of_mid _ hTm)
    have hvrL' := augRibbon_v_add_rOf_le hC_cf (augLeftSet_V_le_E_add_2d hL'm) (hAd_of_left _ hL'm)
    have hF_eq : (2 / 2 : ℝ) * (8 * (D_V : ℝ) * Real.sqrt (2 * p)) ^ ((C / 4) * d) *
        (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4) ^ d = BA := by
      rw [div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul, pow_mul, ← mul_pow]
    rw [← hF_eq]
    by_cases hA1 : (C / 4) * d < (AugShape.ofRibbon x.1.2).nonABVerts.card
    · set r_tot := rOf (AugShape.ofRibbon x.1.1) + rOf (AugShape.ofRibbon x.1.2) +
        rOf (AugShape.ofRibbon x.2)
      have hrT_ge : (C / 4) * d ≤ rOf (AugShape.ofRibbon x.1.2) := by
        have hnab_le : (AugShape.ofRibbon x.1.2).nonABVerts.card ≤ x.1.2.V.card := by
          rw [ofRibbon_nonABVerts_card]; exact Finset.card_le_card Finset.sdiff_subset
        have hE_eq : (AugShape.ofRibbon x.1.2).E.card = x.1.2.E.card := ofRibbon_E_card x.1.2
        have h2C : (C / 4) * d + (C / 4) * d ≤ (C / 2) * d := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right d (by omega)
        dsimp only [rOf]; rw [ite_eq_left ⟨hA1, by omega⟩]; omega
      have hr_le : r_tot ≤ (AugShape.ofRibbon (tVertInitComp x)).E.card := by
        have h1 := hr_le_E x.1.1; have h2 := hr_le_E x.1.2; have h3 := hr_le_E x.2; omega
      have hedge_lb : (AugShape.ofRibbon (tVertInitComp x)).v + r_tot ≤
          (AugShape.ofRibbon (tVertInitComp x)).E.card + 6 * d := by
        change (AugShape.ofRibbon (tVertInitComp x)).v +
            (rOf (AugShape.ofRibbon x.1.1) + rOf (AugShape.ofRibbon x.1.2) +
              rOf (AugShape.ofRibbon x.2)) ≤ _
        dsimp only [rOf] at hvrL hvrT hvrL' ⊢; omega
      have hr_bd : (8 * (D_V : ℝ)) ^ r_tot * (Real.sqrt (2 * p)) ^ r_tot ≤
          (8 * (D_V : ℝ) * Real.sqrt (2 * p)) ^ ((C / 4) * d) := by
        rw [← mul_pow]
        exact pow_le_pow_of_le_one (by positivity) h8_sqrt (by omega)
      exact tEdgeInit_single_core hn hd hDV hC_cf hp0 hp12 hnp_ge1 hk h8 hMm_ge1 hMm
        (by norm_num) hdecay_cf hxv hwT_bd r_tot hr_le hedge_lb hr_bd
    · set r_tot := rOf (AugShape.ofRibbon x.1.1) + rOf (AugShape.ofRibbon x.1.2) +
        rOf (AugShape.ofRibbon x.2)
      have hrT0 : rOf (AugShape.ofRibbon x.1.2) = 0 := by
        dsimp only [rOf]; exact ite_eq_right fun h ↦ hA1 h.1
      have hC4_le : (C / 4) * d ≤ (C / 2) * d := Nat.mul_le_mul_right d (by omega)
      have hr_le : r_tot + (C / 4) * d ≤ (AugShape.ofRibbon (tVertInitComp x)).E.card := by
        have h1 := hr_le_E x.1.1; have h3 := hr_le_E x.2; omega
      have hedge_lb : (AugShape.ofRibbon (tVertInitComp x)).v + (r_tot + (C / 4) * d) ≤
          (AugShape.ofRibbon (tVertInitComp x)).E.card + 6 * d := by
        change (AugShape.ofRibbon (tVertInitComp x)).v +
            (rOf (AugShape.ofRibbon x.1.1) + rOf (AugShape.ofRibbon x.1.2) +
              rOf (AugShape.ofRibbon x.2) + (C / 4) * d) ≤ _
        rw [hrT0]; dsimp only [rOf] at hvrL hvrL' ⊢; omega
      have hr_bd : (8 * (D_V : ℝ)) ^ r_tot * (Real.sqrt (2 * p)) ^ (r_tot + (C / 4) * d) ≤
          (8 * (D_V : ℝ) * Real.sqrt (2 * p)) ^ ((C / 4) * d) := by
        have h8DV_ge1 : (1 : ℝ) ≤ 8 * (D_V : ℝ) := by
          have : (1 : ℝ) ≤ (D_V : ℝ) := by exact_mod_cast hDV
          linarith
        calc (8 * (D_V : ℝ)) ^ r_tot * (Real.sqrt (2 * p)) ^ (r_tot + (C / 4) * d)
            = (8 * (D_V : ℝ) * Real.sqrt (2 * p)) ^ r_tot *
                (Real.sqrt (2 * p)) ^ ((C / 4) * d) := by rw [pow_add, mul_pow]; ring
          _ ≤ 1 * (Real.sqrt (2 * p)) ^ ((C / 4) * d) :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) h8_sqrt) (by positivity)
          _ = (1 * Real.sqrt (2 * p)) ^ ((C / 4) * d) := by rw [one_mul, one_mul]
          _ ≤ (8 * (D_V : ℝ) * Real.sqrt (2 * p)) ^ ((C / 4) * d) :=
              pow_le_pow_left₀ (by positivity)
                (mul_le_mul_of_nonneg_right h8DV_ge1 (Real.sqrt_nonneg _)) _
      exact tEdgeInit_single_core hn hd hDV hC_cf hp0 hp12 hnp_ge1 hk h8 hMm_ge1 hMm
        (by norm_num) hdecay_cf hxv hwT_bd (r_tot + (C / 4) * d)
        hr_le hedge_lb hr_bd
  -- Piece B Frobenius bound (`C_cf := C`, using `middleExcessCondWeight_excess_abs_le`):
  set BB : ℝ := ((4 * (D_V : ℝ) ^ 4 * p) ^ (C / 2) *
    (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4)) ^ d
  have hBB_pos : 0 < BB := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have : (0 : ℝ) < (D_V : ℝ) := by exact_mod_cast hDV
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  have hfrobB : Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
        Matrix.trace ((∑ x ∈ validTEdgeInitB n d D_V C,
            tEdgeInitWeight n d D_V C k p x •
              (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω * (x.2.subMatrix d p ω)ᵀ)) *
          (∑ x ∈ validTEdgeInitB n d D_V C,
            tEdgeInitWeight n d D_V C k p x •
              (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω *
                (x.2.subMatrix d p ω)ᵀ))ᵀ)) ≤ BB := by
    refine propCompTriple_frob_bound (C := C) hd hDV (by omega) hp0 hp12 hBB_pos.le
      (validTEdgeInitB n d D_V C) (tEdgeInitWeight n d D_V C k p)
      (fun x hx ↦ hS_sub_base x (Finset.mem_filter.mp hx).1)
      (fun σ x ↦ by
        simp only [validTEdgeInitB, Finset.mem_filter, mem_validTEdgeInitItems_mapPerm]
        refine and_congr_right fun _ ↦ ?_
        simp [tripleMapPerm_eq])
      (fun σ x ↦ tEdgeInitWeight_mapPerm σ k p x)
      (fun x hx ↦ ?_)
    obtain ⟨hxv, hEle⟩ := Finset.mem_filter.mp hx
    obtain ⟨hLm, hTm, hL'm, hpc⟩ := hS_sub_base x hxv
    have hwT_bd : |middleExcessCondWeight n d D_V C k p x.1.2| ≤
        (2 * (4 * (D_V : ℝ) ^ 4 * p) ^ ((C / 2) * d)) * stdWeight k p x.1.2 := by
      have h1 := middleExcessCondWeight_excess_abs_le (k := k) hd (by omega) hp0 hp12 h8 hTm hEle
      rwa [abs_of_nonneg (stdWeight_nonneg hp0 hp1 hk x.1.2)] at h1
    let rOf : AugShape → ℕ := fun α ↦
      if C * d < α.nonABVerts.card ∧ α.nonABVerts.card + C * d < α.E.card
      then α.E.card - α.nonABVerts.card - C * d else 0
    set r_tot := rOf (AugShape.ofRibbon x.1.1) + rOf (AugShape.ofRibbon x.1.2) +
      rOf (AugShape.ofRibbon x.2)
    obtain ⟨_, _, _, _, _, _, _, hτ_Ecard, hv_sum, _⟩ := propCompTriple_props hLm hTm hL'm hpc
    have hvrL := augRibbon_v_add_rOf_le (by omega : 4 ≤ C)
      (augLeftSet_V_le_E_add_2d hLm) (hAd_of_left _ hLm)
    have hvrT := augRibbon_v_add_rOf_le (by omega : 4 ≤ C)
      (augMiddleSet_V_le_E_add_2d hTm) (hAd_of_mid _ hTm)
    have hvrL' := augRibbon_v_add_rOf_le (by omega : 4 ≤ C)
      (augLeftSet_V_le_E_add_2d hL'm) (hAd_of_left _ hL'm)
    have hr_le_E : ∀ U : AugRibbon n, rOf (AugShape.ofRibbon U) ≤ U.E.card := fun U ↦ by
      have hE := ofRibbon_E_card U
      dsimp only [rOf]; split_ifs <;> omega
    have hr_le : r_tot ≤ (AugShape.ofRibbon (tVertInitComp x)).E.card := by
      have h1 := hr_le_E x.1.1; have h2 := hr_le_E x.1.2; have h3 := hr_le_E x.2; omega
    have hedge_lb : (AugShape.ofRibbon (tVertInitComp x)).v + r_tot ≤
        (AugShape.ofRibbon (tVertInitComp x)).E.card + 6 * d := by
      change (AugShape.ofRibbon (tVertInitComp x)).v +
          (rOf (AugShape.ofRibbon x.1.1) + rOf (AugShape.ofRibbon x.1.2) +
            rOf (AugShape.ofRibbon x.2)) ≤ _
      dsimp only [rOf] at hvrL hvrT hvrL' ⊢; omega
    have hr_bd : (8 * (D_V : ℝ)) ^ r_tot * (Real.sqrt (2 * p)) ^ r_tot ≤ 1 := by
      rw [← mul_pow]; exact pow_le_one₀ (by positivity) h8_sqrt
    have hBB_eq : (2 * (4 * (D_V : ℝ) ^ 4 * p) ^ ((C / 2) * d) / 2) * 1 *
        (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4) ^ d = BB := by
      rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), mul_one, pow_mul, ← mul_pow]
    rw [← hBB_eq]
    exact tEdgeInit_single_core hn hd hDV (by omega) hp0 hp12 hnp_ge1 hk h8 hMm_ge1 hMm
      (by positivity) hdecay hxv hwT_bd r_tot hr_le hedge_lb hr_bd
  -- Apply Markov to Piece A & Piece B at `ε / 2` each, and union-bound!
  have hε2 : 0 < ε / 2 := by linarith
  have hmarkA := frob_markov_lt hp0 hp1 hBA_pos hε2 hfrobA
  have hmarkB := frob_markov_lt hp0 hp1 hBB_pos hε2 hfrobB
  have hsplit : ∀ ω, sparseAugTEdgeInitAll n d D_V C k p ω =
      (∑ x ∈ validTEdgeInitA n d D_V C, tEdgeInitWeight n d D_V C k p x •
        (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω * (x.2.subMatrix d p ω)ᵀ)) +
      (∑ x ∈ validTEdgeInitB n d D_V C, tEdgeInitWeight n d D_V C k p x •
        (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω * (x.2.subMatrix d p ω)ᵀ)) := by
    intro ω
    unfold sparseAugTEdgeInitAll
    have hdisj : Disjoint (validTEdgeInitA n d D_V C) (validTEdgeInitB n d D_V C) := by
      rw [Finset.disjoint_left]; intro x hA hB
      have := (Finset.mem_filter.mp hA).2; have := (Finset.mem_filter.mp hB).2; omega
    have hunion : validTEdgeInitA n d D_V C ∪ validTEdgeInitB n d D_V C =
        validTEdgeInitItems n d D_V := by
      ext x; simp only [validTEdgeInitA, validTEdgeInitB, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩); exacts [h, h]
      · intro h; by_cases hlt : x.1.2.V.card + (C / 2) * d < x.1.2.E.card
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, by omega⟩
    rw [← hunion, Finset.sum_union hdisj]
  have hT_eq : (2 / ε) * (BA + BB) = (1 / (ε / 2)) * BA + (1 / (ε / 2)) * BB := by
    field_simp [hε.ne']
  have hor : Cslib.BitString.bernoulliAverage p (fun ω ↦
        if IsLocallySparse D_V 7 ω ∧ (2 / ε) * (BA + BB) <
            matOpNorm (augTEdgeInitAll n d D_V C k p ω)
        then (1 : ℝ) else 0) ≤
      Cslib.BitString.bernoulliAverage p (fun ω ↦
        if (1 / (ε / 2)) * BA < matOpNorm (∑ x ∈ validTEdgeInitA n d D_V C,
            tEdgeInitWeight n d D_V C k p x •
              (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω * (x.2.subMatrix d p ω)ᵀ))
        then (1 : ℝ) else 0) +
      Cslib.BitString.bernoulliAverage p (fun ω ↦
        if (1 / (ε / 2)) * BB < matOpNorm (∑ x ∈ validTEdgeInitB n d D_V C,
            tEdgeInitWeight n d D_V C k p x •
              (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω * (x.2.subMatrix d p ω)ᵀ))
        then (1 : ℝ) else 0) := by
    rw [← Cslib.BitString.bernoulliAverage_add]
    refine Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ ?_
    set MA := ∑ x ∈ validTEdgeInitA n d D_V C, tEdgeInitWeight n d D_V C k p x •
      (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω * (x.2.subMatrix d p ω)ᵀ)
    set MB := ∑ x ∈ validTEdgeInitB n d D_V C, tEdgeInitWeight n d D_V C k p x •
      (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω * (x.2.subMatrix d p ω)ᵀ)
    by_cases hA : (1 / (ε / 2)) * BA < matOpNorm MA
    · split_ifs <;> norm_num
    · by_cases hB : (1 / (ε / 2)) * BB < matOpNorm MB
      · split_ifs <;> norm_num
      · have hnot : ¬ (IsLocallySparse D_V 7 ω ∧ (2 / ε) * (BA + BB) <
            matOpNorm (augTEdgeInitAll n d D_V C k p ω)) := by
          rintro ⟨hsp, hgt⟩
          rw [augTEdgeInitAll_eq_sparse hd hp0 hp1 hsp, hsplit ω] at hgt
          have htri := matOpNorm_add_le MA MB
          linarith
        rw [ite_eq_right hnot, ite_eq_right hA, ite_eq_right hB, add_zero]
  have hdec : Cslib.BitString.bernoulliAverage p (fun ω ↦
        @ite ℝ (IsLocallySparse D_V 7 ω ∧
          (2 / ε) * (BA + BB) < matOpNorm (augTEdgeInitAll n d D_V C k p ω))
          (Classical.propDecidable _) 1 0) =
      Cslib.BitString.bernoulliAverage p (fun ω ↦
        if IsLocallySparse D_V 7 ω ∧
          (2 / ε) * (BA + BB) < matOpNorm (augTEdgeInitAll n d D_V C k p ω)
        then (1 : ℝ) else 0) := by congr 1; funext ω; simp
  linarith

end Papers.arxiv_2111_09250
