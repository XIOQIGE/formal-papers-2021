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

public import Papers.arxiv_2111_09250.DenseLogDAux
public import Papers.arxiv_2111_09250.TruncationVertInitAux

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditioned Orbit-Triple Frobenius Collapse for Dense `augTVertInit`

Provides the unconditioned initial vertex-truncation triple family (`fullTVertInitItems`,
`fullTVertInitWeight`), its exact expansion of `augTVertInit n d D_V k p ω`
(`augTVertInit_eq_sum_fullTVertInitItems`), and the unconditioned orbit-triple Frobenius bound
`dense_propCompTriple_frob_bound` normalized by `cDenseWithTriv D_V` (requiring no sparsity
conditioning and no `(3 * d) ^ 3` factor).
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Unconditioned Initial Vertex-Truncation Triples -/

/-- All unconditioned properly-composable initial vertex-truncation triples
`((U_L, U_T), U_L')` with `|V(U_L) ∪ V(U_T) ∪ V(U_L')| > D_V`. -/
@[expose] noncomputable def fullTVertInitItems (n d D_V : ℕ) :
    Finset ((AugRibbon n × AugRibbon n) × AugRibbon n) := by
  classical
  let lefts := augLeftSet n d D_V
  let mids := augMiddleSet n d D_V (D_V ^ 2)
  exact ((lefts ×ˢ mids) ×ˢ lefts).filter fun x ↦
    IsProperlyComposableTriple x.1.1.toRibbon x.1.2.toRibbon x.2.toRibbon ∧
    D_V < (x.1.1.V ∪ x.1.2.V ∪ x.2.V).card

/-- Unconditioned weight `stdWeight U_L * stdWeight U_T * stdWeight U_L'` of an initial
vertex-truncation triple. -/
@[expose] noncomputable def fullTVertInitWeight {n : ℕ} (k p : ℝ)
    (x : (AugRibbon n × AugRibbon n) × AugRibbon n) : ℝ :=
  stdWeight k p x.1.1 * stdWeight k p x.1.2 * stdWeight k p x.2

/-- Product formula for `fullTVertInitWeight`. -/
theorem fullTVertInitWeight_eq {n : ℕ} (k p : ℝ)
    (x : (AugRibbon n × AugRibbon n) × AugRibbon n) :
    fullTVertInitWeight k p x = stdWeight k p x.1.1 * stdWeight k p x.1.2 * stdWeight k p x.2 :=
  rfl

/-- `fullTVertInitItems` is `Equiv.Perm (Fin n)`-invariant under `tripleMapPerm`. -/
theorem mem_fullTVertInitItems_mapPerm {n d D_V : ℕ} (σ : Equiv.Perm (Fin n))
    (x : (AugRibbon n × AugRibbon n) × AugRibbon n) :
    tripleMapPerm σ x ∈ fullTVertInitItems n d D_V ↔ x ∈ fullTVertInitItems n d D_V := by
  classical
  have hpc : IsProperlyComposableTriple (x.1.1.mapPerm σ).toRibbon (x.1.2.mapPerm σ).toRibbon
      (x.2.mapPerm σ).toRibbon ↔
      IsProperlyComposableTriple x.1.1.toRibbon x.1.2.toRibbon x.2.toRibbon := by
    have h1 : (x.1.1.mapPerm σ).toRibbon.B = (x.1.2.mapPerm σ).toRibbon.A ↔
        x.1.1.toRibbon.B = x.1.2.toRibbon.A := by
      simp
    have h2 : (x.1.2.mapPerm σ).toRibbon.B = (x.2.mapPerm σ).toRibbon.B ↔
        x.1.2.toRibbon.B = x.2.toRibbon.B := by
      simp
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
  have hcard : ((x.1.1.mapPerm σ).V ∪ (x.1.2.mapPerm σ).V ∪ (x.2.mapPerm σ).V).card =
      (x.1.1.V ∪ x.1.2.V ∪ x.2.V).card := by
    simp only [AugRibbon.mapPerm_V,
      ← Finset.map_union, Finset.card_map]
  simp only [fullTVertInitItems, tripleMapPerm_eq, Finset.mem_filter, Finset.mem_product,
    mem_augLeftSet_mapPerm σ, mem_augMiddleSet_mapPerm σ, hcard, hpc]

/-- `fullTVertInitWeight` is `Equiv.Perm (Fin n)`-invariant. -/
theorem fullTVertInitWeight_mapPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (k p : ℝ)
    (x : (AugRibbon n × AugRibbon n) × AugRibbon n) :
    fullTVertInitWeight k p (tripleMapPerm σ x) = fullTVertInitWeight k p x := by
  simp only [fullTVertInitWeight, tripleMapPerm_eq, stdWeight_mapPerm]

/-- Exact expansion of unconditioned `augTVertInit` as a triple sum over `fullTVertInitItems`. -/
theorem augTVertInit_eq_sum_fullTVertInitItems {n d D_V : ℕ} (hd : 1 ≤ d) (k p : ℝ)
    (ω : NonDiagEdge n → Bool) :
    augTVertInit n d D_V k p ω =
      ∑ x ∈ fullTVertInitItems n d D_V,
        fullTVertInitWeight k p x •
          (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω * (x.2.subMatrix d p ω)ᵀ) := by
  classical
  let lefts := validLeftMidSkeletons n d D_V
  let mids := validMiddleMidSkeletons n d D_V
  let bad := ((lefts ×ˢ mids) ×ˢ lefts).filter fun x₀ ↦
    IsProperlyComposableTriple x₀.1.1 x₀.1.2 x₀.2 ∧ D_V < (x₀.1.1.V ∪ x₀.1.2.V ∪ x₀.2.V).card
  have h1 : augTVertInit n d D_V k p ω =
      ∑ x₀ ∈ bad, ∑ U ∈ permMiddleOfMidSet x₀.1.2,
        fullTVertInitWeight k p ((augLeftOfMid x₀.1.1, U), augLeftOfMid x₀.2) •
          ((augLeftOfMid x₀.1.1).subMatrix d p ω * U.subMatrix d p ω *
            ((augLeftOfMid x₀.2).subMatrix d p ω)ᵀ) := by
    simp only [augTVertInit_eq]
    refine Finset.sum_congr (by ext x₀; simp [bad, lefts, mids]) fun x₀ _ ↦ ?_
    simp only [augChainMat_nil, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    simp only [fullTVertInitWeight, stdWeight_eq]
    change _ = (AugRibbon.mFactor p x₀.1.1 * ribbonCoeff k p x₀.1.1) *
      (AugRibbon.mFactor p U.toRibbon * ribbonCoeff k p U.toRibbon) *
      (AugRibbon.mFactor p x₀.2 * ribbonCoeff k p x₀.2)
    ring
  rw [h1, ← Finset.sum_sigma bad (fun x₀ ↦ permMiddleOfMidSet x₀.1.2)
    (fun s ↦ fullTVertInitWeight k p ((augLeftOfMid s.1.1.1, s.2), augLeftOfMid s.1.2) •
      ((augLeftOfMid s.1.1.1).subMatrix d p ω * s.2.subMatrix d p ω *
        ((augLeftOfMid s.1.2).subMatrix d p ω)ᵀ))]
  refine Finset.sum_bij (fun s _ ↦ ((augLeftOfMid s.1.1.1, s.2), augLeftOfMid s.1.2)) ?_ ?_ ?_ ?_
  · rintro ⟨⟨⟨L₀, T₀⟩, L'₀⟩, U⟩ hs
    obtain ⟨hx₀, hU⟩ := Finset.mem_sigma.mp hs
    dsimp only at hx₀ hU ⊢
    obtain ⟨hprod, hpc, hcard⟩ := Finset.mem_filter.mp hx₀
    obtain ⟨hLT, hL'm⟩ := Finset.mem_product.mp hprod
    obtain ⟨hLm, hTm⟩ := Finset.mem_product.mp hLT
    have hTsk := (Finset.mem_filter.mp hTm).2.2
    have hUsk : U.toRibbon.midSkeleton = T₀ := (mem_permMiddleOfMidSet_props hTsk hU).2.1
    have hUv : U.V = T₀.V := congrArg Ribbon.V hUsk
    have hUa : U.A = T₀.A := congrArg Ribbon.A hUsk
    have hUb : U.B = T₀.B := congrArg Ribbon.B hUsk
    have hpcU : IsProperlyComposableTriple (augLeftOfMid L₀).toRibbon U.toRibbon
        (augLeftOfMid L'₀).toRibbon := by
      simpa only [isProperlyComposableTriple_eq, leftIntersectVerts_eq, rightIntersectVerts_eq,
        augLeftOfMid_V, augLeftOfMid_A, augLeftOfMid_B, augLeftOfMid_E, augLeftOfMid_F_miss,
          augLeftOfMid_Q_quasi, AugRibbon.toRibbon_V, AugRibbon.toRibbon_E, AugRibbon.toRibbon_A,
          AugRibbon.toRibbon_B, hUv, hUa, hUb] using hpc
    have hcardU : D_V < ((augLeftOfMid L₀).V ∪ U.V ∪ (augLeftOfMid L'₀).V).card := by
      have : (augLeftOfMid L₀).V ∪ U.V ∪ (augLeftOfMid L'₀).V = L₀.V ∪ T₀.V ∪ L'₀.V := by
        change L₀.V ∪ U.V ∪ L'₀.V = _; rw [hUv]
      rw [this]; exact hcard
    have hUm : U ∈ augMiddleSet n d D_V (D_V ^ 2) := by
      rw [augAllMiddleSet_eq hd]; exact Finset.mem_biUnion.mpr ⟨T₀, hTm, hU⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hLm, hUm⟩, Finset.mem_image_of_mem _ hL'm⟩, hpcU, hcardU⟩
  · rintro ⟨⟨⟨L₁, T₁⟩, L'₁⟩, U₁⟩ hs₁ ⟨⟨⟨L₂, T₂⟩, L'₂⟩, U₂⟩ hs₂ hEq
    obtain ⟨hx₁, hU₁⟩ := Finset.mem_sigma.mp hs₁
    obtain ⟨hx₂, hU₂⟩ := Finset.mem_sigma.mp hs₂
    dsimp only at hx₁ hU₁ hx₂ hU₂ hEq
    have hT₁ := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx₁).1).1).2
    have hT₂ := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx₂).1).1).2
    have hUeq : U₁ = U₂ := congrArg (fun z ↦ z.1.2) hEq
    have hLeq : L₁ = L₂ := by
      have h := congrArg (fun z ↦ z.1.1) hEq
      exact Ribbon.ext (congrArg AugRibbon.V h) (congrArg AugRibbon.E h)
        (congrArg AugRibbon.A h) (congrArg AugRibbon.B h)
    have hL'eq : L'₁ = L'₂ := by
      have h := congrArg Prod.snd hEq
      exact Ribbon.ext (congrArg AugRibbon.V h) (congrArg AugRibbon.E h)
        (congrArg AugRibbon.A h) (congrArg AugRibbon.B h)
    have hTeq : T₁ = T₂ := by
      have h1 : U₁.toRibbon.midSkeleton = T₁ :=
        (mem_permMiddleOfMidSet_props (Finset.mem_filter.mp hT₁).2.2 hU₁).2.1
      have h2 : U₂.toRibbon.midSkeleton = T₂ :=
        (mem_permMiddleOfMidSet_props (Finset.mem_filter.mp hT₂).2.2 hU₂).2.1
      rw [← h1, ← h2, hUeq]
    subst hLeq; subst hL'eq; subst hTeq; subst hUeq; rfl
  · rintro ⟨⟨U_L, U_T⟩, U_L'⟩ hx
    obtain ⟨hprod, hpc, hcard⟩ := Finset.mem_filter.mp hx
    obtain ⟨hLT, hL'm⟩ := Finset.mem_product.mp hprod
    obtain ⟨hLm, hTm⟩ := Finset.mem_product.mp hLT
    obtain ⟨L₀, hL₀, rfl⟩ := Finset.mem_image.mp hLm
    obtain ⟨L'₀, hL'₀, rfl⟩ := Finset.mem_image.mp hL'm
    rw [augAllMiddleSet_eq hd] at hTm
    obtain ⟨T₀, hT₀, hU_T⟩ := Finset.mem_biUnion.mp hTm
    have hTsk := (Finset.mem_filter.mp hT₀).2.2
    have hUsk : U_T.toRibbon.midSkeleton = T₀ := (mem_permMiddleOfMidSet_props hTsk hU_T).2.1
    have hUv : U_T.V = T₀.V := congrArg Ribbon.V hUsk
    have hUa : U_T.A = T₀.A := congrArg Ribbon.A hUsk
    have hUb : U_T.B = T₀.B := congrArg Ribbon.B hUsk
    have hpc₀ : IsProperlyComposableTriple L₀ T₀ L'₀ := by
      simpa only [isProperlyComposableTriple_eq, leftIntersectVerts_eq, rightIntersectVerts_eq,
        augLeftOfMid_V, augLeftOfMid_A, augLeftOfMid_B, augLeftOfMid_E, augLeftOfMid_F_miss,
          augLeftOfMid_Q_quasi, AugRibbon.toRibbon_V, AugRibbon.toRibbon_E, AugRibbon.toRibbon_A,
          AugRibbon.toRibbon_B, hUv, hUa, hUb] using hpc
    have hcard₀ : D_V < (L₀.V ∪ T₀.V ∪ L'₀.V).card := by
      have : (augLeftOfMid L₀).V ∪ U_T.V ∪ (augLeftOfMid L'₀).V = L₀.V ∪ T₀.V ∪ L'₀.V := by
        change L₀.V ∪ U_T.V ∪ L'₀.V = _; rw [hUv]
      rwa [← this]
    refine ⟨⟨((L₀, T₀), L'₀), U_T⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hL₀, hT₀⟩, hL'₀⟩, hpc₀, hcard₀⟩,
      hU_T⟩, rfl⟩
  · intro _ _; rfl

/-! ### Unconditioned Orbit-Triple Frobenius Bound (`cDenseWithTriv`) -/

/-- **Unconditioned orbit-triple Frobenius bound for properly-composable `(left, middle, left)`
sums**: for any `Equiv.Perm (Fin n)`-invariant set `S` of properly-composable triples and invariant
weight `W`, if every `x ∈ S` satisfies the single-triple Frobenius bound normalized by
`((d!)^2 * cDenseWithTriv D_V α_L * cDenseWithTriv D_V α_T * cDenseWithTriv D_V α_L')⁻¹ * B`,
then `√𝔼[tr(M Mᵀ)] ≤ B`. -/
theorem dense_propCompTriple_frob_bound {n d D_V : ℕ} {p B : ℝ}
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hB : 0 ≤ B)
    (S : Finset ((AugRibbon n × AugRibbon n) × AugRibbon n))
    (W : ((AugRibbon n × AugRibbon n) × AugRibbon n) → ℝ)
    (hS_sub : ∀ x ∈ S,
      x.1.1 ∈ augLeftSet n d D_V ∧ x.1.2 ∈ augMiddleSet n d D_V (D_V ^ 2) ∧
      x.2 ∈ augLeftSet n d D_V ∧
      IsProperlyComposableTriple x.1.1.toRibbon x.1.2.toRibbon x.2.toRibbon)
    (hS_perm : ∀ σ x, tripleMapPerm σ x ∈ S ↔ x ∈ S)
    (hW_perm : ∀ σ x, W (tripleMapPerm σ x) = W x)
    (hsingle : ∀ x ∈ S,
      |W x| * Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
        Matrix.trace ((AugShape.ofRibbon (tVertInitComp x)).subGraphMatrix n d p ω *
          ((AugShape.ofRibbon (tVertInitComp x)).subGraphMatrix n d p ω)ᵀ)) ≤
      (((d.factorial : ℝ) ^ 2) *
        cDenseWithTriv D_V (AugShape.ofRibbon x.1.1) *
        cDenseWithTriv D_V (AugShape.ofRibbon x.1.2) *
        cDenseWithTriv D_V (AugShape.ofRibbon x.2))⁻¹ * B) :
    Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
      Matrix.trace ((∑ x ∈ S, W x • (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω *
          (x.2.subMatrix d p ω)ᵀ)) *
        (∑ x ∈ S, W x • (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω *
          (x.2.subMatrix d p ω)ᵀ))ᵀ)) ≤ B := by
  classical
  have hp1 : p < 1 := by linarith
  let orbOf : (AugRibbon n × AugRibbon n) × AugRibbon n →
      (Finset (AugRibbon n) × Finset (AugRibbon n)) × Finset (AugRibbon n) := fun x ↦
    (((AugShape.ofRibbon x.1.1).ribbons n, (AugShape.ofRibbon x.1.2).ribbons n),
      (AugShape.ofRibbon x.2).ribbons n)
  have horbOf_perm : ∀ σ x, orbOf (tripleMapPerm σ x) = orbOf x := fun σ x ↦ by
    simp only [orbOf, tripleMapPerm_eq, Prod.mk.injEq]
    exact ⟨⟨((AugShape.ofRibbon_ribbons_eq_iff _ _).mpr ⟨σ, rfl⟩).symm,
      ((AugShape.ofRibbon_ribbons_eq_iff _ _).mpr ⟨σ, rfl⟩).symm⟩,
      ((AugShape.ofRibbon_ribbons_eq_iff _ _).mpr ⟨σ, rfl⟩).symm⟩
  let factorOrbs := S.image orbOf
  let permOrbOf : (AugRibbon n × AugRibbon n) × AugRibbon n →
      Finset ((AugRibbon n × AugRibbon n) × AugRibbon n) := fun x ↦
    Finset.univ.image fun σ : Equiv.Perm (Fin n) ↦ tripleMapPerm σ x
  let permOrbs : ((Finset (AugRibbon n) × Finset (AugRibbon n)) × Finset (AugRibbon n)) →
      Finset (Finset ((AugRibbon n × AugRibbon n) × AugRibbon n)) := fun O ↦
    (S.filter (fun x ↦ orbOf x = O)).image permOrbOf
  let items := factorOrbs.sigma permOrbs
  have horb_props : ∀ z ∈ items,
      z.2.Nonempty ∧ (∀ x ∈ z.2, x ∈ S ∧ orbOf x = z.1) ∧
      (∀ x ∈ z.2, permOrbOf x = z.2) := by
    intro ⟨O, orb⟩ hz
    obtain ⟨_, horb⟩ := Finset.mem_sigma.mp hz
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp horb
    obtain ⟨hx₀v, hx₀O⟩ := Finset.mem_filter.mp hx₀
    refine ⟨⟨x₀, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, tripleMapPerm_one x₀⟩⟩, ?_, ?_⟩
    · intro x hx
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨(hS_perm σ x₀).mpr hx₀v, (horbOf_perm σ x₀).trans hx₀O⟩
    · intro x hx
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hx
      ext y; simp only [permOrbOf, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨τ, rfl⟩; exact ⟨τ * σ, (tripleMapPerm_mul τ σ x₀).symm⟩
      · rintro ⟨τ, rfl⟩
        exact ⟨τ * σ⁻¹, by rw [tripleMapPerm_mul, mul_assoc, inv_mul_cancel, mul_one]⟩
  let rep : {z // z ∈ items} → (AugRibbon n × AugRibbon n) × AugRibbon n := fun z ↦
    Classical.choose (horb_props z.1 z.2).1
  have hrep_mem : ∀ z : {z // z ∈ items}, rep z ∈ z.1.2 := fun z ↦
    Classical.choose_spec (horb_props z.1 z.2).1
  have hrep_valid : ∀ z : {z // z ∈ items}, rep z ∈ S := fun z ↦
    ((horb_props z.1 z.2).2.1 (rep z) (hrep_mem z)).1
  let τOf : {z // z ∈ items} → AugShape := fun z ↦ AugShape.ofRibbon (tVertInitComp (rep z))
  let fibOf : {z // z ∈ items} → Finset ((AugRibbon n × AugRibbon n) × AugRibbon n) := fun z ↦
    z.1.2.filter fun x ↦ tVertInitComp x = tVertInitComp (rep z)
  let wtOf : {z // z ∈ items} → ℝ := fun z ↦
    ((fibOf z).card : ℝ) * W (rep z) / (Fintype.card (τOf z).autGroup : ℝ)
  -- 1. Fiber multiplicity `|(fibOf z)| ≤ |Aut(τOf z)|`:
  have hfib_le_aut : ∀ z : {z // z ∈ items}, (fibOf z).card ≤ Fintype.card (τOf z).autGroup := by
    intro z
    set x₀ := rep z
    set R₀ := tVertInitComp x₀
    have hperm_x : ∀ x ∈ fibOf z, ∃ σ : Equiv.Perm (Fin n), tripleMapPerm σ x₀ = x := fun x hx ↦ by
      have hxorb : x ∈ permOrbOf x₀ := by
        rw [(horb_props z.1 z.2).2.2 x₀ (hrep_mem z)]; exact (Finset.mem_filter.mp hx).1
      obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hxorb
      exact ⟨σ, hσ⟩
    have haut_x : ∀ (x : _) (hx : x ∈ fibOf z),
        ∃ g : (τOf z).autGroup, ∀ i : Fin (τOf z).v,
          (Classical.choose (hperm_x x hx)) (AugShape.canonEmbed R₀ i) =
            AugShape.canonEmbed R₀ (g.1 i) := fun x hx ↦ by
      set σ := Classical.choose (hperm_x x hx)
      have hσx : tripleMapPerm σ x₀ = x := Classical.choose_spec (hperm_x x hx)
      have hRσ : R₀.mapPerm σ = R₀ := by
        rw [← tVertInitComp_mapPerm, hσx]; exact (Finset.mem_filter.mp hx).2
      have hemb : (τOf z).embed ((AugShape.canonEmbed R₀).trans σ.toEmbedding) =
          (τOf z).embed (AugShape.canonEmbed R₀) :=
        calc (τOf z).embed ((AugShape.canonEmbed R₀).trans σ.toEmbedding)
            = ((AugShape.ofRibbon R₀).embed (AugShape.canonEmbed R₀)).mapPerm σ :=
                (AugShape.embed_mapPerm (AugShape.ofRibbon R₀) (AugShape.canonEmbed R₀) σ).symm
          _ = R₀.mapPerm σ := by rw [AugShape.ofRibbon_embed R₀]
          _ = R₀ := hRσ
          _ = (τOf z).embed (AugShape.canonEmbed R₀) := (AugShape.ofRibbon_embed R₀).symm
      obtain ⟨g, hg⟩ := ((τOf z).embed_eq_embed_iff _ _).mp hemb
      exact ⟨g, fun i ↦ congrArg (fun f : Fin (τOf z).v ↪ Fin n ↦ f i) hg.symm⟩
    let toAut : {x // x ∈ fibOf z} → (τOf z).autGroup := fun ⟨x, hx⟩ ↦
      Classical.choose (haut_x x hx)
    have hinj : Function.Injective toAut := by
      rintro ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ hEq
      apply Subtype.ext; dsimp only
      set σ₁ := Classical.choose (hperm_x x₁ h₁)
      set σ₂ := Classical.choose (hperm_x x₂ h₂)
      have hg₁ := Classical.choose_spec (haut_x x₁ h₁)
      have hg₂ := Classical.choose_spec (haut_x x₂ h₂)
      have hagree : ∀ v ∈ R₀.V, σ₁ v = σ₂ v := fun v hv ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (AugShape.map_univ_canonEmbed R₀ ▸ hv)
        have h1 := hg₁ i; have h2 := hg₂ i
        change σ₁ (AugShape.canonEmbed R₀ i) = AugShape.canonEmbed R₀ ((toAut ⟨x₁, h₁⟩).1 i) at h1
        change σ₂ (AugShape.canonEmbed R₀ i) = AugShape.canonEmbed R₀ ((toAut ⟨x₂, h₂⟩).1 i) at h2
        rw [h1, h2, hEq]
      have h1_eq : tripleMapPerm σ₁ x₀ = x₁ := Classical.choose_spec (hperm_x x₁ h₁)
      have h2_eq : tripleMapPerm σ₂ x₀ = x₂ := Classical.choose_spec (hperm_x x₂ h₂)
      rw [← h1_eq, ← h2_eq]
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · exact augRibbon_mapPerm_congr x₀.1.1 fun v hv ↦
          hagree v (Finset.mem_union_left _ (Finset.mem_union_left _ hv))
      · exact augRibbon_mapPerm_congr x₀.1.2 fun v hv ↦
          hagree v (Finset.mem_union_left _ (Finset.mem_union_right _ hv))
      · exact augRibbon_mapPerm_congr x₀.2 fun v hv ↦
          hagree v (Finset.mem_union_right _ hv)
    have hcard := Fintype.card_le_of_injective toAut hinj
    rwa [Fintype.card_coe] at hcard
  -- 2. Equivariant collapse of the triple sum:
  have hcollapse : ∀ ω : NonDiagEdge n → Bool,
      ∑ x ∈ S, W x • (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω * (x.2.subMatrix d p ω)ᵀ) =
        ∑ z ∈ items.attach, wtOf z • (τOf z).subGraphMatrix n d p ω := fun ω ↦ by
    have hdisj : Set.PairwiseDisjoint
        (items : Set (Σ _ : (Finset (AugRibbon n) × Finset (AugRibbon n)) × Finset (AugRibbon n),
          Finset ((AugRibbon n × AugRibbon n) × AugRibbon n))) (fun z ↦ z.2) := by
      intro z₁ hz₁ z₂ hz₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have hOeq : z₁.1 = z₂.1 :=
        ((horb_props z₁ hz₁).2.1 x hx₁).2.symm.trans ((horb_props z₂ hz₂).2.1 x hx₂).2
      have horbEq : z₁.2 = z₂.2 :=
        ((horb_props z₁ hz₁).2.2 x hx₁).symm.trans ((horb_props z₂ hz₂).2.2 x hx₂)
      exact hne (Sigma.ext hOeq (heq_of_eq horbEq))
    have hbiU : S = items.biUnion fun z ↦ z.2 := by
      ext x
      simp only [Finset.mem_biUnion, items, Finset.mem_sigma]
      constructor
      · intro hx
        refine ⟨⟨orbOf x, permOrbOf x⟩, ⟨Finset.mem_image_of_mem _ hx,
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, rfl⟩)⟩,
          Finset.mem_image.mpr ⟨1, Finset.mem_univ _, tripleMapPerm_one x⟩⟩
      · rintro ⟨z, hz, hxz⟩
        exact ((horb_props z (Finset.mem_sigma.mpr hz)).2.1 x hxz).1
    rw [hbiU, Finset.sum_biUnion hdisj, ← Finset.sum_attach items]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hsum_comp : ∑ x ∈ z.1.2, W x •
          (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω * (x.2.subMatrix d p ω)ᵀ) =
        ∑ x ∈ z.1.2, W (rep z) • (tVertInitComp x).subMatrix d p ω := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxS := hS_sub x ((horb_props z.1 z.2).2.1 x hx).1
      rw [tVertInitComp_subMatrix hxS.1 hxS.2.1 hxS.2.2.2 ω]
      have hxorb : x ∈ permOrbOf (rep z) := by
        rw [(horb_props z.1 z.2).2.2 (rep z) (hrep_mem z)]; exact hx
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hxorb
      rw [hW_perm]
    rw [hsum_comp]
    have hmaps : ∀ x ∈ z.1.2, tVertInitComp x ∈ (τOf z).ribbons n := fun x hx ↦ by
      have hxorb : x ∈ permOrbOf (rep z) := by
        rw [(horb_props z.1 z.2).2.2 (rep z) (hrep_mem z)]; exact hx
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hxorb
      rw [tVertInitComp_mapPerm,
        AugShape.ribbons_eq_perm_orbit (τOf z) (AugShape.canonEmbed (tVertInitComp (rep z))),
        AugShape.ofRibbon_embed]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ σ)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib_card : ∀ R ∈ (τOf z).ribbons n,
        (z.1.2.filter fun x ↦ tVertInitComp x = R).card = (fibOf z).card := fun R hR ↦ by
      rw [AugShape.ribbons_eq_perm_orbit (τOf z) (AugShape.canonEmbed (tVertInitComp (rep z))),
        AugShape.ofRibbon_embed] at hR
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hR
      symm
      refine Finset.card_bij (fun x _ ↦ tripleMapPerm σ x) ?_ ?_ ?_
      · intro x hx
        obtain ⟨hxorb, hxR⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨?_, by rw [tVertInitComp_mapPerm, hxR]⟩
        rw [← (horb_props z.1 z.2).2.2 (rep z) (hrep_mem z)] at hxorb ⊢
        obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hxorb
        exact Finset.mem_image.mpr ⟨σ * τ, Finset.mem_univ _, (tripleMapPerm_mul σ τ _).symm⟩
      · intro x₁ _ x₂ _ hEq
        have := congrArg (tripleMapPerm σ⁻¹) hEq
        simpa [tripleMapPerm_mul, tripleMapPerm_one] using this
      · intro y hy
        obtain ⟨hyorb, hyR⟩ := Finset.mem_filter.mp hy
        refine ⟨tripleMapPerm σ⁻¹ y, Finset.mem_filter.mpr ⟨?_, ?_⟩,
          by simp [tripleMapPerm_mul, tripleMapPerm_one]⟩
        · rw [← (horb_props z.1 z.2).2.2 (rep z) (hrep_mem z)] at hyorb ⊢
          obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hyorb
          exact Finset.mem_image.mpr ⟨σ⁻¹ * τ, Finset.mem_univ _, (tripleMapPerm_mul σ⁻¹ τ _).symm⟩
        · rw [tVertInitComp_mapPerm, hyR, ← AugRibbon.mapPerm_mul, inv_mul_cancel,
            AugRibbon.mapPerm_one]
    have hsum_R : ∑ R ∈ (τOf z).ribbons n,
          ∑ x ∈ z.1.2.filter (fun x ↦ tVertInitComp x = R),
            W (rep z) • (tVertInitComp x).subMatrix d p ω =
        ((fibOf z).card : ℝ) •
          (W (rep z) • ∑ R ∈ (τOf z).ribbons n, R.subMatrix d p ω) := by
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun R hR ↦ ?_
      have hcong : ∀ x ∈ z.1.2.filter (fun x ↦ tVertInitComp x = R),
          W (rep z) • (tVertInitComp x).subMatrix d p ω = W (rep z) • R.subMatrix d p ω :=
        fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl hcong, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
        hfib_card R hR]
    rw [hsum_R, (τOf z).subGraphMatrix_eq_card_aut_smul_sum_ribbons n d p ω, smul_smul, smul_smul]
    have haut_pos : (0 : ℝ) < (Fintype.card (τOf z).autGroup : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨(1 : (τOf z).autGroup)⟩
    congr 1; dsimp only [wtOf]; exact (div_mul_cancel₀ _ haut_pos.ne').symm
  -- 3. Bound `(permOrbs O).card ≤ d! ^ 2` for every `O ∈ factorOrbs`:
  have hpermOrbs_card : ∀ O ∈ factorOrbs, (permOrbs O).card ≤ d.factorial ^ 2 := by
    intro O hO
    obtain ⟨x_ref, hx_ref, hO_eq⟩ := Finset.mem_image.mp hO
    have hO1_ne : O.1.1.Nonempty :=
      ⟨x_ref.1.1, by rw [← hO_eq]; exact AugShape.mem_ofRibbon_ribbons _⟩
    have hO2_ne : O.1.2.Nonempty :=
      ⟨x_ref.1.2, by rw [← hO_eq]; exact AugShape.mem_ofRibbon_ribbons _⟩
    have hO3_ne : O.2.Nonempty :=
      ⟨x_ref.2, by rw [← hO_eq]; exact AugShape.mem_ofRibbon_ribbons _⟩
    let αL := AugShape.ofRibbon (AugShape.orbitRep O.1.1 hO1_ne)
    let αT := AugShape.ofRibbon (AugShape.orbitRep O.1.2 hO2_ne)
    let αL' := AugShape.ofRibbon (AugShape.orbitRep O.2 hO3_ne)
    have hribbons_eq : αL.ribbons n = O.1.1 ∧ αT.ribbons n = O.1.2 ∧ αL'.ribbons n = O.2 := by
      have h1 : ∀ (R : AugRibbon n) (T : Finset (AugRibbon n)) (hT : T.Nonempty),
          T = (AugShape.ofRibbon R).ribbons n →
          (AugShape.ofRibbon (AugShape.orbitRep T hT)).ribbons n = T := fun R T hT hEq ↦ by
        have hm : AugShape.orbitRep T hT ∈ (AugShape.ofRibbon R).ribbons n :=
          hEq ▸ AugShape.orbitRep_mem hT
        rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon R) (AugShape.canonEmbed R),
          AugShape.ofRibbon_embed] at hm
        obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hm
        exact ((AugShape.ofRibbon_ribbons_eq_iff R _).mpr ⟨σ, hσ⟩).symm.trans hEq.symm
      exact ⟨h1 x_ref.1.1 O.1.1 hO1_ne (congrArg (fun z ↦ z.1.1) hO_eq).symm,
        h1 x_ref.1.2 O.1.2 hO2_ne (congrArg (fun z ↦ z.1.2) hO_eq).symm,
        h1 x_ref.2 O.2 hO3_ne (congrArg Prod.snd hO_eq).symm⟩
    have hcard_bd : αL.V.card = αT.U.card ∧ αT.V.card = αL'.V.card ∧
        αL.V.card ≤ d ∧ αT.V.card ≤ d := by
      have hx_mem : x_ref.1.1 ∈ αL.ribbons n ∧ x_ref.1.2 ∈ αT.ribbons n ∧
          x_ref.2 ∈ αL'.ribbons n :=
        ⟨hribbons_eq.1.symm ▸ hO_eq ▸ AugShape.mem_ofRibbon_ribbons _,
         hribbons_eq.2.1.symm ▸ hO_eq ▸ AugShape.mem_ofRibbon_ribbons _,
         hribbons_eq.2.2.symm ▸ hO_eq ▸ AugShape.mem_ofRibbon_ribbons _⟩
      obtain ⟨φL, _, hφL⟩ := Finset.mem_image.mp hx_mem.1
      obtain ⟨φT, _, hφT⟩ := Finset.mem_image.mp hx_mem.2.1
      obtain ⟨φL', _, hφL'⟩ := Finset.mem_image.mp hx_mem.2.2
      have hx_sub := hS_sub x_ref hx_ref
      have hpc := hx_sub.2.2.2
      have hB1 : αL.V.card = αT.U.card := by
        have hpc1 : x_ref.1.1.B = x_ref.1.2.A := hpc.1
        have := congrArg Finset.card hpc1
        rw [← hφL, ← hφT] at this; simpa using this
      have hB2 : αT.V.card = αL'.V.card := by
        have hpc2 : x_ref.1.2.B = x_ref.2.B := hpc.2.1
        have := congrArg Finset.card hpc2
        rw [← hφT, ← hφL'] at this; simpa using this
      obtain ⟨L₀, hL₀, hLeq⟩ := Finset.mem_image.mp hx_sub.1
      obtain ⟨T₀, hT₀, hUT⟩ := Finset.mem_biUnion.mp hx_sub.2.1
      have h1 : x_ref.1.1.B.card ≤ d := hLeq ▸ (mem_properRibbonsLe.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hL₀).1).1).2.2.1
      have h2 : x_ref.1.2.B.card ≤ d := by
        have hsk := (mem_permMiddleOfMidSet_props
          (Finset.mem_filter.mp (Finset.mem_filter.mp hT₀).1).2.2 hUT).2.1
        have hBeq : x_ref.1.2.B = T₀.B := by rw [← hsk]; rfl
        rw [hBeq]
        exact (mem_properRibbonsLe.mp (Finset.mem_filter.mp
          (Finset.mem_filter.mp hT₀).1).1).2.2.1
      rw [← hφL] at h1; rw [← hφT] at h2
      simp only [AugShape.embed_B,
        Finset.card_map] at h1 h2
      exact ⟨hB1, hB2, h1, h2⟩
    have hrep_emb : ∀ orb : {orb // orb ∈ permOrbs O},
        ∃ x ∈ orb.1, ∃ (φL : Fin αL.v ↪ Fin n) (φT : Fin αT.v ↪ Fin n) (φL' : Fin αL'.v ↪ Fin n),
          x ∈ S ∧
          αL.embed φL = x.1.1 ∧ αT.embed φT = x.1.2 ∧ αL'.embed φL' = x.2 := fun orb ↦ by
      have hz : (⟨O, orb.1⟩ : Σ O, Finset _) ∈ items := Finset.mem_sigma.mpr ⟨hO, orb.2⟩
      obtain ⟨x, hx⟩ := (horb_props ⟨O, orb.1⟩ hz).1
      obtain ⟨hxv, hxO⟩ := (horb_props ⟨O, orb.1⟩ hz).2.1 x hx
      have h1 : x.1.1 ∈ αL.ribbons n :=
        hribbons_eq.1.symm ▸ (congrArg (fun z ↦ z.1.1) hxO) ▸ AugShape.mem_ofRibbon_ribbons _
      have h2 : x.1.2 ∈ αT.ribbons n :=
        hribbons_eq.2.1.symm ▸ (congrArg (fun z ↦ z.1.2) hxO) ▸ AugShape.mem_ofRibbon_ribbons _
      have h3 : x.2 ∈ αL'.ribbons n :=
        hribbons_eq.2.2.symm ▸ (congrArg Prod.snd hxO) ▸ AugShape.mem_ofRibbon_ribbons _
      obtain ⟨φL, _, hφL⟩ := Finset.mem_image.mp h1
      obtain ⟨φT, _, hφT⟩ := Finset.mem_image.mp h2
      obtain ⟨φL', _, hφL'⟩ := Finset.mem_image.mp h3
      exact ⟨x, hx, φL, φT, φL', hxv, hφL, hφT, hφL'⟩
    let glueOf : {orb // orb ∈ permOrbs O} → (↥αL.V ≃ ↥αT.U) × (↥αT.V ≃ ↥αL'.V) := fun orb ↦
      let hspec := Classical.choose_spec (hrep_emb orb)
      let φL := Classical.choose hspec.2
      let φT := Classical.choose (Classical.choose_spec hspec.2)
      let φL' := Classical.choose (Classical.choose_spec (Classical.choose_spec hspec.2))
      let hprops := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hspec.2))
      let hpc := (hS_sub _ hprops.1).2.2.2
      have h1 : αL.V.map φL = αT.U.map φT :=
        (congrArg AugRibbon.B hprops.2.1).trans
          (hpc.1.trans (congrArg AugRibbon.A hprops.2.2.1).symm)
      have h2 : αT.V.map φT = αL'.V.map φL' :=
        (congrArg AugRibbon.B hprops.2.2.1).trans
          (hpc.2.1.trans (congrArg AugRibbon.B hprops.2.2.2).symm)
      let e1 : ↥αL.V ≃ ↥αT.U :=
        (Equiv.ofBijective (fun a : ↥αL.V ↦
            (⟨φL a.1, h1 ▸ Finset.mem_map_of_mem φL a.2⟩ : ↥(αT.U.map φT)))
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun _ _ h ↦ Subtype.ext (φL.injective (congrArg Subtype.val h)), by
              rw [Fintype.card_coe, Fintype.card_coe, Finset.card_map, hcard_bd.1]⟩)).trans
        (Equiv.ofBijective (fun b : ↥αT.U ↦
            (⟨φT b.1, Finset.mem_map_of_mem φT b.2⟩ : ↥(αT.U.map φT)))
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun _ _ h ↦ Subtype.ext (φT.injective (congrArg Subtype.val h)), by
              rw [Fintype.card_coe, Fintype.card_coe, Finset.card_map]⟩)).symm
      let e2 : ↥αT.V ≃ ↥αL'.V :=
        (Equiv.ofBijective (fun a : ↥αT.V ↦
            (⟨φT a.1, h2 ▸ Finset.mem_map_of_mem φT a.2⟩ : ↥(αL'.V.map φL')))
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun _ _ h ↦ Subtype.ext (φT.injective (congrArg Subtype.val h)), by
              rw [Fintype.card_coe, Fintype.card_coe, Finset.card_map, hcard_bd.2.1]⟩)).trans
        (Equiv.ofBijective (fun b : ↥αL'.V ↦
            (⟨φL' b.1, Finset.mem_map_of_mem φL' b.2⟩ : ↥(αL'.V.map φL')))
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun _ _ h ↦ Subtype.ext (φL'.injective (congrArg Subtype.val h)), by
              rw [Fintype.card_coe, Fintype.card_coe, Finset.card_map]⟩)).symm
      (e1, e2)
    have hglue_inj : Function.Injective glueOf := by
      intro o₁ o₂ hEq
      have hspec₁ := Classical.choose_spec (hrep_emb o₁)
      have hspec₂ := Classical.choose_spec (hrep_emb o₂)
      set x₁ := Classical.choose (hrep_emb o₁)
      set x₂ := Classical.choose (hrep_emb o₂)
      set φL₁ := Classical.choose hspec₁.2
      set φT₁ := Classical.choose (Classical.choose_spec hspec₁.2)
      set φL'₁ := Classical.choose (Classical.choose_spec (Classical.choose_spec hspec₁.2))
      set φL₂ := Classical.choose hspec₂.2
      set φT₂ := Classical.choose (Classical.choose_spec hspec₂.2)
      set φL'₂ := Classical.choose (Classical.choose_spec (Classical.choose_spec hspec₂.2))
      have hp₁ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hspec₁.2))
      have hp₂ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hspec₂.2))
      have hglue1 : ∀ (a : ↥αL.V) (b : ↥αT.U), φL₁ a.1 = φT₁ b.1 → φL₂ a.1 = φT₂ b.1 := by
        intro a b hab
        have h1 : (glueOf o₁).1 a = b := by
          dsimp only [glueOf]
          rw [Equiv.trans_apply, Equiv.symm_apply_eq]; exact Subtype.ext hab
        have h2 : (glueOf o₂).1 a = b := by rw [← hEq]; exact h1
        dsimp only [glueOf] at h2
        rw [Equiv.trans_apply, Equiv.symm_apply_eq] at h2
        exact congrArg Subtype.val h2
      have hglue2 : ∀ (a : ↥αT.V) (b : ↥αL'.V), φT₁ a.1 = φL'₁ b.1 → φT₂ a.1 = φL'₂ b.1 := by
        intro a b hab
        have h1 : (glueOf o₁).2 a = b := by
          dsimp only [glueOf]
          rw [Equiv.trans_apply, Equiv.symm_apply_eq]; exact Subtype.ext hab
        have h2 : (glueOf o₂).2 a = b := by rw [← hEq]; exact h1
        dsimp only [glueOf] at h2
        rw [Equiv.trans_apply, Equiv.symm_apply_eq] at h2
        exact congrArg Subtype.val h2
      let S₁ := x₁.1.1.V ∪ x₁.1.2.V ∪ x₁.2.V
      let S₂ := x₂.1.1.V ∪ x₂.1.2.V ∪ x₂.2.V
      have hV1 : x₁.1.1.V = Finset.univ.map φL₁ ∧ x₁.1.2.V = Finset.univ.map φT₁ ∧
          x₁.2.V = Finset.univ.map φL'₁ :=
        ⟨by rw [← hp₁.2.1]; rfl, by rw [← hp₁.2.2.1]; rfl, by rw [← hp₁.2.2.2]; rfl⟩
      have hV2 : x₂.1.1.V = Finset.univ.map φL₂ ∧ x₂.1.2.V = Finset.univ.map φT₂ ∧
          x₂.2.V = Finset.univ.map φL'₂ :=
        ⟨by rw [← hp₂.2.1]; rfl, by rw [← hp₂.2.2.1]; rfl, by rw [← hp₂.2.2.2]; rfl⟩
      have hpc1_1 : x₁.1.1.B = x₁.1.2.A := (hS_sub _ hp₁.1).2.2.2.1
      have hpc1_2 : x₁.1.2.B = x₁.2.B := (hS_sub _ hp₁.1).2.2.2.2.1
      have hpc₁ := (properlyComposable_triple_iff x₁.1.1.toRibbon x₁.1.2.toRibbon x₁.2.toRibbon
        (hS_sub _ hp₁.1).2.2.2.1 (hS_sub _ hp₁.1).2.2.2.2.1).mpr (hS_sub _ hp₁.1).2.2.2.2.2
      have hV_LT₁ : x₁.1.1.V ∩ x₁.1.2.V = x₁.1.1.B := hpc₁.1.2
      have hB'₁ : (x₁.1.1.V ∪ x₁.1.2.V) ∩ x₁.2.V = x₁.2.B := by
        have h := hpc₁.2.2
        simpa [hpc1_2] using h
      have hfwd_build : ∀ (w : Fin n), w ∈ S₁ →
          ∃ y ∈ S₂,
            (∀ a, φL₁ a = w → φL₂ a = y) ∧
            (∀ b, φT₁ b = w → φT₂ b = y) ∧
            (∀ c, φL'₁ c = w → φL'₂ c = y) := by
        intro w hw
        have hLT : ∀ a b, φL₁ a = φT₁ b → φL₂ a = φT₂ b := fun a b hab ↦ by
          have hwI : φL₁ a ∈ x₁.1.1.V ∩ x₁.1.2.V := Finset.mem_inter.mpr
            ⟨hV1.1 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _),
             hab ▸ hV1.2.1 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _)⟩
          rw [hV_LT₁] at hwI
          have haV : a ∈ αL.V := by
            rw [← hp₁.2.1] at hwI; obtain ⟨a', ha', hEq'⟩ := Finset.mem_map.mp hwI
            exact φL₁.injective hEq' ▸ ha'
          have hbU : b ∈ αT.U := by
            rw [hpc1_1, ← hp₁.2.2.1, hab] at hwI
            obtain ⟨b', hb', hEq'⟩ := Finset.mem_map.mp hwI
            exact φT₁.injective hEq' ▸ hb'
          exact hglue1 ⟨a, haV⟩ ⟨b, hbU⟩ hab
        have hTL' : ∀ b c, φT₁ b = φL'₁ c → φT₂ b = φL'₂ c := fun b c hbc ↦ by
          have hwI : φT₁ b ∈ (x₁.1.1.V ∪ x₁.1.2.V) ∩ x₁.2.V := Finset.mem_inter.mpr
            ⟨Finset.mem_union_right _ (hV1.2.1 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _)),
             hbc ▸ hV1.2.2 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _)⟩
          rw [hB'₁] at hwI
          have hcV : c ∈ αL'.V := by
            rw [← hp₁.2.2.2, hbc] at hwI; obtain ⟨c', hc', hEq'⟩ := Finset.mem_map.mp hwI
            exact φL'₁.injective hEq' ▸ hc'
          have hbV : b ∈ αT.V := by
            rw [← hpc1_2, ← hp₁.2.2.1] at hwI
            obtain ⟨b', hb', hEq'⟩ := Finset.mem_map.mp hwI
            exact φT₁.injective hEq' ▸ hb'
          exact hglue2 ⟨b, hbV⟩ ⟨c, hcV⟩ hbc
        have hLL' : ∀ a c, φL₁ a = φL'₁ c → φL₂ a = φL'₂ c := fun a c hac ↦ by
          have hwI : φL₁ a ∈ (x₁.1.1.V ∪ x₁.1.2.V) ∩ x₁.2.V := Finset.mem_inter.mpr
            ⟨Finset.mem_union_left _ (hV1.1 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _)),
             hac ▸ hV1.2.2 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _)⟩
          rw [hB'₁, ← hpc1_2] at hwI
          have hwT : φL₁ a ∈ x₁.1.2.V := x₁.1.2.hB hwI
          obtain ⟨b, _, hba⟩ := Finset.mem_map.mp (hV1.2.1 ▸ hwT)
          exact (hLT a b hba.symm).trans (hTL' b c (hba.trans hac))
        rcases Finset.mem_union.mp hw with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · obtain ⟨a₀, _, rfl⟩ := Finset.mem_map.mp (hV1.1 ▸ h1)
            exact ⟨φL₂ a₀, Finset.mem_union_left _ (Finset.mem_union_left _
                (hV2.1 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _))),
              fun a ha ↦ by rw [φL₁.injective ha], fun b hb ↦ (hLT a₀ b hb.symm).symm,
              fun c hc ↦ (hLL' a₀ c hc.symm).symm⟩
          · obtain ⟨b₀, _, rfl⟩ := Finset.mem_map.mp (hV1.2.1 ▸ h2)
            exact ⟨φT₂ b₀, Finset.mem_union_left _ (Finset.mem_union_right _
                (hV2.2.1 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _))),
              fun a ha ↦ hLT a b₀ ha, fun b hb ↦ by rw [φT₁.injective hb],
              fun c hc ↦ (hTL' b₀ c hc.symm).symm⟩
        · obtain ⟨c₀, _, rfl⟩ := Finset.mem_map.mp (hV1.2.2 ▸ h3)
          exact ⟨φL'₂ c₀, Finset.mem_union_right _
              (hV2.2.2 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _)),
            fun a ha ↦ hLL' a c₀ ha, fun b hb ↦ hTL' b c₀ hb,
            fun c hc ↦ by rw [φL'₁.injective hc]⟩
      let f : ↥S₁ → ↥S₂ := fun ⟨w, hw⟩ ↦ ⟨Classical.choose (hfwd_build w hw),
        (Classical.choose_spec (hfwd_build w hw)).1⟩
      have hmemL : ∀ a, φL₁ a ∈ S₁ := fun a ↦
        Finset.mem_union_left _ (Finset.mem_union_left _
          (hV1.1 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _)))
      have hmemT : ∀ b, φT₁ b ∈ S₁ := fun b ↦
        Finset.mem_union_left _ (Finset.mem_union_right _
          (hV1.2.1 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _)))
      have hmemL' : ∀ c, φL'₁ c ∈ S₁ := fun c ↦
        Finset.mem_union_right _ (hV1.2.2 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _))
      have hfL : ∀ a, (f ⟨φL₁ a, hmemL a⟩).1 = φL₂ a := fun a ↦
        ((Classical.choose_spec (hfwd_build (φL₁ a) (hmemL a))).2.1 a rfl).symm
      have hfT : ∀ b, (f ⟨φT₁ b, hmemT b⟩).1 = φT₂ b := fun b ↦
        ((Classical.choose_spec (hfwd_build (φT₁ b) (hmemT b))).2.2.1 b rfl).symm
      have hfL' : ∀ c, (f ⟨φL'₁ c, hmemL' c⟩).1 = φL'₂ c := fun c ↦
        ((Classical.choose_spec (hfwd_build (φL'₁ c) (hmemL' c))).2.2.2 c rfl).symm
      have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ ↦ by
        rcases Finset.mem_union.mp hy with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp (hV2.1 ▸ h1)
            exact ⟨⟨φL₁ a, hmemL a⟩, Subtype.ext (hfL a)⟩
          · obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp (hV2.2.1 ▸ h2)
            exact ⟨⟨φT₁ b, hmemT b⟩, Subtype.ext (hfT b)⟩
        · obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp (hV2.2.2 ▸ h3)
          exact ⟨⟨φL'₁ c, hmemL' c⟩, Subtype.ext (hfL' c)⟩
      have hS_card : Fintype.card ↥S₁ = Fintype.card ↥S₂ := by
        have hx1s := hS_sub _ hp₁.1
        have hx2s := hS_sub _ hp₂.1
        have h1 := (propCompTriple_props hx1s.1 hx1s.2.1 hx1s.2.2.1 hx1s.2.2.2).2.2.2.2.2.2.2.2.1
        have h2 := (propCompTriple_props hx2s.1 hx2s.2.1 hx2s.2.2.1 hx2s.2.2.2).2.2.2.2.2.2.2.2.1
        rw [(ofRibbon_map_fields (tVertInitComp x₁)).1] at h1
        rw [(ofRibbon_map_fields (tVertInitComp x₂)).1] at h2
        have hcard_emb : ∀ (α : AugShape) (φ₁ φ₂ : Fin α.v ↪ Fin n) (R₁ R₂ : AugRibbon n),
            α.embed φ₁ = R₁ → α.embed φ₂ = R₂ → R₁.V.card = R₂.V.card ∧ R₁.B.card = R₂.B.card :=
          fun _ _ _ _ _ h1 h2 ↦ by subst h1; subst h2; simp
        have hV1 := hcard_emb _ _ _ _ _ hp₁.2.1 hp₂.2.1
        have hV2 := hcard_emb _ _ _ _ _ hp₁.2.2.1 hp₂.2.2.1
        have hV3 := hcard_emb _ _ _ _ _ hp₁.2.2.2 hp₂.2.2.2
        simp only [Fintype.card_coe]; change (tVertInitComp x₁).V.card = (tVertInitComp x₂).V.card
        omega
      obtain ⟨σ, hσ⟩ := exists_perm_extending_finset_equiv
        (Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, hS_card⟩))
      have hσL : φL₁.trans σ.toEmbedding = φL₂ :=
        Function.Embedding.ext fun a ↦ (hσ (φL₁ a) (hmemL a)).trans (hfL a)
      have hσT : φT₁.trans σ.toEmbedding = φT₂ :=
        Function.Embedding.ext fun b ↦ (hσ (φT₁ b) (hmemT b)).trans (hfT b)
      have hσL' : φL'₁.trans σ.toEmbedding = φL'₂ :=
        Function.Embedding.ext fun c ↦ (hσ (φL'₁ c) (hmemL' c)).trans (hfL' c)
      have hσx : tripleMapPerm σ x₁ = x₂ := by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · change x₁.1.1.mapPerm σ = x₂.1.1
          rw [← hp₁.2.1, ← hp₂.2.1, AugShape.embed_mapPerm, hσL]
        · change x₁.1.2.mapPerm σ = x₂.1.2
          rw [← hp₁.2.2.1, ← hp₂.2.2.1, AugShape.embed_mapPerm, hσT]
        · change x₁.2.mapPerm σ = x₂.2
          rw [← hp₁.2.2.2, ← hp₂.2.2.2, AugShape.embed_mapPerm, hσL']
      have hz₁ : (⟨O, o₁.1⟩ : Σ O, Finset _) ∈ items := Finset.mem_sigma.mpr ⟨hO, o₁.2⟩
      have hz₂ : (⟨O, o₂.1⟩ : Σ O, Finset _) ∈ items := Finset.mem_sigma.mpr ⟨hO, o₂.2⟩
      have ho₁ : permOrbOf x₁ = o₁.1 := (horb_props ⟨O, o₁.1⟩ hz₁).2.2 x₁ hspec₁.1
      have ho₂ : permOrbOf x₂ = o₂.1 := (horb_props ⟨O, o₂.1⟩ hz₂).2.2 x₂ hspec₂.1
      apply Subtype.ext
      rw [← ho₁, ← ho₂, ← hσx]
      ext y; simp only [permOrbOf, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨τ, rfl⟩
        exact ⟨τ * σ⁻¹, by rw [tripleMapPerm_mul, mul_assoc, inv_mul_cancel, mul_one]⟩
      · rintro ⟨τ, rfl⟩; exact ⟨τ * σ, (tripleMapPerm_mul τ σ x₁).symm⟩
    calc (permOrbs O).card
        = Fintype.card {orb // orb ∈ permOrbs O} := (Fintype.card_coe _).symm
      _ ≤ Fintype.card ((↥αL.V ≃ ↥αT.U) × (↥αT.V ≃ ↥αL'.V)) :=
          Fintype.card_le_of_injective glueOf hglue_inj
      _ = αL.V.card.factorial * αT.V.card.factorial := by
          rw [Fintype.card_prod, Fintype.card_equiv (Fintype.equivOfCardEq
              (by simp [Fintype.card_coe, hcard_bd.1])),
            Fintype.card_equiv (Fintype.equivOfCardEq
              (by simp [Fintype.card_coe, hcard_bd.2.1]))]
          simp [Fintype.card_coe]
      _ ≤ d.factorial * d.factorial :=
          Nat.mul_le_mul (Nat.factorial_le hcard_bd.2.2.1) (Nat.factorial_le hcard_bd.2.2.2)
      _ = d.factorial ^ 2 := (sq _).symm
  -- 4. Sum of inverse weights over `items` is `≤ 1`:
  let cDenom : {z // z ∈ items} → ℝ := fun z ↦
    ((d.factorial : ℝ) ^ 2) *
      cDenseWithTriv D_V (AugShape.ofRibbon (rep z).1.1) *
      cDenseWithTriv D_V (AugShape.ofRibbon (rep z).1.2) *
      cDenseWithTriv D_V (AugShape.ofRibbon (rep z).2)
  have hsum_inv_le : ∑ z ∈ items.attach, (cDenom z)⁻¹ ≤ 1 := by
    let orbs1 := factorOrbs.image fun O ↦ O.1.1
    let orbs2 := factorOrbs.image fun O ↦ O.1.2
    let orbs3 := factorOrbs.image fun O ↦ O.2
    let shpOf : Finset (AugRibbon n) → AugShape := fun S ↦
      if h : S.Nonempty then AugShape.ofRibbon (AugShape.orbitRep S h)
      else ⟨0, 0, ∅, ∅, ∅, 0⟩
    have hperm_of_left : ∀ R ∈ augLeftSet n d D_V, (AugShape.ofRibbon R).IsPermissibleShape d :=
      fun R hR ↦ by
        obtain ⟨L₀, hL₀, rfl⟩ := Finset.mem_image.mp hR
        exact ofRibbon_isPermissibleShape_of_left hL₀
    have hperm_of_mid : ∀ R ∈ augMiddleSet n d D_V (D_V ^ 2),
        (AugShape.ofRibbon R).IsPermissibleShape d := fun R hR ↦ by
      obtain ⟨T₀, hT₀, hUT⟩ := Finset.mem_biUnion.mp hR
      exact ofRibbon_isPermissibleShape_of_middle (Finset.mem_filter.mp hT₀).1 hUT
    have hcoord_sum : ∀ (Sset : Finset (Finset (AugRibbon n))),
        (∀ T ∈ Sset, ∃ R ∈ T, (AugShape.ofRibbon R).ribbons n = T ∧
          (∀ R' ∈ T, (AugShape.ofRibbon R').IsPermissibleShape d) ∧
          (AugShape.ofRibbon R).v ≤ D_V) →
        ∑ T ∈ Sset, (cDenseWithTriv D_V (shpOf T))⁻¹ ≤ 1 := fun Sset hSset ↦ by
      have hinj : Set.InjOn shpOf (Sset : Set (Finset (AugRibbon n))) := by
        intro S₁ h₁ S₂ h₂ hEq
        obtain ⟨R₁, hR₁, hEq₁, _, _⟩ := hSset S₁ h₁
        obtain ⟨R₂, hR₂, hEq₂, _, _⟩ := hSset S₂ h₂
        have h1 : (shpOf S₁).ribbons n = S₁ := by
          unfold shpOf; rw [dite_eq_left ⟨R₁, hR₁⟩]
          have hm : AugShape.orbitRep S₁ ⟨R₁, hR₁⟩ ∈ (AugShape.ofRibbon R₁).ribbons n :=
            hEq₁.symm ▸ AugShape.orbitRep_mem ⟨R₁, hR₁⟩
          rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon R₁) (AugShape.canonEmbed R₁),
            AugShape.ofRibbon_embed] at hm
          obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hm
          exact ((AugShape.ofRibbon_ribbons_eq_iff R₁ _).mpr ⟨σ, hσ⟩).symm.trans hEq₁
        have h2 : (shpOf S₂).ribbons n = S₂ := by
          unfold shpOf; rw [dite_eq_left ⟨R₂, hR₂⟩]
          have hm : AugShape.orbitRep S₂ ⟨R₂, hR₂⟩ ∈ (AugShape.ofRibbon R₂).ribbons n :=
            hEq₂.symm ▸ AugShape.orbitRep_mem ⟨R₂, hR₂⟩
          rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon R₂) (AugShape.canonEmbed R₂),
            AugShape.ofRibbon_embed] at hm
          obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hm
          exact ((AugShape.ofRibbon_ribbons_eq_iff R₂ _).mpr ⟨σ, hσ⟩).symm.trans hEq₂
        rw [← h1, ← h2, hEq]
      rw [← Finset.sum_image (f := fun α ↦ (cDenseWithTriv D_V α)⁻¹) hinj]
      refine sum_inv_cDenseWithTriv_le_one (d := d) (D_V := D_V) (Sset.image shpOf) ?_ ?_ ?_
      · intro α hα
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hα
        obtain ⟨R, hR, _, hpermT, _⟩ := hSset S hS
        unfold shpOf; rw [dite_eq_left ⟨R, hR⟩]
        exact hpermT _ (AugShape.orbitRep_mem ⟨R, hR⟩)
      · intro α hα
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hα
        obtain ⟨R, hR, hEqR, _, hVR⟩ := hSset S hS
        unfold shpOf; rw [dite_eq_left ⟨R, hR⟩]
        have hm : AugShape.orbitRep S ⟨R, hR⟩ ∈ (AugShape.ofRibbon R).ribbons n :=
          hEqR.symm ▸ AugShape.orbitRep_mem ⟨R, hR⟩
        rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon R) (AugShape.canonEmbed R),
          AugShape.ofRibbon_embed] at hm
        obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hm
        rw [(ofRibbon_map_fields _).1, ← hσ]
        simpa [(ofRibbon_map_fields R).1] using hVR
      · intro α hα β hβ hiso
        obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp hα
        obtain ⟨S₂, hS₂, rfl⟩ := Finset.mem_image.mp hβ
        by_contra hne
        have hneS : S₁ ≠ S₂ := fun h ↦ hne (by rw [h])
        obtain ⟨R₁, hR₁, hEq₁, _, _⟩ := hSset S₁ hS₁
        obtain ⟨R₂, hR₂, hEq₂, _, _⟩ := hSset S₂ hS₂
        have h1 : (shpOf S₁).ribbons n = S₁ := by
          unfold shpOf; rw [dite_eq_left ⟨R₁, hR₁⟩]
          have hm : AugShape.orbitRep S₁ ⟨R₁, hR₁⟩ ∈ (AugShape.ofRibbon R₁).ribbons n :=
            hEq₁.symm ▸ AugShape.orbitRep_mem ⟨R₁, hR₁⟩
          rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon R₁) (AugShape.canonEmbed R₁),
            AugShape.ofRibbon_embed] at hm
          obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hm
          exact ((AugShape.ofRibbon_ribbons_eq_iff R₁ _).mpr ⟨σ, hσ⟩).symm.trans hEq₁
        have h2 : (shpOf S₂).ribbons n = S₂ := by
          unfold shpOf; rw [dite_eq_left ⟨R₂, hR₂⟩]
          have hm : AugShape.orbitRep S₂ ⟨R₂, hR₂⟩ ∈ (AugShape.ofRibbon R₂).ribbons n :=
            hEq₂.symm ▸ AugShape.orbitRep_mem ⟨R₂, hR₂⟩
          rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon R₂) (AugShape.canonEmbed R₂),
            AugShape.ofRibbon_embed] at hm
          obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hm
          exact ((AugShape.ofRibbon_ribbons_eq_iff R₂ _).mpr ⟨σ, hσ⟩).symm.trans hEq₂
        unfold shpOf at hiso h1 h2
        rw [dite_eq_left ⟨R₁, hR₁⟩] at hiso h1
        rw [dite_eq_left ⟨R₂, hR₂⟩] at hiso h2
        exact ofRibbon_noniso_of_orbit_ne (by rw [h1, h2]; exact hneS) hiso
    have hc_eq_iso : ∀ {R₁ R₂ : AugRibbon n},
        (AugShape.ofRibbon R₁).ribbons n = (AugShape.ofRibbon R₂).ribbons n →
        cDenseWithTriv D_V (AugShape.ofRibbon R₁) = cDenseWithTriv D_V (AugShape.ofRibbon R₂) :=
      fun {R₁ R₂} hEq ↦ by
        obtain ⟨σ, hσ⟩ := (AugShape.ofRibbon_ribbons_eq_iff R₁ R₂).mp hEq
        have hnab : (AugShape.ofRibbon R₁).nonABVerts.card =
            (AugShape.ofRibbon R₂).nonABVerts.card := by
          rw [ofRibbon_nonABVerts_card, ofRibbon_nonABVerts_card, ← hσ,
            AugRibbon.mapPerm_nonABVerts, Finset.card_map]
        simp only [cDenseWithTriv_eq, cDense_eq]; rw [hnab]
    have hsum1 : ∑ T ∈ orbs1, (cDenseWithTriv D_V (shpOf T))⁻¹ ≤ 1 :=
      hcoord_sum orbs1 fun T hT ↦ by
        obtain ⟨O, hO, rfl⟩ := Finset.mem_image.mp hT
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hO
        have hLm := (hS_sub x hx).1
        refine ⟨x.1.1, AugShape.mem_ofRibbon_ribbons _, rfl, fun R' hR' ↦ ?_, ?_⟩
        · dsimp only [orbOf] at hR'
          rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon x.1.1) (AugShape.canonEmbed x.1.1),
            AugShape.ofRibbon_embed] at hR'
          obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hR'
          exact hperm_of_left _ ((mem_augLeftSet_mapPerm σ _).mpr hLm)
        · rw [(ofRibbon_map_fields x.1.1).1]; exact (augLeftSet_valid hLm).2.1
    have hsum2 : ∑ T ∈ orbs2, (cDenseWithTriv D_V (shpOf T))⁻¹ ≤ 1 :=
      hcoord_sum orbs2 fun T hT ↦ by
        obtain ⟨O, hO, rfl⟩ := Finset.mem_image.mp hT
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hO
        have hTm := (hS_sub x hx).2.1
        refine ⟨x.1.2, AugShape.mem_ofRibbon_ribbons _, rfl, fun R' hR' ↦ ?_, ?_⟩
        · dsimp only [orbOf] at hR'
          rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon x.1.2) (AugShape.canonEmbed x.1.2),
            AugShape.ofRibbon_embed] at hR'
          obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hR'
          exact hperm_of_mid _ ((mem_augMiddleSet_mapPerm σ _).mpr hTm)
        · rw [(ofRibbon_map_fields x.1.2).1]; exact (augMiddleSet_valid hTm).2.1
    have hsum3 : ∑ T ∈ orbs3, (cDenseWithTriv D_V (shpOf T))⁻¹ ≤ 1 :=
      hcoord_sum orbs3 fun T hT ↦ by
        obtain ⟨O, hO, rfl⟩ := Finset.mem_image.mp hT
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hO
        have hL'm := (hS_sub x hx).2.2.1
        refine ⟨x.2, AugShape.mem_ofRibbon_ribbons _, rfl, fun R' hR' ↦ ?_, ?_⟩
        · dsimp only [orbOf] at hR'
          rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon x.2) (AugShape.canonEmbed x.2),
            AugShape.ofRibbon_embed] at hR'
          obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hR'
          exact hperm_of_left _ ((mem_augLeftSet_mapPerm σ _).mpr hL'm)
        · rw [(ofRibbon_map_fields x.2).1]; exact (augLeftSet_valid hL'm).2.1
    have hden_O : ∀ z : {z // z ∈ items},
        (cDenom z)⁻¹ =
          ((d.factorial : ℝ) ^ 2)⁻¹ *
            ((cDenseWithTriv D_V (shpOf z.1.1.1.1))⁻¹ *
             (cDenseWithTriv D_V (shpOf z.1.1.1.2))⁻¹ *
             (cDenseWithTriv D_V (shpOf z.1.1.2))⁻¹) := fun z ↦ by
      have hxO := ((horb_props z.1 z.2).2.1 (rep z) (hrep_mem z)).2
      have hxO1 : (AugShape.ofRibbon (rep z).1.1).ribbons n = z.1.1.1.1 :=
        congrArg (fun u : (Finset (AugRibbon n) × Finset (AugRibbon n)) × Finset (AugRibbon n) ↦
          u.1.1) hxO
      have hxO2 : (AugShape.ofRibbon (rep z).1.2).ribbons n = z.1.1.1.2 :=
        congrArg (fun u : (Finset (AugRibbon n) × Finset (AugRibbon n)) × Finset (AugRibbon n) ↦
          u.1.2) hxO
      have hxO3 : (AugShape.ofRibbon (rep z).2).ribbons n = z.1.1.2 := congrArg Prod.snd hxO
      have hne1 : z.1.1.1.1.Nonempty := ⟨(rep z).1.1, hxO1 ▸ AugShape.mem_ofRibbon_ribbons _⟩
      have hne2 : z.1.1.1.2.Nonempty := ⟨(rep z).1.2, hxO2 ▸ AugShape.mem_ofRibbon_ribbons _⟩
      have hne3 : z.1.1.2.Nonempty := ⟨(rep z).2, hxO3 ▸ AugShape.mem_ofRibbon_ribbons _⟩
      have heq_s : ∀ (R : AugRibbon n) (S : Finset (AugRibbon n)) (hS : S.Nonempty),
          (AugShape.ofRibbon R).ribbons n = S →
          cDenseWithTriv D_V (AugShape.ofRibbon R) = cDenseWithTriv D_V (shpOf S) := by
        intro R S hS hEq
        unfold shpOf; rw [dite_eq_left hS]
        refine hc_eq_iso ?_
        have hm : AugShape.orbitRep S hS ∈ (AugShape.ofRibbon R).ribbons n :=
          hEq.symm ▸ AugShape.orbitRep_mem hS
        rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon R) (AugShape.canonEmbed R),
          AugShape.ofRibbon_embed] at hm
        obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hm
        exact (AugShape.ofRibbon_ribbons_eq_iff R _).mpr ⟨σ, hσ⟩
      dsimp only [cDenom]
      rw [heq_s _ _ hne1 hxO1, heq_s _ _ hne2 hxO2, heq_s _ _ hne3 hxO3]
      simp only [_root_.mul_inv_rev]; ring
    have hsum_O : ∑ z ∈ items.attach, (cDenom z)⁻¹ ≤
        ∑ O ∈ factorOrbs, (cDenseWithTriv D_V (shpOf O.1.1))⁻¹ *
          (cDenseWithTriv D_V (shpOf O.1.2))⁻¹ * (cDenseWithTriv D_V (shpOf O.2))⁻¹ := by
      have hrew : ∑ z ∈ items.attach, (cDenom z)⁻¹ =
          ∑ z ∈ items, ((d.factorial : ℝ) ^ 2)⁻¹ *
            ((cDenseWithTriv D_V (shpOf z.1.1.1))⁻¹ *
             (cDenseWithTriv D_V (shpOf z.1.1.2))⁻¹ *
             (cDenseWithTriv D_V (shpOf z.1.2))⁻¹) := by
        rw [← Finset.sum_attach items]
        exact Finset.sum_congr rfl fun z _ ↦ hden_O z
      rw [hrew, Finset.sum_sigma]
      refine Finset.sum_le_sum fun O hO ↦ ?_
      dsimp only
      rw [Finset.sum_const, nsmul_eq_mul]
      have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) ^ 2 := by
        have : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
        positivity
      have hcard_R : ((permOrbs O).card : ℝ) ≤ (d.factorial : ℝ) ^ 2 := by
        exact_mod_cast hpermOrbs_card O hO
      have hc_nn : 0 ≤ (cDenseWithTriv D_V (shpOf O.1.1))⁻¹ *
          (cDenseWithTriv D_V (shpOf O.1.2))⁻¹ * (cDenseWithTriv D_V (shpOf O.2))⁻¹ := by
        have h1 : 0 < cDenseWithTriv D_V (shpOf O.1.1) := cDenseWithTriv_pos D_V _
        have h2 : 0 < cDenseWithTriv D_V (shpOf O.1.2) := cDenseWithTriv_pos D_V _
        have h3 : 0 < cDenseWithTriv D_V (shpOf O.2) := cDenseWithTriv_pos D_V _
        positivity
      calc ((permOrbs O).card : ℝ) *
            (((d.factorial : ℝ) ^ 2)⁻¹ *
              ((cDenseWithTriv D_V (shpOf O.1.1))⁻¹ *
               (cDenseWithTriv D_V (shpOf O.1.2))⁻¹ * (cDenseWithTriv D_V (shpOf O.2))⁻¹))
          ≤ ((d.factorial : ℝ) ^ 2) *
            (((d.factorial : ℝ) ^ 2)⁻¹ *
              ((cDenseWithTriv D_V (shpOf O.1.1))⁻¹ *
               (cDenseWithTriv D_V (shpOf O.1.2))⁻¹ * (cDenseWithTriv D_V (shpOf O.2))⁻¹)) :=
            mul_le_mul_of_nonneg_right hcard_R (by positivity)
        _ = (cDenseWithTriv D_V (shpOf O.1.1))⁻¹ *
            (cDenseWithTriv D_V (shpOf O.1.2))⁻¹ * (cDenseWithTriv D_V (shpOf O.2))⁻¹ := by
            field_simp [hfac_pos.ne']
    have hsub_prod : factorOrbs ⊆ (orbs1 ×ˢ orbs2) ×ˢ orbs3 := fun O hO ↦
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ hO, Finset.mem_image_of_mem _ hO⟩,
        Finset.mem_image_of_mem _ hO⟩
    have hprod_eq : ∑ O ∈ (orbs1 ×ˢ orbs2) ×ˢ orbs3,
          (cDenseWithTriv D_V (shpOf O.1.1))⁻¹ * (cDenseWithTriv D_V (shpOf O.1.2))⁻¹ *
            (cDenseWithTriv D_V (shpOf O.2))⁻¹ =
        (∑ S ∈ orbs1, (cDenseWithTriv D_V (shpOf S))⁻¹) *
        (∑ S ∈ orbs2, (cDenseWithTriv D_V (shpOf S))⁻¹) *
        (∑ S ∈ orbs3, (cDenseWithTriv D_V (shpOf S))⁻¹) := by
      have h12 : (∑ S ∈ orbs1, (cDenseWithTriv D_V (shpOf S))⁻¹) *
            (∑ S ∈ orbs2, (cDenseWithTriv D_V (shpOf S))⁻¹) =
          ∑ S₁ ∈ orbs1, ∑ S₂ ∈ orbs2,
            (cDenseWithTriv D_V (shpOf S₁))⁻¹ * (cDenseWithTriv D_V (shpOf S₂))⁻¹ := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..
      rw [h12, Finset.sum_product, Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun S₂ _ ↦ by dsimp only; exact (Finset.mul_sum ..).symm
    calc ∑ z ∈ items.attach, (cDenom z)⁻¹
        ≤ ∑ O ∈ factorOrbs, (cDenseWithTriv D_V (shpOf O.1.1))⁻¹ *
            (cDenseWithTriv D_V (shpOf O.1.2))⁻¹ * (cDenseWithTriv D_V (shpOf O.2))⁻¹ := hsum_O
      _ ≤ ∑ O ∈ (orbs1 ×ˢ orbs2) ×ˢ orbs3,
            (cDenseWithTriv D_V (shpOf O.1.1))⁻¹ * (cDenseWithTriv D_V (shpOf O.1.2))⁻¹ *
              (cDenseWithTriv D_V (shpOf O.2))⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_prod fun O _ _ ↦
            mul_nonneg
              (mul_nonneg (inv_nonneg.mpr (cDenseWithTriv_pos D_V _).le)
                (inv_nonneg.mpr (cDenseWithTriv_pos D_V _).le))
              (inv_nonneg.mpr (cDenseWithTriv_pos D_V _).le)
      _ = (∑ S ∈ orbs1, (cDenseWithTriv D_V (shpOf S))⁻¹) *
          (∑ S ∈ orbs2, (cDenseWithTriv D_V (shpOf S))⁻¹) *
          (∑ S ∈ orbs3, (cDenseWithTriv D_V (shpOf S))⁻¹) := hprod_eq
      _ ≤ 1 * 1 * 1 := by
          have hnn1 : 0 ≤ ∑ S ∈ orbs1, (cDenseWithTriv D_V (shpOf S))⁻¹ :=
            Finset.sum_nonneg fun S _ ↦ inv_nonneg.mpr (cDenseWithTriv_pos D_V _).le
          have hnn2 : 0 ≤ ∑ S ∈ orbs2, (cDenseWithTriv D_V (shpOf S))⁻¹ :=
            Finset.sum_nonneg fun S _ ↦ inv_nonneg.mpr (cDenseWithTriv_pos D_V _).le
          have hnn3 : 0 ≤ ∑ S ∈ orbs3, (cDenseWithTriv D_V (shpOf S))⁻¹ :=
            Finset.sum_nonneg fun S _ ↦ inv_nonneg.mpr (cDenseWithTriv_pos D_V _).le
          exact mul_le_mul (mul_le_mul hsum1 hsum2 hnn2 zero_le_one) hsum3 hnn3 (by norm_num)
      _ = 1 := by norm_num
  -- 5. Frobenius trick:
  have hfrob2 := frobenius_trick_second_part (Ω := NonDiagEdge n → Bool)
    (w := fun ω ↦ Cslib.BitString.bernoulliWeight p ω)
    (fun ω ↦ by
      unfold Cslib.BitString.bernoulliWeight
      exact Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith)
    items.attach (fun z ω ↦ wtOf z • (τOf z).subGraphMatrix n d p ω)
  have hrew : (fun ω ↦ Matrix.trace
        ((∑ x ∈ S, W x • (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω *
            (x.2.subMatrix d p ω)ᵀ)) *
          (∑ x ∈ S, W x • (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω *
            (x.2.subMatrix d p ω)ᵀ))ᵀ)) =
      (fun ω ↦ Matrix.trace ((∑ z ∈ items.attach, wtOf z • (τOf z).subGraphMatrix n d p ω) *
        (∑ z ∈ items.attach, wtOf z • (τOf z).subGraphMatrix n d p ω)ᵀ)) :=
    funext fun ω ↦ by rw [hcollapse ω]
  rw [hrew]
  refine (Real.sqrt_le_sqrt hfrob2).trans ?_
  rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)]
  have hterm : ∀ z ∈ items.attach,
      Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
        Matrix.trace ((wtOf z • (τOf z).subGraphMatrix n d p ω) *
          (wtOf z • (τOf z).subGraphMatrix n d p ω)ᵀ)) ≤ (cDenom z)⁻¹ * B := fun z _ ↦ by
    have htr_smul : ∀ ω, Matrix.trace ((wtOf z • (τOf z).subGraphMatrix n d p ω) *
          (wtOf z • (τOf z).subGraphMatrix n d p ω)ᵀ) =
        (wtOf z) ^ 2 * Matrix.trace ((τOf z).subGraphMatrix n d p ω *
          ((τOf z).subGraphMatrix n d p ω)ᵀ) := fun ω ↦ by
      simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.trace_smul, smul_eq_mul, sq]
    have havg_smul : Cslib.BitString.bernoulliAverage p (fun ω ↦
          Matrix.trace ((wtOf z • (τOf z).subGraphMatrix n d p ω) *
            (wtOf z • (τOf z).subGraphMatrix n d p ω)ᵀ)) =
        (wtOf z) ^ 2 * Cslib.BitString.bernoulliAverage p (fun ω ↦
          Matrix.trace ((τOf z).subGraphMatrix n d p ω *
            ((τOf z).subGraphMatrix n d p ω)ᵀ)) := by
      simp_rw [htr_smul]; unfold Cslib.BitString.bernoulliAverage
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [havg_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    have hwt_le : |wtOf z| ≤ |W (rep z)| := by
      have haut_pos : (0 : ℝ) < (Fintype.card (τOf z).autGroup : ℝ) := by
        exact_mod_cast Fintype.card_pos_iff.mpr ⟨(1 : (τOf z).autGroup)⟩
      have hratio : ((fibOf z).card : ℝ) / (Fintype.card (τOf z).autGroup : ℝ) ≤ 1 :=
        (div_le_one haut_pos).mpr (by exact_mod_cast hfib_le_aut z)
      dsimp only [wtOf]
      rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg haut_pos.le,
        mul_div_right_comm]
      calc ((fibOf z).card : ℝ) / (Fintype.card (τOf z).autGroup : ℝ) * |W (rep z)|
          ≤ 1 * |W (rep z)| := mul_le_mul_of_nonneg_right hratio (abs_nonneg _)
        _ = |W (rep z)| := one_mul _
    calc |wtOf z| * Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
            Matrix.trace ((τOf z).subGraphMatrix n d p ω *
              ((τOf z).subGraphMatrix n d p ω)ᵀ))
        ≤ |W (rep z)| * Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
            Matrix.trace ((τOf z).subGraphMatrix n d p ω *
              ((τOf z).subGraphMatrix n d p ω)ᵀ)) :=
          mul_le_mul_of_nonneg_right hwt_le (Real.sqrt_nonneg _)
      _ ≤ (cDenom z)⁻¹ * B := hsingle (rep z) (hrep_valid z)
  calc ∑ z ∈ items.attach, _
      ≤ ∑ z ∈ items.attach, (cDenom z)⁻¹ * B := Finset.sum_le_sum hterm
    _ = (∑ z ∈ items.attach, (cDenom z)⁻¹) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right hsum_inv_le hB
    _ = B := one_mul _

end Papers.arxiv_2111_09250
