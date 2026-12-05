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

public import Papers.arxiv_2111_09250.TruncationEdgeStepGeom

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depth-`j` Edge-Truncation Orbit Collapse & Frobenius Bound (`psdness.tex` §6.7)

Establishes `stepOrbit_frob_bound`, collapsing any `stepMapPerm`-invariant sub-sum of
`validStepItemsL` over `(O_L, O_L', O_in, orb_in, orb_tot)` with fiber multiplicity
`≤ |Aut(τ_tot)|` and at most `(d!)^2` gluing orbits per `(O_L, O_L', orb_in)`.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Section 3: Equivariant Orbit Collapse & Frobenius Bound (`stepOrbit_frob_bound`) -/

/-- Helper: `R.mapPerm σ₁ = R.mapPerm σ₂` if `σ₁` and `σ₂` agree on `R.V`. -/
private lemma ribbon_mapPerm_congr {n : ℕ} (R : Ribbon n) {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (h : ∀ v ∈ R.V, σ₁ v = σ₂ v) : R.mapPerm σ₁ = R.mapPerm σ₂ := by
  have h1 := augRibbon_mapPerm_congr (augLeftOfMid R) h
  rw [← augLeftOfMid_mapPerm, ← augLeftOfMid_mapPerm] at h1
  exact congrArg AugRibbon.toRibbon h1

/-- Helper: `x.mapPerm σ₁ = x.mapPerm σ₂` if `σ₁` and `σ₂` agree on `(augChainOfSk x.1.1 x.2).V`. -/
private lemma chainItem_mapPerm_congr {n d D_V C_c j : ℕ} {x : ChainItem n}
    (hx : x ∈ validChainItems n d D_V C_c j) {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (h : ∀ v ∈ (augChainOfSk x.1.1 x.2).V, σ₁ v = σ₂ v) :
    x.mapPerm σ₁ = x.mapPerm σ₂ := by
  obtain ⟨hval, _, hU, _⟩ := mem_validChainItems.mp hx
  have hT₀sk := (isValidMidIntChainSk_pieces hval).1
  have hsk := (mem_permMiddleOfMidSet_props hT₀sk hU).2.1
  have hsub : ∀ (ps : List (Ribbon n × Ribbon n)) (U : AugRibbon n),
      U.V ⊆ (augChainOfSk ps U).V ∧
      ∀ q ∈ ps, q.1.V ⊆ (augChainOfSk ps U).V ∧ q.2.V ⊆ (augChainOfSk ps U).V := by
    intro ps U; induction ps with
    | nil => exact ⟨Finset.Subset.refl _, fun _ h ↦ (List.not_mem_nil h).elim⟩
    | cons p rest ih =>
      refine ⟨ih.1.trans (Finset.subset_union_right.trans Finset.subset_union_left), fun q hq ↦ ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨Finset.subset_union_left.trans Finset.subset_union_left, Finset.subset_union_right⟩
      · exact ⟨(ih.2 q hq').1.trans (Finset.subset_union_right.trans Finset.subset_union_left),
          (ih.2 q hq').2.trans (Finset.subset_union_right.trans Finset.subset_union_left)⟩
  obtain ⟨hUV, hpsV⟩ := hsub x.1.1 x.2
  have hT₀V : x.1.2.V ⊆ (augChainOfSk x.1.1 x.2).V :=
    (congrArg Ribbon.V hsk).symm ▸ hUV
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · refine List.map_congr_left fun q hq ↦ Prod.ext ?_ ?_
    · exact ribbon_mapPerm_congr q.1 fun v hv ↦ h v ((hpsV q hq).1 hv)
    · exact ribbon_mapPerm_congr q.2 fun v hv ↦ h v ((hpsV q hq).2 hv)
  · exact ribbon_mapPerm_congr x.1.2 fun v hv ↦ h v (hT₀V hv)
  · exact augRibbon_mapPerm_congr x.2 fun v hv ↦ h v (hUV hv)

/-- **General equivariant orbit-collapse Frobenius bound for depth-`j` edge-truncation step sums**:
for any `stepMapPerm`-invariant subset `S ⊆ validStepItemsL n d D_V C j` and `stepMapPerm`-
invariant weight `W`, if every `y ∈ S` with inner pattern `(O_in, orb_in)` satisfies the
normalized single-item Frobenius bound with target `B ≥ 0`, then `√𝔼[tr(M Mᵀ)] ≤ B`. -/
theorem stepOrbit_frob_bound {n d D_V C C_cf j : ℕ} {p B : ℝ}
    (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hC_cf : 4 ≤ C_cf) (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    (hB : 0 ≤ B)
    (S : Finset (StepItem n)) (W : StepItem n → ℝ)
    (hS_sub : S ⊆ validStepItemsL n d D_V C j)
    (hS_perm : ∀ σ y, stepMapPerm σ y ∈ S ↔ y ∈ S)
    (hW_perm : ∀ σ y, W (stepMapPerm σ y) = W y)
    (hsingle : ∀ y ∈ S,
      ∀ (O_in : {O // O ∈ chainFactorOrbits n d D_V (D_V ^ 2) (j + 1)})
        (orb_in : {orb // orb ∈ chainPermOrbits O_in}),
        y.2 ∈ orb_in.1 →
        |W y| * Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
          Matrix.trace ((AugShape.ofRibbon (stepComp y)).subGraphMatrix n d p ω *
            ((AugShape.ofRibbon (stepComp y)).subGraphMatrix n d p ω)ᵀ)) ≤
        ((3 * (d : ℝ)) ^ 2 * ((d.factorial : ℝ) ^ 2) *
          cFunction d D_V C_cf 10 (AugShape.ofRibbon y.1.1) *
          cFunction d D_V C_cf 10 (AugShape.ofRibbon y.1.2) *
          patDenomCF C_cf O_in orb_in)⁻¹ * B) :
    Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
      Matrix.trace ((∑ y ∈ S, W y • (stepComp y).subMatrix d p ω) *
        (∑ y ∈ S, W y • (stepComp y).subMatrix d p ω)ᵀ)) ≤ B := by
  classical
  have hp1 : p < 1 := by linarith
  let chOrbOf : ChainItem n → Finset (ChainItem n) := fun x ↦
    Finset.univ.image fun σ : Equiv.Perm (Fin n) ↦ x.mapPerm σ
  let orbOf : StepItem n →
      (Finset (AugRibbon n) × Finset (AugRibbon n)) ×
      ((Fin (2 * (j + 1) + 1) → Finset (AugRibbon n)) × Finset (ChainItem n)) := fun y ↦
    (((AugShape.ofRibbon y.1.1).ribbons n, (AugShape.ofRibbon y.1.2).ribbons n),
      (chainOrbitTuple (j + 1) y.2, chOrbOf y.2))
  have horbOf_perm : ∀ σ y, orbOf (stepMapPerm σ y) = orbOf y := fun σ y ↦ by
    simp only [orbOf, stepMapPerm_eq, Prod.mk.injEq]
    refine ⟨⟨((AugShape.ofRibbon_ribbons_eq_iff _ _).mpr ⟨σ, rfl⟩).symm,
        ((AugShape.ofRibbon_ribbons_eq_iff _ _).mpr ⟨σ, rfl⟩).symm⟩,
      chainOrbitTuple_mapPerm σ y.2, ?_⟩
    ext x; simp only [chOrbOf, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨τ, rfl⟩; exact ⟨τ * σ, ChainItem.mapPerm_mul ..⟩
    · rintro ⟨τ, rfl⟩
      exact ⟨τ * σ⁻¹, by rw [← ChainItem.mapPerm_mul, mul_assoc, inv_mul_cancel, mul_one]⟩
  -- Every `y ∈ S` has `(chainOrbitTuple (j+1) y.2, chOrbOf y.2)` inside
  -- `(chainFactorOrbits, chainPermOrbits)`!
  have hy_in_chOrbs : ∀ y ∈ S,
      ∃ (O_in : {O // O ∈ chainFactorOrbits n d D_V (D_V ^ 2) (j + 1)})
        (orb_in : {orb // orb ∈ chainPermOrbits O_in}),
        O_in.1 = chainOrbitTuple (j + 1) y.2 ∧ orb_in.1 = chOrbOf y.2 ∧ y.2 ∈ orb_in.1 := by
    intro y hy
    have hch := (validStepItemsL_props (hS_sub hy)).2.2.2.2.1
    have hO : chainOrbitTuple (j + 1) y.2 ∈ chainFactorOrbits n d D_V (D_V ^ 2) (j + 1) :=
      mem_chainFactorOrbits_of_mem hch
    have horb : chOrbOf y.2 ∈ chainPermOrbits ⟨chainOrbitTuple (j + 1) y.2, hO⟩ := by
      have heq : chOrbOf y.2 = @Finset.image _ _ (Classical.decEq _)
          (fun σ : Equiv.Perm (Fin n) ↦ y.2.mapPerm σ) Finset.univ := by
        ext z; simp [chOrbOf]
      rw [heq]; exact mem_chainPermOrbits_of_mem hch rfl
    exact ⟨⟨_, hO⟩, ⟨_, horb⟩, rfl, rfl,
      Finset.mem_image.mpr ⟨1, Finset.mem_univ _, ChainItem.mapPerm_one y.2⟩⟩
  let factorOrbs := S.image orbOf
  let permOrbOf : StepItem n → Finset (StepItem n) := fun y ↦
    Finset.univ.image fun σ : Equiv.Perm (Fin n) ↦ stepMapPerm σ y
  let permOrbs :
      ((Finset (AugRibbon n) × Finset (AugRibbon n)) ×
        ((Fin (2 * (j + 1) + 1) → Finset (AugRibbon n)) × Finset (ChainItem n))) →
      Finset (Finset (StepItem n)) := fun O ↦
    (S.filter fun y ↦ orbOf y = O).image permOrbOf
  let items := factorOrbs.sigma permOrbs
  have horb_props : ∀ z ∈ items,
      z.2.Nonempty ∧ (∀ y ∈ z.2, y ∈ S ∧ orbOf y = z.1) ∧
      (∀ y ∈ z.2, permOrbOf y = z.2) := by
    intro ⟨O, orb⟩ hz
    obtain ⟨_, horb⟩ := Finset.mem_sigma.mp hz
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp horb
    obtain ⟨hy₀v, hy₀O⟩ := Finset.mem_filter.mp hy₀
    refine ⟨⟨y₀, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, stepMapPerm_one y₀⟩⟩, ?_, ?_⟩
    · intro y hy
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨(hS_perm σ y₀).mpr hy₀v, (horbOf_perm σ y₀).trans hy₀O⟩
    · intro y hy
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hy
      ext w; simp only [permOrbOf, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨τ, rfl⟩; exact ⟨τ * σ, (stepMapPerm_mul τ σ y₀).symm⟩
      · rintro ⟨τ, rfl⟩
        exact ⟨τ * σ⁻¹, by rw [stepMapPerm_mul, mul_assoc, inv_mul_cancel, mul_one]⟩
  let rep : {z // z ∈ items} → StepItem n := fun z ↦ Classical.choose (horb_props z.1 z.2).1
  have hrep_mem : ∀ z : {z // z ∈ items}, rep z ∈ z.1.2 := fun z ↦
    Classical.choose_spec (horb_props z.1 z.2).1
  have hrep_valid : ∀ z : {z // z ∈ items}, rep z ∈ S := fun z ↦
    ((horb_props z.1 z.2).2.1 (rep z) (hrep_mem z)).1
  let τOf : {z // z ∈ items} → AugShape := fun z ↦ AugShape.ofRibbon (stepComp (rep z))
  let fibOf : {z // z ∈ items} → Finset (StepItem n) := fun z ↦
    z.1.2.filter fun y ↦ stepComp y = stepComp (rep z)
  let wtOf : {z // z ∈ items} → ℝ := fun z ↦
    ((fibOf z).card : ℝ) * W (rep z) / (Fintype.card (τOf z).autGroup : ℝ)
  -- 1. Fiber multiplicity `|(fibOf z)| ≤ |Aut(τOf z)|`:
  have hfib_le_aut : ∀ z : {z // z ∈ items}, (fibOf z).card ≤ Fintype.card (τOf z).autGroup := by
    intro z
    set y₀ := rep z
    set R₀ := stepComp y₀
    have hperm_y : ∀ y ∈ fibOf z, ∃ σ : Equiv.Perm (Fin n), stepMapPerm σ y₀ = y := fun y hy ↦ by
      have hyorb : y ∈ permOrbOf y₀ := by
        rw [(horb_props z.1 z.2).2.2 y₀ (hrep_mem z)]; exact (Finset.mem_filter.mp hy).1
      obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hyorb
      exact ⟨σ, hσ⟩
    have haut_y : ∀ (y : _) (hy : y ∈ fibOf z),
        ∃ g : (τOf z).autGroup, ∀ i : Fin (τOf z).v,
          (Classical.choose (hperm_y y hy)) (AugShape.canonEmbed R₀ i) =
            AugShape.canonEmbed R₀ (g.1 i) := fun y hy ↦ by
      set σ := Classical.choose (hperm_y y hy)
      have hσy : stepMapPerm σ y₀ = y := Classical.choose_spec (hperm_y y hy)
      have hRσ : R₀.mapPerm σ = R₀ := by
        rw [← stepComp_mapPerm, hσy]; exact (Finset.mem_filter.mp hy).2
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
    let toAut : {y // y ∈ fibOf z} → (τOf z).autGroup := fun ⟨y, hy⟩ ↦
      Classical.choose (haut_y y hy)
    have hinj : Function.Injective toAut := by
      rintro ⟨y₁, h₁⟩ ⟨y₂, h₂⟩ hEq
      apply Subtype.ext; dsimp only
      set σ₁ := Classical.choose (hperm_y y₁ h₁)
      set σ₂ := Classical.choose (hperm_y y₂ h₂)
      have hg₁ := Classical.choose_spec (haut_y y₁ h₁)
      have hg₂ := Classical.choose_spec (haut_y y₂ h₂)
      have hagree : ∀ v ∈ R₀.V, σ₁ v = σ₂ v := fun v hv ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (AugShape.map_univ_canonEmbed R₀ ▸ hv)
        have h1 := hg₁ i; have h2 := hg₂ i
        change σ₁ (AugShape.canonEmbed R₀ i) = AugShape.canonEmbed R₀ ((toAut ⟨y₁, h₁⟩).1 i) at h1
        change σ₂ (AugShape.canonEmbed R₀ i) = AugShape.canonEmbed R₀ ((toAut ⟨y₂, h₂⟩).1 i) at h2
        rw [h1, h2, hEq]
      have h1_eq : stepMapPerm σ₁ y₀ = y₁ := Classical.choose_spec (hperm_y y₁ h₁)
      have h2_eq : stepMapPerm σ₂ y₀ = y₂ := Classical.choose_spec (hperm_y y₂ h₂)
      have hy₀_ch := (validStepItemsL_props (hS_sub (hrep_valid z))).2.2.2.2.1
      rw [← h1_eq, ← h2_eq]
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · exact augRibbon_mapPerm_congr y₀.1.1 fun v hv ↦
          hagree v (Finset.mem_union_left _ (Finset.mem_union_left _ hv))
      · exact augRibbon_mapPerm_congr y₀.1.2 fun v hv ↦
          hagree v (Finset.mem_union_right _ hv)
      · exact chainItem_mapPerm_congr hy₀_ch fun v hv ↦
          hagree v (Finset.mem_union_left _ (Finset.mem_union_right _ hv))
    have hcard := Fintype.card_le_of_injective toAut hinj
    rwa [Fintype.card_coe] at hcard
  -- 2. Equivariant collapse of the step sum:
  have hcollapse : ∀ ω : NonDiagEdge n → Bool,
      ∑ y ∈ S, W y • (stepComp y).subMatrix d p ω =
        ∑ z ∈ items.attach, wtOf z • (τOf z).subGraphMatrix n d p ω := fun ω ↦ by
    have hdisj : Set.PairwiseDisjoint
        (items : Set (Σ _ : (Finset (AugRibbon n) × Finset (AugRibbon n)) ×
            ((Fin (2 * (j + 1) + 1) → Finset (AugRibbon n)) × Finset (ChainItem n)),
          Finset (StepItem n))) (fun z ↦ z.2) := by
      intro z₁ hz₁ z₂ hz₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      have hOeq : z₁.1 = z₂.1 :=
        ((horb_props z₁ hz₁).2.1 y hy₁).2.symm.trans ((horb_props z₂ hz₂).2.1 y hy₂).2
      have horbEq : z₁.2 = z₂.2 :=
        ((horb_props z₁ hz₁).2.2 y hy₁).symm.trans ((horb_props z₂ hz₂).2.2 y hy₂)
      exact hne (Sigma.ext hOeq (heq_of_eq horbEq))
    have hbiU : S = items.biUnion fun z ↦ z.2 := by
      ext y
      simp only [Finset.mem_biUnion, items, Finset.mem_sigma]
      constructor
      · intro hy
        refine ⟨⟨orbOf y, permOrbOf y⟩, ⟨Finset.mem_image_of_mem _ hy,
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hy, rfl⟩)⟩,
          Finset.mem_image.mpr ⟨1, Finset.mem_univ _, stepMapPerm_one y⟩⟩
      · rintro ⟨z, hz, hyz⟩
        exact ((horb_props z (Finset.mem_sigma.mpr hz)).2.1 y hyz).1
    rw [hbiU, Finset.sum_biUnion hdisj, ← Finset.sum_attach items]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hsum_comp : ∑ y ∈ z.1.2, W y • (stepComp y).subMatrix d p ω =
        ∑ y ∈ z.1.2, W (rep z) • (stepComp y).subMatrix d p ω := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hyorb : y ∈ permOrbOf (rep z) := by
        rw [(horb_props z.1 z.2).2.2 (rep z) (hrep_mem z)]; exact hy
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hyorb
      rw [hW_perm]
    rw [hsum_comp]
    have hmaps : ∀ y ∈ z.1.2, stepComp y ∈ (τOf z).ribbons n := fun y hy ↦ by
      have hyorb : y ∈ permOrbOf (rep z) := by
        rw [(horb_props z.1 z.2).2.2 (rep z) (hrep_mem z)]; exact hy
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hyorb
      rw [stepComp_mapPerm,
        AugShape.ribbons_eq_perm_orbit (τOf z) (AugShape.canonEmbed (stepComp (rep z))),
        AugShape.ofRibbon_embed]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ σ)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib_card : ∀ R ∈ (τOf z).ribbons n,
        (z.1.2.filter fun y ↦ stepComp y = R).card = (fibOf z).card := fun R hR ↦ by
      rw [AugShape.ribbons_eq_perm_orbit (τOf z) (AugShape.canonEmbed (stepComp (rep z))),
        AugShape.ofRibbon_embed] at hR
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hR
      symm
      refine Finset.card_bij (fun y _ ↦ stepMapPerm σ y) ?_ ?_ ?_
      · intro y hy
        obtain ⟨hyorb, hyR⟩ := Finset.mem_filter.mp hy
        refine Finset.mem_filter.mpr ⟨?_, by rw [stepComp_mapPerm, hyR]⟩
        rw [← (horb_props z.1 z.2).2.2 (rep z) (hrep_mem z)] at hyorb ⊢
        obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hyorb
        exact Finset.mem_image.mpr ⟨σ * τ, Finset.mem_univ _, (stepMapPerm_mul σ τ _).symm⟩
      · intro y₁ _ y₂ _ hEq; exact stepMapPerm_injective σ hEq
      · intro w hw
        obtain ⟨hworb, hwR⟩ := Finset.mem_filter.mp hw
        refine ⟨stepMapPerm σ⁻¹ w, Finset.mem_filter.mpr ⟨?_, ?_⟩,
          by simp [stepMapPerm_mul, stepMapPerm_one]⟩
        · rw [← (horb_props z.1 z.2).2.2 (rep z) (hrep_mem z)] at hworb ⊢
          obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hworb
          exact Finset.mem_image.mpr ⟨σ⁻¹ * τ, Finset.mem_univ _, (stepMapPerm_mul σ⁻¹ τ _).symm⟩
        · rw [stepComp_mapPerm, hwR, ← AugRibbon.mapPerm_mul, inv_mul_cancel,
            AugRibbon.mapPerm_one]
    have hsum_R : ∑ R ∈ (τOf z).ribbons n,
          ∑ y ∈ z.1.2.filter (fun y ↦ stepComp y = R), W (rep z) • (stepComp y).subMatrix d p ω =
        ((fibOf z).card : ℝ) • (W (rep z) • ∑ R ∈ (τOf z).ribbons n, R.subMatrix d p ω) := by
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun R hR ↦ ?_
      have hcong : ∀ y ∈ z.1.2.filter (fun y ↦ stepComp y = R),
          W (rep z) • (stepComp y).subMatrix d p ω = W (rep z) • R.subMatrix d p ω :=
        fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2]
      rw [Finset.sum_congr rfl hcong, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
        hfib_card R hR]
    rw [hsum_R, (τOf z).subGraphMatrix_eq_card_aut_smul_sum_ribbons n d p ω, smul_smul, smul_smul]
    have haut_pos : (0 : ℝ) < (Fintype.card (τOf z).autGroup : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨(1 : (τOf z).autGroup)⟩
    congr 1; dsimp only [wtOf]; exact (div_mul_cancel₀ _ haut_pos.ne').symm
  -- 3. Bound `(permOrbs O).card ≤ (d!)^2` for every `O ∈ factorOrbs`:
  have hpermOrbs_card : ∀ O ∈ factorOrbs, (permOrbs O).card ≤ d.factorial ^ 2 := by
    intro O hO
    obtain ⟨y_ref, hy_ref, hO_eq⟩ := Finset.mem_image.mp hO
    have hO1_ne : O.1.1.Nonempty :=
      ⟨y_ref.1.1, by rw [← hO_eq]; exact AugShape.mem_ofRibbon_ribbons _⟩
    have hO2_ne : O.1.2.Nonempty :=
      ⟨y_ref.1.2, by rw [← hO_eq]; exact AugShape.mem_ofRibbon_ribbons _⟩
    let αL := AugShape.ofRibbon (AugShape.orbitRep O.1.1 hO1_ne)
    let αL' := AugShape.ofRibbon (AugShape.orbitRep O.1.2 hO2_ne)
    have hribbons_eq : αL.ribbons n = O.1.1 ∧ αL'.ribbons n = O.1.2 := by
      have h1 : ∀ (R : AugRibbon n) (T : Finset (AugRibbon n)) (hT : T.Nonempty),
          T = (AugShape.ofRibbon R).ribbons n →
          (AugShape.ofRibbon (AugShape.orbitRep T hT)).ribbons n = T := fun R T hT hEq ↦ by
        have hm : AugShape.orbitRep T hT ∈ (AugShape.ofRibbon R).ribbons n :=
          hEq ▸ AugShape.orbitRep_mem hT
        rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon R) (AugShape.canonEmbed R),
          AugShape.ofRibbon_embed] at hm
        obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hm
        exact ((AugShape.ofRibbon_ribbons_eq_iff R _).mpr ⟨σ, hσ⟩).symm.trans hEq.symm
      exact ⟨h1 y_ref.1.1 O.1.1 hO1_ne (congrArg (fun z ↦ z.1.1) hO_eq).symm,
        h1 y_ref.1.2 O.1.2 hO2_ne (congrArg (fun z ↦ z.1.2) hO_eq).symm⟩
    set x_ref := y_ref.2
    set R_ref := augChainOfSk x_ref.1.1 x_ref.2
    have hx_ref_ch : x_ref ∈ validChainItems n d D_V (D_V ^ 2) (j + 1) :=
      (validStepItemsL_props (hS_sub hy_ref)).2.2.2.2.1
    have hcard_bd : αL.V.card = R_ref.A.card ∧ R_ref.B.card = αL'.V.card ∧
        αL.V.card ≤ d ∧ αL'.V.card ≤ d := by
      have h1 : y_ref.1.1 ∈ αL.ribbons n :=
        hribbons_eq.1.symm ▸ hO_eq ▸ AugShape.mem_ofRibbon_ribbons _
      have h2 : y_ref.1.2 ∈ αL'.ribbons n :=
        hribbons_eq.2.symm ▸ hO_eq ▸ AugShape.mem_ofRibbon_ribbons _
      obtain ⟨φL, _, hφL⟩ := Finset.mem_image.mp h1
      obtain ⟨φL', _, hφL'⟩ := Finset.mem_image.mp h2
      have hpr := validStepItemsL_props (hS_sub hy_ref)
      have hpc := hpr.2.2.2.2.2.2.1
      obtain ⟨L₀, hL₀, hLeq⟩ := Finset.mem_image.mp hpr.1
      obtain ⟨L'₀, hL'₀, hL'eq⟩ := Finset.mem_image.mp hpr.2.2.1
      have hB1 : αL.V.card = R_ref.A.card := by
        have := congrArg Finset.card hpc.1
        rw [← hφL] at this; simpa using this
      have hB2 : R_ref.B.card = αL'.V.card := by
        have := congrArg Finset.card hpc.2.1
        rw [← hφL'] at this; simpa using this
      have h1d : y_ref.1.1.B.card ≤ d := hLeq ▸ (mem_properRibbonsLe.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hL₀).1).1).2.2.1
      have h2d : y_ref.1.2.B.card ≤ d := hL'eq ▸ (mem_properRibbonsLe.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hL'₀).1).1).2.2.1
      rw [← hφL] at h1d; rw [← hφL'] at h2d
      simp only [AugShape.embed_B,
        Finset.card_map] at h1d h2d
      exact ⟨hB1, hB2, h1d, h2d⟩
    -- Every `orb ∈ permOrbs O` has a representative `y ∈ orb` with `y.2 = x_ref`!
    have hrep_emb : ∀ orb : {orb // orb ∈ permOrbs O},
        ∃ y ∈ orb.1, y ∈ S ∧ y.2 = x_ref ∧
          ∃ (φL : Fin αL.v ↪ Fin n) (φL' : Fin αL'.v ↪ Fin n),
            αL.embed φL = y.1.1 ∧ αL'.embed φL' = y.1.2 := fun orb ↦ by
      have hz : (⟨O, orb.1⟩ : Σ O, Finset _) ∈ items := Finset.mem_sigma.mpr ⟨hO, orb.2⟩
      obtain ⟨y₀, hy₀⟩ := (horb_props ⟨O, orb.1⟩ hz).1
      obtain ⟨hy₀S, hy₀O⟩ := (horb_props ⟨O, orb.1⟩ hz).2.1 y₀ hy₀
      have hch_eq : chOrbOf y₀.2 = chOrbOf x_ref :=
        (congrArg (fun z ↦ z.2.2) hy₀O).trans (congrArg (fun z ↦ z.2.2) hO_eq).symm
      have hx_in : x_ref ∈ chOrbOf y₀.2 :=
        hch_eq ▸ Finset.mem_image.mpr ⟨1, Finset.mem_univ _, ChainItem.mapPerm_one x_ref⟩
      obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hx_in
      set y := stepMapPerm σ y₀
      have hy_orb : y ∈ orb.1 := by
        change y ∈ (⟨O, orb.1⟩ : Σ _ : _, Finset (StepItem n)).2
        rw [← (horb_props ⟨O, orb.1⟩ hz).2.2 y₀ hy₀]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ σ)
      have hyS : y ∈ S := (hS_perm σ y₀).mpr hy₀S
      have hyO : orbOf y = O := (horbOf_perm σ y₀).trans hy₀O
      have h1 : y.1.1 ∈ αL.ribbons n :=
        hribbons_eq.1.symm ▸ (congrArg (fun z ↦ z.1.1) hyO) ▸ AugShape.mem_ofRibbon_ribbons _
      have h2 : y.1.2 ∈ αL'.ribbons n :=
        hribbons_eq.2.symm ▸ (congrArg (fun z ↦ z.1.2) hyO) ▸ AugShape.mem_ofRibbon_ribbons _
      obtain ⟨φL, _, hφL⟩ := Finset.mem_image.mp h1
      obtain ⟨φL', _, hφL'⟩ := Finset.mem_image.mp h2
      exact ⟨y, hy_orb, hyS, hσ, φL, φL', hφL, hφL'⟩
    let glueOf : {orb // orb ∈ permOrbs O} → (↥αL.V ≃ ↥R_ref.A) × (↥R_ref.B ≃ ↥αL'.V) :=
      fun orb ↦
      let y := Classical.choose (hrep_emb orb)
      let hspec := Classical.choose_spec (hrep_emb orb)
      let φL := Classical.choose hspec.2.2.2
      let φL' := Classical.choose (Classical.choose_spec hspec.2.2.2)
      let hφ := Classical.choose_spec (Classical.choose_spec hspec.2.2.2)
      let hpc := (validStepItemsL_props (hS_sub hspec.2.1)).2.2.2.2.2.2.1
      have h1 : αL.V.map φL = R_ref.A :=
        (congrArg AugRibbon.B hφ.1).trans
          ((hpc.1 : y.1.1.B = _).trans
            (congrArg (fun x : ChainItem n ↦ (augChainOfSk x.1.1 x.2).A) hspec.2.2.1))
      have h2 : R_ref.B = αL'.V.map φL' :=
        (congrArg (fun x : ChainItem n ↦ (augChainOfSk x.1.1 x.2).B) hspec.2.2.1.symm).trans
          ((hpc.2.1 : _ = y.1.2.B).trans (congrArg AugRibbon.B hφ.2).symm)
      let e1 : ↥αL.V ≃ ↥R_ref.A :=
        Equiv.ofBijective (fun a : ↥αL.V ↦ (⟨φL a.1, h1 ▸ Finset.mem_map_of_mem φL a.2⟩ : ↥R_ref.A))
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun _ _ h ↦ Subtype.ext (φL.injective (congrArg Subtype.val h)), by
              rw [Fintype.card_coe, Fintype.card_coe, hcard_bd.1]⟩)
      let e2 : ↥R_ref.B ≃ ↥αL'.V :=
        (Equiv.ofBijective (fun b : ↥αL'.V ↦
            (⟨φL' b.1, h2.symm ▸ Finset.mem_map_of_mem φL' b.2⟩ : ↥R_ref.B))
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun _ _ h ↦ Subtype.ext (φL'.injective (congrArg Subtype.val h)), by
              rw [Fintype.card_coe, Fintype.card_coe, hcard_bd.2.1]⟩)).symm
      (e1, e2)
    have hglue_inj : Function.Injective glueOf := by
      intro o₁ o₂ hEq
      have hspec₁ := Classical.choose_spec (hrep_emb o₁)
      have hspec₂ := Classical.choose_spec (hrep_emb o₂)
      set y₁ := Classical.choose (hrep_emb o₁)
      set y₂ := Classical.choose (hrep_emb o₂)
      set φL₁ := Classical.choose hspec₁.2.2.2
      set φL'₁ := Classical.choose (Classical.choose_spec hspec₁.2.2.2)
      set φL₂ := Classical.choose hspec₂.2.2.2
      set φL'₂ := Classical.choose (Classical.choose_spec hspec₂.2.2.2)
      have hφ₁ := Classical.choose_spec (Classical.choose_spec hspec₁.2.2.2)
      have hφ₂ := Classical.choose_spec (Classical.choose_spec hspec₂.2.2.2)
      have he1 : ∀ a : ↥αL.V, φL₁ a.1 = φL₂ a.1 := fun a ↦ by
        have h := congrArg (fun p ↦ (p.1 a).1) hEq; exact h
      have he2 : ∀ b : ↥αL'.V, φL'₁ b.1 = φL'₂ b.1 := fun b ↦ by
        have h := congrArg (fun p ↦ (p.2.symm b).1) hEq; exact h
      have hpc₁ := (validStepItemsL_props (hS_sub hspec₁.2.1)).2.2.2.2.2.2.1
      have hpc₂ := (validStepItemsL_props (hS_sub hspec₂.2.1)).2.2.2.2.2.2.1
      have hR₁ : augChainOfSk y₁.2.1.1 y₁.2.2 = R_ref := by rw [hspec₁.2.2.1]
      have hR₂ : augChainOfSk y₂.2.1.1 y₂.2.2 = R_ref := by rw [hspec₂.2.2.1]
      rw [hR₁] at hpc₁; rw [hR₂] at hpc₂
      have hc₁ := (properlyComposable_triple_iff y₁.1.1.toRibbon R_ref.toRibbon y₁.1.2.toRibbon
        hpc₁.1 hpc₁.2.1).mpr hpc₁.2.2
      have hc₂ := (properlyComposable_triple_iff y₂.1.1.toRibbon R_ref.toRibbon y₂.1.2.toRibbon
        hpc₂.1 hpc₂.2.1).mpr hpc₂.2.2
      have hpc1_1 : y₁.1.1.B = R_ref.A := hpc₁.1
      have hpc1_2 : R_ref.B = y₁.1.2.B := hpc₁.2.1
      have hpc2_1 : y₂.1.1.B = R_ref.A := hpc₂.1
      have hpc2_2 : R_ref.B = y₂.1.2.B := hpc₂.2.1
      have hc1_1 : y₁.1.1.V ∩ R_ref.V = y₁.1.1.B := hc₁.1.2
      have hc1_2 : (y₁.1.1.V ∪ R_ref.V) ∩ y₁.1.2.V = y₁.1.2.B := by
        simpa using hc₁.2.2.trans hpc₁.2.1
      have hc2_1 : y₂.1.1.V ∩ R_ref.V = y₂.1.1.B := hc₂.1.2
      have hc2_2 : (y₂.1.1.V ∪ R_ref.V) ∩ y₂.1.2.V = y₂.1.2.B := by
        simpa using hc₂.2.2.trans hpc₂.2.1
      have hV_L1 : y₁.1.1.V = Finset.univ.map φL₁ := by rw [← hφ₁.1]; rfl
      have hV_L2 : y₂.1.1.V = Finset.univ.map φL₂ := by rw [← hφ₂.1]; rfl
      have hV_L'1 : y₁.1.2.V = Finset.univ.map φL'₁ := by rw [← hφ₁.2]; rfl
      have hV_L'2 : y₂.1.2.V = Finset.univ.map φL'₂ := by rw [← hφ₂.2]; rfl
      have hB_L1 : y₁.1.1.B = αL.V.map φL₁ := by rw [← hφ₁.1]; rfl
      have hB_L'1 : y₁.1.2.B = αL'.V.map φL'₁ := by rw [← hφ₁.2]; rfl
      have hB_L2 : y₂.1.1.B = αL.V.map φL₂ := by rw [← hφ₂.1]; rfl
      have hB_L'2 : y₂.1.2.B = αL'.V.map φL'₂ := by rw [← hφ₂.2]; rfl
      -- Piecewise map on `(stepComp y₁).V = y₁.1.1.V ∪ R_ref.V ∪ y₁.1.2.V`:
      let S₁ : Finset (Fin n) := y₁.1.1.V ∪ R_ref.V ∪ y₁.1.2.V
      let S₂ : Finset (Fin n) := y₂.1.1.V ∪ R_ref.V ∪ y₂.1.2.V
      let fwd : Fin n → Fin n := fun v ↦
        if h : v ∈ R_ref.V then v
        else if hL : v ∈ y₁.1.1.V then
          φL₂ (Classical.choose (Finset.mem_map.mp (hV_L1 ▸ hL)))
        else if hL' : v ∈ y₁.1.2.V then
          φL'₂ (Classical.choose (Finset.mem_map.mp (hV_L'1 ▸ hL')))
        else v
      have hfwd_R : ∀ v ∈ R_ref.V, fwd v = v := fun v hv ↦ by simp [fwd, hv]
      have hfwd_L : ∀ i : Fin αL.v, fwd (φL₁ i) = φL₂ i := fun i ↦ by
        have hmem : φL₁ i ∈ y₁.1.1.V := hV_L1 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ i)
        by_cases hR : φL₁ i ∈ R_ref.V
        · have hB : φL₁ i ∈ y₁.1.1.B := hc1_1 ▸ Finset.mem_inter.mpr ⟨hmem, hR⟩
          obtain ⟨a, ha, hEq'⟩ := Finset.mem_map.mp (hB_L1 ▸ hB)
          have hia : a = i := φL₁.injective hEq'
          subst hia; rw [hfwd_R _ hR, he1 ⟨a, ha⟩]
        · simp only [fwd, dite_eq_right hR, dite_eq_left hmem]
          congr 1
          exact φL₁.injective (Classical.choose_spec (Finset.mem_map.mp (hV_L1 ▸ hmem))).2
      have hfwd_L' : ∀ i : Fin αL'.v, fwd (φL'₁ i) = φL'₂ i := fun i ↦ by
        have hmem : φL'₁ i ∈ y₁.1.2.V := hV_L'1 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ i)
        by_cases hR : φL'₁ i ∈ R_ref.V
        · have hB : φL'₁ i ∈ y₁.1.2.B :=
            hc1_2 ▸ Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hR, hmem⟩
          obtain ⟨b, hb, hEq'⟩ := Finset.mem_map.mp (hB_L'1 ▸ hB)
          have hib : b = i := φL'₁.injective hEq'
          subst hib; rw [hfwd_R _ hR, he2 ⟨b, hb⟩]
        · have hnotL : φL'₁ i ∉ y₁.1.1.V := fun hL ↦ by
            have hB : φL'₁ i ∈ y₁.1.2.B :=
              hc1_2 ▸ Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hL, hmem⟩
            exact hR (R_ref.hB (hpc1_2.symm ▸ hB))
          simp only [fwd, dite_eq_right hR, dite_eq_right hnotL, dite_eq_left hmem]
          congr 1
          exact φL'₁.injective (Classical.choose_spec (Finset.mem_map.mp (hV_L'1 ▸ hmem))).2
      have hfwd_mem : ∀ v ∈ S₁, fwd v ∈ S₂ := fun v hv ↦ by
        rcases Finset.mem_union.mp hv with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (hV_L1 ▸ h1)
            rw [hfwd_L i]
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (hV_L2 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ i)))
          · rw [hfwd_R v h2]; exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
        · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (hV_L'1 ▸ h3)
          rw [hfwd_L' i]
          exact Finset.mem_union_right _ (hV_L'2 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ i))
      -- Symmetric backward map to prove `fwd` is bijective `↥S₁ ≃ ↥S₂`!
      have hfwd_inj : Set.InjOn fwd (S₁ : Set (Fin n)) := by
        intro v₁ hv₁ v₂ hv₂ hEq'
        have hdisj_L2 : ∀ i : Fin αL.v, φL₁ i ∉ R_ref.V → φL₂ i ∉ R_ref.V ∧ φL₂ i ∉ y₂.1.2.V := by
          intro i hnotR
          have hmem2 : φL₂ i ∈ y₂.1.1.V := hV_L2 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ i)
          have hnotB : i ∉ αL.V := fun ha ↦
            hnotR (R_ref.hA (hpc1_1 ▸ hB_L1 ▸ Finset.mem_map_of_mem φL₁ ha))
          have hnotR2 : φL₂ i ∉ R_ref.V := fun hR2 ↦ by
            have hB2 : φL₂ i ∈ y₂.1.1.B := hc2_1 ▸ Finset.mem_inter.mpr ⟨hmem2, hR2⟩
            obtain ⟨a, ha, hEq''⟩ := Finset.mem_map.mp (hB_L2 ▸ hB2)
            exact hnotB (φL₂.injective hEq'' ▸ ha)
          refine ⟨hnotR2, fun hL'2 ↦ ?_⟩
          have hB2 : φL₂ i ∈ y₂.1.2.B :=
            hc2_2 ▸ Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hmem2, hL'2⟩
          exact hnotR2 (R_ref.hB (hpc2_2.symm ▸ hB2))
        have hdisj_L'2 : ∀ i : Fin αL'.v, φL'₁ i ∉ R_ref.V →
            φL'₂ i ∉ R_ref.V ∧ φL'₂ i ∉ y₂.1.1.V := by
          intro i hnotR
          have hmem2 : φL'₂ i ∈ y₂.1.2.V := hV_L'2 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ i)
          have hnotB : i ∉ αL'.V := fun hb ↦
            hnotR (R_ref.hB (hpc1_2.symm ▸ hB_L'1 ▸ Finset.mem_map_of_mem φL'₁ hb))
          have hnotR2 : φL'₂ i ∉ R_ref.V := fun hR2 ↦ by
            have hB2 : φL'₂ i ∈ y₂.1.2.B :=
              hc2_2 ▸ Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hR2, hmem2⟩
            obtain ⟨b, hb, hEq''⟩ := Finset.mem_map.mp (hB_L'2 ▸ hB2)
            exact hnotB (φL'₂.injective hEq'' ▸ hb)
          refine ⟨hnotR2, fun hL2 ↦ ?_⟩
          have hB2 : φL'₂ i ∈ y₂.1.2.B :=
            hc2_2 ▸ Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hL2, hmem2⟩
          exact hnotR2 (R_ref.hB (hpc2_2.symm ▸ hB2))
        by_cases h1R : v₁ ∈ R_ref.V <;> by_cases h2R : v₂ ∈ R_ref.V
        · rw [hfwd_R v₁ h1R, hfwd_R v₂ h2R] at hEq'; exact hEq'
        · rcases Finset.mem_union.mp hv₂ with h2_12 | h2_3
          · have h2L : v₂ ∈ y₁.1.1.V := (Finset.mem_union.mp h2_12).resolve_right h2R
            obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (hV_L1 ▸ h2L)
            rw [hfwd_R v₁ h1R, hfwd_L i] at hEq'
            exact ((hdisj_L2 i h2R).1 (hEq' ▸ h1R)).elim
          · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (hV_L'1 ▸ h2_3)
            rw [hfwd_R v₁ h1R, hfwd_L' i] at hEq'
            exact ((hdisj_L'2 i h2R).1 (hEq' ▸ h1R)).elim
        · rcases Finset.mem_union.mp hv₁ with h1_12 | h1_3
          · have h1L : v₁ ∈ y₁.1.1.V := (Finset.mem_union.mp h1_12).resolve_right h1R
            obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (hV_L1 ▸ h1L)
            rw [hfwd_L i, hfwd_R v₂ h2R] at hEq'
            exact ((hdisj_L2 i h1R).1 (hEq'.symm ▸ h2R)).elim
          · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (hV_L'1 ▸ h1_3)
            rw [hfwd_L' i, hfwd_R v₂ h2R] at hEq'
            exact ((hdisj_L'2 i h1R).1 (hEq'.symm ▸ h2R)).elim
        · rcases Finset.mem_union.mp hv₁ with h1_12 | h1_3 <;>
            rcases Finset.mem_union.mp hv₂ with h2_12 | h2_3
          · have h1L := (Finset.mem_union.mp h1_12).resolve_right h1R
            have h2L := (Finset.mem_union.mp h2_12).resolve_right h2R
            obtain ⟨i₁, _, rfl⟩ := Finset.mem_map.mp (hV_L1 ▸ h1L)
            obtain ⟨i₂, _, rfl⟩ := Finset.mem_map.mp (hV_L1 ▸ h2L)
            rw [hfwd_L i₁, hfwd_L i₂] at hEq'; rw [φL₂.injective hEq']
          · have h1L := (Finset.mem_union.mp h1_12).resolve_right h1R
            obtain ⟨i₁, _, rfl⟩ := Finset.mem_map.mp (hV_L1 ▸ h1L)
            obtain ⟨i₂, _, rfl⟩ := Finset.mem_map.mp (hV_L'1 ▸ h2_3)
            rw [hfwd_L i₁, hfwd_L' i₂] at hEq'
            have hm : φL'₂ i₂ ∈ y₂.1.2.V :=
              hV_L'2 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _)
            exact ((hdisj_L2 i₁ h1R).2 (hEq' ▸ hm)).elim
          · have h2L := (Finset.mem_union.mp h2_12).resolve_right h2R
            obtain ⟨i₁, _, rfl⟩ := Finset.mem_map.mp (hV_L'1 ▸ h1_3)
            obtain ⟨i₂, _, rfl⟩ := Finset.mem_map.mp (hV_L1 ▸ h2L)
            rw [hfwd_L' i₁, hfwd_L i₂] at hEq'
            have hm : φL₂ i₂ ∈ y₂.1.1.V :=
              hV_L2 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _)
            exact ((hdisj_L'2 i₁ h1R).2 (hEq' ▸ hm)).elim
          · obtain ⟨i₁, _, rfl⟩ := Finset.mem_map.mp (hV_L'1 ▸ h1_3)
            obtain ⟨i₂, _, rfl⟩ := Finset.mem_map.mp (hV_L'1 ▸ h2_3)
            rw [hfwd_L' i₁, hfwd_L' i₂] at hEq'; rw [φL'₂.injective hEq']
      have hS_card : S₁.card = S₂.card := by
        have hc1a : (y₁.1.1.V ∪ R_ref.V).card + y₁.1.1.B.card = y₁.1.1.V.card + R_ref.V.card := by
          rw [← hc1_1]; exact Finset.card_union_add_card_inter _ _
        have hc1b : S₁.card + y₁.1.2.B.card = (y₁.1.1.V ∪ R_ref.V).card + y₁.1.2.V.card := by
          rw [← hc1_2]; exact Finset.card_union_add_card_inter _ _
        have hc2a : (y₂.1.1.V ∪ R_ref.V).card + y₂.1.1.B.card = y₂.1.1.V.card + R_ref.V.card := by
          rw [← hc2_1]; exact Finset.card_union_add_card_inter _ _
        have hc2b : S₂.card + y₂.1.2.B.card = (y₂.1.1.V ∪ R_ref.V).card + y₂.1.2.V.card := by
          rw [← hc2_2]; exact Finset.card_union_add_card_inter _ _
        have hV1 : y₁.1.1.V.card = y₂.1.1.V.card := by
          rw [hV_L1, hV_L2, Finset.card_map, Finset.card_map]
        have hV2 : y₁.1.2.V.card = y₂.1.2.V.card := by
          rw [hV_L'1, hV_L'2, Finset.card_map, Finset.card_map]
        have hB1 : y₁.1.1.B.card = y₂.1.1.B.card := by
          rw [hB_L1, hB_L2, Finset.card_map, Finset.card_map]
        have hB2 : y₁.1.2.B.card = y₂.1.2.B.card := by
          rw [hB_L'1, hB_L'2, Finset.card_map, Finset.card_map]
        omega
      let eS : ↥S₁ ≃ ↥S₂ := Equiv.ofBijective
        (fun x : ↥S₁ ↦ ⟨fwd x.1, hfwd_mem x.1 x.2⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun a b h ↦ Subtype.ext (hfwd_inj a.2 b.2 (congrArg Subtype.val h)), by
            rw [Fintype.card_coe, Fintype.card_coe, hS_card]⟩)
      obtain ⟨σ, hσ⟩ := exists_perm_extending_finset_equiv eS
      have hσ_step : stepMapPerm σ y₁ = y₂ := by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · change y₁.1.1.mapPerm σ = y₂.1.1
          rw [← hφ₁.1, ← hφ₂.1, AugShape.embed_mapPerm]
          congr 1; apply Function.Embedding.ext; intro i
          have hm : φL₁ i ∈ S₁ := Finset.mem_union_left _ (Finset.mem_union_left _
            (hV_L1 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ i)))
          change σ (φL₁ i) = φL₂ i
          rw [hσ (φL₁ i) hm]; exact hfwd_L i
        · change y₁.1.2.mapPerm σ = y₂.1.2
          rw [← hφ₁.2, ← hφ₂.2, AugShape.embed_mapPerm]
          congr 1; apply Function.Embedding.ext; intro i
          have hm : φL'₁ i ∈ S₁ := Finset.mem_union_right _
            (hV_L'1 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ i))
          change σ (φL'₁ i) = φL'₂ i
          rw [hσ (φL'₁ i) hm]; exact hfwd_L' i
        · change y₁.2.mapPerm σ = y₂.2
          rw [hspec₁.2.2.1, hspec₂.2.2.1]
          have h1 := chainItem_mapPerm_congr hx_ref_ch (σ₁ := σ) (σ₂ := 1) fun v hv ↦ by
            have hm : v ∈ S₁ := Finset.mem_union_left _ (Finset.mem_union_right _ hv)
            rw [hσ v hm]; exact hfwd_R v hv
          exact h1.trans (ChainItem.mapPerm_one x_ref)
      apply Subtype.ext
      have hz₁ : (⟨O, o₁.1⟩ : Σ O, Finset _) ∈ items := Finset.mem_sigma.mpr ⟨hO, o₁.2⟩
      have hz₂ : (⟨O, o₂.1⟩ : Σ O, Finset _) ∈ items := Finset.mem_sigma.mpr ⟨hO, o₂.2⟩
      have hy₂_in : y₂ ∈ o₁.1 := by
        change y₂ ∈ (⟨O, o₁.1⟩ : Σ _ : _, Finset (StepItem n)).2
        rw [← (horb_props ⟨O, o₁.1⟩ hz₁).2.2 y₁ hspec₁.1]
        exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, hσ_step⟩
      exact ((horb_props ⟨O, o₁.1⟩ hz₁).2.2 y₂ hy₂_in).symm.trans
        ((horb_props ⟨O, o₂.1⟩ hz₂).2.2 y₂ hspec₂.1)
    have hcard := Fintype.card_le_of_injective glueOf hglue_inj
    rw [Fintype.card_coe, Fintype.card_prod] at hcard
    have hc1 : Fintype.card (↥αL.V ≃ ↥R_ref.A) = αL.V.card.factorial := by
      have h := Fintype.card_congr (Equiv.equivCongr (Equiv.refl ↥αL.V)
        (Finset.equivOfCardEq hcard_bd.1.symm))
      rw [h, Fintype.card_perm, Fintype.card_coe]
    have hc2 : Fintype.card (↥R_ref.B ≃ ↥αL'.V) = αL'.V.card.factorial := by
      have h := Fintype.card_congr (Equiv.equivCongr (Finset.equivOfCardEq hcard_bd.2.1)
        (Equiv.refl ↥αL'.V))
      rw [h, Fintype.card_perm, Fintype.card_coe]
    rw [hc1, hc2] at hcard
    calc (permOrbs O).card ≤ αL.V.card.factorial * αL'.V.card.factorial := hcard
      _ ≤ d.factorial * d.factorial :=
          Nat.mul_le_mul (Nat.factorial_le hcard_bd.2.2.1) (Nat.factorial_le hcard_bd.2.2.2)
      _ = d.factorial ^ 2 := by ring
  -- 4. Frobenius triangle inequality & budget sum `≤ 1`!
  have hwt_le : ∀ z : {z // z ∈ items}, |wtOf z| ≤ |W (rep z)| := fun z ↦ by
    have haut_pos : (0 : ℝ) < (Fintype.card (τOf z).autGroup : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨(1 : (τOf z).autGroup)⟩
    have hle : ((fibOf z).card : ℝ) ≤ (Fintype.card (τOf z).autGroup : ℝ) := by
      exact_mod_cast hfib_le_aut z
    dsimp only [wtOf]
    rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos haut_pos,
      div_le_iff₀ haut_pos, mul_comm |W (rep z)|]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  have htri : Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
        Matrix.trace ((∑ y ∈ S, W y • (stepComp y).subMatrix d p ω) *
          (∑ y ∈ S, W y • (stepComp y).subMatrix d p ω)ᵀ)) ≤
      ∑ z ∈ items.attach,
        |W (rep z)| * Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
          Matrix.trace ((τOf z).subGraphMatrix n d p ω * ((τOf z).subGraphMatrix n d p ω)ᵀ)) := by
    have heq : (fun ω ↦ Matrix.trace ((∑ y ∈ S, W y • (stepComp y).subMatrix d p ω) *
          (∑ y ∈ S, W y • (stepComp y).subMatrix d p ω)ᵀ)) =
        (fun ω ↦ Matrix.trace ((∑ z ∈ items.attach, wtOf z • (τOf z).subGraphMatrix n d p ω) *
          (∑ z ∈ items.attach, wtOf z • (τOf z).subGraphMatrix n d p ω)ᵀ)) := by
      funext ω; rw [hcollapse ω]
    rw [heq]
    have hft : Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
          Matrix.trace ((∑ z ∈ items.attach, wtOf z • (τOf z).subGraphMatrix n d p ω) *
            (∑ z ∈ items.attach, wtOf z • (τOf z).subGraphMatrix n d p ω)ᵀ)) ≤
        ∑ z ∈ items.attach, Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
          Matrix.trace ((wtOf z • (τOf z).subGraphMatrix n d p ω) *
            (wtOf z • (τOf z).subGraphMatrix n d p ω)ᵀ)) := by
      refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _, ?_⟩
      exact frobenius_trick_second_part (Ω := NonDiagEdge n → Bool)
        (w := fun ω ↦ Cslib.BitString.bernoulliWeight p ω)
        (fun ω ↦ by
          unfold Cslib.BitString.bernoulliWeight
          exact Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith)
        items.attach (fun z ω ↦ wtOf z • (τOf z).subGraphMatrix n d p ω)
    refine hft.trans (Finset.sum_le_sum fun z _ ↦ ?_)
    have hsc : (fun ω ↦ Matrix.trace ((wtOf z • (τOf z).subGraphMatrix n d p ω) *
          (wtOf z • (τOf z).subGraphMatrix n d p ω)ᵀ)) =
        (fun ω ↦ (wtOf z) ^ 2 *
          Matrix.trace ((τOf z).subGraphMatrix n d p ω * ((τOf z).subGraphMatrix n d p ω)ᵀ)) := by
      funext ω
      simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul]; ring
    rw [hsc, Cslib.BitString.bernoulliAverage_const_mul, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq_eq_abs]
    exact mul_le_mul_of_nonneg_right (hwt_le z) (Real.sqrt_nonneg _)
  -- Collect inverse denominators into `∑_{O_L} 1/c * ∑_{O_L'} 1/c * ∑_{O_in, orb_in} 1/patDenomCF`:
  let leftOrbs := S.image fun y ↦ (AugShape.ofRibbon y.1.1).ribbons n
  let left'Orbs := S.image fun y ↦ (AugShape.ofRibbon y.1.2).ribbons n
  let leftShape : Finset (AugRibbon n) → AugShape := fun T ↦
    if h : T.Nonempty then AugShape.ofRibbon (AugShape.orbitRep T h) else ⟨0, 0, ∅, ∅, ∅, 0⟩
  have hleft_sum : ∀ (Lset : Finset (Finset (AugRibbon n))),
      (∀ T ∈ Lset, ∃ U ∈ augLeftSet n d D_V, T = (AugShape.ofRibbon U).ribbons n) →
      ∑ T ∈ Lset, (cFunction d D_V C_cf 10 (leftShape T))⁻¹ ≤ 3 * (d : ℝ) := by
    intro Lset hLset
    have hprops : ∀ T ∈ Lset, (leftShape T).ribbons n = T ∧
        (leftShape T).IsPermissibleShape d ∧ (leftShape T).nonABVerts.card ≤ D_V := fun T hT ↦ by
      obtain ⟨U, hUm, hTeq⟩ := hLset T hT
      have hne : T.Nonempty := ⟨U, hTeq ▸ AugShape.mem_ofRibbon_ribbons U⟩
      have hls : leftShape T = AugShape.ofRibbon (AugShape.orbitRep T hne) := by
        simp only [leftShape, dite_eq_left hne]
      rw [hls]
      have hm : AugShape.orbitRep T hne ∈ (AugShape.ofRibbon U).ribbons n :=
        hTeq ▸ AugShape.orbitRep_mem hne
      rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon U) (AugShape.canonEmbed U),
        AugShape.ofRibbon_embed] at hm
      obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hm
      have hU' : AugShape.orbitRep T hne ∈ augLeftSet n d D_V :=
        hσ ▸ (mem_augLeftSet_mapPerm σ U).mpr hUm
      obtain ⟨L₀, hL₀, hL₀eq⟩ := Finset.mem_image.mp hU'
      have hrib : (AugShape.ofRibbon (AugShape.orbitRep T hne)).ribbons n = T :=
        ((AugShape.ofRibbon_ribbons_eq_iff U _).mpr ⟨σ, hσ⟩).symm.trans hTeq.symm
      have hperm : (AugShape.ofRibbon (AugShape.orbitRep T hne)).IsPermissibleShape d :=
        hL₀eq ▸ ofRibbon_isPermissibleShape_of_left hL₀
      have hv : (AugShape.ofRibbon (AugShape.orbitRep T hne)).nonABVerts.card ≤ D_V := by
        rw [ofRibbon_nonABVerts_card]
        exact (Finset.card_le_card Finset.sdiff_subset).trans (augLeftSet_valid hU').2.1
      exact ⟨hrib, hperm, hv⟩
    have hinj : Set.InjOn leftShape (Lset : Set (Finset (AugRibbon n))) :=
      fun T₁ h₁ T₂ h₂ hEq ↦ by rw [← (hprops T₁ h₁).1, ← (hprops T₂ h₂).1, hEq]
    rw [← Finset.sum_image (f := fun α ↦ (cFunction d D_V C_cf 10 α)⁻¹) hinj]
    refine sum_inv_cFunction_with_trivial_le hd hDV (by omega) (Lset.image leftShape) ?_ ?_ ?_
    · intro α hα; obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hα; exact (hprops T hT).2.1
    · intro α hα β hβ hiso
      obtain ⟨T₁, h₁, rfl⟩ := Finset.mem_image.mp hα
      obtain ⟨T₂, h₂, rfl⟩ := Finset.mem_image.mp hβ
      have hEq : T₁ = T₂ := by
        rw [← (hprops T₁ h₁).1, ← (hprops T₂ h₂).1]; exact ribbons_eq_of_isIso hiso
      rw [hEq]
    · intro α hα; obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hα; exact (hprops T hT).2.2
  have hden_term : ∀ z : {z // z ∈ items},
      |W (rep z)| * Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
        Matrix.trace ((τOf z).subGraphMatrix n d p ω * ((τOf z).subGraphMatrix n d p ω)ᵀ)) ≤
      ((3 * (d : ℝ)) ^ 2 * ((d.factorial : ℝ) ^ 2) *
        cFunction d D_V C_cf 10 (leftShape z.1.1.1.1) *
        cFunction d D_V C_cf 10 (leftShape z.1.1.1.2) *
        (if h : ∃ (O_in : {O // O ∈ chainFactorOrbits n d D_V (D_V ^ 2) (j + 1)})
            (orb_in : {orb // orb ∈ chainPermOrbits O_in}),
            O_in.1 = z.1.1.2.1 ∧ orb_in.1 = z.1.1.2.2
          then patDenomCF C_cf (Classical.choose h) (Classical.choose (Classical.choose_spec h))
          else 1))⁻¹ * B := by
    intro z
    have hyS := hrep_valid z
    have hyO := ((horb_props z.1 z.2).2.1 (rep z) (hrep_mem z)).2
    obtain ⟨O_in, orb_in, hO_eq, horb_eq, hy_orb⟩ := hy_in_chOrbs (rep z) hyS
    have hex : ∃ (O' : {O // O ∈ chainFactorOrbits n d D_V (D_V ^ 2) (j + 1)})
        (orb' : {orb // orb ∈ chainPermOrbits O'}),
        O'.1 = z.1.1.2.1 ∧ orb'.1 = z.1.1.2.2 :=
      ⟨O_in, orb_in, hO_eq.trans (congrArg (fun u ↦ u.2.1) hyO),
        horb_eq.trans (congrArg (fun u ↦ u.2.2) hyO)⟩
    set O' := Classical.choose hex
    set orb' := Classical.choose (Classical.choose_spec hex)
    have hO'eq : O'.1 = z.1.1.2.1 := (Classical.choose_spec (Classical.choose_spec hex)).1
    have horb'eq : orb'.1 = z.1.1.2.2 := (Classical.choose_spec (Classical.choose_spec hex)).2
    have hO_sub : O' = O_in :=
      Subtype.ext (hO'eq.trans ((congrArg (fun u ↦ u.2.1) hyO).symm.trans hO_eq.symm))
    have horb_z : z.1.1.2.2 = chOrbOf (rep z).2 := (congrArg (fun u ↦ u.2.2) hyO).symm
    have hy_orb' : (rep z).2 ∈ orb'.1 := by
      rw [horb'eq, horb_z, ← horb_eq]; exact hy_orb
    have h1 := hsingle (rep z) hyS O' orb' hy_orb'
    -- Replace `cFunction (ofRibbon (rep z).1.1)` by `cFunction (leftShape z.1.1.1.1)`!
    have hcfL : cFunction d D_V C_cf 10 (AugShape.ofRibbon (rep z).1.1) =
        cFunction d D_V C_cf 10 (leftShape z.1.1.1.1) := by
      have hT : z.1.1.1.1 = (AugShape.ofRibbon (rep z).1.1).ribbons n :=
        (congrArg (fun u ↦ u.1.1) hyO).symm
      have hne : z.1.1.1.1.Nonempty := ⟨(rep z).1.1, hT ▸ AugShape.mem_ofRibbon_ribbons _⟩
      have hls : leftShape z.1.1.1.1 = AugShape.ofRibbon (AugShape.orbitRep z.1.1.1.1 hne) := by
        simp only [leftShape, dite_eq_left hne]
      rw [hls]
      have hm : AugShape.orbitRep z.1.1.1.1 hne ∈ (AugShape.ofRibbon (rep z).1.1).ribbons n :=
        hT ▸ AugShape.orbitRep_mem hne
      rw [AugShape.ribbons_eq_perm_orbit _ (AugShape.canonEmbed _), AugShape.ofRibbon_embed] at hm
      obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hm
      have hL1 := (validStepItemsL_props (hS_sub hyS)).1
      have hL2 : AugShape.orbitRep z.1.1.1.1 hne ∈ augLeftSet n d D_V :=
        hσ ▸ (mem_augLeftSet_mapPerm σ _).mpr hL1
      obtain ⟨L₁, hL₁, hL₁eq⟩ := Finset.mem_image.mp hL1
      obtain ⟨L₂, hL₂, hL₂eq⟩ := Finset.mem_image.mp hL2
      exact cFunction_eq_of_ribbons_eq
        (hL₁eq ▸ ofRibbon_isPermissibleShape_of_left hL₁)
        (hL₂eq ▸ ofRibbon_isPermissibleShape_of_left hL₂)
        ⟨(rep z).1.1, AugShape.mem_ofRibbon_ribbons _⟩
        ((AugShape.ofRibbon_ribbons_eq_iff _ _).mpr ⟨σ, hσ⟩)
    have hcfL' : cFunction d D_V C_cf 10 (AugShape.ofRibbon (rep z).1.2) =
        cFunction d D_V C_cf 10 (leftShape z.1.1.1.2) := by
      have hT : z.1.1.1.2 = (AugShape.ofRibbon (rep z).1.2).ribbons n :=
        (congrArg (fun u ↦ u.1.2) hyO).symm
      have hne : z.1.1.1.2.Nonempty := ⟨(rep z).1.2, hT ▸ AugShape.mem_ofRibbon_ribbons _⟩
      have hls : leftShape z.1.1.1.2 = AugShape.ofRibbon (AugShape.orbitRep z.1.1.1.2 hne) := by
        simp only [leftShape, dite_eq_left hne]
      rw [hls]
      have hm : AugShape.orbitRep z.1.1.1.2 hne ∈ (AugShape.ofRibbon (rep z).1.2).ribbons n :=
        hT ▸ AugShape.orbitRep_mem hne
      rw [AugShape.ribbons_eq_perm_orbit _ (AugShape.canonEmbed _), AugShape.ofRibbon_embed] at hm
      obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hm
      have hL1 := (validStepItemsL_props (hS_sub hyS)).2.2.1
      have hL2 : AugShape.orbitRep z.1.1.1.2 hne ∈ augLeftSet n d D_V :=
        hσ ▸ (mem_augLeftSet_mapPerm σ _).mpr hL1
      obtain ⟨L₁, hL₁, hL₁eq⟩ := Finset.mem_image.mp hL1
      obtain ⟨L₂, hL₂, hL₂eq⟩ := Finset.mem_image.mp hL2
      exact cFunction_eq_of_ribbons_eq
        (hL₁eq ▸ ofRibbon_isPermissibleShape_of_left hL₁)
        (hL₂eq ▸ ofRibbon_isPermissibleShape_of_left hL₂)
        ⟨(rep z).1.2, AugShape.mem_ofRibbon_ribbons _⟩
        ((AugShape.ofRibbon_ribbons_eq_iff _ _).mpr ⟨σ, hσ⟩)
    rw [dite_eq_left hex, ← hcfL, ← hcfL']
    exact h1
  -- Sum the inverse denominators over `items = factorOrbs.sigma permOrbs`:
  let denomO :
      ((Finset (AugRibbon n) × Finset (AugRibbon n)) ×
        ((Fin (2 * (j + 1) + 1) → Finset (AugRibbon n)) × Finset (ChainItem n))) → ℝ := fun O ↦
    ((3 * (d : ℝ)) ^ 2 * ((d.factorial : ℝ) ^ 2) *
      cFunction d D_V C_cf 10 (leftShape O.1.1) *
      cFunction d D_V C_cf 10 (leftShape O.1.2) *
      (if h : ∃ (O_in : {O // O ∈ chainFactorOrbits n d D_V (D_V ^ 2) (j + 1)})
          (orb_in : {orb // orb ∈ chainPermOrbits O_in}),
          O_in.1 = O.2.1 ∧ orb_in.1 = O.2.2
        then patDenomCF C_cf (Classical.choose h) (Classical.choose (Classical.choose_spec h))
        else 1))⁻¹
  have hsum_den : ∑ z ∈ items.attach, denomO z.1.1 ≤ 1 := by
    rw [Finset.sum_attach items (fun z ↦ denomO z.1), Finset.sum_sigma]
    have hstep1 : ∑ O ∈ factorOrbs, ∑ _orb ∈ permOrbs O, denomO O ≤
        ∑ O ∈ factorOrbs,
          ((3 * (d : ℝ)) ^ 2)⁻¹ *
            (cFunction d D_V C_cf 10 (leftShape O.1.1))⁻¹ *
            (cFunction d D_V C_cf 10 (leftShape O.1.2))⁻¹ *
            (if h : ∃ (O_in : {O // O ∈ chainFactorOrbits n d D_V (D_V ^ 2) (j + 1)})
                (orb_in : {orb // orb ∈ chainPermOrbits O_in}),
                O_in.1 = O.2.1 ∧ orb_in.1 = O.2.2
              then patDenomCF C_cf (Classical.choose h) (Classical.choose (Classical.choose_spec h))
              else 1)⁻¹ := by
      refine Finset.sum_le_sum fun O hO ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((permOrbs O).card : ℝ) ≤ (d.factorial : ℝ) ^ 2 := by
        exact_mod_cast hpermOrbs_card O hO
      have hfac_ne : ((d.factorial : ℝ) ^ 2) ≠ 0 := by
        have : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
        positivity
      have hden_nn : 0 ≤ denomO O := by
        dsimp only [denomO]
        have hc1 : 0 < cFunction d D_V C_cf 10 (leftShape O.1.1) :=
          cFunction_pos hd hDV (by omega) (C' := 10) (leftShape O.1.1)
        have hc2 : 0 < cFunction d D_V C_cf 10 (leftShape O.1.2) :=
          cFunction_pos hd hDV (by omega) (C' := 10) (leftShape O.1.2)
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
        have hf_pos : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
        split_ifs with h
        · have hp : 0 < patDenomCF C_cf (Classical.choose h)
              (Classical.choose (Classical.choose_spec h)) :=
            patDenomCF_pos hd hDV (by omega)
              (Classical.choose h) (Classical.choose (Classical.choose_spec h))
          exact inv_nonneg.mpr (by positivity)
        · exact inv_nonneg.mpr (by positivity)
      calc ((permOrbs O).card : ℝ) * denomO O
          ≤ (d.factorial : ℝ) ^ 2 * denomO O := mul_le_mul_of_nonneg_right hcard hden_nn
        _ = _ := by
            dsimp only [denomO]
            split_ifs with h <;> (simp only [_root_.mul_inv_rev]; field_simp [hfac_ne])
    -- Embed `factorOrbs` into `(leftOrbs ×ˢ left'Orbs) ×ˢ chPairs` where
    -- `chPairs := (chainFactorOrbits ...).attach.sigma (fun O ↦ (chainPermOrbits O).attach)`:
    let chPairs := (chainFactorOrbits n d D_V (D_V ^ 2) (j + 1)).attach.sigma
      fun O ↦ (chainPermOrbits O).attach
    let chImgs := chPairs.image fun p ↦ (p.1.1, p.2.1)
    have hsub_O : factorOrbs ⊆ (leftOrbs ×ˢ left'Orbs) ×ˢ chImgs := fun O hO ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hO
      obtain ⟨O_in, orb_in, hO_eq, horb_eq, _⟩ := hy_in_chOrbs y hy
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ hy, Finset.mem_image_of_mem _ hy⟩,
        Finset.mem_image.mpr ⟨⟨O_in, orb_in⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩,
          Prod.ext hO_eq horb_eq⟩⟩
    have hch_sum : ∑ q ∈ chImgs,
          (if h : ∃ (O_in : {O // O ∈ chainFactorOrbits n d D_V (D_V ^ 2) (j + 1)})
              (orb_in : {orb // orb ∈ chainPermOrbits O_in}),
              O_in.1 = q.1 ∧ orb_in.1 = q.2
            then patDenomCF C_cf (Classical.choose h) (Classical.choose (Classical.choose_spec h))
            else 1)⁻¹ ≤ 1 := by
      have hinj_ch : Set.InjOn (fun p : Σ O : {O // O ∈ chainFactorOrbits n d D_V (D_V ^ 2) (j +
        1)},
          {orb // orb ∈ chainPermOrbits O} ↦ (p.1.1, p.2.1)) chPairs := by
        intro p₁ _ p₂ _ hEq
        have h1 : p₁.1 = p₂.1 := Subtype.ext (congrArg Prod.fst hEq)
        cases p₁ with | mk O₁ o₁ =>
        cases p₂ with | mk O₂ o₂ =>
        dsimp only at h1; subst h1
        have h2 : o₁ = o₂ := Subtype.ext (congrArg Prod.snd hEq)
        rw [h2]
      rw [Finset.sum_image hinj_ch, Finset.sum_sigma]
      have hterm : ∀ (O_in : {O // O ∈ chainFactorOrbits n d D_V (D_V ^ 2) (j + 1)})
          (orb_in : {orb // orb ∈ chainPermOrbits O_in}),
          (if h : ∃ (O' : {O // O ∈ chainFactorOrbits n d D_V (D_V ^ 2) (j + 1)})
              (orb' : {orb // orb ∈ chainPermOrbits O'}),
              O'.1 = O_in.1 ∧ orb'.1 = orb_in.1
            then patDenomCF C_cf (Classical.choose h) (Classical.choose (Classical.choose_spec h))
            else 1)⁻¹ = (patDenomCF C_cf O_in orb_in)⁻¹ := fun O_in orb_in ↦ by
        have hex : ∃ (O' : {O // O ∈ chainFactorOrbits n d D_V (D_V ^ 2) (j + 1)})
            (orb' : {orb // orb ∈ chainPermOrbits O'}),
            O'.1 = O_in.1 ∧ orb'.1 = orb_in.1 := ⟨O_in, orb_in, rfl, rfl⟩
        rw [dite_eq_left hex]
        set O' := Classical.choose hex
        set orb' := Classical.choose (Classical.choose_spec hex)
        have hO' : O' = O_in := Subtype.ext (Classical.choose_spec (Classical.choose_spec hex)).1
        have horb' : orb'.1 = orb_in.1 := (Classical.choose_spec (Classical.choose_spec hex)).2
        have hpat_eq : patDenomCF C_cf O' orb' = patDenomCF C_cf O_in orb_in := by
          have hdep : ∀ (A B : {O // O ∈ chainFactorOrbits n d D_V (D_V ^ 2) (j + 1)})
              (hAB : A = B) (oA : {orb // orb ∈ chainPermOrbits A})
              (oB : {orb // orb ∈ chainPermOrbits B}),
              oA.1 = oB.1 → patDenomCF C_cf A oA = patDenomCF C_cf B oB := by
            intro A B hAB oA oB ho; subst hAB; congr 1; exact Subtype.ext ho
          exact hdep O' O_in hO' orb' orb_in horb'
        rw [hpat_eq]
      calc ∑ O_in ∈ (chainFactorOrbits n d D_V (D_V ^ 2) (j + 1)).attach,
            ∑ orb_in ∈ (chainPermOrbits O_in).attach, _
          = ∑ O_in ∈ (chainFactorOrbits n d D_V (D_V ^ 2) (j + 1)).attach,
              ∑ orb_in ∈ (chainPermOrbits O_in).attach, (patDenomCF C_cf O_in orb_in)⁻¹ :=
            Finset.sum_congr rfl fun O_in _ ↦ Finset.sum_congr rfl fun orb_in _ ↦ hterm O_in orb_in
        _ ≤ 1 := sum_inv_patDenomCF_le_one hd hDV hC_cf
    have hL1_le : ∑ T ∈ leftOrbs, (cFunction d D_V C_cf 10 (leftShape T))⁻¹ ≤ 3 * (d : ℝ) :=
      hleft_sum leftOrbs fun T hT ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hT
        exact ⟨y.1.1, (validStepItemsL_props (hS_sub hy)).1, rfl⟩
    have hL2_le : ∑ T ∈ left'Orbs, (cFunction d D_V C_cf 10 (leftShape T))⁻¹ ≤ 3 * (d : ℝ) :=
      hleft_sum left'Orbs fun T hT ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hT
        exact ⟨y.1.2, (validStepItemsL_props (hS_sub hy)).2.2.1, rfl⟩
    have h3d_pos : (0 : ℝ) < (3 * (d : ℝ)) ^ 2 := by
      have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      positivity
    refine hstep1.trans ?_
    calc ∑ O ∈ factorOrbs, _
        ≤ ∑ O ∈ (leftOrbs ×ˢ left'Orbs) ×ˢ chImgs,
            ((3 * (d : ℝ)) ^ 2)⁻¹ *
              (cFunction d D_V C_cf 10 (leftShape O.1.1))⁻¹ *
              (cFunction d D_V C_cf 10 (leftShape O.1.2))⁻¹ *
              (if h : ∃ (O_in : {O // O ∈ chainFactorOrbits n d D_V (D_V ^ 2) (j + 1)})
                  (orb_in : {orb // orb ∈ chainPermOrbits O_in}),
                  O_in.1 = O.2.1 ∧ orb_in.1 = O.2.2
                then patDenomCF C_cf (Classical.choose h)
                  (Classical.choose (Classical.choose_spec h))
                else 1)⁻¹ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub_O fun O _ _ ↦ ?_
          have hc1 : 0 < cFunction d D_V C_cf 10 (leftShape O.1.1) :=
            cFunction_pos hd hDV (by omega) (C' := 10) (leftShape O.1.1)
          have hc2 : 0 < cFunction d D_V C_cf 10 (leftShape O.1.2) :=
            cFunction_pos hd hDV (by omega) (C' := 10) (leftShape O.1.2)
          split_ifs with h
          · have hp : 0 < patDenomCF C_cf (Classical.choose h)
                (Classical.choose (Classical.choose_spec h)) :=
              patDenomCF_pos hd hDV (by omega)
                (Classical.choose h) (Classical.choose (Classical.choose_spec h))
            exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity))
              (inv_nonneg.mpr hc1.le)) (inv_nonneg.mpr hc2.le)) (inv_nonneg.mpr hp.le)
          · exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity))
              (inv_nonneg.mpr hc1.le)) (inv_nonneg.mpr hc2.le)) (by norm_num)
      _ = ((3 * (d : ℝ)) ^ 2)⁻¹ *
            (∑ T ∈ leftOrbs, (cFunction d D_V C_cf 10 (leftShape T))⁻¹) *
            (∑ T ∈ left'Orbs, (cFunction d D_V C_cf 10 (leftShape T))⁻¹) *
            (∑ q ∈ chImgs,
              (if h : ∃ (O_in : {O // O ∈ chainFactorOrbits n d D_V (D_V ^ 2) (j + 1)})
                  (orb_in : {orb // orb ∈ chainPermOrbits O_in}),
                  O_in.1 = q.1 ∧ orb_in.1 = q.2
                then patDenomCF C_cf (Classical.choose h)
                  (Classical.choose (Classical.choose_spec h))
                else 1)⁻¹) := by
          rw [Finset.sum_product, Finset.sum_product]
          have hstep_z : ∀ x y,
              ∑ q ∈ chImgs,
                ((3 * (d : ℝ)) ^ 2)⁻¹ * (cFunction d D_V C_cf 10 (leftShape x))⁻¹ *
                  (cFunction d D_V C_cf 10 (leftShape y))⁻¹ *
                  (if h : ∃ (O_in : {O // O ∈ chainFactorOrbits n d D_V (D_V ^ 2) (j + 1)})
                      (orb_in : {orb // orb ∈ chainPermOrbits O_in}),
                      O_in.1 = q.1 ∧ orb_in.1 = q.2
                    then patDenomCF C_cf (Classical.choose h)
                      (Classical.choose (Classical.choose_spec h))
                    else 1)⁻¹ =
              (((3 * (d : ℝ)) ^ 2)⁻¹ * (cFunction d D_V C_cf 10 (leftShape x))⁻¹ *
                  (cFunction d D_V C_cf 10 (leftShape y))⁻¹) *
                ∑ q ∈ chImgs,
                  (if h : ∃ (O_in : {O // O ∈ chainFactorOrbits n d D_V (D_V ^ 2) (j + 1)})
                      (orb_in : {orb // orb ∈ chainPermOrbits O_in}),
                      O_in.1 = q.1 ∧ orb_in.1 = q.2
                    then patDenomCF C_cf (Classical.choose h)
                      (Classical.choose (Classical.choose_spec h))
                    else 1)⁻¹ := fun _ _ ↦ (Finset.mul_sum ..).symm
          simp_rw [hstep_z, ← Finset.sum_mul, ← Finset.mul_sum]
          congr 1; rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ ((3 * (d : ℝ)) ^ 2)⁻¹ * (3 * (d : ℝ)) * (3 * (d : ℝ)) * 1 := by
          have hnn1 : 0 ≤ ∑ T ∈ leftOrbs, (cFunction d D_V C_cf 10 (leftShape T))⁻¹ :=
            Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (cFunction_pos hd hDV (by omega) _).le
          have hnn2 : 0 ≤ ∑ T ∈ left'Orbs, (cFunction d D_V C_cf 10 (leftShape T))⁻¹ :=
            Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (cFunction_pos hd hDV (by omega) _).le
          have hnn3 : 0 ≤ ∑ q ∈ chImgs,
              (if h : ∃ (O_in : {O // O ∈ chainFactorOrbits n d D_V (D_V ^ 2) (j + 1)})
                  (orb_in : {orb // orb ∈ chainPermOrbits O_in}),
                  O_in.1 = q.1 ∧ orb_in.1 = q.2
                then patDenomCF C_cf (Classical.choose h)
                  (Classical.choose (Classical.choose_spec h))
                else 1)⁻¹ := Finset.sum_nonneg fun q _ ↦ by
            split_ifs with h
            · exact inv_nonneg.mpr (patDenomCF_pos hd hDV (by omega) _ _).le
            · positivity
          have h12 : ((3 * (d : ℝ)) ^ 2)⁻¹ *
                (∑ T ∈ leftOrbs, (cFunction d D_V C_cf 10 (leftShape T))⁻¹) *
                (∑ T ∈ left'Orbs, (cFunction d D_V C_cf 10 (leftShape T))⁻¹) ≤
              ((3 * (d : ℝ)) ^ 2)⁻¹ * (3 * (d : ℝ)) * (3 * (d : ℝ)) := by
            have hd_nn : (0 : ℝ) ≤ 3 * (d : ℝ) := by positivity
            exact mul_le_mul (mul_le_mul_of_nonneg_left hL1_le (by positivity)) hL2_le hnn2
              (by positivity)
          exact mul_le_mul h12 hch_sum hnn3 (by positivity)
      _ = 1 := by field_simp [h3d_pos.ne']
  calc Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
          Matrix.trace ((∑ y ∈ S, W y • (stepComp y).subMatrix d p ω) *
            (∑ y ∈ S, W y • (stepComp y).subMatrix d p ω)ᵀ))
      ≤ ∑ z ∈ items.attach, denomO z.1.1 * B :=
        htri.trans (Finset.sum_le_sum fun z _ ↦ hden_term z)
    _ = (∑ z ∈ items.attach, denomO z.1.1) * B := (Finset.sum_mul ..).symm
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right hsum_den hB
    _ = B := one_mul B

end Papers.arxiv_2111_09250
