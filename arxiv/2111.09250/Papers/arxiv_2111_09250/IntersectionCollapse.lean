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

public import Papers.arxiv_2111_09250.ChainPatterns

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equivariant Orbit-Tuple & Pattern Collapse (`psdness.tex` §6.8)

Equivariant collapse of `sparseAugDecompF` into factor-shape tuples `chainFactorShape O` and
pairwise non-`PatternEquiv` intersection patterns `chainPermOrbitPattern orb`, together with
multiplicity `chainPermOrbitMult orb ≤ numDecomp`, structural shape bounds, and the
trivial-inclusive `∑ 1 / c(α)` product bound:

- `chainOrbitTuple`, `chainFactorOrbits`, `chainFactorShape`, `chainPermOrbits`,
  `chainPermOrbitRep`, `chainPermOrbitPattern`, `chainPermOrbitEmbed`, `chainPermOrbitMult`.
- `chainPermOrbits_patterns_nonequiv`, `chainPermOrbitMult_le_numDecomp`,
  `sparseAugDecompF_eq_sum_patterns`.
- `chainFactorShape_props`, `sum_inv_cFunction_with_trivial_le`,
  `sum_chainFactorOrbits_inv_cProd_le`.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Equivariant Orbit-Tuple & Pattern Collapse of `sparseAugDecompF` -/

/-- Factor-orbit tuple `Fin (2 * j + 1) → Finset (AugRibbon n)` of a chain item `x`. -/
noncomputable def chainOrbitTuple (j : ℕ) {n : ℕ} (x : ChainItem n) :
    Fin (2 * j + 1) → Finset (AugRibbon n) := fun i ↦
  if hlen : x.1.1.length = j then
    (AugShape.ofRibbon (chainFactor x hlen i)).ribbons n
  else ∅

/-- `chainOrbitTuple` is `Equiv.Perm (Fin n)`-invariant. -/
theorem chainOrbitTuple_mapPerm {n j : ℕ} (σ : Equiv.Perm (Fin n)) (x : ChainItem n) :
    chainOrbitTuple j (x.mapPerm σ) = chainOrbitTuple j x := by
  funext i
  have hlen_iff : (x.mapPerm σ).1.1.length = j ↔ x.1.1.length = j := by simp [ChainItem.mapPerm_eq]
  unfold chainOrbitTuple
  by_cases h : x.1.1.length = j
  · rw [dite_eq_left (hlen_iff.mpr h), dite_eq_left h, chainFactor_mapPerm]
    exact ((AugShape.ofRibbon_ribbons_eq_iff _ _).mpr ⟨σ, rfl⟩).symm
  · rw [dite_eq_right (fun h' ↦ h (hlen_iff.mp h')), dite_eq_right h]

/-- Set of distinct factor-orbit tuples occurring in `validChainItems n d D_V C j`. -/
noncomputable def chainFactorOrbits (n d D_V C j : ℕ) :
    Finset (Fin (2 * j + 1) → Finset (AugRibbon n)) := by
  classical
  exact (validChainItems n d D_V C j).image (chainOrbitTuple j)

/-- Every `x ∈ validChainItems n d D_V C j` has `chainOrbitTuple j x ∈ chainFactorOrbits`. -/
theorem mem_chainFactorOrbits_of_mem {n d D_V C j : ℕ} {x : ChainItem n}
    (hx : x ∈ validChainItems n d D_V C j) :
    chainOrbitTuple j x ∈ chainFactorOrbits n d D_V C j := by
  classical
  exact Finset.mem_image_of_mem _ hx

/-- Nonemptiness of each coordinate orbit `O i` for `O ∈ chainFactorOrbits`. -/
theorem chainFactorOrbits_coord_nonempty {n d D_V C j : ℕ}
    {O : Fin (2 * j + 1) → Finset (AugRibbon n)} (hO : O ∈ chainFactorOrbits n d D_V C j)
    (i : Fin (2 * j + 1)) : (O i).Nonempty := by
  classical
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hO
  have hlen := isValidMidIntChainSk_length (mem_validChainItems.mp hx).1
  refine ⟨chainFactor x hlen i, ?_⟩
  simp only [chainOrbitTuple, dite_eq_left hlen]
  exact AugShape.mem_ofRibbon_ribbons _

/-- Canonical factor shape `α_O i` for a factor-orbit tuple `O ∈ chainFactorOrbits`. -/
noncomputable def chainFactorShape {n d D_V C j : ℕ}
    (O : {O // O ∈ chainFactorOrbits n d D_V C j}) (i : Fin (2 * j + 1)) : AugShape :=
  AugShape.ofRibbon (AugShape.orbitRep (O.1 i) (chainFactorOrbits_coord_nonempty O.2 i))

/-- `(chainFactorShape O i).ribbons n = O.1 i`. -/
theorem chainFactorShape_ribbons {n d D_V C j : ℕ}
    (O : {O // O ∈ chainFactorOrbits n d D_V C j}) (i : Fin (2 * j + 1)) :
    (chainFactorShape O i).ribbons n = O.1 i := by
  classical
  obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp O.2
  have hlen := isValidMidIntChainSk_length (mem_validChainItems.mp hx).1
  have hOi : O.1 i = (AugShape.ofRibbon (chainFactor x hlen i)).ribbons n := by
    rw [← hEq]; simp [chainOrbitTuple, dite_eq_left hlen]
  set R₁ := chainFactor x hlen i
  set R₀ := AugShape.orbitRep (O.1 i) (chainFactorOrbits_coord_nonempty O.2 i)
  have hR₀in : R₀ ∈ (AugShape.ofRibbon R₁).ribbons n :=
    hOi ▸ AugShape.orbitRep_mem (chainFactorOrbits_coord_nonempty O.2 i)
  have h1 := AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon R₁) (AugShape.canonEmbed R₁)
  rw [AugShape.ofRibbon_embed R₁] at h1
  rw [h1] at hR₀in
  obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hR₀in
  exact ((AugShape.ofRibbon_ribbons_eq_iff R₁ R₀).mpr ⟨σ, hσ⟩).symm.trans hOi.symm

/-- `Equiv.Perm (Fin n)`-orbits of valid chain items in the fiber of `O`. -/
noncomputable def chainPermOrbits {n d D_V C j : ℕ}
    (O : {O // O ∈ chainFactorOrbits n d D_V C j}) : Finset (Finset (ChainItem n)) := by
  classical
  exact ((validChainItems n d D_V C j).filter fun x ↦ chainOrbitTuple j x = O.1).image
    fun x ↦ Finset.univ.image fun σ : Equiv.Perm (Fin n) ↦ x.mapPerm σ

/-- Every `x ∈ validChainItems n d D_V C j` with `chainOrbitTuple j x = O.1` has its permutation
orbit inside `chainPermOrbits O`. -/
theorem mem_chainPermOrbits_of_mem {n d D_V C j : ℕ}
    {O : {O // O ∈ chainFactorOrbits n d D_V C j}} {x : ChainItem n}
    (hx : x ∈ validChainItems n d D_V C j) (hO : chainOrbitTuple j x = O.1) :
    (@Finset.image _ _ (Classical.decEq _) (fun σ : Equiv.Perm (Fin n) ↦ x.mapPerm σ)
      Finset.univ) ∈ chainPermOrbits O := by
  classical
  unfold chainPermOrbits
  refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hO⟩, ?_⟩
  ext y; simp

/-- Nonemptiness of each permutation orbit `orb ∈ chainPermOrbits O`. -/
theorem chainPermOrbits_nonempty {n d D_V C j : ℕ}
    {O : {O // O ∈ chainFactorOrbits n d D_V C j}}
    {orb : Finset (ChainItem n)} (horb : orb ∈ chainPermOrbits O) : orb.Nonempty := by
  classical
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp horb
  exact ⟨x, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, ChainItem.mapPerm_one x⟩⟩

/-- Canonical representative `x_orb ∈ orb` for `orb ∈ chainPermOrbits O`. -/
noncomputable def chainPermOrbitRep {n d D_V C j : ℕ}
    {O : {O // O ∈ chainFactorOrbits n d D_V C j}}
    (orb : {orb // orb ∈ chainPermOrbits O}) : ChainItem n :=
  Classical.choose (chainPermOrbits_nonempty orb.2)

/-- Properties of `chainPermOrbitRep orb`. -/
theorem chainPermOrbitRep_props {n d D_V C j : ℕ}
    {O : {O // O ∈ chainFactorOrbits n d D_V C j}}
    (orb : {orb // orb ∈ chainPermOrbits O}) :
    chainPermOrbitRep orb ∈ orb.1 ∧
    chainPermOrbitRep orb ∈ validChainItems n d D_V C j ∧
    chainOrbitTuple j (chainPermOrbitRep orb) = O.1 ∧
    ∀ y : ChainItem n, y ∈ orb.1 ↔
      ∃ σ : Equiv.Perm (Fin n), (chainPermOrbitRep orb).mapPerm σ = y := by
  classical
  have hmem : chainPermOrbitRep orb ∈ orb.1 :=
    Classical.choose_spec (chainPermOrbits_nonempty orb.2)
  obtain ⟨x₀, hx₀f, hEq⟩ := Finset.mem_image.mp orb.2
  obtain ⟨hx₀v, hx₀O⟩ := Finset.mem_filter.mp hx₀f
  have hin : chainPermOrbitRep orb ∈ Finset.univ.image (fun σ : Equiv.Perm (Fin n) ↦ x₀.mapPerm σ)
    :=
    hEq ▸ hmem
  obtain ⟨τ, _, hτ⟩ := Finset.mem_image.mp hin
  refine ⟨hmem, hτ ▸ (mem_validChainItems_mapPerm τ x₀).mpr hx₀v,
    hτ ▸ (chainOrbitTuple_mapPerm τ x₀).trans hx₀O, ?_⟩
  intro y
  rw [← hEq]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, ← hτ]
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨σ * τ⁻¹, by rw [← ChainItem.mapPerm_mul, mul_assoc, inv_mul_cancel, mul_one]⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨σ * τ, by rw [ChainItem.mapPerm_mul]⟩

/-- Helper: for any valid chain item `x` with `chainOrbitTuple j x = O.1`, there exists an
embedding tuple `φ` realizing `chainFactor x` from `chainFactorShape O`. -/
private lemma exists_factorEmbeds {n d D_V C j : ℕ}
    {O : {O // O ∈ chainFactorOrbits n d D_V C j}} {x : ChainItem n}
    (hlen : x.1.1.length = j) (hO : chainOrbitTuple j x = O.1) (i : Fin (2 * j + 1)) :
    ∃ φ : Fin (chainFactorShape O i).v ↪ Fin n,
      (chainFactorShape O i).embed φ = chainFactor x hlen i := by
  classical
  have hmem : chainFactor x hlen i ∈ (chainFactorShape O i).ribbons n := by
    rw [chainFactorShape_ribbons O i, ← hO]
    simp only [chainOrbitTuple, dite_eq_left hlen]
    exact AugShape.mem_ofRibbon_ribbons _
  obtain ⟨φ, _, hφ⟩ := Finset.mem_image.mp hmem
  exact ⟨φ, hφ⟩

/-- Chosen factor embeddings for `chainPermOrbitRep orb`. -/
noncomputable def chainPermOrbitFactorEmbeds {n d D_V C j : ℕ}
    {O : {O // O ∈ chainFactorOrbits n d D_V C j}}
    (orb : {orb // orb ∈ chainPermOrbits O}) (i : Fin (2 * j + 1)) :
    Fin (chainFactorShape O i).v ↪ Fin n :=
  Classical.choose (exists_factorEmbeds
    (isValidMidIntChainSk_length (mem_validChainItems.mp (chainPermOrbitRep_props orb).2.1).1)
    (chainPermOrbitRep_props orb).2.2.1 i)

/-- `chainPermOrbitFactorEmbeds` embeds `chainFactorShape O i` to `chainFactor (rep orb) i`. -/
theorem chainPermOrbitFactorEmbeds_spec {n d D_V C j : ℕ}
    {O : {O // O ∈ chainFactorOrbits n d D_V C j}}
    (orb : {orb // orb ∈ chainPermOrbits O}) (i : Fin (2 * j + 1)) :
    (chainFactorShape O i).embed (chainPermOrbitFactorEmbeds orb i) =
      chainFactor (chainPermOrbitRep orb)
        (isValidMidIntChainSk_length
          (mem_validChainItems.mp (chainPermOrbitRep_props orb).2.1).1) i := by
  unfold chainPermOrbitFactorEmbeds
  exact Classical.choose_spec (exists_factorEmbeds
    (isValidMidIntChainSk_length (mem_validChainItems.mp (chainPermOrbitRep_props orb).2.1).1)
    (chainPermOrbitRep_props orb).2.2.1 i)

/-- Canonical induced `AugIntersectionPattern (chainFactorShape O)` of `orb ∈ chainPermOrbits O`. -/
noncomputable def chainPermOrbitPattern {n d D_V C j : ℕ}
    {O : {O // O ∈ chainFactorOrbits n d D_V C j}}
    (orb : {orb // orb ∈ chainPermOrbits O}) :
    AugIntersectionPattern (chainFactorShape O) :=
  patternOfEmbeds (chainFactorShape O) (chainPermOrbitFactorEmbeds orb) (fun r ↦ by
    rw [chainPermOrbitFactorEmbeds_spec, chainPermOrbitFactorEmbeds_spec]
    have hx := (chainPermOrbitRep_props orb).2.1
    have hlen := isValidMidIntChainSk_length (mem_validChainItems.mp hx).1
    exact (chainFactorList_composable (mem_validChainItems.mp hx).1
      (mem_validChainItems.mp hx).2.2.1).2.2 r.1
      (by rw [chainFactorList_length, hlen]; omega))

/-- Canonical embedding of `(chainPermOrbitPattern orb).toAugShape` onto
`augChainOfSk (chainPermOrbitRep orb)`. -/
noncomputable def chainPermOrbitEmbed {n d D_V C j : ℕ}
    {O : {O // O ∈ chainFactorOrbits n d D_V C j}}
    (orb : {orb // orb ∈ chainPermOrbits O}) :
    Fin (chainPermOrbitPattern orb).toAugShape.v ↪ Fin n :=
  patternOfEmbedsMap (chainFactorShape O) (chainPermOrbitFactorEmbeds orb) (fun r ↦ by
    rw [chainPermOrbitFactorEmbeds_spec, chainPermOrbitFactorEmbeds_spec]
    have hx := (chainPermOrbitRep_props orb).2.1
    have hlen := isValidMidIntChainSk_length (mem_validChainItems.mp hx).1
    exact (chainFactorList_composable (mem_validChainItems.mp hx).1
      (mem_validChainItems.mp hx).2.2.1).2.2 r.1
      (by rw [chainFactorList_length, hlen]; omega))

/-- Embedding `(chainPermOrbitPattern orb).toAugShape` along `chainPermOrbitEmbed orb` equals
`augChainOfSk` of `chainPermOrbitRep orb`. -/
theorem chainPermOrbitEmbed_spec {n d D_V C j : ℕ}
    {O : {O // O ∈ chainFactorOrbits n d D_V C j}}
    (orb : {orb // orb ∈ chainPermOrbits O}) :
    (chainPermOrbitPattern orb).toAugShape.embed (chainPermOrbitEmbed orb) =
      augChainOfSk (chainPermOrbitRep orb).1.1 (chainPermOrbitRep orb).2 :=
  patternOfEmbeds_embed_eq_augChainOfSk (chainPermOrbitRep_props orb).2.1
    (isValidMidIntChainSk_length (mem_validChainItems.mp (chainPermOrbitRep_props orb).2.1).1)
    (chainFactorShape O) (chainPermOrbitFactorEmbeds orb)
    (chainPermOrbitFactorEmbeds_spec orb)

/-- Fiber multiplicity `c_orb`: number of chain items in `orb` composing to the same augmented
ribbon as `chainPermOrbitRep orb`. -/
noncomputable def chainPermOrbitMult {n d D_V C j : ℕ}
    {O : {O // O ∈ chainFactorOrbits n d D_V C j}}
    (orb : {orb // orb ∈ chainPermOrbits O}) : ℕ := by
  classical
  exact (orb.1.filter fun x ↦
    augChainOfSk x.1.1 x.2 =
      augChainOfSk (chainPermOrbitRep orb).1.1 (chainPermOrbitRep orb).2).card

/-- Distinct orbits in `chainPermOrbits O` yield pairwise non-`PatternEquiv` patterns! -/
theorem chainPermOrbits_patterns_nonequiv {n d D_V C j : ℕ}
    {O : {O // O ∈ chainFactorOrbits n d D_V C j}}
    {orb₁ orb₂ : {orb // orb ∈ chainPermOrbits O}}
    (heq : AugIntersectionPattern.PatternEquiv (chainPermOrbitPattern orb₁)
      (chainPermOrbitPattern orb₂)) : orb₁ = orb₂ := by
  obtain ⟨σ, hσ⟩ := chain_perm_conj_of_patternEquiv
    (chainPermOrbitRep_props orb₁).2.1 (chainPermOrbitRep_props orb₂).2.1
    (isValidMidIntChainSk_length (mem_validChainItems.mp (chainPermOrbitRep_props orb₁).2.1).1)
    (isValidMidIntChainSk_length (mem_validChainItems.mp (chainPermOrbitRep_props orb₂).2.1).1)
    (chainFactorShape O) (chainPermOrbitFactorEmbeds orb₁) (chainPermOrbitFactorEmbeds orb₂)
    (chainPermOrbitFactorEmbeds_spec orb₁) (chainPermOrbitFactorEmbeds_spec orb₂) _ _ heq
  apply Subtype.ext
  change orb₁.1 = orb₂.1
  ext y
  rw [(chainPermOrbitRep_props orb₁).2.2.2 y, (chainPermOrbitRep_props orb₂).2.2.2 y, ← hσ]
  constructor
  · rintro ⟨τ, rfl⟩
    exact ⟨τ * σ⁻¹, by rw [← ChainItem.mapPerm_mul, mul_assoc, inv_mul_cancel, mul_one]⟩
  · rintro ⟨τ, rfl⟩
    exact ⟨τ * σ, by rw [ChainItem.mapPerm_mul]⟩

/-- **Multiplicity bound**: `chainPermOrbitMult orb ≤ numDecomp (chainPermOrbitPattern orb)`. -/
theorem chainPermOrbitMult_le_numDecomp {n d D_V C j : ℕ}
    {O : {O // O ∈ chainFactorOrbits n d D_V C j}}
    (orb : {orb // orb ∈ chainPermOrbits O}) :
    chainPermOrbitMult orb ≤ AugIntersectionPattern.numDecomp (chainPermOrbitPattern orb) := by
  classical
  set x₀ := chainPermOrbitRep orb
  set P := chainPermOrbitPattern orb
  set ψ₀ := chainPermOrbitEmbed orb
  set φ₀ := chainPermOrbitFactorEmbeds orb
  set H := AugIntersectionPattern.decompStabilizer P
  have hx₀v := (chainPermOrbitRep_props orb).2.1
  have hlen₀ := isValidMidIntChainSk_length (mem_validChainItems.mp hx₀v).1
  have hψ₀ : P.toAugShape.embed ψ₀ = augChainOfSk x₀.1.1 x₀.2 := chainPermOrbitEmbed_spec orb
  let fib := orb.1.filter fun x ↦ augChainOfSk x.1.1 x.2 = augChainOfSk x₀.1.1 x₀.2
  have hex_aut : ∀ x : fib, ∃ σ : Equiv.Perm (Fin n),
      x₀.mapPerm σ = x.1 ∧
      ∃ τ : P.toAugShape.autGroup, τ.1.toEmbedding.trans ψ₀ = ψ₀.trans σ.toEmbedding := by
    intro ⟨x, hx⟩
    obtain ⟨hxorb, hxM⟩ := Finset.mem_filter.mp hx
    obtain ⟨σ, hσ⟩ := ((chainPermOrbitRep_props orb).2.2.2 x).mp hxorb
    have hemb : P.toAugShape.embed (ψ₀.trans σ.toEmbedding) = P.toAugShape.embed ψ₀ := by
      rw [← AugShape.embed_mapPerm, hψ₀, ← augChainOfSk_mapPerm]
      have : augChainOfSk (x₀.mapPerm σ).1.1 (x₀.mapPerm σ).2 = augChainOfSk x.1.1 x.2 := by
        rw [hσ]
      exact this.trans hxM
    obtain ⟨τ, hτ⟩ := (P.toAugShape.embed_eq_embed_iff _ _).mp hemb
    exact ⟨σ, hσ, τ, hτ⟩
  let τOf : fib → P.toAugShape.autGroup := fun x ↦
    Classical.choose (Classical.choose_spec (hex_aut x)).2
  let f : fib → P.toAugShape.autGroup ⧸ H := fun x ↦ (τOf x : P.toAugShape.autGroup ⧸ H)
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ hEq
    set σ₁ := Classical.choose (hex_aut x₁)
    set σ₂ := Classical.choose (hex_aut x₂)
    have hσ₁ : x₀.mapPerm σ₁ = x₁.1 := (Classical.choose_spec (hex_aut x₁)).1
    have hσ₂ : x₀.mapPerm σ₂ = x₂.1 := (Classical.choose_spec (hex_aut x₂)).1
    have hτ₁ : (τOf x₁).1.toEmbedding.trans ψ₀ = ψ₀.trans σ₁.toEmbedding :=
      Classical.choose_spec (Classical.choose_spec (hex_aut x₁)).2
    have hτ₂ : (τOf x₂).1.toEmbedding.trans ψ₀ = ψ₀.trans σ₂.toEmbedding :=
      Classical.choose_spec (Classical.choose_spec (hex_aut x₂)).2
    have hmemH : (τOf x₁)⁻¹ * τOf x₂ ∈ H := (QuotientGroup.eq).mp hEq
    apply Subtype.ext
    have hx₁v : x₁.1 ∈ validChainItems n d D_V C j :=
      hσ₁ ▸ (mem_validChainItems_mapPerm σ₁ x₀).mpr hx₀v
    have hx₂v : x₂.1 ∈ validChainItems n d D_V C j :=
      hσ₂ ▸ (mem_validChainItems_mapPerm σ₂ x₀).mpr hx₀v
    have hl1 := isValidMidIntChainSk_length (mem_validChainItems.mp hx₁v).1
    have hl2 := isValidMidIntChainSk_length (mem_validChainItems.mp hx₂v).1
    refine chainFactor_injective_on_valid hx₁v hx₂v hl1 hl2 fun i ↦ ?_
    obtain ⟨g, hg⟩ := (AugIntersectionPattern.mem_decompStabilizer.mp hmemH) i
    have hfactor : ∀ (x : ChainItem n) (σ : Equiv.Perm (Fin n)) (hx : x₀.mapPerm σ = x)
        (hl : x.1.1.length = j),
        chainFactor x hl i = (chainFactorShape O i).embed ((φ₀ i).trans σ.toEmbedding) := by
      intro x σ hx hl
      subst hx
      rw [chainFactor_mapPerm σ x₀ hlen₀ i, ← chainPermOrbitFactorEmbeds_spec orb i,
        AugShape.embed_mapPerm]
    rw [hfactor x₁.1 σ₁ hσ₁ hl1, hfactor x₂.1 σ₂ hσ₂ hl2]
    refine ((chainFactorShape O i).embed_eq_embed_iff _ _).mpr ⟨g⁻¹, ?_⟩
    ext u
    have hcomp_i : ∀ u' : Fin (chainFactorShape O i).v,
        ψ₀ (P.augFactorEmbed i u') = φ₀ i u' := fun u' ↦ by
      dsimp only [ψ₀, P, φ₀, chainPermOrbitEmbed, chainPermOrbitPattern]
      exact patternOfEmbedsMap_comp ..
    have h1 : σ₁ (φ₀ i u) = ψ₀ ((τOf x₁).1 (P.augFactorEmbed i u)) := by
      have h := congrArg (fun e : _ ↪ _ ↦ e (P.augFactorEmbed i u)) hτ₁
      change ψ₀ ((τOf x₁).1 (P.augFactorEmbed i u)) = σ₁ (ψ₀ (P.augFactorEmbed i u)) at h
      rw [hcomp_i] at h
      exact h.symm
    have h2 : σ₂ (φ₀ i (g⁻¹.1 u)) = ψ₀ ((τOf x₂).1 (P.augFactorEmbed i (g⁻¹.1 u))) := by
      have h := congrArg (fun e : _ ↪ _ ↦ e (P.augFactorEmbed i (g⁻¹.1 u))) hτ₂
      change ψ₀ ((τOf x₂).1 (P.augFactorEmbed i (g⁻¹.1 u))) =
        σ₂ (ψ₀ (P.augFactorEmbed i (g⁻¹.1 u))) at h
      rw [hcomp_i] at h
      exact h.symm
    have hg' : ((τOf x₁)⁻¹ * τOf x₂).1 (P.augFactorEmbed i (g⁻¹.1 u)) = P.augFactorEmbed i u := by
      rw [hg (g⁻¹.1 u)]
      have : g.1 (g⁻¹.1 u) = u := by
        change (g * g⁻¹).1 u = u; rw [mul_inv_cancel]; rfl
      rw [this]
    have hτeq : (τOf x₂).1 (P.augFactorEmbed i (g⁻¹.1 u)) = (τOf x₁).1 (P.augFactorEmbed i u) := by
      have h := congrArg (τOf x₁).1 hg'
      change (τOf x₁).1 ((τOf x₁).1.symm ((τOf x₂).1 (P.augFactorEmbed i (g⁻¹.1 u)))) =
        (τOf x₁).1 (P.augFactorEmbed i u) at h
      simpa using h
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    rw [h2, hτeq, ← h1]
  have hcard : fib.card ≤ Fintype.card (P.toAugShape.autGroup ⧸ H) := by
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hf_inj
  have hind : Fintype.card (P.toAugShape.autGroup ⧸ H) = H.index := by
    simpa [Nat.card_eq_fintype_card] using (Subgroup.index_eq_card H).symm
  rw [AugIntersectionPattern.numDecomp_eq_index]
  exact hcard.trans hind.le

/-- **Master equivariant collapse of `sparseAugDecompF`**:
`sparseAugDecompF n d D_V C j k p ω` collapses into a double sum over factor-orbit tuples
`O ∈ chainFactorOrbits` and permutation orbits `orb ∈ chainPermOrbits O`, weighted by
`(c_orb * W_orb / |Aut(τ_P)|) • M_{τ_P}`. -/
theorem sparseAugDecompF_eq_sum_patterns (n d D_V C j : ℕ) (k p : ℝ)
    (ω : NonDiagEdge n → Bool) :
    sparseAugDecompF n d D_V C j k p ω =
      ∑ O ∈ (chainFactorOrbits n d D_V C j).attach,
        ∑ orb ∈ (chainPermOrbits O).attach,
          let x₀ := chainPermOrbitRep orb
          let P := chainPermOrbitPattern orb
          (((chainPermOrbitMult orb : ℝ) * chainCondWeight n d D_V C k p x₀.1.1 x₀.1.2 x₀.2) /
            (Fintype.card P.toAugShape.autGroup : ℝ)) •
            P.toAugShape.subGraphMatrix n d p ω := by
  classical
  rw [sparseAugDecompF_eq_sum_validChainItems]
  have hfib1 := Finset.sum_fiberwise_of_maps_to
    (s := validChainItems n d D_V C j) (t := chainFactorOrbits n d D_V C j)
    (g := chainOrbitTuple j) (fun x hx ↦ Finset.mem_image_of_mem _ hx)
    (fun x ↦ chainCondWeight n d D_V C k p x.1.1 x.1.2 x.2 •
      (augChainOfSk x.1.1 x.2).subMatrix d p ω)
  rw [← hfib1, ← Finset.sum_attach (chainFactorOrbits n d D_V C j)]
  refine Finset.sum_congr rfl fun O _ ↦ ?_
  let 𝒞_O := (validChainItems n d D_V C j).filter fun x ↦ chainOrbitTuple j x = O.1
  let orbOf : ChainItem n → Finset (ChainItem n) := fun x ↦
    Finset.univ.image fun σ : Equiv.Perm (Fin n) ↦ x.mapPerm σ
  have hfib2 := Finset.sum_fiberwise_of_maps_to
    (s := 𝒞_O) (t := chainPermOrbits O) (g := orbOf)
    (fun x hx ↦ Finset.mem_image_of_mem _ hx)
    (fun x ↦ chainCondWeight n d D_V C k p x.1.1 x.1.2 x.2 •
      (augChainOfSk x.1.1 x.2).subMatrix d p ω)
  rw [← hfib2, ← Finset.sum_attach (chainPermOrbits O)]
  refine Finset.sum_congr rfl fun orb _ ↦ ?_
  set x₀ := chainPermOrbitRep orb
  set P := chainPermOrbitPattern orb
  set ψ₀ := chainPermOrbitEmbed orb
  have hψ₀ : P.toAugShape.embed ψ₀ = augChainOfSk x₀.1.1 x₀.2 := chainPermOrbitEmbed_spec orb
  have hx₀p := chainPermOrbitRep_props orb
  have hfilt : 𝒞_O.filter (fun x ↦ orbOf x = orb.1) = orb.1 := by
    ext x; simp only [Finset.mem_filter, 𝒞_O]
    constructor
    · rintro ⟨_, hEq⟩
      rw [← hEq]; exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, ChainItem.mapPerm_one x⟩
    · intro hx
      obtain ⟨σ, rfl⟩ := (hx₀p.2.2.2 x).mp hx
      refine ⟨⟨(mem_validChainItems_mapPerm σ x₀).mpr hx₀p.2.1,
        (chainOrbitTuple_mapPerm σ x₀).trans hx₀p.2.2.1⟩, ?_⟩
      ext y
      rw [hx₀p.2.2.2 y]
      simp only [orbOf, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨τ, rfl⟩; exact ⟨τ * σ, by rw [ChainItem.mapPerm_mul]⟩
      · rintro ⟨τ, rfl⟩
        exact ⟨τ * σ⁻¹, by rw [← ChainItem.mapPerm_mul, mul_assoc, inv_mul_cancel, mul_one]⟩
  rw [hfilt]
  have hmaps : ∀ x ∈ orb.1, augChainOfSk x.1.1 x.2 ∈ P.toAugShape.ribbons n := fun x hx ↦ by
    obtain ⟨σ, rfl⟩ := (hx₀p.2.2.2 x).mp hx
    rw [AugShape.ribbons_eq_perm_orbit P.toAugShape ψ₀, hψ₀]
    refine Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, ?_⟩
    dsimp only [ChainItem.mapPerm_eq]
    exact (augChainOfSk_mapPerm σ x₀.1.1 x₀.2).symm
  have hfib3 := Finset.sum_fiberwise_of_maps_to
    (s := orb.1) (t := P.toAugShape.ribbons n) (g := fun x ↦ augChainOfSk x.1.1 x.2)
    hmaps (fun x ↦ chainCondWeight n d D_V C k p x.1.1 x.1.2 x.2 •
      (augChainOfSk x.1.1 x.2).subMatrix d p ω)
  rw [← hfib3]
  have hM_term : ∀ M ∈ P.toAugShape.ribbons n,
      ∑ x ∈ orb.1.filter (fun x ↦ augChainOfSk x.1.1 x.2 = M),
        chainCondWeight n d D_V C k p x.1.1 x.1.2 x.2 •
          (augChainOfSk x.1.1 x.2).subMatrix d p ω =
      ((chainPermOrbitMult orb : ℝ) * chainCondWeight n d D_V C k p x₀.1.1 x₀.1.2 x₀.2) •
        M.subMatrix d p ω := by
    intro M hM
    have hconst : ∀ x ∈ orb.1.filter (fun x ↦ augChainOfSk x.1.1 x.2 = M),
        chainCondWeight n d D_V C k p x.1.1 x.1.2 x.2 •
          (augChainOfSk x.1.1 x.2).subMatrix d p ω =
        chainCondWeight n d D_V C k p x₀.1.1 x₀.1.2 x₀.2 • M.subMatrix d p ω := by
      intro x hx
      obtain ⟨hxorb, hxM⟩ := Finset.mem_filter.mp hx
      obtain ⟨σ, rfl⟩ := (hx₀p.2.2.2 x).mp hxorb
      rw [hxM]; dsimp only [ChainItem.mapPerm_eq]; rw [chainCondWeight_mapPerm]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 2
    rw [AugShape.ribbons_eq_perm_orbit P.toAugShape ψ₀, hψ₀] at hM
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hM
    have hcard : (orb.1.filter fun x ↦
        augChainOfSk x.1.1 x.2 = (augChainOfSk x₀.1.1 x₀.2).mapPerm σ).card =
        chainPermOrbitMult orb := by
      unfold chainPermOrbitMult
      refine Finset.card_bij (fun x _ ↦ x.mapPerm σ⁻¹) ?_ ?_ ?_
      · intro x hx
        obtain ⟨hxorb, hxM⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · obtain ⟨τ, rfl⟩ := (hx₀p.2.2.2 x).mp hxorb
          exact (hx₀p.2.2.2 _).mpr ⟨σ⁻¹ * τ, ChainItem.mapPerm_mul ..⟩
        · dsimp only [ChainItem.mapPerm_eq]
          rw [augChainOfSk_mapPerm, hxM, ← AugRibbon.mapPerm_mul, inv_mul_cancel,
            AugRibbon.mapPerm_one]
      · intro x₁ _ x₂ _ hEq; exact ChainItem.mapPerm_injective σ⁻¹ hEq
      · intro y hy
        obtain ⟨hyorb, hyM⟩ := Finset.mem_filter.mp hy
        refine ⟨y.mapPerm σ, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
        · obtain ⟨τ, rfl⟩ := (hx₀p.2.2.2 y).mp hyorb
          exact (hx₀p.2.2.2 _).mpr ⟨σ * τ, ChainItem.mapPerm_mul ..⟩
        · dsimp only [ChainItem.mapPerm_eq]
          rw [augChainOfSk_mapPerm, hyM]
        · rw [← ChainItem.mapPerm_mul, inv_mul_cancel, ChainItem.mapPerm_one]
    exact congrArg (Nat.cast (R := ℝ)) hcard
  rw [Finset.sum_congr rfl hM_term, ← Finset.smul_sum]
  have haut_ne : (Fintype.card P.toAugShape.autGroup : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
  dsimp only
  rw [P.toAugShape.subGraphMatrix_eq_card_aut_smul_sum_ribbons n d p ω, smul_smul,
    div_mul_cancel₀ _ haut_ne]

/-! ### Factor-Shape Properties, `GluedVerts ≤ 3 D_V`, and Trivial-Inclusive `∑ 1/c` Bound -/

/-- Helper: splitting `chainPairVertSum` and boundary sums across `Prod.fst`/`Prod.snd`. -/
private lemma chainPair_split {n : ℕ} (ps : List (Ribbon n × Ribbon n)) :
    chainPairVertSum ps =
      ((ps.map Prod.fst).map fun R ↦ R.V.card).sum +
      ((ps.map Prod.snd).map fun R ↦ R.V.card).sum ∧
    (ps.map fun q ↦ q.1.B.card + q.2.B.card).sum =
      ((ps.map Prod.fst).map fun R ↦ R.B.card).sum +
      ((ps.map Prod.snd).map fun R ↦ R.B.card).sum ∧
    ((ps.map Prod.fst).map fun R ↦ R.B.card).sum ≤
      ((ps.map Prod.fst).map fun R ↦ R.V.card).sum ∧
    ((ps.map Prod.snd).map fun R ↦ R.B.card).sum ≤
      ((ps.map Prod.snd).map fun R ↦ R.V.card).sum := by
  induction ps with
  | nil => simp
  | cons q rest ih =>
    rcases q with ⟨G₀, G'₀⟩
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have hb1 : G₀.B.card ≤ G₀.V.card := Finset.card_le_card G₀.hB
    have hb2 : G'₀.B.card ≤ G'₀.V.card := Finset.card_le_card G'₀.hB
    simp only [chainPairVertSum_cons, List.map_cons, List.sum_cons]
    omega

/-- Helper: vertex-minus-boundary sum is bounded by `properVertsList`. -/
private lemma sum_V_sub_B_le_properVertsList {n : ℕ} (L : List (Ribbon n)) :
    (L.map fun R ↦ R.V.card).sum - (L.map fun R ↦ R.B.card).sum ≤ properVertsList L := by
  induction L with
  | nil => simp
  | cons R rest ih =>
    cases rest with
    | nil => simp
    | cons R₂ rs =>
      simp only [List.map_cons, List.sum_cons, properVertsList_cons,
        properVertsWith_cons] at ih ⊢
      have hRB : R.B.card ≤ R.V.card := Finset.card_le_card R.hB
      omega

/-- Structural properties of the canonical factor shapes `chainFactorShape O` for any
`O ∈ chainFactorOrbits n d D_V C j`. -/
theorem chainFactorShape_props {n d D_V C j : ℕ}
    (O : {O // O ∈ chainFactorOrbits n d D_V C j})
    (orb : {orb // orb ∈ chainPermOrbits O}) :
    let α := chainFactorShape O
    let x₀ := chainPermOrbitRep orb
    (∀ i : Fin (2 * j + 1), (α i).IsPermissibleShape d ∧ (α i).IsSparse 10 ∧
      (α i).HasPermissibleIndicators ∧ (α i).nonABVerts.card ≤ D_V) ∧
    (∀ i : Fin (2 * j + 1), i.1 ≠ j →
      (α i).disconnComps = ∅ ∧ (α i).E.card ≤ (α i).nonABVerts.card + (C + 1) * d) ∧
    (∀ r : Fin (2 * j), (α r.castSucc).V.card = (α r.succ).U.card) ∧
    Fintype.card (AugIntersectionPattern.GluedVerts α) ≤ 3 * D_V ∧
    ∑ i : Fin (2 * j + 1), (α i).vertexExcess = chainVertexExcessSum x₀.1.1 x₀.1.2 := by
  classical
  intro α x₀
  have hx₀v := (chainPermOrbitRep_props orb).2.1
  have hlen₀ := isValidMidIntChainSk_length (mem_validChainItems.mp hx₀v).1
  obtain ⟨hval, hsp, hU, hUsp⟩ := mem_validChainItems.mp hx₀v
  have hφ := chainPermOrbitFactorEmbeds_spec orb
  have hiso_fac : ∀ i : Fin (2 * j + 1),
      ∃ σ : Equiv.Perm (Fin n),
        (AugShape.orbitRep (O.1 i) (chainFactorOrbits_coord_nonempty O.2 i)) =
          (chainFactor x₀ hlen₀ i).mapPerm σ := fun i ↦ by
    have hmem : AugShape.orbitRep (O.1 i) (chainFactorOrbits_coord_nonempty O.2 i) ∈
        (AugShape.ofRibbon (chainFactor x₀ hlen₀ i)).ribbons n := by
      have hOi : O.1 i = (AugShape.ofRibbon (chainFactor x₀ hlen₀ i)).ribbons n := by
        rw [← (chainPermOrbitRep_props orb).2.2.1]; simp [chainOrbitTuple, dite_eq_left hlen₀]; rfl
      rw [← hOi]; exact AugShape.orbitRep_mem _
    rw [AugShape.ribbons_eq_perm_orbit _ (AugShape.canonEmbed _), AugShape.ofRibbon_embed] at hmem
    obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hmem
    exact ⟨σ, hσ.symm⟩
  have hmem_pair : ∀ {m : ℕ} {ps : List (Ribbon n × Ribbon n)} {T₀ : Ribbon n},
      IsValidMidIntChainSk n d D_V C m ps T₀ →
      (T₀ ∈ validMiddleMidSkeletons n d D_V ∧ T₀.midEdges.card ≤ T₀.V.card + C * d) ∧
      ∀ q ∈ ps, q.1 ∈ validLeftMidSkeletons n d D_V ∧ q.2 ∈ validLeftMidSkeletons n d D_V ∧
        q.1.midEdges.card ≤ q.1.V.card + C * d ∧ q.2.midEdges.card ≤ q.2.V.card + C * d := by
    intro m
    induction m with
    | zero =>
      intro ps T₀ hv; obtain ⟨rfl, h1, h2⟩ := hv; exact ⟨⟨h1, h2⟩, by simp⟩
    | succ m ih =>
      intro ps T₀ hv
      obtain ⟨G₀, G'₀, rest, rfl, hrest, hG₀, hG'₀, _, _, _, hc1, hc2⟩ := hv
      obtain ⟨hT, hq⟩ := ih hrest
      refine ⟨hT, fun q hqm ↦ ?_⟩
      rcases List.mem_cons.mp hqm with rfl | hqr
      · exact ⟨hG₀, hG'₀, hc1, hc2⟩
      · exact hq q hqr
  obtain ⟨⟨hT₀v, _⟩, hpair⟩ := hmem_pair hval
  have hL_inv : ∀ (σ : Equiv.Perm (Fin n)) (G : Ribbon n),
      G ∈ validLeftMidSkeletons n d D_V → G.mapPerm σ ∈ validLeftMidSkeletons n d D_V := by
    intro σ G hG
    simp only [mem_validLeftMidSkeletons, mem_validLeftRibbons,
      mem_properRibbonsLe,
      Ribbon.mapPerm_isProper, Ribbon.mapPerm_isLeft, Ribbon.mapPerm_isMidSkeleton] at hG ⊢
    simpa using hG
  have hM_inv : ∀ (σ : Equiv.Perm (Fin n)) (T : Ribbon n),
      T ∈ validMiddleMidSkeletons n d D_V → T.mapPerm σ ∈ validMiddleMidSkeletons n d D_V := by
    intro σ T hT
    simp only [mem_validMiddleMidSkeletons, mem_properRibbonsLe,
      Ribbon.mapPerm_isProper, Ribbon.mapPerm_isMiddle, Ribbon.mapPerm_isMidSkeleton] at hT ⊢
    simpa using hT
  have hsp_inv : ∀ (σ : Equiv.Perm (Fin n)) (R : AugRibbon n),
      R.IsSparse 10 → (R.mapPerm σ).IsSparse 10 := fun σ R h ↦ by
    simpa only [AugRibbon.isSparse_iff, AugRibbon.mapPerm_nonABEdges, AugRibbon.mapPerm_nonABVerts,
      Finset.card_map] using h
  have h12 : ∀ i : Fin (2 * j + 1),
      ((α i).IsPermissibleShape d ∧ (α i).IsSparse 10 ∧
        (α i).HasPermissibleIndicators ∧ (α i).nonABVerts.card ≤ D_V) ∧
      (i.1 ≠ j → (α i).disconnComps = ∅ ∧ (α i).E.card ≤ (α i).nonABVerts.card + (C + 1) * d) := by
    intro i
    obtain ⟨σ, hσ⟩ := hiso_fac i
    have hroles := chainFactorList_roles x₀.1.1 x₀.2 i.1
      (by rw [chainFactorList_length, hlen₀]; exact i.2)
    have hα_eq : α i = AugShape.ofRibbon ((chainFactor x₀ hlen₀ i).mapPerm σ) := by
      unfold α chainFactorShape; rw [hσ]
    rw [hα_eq]
    by_cases hij : i.1 = j
    · have hfac : chainFactor x₀ hlen₀ i = x₀.2 := hroles.1 (hij.trans hlen₀.symm)
      rw [hfac]
      have hperm := ofRibbon_isPermissibleShape_of_middle (hM_inv σ x₀.1.2 hT₀v)
        ((mem_permMiddleOfMidSet_mapPerm σ x₀.1.2 x₀.2).mpr hU)
      have hT₀sk := (Finset.mem_filter.mp hT₀v).2.2
      have hsk := (mem_permMiddleOfMidSet_props hT₀sk hU).2.1
      have hVle : x₀.1.2.V.card ≤ D_V :=
        (mem_properRibbonsLe.mp (Finset.mem_filter.mp hT₀v).1).2.2.2
      have hnab_le : (AugShape.ofRibbon (x₀.2.mapPerm σ)).nonABVerts.card ≤ D_V := by
        calc (AugShape.ofRibbon (x₀.2.mapPerm σ)).nonABVerts.card
            ≤ (AugShape.ofRibbon (x₀.2.mapPerm σ)).v := by
              simpa [Fintype.card_fin] using
                Finset.card_le_univ (AugShape.ofRibbon (x₀.2.mapPerm σ)).nonABVerts
          _ = (x₀.2.mapPerm σ).V.card := (ofRibbon_map_fields _).1
          _ = x₀.2.V.card := Finset.card_map _
          _ = x₀.1.2.V.card := congrArg Finset.card (congrArg Ribbon.V hsk)
          _ ≤ D_V := hVle
      exact ⟨⟨hperm, (ofRibbon_isSparse _).mpr (hsp_inv σ _ hUsp),
        hperm.hasPermissibleIndicators, hnab_le⟩, fun h ↦ (h hij).elim⟩
    · rcases lt_or_gt_of_ne hij with hlt | hgt
      · obtain ⟨q, hq, hfac⟩ := hroles.2.1 (by rw [hlen₀]; exact hlt)
        change chainFactor x₀ hlen₀ i = augLeftOfMid q.1 at hfac
        rw [hfac, ← augLeftOfMid_mapPerm σ]
        obtain ⟨hq1v, _, hq1cap, _⟩ := hpair q hq
        have hperm := ofRibbon_isPermissibleShape_of_left (hL_inv σ q.1 hq1v)
        have hq1sp := (hsp q hq).1
        have hVle : q.1.V.card ≤ D_V :=
          (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq1v).1).1).2.2.2
        have hAle : q.1.A.card ≤ d :=
          (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq1v).1).1).2.1
        have hq1sk : q.1.IsMidSkeleton := (Finset.mem_filter.mp hq1v).2
        have hnab_le : (AugShape.ofRibbon (augLeftOfMid (q.1.mapPerm σ))).nonABVerts.card ≤
          D_V := by
          calc _ ≤ (AugShape.ofRibbon (augLeftOfMid (q.1.mapPerm σ))).v := by
                simpa [Fintype.card_fin] using
                  Finset.card_le_univ (AugShape.ofRibbon (augLeftOfMid (q.1.mapPerm σ))).nonABVerts
            _ = (q.1.mapPerm σ).V.card := (ofRibbon_map_fields _).1
            _ = q.1.V.card := Finset.card_map _
            _ ≤ D_V := hVle
        have hdisc : (AugShape.ofRibbon (augLeftOfMid (q.1.mapPerm σ))).disconnComps = ∅ := by
          have h0 : (AugShape.ofRibbon (augLeftOfMid (q.1.mapPerm σ))).Q_quasi = 0 :=
            Multiset.map_eq_zero.mp (by
              have := (ofRibbon_map_fields (augLeftOfMid (q.1.mapPerm σ))).2.2.2.2.2
              have hRQ : (augLeftOfMid (q.1.mapPerm σ)).Q_quasi = 0 := rfl
              rwa [hRQ] at this)
          have hqQ := hperm.2.2.2.2.2.2
          rw [h0] at hqQ
          exact Finset.val_eq_zero.mp (Multiset.map_eq_zero.mp hqQ.symm)
        have hEcap : (AugShape.ofRibbon (augLeftOfMid (q.1.mapPerm σ))).E.card ≤
            (AugShape.ofRibbon (augLeftOfMid (q.1.mapPerm σ))).nonABVerts.card + (C + 1) * d := by
          rw [ofRibbon_E_card, ofRibbon_nonABVerts_card, augLeftOfMid_mapPerm σ,
            AugRibbon.mapPerm_nonABVerts, Finset.card_map]
          have hE1 : ((augLeftOfMid q.1).mapPerm σ).E.card = q.1.E.card := Multiset.card_map ..
          have hE2 : q.1.E.card = q.1.midEdges.card := by
            rw [← Multiset.toFinset_card_of_nodup (Ribbon.isProper_iff.mp hq1sk.1), ← hq1sk.2]; rfl
          have hVsplit : (augLeftOfMid q.1).nonABVerts.card + (q.1.A ∩ q.1.B).card = q.1.V.card :=
            Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left.trans q.1.hA)
          have hAB_le : (q.1.A ∩ q.1.B).card ≤ d :=
            (Finset.card_le_card Finset.inter_subset_left).trans hAle
          rw [hE1, hE2]
          nlinarith
        exact ⟨⟨hperm, (ofRibbon_isSparse _).mpr (by
          rw [augLeftOfMid_mapPerm σ]; exact hsp_inv σ _ hq1sp),
          hperm.hasPermissibleIndicators, hnab_le⟩, fun _ ↦ ⟨hdisc, hEcap⟩⟩
      · obtain ⟨q, hq, hfac⟩ := hroles.2.2 (by rw [hlen₀]; exact hgt)
        change chainFactor x₀ hlen₀ i = (augLeftOfMid q.2).transpose at hfac
        rw [hfac, AugRibbon.transpose_mapPerm, ← augLeftOfMid_mapPerm σ]
        obtain ⟨_, hq2v, _, hq2cap⟩ := hpair q hq
        obtain ⟨hperm, hdisc⟩ := ofRibbon_isPermissibleShape_of_left_transpose (hL_inv σ q.2 hq2v)
        have hq2sp := (hsp q hq).2
        have hVle : q.2.V.card ≤ D_V :=
          (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq2v).1).1).2.2.2
        have hAle : q.2.A.card ≤ d :=
          (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq2v).1).1).2.1
        have hq2sk : q.2.IsMidSkeleton := (Finset.mem_filter.mp hq2v).2
        have hnab_le : (AugShape.ofRibbon (augLeftOfMid (q.2.mapPerm σ)).transpose).nonABVerts.card
            ≤ D_V := by
          calc _ ≤ (AugShape.ofRibbon (augLeftOfMid (q.2.mapPerm σ)).transpose).v := by
                simpa [Fintype.card_fin] using Finset.card_le_univ
                  (AugShape.ofRibbon (augLeftOfMid (q.2.mapPerm σ)).transpose).nonABVerts
            _ = (q.2.mapPerm σ).V.card := (ofRibbon_map_fields _).1
            _ = q.2.V.card := Finset.card_map _
            _ ≤ D_V := hVle
        have hEcap : (AugShape.ofRibbon (augLeftOfMid (q.2.mapPerm σ)).transpose).E.card ≤
            (AugShape.ofRibbon (augLeftOfMid (q.2.mapPerm σ)).transpose).nonABVerts.card +
              (C + 1) * d := by
          rw [ofRibbon_E_card, ofRibbon_nonABVerts_card, augLeftOfMid_mapPerm σ,
            ← AugRibbon.transpose_mapPerm, AugRibbon.mapPerm_nonABVerts, Finset.card_map]
          have hE1 : (((augLeftOfMid q.2).transpose).mapPerm σ).E.card = q.2.E.card :=
            Multiset.card_map ..
          have hE2 : q.2.E.card = q.2.midEdges.card := by
            rw [← Multiset.toFinset_card_of_nodup (Ribbon.isProper_iff.mp hq2sk.1), ← hq2sk.2]; rfl
          have hVsplit : (augLeftOfMid q.2).nonABVerts.card + (q.2.A ∩ q.2.B).card = q.2.V.card :=
            Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left.trans q.2.hA)
          have hAB_le : (q.2.A ∩ q.2.B).card ≤ d :=
            (Finset.card_le_card Finset.inter_subset_left).trans hAle
          have hnab_eq : (augLeftOfMid q.2).transpose.nonABVerts.card =
              (augLeftOfMid q.2).nonABVerts.card := by
            simp [AugRibbon.nonABVerts_eq, Finset.inter_comm]
          rw [hE1, hE2, hnab_eq]
          nlinarith
        exact ⟨⟨hperm, (ofRibbon_isSparse _).mpr (by
          rw [augLeftOfMid_mapPerm σ, ← AugRibbon.transpose_mapPerm]
          exact hsp_inv σ _ (AugRibbon.isSparse_transpose.mpr hq2sp)),
          hperm.hasPermissibleIndicators, hnab_le⟩, fun _ ↦ ⟨hdisc, hEcap⟩⟩
  have hcards : ∀ i : Fin (2 * j + 1),
      (α i).v = (chainFactor x₀ hlen₀ i).V.card ∧
      (α i).U.card = (chainFactor x₀ hlen₀ i).A.card ∧
      (α i).V.card = (chainFactor x₀ hlen₀ i).B.card := fun i ↦ by
    have hV : (chainFactor x₀ hlen₀ i).V = Finset.univ.map (chainPermOrbitFactorEmbeds orb i) := by
      rw [← hφ i]; rfl
    have hA : (chainFactor x₀ hlen₀ i).A = (α i).U.map (chainPermOrbitFactorEmbeds orb i) := by
      rw [← hφ i]; rfl
    have hB : (chainFactor x₀ hlen₀ i).B = (α i).V.map (chainPermOrbitFactorEmbeds orb i) := by
      rw [← hφ i]; rfl
    refine ⟨by rw [hV, Finset.card_map, Finset.card_univ, Fintype.card_fin],
      by rw [hA, Finset.card_map], by rw [hB, Finset.card_map]⟩
  have hcomp_card : ∀ r : Fin (2 * j), (α r.castSucc).V.card = (α r.succ).U.card := fun r ↦ by
    rw [(hcards r.castSucc).2.2, (hcards r.succ).2.1]
    exact congrArg Finset.card ((chainFactorList_composable hval hU).2.2 r.1
      (by rw [chainFactorList_length, hlen₀]; omega))
  have hglued_and_ex :
      Fintype.card (AugIntersectionPattern.GluedVerts α) ≤ 3 * D_V ∧
      ∑ i : Fin (2 * j + 1), (α i).vertexExcess = chainVertexExcessSum x₀.1.1 x₀.1.2 := by
    have hrec : ∀ {m : ℕ} {ps : List (Ribbon n × Ribbon n)} {T₀ : Ribbon n} {U : AugRibbon n},
        IsValidMidIntChainSk n d D_V C m ps T₀ → U ∈ permMiddleOfMidSet T₀ →
        ((chainFactorList ps U).map fun R ↦ R.V.card).sum =
          T₀.V.card + chainPairVertSum ps ∧
        ((chainFactorList ps U).tail.map fun R ↦ R.A.card).sum =
          (ps.map fun q ↦ q.1.B.card + q.2.B.card).sum ∧
        ((chainFactorList ps U).map fun R ↦
            (R.V.card : ℝ) - ((R.A.card + R.B.card : ℕ) : ℝ) / 2).sum =
          chainVertexExcessSum ps T₀ := by
      intro m
      induction m with
      | zero =>
        intro ps T₀ U hv hUm
        obtain ⟨rfl, hTv, _⟩ := hv
        have hsk := (mem_permMiddleOfMidSet_props (Finset.mem_filter.mp hTv).2.2 hUm).2.1
        have hUV : U.V = T₀.V := congrArg Ribbon.V hsk
        have hUA : U.A = T₀.A := congrArg Ribbon.A hsk
        have hUB : U.B = T₀.B := congrArg Ribbon.B hsk
        simp [hUV, hUA, hUB]
      | succ m ih =>
        intro ps T₀ U hv hUm
        obtain ⟨G₀, G'₀, rest, rfl, hrest, _, _, hmid, _, _, _, _⟩ := hv
        obtain ⟨hVih, hAih, hEih⟩ := ih hrest hUm
        have hT₀sk := (isValidMidIntChainSk_pieces hrest).1
        have hsk := (mem_permMiddleOfMidSet_props hT₀sk hUm).2.1
        have hvab := augChainOfSk_vab rest (congrArg Ribbon.V hsk) (congrArg Ribbon.A hsk)
          (congrArg Ribbon.B hsk)
        have hA0 := (chainFactorList_composable hrest hUm).1
        have hhead : ∀ L : List (AugRibbon n), (h : L ≠ []) →
            (L.map fun R ↦ R.A.card).sum =
              (L[0]'(List.length_pos_iff.mpr h)).A.card + (L.tail.map fun R ↦ R.A.card).sum := by
          intro L h; cases L with
          | nil => exact (h rfl).elim
          | cons a l => simp
        have hne : chainFactorList rest U ≠ [] := by
          intro h; have := congrArg List.length h; simp [chainFactorList_length] at this
        refine ⟨?_, ?_, ?_⟩
        · simp only [chainFactorList_cons, List.cons_append, List.map_cons,
          List.map_append,
            List.map_nil, List.sum_cons, List.sum_append, List.sum_nil, add_zero, hVih,
            chainPairVertSum_cons, AugRibbon.transpose_V
              ]
          change G₀.V.card + (T₀.V.card + chainPairVertSum rest + G'₀.V.card) = _; omega
        · simp only [chainFactorList_cons, List.cons_append, List.tail_cons,
          List.map_append,
            List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero,
            hhead _ hne, hAih, hA0, hvab.2.1, AugRibbon.transpose_A
              ]
          change (chainRibbon rest T₀).A.card +
              (rest.map fun q ↦ q.1.B.card + q.2.B.card).sum + G'₀.B.card =
            G₀.B.card + G'₀.B.card + (rest.map fun q ↦ q.1.B.card + q.2.B.card).sum
          rw [← hmid.2.2.1]; omega
        · simp only [chainFactorList_cons, List.cons_append, List.map_cons,
          List.map_append,
            List.map_nil, List.sum_cons, List.sum_append, List.sum_nil, add_zero, hEih,
            chainVertexExcessSum_cons, AugRibbon.transpose_V,
              AugRibbon.transpose_A, AugRibbon.transpose_B
              ]
          change ((G₀.V.card : ℝ) - ((G₀.A.card + G₀.B.card : ℕ) : ℝ) / 2) +
              (chainVertexExcessSum rest T₀ +
                ((G'₀.V.card : ℝ) - ((G'₀.B.card + G'₀.A.card : ℕ) : ℝ) / 2)) = _
          rw [Nat.add_comm G'₀.B.card G'₀.A.card]; ring
    obtain ⟨hVs, hAs, hEs⟩ := hrec hval hU
    have hbounds : x₀.1.2.V.card ≤ D_V ∧ properVertsList (x₀.1.1.map Prod.fst) ≤ D_V ∧
        properVertsList (x₀.1.1.map Prod.snd) ≤ D_V := by
      cases j with
      | zero =>
        obtain ⟨hEq, hTv, _⟩ := hval
        refine ⟨(mem_properRibbonsLe.mp (Finset.mem_filter.mp hTv).1).2.2.2, ?_, ?_⟩
        · change properVertsList ((chainPermOrbitRep orb).1.1.map Prod.fst) ≤ D_V
          simp [hEq]
        · change properVertsList ((chainPermOrbitRep orb).1.1.map Prod.snd) ≤ D_V
          simp [hEq]
      | succ j' =>
        obtain ⟨G₀, G'₀, rest, hEq, _, _, _, _, hV1, hV2, _, _⟩ := hval
        refine ⟨(mem_properRibbonsLe.mp (Finset.mem_filter.mp hT₀v).1).2.2.2, ?_, ?_⟩
        · change properVertsList ((chainPermOrbitRep orb).1.1.map Prod.fst) ≤ D_V
          rw [hEq]; exact hV1
        · change properVertsList ((chainPermOrbitRep orb).1.1.map Prod.snd) ≤ D_V
          rw [hEq]; exact hV2
    have hgl : ((chainFactorList x₀.1.1 x₀.2).map fun R ↦ R.V.card).sum -
        ((chainFactorList x₀.1.1 x₀.2).tail.map fun R ↦ R.A.card).sum ≤ 3 * D_V := by
      rw [hVs, hAs]
      have hps := chainPair_split (chainPermOrbitRep orb).1.1
      have hp1 := sum_V_sub_B_le_properVertsList ((chainPermOrbitRep orb).1.1.map Prod.fst)
      have hp2 := sum_V_sub_B_le_properVertsList ((chainPermOrbitRep orb).1.1.map Prod.snd)
      dsimp only [x₀] at hbounds
      omega
    have hLlen : (chainFactorList x₀.1.1 x₀.2).length = 2 * j + 1 := by
      rw [chainFactorList_length, hlen₀]
    have hsum_V : ∑ i : Fin (2 * j + 1), (α i).v =
        ((chainFactorList x₀.1.1 x₀.2).map fun R ↦ R.V.card).sum := by
      have h1 : ∑ i : Fin (2 * j + 1), (α i).v =
          ∑ i : Fin (2 * j + 1), (chainFactor x₀ hlen₀ i).V.card :=
        Finset.sum_congr rfl fun i _ ↦ (hcards i).1
      rw [h1, ← List.sum_ofFn]
      congr 1; apply List.ext_getElem
      · simp [hLlen]
      · intro idx hi1 hi2
        simp only [List.getElem_ofFn, List.getElem_map, chainFactor_eq]
    have hsum_U : ∑ r : Fin (2 * j), (α r.succ).U.card =
        ((chainFactorList x₀.1.1 x₀.2).tail.map fun R ↦ R.A.card).sum := by
      have h1 : ∑ r : Fin (2 * j), (α r.succ).U.card =
          ∑ r : Fin (2 * j), (chainFactor x₀ hlen₀ r.succ).A.card :=
        Finset.sum_congr rfl fun r _ ↦ (hcards r.succ).2.1
      rw [h1, ← List.sum_ofFn]
      congr 1; apply List.ext_getElem
      · simp [hLlen]
      · intro idx hi1 hi2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_tail, chainFactor_eq]
        rfl
    have hsum_ex : ∑ i : Fin (2 * j + 1), (α i).vertexExcess =
        ((chainFactorList x₀.1.1 x₀.2).map fun R ↦
          (R.V.card : ℝ) - ((R.A.card + R.B.card : ℕ) : ℝ) / 2).sum := by
      have h1 : ∑ i : Fin (2 * j + 1), (α i).vertexExcess =
          ∑ i : Fin (2 * j + 1), (((chainFactor x₀ hlen₀ i).V.card : ℝ) -
            (((chainFactor x₀ hlen₀ i).A.card + (chainFactor x₀ hlen₀ i).B.card : ℕ) : ℝ) / 2) :=
        Finset.sum_congr rfl fun i _ ↦ by
          simp only [AugShape.vertexExcess_eq]
          have hv := (hcards i).1
          have hU' := (hcards i).2.1
          have hV' := (hcards i).2.2
          rw [hU', hV', hv]
      rw [h1, ← List.sum_ofFn]
      congr 1; apply List.ext_getElem
      · simp [hLlen]
      · intro idx hi1 hi2
        simp only [List.getElem_ofFn, List.getElem_map, chainFactor_eq]
    refine ⟨?_, by rw [hsum_ex]; exact hEs⟩
    rw [AugIntersectionPattern.card_gluedVerts, hsum_V, hsum_U]
    exact hgl
  exact ⟨fun i ↦ (h12 i).1, fun i hi ↦ (h12 i).2 hi, hcomp_card, hglued_and_ex.1, hglued_and_ex.2⟩

/-- Any two trivial permissible shapes (`nonABVerts = ∅`) of equal vertex count are isomorphic. -/
private lemma isIso_of_trivial_permissible {d : ℕ} {α β : AugShape}
    (hα : α.IsPermissibleShape d) (hβ : β.IsPermissibleShape d)
    (hα0 : α.nonABVerts.card = 0) (hβ0 : β.nonABVerts.card = 0) (hv : α.v = β.v) :
    α.IsIso β := by
  classical
  have htriv : ∀ γ : AugShape, γ.IsPermissibleShape d → γ.nonABVerts.card = 0 →
      γ.U = Finset.univ ∧ γ.V = Finset.univ ∧ γ.E = 0 ∧ γ.F_miss = Finset.univ ∧
      γ.Q_quasi = 0 := by
    intro γ hγ h0
    have hnab : γ.nonABVerts = ∅ := Finset.card_eq_zero.mp h0
    have hUV : γ.U ∩ γ.V = Finset.univ := by
      ext x; simp only [Finset.mem_univ, iff_true]
      by_contra hnot
      have : x ∈ γ.nonABVerts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩
      rw [hnab] at this; exact Finset.notMem_empty _ this
    have hU : γ.U = Finset.univ :=
      Finset.Subset.antisymm (Finset.subset_univ _) (hUV ▸ Finset.inter_subset_left)
    have hV : γ.V = Finset.univ :=
      Finset.Subset.antisymm (Finset.subset_univ _) (hUV ▸ Finset.inter_subset_right)
    have hnabE : γ.nonABEdges = ∅ := by
      ext e; simp only [AugShape.nonABEdges_eq, hnab, Finset.notMem_empty, iff_false]
      intro he; rcases e with ⟨ed, hnd⟩
      induction ed using Sym2.ind with
      | _ x y =>
        exact Finset.notMem_empty x
          (mem_edgesInside.mp (Finset.mem_inter.mp he).2 x (Sym2.mem_mk_left x y))
    have hdisc : γ.disconnComps = ∅ := by
      have : γ.disconnVerts = ∅ := by
        ext x; simp only [AugShape.disconnVerts_eq, hnab, Finset.empty_sdiff, Finset.notMem_empty]
      simp [AugShape.disconnComps_eq, this]
    have hE0 : γ.E = 0 := by
      refine Multiset.eq_zero_of_forall_notMem fun e he ↦ ?_
      have hs : e ∈ γ.edgeSupport \ γ.nonABEdges :=
        Finset.mem_sdiff.mpr ⟨Multiset.mem_toFinset.mpr he, by rw [hnabE]; simp⟩
      obtain ⟨K, hK, _⟩ := hγ.2.2.2.1 e hs
      rw [hdisc] at hK; exact Finset.notMem_empty _ hK
    have hQ0 : γ.Q_quasi = 0 := by rw [hγ.2.2.2.2.2.2, hdisc]; simp
    have hF : γ.F_miss = Finset.univ := by
      rw [hγ.2.2.2.2.2.1, hU, hV]
      ext e; simp [Finset.mem_union, mem_edgesInside]
    exact ⟨hU, hV, hE0, hF, hQ0⟩
  obtain ⟨hαU, hαV, hαE, hαF, hαQ⟩ := htriv α hα hα0
  obtain ⟨hβU, hβV, hβE, hβF, hβQ⟩ := htriv β hβ hβ0
  let e : Fin α.v ≃ Fin β.v := (Fin.castOrderIso hv).toEquiv
  refine ⟨⟨e, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hαU, hβU]; ext y; simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    exact ⟨e.symm y, by simp⟩
  · rw [hαV, hβV]; ext y; simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    exact ⟨e.symm y, by simp⟩
  · rw [hαE, hβE]; rfl
  · rw [hαF, hβF]; ext ed; simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    refine ⟨mapNonDiagEdgeEmb e.symm.toEmbedding ed, ?_⟩
    have hcomp : e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl _ := by
      ext x; simp
    change (mapNonDiagEdgeEmb e.symm.toEmbedding).trans (mapNonDiagEdgeEmb e.toEmbedding) ed = ed
    rw [mapNonDiagEdgeEmb_trans, hcomp, mapNonDiagEdgeEmb_refl]; rfl
  · rw [hαQ, hβQ]; rfl

/-- Sum of `cFunction⁻¹` over ANY pairwise non-isomorphic family of `d`-permissible shapes
(including trivial shapes) with `|nonABVerts| ≤ D_V` is at most `3 * d`. -/
theorem sum_inv_cFunction_with_trivial_le {d D_V C : ℕ} (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hC : 4 ≤ C)
    (𝒜 : Finset AugShape) (hperm : ∀ α ∈ 𝒜, α.IsPermissibleShape d)
    (hnoniso : ∀ α ∈ 𝒜, ∀ β ∈ 𝒜, α.IsIso β → α = β)
    (hV : ∀ α ∈ 𝒜, α.nonABVerts.card ≤ D_V) :
    ∑ α ∈ 𝒜, (cFunction d D_V C 10 α)⁻¹ ≤ 3 * (d : ℝ) := by
  classical
  let 𝒜_triv := 𝒜.filter fun α ↦ α.nonABVerts.card = 0
  let 𝒜_nt := 𝒜.filter fun α ↦ 1 ≤ α.nonABVerts.card
  have hdisj : Disjoint 𝒜_triv 𝒜_nt := Finset.disjoint_left.mpr fun α h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hunion : 𝒜_triv ∪ 𝒜_nt = 𝒜 := by
    ext α; simp only [𝒜_triv, 𝒜_nt, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases h0 : α.nonABVerts.card = 0
      · exact Or.inl ⟨h, h0⟩
      · exact Or.inr ⟨h, by omega⟩
  rw [← hunion, Finset.sum_union hdisj]
  have htriv_card : 𝒜_triv.card ≤ d + 1 := by
    have hinj : Set.InjOn AugShape.v (𝒜_triv : Set AugShape) := fun α hα β hβ hv ↦
      hnoniso α (Finset.mem_filter.mp hα).1 β (Finset.mem_filter.mp hβ).1
        (isIso_of_trivial_permissible (hperm α (Finset.mem_filter.mp hα).1)
          (hperm β (Finset.mem_filter.mp hβ).1) (Finset.mem_filter.mp hα).2
          (Finset.mem_filter.mp hβ).2 hv)
    have hmaps : Set.MapsTo AugShape.v (𝒜_triv : Set AugShape) (Finset.range (d + 1)) := by
      intro α hα
      obtain ⟨hαA, h0⟩ := Finset.mem_filter.mp hα
      have hUle : α.U.card ≤ d := (hperm α hαA).2.1
      have hnab : α.nonABVerts.card = α.v - (α.U ∩ α.V).card := by
        simp [AugShape.nonABVerts_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      have hUV : (α.U ∩ α.V).card ≤ α.U.card := Finset.card_le_card Finset.inter_subset_left
      exact Finset.mem_range.mpr (by omega)
    simpa using Finset.card_le_card_of_injOn AugShape.v hmaps hinj
  have hsum_triv : ∑ α ∈ 𝒜_triv, (cFunction d D_V C 10 α)⁻¹ ≤ (d + 1 : ℝ) := by
    have h1 : ∀ α ∈ 𝒜_triv, (cFunction d D_V C 10 α)⁻¹ = 1 := fun α hα ↦ by
      simp only [cFunction_eq]; simp [(Finset.mem_filter.mp hα).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast htriv_card
  have hsum_nt : ∑ α ∈ 𝒜_nt, (cFunction d D_V C 10 α)⁻¹ ≤ 1 / 10 :=
    sum_inv_cFunction_le (C' := 10) hd hDV hC (by omega) 𝒜_nt
      (fun α hα ↦ hperm α (Finset.mem_filter.mp hα).1)
      (fun α hα β hβ hi ↦ hnoniso α (Finset.mem_filter.mp hα).1 β (Finset.mem_filter.mp hβ).1 hi)
      (fun α hα ↦ ⟨(Finset.mem_filter.mp hα).2, hV α (Finset.mem_filter.mp hα).1⟩)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

/-- Product-of-`cFunction⁻¹` sum bound over all factor-orbit tuples `O ∈ chainFactorOrbits`:
`∑ O, ∏ i, (cFunction d D_V (C + 1) 10 (chainFactorShape O i))⁻¹ ≤ (3 * d)^{2j+1}`. -/
theorem sum_chainFactorOrbits_inv_cProd_le {n d D_V C j : ℕ}
    (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hC : 4 ≤ C) :
    ∑ O ∈ (chainFactorOrbits n d D_V C j).attach,
      ∏ i : Fin (2 * j + 1), (cFunction d D_V (C + 1) 10 (chainFactorShape O i))⁻¹ ≤
    (3 * (d : ℝ)) ^ (2 * j + 1) := by
  classical
  let coordOrbs : Fin (2 * j + 1) → Finset (Finset (AugRibbon n)) := fun i ↦
    (chainFactorOrbits n d D_V C j).image fun O ↦ O i
  let coordShape : ∀ (i : Fin (2 * j + 1)), Finset (AugRibbon n) → AugShape := fun _ S ↦
    if h : S.Nonempty then AugShape.ofRibbon (AugShape.orbitRep S h) else
      ⟨0, 0, ∅, ∅, ∅, 0⟩
  have hshape_eq : ∀ (O : {O // O ∈ chainFactorOrbits n d D_V C j}) (i : Fin (2 * j + 1)),
      chainFactorShape O i = coordShape i (O.1 i) := fun O i ↦ by
    unfold chainFactorShape coordShape
    rw [dite_eq_left (chainFactorOrbits_coord_nonempty O.2 i)]
  have hcoord_sum : ∀ i : Fin (2 * j + 1),
      ∑ S ∈ coordOrbs i, (cFunction d D_V (C + 1) 10 (coordShape i S))⁻¹ ≤ 3 * (d : ℝ) := by
    intro i
    have hinj : Set.InjOn (coordShape i) (coordOrbs i : Set (Finset (AugRibbon n))) := by
      intro S₁ h₁ S₂ h₂ hEq
      obtain ⟨O₁, hO₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨O₂, hO₂, rfl⟩ := Finset.mem_image.mp h₂
      have h1 := chainFactorShape_ribbons ⟨O₁, hO₁⟩ i
      have h2 := chainFactorShape_ribbons ⟨O₂, hO₂⟩ i
      rw [hshape_eq ⟨O₁, hO₁⟩ i] at h1
      rw [hshape_eq ⟨O₂, hO₂⟩ i] at h2
      dsimp only at h1 h2
      rw [← h1, ← h2, hEq]
    rw [← Finset.sum_image (f := fun α ↦ (cFunction d D_V (C + 1) 10 α)⁻¹) hinj]
    refine sum_inv_cFunction_with_trivial_le hd hDV (by omega) ((coordOrbs i).image (coordShape i))
      ?_ ?_ ?_
    · intro α hα
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hα
      obtain ⟨O, hO, rfl⟩ := Finset.mem_image.mp hS
      rw [← hshape_eq ⟨O, hO⟩ i]
      have hne : (chainPermOrbits ⟨O, hO⟩).Nonempty := by
        obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp hO
        exact ⟨_, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hEq⟩, rfl⟩⟩
      obtain ⟨orb, horb⟩ := hne
      exact ((chainFactorShape_props ⟨O, hO⟩ ⟨orb, horb⟩).1 i).1
    · intro α hα β hβ hiso
      obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp hα
      obtain ⟨S₂, hS₂, rfl⟩ := Finset.mem_image.mp hβ
      obtain ⟨O₁, hO₁, rfl⟩ := Finset.mem_image.mp hS₁
      obtain ⟨O₂, hO₂, rfl⟩ := Finset.mem_image.mp hS₂
      have h1 := chainFactorShape_ribbons ⟨O₁, hO₁⟩ i
      have h2 := chainFactorShape_ribbons ⟨O₂, hO₂⟩ i
      rw [hshape_eq ⟨O₁, hO₁⟩ i] at h1
      rw [hshape_eq ⟨O₂, hO₂⟩ i] at h2
      dsimp only at h1 h2
      by_contra hne
      have hneO : O₁ i ≠ O₂ i := fun h ↦ hne (by rw [h])
      have hneR : (coordShape i (O₁ i)).ribbons n ≠ (coordShape i (O₂ i)).ribbons n := by
        rw [h1, h2]; exact hneO
      unfold coordShape at hneR hiso
      rw [dite_eq_left (chainFactorOrbits_coord_nonempty hO₁ i),
        dite_eq_left (chainFactorOrbits_coord_nonempty hO₂ i)] at hneR hiso
      exact ofRibbon_noniso_of_orbit_ne hneR hiso
    · intro α hα
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hα
      obtain ⟨O, hO, rfl⟩ := Finset.mem_image.mp hS
      rw [← hshape_eq ⟨O, hO⟩ i]
      have hne : (chainPermOrbits ⟨O, hO⟩).Nonempty := by
        obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp hO
        exact ⟨_, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hEq⟩, rfl⟩⟩
      obtain ⟨orb, horb⟩ := hne
      exact ((chainFactorShape_props ⟨O, hO⟩ ⟨orb, horb⟩).1 i).2.2.2
  have hsub : chainFactorOrbits n d D_V C j ⊆ Fintype.piFinset coordOrbs := fun O hO ↦
    Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_image_of_mem _ hO
  calc ∑ O ∈ (chainFactorOrbits n d D_V C j).attach,
        ∏ i : Fin (2 * j + 1), (cFunction d D_V (C + 1) 10 (chainFactorShape O i))⁻¹
      = ∑ O ∈ chainFactorOrbits n d D_V C j,
          ∏ i : Fin (2 * j + 1), (cFunction d D_V (C + 1) 10 (coordShape i (O i)))⁻¹ := by
        rw [← Finset.sum_attach (chainFactorOrbits n d D_V C j)]
        exact Finset.sum_congr rfl fun O _ ↦
          Finset.prod_congr rfl fun i _ ↦ by rw [hshape_eq O i]
    _ ≤ ∑ O ∈ Fintype.piFinset coordOrbs,
          ∏ i : Fin (2 * j + 1), (cFunction d D_V (C + 1) 10 (coordShape i (O i)))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr
            (cFunction_pos hd hDV (by omega) _).le
    _ = ∏ i : Fin (2 * j + 1),
          ∑ S ∈ coordOrbs i, (cFunction d D_V (C + 1) 10 (coordShape i S))⁻¹ :=
        (Finset.prod_univ_sum coordOrbs
          fun i S ↦ (cFunction d D_V (C + 1) 10 (coordShape i S))⁻¹).symm
    _ ≤ ∏ _i : Fin (2 * j + 1), (3 * (d : ℝ)) := by
        gcongr with i
        · intro i _
          exact Finset.sum_nonneg fun _ _ ↦
            inv_nonneg.mpr (cFunction_pos hd hDV (by omega) _).le
        · exact hcoord_sum i
    _ = (3 * (d : ℝ)) ^ (2 * j + 1) := by simp

/-! ### Filtered Orbit-Tuple Collapse & `properVertsList` Orbit Invariance -/

/-- `properVertsList` of both the left and right factor lists is invariant across valid chain items
sharing the same `chainOrbitTuple`. -/
theorem properVertsList_eq_of_chainOrbitTuple_eq {n d D_V C j : ℕ} {x₁ x₂ : ChainItem n}
    (hx₁ : x₁ ∈ validChainItems n d D_V C j) (hx₂ : x₂ ∈ validChainItems n d D_V C j)
    (hO : chainOrbitTuple j x₁ = chainOrbitTuple j x₂) :
    properVertsList (x₁.1.1.map Prod.fst) = properVertsList (x₂.1.1.map Prod.fst) ∧
    properVertsList (x₁.1.1.map Prod.snd) = properVertsList (x₂.1.1.map Prod.snd) := by
  classical
  have hl1 := isValidMidIntChainSk_length (mem_validChainItems.mp hx₁).1
  have hl2 := isValidMidIntChainSk_length (mem_validChainItems.mp hx₂).1
  have hcard : ∀ i : Fin (2 * j + 1),
      (chainFactor x₁ hl1 i).V.card = (chainFactor x₂ hl2 i).V.card ∧
      (chainFactor x₁ hl1 i).A.card = (chainFactor x₂ hl2 i).A.card ∧
      (chainFactor x₁ hl1 i).B.card = (chainFactor x₂ hl2 i).B.card := fun i ↦ by
    have hOi := congrFun hO i
    simp only [chainOrbitTuple, dite_eq_left hl1, dite_eq_left hl2] at hOi
    obtain ⟨σ, hσ⟩ := (AugShape.ofRibbon_ribbons_eq_iff _ _).mp hOi
    rw [← hσ]; simp
  have hpv_cards : ∀ (L₁ L₂ : List (Ribbon n)) (hlen : L₁.length = L₂.length),
      (∀ (m : ℕ) (hm : m < L₁.length),
        (L₁[m]'hm).V.card = (L₂[m]'(hlen ▸ hm)).V.card ∧
        (L₁[m]'hm).B.card = (L₂[m]'(hlen ▸ hm)).B.card) →
      properVertsList L₁ = properVertsList L₂ := by
    intro L₁; induction L₁ with
    | nil => intro L₂ hlen _; cases L₂ with | nil => rfl | cons _ _ => simp at hlen
    | cons a as ih =>
      intro L₂ hlen hc
      cases L₂ with
      | nil => simp at hlen
      | cons b bs =>
        cases as with
        | nil =>
          cases bs with
          | nil =>
            have h0 := (hc 0 (by simp)).1
            simpa using h0
          | cons _ _ => simp at hlen
        | cons a' as' =>
          cases bs with
          | nil => simp at hlen
          | cons b' bs' =>
            have h0 := hc 0 (by simp)
            simp only [List.getElem_cons_zero] at h0
            have htail := ih (b' :: bs') (by simpa using hlen) fun m hm ↦ by
              have h := hc (m + 1) (by simpa using Nat.succ_lt_succ hm)
              simp only [List.getElem_cons_succ] at h
              exact h
            simp only [properVertsList_cons,
              properVertsWith_cons] at htail ⊢
            rw [h0.1, h0.2, htail]
  have hget : ∀ (ps : List (Ribbon n × Ribbon n)) (U : AugRibbon n) (m : ℕ) (hm : m < ps.length),
      (chainFactorList ps U)[m]'(by rw [chainFactorList_length]; omega) =
        augLeftOfMid (ps[m]'hm).1 ∧
      (chainFactorList ps U)[2 * ps.length - m]'(by rw [chainFactorList_length]; omega) =
        (augLeftOfMid (ps[m]'hm).2).transpose := by
    intro ps U; induction ps with
    | nil => intro m hm; simp at hm
    | cons q rest ih =>
      rcases q with ⟨G₀, G'₀⟩
      intro m hm
      cases m with
      | zero =>
        constructor
        · simp
        · have hlen := chainFactorList_length rest U
          have h1 : 2 * ((G₀, G'₀) :: rest).length - 0 = (2 * rest.length + 1) + 1 := by
            simp; omega
          simp only [h1, chainFactorList_cons, List.cons_append, List.getElem_cons_succ,
            List.getElem_cons_zero]
          rw [List.getElem_append_right (by omega)]
          have h0 : 2 * rest.length + 1 - (chainFactorList rest U).length = 0 := by omega
          simp [h0]
      | succ k =>
        have hk : k < rest.length := by simpa using hm
        obtain ⟨ih1, ih2⟩ := ih k hk
        have hlen := chainFactorList_length rest U
        constructor
        · simp only [chainFactorList_cons, List.cons_append, List.getElem_cons_succ]
          rw [List.getElem_append_left (by omega)]
          exact ih1
        · have hidx : 2 * ((G₀, G'₀) :: rest).length - (k + 1) = (2 * rest.length - k) + 1 := by
            simp; omega
          simp only [hidx, chainFactorList_cons, List.cons_append, List.getElem_cons_succ]
          rw [List.getElem_append_left (by omega)]
          exact ih2
  constructor
  · refine hpv_cards _ _ (by simp [hl1, hl2]) fun m hm ↦ ?_
    have hm1 : m < x₁.1.1.length := by simpa using hm
    have hm2 : m < x₂.1.1.length := by omega
    have hf1 : chainFactor x₁ hl1 ⟨m, by omega⟩ = augLeftOfMid (x₁.1.1[m]'hm1).1 :=
      (hget x₁.1.1 x₁.2 m hm1).1
    have hf2 : chainFactor x₂ hl2 ⟨m, by omega⟩ = augLeftOfMid (x₂.1.1[m]'hm2).1 :=
      (hget x₂.1.1 x₂.2 m hm2).1
    have hcm := hcard ⟨m, by omega⟩
    rw [hf1, hf2] at hcm
    simpa using ⟨hcm.1, hcm.2.2⟩
  · refine hpv_cards _ _ (by simp [hl1, hl2]) fun m hm ↦ ?_
    have hm1 : m < x₁.1.1.length := by simpa using hm
    have hm2 : m < x₂.1.1.length := by omega
    have hf1 : chainFactor x₁ hl1 ⟨2 * j - m, by omega⟩ =
        (augLeftOfMid (x₁.1.1[m]'hm1).2).transpose := by
      have h := (hget x₁.1.1 x₁.2 m hm1).2
      simpa only [chainFactor_eq, hl1] using h
    have hf2 : chainFactor x₂ hl2 ⟨2 * j - m, by omega⟩ =
        (augLeftOfMid (x₂.1.1[m]'hm2).2).transpose := by
      have h := (hget x₂.1.1 x₂.2 m hm2).2
      simpa only [chainFactor_eq, hl2] using h
    have hcm := hcard ⟨2 * j - m, by omega⟩
    rw [hf1, hf2] at hcm
    simpa using ⟨hcm.1, hcm.2.1⟩

/-- Filtered equivariant collapse of `sparseAugChainMat`: for any predicate `P` on chain skeletons
that is invariant under `chainOrbitTuple`, the filtered sum over `sparseValidMidIntChainsSk`
collapses into the matching subset of `(O, orb)` pairs. -/
theorem sum_sparseValidMidIntChainsSk_filter_eq_sum_patterns {n d D_V C j : ℕ} (k p : ℝ)
    (ω : NonDiagEdge n → Bool) (P : List (Ribbon n × Ribbon n) × Ribbon n → Prop)
    (hP : ∀ x₁ ∈ validChainItems n d D_V C j, ∀ x₂ ∈ validChainItems n d D_V C j,
      chainOrbitTuple j x₁ = chainOrbitTuple j x₂ → (P x₁.1 ↔ P x₂.1)) :
    ∑ c₀ ∈ @Finset.filter _ P (Classical.decPred _) (sparseValidMidIntChainsSk n d D_V C j),
        sparseAugChainMat n d D_V C k p ω c₀.1 c₀.2 =
      ∑ O ∈ @Finset.filter _ (fun O ↦
          ∃ x ∈ validChainItems n d D_V C j, chainOrbitTuple j x = O.1 ∧ P x.1)
          (Classical.decPred _) (chainFactorOrbits n d D_V C j).attach,
        ∑ orb ∈ (chainPermOrbits O).attach,
          let x₀ := chainPermOrbitRep orb
          let Pat := chainPermOrbitPattern orb
          (((chainPermOrbitMult orb : ℝ) * chainCondWeight n d D_V C k p x₀.1.1 x₀.1.2 x₀.2) /
            (Fintype.card Pat.toAugShape.autGroup : ℝ)) •
            Pat.toAugShape.subGraphMatrix n d p ω := by
  classical
  let itemsP := (validChainItems n d D_V C j).filter fun x ↦ P x.1
  have hbiU : itemsP = ((sparseValidMidIntChainsSk n d D_V C j).filter P).biUnion fun c₀ ↦
      ((permMiddleOfMidSet c₀.2).filter (AugRibbon.IsSparse 10)).map
        ⟨fun U ↦ (c₀, U), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ := by
    ext ⟨c₀, U⟩
    simp only [itemsP, validChainItems_eq, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨⟨c₁, hc₁, U₁, hU₁, hEq⟩, hPc⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact ⟨c₁, ⟨hc₁, hPc⟩, U₁, hU₁, rfl⟩
    · rintro ⟨c₁, ⟨hc₁, hPc⟩, U₁, hU₁, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact ⟨⟨c₁, hc₁, U₁, hU₁, rfl⟩, hPc⟩
  have hstep1 : ∑ c₀ ∈ (sparseValidMidIntChainsSk n d D_V C j).filter P,
        sparseAugChainMat n d D_V C k p ω c₀.1 c₀.2 =
      ∑ x ∈ itemsP, chainCondWeight n d D_V C k p x.1.1 x.1.2 x.2 •
        (augChainOfSk x.1.1 x.2).subMatrix d p ω := by
    rw [hbiU, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun c₀ hc₀ ↦ ?_
      have hval := mem_validMidIntChainsSk.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc₀).1).1
      rw [Finset.sum_map]
      exact sparseAugChainMat_eq_sum_augChain k p ω hval
    · intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨c, U⟩ h1 h2
      obtain ⟨_, _, hEq1⟩ := Finset.mem_map.mp h1
      obtain ⟨_, _, hEq2⟩ := Finset.mem_map.mp h2
      exact hne ((Prod.ext_iff.mp hEq1).1.trans (Prod.ext_iff.mp hEq2).1.symm)
  rw [hstep1]
  let O_base := (chainFactorOrbits n d D_V C j).filter fun O ↦
    ∃ x ∈ validChainItems n d D_V C j, chainOrbitTuple j x = O ∧ P x.1
  rw [← Finset.sum_fiberwise_of_maps_to (s := itemsP) (t := O_base) (g := chainOrbitTuple j)
    (fun x hx ↦ by
      obtain ⟨hxv, hPx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hxv, x, hxv, rfl, hPx⟩)]
  have hO_bij : ∑ O ∈ O_base, ∑ x ∈ itemsP.filter (fun x ↦ chainOrbitTuple j x = O),
        chainCondWeight n d D_V C k p x.1.1 x.1.2 x.2 •
          (augChainOfSk x.1.1 x.2).subMatrix d p ω =
      ∑ O ∈ (chainFactorOrbits n d D_V C j).attach.filter (fun O ↦
          ∃ x ∈ validChainItems n d D_V C j, chainOrbitTuple j x = O.1 ∧ P x.1),
        ∑ x ∈ (validChainItems n d D_V C j).filter (fun x ↦ chainOrbitTuple j x = O.1),
          chainCondWeight n d D_V C k p x.1.1 x.1.2 x.2 •
            (augChainOfSk x.1.1 x.2).subMatrix d p ω := by
    refine Finset.sum_bij (fun O hO ↦ ⟨O, (Finset.mem_filter.mp hO).1⟩) ?_ ?_ ?_ ?_
    · intro O hO; exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hO).2⟩
    · intro O₁ _ O₂ _ hEq; exact congrArg Subtype.val hEq
    · intro O hO; exact ⟨O.1, Finset.mem_filter.mpr ⟨O.2, (Finset.mem_filter.mp hO).2⟩, rfl⟩
    · intro O hO
      obtain ⟨x_ref, hx_ref, hO_ref, hPref⟩ := (Finset.mem_filter.mp hO).2
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext x; simp only [itemsP, Finset.mem_filter]
      exact ⟨fun ⟨⟨hxv, _⟩, hOx⟩ ↦ ⟨hxv, hOx⟩,
        fun ⟨hxv, hOx⟩ ↦ ⟨⟨hxv, (hP x hxv x_ref hx_ref (hOx.trans hO_ref.symm)).mpr hPref⟩, hOx⟩⟩
  rw [hO_bij]
  refine Finset.sum_congr (by ext O; simp) fun O _ ↦ ?_
  let 𝒞_O := (validChainItems n d D_V C j).filter fun x ↦ chainOrbitTuple j x = O.1
  let orbOf : ChainItem n → Finset (ChainItem n) := fun x ↦
    Finset.univ.image fun σ : Equiv.Perm (Fin n) ↦ x.mapPerm σ
  rw [← Finset.sum_fiberwise_of_maps_to (s := 𝒞_O) (t := chainPermOrbits O) (g := orbOf)
      (fun x hx ↦ Finset.mem_image_of_mem _ hx), ← Finset.sum_attach (chainPermOrbits O)]
  refine Finset.sum_congr rfl fun orb _ ↦ ?_
  set x₀ := chainPermOrbitRep orb
  set Pat := chainPermOrbitPattern orb
  set ψ₀ := chainPermOrbitEmbed orb
  have hψ₀ : Pat.toAugShape.embed ψ₀ = augChainOfSk x₀.1.1 x₀.2 := chainPermOrbitEmbed_spec orb
  have hx₀p := chainPermOrbitRep_props orb
  have hfilt : 𝒞_O.filter (fun x ↦ orbOf x = orb.1) = orb.1 := by
    ext x; simp only [Finset.mem_filter, 𝒞_O]
    constructor
    · rintro ⟨_, hEq⟩
      rw [← hEq]; exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, ChainItem.mapPerm_one x⟩
    · intro hx
      obtain ⟨σ, rfl⟩ := (hx₀p.2.2.2 x).mp hx
      refine ⟨⟨(mem_validChainItems_mapPerm σ x₀).mpr hx₀p.2.1,
        (chainOrbitTuple_mapPerm σ x₀).trans hx₀p.2.2.1⟩, ?_⟩
      ext y; rw [hx₀p.2.2.2 y]; simp only [orbOf, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨τ, rfl⟩; exact ⟨τ * σ, by rw [ChainItem.mapPerm_mul]⟩
      · rintro ⟨τ, rfl⟩
        exact ⟨τ * σ⁻¹, by rw [← ChainItem.mapPerm_mul, mul_assoc, inv_mul_cancel, mul_one]⟩
  rw [hfilt]
  have hmaps : ∀ x ∈ orb.1, augChainOfSk x.1.1 x.2 ∈ Pat.toAugShape.ribbons n := fun x hx ↦ by
    obtain ⟨σ, rfl⟩ := (hx₀p.2.2.2 x).mp hx
    rw [AugShape.ribbons_eq_perm_orbit Pat.toAugShape ψ₀, hψ₀]
    exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, (augChainOfSk_mapPerm σ x₀.1.1 x₀.2).symm⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := orb.1) (t := Pat.toAugShape.ribbons n)
      (g := fun x ↦ augChainOfSk x.1.1 x.2) hmaps]
  have hM_term : ∀ M ∈ Pat.toAugShape.ribbons n,
      ∑ x ∈ orb.1.filter (fun x ↦ augChainOfSk x.1.1 x.2 = M),
        chainCondWeight n d D_V C k p x.1.1 x.1.2 x.2 •
          (augChainOfSk x.1.1 x.2).subMatrix d p ω =
      ((chainPermOrbitMult orb : ℝ) * chainCondWeight n d D_V C k p x₀.1.1 x₀.1.2 x₀.2) •
        M.subMatrix d p ω := by
    intro M hM
    have hconst : ∀ x ∈ orb.1.filter (fun x ↦ augChainOfSk x.1.1 x.2 = M),
        chainCondWeight n d D_V C k p x.1.1 x.1.2 x.2 •
          (augChainOfSk x.1.1 x.2).subMatrix d p ω =
        chainCondWeight n d D_V C k p x₀.1.1 x₀.1.2 x₀.2 • M.subMatrix d p ω := by
      intro x hx
      obtain ⟨hxorb, hxM⟩ := Finset.mem_filter.mp hx
      obtain ⟨σ, rfl⟩ := (hx₀p.2.2.2 x).mp hxorb
      rw [hxM]; dsimp only [ChainItem.mapPerm_eq]; rw [chainCondWeight_mapPerm]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 2
    rw [AugShape.ribbons_eq_perm_orbit Pat.toAugShape ψ₀, hψ₀] at hM
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hM
    have hcard : (orb.1.filter fun x ↦
        augChainOfSk x.1.1 x.2 = (augChainOfSk x₀.1.1 x₀.2).mapPerm σ).card =
        chainPermOrbitMult orb := by
      unfold chainPermOrbitMult
      refine Finset.card_bij (fun x _ ↦ x.mapPerm σ⁻¹) ?_ ?_ ?_
      · intro x hx
        obtain ⟨hxorb, hxM⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · obtain ⟨τ, rfl⟩ := (hx₀p.2.2.2 x).mp hxorb
          exact (hx₀p.2.2.2 _).mpr ⟨σ⁻¹ * τ, ChainItem.mapPerm_mul ..⟩
        · dsimp only [ChainItem.mapPerm_eq]
          rw [augChainOfSk_mapPerm, hxM, ← AugRibbon.mapPerm_mul, inv_mul_cancel,
            AugRibbon.mapPerm_one]
      · intro x₁ _ x₂ _ hEq; exact ChainItem.mapPerm_injective σ⁻¹ hEq
      · intro y hy
        obtain ⟨hyorb, hyM⟩ := Finset.mem_filter.mp hy
        refine ⟨y.mapPerm σ, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
        · obtain ⟨τ, rfl⟩ := (hx₀p.2.2.2 y).mp hyorb
          exact (hx₀p.2.2.2 _).mpr ⟨σ * τ, ChainItem.mapPerm_mul ..⟩
        · dsimp only [ChainItem.mapPerm_eq]; rw [augChainOfSk_mapPerm, hyM]
        · rw [← ChainItem.mapPerm_mul, inv_mul_cancel, ChainItem.mapPerm_one]
    exact congrArg (Nat.cast (R := ℝ)) hcard
  rw [Finset.sum_congr rfl hM_term, ← Finset.smul_sum]
  have haut_ne : (Fintype.card Pat.toAugShape.autGroup : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
  dsimp only
  rw [Pat.toAugShape.subGraphMatrix_eq_card_aut_smul_sum_ribbons n d p ω, smul_smul,
    div_mul_cancel₀ _ haut_ne]

end Papers.arxiv_2111_09250
